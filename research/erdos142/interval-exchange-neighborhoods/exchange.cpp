// Exact equal-cardinality exchange neighborhoods of an interval seed.
// No interval extremal-value tables are used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Old = unsigned __int128;
using New = std::uint64_t;

static int size(Old a) {
    return __builtin_popcountll(static_cast<New>(a)) + __builtin_popcountll(static_cast<New>(a >> 64));
}
static int first(Old a) {
    return static_cast<New>(a) ? __builtin_ctzll(static_cast<New>(a)) : 64 + __builtin_ctzll(static_cast<New>(a >> 64));
}
struct Edge { Old old; New extra; };

class Search {
    std::vector<int> oldSites, newSites;
    std::vector<std::vector<Edge>> incident;
    std::vector<Old> conflicts;
    std::vector<New> compatible;
    int budget = 0;
    Old witnessDrops = 0;
    New witnessAdds = 0;
    std::uint64_t subsets = 0, coverNodes = 0, allowedPairs = 0;

    bool cover(const std::vector<Old>& edges, Old removed, int left, Old banned=0) {
        ++coverNodes;
        Old disjoint = 0, chosen = 0, touched = 0, forced = 0;
        int packing = 0, smallest = 129;
        std::array<int,128> freq{};
        std::array<Old,128> common;
        int missed = 0, highest = 0;
        for (Old original : edges) {
            if (original & removed) continue;
            Old edge=original & ~banned;
            if (!edge || !left) return false;
            ++missed;
            touched |= edge;
            if (!(edge & (edge-1))) forced |= edge;
            if (!(edge & disjoint)) {
                if (++packing > left) return false;
                disjoint |= edge;
            }
            int len = size(edge);
            if (len < smallest) { smallest = len; chosen = edge; }
            for (Old m=edge;m;m &= m-1) {
                int x=first(m);
                if (freq[x]) common[x]&=edge; else common[x]=edge;
                highest=std::max(highest,++freq[x]);
            }
        }
        if (!missed) { witnessDrops=removed; return true; }
        if (missed > left * highest) return false;
        if (forced) {
            int count=size(forced);
            return count<=left && cover(edges,removed|forced,left-count,banned);
        }
        // Every remaining deletion must hit a different packed edge.
        if (packing==left && (touched & ~disjoint))
            return cover(edges,removed,left,banned|(touched & ~disjoint));
        // Pick a short unsatisfied edge, preferring one whose best site
        // occurs in few other unsatisfied constraints.
        int cost = INT32_MAX;
        for (Old original : edges) if (!(original & removed)) {
            Old edge=original & ~banned;
            if (size(edge)!=smallest) continue;
            int best=0;
            for (Old m=edge;m;m &= m-1) best=std::max(best,freq[first(m)]);
            if (best<cost) { chosen=edge; cost=best; }
        }
        std::array<int,128> branch{};
        int count=0;
        for (Old m=chosen;m;m &= m-1) {
            int x=first(m);
            bool dominated=false;
            // Replacing x by y preserves coverage whenever every
            // uncovered edge containing x also contains y. Break
            // equal-incidence ties consistently.
            for (Old options=(common[x]&chosen)&~(Old(1)<<x);options;options&=options-1) {
                int y=first(options);
                if (freq[y]>freq[x] || (freq[y]==freq[x] && y<x)) {dominated=true;break;}
            }
            if (!dominated) branch[count++]=x;
        }
        std::sort(branch.begin(),branch.begin()+count,[&](int a,int b){return freq[a]>freq[b];});
        for (int j=0;j<count;++j) {
            Old bit=Old(1)<<branch[j];
            if (cover(edges,removed|bit,left-1,banned)) return true;
            banned|=bit;
        }
        return false;
    }
    std::vector<Old> extend(const std::vector<Old>& previous, New incoming, int x) const {
        auto out=previous;
        for (const Edge& e : incident[x]) if (!(e.extra & ~incoming)) out.push_back(e.old);
        // Small constraints give a strong disjoint-packing bound early.
        std::stable_sort(out.begin(),out.end(),[](Old a,Old b){return size(a)<size(b);});
        std::size_t kept=0;
        for (Old edge : out) {
            bool redundant=false;
            for (std::size_t j=0;j<kept;j++) {
                if ((out[j]&edge)==out[j]) {redundant=true;break;}
            }
            if (!redundant) out[kept++]=edge;
        }
        out.resize(kept);
        return out;
    }
    int colors(New candidates, int stop) const {
        int count=0;
        while (candidates) {
            if (++count==stop) return count;
            New independent=candidates;
            while (independent) {
                int x=__builtin_ctzll(independent);
                New bit=New(1)<<x;
                candidates &= ~bit;
                independent &= ~bit & ~compatible[x];
            }
        }
        return count;
    }
    bool choose(const std::vector<Old>& edges, New incoming, New candidates, int need) {
        ++subsets;
        if (!need) {
            if (!cover(edges,0,budget)) return false;
            witnessAdds=incoming;
            return true;
        }
        while (size(candidates)>=need) {
            if (colors(candidates,need)<need) return false;
            int x=__builtin_ctzll(candidates);
            New bit=New(1)<<x;
            candidates ^= bit;
            New other=candidates & compatible[x];
            if (size(other)<need-1) continue;
            auto next=extend(edges,incoming|bit,x);
            if (need>1 && size(incoming)>=2 && !cover(next,0,budget)) continue;
            if (choose(next,incoming|bit,other,need-1)) return true;
        }
        return false;
    }
public:
    Search(int n,int k,const std::vector<bool>& seed) {
        std::vector<int> rank(n+1);
        for (int i=1;i<=n;++i) {
            auto& sites=seed[i]?oldSites:newSites;
            rank[i]=static_cast<int>(sites.size());sites.push_back(i);
        }
        if (oldSites.size()>128 || newSites.size()>63) throw std::runtime_error("seed too large");
        incident.resize(newSites.size());
        for (int d=1;(k-1)*d<n;++d) for (int a=1;a+(k-1)*d<=n;++a) {
            Edge e{0,0};
            for (int j=0;j<k;++j) {
                int x=a+j*d;
                if (seed[x]) e.old |= Old(1)<<rank[x];
                else e.extra |= New(1)<<rank[x];
            }
            if (!e.extra) conflicts.push_back(e.old);
            for (New m=e.extra;m;m &= m-1) incident[__builtin_ctzll(m)].push_back(e);
        }
    }
    bool run(int t) {
        budget=t;
        const int count=static_cast<int>(newSites.size());
        if (t<0 || t>count || t>static_cast<int>(oldSites.size())) return false;
        compatible.assign(count,0);
        std::vector<std::vector<Old>> single(count);
        New allowed=0;
        for (int i=0;i<count;++i) {
            New bit=New(1)<<i;
            single[i]=extend(conflicts,bit,i);
            if (cover(single[i],0,t)) allowed |= bit;
        }
        for (int i=0;i<count;++i) for (int j=i+1;j<count;++j) {
            New bits=(New(1)<<i)|(New(1)<<j);
            if ((allowed&bits)!=bits) continue;
            if (cover(extend(single[i],bits,j),0,t)) {
                compatible[i] |= New(1)<<j; compatible[j] |= New(1)<<i;
                ++allowedPairs;
            }
        }
        bool found=choose(conflicts,0,allowed,t);
        std::cout << "distance " << t << " status " << (found?"SAT":"UNSAT") << " vertices " << size(allowed)
                  << " pairs " << allowedPairs << " subsets " << subsets << " cover-nodes " << coverNodes << '\n';
        if (found) {
            // Any unused deletion budget can be spent on arbitrary retained old sites.
            for (int j=0;size(witnessDrops)<t;++j) witnessDrops |= Old(1)<<j;
            std::vector<int> result;
            for (int j=0;j<static_cast<int>(oldSites.size());++j) if (!(witnessDrops>>j&1)) result.push_back(oldSites[j]);
            for (int j=0;j<count;++j) if (witnessAdds>>j&1) result.push_back(newSites[j]);
            std::sort(result.begin(),result.end());
            std::cout << "witness";
            for (int x:result) std::cout << ' ' << x;
            std::cout << '\n';
        }
        return found;
    }
};

int main() {
    int n,k,distance,m;
    if (!(std::cin>>n>>k>>distance>>m) || n<1 || k<2 || m<0 || m>n) return 2;
    std::vector<bool> seed(n+1);
    for (int j=0;j<m;++j) {
        int x;
        if (!(std::cin>>x) || x<1 || x>n || seed[x]) return 2;
        seed[x]=true;
    }
    Search search(n,k,seed);
    search.run(distance);
}
