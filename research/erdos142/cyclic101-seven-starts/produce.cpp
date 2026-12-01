// Independent search: dynamic incompatibility graphs on starts and greedy color bounds.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Bits = unsigned __int128;
constexpr int N = 101;
constexpr int threshold = 32;
constexpr int requiredStarts = 7;
constexpr Bits all = (Bits(1) << N) - 1;
Bits bit(int i) { return Bits(1) << i; }
int size(Bits s) { return __builtin_popcountll(s) + __builtin_popcountll(s >> 64); }
int pop(Bits &s) {
    uint64_t lo = s;
    int x = lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll(static_cast<uint64_t>(s >> 64));
    s &= s - 1;
    return x;
}
Bits roll(Bits w, int shift) {
    shift %= N;
    return (w << shift & all) | (w >> (N - shift));
}
std::string hex(Bits x) {
    if (!x) return "0";
    std::string s;
    while (x) {s += "0123456789abcdef"[static_cast<int>(x & 15)]; x >>= 4;}
    std::reverse(s.begin(),s.end());
    return s;
}
std::array<Bits,N> runs;
std::array<std::vector<Bits>,N> incident;
bool compatible(Bits old, int x) {
    Bits occupied = old | runs[x];
    for (auto edge : incident[x]) if ((occupied & edge) == edge) return false;
    return true;
}
// Adding three consecutive sites can be tested faster using cyclic bit operations.
bool safe(Bits s) {
    for (int d=1;d<=50;++d) {
        Bits h = s & roll(s,d);
        if (h & roll(h,2*d)) return false;
    }
    return true;
}
Bits possible(Bits occupied,Bits candidates) {
    Bits keep = 0;
    while (candidates) {
        int x=pop(candidates);
        if (safe(occupied | runs[x])) keep |= bit(x);
    }
    return keep;
}
uint64_t nodes=0, leaves=0, memberships=0, pairs=0;
std::set<Bits> exceptions;
std::ofstream proof;

std::vector<std::pair<Bits,int>> quotas;
std::vector<Bits> paint(const std::vector<int>& order,const std::array<Bits,N>& neighbors,Bits region) {
    std::vector<Bits> colors;
    for (int x : order) if (region&bit(x)) {
        auto it=std::find_if(colors.begin(),colors.end(),[&](Bits c){return !(c & neighbors[x]);});
        if (it==colors.end()) colors.push_back(bit(x));
        else *it|=bit(x);
    }
    return colors;
}

// A bounded exact coloring attempt can replace an unnecessary branch.
bool tryColor(Bits left,const std::array<Bits,N>& g,std::vector<Bits>& palette,
        int used,int limit,int& budget) {
    if(!left) return true;
    if(--budget<0) return false;
    int pivot=-1,best=-1,bestDeg=-1;
    for(Bits scan=left;scan;) {
        int v=pop(scan), sat=0;
        for(int i=0;i<used;++i) sat+=bool(palette[i]&g[v]);
        int deg=size(left&g[v]);
        if(sat>best || (sat==best && deg>bestDeg)) {best=sat;bestDeg=deg;pivot=v;}
    }
    if(best>=limit) return false;
    for(int c=0;c<used+(used<limit);++c) {
        if(palette[c]&g[pivot]) continue;
        palette[c]|=bit(pivot);
        if(tryColor(left^bit(pivot),g,palette,std::max(used,c+1),limit,budget)) return true;
        palette[c]^=bit(pivot);
        if(budget<0) return false;
    }
    return false;
}
int allowance=400;
uint64_t pointCuts=0,unresolved=0;
bool pointPalette(Bits old, Bits forbidden, std::vector<Bits>& palette, Bits& available) {
    available=0;
    for (int x=0;x<N;++x) if(!((old|forbidden)&bit(x)) && safe(old|bit(x))) available|=bit(x);
    const int room=threshold-1-size(old);
    if(room<0) throw std::runtime_error("a free 32-point extension was not excluded");
    if(size(available)<=room) {
        for(Bits scan=available;scan;) palette.push_back(bit(pop(scan)));
        return true;
    }
    std::array<Bits,N> neighbors{};
    std::vector<int> order;
    for(Bits scan=available;scan;) {
        int x=pop(scan);
        order.push_back(x);
        for(Bits later=scan;later;) {
            int y=pop(later);
            if(safe(old|bit(x)|bit(y))) {neighbors[x]|=bit(y);neighbors[y]|=bit(x);}
        }
    }
    std::sort(order.begin(),order.end(),[&](int a,int b) {
        int x=size(neighbors[a]), y=size(neighbors[b]);
        return x==y ? a<b : x>y;
    });
    palette=paint(order,neighbors,all);
    if(static_cast<int>(palette.size())<=room) return true;
    palette.assign(room,0);
    int budget=200;
    return tryColor(available,neighbors,palette,0,room,budget);
}
bool pointLeaf(Bits old, Bits forbidden, bool splitRequired) {
    std::vector<Bits> colors;
    Bits available=0;
    if(pointPalette(old,forbidden,colors,available)) {
        proof<<"P";
        for(auto c:colors) if(c) proof<<' '<<hex(c);
        proof<<'\n'; ++leaves; ++pointCuts;
        return true;
    }
    if(!splitRequired) return false;
    if(!available) throw std::runtime_error("failed empty point bound");
    const int pivot=pop(available);
    ++unresolved;
    proof<<"Q "<<pivot<<'\n';
    pointLeaf(old|bit(pivot),forbidden,true);
    pointLeaf(old,forbidden|bit(pivot),true);
    return true;
}
void search(Bits fixed,Bits occupied,Bits candidates) {
    ++nodes;
    Bits available=possible(occupied,candidates);
    int need=requiredStarts-size(fixed);
    if(size(fixed)>=5 && pointLeaf(occupied,0,need==0)) return;
    std::array<Bits,N> neighbors{};
    std::vector<int> order;
    for (Bits scan=available;scan;) {
        int x=pop(scan);
        order.push_back(x);
        for (Bits later=scan;later;) {
            int y=pop(later);
            if (safe(occupied | runs[x] | runs[y])) {
                neighbors[x]|=bit(y);
                neighbors[y]|=bit(x);
            }
        }
    }
    std::sort(order.begin(),order.end(),[&](int a,int b) {
        int x=size(neighbors[a]), y=size(neighbors[b]);
        return x==y ? a<b : x>y;
    });
    int x=-1;
    for (auto [region,threshold]:quotas) {
        int wanted=threshold-size(fixed&region);
        if(wanted<=0) continue;
        auto colors=paint(order,neighbors,region);
        if(wanted>1 && static_cast<int>(colors.size())>=wanted &&
                static_cast<int>(colors.size())<=wanted+2) {
            std::vector<Bits> tighter(wanted-1,0);
            int budget=allowance;
            if(tryColor(available&region,neighbors,tighter,0,wanted-1,budget))
                colors=std::move(tighter);
        }
        if(static_cast<int>(colors.size())<wanted) {
            ++leaves; memberships+=size(available&region);
            proof<<"L "<<size(region)<<' '<<threshold;
            for(auto c:colors) if(c) proof<<' '<<hex(c);
            proof<<'\n';
            for (auto c:colors) pairs+=size(c)*(size(c)-1)/2;
            return;
        }
        if(x<0) for(int j:order) if(region&bit(j)){x=j;break;}
    }
    if(x<0) throw std::runtime_error("uncovered");
    if (proof) proof << "B " << x << '\n';
    search(fixed|bit(x),occupied|runs[x],available&~bit(x));
    search(fixed,occupied,available&~bit(x));
}
}

int main(int argc,char **argv) {

    for (int i=0;i<N;++i) runs[i]=roll(7,i);
    if(argc!=2) {std::cerr<<"usage: seven output-tree\n";return 2;}
    proof.open(argv[1]);
    if(!proof) return 2;
    for(int k=2;k<requiredStarts;++k) quotas.push_back({bit((k-1)*101/requiredStarts+1)-1,k});
    quotas.push_back({all,requiredStarts});
    search(1,7,all^1);
    std::cout << "nodes " << nodes << " negative leaves " << leaves << " color memberships "
              << memberships << " same-color pairs " << pairs << " exceptions " << exceptions.size() << '\n';
    std::cout << "point cuts " << pointCuts << " point splits " << unresolved << "\n";
    for (auto e : exceptions) std::cout << "model " << hex(e) << '\n';
}
