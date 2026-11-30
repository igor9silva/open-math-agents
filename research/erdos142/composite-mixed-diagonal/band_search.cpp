// Certify a finite mixed number by extending a singleton block one row at
// a time. Each rejected choice misses a progression wholly in the current
// interval of completed rows. Coordinates start at one.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <vector>

using Bits=std::uint64_t;
struct Boundary { int other; int id; Bits options; };

class BandSearch {
    int p, n, R, A;
    bool enumerate;
    std::set<std::vector<Bits>> solutions;
    std::vector<std::vector<Boundary>> ending, starting;
    std::vector<std::vector<int>> through;
    std::vector<int> hits;
    std::vector<Bits> rows;
    std::vector<int> seeds;
    std::uint64_t nodes=0, seedCount=0;
    static int pop(Bits mask) { return __builtin_popcountll(mask); }
    static int low(Bits mask) { return __builtin_ctzll(mask); }
    static Bits one(int i) { return Bits(1)<<i; }
    void update(int row, Bits mask, int sign) {
        while(mask) {
            int j=low(mask); mask&=mask-1;
            for (int id : through[row*p+1+j]) hits[id]+=sign;
        }
    }
    bool extend(int lo, int hi, int extra) {
        ++nodes;
        if (lo==0 && hi==R) {
            if (!enumerate) return true;
            solutions.insert(rows);
            return false;
        }
        // Keep both advancing ends close to the initial block.
        bool right=hi<R && (lo==0 || R-hi>=lo);
        int r=right ? hi+1 : lo-1;
        int left=std::min(lo,r), last=std::max(hi,r);
        int width=r==R ? n-R*p : p;
        int base=width==p ? 1 : 0;
        int cap=std::min(width,base+extra);
        Bits full=one(width)-1, single=full;
        std::vector<Bits> demand;
        Bits used=0;
        int packing=0;
        const auto& list=right ? ending[r] : starting[r];
        for(const auto& e:list) {
            if (e.other<left || e.other>last || hits[e.id]) continue;
            Bits m=e.options;
            single &= m;
            if(!(m&used)) {
                ++packing; used|=m;
                if(packing>cap) return false;
            }
            bool dominated=false;
            for(Bits f:demand) if ((f&m)==f) { dominated=true; break; }
            if (!dominated) demand.push_back(m);
        }
        auto child=[&](Bits chosen) {
            rows[r]=chosen;
            update(r,chosen,1);
            bool solved=extend(left,last,extra+base-pop(chosen));
            if(solved) return true;
            update(r,chosen,-1); rows[r]=0;
            return false;
        };
        if(base==0 && demand.empty() && child(0)) return true;
        if(cap>=1) for(Bits m=single;m;m&=m-1) if(child(m&-m)) return true;
        if(cap>=2) for(int i=0;i<width;++i) {
            Bits available=full & ~((one(i+1))-1);
            for(Bits f:demand) if(!(f&one(i))) available &= f;
            for(Bits m=available;m;m&=m-1) if(child(one(i)|(m&-m))) return true;
        }
        if(cap>=3) for(int i=0;i<width;++i) for(int j=i+1;j<width;++j) {
            Bits pair=one(i)|one(j), available=full & ~(one(j+1)-1);
            for(Bits f:demand) if(!(f&pair)) available &= f;
            for(Bits m=available;m;m&=m-1) if(child(pair|(m&-m))) return true;
        }
        return false;
    }
    bool initial(int start) {
        int i=seeds.size();
        if(i==A) {
            // Check every progression inside the seed, including those crossing rows.
            for(int r=start;r<start+A;++r) for(const auto& e:ending[r])
                if(e.other>=start && !hits[e.id]) return false;
            ++seedCount;
            return extend(start,start+A-1,2);
        }
        int limit=i ? seeds.back() : p;
        for(int c=1;c<=limit;++c) {
            bool legal=true;
            for(int k=1;k<=i && legal;++k) {
                int drop=seeds[i-k]-c;
                if(drop%k) { legal=false; break; }
                for(int d=k+1;d<=A;++d)
                    if((k*p-drop)%d==0) { legal=false; break; }
            }
            if(!legal) continue;
            seeds.push_back(c);
            rows[start+i]=one(c-1); update(start+i,one(c-1),1);
            if(initial(start)) return true;
            update(start+i,one(c-1),-1); rows[start+i]=0; seeds.pop_back();
        }
        return false;
    }
public:
    BandSearch(int length,int offset,bool enumerateAll) : p(length), n(p*(p-3)+offset), R(p-3), A(R/3), enumerate(enumerateAll),
      ending(R+1),starting(R+1),through(n+1),rows(R+1) {
        for(int d=1;(p-1)*d<n;++d) for(int a=1;a+(p-1)*d<=n;++a) {
            int first=(a-1)/p,last=(a+(p-1)*d-1)/p,id=hits.size();
            Bits leading=0, trailing=0;
            for(int t=0;t<p;++t) {
                int x=a+t*d,r=(x-1)/p;
                if(r==first) leading|=one((x-1)%p);
                if(r==last) trailing|=one((x-1)%p);
                through[x].push_back(id);
            }
            hits.push_back(0);
            ending[last].push_back({first,id,trailing});
            starting[first].push_back({last,id,leading});
        }
        auto cmp=[](const Boundary& a,const Boundary& b){return pop(a.options)<pop(b.options);};
        for(auto& list:ending) std::sort(list.begin(),list.end(),cmp);
        for(auto& list:starting) std::sort(list.begin(),list.end(),cmp);
    }
    bool solve() {
        for(int k=0;k<3;++k) if(initial(k*A)) return true;
        return false;
    }
    void result(bool found) const {
        if (enumerate) {
            for (const auto& rowMasks:solutions) {
                std::cout << "witness";
                for (int i=0;i<=R;++i) for (int j=0;j<p;++j) {
                    if (rowMasks[i]&one(j)) std::cout << " " << i*p+j+1;
                }
                std::cout << "\n";
            }
            return;
        }
        std::cout << (found?"found ":"exhausted ") << p << " seeds " << seedCount << " states " << nodes << "\n";
        if(found) for(int i=0;i<=R;++i) for(int j=0;j<p;++j) if(rows[i]&one(j))
            std::cout << i*p+j+1 << " ";
    }
};
// The progression length is prime+2. Offsets four and five in the
// final partial row give the two sides of the proposed threshold.
int main(int argc,char** argv) {
    if(argc!=3 && argc!=4) return 2;
    bool enumerate=argc==4;
    if(enumerate && std::string(argv[3])!="all") return 2;
    int prime=std::atoi(argv[1]), tail=std::atoi(argv[2]);
    if(prime<7 || prime>59 || (tail!=4 && tail!=5)) return 2;
    for(int d=2;d*d<=prime;++d) if(prime%d==0) return 2;
    BandSearch solver(prime+2,tail,enumerate);
    bool found=solver.solve();solver.result(found);
}
