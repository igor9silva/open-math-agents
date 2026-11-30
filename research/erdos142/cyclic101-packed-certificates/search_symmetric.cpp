// Exhaust eight orbits of multiplication by 10, which has order four.
// Any admissible eight-orbit choice can be dilated to contain the orbit of 1.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
using Mask=unsigned __int128;
using Row=std::array<Mask,4>;
int pop(Mask a) {
    return __builtin_popcountll(static_cast<unsigned long long>(a))+
           __builtin_popcountll(static_cast<unsigned long long>(a>>64));
}
int main() {
    std::array<Mask,25> orbits{};
    std::array<int,26> centers{};
    Mask used=1;
    int length=0;
    for(int a=1;a<101;a++) if(!(used&(Mask(1)<<a))) {
        centers[length+1]=a;
        for(int i=0,v=a;i<4;i++,v=v*10%101) orbits[length]|=Mask(1)<<v;
        used|=orbits[length++];
    }
    if(length!=25||pop(used)!=101) return 2;
    std::array<Row,26> rows{};
    for(int j=0;j<26;j++) for(int side=0;side<4;side++) {
        for(int i=0,v=1<<side;i<25;i++,v=v*16%101) rows[j][side]|=Mask(1)<<((centers[j]+v)%101);
    }
    std::array<int,24> choose{};
    std::fill(choose.end()-7,choose.end(),1);
    int best=std::numeric_limits<int>::max();
    uint64_t tested=0,good=0;
    Mask witness=0;
    do {
        Mask a=orbits[0];
        for(int j=0;j<24;j++) if(choose[j]) a|=orbits[j+1];
        int peak=0,max_quarter=0,centers19=0;
        for(int j=0;j<26;j++) {
            std::array<int,4> h{};
            for(int side=0;side<4;side++) h[side]=pop(a&rows[j][side]);
            int q0=h[0]+h[2],q1=h[1]+h[3];
            peak=std::max({peak,q0,q1});
            if(peak>19) break;
            if(q0>=19) max_quarter=std::max({max_quarter,h[0],h[2]});
            if(q1>=19) max_quarter=std::max({max_quarter,h[1],h[3]});
            if(std::max(q0,q1)>=19) centers19+=(j?4:1);
        }
        ++tested;
        if(peak<=19) {
            ++good;
            int rank=1000*max_quarter+centers19;
            if(rank<best) { best=rank;witness=a; }
        }
    } while(std::next_permutation(choose.begin(),choose.end()));
    std::cout<<"Tested "<<tested<<", maximum at most 19 in "<<good<<" choices\n";
    if(!witness) return 0;
    std::cout<<"Largest quarter at a dense center "<<best/1000<<", dense centers "<<best%1000<<"\n";
    for(int x=0;x<101;x++) if(witness&(Mask(1)<<x)) std::cout<<x<<' ';
    std::cout<<"\n";
}
