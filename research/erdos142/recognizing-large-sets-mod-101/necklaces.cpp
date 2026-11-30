#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
uint32_t rotate25(uint32_t x,int d){d%=25;return ((x<<d)&0x1ffffffu)|(x>>(25-d));}
int main(int argc,char**argv){
    bool print=argc>1;
    int points[25];std::array<int,101> idx;idx.fill(-1);
    int x=1;for(int i=0;i<25;i++,x=x*16%101){points[i]=x;idx[x]=i;}
    std::set<uint32_t> edges;
    for(int a:points)for(int b:points)if(a!=b){
        int c=(2*b-a+101)%101,d=(3*b-2*a+202)%101;
        if(idx[c]>=0&&idx[d]>=0){
            uint32_t mask=(1u<<idx[a])|(1u<<idx[b])|(1u<<idx[c])|(1u<<idx[d]),rep=mask;
            for(int i=1;i<25;i++)rep=std::min(rep,rotate25(mask,i));
            edges.insert(rep);
        }
    }
    std::vector<std::array<int,4>> patterns;
    for(uint32_t w:edges){
        std::array<int,4> e;int t=0;
        for(int j=0;j<25;j++)if(w&(1u<<j))e[t++]=j;
        if(t!=4)return 1;
        patterns.push_back(e);
    }
    std::array<int,26> raw{},orbits{};
    for(uint32_t w=0;w<(1u<<25);w++){
        bool valid=true;
        for(auto e:patterns){
            uint32_t hits=w;
            for(int j=1;j<4;j++)hits&=rotate25(w,(25+e[0]-e[j])%25);
            if(hits){valid=false;break;}
        }
        if(!valid)continue;
        int k=__builtin_popcount(w);raw[k]++;
        bool minimum=true;
        for(int d=1;d<25;d++)if(rotate25(w,d)<w){minimum=false;break;}
        if(minimum){orbits[k]++;if(print)std::cout<<k<<" "<<w<<"\n";}
    }
    std::cerr<<"edge classes "<<edges.size()<<"\n";
    for(int i=0;i<=25;i++)if(raw[i])std::cerr<<i<<" "<<raw[i]<<" "<<orbits[i]<<"\n";
}
