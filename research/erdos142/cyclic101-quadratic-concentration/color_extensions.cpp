// Independent branch-and-color audit of square-residue seeds modulo 101.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>
using Mask=__uint128_t;
constexpr int P=101;
constexpr Mask universe=(Mask{1}<<P)-1;
Mask bit(int i){return Mask{1}<<i;}
int pop(Mask x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
int first(Mask x){return uint64_t(x) ? __builtin_ctzll(uint64_t(x)) : 64+__builtin_ctzll(uint64_t(x>>64));}
struct Geometry {
    std::vector<Mask> progressions,windows;
    std::vector<int> incident[P];
    Mask completion[P][P][P]{};
    explicit Geometry(int width){
        for(int d=1;d<=50;d++)for(int a=0;a<P;a++){
            Mask run=0,win=0;
            std::array<int,4> points{};
            for(int i=0;i<width;i++){
                int x=(a+i*d)%P; win|=bit(x);
                if(i<4){run|=bit(x);points[i]=x;}
            }
            progressions.push_back(run); windows.push_back(win);
            for(int k=0;k<4;k++){
                std::array<int,3> other{};
                int n=0;for(int x:points)if(x!=points[k])other[n++]=x;
                std::sort(other.begin(),other.end());
                do {completion[other[0]][other[1]][other[2]]|=bit(points[k]);}
                while(std::next_permutation(other.begin(),other.end()));
            }
        }
        for(size_t i=0;i<windows.size();i++)for(Mask x=windows[i];x;x&=x-1)incident[first(x)].push_back(i);
    }
};

struct Joint {
    Geometry&g;
    Mask local;
    int k,m;
    using Graph=std::array<Mask,P>;
    uint64_t nodes=0, localStop=0,globalStop=0,round=0;
    Mask witness=0;
    struct Coloring {std::array<int,P> vertices,bins;int length=0,count=0;};
    Coloring color(Mask avail,const Graph&G){
        Coloring a;
        for(Mask unused=avail;unused;){
            ++a.count;
            for(Mask row=unused;row;){
                int i=first(row);a.vertices[a.length]=i;a.bins[a.length++]=a.count;
                unused&=~bit(i);row&=~(bit(i)|G[i]);
            }
        }
        return a;
    }
    int dsatur(Mask avail,const Graph&G,int limit){
        Mask remaining=avail;
        std::array<Mask,P> colors{};
        std::array<int,P> degree{};
        for(Mask vs=avail;vs;vs&=vs-1){
            int v=first(vs);degree[v]=pop(avail&G[v]);
        }
        int count=0;
        while(remaining){
            int chosen=-1,best=-1,bestdeg=-1;
            for(Mask vs=remaining;vs;vs&=vs-1){
                int v=first(vs),s=pop(colors[v]);
                if(s>best||(s==best&&degree[v]>bestdeg)){
                    chosen=v;best=s;bestdeg=degree[v];
                }
            }
            int v=chosen;remaining&=~bit(v);
            int c=first(universe&~colors[v]);
            count=std::max(count,c+1);
            if(count>=limit)return count;
            for(Mask vs=G[v]&remaining;vs;vs&=vs-1){
                int u=first(vs);colors[u]|=bit(c);
            }
        }
        return count;
    }
    bool search(Mask S,Mask all,const Graph&G){
        nodes++;
        int need=m-pop(S),localNeed=k-pop(S&local);
        if(need<=0&&localNeed<=0){witness=S;return true;}
        if(pop(all)<need){globalStop++;return false;}
        if(pop(all&local)<localNeed){localStop++;return false;}
        Coloring A=color(all,G);
        if(A.count<need||dsatur(all,G,need)<need){globalStop++;return false;}
        if(localNeed>0){
            A=color(all&local,G);
            if(A.count<localNeed||dsatur(all&local,G,localNeed)<localNeed){localStop++;return false;}
            need=localNeed;
        }else round++;
        for(int j=A.length-1;j>=0&&A.bins[j]>=need;j--){
            int x=A.vertices[j];all&=~bit(x);
            Mask next=all&G[x];if(pop(next)<m-pop(S)-1)continue;
            Graph H=G;
            for(Mask z=next;z;z&=z-1){
                int i=first(z);Mask ban=0;
                for(Mask y=S;y;y&=y-1)ban|=g.completion[x][i][first(y)];
                H[i]&=~ban;
            }
            if(search(S|bit(x),next,H))return true;
        }
        return false;
    }
};

#include <fstream>

struct ExactHalf {
    Geometry& geometry;
    Mask quarter, half;
    unsigned long long count=0, nodes=0;
    std::array<unsigned long long,102> singles{}, outside{}, colored{};
    int target, upper=101;
    unsigned long long additional=0;
    using Graph=Joint::Graph;
    void visit(Mask seed, Mask available, Mask eligible, const Graph& graph) {
        nodes++;
        int left=target-pop(seed);
        if(left==0){
            count++;
            singles[target+pop(available)]++;
            outside[target+pop(available&~half)]++;
            Joint aux{geometry,half,target,target};
            int bound=target+aux.dsatur(available,graph,102);
            colored[bound]++;
            if(bound>upper){
                ++additional;
                Joint finish{geometry,0,0,upper+1};
                if(finish.search(seed,available,graph)) {
                    std::cerr<<"Extension exceeding the proposed bound "<<upper<<"\n";
                    std::exit(3);
                }
            }
            return;
        }
        Joint aux{geometry,half,target,target};
        auto colors=aux.color(eligible,graph);
        for(int i=colors.length-1;i>=0&&colors.bins[i]>=left;i--){
            int v=colors.vertices[i];eligible&=~bit(v);
            Mask next=available&graph[v];
            Mask nextEligible=eligible&next;
            if(pop(nextEligible)<left-1)continue;
            Graph nextGraph=graph;
            for(Mask vv=next;vv;vv&=vv-1){
                int x=first(vv); Mask forbidden=0;
                for(Mask zz=seed;zz;zz&=zz-1)forbidden|=geometry.completion[x][v][first(zz)];
                nextGraph[x]&=~forbidden;
            }
            visit(seed|bit(v),next,nextEligible,nextGraph);
        }
    }
};
#ifndef ERDOS142_COLOR_LIBRARY
int main(int argc,char**argv){
    if(argc<4)return 2;
    static Geometry geom(4);
    int q=std::stoi(argv[1]),minimum=std::stoi(argv[2]);
    std::array<int,25> H;Mask hm=0,other=0;
    for(int i=0,x=1;i<25;i++,x=x*16%P){H[i]=x;hm|=bit(x);other|=bit(4*x%P);}
    std::ifstream input(argv[3]);
    if(!input)return 2;
    ExactHalf solver{geom,hm,hm|other};solver.target=q;
    if(argc>=5)solver.upper=std::stoi(argv[4]);
    uint32_t word;int k;
    while(input>>k>>word){
        if(k<minimum||k>q)continue;
        Mask S=0;for(int i=0;i<25;i++)if((word>>i)&1u)S|=bit(H[i]);
        Mask available=universe&~S;
        ExactHalf::Graph graph;for(int i=0;i<P;i++)graph[i]=universe&~bit(i);
        for(Mask ap:geom.progressions){
            Mask rem=ap&~S;
            if(!rem)return 4;
            if(pop(rem)==1)available&=~rem;
            if(pop(rem)==2){
                int i=first(rem),j=first(rem&~bit(i));
                graph[i]&=~bit(j);graph[j]&=~bit(i);
            }
        }
        solver.visit(S,available,available&other,graph);
    }
    std::cout<<"size "<<q<<" roots on the larger side, completions "<<solver.count<<" nodes "<<solver.nodes<<"\n";
    for(int i=q;i<102;i++)if(solver.singles[i]||solver.outside[i]||solver.colored[i])
        std::cout<<i<<" all "<<solver.singles[i]<<" outside "<<solver.outside[i]<<" colored "<<solver.colored[i]<<"\n";
    if(argc>=5)std::cout<<"verified upper "<<solver.upper<<" additional searches "<<solver.additional<<"\n";
}
#endif
