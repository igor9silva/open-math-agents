// Exhaust the normalized quartic occupancies 9,9,9,4 at a centre outside A.
// Each translated fourth-power class has the additional upper bound given on
// the command line. Roots specify the complete intersection with the first class.
#define ERDOS142_COLOR_LIBRARY
#include "color_extensions.cpp"
#include <stdexcept>

struct Search {
    Geometry &geometry;
    std::array<Mask,4> classes{};
    std::array<std::vector<Mask>,P> through;
    std::vector<Mask> blocks;
    std::array<int,4> quota{9,9,9,4};
    int cap;
    uint64_t nodes=0,solutions=0,limited=0;
    Mask witness=0;
    std::ostream* output=nullptr;
    uint32_t currentWord=0;

    explicit Search(Geometry &g,int upper) : geometry(g),cap(upper) {
        for(int j=0;j<4;++j) {
            for(int i=0,x=1;i<25;++i,x=x*16%P) classes[j]|=bit((x*(1<<j))%P);
            for(int center=0;center<P;++center) {
                Mask block=0;
                for(Mask s=classes[j];s;s&=s-1) block|=bit((center+first(s))%P);
                blocks.push_back(block);
                for(Mask s=block;s;s&=s-1) through[first(s)].push_back(block);
            }
        }
        if(blocks.size()!=404 || std::set<Mask>(blocks.begin(),blocks.end()).size()!=404)
            throw std::runtime_error("wrong translated quartic classes");
        for(auto &s:through) if(s.size()!=100) throw std::runtime_error("invalid incidence degrees");
    }

    bool restrict_blocks(const std::vector<Mask>& family,Mask fixed,Mask &pool) {
        if(cap==25) return true;
        for(Mask block:family) {
            int used=pop(block&fixed);
            if(used>cap) {++limited;return false;}
            if(used==cap) pool&=~block;
        }
        return true;
    }

    void visit(Mask fixed,Mask pool,const Joint::Graph &graph) {
        ++nodes;
        int target=-1, leastSlack=P+1, targetNeed=0;
        Joint::Coloring choices{};
        Joint helper{geometry,0,0,0};
        for(int j=0;j<4;++j) {
            int need=quota[j]-pop(fixed&classes[j]);
            if(need<0) return;
            if(need==0) {pool&=~classes[j];continue;}
            Mask available=pool&classes[j];
            if(pop(available)<need) return;
            auto colors=helper.color(available,graph);
            if(colors.count<need) return;
            int slack=colors.count-need;
            if(slack<leastSlack || (slack==leastSlack && need>targetNeed)) {
                target=j;leastSlack=slack;targetNeed=need;choices=colors;
            }
        }
        if(target<0) {
            ++solutions;witness=fixed;
            if(output) {
                *output<<"solution "<<currentWord;
                for(Mask s=fixed;s;s&=s-1) *output<<' '<<first(s);
                *output<<'\n'<<std::flush;
            }
            return;
        }
        for(int k=choices.length-1;k>=0 && choices.bins[k]>=targetNeed;--k) {
            int v=choices.vertices[k];
            pool&=~bit(v);
            Mask child=pool&graph[v], marked=fixed|bit(v);
            if(!restrict_blocks(through[v],marked,child)) continue;
            if(pop(child&classes[target])<targetNeed-1) continue;
            Joint::Graph next=graph;
            for(Mask s=child;s;s&=s-1) {
                int y=first(s);Mask exclude=0;
                for(Mask x=fixed;x;x&=x-1) exclude|=geometry.completion[v][y][first(x)];
                next[y]&=~exclude;
            }
            visit(marked,child,next);
        }
    }

    void start(Mask fixed,Mask permitted) {
        if((fixed&~permitted) || (permitted&bit(0))) throw std::runtime_error("invalid root domain");
        Mask pool=permitted&~fixed;
        Joint::Graph graph;
        for(int i=0;i<P;++i) graph[i]=universe&~bit(i);
        for(Mask ap:geometry.progressions) {
            Mask missing=ap&~fixed;
            if(!missing) return;
            if(pop(missing)==1) pool&=~missing;
            if(pop(missing)==2) {
                int a=first(missing),b=first(missing&(missing-1));
                graph[a]&=~bit(b);graph[b]&=~bit(a);
            }
        }
        if(restrict_blocks(blocks,fixed,pool)) visit(fixed,pool,graph);
    }
};

static void control(Geometry &g,int cap) {
    Search trial(g,cap);
    trial.quota={2,1,1,1};
    Mask domain=0;
    for(int j=0;j<4;++j) {
        Mask cls=trial.classes[j];
        for(int k=0;k<3;++k,cls&=cls-1) domain|=bit(first(cls));
    }
    uint64_t expected=0;
    for(Mask s=domain;s;s=(s-1)&domain) {
        bool ok=true;
        for(int j=0;j<4;++j) ok&=pop(s&trial.classes[j])==trial.quota[j];
        if(!ok) continue;
        for(Mask ap:g.progressions) if((s&ap)==ap) {ok=false;break;}
        for(Mask block:trial.blocks) if(pop(s&block)>cap) {ok=false;break;}
        if(ok) ++expected;
    }
    trial.start(0,domain);
    if(expected!=trial.solutions) throw std::runtime_error("direct enumeration disagrees with search");
    std::cerr<<"control cap "<<cap<<": "<<expected<<" solutions\n";
}

int main(int argc,char **argv) {
    if(argc<4 || argc>5) return 2;
    int part=std::stoi(argv[2]),parts=std::stoi(argv[3]);
    int cap=argc==5?std::stoi(argv[4]):9;
    if(parts<=0 || part<0 || part>=parts || cap<1 || cap>25) return 2;
    static Geometry geometry(4);
    control(geometry,2);control(geometry,3);control(geometry,5);
    Search search(geometry,cap);
    search.output=&std::cout;
    std::ifstream input(argv[1]);
    if(!input) return 2;
    uint32_t word;int count;
    std::set<uint32_t> seen;
    while(input>>count>>word) {
        if(count!=9 || int(word%parts)!=part) continue;
        if(!seen.insert(word).second || __builtin_popcount(word)!=9 || word>>25)
            throw std::runtime_error("bad root word");
        Mask seed=0;
        for(int i=0,x=1;i<25;++i,x=x*16%P) if((word>>i)&1u) seed|=bit(x);
        search.currentWord=word;
        search.start(seed,(universe&~(bit(0)|search.classes[0]))|seed);
        if(seen.size()%1000==0)
            std::cerr<<seen.size()<<" roots, "<<search.nodes<<" nodes, "<<search.solutions<<" solutions\n";
    }
    if(!input.eof() || seen.empty()) throw std::runtime_error("empty or malformed input");
    std::cout<<"part "<<part<<"/"<<parts<<" cap "<<cap<<" roots "<<seen.size()<<" nodes "<<search.nodes
             <<" solutions "<<search.solutions<<" cap_overflows "<<search.limited<<"\n";
    if(search.witness) {
        std::cout<<"witness";
        for(Mask s=search.witness;s;s&=s-1) std::cout<<' '<<first(s);
        std::cout<<"\n";
    }
}
