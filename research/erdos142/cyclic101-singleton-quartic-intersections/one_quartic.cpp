// All 31-point completions with exactly one site in 8H, for each complete
// rotation-minimal intersection of weight at least ten in H, 2H or 4H.
#define ERDOS142_COLOR_LIBRARY
#include "color_extensions.cpp"
#include <stdexcept>

struct OneSite {
    Geometry &g;
    std::array<Mask,4> classes{};
    std::set<Mask> normalized;
    uint64_t nodes=0, outputs=0, anchors=0;
    explicit OneSite(Geometry &geometry):g(geometry) {
        for(int i=0;i<4;++i)
            for(int j=0,x=1;j<25;++j,x=16*x%P) classes[i]|=bit(x*(1<<i)%P);
    }

    void emit(Mask fixed,int exceptional) {
        if(pop(fixed)!=31 || (fixed&classes[3])!=bit(exceptional)) throw std::runtime_error("wrong size or intersection");
        for(Mask e:g.progressions) if((e&fixed)==e) throw std::runtime_error("progression");
        int u=1;
        while(u<P && u*exceptional%P!=8) ++u;
        if(u==P || !(classes[0]&bit(u))) throw std::runtime_error("invalid normalizer");
        Mask standard=0;
        for(Mask s=fixed;s;s&=s-1)standard|=bit(u*first(s)%P);
        if(normalized.insert(standard).second) {
            std::cout<<"model";
            for(Mask s=standard;s;s&=s-1) std::cout<<' '<<first(s);
            std::cout<<'\n'<<std::flush;
        }
        ++outputs;
    }

    Joint::Graph extend(const Joint::Graph &graph,Mask chosen,int x,Mask available) {
        Joint::Graph next=graph;
        for(Mask s=available;s;s&=s-1) {
            int y=first(s);Mask block=0;
            for(Mask z=chosen;z;z&=z-1) block|=g.completion[x][y][first(z)];
            next[y]&=~block;
        }
        return next;
    }

    void visit(Mask fixed,Mask available,const Joint::Graph &graph,int exceptional) {
        ++nodes;
        int need=31-pop(fixed);
        if(!need) { emit(fixed,exceptional); return; }
        if(pop(available)<need) return;
        Joint helper{g,0,0,0};
        auto order=helper.color(available,graph);
        if(order.count<need || helper.dsatur(available,graph,need)<need) return;
        for(int i=order.length-1;i>=0 && order.bins[i]>=need;--i) {
            int v=order.vertices[i];
            available&=~bit(v);
            Mask remain=available&graph[v];
            if(pop(remain)<need-1) continue;
            if(need==1) emit(fixed|bit(v),exceptional);
            else visit(fixed|bit(v),remain,extend(graph,fixed,v,remain),exceptional);
        }
    }

    void start(uint32_t w,int anchor) {
        Mask fixed=0,available=universe&~classes[anchor];
        for(int i=0,x=1;i<25;++i,x=16*x%P) if((w>>i)&1) fixed|=bit(x*(1<<anchor)%P);
        Joint::Graph graph;
        for(int i=0;i<P;++i) graph[i]=universe&~bit(i);
        for(Mask edge:g.progressions) {
            Mask missing=edge&~fixed;
            if(!missing) throw std::runtime_error("ineligible anchor word");
            if(pop(missing)==1)available&=~missing;
            if(pop(missing)==2) {
                int a=first(missing),b=first(missing&(missing-1));
                graph[a]&=~bit(b);graph[b]&=~bit(a);
            }
        }
        for(Mask s=available&classes[3];s;s&=s-1) {
            ++anchors;
            int e=first(s);
            Mask remaining=available&~classes[3]&graph[e];
            if(pop(remaining)<30-pop(fixed)) continue;
            visit(fixed|bit(e),remaining,extend(graph,fixed,e,remaining),e);
        }
    }
};

int main(int argc,char**argv) {
    if(argc!=4) return 2;
    const int part=std::stoi(argv[2]),parts=std::stoi(argv[3]);
    if(part<0 || parts<1 || part>=parts) return 2;
    std::ifstream input(argv[1]); if(!input) return 2;
    static Geometry geometry(4);
    OneSite search(geometry);
    int size;uint32_t w;
    std::set<uint32_t> done;
    while(input>>size>>w) {
        if(size<10 || int(w%parts)!=part)continue;
        if(w>=(1u<<25) || __builtin_popcount(w)!=size || !done.insert(w).second) return 2;
        for(int anchor=0;anchor<3;++anchor)search.start(w,anchor);
    }
    if(!input.eof() || done.empty()) return 2;
    std::cout<<"part "<<part<<'/'<<parts<<" words "<<done.size()<<" allowed_single_sites "<<search.anchors
             <<" nodes "<<search.nodes<<" occurrences "<<search.outputs<<" fixed8_models "<<search.normalized.size()<<"\n";
}
