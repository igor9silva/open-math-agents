// Enumerate the 30-site maxima outside 8H. Branch on a site or its
// exclusion. A greedy colouring bounds the number that can still be added.
#define ERDOS142_COLOR_LIBRARY
#include "color_extensions.cpp"
#include <stdexcept>

struct Maxima {
    Geometry geometry{4};
    std::array<Mask,4> cosets{};
    std::array<std::array<unsigned char,P>,25> product{};
    std::set<Mask> orbits;
    uint64_t nodes=0,occurrences=0;
    Maxima() {
        for(int i=0,h=1;i<25;++i,h=16*h%P) {
            for(int x=0;x<P;++x) product[i][x]=h*x%P;
            for(int j=0;j<4;++j) cosets[j]|=bit(h*(1<<j)%P);
        }
    }

    void record(Mask chosen) {
        if (pop(chosen)!=30 || (chosen&cosets[3])) throw std::runtime_error("invalid terminal set");
        for (Mask e:geometry.progressions)
            if ((e&chosen)==e) throw std::runtime_error("progression in terminal set");
        Mask least=chosen;
        for (const auto& map:product) {
            Mask image=0;
            for (Mask s=chosen;s;s&=s-1) image|=bit(map[first(s)]);
            least=std::min(least,image);
        }
        ++occurrences;
        if (orbits.insert(least).second) {
            std::cout<<"orbit";
            for(Mask s=least;s;s&=s-1) std::cout<<' '<<first(s);
            std::cout<<'\n';
        }
    }

    void visit(Mask chosen,Mask allowed,const Joint::Graph& graph) {
        ++nodes;
        const int need=30-pop(chosen);
        if (!need) {record(chosen);return;}
        if (pop(allowed)<need) return;
        Joint helper{geometry,0,0,0};
        auto order=helper.color(allowed,graph);
        if (order.count<need || helper.dsatur(allowed,graph,need)<need) return;
        int x=order.vertices[order.length-1];
        Mask remaining=allowed&~bit(x);
        Mask yes=remaining&graph[x];
        if (pop(yes)>=need-1) {
            Joint::Graph next=graph;
            for (Mask s=yes;s;s&=s-1) {
                int y=first(s);
                Mask banned=0;
                for (Mask z=chosen;z;z&=z-1) banned|=geometry.completion[x][y][first(z)];
                next[y]&=~banned;
            }
            visit(chosen|bit(x),yes,next);
        }
        if (pop(remaining)>=need) visit(chosen,remaining,graph);
    }

    void start(unsigned w,int anchor) {
        Mask chosen=0,allowed=universe&~(cosets[anchor]|cosets[3]);
        for(int i=0,x=1;i<25;++i,x=x*16%P)
            if ((w>>i)&1) chosen|=bit(x*(1<<anchor)%P);
        Joint::Graph graph;
        for(int x=0;x<P;++x) graph[x]=universe&~bit(x);
        for(Mask e:geometry.progressions) {
            Mask m=e&~chosen;
            if(!m) throw std::runtime_error("invalid anchor");
            if(pop(m)==1) allowed&=~m;
            if(pop(m)==2) {
                int x=first(m),y=first(m&(m-1));
                graph[x]&=~bit(y);graph[y]&=~bit(x);
            }
        }
        visit(chosen,allowed,graph);
    }
};

int main(int argc,char **argv) {
    if(argc!=4) return 2;
    int part=std::stoi(argv[2]),parts=std::stoi(argv[3]);
    if(part<0 || parts<1 || part>=parts) return 2;
    std::ifstream input(argv[1]);
    if(!input) return 2;
    static Maxima search;
    std::set<unsigned> words;
    unsigned w;int size;
    while(input>>size>>w) {
        if(size<10 || int(w%parts)!=part)continue;
        if(w>=1u<<25 || __builtin_popcount(w)!=size || !words.insert(w).second) return 2;
        for(int j=0;j<3;++j) search.start(w,j);
    }
    if(!input.eof() || words.empty()) return 2;
    std::cout<<"part "<<part<<'/'<<parts<<" words "<<words.size()<<" nodes "<<search.nodes
             <<" occurrences "<<search.occurrences<<" orbits "<<search.orbits.size()<<'\n';
}
