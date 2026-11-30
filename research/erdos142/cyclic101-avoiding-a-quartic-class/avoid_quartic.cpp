// A size-31 set missing 8H has at least ten sites in H, 2H or 4H.
// For each eligible complete intersection with one of the three classes,
// search the other two classes and the origin without any prescribed counts.
#define ERDOS142_COLOR_LIBRARY
#include "color_extensions.cpp"
#include <stdexcept>

struct EmptyClassSearch {
    Geometry &geometry;
    std::array<Mask,4> classes{};
    uint64_t nodes=0;
    explicit EmptyClassSearch(Geometry &g) : geometry(g) {
        for (int j=0;j<4;++j)
            for (int i=0,x=1;i<25;++i,x=x*16%P) classes[j]|=bit(x*(1<<j)%P);
    }

    Mask complete(Mask fixed, Mask available, int goal) {
        Joint::Graph graph;
        for (int i=0;i<P;++i) graph[i]=universe&~bit(i);
        for (Mask edge : geometry.progressions) {
            Mask missing=edge&~fixed;
            if (!missing) return 0;
            if (pop(missing)==1) available&=~missing;
            if (pop(missing)==2) {
                int a=first(missing), b=first(missing&(missing-1));
                graph[a]&=~bit(b);
                graph[b]&=~bit(a);
            }
        }
        Joint solver{geometry,0,0,goal};
        bool found=solver.search(fixed,available,graph);
        nodes+=solver.nodes;
        if (!found) return 0;
        Mask result=solver.witness;
        if (pop(result)!=goal || (fixed&~result) || (result&~(fixed|available)))
            throw std::runtime_error("invalid completion");
        for (Mask edge : geometry.progressions) if ((edge&result)==edge)
            throw std::runtime_error("invalid progression");
        return result;
    }
};

int main(int argc,char **argv) {
    if (argc!=5) return 2;
    int part=std::stoi(argv[2]), parts=std::stoi(argv[3]), goal=std::stoi(argv[4]);
    if (parts<1 || part<0 || part>=parts || (goal!=30 && goal!=31)) return 2;
    static Geometry g(4);
    EmptyClassSearch search(g);
    Mask domain=bit(0)|search.classes[0]|search.classes[1]|search.classes[2];
    std::ifstream input(argv[1]);
    if (!input) return 2;
    uint32_t word; int size;
    unsigned words=0; std::set<uint32_t> seen;
    while (input>>size>>word) {
        if (size<10 || int(word%parts)!=part) continue;
        if (word>=(1u<<25) || __builtin_popcount(word)!=size || !seen.insert(word).second)
            throw std::runtime_error("invalid root catalogue");
        ++words;
        for (int j=0;j<3;++j) {
            Mask fixed=0;
            for(int i=0,x=1;i<25;++i,x=x*16%P) if ((word>>i)&1) fixed|=bit(x*(1<<j)%P);
            Mask witness=search.complete(fixed,domain&~search.classes[j],goal);
            if (witness) {
                std::cout<<"solution "<<size<<" "<<word<<" "<<j;
                for (Mask s=witness;s;s&=s-1) std::cout<<' '<<first(s);
                std::cout<<'\n';
                return 0;
            }
        }
    }
    if (!input.eof() || !words) throw std::runtime_error("empty or malformed part");
    std::cout<<"part "<<part<<'/'<<parts<<" goal "<<goal<<" words "<<words
             <<" anchors "<<3*words<<" nodes "<<search.nodes<<" completions 0\n";
}
