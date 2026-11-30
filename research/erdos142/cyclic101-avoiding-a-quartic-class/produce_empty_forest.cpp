// Stream reproducible, full-field colour certificates for an entire list of anchors.
#define main archived_producer_main
#include "producer.cpp"
#undef main

struct EmptyGeometry {
    Geometry geometry{4};
    std::array<Mask,4> cosets{};
    EmptyGeometry() {
        for (int j=0;j<4;++j)
            for (int i=0,x=1;i<25;++i,x=x*16%P) cosets[j]|=bit((1<<j)*x%P);
    }

    uint64_t certificate(unsigned word,int anchor,std::ostream& out) {
        Mask fixed=0;
        for (int i=0,x=1;i<25;++i,x=x*16%P)
            if ((word>>i)&1) fixed|=bit((1<<anchor)*x%P);
        Mask candidates=universe&~(cosets[3]|cosets[anchor]);
        Joint::Graph graph;
        for (int x=0;x<P;++x) graph[x]=universe&~bit(x);
        for (Mask edge : geometry.progressions) {
            Mask missing=edge&~fixed;
            if (!missing) throw std::runtime_error("invalid word containing a progression");
            if (pop(missing)==1) candidates&=~missing;
            if (pop(missing)==2) {
                int a=first(missing),b=first(missing&(missing-1));
                graph[a]&=~bit(b);
                graph[b]&=~bit(a);
            }
        }
        PackedCertificate packed;
        Producer prover{geometry,0,31,0,out};
        prover.packed=&packed;
        packed.start();
        prover.visit(fixed,candidates,graph);
        packed.finish(out,word);
        if (!out) throw std::runtime_error("failed to write proof");
        return prover.leaves;
    }
};

int main(int argc,char **argv) {
    if (argc!=6) return 2;
    const int anchor=std::stoi(argv[1]),part=std::stoi(argv[2]),parts=std::stoi(argv[3]);
    if (anchor<0 || anchor>=3 || part<0 || parts<1 || part>=parts) return 2;
    std::ifstream roots(argv[4]);
    std::ofstream out(argv[5],std::ios::binary);
    if (!roots || !out) throw std::runtime_error("cannot open input or output");
    static EmptyGeometry world;
    uint64_t leaves=0;
    std::set<unsigned> seen;
    unsigned word;
    int weight;
    while (roots>>weight>>word) {
        if (weight<10 || word%parts!=static_cast<unsigned>(part)) continue;
        if (word>=(1u<<25) || __builtin_popcount(word)!=weight || !seen.insert(word).second)
            throw std::runtime_error("invalid or duplicate word");
        leaves+=world.certificate(word,anchor,out);
    }
    out.close();
    if (!out || !roots.eof() || seen.empty()) throw std::runtime_error("incomplete certificate stream");
    std::cerr<<"anchor "<<anchor<<" part "<<part<<"/"<<parts<<" roots "<<seen.size()<<" leaves "<<leaves<<"\n";
    return 0;
}
