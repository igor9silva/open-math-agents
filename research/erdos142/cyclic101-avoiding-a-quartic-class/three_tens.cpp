// Enumerate {0} plus ten sites in each of three quartic cosets, missing the fourth.
// Multiplying by a fourth power rotates the first ten sites without moving the centre.
#define main nine_site_program
#include "three_quarters.cpp"
#undef main

static void start_with_centre(Search &search, Mask fixed, Mask available) {
    Joint::Graph graph;
    for (int i=0; i<P; ++i) graph[i]=universe&~bit(i);
    for (Mask edge : search.geometry.progressions) {
        Mask missing = edge&~fixed;
        if (!missing) return;
        if (pop(missing)==1) available &= ~missing;
        if (pop(missing)==2) {
            int a=first(missing), b=first(missing&(missing-1));
            graph[a] &= ~bit(b);
            graph[b] &= ~bit(a);
        }
    }
    search.visit(fixed,available,graph);
}

static void positive_control(Geometry &g) {
    Search test(g,25);
    test.quota={2,2,1,0};
    Mask domain=0;
    for (int i=0; i<3; ++i) {
        Mask available=test.classes[i];
        for (int j=0; j<4; ++j, available&=available-1) domain |= bit(first(available));
    }
    unsigned expected=0;
    for (Mask s=domain; s; s=(s-1)&domain) {
        bool keep=true;
        for (int i=0; i<4; ++i) keep &= pop(s&test.classes[i])==test.quota[i];
        if (!keep) continue;
        for (Mask e : g.progressions) {
            if ((e&(s|bit(0)))==e) { keep=false; break; }
        }
        if (keep) ++expected;
    }
    start_with_centre(test,bit(0),domain);
    if (!expected || test.solutions!=expected) throw std::runtime_error("positive control");
    std::cerr<<"small-domain control "<<expected<<" solutions\n";
}

int main(int argc, char **argv) {
    if (argc!=3) return 2;
    int part=std::stoi(argv[1]), parts=std::stoi(argv[2]);
    if (part<0 || parts<1 || part>=parts) return 2;
    static Geometry g(4);
    positive_control(g);
    Search search(g,25);
    search.quota={10,10,10,0};
    search.output=&std::cout;
    uint64_t roots=0, free_roots=0;
    const uint32_t end=1u<<25, full=end-1;
    std::vector<Mask> root_edges;
    for (Mask e : g.progressions)
        if ((e&~(search.classes[0]|bit(0)))==0) root_edges.push_back(e);
    for (uint32_t w=(1u<<10)-1; w<end;) {
        uint32_t v=w&-w, next=v+w;
        uint32_t following=next|(((next^w)>>2)/v);
        bool minimal=true;
        for (int k=1; k<25 && minimal; ++k)
            minimal = w<=(((w<<k)&full)|(w>>(25-k)));
        if (minimal && int(w%parts)==part) {
            ++roots;
            Mask seed=bit(0);
            for (int i=0,x=1; i<25; ++i,x=x*16%P) if ((w>>i)&1) seed|=bit(x);
            bool eligible=true;
            for (Mask e : root_edges) if ((e&seed)==e) {eligible=false;break;}
            if (eligible) {
                ++free_roots;
                search.currentWord=w;
                start_with_centre(search,seed,search.classes[1]|search.classes[2]);
            }
        }
        w=following;
    }
    std::cout<<"part "<<part<<'/'<<parts<<" roots "<<roots<<" free "<<free_roots
             <<" nodes "<<search.nodes<<" completions "<<search.solutions<<"\n";
}
