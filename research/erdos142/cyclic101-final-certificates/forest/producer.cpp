// Produce binary proof trees. Every leaf colors either all 101 sites or
// the 50 nonzero squares. The Lean checker recomputes every incompatibility.
#define ERDOS142_COLOR_LIBRARY
#include "color_extensions.cpp"
#include <fstream>
#include <sstream>
#include "PackedCertificate101.hpp"

std::string hexword(Mask value) {
    std::string s;
    do { s.push_back("0123456789abcdef"[int(value&15)]);value>>=4; } while(value);
    std::reverse(s.begin(),s.end());
    return s;
}
struct Palette {
    std::array<int,P> bin{};
    int used=0;
};
struct Producer {
    Geometry& geometry;
    const Mask half;
    const int m,k;
    std::ostream& out;
    uint64_t leaves=0,local=0,branches=0;
    bool classify=false;
    uint64_t exceptions=0;
    PackedCertificate* packed=nullptr;
    using Graph=Joint::Graph;

    Palette palette(Mask vertices,const Graph&g) {
        Palette p;
        Mask remaining=vertices;
        std::array<Mask,P> colors{};
        std::array<int,P> degree{};
        for(Mask z=vertices;z;z&=z-1) degree[first(z)]=pop(vertices&g[first(z)]);
        while(remaining) {
            int chosen=-1,best=-1,tie=-1;
            for(Mask z=remaining;z;z&=z-1) {
                int x=first(z), n=pop(colors[x]);
                if(n>best||(n==best&&degree[x]>tie)) { chosen=x;best=n;tie=degree[x]; }
            }
            int c=first(universe&~colors[chosen]);
            p.bin[chosen]=c; p.used=std::max(c+1,p.used);
            remaining &= ~bit(chosen);
            for(Mask z=g[chosen]&remaining;z;z&=z-1) colors[first(z)]|=bit(c);
        }
        Palette greedy;
        for(Mask unused=vertices;unused;++greedy.used) {
            for(Mask row=unused;row;) {
                int x=first(row);greedy.bin[x]=greedy.used;
                unused&=~bit(x);row&=~(bit(x)|g[x]);
            }
        }
        return greedy.used<p.used?greedy:p;
    }
    void emit(bool narrow,Mask fixed,Mask candidates,const Palette&pal) {
        ++leaves;
        local+=narrow;
        std::array<Mask,6> planes{};
        int code=0;
        for(Mask z=fixed;z;z&=z-1,++code) {
            int x=first(z);
            for(int h=0;h<6;++h) if((code>>h)&1) planes[h]|=bit(x);
        }
        for(Mask z=candidates;z;z&=z-1) {
            int x=first(z), c=code+pal.bin[x];
            for(int h=0;h<6;++h) if((c>>h)&1) planes[h]|=bit(x);
        }
        if (packed) {packed->leaf(narrow,fixed|candidates,planes);return;}
        out << "[\"" << (narrow?'Q':'G') << "\",\"" << hexword(fixed|candidates) << "\"";
        for(Mask plane:planes) out << ",\"" << hexword(plane) << "\"";
        out << "]";
    }
    void visit(Mask fixed,Mask candidates,const Graph&g) {
        if (classify && pop(fixed) == m) {
            ++leaves;
            ++exceptions;
            if (packed) {
                packed->leaf(false, fixed, {});
                packed->tree.back()=254;
            } else out << "[\"E\",\"" << hexword(fixed) << "\"]";
            return;
        }
        Palette q=palette(candidates&half,g);
        if(pop(fixed&half)+q.used<k) {emit(true,fixed&half,candidates&half,q);return;}
        Palette all=palette(candidates,g);
        if(pop(fixed)+all.used<m) {emit(false,fixed,candidates,all);return;}
        if(pop(fixed)>=m&&pop(fixed&half)>=k) throw std::runtime_error("found counterexample");
        Mask pool=pop(fixed&half)<k ? candidates&half : candidates;
        const Palette&src=pop(fixed&half)<k ? q : all;
        if(!pool) throw std::runtime_error("empty unresolved pool");
        std::array<int,P> frequency{};
        for(Mask z=pool;z;z&=z-1) ++frequency[src.bin[first(z)]];
        int x=-1,bestSize=P+1,bestLoss=-1;
        for(Mask z=pool;z;z&=z-1) {
            int v=first(z), s=frequency[src.bin[v]], loss=pop(pool&~g[v]);
            if(s<bestSize||(s==bestSize&&loss>bestLoss)) {x=v;bestSize=s;bestLoss=loss;}
        }
        ++branches;
        if (packed) packed->tree.push_back(static_cast<unsigned char>(x));
        else out << "[" << x << ",";
        Mask next=candidates&g[x];
        Graph yes=g;
        for(Mask z=next;z;z&=z-1) {
            int y=first(z);Mask ban=0;
            for(Mask zz=fixed;zz;zz&=zz-1) ban|=geometry.completion[x][y][first(zz)];
            yes[y]&=~ban;
        }
        visit(fixed|bit(x),next,yes);
        if (!packed) out << ",";
        visit(fixed,candidates&~bit(x),g);
        if (!packed) out << "]";
    }
};

int main(int argc,char**argv) {
    bool specified=argc==7 && std::string(argv[6])=="specified";
    bool containment=specified || (argc==7 && std::string(argv[6])=="contain");
    bool packedClassification=argc==7 && std::string(argv[6])=="packed-classification";
    bool classify=packedClassification || containment || (argc==7 && std::string(argv[6])=="classify");
    bool binary=packedClassification || (argc==7 && std::string(argv[6])=="packed");
    if(argc!=6 && !classify && !binary) return 2;
    int m=std::stoi(argv[1]),k=std::stoi(argv[2]),q=std::stoi(argv[3]);
    std::ifstream input(argv[4]);
    std::ofstream output(argv[5],std::ios::binary);
    if(!input||!output||q<0||q>25||m>64||k>64) return 2;
    static Geometry geo(4);
    std::array<int,25> h{};
    Mask quarter=0,half=0;
    for(int i=0,x=1;i<25;++i,x=x*16%P) {
        h[i]=x;quarter|=bit(x);half|=bit(x)|bit(x*4%P);
    }
    Producer proof{geo,half,m,k,output};
    if(packedClassification && (m!=31 || k!=18 || q!=9)) return 2;
    if(classify && !packedClassification && (k!=1 || q<1 || q>m)) return 2;
    proof.classify=classify;
    PackedCertificate transport;
    if (binary) proof.packed=&transport;
    uint32_t w;int size;uint64_t roots=0,maxLeaves=0;
    while(input>>size>>w) {
        if(size<q) continue;
        Mask fixed=0,candidates=universe&~quarter;
        if(specified) {
            std::string word;
            if(!(input>>word) || word.empty() || word.size()>26) return 2;
            for(char c : word) {
                size_t d=std::string("0123456789abcdef").find(c);
                if(d>=16 || fixed>(universe>>4)) return 2;
                fixed=(fixed<<4)|d;
            }
            if(pop(fixed)!=size || !(fixed&half)) return 2;
        } else {
            for(int i=0;i<25;++i) if((w>>i)&1) fixed|=bit(h[i]);
        }
        if(containment) candidates=universe&~fixed;
        Joint::Graph g;
        for(int i=0;i<P;++i) g[i]=universe&~bit(i);
        for(Mask ap:geo.progressions) {
            Mask rest=ap&~fixed;
            if(!rest) return 4;
            if(pop(rest)==1) candidates &= ~rest;
            if(pop(rest)==2) { int a=first(rest),b=first(rest&~bit(a));g[a]&=~bit(b);g[b]&=~bit(a); }
        }
        auto start=proof.leaves;
        if (binary) transport.start();
        else output<<"["<<w<<",";
        proof.visit(fixed,candidates,g);
        if (binary) transport.finish(output,w);
        else output<<"]\n";
        maxLeaves=std::max(maxLeaves,proof.leaves-start);
        ++roots;
    }
    if(!roots||!output) return 5;
    std::cout<<"roots "<<roots<<" leaves "<<proof.leaves<<" square "<<proof.local
             <<" global "<<proof.leaves-proof.local-proof.exceptions<<" maximum per root "<<maxLeaves<<"\n";
    if(classify) std::cout<<"exception markers "<<proof.exceptions<<"\n";
    return 0;
}
