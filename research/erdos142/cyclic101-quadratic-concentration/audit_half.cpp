// Exhaust protection of dense square-residue seeds in Z/101Z.
// Build clauses directly from ordered four-term arithmetic progressions.
// Enumerate the two 25-site halves by a fixed-order subset search. For each
// seed, solve the remaining small hypergraph exactly by include/exclude.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>

using Wide = unsigned __int128;
using Word = uint32_t;
constexpr int prime = 101;
constexpr Word full25 = (Word{1} << 25) - 1;
constexpr Wide full101 = (Wide{1} << 101) - 1;

int size(Word w) { return __builtin_popcount(w); }
int size(Wide w) { return __builtin_popcountll(uint64_t(w)) + __builtin_popcountll(uint64_t(w >> 64)); }
int first(Wide w) { return uint64_t(w) ? __builtin_ctzll(uint64_t(w)) : 64 + __builtin_ctzll(uint64_t(w >> 64)); }
Wide element(int x) { return Wide{1} << x; }
Word column(int i) { return Word{1} << i; }
bool singleton(Wide w) { return w && !(w & (w - 1)); }
bool singleton(Word w) { return w && !(w & (w - 1)); }
Word rotate(Word w, int delta) {
    return ((w << delta) & full25) | (w >> (25 - delta));
}
Word canonical(Word w) {
    Word best = w;
    for (int d = 1; d < 25; ++d) best = std::min(best, rotate(w, d));
    return best;
}

struct Constraint { Word left, right; };
struct FiniteField {
    std::array<int,25> left{}, right{};
    std::vector<Wide> all;
    std::vector<Constraint> squareEdges;
    std::vector<Word> leftEdges;
    FiniteField() {
        std::array<int,prime> index{};
        index.fill(-1);
        for (int i = 0, x = 1; i < 25; ++i, x = (16*x)%prime) {
            left[i] = x;
            right[i] = (prime-x)%prime;
            index[left[i]] = i;
            index[right[i]] = i+25;
        }
        for (int a = 0; a < prime; ++a) {
            for (int d = 1; d <= 50; ++d) {
                Wide mask = 0;
                Word u = 0, v = 0;
                for (int j = 0; j < 4; ++j) {
                    int z = (a+j*d)%prime;
                    mask |= element(z);
                    int k = index[z];
                    if (k >= 25) v |= column(k-25);
                    else if (k >= 0) u |= column(k);
                }
                all.push_back(mask);
                if (size(u)+size(v) == 4) {
                    squareEdges.push_back({u,v});
                    if (!v) leftEdges.push_back(u);
                }
            }
        }
    }
    Wide expand(Word a, Word b) const {
        Wide s = 0;
        for (int i = 0; i < 25; ++i) {
            if (a & column(i)) s |= element(left[i]);
            if (b & column(i)) s |= element(right[i]);
        }
        return s;
    }
};

// For the additional vertices, a hyperedge is the part of an original
// progression not already in the seed. Search until the optimal size is known.
struct Extension {
    Wide possible;
    std::array<std::vector<Wide>,prime> incident;
    Wide optimum = 0;
    Extension(const FiniteField& f, Wide seed) : possible(full101 ^ seed) {
        for (Wide e : f.all) {
            Wide residual = e & ~seed;
            if (!residual) std::abort();
            if (singleton(residual)) possible &= ~residual;
        }
        for (Wide e : f.all) {
            Wide residual = e & ~seed;
            if (residual & ~possible) continue;
            for (Wide z = residual; z; z &= z-1) incident[first(z)].push_back(residual);
        }
    }
    Wide afterIncluding(int x, Wide chosen, Wide available) const {
        for (Wide e : incident[x]) {
            Wide missing=e & ~chosen;
            if (!missing) std::abort();
            if (singleton(missing)) available &= ~missing;
        }
        return available;
    }
    void maximize(Wide kept, Wide available) {
        if (size(kept) > size(optimum)) optimum = kept;
        while (size(kept)+size(available) > size(optimum)) {
            int x = first(available);
            Wide v = element(x);
            available ^= v;
            Wide chosen = kept | v;
            maximize(chosen,afterIncluding(x,chosen,available));
        }
    }
    void collect(Wide kept, Wide available, int needed, std::vector<Wide>& found) const {
        if (needed==0) { found.push_back(kept); return; }
        while (size(available)>=needed) {
            int x=first(available);
            available^=element(x);
            Wide chosen=kept|element(x);
            collect(chosen,afterIncluding(x,chosen,available),needed-1,found);
        }
    }
};

Wide squareRepresentative(Wide original) {
    Wide best=original;
    int multiplier=1;
    for (int j=1;j<50;++j) {
        multiplier=multiplier*4%prime;
        Wide copy=0;
        for (Wide z=original;z;z&=z-1) copy|=element(first(z)*multiplier%prime);
        best=std::min(best,copy);
    }
    return best;
}

struct Audit {
    const FiniteField& field;
    int required, collectAt;
    unsigned long long prefixes=0, leaves=0, orbits=0;
    std::array<unsigned long long,102> capacity{}, bySingle{}, orbitCapacity{};
    Wide maximumExample=0;
    std::array<std::vector<Word>,25> incident;
    std::set<Wide> extensions;
    Audit(const FiniteField& f, int q, int target) : field(f), required(q), collectAt(target) {}

    void leaf(Word a, Word b) {
        ++leaves;
        bool representative = true;
        if (size(a)==size(b)) {
            // Both orientations meet the larger-side convention. Compare pairs,
            // including all rotations fixing the first word.
            auto best = std::make_pair(a,b);
            for (int i=0;i<25;++i) {
                best=std::min(best,std::make_pair(rotate(a,i),rotate(b,i)));
                best=std::min(best,std::make_pair(rotate(b,i),rotate(a,i)));
            }
            representative=std::make_pair(a,b)==best;
        } else {
            for (int i=1;i<25;++i)
                if (rotate(a,i)==a && rotate(b,i)<b) representative=false;
        }
        Wide seed=field.expand(a,b);
        Extension rest(field,seed);
        bySingle[required+size(rest.possible)]++;
        rest.maximize(0,rest.possible);
        int maximum=required+size(rest.optimum);
        capacity[maximum]++;
        if (representative) { ++orbits; orbitCapacity[maximum]++; }
        if (maximum>size(maximumExample)) maximumExample=seed|rest.optimum;
        if (representative && collectAt>=required && maximum>=collectAt) {
            std::vector<Wide> found;
            rest.collect(0,rest.possible,collectAt-required,found);
            for (Wide e : found) extensions.insert(squareRepresentative(seed|e));
        }
    }
    void includeRight(Word a, Word b, Word available, int need) {
        if (need==0) { leaf(a,b); return; }
        while (size(available)>=need) {
            int x=__builtin_ctz(available);
            Word v=column(x);
            available^=v;
            Word chosen=b|v, next=available;
            for (Word e : incident[x]) {
                Word missing=e & ~chosen;
                if (!missing) std::abort();
                if (singleton(missing)) next &= ~missing;
            }
            includeRight(a,chosen,next,need-1);
        }
    }
    void run() {
        for (Word a=0;a<=full25;++a) {
            int k=size(a);
            if (2*k<required || k>required) continue;
            bool valid=true;
            for (Word e : field.leftEdges) if ((a&e)==e) { valid=false; break; }
            if (!valid || canonical(a)!=a) continue;
            ++prefixes;
            for (auto& es : incident) es.clear();
            Word possible=full25;
            for (const auto& c : field.squareEdges) {
                if ((c.left & ~a) || !c.right) continue;
                if (singleton(c.right)) possible &= ~c.right;
                else for (Word z=c.right;z;z&=z-1)
                    incident[__builtin_ctz(z)].push_back(c.right);
            }
            includeRight(a,0,possible,required-k);
        }
    }
    void report() const {
        std::cout<<"square edges "<<field.squareEdges.size()<<" quarter edges "<<field.leftEdges.size()
                 <<" required "<<required<<" prefixes "<<prefixes<<" seeds "<<leaves
                 <<" square-dilation orbits "<<orbits<<"\n";
        for (int k=required;k<=101;++k) if (capacity[k] || bySingle[k])
            std::cout<<k<<" individual "<<bySingle[k]<<" exact "<<capacity[k]<<" orbits "<<orbitCapacity[k]<<"\n";
        if (collectAt>=required) {
            std::cout<<"extension size "<<collectAt<<" square-dilation classes "<<extensions.size()<<"\n";
            for (Wide solution:extensions) {
                std::cout<<"extension";
                for (int i=0;i<prime;++i) if(solution&element(i)) std::cout<<" "<<i;
                std::cout<<"\n";
            }
        }
        std::cout<<"maximum example";
        for (int x=0;x<prime;++x) if (maximumExample&element(x)) std::cout<<" "<<x;
        std::cout<<std::endl;
    }
};
int main(int argc,char** argv) {
    if (argc==5 && std::string(argv[1])=="--quarter-optima") {
        int q=std::stoi(argv[2]), wanted=std::stoi(argv[4]);
        if(q<1 || q>25 || wanted<q || wanted>101)return 2;
        std::ifstream input(argv[3]);
        if(!input)return 2;
        FiniteField field;
        int size_; Word w;
        while(input>>size_>>w) {
            if(size_!=q)continue;
            if(size(w)!=q || w>full25)return 2;
            Wide seed=field.expand(w,0);
            Extension extension(field,seed);
            std::vector<Wide> found;
            extension.collect(0,extension.possible,wanted-q,found);
            for(Wide extra:found) {
                std::cout<<w<<" extension";
                for(int x=0;x<prime;++x)if((seed|extra)&element(x))std::cout<<" "<<x;
                std::cout<<"\n";
            }
        }
        return input.eof()?0:2;
    }
    if (argc==4 && std::string(argv[1])=="--quarter") {
        const int q=std::stoi(argv[2]);
        if(q<1 || q>25)return 2;
        std::ifstream input(argv[3]);
        if(!input)return 2;
        const FiniteField field;
        int size_; Word w; unsigned long long roots=0;
        while(input>>size_>>w) {
            if(size_!=q)continue;
            Wide seed=field.expand(w,0);
            Extension ext(field,seed);
            ext.maximize(0,ext.possible);
            std::cout<<w<<" capacity "<<q+size(ext.optimum)<<" witness";
            for(int x=0;x<prime;++x)if((seed|ext.optimum)&element(x))std::cout<<" "<<x;
            std::cout<<"\n";++roots;
        }
        return roots&&input.eof()?0:2;
    }
    if (argc!=2 && argc!=3) return 2;
    if (std::string(argv[1])=="--quarter15") {
        const FiniteField field;
        for (Word w : {1829327u,3353535u,3930521u,5603123u,5733171u,6711159u}) {
            Wide seed=field.expand(w,0);
            Extension ext(field,seed);
            ext.maximize(0,ext.possible);
            std::cout<<w<<" capacity "<<15+size(ext.optimum)<<" witness";
            for(int x=0;x<prime;++x)if((seed|ext.optimum)&element(x))std::cout<<" "<<x;
            std::cout<<std::endl;
        }
        return 0;
    }
    int q=std::stoi(argv[1]);
    if(q<1 || q>50) return 2;
    FiniteField field;
    Audit task{field,q,argc==3?std::stoi(argv[2]):-1};
    task.run();
    task.report();
}
