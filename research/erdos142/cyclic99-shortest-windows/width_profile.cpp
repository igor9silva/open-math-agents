// Compute maximum sizes in successive cyclic windows. A strict increase at
// width w forces both endpoints. All proper subinterval capacities needed by
// the recursion have already been proved by the preceding searches.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Word=unsigned __int128;
constexpr Word bit(int x) { return Word(1)<<x; }
int first(Word x) {
    auto lo=static_cast<uint64_t>(x);
    return lo?__builtin_ctzll(lo):64+__builtin_ctzll(static_cast<uint64_t>(x>>64));
}
int pop(Word x) {
    return __builtin_popcountll(static_cast<uint64_t>(x))+__builtin_popcountll(static_cast<uint64_t>(x>>64));
}
std::string decimal(Word x) {
    std::string s;
    do { s+=char('0'+x%10);x/=10; } while(x);
    std::reverse(s.begin(),s.end());
    return s;
}
Word number(const std::string &text) {
    Word w=0;
    for(char c:text) {
        if(c<'0' || c>'9') throw std::invalid_argument("invalid word");
        w=w*10+(c-'0');
    }
    return w;
}

struct Problem {
    const int modulus, limit;
    std::set<Word> edges;
    std::vector<std::vector<std::pair<Word,Word>>> forcing;
    std::array<unsigned char,65536> local{};
    std::vector<int> cap,minwidth,points;
    Word solution=0;
    std::uint64_t nodes=0,solutions=0;
    bool list_all=false;
    int width=0, target=0;

    Problem(int m,int w):modulus(m),limit(w),forcing(w),cap(w+1),minwidth(w+1),points(w+1) {
        std::vector<std::map<Word,Word>> grouped(w);
        for(int a=0;a<m;++a) for(int d=1;d<m;++d) {
            Word e=0;
            for(int j=0;j<4;++j) e|=bit((a+j*d)%m);
            if(!(e>>w)) edges.insert(e);
        }
        for(Word e:edges) for(Word xs=e;xs;xs&=xs-1) {
            int x=first(xs);
            for(Word ys=e^bit(x);ys;ys&=ys-1) {
                int y=first(ys);
                grouped[x][e^bit(x)^bit(y)]|=bit(y);
            }
        }
        for(int x=0;x<w;++x) forcing[x].assign(grouped[x].begin(),grouped[x].end());
        std::vector<unsigned> small;
        for(Word e:edges) if(!(e>>16)) small.push_back(static_cast<unsigned>(e));
        for(unsigned s=1;s<local.size();++s) {
            auto conflict=std::find_if(small.begin(),small.end(),[&](unsigned e){return (s&e)==e;});
            if(conflict==small.end()) local[s]=__builtin_popcount(s);
            else for(unsigned e=*conflict;e;e&=e-1)
                local[s]=std::max(local[s],local[s^(e&-e)]);
        }
    }

    Word available_after(Word chosen,Word allowed,int x) const {
        for(const auto &[requires,forbid]:forcing[x])
            if((chosen&requires)==requires) allowed&=~forbid;
        return allowed&~bit(x);
    }

    bool enough(Word allowed,int need) const {
        if(pop(allowed)<need) return false;
        // The exact 16-site capacity is translation-invariant in the ambient
        // cyclic group. Either partition gives a valid additive upper bound.
        for(int offset:{0,8}) {
            Word a=allowed<<offset;
            int total=0;
            for(;a;a>>=16) total+=local[static_cast<std::uint16_t>(a)];
            if(total<need) return false;
        }
        return true;
    }

    bool search(int count,Word chosen,Word allowed) {
        ++nodes;
        int need=target-count-1;  // the right endpoint is already chosen
        if(!need) {
            solution=chosen;
            if(!list_all) return true;
            ++solutions;
            std::cout<<"set "<<decimal(chosen)<<'\n';
            return false;
        }
        if(!enough(allowed,need)) return false;
        // The suffix starting at the next point still has target-count
        // points, counting the right endpoint.
        int high=width-minwidth[target-count];
        int low=points[count-1]+1;
        for(int j=0;j<count;++j) low=std::max(low,points[j]+minwidth[count-j+1]-1);
        if(low>high) return false;
        Word choices=allowed&(bit(high+1)-1)&~(bit(low)-1);
        for(;choices;choices&=choices-1) {
            int x=first(choices);
            Word right=allowed&~(bit(x+1)-1);
            if(pop(right)<need-1) break;
            points[count]=x;
            if(search(count+1,chosen|bit(x),available_after(chosen,right,x))) return true;
        }
        return false;
    }

    void validate(Word set,int size,int bound) const {
        if(pop(set)!=size || (set>>bound)) throw std::runtime_error("invalid witness size");
        for(Word e:edges) if((set&e)==e) throw std::runtime_error("progression in witness");
    }

    bool at_endpoints() {
        points[0]=0;
        int last=width-1;
        Word before=available_after(0,bit(width)-1,0);
        if(!(before&bit(last))) return false;
        return search(1,bit(0)|bit(last),available_after(bit(0),before,last));
    }

    void run(const std::map<int,Word>& known) {
        Word best=0;
        for(width=1;width<=limit;++width) {
            target=cap[width-1]+1;
            nodes=0;
            bool hit=width<=2;
            if(hit) solution=bit(width)-1;
            else if(auto it=known.find(width);it!=known.end() && pop(it->second)==target) {
                solution=it->second;
                hit=true;
            } else hit=at_endpoints();
            if(hit) {
                best=solution;
                validate(best,target,width);
                cap[width]=target;
                minwidth[target]=width;
            } else cap[width]=cap[width-1];
            std::cout<<width<<' '<<cap[width]<<' '<<decimal(best)<<' '<<nodes<<std::endl;
        }
    }

    void census(std::istream &profile) {
        if(limit<3) throw std::invalid_argument("census requires width >= 3");
        for(int w=1;w<limit;++w) {
            int row,k;
            std::string word;
            std::uint64_t visited;
            if(!(profile>>row>>k>>word>>visited) || row!=w || k<cap[w-1] || k>cap[w-1]+1)
                throw std::invalid_argument("invalid input prefix");
            validate(number(word),k,w);
            cap[w]=k;
            if(k>cap[w-1]) minwidth[k]=w;
        }
        width=limit;
        target=cap[width-1]+1;
        list_all=true;
        at_endpoints();
        std::cout<<"total "<<width<<' '<<target<<' '<<solutions<<' '<<nodes<<std::endl;
    }
};
}

int main(int argc,char **argv) {
    if(argc!=3 && argc!=5) return 2;
    int m=std::stoi(argv[1]),w=std::stoi(argv[2]);
    if(m<5 || m>120 || w<1 || w>m || w>115) return 2;
    Problem p(m,w);
    if(argc==3) { p.run({});return 0; }
    std::ifstream input(argv[4]);
    if(!input) return 2;
    std::string op=argv[3];
    if(op=="--count") p.census(input);
    else if(op=="--witnesses") {
        std::map<int,Word> known;
        int width;
        std::string mask;
        while(input>>width>>mask) known[width]=number(mask);
        p.run(known);
    } else return 2;
}
