// Every complete row of k sites contains a hole. Enumerate its possible
// subsets, then check every progression whose last site is in that row.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = std::array<uint64_t, 4>;
constexpr int width = 256;

void insertSite(Mask& bits, int x) {
    bits[(x-1)/64] |= uint64_t(1) << ((x-1)%64);
}
bool contains(const Mask& bits, int x) {
    return (bits[(x-1)/64] >> ((x-1)%64)) & 1U;
}
bool intersects(const Mask& a, const Mask& b) {
    for (std::size_t word=0; word<a.size(); ++word)
        if (a[word]&b[word]) return true;
    return false;
}

struct Option {
    Mask bits{};
    int count, first, last;
};

class RowSearch {
    int k, n, budget, rows;
    std::vector<std::vector<Option>> choices;
    std::vector<std::vector<Mask>> finishing;
    std::vector<uint64_t> nodes;
public:
    RowSearch(int length, int end, int holes)
        : k(length), n(end), budget(holes), rows((n+k-1)/k),
          choices(rows), finishing(rows), nodes(rows+1) {
        for (int row=0; row<rows; ++row) {
            int lengthHere=std::min(k,n-row*k);
            for (unsigned code=0; code<(1U<<lengthHere); ++code) {
                int count=__builtin_popcount(code);
                bool full=lengthHere==k;
                if ((full && count==0) || count>budget-n/k+int(full)) continue;
                Option v{{},count,n+1,0};
                for (int i=0; i<lengthHere; ++i) {
                    if (!((code>>i)&1U)) continue;
                    int x=row*k+i+1;
                    insertSite(v.bits,x);
                    v.first=std::min(v.first,x);
                    v.last=x;
                }
                choices[row].push_back(v);
            }
        }
        for (int d=1; (k-1)*d<n; ++d) {
            for (int a=1; a+(k-1)*d<=n; ++a) {
                Mask edge{};
                for (int j=0; j<k; ++j) insertSite(edge,a+j*d);
                finishing[(a+(k-1)*d-1)/k].push_back(edge);
            }
        }
    }
    bool run(int row, int used, int last, const Mask& past) {
        ++nodes[row];
        if (row==rows) {
            if (used!=budget) return false;
            std::cout<<"witness";
            for(int x=1; x<=n; ++x) if (contains(past,x)) std::cout<<" "<<x;
            std::cout<<"\n";
            return true;
        }
        int end=std::min(n,(row+1)*k);
        for (const Option& option:choices[row]) {
            int newLast=option.count ? option.last : last;
            if ((option.count && option.first-last>k) || end-newLast>=k) continue;
            int total=used+option.count;
            if (total+(n-newLast)/k>budget || total+n-end<budget) continue;
            Mask next=past;
            for (std::size_t j=0; j<next.size(); ++j) next[j]|=option.bits[j];
            bool hitAll=true;
            for (const Mask& edge:finishing[row]) {
                if (!intersects(next,edge)) { hitAll=false; break; }
            }
            if (hitAll && run(row+1,total,newLast,next)) return true;
        }
        return false;
    }
    void printNodes() const {
        std::cout<<" nodes";
        for (uint64_t count:nodes) std::cout<<" "<<count;
        std::cout<<"\n";
    }
};

int main(int argc,char** argv) {
    if (argc!=4) return 2;
    int k=std::atoi(argv[1]), n=std::atoi(argv[2]), t=std::atoi(argv[3]);
    if (k<3 || k>20 || n<1 || n>width || t<0 || t>n) return 2;
    RowSearch search(k,n,t);
    bool found=search.run(0,0,0,Mask{});
    std::cout<<(found?"found":"exhausted")<<" k="<<k<<" n="<<n<<" budget="<<t;
    search.printNodes();
}
