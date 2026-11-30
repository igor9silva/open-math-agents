// Enumerate holes in increasing order. For each possible step d, the
// arithmetic lines split into residue classes. On each line, every p
// consecutive sites must meet a hole. The most recent hole on each line
// thus sets both a deadline for the next hole and a lower bound on how
// many more distinct holes that line needs.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

class Search {
    int k, n, maxStep;
    std::vector<std::vector<int>> last;
    std::vector<int> needed;
    std::vector<int> chosen;
    std::vector<uint64_t> nodes;
    bool verbose;
    bool enumerate;
public:
    Search(int length, int endpoint, int budget, bool trace, bool enumerateAll)
        : k(length), n(endpoint), maxStep((n-1)/(k-1)), last(maxStep+1),
          needed(maxStep+1), nodes(budget+1), verbose(trace), enumerate(enumerateAll) {
        for (int d=1; d<=maxStep; ++d) {
            last[d].resize(d);
            for (int r=0; r<d; ++r) {
                last[d][r] = (r==0 ? 0 : r-d);
                needed[d] += (n-last[d][r])/(k*d);
            }
        }
    }
    bool solve(int left, int previous=0) {
        ++nodes[left];
        int deadline=n+1;
        for (int d=1; d<=maxStep; ++d) {
            if (needed[d]>left) return false;
            if (needed[d]==0) continue;
            for (int v:last[d]) deadline=std::min(deadline,v+k*d);
        }
        if (deadline>n) {
            if (verbose) {
                std::cout<<"witness";
                for (int x:chosen) std::cout<<" "<<x;
                std::cout<<"\n";
            }
            if (enumerate && left!=0) {
                std::cerr << "Found a hitting set below the proposed minimum.\n";
                std::exit(3);
            }
            return !enumerate;
        }
        if (left==0 || deadline<=previous) return false;
        std::vector<int> before(maxStep+1), delta(maxStep+1);
        for (int y=std::max(previous+1,n-k*left+1); y<=deadline; ++y) {
            bool feasible=true;
            for (int d=1; d<=maxStep; ++d) {
                const int v=last[d][y%d];
                before[d]=v;
                delta[d]=(n-v)/(k*d)-(n-y)/(k*d);
                if (needed[d]-delta[d]>=left) { feasible=false; break; }
            }
            if (!feasible) continue;
            for (int d=1; d<=maxStep; ++d) {
                last[d][y%d]=y;
                needed[d]-=delta[d];
            }
            chosen.push_back(y);
            if (solve(left-1,y)) return true;
            chosen.pop_back();
            for (int d=1; d<=maxStep; ++d) {
                last[d][y%d]=before[d];
                needed[d]+=delta[d];
            }
        }
        return false;
    }
    void stats() const {
        std::cout<<" nodes";
        for (auto it=nodes.rbegin();it!=nodes.rend();++it) std::cout<<" "<<*it;
        std::cout<<"\n";
    }
};
int main(int argc,char**argv) {
    if(argc!=4 && argc!=5) return 2;
    bool enumerate=argc==5;
    if(enumerate && std::string(argv[4])!="all") return 2;
    int k=std::atoi(argv[1]), n=std::atoi(argv[2]), t=std::atoi(argv[3]);
    if(k<2 || n<1 || n>1000000 || k>n || t<0 || t>n) return 2;
    Search search(k,n,t,true,enumerate);
    bool found=search.solve(t);
    std::cout<<(found?"found":"exhausted")<<" k="<<k<<" n="<<n<<" budget="<<t;
    search.stats();
}
