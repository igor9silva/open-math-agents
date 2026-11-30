// Locate rotated intervals that can accommodate two sites per sixth-power
// fibre and one exceptional point. The complete colouring is checked separately.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

constexpr int p = 3259;
constexpr int m = 3*p;

int mod(int x, int n) {
    int r=x%n;
    return r<0 ? r+n : r;
}

int power(int x, int e) {
    int result=1;
    while(e>0) {
        if (e%2) result=result*x%p;
        x=x*x%p;
        e/=2;
    }
    return result;
}

int main(int argc, char** argv) {
    if(argc!=4) throw std::invalid_argument("expected window width, output file and maximum candidates");
    const int width=std::stoi(argv[1]);
    if(width<2*p || width>m) throw std::invalid_argument("requires two full periods");
    std::ofstream out(argv[2]);
    const int cap=std::stoi(argv[3]);
    int total=0;
    for(int coset=0;coset<6;++coset) {
        std::array<bool,p> used{};
        for(int x=0;x<p;++x) used[power(3,coset)*power(x,6)%p]=true;
        std::vector<int> low;
        for(int r=0;r<p;++r) if(used[r]) low.push_back(r);
        long long starts=0;
        for(int x=0;x<p;++x) {
            if(used[x]) continue;
            int extra=x;
            while(extra%3) extra+=p;
            std::vector<int> needed{extra};
            std::vector<std::array<int,3>> middle;
            std::array<bool,p> forced{};
            for(int y:low) {
                int d=y-x;
                int z=mod(x+2*d,p), w=mod(x+3*d,p), b=mod(x-d,p);
                if(!used[z]) continue;
                if(used[w]) {
                    forced[w]=true;
                    for(int h=w;h<m;h+=p) if (h%3) needed.push_back(h);
                }
                if(used[b]) middle.push_back({b,y,z});
            }
            std::sort(needed.begin(),needed.end());
            needed.erase(std::unique(needed.begin(),needed.end()),needed.end());
            int prev=needed.back()-m;
            for(int first:needed) {
                for(int s=prev+(m-width)+1;s<=first;++s) {
                    ++starts;
                    auto hole = [&](int r) {
                        if(forced[r]) return 0;
                        for(int h=r;h<m;h+=p)
                            if(mod(h-s,m)>=width) return h%3;
                        return -1;
                    };
                    bool allowed=true;
                    for(const auto &line:middle) {
                        int a=hole(line[0]),b=hole(line[1]),c=hole(line[2]);
                        if(b>=0) b=(3-b)%3;
                        if((a>=0 && (a==b || a==c)) || (b>=0 && b==c)) {
                            allowed=false;
                            break;
                        }
                    }
                    if(allowed) {
                        out<<coset<<' '<<x<<' '<<extra<<' '<<mod(s,m)<<' '<<width<<'\n';
                        if(++total>=cap) {
                            std::cout<<"Candidate limit at coset "<<coset<<" and x="<<x<<"\n";
                            return 0;
                        }
                    }
                }
                prev=first;
            }
        }
        std::cout<<"Coset "<<coset<<", "<<starts<<" placements with all mandatory sites, "
                 <<total<<" candidates overall\n"<<std::flush;
    }
}
