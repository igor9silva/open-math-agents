// Exhaust unions of order-181 multiplicative orbits in each of three CRT colours.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int prime = 3259, period = 3 * prime, colours = 3, orbits = 19;
constexpr int limit = 1 << orbits, nonzero = (1 << 18) - 1;
using Mask = uint32_t;
using Triple = std::array<Mask, 3>;

struct Line {
    Mask ends;
    int second;
    int third;
};

int power(int a, int n) {
    int result = 1;
    while (n) {
        if (n & 1) result = result * a % prime;
        a = a * a % prime;
        n /= 2;
    }
    return result;
}

int weight(Mask m) {
    return 181 * __builtin_popcount(m & nonzero) + int(m >> 18);
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("expected a file for the largest point list");
    int g = 2;
    while (power(g,3258/2)==1 || power(g,3258/3)==1 || power(g,3258/181)==1) ++g;
    std::array<int, prime> labels{};
    std::array<int, orbits> reps{};
    std::array<int, orbits> sizes{};
    int x = 1;
    for (int k=0; k<prime-1; ++k) {
        labels[x] = k%18;
        reps[k%18] = x;
        ++sizes[k%18];
        x = x*g%prime;
    }
    if (x!=1 || *std::min_element(sizes.begin(),sizes.begin()+18)!=181)
        throw std::logic_error("unexpected multiplicative orbits");
    labels[0]=18;
    reps[18]=0;
    std::vector<uint8_t> bad(limit);
    std::vector<Line> lines;
    for (int a:reps) for (int d=0;d<prime;++d) {
        int b=(a+d)%prime, c=(a+2*d)%prime, z=(a+3*d)%prime;
        Mask ends=(1u<<labels[a])|(1u<<labels[z]);
        if (d) bad[ends|(1u<<labels[b])|(1u<<labels[c])] = 1;
        lines.push_back({ends,labels[b],labels[c]});
    }
    for (int bit=0;bit<orbits;++bit) {
        int step=1<<bit;
        for (int block=0;block<limit;block+=2*step)
            for (int j=0;j<step;++j) bad[block+step+j]|=bad[block+j];
    }
    std::vector<Mask> layers;
    for (int m=0;m<limit;++m) if (!bad[m]) layers.push_back(m);
    std::sort(layers.begin(), layers.end(), [](Mask a,Mask b) {
        if (weight(a)!=weight(b)) return weight(a)>weight(b);
        return a<b;
    });
    const int count=layers.size();
    std::cout<<"primitive root "<<g<<", eligible layers "<<count<<", maximum layer size "
             <<weight(layers[0])<<"\n"<<std::flush;
    std::vector<std::vector<Mask>> banned(count,std::vector<Mask>(count));
    for (int i=0;i<count;++i) {
        std::array<Mask,orbits> rules{};
        for (auto line:lines) if ((line.ends & layers[i])==line.ends)
            rules[line.second]|=1u<<line.third;
        for (int j=0;j<count;++j) {
            Mask m=layers[j], forbidden=0;
            while (m) {
                int bit=__builtin_ctz(m);
                forbidden|=rules[bit];
                m &= m-1;
            }
            banned[i][j]=forbidden;
        }
    }
    // Every permutation of three colours is affine modulo 3. Sort the layers once.
    int best=0;
    uint64_t counted=0, at_best=0;
    Triple witness{};
    for (int i=0;i<count;++i) {
        if (3*weight(layers[i])<best) break;
        for (int j=i;j<count;++j) {
            int base=weight(layers[i])+weight(layers[j]);
            if (base+weight(layers[j])<best) break;
            for (int k=j;k<count;++k) {
                int total=base+weight(layers[k]);
                if (total<best) break;
                ++counted;
                if ((banned[i][j]&layers[k]) || (banned[j][k]&layers[i]) || (banned[k][i]&layers[j])) continue;
                if (total>best) {
                    best=total; at_best=0; witness={layers[i],layers[j],layers[k]};
                }
                ++at_best;
            }
        }
    }
    std::ofstream file(argv[1]);
    if (!file) throw std::runtime_error("cannot save point list");
    int written=0;
    for (int t=0;t<period;++t) if ((witness[t%3]>>labels[t%prime])&1u) {
        file<<t<<'\n'; ++written;
    }
    if (written!=best) throw std::logic_error("wrong cardinality");
    std::cout<<"largest "<<best<<", sorted triples at maximum "<<at_best
             <<", candidates examined "<<counted<<"\n";
}
