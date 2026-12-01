// Enumerate all families of length-three runs whose union is 4-AP-free in Z/101Z.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>

using Mask = unsigned __int128;
constexpr int prime = 101;
constexpr Mask field = (Mask(1) << prime) - 1;
Mask bit(int x) { return Mask(1) << x; }
Mask rotate(Mask w, int x) { return x ? ((w << x) & field) | (w >> (prime - x)) : w; }
int first(Mask w) {
    uint64_t low = static_cast<uint64_t>(w);
    return low ? __builtin_ctzll(low) : 64 + __builtin_ctzll(static_cast<uint64_t>(w >> 64));
}
bool freeSet(Mask w) {
    for (int d = 1; d <= 50; ++d) {
        Mask adjacent = w & rotate(w, d);
        if (adjacent & rotate(adjacent, 2 * d)) return false;
    }
    return true;
}

std::array<Mask,prime> run, compatible;
std::array<uint64_t,prime+1> rooted{};
std::array<Mask,prime+1> witness{};
std::array<std::set<Mask>,2> large;

std::string decimal(Mask x) {
    if (x<10) return std::to_string(static_cast<unsigned>(x));
    return decimal(x/10)+static_cast<char>('0'+x%10);
}
Mask normal(Mask chosen) {
    Mask least=chosen;
    for (Mask t=chosen;t;t&=t-1) {
        int x=first(t);
        least=std::min(least,rotate(chosen,(prime-x)%prime));
    }
    return least;
}

void enumerate(Mask chosen, Mask occupied, Mask candidates, int size) {
    ++rooted[size];
    witness[size] = chosen;
    if (size==8 || size==9) large[size-8].insert(normal(chosen));
    while (candidates) {
        int x = first(candidates);
        candidates &= candidates - 1;
        Mask enlarged = occupied | run[x];
        if (freeSet(enlarged))
            enumerate(chosen | bit(x), enlarged, candidates & compatible[x], size+1);
    }
}

int main(int argc, char **argv) {
    for (int i = 0; i < prime; ++i) run[i] = rotate(7, i);
    for (int i = 0; i < prime; ++i)
        for (int j = 0; j < prime; ++j)
            if (i != j && freeSet(run[i] | run[j])) compatible[i] |= bit(j);
    enumerate(bit(0), run[0], compatible[0], 1);
    for (int k = 1; k <= prime && rooted[k]; ++k) {
        std::cout << k << " rooted=" << rooted[k] << " labelled=" << rooted[k] * prime / k
                  << " starts";
        for (int x = 0; x < prime; ++x) if (witness[k] & bit(x)) std::cout << ' ' << x;
        std::cout << '\n';
    }
    if (argc==2) {
        std::ofstream out(argv[1]);
        if (!out) return 2;
        for (int k=8;k<=9;++k) for (Mask w : large[k-8]) out << k << ' ' << decimal(w) << '\n';
        if (!out) return 2;
    }
}
