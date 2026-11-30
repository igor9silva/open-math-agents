// Finite digit sets that remain four-term-free after changing the modulus.
// Input rows: family representative-index decimal-bitset, in the field of order 101.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Word = unsigned __int128;
constexpr int prime = 101;
constexpr Word one = 1;

Word low(int width) { return (one << width) - 1; }
int count(Word word) {
    return __builtin_popcountll(static_cast<uint64_t>(word))
        + __builtin_popcountll(static_cast<uint64_t>(word >> 64));
}
int first(Word word) {
    uint64_t bottom = static_cast<uint64_t>(word);
    return bottom ? __builtin_ctzll(bottom) : 64 + __builtin_ctzll(static_cast<uint64_t>(word >> 64));
}
int width(Word word) {
    uint64_t top = static_cast<uint64_t>(word >> 64);
    return top ? 128 - __builtin_clzll(top) : 64 - __builtin_clzll(static_cast<uint64_t>(word));
}
std::string decimal(Word word) {
    std::string result;
    do { result.push_back('0' + static_cast<int>(word % 10)); word /= 10; } while (word);
    std::reverse(result.begin(), result.end());
    return result;
}
Word parse(const std::string& value) {
    Word word = 0;
    for (char c : value) {
        if (c < '0' || c > '9') std::abort();
        word = word * 10 + c - '0';
    }
    return word;
}

Word rotate(Word word, int modulus, int shift) {
    shift %= modulus;
    return (word >> shift) | ((word & low(shift)) << (modulus - shift));
}

Word obstruction(Word word, int modulus) {
    // Reversing a progression changes d to -d. Nonzero steps of small order
    // are included; their repeated sites automatically collapse in the mask.
    for (int d = 1; d <= modulus / 2; ++d) {
        Word starts = word & rotate(word, modulus, d) & rotate(word, modulus, 2 * d)
            & rotate(word, modulus, 3 * d);
        if (!starts) continue;
        int a = first(starts);
        Word edge = 0;
        for (int i = 0; i < 4; ++i) edge |= one << ((a + i * d) % modulus);
        return edge;
    }
    return 0;
}

Word select_digits(Word allowed, int modulus, int target) {
    int size = count(allowed);
    if (size < target) return 0;
    Word edge = obstruction(allowed, modulus);
    if (!edge) {
        while (size-- > target) allowed ^= one << (width(allowed) - 1);
        return allowed;
    }
    if (size == target) return 0;
    // The least retained digit is fixed at zero. Every other feasible
    // subset must remove at least one of the remaining vertices of edge.
    for (Word options = edge & ~one; options; options &= options - 1) {
        Word witness = select_digits(allowed ^ (one << first(options)), modulus, target);
        if (witness) return witness;
    }
    return 0;
}

struct Witness {
    int representative = -1;
    int scale = 0;
    int origin = 0;
    Word digits = 0;
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int deletions = std::stoi(argv[1]);
    if (deletions < 0 || deletions > 8) return 2;
    static Witness best[3][32][prime+1];
    std::array<int, 3> cuts{};
    int family, index;
    std::string encoded;
    while (std::cin >> family >> index >> encoded) {
        Word source = parse(encoded);
        int size = count(source);
        if (!source || family < 0 || family > 2 || width(source) > prime
            || size != (family == 0 ? 31 : 30) || obstruction(source, prime)) return 3;
        for (int u = 1; u < prime; ++u) {
            Word scaled = 0;
            for (Word bits = source; bits; bits &= bits - 1)
                scaled |= one << ((first(bits) * u) % prime);
            for (Word bits = scaled; bits; bits &= bits - 1) {
                int origin = first(bits);
                Word cut = rotate(scaled, prime, origin);
                ++cuts[family];
                for (int target = size; target >= size - deletions; --target) {
                    for (int m = target; m <= prime; ++m) {
                        auto& entry = best[family][target][m];
                        int cutoff = entry.digits ? width(entry.digits) - 1 : m;
                        Word allowed = cut & low(cutoff);
                        while (count(allowed) >= target) {
                            Word witness = select_digits(allowed, m, target);
                            if (!witness) break;
                            entry = {index, u, origin, witness};
                            allowed &= low(width(witness) - 1);
                        }
                    }
                }
            }
        }
        std::cerr << family << " " << index << " done\n";
    }
    for (int f = 0; f < 3; ++f) {
        std::cout << "cuts " << f << " " << cuts[f] << "\n";
        for (int target = 31; target >= 1; --target)
            for (int m = target; m <= prime; ++m) {
                const auto& w = best[f][target][m];
                if (!w.digits) continue;
                std::cout << "best " << f << " " << target << " " << m << " "
                          << width(w.digits) << " " << w.representative << " " << w.scale
                          << " " << w.origin << " " << decimal(w.digits) << "\n";
            }
    }
}
