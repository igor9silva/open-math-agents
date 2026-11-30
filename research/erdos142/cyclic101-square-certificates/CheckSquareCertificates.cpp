// Independently verify colored exclusion trees for four-term progressions in F_101.
// Each leaf either bounds the entire extension or its intersection with the squares.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Mask = unsigned __int128;
using Bytes = std::vector<unsigned char>;
constexpr int prime = 101;
constexpr unsigned wordLimit = 1u << 25;
constexpr Mask field = (Mask(1) << prime) - 1;
constexpr Mask bit(int x) { return Mask(1) << x; }

void require(bool condition, const char *message) {
    if (!condition) throw std::runtime_error(message);
}

int first(Mask m) {
    auto low = static_cast<uint64_t>(m);
    return low ? __builtin_ctzll(low) : 64 + __builtin_ctzll(static_cast<uint64_t>(m >> 64));
}

Mask loadMask(const unsigned char *p) {
    Mask m = 0;
    for (int i = 15; i >= 0; --i) m = (m << 8) | p[i];
    return m;
}

unsigned load32(const unsigned char *p) {
    return unsigned(p[0]) | unsigned(p[1]) << 8 | unsigned(p[2]) << 16 | unsigned(p[3]) << 24;
}

struct Audit {
    std::string study;
    int quota, target, minimumQuarter;
    Mask squares = 0, quarter = 0;
    std::array<int, 25> sites{};
    struct Completions { std::array<Mask, 6> other{}; unsigned count = 0; };
    std::array<std::array<Completions, prime>, prime> pairs{};
    std::set<unsigned> quarterProgressions;
    std::set<unsigned> seen;
    std::set<Mask> candidates;
    uint64_t wholeLeaves = 0, squareLeaves = 0, recognizedLeaves = 0;

    explicit Audit(const std::string &mode) : study(mode) {
        require(mode == "22" || mode == "22-all" || mode == "23" || mode == "24" ||
                mode == "25" || mode == "32-upper", "unknown study");
        quota = mode == "32-upper" ? 19 : std::stoi(mode);
        target = mode == "32-upper" ? 32 : quota == 25 ? 30 : 31;
        minimumQuarter = (quota+1)/2;
        for (int x = 1; x < prime; ++x) squares |= bit(x*x % prime);
        for (int j = 0, x = 1; j < 25; ++j, x = 16*x % prime) {
            sites[j] = x;
            quarter |= bit(x);
        }
        for (int start = 0; start < prime; ++start) for (int d = 1; d <= 50; ++d) {
            std::array<int, 4> ap{};
            Mask points = 0;
            for (int k = 0; k < 4; ++k) {
                ap[k] = (start + k*d) % prime;
                points |= bit(ap[k]);
            }
            for (int i = 0; i < 4; ++i) for (int j = i+1; j < 4; ++j) {
                int x = ap[i], y = ap[j];
                Mask other = points ^ bit(x) ^ bit(y);
                auto &a = pairs[x][y], &b = pairs[y][x];
                require(a.count < a.other.size() && b.count < b.other.size(), "pair overflow");
                a.other[a.count++] = other;
                b.other[b.count++] = other;
            }
            if ((points & ~quarter) == 0) {
                unsigned w = 0;
                for (int i = 0; i < 25; ++i) if (points & bit(sites[i])) w |= 1u << i;
                quarterProgressions.insert(w);
            }
        }
        if (mode == "22-all") {
            const std::array<std::array<int,31>,3> models{{
              {{0,1,5,9,17,18,19,21,29,31,32,35,45,46,47,49,50,54,56,64,65,68,70,71,72,75,77,78,79,82,84}},
              {{0,3,9,16,17,21,23,31,33,34,38,41,43,47,49,50,54,55,56,58,68,70,71,73,74,76,80,81,82,85,87}},
              {{0,9,14,18,19,22,23,29,30,31,33,37,40,45,46,54,56,58,59,63,64,65,67,68,70,79,81,84,85,86,88}}
            }};
            for (const auto &model : models) for (Mask rest=squares; rest; rest&=rest-1) {
                int s = first(rest);
                Mask points = 0;
                for (int x : model) points |= bit(x*s % prime);
                const Mask bad = forbidden(points);
                require(count(points)==31 && count(points & squares)==22, "model has wrong profile");
                require(!(points & bad) && (points | bad)==field, "model is not free and saturated");
                require(candidates.insert(points).second, "two placements coincide");
            }
            require(candidates.size()==150, "wrong number of distinct placements");
        }
    }

    static int count(Mask m) {
        return __builtin_popcountll(static_cast<uint64_t>(m)) +
               __builtin_popcountll(static_cast<uint64_t>(m >> 64));
    }
    static Mask forbidden(Mask present) {
        std::array<Mask, prime> shifted{};
        for (int d = 1; d < prime; ++d)
            shifted[d] = (present >> d) | ((present << (prime-d)) & field);
        Mask bad = 0;
        for (int d = 1; d < prime; ++d) {
            // The missing site is an endpoint or the second term. Negative d covers the other roles.
            bad |= shifted[d] & shifted[(2*d) % prime] &
                (shifted[(3*d) % prime] | shifted[prime-d]);
        }
        return bad;
    }

    bool incompatible(Mask present, int x, int y) const {
        const auto &alternatives = pairs[x][y];
        for (unsigned i = 0; i < alternatives.count; ++i)
            if ((alternatives.other[i] & present) == alternatives.other[i]) return true;
        return false;
    }

    void leaf(Mask present, Mask absent, Mask mode, Mask possible, const std::array<Mask,6> &planes,
              unsigned planeCount) {
        require(mode == 0 || mode == field, "nonconstant leaf scope");
        const Mask scope = mode ? field : squares;
        const unsigned cap = (mode ? target : quota) - 1;
        require(!(possible & (~scope | absent)), "invalid possible site");
        const Mask missing = scope & ~(absent | possible);
        require(!missing || !(missing & ~forbidden(present)), "an omitted site is still available");
        for (unsigned j = 0; j < planeCount; ++j)
            require(!(planes[j] & ~possible), "color bit outside candidate set");
        std::array<Mask,32> labels{};
        for (Mask rest = possible; rest; rest &= rest-1) {
            int x = first(rest);
            unsigned label = 0;
            for (unsigned p = 0; p < planeCount; ++p) if (planes[p] & bit(x)) label |= 1u << p;
            require(label < cap, "color exceeds asserted bound");
            for (Mask other = labels[label]; other; other &= other-1)
                require(incompatible(present, x, first(other)), "compatible sites share a color");
            labels[label] |= bit(x);
        }
        if (mode) ++wholeLeaves; else ++squareLeaves;
    }

    void file(const std::string &name) {
        std::ifstream in(name, std::ios::binary);
        require(in.good(), "could not open certificate");
        std::array<unsigned char,20> header{};
        unsigned records = 0;
        while (true) {
            in.read(reinterpret_cast<char *>(header.data()), header.size());
            if (!in.gcount() && in.eof()) break;
            require(in.gcount() == header.size(), "incomplete header");
            const unsigned w = load32(header.data()+4), n = load32(header.data()+8);
            const unsigned scope = load32(header.data()+12), planes = load32(header.data()+16);
            require(load32(header.data()) == 0x31435041 && w < wordLimit && n && n <= 250000 &&
                    scope <= 2 && planes <= 6, "invalid record");
            require(seen.insert(w).second, "duplicate quartic word");
            Bytes tree(2*n-1), data(size_t(16)*n*(planes + (scope ? 1 : 2)));
            in.read(reinterpret_cast<char *>(tree.data()), tree.size());
            require(in.gcount() == static_cast<std::streamsize>(tree.size()), "truncated tree");
            in.read(reinterpret_cast<char *>(data.data()), data.size());
            require(in.gcount() == static_cast<std::streamsize>(data.size()), "truncated color data");
            Mask start = 0;
            for (int i = 0; i < 25; ++i) if (w & (1u << i)) start |= bit(sites[i]);
            std::vector<std::pair<Mask,Mask>> pending{{start,quarter ^ start}};
            unsigned row = 0;
            for (unsigned instruction : tree) {
                require(!pending.empty(), "stray instruction");
                auto [present,absent] = pending.back();
                pending.pop_back();
                if (instruction != 255 && instruction != 254) {
                    require(instruction < prime && !(bit(instruction) & (present | absent)),
                            "invalid split variable");
                    pending.emplace_back(present, absent | bit(instruction));
                    pending.emplace_back(present | bit(instruction), absent);
                    continue;
                }
                require(row < n, "too many leaves");
                auto at = [&](unsigned column) { return loadMask(data.data()+16*(size_t(column)*n+row)); };
                const Mask mode = scope == 0 ? at(0) : scope == 1 ? field : 0;
                const unsigned offset = scope == 0 ? 1 : 0;
                std::array<Mask,6> colors{};
                for (unsigned p = 0; p < planes; ++p) colors[p] = at(offset+1+p);
                if (instruction == 254) {
                    require(mode == field && present == at(offset) && candidates.count(present),
                            "unrecognized or unforced solution");
                    for (Mask col : colors) require(col == 0, "stray colors in explicit solution");
                    ++recognizedLeaves;
                } else leaf(present, absent, mode, at(offset), colors, planes);
                ++row;
            }
            require(pending.empty() && row == n, "incomplete branching tree");
            ++records;
        }
        require(records, "empty stream");
        std::cout << name << " checked, " << records << " roots\n" << std::flush;
    }

    void cover() const {
        const std::set<unsigned> exceptions = study == "22" ?
            std::set<unsigned>{583397,1279737,1335759,1481521,2385369} : std::set<unsigned>{};
        size_t expected = 0;
        for (unsigned w = 0; w < wordLimit; ++w) {
            if (__builtin_popcount(w) < minimumQuarter) continue;
            unsigned rotated = w;
            for (int j = 1; j < 25; ++j) {
                rotated = ((rotated << 1) & (wordLimit-1)) | (rotated >> 24);
                if (rotated < w) break;
            }
            if (rotated < w) continue;
            bool free = true;
            for (unsigned progression : quarterProgressions)
                if ((w & progression) == progression) { free = false; break; }
            if (!free || exceptions.count(w)) continue;
            require(seen.count(w), "missing admissible quartic word");
            ++expected;
        }
        require(expected == seen.size(), "extraneous quartic words");
        std::cout << "Study " << study << ", all " << expected << " required roots and "
                  << squareLeaves+wholeLeaves+recognizedLeaves << " leaves checked (" << squareLeaves
                  << " square, " << wholeLeaves << " whole, " << recognizedLeaves << " explicit). "
                  << "Reserved words: " << exceptions.size() << ".\n";
        if (study == "22-all") std::cout << "All large sets in this square slice belong to the "
            << candidates.size() << " verified placements in three square-dilation orbits.\n";
    }
};

int main(int argc, char **argv) {
    try {
        require(argc >= 3, "supply the square quota and its input streams");
        Audit audit(argv[1]);
        for (int i = 2; i < argc; ++i) audit.file(argv[i]);
        audit.cover();
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
