// Four-term progressions in the cyclic group Z/101Z.
// With no arguments, find exact maxima among unions of multiplicative orbits.
// --core K T searches every K-set containing at least T pairs with a common
// center.
// --max-core K T L H searches sets whose maximum number of pairs at a center is
// T, with the second normalized pair index between L and H inclusive.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <vector>

using Mask = std::uint64_t;
constexpr int modulus = 101;
int first(Mask bits) { return __builtin_ctzll(bits); }
int count(Mask bits) { return __builtin_popcountll(bits); }
Mask bit(int i) { return Mask{1} << i; }

struct OrbitSearch {
  std::vector<std::vector<int>> orbits;
  std::vector<Mask> forbidden;
  int best = 0;
  Mask best_set = 0;
  std::uint64_t nodes = 0;

  explicit OrbitSearch(int order) {
    std::vector<int> units;
    for (int x = 1; x < modulus; ++x) {
      int power = 1;
      for (int i = 0; i < order; ++i)
        power = power * x % modulus;
      if (power == 1)
        units.push_back(x);
    }
    if (static_cast<int>(units.size()) != order)
      std::abort();
    std::array<int, modulus> label;
    label.fill(-1);
    for (int x = 0; x < modulus; ++x) {
      if (label[x] >= 0)
        continue;
      std::set<int> orbit;
      for (int u : units)
        orbit.insert(x * u % modulus);
      for (int y : orbit)
        label[y] = static_cast<int>(orbits.size());
      orbits.emplace_back(orbit.begin(), orbit.end());
    }
    if (orbits.size() >= 64)
      std::abort();
    std::set<Mask> edges;
    for (int d = 1; d < modulus; ++d) {
      for (int a = 0; a < modulus; ++a) {
        Mask edge = 0;
        for (int j = 0; j < 4; ++j)
          edge |= bit(label[(a + j * d) % modulus]);
        edges.insert(edge);
      }
    }
    // A forbidden orbit set already rules out each of its supersets.
    for (int size = 1; size <= 4; ++size) {
      for (Mask edge : edges) {
        if (count(edge) != size)
          continue;
        bool redundant =
            std::any_of(forbidden.begin(), forbidden.end(),
                        [edge](Mask small) { return (edge & small) == small; });
        if (!redundant)
          forbidden.push_back(edge);
      }
    }
  }

  int weight(Mask bits) const {
    int size = 0;
    for (; bits; bits &= bits - 1)
      size += static_cast<int>(orbits[first(bits)].size());
    return size;
  }

  void search(Mask chosen, Mask available, int size) {
    ++nodes;
    if (size + weight(available) <= best)
      return;
    std::array<int, 64> score{};
    std::vector<Mask> pairs;
    bool undecided = false;
    for (Mask edge : forbidden) {
      if (edge & ~(chosen | available))
        continue;
      Mask missing = edge & available;
      int n = count(missing);
      if (!n)
        return;
      if (n == 1) {
        available &= ~missing;
        continue;
      }
      undecided = true;
      if (n == 2)
        pairs.push_back(missing);
      for (Mask m = missing; m; m &= m - 1)
        score[first(m)] += 1 << (2 * (4 - n));
    }
    // Each disjoint forbidden pair costs at least the smaller orbit.
    int upper = size + weight(available);
    Mask matched = 0;
    for (Mask pair : pairs) {
      if (pair & (matched | ~available))
        continue;
      matched |= pair;
      upper -= std::min(weight(pair & -pair), weight(pair & (pair - 1)));
    }
    if (upper <= best)
      return;
    if (!undecided || !available) {
      best_set = chosen | available;
      best = weight(best_set);
      return;
    }
    int pivot = first(available);
    for (Mask m = available; m; m &= m - 1)
      if (score[first(m)] > score[pivot])
        pivot = first(m);
    available &= ~bit(pivot);
    search(chosen | bit(pivot), available,
           size + static_cast<int>(orbits[pivot].size()));
    search(chosen, available, size);
  }

  void run(int order) {
    search(0, bit(static_cast<int>(orbits.size())) - 1, 0);
    std::array<bool, modulus> marks{};
    for (Mask m = best_set; m; m &= m - 1)
      for (int x : orbits[first(m)])
        marks[x] = true;
    if (std::count(marks.begin(), marks.end(), true) != best)
      std::abort();
    for (int d = 1; d < modulus; ++d)
      for (int a = 0; a < modulus; ++a)
        if (marks[a] && marks[(a + d) % modulus] &&
            marks[(a + 2 * d) % modulus] && marks[(a + 3 * d) % modulus])
          std::abort();
    std::cout << "order " << order << " maximum " << best << " nodes " << nodes
              << " residues";
    for (int x = 0; x < modulus; ++x)
      if (marks[x])
        std::cout << ' ' << x;
    std::cout << std::endl;
  }
};

struct CoreSearch : OrbitSearch {
  CoreSearch() : OrbitSearch(2) {}
  using Big = __uint128_t;
  int pairs = 0, target = 0;
  std::uint64_t cores = 0, canonical = 0, extensions = 0;
  bool found = false;
  std::vector<std::vector<Big>> triples;
  std::array<std::array<Mask, 51>, 101> scale{};

  static Big point(int i) { return Big{1} << i; }
  static int firstBig(Big s) {
    auto lo = static_cast<Mask>(s);
    return lo ? first(lo) : 64 + first(static_cast<Mask>(s >> 64));
  }
  static int countBig(Big s) {
    return count(static_cast<Mask>(s)) + count(static_cast<Mask>(s >> 64));
  }
  bool fits(Big chosen, int x) {
    for (Big edge : triples[x])
      if ((chosen & edge) == edge)
        return false;
    return true;
  }
  std::array<std::array<std::array<Big, 6>, 101>, 101> complements{};
  std::array<int, 51> inv{};

  std::array<int, 101> multiplicity{};
  Big saturated = 0, almost = 0;
  int lowSecond = 2, highSecond = 50;
  bool capCenters = false;
  // Bit z records a doubled center, the sum of two distinct points. Adding
  // x makes precisely the centers in x + chosen acquire another unordered pair.
  static Big rotate(Big s, int by) {
    return ((s << by) & (point(101) - 1)) | (s >> (101 - by));
  }
  void enter(Big chosen, int x) {
    for (Big m = chosen; m; m &= m - 1) {
      int z = (x + firstBig(m)) % 101, k = ++multiplicity[z];
      if (k == pairs - 1)
        almost |= point(z);
      else if (k == pairs) {
        almost &= ~point(z);
        saturated |= point(z);
      }
    }
  }
  void leave(Big chosen, int x, Big oldSat, Big oldAlmost) {
    for (Big m = chosen; m; m &= m - 1)
      --multiplicity[(x + firstBig(m)) % 101];
    saturated = oldSat;
    almost = oldAlmost;
  }
  bool pairFits(Big chosen, int x, int y) const {
    for (Big tail : complements[x][y])
      if (!(tail & ~chosen))
        return false;
    return true;
  }
  void answer(Big chosen) {
    if (countBig(chosen) != target)
      std::abort();
    if (capCenters)
      for (int z = 0; z < 101; ++z) {
        int n = 0;
        for (Big m = chosen; m; m &= m - 1) {
          int x = firstBig(m), y = (z + 101 - x) % 101;
          if (x < y && (chosen & point(y)))
            ++n;
        }
        if (n > pairs)
          std::abort();
      }
    for (Big b = chosen; b; b &= b - 1) {
      int x = firstBig(b);
      if (!fits(chosen ^ point(x), x))
        std::abort();
    }
    found = true;
    std::cout << "WITNESS";
    for (int x = 0; x < 101; ++x)
      if (chosen & point(x))
        std::cout << " " << x;
    std::cout << std::endl;
  }
  void extend(Big chosen, Big available, int need) {
    ++extensions;
    if (!need) {
      answer(chosen);
      return;
    }
    if (countBig(available) < need)
      return;
    std::array<Big, 101> sums;
    if (capCenters) {
      for (Big b = available; b; b &= b - 1) {
        int x = firstBig(b);
        sums[x] = rotate(chosen, x);
        if (sums[x] & saturated)
          available &= ~point(x);
      }
      if (countBig(available) < need)
        return;
    }
    if (need == 1) {
      answer(chosen | point(firstBig(available)));
      return;
    }
    std::array<Big, 101> compatible{};
    for (Big xs = available; xs; xs &= xs - 1) {
      int x = firstBig(xs);
      for (Big ys = xs & (xs - 1); ys; ys &= ys - 1) {
        int y = firstBig(ys);
        // An added pair contributes at its own center. It also contributes
        // twice at any center it can reach from two different chosen points.
        if (capCenters && ((point((x + y) % 101) & saturated) ||
                           (sums[x] & sums[y] & almost)))
          continue;
        if (pairFits(chosen, x, y)) {
          if (need == 2) {
            answer(chosen | point(x) | point(y));
            return;
          }
          compatible[x] |= point(y);
          compatible[y] |= point(x);
        }
      }
    }
    if (need == 2)
      return;
    // A feasible extension is a clique. Vertices in one color class cannot
    // coexist.
    std::array<int, 101> order, colors;
    int length = 0, color = 0;
    for (Big rem = available; rem;) {
      ++color;
      for (Big layer = rem; layer;) {
        int x = firstBig(layer);
        Big flag = point(x);
        rem &= ~flag;
        layer &= ~(flag | compatible[x]);
        order[length] = x;
        colors[length++] = color;
      }
    }
    for (int i = length - 1; i >= 0 && colors[i] >= need && !found; --i) {
      int x = order[i];
      available &= ~point(x);
      Big oldSat = saturated, oldAlmost = almost;
      if (capCenters)
        enter(chosen, x);
      extend(chosen | point(x), available & compatible[x], need - 1);
      if (capCenters)
        leave(chosen, x, oldSat, oldAlmost);
    }
  }
  // A core consists of t opposite pairs after translation of their common
  // center to zero. Scale one marked pair to {+1,-1}. Among all such scalings,
  // test only the smallest mask. Each extension is tested in the original
  // 101-site hypergraph.
  void testCore(Mask chosen) {
    ++cores;
    for (Mask m = chosen; m; m &= m - 1) {
      int i = first(m), u = inv[i];
      Mask image = 0;
      for (Mask c = chosen; c; c &= c - 1)
        image |= scale[u][first(c)];
      if (image < chosen)
        return;
    }
    ++canonical;
    Big base = 0;
    for (Mask m = chosen; m; m &= m - 1)
      for (int x : orbits[first(m)])
        base |= point(x);
    if (capCenters) {
      multiplicity.fill(0);
      saturated = 0;
      almost = 0;
      for (Big xs = base; xs; xs &= xs - 1)
        for (Big ys = xs & (xs - 1); ys; ys &= ys - 1)
          ++multiplicity[(firstBig(xs) + firstBig(ys)) % 101];
      for (int z = 0; z < 101; ++z) {
        if (multiplicity[z] > pairs)
          return;
        if (multiplicity[z] == pairs)
          saturated |= point(z);
        if (multiplicity[z] == pairs - 1)
          almost |= point(z);
      }
    }
    Big avail = fits(base, 0) ? 1 : 0;
    for (int x = 1; x <= 50; ++x)
      if (!(base & point(x)) && fits(base, x))
        avail |= point(x) | point(101 - x);
    extend(base, avail, target - 2 * pairs);
  }
  // Enumerate ALL t-pair cores. Here size is the number of orbits, not the
  // number of marks.
  void search(Mask chosen, Mask available, int size) {
    if (found)
      return;
    ++nodes;
    if (size == pairs) {
      testCore(chosen);
      return;
    }
    if (size + count(available) < pairs)
      return;
    std::array<int, 64> score{};
    std::vector<Mask> pairsLeft;
    for (Mask edge : forbidden) {
      if (edge & ~(chosen | available))
        continue;
      Mask missing = edge & available;
      int n = count(missing);
      if (!n)
        return;
      if (n == 1) {
        available &= ~missing;
        continue;
      }
      if (n == 2)
        pairsLeft.push_back(missing);
      for (Mask m = missing; m; m &= m - 1)
        score[first(m)] += 1 << (2 * (4 - n));
    }
    int upper = size + count(available);
    Mask covered = 0;
    for (Mask pair : pairsLeft)
      if (!(pair & (covered | ~available))) {
        covered |= pair;
        --upper;
      }
    if (upper < pairs)
      return;
    int pivot = first(available);
    for (Mask m = available; m; m &= m - 1)
      if (score[first(m)] > score[pivot])
        pivot = first(m);
    available &= ~bit(pivot);
    // A terminal branch immediately calls testCore. Validate its inclusion
    // before recursion.
    bool safe = true;
    for (Mask e : forbidden)
      if (!(e & ~(chosen | bit(pivot)))) {
        safe = false;
        break;
      }
    if (safe)
      search(chosen | bit(pivot), available, size + 1);
    search(chosen, available, size);
  }
  void runPairs(int k, int t) {
    pairs = t;
    target = k;
    for (int u = 1; u < 101; ++u)
      for (int j = 1; j <= 50; ++j) {
        int x = (u * j) % 101;
        scale[u][j] = bit(std::min(x, 101 - x));
      }
    for (int j = 1; j <= 50; ++j)
      if (orbits[j][0] != j || orbits[j][1] != 101 - j)
        std::abort();
    triples.resize(101);
    std::set<Big> edges;
    for (int d = 1; d < 101; ++d)
      for (int a = 0; a < 101; ++a) {
        Big e = 0;
        for (int j = 0; j < 4; ++j)
          e |= point((a + j * d) % 101);
        edges.insert(e);
      }
    if (edges.size() != 5050)
      std::abort();
    for (Big e : edges)
      for (Big m = e; m; m &= m - 1) {
        int x = firstBig(m);
        triples[x].push_back(e ^ point(x));
      }
    for (int i = 1; i <= 50; ++i) {
      int u = 1;
      while ((i * u) % 101 != 1)
        ++u;
      inv[i] = u;
    }
    std::array<std::array<int, 101>, 101> used{};
    for (Big e : edges)
      for (Big xs = e; xs; xs &= xs - 1) {
        int x = firstBig(xs);
        for (Big ys = xs & (xs - 1); ys; ys &= ys - 1) {
          int y = firstBig(ys), i = used[x][y]++;
          if (i >= 6)
            std::abort();
          complements[x][y][i] = complements[y][x][i] = e ^ point(x) ^ point(y);
        }
      }
    for (int x = 0; x < 101; ++x)
      for (int y = x + 1; y < 101; ++y)
        if (used[x][y] != 6)
          std::abort();
    // The possible orbit indices 2 through 50 omit both 0 and the fixed pair.
    if (capCenters) {
      for (int i = lowSecond; i <= highSecond && !found; ++i) {
        search(bit(1) | bit(i), bit(51) - bit(i + 1), 2);
        std::cout << "second " << i << " cores " << cores << " canonical "
                  << canonical << " extensions " << extensions << std::endl;
      }
    } else
      search(bit(1), bit(51) - 4, 1);
    if (capCenters)
      std::cout << "maximum-core range " << lowSecond << " through "
                << highSecond << std::endl;
    std::cout << (found ? "TARGET " : "EXHAUSTED ") << "target_size " << target
              << " pairs " << pairs << " visited " << nodes
              << " anchored cores " << cores << " canonical " << canonical
              << " extension nodes " << extensions << std::endl;
  }
};

int main(int argc, char **argv) {
  if (argc == 1) {
    for (int order : {2, 4, 5, 10})
      OrbitSearch(order).run(order);
    return 0;
  }
  if (argc != 4 && argc != 6) {
    std::cerr << "Usage: simetria101 [--core K T | --max-core K T L H]"
              << std::endl;
    return 2;
  }
  int k = std::stoi(argv[2]), t = std::stoi(argv[3]);
  if (t < 2 || t > 50 || k < 2 * t || k > 101)
    return 2;
  CoreSearch engine;
  if (std::string(argv[1]) == "--max-core" && argc == 6) {
    engine.capCenters = true;
    engine.lowSecond = std::stoi(argv[4]);
    engine.highSecond = std::stoi(argv[5]);
    if (engine.lowSecond < 2 || engine.highSecond > 50 ||
        engine.lowSecond > engine.highSecond)
      return 2;
  } else if (std::string(argv[1]) != "--core" || argc != 4)
    return 2;
  engine.runPairs(k, t);
}
