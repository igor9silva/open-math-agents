// Exhaustive extension of symmetric cores modulo 101. This enumerator uses
// increasing orbit indices and incrementally updates the pair-compatibility
// graph.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <mutex>
#include <set>
#include <string>
#include <thread>
#include <vector>

using Half = std::uint64_t;
using Full = __uint128_t;
constexpr int P = 101;
constexpr Full all_points = (Full{1} << P) - 1;
Half pair_bit(int i) { return Half{1} << i; }
Full site(int i) { return Full{1} << i; }
int first_half(Half x) { return __builtin_ctzll(x); }
int first(Full x) {
  Half lo = static_cast<Half>(x);
  return lo ? first_half(lo) : 64 + first_half(static_cast<Half>(x >> 64));
}
int count(Full x) {
  return __builtin_popcountll(static_cast<Half>(x)) +
         __builtin_popcountll(static_cast<Half>(x >> 64));
}
int opposite(int x) { return x ? P - x : 0; }
Full rotate(Full x, int d) { return ((x << d) & all_points) | (x >> (P - d)); }

struct Geometry {
  using Graph = std::array<Full, P>;
  std::array<std::vector<Full>, P> triples;
  std::array<std::array<std::array<Full, 6>, P>, P> other;
  std::array<std::vector<Half>, 51> orbit_blockers;
  std::array<std::array<Half, 51>, 51> rescale{};

  Geometry() {
    std::set<Full> all;
    for (int d = 1; d < P; ++d)
      for (int a = 0; a < P; ++a) {
        Full e = 0;
        for (int j = 0; j < 4; ++j)
          e |= site((a + j * d) % P);
        all.insert(e);
      }
    if (all.size() != 5050)
      std::abort();
    std::array<std::array<int, P>, P> n{};
    std::array<std::set<Half>, 51> tails;
    for (Full e : all) {
      Half orbit_mask = 0;
      for (Full xs = e; xs; xs &= xs - 1) {
        int x = first(xs);
        orbit_mask |= pair_bit(std::min(x, opposite(x)));
        triples[x].push_back(e ^ site(x));
        for (Full ys = xs & (xs - 1); ys; ys &= ys - 1) {
          int y = first(ys), i = n[x][y]++;
          if (i >= 6)
            std::abort();
          other[x][y][i] = other[y][x][i] = e ^ site(x) ^ site(y);
        }
      }
      if (orbit_mask & 1)
        continue; // zero is outside every opposite-pair core
      for (Half b = orbit_mask; b; b &= b - 1) {
        int x = first_half(b);
        tails[x].insert(orbit_mask ^ pair_bit(x));
      }
    }
    for (int x = 0; x < P; ++x) {
      if (triples[x].size() != 200)
        std::abort();
      for (int y = x + 1; y < P; ++y)
        if (n[x][y] != 6)
          std::abort();
    }
    for (int i = 1; i <= 50; ++i) {
      orbit_blockers[i].assign(tails[i].begin(), tails[i].end());
      std::sort(orbit_blockers[i].begin(), orbit_blockers[i].end(),
                [](Half x, Half y) {
                  return __builtin_popcountll(x) < __builtin_popcountll(y);
                });
      int inv = 1;
      while ((inv * i) % P != 1)
        ++inv;
      for (int j = 1; j <= 50; ++j) {
        int v = inv * j % P;
        rescale[i][j] = pair_bit(std::min(v, opposite(v)));
      }
    }
  }
  bool can_add(Full chosen, int x) const {
    for (Full triple : triples[x])
      if (!(triple & ~chosen))
        return false;
    return true;
  }
  bool can_pair(Full chosen, int x, int y) const {
    for (Full tail : other[x][y])
      if (!(tail & ~chosen))
        return false;
    return true;
  }
  bool least(Half chosen) const {
    for (Half t = chosen; t; t &= t - 1) {
      const auto &scale = rescale[first_half(t)];
      Half image = 0;
      for (Half u = chosen; u; u &= u - 1)
        image |= scale[first_half(u)];
      if (image < chosen)
        return false;
    }
    return true;
  }
};

struct Cores {
  const Geometry &g;
  std::vector<Half> canonical;
  std::uint64_t anchored = 0;
  void generate(Half chosen, int last, int left) {
    if (!left) {
      ++anchored;
      if (g.least(chosen))
        canonical.push_back(chosen);
      return;
    }
    for (int x = last + 1; x <= 51 - left; ++x) {
      bool fits = true;
      for (Half block : g.orbit_blockers[x])
        if (!(block & ~chosen)) {
          fits = false;
          break;
        }
      if (fits)
        generate(chosen | pair_bit(x), x, left - 1);
    }
  }
};

// Use every nonzero scale and translate each possible first mark to zero.
// A minimum integer mask must contain zero: otherwise a shift down by one
// halves it. Thus this is the minimum over all 10,100 affine images.
Full canonical_set(Full chosen) {
  Full best = all_points;
  for (int u = 1; u < P; ++u) {
    Full scaled = 0;
    for (Full v = chosen; v; v &= v - 1)
      scaled |= site((u * first(v)) % P);
    for (Full v = scaled; v; v &= v - 1)
      best = std::min(best, rotate(scaled, opposite(first(v))));
  }
  return best;
}

void write_set(Full mask) {
  for (int i = 0; i < P; ++i)
    if (mask & site(i))
      std::cout << " " << i;
}

struct Results {
  std::mutex output;
  std::map<Full, std::uint64_t> counts;
};

struct Search {
  const Geometry &g;
  const int target, pairs;
  const bool maximum;
  Results &results;
  std::array<int, P> hits{};
  Full saturated = 0, almost = 0;
  std::uint64_t nodes = 0;

  void answer(Full chosen) {
    if (count(chosen) != target)
      std::abort();
    for (Full v = chosen; v; v &= v - 1) {
      int x = first(v);
      if (!g.can_add(chosen ^ site(x), x))
        std::abort();
    }
    if (maximum)
      for (int z = 0; z < P; ++z) {
        int n = 0;
        for (Full v = chosen; v; v &= v - 1) {
          int x = first(v), y = (z + P - x) % P;
          if (x < y && (chosen & site(y)))
            ++n;
        }
        if (n > pairs)
          std::abort();
      }
    Full rep = canonical_set(chosen);
    std::lock_guard<std::mutex> lock(results.output);
    if (++results.counts[rep] == 1) {
      std::cout << "CLASS";
      write_set(rep);
      std::cout << std::endl;
    }
  }

  void enter(Full chosen, int x) {
    for (Full v = chosen; v; v &= v - 1) {
      int z = (first(v) + x) % P;
      if (++hits[z] == pairs - 1)
        almost |= site(z);
      else if (hits[z] == pairs) {
        almost &= ~site(z);
        saturated |= site(z);
      }
    }
  }
  void leave(Full chosen, int x, Full sat, Full near) {
    for (Full v = chosen; v; v &= v - 1)
      --hits[(first(v) + x) % P];
    saturated = sat;
    almost = near;
  }

  // A candidate creates a pair at each sum of itself and a chosen point.
  // Two new candidates also create one pair at their own sum. No move may
  // take a center past the specified maximum in maximum-core mode.
  void cap_graph(Geometry::Graph &graph, Full &available, Full chosen,
                 Full negative) const {
    for (Full m = available; m; m &= m - 1) {
      int x = first(m);
      Full sums = rotate(chosen, x);
      if (sums & saturated) {
        available &= ~site(x);
        continue;
      }
      Full forbidden = rotate(saturated, opposite(x));
      for (Full z = sums & almost; z; z &= z - 1)
        forbidden |= rotate(negative, first(z));
      graph[x] &= ~forbidden;
    }
  }

  void expand(Full chosen, Full negative, Full available,
              Geometry::Graph &graph, int need) {
    ++nodes;
    if (count(available) < need)
      return;
    if (!need) {
      answer(chosen);
      return;
    }
    if (maximum)
      cap_graph(graph, available, chosen, negative);
    if (count(available) < need)
      return;
    if (need == 1) {
      for (Full v = available; v; v &= v - 1)
        answer(chosen | site(first(v)));
      return;
    }
    if (need == 2) {
      for (Full m = available; m; m &= m - 1) {
        int x = first(m);
        Full adjacent = graph[x] & (m & (m - 1));
        for (Full v = adjacent; v; v &= v - 1)
          answer(chosen | site(x) | site(first(v)));
      }
      return;
    }
    std::array<int, P> order, colors;
    int length = 0, color = 0;
    for (Full remaining = available; remaining;) {
      ++color;
      for (Full layer = remaining; layer;) {
        int x = first(layer);
        order[length] = x;
        colors[length++] = color;
        remaining &= ~site(x);
        layer &= ~(site(x) | graph[x]);
      }
    }
    for (int i = length - 1; i >= 0 && colors[i] >= need; --i) {
      int x = order[i];
      available &= ~site(x);
      Full next = available & graph[x];
      if (count(next) < need - 1)
        continue;
      Geometry::Graph child;
      // Only the edges involving the newly chosen x can become newly
      // incompatible. For candidate y, a complementary pair {u,v} to
      // {x,y} bans the other endpoint whenever u or v was already chosen.
      for (Full v = next; v; v &= v - 1) {
        int y = first(v);
        Full banned = 0;
        for (Full tail : g.other[x][y])
          if (tail & chosen)
            banned |= tail;
        child[y] = graph[y] & ~banned;
      }
      Full sat = saturated, near = almost;
      if (maximum)
        enter(chosen, x);
      expand(chosen | site(x), negative | site(opposite(x)), next, child,
             need - 1);
      if (maximum)
        leave(chosen, x, sat, near);
    }
  }
  void core(Half bits) {
    Full chosen = 0;
    for (Half v = bits; v; v &= v - 1) {
      int x = first_half(v);
      chosen |= site(x) | site(opposite(x));
    }
    if (maximum) {
      hits.fill(0);
      saturated = 0;
      almost = 0;
      for (Full xs = chosen; xs; xs &= xs - 1)
        for (Full ys = xs & (xs - 1); ys; ys &= ys - 1)
          ++hits[(first(xs) + first(ys)) % P];
      for (int z = 0; z < P; ++z) {
        if (hits[z] > pairs)
          return;
        if (hits[z] == pairs)
          saturated |= site(z);
        else if (hits[z] == pairs - 1)
          almost |= site(z);
      }
    }
    Full available = g.can_add(chosen, 0) ? 1 : 0;
    for (int x = 1; x <= 50; ++x)
      if (!(chosen & site(x)) && g.can_add(chosen, x))
        available |= site(x) | site(opposite(x));
    if (count(available) < target - 2 * pairs)
      return;
    Geometry::Graph graph{};
    for (Full xs = available; xs; xs &= xs - 1) {
      int x = first(xs);
      for (Full ys = xs & (xs - 1); ys; ys &= ys - 1) {
        int y = first(ys);
        if (g.can_pair(chosen, x, y)) {
          graph[x] |= site(y);
          graph[y] |= site(x);
        }
      }
    }
    expand(chosen, chosen, available, graph, target - 2 * pairs);
  }
};

int main(int argc, char **argv) {
  if (argc == 2 && std::string(argv[1]) == "--list-six") {
    Geometry geometry;
    Cores cores{geometry, {}};
    cores.generate(pair_bit(1), 1, 5);
    for (Half mask : cores.canonical)
      std::cout << mask << '\n';
    return 0;
  }
  if (argc != 7) {
    std::cerr << "Usage: extensions101 K T [atleast|max] THREADS BEGIN END (-1 "
                 "for all remaining)\n";
    return 2;
  }
  int k = std::stoi(argv[1]), t = std::stoi(argv[2]), jobs = std::stoi(argv[4]);
  std::string mode = argv[3];
  bool max = (mode == "max");
  if ((!max && mode != "atleast") || t < 2 || t > 50 || k < 2 * t || k > P ||
      jobs < 1)
    return 2;
  Geometry g;
  Cores cores{g, {}};
  cores.generate(pair_bit(1), 1, t - 1);
  int first_id = std::stoi(argv[5]), end = std::stoi(argv[6]);
  if (end == -1)
    end = static_cast<int>(cores.canonical.size());
  if (first_id < 0 || end > static_cast<int>(cores.canonical.size()) ||
      first_id >= end)
    return 2;
  std::cout << "size " << k << " pairs " << t << " mode " << mode
            << " anchored " << cores.anchored << " canonical "
            << cores.canonical.size() << " range [" << first_id << "," << end
            << ")" << std::endl;
  std::atomic<int> cursor(first_id), done(0);
  std::atomic<std::uint64_t> visits(0);
  Results results;
  auto worker = [&]() {
    Search s{g, k, t, max, results};
    int id;
    while ((id = cursor.fetch_add(1)) < end) {
      s.core(cores.canonical[id]);
      auto n = done.fetch_add(1) + 1;
      if (n % 2000 == 0) {
        std::lock_guard<std::mutex> lock(results.output);
        std::cout << "completed " << n << " / " << end - first_id << std::endl;
      }
    }
    visits += s.nodes;
  };
  std::vector<std::thread> threads;
  for (int i = 0; i < jobs; ++i)
    threads.emplace_back(worker);
  for (auto &th : threads)
    th.join();
  if (done != end - first_id)
    std::abort();
  std::uint64_t answers = 0;
  for (const auto &entry : results.counts) {
    answers += entry.second;
    std::cout << "COUNT " << entry.second;
    write_set(entry.first);
    std::cout << std::endl;
  }
  std::cout << "EXHAUSTED size " << k
            << " pairs " << t << " mode " << mode << " range [" << first_id
            << "," << end << ") completed " << done << " nodes " << visits
            << " answers " << answers << " classes " << results.counts.size()
            << std::endl;
}
