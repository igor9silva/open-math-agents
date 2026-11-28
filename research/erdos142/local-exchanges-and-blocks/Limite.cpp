// Exact local search for Q new points with at most R deletions. Each node
// checks candidate pairs against genuine 4-APs. A feasible continuation is
// a clique in this graph, so each independent color class contributes at most
// one vertex. Build with c++ -O3 -std=c++17 -pthread.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using Word = std::uint64_t;
constexpr int N = 147, K = 87;
struct Bits {
  Word lo = 0, hi = 0;
  bool any() const { return lo || hi; }
  bool has(int x) const { return ((x < 64 ? lo : hi) >> (x % 64)) & 1; }
  void add(int x) { (x < 64 ? lo : hi) |= Word{1} << (x % 64); }
  void erase(int x) { (x < 64 ? lo : hi) &= ~(Word{1} << (x % 64)); }
  int first() const {
    return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll(hi);
  }
  int count() const {
    return __builtin_popcountll(lo) + __builtin_popcountll(hi);
  }
  Bits intersect(Bits x) const { return {lo & x.lo, hi & x.hi}; }
  Bits without(Bits x) const { return {lo & ~x.lo, hi & ~x.hi}; }
  bool subset(Bits x) const { return !(lo & ~x.lo) && !(hi & ~x.hi); }
};
struct Edge {
  Bits extra;
  Word old;
};
using Graph = std::array<Bits, K>;
constexpr int M[] = {
    1,   2,   3,   6,   7,   8,   10,  11,  17,  21,  22,  23,  25,  26,  28,
    32,  33,  34,  36,  37,  42,  48,  56,  60,  61,  64,  66,  67,  69,  73,
    75,  76,  78,  81,  82,  83,  85,  93,  101, 107, 108, 111, 112, 113, 115,
    116, 118, 126, 127, 128, 130, 131, 136, 137, 139, 140, 142, 143, 144, 147};
struct Geometry {
  std::array<int, K> sites{};
  std::array<std::array<std::vector<Edge>, 4>, K> by;
  std::vector<std::array<int, 4>> aps;
  Geometry() {
    std::array<int, N + 1> old{}, outside{};
    old.fill(-1);
    int j = 0;
    for (int x : M)
      old[x] = j++;
    j = 0;
    for (int x = 1; x <= N; ++x)
      if (old[x] < 0) {
        outside[x] = j;
        sites[j++] = x;
      }
    for (int d = 1; 3 * d < N; ++d)
      for (int x = 1; x + 3 * d <= N; ++x) {
        std::array<int, 4> run = {x, x + d, x + 2 * d, x + 3 * d};
        aps.push_back(run);
        Edge e{};
        int last = -1;
        for (int a : run)
          if (old[a] >= 0)
            e.old |= Word{1} << old[a];
          else {
            last = outside[a];
            e.extra.add(last);
          }
        if (last < 0)
          std::abort();
        by[last][__builtin_popcountll(e.old)].push_back(e);
      }
  }
};
bool hit(const Word *es, int n, Word removed, int left, Word &witness) {
  Word packed = 0, first = 0;
  int k = 0;
  for (int i = 0; i < n; ++i) {
    Word e = es[i];
    if (e & removed)
      continue;
    if (!first)
      first = e;
    if (!(packed & e)) {
      packed |= e;
      if (++k > left)
        return false;
    }
  }
  if (!first) {
    witness = removed;
    return true;
  }
  for (Word e = first; e; e &= e - 1)
    if (hit(es, n, removed | (e & -e), left - 1, witness))
      return true;
  return false;
}
struct Search {
  const Geometry &g;
  int r, q;
  std::atomic<bool> &found;
  std::mutex &output;
  std::uint64_t nodes = 0, queries = 0;
  bool feasible(Bits s, Word &witness) {
    ++queries;
    Word forced = 0;
    std::array<int, K> selected;
    int m = 0;
    for (Bits b = s; b.any();) {
      int x = b.first();
      b.erase(x);
      selected[m++] = x;
      for (auto e : g.by[x][0])
        if (e.extra.subset(s))
          return false;
      for (auto e : g.by[x][1])
        if (e.extra.subset(s))
          forced |= e.old;
    }
    int left = r - __builtin_popcountll(forced);
    if (left < 0)
      return false;
    std::array<Word, 3528> es;
    int n = 0;
    Word used = 0;
    int disjoint = 0;
    for (int size = 2; size <= 3; ++size)
      for (int i = 0; i < m; ++i)
        for (const auto &e : g.by[selected[i]][size]) {
          if ((e.old & forced) || !e.extra.subset(s))
            continue;
          es[n++] = e.old;
          if (!(used & e.old)) {
            used |= e.old;
            if (++disjoint > left)
              return false;
          }
        }
    return hit(es.data(), n, forced, left, witness);
  }
  void result(Bits chosen) {
    if (found.load())
      return;
    Word d = 0;
    if (!feasible(chosen, d) || chosen.count() != q)
      std::abort();
    std::array<bool, N + 1> active{};
    int j = 0;
    for (int x : M) {
      active[x] = !(d & (Word{1} << j));
      ++j;
    }
    for (int x = 0; x < K; ++x)
      if (chosen.has(x))
        active[g.sites[x]] = true;
    for (auto e : g.aps)
      if (active[e[0]] && active[e[1]] && active[e[2]] && active[e[3]])
        std::abort();
    std::lock_guard<std::mutex> lock(output);
    if (found.exchange(true))
      return;
    std::cout << "SAT r " << r << " q " << q << " remove";
    for (int i = 0; i < 60; ++i)
      if (d & (Word{1} << i))
        std::cout << " " << M[i];
    std::cout << " add";
    for (int i = 0; i < K; ++i)
      if (chosen.has(i))
        std::cout << " " << g.sites[i];
    std::cout << std::endl;
  }
  static int color(Bits remaining, const Graph &G, std::array<int, K> &order,
                   std::array<int, K> &colors) {
    int c = 0, k = 0;
    while (remaining.any()) {
      ++c;
      Bits avail = remaining;
      while (avail.any()) {
        int x = avail.first();
        remaining.erase(x);
        avail.erase(x);
        avail = avail.without(G[x]);
        order[k] = x;
        colors[k++] = c;
      }
    }
    return k;
  }
  void explore(Bits prefix, Bits candidates, int need, const Graph &upper) {
    ++nodes;
    if (found.load(std::memory_order_relaxed) || candidates.count() < need)
      return;
    if (need == 1) {
      prefix.add(candidates.first());
      result(prefix);
      return;
    }
    std::array<int, K> order, colors;
    int m = color(candidates, upper, order, colors);
    if (colors[m - 1] < need)
      return;
    Graph G{};
    Bits tail = candidates;
    while (tail.any()) {
      int x = tail.first();
      tail.erase(x);
      Bits sx = prefix;
      sx.add(x);
      for (Bits b = tail.intersect(upper[x]); b.any();) {
        int y = b.first();
        b.erase(y);
        Bits s = sx;
        s.add(y);
        Word d;
        if (feasible(s, d)) {
          if (need == 2) {
            result(s);
            return;
          }
          G[x].add(y);
          G[y].add(x);
        }
      }
    }
    if (need == 2)
      return;
    m = color(candidates, G, order, colors);
    for (int i = m - 1; i >= 0 && colors[i] >= need; --i) {
      int x = order[i];
      candidates.erase(x);
      Bits sx = prefix;
      sx.add(x);
      explore(sx, candidates.intersect(G[x]), need - 1, G);
      if (found.load(std::memory_order_relaxed))
        return;
    }
  }
};
int main(int argc, char **argv) {
  if (argc < 3 || argc > 5)
    return 2;
  const int r = std::atoi(argv[1]), q = std::atoi(argv[2]);
  if (r < 0 || r > 60 || q < 1 || q > K)
    return 2;
  const int threads = argc >= 4 ? std::max(1, std::atoi(argv[3])) : 1;
  Geometry g;
  std::mutex output;
  std::atomic<bool> found(false);
  std::atomic<int> cursor(0);
  Search init{g, r, q, found, output};
  std::vector<std::pair<int, int>> sorted;
  for (int x = 0; x < K; ++x) {
    Bits s{};
    s.add(x);
    Word d;
    for (int b = 0; b <= r; ++b) {
      init.r = b;
      if (init.feasible(s, d)) {
        sorted.push_back({-b, x});
        break;
      }
    }
  }
  std::sort(sorted.begin(), sorted.end());
  Graph all{};
  Bits allowed;
  for (auto [cost, x] : sorted) {
    (void)cost;
    allowed.add(x);
  }
  for (auto [cost, x] : sorted) {
    (void)cost;
    all[x] = allowed;
    all[x].erase(x);
  }
  if (argc == 5) {
    std::ifstream f(argv[4]);
    std::string line;
    int tried = 0;
    Search search{g, r, q, found, output};
    while (!found.load() && std::getline(f, line)) {
      std::istringstream xs(line);
      int y;
      Bits prefix{};
      while (xs >> y) {
        auto i = std::find(g.sites.begin(), g.sites.end(), y);
        if (i == g.sites.end())
          return 2;
        prefix.add(int(i - g.sites.begin()));
      }
      if (!prefix.any() || prefix.count() > q)
        return 2;
      ++tried;
      Word d;
      if (!search.feasible(prefix, d))
        continue;
      if (prefix.count() == q) {
        search.result(prefix);
        break;
      }
      Bits good{};
      for (Bits b = allowed.without(prefix); b.any();) {
        int x = b.first();
        b.erase(x);
        Bits s = prefix;
        s.add(x);
        if (search.feasible(s, d))
          good.add(x);
      }
      search.explore(prefix, good, q - prefix.count(), all);
    }
    std::cout << (found.load() ? "FOUND" : "NO EXTENSION OF SUPPLIED PREFIXES")
              << " r " << r << " q " << q << " prefixes " << tried
              << " queries " << search.queries << std::endl;
    return 0;
  }
  std::atomic<std::uint64_t> totalNodes(0), totalQueries(0);
  auto go = [&]() {
    Search search{g, r, q, found, output};
    int pos;
    while (!found.load() && (pos = cursor.fetch_add(1)) < int(sorted.size())) {
      int x = sorted[pos].second;
      Bits p{}, good{};
      p.add(x);
      if (q == 1) {
        search.result(p);
        break;
      }
      for (int j = pos + 1; j < int(sorted.size()); ++j) {
        int y = sorted[j].second;
        Bits s = p;
        s.add(y);
        Word d;
        if (search.feasible(s, d))
          good.add(y);
      }
      search.explore(p, good, q - 1, all);
      std::lock_guard<std::mutex> lock(output);
      std::cout << "anchor " << pos + 1 << "/" << sorted.size() << " site "
                << g.sites[x] << " worker nodes " << search.nodes << " queries "
                << search.queries << std::endl;
    }
    totalNodes += search.nodes;
    totalQueries += search.queries;
  };
  std::vector<std::thread> workers;
  for (int i = 0; i < threads; ++i)
    workers.emplace_back(go);
  for (auto &t : workers)
    t.join();
  std::cout << (found.load() ? "FOUND" : "UNSAT") << " r " << r << " q " << q
            << " nodes " << totalNodes << " queries " << totalQueries
            << std::endl;
}
