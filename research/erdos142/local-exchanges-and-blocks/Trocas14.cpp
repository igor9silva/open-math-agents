// Baseline search uses only the original seed. The optional --restore pruning
// uses the independently computed F(13)=11.
// Every decision concerns one fixed set of 60 old positions in [1,147].
// A candidate set of inserted sites generates old 1-, 2-, or 3-site
// blockers. All blockers must be hit, or a four-term progression survives.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
using Word = std::uint64_t;
constexpr int N = 147, K = 87;
constexpr std::array<int, 60> M = {
    1,   2,   3,   6,   7,   8,   10,  11,  17,  21,  22,  23,  25,  26,  28,
    32,  33,  34,  36,  37,  42,  48,  56,  60,  61,  64,  66,  67,  69,  73,
    75,  76,  78,  81,  82,  83,  85,  93,  101, 107, 108, 111, 112, 113, 115,
    116, 118, 126, 127, 128, 130, 131, 136, 137, 139, 140, 142, 143, 144, 147};
struct Bits {
  Word lo = 0, hi = 0;
  bool any() const { return lo || hi; }
  bool subset(Bits x) const { return !(lo & ~x.lo) && !(hi & ~x.hi); }
  bool has(int x) const { return ((x < 64 ? lo : hi) >> (x % 64)) & 1; }
  void add(int x) { (x < 64 ? lo : hi) |= Word{1} << (x % 64); }
  void erase(int x) { (x < 64 ? lo : hi) &= ~(Word{1} << (x % 64)); }
  int first() const {
    return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll(hi);
  }
  int pop() {
    int x = first();
    erase(x);
    return x;
  }
  int count() const {
    return __builtin_popcountll(lo) + __builtin_popcountll(hi);
  }
  Bits intersect(Bits b) const { return {lo & b.lo, hi & b.hi}; }
  Bits without(Bits b) const { return {lo & ~b.lo, hi & ~b.hi}; }
  void combine(Bits b) {
    lo |= b.lo;
    hi |= b.hi;
  }
};
using Graph = std::array<Bits, K>;
struct Three {
  Word forced = 0;
  Bits forbidden;
};
struct Geometry {
  std::array<int, K> site{};
  std::array<std::vector<Bits>, 60> incident;
  std::array<std::vector<Word>, K> one;
  std::array<std::array<std::vector<Word>, K>, K> pair;
  std::vector<Three> triples;
  std::array<int, K> bin2{}, bin3{};
  std::vector<std::array<int, 4>> aps;
  int index(int a, int b, int c) const {
    int lo = std::min(std::min(a, b), c), hi = std::max(std::max(a, b), c);
    return bin3[hi] + bin2[a + b + c - lo - hi] + lo;
  }
  Geometry() : triples(K * (K - 1) * (K - 2) / 6) {
    std::array<int, N + 1> old{}, out{};
    old.fill(-1);
    for (int j = 0; j < 60; ++j)
      old[M[j]] = j;
    int next = 0;
    for (int i = 1; i <= N; ++i)
      if (old[i] < 0) {
        out[i] = next;
        site[next++] = i;
      }
    for (int a = 0; a < K; ++a) {
      bin2[a] = a * (a - 1) / 2;
      bin3[a] = a * (a - 1) * (a - 2) / 6;
    }
    for (int d = 1; 3 * d < N; ++d)
      for (int a = 1; a + 3 * d <= N; ++a) {
        std::array<int, 4> run = {a, a + d, a + 2 * d, a + 3 * d};
        aps.push_back(run);
        int z[4], count = 0;
        Word mask = 0;
        for (int x : run) {
          if (old[x] >= 0)
            mask |= Word{1} << old[x];
          else
            z[count++] = out[x];
        }
        Bits fresh;
        for (int k = 0; k < count; ++k)
          fresh.add(z[k]);
        for (Word rem = mask; rem; rem &= rem - 1)
          incident[__builtin_ctzll(rem)].push_back(fresh);
        if (count == 1)
          one[z[0]].push_back(mask);
        else if (count == 2) {
          pair[z[0]][z[1]].push_back(mask);
          pair[z[1]][z[0]].push_back(mask);
        } else if (count == 3)
          triples[index(z[0], z[1], z[2])].forced |= mask;
        else if (count == 4)
          for (int i = 0; i < 4; ++i) {
            int a = z[(i + 1) % 4], b = z[(i + 2) % 4], c = z[(i + 3) % 4];
            triples[index(a, b, c)].forbidden.add(z[i]);
          }
        else
          std::abort();
      }
    if (aps.size() != 3528 || next != K)
      std::abort();
  }
};
struct Snapshot {
  int n = 0, two = 0, three = 0;
  Word forced = 0;
  Bits forbidden;
};
struct State {
  const Geometry &g;
  Snapshot used;
  Word eligible = (Word{1} << 60) - 1;
  std::array<int, K> added{};
  std::array<Word, 3528> e2, e3; // each original AP contributes at most once
  explicit State(const Geometry &graph) : g(graph) {}
  template <bool build> bool push(int x) {
    if (used.forbidden.has(x))
      return false;
    for (int j = 0; j < used.n; ++j) {
      int v = added[j];
      for (Word e : g.pair[v][x])
        e2[used.two++] = e;
      for (int k = 0; k < j; ++k) {
        const Three &t = g.triples[g.index(added[k], v, x)];
        used.forced |= t.forced;
        if constexpr (build)
          used.forbidden.combine(t.forbidden);
      }
    }
    for (Word e : g.one[x])
      e3[used.three++] = e;
    added[used.n++] = x;
    return true;
  }
  bool hit(Word deleted, int left, Word &witness) const {
    Word covered = deleted, first = 0;
    int n = 0;
    for (int i = 0; i < used.two; ++i) {
      Word e = e2[i] & eligible;
      if (!e)
        return false;
      if (deleted & e)
        continue;
      if (!first)
        first = e;
      if (!(covered & e)) {
        covered |= e;
        if (++n > left)
          return false;
      }
    }
    for (int i = 0; i < used.three; ++i) {
      Word e = e3[i] & eligible;
      if (!e)
        return false;
      if (deleted & e)
        continue;
      if (!first)
        first = e;
      if (!(covered & e)) {
        covered |= e;
        if (++n > left)
          return false;
      }
    }
    if (!first) {
      witness = deleted;
      return true;
    }
    for (Word e = first; e; e &= e - 1)
      if (hit(deleted | (e & -e), left - 1, witness))
        return true;
    return false;
  }
  bool feasible(int r, Word &witness) const {
    int left = r - __builtin_popcountll(used.forced);
    return left >= 0 && !(used.forced & ~eligible) &&
           hit(used.forced, left, witness);
  }
};
struct Search {
  const Geometry &g;
  int budget, target;
  std::atomic<bool> &found;
  std::mutex &output;
  bool restore;
  State state;
  std::uint64_t nodes = 0, queries = 0;
  Search(const Geometry &geom, int r, int q, std::atomic<bool> &f,
         std::mutex &m, bool use_restore)
      : g(geom), budget(r), target(q), found(f), output(m),
        restore(use_restore), state(g) {}
  bool test(int x, Word &d) {
    Snapshot prev = state.used;
    ++queries;
    bool ok = state.push<false>(x) && state.feasible(budget, d);
    state.used = prev;
    return ok;
  }
  void result(int last, Word d) {
    std::array<bool, N + 1> on{};
    for (int j = 0; j < 60; ++j)
      on[M[j]] = !(d & (Word{1} << j));
    Bits chosen;
    for (int j = 0; j < state.used.n; ++j)
      chosen.add(state.added[j]);
    chosen.add(last);
    if (chosen.count() != target || __builtin_popcountll(d) > budget)
      std::abort();
    for (Bits b = chosen; b.any();)
      on[g.site[b.pop()]] = true;
    for (auto a : g.aps)
      if (on[a[0]] && on[a[1]] && on[a[2]] && on[a[3]])
        std::abort();
    std::lock_guard<std::mutex> lock(output);
    if (found.exchange(true))
      return;
    std::cout << "SAT r " << budget << " q " << target << " remove";
    for (int j = 0; j < 60; ++j)
      if (d & (Word{1} << j))
        std::cout << " " << M[j];
    std::cout << " add";
    for (Bits b = chosen; b.any();)
      std::cout << " " << g.site[b.pop()];
    std::cout << std::endl;
  }
  static int color(Bits rem, const Graph &edges, std::array<int, K> &order,
                   std::array<int, K> &colors) {
    int c = 0, m = 0;
    while (rem.any()) {
      ++c;
      Bits layer = rem;
      while (layer.any()) {
        int x = layer.pop();
        rem.erase(x);
        layer = layer.without(edges[x]);
        order[m] = x;
        colors[m++] = c;
      }
    }
    return m;
  }

  // At budget 14, restoring one old site and discarding <=2 new sites
  // from 14 insertions would give >=12 insertions at budget 13. The
  // independent radius-13 run ruled this out. Test this necessary condition
  // against a superset of the new sites that any descendant might use.
  Word indispensable(Bits possible) const {
    constexpr int t = 2;
    Word keep = state.eligible;
    for (Word rem = keep; rem; rem &= rem - 1) {
      int j = __builtin_ctzll(rem);
      Bits es[200], packed{};
      int n = 0, m = 0, total = 0;
      for (Bits e : g.incident[j]) {
        if (!e.subset(possible))
          continue;
        if (n >= 200)
          std::abort();
        es[n++] = e;
        if (e.count() < m || n == 1) {
          m = e.count();
          std::swap(es[0], es[n - 1]);
        }
        if (!e.intersect(packed).any()) {
          packed.combine(e);
          if (++total > t)
            break;
        }
      }
      if (total > t)
        continue;
      bool can = !n;
      if (t > 0 && n) {
        for (Bits b = es[0]; b.any() && !can;) {
          int x = b.pop();
          Bits intersection = possible;
          bool uncovered = false;
          for (int i = 1; i < n; ++i)
            if (!es[i].has(x)) {
              uncovered = true;
              if (t == 1) {
                intersection = {};
                break;
              }
              intersection = intersection.intersect(es[i]);
              if (!intersection.any())
                break;
            }
          if (!uncovered || intersection.any())
            can = true;
        }
      }
      if (can)
        keep &= ~(Word{1} << j);
    }
    return keep;
  }
  struct Restore {
    Word &target;
    Word value;
    ~Restore() { target = value; }
  };
  void explore(Bits candidates, int need, const Graph &upper) {
    ++nodes;
    if (found.load(std::memory_order_relaxed) || candidates.count() < need)
      return;
    if (need == 1) {
      for (Bits b = candidates; b.any();) {
        int x = b.pop();
        Word d;
        if (test(x, d)) {
          result(x, d);
          break;
        }
      }
      return;
    }
    std::array<int, K> order, colors;
    int m = color(candidates, upper, order, colors);
    if (colors[m - 1] < need)
      return;
    Restore guard{state.eligible, state.eligible};
    if (restore && state.used.n + candidates.count() <= target + 18 &&
        need >= 3) {
      Bits possible = candidates;
      for (int i = 0; i < state.used.n; ++i)
        possible.add(state.added[i]);
      state.eligible = indispensable(possible);
      if (__builtin_popcountll(state.eligible) < budget)
        return;
      Word witness;
      if (!state.feasible(budget, witness))
        return;
    }
    Graph edges{};
    Bits tail = candidates;
    const Snapshot prior = state.used;
    while (tail.any()) {
      int x = tail.pop();
      if (!state.push<true>(x))
        std::abort();
      for (Bits rest = tail.intersect(upper[x]); rest.any();) {
        int y = rest.pop();
        Word d;
        if (test(y, d)) {
          if (need == 2) {
            result(y, d);
            state.used = prior;
            return;
          }
          edges[x].add(y);
          edges[y].add(x);
        }
      }
      state.used = prior;
    }
    if (need == 2)
      return;
    m = color(candidates, edges, order, colors);
    for (int j = m - 1; j >= 0 && colors[j] >= need; --j) {
      int x = order[j];
      candidates.erase(x);
      if (!state.push<true>(x))
        std::abort();
      explore(candidates.intersect(edges[x]), need - 1, edges);
      state.used = prior;
      if (found.load(std::memory_order_relaxed))
        return;
    }
  }
};
int main(int argc, char **argv) {
  if (argc != 4 && argc != 5) {
    std::cerr << "Usage: verifier THREADS START END [--restore]\n"
              << "Half-open zero-based range of leading sites, from 0 to 87.\n";
    return 2;
  }
  constexpr int r = 14, q = 14;
  int threads = std::atoi(argv[1]), start = std::atoi(argv[2]),
      end = std::atoi(argv[3]);
  const bool restore = argc == 5;
  if (threads < 1 || start < 0 || end > K || end <= start ||
      (restore && std::string(argv[4]) != "--restore"))
    return 2;
  Geometry g;
  std::mutex out;
  std::atomic<bool> found(false);
  std::atomic<int> cursor(start);
  std::vector<std::pair<int, int>> sorted;
  State single(g);
  for (int x = 0; x < K; ++x) {
    single.used = {};
    single.push<true>(x);
    Word d;
    for (int b = 0; b <= r; ++b)
      if (single.feasible(b, d)) {
        sorted.push_back({-b, x});
        break;
      }
  }
  std::sort(sorted.begin(), sorted.end());
  Graph all{};
  Bits allowed;
  for (auto p : sorted)
    allowed.add(p.second);
  for (auto p : sorted) {
    all[p.second] = allowed;
    all[p.second].erase(p.second);
  }
  std::atomic<std::uint64_t> queries(0), nodes(0);
  auto worker = [&]() {
    Search search(g, r, q, found, out, restore);
    int i;
    while (!found.load() &&
           (i = cursor.fetch_add(1)) < std::min(end, int(sorted.size()))) {
      int x = sorted[i].second;
      search.state.used = {};
      if (q == 1) {
        Word d;
        if (!search.test(x, d))
          std::abort();
        search.result(x, d);
        break;
      }
      search.state.push<true>(x);
      Bits good;
      for (int j = i + 1; j < int(sorted.size()); ++j) {
        int y = sorted[j].second;
        Word d;
        if (search.test(y, d))
          good.add(y);
      }
      search.explore(good, q - 1, all);
      std::lock_guard<std::mutex> lock(out);
      std::cout << "anchor " << i + 1 << "/" << sorted.size() << " site "
                << g.site[x] << " worker nodes " << search.nodes << " queries "
                << search.queries << std::endl;
    }
    queries += search.queries;
    nodes += search.nodes;
  };
  std::vector<std::thread> workers;
  for (int i = 0; i < threads; ++i)
    workers.emplace_back(worker);
  for (auto &t : workers)
    t.join();
  const bool full = start == 0 && end >= int(sorted.size());
  std::cout << (found.load() ? "FOUND"
                             : (full ? "UNSAT" : "NO SOLUTION IN ANCHOR RANGE"))
            << " r " << r << " q " << q << " nodes " << nodes << " queries "
            << queries << std::endl;
}
