#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <random>
#include <string>
#include <thread>
#include <vector>

// Ultra-fast bitboard triangle-free k-chromatic graph searcher (n <= 64, k <= 7)
// Uses exact DSATUR + forward-checking bitboard k-coloring solver + CEGAR pool
// of discovered (k-1)-colorings + triangle-free edge-swap/rewire local search.

struct Graph {
    int n;
    uint64_t adj[64];

    Graph(int n_ = 0) : n(n_) { std::memset(adj, 0, sizeof(adj)); }

    inline bool has_edge(int u, int v) const { return (adj[u] >> v) & 1ULL; }
    inline void add_edge(int u, int v) {
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    }
    inline void del_edge(int u, int v) {
        adj[u] &= ~(1ULL << v);
        adj[v] &= ~(1ULL << u);
    }
    inline int edge_count() const {
        int s = 0;
        for (int i = 0; i < n; ++i) s += __builtin_popcountll(adj[i]);
        return s / 2;
    }
    inline bool is_triangle_free() const {
        for (int u = 0; u < n; ++u) {
            uint64_t nb = adj[u];
            while (nb) {
                int v = __builtin_ctzll(nb);
                nb &= nb - 1;
                if (v > u && (adj[u] & adj[v])) return false;
            }
        }
        return true;
    }

    std::string to_graph6() const {
        std::string out;
        out.push_back(char(n + 63));
        int bit = 0, acc = 0;
        for (int j = 1; j < n; ++j) {
            for (int i = 0; i < j; ++i) {
                acc = (acc << 1) | (has_edge(i, j) ? 1 : 0);
                if (++bit == 6) {
                    out.push_back(char(acc + 63));
                    bit = 0;
                    acc = 0;
                }
            }
        }
        if (bit > 0) {
            acc <<= (6 - bit);
            out.push_back(char(acc + 63));
        }
        return out;
    }

    static Graph from_graph6(const std::string &s) {
        int n = int(s[0]) - 63;
        Graph g(n);
        int pos = 1, bit = 0, cur = 0;
        for (int j = 1; j < n; ++j) {
            for (int i = 0; i < j; ++i) {
                if (bit == 0) {
                    cur = int(s[pos++]) - 63;
                    bit = 6;
                }
                --bit;
                if ((cur >> bit) & 1) g.add_edge(i, j);
            }
        }
        return g;
    }
};

// Exact fast bitboard q-coloring solver with DSATUR + forward checking + symmetry breaking.
struct ColorSolver {
    int n, q;
    const uint64_t *adj;
    uint8_t col[64];
    uint64_t nodes_visited;
    uint64_t node_limit;
    bool aborted;

    bool dfs(uint64_t uncolored, const uint8_t avail[64], int used_colors) {
        ++nodes_visited;
        if (node_limit && nodes_visited >= node_limit) {
            aborted = true;
            return false;
        }
        if (uncolored == 0) return true;

        // Pick uncolored vertex with minimum popcount(avail[v]), breaking ties by max degree in uncolored
        int best_v = -1;
        int best_cnt = 100;
        int best_deg = -1;
        uint64_t m = uncolored;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            int cnt = __builtin_popcount(avail[v]);
            if (cnt == 0) return false;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_v = v;
                best_deg = __builtin_popcountll(adj[v] & uncolored);
                if (cnt == 1) break;
            } else if (cnt == best_cnt) {
                int d = __builtin_popcountll(adj[v] & uncolored);
                if (d > best_deg) {
                    best_deg = d;
                    best_v = v;
                }
            }
        }

        uint8_t mask = avail[best_v];
        // Symmetry breaking: only try at most ONE new unused color (used_colors)
        int max_c = std::min(q, used_colors + 1);
        uint64_t next_uncol = uncolored & ~(1ULL << best_v);
        uint64_t nb_uncol = adj[best_v] & next_uncol;

        for (int c = 0; c < max_c; ++c) {
            if (!((mask >> c) & 1)) continue;
            col[best_v] = uint8_t(c);
            uint8_t navail[64];
            std::memcpy(navail, avail, n);
            uint8_t clear_bit = uint8_t(~(1u << c));
            bool ok = true;
            uint64_t nb = nb_uncol;
            while (nb) {
                int u = __builtin_ctzll(nb);
                nb &= nb - 1;
                navail[u] &= clear_bit;
                if (navail[u] == 0) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                int nu = (c == used_colors) ? (used_colors + 1) : used_colors;
                if (dfs(next_uncol, navail, nu)) return true;
                if (aborted) return false;
            }
        }
        return false;
    }

    // Returns: 1 = SAT (col[] filled), 0 = UNSAT (exact!), -1 = hit node_limit
    int solve(const Graph &g, int q_, uint64_t limit = 0) {
        n = g.n;
        q = q_;
        adj = g.adj;
        nodes_visited = 0;
        node_limit = limit;
        aborted = false;

        uint8_t avail[64];
        uint8_t full = uint8_t((1u << q) - 1u);
        for (int i = 0; i < n; ++i) avail[i] = full;

        // Start from highest-degree vertex v0 -> color 0, and its highest-degree neighbor v1 -> color 1
        int v0 = 0;
        for (int i = 1; i < n; ++i)
            if (__builtin_popcountll(adj[i]) > __builtin_popcountll(adj[v0])) v0 = i;

        uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        col[v0] = 0;
        all &= ~(1ULL << v0);
        uint64_t nb0 = adj[v0];
        int v1 = -1, best_d1 = -1;
        while (nb0) {
            int u = __builtin_ctzll(nb0);
            nb0 &= nb0 - 1;
            avail[u] &= ~1u;
            int d = __builtin_popcountll(adj[u]);
            if (d > best_d1) { best_d1 = d; v1 = u; }
        }
        int used = 1;
        if (v1 != -1) {
            col[v1] = 1;
            all &= ~(1ULL << v1);
            uint64_t nb1 = adj[v1] & all;
            while (nb1) {
                int u = __builtin_ctzll(nb1);
                nb1 &= nb1 - 1;
                avail[u] &= ~2u;
                if (avail[u] == 0) return 0;
            }
            used = 2;
        }
        bool sat = dfs(all, avail, used);
        if (sat) return 1;
        if (aborted) return -1;
        return 0;
    }
};

struct ColoringMask {
    uint64_t cls[7];
    int q;
    void from_col(const uint8_t col[64], int n, int q_) {
        q = q_;
        for (int c = 0; c < 7; ++c) cls[c] = 0;
        for (int i = 0; i < n; ++i) cls[col[i]] |= (1ULL << i);
    }
    // Check if coloring is valid on graph g (0 monochromatic edges)
    inline bool valid_on(const Graph &g) const {
        for (int c = 0; c < q; ++c) {
            uint64_t m = cls[c];
            while (m) {
                int u = __builtin_ctzll(m);
                m &= m - 1;
                if (g.adj[u] & m) return false;
            }
        }
        return true;
    }
    // Count monochromatic edges on g
    inline int conflicts_on(const Graph &g) const {
        int tot = 0;
        for (int c = 0; c < q; ++c) {
            uint64_t m = cls[c];
            while (m) {
                int u = __builtin_ctzll(m);
                m &= m - 1;
                tot += __builtin_popcountll(g.adj[u] & m);
            }
        }
        return tot;
    }
};

// Saturate graph greedily into maximal triangle-free graph (optionally preferring edges killing pool)
void saturate_tf(Graph &g, std::mt19937_64 &rng, const std::vector<ColoringMask> *pool = nullptr) {
    int n = g.n;
    std::vector<std::pair<int, int>> cands;
    cands.reserve(n * n / 4);
    for (int u = 0; u < n; ++u) {
        uint64_t non_nb = ((1ULL << n) - 1ULL) & ~g.adj[u] & ~(1ULL << u);
        non_nb >>= (u + 1);
        int base = u + 1;
        while (non_nb) {
            int off = __builtin_ctzll(non_nb);
            int v = base + off;
            non_nb &= non_nb - 1;
            if ((g.adj[u] & g.adj[v]) == 0) {
                cands.push_back({u, v});
            }
        }
    }
    if (cands.empty()) return;
    if (!pool || pool->empty()) {
        std::shuffle(cands.begin(), cands.end(), rng);
        for (auto [u, v] : cands) {
            if ((g.adj[u] & g.adj[v]) == 0) g.add_edge(u, v);
        }
        return;
    }
    // Score each candidate edge by how many surviving pool colorings it kills
    while (!cands.empty()) {
        int best_idx = -1, best_sc = -1;
        for (int i = 0; i < (int)cands.size(); ++i) {
            auto [u, v] = cands[i];
            if ((g.adj[u] & g.adj[v]) != 0) continue;
            int sc = 0;
            uint64_t pair_mask = (1ULL << u) | (1ULL << v);
            for (const auto &cm : *pool) {
                for (int c = 0; c < cm.q; ++c) {
                    if ((cm.cls[c] & pair_mask) == pair_mask) {
                        ++sc;
                        break;
                    }
                }
            }
            if (sc > best_sc || (sc == best_sc && (rng() & 3) == 0)) {
                best_sc = sc;
                best_idx = i;
            }
        }
        if (best_idx == -1) break;
        auto [u, v] = cands[best_idx];
        g.add_edge(u, v);
        // Filter remaining
        std::vector<std::pair<int, int>> next;
        for (auto [a, b] : cands) {
            if (!g.has_edge(a, b) && (g.adj[a] & g.adj[b]) == 0) next.push_back({a, b});
        }
        cands.swap(next);
    }
}

// Triangle-free edge-add move: add non-edge (u,v), resolve every common neighbor w by deleting (u,w) or (v,w),
// then saturate.
Graph apply_tf_swap(const Graph &g, int u, int v, std::mt19937_64 &rng,
                    const std::vector<ColoringMask> *pool = nullptr, bool random_dir = false) {
    Graph h = g;
    uint64_t common = h.adj[u] & h.adj[v];
    while (common) {
        int w = __builtin_ctzll(common);
        common &= common - 1;
        bool del_u;
        if (random_dir) {
            del_u = (rng() & 1);
        } else {
            // Prefer deleting edge incident to higher degree vertex or less critical
            int du = __builtin_popcountll(h.adj[u]);
            int dv = __builtin_popcountll(h.adj[v]);
            del_u = (du > dv) ? true : (dv > du ? false : bool(rng() & 1));
        }
        if (del_u) h.del_edge(u, w);
        else h.del_edge(v, w);
    }
    h.add_edge(u, v);
    saturate_tf(h, rng, pool);
    return h;
}

std::atomic<bool> g_found(false);
std::string g_found_g6;

void worker(int tid, int target_n, int q, const std::vector<Graph> &seeds, int max_seconds) {
    std::mt19937_64 rng(0x9e3779b97f4a7c15ULL ^ (uint64_t(tid + 1) * 1000003ULL));
    ColorSolver solver;
    auto t_start = std::chrono::steady_clock::now();

    uint64_t best_nodes = 0;
    int best_pool_dead = 0;
    int restarts = 0;
    uint64_t total_steps = 0;

    while (!g_found.load(std::memory_order_relaxed)) {
        auto now = std::chrono::steady_clock::now();
        if (std::chrono::duration_cast<std::chrono::seconds>(now - t_start).count() >= max_seconds) break;
        ++restarts;

        Graph cur(target_n);
        if (!seeds.empty() && (restarts % 3 != 0)) {
            cur = seeds[rng() % seeds.size()];
            // Perturb slightly for diversity
            int pert = (restarts <= (int)seeds.size()) ? 0 : (1 + int(rng() % 5));
            for (int p = 0; p < pert; ++p) {
                int u = int(rng() % target_n), v = int(rng() % target_n);
                if (u != v && !cur.has_edge(u, v)) cur = apply_tf_swap(cur, u, v, rng, nullptr, true);
            }
        } else {
            // Random maximal triangle-free graph
            saturate_tf(cur, rng, nullptr);
        }

        std::vector<ColoringMask> pool;
        pool.reserve(128);
        const int MAX_POOL = 96;

        int res = solver.solve(cur, q);
        if (res == 0) {
            if (!g_found.exchange(true)) {
                g_found_g6 = cur.to_graph6();
                std::printf("!!! FOUND UNSAT (k=%d, n=%d) on thread %d (seed)! g6=%s edges=%d\n",
                            q + 1, target_n, tid, g_found_g6.c_str(), cur.edge_count());
                std::fflush(stdout);
            }
            return;
        }
        ColoringMask cm;
        cm.from_col(solver.col, target_n, q);
        pool.push_back(cm);

        uint64_t cur_nodes = solver.nodes_visited;
        int stag = 0;

        for (int step = 0; step < 3000 && !g_found.load(std::memory_order_relaxed); ++step) {
            ++total_steps;
            if ((step & 63) == 0) {
                auto n2 = std::chrono::steady_clock::now();
                if (std::chrono::duration_cast<std::chrono::seconds>(n2 - t_start).count() >= max_seconds) break;
            }

            // Pick a surviving coloring from pool (prefer the most recent one!)
            int target_cidx = -1;
            for (int i = (int)pool.size() - 1; i >= 0; --i) {
                if (pool[i].valid_on(cur)) {
                    target_cidx = i;
                    break;
                }
            }

            if (target_cidx == -1) {
                // ALL pool colorings are dead! Run exact solver!
                int r = solver.solve(cur, q);
                cur_nodes = solver.nodes_visited;
                if (cur_nodes > best_nodes) {
                    best_nodes = cur_nodes;
                    if (tid == 0 || best_nodes >= 2000) {
                        std::printf("[T%d r=%d s=%d] NEW MAX NODES=%llu edges=%d pool=%zu\n",
                                    tid, restarts, step, (unsigned long long)best_nodes,
                                    cur.edge_count(), pool.size());
                        std::fflush(stdout);
                    }
                }
                if (r == 0) {
                    if (!g_found.exchange(true)) {
                        g_found_g6 = cur.to_graph6();
                        std::printf("!!! FOUND UNSAT (k=%d, n=%d) on thread %d step=%d! g6=%s edges=%d\n",
                                    q + 1, target_n, tid, step, g_found_g6.c_str(), cur.edge_count());
                        std::fflush(stdout);
                    }
                    return;
                }
                ColoringMask ncm;
                ncm.from_col(solver.col, target_n, q);
                if ((int)pool.size() >= MAX_POOL) {
                    pool.erase(pool.begin());
                }
                pool.push_back(ncm);
                if ((int)pool.size() > best_pool_dead) best_pool_dead = (int)pool.size();
                target_cidx = (int)pool.size() - 1;
                stag = 0;
            }

            // Collect all non-edges inside color classes of pool[target_cidx]
            const ColoringMask &tcm = pool[target_cidx];
            std::vector<std::pair<int, int>> move_pairs;
            move_pairs.reserve(128);
            for (int c = 0; c < q; ++c) {
                uint64_t m = tcm.cls[c];
                int verts[64], cnt = 0;
                while (m) { verts[cnt++] = __builtin_ctzll(m); m &= m - 1; }
                for (int a = 0; a < cnt; ++a)
                    for (int b = a + 1; b < cnt; ++b)
                        move_pairs.push_back({verts[a], verts[b]});
            }
            if (move_pairs.empty()) break;
            std::shuffle(move_pairs.begin(), move_pairs.end(), rng);

            int sample_sz = std::min((int)move_pairs.size(), 45);
            Graph best_h = cur;
            int best_surv = 1000000;
            int best_edges = -1;
            int best_min_cn = 1000000;

            for (int mi = 0; mi < sample_sz; ++mi) {
                auto [u, v] = move_pairs[mi];
                int cn = __builtin_popcountll(cur.adj[u] & cur.adj[v]);
                if (cn > 5 && mi > 10) continue; // prefer small disruptions
                Graph h = apply_tf_swap(cur, u, v, rng, &pool, (stag > 15));
                int surv = 0;
                for (const auto &pm : pool) {
                    if (pm.valid_on(h)) ++surv;
                }
                int ec = h.edge_count();
                if (surv < best_surv || (surv == best_surv && ec > best_edges) ||
                    (surv == best_surv && ec == best_edges && cn < best_min_cn)) {
                    best_surv = surv;
                    best_edges = ec;
                    best_min_cn = cn;
                    best_h = h;
                }
            }

            if (best_surv == 0 || best_surv < 2 || (rng() % 100) < 25) {
                cur = best_h;
                if (best_surv > 0) ++stag;
            } else {
                // Random kick to escape local minimum
                auto [u, v] = move_pairs[rng() % move_pairs.size()];
                cur = apply_tf_swap(cur, u, v, rng, nullptr, true);
                ++stag;
            }

            if (stag > 60) {
                // Partial restart: clear half of pool and kick 4 edges
                if (pool.size() > 16) pool.erase(pool.begin(), pool.begin() + pool.size() / 2);
                for (int k = 0; k < 4; ++k) {
                    int u = int(rng() % target_n), v = int(rng() % target_n);
                    if (u != v && !cur.has_edge(u, v)) cur = apply_tf_swap(cur, u, v, rng, nullptr, true);
                }
                stag = 0;
            }
        }
    }
    std::printf("[T%d DONE] restarts=%d steps=%llu best_nodes=%llu best_pool=%d\n",
                tid, restarts, (unsigned long long)total_steps, (unsigned long long)best_nodes, best_pool_dead);
    std::fflush(stdout);
}

int main(int argc, char **argv) {
    int target_n = (argc > 1) ? std::atoi(argv[1]) : 39;
    int q = (argc > 2) ? std::atoi(argv[2]) : 5;
    int secs = (argc > 3) ? std::atoi(argv[3]) : 30;
    int threads = (argc > 4) ? std::atoi(argv[4]) : 8;
    std::string seed_g6 = (argc > 5) ? argv[5] : "";

    std::vector<Graph> seeds;
    if (!seed_g6.empty()) {
        Graph base = Graph::from_graph6(seed_g6);
        std::printf("Loaded seed graph: n=%d, m=%d, tf=%d\n", base.n, base.edge_count(), base.is_triangle_free());
        ColorSolver cs;
        int r = cs.solve(base, q);
        std::printf("Seed exact %d-col: res=%d, nodes=%llu\n", q, r, (unsigned long long)cs.nodes_visited);
        if (base.n == target_n) {
            seeds.push_back(base);
        } else if (base.n == target_n + 1) {
            // Generate all 1-vertex deletions + saturations
            std::mt19937_64 rng(12345);
            for (int del = 0; del < base.n; ++del) {
                Graph sub(target_n);
                int map[64];
                int idx = 0;
                for (int i = 0; i < base.n; ++i) map[i] = (i == del) ? -1 : idx++;
                for (int i = 0; i < base.n; ++i) {
                    if (i == del) continue;
                    for (int j = i + 1; j < base.n; ++j) {
                        if (j == del) continue;
                        if (base.has_edge(i, j)) sub.add_edge(map[i], map[j]);
                    }
                }
                saturate_tf(sub, rng, nullptr);
                seeds.push_back(sub);
            }
            std::printf("Generated %zu saturated %d-vertex seeds from %d-vertex base\n",
                        seeds.size(), target_n, base.n);
        }
    }

    std::printf("Starting search: target_n=%d, forbid %d-coloring (target chi>=%d), secs=%d, threads=%d\n",
                target_n, q, q + 1, secs, threads);
    std::fflush(stdout);

    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) {
        pool.emplace_back(worker, t, target_n, q, std::cref(seeds), secs);
    }
    for (auto &th : pool) th.join();

    if (g_found.load()) {
        std::printf("SUCCESS g6=%s\n", g_found_g6.c_str());
        return 0;
    }
    std::printf("NO_WITNESS_FOUND_IN_BUDGET\n");
    return 1;
}
