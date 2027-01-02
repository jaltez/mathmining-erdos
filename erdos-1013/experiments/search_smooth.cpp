#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <thread>
#include <vector>

// Exact bitboard triangle-free k-chromatic graph searcher using smooth
// #q-colorings / search-tree-difficulty gradient + CEGAR + max-degree cap
// (eliminating the Mantel bipartite trap).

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
    inline int max_deg() const {
        int md = 0;
        for (int i = 0; i < n; ++i) {
            int d = __builtin_popcountll(adj[i]);
            if (d > md) md = d;
        }
        return md;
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

struct ColorCounter {
    int n, q;
    const uint64_t *adj;
    uint8_t col[64];
    uint8_t first_col[64];
    int sol_count;
    int sol_limit;
    uint64_t nodes;
    uint64_t node_limit;
    uint64_t nodes_to_first;

    void dfs(uint64_t uncolored, const uint8_t avail[64], int used_colors) {
        ++nodes;
        if (sol_count >= sol_limit || (node_limit && nodes >= node_limit)) return;
        if (uncolored == 0) {
            if (sol_count == 0) {
                std::memcpy(first_col, col, n);
                nodes_to_first = nodes;
            }
            ++sol_count;
            return;
        }
        int best_v = -1, best_cnt = 100, best_deg = -1;
        uint64_t m = uncolored;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            int cnt = __builtin_popcount(avail[v]);
            if (cnt == 0) return;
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
        int max_c = std::min(q, used_colors + 1);
        uint64_t next_uncol = uncolored & ~(1ULL << best_v);
        uint64_t nb_uncol = adj[best_v] & next_uncol;

        for (int c = 0; c < max_c; ++c) {
            if (!((mask >> c) & 1)) continue;
            col[best_v] = uint8_t(c);
            uint8_t navail[64];
            std::memcpy(navail, avail, n);
            uint8_t clr = uint8_t(~(1u << c));
            bool ok = true;
            uint64_t nb = nb_uncol;
            while (nb) {
                int u = __builtin_ctzll(nb);
                nb &= nb - 1;
                navail[u] &= clr;
                if (navail[u] == 0) { ok = false; break; }
            }
            if (ok) {
                dfs(next_uncol, navail, (c == used_colors) ? (used_colors + 1) : used_colors);
                if (sol_count >= sol_limit || (node_limit && nodes >= node_limit)) return;
            }
        }
    }

    // Count q-colorings up to sol_limit within node_limit.
    // Returns true if GUARANTEED UNSAT (sol_count == 0 && nodes < node_limit).
    bool evaluate(const Graph &g, int q_, int slim, uint64_t nlim) {
        n = g.n;
        q = q_;
        adj = g.adj;
        sol_count = 0;
        sol_limit = slim;
        nodes = 0;
        node_limit = nlim;
        nodes_to_first = nlim;

        uint8_t avail[64];
        uint8_t full = uint8_t((1u << q) - 1u);
        for (int i = 0; i < n; ++i) avail[i] = full;

        // Pick highest-degree vertex v0 -> 0, highest-degree neighbor v1 -> 1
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
                if (avail[u] == 0) return true;
            }
            used = 2;
        }
        dfs(all, avail, used);
        return (sol_count == 0 && (node_limit == 0 || nodes < node_limit));
    }
};

// Saturate triangle-free graph while respecting a soft max_deg cap
void saturate_capped(Graph &g, int deg_cap, std::mt19937_64 &rng) {
    int n = g.n;
    std::vector<std::pair<int, int>> cands;
    for (int u = 0; u < n; ++u) {
        if (__builtin_popcountll(g.adj[u]) >= deg_cap) continue;
        for (int v = u + 1; v < n; ++v) {
            if (!g.has_edge(u, v) && __builtin_popcountll(g.adj[v]) < deg_cap &&
                (g.adj[u] & g.adj[v]) == 0) {
                cands.push_back({u, v});
            }
        }
    }
    std::shuffle(cands.begin(), cands.end(), rng);
    for (auto [u, v] : cands) {
        if (__builtin_popcountll(g.adj[u]) < deg_cap &&
            __builtin_popcountll(g.adj[v]) < deg_cap &&
            (g.adj[u] & g.adj[v]) == 0) {
            g.add_edge(u, v);
        }
    }
}

Graph swap_edge_capped(const Graph &g, int u, int v, int deg_cap, std::mt19937_64 &rng) {
    Graph h = g;
    uint64_t common = h.adj[u] & h.adj[v];
    while (common) {
        int w = __builtin_ctzll(common);
        common &= common - 1;
        if (rng() & 1) h.del_edge(u, w);
        else h.del_edge(v, w);
    }
    h.add_edge(u, v);
    // If u or v exceeds deg_cap, drop one random incident edge (not (u,v))
    for (int x : {u, v}) {
        while (__builtin_popcountll(h.adj[x]) > deg_cap) {
            uint64_t nb = h.adj[x] & ~(1ULL << (x == u ? v : u));
            if (!nb) break;
            int cnt = __builtin_popcountll(nb);
            int pick = int(rng() % cnt);
            while (pick--) nb &= nb - 1;
            int w = __builtin_ctzll(nb);
            h.del_edge(x, w);
        }
    }
    saturate_capped(h, deg_cap, rng);
    return h;
}

// Compute smooth energy to MINIMIZE:
// Lower is better; 0.0 means UNSAT (k-chromatic witness FOUND!)
// Uses: (1) sol_count (0..sol_lim), (2) -log(nodes_to_first), (3) -log(total_nodes)
struct Score {
    int sol_count;
    uint64_t nodes_first;
    uint64_t total_nodes;
    bool exact_unsat;
    double val() const {
        if (exact_unsat) return -1e9;
        // Fewer solutions is much better; if sol_count == 0 (hit node_limit!), huge bonus!
        return sol_count * 100.0 - 15.0 * std::log2(double(nodes_first + 1)) - 10.0 * std::log2(double(total_nodes + 1));
    }
};

Score eval_graph(const Graph &g, int q, int sol_lim, uint64_t node_lim, ColorCounter &cc) {
    bool unsat = cc.evaluate(g, q, sol_lim, node_lim);
    return Score{cc.sol_count, cc.nodes_to_first, cc.nodes, unsat};
}

std::atomic<bool> g_found(false);
std::string g_found_g6;

void worker(int tid, int target_n, int q, int deg_cap, int secs, const std::vector<Graph> &seeds) {
    std::mt19937_64 rng(0x517cc1b727220a95ULL ^ (uint64_t(tid + 1) * 1000033ULL));
    ColorCounter cc;
    auto t0 = std::chrono::steady_clock::now();

    const int SOL_LIM = 32;
    const uint64_t NODE_LIM = (target_n <= 25) ? 4000 : 12000;

    double global_best_val = 1e18;
    int restarts = 0;

    while (!g_found.load(std::memory_order_relaxed)) {
        if (std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now() - t0).count() >= secs) break;
        ++restarts;

        Graph cur(target_n);
        int local_cap = deg_cap + (tid % 3) - 1; // diversify degree cap across threads
        if (!seeds.empty() && (restarts % 2 == 1)) {
            cur = seeds[rng() % seeds.size()];
            int kicks = (restarts <= (int)seeds.size()) ? 0 : (1 + int(rng() % 6));
            for (int k = 0; k < kicks; ++k) {
                int u = int(rng() % target_n), v = int(rng() % target_n);
                if (u != v && !cur.has_edge(u, v)) cur = swap_edge_capped(cur, u, v, local_cap, rng);
            }
        } else {
            saturate_capped(cur, local_cap, rng);
        }

        Score cur_sc = eval_graph(cur, q, SOL_LIM, NODE_LIM, cc);
        uint8_t cur_col[64];
        std::memcpy(cur_col, cc.first_col, target_n);
        double cur_val = cur_sc.val();

        if (cur_sc.exact_unsat || (cur_sc.sol_count == 0 && cc.evaluate(cur, q, 1, 0))) {
            if (!g_found.exchange(true)) {
                g_found_g6 = cur.to_graph6();
                std::printf("!!! FOUND (%d,%d)-GRAPH on T%d (restart %d)! m=%d maxdeg=%d g6=%s\n",
                            q + 1, target_n, tid, restarts, cur.edge_count(), cur.max_deg(), g_found_g6.c_str());
                std::fflush(stdout);
            }
            return;
        }

        double T = 12.0;
        int stag = 0;

        for (int step = 0; step < 2500 && !g_found.load(std::memory_order_relaxed); ++step) {
            if ((step & 31) == 0) {
                if (std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now() - t0).count() >= secs) break;
            }
            // Generate candidate non-edges: 70% inside same color class of cur_col (guaranteed to kill it!), 30% random
            Graph best_cand = cur;
            Score best_sc = cur_sc;
            double best_v = 1e18;
            uint8_t best_col[64];
            std::memcpy(best_col, cur_col, target_n);

            int tries = 10;
            for (int tr = 0; tr < tries; ++tr) {
                int u = -1, v = -1;
                if (cur_sc.sol_count > 0 && tr < 8) {
                    // Pick random pair with same color in cur_col
                    int c = int(rng() % q);
                    int verts[64], cnt = 0;
                    for (int i = 0; i < target_n; ++i) if (cur_col[i] == c) verts[cnt++] = i;
                    if (cnt >= 2) {
                        int a = int(rng() % cnt), b = int(rng() % (cnt - 1));
                        if (b >= a) ++b;
                        u = verts[a]; v = verts[b];
                    }
                }
                if (u == -1 || cur.has_edge(u, v)) {
                    u = int(rng() % target_n);
                    v = int(rng() % target_n);
                    if (u == v || cur.has_edge(u, v)) continue;
                }
                Graph cand = swap_edge_capped(cur, u, v, local_cap, rng);
                Score sc = eval_graph(cand, q, SOL_LIM, NODE_LIM, cc);
                if (sc.sol_count == 0) {
                    // Double-check with unlimited exact solver!
                    if (sc.exact_unsat || cc.evaluate(cand, q, 1, 0)) {
                        if (!g_found.exchange(true)) {
                            g_found_g6 = cand.to_graph6();
                            std::printf("!!! FOUND (%d,%d)-GRAPH on T%d r=%d step=%d! m=%d maxdeg=%d g6=%s\n",
                                        q + 1, target_n, tid, restarts, step, cand.edge_count(), cand.max_deg(), g_found_g6.c_str());
                            std::fflush(stdout);
                        }
                        return;
                    } else {
                        // SAT after deep search -> update sc with true nodes_to_first!
                        sc.sol_count = 1;
                        sc.nodes_first = cc.nodes_to_first;
                        sc.total_nodes = cc.nodes;
                    }
                }
                double v_sc = sc.val();
                if (v_sc < best_v) {
                    best_v = v_sc;
                    best_sc = sc;
                    best_cand = cand;
                    std::memcpy(best_col, cc.first_col, target_n);
                }
            }

            double delta = best_v - cur_val;
            if (delta <= 0 || std::uniform_real_distribution<double>(0.0, 1.0)(rng) < std::exp(-delta / T)) {
                cur = best_cand;
                cur_sc = best_sc;
                cur_val = best_v;
                std::memcpy(cur_col, best_col, target_n);
                if (cur_val < global_best_val) {
                    global_best_val = cur_val;
                    if (tid == 0 || cur_sc.sol_count <= 4 || cur_sc.nodes_first >= 150) {
                        std::printf("[T%d r=%d s=%d cap=%d] sols=%d n_first=%llu n_tot=%llu m=%d md=%d\n",
                                    tid, restarts, step, local_cap, cur_sc.sol_count,
                                    (unsigned long long)cur_sc.nodes_first, (unsigned long long)cur_sc.total_nodes,
                                    cur.edge_count(), cur.max_deg());
                        std::fflush(stdout);
                    }
                }
                if (delta < 0) stag = 0; else ++stag;
            } else {
                ++stag;
            }
            T = std::max(0.5, T * 0.997);
            if (stag > 150) {
                T = 10.0;
                stag = 0;
            }
        }
    }
    std::printf("[T%d DONE] restarts=%d best_val=%.1f\n", tid, restarts, global_best_val);
    std::fflush(stdout);
}

int main(int argc, char **argv) {
    int target_n = (argc > 1) ? std::atoi(argv[1]) : 22;
    int q = (argc > 2) ? std::atoi(argv[2]) : 4;
    int deg_cap = (argc > 3) ? std::atoi(argv[3]) : 7;
    int secs = (argc > 4) ? std::atoi(argv[4]) : 20;
    int threads = (argc > 5) ? std::atoi(argv[5]) : 8;
    std::string seed_g6 = (argc > 6) ? argv[6] : "";

    std::vector<Graph> seeds;
    if (!seed_g6.empty()) {
        Graph base = Graph::from_graph6(seed_g6);
        std::mt19937_64 rng(999);
        if (base.n == target_n) {
            seeds.push_back(base);
        } else if (base.n == target_n + 1) {
            for (int del = 0; del < base.n; ++del) {
                Graph sub(target_n);
                int map[64], idx = 0;
                for (int i = 0; i < base.n; ++i) map[i] = (i == del) ? -1 : idx++;
                for (int i = 0; i < base.n; ++i) if (i != del)
                    for (int j = i + 1; j < base.n; ++j) if (j != del && base.has_edge(i, j))
                        sub.add_edge(map[i], map[j]);
                saturate_capped(sub, deg_cap + 2, rng);
                seeds.push_back(sub);
            }
        }
    }

    std::vector<std::thread> ths;
    for (int t = 0; t < threads; ++t) ths.emplace_back(worker, t, target_n, q, deg_cap, secs, std::cref(seeds));
    for (auto &th : ths) th.join();

    if (g_found.load()) {
        std::printf("SUCCESS g6=%s\n", g_found_g6.c_str());
        return 0;
    }
    std::printf("NO_WITNESS_FOUND\n");
    return 1;
}
