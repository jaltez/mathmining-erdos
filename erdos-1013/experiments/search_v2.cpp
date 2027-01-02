#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

// search_v2: Anti-gaming multi-root bitboard triangle-free k-chromatic searcher
// Evaluates exact q-coloring solution count & hardness across MULTIPLE distinct roots
// so local search cannot game a single vertex ordering; uses shared elite archive.

struct Graph {
    int n;
    uint64_t adj[64];

    Graph(int n_ = 0) : n(n_) { std::memset(adj, 0, sizeof(adj)); }
    inline bool has_edge(int u, int v) const { return (adj[u] >> v) & 1ULL; }
    inline void add_edge(int u, int v) { adj[u] |= (1ULL << v); adj[v] |= (1ULL << u); }
    inline void del_edge(int u, int v) { adj[u] &= ~(1ULL << v); adj[v] &= ~(1ULL << u); }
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
                if (++bit == 6) { out.push_back(char(acc + 63)); bit = 0; acc = 0; }
            }
        }
        if (bit > 0) { acc <<= (6 - bit); out.push_back(char(acc + 63)); }
        return out;
    }
    static Graph from_graph6(const std::string &s) {
        int n = int(s[0]) - 63;
        Graph g(n);
        int pos = 1, bit = 0, cur = 0;
        for (int j = 1; j < n; ++j) {
            for (int i = 0; i < j; ++i) {
                if (bit == 0) { cur = int(s[pos++]) - 63; bit = 6; }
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
                if (d > best_deg) { best_deg = d; best_v = v; }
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

    // Run from a specified root vertex v0 (for anti-gaming multi-root evaluation!)
    bool evaluate_from(const Graph &g, int q_, int v0, int slim, uint64_t nlim) {
        n = g.n; q = q_; adj = g.adj;
        sol_count = 0; sol_limit = slim; nodes = 0; node_limit = nlim; nodes_to_first = nlim;
        uint8_t avail[64];
        uint8_t full = uint8_t((1u << q) - 1u);
        for (int i = 0; i < n; ++i) avail[i] = full;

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
    for (int x : {u, v}) {
        while (__builtin_popcountll(h.adj[x]) > deg_cap) {
            uint64_t nb = h.adj[x] & ~(1ULL << (x == u ? v : u));
            if (!nb) break;
            int cnt = __builtin_popcountll(nb);
            int pick = int(rng() % cnt);
            while (pick--) nb &= nb - 1;
            h.del_edge(x, __builtin_ctzll(nb));
        }
    }
    saturate_capped(h, deg_cap, rng);
    return h;
}

struct MultiScore {
    int max_sols;        // worst (largest) sol_count across roots
    uint64_t min_first;  // worst (smallest) nodes_to_first across roots (anti-gaming!)
    uint64_t min_tot;    // worst (smallest) total_nodes across roots
    bool exact_unsat;
    double val() const {
        if (exact_unsat) return -1e9;
        return max_sols * 100.0 - 20.0 * std::log2(double(min_first + 1)) - 12.0 * std::log2(double(min_tot + 1));
    }
};

// Pick 3 diverse roots (highest deg, median deg, vertex 0/last) so search can't game 1 root
MultiScore eval_multi(const Graph &g, int q, int sol_lim, uint64_t node_lim, ColorCounter &cc, uint8_t out_col[64]) {
    int n = g.n;
    int ord[64];
    for (int i = 0; i < n; ++i) ord[i] = i;
    std::sort(ord, ord + n, [&](int a, int b) {
        return __builtin_popcountll(g.adj[a]) > __builtin_popcountll(g.adj[b]);
    });
    int roots[3] = {ord[0], ord[n / 3], ord[2 * n / 3]};

    // Stage 1: fast check on root 0 first
    bool u0 = cc.evaluate_from(g, q, roots[0], sol_lim, node_lim);
    if (u0) return MultiScore{0, cc.nodes, cc.nodes, true};

    int max_s = cc.sol_count;
    uint64_t min_f = cc.nodes_to_first;
    uint64_t min_t = cc.nodes;
    if (cc.sol_count > 0) std::memcpy(out_col, cc.first_col, n);

    // If root 0 is already super easy (many solutions quickly), skip extra roots for speed!
    if (max_s >= sol_lim && min_f < 150) {
        return MultiScore{max_s, min_f, min_t, false};
    }

    // Stage 2: verify hardness on roots 1 and 2 (anti-gaming!)
    for (int ri = 1; ri < 3; ++ri) {
        bool ur = cc.evaluate_from(g, q, roots[ri], sol_lim, node_lim);
        if (ur) return MultiScore{0, cc.nodes, cc.nodes, true};
        if (cc.sol_count > max_s) max_s = cc.sol_count;
        if (cc.nodes_to_first < min_f) {
            min_f = cc.nodes_to_first;
            if (cc.sol_count > 0) std::memcpy(out_col, cc.first_col, n);
        }
        if (cc.nodes < min_t) min_t = cc.nodes;
        if (max_s >= sol_lim && min_f < 150) break;
    }

    // Stage 3: if ALL 3 roots found 0 solutions within node_lim, run UNLIMITED exact proof on root 0!
    if (max_s == 0) {
        bool exact = cc.evaluate_from(g, q, roots[0], 1, 0);
        if (exact) return MultiScore{0, cc.nodes, cc.nodes, true};
        std::memcpy(out_col, cc.first_col, n);
        return MultiScore{1, std::min(min_f, cc.nodes_to_first), std::min(min_t, cc.nodes), false};
    }
    return MultiScore{max_s, min_f, min_t, false};
}

std::atomic<bool> g_found(false);
std::string g_found_g6;
std::mutex g_elite_mtx;
struct Elite { double val; Graph g; MultiScore sc; };
std::vector<Elite> g_elites;

void record_elite(const Graph &g, const MultiScore &sc) {
    double v = sc.val();
    std::lock_guard<std::mutex> lk(g_elite_mtx);
    if (g_elites.size() < 16 || v < g_elites.back().val) {
        // Avoid exact duplicates by edge count + hash
        uint64_t h = 0;
        for (int i = 0; i < g.n; ++i) h ^= g.adj[i] * (0x9e3779b97f4a7c15ULL + i);
        for (auto &e : g_elites) {
            uint64_t eh = 0;
            for (int i = 0; i < e.g.n; ++i) eh ^= e.g.adj[i] * (0x9e3779b97f4a7c15ULL + i);
            if (eh == h) return;
        }
        g_elites.push_back({v, g, sc});
        std::sort(g_elites.begin(), g_elites.end(), [](const Elite &a, const Elite &b) { return a.val < b.val; });
        if (g_elites.size() > 16) g_elites.pop_back();
    }
}

void worker(int tid, int target_n, int q, int deg_cap, int secs, const std::vector<Graph> &seeds) {
    std::mt19937_64 rng(0x123456789abcdef1ULL ^ (uint64_t(tid + 1) * 10000019ULL));
    ColorCounter cc;
    auto t0 = std::chrono::steady_clock::now();

    const int SOL_LIM = 24;
    const uint64_t NODE_LIM = (target_n <= 25) ? 4000 : 8000;

    double best_val = 1e18;
    int restarts = 0;
    int cap_offsets[8] = {-1, 0, 0, 1, 1, 2, -1, 0};
    int local_cap = deg_cap + cap_offsets[tid % 8];

    while (!g_found.load(std::memory_order_relaxed)) {
        if (std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now() - t0).count() >= secs) break;
        ++restarts;

        Graph cur(target_n);
        bool used_elite = false;
        if (restarts > 2 && (rng() % 3 == 0)) {
            std::lock_guard<std::mutex> lk(g_elite_mtx);
            if (!g_elites.empty()) {
                cur = g_elites[rng() % g_elites.size()].g;
                used_elite = true;
            }
        }
        if (used_elite) {
            int kicks = 2 + int(rng() % 5);
            for (int k = 0; k < kicks; ++k) {
                int u = int(rng() % target_n), v = int(rng() % target_n);
                if (u != v && !cur.has_edge(u, v)) cur = swap_edge_capped(cur, u, v, local_cap, rng);
            }
        } else if (!seeds.empty() && (restarts % 2 == 1)) {
            cur = seeds[rng() % seeds.size()];
            int kicks = (restarts <= (int)seeds.size()) ? 0 : (1 + int(rng() % 5));
            for (int k = 0; k < kicks; ++k) {
                int u = int(rng() % target_n), v = int(rng() % target_n);
                if (u != v && !cur.has_edge(u, v)) cur = swap_edge_capped(cur, u, v, local_cap, rng);
            }
        } else {
            saturate_capped(cur, local_cap, rng);
        }

        uint8_t cur_col[64];
        std::memset(cur_col, 0, sizeof(cur_col));
        MultiScore cur_sc = eval_multi(cur, q, SOL_LIM, NODE_LIM, cc, cur_col);
        double cur_val = cur_sc.val();
        if (cur_sc.exact_unsat) {
            if (!g_found.exchange(true)) {
                g_found_g6 = cur.to_graph6();
                std::printf("!!! FOUND (%d,%d)-GRAPH on T%d r=%d! m=%d md=%d g6=%s\n",
                            q + 1, target_n, tid, restarts, cur.edge_count(), cur.max_deg(), g_found_g6.c_str());
                std::fflush(stdout);
            }
            return;
        }

        double T = 10.0;
        int stag = 0;
        int step = 0;
        while (stag < 500 && !g_found.load(std::memory_order_relaxed)) {
            ++step;
            if ((step & 15) == 0) {
                if (std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now() - t0).count() >= secs) break;
            }
            Graph best_cand = cur;
            MultiScore best_sc = cur_sc;
            double best_v = 1e18;
            uint8_t best_col[64];
            std::memcpy(best_col, cur_col, target_n);

            int tries = (cur_sc.min_first > 2000) ? 14 : 8;
            for (int tr = 0; tr < tries; ++tr) {
                int u = -1, v = -1;
                if (cur_sc.max_sols > 0 && tr < tries - 2) {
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
                    u = int(rng() % target_n); v = int(rng() % target_n);
                    if (u == v || cur.has_edge(u, v)) continue;
                }
                Graph cand = swap_edge_capped(cur, u, v, local_cap, rng);
                uint8_t cand_col[64];
                std::memset(cand_col, 0, sizeof(cand_col));
                MultiScore sc = eval_multi(cand, q, SOL_LIM, NODE_LIM, cc, cand_col);
                if (sc.exact_unsat) {
                    if (!g_found.exchange(true)) {
                        g_found_g6 = cand.to_graph6();
                        std::printf("!!! FOUND (%d,%d)-GRAPH on T%d r=%d s=%d! m=%d md=%d g6=%s\n",
                                    q + 1, target_n, tid, restarts, step, cand.edge_count(), cand.max_deg(), g_found_g6.c_str());
                        std::fflush(stdout);
                    }
                    return;
                }
                double vv = sc.val();
                if (vv < best_v) {
                    best_v = vv; best_sc = sc; best_cand = cand;
                    std::memcpy(best_col, cand_col, target_n);
                }
            }

            double delta = best_v - cur_val;
            if (delta <= 0 || std::uniform_real_distribution<double>(0.0, 1.0)(rng) < std::exp(-delta / T)) {
                cur = best_cand; cur_sc = best_sc; cur_val = best_v;
                std::memcpy(cur_col, best_col, target_n);
                if (cur_val < best_val) {
                    best_val = cur_val;
                    record_elite(cur, cur_sc);
                    if (cur_sc.max_sols < SOL_LIM || cur_sc.min_first >= 500 || tid == 0) {
                        std::printf("[T%d r=%d s=%d cap=%d] max_sols=%d min_first=%llu min_tot=%llu m=%d md=%d\n",
                                    tid, restarts, step, local_cap, cur_sc.max_sols,
                                    (unsigned long long)cur_sc.min_first, (unsigned long long)cur_sc.min_tot,
                                    cur.edge_count(), cur.max_deg());
                        std::fflush(stdout);
                    }
                }
                if (delta < 0) stag = 0; else ++stag;
            } else {
                ++stag;
            }
            T = std::max(0.5, T * 0.998);
        }
    }
    std::printf("[T%d DONE] restarts=%d best_val=%.1f\n", tid, restarts, best_val);
    std::fflush(stdout);
}

int main(int argc, char **argv) {
    int target_n = (argc > 1) ? std::atoi(argv[1]) : 40;
    int q = (argc > 2) ? std::atoi(argv[2]) : 5;
    int deg_cap = (argc > 3) ? std::atoi(argv[3]) : 12;
    int secs = (argc > 4) ? std::atoi(argv[4]) : 45;
    int threads = (argc > 5) ? std::atoi(argv[5]) : 8;
    std::string seed_g6 = (argc > 6) ? argv[6] : "";

    std::vector<Graph> seeds;
    if (!seed_g6.empty()) {
        Graph base = Graph::from_graph6(seed_g6);
        std::mt19937_64 rng(777);
        if (base.n == target_n) {
            seeds.push_back(base);
        } else if (base.n == target_n + 1) {
            for (int del = 0; del < base.n; ++del) {
                Graph sub(target_n);
                int mp[64], ix = 0;
                for (int i = 0; i < base.n; ++i) mp[i] = (i == del) ? -1 : ix++;
                for (int i = 0; i < base.n; ++i) if (i != del)
                    for (int j = i + 1; j < base.n; ++j) if (j != del && base.has_edge(i, j))
                        sub.add_edge(mp[i], mp[j]);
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
    if (!g_elites.empty()) {
        std::printf("TOP ELITE: val=%.1f max_sols=%d min_first=%llu m=%d md=%d g6=%s\n",
                    g_elites[0].val, g_elites[0].sc.max_sols, (unsigned long long)g_elites[0].sc.min_first,
                    g_elites[0].g.edge_count(), g_elites[0].g.max_deg(), g_elites[0].g.to_graph6().c_str());
    }
    return 1;
}
