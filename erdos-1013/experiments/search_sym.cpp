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

// search_sym: General cyclic-automorphism (s, r_free, f_fixed) triangle-free k-chromatic searcher!
// Supports n = r_free * s + f_fixed <= 64 (e.g. 8*5+0=40, 13*3+0=39, 7*5+4=39, 6*6+3=39, 5*7+4=39, 19*2+1=39).
// Operates directly on symmetric edge orbits, preserving exact cyclic automorphism of order s and triangle-freeness.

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
};

struct EdgeOrbit {
    std::vector<std::pair<int, int>> edges;
    uint64_t adj[64]; // adjacency contribution of this orbit alone
    EdgeOrbit() { std::memset(adj, 0, sizeof(adj)); }
};

struct SymSpace {
    int n, s, r_free, f_fixed;
    int perm[64];
    std::vector<EdgeOrbit> orbits;
    // Map each edge (u,v) to its orbit index (-1 if self-orbit has triangle)
    int edge_to_orb[64][64];

    void init(int s_, int r_free_, int f_fixed_) {
        s = s_; r_free = r_free_; f_fixed = f_fixed_;
        n = r_free * s + f_fixed;
        for (int o = 0; o < r_free; ++o)
            for (int t = 0; t < s; ++t)
                perm[o * s + t] = o * s + ((t + 1) % s);
        for (int f = 0; f < f_fixed; ++f)
            perm[r_free * s + f] = r_free * s + f;

        std::memset(edge_to_orb, -1, sizeof(edge_to_orb));
        bool seen[64][64];
        std::memset(seen, 0, sizeof(seen));

        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (seen[u][v]) continue;
                EdgeOrbit eo;
                int a = u, b = v;
                Graph tmp(n);
                for (int k = 0; k < s; ++k) {
                    int x = std::min(a, b), y = std::max(a, b);
                    if (!seen[x][y]) {
                        seen[x][y] = true;
                        eo.edges.push_back({x, y});
                        eo.adj[x] |= (1ULL << y);
                        eo.adj[y] |= (1ULL << x);
                        tmp.add_edge(x, y);
                    }
                    a = perm[a]; b = perm[b];
                }
                // Keep only orbits that are internally triangle-free!
                if (tmp.is_triangle_free()) {
                    int oid = (int)orbits.size();
                    for (auto [x, y] : eo.edges) {
                        edge_to_orb[x][y] = oid;
                        edge_to_orb[y][x] = oid;
                    }
                    orbits.push_back(std::move(eo));
                }
            }
        }
    }

    Graph build_graph(const std::vector<uint8_t> &active) const {
        Graph g(n);
        for (size_t i = 0; i < orbits.size(); ++i) {
            if (!active[i]) continue;
            for (int u = 0; u < n; ++u) g.adj[u] |= orbits[i].adj[u];
        }
        return g;
    }

    // Check if adding orbit oid to graph g creates a triangle
    inline bool can_add(const Graph &g, int oid) const {
        const auto &eo = orbits[oid];
        // Need only check first representative edge (u, v) because of symmetry!
        auto [u, v] = eo.edges[0];
        if (g.has_edge(u, v)) return false;
        // Also check against new edges in same orbit: (g.adj[u] | eo.adj[u]) & (g.adj[v] | eo.adj[v])
        if (((g.adj[u] | eo.adj[u]) & (g.adj[v] | eo.adj[v])) != 0) return false;
        // Also check if u, v share a common neighbor w with eo.adj[u] & g.adj[v] etc. -> already covered above!
        // Wait: could an edge (a,b) in g form a triangle with TWO edges from eo?
        // That means some (a,b) in g has a in eo.adj[x] and b in eo.adj[x] for some x, i.e. g.adj[a] & eo.adj[x] != 0
        // Check all vertices touched by eo (at most 2*s vertices, super fast!)
        // Wait: simplest exact check: test (u,v) of eo[0] AND check if any edge of g connects two neighbors of some vertex in eo
        for (auto [x, y] : eo.edges) {
            if (((g.adj[x] | eo.adj[x]) & (g.adj[y] | eo.adj[y])) != 0) return false;
        }
        // Check triangles with 2 edges from eo and 1 edge from g:
        // If x has two neighbors a,b in eo, then (a,b) must not be in g!
        for (int x = 0; x < n; ++x) {
            uint64_t m = eo.adj[x];
            if (__builtin_popcountll(m) < 2) continue;
            while (m) {
                int a = __builtin_ctzll(m);
                m &= m - 1;
                if (g.adj[a] & m) return false;
            }
        }
        return true;
    }

    // Add orbit oid to (active, g), removing minimal conflicting active orbits to stay triangle-free, then saturate!
    void swap_orbit(std::vector<uint8_t> &active, Graph &g, int oid, int deg_cap, std::mt19937_64 &rng) const {
        if (active[oid]) return;
        const auto &eo = orbits[oid];
        // 1. Remove any active orbit that forms a triangle with eo (1 edge from g + 2 from eo, or 2 from g + 1 from eo)
        // First kill 2-from-eo + 1-from-g:
        for (int x = 0; x < n; ++x) {
            uint64_t m = eo.adj[x];
            if (__builtin_popcountll(m) < 2) continue;
            while (m) {
                int a = __builtin_ctzll(m);
                m &= m - 1;
                uint64_t bad = g.adj[a] & m;
                while (bad) {
                    int b = __builtin_ctzll(bad);
                    bad &= bad - 1;
                    int bo = edge_to_orb[a][b];
                    if (bo >= 0 && active[bo]) {
                        active[bo] = 0;
                        for (auto [p, q] : orbits[bo].edges) g.del_edge(p, q);
                    }
                }
            }
        }
        // Next kill 1-from-eo + 2-from-g: for each edge (u,v) of eo, for each w in g.adj[u] & g.adj[v], drop orb(u,w) or orb(v,w)
        for (auto [u, v] : eo.edges) {
            uint64_t common = g.adj[u] & g.adj[v];
            while (common) {
                int w = __builtin_ctzll(common);
                common &= common - 1;
                int o1 = edge_to_orb[u][w], o2 = edge_to_orb[v][w];
                int drop = (rng() & 1) ? o1 : o2;
                if (drop < 0 || !active[drop]) drop = (drop == o1) ? o2 : o1;
                if (drop >= 0 && active[drop]) {
                    active[drop] = 0;
                    for (auto [p, q] : orbits[drop].edges) g.del_edge(p, q);
                }
            }
        }
        // Add oid
        active[oid] = 1;
        for (auto [p, q] : eo.edges) g.add_edge(p, q);

        // Enforce degree cap by dropping random active orbits touching over-cap vertices (other than oid)
        for (int tries = 0; tries < 20; ++tries) {
            int over = -1;
            for (int i = 0; i < n; ++i) {
                if (__builtin_popcountll(g.adj[i]) > deg_cap) { over = i; break; }
            }
            if (over == -1) break;
            std::vector<int> inc;
            uint64_t nb = g.adj[over];
            while (nb) {
                int w = __builtin_ctzll(nb); nb &= nb - 1;
                int o = edge_to_orb[over][w];
                if (o >= 0 && o != oid && active[o]) inc.push_back(o);
            }
            if (inc.empty()) break;
            int drop = inc[rng() % inc.size()];
            active[drop] = 0;
            for (auto [p, q] : orbits[drop].edges) g.del_edge(p, q);
        }

        // Greedily saturate with random compatible orbits respecting deg_cap
        std::vector<int> order(orbits.size());
        for (size_t i = 0; i < orbits.size(); ++i) order[i] = (int)i;
        std::shuffle(order.begin(), order.end(), rng);
        for (int id : order) {
            if (active[id]) continue;
            // Check deg_cap first
            bool ok_deg = true;
            for (auto [x, y] : orbits[id].edges) {
                if (__builtin_popcountll(g.adj[x] | orbits[id].adj[x]) > deg_cap ||
                    __builtin_popcountll(g.adj[y] | orbits[id].adj[y]) > deg_cap) {
                    ok_deg = false; break;
                }
            }
            if (!ok_deg) continue;
            if (can_add(g, id)) {
                active[id] = 1;
                for (auto [p, q] : orbits[id].edges) g.add_edge(p, q);
            }
        }
    }
};

struct ColorCounter {
    int n, q;
    const uint64_t *adj;
    uint8_t col[64], first_col[64];
    int sol_count, sol_limit;
    uint64_t nodes, node_limit, nodes_to_first;

    void dfs(uint64_t uncolored, const uint8_t avail[64], int used_colors) {
        ++nodes;
        if (sol_count >= sol_limit || (node_limit && nodes >= node_limit)) return;
        if (uncolored == 0) {
            if (sol_count == 0) { std::memcpy(first_col, col, n); nodes_to_first = nodes; }
            ++sol_count;
            return;
        }
        int best_v = -1, best_cnt = 100, best_deg = -1;
        uint64_t m = uncolored;
        while (m) {
            int v = __builtin_ctzll(m); m &= m - 1;
            int cnt = __builtin_popcount(avail[v]);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt; best_v = v;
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
            uint8_t navail[64]; std::memcpy(navail, avail, n);
            uint8_t clr = uint8_t(~(1u << c));
            bool ok = true; uint64_t nb = nb_uncol;
            while (nb) {
                int u = __builtin_ctzll(nb); nb &= nb - 1;
                navail[u] &= clr;
                if (navail[u] == 0) { ok = false; break; }
            }
            if (ok) {
                dfs(next_uncol, navail, (c == used_colors) ? (used_colors + 1) : used_colors);
                if (sol_count >= sol_limit || (node_limit && nodes >= node_limit)) return;
            }
        }
    }

    bool evaluate_from(const Graph &g, int q_, int v0, int slim, uint64_t nlim) {
        n = g.n; q = q_; adj = g.adj;
        sol_count = 0; sol_limit = slim; nodes = 0; node_limit = nlim; nodes_to_first = nlim;
        uint8_t avail[64];
        uint8_t full = uint8_t((1u << q) - 1u);
        for (int i = 0; i < n; ++i) avail[i] = full;
        uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        col[v0] = 0; all &= ~(1ULL << v0);
        uint64_t nb0 = adj[v0]; int v1 = -1, bd1 = -1;
        while (nb0) {
            int u = __builtin_ctzll(nb0); nb0 &= nb0 - 1;
            avail[u] &= ~1u;
            int d = __builtin_popcountll(adj[u]);
            if (d > bd1) { bd1 = d; v1 = u; }
        }
        int used = 1;
        if (v1 != -1) {
            col[v1] = 1; all &= ~(1ULL << v1);
            uint64_t nb1 = adj[v1] & all;
            while (nb1) {
                int u = __builtin_ctzll(nb1); nb1 &= nb1 - 1;
                avail[u] &= ~2u;
                if (avail[u] == 0) return true;
            }
            used = 2;
        }
        dfs(all, avail, used);
        return (sol_count == 0 && (node_limit == 0 || nodes < node_limit));
    }
};

struct MultiScore {
    int max_sols;
    uint64_t min_first, min_tot;
    bool exact_unsat;
    double val() const {
        if (exact_unsat) return -1e9;
        return max_sols * 100.0 - 20.0 * std::log2(double(min_first + 1)) - 12.0 * std::log2(double(min_tot + 1));
    }
};

MultiScore eval_multi(const Graph &g, int q, int sol_lim, uint64_t node_lim, ColorCounter &cc, uint8_t out_col[64]) {
    int n = g.n;
    int ord[64]; for (int i = 0; i < n; ++i) ord[i] = i;
    std::sort(ord, ord + n, [&](int a, int b) { return __builtin_popcountll(g.adj[a]) > __builtin_popcountll(g.adj[b]); });
    int roots[3] = {ord[0], ord[n / 3], ord[2 * n / 3]};
    bool u0 = cc.evaluate_from(g, q, roots[0], sol_lim, node_lim);
    if (u0) return MultiScore{0, cc.nodes, cc.nodes, true};
    int max_s = cc.sol_count;
    uint64_t min_f = cc.nodes_to_first, min_t = cc.nodes;
    if (cc.sol_count > 0) std::memcpy(out_col, cc.first_col, n);
    if (max_s >= sol_lim && min_f < 150) return MultiScore{max_s, min_f, min_t, false};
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
std::mutex g_mtx;
struct Elite { double val; std::vector<uint8_t> act; Graph g; MultiScore sc; };
std::vector<Elite> g_elites;

void record_elite(const std::vector<uint8_t> &act, const Graph &g, const MultiScore &sc) {
    double v = sc.val();
    std::lock_guard<std::mutex> lk(g_mtx);
    if (g_elites.size() < 16 || v < g_elites.back().val) {
        for (auto &e : g_elites) if (e.act == act) return;
        g_elites.push_back({v, act, g, sc});
        std::sort(g_elites.begin(), g_elites.end(), [](const Elite &a, const Elite &b) { return a.val < b.val; });
        if (g_elites.size() > 16) g_elites.pop_back();
    }
}

void worker(int tid, const SymSpace &sp, int q, int deg_cap, int secs) {
    std::mt19937_64 rng(0xabcdef0123456789ULL ^ (uint64_t(tid + 1) * 10000079ULL));
    ColorCounter cc;
    auto t0 = std::chrono::steady_clock::now();
    const int SOL_LIM = 24;
    const uint64_t NODE_LIM = 10000;
    int cap_off[8] = {-1, 0, 0, 1, 1, 2, -1, 0};
    int local_cap = deg_cap + cap_off[tid % 8];
    double best_val = 1e18;
    int restarts = 0;

    while (!g_found.load(std::memory_order_relaxed)) {
        if (std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now() - t0).count() >= secs) break;
        ++restarts;

        std::vector<uint8_t> act(sp.orbits.size(), 0);
        Graph cur(sp.n);
        bool used_elite = false;
        if (restarts > 2 && (rng() % 3 == 0)) {
            std::lock_guard<std::mutex> lk(g_mtx);
            if (!g_elites.empty()) {
                auto &e = g_elites[rng() % g_elites.size()];
                act = e.act; cur = e.g; used_elite = true;
            }
        }
        if (used_elite) {
            int kicks = 1 + int(rng() % 4);
            for (int k = 0; k < kicks; ++k) {
                int oid = int(rng() % sp.orbits.size());
                if (!act[oid]) sp.swap_orbit(act, cur, oid, local_cap, rng);
            }
        } else {
            // Random symmetric saturation
            std::vector<int> ord(sp.orbits.size());
            for (size_t i = 0; i < sp.orbits.size(); ++i) ord[i] = (int)i;
            std::shuffle(ord.begin(), ord.end(), rng);
            for (int oid : ord) {
                bool ok_d = true;
                for (auto [x, y] : sp.orbits[oid].edges) {
                    if (__builtin_popcountll(cur.adj[x] | sp.orbits[oid].adj[x]) > local_cap ||
                        __builtin_popcountll(cur.adj[y] | sp.orbits[oid].adj[y]) > local_cap) { ok_d = false; break; }
                }
                if (ok_d && sp.can_add(cur, oid)) {
                    act[oid] = 1;
                    for (auto [p, q_] : sp.orbits[oid].edges) cur.add_edge(p, q_);
                }
            }
        }

        uint8_t cur_col[64]; std::memset(cur_col, 0, sizeof(cur_col));
        MultiScore cur_sc = eval_multi(cur, q, SOL_LIM, NODE_LIM, cc, cur_col);
        double cur_val = cur_sc.val();
        if (cur_sc.exact_unsat) {
            if (!g_found.exchange(true)) {
                g_found_g6 = cur.to_graph6();
                std::printf("!!! FOUND SYM (%d,%d)-GRAPH on T%d r=%d! m=%d md=%d tf=%d g6=%s\n",
                            q + 1, sp.n, tid, restarts, cur.edge_count(), cur.max_deg(),
                            cur.is_triangle_free(), g_found_g6.c_str());
                std::fflush(stdout);
            }
            return;
        }

        double T = 12.0;
        int stag = 0, step = 0;
        while (stag < 400 && !g_found.load(std::memory_order_relaxed)) {
            ++step;
            if ((step & 15) == 0) {
                if (std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now() - t0).count() >= secs) break;
            }
            // Collect inactive orbits that hit at least one monochromatic pair in cur_col
            std::vector<int> cands;
            for (size_t oid = 0; oid < sp.orbits.size(); ++oid) {
                if (act[oid]) continue;
                bool kills = false;
                for (auto [u, v] : sp.orbits[oid].edges) {
                    if (cur_col[u] == cur_col[v]) { kills = true; break; }
                }
                if (kills) cands.push_back((int)oid);
            }
            if (cands.empty()) {
                for (size_t oid = 0; oid < sp.orbits.size(); ++oid) if (!act[oid]) cands.push_back((int)oid);
            }
            std::shuffle(cands.begin(), cands.end(), rng);
            int tries = std::min((int)cands.size(), 10);

            std::vector<uint8_t> best_act = act;
            Graph best_g = cur;
            MultiScore best_sc = cur_sc;
            double best_v = 1e18;
            uint8_t best_col[64]; std::memcpy(best_col, cur_col, sp.n);

            for (int tr = 0; tr < tries; ++tr) {
                std::vector<uint8_t> ca = act;
                Graph cg = cur;
                sp.swap_orbit(ca, cg, cands[tr], local_cap, rng);
                uint8_t ccol[64]; std::memset(ccol, 0, sizeof(ccol));
                MultiScore sc = eval_multi(cg, q, SOL_LIM, NODE_LIM, cc, ccol);
                if (sc.exact_unsat) {
                    if (!g_found.exchange(true)) {
                        g_found_g6 = cg.to_graph6();
                        std::printf("!!! FOUND SYM (%d,%d)-GRAPH on T%d r=%d s=%d! m=%d md=%d tf=%d g6=%s\n",
                                    q + 1, sp.n, tid, restarts, step, cg.edge_count(), cg.max_deg(),
                                    cg.is_triangle_free(), g_found_g6.c_str());
                        std::fflush(stdout);
                    }
                    return;
                }
                double vv = sc.val();
                if (vv < best_v) { best_v = vv; best_sc = sc; best_act = ca; best_g = cg; std::memcpy(best_col, ccol, sp.n); }
            }

            double delta = best_v - cur_val;
            if (delta <= 0 || std::uniform_real_distribution<double>(0.0, 1.0)(rng) < std::exp(-delta / T)) {
                act = best_act; cur = best_g; cur_sc = best_sc; cur_val = best_v;
                std::memcpy(cur_col, best_col, sp.n);
                if (cur_val < best_val) {
                    best_val = cur_val;
                    record_elite(act, cur, cur_sc);
                    if (cur_sc.max_sols < SOL_LIM || cur_sc.min_first >= 400 || tid == 0) {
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
            T = std::max(0.5, T * 0.997);
        }
    }
    std::printf("[T%d DONE] restarts=%d best_val=%.1f\n", tid, restarts, best_val);
    std::fflush(stdout);
}

int main(int argc, char **argv) {
    int s = (argc > 1) ? std::atoi(argv[1]) : 5;
    int r_free = (argc > 2) ? std::atoi(argv[2]) : 8;
    int f_fixed = (argc > 3) ? std::atoi(argv[3]) : 0;
    int q = (argc > 4) ? std::atoi(argv[4]) : 5;
    int deg_cap = (argc > 5) ? std::atoi(argv[5]) : 13;
    int secs = (argc > 6) ? std::atoi(argv[6]) : 30;
    int threads = (argc > 7) ? std::atoi(argv[7]) : 8;

    SymSpace sp;
    sp.init(s, r_free, f_fixed);
    std::printf("SymSpace: n=%d (s=%d, r_free=%d, f_fixed=%d), valid tf edge orbits=%zu, q=%d, deg_cap=%d, secs=%d\n",
                sp.n, s, r_free, f_fixed, sp.orbits.size(), q, deg_cap, secs);
    std::fflush(stdout);

    std::vector<std::thread> ths;
    for (int t = 0; t < threads; ++t) ths.emplace_back(worker, t, std::cref(sp), q, deg_cap, secs);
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
