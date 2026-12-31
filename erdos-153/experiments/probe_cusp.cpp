#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

// Fast exact Q(A) for a sorted Sidon set A in [0, D]
double compute_Q(const vector<int>& A, double* bnd_frac = nullptr) {
    int n = (int)A.size();
    vector<int> S;
    S.reserve(n * (n + 1) / 2);
    for (int i = 0; i < n; ++i)
        for (int j = i; j < n; ++j)
            S.push_back(A[i] + A[j]);
    sort(S.begin(), S.end());
    int t = (int)S.size();
    int D = A.back() - A.front();
    long long tot = 0, bnd = 0;
    for (int i = 0; i + 1 < t; ++i) {
        long long g = S[i + 1] - S[i];
        tot += g * g;
        int mid = S[i] - 2 * A.front();
        if (mid < 0.1 * 2 * D || mid > 0.9 * 2 * D) bnd += g * g;
    }
    if (bnd_frac) *bnd_frac = (tot > 0) ? (double)bnd / (double)tot : 0.0;
    return (double)tot / (double)t;
}

// Experiment 1: Try to build a Sidon set A in [0, D] of size n with MAXIMUM concentration
// in [0, eps*D] (and symmetric cusp near 0 and D) using priority-ordered greedy + SA.
struct SidonState {
    int D;
    vector<int> A;
    vector<uint8_t> inA;
    vector<uint16_t> sumCnt; // multiplicity of a+b (unordered a<=b)

    SidonState(int D_) : D(D_), inA(D_ + 1, 0), sumCnt(2 * D_ + 1, 0) {}

    bool can_add(int x) const {
        if (x < 0 || x > D || inA[x]) return false;
        if (sumCnt[2 * x] > 0) return false;
        for (int a : A) {
            if (sumCnt[a + x] > 0) return false;
        }
        return true;
    }

    void add(int x) {
        inA[x] = 1;
        for (int a : A) sumCnt[a + x]++;
        sumCnt[2 * x]++;
        A.push_back(x);
    }

    void remove_at(int idx) {
        int x = A[idx];
        A[idx] = A.back();
        A.pop_back();
        inA[x] = 0;
        sumCnt[2 * x]--;
        for (int a : A) sumCnt[a + x]--;
    }

    bool can_replace(int idx, int y) const {
        if (y < 0 || y > D || inA[y]) return false;
        int x = A[idx];
        // Temporarily check without x: sumCnt'[s] = sumCnt[s] - (1 if s == 2x) - (1 if s-x in A\{x})
        // Faster: check 2y and a+y for a in A\{x}
        auto cnt_without_x = [&](int s) -> int {
            int c = sumCnt[s];
            if (s == 2 * x) c--;
            else if (s >= x && s - x <= D && inA[s - x]) c--;
            return c;
        };
        if (cnt_without_x(2 * y) > 0) return false;
        for (int a : A) {
            if (a == x) continue;
            if (cnt_without_x(a + y) > 0) return false;
        }
        return true;
    }
};

// Experiment 1A: Given target n and kappa (D = kappa * n^2), how many elements can we pack
// into [0, eps*D] FIRST and STILL complete to size n in [0, D]?
void test_endpoint_concentration(int n, double kappa, double eps, mt19937& rng) {
    int D = (int)(kappa * n * n);
    int L = max(1, (int)(eps * D));
    // First greedily pack into [0, L] up to target m_try, then greedily complete in [0, D].
    int best_m = 0;
    for (int m_try = (int)(eps * n); m_try <= (int)(sqrt(L) * 1.1); m_try += max(1, n / 25)) {
        SidonState st(D);
        // random order in [0, L]
        vector<int> ordL(L + 1);
        iota(ordL.begin(), ordL.end(), 0);
        shuffle(ordL.begin(), ordL.end(), rng);
        for (int x : ordL) {
            if ((int)st.A.size() >= m_try) break;
            if (st.can_add(x)) st.add(x);
        }
        int gotL = (int)st.A.size();
        // Now try to complete to n using random order in [L+1, D]
        vector<int> ordR(D - L);
        iota(ordR.begin(), ordR.end(), L + 1);
        shuffle(ordR.begin(), ordR.end(), rng);
        for (int x : ordR) {
            if ((int)st.A.size() >= n) break;
            if (st.can_add(x)) st.add(x);
        }
        if ((int)st.A.size() == n) {
            best_m = max(best_m, gotL);
        }
    }
    double norm_density = (double)best_m / (eps * n);
    double sqrt_ratio = (double)best_m / sqrt((double)L);
    cout << "CONC n=" << n << " kappa=" << kappa << " eps=" << eps
         << " L=" << L << " max_in_[0,L]=" << best_m
         << " (f_avg=" << norm_density << ", |B|/sqrt(L)=" << sqrt_ratio << ")\n";
}

// Experiment 1B: Cusp-weighted greedy + SA directly minimizing Q(A) for n = 14, 20, 30, 45, 60, 80
void optimize_Q(int n, double kappa, int sa_steps, mt19937& rng) {
    int D = (int)(kappa * n * n);
    SidonState st(D);
    // Initialize with cusp-weighted random sampling: weight ~ min(x+1, D-x+1)^(-0.25)
    vector<pair<double, int>> cand;
    cand.reserve(D + 1);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int x = 0; x <= D; ++x) {
        double dist = min(x + 1, D - x + 1);
        double w = pow(dist, -0.25);
        // Efraimidis-Spirakis key: U^(1/w)
        double key = log(max(1e-12, U(rng))) / w;
        cand.push_back({key, x});
    }
    sort(cand.begin(), cand.end(), [](auto& a, auto& b) { return a.first > b.first; });
    st.add(0);
    st.add(D);
    for (auto& p : cand) {
        if ((int)st.A.size() >= n) break;
        if (st.can_add(p.second)) st.add(p.second);
    }
    if ((int)st.A.size() < n) {
        cout << "OPT n=" << n << " kappa=" << kappa << " FAILED init (" << st.A.size() << ")\n";
        return;
    }
    vector<int> A_sorted = st.A;
    sort(A_sorted.begin(), A_sorted.end());
    double curQ = compute_Q(A_sorted);
    double initQ = curQ;
    double bestQ = curQ;
    vector<int> bestA = A_sorted;

    // SA using single-element replacement moves (keep 0 and D fixed or free)
    int accepted = 0;
    for (int step = 0; step < sa_steps; ++step) {
        double T = 3.0 * pow(0.005, (double)step / max(1, sa_steps));
        int idx = (int)(rng() % n);
        int oldx = st.A[idx];
        int newx;
        if (rng() % 2 == 0) {
            // local jump
            int span = max(10, D / 20);
            int delta = (int)(rng() % (2 * span + 1)) - span;
            newx = max(0, min(D, oldx + delta));
        } else {
            // global jump with slight cusp bias
            double u = U(rng);
            if (rng() % 2 == 0) {
                // symmetric power law near ends
                double v = 0.5 * pow(u, 4.0 / 3.0);
                newx = (rng() % 2 == 0) ? (int)(v * D) : D - (int)(v * D);
            } else {
                newx = (int)(rng() % (D + 1));
            }
        }
        if (!st.can_replace(idx, newx)) continue;
        st.remove_at(idx);
        st.add(newx);
        A_sorted = st.A;
        sort(A_sorted.begin(), A_sorted.end());
        double newQ = compute_Q(A_sorted);
        double dQ = newQ - curQ;
        if (dQ <= 0 || U(rng) < exp(-dQ / T)) {
            curQ = newQ;
            accepted++;
            if (curQ < bestQ) {
                bestQ = curQ;
                bestA = A_sorted;
            }
        } else {
            // revert
            st.remove_at(n - 1);
            st.add(oldx);
        }
    }
    // Compute density histogram of bestA in 10 equal bins + extreme 2% bins
    int actualD = bestA.back() - bestA.front();
    double actualKappa = (double)actualD / (double)(n * n);
    int c02 = 0, c10 = 0, c_mid = 0;
    for (int x : bestA) {
        double u = (double)(x - bestA.front()) / max(1, actualD);
        if (u <= 0.02 || u >= 0.98) c02++;
        if (u <= 0.10 || u >= 0.90) c10++;
        if (u >= 0.40 && u <= 0.60) c_mid++;
    }
    double bf = 0;
    compute_Q(bestA, &bf);
    cout << "OPT n=" << n << " init_k=" << kappa << " actual_k=" << actualKappa
         << " initQ=" << initQ << " bestQ=" << bestQ
         << " bndQ_frac=" << bf
         << " f_edge2%=" << (double)c02 / (0.04 * n)
         << " f_edge10%=" << (double)c10 / (0.20 * n)
         << " f_mid20%=" << (double)c_mid / (0.20 * n)
         << " acc=" << accepted << "\n";
}

int main() {
    mt19937 rng(20261231);
    cout << "=== EXPERIMENT 1A: Can a discrete Sidon set concentrate near 0? ===\n";
    for (int n : {40, 80, 140}) {
        for (double kappa : {4.0, 12.0}) {
            for (double eps : {0.02, 0.05, 0.10}) {
                test_endpoint_concentration(n, kappa, eps, rng);
            }
        }
    }
    cout << "\n=== EXPERIMENT 1B: Cusp-init SA minimizing Q(A) ===\n";
    optimize_Q(14, 0.85, 8000, rng);
    optimize_Q(20, 1.5, 6000, rng);
    optimize_Q(30, 2.0, 4000, rng);
    optimize_Q(45, 2.5, 2500, rng);
    optimize_Q(60, 3.0, 1500, rng);
    optimize_Q(80, 3.5, 800, rng);
    return 0;
}
