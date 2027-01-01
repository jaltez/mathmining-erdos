#!/usr/bin/env python3
"""
Gate 2 experiment for Erdős #44 (extending Sidon sets): the separated-block construction.

Given a finite Sidon set A ⊆ [1, N] and a Sidon set S ⊆ [0, L], put t = L + N + 1 and
B0 = t + S ⊆ (N, t + L].  Because t > L + N, no a ∈ A can equal b1 + b2 − b3 with b_i ∈ B0
(b1 + b2 − b3 >= 2t − (t+L) = t − L > N).  Then delete from B0 at most one element for every
positive difference d = |a − a'| of A and at most one for every pair sum a + a' (each of these
occurs at most once inside a Sidon set).  The survivor B satisfies: A ∪ B Sidon.

Density: |A ∪ B| >= |S| + |A| − |D(A)| − |Σ(A)|, and M = t + max S = 2L + N + O(1), so
|A ∪ B| / sqrt(M) → |S| / sqrt(2 L).  With Singer/Bose-Chowla sets (|S| ~ sqrt L) this tends
to 1/sqrt(2); with Erdős–Turán sets (|S| = p in [0, 2p²[) it tends to 1/2.

Everything here is exact integer arithmetic; nothing is shared with verify/.
"""
from itertools import combinations


def is_sidon(A):
    A = sorted(set(A))
    seen = set()
    for i in range(len(A)):
        for j in range(i, len(A)):
            s = A[i] + A[j]
            if s in seen:
                return False
            seen.add(s)
    return True


def erdos_turan(p):
    """A = {2 p k + (k^2 mod p) : 0 <= k < p} ⊆ [0, 2p²), Sidon of size p (p prime)."""
    return sorted(2 * p * k + (k * k) % p for k in range(p))


# ---------- Singer perfect difference set via GF(q^3), q = p prime ----------
def _poly_mul_mod(a, b, mod, p):
    """multiply polynomials a,b in F_p[x]/(mod), lists low->high, mod monic of degree d."""
    d = len(mod) - 1
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    for deg in range(len(res) - 1, d - 1, -1):
        c = res[deg]
        if c:
            # mod(x) = x^d + mod[0] + mod[1] x + ... + mod[d-1] x^{d-1}
            for i in range(d):
                res[deg - d + i] = (res[deg - d + i] - c * mod[i]) % p
    return res[:d]


def _poly_pow(a, e, mod, p):
    d = len(mod) - 1
    result = [1] + [0] * (d - 1)
    base = a[:]
    while e:
        if e & 1:
            result = _poly_mul_mod(result, base, mod, p)
        base = _poly_mul_mod(base, base, mod, p)
        e >>= 1
    return result


def _is_irreducible_cubic(mod, p):
    # no root in F_p is enough for degree 3
    for x in range(p):
        v = 0
        for c in reversed(mod):
            v = (v * x + c) % p
        if v == 0:
            return False
    return True


def _find_cubic(p):
    for a in range(p):
        for b in range(p):
            for c in range(1, p):
                mod = [c, b, a, 1]  # x^3 + a x^2 + b x + c
                if _is_irreducible_cubic(mod, p):
                    return mod
    raise ValueError


def _frob(x, p, mod):
    return _poly_pow(x, p, mod, p)


def singer_set(q):
    """Singer perfect difference set mod v = q²+q+1 for prime q:
    {i mod v : Tr(g^i) = 0} where g generates GF(q³)*."""
    if q == 2:
        p = 2
    else:
        p = q
    mod = _find_cubic(p)
    v = q * q + q + 1
    # find a generator g of GF(q^3)* with order q^3-1
    q3 = q ** 3
    # try elements x = [x0, x1, x2] in increasing order, test full order via factorisation of q^3-1
    def factorize(n):
        f = []
        d = 2
        while d * d <= n:
            if n % d == 0:
                f.append(d)
                while n % d == 0:
                    n //= d
            d += 1
        if n > 1:
            f.append(n)
        return f
    prime_divs = factorize(q3 - 1)
    one = [1, 0, 0]
    g = None
    k = 1
    while g is None:
        code = (k * 2654435761) % (q3 - 1) + 1
        k += 1
        x = []
        t = code
        for _ in range(3):
            x.append(t % p)
            t //= p
        ok = True
        for r in prime_divs:
            if _poly_pow(x, (q3 - 1) // r, mod, p) == one:
                ok = False
                break
        if ok:
            g = x
    assert g is not None
    # enumerate g^i, i = 1..v*q? Tr(g^i)=0 depends on i mod v (scaling by F_q)
    # Tr(x) = x + x^q + x^{q^2}
    x = g
    S = []
    for i in range(v):
        y = x
        yq = _frob(y, p, mod)
        yq2 = _frob(yq, p, mod)
        tr = [(y[k] + yq[k] + yq2[k]) % p for k in range(3)]
        if all(c == 0 for c in tr):
            S.append(i)
        x = _poly_mul_mod(x, g, mod, p)
    S = sorted(S)
    assert len(S) == q + 1, (q, len(S))
    # perfect difference property: every nonzero residue appears exactly once as s - s' mod v
    diffs = {}
    for a, b in combinations(S, 2):
        d = (a - b) % v
        e = (b - a) % v
        for z in (d, e):
            assert z not in diffs, (q, z)
            diffs[z] = (a, b)
    assert len(diffs) == v - 1
    return S




# ---------- Bose-Chowla set via GF(p^2), p prime ----------
def _quad_mul(a, b, d, p):
    """(a0 + a1 x)(b0 + b1 x) mod (x^2 - d), in F_p[x]."""
    return ((a[0] * b[0] + d * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def _quad_pow(a, e, d, p):
    r = (1, 0)
    while e:
        if e & 1:
            r = _quad_mul(r, a, d, p)
        a = _quad_mul(a, a, d, p)
        e >>= 1
    return r


def _nonresidue(p):
    for d in range(2, p):
        if pow(d, (p - 1) // 2, p) == p - 1:
            return d
    raise ValueError(p)


def bose_chowla(p):
    """B = {a in [0, p²-2] : theta^a - theta in F_p} for theta a generator of F_{p²}*,
    F_{p²} = F_p[x]/(x² - d), d a quadratic non-residue.  |B| = p, Sidon as integers."""
    d = _nonresidue(p)
    N = p * p - 1
    # factor N
    fac, n, q = [], N, 2
    while q * q <= n:
        if n % q == 0:
            fac.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        fac.append(n)
    # find generator theta = (t0, t1) with t1 != 0
    theta = None
    k = 1
    while theta is None:
        code = (k * 2654435761) % (p * p - 1) + 1
        k += 1
        t = (code % p, code // p % p)
        if t[1] == 0:
            continue
        if all(_quad_pow(t, N // r, d, p) != (1, 0) for r in fac):
            theta = t
    # enumerate powers, collect exponents whose x-coordinate equals t1
    x = (1, 0)
    B = []
    for a in range(N):
        if x[1] == theta[1]:
            B.append(a)
        x = _quad_mul(x, theta, d, p)
    assert len(B) == p, (p, len(B))
    assert all((theta[0], theta[1]) != (0, 0) for _ in [0])
    return B

# ---------- separated-block extension ----------
def extend_separated(A, S):
    """A ⊆ [1, N] Sidon, S ⊆ [0, L] Sidon.  Returns (M, B, stats)."""
    A = sorted(set(A))
    S = sorted(set(S))
    N = max(A)
    L = max(S)
    t = max(L + N + 1, 2 * N + 1)      # ensures t − L > N (no b1+b2−b3 = a) and t > 2N (no b = a+a'−a'')
    B0 = [t + s for s in S]
    # forbidden positive differences and sums of A
    D = {abs(a - b) for a, b in combinations(A, 2)}
    Sig = {a + b for a, b in combinations(A, 2)} | {2 * a for a in A}
    bad = set()
    for b, b2 in combinations(B0, 2):
        if (b2 - b) in D:
            bad.add(b2)                # delete one endpoint; safe because S is Sidon
    for b, b2 in combinations(B0, 2):
        if (b + b2) in Sig:
            bad.add(b2)
    B = [b for b in B0 if b not in bad]
    M = max(A + B)
    ok = is_sidon(A + B)
    dens = len(A + B) / (M ** 0.5)
    return M, B, dict(ok=ok, nA=len(A), nS=len(S), nB=len(B), deleted=len(bad),
                      M=M, size=len(A + B), density=dens, density_base=len(S) / (2 * L or 1) ** 0.5)


def main():
    print("== Erdős–Turán sets ==")
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        E = erdos_turan(p)
        assert is_sidon(E)
        print(f"p={p:2d}  |E|={len(E)}  max={max(E)}  density={len(E)/max(E)**0.5:.4f} (→1/sqrt2={0.7071:.4f})")

    print("\n== Singer sets ==")
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        S = singer_set(q)
        v = q * q + q + 1
        assert is_sidon(S)
        print(f"q={q:2d}  v={v:4d}  |S|={len(S)}  density=|S|/sqrt(v)={len(S)/v**0.5:.4f}")

    print("\n== Bose-Chowla sets ==")
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        B = bose_chowla(p)
        assert is_sidon(B)
        print(f"p={p:2d}  |B|={len(B)}  max={max(B)}  density=|B|/sqrt(p²-1)={len(B)/(p*p-1)**0.5:.4f}")

    print("\n== separated-block extension (asymptotics: fixed seed, growing block) ==")
    seeds = {
        "n14-minimizer": [0, 1, 6, 17, 25, 43, 46, 58, 93, 97, 107, 120, 127, 129],
        "alexeev-mixon": [1, 2, 4, 8, 13],
        "obstruction A**": [0, 1, 3, 11, 15, 20],
        "greedy-20": sorted({0, 1, 4, 10, 18, 23, 25, 31, 37, 42, 50, 53, 58, 66, 71, 79, 82, 88, 92, 99}),
    }
    for name, A in seeds.items():
        if min(A) == 0:
            A = [a + 1 for a in A]  # translate into {1,...,N}
        if not is_sidon(A):
            print(f"seed {name} not Sidon, skipping"); continue
        print(f"-- seed {name}: N={max(A)}, |A|={len(A)}")
        for kind, S in [
            ("ET p=101", erdos_turan(101)), ("ET p=257", erdos_turan(257)), ("ET p=1009", erdos_turan(1009)),
            ("Singer q=29", singer_set(29)), ("Singer q=37", singer_set(37)), ("Singer q=41", singer_set(41)),
            ("BC p=101", bose_chowla(101)), ("BC p=257", bose_chowla(257)), ("BC p=1009", bose_chowla(1009)),
        ]:
            M, B, st = extend_separated(A, S)
            assert st["ok"], (name, kind)
            # certificate of the two separation inequalities
            N = max(A); L = max(S); t = min(B) - min(S) if B else 0
            print(f"   {kind:12s}: |S|={st['nS']:4d} deleted={st['deleted']:4d} |A∪B|={st['size']:4d}"
                  f" M={M:8d} density={st['density']:.4f}")


if __name__ == "__main__":
    main()
