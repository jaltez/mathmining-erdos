# Blind Adversarial Review — Erdős #44 (DeepSeek Flash via omp)

Reviewer seat: DeepSeek Flash (`omp`, blind, cold context, `--no-context-files --no-rules --no-skills`, read+bash tools). Scope: only the listed artifacts; no HANDOFF.md, RESEARCH.md, data/, scouting/, git history, or other problem directories.

# Blind Adversarial Referee Report — Erdős Problem #44 (PARTIAL claim)

## 1. Statement fidelity
- Upstream `Erdos44.erdos_44` (read directly at `/root/lts-lean/formal-conjectures/.../44.lean`) uses `IsSidon` = the standard B₂ pair-sum condition (checked in `FormalConjecturesForMathlib/Combinatorics/Basic.lean:68`), `∀ᵉ N≥1, A⊆Icc 1 N, IsSidon A, ε>0, ∃ᵉ M>N, B⊆Icc (N+1) M, IsSidon (A∪B), (1−ε)√M ≤ (A∪B).card`, still `sorry` upstream. The audited theorem is literally the same shape with coefficient `1/√2 − ε`; quantifiers, disjoint-range structure, and Sidon predicate all match. No degeneracy: `N ≥ 1` is a hypothesis, `A = ∅` is allowed (non-vacuous — the conclusion is then the pure Bose–Chowla density bound, true and hard). `M > N` and `B ⊆ Icc (N+1) M` block the trivial small-`M` cheat. The PARTIAL framing (claim `partial` in manifest, stated in SUBMISSION, notes, and theorem name) is consistent everywhere; no overclaim of density 1−ε.

## 2. Mathematical correctness (independently recomputed)
- **Bose–Chowla:** I rebuilt GF(p²) as F_p[x]/(x²−d) (d a nonsquare), found a generator by exhaustive enumeration, took discrete logs of θ+x, and brute-force verified the B₂ property for p = 3,5,7,11,13,83: all Sidon, |S|=p, S ⊆ [0,p²−2]. The Lean four-point lemma (equal sum + equal product in a field ⇒ equal unordered pair; the θ-not-scalar argument forcing x₁+y₁=x₂+y₂ and x₁y₁=x₂y₂) is correct as written.
- **Separated-block deletion:** the 16-case union-Sidon proof covers all (A/B)-type splits; the three "trivial" range cases are genuinely contradictory (B-elements ≥ t > 2N ≥ A-sums). The cardinality bound |S| ≤ |B| + 4|A|² is sound: deletion pairs map injectively into D(A)/Σ(A) (injection via Sidon uniqueness of B₀ — Psum permits q₁≤q₂ including doubles, handled correctly by `sidon_sum_unique`), and every deleted element is the endpoint of a deletion pair (the sum-condition includes b′=b, so single elements with b+b∈Σ(A) are captured). Recomputed independently: N=13, A={1,2,4,8,13}, p=101 → t=10240, |B|=81, |A∪B|=86, A∪B Sidon, range and budget satisfied — matches `report.json` exactly.
- **Analytic chain** (exact `Fraction`/integer-sqrt arithmetic, my own script): M=2p²+3N−2 satisfies p² ≤ M ≤ 2p²+3N; M/2 ≤ (p+3N/(4p))²; 8N² < εp; 3N/(4p) ≤ 4N² (needs N≥1, p≥3 — both derived); final step (1/√2−ε)√M ≤ p−4N² ≤ |A∪B| verified by exact squaring for (N=13, p=3001, ε=1/2) and (N=1, p=83, ε=1/10), and directly for the concrete witness (N=13, p=101, ε=1/8: 86 ≥ (1/√2−1/8)√20439). All pass. My initial failing case (p=101, ε=1/8 via the proof chain) was my own test error — it violates the theorem's own prime-selection hypothesis 8N²<εp; the Lean proof selects p by Bertrand after that hypothesis, so no gap. Case coverage: 100% — no case splits left implicit; the kernel closes everything.

## 3. Mechanical verification (re-run by me)
- `tools/check_lean.sh ... --json /tmp/omp_lean_report.json --timeout 600`: **verdict accepted**, axioms exactly `[propext, Classical.choice, Quot.sound]`, `error_lines: []`, no sorry-admonition. Matches the on-disk `verify/lean_report.json`. Static lint in the script strips comments before scanning and forbids `sorry`/`admit`/`native_decide`/`axiom`/`unsafe`/debug options; the script compiles the file inside the pinned formal-conjectures checkout, so `IsSidon` and imports are the real upstream ones (no custom `Fact`/`IsSidon` shadowing possible).
- `verify/check.py --self-test` and `--verify`: both pass (positive controls p=3..257, extension witnesses, exact density decisions; six negative controls all rejected). Circularity: `check.py` imports only stdlib, nothing from `experiments/`, and uses an independent F_p[x]/(x²−d) implementation rather than the Lean construction's logic. Floating point appears only in display fields (`density_float`, `asymptotic_sanity`); every accept/reject decision uses exact `Fraction`/integer squaring. The `eps*sqrt(2) ≥ 1` shortcut branch is the legitimate trivial case (1/√2−ε ≤ 0 ⇒ LHS ≤ 0 ≤ card).

## 4. Closing step
Finite-to-all-n transition is uniform, not per-instance: Bertrand (`Nat.exists_prime_lt_and_le_two_mul` on max(m,2)+1) supplies p > max(2, 8N²/ε) for every N≥1, ε>0, and every inequality afterward is uniform in p — kernel-verified, no asymptotic hand-waving, no boundary gap (N=1, A={1} exercised numerically).

## 5. Citations / honesty
- Singer 1938 (Trans. AMS 43, 377–385), Balogh–Füredi–Roy (arXiv:2103.15850), Eberhard–Manners (arXiv:2107.05744), and erdosproblems.com/44 are real and correctly described; the Bose–Chowla construction is standard folklore, and the submission explicitly disclaims novelty and priority. AI disclosure and reviewer identity (DeepSeek-family, disclosed same-family) are honest; reviewer files were out of scope.

## Objections
- **OBJ-1 (MINOR):** External citations `arXiv:2510.19804` (Alexeev–Mixon), the EPD submission `x3657u`, and the erdosproblemaday links could not be verified (network unavailable). Not load-bearing: they only contextualize the known frontier of a folklore result and support no step of the proof.
- **OBJ-2 (MINOR):** The proof's finite-witness density for small p (e.g. 0.6015 for N=13, p=101 at ε=1/8) can undershoot 1/√2 for fixed finite parameters; this is inherent to the theorem (√M < 2p for small p) and fully covered by the ε-dependence, but a careless reader of the experiment table could mistake per-instance densities for the asymptotic constant. Presentation-level only.
- **OBJ-3 (MINOR):** `verify/check.py` embeds a static source audit of the Lean file (token greps) inside the same tool that reports the verdict; this is hygiene only and fully redundant with the kernel compile and axiom audit, so no trust is placed in it. Cosmetic separation of concerns, not a control weakness.

No FATAL or MAJOR objections. The result is a genuine, kernel-verified, strictly weaker partial statement, honestly labeled PARTIAL.

```text
OPEN_OBJECTIONS: 0
VERDICT: PASS
```
