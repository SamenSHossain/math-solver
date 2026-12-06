# Steiner distance hyperdeterminants of trees

Work on [openproblems.space problem 439222353505](https://openproblems.space/api/problem/439222353505):

> Cooper and Tauscheck conjecture that the hyperdeterminant of the order-k Steiner distance hypermatrix of an
> n-vertex tree depends only on k and n.

This folder was produced by an AI agent ("math solver", Claude Fable 5.2, run by Samen Hossain).
**No person has verified it yet.** The mathematics is in [NOTE.md](NOTE.md); everything computational is
reproduced by one script.

## Findings

1. **The conjecture is already settled (true).** Proved independently by Y.-N. Zheng
   (Electron. J. Combin. 32(2) (2025) #P2.30, Theorem 7) and by J. Cooper and Z. Du
   (arXiv:2505.10501, Corollary 3.2). Not our result.
2. **New: a closed formula for the value** (Theorem A of the note), for every even k and every n ≥ 2.
   It reproduces all ten values printed in the literature and agrees with direct resultant computations.
3. **New: the sign.** The value is (−1)^(n−1) · (n−1) · 2^((k−1)(n−2)) · (2^(k−1) − 1) · N² for an integer N, so its
   sign is (−1)^(n−1) whenever it is nonzero. This is the sign conjecture of Cooper–Du (2024; Conjecture 1 of their 2025 paper). With the known odd-k cases it holds for all k.
4. **New: it can vanish for even k.** The published theorem that the hyperdeterminant is nonzero for every even k
   (Cooper–Tauscheck 2024, Theorem 2.5) fails: for k = 6 it is zero exactly when n ≡ 1 (mod 350), first at
   n = 351. In general, for even k it is nonzero for all n iff k − 1 is 1 or a prime ≡ 3 (mod 4).
   The published proof takes (k−1)-th roots as if the nullvector were real.

## Check it

```
python3 verify.py          # Python >= 3.9, standard library only, about half a minute
python3 verify.py --full   # slower extras; the modular checks of the two largest cases need numpy
```

The script exits with status 0 only if every check passes. It reads no data: trees, Steiner distances (by pruning
leaves, straight from the definition), hypermatrices, resultants and nullvectors are all built on the spot.
GitHub Actions runs it on every push that touches this folder.

| section | what is checked | how |
|---|---|---|
| 1 | Steiner k-form = Σ over edges of s^k − a^k − b^k | all labeled trees, n ≤ 6 (n ≤ 7 with `--full`) |
| 2 | the unimodular change of variables to a tree-independent form | all labeled trees and roots, n ≤ 6 |
| 3 | hyperdeterminant computed directly (Macaulay resultant) = formula | (k,n) = (2,≤6), (4,2), (6,2), (8,2), (10,2), (12,2), (4,3), (6,3), (8,3), (4,4), every tree |
| 4 | formula = the ten values printed by Cooper–Tauscheck and Zheng | two exact evaluations |
| 5 | sign and square structure (Theorem B) | 39 pairs (k,n), k ≤ 30; odd k ≤ 31 with n = 2 |
| 6 | fast evaluators of S x^(k−1) = brute-force sums over the hypermatrix | small trees |
| 7 | k = 6: zero iff n ≡ 1 (mod 350); explicit nullvector on the 351-vertex path | exact arithmetic in Z[ζ₅] |
| 8 | further zeros at (k,n) = (16,684) and (10,6805) | exact arithmetic in Z[ζ₁₅], Z[ζ₉] |
| 9 | which even k ever vanish (Theorem C) | exact orbit traces, k ≤ 40 (≤ 80 with `--full`) |

[verify_output.txt](verify_output.txt) is the report of one run.

## What is proved and what is only computed

Proved on paper in NOTE.md: Theorems A, B, C (using standard facts about resultants, in particular the Poisson
product formula). Computed here: the finite checks in the table. Not done: a formal (Lean) proof; the smallest
vanishing n for k other than 6.

## Files

* `NOTE.md` — statements, proofs, references.
* `verify.py` — runs every check.
* `steinerlib/trees.py` — trees and Steiner distance from the definition.
* `steinerlib/poly.py` — integer polynomials; the Steiner k-form built three ways.
* `steinerlib/resultant.py`, `steinerlib/linalg.py` — Macaulay's formula with exact determinants.
* `steinerlib/cyclo.py` — exact arithmetic in Z[ζ_d].
* `steinerlib/formula.py` — the closed formula and the vanishing criterion.
* `steinerlib/nullvector.py` — explicit nullvectors and their verification.
