# C₄₁b ≤ 431/250 = 1.724 — Ambidextrous Moving Sofa Constant

Certified exact rational upper bound for the ambidextrous moving sofa constant (`teorth/optimizationproblems` **#41b**):

$$C_{41b} \;\le\; \frac{431}{250} \;=\; 1.724$$

improving the standing unrefereed bound `4317/2500 = 1.7268*` (`[Feng2026c41b]`) by `0.0028` (and `[Pinho2026]` `1.727*`, `[Kir2026]` `433/250 = 1.732*`, `[Pat2026]` `2√2 − 1 ≈ 1.8284*`), for all continuous rigid motions (monotone or non-monotone, arbitrary rotation) through a unit-width $Z$-shaped corridor with corner separation $M - 1 > \operatorname{diam}(S)$.

## Key Mathematical & Algorithmic Innovations

1. **$180^\circ$ $Z$-Corridor Time-Reversal Symmetry (`e ≤ 0` WLOG, Theorem 2.2):** Applying the isometric involution $\rho_M(x, y) = (1 - x, M + 1 - y)$ and reversing time negates the net exit orientation $e \mapsto -e$, completely eliminating the lower strip-crossing cutoff $\theta_- = \arcsin(1/T)$ that trapped prior two-angle relaxations at `1.72666`.
2. **Asymmetric Five-Corridor Reduction on `h₀ + h₁ ≤ 1` (Theorem 3.1):** On the three exact Pythagorean angles $\theta_+ = \arccos(504/865) \approx 54.36^\circ$, $\theta_1 = \arcsin(60/109) \approx 33.40^\circ$, $\theta_2 = \arcsin(20/29) \approx 43.60^\circ$, $180^\circ$ rotational symmetry $\tau_{x_1}(x, y) = (x_1 - x, 1 - y)$ restricts $F_6$ to $h_0 + h_1 \le 1$, after which dropping $L_2(\theta_2)$ preserves $F_6 \subseteq F_5$ while reducing the problem to 9 dimensions (`SUP_5 ≈ 1.71673` vs `SUP_4 ≈ 1.72569 > 1.724`).
3. **Exact Surviving-Hull Clamping in Rotated `(A, B)` Coordinates (Theorem 4.1):** Clamping $(A_k, B_k)$ to the exact rational extrema of the surviving fattened hull $\widehat{F}_K(P)$ requires neither connectedness nor $1/\sin\theta_k \le T$, enabling a compact staged certificate (`3D → 7D → 9D`) closing in **`1,939,052` leaves (`1.1 MB` gzipped)** — smaller than every prior 7D two-angle certificate.

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | Self-contained manuscript with complete proofs |
| `cert/tree.bin.gz` | Deterministic staged preorder certificate (`1,939,052` leaves, `1.1 MB`) |
| `cert/cert.json` | Machine-readable exact rational spec, SHA-256 checksums, verification logs |
| `src/verify_zero_float.py` | **Verifier 1:** AST-pure `(0,0,0)` zero-float Python (`flint.fmpq` + `--stdlib` `fractions.Fraction`) |
| `verify/verifier_exact.cpp` | **Verifier 2:** Clean-room zero-dependency C++20 exact arbitrary-precision `BigRat` + `zlib` + OpenMP |
| `src/hp_check.py` | 50-digit `mpmath` audit & `[Pat2026]` / `[Romik2016]` calibration (`3.11e-61` error) |
| `tests/test_c41b.py` | `pytest -q -W error` suite (`17` tests incl. AST purity, Lean parity, `12/12` negative controls) |
| `lean/C41bSofa/` | Standalone pure-`Init` Lean 4.36.0 formalization (`26/26` theorems, `0` Mathlib, `0 sorryAx`, `0 Classical.choice`, `0 native_decide`) |
| `search/gen_cert.cpp` | Untrusted deterministic parallel certificate generator |

## Independent Reproduction

```bash
# 1. Build and audit standalone pure-Init Lean 4.36.0 formalization
cd lean && lake build && lake env lean C41bSofa/AuditAxioms.lean && cd ..

# 2. Run 50-digit mpmath calibration & pytest -W error (incl. 12 adversarial negative controls)
python3 src/hp_check.py
g++ -O3 -fopenmp -Wall -Wextra -Werror -std=c++20 verify/verifier_exact.cpp -o verify/verifier_exact -lz
pytest -q -W error tests/test_c41b.py

# 3. Full 100% exact rational replay (Verifier 2: C++20 zero-dependency BigRat)
OMP_NUM_THREADS=8 ./verify/verifier_exact cert/tree.bin.gz 431 250

# 4. Full 100% exact rational replay (Verifier 1: AST-pure Python / flint.fmpq)
python3 src/verify_zero_float.py cert/tree.bin.gz --jobs 8
```

## License

MIT License. Copyright (c) 2026 Lluís Eriksson.
