# Resolution of the Two-Way Quantum Deficit Super-Saturation Problem and the Noise-Entanglement Trade-Off Across All Dimensions

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript and four-layer verification suite resolving two open problems of Horodecki, Horodecki, Horodecki, Oppenheim, Sen(De), Sen, and Synak (*Phys. Rev. A* **71**, 062307 (2005), `arXiv:quant-ph/0410090`, Sec. X & XIV) and Modi, Brodutch, Cable, Paterek, and Vedral (*Rev. Mod. Phys.* **84**, 1655 (2012), `arXiv:1112.6238`, Sec. III.A.4):

1. Do there exist bipartite states whose two-way quantum deficit satisfies $\Delta(\rho) > \frac{1}{2} I(\rho)$?
2. Does $2 E_{R,\mathrm{SEP}}(\rho) + S(\rho) \le 2\log_2 d$ hold for all states on $\mathbb{C}^d \otimes \mathbb{C}^d$?

## Verification Layers

- `verify/verify_zero_float.py`: Self-audited AST `(0, 0, 0)` zero-float exact-$\mathbb{Q}$ matrix verification ($d = 2$ to $6$, two-copy overlap $d = 2$ to $4$, general two-qubit separable-ball witness on non-uniform rational spectra, $d = 3, p = 2/3$ strict-CLOCC check) and certified rational Taylor-interval brackets ($N = 36$, width $3 \times 10^{-13}$ for $p_c(d)$) for Table 1, $C_2$, $R_*$, and $c_1$.
- `verify/hp_check.py`: 50-digit `mpmath` evaluation (`HP_ALL_PASS`) of all transcendental decimals in Table 1 and Appendix A, including 50-digit root-finding for $p_c(d)$ up to $d = 1000$ with derivative-based root error bounds $|\mathcal{E}_d(\hat{p})| / \mathcal{E}_d'(\hat{p}) < 10^{-49}$.
- `tests/test_verification.py`: `pytest -W error` regression suite with five adversarial negative controls.
- `lean/QuantumDeficit.lean` & `lean/AuditAxioms.lean`: Lean 4.36.0 (`Init`-only, `warningAsError = true`, zero `sorry`/`admit`/`native_decide`, standard axioms `[propext, Quot.sound]`) formalizing 18 all-dimension algebraic, polynomial, and integer-power certificates over `Nat` and `Int`.
- `paper/main.tex` & `paper/main.pdf`: Self-contained manuscript with zero LaTeX warnings and zero overfull/underfull boxes.

## Reproduction

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean AuditAxioms.lean
```
