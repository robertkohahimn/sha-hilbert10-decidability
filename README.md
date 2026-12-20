# Decidability of Rational Points on Abelian Torsors and Kummer Surfaces, and Terminating Algorithms for Mordell–Weil and Tate–Shafarevich Groups

**Author:** Minh Khoa Pham (`Independent researcher`) · **License:** CC BY 4.0  
**Preprint:** [`hexagon:2612.04924v1`](https://hexagonmath.org/abs/2612.04924)

## Headline Results (From Finiteness of $\mathrm{Sha}$ & Low-Rank Exact BSD — Unconditional under OpenAI's 2026 Preprints)
1. **Equation-Only Decidability for Abelian Torsors:** Terminating algorithm deciding $T(k) \neq \emptyset$ for every torsor $T$ under an abelian variety over every number field $k$ directly from homogeneous defining equations of $T \subset \mathbb{P}^N_k$ alone (without taking $A$, its group law, $A^\vee$, or $\operatorname{Pic}(T_{\bar k})$ as input), by dovetailing rational-point search against effective Zariski-local Azumaya Brauer–Manin enumeration.
2. **Universal $L$-Function-Free Mordell–Weil & $\ell$-Primary $\mathrm{Sha}$ Algorithm:** For every abelian variety $A/k$ over every number field $k$ and every prime $\ell$, terminating algorithm computing $\operatorname{rank} A(k)$, $A(k)_{\mathrm{tors}}$, a $\mathbb{Z}$-basis of $A(k)/A(k)_{\mathrm{tors}}$, and the exact finite abelian group $\mathrm{Sha}(A/k)[\ell^\infty]$.
3. **Complete $\mathrm{Sha}$ & Turing-Equivalence Dichotomy:** Terminating computation of the complete finite abelian group $\mathrm{Sha}(E/\mathbb{Q})$ for every elliptic curve $E/\mathbb{Q}$ of rank $r \in \{0, 1\}$, and proof that for general $A/k$ (and rank $r \ge 2$), computing complete $\mathrm{Sha}(A/k)$ is Turing-equivalent to bounding $\max\{\ell : \mathrm{Sha}(A/k)[\ell] \neq 0\}$.
4. **Kummer K3 Surfaces, Zero-Cycles of Degree 1, and Stoll's Equality:** Exact scope of Brauer–Manin exactness and decidability in the Skorobogatov–Swinnerton-Dyer, Harpaz–Skorobogatov, and Harpaz Kummer families, zero-cycles of degree 1 on all smooth projective curves and rationally connected fibrations over curves, and Stoll's equality between the Mordell–Weil sieve, finite abelian descent, and the Brauer–Manin locus.

## Repository Layout & Verification
- `main.tex` — Complete single-pass `amsart` manuscript.
- `anc/verify_sha_decidability.py` — Pure standard-library Python verification suite (**1,025 checks, 0 failures**). Run: `python3 anc/verify_sha_decidability.py`
- `lean/ShaDecidability.lean` & `lean/lean-toolchain` — Standalone core Lean 4.33.1 formalization (**17 audited theorems**, zero `sorry`, zero external imports, standard axioms only). Run: `cd lean && lean ShaDecidability.lean`
