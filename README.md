# Specialization and the rational Hodge target

**Conditional result.** Given a family of cycle maps, a test by invariant
functionals and algebraic lifts of specialization kernels suffice to
represent every rational class passing the Hodge test. The geometric inputs
remain open in general.

## Read the argument

1. [The geometric statement](HodgeConjecture/Realization/GeometricHodgeStatement.lean)
   defines `Variety`, `Chow`, `Betti`, `hodgeClasses` and `Statement`.
2. [The proof](Solution.lean) gives the linear argument in
   `HodgeConjecture.Specialization.descent`. [Challenge.lean](Challenge.lean)
   states the same implication independently, using Mathlib alone.
3. [The application](HodgeConjecture.lean) lists the geometric inputs in
   `SpecializationData`. The theorem `GeometricHodge.statement_of_specialization`
   applies the implication to every variety and codimension.

For a smooth projective complex variety $X$ of dimension $d$, fix $p$ and write

$$
Z=\mathrm{CH}_{d-p}(X)_{\mathbf Q},\qquad
V=H^{2p}(X(\mathbf C),\mathbf Q),\qquad
E=\{\alpha\in V:\alpha_{\mathbf C}\text{ passes the }F^p\text{ test}\}.
$$

The filtration is specified independently of the supplied map
$\mathrm{cl}:Z\to V$. The goal is $E\subseteq\operatorname{im}\mathrm{cl}$.

## Why specialization suffices

For each test $i$, the triangle commutes.

$$
\begin{array}{ccc}
V & \xrightarrow{\ T_i\ } & V\\
{\scriptstyle \mathrm{sp}_i}\searrow &&\swarrow{\scriptstyle \mathrm{sp}_i}\\
& W_i &
\end{array}
$$

The other three assumptions are as follows.

- A known subspace $B$ lies in the cycle image.
- Every functional fixed by all $T_i$ that kills $B$ also kills $E$.
- Every vector in each $\ker \mathrm{sp}_i$ has a Chow representative.

Take a functional $\varphi$ vanishing on the cycle image. The triangle puts
$T_i x-x$ in $\ker\mathrm{sp}_i$, so $\varphi(T_i x)=\varphi(x)$.
Since $\varphi$ kills $B$, the second assumption makes it vanish on $E$.
Dual separation gives $E\subseteq\operatorname{im}\mathrm{cl}$.
The argument uses neither a dimension bound nor a group action.

## What the theorem leaves open

The specialization maps and operators in Lean are linear maps. Constructing
them from geometry and proving detection and lifting independently are the
substantive tasks. Merely asserting that some data exist can restate the
goal. For instance, take $B=\operatorname{im}\mathrm{cl}$ and use identity
maps. Then detection itself asks every functional annihilating the cycle
image to annihilate $E$.

The classical interpretation also requires the genuine cycle maps and an
identification of the constructed Betti-to-holomorphic comparison and
filtration with the classical ones. No proof of the Hodge conjecture or
new case of it is claimed.

## Verification

With the pinned Lean toolchain, run

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verify.lean](Verify.lean) checks the Challenge and Solution types in
separate environments and audits both the proof and its geometric
application for axioms. Only the statement in Challenge has a deliberate
placeholder. The [Comparator configuration](comparator.json) selects
`Specialization.descent` alone. On Linux with working Bubblewrap, use
`lake comparator --paranoid` for independent replay. Registration and
independent replay are pending.

The project includes proof adaptations from
[Axiom/Stacks](third_party/axiom-stacks/README.md) and
[Axiom/Weil](third_party/axiom-weil/README.md) under Apache-2.0.
