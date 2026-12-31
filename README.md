# Specialization and the rational Hodge target

**Conditional result.** Fix a family of cycle maps on smooth projective
complex varieties. To obtain a Chow representative for every rational class
passing the filtration test, it suffices to supply specialization data in
codimensions $0 \le p \le \dim X$. Above that range the zero cycle suffices.

**Editorial rule.** Include a result only if it discharges a hypothesis,
establishes a geometric identification needed by the proof, or verifies
a dependency of the final theorem.

## Read the argument

1. [The geometric statement](HodgeConjecture/Realization/GeometricHodgeStatement.lean)
   defines `Variety`, `Chow`, `Betti`, `hodgeClasses` and `Statement`.
2. [The main theorem](HodgeConjecture.lean),
   `GeometricHodge.statement_of_bounded_specialization`, splits the proof at
   the dimension of the variety. `SpecializationData` lists the assumptions
   for the lower range.
3. [The linear argument](Solution.lean) proves `Specialization.descent`.
   [Challenge.lean](Challenge.lean) states the same implication independently
   using Mathlib alone.
4. [The filtered comparison](HodgeConjecture/Realization/GeometricFilteredComparison.lean)
   identifies the test with the rational diagonal of a supplied pure
   Hodge structure when its middle filtration step agrees.

For a smooth projective complex variety $X$ of dimension $d$, fix $p$ and write

$$
Z=\mathrm{CH}_{d-p}(X)_{\mathbf Q},\qquad
V=H^{2p}(X(\mathbf C),\mathbf Q),\qquad
E=\{\alpha\in V:\alpha_{\mathbf C}\text{ passes the }F^p\text{ test}\}.
$$

The filtration is specified independently of the supplied map
$\mathrm{cl}:Z\to V$. The goal is $E\subseteq\operatorname{im}\mathrm{cl}$.

## Which comparison is needed?

Write $b$ for the map from complexified rational Betti cohomology to
holomorphic de Rham hypercohomology used by the geometric statement.
[Rational coefficient projections](HodgeConjecture/Realization/DeRham/AnalyticCoefficientProjection.lean)
recover every tensor coefficient, so $b$ is injective in every degree.
When the rational Betti group is finite dimensional, an independent
[comparison using complex cochains](HodgeConjecture/Realization/DeRham/AnalyticComplexSingularComparison.lean)
gives equality of dimensions. Hence $b$ is bijective and maps each
pulled-back filtration step onto its holomorphic counterpart. This
dimension argument does not identify the two maps.

In degree $2p$, suppose $S$ is a pure rational Hodge structure of weight
$2p$ on $V$. It supplies finite-dimensionality. One equality of complex
subspaces suffices for the rational diagonal.

$$
b(F^p_S)=F^p_{\mathrm{hol}}
\quad\Longrightarrow\quad
\bigl(\alpha\in E\ \Longleftrightarrow\ 1\otimes\alpha\in S^{p,p}\bigr).
$$

Injectivity identifies $F^p_S$ with the pullback of $F^p_{\mathrm{hol}}$.
Conjugation fixes $1\otimes\alpha$, so membership in the middle step
also gives membership in its conjugate. `Variety.at_iff_of_comparison`
transfers the cycle statement in both directions with the same map.
`represents_piece_of_bounded_specialization` applies this to the
specialization criterion.

## Above the dimension

When $p>d$, every term of the filtered holomorphic complex vanishes.
Below $p$ this follows from truncation. In degrees at least $p$, it follows
from [alternation in dimension $d$](HodgeConjecture/Geometry/Holomorphic/Dimension.lean).
The comparison is injective on rational classes, so $E=0$.
[The vanishing proof](HodgeConjecture/Realization/GeometricAboveDimension.lean)
then takes the zero Chow cycle. [Projective geometry](HodgeConjecture/Realization/ProjectiveTopology.lean)
supplies Hausdorffness and second countability of the complex points.

## Specialization in codimensions zero through the dimension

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
This linear argument also works for infinite-dimensional vector spaces.

## What the theorem leaves open

The theorem still takes a cycle map for every $X$ and $p$. Only the
specialization data are restricted to $p \le d$, including $p=0$.
The original `statement_of_specialization` follows by restricting a
family of data supplied for all codimensions.

The specialization maps and operators in Lean are linear maps. Constructing
them from geometry and proving detection and lifting independently are the
substantive tasks. Merely asserting that some data exist can restate the
goal. For instance, take $B=\operatorname{im}\mathrm{cl}$ and use identity
maps. Then detection itself asks every functional annihilating the cycle
image to annihilate $E$.

The classical application still requires genuine cycle maps, a geometric
pure Hodge structure and the middle-step equality for that structure
under the constructed comparison. General Betti finiteness is not
established here. No proof of the Hodge conjecture or new case of it
is claimed.

## Verification

With the pinned Lean toolchain, run

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verify.lean](Verify.lean) checks the Challenge and Solution types in
separate environments. It checks axioms and proof dependencies for the
two codimension ranges, the filtered comparison and the application to
the rational diagonal. Only the statement in Challenge has a deliberate
placeholder. The [Comparator configuration](comparator.json) selects
`Specialization.descent` alone. On Linux with working Bubblewrap, use
`lake comparator --paranoid` for independent replay. Registration and
independent replay are pending.

The project includes proof adaptations from
[Axiom/Stacks](third_party/axiom-stacks/README.md) and
[Axiom/Weil](third_party/axiom-weil/README.md) under Apache-2.0.
