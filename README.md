# Specialization and the rational Hodge target

**Conditional result.** Supply cycle maps and specialization data for
$1\le p\le\dim X$ on smooth projective complex varieties. With the
component map in codimension zero and the zero map above the dimension,
the full target holds if and only if any two complex points on the same
irreducible component can be joined by a path. This last condition is
automatic in dimension zero.

**Editorial rule.** Include a result only if it discharges a hypothesis,
establishes a geometric identification needed by the proof, or verifies
a dependency of the final theorem.

## Read the argument

1. [The geometric statement](HodgeConjecture/Realization/GeometricHodgeStatement.lean)
   defines `Variety`, `Chow`, `Betti`, `hodgeClasses` and `Statement`.
2. [The main theorem](HodgeConjecture.lean),
   `GeometricHodge.statement_iff_of_positive_specialization`, separates
   codimension zero, positive codimensions up to the dimension and the
   range above it. `fromPositive` assembles the three maps.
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

The filtration is specified independently of the cycle map
$\mathrm{cl}:Z\to V$. The goal is $E\subseteq\operatorname{im}\mathrm{cl}$.

## Codimension zero and `aVanishingCycle`

The [component map](HodgeConjecture/Realization/GeometricCycleZeroComponents.lean)
sends the fundamental class of a component $C$ to the indicator of
$C(\mathbf C)$. Smoothness makes the components open and closed, so the
indicator is a singular zero-cocycle. No principal divisor can come from
a carrier of dimension $d+1$. The map therefore descends to rational Chow.
[Evaluation on one point of each component](HodgeConjecture/Realization/GeometricCycleZeroLift.lean)
recovers every coefficient. The map is injective and is zero exactly when
the scheme is empty.

[`aVanishingCycle`](Solution.lean) takes the second map minus the first,
following the [signed ruling convention](https://github.com/what-social-construct/HodgeConjecture/blob/cd3501fdf1a100e59eb57b2bb77d32f954801288/HodgeConjecture/Realization/Etale/QuadricDiagonal.lean#L37).
In degree zero use the two evaluations at $x$ and $y$.

$$
\delta_{x,y}=\operatorname{ev}_y-\operatorname{ev}_x,\qquad
\operatorname{im}(\mathrm{cl}_0)
=\bigcap_{C}\ \bigcap_{x,y\in C(\mathbf C)}\ker\delta_{x,y}.
$$

The outer intersection runs over irreducible components. A class killed
by every such difference is constant on each component, so reconstruction
gives a Chow representative. On all of $H^0$, $\delta_{x,y}=0$ exactly
when the points are joined by a path. Otherwise the indicator of the path
component of $x$ separates them. Since every rational zero-class passes
the filtration test, this gives the [exact path criterion](HodgeConjecture/Realization/GeometricComponentPaths.lean).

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
`represents_piece_of_positive_specialization` applies this to the
specialization criterion.

## Above the dimension

When $p>d$, every term of the filtered holomorphic complex vanishes.
Below $p$ this follows from truncation. In degrees at least $p$, it follows
from [alternation in dimension $d$](HodgeConjecture/Geometry/Holomorphic/Dimension.lean).
The comparison is injective on rational classes, so $E=0$.
[The vanishing proof](HodgeConjecture/Realization/GeometricAboveDimension.lean)
then takes the zero Chow cycle. [Projective geometry](HodgeConjecture/Realization/ProjectiveTopology.lean)
supplies Hausdorffness and second countability of the complex points.

## Positive codimensions up to the dimension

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

Take a functional $\varphi$ vanishing on the cycle image. Apply
`aVanishingCycle` to the identity and $T_i$. The triangle puts the
difference $T_i x-x$ in $\ker\mathrm{sp}_i$. Lifting gives
$\varphi(T_i x)=\varphi(x)$.
Since $\varphi$ kills $B$, the second assumption makes it vanish on $E$.
Dual separation gives $E\subseteq\operatorname{im}\mathrm{cl}$.
This linear argument also works for infinite-dimensional vector spaces.

## What the theorem leaves open

The component path condition remains an input in positive dimension.
The positive maps and specialization data are indexed in Lean by $p$
with $p<d$, representing codimension $p+1$. For a family supplied in
all codimensions, `statement_of_bounded_specialization` remains available.

The specialization maps and operators in Lean are linear maps. Constructing
them from geometry and proving detection and lifting independently are the
substantive tasks. Merely asserting that some data exist can restate the
goal. For instance, take $B=\operatorname{im}\mathrm{cl}$ and use identity
maps. Then detection itself asks every functional annihilating the cycle
image to annihilate $E$.

The classical application still requires geometric cycle maps in positive
codimension, a pure Hodge structure and the middle-step equality for it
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
three codimension ranges, the filtered comparison and the application to
the rational diagonal. Only the statement in Challenge has a deliberate
placeholder. The [Comparator configuration](comparator.json) selects
`Specialization.descent` alone. On Linux with working Bubblewrap, use
`lake comparator --paranoid` for independent replay. Registration and
independent replay are pending.

The project includes proof adaptations from
[Axiom/Stacks](third_party/axiom-stacks/README.md) and
[Axiom/Weil](third_party/axiom-weil/README.md) under Apache-2.0.
