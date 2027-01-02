# The realization square and the rational Hodge target

[Manuscript](paper/realization-square.pdf) · [LaTeX source](paper/main.tex) · [Theorem parity table](paper/PARITY.md)

**Review status.** The five [Challenge statements](Challenge.lean) are linear algebra.
The geometric application is conditional. [Section 7](paper/PARITY.md#7--which-section-detects-a-separator)
isolates the open detection question on a fourfold.

For a prescribed rational class $\alpha$ in the filtration test space $E$,
seek a rational Chow class $z$ with $\mathrm{cl}(z)=\alpha$. The
[realization square](HodgeConjecture/LinearAlgebra/RealizationSquare.lean)
organizes the proof. In codimension $q$ on a smooth projective complex
variety of dimension $d$, the horizontal arrows are the same cycle map.

$$
\begin{array}{ccc}
\mathrm{CH}_{d-q}(X)_{\mathbf Q} & \xrightarrow{\mathrm{cl}} & H^{2q}(X(\mathbf C),\mathbf Q) \\
\downarrow P_{\mathrm{alg}} && \downarrow P_{\mathrm{coh}} \\
\mathrm{CH}_{d-q}(X)_{\mathbf Q} & \xrightarrow{\mathrm{cl}} & H^{2q}(X(\mathbf C),\mathbf Q)
\end{array}
$$

**Compatibility.** Both off-diagonal blocks vanish exactly when the square
commutes. This gives $\mathrm{cl}(\operatorname{im} P_{\mathrm{alg}})=
\operatorname{im} P_{\mathrm{coh}}\cap\operatorname{im}\mathrm{cl}$.
The quotient of $\operatorname{im} P_{\mathrm{coh}}\cap E$ by the represented
part measures what still needs a witness. If the Betti projector preserves
$E$, vanishing of this quotient for both complementary squares is equivalent
to coverage of $E$.

**Coverage.** For each integral support $W$, the
[geometric construction](HodgeConjecture/Realization/GeometricRealizationSquare.lean)
uses the relative cohomology sequence and the supported unit to lift
the whole kernel of restriction to the complement. A choice of linear
section gives the Chow projector. Its image lies in the span of $[W]$.
The resulting linear operators carry no claim of an algebraic
correspondence on $X\times X$.

**Conditional result.** For a smooth projective complex variety of
dimension $d$, the construction proves the rational Hodge target given
chart data for supports of dimensions $1,\ldots,d-1$ and period tests
in codimensions $1,\ldots,d$. The period tests still carry the central
spanning problem. The Hodge conjecture remains open.

We prove that the complex points of each irreducible component are
analytically connected. This gives a bijective cycle map in codimension
zero. For zero-cycles, paths identify the point classes on each component
and projection to the projective line proves the degree formula on every
carrier curve. Together they give the point residue equations.

**Editorial rule.** Include a result only if it discharges a hypothesis,
establishes a geometric identification needed by the proof, or verifies
a dependency of the final theorem.

## Read the argument

1. [The geometric statement](HodgeConjecture/Realization/GeometricHodgeStatement.lean)
   defines `Variety`, `Chow`, `Betti`, `hodgeClasses` and `Statement`.
2. [The main theorem](HodgeConjecture.lean),
   `GeometricHodge.statement_of_supports`, takes
   [chart data](HodgeConjecture/Realization/GeometricChartData.lean)
   for positive-dimensional supports and period tests. In Lean the
   index `p` represents codimension `p + 1`. The construction
   `chartsOfSupports` supplies the point data from the connectedness
   and degree theorems.
3. [Challenge.lean](Challenge.lean) states the five linear results using
   Mathlib alone. [Solution.lean](Solution.lean) exports their proofs.
   The [parity table](paper/PARITY.md#verification-and-limits) identifies
   the corresponding steps in the manuscript.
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

### Why one algebraic component gives one path component

In [smooth coordinates](HodgeConjecture/Geometry/Connected/ChartBridge.lean),
an analytic clopen set gives a locally constant choice of roots. In a
[standard étale chart](HodgeConjecture/Geometry/Connected/StandardLocal.lean)
the derivative is a unit. Exactly one prime factor of the monic equation
passes through a given point. Invert the complementary factor. The local
question is now whether a clopen choice can split the simple roots of
a monic prime equation $P(x,t)=0$ on a principal open.

Choose a nonzero $D(x)$ whose zero set contains the parameters with
an excluded root. Away from this set the chosen roots vary locally in
[holomorphic branches](HodgeConjecture/Geometry/Connected/Branches.lean).
The [polynomial detector](HodgeConjecture/Geometry/Connected/SelectionPolynomial.lean) is

$$
B(x,t)=D(x)^2\prod_{u\ \mathrm{chosen\ over}\ x}(t-u).
$$

The monic equation bounds the roots by a polynomial in $\lVert x\rVert$.
The square of $D$ makes the product differentiable even over $D=0$.
[Liouville's theorem on lines](HodgeConjecture/Geometry/Connected/LineGrowth.lean)
and [interpolation](HodgeConjecture/Geometry/Connected/Grid.lean) then
make $B$ polynomial. Its zeros detect the choice only where $D\ne0$.

If a branch is chosen, [divisibility](HodgeConjecture/Geometry/Connected/Constancy.lean)
forces $P\mid B$. Otherwise their common roots project into a proper
algebraic subset of the base, while the chosen simple branch persists
over a neighborhood. The same neighborhood argument moves any omitted
simple root off $D=0$, contradicting divisibility. Thus each complex point
has a Zariski neighborhood on which the clopen test is constant.

Apply this to a path component, which is clopen by local path connectedness.
Two such neighborhoods on one irreducible component contain its generic
point. Their intersection contains a [closed complex point](HodgeConjecture/Realization/GeometricPathGluing.lean)
where the two values agree. Paths stay inside each clopen algebraic component.

[The resulting theorems](HodgeConjecture/Realization/GeometricConnected.lean)
give $\delta_{x,y}=0$ for all $x,y$ on one component, the bijection
$\mathrm{CH}_d(X)_{\mathbf Q}\simeq H^0(X(\mathbf C),\mathbf Q)$ and
the degree-zero comparison isomorphism. The path argument uses smoothness
of fixed relative dimension and local finite type over $\mathbf C$.
The connectedness statement also assumes a Noetherian scheme.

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
`represents_piece_of_local_data` applies this to the assembled maps.

## Above the dimension

When $p>d$, every term of the filtered holomorphic complex vanishes.
Below $p$ this follows from truncation. In degrees at least $p$, it follows
from [alternation in dimension $d$](HodgeConjecture/Geometry/Holomorphic/Dimension.lean).
The comparison is injective on rational classes, so $E=0$.
[The vanishing proof](HodgeConjecture/Realization/GeometricAboveDimension.lean)
then takes the zero Chow cycle. [Projective geometry](HodgeConjecture/Realization/ProjectiveTopology.lean)
supplies Hausdorffness and second countability of the complex points.

## Positive codimensions through the dimension

In this section $1\le p\le d$. Lean uses the predecessor as the index
of `ChartData` and `PeriodTest`.

### Local cohomology at a point

For every $x\in X(\mathbf C)$ the
[chart computation](HodgeConjecture/Realization/GeometricPointTrace.lean)
gives

$$
H^m_{\{x\}}(X(\mathbf C),\mathbf Q)=0\quad(m<2d),
\qquad
H^{2d}_{\{x\}}(X(\mathbf C),\mathbf Q)\simeq\mathbf Q.
$$

[Excision](HodgeConjecture/Realization/Betti/PointExcision.lean)
at both ends of an étale coordinate chart and translation reduce the pair
to the origin in $\mathbf C^d$. For $d=0$ the trace is evaluation.
For $d>0$ the pair sequence gives the last arrow below.

$$
H^1(S^1;\mathbf Q)
\xrightarrow{\sim}
H^{2d-1}(\mathbf C^d\setminus\{0\};\mathbf Q)
\xrightarrow{\partial}
H^{2d}_{\{0\}}(\mathbf C^d;\mathbf Q).
$$

The first arrow starts with radial pullback. For each further real
coordinate, cover the punctured product by the
[complements of the two closed half-axes](HodgeConjecture/Realization/Betti/PuncturedProduct.lean).
Both pieces are contractible and their intersection retracts to the
previous punctured space. The [Mayer–Vietoris boundary](HodgeConjecture/Realization/Betti/AngularCohomology.lean)
raises positive degrees by one. The [connected overlap](HodgeConjecture/Realization/Betti/ConnectedOverlap.lean)
handles the first degree in the vanishing argument.

The trace inverts these maps and evaluates on the
[counterclockwise circle cycle](HodgeConjecture/Realization/Betti/Examples/CircleOrientedPairing.lean).
The [relative boundary](HodgeConjecture/Realization/Betti/PointBoundary.lean)
is the residue map used below.

**Why the chart does not matter.** For arbitrary topological charts,
`chartTrace_transition` gives a nonzero rational scale factor. For two
charts of the maximal complex analytic atlas, `chartTrace_eq` identifies
the entire trace and `chartTrace_transition_eq_one` forces the factor to
be $1$. This includes complex dimension zero.

On a small punctured ball the [centered coordinate change](HodgeConjecture/Realization/Betti/ChartIndependence.lean)
[deforms to its derivative](HodgeConjecture/Realization/Betti/DerivativeHomotopy.lean).
The derivative is complex linear and invertible. To
[deform it to the identity](HodgeConjecture/Realization/Betti/ComplexLinearHomotopy.lean),
choose a path in the complex parameter plane avoiding the finitely many
singular interpolations. [Naturality of the residue](HodgeConjecture/Realization/Betti/PuncturedPullback.lean)
and excision then identify the two relative classes. This argument fixes
the change of coordinates for the chosen circle normalization.

### Relative units and residues

An integral support $W$ of dimension $d-p$ uses a
[trace](HodgeConjecture/Realization/OrientedCycleClass.lean)
$H^{2p}_{W}(X(\mathbf C),\mathbf Q)\simeq\mathbf Q$. The inverse image
of $1$ is a relative unit. Write $u_W$ for its absolute image.
`traceOfRemoval` also accepts a trace off a smaller closed set if
cohomology supported on that set vanishes in degrees $2p$ and $2p+1$.

For a principal divisor $D=\sum_i n_i W_i$, remove the union $C$ of all
pairwise intersections of its distinct nonzero terms. Supply **one**
class on the complement of $|D|$ whose boundary on every separated
component agrees with $n_i$ times the chosen unit there. The
[difference](HodgeConjecture/Realization/Betti/ComponentRestriction.lean)
between this boundary and the weighted class comes from support on $C$.
Only the following map has to vanish.

$$
H_C^{2p}(X(\mathbf C),\mathbf Q)\longrightarrow H^{2p}(X(\mathbf C),\mathbf Q).
$$

Equivalently, restriction away from $C$ is injective in that degree.
Under this hypothesis the [component equations](HodgeConjecture/Realization/LocalCycleClass.lean)
are equivalent to [full residues](HodgeConjecture/Realization/CycleResidues.lean),
possibly for a different complement class. Exactness identifies full
residues with the existence of a unique map on rational Chow sending each
$[W]$ to $u_W$. In particular the map respects supports.

The support dimension determines which inputs remain.

| Dimension of $W$ | Trace | Crossing vanishing |
|---|---|---|
| $0$ | Independent of analytic chart | Crossings are empty |
| $1$ | A trace off a closed set of points suffices | Proved by finite support vanishing |
| $\ge 2$ | Supplied | Required on principal divisors |

For curves the [finite support reduction](HodgeConjecture/Realization/FinitePointSupports.lean)
applies in both degrees $2d-2$ and $2d-1$, which also gives
`Variety.curveTraceOfRemoval`. At $p=d$,
[every integral support is a single point](HodgeConjecture/Realization/PointOrientations.lean).

### Moving a point and descending to Chow

Write $u_a$ for the absolute image of the local unit at $a$. If $a$ and
$b$ are joined by a path, `Variety.absolutePoint_eq_of_joined` proves
$u_a=u_b$ in $H^{2d}(X(\mathbf C),\mathbf Q)$.

For a chart $e$ on $U$, [pull the origin unit back](HodgeConjecture/Realization/MovingPoint.lean)
along $(x,a)\mapsto e(x)-e(a)$ on $U\times U$. Its support is the graph
$\Gamma=\{(a,a):a\in U\}$, closed in $X(\mathbf C)\times U$.
[Excision](HodgeConjecture/Realization/Betti/SupportExcision.lean) extends
this class to $w$ on the product with support in $\Gamma$. For the slice
$i_a(x)=(x,a)$ the two ways around the square agree.

$$
\begin{array}{ccc}
H^{2d}_\Gamma(X(\mathbf C)\times U) & \xrightarrow{\rm forget} & H^{2d}(X(\mathbf C)\times U) \\
\downarrow i_a^* && \downarrow i_a^* \\
H^{2d}_{\{a\}}(X(\mathbf C)) & \xrightarrow{\rm forget} & H^{2d}(X(\mathbf C))
\end{array}
$$

The left pullback of $w$ is the point unit by construction. On the
right, [homotopic slices](HodgeConjecture/Realization/Betti/ChartPaths.lean)
give equal pullbacks. Chart independence extends the argument to paths
that leave the chart.

For a principal zero-cycle $D=\sum_i n_i[a_i]$, the nonzero terms
[lie on one irreducible component](HodgeConjecture/Realization/DivisorComponent.lean).
The component paths therefore make their absolute
classes [agree on this divisor](HodgeConjecture/Realization/PointDegreeDescent.lean).
Writing $u$ for the common class gives $\sum_i n_i u_{a_i}=(\sum_i n_i)u$.
This also works for an empty sum and requires no comparison between
different components.

`divisor_degree_eq` [identifies the coefficient sum](HodgeConjecture/Realization/DivisorDegree.lean)
with the integer sum on the original carrier curve, cast to $\mathbf Q$.
The next step proves this integer sum is zero.

### The degree formula on the carrier curve

For a relation among zero-cycles, the grading identifies its integral
carrier $C$ as a curve. The ambient projective embedding restricts to
$C$. Choose a [pair of homogeneous forms](HodgeConjecture/Geometry/CurvePencil.lean)
of the same positive degree $d$. The first, $f$, vanishes at a point
and is nonzero generically. Its zeros on $C$ form a finite set. The
second, $g$, avoids all those zeros.

On $D_+(f)$ and $D_+(g)$ the [coordinates](HodgeConjecture/Geometry/PencilCharts.lean)
$g^d/f^d$ and $f^d/g^d$ are reciprocal. They
[glue](HodgeConjecture/Geometry/PencilGluing.lean) to a
[projection](HodgeConjecture/Geometry/CurveProjection.lean)
$r:C\to\mathbf P^1$ over $\mathbf C$. A zero of $f$ maps to infinity
while the generic point lands in the first chart. This proves dominance.
Projectivity gives properness, so the
[map of curves is finite](HodgeConjecture/Cycles/ProperCurveFinite.lean).

For a nonzero rational function $h$ on $C$, the
[norm formula](HodgeConjecture/Cycles/FinitePrincipalDivisor.lean) gives

$$
r_*\operatorname{div}_C(h)
=\operatorname{div}_{\mathbf P^1}\!\left(N_{\mathbf C(C)/\mathbf C(\mathbf P^1)}h\right).
$$

Each closed point has [residue degree one](HodgeConjecture/Cycles/ClosedPointDegree.lean).
Consequently [pushforward preserves the sum of coefficients](HodgeConjecture/Cycles/CurveDegree.lean),
even when several points have the same image. The
[degree formula on the line](HodgeConjecture/Cycles/ProjectiveLinePrincipalDegreeZero.lean)
makes the sum zero. No smoothness of $C$ enters this argument.

The resulting [`principalDegrees V`](HodgeConjecture/Realization/PrincipalDegrees.lean)
works for every `Variety`. Together with component paths, it supplies
`ChartData.ofDegree` and hence the rational Chow map on zero-cycles
in positive dimension. Period tests still cover every positive codimension.

### Which classes vanish on the complement?

Let $\rho_W$ restrict to the complement of $W$. The pair sequence
identifies $\ker\rho_W=\mathbf Q u_W$ before Chow descent. A
[linear reflection](HodgeConjecture/LinearAlgebra/VanishingReflection.lean)
$T_W$ reverses $u_W$ and satisfies $\rho_W T_W=\rho_W$.
For $u_W\ne 0$ choose a dual coordinate taking the value one on $u_W$.
For $u_W=0$ take the identity. The
[vanishing theorem](HodgeConjecture/Realization/GeometricCycleFamily.lean)
then gives

$$
\operatorname{im}\bigl(\texttt{aVanishingCycle}(\mathrm{id},T_W)\bigr)
=\ker\rho_W=\mathrm{cl}\bigl(\mathbf Q[W]\bigr).
$$

For the support square, put $Q_W=(1-T_W)/2$. Its range equals that
of the signed difference. With $P_W$ the corresponding Chow projector,
the theorem `LocalData.SupportSquare.ker_eq_map` gives
$\ker\rho_W=\operatorname{im} Q_W=\mathrm{cl}(\operatorname{im} P_W)$.
This proves lifting on the same support, even when the image is zero.
The involution is auxiliary. No degeneration, monodromy action or Galois
action is constructed.

### What detection requires

The [period map](HodgeConjecture/Realization/GeometricPeriodTests.lean)
$P$ sends a rational vector to its complexification modulo the pulled-back
filtration step, so $\ker P=E$. Assume $V$ is finite dimensional. Choose
$r$ supports with independent absolute orientations in $E$, and $s$
rational vectors whose images under $P$ are rationally independent.
If $\dim_{\mathbf Q}V\le r+s$, [rank-nullity](HodgeConjecture/LinearAlgebra/PeriodDetection.lean)
forces

$$
E=\sum_{i=1}^r\ker\rho_{W_i}=\operatorname{span}_{\mathbf Q}\{u_{W_i}\}.
$$

This is `PeriodTest.hodgeClasses_eq_iSup_ker_away`. It uses no residue
equations. After Chow descent, `LocalData.hodgeClasses_eq_iSup_projected`
expresses the same space as the sum of the realized Chow projector images.
If a rational functional detects any class in $E$,
`LocalData.exists_witnessed_difference` gives a signed difference on
one selected support with a Chow lift detected by that functional.

An invariant functional kills each reversed direction and
hence $E$. Together with lifting, this supplies the hypotheses of
`Specialization.descent` with known subspace zero. The general linear
criterion allows arbitrary known subspaces and infinite-dimensional spaces.

## Recovering one chosen class

Fix $\alpha\in E$, a known subspace $B\subseteq E\cap\operatorname{im}c$
and a family of support squares. Put $D_i=E\cap\operatorname{im}(T_i-1)$
and $L_i=\operatorname{im}P_i\cap c^{-1}(E)$. The support calculation
gives $c(L_i)=D_i$. The following tests are [equivalent](HodgeConjecture/LinearAlgebra/ResidualDetection.lean).

- Some $z\in\sum_i L_i$ satisfies $c(z)-\alpha\in B$.
- Every rational functional that kills $B$ and detects $\alpha$ detects a
  signed difference in some $D_i$.
- Every intermediate $B\subseteq C\subseteq B+\sum_iD_i$ missing $\alpha$
  can be enlarged by a vector from some $D_i$.

[LocalData.lift_of_detection](HodgeConjecture/Realization/GeometricRealizationSquare.lean)
subtracts a known lift of the error to recover $\alpha$ exactly. The
equivalence needs neither finite dimension nor a period test. Proving
detection for all Hodge classes remains open. To use a geometric
degeneration one must also relate its differences to the available Chow
lifts. The support reflections alone give no such degeneration.

## When a degeneration supplies a collapse

For a continuous collapse $r:X(\mathbf C)\to Y$, the homology classes
killed by $r_*$ test exactly which cohomology classes come from $Y$.
[The collapse calculation](HodgeConjecture/Realization/Betti/Collapse.lean)
uses singular evaluation, keeping the two directions of functoriality
distinct. When $\ker r_*=\mathbf Q\gamma$, one class $\delta=c(z)\in E$
with $\langle\delta,\gamma\rangle\ne0$ suffices to compute the correction
to any $\alpha\in E$. The remaining class lies in $E\cap\operatorname{im}r^*$.

[The geometric criterion](HodgeConjecture/Realization/GeometricCollapse.lean)
shows how a pair of maps homotopic off a support can certify a nonzero
pairing with its Chow class. The [quadric check](paper/QUADRIC.md) computes
the signed correction and the descended part on a specific degeneration.
For general varieties one still needs suitable collapses, compatible
algebraic witnesses of Hodge type and a proof that the descended part lifts.

## Which section detects a separator?

On a smooth projective fourfold, fix a class $\alpha\in E$ of codimension
two and a subspace $B\subseteq E$ with known representatives. Choose proper
maps $g_i:Y_i\to X$ from smooth projective threefolds. The intended family
resolves components of possibly singular, reducible hyperplane sections.
For a separator of $\alpha$ modulo $B$, take its dual Hodge class $\beta$
on $E$. The [geometric question](paper/PARITY.md#7--which-section-detects-a-separator)
is whether some $g_i^*\beta$ is nonzero for **each** such separator.

[FourfoldDetection](HodgeConjecture/Realization/FourfoldDetection.lean)
uses actual singular pullback. Given local cycle data, Hodge type, duality,
Lefschetz $(1,1)$ upstairs and proper pushforward with its generator and
pairing rules, detection is equivalent to recovery from the sum of the
pushforward images modulo $B$. A nonzero restriction selects an integral
surface $W$. [FourfoldSupport](HodgeConjecture/Realization/FourfoldSupport.lean)
places $[W]$ in the existing projector range and constructs a reflection
fixing $B$. Its `aVanishingCycle` at $\alpha$ has reading
$-2\varphi(\alpha)$ for the chosen separator $\varphi$.

[RelationSequence](HodgeConjecture/LinearAlgebra/RelationSequence.lean)
proves what exactness of a vanishing-cycle sequence supplies over the
rationals. The sequence, comparison with resolutions, the Hodge part of
the relation space and the existence of detecting sections remain
geometric inputs. The [two rulings](paper/RULINGS.md) show on a surface
why taking the total degree can lose the information on each component.

## Algebraic detection of vanishing homology

For a collapse $r$, put $K=\ker r_*$, $C=E\cap\operatorname{im}\mathrm{cl}$
and $\varepsilon:E\to K^*$ for evaluation. Its kernel $D$ consists of the
classes descending topologically. The [exact sequence](HodgeConjecture/LinearAlgebra/CollapseObstruction.lean)

$$
0\to D/(D\cap C)\to E/C\to\varepsilon(E)/\varepsilon(C)\to0
$$

separates matching the evaluations from recovering the remainder. After a
successful correction the remaining obstruction is independent of the
choice of correction. [Simultaneous correction](HodgeConjecture/LinearAlgebra/PairingCorrection.lean)
and [fourfold reconstruction](HodgeConjecture/Realization/FourfoldReconstruction.lean)
give a Chow formula when the corrected class comes from the threefolds
of §7.

The [smooth quadric check](paper/QUADRIC-PROJECTOR.md) constructs a
nonzero projector in the convolution algebra of Chow graph classes. The
[quadric bundle argument](paper/QUADRIC-FAMILY.md) starts from a global
graph and gives the two source cycles in a family with ruling exchange.
It is a written geometric argument with [specific steps checked in Lean](paper/PARITY.md#9--a-motive-from-the-ruling-exchange).
The global graph, blowup formulas and construction of the family are
still outside the Lean proof.

The [extension theorem](paper/FINITE-COVER.md) starts from the ruling
cover. Lean proves vanishing of the top rational Chow group over the
boundary and [bijectivity of restriction](HodgeConjecture/Cycles/TopRestriction.lean).
Given compatible composition and an open factorization, it
[extends the projector](HodgeConjecture/Correspondence/FiniteCover.lean)
and constructs inverse arrows of the summands. The geometric proof
builds the incidence from maximal planes and identifies the projector
with the graph formula of §9 in relative Chow. The
[parity table](paper/PARITY.md#10--extending-the-ruling-projector)
records the remaining geometric inputs.

The [split surface calculation](paper/INCIDENCE.md) constructs both
projection degrees on rational divisor Chow and uses them to compute
the incidence pairing. Over the complex numbers the realized image of
the resulting projector equals the kernel of the collapse on singular
homology. The [separate Lean check](paper/rulings/RulingKernel.lean)
uses the full pinned research library, outside the default build.
Run `python3 paper/rulings/check.py /path/to/research-checkout` with
the [research revision](https://github.com/what-social-construct/HodgeConjecture/tree/cd3501fdf1a100e59eb57b2bb77d32f954801288)
checked out. The [parity table](paper/PARITY.md#11--from-projection-degrees-to-the-collapse)
separates this example from the open family comparison.

The [generic calculation](paper/PARITY.md#12--descending-the-ruling-pairing)
now gives a unique top Chow class on the entire finite square for each
compatible table of sheet coefficients. The two split degree tables give
the reduced exchange graph and $-4p^-$. For a global involution, exchange
acts by [finite pushforward](HodgeConjecture/Correspondence/ExchangePushforward.lean).
The [family theorem](HodgeConjecture/Correspondence/GenericIncidence.lean)
requires a relative composition law, its graph action and the generic
degrees of the mixed composite. These comparisons still need a geometric
construction in Lean.

For the [quadric bundle in §9](paper/FINITE-COVER.md#moving-the-return-incidence),
moving the return line gives an intersection isomorphic to the cover.
The [checked calculation](paper/PARITY.md#13--moving-the-return-incidence)
identifies the push of its fundamental cycle with the exchange graph,
including over ramification, given the local chart data and a reduced
cover. The [transpose theorem](HodgeConjecture/Correspondence/RulingTranspose.lean)
proves that the moved return and the outgoing incidence with factors
exchanged define the same rational Chow class. It uses integral
incidence sources, an integral return product, prime image supports,
the indicated degrees and [compatible charts in codimension one](paper/FINITE-COVER.md#moving-the-return-incidence).
The projective construction of those charts and the comparison with
relative composition remain open in Lean.

## What remains open

- Compare the intrinsic point normalization with the classical
  complex orientation. Construct traces for positive-dimensional supports.
- Prove crossing vanishing in support dimension at least two and the
  residue equations for positive-dimensional supports. Identify the
  classical cycle map.
- Establish Betti finiteness and the period tests in general. Finding the
  required supports already entails the spanning assertion above.
- Construct the classical pure structure and match its middle filtration
  step under the comparison.

## Verification

With the pinned Lean toolchain, run

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verify.lean](Verify.lean) checks the Challenge and Solution types in
separate environments. It checks axioms and proof dependencies for the
realization square, projected obstruction, support lifts, signed differences,
three codimension ranges, analytic connectedness, point traces, path
invariance, finite projection, the norm and degree formulas, vanishing,
residue descent, kernel lifting, period detection, the filtered comparison
and the application to the rational diagonal. The audit also checks
top Chow descent, convolution, finite pushforward and the conditional
relative summand. The split quadric degrees use the separate runner above.

The [Comparator configuration](comparator.json) selects the off-diagonal
criterion, the image formula, the two-quotient criterion, the projector
lift and descent. The audit checks the configured names, universes and
types against the public exports of Solution. Only the five independent
Challenge statements have deliberate proof placeholders. The geometric
application `GeometricHodge.statement_of_supports` is audited separately
and remains conditional.

The five exported proofs passed local replay with Lean, Lean paranoid,
Lean4Lean, NanoDa, con-leche and con-ron. This check covers the linear
targets only. The sandboxed Linux run (`lake comparator --paranoid` with
Bubblewrap) and registry review remain pending.

The project includes proof adaptations from
[Axiom/Stacks](third_party/axiom-stacks/README.md) and
[Axiom/Weil](third_party/axiom-weil/README.md) under Apache-2.0.
