# Detecting a class on the two rulings

[Manuscript](main.tex) · [Parity table](PARITY.md) · [Quadric contraction](QUADRIC.md)

On $X=\mathbf P^1_{\mathbf C}\times\mathbf P^1_{\mathbf C}$, let $a,b$
be the pullbacks of the normalized degree-two generator along the first
and second projections. Put $h=a+b$, $\alpha=\beta=b-a$ and $B=\mathbf Qh$.

## What the components detect

The classical pencil $x_0y_0=t x_1y_1$ has smooth members for $t\ne0$
given by graphs of degree-one automorphisms. At zero it splits into the
vertical ruling $Z_a$ and the horizontal ruling $Z_b$. Normalizing this
member separates the two lines. The first coordinate is fixed on $Z_a$,
so the second projection supplies its nonzero reading.

The Lean check computes the two restrictions and their sum in rational
singular cohomology and homology. In the order vertical, horizontal,
the degrees are

$$
\bigl(\langle\beta,[Z_a]\rangle,\langle\beta,[Z_b]\rangle\bigr)=(1,-1).
$$

The total reading vanishes. The pullback of $\beta$ also vanishes on
every continuous degree-one graph, including the diagonal and the graph
of $z\mapsto-1/z$. The conjugation graph gives a functional $\varphi$
equal to evaluation of $\beta$ under the explicit
[ruling identification](https://github.com/what-social-construct/HodgeConjecture/blob/cd3501fdf1a100e59eb57b2bb77d32f954801288/HodgeConjecture/Realization/Betti/QuadricRulingHomology.lean).
It has $\varphi(h)=0$, $\varphi(\alpha)=-2$ and $\varphi(a)=1$.

In fact every rational functional killing $B$ and detecting $\alpha$
detects $a$, since $\alpha=h-2a$. For any rational Chow representative
$H$ of $h$, the [map fixed by the two fiber classes](https://github.com/what-social-construct/HodgeConjecture/blob/cd3501fdf1a100e59eb57b2bb77d32f954801288/HodgeConjecture/Realization/Betti/ProjectiveLineProductChowFiberRealization.lean)
sends $H-2[Z_a]$ to $\alpha$. The explicit witness takes $H=[Z_a]+[Z_b]$.

The pencil and its normalization supply the classical interpretation.
The Lean example checks the graph and component calculations separately.
It does not construct the family, prove a general cup-product comparison,
or identify a singularity of a normal function. The nearby curves are
projective lines with zero first cohomology.

## Reproduce the separate check

Start in the presentation root with `research` set to the path of the
[pinned public checkout](https://github.com/what-social-construct/HodgeConjecture/tree/cd3501fdf1a100e59eb57b2bb77d32f954801288).
This check runs independently of the presentation build.

```bash
set -eu
work=$(mktemp -d)
awk '/^```lean$/ {show=1; next} /^```$/ {show=0} show' paper/RULINGS.md > "$work/Rulings.lean"
cd "$research"
test "$(git rev-parse HEAD)" = cd3501fdf1a100e59eb57b2bb77d32f954801288
lake build HodgeConjecture.Realization.Betti.QuadricRulingHomology
lake env lean "$work/Rulings.lean"
```

## Checked declarations

```lean
import HodgeConjecture.Realization.Betti.QuadricRulingHomology
import Mathlib.Tactic.Module

namespace HodgeConjecture.TwoRulings

open CategoryTheory ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductChow ProjectiveLineProductChowFiberRealization
open ProjectiveLineConjugation (pointMap)
open QuadricReflection QuadricRulingHomology SingularCochains SingularHomologyEvaluation

/-- β = b − a. The first-coordinate zero fiber is vertical and varies in the second factor. -/
theorem component_readings :
    lineCoordinate (secondProbe delta) = 1 ∧ lineCoordinate (firstProbe delta) = -1 ∧
    evaluation ProductSpace 2 delta (vertical + horizontal) = 0 ∧
    test (𝟙 Line) delta = 0 := by
  rw [map_add, evaluation_vertical, evaluation_horizontal]
  simp [delta_eq, coordinateProbe]

/-- Every graph of degree one loses the difference, including the diagonal. -/
theorem graph_zero (f : Line ⟶ Line) (hf : degree f = 1) :
    cohomologyPullback (graph f) 2 delta = 0 := by
  apply ProjectiveLineBettiCohomology.h2Equiv.injective
  rw [map_zero]
  change test f delta = 0
  rw [delta_eq, map_sub, test_second, test_first, hf, sub_self]

/-- In particular the graph of z ↦ −1/z on the finite nonzero chart. -/
theorem graph_J_zero : cohomologyPullback (graph QuadricMonodromy.J) 2 delta = 0 :=
  graph_zero _ (by
    rw [degree, QuadricMonodromy.cohomologyPullback_J]
    exact ProjectiveLineBettiCohomology.h2Equiv_coverGenerator)

theorem separator_eq (z : ProductH2) :
    evaluation ProductSpace 2 delta (rulings z) = test pointMap z := by
  rw [evaluation_rulings, test_conj]
  simp [delta_eq, coordinateProbe, sub_eq_add_neg]

/-- The conjugation graph supplies the separator in ruling coordinates. -/
theorem separator :
    test pointMap (firstClass + secondClass) = 0 ∧
    test pointMap delta = -2 ∧ test pointMap firstClass = 1 := by
  exact ⟨by simp, delta_pairing, test_first _⟩

theorem h_minus_twice_first :
    firstClass + secondClass - (2 : ℚ) • firstClass = delta := by
  rw [delta_eq]
  module

/-- Any Chow representative of h gives a witness for β using the vertical fiber. -/
theorem chow_witness (H : Chow) (h : ordinaryChowCycleClass H = firstClass + secondClass) :
    ordinaryChowCycleClass (H - (2 : ℚ) • firstZeroRationalChowClass ℂ) = delta := by
  rw [map_sub, map_smul, h, ordinaryChowCycleClass_first, h_minus_twice_first]

theorem explicit_witness :
    ordinaryChowCycleClass
      (rulingClass (𝟙 Line) - (2 : ℚ) • firstZeroRationalChowClass ℂ) = delta :=
  chow_witness _ (by rw [realize_rulingClass, degree_id, one_smul])

theorem detects_vertical (φ : Module.Dual ℚ ProductH2) (h : φ (firstClass + secondClass) = 0)
    (hβ : φ delta ≠ 0) : φ (ordinaryChowCycleClass (firstZeroRationalChowClass ℂ)) ≠ 0 := by
  rw [ordinaryChowCycleClass_first]
  intro ha
  apply hβ
  rw [← h_minus_twice_first, map_sub, map_smul, h, ha, smul_zero, sub_zero]

end HodgeConjecture.TwoRulings
```
