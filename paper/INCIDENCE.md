# The factor of two on a split ruling cover

[Manuscript](main.tex) · [Ruling projector](QUADRIC-PROJECTOR.md) · [Two ruling restrictions](RULINGS.md)

Let $T$ consist of two complex points. In $\mathrm{CH}_0(T\times T)_{\mathbb Q}$
write $F$ for the graph of their exchange, $1$ for the diagonal and
$p^-=(1-F)/2$. The [composition](https://github.com/what-social-construct/HodgeConjecture/blob/cd3501fdf1a100e59eb57b2bb77d32f954801288/HodgeConjecture/Realization/Chow/Examples/SplitChowComposition.lean)
uses pullback, intersection and pushforward on $T^3$. The four point
coefficients determine each Chow class. They form a matrix with columns
indexed by source points.

Use a second copy of $T$ to label the two ruling coordinates of
$Q=\mathbf P^1_{\mathbf C}\times\mathbf P^1_{\mathbf C}$. Set

$$
A=F-1,\qquad H_s=(-s/2)F,\qquad A^\dagger=A^{\mathsf t}H_s.
$$

Here $s\in\mathbb Q$ is a parameter. At $s=-2$, $H_s=F$ has the
classical intersection matrix of the rulings. This pairing is essential.
Exchanging the two factors of $T^2$ alone gives $A^{\mathsf t}=A$.
The checked Chow identities are

$$
A^\dagger A=\begin{pmatrix}s&-s\\-s&s\end{pmatrix}=2s\,p^-,
\qquad
p^- B A p^-=p^-,\qquad A p^- B=p^-
$$

where the latter two use $s\ne0$ and $B=A^\dagger/(2s)$.
The last projector acts on the copy indexing the rulings.

## From sheets to divisors

The map `ruling` sends the two point classes to the two coordinate
zero fibers $Z_a,Z_b$ in ordinary rational divisor Chow. Under this map the
columns of $A$ give $Z=Z_b-Z_a$ and $-Z$. The normalized action at $s=-2$
commutes with this map and gives half the difference between the identity
and the scheme exchange pushforward. Independently, singular evaluation
of the two columns against their ruling homology classes gives the four
entries $(-2,2,2,-2)$.

The theorem `of_pairing` isolates the geometric input. If a sheet
correspondence $C$ has entries given by a bilinear Chow pairing $I$ on
these columns, then $C=2I(Z,Z)p^-$. For an actual incidence cycle one
must still construct its transpose composite and identify its entries
with algebraic intersection numbers. The examples here use split points
and the ruling basis. They supply neither the relative incidence cycle
nor a comparison of its refined intersection with singular evaluation.

## Reproduce the separate check

Start in the presentation root with `research` set to the path of the
[pinned public checkout](https://github.com/what-social-construct/HodgeConjecture/tree/cd3501fdf1a100e59eb57b2bb77d32f954801288).
The external example uses only the research environment.

```bash
set -eu
work=$(mktemp -d)
awk '/^```lean$/ {show=1; next} /^```$/ {show=0} show' paper/INCIDENCE.md > "$work/Incidence.lean"
cd "$research"
test "$(git rev-parse HEAD)" = cd3501fdf1a100e59eb57b2bb77d32f954801288
lake build HodgeConjecture.Realization.Betti.QuadricRulingTransport \
           HodgeConjecture.Realization.Chow.Examples.SplitChowAction
lake env lean "$work/Incidence.lean"
```

## Checked declarations

```lean
import HodgeConjecture.Realization.Betti.QuadricRulingTransport
import HodgeConjecture.Realization.Chow.Examples.SplitChowAction
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace HodgeConjecture.RulingIncidence

open SplitChowCorrespondence SplitChowTranspose QuadricCollision
open ProjectiveLineProductBetti ProjectiveLineProductGraph ProjectiveLineProductChow
open ProjectiveLineProductChowFiberRealization QuadricRulingHomology QuadricRulingPush
open SingularHomologyEvaluation (evaluation)
open SplitZeroCycles (chowCoordinates pointCycle classMap chowCoordinates_pointCycle)

local notation "M" => matrixAlgEquiv ℂ Bool

/-- Send the first sheet to the second ruling minus the first, and the second to its negative. -/
def A : Pairs := off - 1

/-- The scaled hyperbolic form on the two ruling coordinates. -/
def adjoint (s : ℚ) : Pairs := reverseMap ℂ A * ((-s / 2) • off)

def B (s : ℚ) : Pairs := (2 * s)⁻¹ • adjoint s

theorem A_entries (i j : Bool) : M A j i = if i = j then -1 else 1 := by
  rw [A, map_sub, Matrix.sub_apply, off_entries, map_one, Matrix.one_apply]
  cases i <;> cases j <;> simp

theorem A_symmetric : reverseMap ℂ A = A := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [reverse_entries, A_entries, A_entries]
  cases i <;> cases j <;> rfl

theorem A_eq : A = (-2 : ℚ) • anti := by rw [A, anti]; module

theorem adjoint_eq (s : ℚ) : adjoint s = (-s) • anti := by
  rw [adjoint, A_symmetric, mul_smul_comm, A, sub_mul, off_square, one_mul, anti]
  module

/-- Multiplication is Chow composition on the split triple product. -/
theorem gram (s : ℚ) : adjoint s * A = (2 * s) • anti := by
  rw [adjoint_eq, A_eq, smul_mul_assoc, mul_smul_comm, anti_idempotent.eq]
  module

theorem gram_entries (s : ℚ) (i j : Bool) :
    M (adjoint s * A) j i = if i = j then s else -s := by
  rw [gram, anti, map_smul, map_smul, map_sub, map_one,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, off_entries]
  cases i <;> cases j <;> simp <;> ring

/-- Any actual sheet correspondence with these entries equals the computed convolution. -/
theorem certify (C : Pairs) (s : ℚ)
    (h : ∀ i j, M C j i = if i = j then s else -s) : C = (2 * s) • anti := by
  rw [← gram]
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [h, gram_entries]

theorem normalized (s : ℚ) (hs : s ≠ 0) :
    anti * B s * A * anti = anti ∧ A * anti * B s = anti := by
  have hb : B s = (-1 / 2 : ℚ) • anti := by
    rw [B, adjoint_eq, smul_smul, show (2 * s)⁻¹ * -s = -1 / 2 by field_simp]
  rw [A_eq, hb]
  constructor <;> simp only [smul_mul_assoc, mul_smul_comm, anti_idempotent.eq] <;> module

abbrev Sheets := SplitZeroCycles.Chow ℂ Bool ℚ

def ruling (x : Sheets) : Chow :=
  fiberChowSection (chowCoordinates ℂ Bool ℚ x false, chowCoordinates ℂ Bool ℚ x true)

def column (i : Bool) : Chow := ruling (action ℂ A (classMap ℂ Bool ℚ (pointCycle ℂ Bool ℚ i)))

theorem columns (i : Bool) : column i = if i then -signedRulings else signedRulings := by
  erw [column, ruling, chowCoordinates_action, chowCoordinates_pointCycle, Matrix.mulVec_single_one]
  change fiberChowSection (M A false i, M A true i) = _
  rw [A_entries, A_entries]
  cases i <;> simp [signedRulings, fiberChowSection] <;> module

/-- It is enough to know the composition formula for an actual bilinear Chow pairing. -/
theorem of_pairing (I : Chow →ₗ[ℚ] Chow →ₗ[ℚ] ℚ) (C : Pairs)
    (h : ∀ i j, M C j i = I (column i) (column j)) :
    C = (2 * I signedRulings signedRulings) • anti := by
  apply certify
  intro i j
  rw [h, columns, columns]
  cases i <;> cases j <;> simp

/-- Independent check of all four entries by singular evaluation on the surface. -/
theorem surface_pairing (i j : Bool) :
    evaluation ProductSpace 2 (ordinaryChowCycleClass (column i))
      (rulings (ordinaryChowCycleClass (column j))) = M (adjoint (-2) * A) j i := by
  rw [gram_entries, columns, columns]
  have h : evaluation ProductSpace 2 (ordinaryChowCycleClass signedRulings)
      (rulings (ordinaryChowCycleClass signedRulings)) = -2 := by
    change evaluation ProductSpace 2 QuadricReflection.delta (rulings QuadricReflection.delta) = _
    rw [rulings_delta, evaluation_delta_vanishingCycle]
  cases i <;> cases j <;> simp [h]

theorem surface_action (x : Sheets) :
    ruling (action ℂ (A * anti * B (-2)) x) = InvolutionSplitting.sign push (ruling x) := by
  erw [(normalized (-2) (by decide)).2, ruling, chowCoordinates_action]
  let v := chowCoordinates ℂ Bool ℚ x
  change fiberChowSection ((M anti).mulVec v false, (M anti).mulVec v true) =
    InvolutionSplitting.sign push (fiberChowSection (v false, v true))
  rw [InvolutionSplitting.sign_apply, push_section, anti, map_smul, map_sub, map_one,
    Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hv (i : Bool) : (M off).mulVec v i = v (!i) := by
    cases i <;> simp [Matrix.mulVec, dotProduct, off_entries, -matrixAlgEquiv_apply]
  simp only [Pi.smul_apply, Pi.sub_apply, hv, Bool.not_true, Bool.not_false, smul_eq_mul,
    fiberChowSection, LinearMap.coe_mk, AddHom.coe_mk]
  module

end HodgeConjecture.RulingIncidence
```
