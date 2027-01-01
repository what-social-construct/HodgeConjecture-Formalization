module

public import HodgeConjecture.Correspondence.RulingNormalization

/-!
# Composing prescribed spaces of correspondences

For specified groups of cycles modulo rational equivalence, a geometric
application supplies the diagonal and the bilinear composition law.
The groups and restriction maps are fixed independently of that law.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeConjecture.Incidence

open CategoryTheory

universe u v w

variable {ι : Type u} (H : ι → ι → Type v)
  [∀ i j, AddCommGroup (H i j)] [∀ i j, Module ℚ (H i j)]

/-- Composition is in diagram order. These laws are inputs to the reduction. -/
structure Composition where
  diag : ∀ i, H i i
  mul : ∀ {i j k}, H i j →ₗ[ℚ] H j k →ₗ[ℚ] H i k
  left : ∀ {i j} (f : H i j), mul (diag i) f = f
  right : ∀ {i j} (f : H i j), mul f (diag j) = f
  assoc : ∀ {i j k l} (f : H i j) (g : H j k) (h : H k l),
    mul (mul f g) h = mul f (mul g h)

namespace Composition

variable {H} (c : Composition H)

structure Object (c : Composition H) where
  index : ι

instance : Category.{v} c.Object where
  Hom a b := H a.index b.index
  id a := c.diag a.index
  comp f g := c.mul f g
  id_comp f := c.left f
  comp_id f := c.right f
  assoc f g h := c.assoc f g h

instance : Preadditive c.Object where
  homGroup a b := inferInstanceAs (AddCommGroup (H a.index b.index))
  add_comp _ _ _ f g h := LinearMap.congr_fun (map_add c.mul f g) h
  comp_add _ _ _ f g h := map_add (c.mul f) g h

instance : Linear ℚ c.Object where
  homModule a b := inferInstanceAs (Module ℚ (H a.index b.index))
  smul_comp _ _ _ r f g := LinearMap.congr_fun (map_smul c.mul r f) g
  comp_smul _ _ _ f r g := map_smul (c.mul f) r g

variable {K : ι → ι → Type w} [∀ i j, AddCommGroup (K i j)] [∀ i j, Module ℚ (K i j)]
  (d : Composition K) (r : ∀ i j, H i j →ₗ[ℚ] K i j)

/-- The two compatibility equations needed of open restriction. -/
structure Compatible : Prop where
  diag : ∀ i, r i i (c.diag i) = d.diag i
  mul : ∀ {i j k} (a : H i j) (b : H j k), r i k (c.mul a b) = d.mul (r i j a) (r j k b)

def restrict (h : c.Compatible d r) : c.Object ⥤ d.Object where
  obj a := ⟨a.index⟩
  map {a b} := r a.index b.index
  map_id a := h.diag a.index
  map_comp a b := h.mul a b

end Composition

end HodgeConjecture.Incidence
