module

public import DartLean.Slop.RingProperties.P_96.Def
public import Mathlib.Algebra.SkewPolynomial.Basic

@[expose] public section

/-! # A non-two-sided maximal left ideal of `R[Y; α]` from a twisted residue map

Let `ψ : R → F` be a surjective ring homomorphism onto a ring in which every nonzero element has
a left inverse, and `σ` an endomorphism of `F` with `σ ∘ ψ = ψ ∘ α`.  Then `F` is a left
`R[Y; α]`-module, `c` acting by `ψ(c)` and `Y` by `σ`, and it is simple.  So
`M = {f : f · 1 = 0}` is a maximal left ideal.  If `σ(ψ d) ≠ ψ d` for some `d`, then `Y - 1 ∈ M`
but `(Y - 1)d ∉ M` (it sends `1` to `σ(ψ d) - ψ d`): `R[Y; α]` is not left quasi-duo
(`not_P_96_left_of_residue`).

For Bergman's ring `RING_000073 = 𝒪[Y; α]` this is the (QD) argument, with `F = 𝒪/Φ₃𝒪 ≅ ℚ(ζ₃)`,
`σ(ζ) = ζ²` and `d = X`. -/

namespace DartLean

namespace R_73

open _root_.SkewPolynomial

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]
variable {F : Type*} [Ring F]

/-- Left multiplication, as a ring homomorphism into the additive endomorphisms. -/
def lmulEnd : F →+* AddMonoid.End F := Module.toAddMonoidEnd F F

theorem lmulEnd_apply (a v : F) : lmulEnd a v = a * v := rfl

/-- `σⁿ`, as an additive endomorphism. -/
def iterEnd (σ : F →+* F) (n : ℕ) : AddMonoid.End F where
  toFun := (⇑σ)^[n]
  map_zero' := iterate_map_zero σ n
  map_add' := iterate_map_add σ n

@[simp] theorem iterEnd_apply (σ : F →+* F) (n : ℕ) (v : F) : iterEnd σ n v = (⇑σ)^[n] v := rfl

/-- `m ↦ σ^m`. -/
def powEnd (σ : F →+* F) : Multiplicative ℕ →* AddMonoid.End F where
  toFun m := iterEnd σ m.toAdd
  map_one' := rfl
  map_mul' a b := by
    ext v
    change (⇑σ)^[(a * b).toAdd] v = (⇑σ)^[a.toAdd] ((⇑σ)^[b.toAdd] v)
    rw [← Function.iterate_add_apply]
    rfl

theorem iterate_comm {ψ : R →+* F} {σ : F →+* F}
    (hσ : ∀ r, σ (ψ r) = ψ ((φ : R →+* R) r)) (n : ℕ) (r : R) :
    (⇑σ)^[n] (ψ r) = ψ ((⇑(φ : R →+* R))^[n] r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hσ, ih]

/-- The representation of `R[Y; α]` on `F`: `c ↦ ψ(c)·`, `Y ↦ σ`. -/
noncomputable def rep (ψ : R →+* F) (σ : F →+* F) (hσ : ∀ r, σ (ψ r) = ψ ((φ : R →+* R) r)) :
    SkewPolynomial R →+* AddMonoid.End F :=
  SkewMonoidAlgebra.liftNCRingHom (lmulEnd.comp ψ) (powEnd σ) (by
    intro x y
    ext v
    change ψ (y • x) * (⇑σ)^[y.toAdd] v = (⇑σ)^[y.toAdd] (ψ x * v)
    rw [iterate_map_mul, iterate_comm hσ, φ_iterate_apply]
    rfl)

variable {ψ : R →+* F} {σ : F →+* F} (hσ : ∀ r, σ (ψ r) = ψ ((φ : R →+* R) r))

theorem rep_C (r : R) (v : F) : rep ψ σ hσ (C r) v = ψ r * v := by
  change SkewMonoidAlgebra.liftNC _ (powEnd σ) (SkewMonoidAlgebra.single 1 r) v = _
  rw [SkewMonoidAlgebra.liftNC_single]
  rfl

theorem rep_X (v : F) : rep ψ σ hσ X v = σ v := by
  change SkewMonoidAlgebra.liftNC _ (powEnd σ)
    (SkewMonoidAlgebra.single (Multiplicative.ofAdd 1) 1) v = _
  rw [SkewMonoidAlgebra.liftNC_single]
  change ψ 1 * σ v = σ v
  rw [map_one, one_mul]

theorem rep_one_apply (v : F) : rep ψ σ hσ 1 v = v := by rw [map_one]; rfl

theorem rep_mul_apply (f g : SkewPolynomial R) (v : F) :
    rep ψ σ hσ (f * g) v = rep ψ σ hσ f (rep ψ σ hσ g v) := by rw [map_mul]; rfl

theorem rep_sub_apply (f g : SkewPolynomial R) (v : F) :
    rep ψ σ hσ (f - g) v = rep ψ σ hσ f v - rep ψ σ hσ g v := by rw [map_sub]; rfl

/-- `M = {f : f · 1 = 0}`. -/
noncomputable def annOne : Ideal (SkewPolynomial R) where
  carrier := {f | rep ψ σ hσ f 1 = 0}
  add_mem' {f g} hf hg := by
    change rep ψ σ hσ (f + g) 1 = 0
    rw [map_add]
    change rep ψ σ hσ f 1 + rep ψ σ hσ g 1 = 0
    rw [hf, hg, add_zero]
  zero_mem' := by
    change rep ψ σ hσ 0 1 = 0
    rw [map_zero]; rfl
  smul_mem' c f hf := by
    change rep ψ σ hσ (c * f) 1 = 0
    rw [map_mul]
    change rep ψ σ hσ c (rep ψ σ hσ f 1) = 0
    rw [hf, map_zero]

theorem mem_annOne {f : SkewPolynomial R} : f ∈ annOne hσ ↔ rep ψ σ hσ f 1 = 0 := Iff.rfl

include hσ in
/-- **`R[Y; α]` is not left quasi-duo** given a twisted residue map with `σ(ψ d) ≠ ψ d`. -/
theorem not_P_96_left_of_residue [Nontrivial F] (hψ : Function.Surjective ψ)
    (hinv : ∀ a : F, a ≠ 0 → ∃ b, b * a = 1) {d : R} (hd : σ (ψ d) ≠ ψ d) :
    ¬ P_96.left (SkewPolynomial R) := by
  intro h
  have hmax : (annOne hσ).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => ?_, fun J x hle hx hxJ => ?_⟩
    · rw [mem_annOne, rep_one_apply] at h1
      exact one_ne_zero h1
    · rw [mem_annOne] at hx
      obtain ⟨b, hb⟩ := hinv _ hx
      obtain ⟨r, rfl⟩ := hψ b
      have hm : 1 - C r * x ∈ annOne hσ := by
        rw [mem_annOne, rep_sub_apply, rep_one_apply, rep_mul_apply, rep_C, hb, sub_self]
      have := J.add_mem (hle hm) (J.mul_mem_left (C r) hxJ)
      rwa [sub_add_cancel] at this
  have hY : (X - 1 : SkewPolynomial R) ∈ annOne hσ := by
    rw [mem_annOne, rep_sub_apply, rep_one_apply, rep_X, map_one, sub_self]
  have hYd := h _ hmax _ hY (C d)
  rw [mem_annOne, rep_mul_apply, rep_C, mul_one, rep_sub_apply, rep_one_apply, rep_X] at hYd
  exact hd (sub_eq_zero.mp hYd)

end R_73

end DartLean
