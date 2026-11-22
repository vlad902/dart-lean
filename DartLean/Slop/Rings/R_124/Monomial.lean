module

public import DartLean.Slop.Rings.R_124.Def
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.RingTheory.Ideal.Defs

@[expose] public section

namespace DartLean

open AddMonoidAlgebra

/-! # Monomial toolkit for `RING_000124` (Cohn's `F₂[Γ]`)

* `R_124.Core.mono s` — the monomial `X^s`, `s ∈ Γ`.
* `R_124.Core.fstGe c` — the ideal of elements all of whose exponents have first coordinate `≥ c`
  (an ideal because exponents in `Γ` have nonnegative coordinates).
-/

namespace R_124.Core

/-- Every element of `Γ` has nonnegative coordinates. -/
theorem fst_nonneg (s : CohnMonoid) : 0 ≤ (s : ℚ × ℚ).1 := by
  rcases s.property with ⟨h, -⟩ | ⟨h, -⟩
  · exact h.ge
  · exact h.le

theorem snd_nonneg (s : CohnMonoid) : 0 ≤ (s : ℚ × ℚ).2 := by
  rcases s.property with ⟨-, h⟩ | ⟨-, h⟩
  · exact h.ge
  · exact h.le

/-- An element of `Γ` with a strictly positive coordinate has both coordinates positive. -/
theorem pos_of_ne_zero {s : CohnMonoid} (hs : s ≠ 0) :
    0 < (s : ℚ × ℚ).1 ∧ 0 < (s : ℚ × ℚ).2 := by
  rcases s.property with ⟨h1, h2⟩ | h
  · exact absurd (Subtype.ext (Prod.ext h1 h2)) hs
  · exact h

/-- The point `(a, b)` of `Γ`, for `a, b > 0`. -/
def pt (a b : ℚ) (ha : 0 < a) (hb : 0 < b) : CohnMonoid := ⟨(a, b), Or.inr ⟨ha, hb⟩⟩

@[simp] theorem coe_pt (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    (pt a b ha hb : ℚ × ℚ) = (a, b) := rfl

/-- The monomial `X^s`. -/
noncomputable def mono (s : CohnMonoid) : R_124 := single s (1 : ZMod 2)

/-- `u = X^{(1,1)}`. -/
noncomputable def u124 : R_124 := mono (pt 1 1 one_pos one_pos)

theorem mono_add (s t : CohnMonoid) : mono (s + t) = mono s * mono t := by
  change (single (s + t) 1 : AddMonoidAlgebra (ZMod 2) CohnMonoid) = single s 1 * single t 1
  rw [single_mul_single, one_mul]

theorem mono_ne_zero (s : CohnMonoid) : mono s ≠ 0 := by
  intro h
  have := congrArg (fun x : AddMonoidAlgebra (ZMod 2) CohnMonoid => x.coeff s) h
  simp [mono, coeff_single] at this

theorem support_mono (s : CohnMonoid) :
    (mono s : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support = {s} := by
  rw [mono, coeff_single, Finsupp.support_single _ one_ne_zero]

/-- The ideal of elements all of whose exponents have first coordinate `≥ c`. -/
noncomputable def fstGe (c : ℚ) : Ideal R_124 where
  carrier := {f | ∀ s ∈ (f : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support,
    c ≤ (s : ℚ × ℚ).1}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro f g hf hg s hs
    rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
    · exact hf s h
    · exact hg s h
  smul_mem' := by
    classical
    intro r f hf s hs
    rw [smul_eq_mul] at hs
    have hs' := AddMonoidAlgebra.support_coeff_mul_subset (k := ZMod 2) r f hs
    obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.mp hs'
    have := hf b hb
    have := fst_nonneg a
    simp only [AddSubmonoid.coe_add, Prod.fst_add]
    linarith

theorem mem_fstGe {c : ℚ} {f : R_124} :
    f ∈ fstGe c ↔ ∀ s ∈ (f : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support,
      c ≤ (s : ℚ × ℚ).1 := Iff.rfl


/-- The constant `c ∈ F₂ ⊆ R`. -/
noncomputable def const124 (c : ZMod 2) : R_124 := single 0 c

/-- The constant coefficient. -/
noncomputable def coeff0 (f : R_124) : ZMod 2 :=
  (f : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff 0

/-- If an ideal contains every nonconstant monomial, it contains `f - f(0)`. -/
theorem sub_const_mem_of (P : Ideal R_124) (hP : ∀ s : CohnMonoid, s ≠ 0 → mono s ∈ P)
    (f : R_124) : f - const124 (coeff0 f) ∈ P := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero =>
    change (0 : R_124) - const124 0 ∈ P
    rw [const124, single_zero, sub_zero]; exact P.zero_mem
  | add x y hx hy =>
    convert P.add_mem hx hy using 1
    change x + y - (single 0 ((x + y : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff 0) : R_124) =
      x - (single 0 ((x : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff 0) : R_124) +
        (y - (single 0 ((y : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff 0) : R_124))
    rw [coeff_add, Finsupp.add_apply, single_add]
    abel
  | single m r =>
    by_cases hm : m = 0
    · subst hm
      change (single 0 r : R_124) - single 0 ((single 0 r : AddMonoidAlgebra (ZMod 2)
        CohnMonoid).coeff 0) ∈ P
      rw [coeff_single, Finsupp.single_eq_same, sub_self]
      exact P.zero_mem
    · have hsm : (single m r : R_124) = const124 r * mono m := by
        change (single m r : AddMonoidAlgebra (ZMod 2) CohnMonoid) = single 0 r * single m 1
        rw [single_mul_single, zero_add, mul_one]
      have hc : coeff0 (single m r : R_124) = 0 := by
        change (single m r : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff 0 = 0
        rw [coeff_single, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hm)]
      rw [hc, const124, single_zero, sub_zero, hsm]
      exact P.mul_mem_left _ (hP m hm)

/-! ### Halving and Frobenius -/

/-- Halving `s ↦ s / 2`, an additive endomorphism of `Γ`. -/
def halfHom : CohnMonoid →+ CohnMonoid where
  toFun s := ⟨((s : ℚ × ℚ).1 / 2, (s : ℚ × ℚ).2 / 2), by
    rcases s.property with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by simp [h1], by simp [h2]⟩
    · exact Or.inr ⟨div_pos h1 two_pos, div_pos h2 two_pos⟩⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' s t := by apply Subtype.ext; simp [add_div]

theorem halfHom_add_self (s : CohnMonoid) : halfHom s + halfHom s = s := by
  apply Subtype.ext
  simp only [halfHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubmonoid.coe_add]
  ext <;> simp

/-- The square root `X^s ↦ X^{s/2}` (a ring endomorphism of `F₂[Γ]`). -/
noncomputable def sqrtHom : R_124 →+* R_124 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) halfHom

/-- `F₂[Γ]` has characteristic `2`. -/
theorem two_eq_zero : (2 : R_124) = 0 := by
  change ((2 : ℕ) : AddMonoidAlgebra (ZMod 2) CohnMonoid) = 0
  rw [AddMonoidAlgebra.natCast_def, show ((2 : ℕ) : ZMod 2) = 0 from rfl, single_zero]

/-- **`F₂[Γ]` is perfect**: every element is a square. -/
theorem sqrtHom_mul_self (f : R_124) : sqrtHom f * sqrtHom f = f := by
  have h2 : (2 : R_124) = 0 := two_eq_zero
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add]
    calc (sqrtHom x + sqrtHom y) * (sqrtHom x + sqrtHom y)
        = sqrtHom x * sqrtHom x + sqrtHom y * sqrtHom y + 2 * (sqrtHom x * sqrtHom y) := by ring
      _ = x + y := by rw [hx, hy, h2, zero_mul, add_zero]
  | single m r =>
    change (AddMonoidAlgebra.mapDomain halfHom (single m r) : AddMonoidAlgebra (ZMod 2) CohnMonoid)
      * AddMonoidAlgebra.mapDomain halfHom (single m r) = single m r
    rw [AddMonoidAlgebra.mapDomain_single, single_mul_single, halfHom_add_self]
    congr 1
    fin_cases r <;> rfl

/-! ### Weight maps `F₂[Γ] → F₂[ℚ]` -/

/-- The weight `s ↦ s₁ + l s₂`. -/
def wt (l : ℚ) : CohnMonoid →+ ℚ where
  toFun s := (s : ℚ × ℚ).1 + l * (s : ℚ × ℚ).2
  map_zero' := by simp
  map_add' s t := by simp; ring

@[simp] theorem wt_apply (l : ℚ) (s : CohnMonoid) :
    wt l s = (s : ℚ × ℚ).1 + l * (s : ℚ × ℚ).2 := rfl

/-- The ring hom `X^{(a,b)} ↦ t^{a + l b}`, `F₂[Γ] → F₂[ℚ]`. -/
noncomputable def phiW (l : ℚ) : R_124 →+* AddMonoidAlgebra (ZMod 2) ℚ :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (wt l)

theorem phiW_mono (l : ℚ) (s : CohnMonoid) :
    phiW l (mono s) = single (wt l s) (1 : ZMod 2) :=
  AddMonoidAlgebra.mapDomain_single

/-- The coefficient of `phiW l f` at `wt l s` is that of `f` at `s`, when `wt l` is injective
on the support of `f`. -/
theorem coeff_phiW_of_injOn (l : ℚ) (f : R_124)
    (hinj : Set.InjOn (wt l)
      ((f : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support : Set CohnMonoid))
    (s : CohnMonoid) (hs : s ∈ (f : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff.support) :
    (phiW l f).coeff (wt l s) = (f : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff s :=
  Finsupp.mapDomain_apply' _ _ subset_rfl hinj hs

end R_124.Core

end DartLean
