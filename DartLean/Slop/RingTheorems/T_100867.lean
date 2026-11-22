module

public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_83.Def
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_100867` — left Rickart ∧ right co-Hopfian ⟹ `I₀`

**Proof.**  Elementary; no published source is known, so this is the project's own proof.
Let `I` be a left ideal with `a ∈ I ∖ J(R)`.  Some `u = 1 + a y` is not a unit.  Right
co-Hopfian (`r(u) = 0 ⟹ u` a unit) gives `z ≠ 0` with `u z = 0`.  Left Rickart: `l(z) ⊕ p = R`;
write `1 = g + e` with `g ∈ l(z)`, `e ∈ p`.  Then `e` is an idempotent, `e ≠ 0` (else `1 ∈ l(z)`),
and `u e = 0` (as `u ∈ l(z)`), so `e = a x` with `x = -y e`.  Finally `f = x e a ∈ R a ⊆ I` is
idempotent (`f f = x e (a x) e a = f`) and nonzero (`e = e³ = a f x`). -/

namespace RickartCoHopfian

variable {R : Type u} [Ring R]

/-- A nonzero idempotent `e` of the form `a * x` yields the nonzero idempotent `x * e * a ∈ R a`. -/
theorem idem_of_eq_mul {a x e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) (hax : a * x = e) :
    IsIdempotentElem (x * e * a) ∧ x * e * a ≠ 0 := by
  refine ⟨?_, fun h => he0 ?_⟩
  · change x * e * a * (x * e * a) = x * e * a
    calc x * e * a * (x * e * a) = x * (e * (a * x)) * e * a := by noncomm_ring
      _ = x * (e * e) * e * a := by rw [hax]
      _ = x * e * a := by rw [he.eq, mul_assoc x e e, he.eq]
  · calc e = e * e * e := by rw [he.eq, he.eq]
      _ = a * (x * e * a) * x := by rw [← hax]; noncomm_ring
      _ = 0 := by rw [h, mul_zero, zero_mul]

/-- **Main lemma.**  In a left Rickart, right co-Hopfian ring, every element `a ∉ J(R)` has a
nonzero idempotent in `R a`. -/
theorem exists_idem (h72 : P_72.left R) (h83 : P_83.right R) {a : R}
    (ha : a ∉ Ring.jacobson R) : ∃ f : R, (∃ c : R, f = c * a) ∧ IsIdempotentElem f ∧ f ≠ 0 := by
  obtain ⟨y, hy⟩ : ∃ y : R, ¬ IsUnit (1 + a * y) := by
    by_contra hc
    push Not at hc
    exact ha (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr hc)
  set u := 1 + a * y with hu
  -- right co-Hopfian: `u` has a nonzero right annihilator
  obtain ⟨z, hz, hz0⟩ : ∃ z : R, u * z = 0 ∧ z ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hy ((h83 (MulOpposite.op u) fun w hw => ?_).unop)
    have : u * w.unop = 0 := by
      simpa using congrArg MulOpposite.unop hw
    exact MulOpposite.unop_injective (hc _ this)
  obtain ⟨p, hp⟩ := h72 z
  set K := LinearMap.ker (LinearMap.mulRight R z) with hK
  have memK : ∀ w : R, w ∈ K ↔ w * z = 0 := fun w => by simp [hK]
  obtain ⟨g, hg, e, hep, hge⟩ := Submodule.mem_sup.mp (hp.sup_eq_top ▸ Submodule.mem_top (x := 1))
  have hdis : ∀ w : R, w ∈ K → w ∈ p → w = 0 := fun w h1 h2 => by
    have := hp.inf_eq_bot ▸ (Submodule.mem_inf.mpr ⟨h1, h2⟩)
    simpa using this
  -- `w = w g + w e` with `w g ∈ K`, `w e ∈ p`
  have hsplit : ∀ w : R, w = w * g + w * e := fun w => by rw [← mul_add, hge, mul_one]
  have hgK : ∀ w : R, w * g ∈ K := fun w => K.smul_mem w hg
  have hep' : ∀ w : R, w * e ∈ p := fun w => p.smul_mem w hep
  have hee : IsIdempotentElem e := by
    have h1 : e - e * e = e * g := by rw [sub_eq_iff_eq_add]; exact hsplit e
    have : e - e * e = 0 := hdis _ (h1 ▸ hgK e) (p.sub_mem hep (hep' e))
    exact (sub_eq_zero.mp this).symm
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [add_zero] at hge
    exact hz0 (by simpa [hge] using (memK g).mp hg)
  have hue : u * e = 0 := by
    have huK : u ∈ K := (memK u).mpr hz
    refine hdis _ ?_ (hep' u)
    have : u * e = u - u * g := by rw [eq_sub_iff_add_eq]; exact ((hsplit u).trans (add_comm _ _)).symm
    rw [this]
    exact K.sub_mem huK (hgK u)
  have hax : a * (-(y * e)) = e := by
    have : e + a * y * e = 0 := by rw [← hue, hu]; noncomm_ring
    rw [mul_neg, ← mul_assoc]
    exact neg_eq_of_add_eq_zero_right (by rwa [add_comm] at this)
  obtain ⟨hf, hf0⟩ := idem_of_eq_mul hee he0 hax
  exact ⟨_, ⟨-(y * e) * e, rfl⟩, hf, hf0⟩

end RickartCoHopfian

variable {R : Type u} [Ring R]

/-- **`T_100867`** (DaRT row `2:72 ∧ 3:83 ⟹ 0:48`): a left Rickart, right co-Hopfian ring is
`I₀` (semipotent). -/
@[dart_ring_theorem]
theorem T_100867 : P_72.left R ∧ P_83.right R → P_48 R := by
  rintro ⟨h72, h83⟩ I hI
  obtain ⟨a, haI, haJ⟩ : ∃ a ∈ I, a ∉ Ring.jacobson R := by
    by_contra hc
    push Not at hc
    exact hI hc
  obtain ⟨f, ⟨c, rfl⟩, hf, hf0⟩ := RickartCoHopfian.exists_idem h72 h83 haJ
  exact ⟨c * a, I.smul_mem c haI, hf, hf0⟩

/-- The mirror (`3:72 ∧ 2:83 ⟹ 0:48`), applied by the engine since the row is `symmetric: false`. -/
theorem T_100867_mirror (h72 : P_72.right R) (h83 : P_83.left R) : P_48 R :=
  (SymmetricRingProperty.symmetric_iff R P_48).mpr
    (T_100867 (R := Rᵐᵒᵖ) ⟨h72, RingProperty.right_op_of_left R h83⟩)

end DartLean
