module

public import DartLean.Slop.Rings.R_74.Def
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_74.Euclidean
public import DartLean.Slop.Rings.R_74.P_163
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.CompositionLength
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

theorem R_74_re_two : (2 : Quaternion ℚ).re = 2 := rfl
theorem R_74_imI_two : (2 : Quaternion ℚ).imI = 0 := rfl
theorem R_74_imJ_two : (2 : Quaternion ℚ).imJ = 0 := rfl
theorem R_74_imK_two : (2 : Quaternion ℚ).imK = 0 := rfl
theorem R_74_re_one : (1 : Quaternion ℚ).re = 1 := rfl
theorem R_74_imI_one : (1 : Quaternion ℚ).imI = 0 := rfl
theorem R_74_re_zero : (0 : Quaternion ℚ).re = 0 := rfl

/-- `2` is a Hurwitz quaternion. -/
theorem R_74_isHurwitz_two : IsHurwitz (2 : Quaternion ℚ) :=
  Or.inl ⟨2, 0, 0, 0, by rw [R_74_re_two]; norm_num, by rw [R_74_imI_two]; norm_num,
    by rw [R_74_imJ_two]; norm_num, by rw [R_74_imK_two]; norm_num⟩

/-- `2 ≠ 0` in the Hurwitz quaternions. -/
theorem R_74_subring_two_ne_zero :
    (⟨(2 : Quaternion ℚ), R_74_isHurwitz_two⟩ : R_74Subring) ≠ 0 := by
  intro h
  have h0 : (2 : Quaternion ℚ) = 0 := congrArg Subtype.val h
  have h1 := congrArg QuaternionAlgebra.re h0
  rw [R_74_re_two, R_74_re_zero] at h1
  norm_num at h1

/-- `2` is not a unit of the Hurwitz quaternions: an inverse would have to be `1/2`, whose
coordinates are neither all integers nor all half-integers. -/
theorem R_74_two_not_isUnit :
    ¬ IsUnit (⟨(2 : Quaternion ℚ), R_74_isHurwitz_two⟩ : R_74Subring) := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_left_inv
  have hv' : (v : Quaternion ℚ) * 2 = 1 := congrArg Subtype.val hv
  have hre : (v : Quaternion ℚ).re * 2 = 1 := by
    have h1 := congrArg QuaternionAlgebra.re hv'
    simpa [R_74_re_two, R_74_imI_two, R_74_imJ_two, R_74_imK_two, R_74_re_one] using h1
  have himI : (v : Quaternion ℚ).imI * 2 = 0 := by
    have h1 := congrArg QuaternionAlgebra.imI hv'
    simpa [R_74_re_two, R_74_imI_two, R_74_imJ_two, R_74_imK_two, R_74_imI_one] using h1
  rcases v.property with ⟨a, b, c, d, hr, _, _, _⟩ | ⟨a, b, c, d, _, hi, _, _⟩
  · rw [hr] at hre
    have : a * 2 = 1 := by exact_mod_cast hre
    omega
  · rw [hi] at himI
    have hb : (b : ℚ) * 2 + 1 = 0 := by linarith
    have : b * 2 + 1 = 0 := by exact_mod_cast hb
    omega

/-- Quaternion conjugation as a map of the Hurwitz order to itself (`isHurwitz_star`). -/
def conj74 (s : R_74) : R_74 := ⟨star (s : Quaternion ℚ), isHurwitz_star s.property⟩

theorem coe_conj74 (s : R_74) : ((conj74 s : R_74) : Quaternion ℚ) = star (s : Quaternion ℚ) :=
  rfl

/-- DART's `DIM_000002` (composition length) for `RING_000074` (the Hurwitz quaternions): `∞`.
`R_74` is a domain and `2` is a nonzero non-unit, hence `R_74` is not Artinian
(an Artinian domain is a division ring). -/
@[dart_ring_fact]
theorem R_74_length_eq : Module.length R_74 R_74 = ⊤ :=
  length_self_eq_top_of_isDomain (R := R_74) R_74_subring_two_ne_zero R_74_two_not_isUnit

/-- DART's `DIM_000002` (composition length) for `RING_000074`, **right** value: `∞`.
The opposite of a domain is a domain, and `2` stays a nonzero non-unit. -/
@[dart_ring_fact]
theorem R_74_length_op_eq : Module.length R_74ᵐᵒᵖ R_74ᵐᵒᵖ = ⊤ :=
  length_op_eq_top_of_isDomain (R := R_74) R_74_subring_two_ne_zero R_74_two_not_isUnit

/-- The Hurwitz quaternion with coordinates `e + aᵢ` (`e ∈ {0, 1/2}` according to `ε`). -/
def R_74ofCoords (ε : Bool) (a b c d : ℤ) : R_74 :=
  ⟨⟨(if ε then 1 / 2 else 0) + a, (if ε then 1 / 2 else 0) + b, (if ε then 1 / 2 else 0) + c,
    (if ε then 1 / 2 else 0) + d⟩, by
    cases ε
    · exact Or.inl ⟨a, b, c, d, by simp⟩
    · exact Or.inr ⟨a, b, c, d, by simp [add_comm]⟩⟩

/-- Every nonzero two-sided ideal `P` of the Hurwitz order contains the nonzero integer
`N(q) = q q̄` for any nonzero `q ∈ P`; since every Hurwitz quaternion is `ε·(1+i+j+k)/2` plus an
integral quaternion, `R_74 ⧸ P` is the image of the finite set `{0, 1} × (ℤ/N)⁴`, so it is finite
and Artinian. -/
theorem R_74_isArtinianRing_quotient (P : TwoSidedIdeal R_74) (hP : P ≠ ⊥) :
    IsArtinianRing (R_74 ⧸ P.asIdeal) := by
  obtain ⟨q, hq, hq0⟩ : ∃ q ∈ P, q ≠ 0 := by
    by_contra! h
    exact hP (eq_bot_iff.mpr fun x hx => (h x hx : x = 0))
  obtain ⟨N, hN⟩ := R_74_normSq_nat q
  have hN0 : N ≠ 0 := by
    rintro rfl
    apply hq0
    apply Subtype.ext
    exact Quaternion.normSq_eq_zero.mp (by simpa using hN)
  have hNP : ((N : ℤ) : R_74) ∈ P := by
    have h := P.mul_mem_right q (conj74 q) hq
    have heq : q * conj74 q = ((N : ℤ) : R_74) := by
      apply Subtype.ext
      change (q : Quaternion ℚ) * (conj74 q : Quaternion ℚ) = (((N : ℤ) : R_74) : Quaternion ℚ)
      rw [coe_conj74, Quaternion.self_mul_star, hN]
      push_cast
      rfl
    rwa [heq] at h
  have : NeZero N := ⟨hN0⟩
  have hdvd : ∀ a : ℤ, ∃ k : ℤ, (((a : ZMod N).val : ℕ) : ℤ) = a + N * k := by
    intro a
    have h0 : (((((a : ZMod N).val : ℕ) : ℤ) - a : ℤ) : ZMod N) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    exact ⟨k, by linarith⟩
  let g : Bool × (Fin 4 → ZMod N) → R_74 ⧸ P.asIdeal := fun v =>
    Ideal.Quotient.mk _ (R_74ofCoords v.1 (v.2 0).val (v.2 1).val (v.2 2).val (v.2 3).val)
  have key : ∀ (ε : Bool) (a b c d : ℤ) (x : R_74), (x : Quaternion ℚ).re = (if ε then 1 / 2 else 0) + a →
      (x : Quaternion ℚ).imI = (if ε then 1 / 2 else 0) + b →
      (x : Quaternion ℚ).imJ = (if ε then 1 / 2 else 0) + c →
      (x : Quaternion ℚ).imK = (if ε then 1 / 2 else 0) + d →
      g (ε, ![(a : ZMod N), (b : ZMod N), (c : ZMod N), (d : ZMod N)]) = Ideal.Quotient.mk _ x := by
    intro ε a b c d x ha hb hc hd
    obtain ⟨k0, hk0⟩ := hdvd a
    obtain ⟨k1, hk1⟩ := hdvd b
    obtain ⟨k2, hk2⟩ := hdvd c
    obtain ⟨k3, hk3⟩ := hdvd d
    change Ideal.Quotient.mk _ _ = _
    rw [Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal]
    have heq : R_74ofCoords ε ((a : ZMod N).val) ((b : ZMod N).val) ((c : ZMod N).val)
        ((d : ZMod N).val) - x = ((N : ℤ) : R_74) * R_74ofCoords false k0 k1 k2 k3 := by
      apply Subtype.ext
      have h0 : ((((a : ZMod N).val : ℕ) : ℤ) : ℚ) = a + N * k0 := by exact_mod_cast hk0
      have h1 : ((((b : ZMod N).val : ℕ) : ℤ) : ℚ) = b + N * k1 := by exact_mod_cast hk1
      have h2 : ((((c : ZMod N).val : ℕ) : ℤ) : ℚ) = c + N * k2 := by exact_mod_cast hk2
      have h3 : ((((d : ZMod N).val : ℕ) : ℤ) : ℚ) = d + N * k3 := by exact_mod_cast hk3
      push_cast [R_74ofCoords] at h0 h1 h2 h3 ⊢
      ext <;> simp [ha, hb, hc, hd, h0, h1, h2, h3]
    have := P.mul_mem_right _ (R_74ofCoords false k0 k1 k2 k3) hNP
    rw [← heq] at this
    exact this
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rcases x.property with ⟨a, b, c, d, ha, hb, hc, hd⟩ | ⟨a, b, c, d, ha, hb, hc, hd⟩
    · exact ⟨_, key false a b c d x (by simp [ha]) (by simp [hb]) (by simp [hc]) (by simp [hd])⟩
    · exact ⟨_, key true a b c d x (by simp [ha, add_comm]) (by simp [hb, add_comm])
        (by simp [hc, add_comm]) (by simp [hd, add_comm])⟩
  have : Finite (R_74 ⧸ P.asIdeal) := Finite.of_surjective g hg
  exact isArtinian_of_finite

/-- **DART's `DIM_000001` for `RING_000074`: `1`.**  The Hurwitz order is a domain, `2` is a
central non-unit, and every nonzero prime has a finite (hence Artinian) quotient
(`R_74_isArtinianRing_quotient`), so every nonzero prime is maximal. -/
@[dart_ring_fact]
theorem R_74_krullDim_eq : ringClassicalKrullDim R_74 = 1 := by
  refine ringClassicalKrullDim_eq_one_of (c := ⟨(2 : Quaternion ℚ), R_74_isHurwitz_two⟩) ?_
    R_74_subring_two_ne_zero ?_ R_74_two_not_isUnit fun P _ hb => R_74_isArtinianRing_quotient P hb
  · refine ⟨bot_ne_top, fun a b hab => ?_⟩
    have h1 : a * 1 * b = 0 := hab 1
    rw [mul_one] at h1
    exact mul_eq_zero.mp h1
  · intro r
    apply Subtype.ext
    exact (Commute.ofNat_left 2 (r : Quaternion ℚ)).eq

end DartLean
