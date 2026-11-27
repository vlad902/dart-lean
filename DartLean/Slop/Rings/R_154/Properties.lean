module

public import DartLean.Slop.Rings.R_154.Socle
public import DartLean.Slop.Socle.SocleSimpleCells
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.Rings.R_154.P_67
public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.Radicals.TopSimpleRefutations
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Radicals.SemilocalRefutations
public import DartLean.Slop.Rings.R_154.Structure
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.PI.PICommutatorSquare
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.Divisibility.BezoutCoherent
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Rings.R_153.Properties
public import DartLean.Slop.Rings.R_154.Anti

@[expose] public section

/-! # `R_154`: ring-property facts

Proofs of `P_m` facts about `R_154` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

namespace R_154

/-- If a class `mk A` is a unit of `R_154`, then its diagonal entry `A₁₁` is invertible **inside
`V = V₁ ∩ V₂`** — the inverse is the diagonal entry of any lift of the inverse, and `R_154Ideal`
only moves the `(0,1)` entry. -/
theorem exists_inv_of_isUnit_mk {A : R_154Sub} (h : IsUnit (mk A)) :
    ∃ u : ℂ, u ∈ Vcap ∧ (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * u = 1 := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨B, hB⟩ := mk_surjective ((v⁻¹ : R_154ˣ) : R_154)
  refine ⟨(B : Matrix (Fin 2) (Fin 2) ℂ) 1 1, B.property.2.1, ?_⟩
  have hone : mk (A * B) = mk 1 := by
    rw [map_mul, hB, ← hv, map_one]
    exact v.mul_inv
  have hrel : R_154Ideal.ringCon (A * B) 1 := (RingCon.eq (c := R_154Ideal.ringCon)).mp hone
  rw [TwoSidedIdeal.rel_iff, R_154Ideal, TwoSidedIdeal.mem_mk'] at hrel
  have h11 : ((A * B : R_154Sub) - 1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := hrel.1
  have hA10 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := A.property.1
  have hmul : ((A * B : R_154Sub) : Matrix (Fin 2) (Fin 2) ℂ) 1 1
      = (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * (B : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    change ((A : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA10]
  rw [Matrix.sub_apply, Matrix.one_apply_eq, hmul, sub_eq_zero] at h11
  exact h11

/-- `3 + i = (2 - i)(1 + i)` as a Gaussian integer. -/
def three_add_i : GaussianInt := ⟨3, 1⟩

/-- `-2 - i = -(2 + i)` as a Gaussian integer. -/
def neg_two_sub_i : GaussianInt := ⟨-2, -1⟩

theorem piGauss_dvd_three_add_i : piGauss ∣ three_add_i := ⟨⟨1, 1⟩, by decide⟩

theorem piGaussBar_dvd_neg_two_sub_i : piGaussBar ∣ neg_two_sub_i := ⟨-1, by decide⟩

theorem three_add_i_mem_Vcap : ((three_add_i : GaussianInt) : ℂ) ∈ Vcap :=
  ⟨gaussInt_mem_gaussLoc _ _, gaussInt_mem_gaussLoc _ _⟩

/-- The diagonal element `[[3 − i, 0], [0, 3 + i]]` of `R'`. -/
def a154 : R_154Sub :=
  ⟨elem ((three_add_i : GaussianInt) : ℂ) 0,
    elem_mem three_add_i_mem_Vcap (Subring.zero_mem _)⟩

end R_154

open R_154 in
/-- **`PROP_000023` (local) fails for `RING_000154`**, the non-local endomorphism ring of a
uniserial module; DART's `has_on_left = false`, reason *"has two maximal ideals `(2+i,0)R` and
`(2−i,0)R`"*.

The diagonal of `R_154` is Puninski's `V = ℤ[i]_{(2−i)} ∩ ℤ[i]_{(2+i)}`, a semilocal ring with
exactly those two maximal ideals, and `(2−i)` and `(2+i)` are comaximal: `3 + i = (2−i)(1+i)` and
`−2 − i = −(2+i)` sum to `1`.  Neither is invertible in `V` — an inverse of `3 + i` would be an
element of `V₁ = ℤ[i]_{(2−i)}` with `(2−i)`-divisible denominator (`notMem_gaussLoc`), and
symmetrically for `−2 − i` in `V₂` — and a unit of `R_154` has an invertible diagonal entry
(`exists_inv_of_isUnit_mk`). -/
@[dart_ring_property]
theorem not_P_23_R_154 : ¬ P_23 R_154 := by
  refine TopSimple.not_isLocalRing_of_add_eq_one (a := mk a154) (b := 1 - mk a154) (by abel)
    ?_ ?_
  · intro hu
    obtain ⟨u, hu1, hu2⟩ := exists_inv_of_isUnit_mk hu
    have hval : (a154 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = ((three_add_i : GaussianInt) : ℂ) := by
      simp [a154, elem]
    rw [hval] at hu2
    refine notMem_gaussLoc prime_piGauss piGauss_dvd_three_add_i
      (fun h => prime_piGauss.not_isUnit (isUnit_of_dvd_one h)) (z := u) ?_ (Vcap_le_V₁ hu1)
    rw [mul_comm] at hu2
    simpa using hu2
  · intro hu
    have hsub : (1 : R_154) - mk a154 = mk (1 - a154) := by rw [map_sub, map_one]
    rw [hsub] at hu
    obtain ⟨u, hu1, hu2⟩ := exists_inv_of_isUnit_mk hu
    have hval : ((1 - a154 : R_154Sub) : Matrix (Fin 2) (Fin 2) ℂ) 1 1
        = ((neg_two_sub_i : GaussianInt) : ℂ) := by
      change ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (a154 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = _
      rw [Matrix.sub_apply, Matrix.one_apply_eq]
      have h1 : (a154 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = ((three_add_i : GaussianInt) : ℂ) := by
        simp [a154, elem]
      rw [h1]
      refine Complex.ext ?_ ?_ <;>
        simp [three_add_i, neg_two_sub_i] ; norm_num
    rw [hval] at hu2
    refine notMem_gaussLoc prime_piGaussBar piGaussBar_dvd_neg_two_sub_i
      (fun h => prime_piGaussBar.not_isUnit (isUnit_of_dvd_one h)) (z := u) ?_ (Vcap_le_V₂ hu1)
    rw [mul_comm] at hu2
    simpa using hu2

end

section

open Complex R_154 GaussApprox

/-! ### `RING_000154` is semilocal (`PROP_000024`) — Puninski's Lemma 7.2(1)

Puninski's Lemma 7.2(1) states it as
"`S` is semilocal with exactly two maximal ideals `I = (2+i,0)S` and `K = (2−i,0)S`".  This is a
**fourth independent clause of Lemma 7.2** that we now agree with — together with (2) `P_163`
(involution) + `P_1` (noncommutative), (3) `P_67`/`P_84`/`P_105` (Bézout, duo, uniform), and
(4) `Dimension.lean`.  The only clause we disagree with is (5), coherence: see
`P_87_left_R_154` below.

## The proof

Write `α : R_154 ↠ V` for the `α`-part (`R_154.alphaHom`, `Structure.lean`), whose kernel `M` is
the square-zero ideal `(0, N)`.  Reduce further modulo `5 = (2−i)(2+i)`:

`red : R_154 ↠ V ⧸ (5)`.

* `V ⧸ (5)` is **Artinian**.  `V = V₁ ∩ V₂` is a principal ideal domain
  (`GaussApprox.isPrincipalIdealRing_Vcap`), hence Noetherian of Krull dimension `≤ 1`, and
  `5 ≠ 0` is a non-zero-divisor; so the quotient has Krull dimension `≤ 0`.
  (This avoids needing `V` as an `IsLocalization` and the explicit `ℤ[i]/(5) ≅ 𝔽₅ × 𝔽₅`.)
* `ker red ≤ J(R_154)`.  If `α(z) ∈ (5)` then for every `y` the element `1 + yz` has
  `α`-part `1 + 5s`, which is a **unit of `V`** — the denominator trick
  `(1 + 5t)·b = b + 5a` with `(2±i) ∤ b` gives `(2±i) ∤ b + 5a`, so the inverse lies in both
  `V₁` and `V₂` (`inv_one_add_mul_mem_gaussLoc`) — and an element of `R_154` whose `α`-part is a
  unit is a unit (`R_154.isUnit_mk_of_alpha`, the explicit inverse `(α⁻¹, −vα⁻¹ᾱ⁻¹)`).
-/

/-- If `p ∣ c` and `t ∈ ℤ[i]_(p)`, then `1 + ct` is a **unit** of `ℤ[i]_(p)`: writing `t = a/b`
with `p ∤ b`, we get `(1 + ct)b = b + ca` and `p ∤ b + ca`. -/
theorem inv_one_add_mul_mem_gaussLoc {p : GaussianInt} (hp : Prime p) {c : GaussianInt}
    (hpc : p ∣ c) {t : ℂ} (ht : t ∈ gaussLoc p hp) :
    1 + (c : ℂ) * t ≠ 0 ∧ (1 + (c : ℂ) * t)⁻¹ ∈ gaussLoc p hp := by
  obtain ⟨a, b, hb, hab⟩ := mem_gaussLoc.mp ht
  have hnd : ¬ p ∣ (b + c * a) := by
    intro h
    refine hb ?_
    have : b = (b + c * a) - c * a := by ring
    rw [this]
    exact dvd_sub h (hpc.mul_right a)
  have hb'0 : ((b + c * a : GaussianInt) : ℂ) ≠ 0 := ne_zero_of_not_dvd hnd
  have key : (1 + (c : ℂ) * t) * (b : ℂ) = ((b + c * a : GaussianInt) : ℂ) := by
    rw [GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
    linear_combination (c : ℂ) * hab
  have hne : 1 + (c : ℂ) * t ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at key
    exact hb'0 key.symm
  refine ⟨hne, mem_gaussLoc.mpr ⟨b, b + c * a, hnd, ?_⟩⟩
  rw [← key, inv_mul_cancel_left₀ hne]

theorem piGauss_mul_piGaussBar : piGauss * piGaussBar = 5 := by decide

theorem piGauss_dvd_five : piGauss ∣ (5 : GaussianInt) := ⟨piGaussBar, piGauss_mul_piGaussBar.symm⟩

theorem piGaussBar_dvd_five : piGaussBar ∣ (5 : GaussianInt) :=
  ⟨piGauss, by rw [← piGauss_mul_piGaussBar]; ring⟩

theorem five_C_eq : (((5 : GaussianInt) : ℂ)) = (5 : ℂ) := by
  simp [GaussianInt.toComplex_def]

theorem coe_five_Vcap : ((5 : ↥Vcap) : ℂ) = (5 : ℂ) := by norm_cast

/-- **`1 + 5t` is a unit of `V = V₁ ∩ V₂`** for every `t ∈ V`. -/
theorem isUnit_one_add_five_mul (t : ↥Vcap) : IsUnit (1 + 5 * t) := by
  have ht1 : (t : ℂ) ∈ V₁ := t.property.1
  have ht2 : (t : ℂ) ∈ V₂ := t.property.2
  obtain ⟨hne1, hinv1⟩ := inv_one_add_mul_mem_gaussLoc prime_piGauss piGauss_dvd_five ht1
  obtain ⟨-, hinv2⟩ := inv_one_add_mul_mem_gaussLoc prime_piGaussBar piGaussBar_dvd_five ht2
  rw [five_C_eq] at hne1 hinv1 hinv2
  have hcoe : ((1 + 5 * t : ↥Vcap) : ℂ) = 1 + 5 * (t : ℂ) := by
    rw [Subring.coe_add, Subring.coe_one, Subring.coe_mul, coe_five_Vcap]
  refine isUnit_iff_exists_inv.mpr ⟨⟨(1 + 5 * (t : ℂ))⁻¹, ⟨hinv1, hinv2⟩⟩, Subtype.ext ?_⟩
  rw [Subring.coe_mul, hcoe]
  exact mul_inv_cancel₀ hne1

namespace R_154

/-- **An element of `R_154` whose `α`-part is a unit of `V` is a unit**, with the explicit
two-sided inverse `(w, −v w w̄)` where `α w = 1`. -/
theorem isUnit_mk_of_alpha (x : R_154Sub) {w : ℂ} (hw : w ∈ Vcap) (hxw : alpha x * w = 1) :
    IsUnit (mk x) := by
  have hwbar : (starRingEnd ℂ) w ∈ Vcap := conj_mem_Vcap hw
  have hv : -(vee x) * w * (starRingEnd ℂ) w ∈ GaussRat :=
    Subring.mul_mem _ (Subring.mul_mem _ (Subring.neg_mem _ (vee_mem x)) (Vcap_le_GaussRat hw))
      (Vcap_le_GaussRat hwbar)
  set y : R_154Sub := ⟨elem w (-(vee x) * w * (starRingEnd ℂ) w), elem_mem hw hv⟩ with hy
  have hαy : alpha y = w := elem_apply_11 _ _
  have hvy : vee y = -(vee x) * w * (starRingEnd ℂ) w := elem_apply_01 _ _
  have hconj : (starRingEnd ℂ) (alpha x) * (starRingEnd ℂ) w = 1 := by
    rw [← map_mul, hxw, map_one]
  have h1 : x * y = 1 := by
    refine ext_coords ?_ ?_
    · rw [alpha_mul, hαy, hxw, alpha_one]
    · rw [vee_mul, hαy, hvy, vee_one]
      linear_combination (-(vee x) * w) * hconj
  have h2 : y * x = 1 := by
    refine ext_coords ?_ ?_
    · rw [alpha_mul, hαy, alpha_one]; linear_combination hxw
    · rw [vee_mul, hαy, hvy, vee_one]
      linear_combination (-(vee x) * (starRingEnd ℂ) w) * hxw
  exact ⟨⟨mk x, mk y, by rw [← map_mul, h1, map_one], by rw [← map_mul, h2, map_one]⟩, rfl⟩

end R_154

/-- `(5)`, as an ideal of `V`. -/
def I5 : Ideal ↥Vcap := Ideal.span {(5 : ↥Vcap)}

theorem five_ne_zero_Vcap : (5 : ↥Vcap) ≠ 0 := by
  intro h
  have h' : ((5 : ↥Vcap) : ℂ) = ((0 : ↥Vcap) : ℂ) := congrArg Subtype.val h
  rw [coe_five_Vcap, Subring.coe_zero] at h'
  norm_num at h'

/-- **`V ⧸ (5)` is Artinian**: `V` is a Noetherian domain of Krull dimension `≤ 1` and `5` is a
non-zero-divisor. -/
instance isArtinianRing_Vcap_quot_five : IsArtinianRing (↥Vcap ⧸ I5) := by
  have hx : (5 : ↥Vcap) ∈ nonZeroDivisors ↥Vcap := mem_nonZeroDivisors_of_ne_zero five_ne_zero_Vcap
  change IsArtinianRing (↥Vcap ⧸ Ideal.span {(5 : ↥Vcap)})
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.KrullDimLE, Order.krullDimLE_iff,
    ← ENat.WithBot.add_le_add_one_right_iff, Nat.cast_zero, zero_add]
  exact (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hx).trans (Order.KrullDimLE.krullDim_le)

/-- `R_154 ↠ V ⧸ (5)`. -/
def R_154_red5 : R_154 →+* (↥Vcap ⧸ I5) := (Ideal.Quotient.mk I5).comp alphaHom

theorem R_154_red5_surjective : Function.Surjective R_154_red5 :=
  Ideal.Quotient.mk_surjective.comp alphaHom_surjective

theorem R_154_ker_red5_le_jacobson : RingHom.ker R_154_red5 ≤ Ring.jacobson R_154 := by
  intro z hz
  have hz' : alphaHom z ∈ I5 := by
    have := RingHom.mem_ker.mp hz
    rwa [R_154_red5, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at this
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hz'
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  obtain ⟨x, hx⟩ := mk_surjective (1 + y * z)
  have halpha : alphaHom (1 + y * z) = 1 + 5 * (alphaHom y * s) := by
    rw [map_add, map_one, map_mul, ← hs]
    ring
  obtain ⟨u, hu⟩ := isUnit_one_add_five_mul (alphaHom y * s)
  have hval : alpha x * ((↑(u⁻¹ : (↥Vcap)ˣ) : ↥Vcap) : ℂ) = 1 := by
    have h1 : (⟨alpha x, alpha_mem x⟩ : ↥Vcap) = (u : ↥Vcap) := by
      rw [hu, ← halpha, ← hx, alphaHom_mk]
    have h2 : (⟨alpha x, alpha_mem x⟩ : ↥Vcap) * (↑(u⁻¹ : (↥Vcap)ˣ) : ↥Vcap) = 1 := by
      rw [h1]; exact u.mul_inv
    exact congrArg Subtype.val h2
  rw [← hx]
  exact R_154.isUnit_mk_of_alpha x (↑(u⁻¹ : (↥Vcap)ˣ) : ↥Vcap).property hval

/-- **`PROP_000024` (semilocal) holds for `RING_000154`** — Puninski's Lemma 7.2(1). -/
@[dart_ring_property]
theorem P_24_R_154 : P_24 R_154 :=
  SemilocalRefute.P_24_of_surjective R_154_red5 R_154_red5_surjective
    R_154_ker_red5_le_jacobson inferInstance

end

section

open Complex R_154

namespace R_154

/-- `2 - i` lies in `V = V₁ ∩ V₂`. -/
theorem piGauss_mem_Vcap : ((piGauss : GaussianInt) : ℂ) ∈ Vcap :=
  ⟨gaussInt_mem_gaussLoc prime_piGauss _, gaussInt_mem_gaussLoc prime_piGaussBar _⟩

/-- `b = (2 - i, 0)`. -/
noncomputable def bSub : R_154Sub :=
  ⟨R_154.elem ((piGauss : GaussianInt) : ℂ) 0,
    R_154.elem_mem piGauss_mem_Vcap (Subring.zero_mem _)⟩

theorem conj_piGauss : (starRingEnd ℂ) ((piGauss : GaussianInt) : ℂ)
    = ((piGaussBar : GaussianInt) : ℂ) := by
  rw [← GaussianInt.toComplex_star, star_piGauss]

theorem invPi_mul_piGauss : invPi_154 * ((piGauss : GaussianInt) : ℂ) = 1 := by
  simpa using invPi_154_mul

end R_154

/-- `RING_000154` is not reversible (`PROP_000035`): `a = (0, 1/(2-i))`, `b = (2-i, 0)` satisfy
`ab = (0, 1) = 0` in `ℚ(i)/V₁` but `ba = (0, (2+i)/(2-i)) ≠ 0` since `(2+i)/(2-i) ∉ V₁`. -/
@[dart_ring_property]
theorem not_P_35_R_154 : ¬ P_35 R_154 := by
  intro h
  have hab : u_154 * R_154.mk R_154.bSub = 0 := by
    rw [u_154, ← map_mul, R_154.mk_eq_zero_iff]
    refine ⟨?_, ?_⟩
    · simp [u_154Sub, R_154.bSub, alpha, R_154.elem]
    · have : vee (u_154Sub * R_154.bSub) = 1 := by
        rw [vee_mul]
        simp only [alpha, vee, u_154Sub, R_154.bSub, R_154.elem_apply_11, R_154.elem_apply_01]
        simp [R_154.invPi_mul_piGauss]
      rw [this]; exact V₁.one_mem
  have hba := h _ _ hab
  rw [u_154, ← map_mul, R_154.mk_eq_zero_iff] at hba
  have hv := hba.2
  rw [vee_mul] at hv
  simp only [alpha, vee, u_154Sub, R_154.bSub, R_154.elem_apply_11, R_154.elem_apply_01,
    R_154.conj_piGauss] at hv
  refine notMem_gaussLoc prime_piGauss (a := piGaussBar) (b := piGauss) dvd_rfl
    DartLean.R_153.not_piGauss_dvd_piGaussBar (z := ((piGaussBar : GaussianInt) : ℂ) * invPi_154) ?_ ?_
  · rw [mul_assoc, R_154.invPi_mul_piGauss, mul_one]
  · simp only [mul_zero, add_zero] at hv
    exact hv

end

section

open R_154

/-- In `RING_000154` every commutator squares to zero: the `α`-part of a commutator vanishes
(`V` is commutative), and an element `(0, v)` squares to `(0, 0)`. -/
theorem R_154_comm_sq_zero (x y : R_154) : (x * y - y * x) * (x * y - y * x) = 0 := by
  obtain ⟨X, rfl⟩ := mk_surjective x
  obtain ⟨Y, rfl⟩ := mk_surjective y
  have hα : alpha (X * Y - Y * X) = 0 := by
    rw [alpha_sub, alpha_mul, alpha_mul, mul_comm, sub_self]
  have hz : (X * Y - Y * X) * (X * Y - Y * X) = 0 := by
    refine ext_coords ?_ ?_
    · rw [alpha_mul, hα]; simp
    · rw [vee_mul, hα]; simp
  rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, hz, map_zero]

/-- `RING_000154` is a polynomial-identity ring (`PROP_000051`): it satisfies `(xy - yx)² = 0`. -/
@[dart_ring_property]
theorem P_51_R_154 : P_51 R_154 :=
  P51.P_51_of_comm_sq_zero R_154_comm_sq_zero

end

section

open Complex R_154

/-! ### `RING_000154` is a duo ring

Every left ideal `L` of `R_154` is two-sided.  By the dichotomy `le_Mideal_or_Mideal_le` there are
only two cases, and in each the *right* multiple is exhibited as a *left* multiple:

* `L ⊆ M`: for `(0, u) ∈ L` and `(β, w) ∈ R`, `(0, u)(β, w) = (0, uβ)` and
  `(β̄, 0)(0, u) = (0, βu)` — the same element, because `ℂ` is commutative.
* `M ⊆ L`: for `(α, u) ∈ L` and `(β, w) ∈ R`, `(α, u)(β, w)` and `(β, 0)(α, u)` have the same
  `α`-part `αβ = βα`, so they differ by an element of `M ⊆ L`.
-/

@[dart_ring_property]
theorem P_84_left_R_154 : P_84.left R_154 := by
  intro L
  rcases le_Mideal_or_Mideal_le L with hle | hle
  · refine ⟨?_⟩
    intro a b ha
    obtain ⟨x, rfl⟩ := mk_surjective a
    obtain ⟨y, rfl⟩ := mk_surjective b
    have hax : alpha x = 0 := mem_Mideal_mk.mp (hle ha)
    have hγmem : (starRingEnd ℂ) (alpha y) ∈ Vcap := conj_mem_Vcap (alpha_mem y)
    set γ : R_154Sub :=
      ⟨elem ((starRingEnd ℂ) (alpha y)) 0, elem_mem hγmem (Subring.zero_mem _)⟩ with hγ
    have hαγ : alpha γ = (starRingEnd ℂ) (alpha y) := elem_apply_11 _ _
    have hvγ : vee γ = 0 := elem_apply_01 _ _
    have hprod : γ * x = x * y := by
      refine ext_coords ?_ ?_
      · rw [alpha_mul, alpha_mul, hax, hαγ, mul_zero, zero_mul]
      · rw [vee_mul, vee_mul, hαγ, hvγ, hax, Complex.conj_conj, map_zero, zero_mul, zero_mul,
          add_zero, zero_add, mul_comm]
    rw [← map_mul, ← hprod, map_mul]
    exact Ideal.mul_mem_left _ _ ha
  · refine ⟨?_⟩
    intro a b ha
    obtain ⟨x, rfl⟩ := mk_surjective a
    obtain ⟨y, rfl⟩ := mk_surjective b
    set β : R_154Sub := ⟨elem (alpha y) 0, elem_mem (alpha_mem y) (Subring.zero_mem _)⟩ with hβ
    have hαβ : alpha β = alpha y := elem_apply_11 _ _
    have h1 : mk β * mk x ∈ L := Ideal.mul_mem_left _ _ ha
    have h2 : mk x * mk y - mk β * mk x ∈ Mideal := by
      rw [← map_mul, ← map_mul, ← map_sub, mem_Mideal_mk, alpha_sub, alpha_mul, alpha_mul, hαβ,
        mul_comm, sub_self]
    have h3 := L.add_mem (hle h2) h1
    rwa [sub_add_cancel] at h3

end

section

open Complex R_154 GaussApprox

/-- **`M = T = (0, N)` is not a finitely generated left ideal of `RING_000154`.**

If it were, it would be principal (`isPrincipal_of_fg_le_Mideal`, since the principal left ideals
inside `M` form a chain), say `M = R·(0, v)`.  Pick `n` with `(2−i)ⁿ v ∈ V₁`
(`GaussApprox.exists_pow_mul_mem_V₁`).  Then `(0, (2−i)^{-(n+1)}) ∈ M` would be `(β̄, 0)·(0, v)`
modulo `V₁`, i.e. `β v − (2−i)^{-(n+1)} ∈ V₁` for some `β ∈ V`; multiplying through by `(2−i)^n`
exhibits `1/(2−i)` as an element of `V₁`, which it is not (`invPi_154_notMem_V₁`).

This is the ideal Puninski calls `T`.  The non-finitely-generated object in this ring is
`N = ℚ(i)/V₁ = ⋃ₙ (2−i)^{-n}V₁/V₁`; Puninski's Lemma 7.2(5) names the one-step piece
`(1/(2−i))V₁/V₁ ≅ 𝔽₅` instead, which is cyclic, so his non-coherence argument fails. -/
theorem R_154.Mideal_not_fg : ¬ (Mideal : Ideal R_154).FG := by
  intro hfg
  obtain ⟨z, hz⟩ := (isPrincipal_of_fg_le_Mideal hfg le_rfl).principal
  obtain ⟨y, rfl⟩ := mk_surjective z
  have hyM : mk y ∈ Mideal := by
    rw [hz]; exact Ideal.mem_span_singleton_self _
  have hαy : alpha y = 0 := mem_Mideal_mk.mp hyM
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_V₁ (vee_mem y)
  have hπ0 : piC ≠ 0 := piGauss_ne_zero_C
  have hπV₁ : piC ∈ V₁ := (gaussInt_mem_Vcap piGauss).1
  have hπGR : piC ∈ GaussRat := Vcap_le_GaussRat (gaussInt_mem_Vcap piGauss)
  have hpowGR : piC ^ (n + 1) ∈ GaussRat := Subring.pow_mem _ hπGR _
  have hpow0 : piC ^ (n + 1) ≠ 0 := pow_ne_zero _ hπ0
  have hinvGR : (piC ^ (n + 1))⁻¹ ∈ GaussRat := inv_mem_GaussRat hpowGR hpow0
  set w : R_154Sub := ⟨elem 0 (piC ^ (n + 1))⁻¹, elem_mem (Subring.zero_mem _) hinvGR⟩ with hwdef
  have hwM : mk w ∈ Mideal := mem_Mideal_mk.mpr (elem_apply_11 _ _)
  rw [hz] at hwM
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hwM
  obtain ⟨x, rfl⟩ := mk_surjective r
  rw [← map_mul] at hr
  obtain ⟨-, hv⟩ := mk_eq_mk_iff.mp hr
  set β : ℂ := (starRingEnd ℂ) (alpha x) with hβdef
  have hβ : β ∈ Vcap := conj_mem_Vcap (alpha_mem x)
  have hu : β * vee y - (piC ^ (n + 1))⁻¹ ∈ V₁ := by
    have hvxy : vee (x * y) = β * vee y := by
      rw [vee_mul, hαy, mul_zero, add_zero]
    have hvw : vee w = (piC ^ (n + 1))⁻¹ := elem_apply_01 _ _
    rwa [hvxy, hvw] at hv
  have key : invPi_154
      = β * (piC ^ n * vee y) - piC ^ n * (β * vee y - (piC ^ (n + 1))⁻¹) := by
    rw [invPi_154]
    field_simp
    ring
  refine invPi_154_notMem_V₁ ?_
  rw [key]
  exact Subring.sub_mem _ (Subring.mul_mem _ (Vcap_le_V₁ hβ) hn)
    (Subring.mul_mem _ (Subring.pow_mem _ hπV₁ _) hu)

/-! ### `RING_000154` is coherent

The ring is **coherent on both sides**, contrary to Puninski, *Projective modules over the
endomorphism ring of a biuniform module*, J. Pure Appl. Algebra **188** (2004), Lemma 7.2(5)
(see `R_154.Mideal_not_fg` for where that argument goes wrong).

The recipe is the usual one (`coherent_of_isBezout_of_fg_annihilator`): the ring is Bézout
(`P_67_left_R_154`), so it suffices that every element has a finitely generated left annihilator,
and here every one of them is *principal*:

* if `α(g) ≠ 0` then `l(g) = R·(0, α(g)⁻¹)` — the equation `(β,v)(α,u) = 0` forces `β = 0` and
  `vα ∈ V₁`, i.e. `v ∈ α⁻¹V₁`, and `α⁻¹V₁/V₁` is the cyclic `V`-module generated by `α⁻¹`
  (density of `ℤ[i]` in `V₁` again);
* if `α(g) = 0`, write `g = (0, a)` with `a·q = p` in `ℤ[i]`, `q ≠ 0`.  Then `(q̄, 0)·g = (0, qa)
  = (0, p) = 0`, so `l(g)` contains an element with nonzero `α`-part, hence contains `M`, hence is
  principal (its `α`-image is an ideal of the **PID** `V = V₁ ∩ V₂`).

Since `V` is a principal ideal ring (`isPrincipalIdealRing_Vcap`), the "contains `M`" half needs no
finite generation hypothesis at all: **every** left ideal of `R_154` not contained in `M` is
principal. -/

/-- Strengthening of `isPrincipal_of_fg_not_le_Mideal`: no finiteness hypothesis is needed, because
`V` is a principal ideal ring. -/
theorem isPrincipal_of_not_le_Mideal {I : Ideal R_154} (hnle : ¬ I ≤ Mideal) :
    Submodule.IsPrincipal I := by
  classical
  have : RingHomSurjective (alphaHom) := ⟨alphaHom_surjective⟩
  obtain ⟨z₀, hz₀I, hz₀M⟩ := Set.not_subset.mp hnle
  obtain ⟨x₀, rfl⟩ := mk_surjective z₀
  have hα₀ : alpha x₀ ≠ 0 := fun hc => hz₀M (mem_Mideal_mk.mpr hc)
  have hMI : Mideal ≤ I := Mideal_le_of_alpha_ne hz₀I hα₀
  obtain ⟨γ, hγ⟩ := (IsPrincipalIdealRing.principal (Ideal.map alphaHom I)).principal
  have hγmem : γ ∈ Ideal.map alphaHom I := by
    rw [hγ]; exact Ideal.mem_span_singleton_self _
  obtain ⟨w, hwI, hw⟩ := (Ideal.mem_map_iff_of_surjective alphaHom alphaHom_surjective).mp hγmem
  have hγ0 : γ ≠ 0 := by
    intro hc
    have h1 : alphaHom (mk x₀) ∈ Ideal.map alphaHom I := Ideal.mem_map_of_mem _ hz₀I
    rw [hγ] at h1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h1
    have h2 : alphaHom (mk x₀) = 0 := by rw [← hb, hc, mul_zero]
    rw [alphaHom_mk] at h2
    exact hα₀ (by simpa using congrArg Subtype.val h2)
  obtain ⟨y, rfl⟩ := mk_surjective w
  have hαy : alpha y ≠ 0 := by
    intro hc
    refine hγ0 ?_
    rw [← hw, alphaHom_mk]
    exact Subtype.ext hc
  refine ⟨⟨mk y, le_antisymm (fun z hz => ?_) ?_⟩⟩
  · have hmem : alphaHom z ∈ Ideal.map alphaHom I := Ideal.mem_map_of_mem _ hz
    rw [hγ] at hmem
    obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp hmem
    have hdiff : z - diag β * mk y ∈ Mideal := by
      rw [Mideal, RingHom.mem_ker, map_sub, map_mul, alphaHom_diag, hw, hβ, sub_self]
    have hMspan : Mideal ≤ Ideal.span ({mk y} : Set R_154) :=
      Mideal_le_of_alpha_ne (Ideal.mem_span_singleton_self _) hαy
    rw [show z = (z - diag β * mk y) + diag β * mk y by abel]
    exact Submodule.add_mem _ (hMspan hdiff)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hwI

/-- The left annihilator of an element with nonzero `α`-part is `R·(0, α⁻¹)`. -/
theorem leftAnnihilator_eq_of_alpha_ne {x : R_154Sub} (hα : alpha x ≠ 0) :
    leftAnnihilator ({mk x} : Set R_154)
      = Ideal.span ({mk ⟨elem 0 (alpha x)⁻¹,
          elem_mem (Subring.zero_mem _)
            (inv_mem_GaussRat (Vcap_le_GaussRat (alpha_mem x)) hα)⟩} : Set R_154) := by
  set u : R_154Sub := ⟨elem 0 (alpha x)⁻¹,
    elem_mem (Subring.zero_mem _) (inv_mem_GaussRat (Vcap_le_GaussRat (alpha_mem x)) hα)⟩ with hu
  have hαu : alpha u = 0 := elem_apply_11 _ _
  have hvu : vee u = (alpha x)⁻¹ := elem_apply_01 _ _
  refine le_antisymm (fun w hw => ?_) ?_
  · obtain ⟨y, rfl⟩ := mk_surjective w
    rw [mem_leftAnnihilator_singleton, ← map_mul, mk_eq_zero_iff, alpha_mul, vee_mul] at hw
    obtain ⟨h1, h2⟩ := hw
    have hαy : alpha y = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hα
    rw [hαy, map_zero, zero_mul, zero_add] at h2
    refine mem_span_of_div_mem_V₁ hαu hαy ?_ ?_
    · rw [hvu]; exact inv_ne_zero hα
    · rw [hvu, inv_inv]; exact h2
  · rw [Ideal.span_singleton_le_iff_mem, mem_leftAnnihilator_singleton, ← map_mul, mk_eq_zero_iff,
      alpha_mul, vee_mul, hαu, hvu]
    refine ⟨by rw [zero_mul], ?_⟩
    rw [map_zero, zero_mul, zero_add, inv_mul_cancel₀ hα]
    exact Subring.one_mem _

/-- Every element of `RING_000154` has a **principal** left annihilator. -/
theorem fg_leftAnnihilator_R_154 (g : R_154) : (leftAnnihilator ({g} : Set R_154)).FG := by
  obtain ⟨x, rfl⟩ := mk_surjective g
  by_cases hα : alpha x = 0
  · -- `l(g)` contains an element with nonzero `α`-part, so it contains `M` and is principal
    obtain ⟨p, q, hq, hpq⟩ := vee_mem x
    have hq0 : ((q : GaussianInt) : ℂ) ≠ 0 := fun h =>
      hq (GaussianInt.toComplex_eq_zero.mp h)
    set y : R_154Sub := ⟨elem ((star q : GaussianInt) : ℂ) 0,
      elem_mem (gaussInt_mem_Vcap (star q)) (Subring.zero_mem _)⟩ with hy
    have hαy : alpha y = ((star q : GaussianInt) : ℂ) := elem_apply_11 _ _
    have hvy : vee y = 0 := elem_apply_01 _ _
    have hmem : mk y ∈ leftAnnihilator ({mk x} : Set R_154) := by
      rw [mem_leftAnnihilator_singleton, ← map_mul, mk_eq_zero_iff, alpha_mul, vee_mul, hαy, hvy,
        hα]
      refine ⟨by rw [mul_zero], ?_⟩
      rw [zero_mul, add_zero, GaussianInt.toComplex_star, Complex.conj_conj, mul_comm, hpq]
      exact gaussInt_mem_gaussLoc prime_piGauss p
    have hnle : ¬ leftAnnihilator ({mk x} : Set R_154) ≤ Mideal := by
      intro hle
      have := mem_Mideal_mk.mp (hle hmem)
      rw [hαy] at this
      exact hq0 (by simpa using congrArg (starRingEnd ℂ) this)
    obtain ⟨z, hz⟩ := (isPrincipal_of_not_le_Mideal hnle).principal
    exact ⟨{z}, by rw [hz]; simp⟩
  · rw [leftAnnihilator_eq_of_alpha_ne hα]
    exact Submodule.fg_span_singleton _

/-- **`PROP_000087` (coherent) holds for `RING_000154`.** -/
@[dart_ring_property]
theorem P_87_left_R_154 : P_87.left R_154 := by
  have : IsBezout R_154 := P_67_left_R_154
  exact coherent_of_isBezout_of_fg_annihilator (R := R_154) fg_leftAnnihilator_R_154
@[dart_ring_property]
theorem P_87_right_R_154 : P_87.right R_154 := R_154.left_iff_right.mp P_87_left_R_154

end

section

open R_154

/-- **`RING_000154` has essential left socle** (`PROP_000101`): `S = R·(0, 1/(2−i))` is a minimal
left ideal, and every nonzero left ideal meets it (left ideals inside `M` form a chain, and the
others contain `M ⊇ S`). -/
@[dart_ring_property]
theorem P_101_left_R_154 : P_101.left R_154 := fun K hK =>
  fun h => socleIdeal_inf_ne_bot hK (le_bot_iff.mp (h ▸ inf_le_inf_right K
    (le_socle_of_isAtom isAtom_socleIdeal)))

end

section

open R_154

namespace R_154

instance : Countable GaussianInt :=
  Countable.of_equiv (ℤ × ℤ) ⟨fun p => ⟨p.1, p.2⟩, fun x => (x.re, x.im), fun _ => rfl,
    fun _ => rfl⟩

/-- `ℚ(i)` is a countable subset of `ℂ`: every element is a quotient of two Gaussian integers. -/
theorem countable_GaussRat : ((GaussRat : Subring ℂ) : Set ℂ).Countable := by
  refine Set.Countable.mono ?_ (Set.countable_range
    (fun p : GaussianInt × GaussianInt => (p.1 : ℂ) / (p.2 : ℂ)))
  rintro z ⟨a, b, hb, hz⟩
  refine ⟨(a, b), ?_⟩
  have hb' : (b : ℂ) ≠ 0 := fun h => hb (GaussianInt.toComplex_eq_zero.mp h)
  simp only
  rw [← hz, mul_div_cancel_right₀ _ hb']

end R_154

/-- `RING_000154` is countable (`PROP_000149`): its elements are pairs `(α, x)` with `α ∈ V ⊆ ℚ(i)`
and `x ∈ ℚ(i)/V₁`; concretely, `R_154Sub` embeds into `ℚ(i) × ℚ(i)` by `(alpha, vee)` and `R_154`
is a quotient of `R_154Sub`. -/
@[dart_ring_property]
theorem P_149_R_154 : P_149 R_154 := by
  have hS : Countable ↥(((GaussRat : Subring ℂ) : Set ℂ) ×ˢ ((GaussRat : Subring ℂ) : Set ℂ)) :=
    (R_154.countable_GaussRat.prod R_154.countable_GaussRat).to_subtype
  let g : R_154Sub → ↥(((GaussRat : Subring ℂ) : Set ℂ) ×ˢ ((GaussRat : Subring ℂ) : Set ℂ)) := fun x =>
    ⟨(alpha x, vee x), Vcap_le_GaussRat (alpha_mem x), vee_mem x⟩
  have hg : Function.Injective g := fun x y hxy => by
    have := congrArg Subtype.val hxy
    exact ext_coords (congrArg Prod.fst this) (congrArg Prod.snd this)
  have : Countable R_154Sub := hg.countable
  exact mk_surjective.countable

end

section

open R_154

/-- **`RING_000154` is not left semi-Noetherian** (`PROP_000176`): the left ideal
`M = {(0, v)}` has no maximal sub-left-ideal.  The left ideals inside `M` form a chain
(`le_or_le_of_le_Mideal`) and `M` is not finitely generated (`Mideal_not_fg`).  Given `L < M`, pick
`y ∈ M ∖ L`; then `L ≤ Ry < M`, and any `z ∈ M ∖ Ry` gives `L < Rz < M`. -/
@[dart_ring_property]
theorem not_P_176_left_R_154 : ¬ P_176.left R_154 := by
  intro h
  obtain ⟨L, hLM, hLne, hmax⟩ := h Mideal Mideal_ne_bot
  obtain ⟨y, hyM, hyL⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hLM hLne)
  have hyle : Ideal.span {y} ≤ Mideal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hyM)
  have hspan_ne : ∀ w : R_154, Ideal.span {w} ≠ Mideal := fun w hw =>
    Mideal_not_fg ⟨{w}, by rw [Finset.coe_singleton, hw]⟩
  obtain ⟨z, hzM, hzy⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hyle (hspan_ne y))
  have hzle : Ideal.span {z} ≤ Mideal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzM)
  have hyz : Ideal.span {y} ≤ Ideal.span {z} := by
    rcases le_or_le_of_le_Mideal hyle hzle with h1 | h1
    · exact h1
    · exact absurd (h1 (Ideal.mem_span_singleton_self z)) hzy
  have hLy : L ≤ Ideal.span {y} := by
    rcases le_or_le_of_le_Mideal hLM hyle with h1 | h1
    · exact h1
    · exact absurd (h1 (Ideal.mem_span_singleton_self y)) hyL
  rcases hmax (Ideal.span {z}) (hLy.trans hyz) hzle with h1 | h1
  · exact hyL (h1 ▸ hyz (Ideal.mem_span_singleton_self y))
  · exact hspan_ne z h1

end

end DartLean
