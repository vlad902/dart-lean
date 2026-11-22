module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import DartLean.Slop.Annihilators.AWStar
public import DartLean.Slop.Annihilators.AWStarRing

@[expose] public section

/-! # Every von Neumann algebra is an AW\*-algebra

Kaplansky, *Projections in Banach algebras* (1951), p. 236 remarks that every W\*-algebra
satisfies (A) and (B).  We prove this for Mathlib's concrete `VonNeumannAlgebra H` (`M = M''`)
without polar decomposition or a Borel functional calculus:

* `VNA.commute_starProjection_of_invariant`: `y K ⊆ K`, `y* K ⊆ K` ⇒ `y` commutes with `P_K`;
  hence `VNA.starProjection_kerSub_mem`: the projection onto a common kernel `⋂_{t ∈ T} ker t`,
  `T ⊆ M`, lies in `M` (Baer property).
* (A) `VNA.exists_isProjLUB`: any family of projections has LUB `1 − P_{⋂ ker p}`.
* `VNA.specProj a t := 1 − P_{ker (a − t)⁺}` (CFC `posPart`), an abstract spectral family
  (`VNA.SpectralFamily`: `(a − t) q_t ≥ 0`, `(a − t)(1 − q_t) ≤ 0`, commuting), which commutes with
  everything commuting with `a`, `a*` (`VNA.commute_specProj`).
* `VNA.SpectralFamily.approx`: pure C\*-order argument — a self-adjoint `a` is within `ε` of
  `∑ t_k (q_{t_k} − q_{t_{k+1}})`.
* (B) `VNA.genByProj`; `VNA.isAWStarAlgebra`.
* Factor facts: `VNA.exists_mul_mul_ne_zero` (`g M f ≠ 0`), `VNA.minimal_of_isAbelianProjection`,
  and with a trace `VNA.trace_le_of_isAbelianProjection` / `VNA.not_isAbelianProjection_of_trace`
  (using `Kaplansky.mul_mem_span_of_minimal` from `AWStarRing.lean`).
-/

namespace DartLean.VNA

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance (M : VonNeumannAlgebra H) : IsClosed (M : Set (H →L[ℂ] H)) := by
  rw [← M.centralizer_centralizer]; exact Set.isClosed_centralizer _

instance : SMulMemClass (VonNeumannAlgebra H) ℂ (H →L[ℂ] H) where
  smul_mem {s} c _ hx := s.toStarSubalgebra.smul_mem hx c

section Order

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A non-negative element times a commuting projection is non-negative. -/
theorem nonneg_mul_proj {x p : A} (hx : 0 ≤ x) (hp : IsStarProjection p) (hxp : Commute x p) :
    0 ≤ x * p := by
  have h := star_left_conjugate_nonneg hx p
  rwa [hp.isSelfAdjoint.star_eq, hxp.symm.eq, mul_assoc, hp.isIdempotentElem.eq] at h

theorem mul_proj_nonpos {x p : A} (hx : x ≤ 0) (hp : IsStarProjection p) (hxp : Commute x p) :
    x * p ≤ 0 := by
  have := nonneg_mul_proj (neg_nonneg.2 hx) hp hxp.neg_left
  rwa [neg_mul, neg_nonneg] at this

/-- A projection `y` with `r • y ≤ 0` for some `r > 0` is zero. -/
theorem proj_eq_zero_of_smul_nonpos {y : A} (hy : IsStarProjection y) {r : ℝ} (hr : 0 < r)
    (h : r • y ≤ 0) : y = 0 := by
  have hy0 : 0 ≤ y := by
    have := star_mul_self_nonneg y
    rwa [hy.isSelfAdjoint.star_eq, hy.isIdempotentElem.eq] at this
  have : r • y = 0 := le_antisymm h (smul_nonneg hr.le hy0)
  exact (smul_eq_zero.1 this).resolve_left hr.ne'

/-- An abstract **spectral family** for `a`: commuting projections `q t` (commuting with `a`) with
`(a − t) q_t ≥ 0` and `(a − t)(1 − q_t) ≤ 0`.  (Think `q_t = 1_{(t,∞)}(a)`.) -/
structure SpectralFamily (a : A) (q : ℝ → A) : Prop where
  proj : ∀ t, IsStarProjection (q t)
  comm : ∀ s t, Commute (q s) (q t)
  comm_a : ∀ t, Commute a (q t)
  pos : ∀ t, 0 ≤ (a - algebraMap ℝ A t) * q t
  neg : ∀ t, (a - algebraMap ℝ A t) * (1 - q t) ≤ 0

namespace SpectralFamily

variable {a : A} {q : ℝ → A} (hq : SpectralFamily a q)
include hq

omit [StarOrderedRing A] in
theorem comm_sub (s t : ℝ) : Commute (a - algebraMap ℝ A s) (q t) :=
  (hq.comm_a t).sub_left (Algebra.commute_algebraMap_left s _)

omit [StarOrderedRing A] in
theorem comm_sub_one_sub (s t : ℝ) : Commute (a - algebraMap ℝ A s) (1 - q t) :=
  (Commute.one_right _).sub_right (hq.comm_sub s t)

theorem mul_eq_right {s t : ℝ} (hst : s < t) : q s * q t = q t := by
  have hy : IsStarProjection ((1 - q s) * q t) :=
    (hq.proj s).one_sub.mul (hq.proj t) ((Commute.one_left _).sub_left (hq.comm s t))
  have h1 : (a - algebraMap ℝ A s) * (1 - q s) * q t ≤ 0 :=
    mul_proj_nonpos (hq.neg s) (hq.proj t) ((hq.comm_sub s t).mul_left
      ((Commute.one_left _).sub_left (hq.comm s t)))
  have h2 : 0 ≤ (a - algebraMap ℝ A t) * q t * (1 - q s) :=
    nonneg_mul_proj (hq.pos t) (hq.proj s).one_sub ((hq.comm_sub_one_sub t s).mul_left
      ((Commute.one_right _).sub_right (hq.comm t s)))
  have c : q t * (1 - q s) = (1 - q s) * q t :=
    ((Commute.one_right _).sub_right (hq.comm t s)).eq
  have key : (t - s) • ((1 - q s) * q t) =
      (a - algebraMap ℝ A s) * (1 - q s) * q t - (a - algebraMap ℝ A t) * q t * (1 - q s) := by
    rw [mul_assoc, mul_assoc, c, ← sub_mul, Algebra.smul_def, map_sub]
    congr 1; abel
  have := proj_eq_zero_of_smul_nonpos hy (sub_pos.2 hst)
    (key ▸ sub_nonpos.2 (h1.trans h2))
  rw [sub_mul, one_mul, sub_eq_zero] at this
  exact this.symm

theorem eq_one {s t : ℝ} (hs : algebraMap ℝ A s ≤ a) (hts : t < s) : q t = 1 := by
  have h1 : 0 ≤ (a - algebraMap ℝ A s) * (1 - q t) :=
    nonneg_mul_proj (sub_nonneg.2 hs) (hq.proj t).one_sub (hq.comm_sub_one_sub s t)
  have key : (s - t) • (1 - q t) =
      (a - algebraMap ℝ A t) * (1 - q t) - (a - algebraMap ℝ A s) * (1 - q t) := by
    rw [← sub_mul, Algebra.smul_def, map_sub]; congr 1; abel
  have := proj_eq_zero_of_smul_nonpos (hq.proj t).one_sub (sub_pos.2 hts)
    (key ▸ sub_nonpos.2 ((hq.neg t).trans h1))
  exact (sub_eq_zero.1 this).symm

theorem eq_zero {s t : ℝ} (hs : a ≤ algebraMap ℝ A s) (hst : s < t) : q t = 0 := by
  have h1 : (a - algebraMap ℝ A s) * q t ≤ 0 :=
    mul_proj_nonpos (sub_nonpos.2 hs) (hq.proj t) (hq.comm_sub s t)
  have key : (t - s) • q t = (a - algebraMap ℝ A s) * q t - (a - algebraMap ℝ A t) * q t := by
    rw [← sub_mul, Algebra.smul_def, map_sub]; congr 1; abel
  exact proj_eq_zero_of_smul_nonpos (hq.proj t) (sub_pos.2 hst)
    (key ▸ sub_nonpos.2 (h1.trans (hq.pos t)))

/-- **Approximation by spectral sums.**  A self-adjoint `a` is within `ε` of a finite real
combination of differences of its spectral projections. -/
theorem approx (hsa : IsSelfAdjoint a) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (t : ℕ → ℝ),
      ‖a - ∑ k ∈ Finset.range n, t k • (q (t k) - q (t (k + 1)))‖ ≤ ε := by
  set N := ‖a‖
  set t : ℕ → ℝ := fun k => -N - ε + k * ε with ht_def
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N < t n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * N + ε) / ε)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hε] at hn
    simp only [t]; linarith
  have ht : ∀ k, t (k + 1) = t k + ε := fun k => by simp only [t]; push_cast; ring
  have ht0 : t 0 < -N := by simp only [t]; push_cast; linarith
  clear_value t
  refine ⟨n, t, ?_⟩
  have hQ0 : q (t 0) = 1 :=
    hq.eq_one (s := -N) (by rw [map_neg]; exact IsSelfAdjoint.neg_algebraMap_norm_le_self a hsa)
      ht0
  have hQn : q (t n) = 0 := hq.eq_zero (IsSelfAdjoint.le_algebraMap_norm_self a hsa) hn
  have anti : ∀ k, q (t k) * q (t (k + 1)) = q (t (k + 1)) := fun k =>
    hq.mul_eq_right (by rw [ht]; linarith)
  have he1 : ∀ k, q (t k) - q (t (k + 1)) = q (t k) * (1 - q (t (k + 1))) := fun k => by
    rw [mul_sub, mul_one, anti]
  have he2 : ∀ k, q (t k) - q (t (k + 1)) = (1 - q (t (k + 1))) * q (t k) := fun k => by
    rw [sub_mul, one_mul, (hq.comm _ _).eq, anti]
  have hy0 : ∀ k, 0 ≤ (a - algebraMap ℝ A (t k)) * (q (t k) - q (t (k + 1))) := fun k => by
    rw [he1, ← mul_assoc]
    exact nonneg_mul_proj (hq.pos _) (hq.proj _).one_sub ((hq.comm_sub_one_sub _ _).mul_left
      ((Commute.one_right _).sub_right (hq.comm _ _)))
  have hy1 : ∀ k, (a - algebraMap ℝ A (t k)) * (q (t k) - q (t (k + 1))) ≤
      ε • (q (t k) - q (t (k + 1))) := fun k => by
    have h : ε • (q (t k) - q (t (k + 1))) - (a - algebraMap ℝ A (t k)) *
        (q (t k) - q (t (k + 1))) =
        -((a - algebraMap ℝ A (t (k + 1))) * (1 - q (t (k + 1))) * q (t k)) := by
      rw [mul_assoc, ← he2, ht, Algebra.smul_def, ← sub_mul, ← neg_mul, map_add]
      congr 1; abel
    refine sub_nonneg.1 (h ▸ neg_nonneg.2 (mul_proj_nonpos (hq.neg _) (hq.proj _) ?_))
    exact (hq.comm_sub _ _).mul_left ((Commute.one_left _).sub_left (hq.comm _ _))
  have hsum : a - ∑ k ∈ Finset.range n, t k • (q (t k) - q (t (k + 1))) =
      ∑ k ∈ Finset.range n, (a - algebraMap ℝ A (t k)) * (q (t k) - q (t (k + 1))) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub', hQ0, hQn,
      sub_zero, mul_one, Algebra.smul_def]
  have hsum2 : ∑ k ∈ Finset.range n, ε • (q (t k) - q (t (k + 1))) = algebraMap ℝ A ε := by
    rw [← Finset.smul_sum, Finset.sum_range_sub', hQ0, hQn, sub_zero, Algebra.algebraMap_eq_smul_one]
  have h0 : 0 ≤ a - ∑ k ∈ Finset.range n, t k • (q (t k) - q (t (k + 1))) :=
    hsum ▸ Finset.sum_nonneg fun k _ => hy0 k
  refine (CStarAlgebra.norm_le_iff_le_algebraMap _ hε.le h0).2 ?_
  rw [hsum, ← hsum2]
  exact Finset.sum_le_sum fun k _ => hy1 k

end SpectralFamily

end Order

section Hilbert

/-- If `y` and `y*` both leave the closed subspace `K` invariant, then `y` commutes with the
orthogonal projection onto `K`. -/
theorem commute_starProjection_of_invariant (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {y : H →L[ℂ] H} (h1 : ∀ x ∈ K, y x ∈ K) (h2 : ∀ x ∈ K, star y x ∈ K) :
    Commute y K.starProjection := by
  have hP : star K.starProjection = K.starProjection := (isSelfAdjoint_starProjection K).star_eq
  have e : ∀ z : H →L[ℂ] H, (∀ x ∈ K, z x ∈ K) →
      K.starProjection * z * K.starProjection = z * K.starProjection := fun z hz => by
    ext v
    simp only [mul_apply_eq_comp]
    exact K.starProjection_eq_self_iff.2 (hz _ (K.starProjection_apply_mem v))
  have e3 : K.starProjection * y * K.starProjection = K.starProjection * y := by
    simpa [star_mul, hP, mul_assoc] using congr(star $(e (star y) h2))
  exact (e y h1).symm.trans e3

/-- The common kernel of a set of operators. -/
def kerSub (T : Set (H →L[ℂ] H)) : Submodule ℂ H where
  carrier := {x | ∀ t ∈ T, t x = 0}
  add_mem' hx hy t ht := by simp [hx t ht, hy t ht]
  zero_mem' t _ := map_zero t
  smul_mem' c x hx t ht := by simp [hx t ht]

omit [CompleteSpace H] in
theorem mem_kerSub {T : Set (H →L[ℂ] H)} {x : H} : x ∈ kerSub T ↔ ∀ t ∈ T, t x = 0 := Iff.rfl

omit [CompleteSpace H] in
theorem isClosed_kerSub (T : Set (H →L[ℂ] H)) : IsClosed (kerSub T : Set H) := by
  have : (kerSub T : Set H) = ⋂ t ∈ T, {x | t x = 0} := by ext; simp [mem_kerSub]
  rw [this]
  exact isClosed_biInter fun t _ => isClosed_eq t.continuous continuous_const

instance (T : Set (H →L[ℂ] H)) : (kerSub T).HasOrthogonalProjection :=
  haveI : CompleteSpace (kerSub T) := (isClosed_kerSub T).completeSpace_coe
  inferInstance

/-- An operator commuting (together with its adjoint) with all of `T` commutes with the projection
onto the common kernel of `T`. -/
theorem commute_starProjection_kerSub {T : Set (H →L[ℂ] H)} {y : H →L[ℂ] H}
    (h1 : ∀ t ∈ T, Commute t y) (h2 : ∀ t ∈ T, Commute t (star y)) :
    Commute y (kerSub T).starProjection :=
  commute_starProjection_of_invariant _
    (fun x hx t ht => by rw [← mul_apply_eq_comp, (h1 t ht).eq, mul_apply_eq_comp, hx t ht, map_zero])
    (fun x hx t ht => by rw [← mul_apply_eq_comp, (h2 t ht).eq, mul_apply_eq_comp, hx t ht, map_zero])

theorem mem_of_commute_commutant (M : VonNeumannAlgebra H) {p : H →L[ℂ] H}
    (h : ∀ y ∈ M.commutant, Commute y p) : p ∈ M := by
  rw [← SetLike.mem_coe, ← M.centralizer_centralizer, Set.mem_centralizer_iff]
  intro y hy
  exact (h y (by rwa [← SetLike.mem_coe, M.coe_commutant])).eq

/-- **Baer property.**  The projection onto the common kernel of a subset of a von Neumann
algebra lies in the algebra. -/
theorem starProjection_kerSub_mem (M : VonNeumannAlgebra H) {T : Set (H →L[ℂ] H)}
    (hT : T ⊆ M) : (kerSub T).starProjection ∈ M :=
  mem_of_commute_commutant M fun _ hy => commute_starProjection_kerSub
    (fun t ht => (VonNeumannAlgebra.mem_commutant_iff.1 hy t (hT ht)))
    (fun t ht => (VonNeumannAlgebra.mem_commutant_iff.1 (star_mem hy) t (hT ht)))

/-- The spectral projection `1_{(t, ∞)}(a)`, realised without a Borel calculus as the
projection onto `(ker (a − t)⁺)ᗮ`. -/
noncomputable def specProj (a : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  1 - (kerSub {(a - algebraMap ℝ (H →L[ℂ] H) t)⁺}).starProjection

theorem isStarProjection_specProj (a : H →L[ℂ] H) (t : ℝ) : IsStarProjection (specProj a t) :=
  isStarProjection_starProjection.one_sub

/-- `specProj a t` commutes with everything that commutes with `a` and `a*`. -/
theorem commute_specProj {a y : H →L[ℂ] H} (h1 : Commute a y) (h2 : Commute a (star y))
    (t : ℝ) : Commute y (specProj a t) := by
  have k : ∀ z, Commute a z → Commute (a - algebraMap ℝ (H →L[ℂ] H) t)⁺ z := fun z hz => by
    rw [CFC.posPart_def]
    exact Commute.cfcₙ_real (hz.sub_left (Algebra.commute_algebraMap_left _ _)) _
  have := commute_starProjection_kerSub (T := {(a - algebraMap ℝ (H →L[ℂ] H) t)⁺})
    (by rintro _ rfl; exact k y h1) (by rintro _ rfl; exact k _ h2)
  exact (Commute.one_right y).sub_right this

private theorem specProj_aux {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) (t : ℝ) :
    (a - algebraMap ℝ (H →L[ℂ] H) t) * specProj a t = (a - algebraMap ℝ (H →L[ℂ] H) t)⁺ ∧
    (a - algebraMap ℝ (H →L[ℂ] H) t) * (1 - specProj a t) =
      -(a - algebraMap ℝ (H →L[ℂ] H) t)⁻ := by
  set b := a - algebraMap ℝ (H →L[ℂ] H) t
  have hb : IsSelfAdjoint b := ha.sub (IsSelfAdjoint.algebraMap _ (.all t))
  set P := (kerSub {b⁺}).starProjection
  have h1 : b⁺ * P = 0 := by
    ext v
    exact mem_kerSub.1 ((kerSub {b⁺}).starProjection_apply_mem v) _ rfl
  have h2 : P * b⁻ = b⁻ := by
    ext v
    refine (kerSub {b⁺}).starProjection_eq_self_iff.2 ?_
    rintro _ rfl
    have := congr($(CFC.posPart_mul_negPart b) v)
    rw [mul_apply_eq_comp, zero_apply] at this
    exact this
  have h3 : b⁻ * P = b⁻ := by
    have hn : IsSelfAdjoint b⁻ := (CFC.negPart_nonneg b).isSelfAdjoint
    have hP : star P = P := (isSelfAdjoint_starProjection (kerSub {b⁺})).star_eq
    have := congr(star $h2)
    rwa [star_mul, hn.star_eq, hP] at this
  have hpn : b⁺ - b⁻ = b := CFC.posPart_sub_negPart b hb
  have hbP : b * P = -b⁻ := by
    rw [show b * P = (b⁺ - b⁻) * P by rw [hpn], sub_mul, h1, h3, zero_sub]
  constructor
  · change b * (1 - P) = b⁺
    rw [mul_sub, mul_one, hbP, sub_neg_eq_add]
    exact (sub_eq_iff_eq_add.1 hpn).symm
  · change b * (1 - (1 - P)) = -b⁻
    rw [sub_sub_cancel, hbP]

theorem specProj_spectralFamily {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) :
    SpectralFamily a (specProj a) := by
  have hc : ∀ t, Commute a (specProj a t) := fun t =>
    commute_specProj (Commute.refl a) (by rw [ha.star_eq]) t
  refine ⟨isStarProjection_specProj a, fun s t => ?_, hc, fun t => ?_, fun t => ?_⟩
  · have := (isStarProjection_specProj a s).isSelfAdjoint.star_eq
    exact commute_specProj (hc s) (by rw [this]; exact hc s) t
  · rw [(specProj_aux ha t).1]; exact CFC.posPart_nonneg _
  · rw [(specProj_aux ha t).2, neg_nonpos]; exact CFC.negPart_nonneg _

theorem specProj_mem (M : VonNeumannAlgebra H) {a : H →L[ℂ] H} (ha : a ∈ M) (t : ℝ) :
    specProj a t ∈ M :=
  mem_of_commute_commutant M fun _ hy => commute_specProj
    (VonNeumannAlgebra.mem_commutant_iff.1 hy a ha)
    (VonNeumannAlgebra.mem_commutant_iff.1 (star_mem hy) a ha) t

end Hilbert

section MaxComm

open Kaplansky

variable {S : Type*} [CStarAlgebra S]

/-- A self-adjoint element commuting with a maximal commutative self-adjoint subalgebra lies in
it. -/
theorem IsMaxCommutative.mem_of_commute {C : NonUnitalStarSubalgebra ℂ S}
    (hC : IsMaxCommutative C) {x : S} (hx : IsSelfAdjoint x) (h : ∀ c ∈ C, Commute x c) :
    x ∈ C := by
  classical
  have hn : ∀ c ∈ C, Commute c (star c) := fun c hc => hC.1 c hc _ (star_mem hc)
  let s : Set S := (C : Set S) ∪ {x}
  have hD : IsMulCommutative (NonUnitalStarAlgebra.adjoin ℂ s) := by
    refine NonUnitalStarAlgebra.isMulCommutative_adjoin ℂ ?_ ?_ ?_
    · rintro y (hy | rfl)
      · exact ⟨(hn y hy).symm⟩
      · exact hx.isStarNormal
    · rintro y (hy | rfl) z (hz | rfl) -
      · exact hC.1 y hy z hz
      · exact (h y hy).symm
      · exact h z hz
      · exact Commute.refl _
    · rintro y (hy | rfl) z (hz | rfl) -
      · exact hC.1 y hy _ (star_mem hz)
      · rw [hx.star_eq]; exact (h y hy).symm
      · exact h _ (star_mem hz)
      · rw [hx.star_eq]
  have hle : C ≤ NonUnitalStarAlgebra.adjoin ℂ s := fun c hc =>
    NonUnitalStarAlgebra.subset_adjoin ℂ s (Or.inl hc)
  exact hC.2 _ (fun a ha b hb => congrArg Subtype.val (hD.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)) hle
    (NonUnitalStarAlgebra.subset_adjoin ℂ s (Or.inr rfl))

/-- A maximal commutative self-adjoint subalgebra is closed. -/
theorem IsMaxCommutative.isClosed {C : NonUnitalStarSubalgebra ℂ S}
    (hC : IsMaxCommutative C) : IsClosed (C : Set S) := by
  have : IsMulCommutative C := .of_setLike_mul_comm fun a ha b hb => hC.1 a ha b hb
  have hD := NonUnitalStarSubalgebra.isMulCommutative_topologicalClosure C
  have h := hC.2 C.topologicalClosure
    (fun a ha b hb => congrArg Subtype.val (hD.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩))
    C.le_topologicalClosure
  have : (C : Set S) = C.topologicalClosure := le_antisymm C.le_topologicalClosure h
  rw [this]
  exact C.isClosed_topologicalClosure

end MaxComm

section AWStar

open Kaplansky
open scoped ComplexStarModule

variable (M : VonNeumannAlgebra H)

theorem isStarProjection_coe_iff {x : M} :
    IsStarProjection (x : H →L[ℂ] H) ↔ IsStarProjection x := by
  simp only [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint, Subtype.ext_iff,
    MulMemClass.coe_mul, StarMemClass.coe_star]

theorem projLE_coe_iff {f e : M} : ProjLE f e ↔ ProjLE (f : H →L[ℂ] H) (e : H →L[ℂ] H) := by
  simp only [ProjLE, Subtype.ext_iff, MulMemClass.coe_mul]

/-- **Kaplansky (A)** for a von Neumann algebra: any family of projections has a least upper
bound, `1 − P_K` with `K` the common kernel. -/
theorem exists_isProjLUB (P : Set M) (hP : ∀ p ∈ P, IsStarProjection p) :
    ∃ e, IsProjLUB P e := by
  set T : Set (H →L[ℂ] H) := Subtype.val '' P
  set PK := (kerSub T).starProjection
  have hPKs : star PK = PK := (isSelfAdjoint_starProjection _).star_eq
  have hmem : (1 : H →L[ℂ] H) - PK ∈ M :=
    sub_mem (one_mem _) (starProjection_kerSub_mem M (by rintro _ ⟨p, -, rfl⟩; exact p.property))
  refine ⟨⟨1 - PK, hmem⟩, (isStarProjection_coe_iff M).1 isStarProjection_starProjection.one_sub,
    fun p hp => ?_, fun e' he' hle => ?_⟩
  · have hps : star (p : H →L[ℂ] H) = p := ((isStarProjection_coe_iff M).2 (hP p hp)).isSelfAdjoint.star_eq
    have h1 : (p : H →L[ℂ] H) * PK = 0 := by
      ext v
      exact mem_kerSub.1 ((kerSub T).starProjection_apply_mem v) _ ⟨p, hp, rfl⟩
    have h2 : PK * (p : H →L[ℂ] H) = 0 := by
      simpa [star_mul, hps, hPKs] using congr(star $h1)
    rw [projLE_coe_iff]
    change (1 - PK) * (p : H →L[ℂ] H) = p
    rw [sub_mul, h2, one_mul, sub_zero]
  · have he's : star (e' : H →L[ℂ] H) = e' := ((isStarProjection_coe_iff M).2 he').isSelfAdjoint.star_eq
    have hK : ∀ v, ((1 : H →L[ℂ] H) - e') v ∈ kerSub T := by
      rintro v _ ⟨p, hp, rfl⟩
      have hps : star (p : H →L[ℂ] H) = p :=
        ((isStarProjection_coe_iff M).2 (hP p hp)).isSelfAdjoint.star_eq
      have h1 : (e' : H →L[ℂ] H) * p = p := (projLE_coe_iff M).1 (hle p hp)
      have h2 : (p : H →L[ℂ] H) * e' = p := by
        simpa [star_mul, hps, he's] using congr(star $h1)
      rw [← mul_apply_eq_comp, mul_sub, mul_one, h2, sub_self, zero_apply]
    have h3 : ((1 : H →L[ℂ] H) - PK) * (1 - e') = 0 := by
      ext v
      rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self,
        (kerSub T).starProjection_eq_self_iff.2 (hK v), sub_self, zero_apply]
    have h4 : ((1 : H →L[ℂ] H) - e') * (1 - PK) = 0 := by
      simpa [star_mul, star_sub, he's, hPKs] using congr(star $h3)
    rw [projLE_coe_iff]
    change (e' : H →L[ℂ] H) * (1 - PK) = 1 - PK
    rw [sub_mul, one_mul, sub_eq_zero] at h4
    exact h4.symm

/-- Spectral projections of an element of `M`, as elements of `M`. -/
noncomputable def specProjM (a : M) (t : ℝ) : M := ⟨specProj a t, specProj_mem M a.property t⟩

theorem specProjM_mem {C : NonUnitalStarSubalgebra ℂ M} (hC : IsMaxCommutative C) {a : M}
    (ha : a ∈ C) (t : ℝ) : specProjM M a t ∈ C := by
  refine IsMaxCommutative.mem_of_commute hC ((isStarProjection_coe_iff M).1 (isStarProjection_specProj _ _)).isSelfAdjoint
    fun c hc => Subtype.ext ?_
  have h1 : Commute (a : H →L[ℂ] H) c := congrArg Subtype.val (hC.1 a ha c hc)
  have h2 : Commute (a : H →L[ℂ] H) (star (c : H →L[ℂ] H)) :=
    congrArg Subtype.val (hC.1 a ha (star c) (star_mem hc))
  exact (commute_specProj h1 h2 t).symm.eq

/-- **Kaplansky (B)** for a von Neumann algebra. -/
theorem genByProj (C : NonUnitalStarSubalgebra ℂ M) (hC : IsMaxCommutative C) :
    (C : Set M) =
      ((NonUnitalAlgebra.adjoin ℂ {p | p ∈ C ∧ IsStarProjection p}).topologicalClosure :
        Set M) := by
  set G := NonUnitalAlgebra.adjoin ℂ {p | p ∈ C ∧ IsStarProjection p}
  apply subset_antisymm
  · have key : ∀ a ∈ C, IsSelfAdjoint a → a ∈ G.topologicalClosure := by
      intro a ha hsa
      change a ∈ closure (G : Set M)
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hsa' : IsSelfAdjoint (a : H →L[ℂ] H) := congrArg Subtype.val hsa
      obtain ⟨n, t, h⟩ := (specProj_spectralFamily hsa').approx hsa' (half_pos hε)
      refine ⟨∑ k ∈ Finset.range n,
        (t k : ℂ) • (specProjM M a (t k) - specProjM M a (t (k + 1))), ?_, ?_⟩
      · refine sum_mem fun k _ => SMulMemClass.smul_mem _ (sub_mem ?_ ?_) <;>
        exact NonUnitalAlgebra.subset_adjoin ℂ ⟨specProjM_mem M hC ha _,
          (isStarProjection_coe_iff M).1 (isStarProjection_specProj _ _)⟩
      · rw [dist_eq_norm]
        refine lt_of_le_of_lt (le_of_eq_of_le ?_ h) (half_lt_self hε)
        change ‖((a - ∑ k ∈ Finset.range n,
          (t k : ℂ) • (specProjM M a (t k) - specProjM M a (t (k + 1))) : M) : H →L[ℂ] H)‖ = _
        simp [specProjM, Complex.coe_smul]
    intro c hc
    have hre : ((ℜ c : M)) ∈ C := by
      rw [realPart_apply_coe, ← Complex.coe_smul]
      exact SMulMemClass.smul_mem _ (add_mem hc (star_mem hc))
    have him : ((ℑ c : M)) ∈ C := by
      rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
      exact SMulMemClass.smul_mem _ (SMulMemClass.smul_mem _ (sub_mem hc (star_mem hc)))
    rw [← realPart_add_I_smul_imaginaryPart c]
    exact add_mem (key _ hre (ℜ c).property) (SMulMemClass.smul_mem _ (key _ him (ℑ c).property))
  · exact NonUnitalSubalgebra.topologicalClosure_minimal (t := C.toNonUnitalSubalgebra)
      (NonUnitalAlgebra.adjoin_le fun p hp => hp.1) (IsMaxCommutative.isClosed hC)

/-- **Every von Neumann algebra is an AW\*-algebra** (Kaplansky 1951, p. 236 remark). -/
theorem isAWStarAlgebra : IsAWStarAlgebra M :=
  ⟨fun P hP => exists_isProjLUB M P hP.1, genByProj M⟩

end AWStar

section Factor

open Kaplansky

variable (M : VonNeumannAlgebra H)

/-- In a factor, `g M f ≠ 0` for non-zero `f`, `g` (the projection onto `⋂ₓ ker (g x)` is
central, and it dominates `f`). -/
theorem exists_mul_mul_ne_zero (hF : IsFactor M) {f g : M} (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    ∃ x : M, g * x * f ≠ 0 := by
  by_contra! h
  set T : Set (H →L[ℂ] H) := Set.range fun x : M => (g : H →L[ℂ] H) * x
  set PK := (kerSub T).starProjection
  have hT : T ⊆ M := by rintro _ ⟨x, rfl⟩; exact mul_mem g.property x.property
  have hPKM : PK ∈ M := starProjection_kerSub_mem M hT
  have hinv : ∀ m : M, ∀ v ∈ kerSub T, (m : H →L[ℂ] H) v ∈ kerSub T := by
    rintro m v hv _ ⟨x, rfl⟩
    have := hv _ ⟨x * m, rfl⟩
    simpa [mul_assoc] using this
  have hcent : ∀ m : M, Commute (m : H →L[ℂ] H) PK := fun m =>
    commute_starProjection_of_invariant _ (hinv m) (by simpa using hinv (star m))
  obtain ⟨c, hc⟩ := hF ⟨PK, hPKM⟩ (fun m => Subtype.ext (hcent m).symm.eq)
  have hPK : PK = algebraMap ℂ (H →L[ℂ] H) c := congrArg Subtype.val hc
  have hfK : PK * f = f := by
    ext v
    refine (kerSub T).starProjection_eq_self_iff.2 ?_
    rintro _ ⟨x, rfl⟩
    have := congr($(congrArg Subtype.val (h x)) v)
    simpa [mul_assoc] using this
  have hf0' : (f : H →L[ℂ] H) ≠ 0 := fun h0 => hf0 (Subtype.ext h0)
  have hc1 : c = 1 := by
    rw [hPK, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hfK
    have : (c - 1) • (f : H →L[ℂ] H) = 0 := by rw [sub_smul, hfK, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hf0')
  apply hg0
  apply Subtype.ext
  ext v
  have hv : v ∈ kerSub T := by
    rw [← (kerSub T).starProjection_eq_self_iff]
    change PK v = v
    rw [hPK, hc1, map_one]; rfl
  simpa using hv _ ⟨1, rfl⟩

/-- In a factor, an abelian projection is minimal. -/
theorem minimal_of_isAbelianProjection (hF : IsFactor M) {e : M} (he : IsAbelianProjection e)
    (f : M) (hf : IsStarProjection f) (hfe : ProjLE f e) : f = 0 ∨ f = e := by
  by_contra! hne
  obtain ⟨hf0, hfe'⟩ := hne
  have ee := he.1.isIdempotentElem.eq
  have ff := hf.isIdempotentElem.eq
  have hef : e * f = f := hfe
  have hfe2 : f * e = f := by
    simpa [star_mul, he.1.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq] using congr(star $hef)
  have hd0 : e - f ≠ 0 := fun h0 => hfe' (sub_eq_zero.1 h0).symm
  obtain ⟨x, hx⟩ := exists_mul_mul_ne_zero M hF hd0 hf0
  set y := f * x * (e - f)
  have hey : e * y * e = y := by
    have h1 : (e - f) * e = e - f := by rw [sub_mul, ee, hfe2]
    calc e * y * e = e * f * x * ((e - f) * e) := by simp only [y, mul_assoc]
      _ = y := by rw [h1, hef]
  have hefe : e * f * e = f := by rw [hef, hfe2]
  have key := he.2.2 f y
  rw [hefe, hey] at key
  have h1 : f * y = y := by simp only [y, ← mul_assoc, ff]
  have h2 : y * f = 0 := by
    simp only [y, mul_assoc, sub_mul, hef, ff, sub_self, mul_zero]
  exact hx (by rw [← h1, key, h2])

open scoped ComplexOrder in
/-- In a von Neumann factor with a positive trace, an abelian projection has trace at most that of
any non-zero projection.  (`e` is minimal; for `y = p x e ≠ 0`, `y* y = c e` by Kaplansky (B)
(`Kaplansky.mul_mem_span_of_minimal`), so `f = c⁻¹ y y*` is a projection under `p` with
`τ f = τ e`.) -/
theorem trace_le_of_isAbelianProjection (hF : IsFactor M) (τ : M →ₗ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x)) (hpos : ∀ p : M, IsStarProjection p → 0 ≤ τ p)
    {e : M} (he : IsAbelianProjection e) {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    τ e ≤ τ p := by
  have hmin := minimal_of_isAbelianProjection M hF he
  have ee := he.1.isIdempotentElem.eq
  have pp := hp.isIdempotentElem.eq
  have hes := he.1.isSelfAdjoint.star_eq
  obtain ⟨x, hx⟩ := exists_mul_mul_ne_zero M hF he.2.1 hp0
  set y := p * x * e
  have hye : y * e = y := by simp only [y, mul_assoc, ee]
  have hpy : p * y = y := by simp only [y, ← mul_assoc, pp]
  have hey : e * star y = star y := by simpa [star_mul, hes] using congr(star $hye)
  clear_value y
  have hz : IsSelfAdjoint (star y * y) := IsSelfAdjoint.star_mul_self y
  have hze : Commute (star y * y) e := by
    change star y * y * e = e * (star y * y)
    rw [mul_assoc, hye, ← mul_assoc, hey]
  have hspan := Kaplansky.mul_mem_span_of_minimal (isAWStarAlgebra M) he.1 hmin hz hze
  rw [← mul_assoc, hey, mul_assoc, hye] at hspan
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hspan
  have he0 : e ≠ 0 := he.2.1
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, eq_comm, star_mul_self_eq_zero] at hc
    exact hx hc
  have hcs : star c = c := by
    have h1 := congr(star $hc)
    rw [star_smul, hes, star_mul, star_star, ← hc] at h1
    have : (star c - c) • e = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right he0)
  set f := c⁻¹ • (y * star y)
  have hf : IsStarProjection f := by
    refine ⟨?_, ?_⟩
    · change f * f = f
      simp only [f, smul_mul_smul_comm, mul_assoc]
      rw [← mul_assoc (star y) y, ← hc, smul_mul_assoc, mul_smul_comm, ← mul_assoc y e, hye,
        smul_smul]
      congr 1
      field_simp
    · change star f = f
      simp only [f, star_smul, star_mul, star_star, star_inv₀, hcs]
  have hfp : p * f = f := by simp only [f, mul_smul_comm, ← mul_assoc, hpy]
  have hτf : τ f = τ e := by
    simp only [f, map_smul, smul_eq_mul]
    rw [htr, ← hc, map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  have := hpos _ (hf.sub_of_mul_eq_right hp hfp)
  rw [map_sub, sub_nonneg, hτf] at this
  exact this

open scoped ComplexOrder in
/-- A von Neumann factor with a faithful positive trace taking arbitrarily small positive values on
projections has no abelian projection. -/
theorem not_isAbelianProjection_of_trace (hF : IsFactor M) (τ : M →ₗ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x)) (hpos : ∀ p : M, IsStarProjection p → 0 ≤ τ p)
    (hfaith : ∀ p : M, IsStarProjection p → τ p = 0 → p = 0)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ p : M, IsStarProjection p ∧ p ≠ 0 ∧ (τ p).re < ε)
    (e : M) : ¬ IsAbelianProjection e := by
  intro he
  have h0 := hpos e he.1
  have hre : 0 < (τ e).re := by
    rcases (Complex.nonneg_iff.1 h0) with ⟨h1, h2⟩
    refine lt_of_le_of_ne h1 fun h3 => he.2.1 (hfaith e he.1 ?_)
    exact Complex.ext h3.symm h2.symm
  obtain ⟨p, hp, hp0, hlt⟩ := hsmall _ hre
  have := (Complex.le_def.1 (trace_le_of_isAbelianProjection M hF τ htr hpos he hp hp0)).1
  linarith

end Factor

end DartLean.VNA
