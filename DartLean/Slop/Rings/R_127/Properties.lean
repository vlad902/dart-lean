module

public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.Rings.R_127.ModXRational
public import DartLean.Slop.Completion.LinearCompactNoetherianComplete
public import DartLean.Slop.RingProperties.P_174.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Rings.R_127.P_118

@[expose] public section

/-! # `R_127`: ring-property facts

Proofs of `P_m` facts about `R_127` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

universe u

/-! ### `RING_000127` is local (`PROP_000023`)

`S = T_𝔪` is local (`S_127_isLocalRing`, `Def.lean`).  `R = S[W]/(W² − z)` is then local because
`z ∈ 𝔪_S`: every element has a normal form `aW + b` (`a, b ∈ S`), and `aW + b` is a unit exactly
when `b` is, with inverse `(b − aW)/(b² − a²z)`.  The quadratic-extension facts are stated for an
arbitrary local ring `S` and `z ∈ 𝔪_S` (namespace `R_127.Core`). -/

namespace R_127.Core

section Quadratic

open Polynomial

variable {S : Type u} [CommRing S] (z : S)

theorem quad_monic : (X ^ 2 - C z : S[X]).Monic := monic_X_pow_sub_C _ two_ne_zero

/-- **Normal form**: every element of `S[W]/(W² − z)` is `aW + b`. -/
theorem exists_normal_form [Nontrivial S] (r : AdjoinRoot (X ^ 2 - C z : S[X])) :
    ∃ a b : S, r = AdjoinRoot.mk (X ^ 2 - C z) (C a * X + C b) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  have hne1 : (X ^ 2 - C z : S[X]) ≠ 1 := by
    intro h
    have := natDegree_X_pow_sub_C (n := 2) z
    rw [h] at this
    simp at this
  have hlt := natDegree_modByMonic_lt p (quad_monic z) hne1
  rw [natDegree_X_pow_sub_C] at hlt
  refine ⟨(p %ₘ (X ^ 2 - C z)).coeff 1, (p %ₘ (X ^ 2 - C z)).coeff 0, ?_⟩
  rw [← eq_X_add_C_of_natDegree_le_one (by omega : (p %ₘ (X ^ 2 - C z)).natDegree ≤ 1)]
  have h := AdjoinRoot.mk_leftInverse (quad_monic z) (AdjoinRoot.mk (X ^ 2 - C z) p)
  rw [AdjoinRoot.modByMonicHom_mk (quad_monic z) p] at h
  exact h.symm

/-- **Uniqueness of the normal form.** -/
theorem eq_of_mk_eq_mk [Nontrivial S] {p q : S[X]} (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1)
    (h : AdjoinRoot.mk (X ^ 2 - C z) p = AdjoinRoot.mk (X ^ 2 - C z) q) : p = q := by
  rw [AdjoinRoot.mk_eq_mk] at h
  have hpd : p.degree < (2 : ℕ) :=
    lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
  have hqd : q.degree < (2 : ℕ) :=
    lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hq)
  have hdlt : (p - q).degree < (X ^ 2 - C z : S[X]).degree := by
    rw [degree_eq_natDegree (quad_monic z).ne_zero, natDegree_X_pow_sub_C]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hpd hqd)
  have h0 := (modByMonic_eq_zero_iff_dvd (quad_monic z)).mpr h
  rw [(modByMonic_eq_self_iff (quad_monic z)).mpr hdlt] at h0
  exact sub_eq_zero.mp h0

theorem natDegree_linear_le (a b : S) : (C a * X + C b).natDegree ≤ 1 := by
  compute_degree

variable [IsLocalRing S] {z}

/-- `aW + b` is a unit whenever `b` is (`z ∈ 𝔪_S`). -/
theorem isUnit_of_isUnit_coeff_zero (hz : z ∈ IsLocalRing.maximalIdeal S) {a b : S}
    (hb : IsUnit b) : IsUnit (AdjoinRoot.mk (X ^ 2 - C z) (C a * X + C b)) := by
  have hc : IsUnit (b ^ 2 - a ^ 2 * z) := by
    by_contra hc
    have h1 : b ^ 2 - a ^ 2 * z ∈ IsLocalRing.maximalIdeal S := hc
    have h2 : b ^ 2 ∈ IsLocalRing.maximalIdeal S := by
      have e : b ^ 2 = (b ^ 2 - a ^ 2 * z) + a ^ 2 * z := by ring
      rw [e]
      exact Ideal.add_mem _ h1 (Ideal.mul_mem_left _ (a ^ 2) hz)
    exact (IsLocalRing.notMem_maximalIdeal.mpr (hb.pow 2)) h2
  obtain ⟨cinv, hcinv⟩ := hc.exists_right_inv
  refine IsUnit.of_mul_eq_one (AdjoinRoot.mk (X ^ 2 - C z) (C cinv * (C b - C a * X))) ?_
  rw [← map_mul, ← map_one (AdjoinRoot.mk (X ^ 2 - C z)), AdjoinRoot.mk_eq_mk]
  refine ⟨-(C cinv * C a ^ 2), ?_⟩
  have hscalC : ((C b) ^ 2 - (C a) ^ 2 * C z) * C cinv = (1 : S[X]) := by
    simpa [map_mul, map_sub, map_pow, map_one] using congrArg C hcinv
  linear_combination hscalC

/-- **The unit criterion**: `aW + b` is a unit iff `b` is. -/
theorem isUnit_iff_isUnit_coeff_zero (hz : z ∈ IsLocalRing.maximalIdeal S) {a b : S} :
    IsUnit (AdjoinRoot.mk (X ^ 2 - C z) (C a * X + C b)) ↔ IsUnit b := by
  refine ⟨fun hx => ?_, isUnit_of_isUnit_coeff_zero hz⟩
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  obtain ⟨a', b', rfl⟩ := exists_normal_form z y
  set r : S[X] := (C a * C b' + C a' * C b) * X + (C b * C b' + C a * C a' * C z) with hr
  have hmkr : AdjoinRoot.mk (X ^ 2 - C z) ((C a * X + C b) * (C a' * X + C b'))
      = AdjoinRoot.mk (X ^ 2 - C z) r := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨C a * C a', by rw [hr]; ring⟩
  rw [map_mul] at hmkr
  have heq : r = C (0 : S) * X + C 1 := by
    refine eq_of_mk_eq_mk z (by rw [hr]; compute_degree) (natDegree_linear_le 0 1) ?_
    rw [← hmkr, hy]; simp
  have hcoeff := congrArg (·.coeff 0) heq
  rw [hr] at hcoeff
  simp only [coeff_add, mul_coeff_zero, coeff_C, ↓reduceIte, coeff_X_zero, mul_zero, zero_add,
    map_zero, zero_mul, map_one, AddMonoidAlgebra.coeff_one_zero] at hcoeff
  by_contra hbnot
  have hbmem : b ∈ IsLocalRing.maximalIdeal S := hbnot
  have h1 : (1 : S) ∈ IsLocalRing.maximalIdeal S := by
    rw [← hcoeff]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hbmem) (Ideal.mul_mem_left _ _ hz)
  exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) h1

/-- **`S[W]/(W² − z)` is local** when `S` is local and `z ∈ 𝔪_S`. -/
theorem isLocalRing_adjoinRoot (hz : z ∈ IsLocalRing.maximalIdeal S) :
    IsLocalRing (AdjoinRoot (X ^ 2 - C z : S[X])) := by
  have : Nontrivial (AdjoinRoot (X ^ 2 - C z : S[X])) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun h => ?_
    have hu := (quad_monic z).isUnit_iff.mp (Ideal.span_singleton_eq_top.mp h)
    have := natDegree_X_pow_sub_C (n := 2) z
    rw [hu] at this
    simp at this
  apply IsLocalRing.of_is_unit_or_is_unit_of_add_one
  intro u v huv
  obtain ⟨a, b, rfl⟩ := exists_normal_form z u
  obtain ⟨a', b', rfl⟩ := exists_normal_form z v
  have hpoly : C a * X + C b + (C a' * X + C b') = C (0 : S) * X + C 1 := by
    refine eq_of_mk_eq_mk z ((natDegree_add_le _ _).trans
      (max_le (natDegree_linear_le a b) (natDegree_linear_le a' b'))) (natDegree_linear_le 0 1) ?_
    rw [map_add, huv]; simp
  have hbb' : b + b' = 1 := by simpa using congrArg (·.coeff 0) hpoly
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hbb' with hb | hb'
  · exact Or.inl (isUnit_of_isUnit_coeff_zero hz hb)
  · exact Or.inr (isUnit_of_isUnit_coeff_zero hz hb')

end Quadratic

end R_127.Core

/-- `z = (y + w)²` lies in the maximal ideal of `S`. -/
theorem zS_127_mem_maximalIdeal (prm : R_127.Param.{u}) :
    zS_127 prm ∈ IsLocalRing.maximalIdeal (S_127 prm) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (I_127 prm) (S_127 prm)]
  exact Ideal.mem_map_of_mem _ (R_127.Core.zsElt_mem_I prm.w 0)

instance R_127_isLocalRing (prm : R_127.Param.{u}) : IsLocalRing (R_127 prm) :=
  R_127.Core.isLocalRing_adjoinRoot (zS_127_mem_maximalIdeal prm)

/-- **`PROP_000023` ("local") holds for `RING_000127`.** -/
@[dart_ring_property]
theorem P_23_R_127 (prm : R_127.Param.{u}) : P_23 (R_127 prm) := by
  dsimp [P_23]
  infer_instance

end

section

universe u

/-! ### `RING_000127` is Noetherian (`PROP_000064`)

Nagata (*Local Rings*, App. Ex. 7, pp. 210–211) proves that `S = K[x, y, z₁, z₂, …]_𝔪` is a
(two-dimensional regular) Noetherian local ring, via Cohen's theorem.  This is
`R_127.N.isNoetherianRing_S` (`Noetherian.lean`); `R = S[W]/(W² − z)` is then a quotient of
`S[W]`. -/

namespace R_127.P64

/-- **`S = K[x, y, z₁, …]_𝔪` is Noetherian** (Nagata). -/
theorem isNoetherianRing_S (prm : R_127.Param.{u}) : IsNoetherianRing (S_127 prm) :=
  R_127.N.isNoetherianRing_S prm

end R_127.P64

/-- **`RING_000127` is Noetherian** (`PROP_000064`, left side). -/
@[dart_ring_property]
theorem P_64_left_R_127 (prm : R_127.Param.{u}) : P_64.left (R_127 prm) := by
  have := R_127.P64.isNoetherianRing_S prm
  change IsNoetherianRing (Polynomial (S_127 prm) ⧸ Ideal.span {f_127 prm})
  infer_instance

end

section

universe u

/-- **`RING_000127` is countable (`PROP_000149`).** `k` is countable, so
`T = k[x, y, z₁, z₂, …]` (the subring generated by the countable set `k ∪ {x, y, z₁, …}`) is
countable; `S = T_𝔪` is a quotient of `T × T`, and `R` is a quotient of `S[W]`. -/
@[dart_ring_property]
theorem P_149_R_127 (prm : R_127.Param.{u}) : P_149 (R_127 prm) := by
  have hT : Countable (R_127T prm) := by
    have hs : (Set.range (algebraMap (R_127k prm) (R_127.Core.A (R_127k prm))) ∪
        insert (R_127.Core.xA _) (insert (R_127.Core.yA _) (Set.range (R_127.Core.zs prm.w)))).Countable :=
      (Set.countable_range _).union
        (((Set.countable_range _).insert _).insert _)
    have := countable_subring_closure hs
    rw [← Algebra.adjoin_eq_ring_closure] at this
    exact this.to_subtype
  have hS : Countable (S_127 prm) :=
    (IsLocalization.mk'_surjective (I_127 prm).primeCompl (S := S_127 prm)).countable
  exact Ideal.Quotient.mk_surjective.countable

end

section

universe u

/-! ### `RING_000127` is not Henselian (`PROP_000150`)

`T² − (1 + y)` is monic with the simple root `1` modulo `𝔪` (its derivative there is `2`, a unit
as `char k ≠ 2`).  A root `t ∈ R` would give `ψ(t)² = 1 + y` in `k⟦y⟧` with `ψ(t) ∈ k[y]_(y)`
(`R_127.isRat_ψ`), impossible since `1 + y` is not a square in `k(y)`. -/

namespace R_127

variable (prm : R_127.Param.{u})

theorem ψ_yR : ψ prm (R_127.yR prm) = PowerSeries.X := by
  simp [ψ, R_127.toAR_yR, R_127.Core.yA]

theorem isUnit_two_R : IsUnit (2 : R_127 prm) := by
  have := (R_127.isUnit_two_S prm).map
    ((Ideal.Quotient.mk (Ideal.span {f_127 prm})).comp Polynomial.C)
  rwa [map_ofNat] at this

end R_127

/-- **`RING_000127` is not a Henselian local ring** (`PROP_000150`). -/
@[dart_ring_property]
theorem not_P_150_R_127 (prm : R_127.Param.{u}) : ¬ P_150 (R_127 prm) := by
  rintro ⟨_, h⟩
  exact R_127.not_henselianLocalRing (R_127.ψ prm) (R_127.isRat_ψ prm)
    (R_127.yR prm) (R_127.ψ_yR prm) (R_127.isUnit_two_R prm) h

end

section

universe u

/-! ### `RING_000127` is not an almost maximal ring (`PROP_000174`)

`P = ker ψ` (`ψ : R → k⟦y⟧`, `x ↦ 0`, `W ↦ y`) is a nonzero ideal (it contains `x`).  If `R ⧸ P`
were linearly compact then, being Noetherian local, it would be Henselian
(`henselianLocalRing_of_isLinearlyCompact`); but `ψ` factors through `R ⧸ P` into the rational
power series, so `T² − (1 + y)` has no root there (`R_127.not_henselianLocalRing`).  This is the
informal "`R/P ≅ k[y]_(y)` is a non-complete DVR" made concrete. -/

open R_127 in
/-- **`RING_000127` is not an almost maximal ring** (`PROP_000174`). -/
@[dart_ring_property]
theorem not_P_174_R_127 (prm : R_127.Param.{u}) : ¬ P_174 (R_127 prm) := by
  rintro ⟨_, h⟩
  let P : Ideal (R_127 prm) := RingHom.ker (ψ prm)
  have hx : R_127.xR prm ∈ P := by
    simp [P, ψ, R_127.toAR_xR, R_127.N.modX_xA]
  have hxne : R_127.xR prm ≠ 0 := by
    intro h0
    have := congrArg (R_127.toAR prm) h0
    rw [R_127.toAR_xR, map_zero] at this
    exact R_127.Core.xA_ne_zero this
  have hP : P ≠ ⊥ := fun hb => hxne (by rw [hb] at hx; exact hx)
  have hPtop : P ≠ ⊤ := fun ht => by
    have : (1 : R_127 prm) ∈ P := ht ▸ Submodule.mem_top
    simp [P] at this
  obtain ⟨_, hlc⟩ := h P hP
  have : IsNoetherianRing (R_127 prm) := P_64_left_R_127 prm
  have : Nontrivial (R_127 prm ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hPtop
  have : IsLocalRing (R_127 prm ⧸ P) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hlc' : IsLinearlyCompact (R_127 prm ⧸ P) (R_127 prm ⧸ P) := hlc
  have hH := henselianLocalRing_of_isLinearlyCompact hlc'
  let ψ' : R_127 prm ⧸ P →+* PowerSeries (R_127k prm) :=
    Ideal.Quotient.lift P (ψ prm) fun a ha => ha
  refine not_henselianLocalRing ψ' (fun b => ?_) (Ideal.Quotient.mk P (R_127.yR prm))
    (ψ_yR prm) ((isUnit_two_R prm).map (Ideal.Quotient.mk P)) hH
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact isRat_ψ prm a

end

end DartLean
