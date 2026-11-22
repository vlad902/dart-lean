module

public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.RingTheorems.T_125
public import DartLean.Slop.Duo.LamDugasQuasiDuo
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

universe u

namespace DartLean

/-! # `T_100470` — Abelian quasi-duo rings: strongly π-regular ⟺ top regular ∧ nil radical

**Citation** (`T_100470/CITE.yaml`, for `LOG_2.yaml` only): Hong Kee Kim, Nam Kyun Kim and Yang
Lee, *Weakly duo rings with nil Jacobson radical*, Journal of the Korean Mathematical Society 42
(2005), Corollary 13.  `LOG.yaml` extends it and is uncited.

**Generalization.**  The entry assumes Abelian ∧ right quasi-duo.  The quasi-duo hypothesis is
not needed at all: `T_100470_abelian` proves, for every Abelian ring,
strongly π-regular ⟺ `R ⧸ J` regular ∧ `J` nil (`LOG.yaml`).  Separately, the forward direction
holds for quasi-duo rings on either side *without* Abelian (`LOG_2.yaml`,
`P_31_and_P_22_of_P_96_right_of_P_45` / `..._left_...`).  Both go beyond the source.

* `J` is nil in any strongly π-regular ring (`P_22_of_P_45`).
* (⇒, quasi-duo) quasi-duo makes `R ⧸ J` reduced (Yu), and a reduced π-regular ring is regular.
* (⇒, Abelian) `R ⧸ J` is Abelian (idempotents lift modulo the nil ideal `J`) and π-regular; in
  an Abelian π-regular ring nilpotents lie in `J`
  (`mem_jacobson_of_isNilpotent_of_P_40_of_P_46`), so `R ⧸ J` is reduced, hence regular.
* (⇐, Abelian, `P_45_of_P_40_of_P_31_of_P_22`) given `a`, take `c` with `ā c̄ ā = ā`; lift the
  idempotent `ā c̄` modulo the nil ideal `J` to an idempotent `e`, which is central.  Then
  `a (1 - e) ∈ J` is nilpotent, so `aⁿ = aⁿ e`; and `a c e = e (1 - j)` with `j ∈ J`, so
  `a · c e (1 - j)⁻¹ = e`.  Hence `aⁿ = aⁿ⁺¹ c e (1 - j)⁻¹`.

`T_100470`_mirror` state the entry (and its mirror) as written. -/

namespace AbelianQDStronglyPiRegular

open MulOpposite

variable {R : Type u} [Ring R]

/-- A strongly π-regular ring has nil Jacobson radical. -/
theorem P_22_of_P_45 (h : P_45 R) : P_22 R := by
  intro x hx
  obtain ⟨n, y, -, hn⟩ := h x
  have hxy : x * y ∈ Ring.jacobson R := (Ring.jacobson R).mul_mem_right y hx
  have hu : IsUnit (1 + (-1) * (x * y)) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hxy (-1)
  refine ⟨n, ?_⟩
  have h0 : x ^ n * (1 + (-1) * (x * y)) = 0 := by
    rw [neg_one_mul, mul_add, mul_one, mul_neg, ← mul_assoc, ← pow_succ, ← hn, add_neg_cancel]
  exact (hu.mul_left_eq_zero).mp h0

/-- Quasi-duo (left) ∧ strongly π-regular ⟹ `R ⧸ J` von Neumann regular. -/
theorem P_31_of_P_96_left_of_P_45 (hqd : P_96.left R) (h : P_45 R) : P_31 R := by
  have : IsReduced (R ⧸ Ring.jacobson R) := YuQD.isReduced_quotient_jacobson_of_P_96_left hqd
  exact LDQD.isVonNeumannRegular_of_isReduced_of_P_46
    (LDQD.P_46_of_surjective _ Ideal.Quotient.mk_surjective (T_125 h))

/-- **(⇒), left quasi-duo**: strongly π-regular ⟹ top regular ∧ nil Jacobson radical. -/
theorem P_31_and_P_22_of_P_96_left_of_P_45 (hqd : P_96.left R) (h : P_45 R) :
    P_31 R ∧ P_22 R :=
  ⟨P_31_of_P_96_left_of_P_45 hqd h, P_22_of_P_45 h⟩

/-- **(⇒), right quasi-duo**: strongly π-regular ⟹ top regular ∧ nil Jacobson radical. -/
theorem P_31_and_P_22_of_P_96_right_of_P_45 (hqd : P_96.right R) (h : P_45 R) :
    P_31 R ∧ P_22 R := by
  have h' := P_31_and_P_22_of_P_96_left_of_P_45 (R := Rᵐᵒᵖ) hqd (P_45.symmetric h)
  exact ⟨(SymmetricRingProperty.symmetric_iff' R P_31).mpr h'.1,
    (SymmetricRingProperty.symmetric_iff' R P_22).mpr h'.2⟩

/-- In an Abelian π-regular ring every nilpotent element lies in the Jacobson radical.  For
`z = y u` take `zᵐ w zᵐ = zᵐ`; the central idempotent `f = w zᵐ` is a left multiple of every
power of `u`, hence `0`, so `zᵐ = zᵐ f = 0` and `1 + z` is a unit. -/
theorem mem_jacobson_of_isNilpotent_of_P_40_of_P_46 (h40 : P_40 R) (h46 : P_46 R) {u : R}
    (hu : IsNilpotent u) : u ∈ Ring.jacobson R := by
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y => ?_
  obtain ⟨w, m, hm, hz⟩ := h46 (y * u)
  set z := y * u with hzdef
  set f := w * z ^ m with hf
  have hfi : IsIdempotentElem f := by
    change w * z ^ m * (w * z ^ m) = w * z ^ m
    calc w * z ^ m * (w * z ^ m) = w * (z ^ m * w * z ^ m) := by simp only [mul_assoc]
      _ = w * z ^ m := by rw [hz]
  have hcen := h40 f hfi
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hft : f = (w * z ^ m' * y) * u := by rw [hf, pow_succ, hzdef]; noncomm_ring
  have hk : ∀ k : ℕ, ∃ t : R, f = t * u ^ k := by
    intro k
    induction k with
    | zero => exact ⟨f, by rw [pow_zero, mul_one]⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t * (w * z ^ m' * y), ?_⟩
      calc f = f * f := hfi.eq.symm
        _ = t * u ^ k * f := by rw [← ht]
        _ = t * (u ^ k * f) := mul_assoc _ _ _
        _ = t * (f * u ^ k) := by rw [hcen]
        _ = t * (w * z ^ m' * y) * u ^ (k + 1) := by
          rw [hft, pow_succ' u k]; simp only [mul_assoc]
  obtain ⟨N, hN⟩ := hu
  obtain ⟨t, ht⟩ := hk N
  have hf0 : f = 0 := by rw [ht, hN, mul_zero]
  have hz0 : z ^ (m' + 1) = 0 := by
    calc z ^ (m' + 1) = z ^ (m' + 1) * w * z ^ (m' + 1) := hz.symm
      _ = z ^ (m' + 1) * f := by rw [hf, mul_assoc]
      _ = 0 := by rw [hf0, mul_zero]
  exact IsNilpotent.isUnit_one_add ⟨_, hz0⟩

/-- A ring with nil Jacobson radical that is Abelian has `R ⧸ J` Abelian (idempotents lift). -/
theorem P_40_quotient_of_P_40_of_P_22 (h40 : P_40 R) (h22 : P_22 R) :
    P_40 (R ⧸ Ring.jacobson R) := by
  intro eb heb x
  have hker : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (Ring.jacobson R)), IsNilpotent x :=
    fun x hx => h22 x (by rwa [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] at hx)
  obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent _ hker eb
    (Ideal.Quotient.mk_surjective eb |>.elim fun a ha => ⟨a, ha⟩) heb
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, ← map_mul, h40 e he x]

/-- **(⇒), Abelian**: an Abelian strongly π-regular ring has `R ⧸ J` regular (and `J` nil).
No quasi-duo hypothesis. -/
theorem P_31_and_P_22_of_P_40_of_P_45 (h40 : P_40 R) (h : P_45 R) : P_31 R ∧ P_22 R := by
  have h22 := P_22_of_P_45 h
  have h46 : P_46 (R ⧸ Ring.jacobson R) :=
    LDQD.P_46_of_surjective _ Ideal.Quotient.mk_surjective (T_125 h)
  have hred : IsReduced (R ⧸ Ring.jacobson R) := by
    refine ⟨fun u hu => ?_⟩
    have := mem_jacobson_of_isNilpotent_of_P_40_of_P_46 (P_40_quotient_of_P_40_of_P_22 h40 h22)
      h46 hu
    rwa [Ring.jacobson_quotient_jacobson, Ideal.mem_bot] at this
  exact ⟨LDQD.isVonNeumannRegular_of_isReduced_of_P_46 h46, h22⟩

/-- **(⇐)**: Abelian ∧ `R ⧸ J` regular ∧ `J` nil ⟹ strongly π-regular. -/
theorem P_45_of_P_40_of_P_31_of_P_22 (h40 : P_40 R) (h31 : P_31 R) (h22 : P_22 R) :
    P_45 R := by
  intro a
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  obtain ⟨cb, hc⟩ := h31 (π a)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective cb
  have hidem : IsIdempotentElem (π (a * c)) := by
    change π (a * c) * π (a * c) = π (a * c)
    rw [map_mul, ← mul_assoc, ← hc]
  have hker : ∀ x ∈ RingHom.ker π, IsNilpotent x := fun x hx =>
    h22 x (by rwa [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] at hx)
  obtain ⟨e, he, hπe⟩ :=
    exists_isIdempotentElem_eq_of_ker_isNilpotent π hker _ ⟨_, rfl⟩ hidem
  have hcen : ∀ x : R, e * x = x * e := h40 e he
  -- `a (1 - e) ∈ J`, hence nilpotent
  have hae' : π a * π e = π a := by
    rw [← map_mul, ← hcen, map_mul, hπe, map_mul, ← hc]
  have hae : a * (1 - e) ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (a * (1 - e)) = 0
    rw [map_mul, map_sub, map_one, mul_sub, mul_one, hae', sub_self]
  obtain ⟨k, hk⟩ := h22 _ hae
  have hcomm : Commute a (1 - e) := by
    change a * (1 - e) = (1 - e) * a
    rw [mul_sub, sub_mul, mul_one, one_mul, hcen]
  have hpow : a ^ (k + 1) * (1 - e) = 0 := by
    have h1 : (a * (1 - e)) ^ (k + 1) = a ^ (k + 1) * (1 - e) := by
      rw [hcomm.mul_pow, he.one_sub.pow_succ_eq]
    rw [← h1, pow_succ, hk, zero_mul]
  have hne : a ^ (k + 1) = a ^ (k + 1) * e := by
    rw [mul_sub, mul_one, sub_eq_zero] at hpow; exact hpow
  -- `j = e - a c e ∈ J` commutes with `e`
  set j := e - a * c * e with hj
  have hjJ : j ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hj, map_sub, map_mul, map_mul, hπe, ← map_mul,
      hidem.eq, sub_self]
  have hej : e * j = j := by
    rw [hj, mul_sub, he.eq, hcen (a * c * e), mul_assoc, he.eq]
  have hje : j * e = j := by
    rw [hj, sub_mul, he.eq, mul_assoc, he.eq]
  obtain ⟨u, hu⟩ : IsUnit (1 + (-1) * j) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hjJ (-1)
  have hace : a * c * e = e * u := by
    rw [hu, neg_one_mul, mul_add, mul_neg, hej, mul_one, hj]; abel
  have hw : a * (c * e * ↑u⁻¹) = e := by
    rw [← mul_assoc, ← mul_assoc, hace, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨k + 1, c * e * ↑u⁻¹, Nat.succ_pos k, ?_⟩
  calc a ^ (k + 1) = a ^ (k + 1) * e := hne
    _ = a ^ (k + 1) * (a * (c * e * ↑u⁻¹)) := by rw [hw]
    _ = a ^ (k + 1 + 1) * (c * e * ↑u⁻¹) := by simp only [pow_succ, mul_assoc]

end AbelianQDStronglyPiRegular

open AbelianQDStronglyPiRegular in
/-- **T_100470, generalized** (`LOG.yaml`): an Abelian ring is strongly π-regular iff `R ⧸ J` is
regular and `J` is nil.  No quasi-duo hypothesis. -/
@[dart_ring_theorem]
theorem T_100470 {R : Type u} [Ring R] :
    P_40 R ∧ P_45 R ↔ P_40 R ∧ (P_31 R ∧ P_22 R) :=
  and_congr_right_iff.mpr fun h40 => ⟨P_31_and_P_22_of_P_40_of_P_45 h40, fun h => P_45_of_P_40_of_P_31_of_P_22 h40 h.1 h.2⟩

/-- **T_100470** as stated: for an Abelian right quasi-duo ring, strongly π-regular ⟺ `R ⧸ J`
regular ∧ `J` nil.  (The quasi-duo hypothesis is unused; see `T_100470_abelian`.) -/
theorem T_100470_iff {R : Type u} [Ring R] :
    P_40 R ∧ P_96.right R ∧ P_45 R ↔ P_40 R ∧ P_96.right R ∧ (P_31 R ∧ P_22 R) :=
  and_congr_right_iff.mpr fun h40 => and_congr_right_iff.mpr fun _hqd => (and_congr_right_iff.mp T_100470 h40)

/-- **T_100470, mirror** (left quasi-duo). -/
theorem T_100470_mirror {R : Type u} [Ring R] (h40 : P_40 R) (_hqd : P_96.left R) :
    P_45 R ↔ P_31 R ∧ P_22 R :=
  (and_congr_right_iff.mp T_100470 h40)

open AbelianQDStronglyPiRegular in
/-- **`LOG_2.yaml`**: right quasi-duo ∧ strongly π-regular ⟹ `R ⧸ J` regular ∧ `J` nil (no
Abelian hypothesis). -/
@[dart_ring_theorem]
theorem T_100470_2 {R : Type u} [Ring R] : P_45 R ∧ P_96.right R → P_31 R ∧ P_22 R :=
  fun ⟨h, hqd⟩ => P_31_and_P_22_of_P_96_right_of_P_45 hqd h

end DartLean
