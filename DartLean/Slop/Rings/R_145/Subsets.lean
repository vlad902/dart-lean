module

public import DartLean.Slop.Rings.R_145.Def
public import DartLean.Slop.Rings.R_144.Subsets
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Rings.R_145.Mod
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open TrivSqZeroExt

namespace DartLean

variable {prm : R_145.Param}

/-- DART's recorded subset `Idempotents = {0,1}`: `R_144` is a domain, and the square-zero part
kills every other candidate. -/
@[dart_ring_fact]
theorem R_145_idempotents_eq : idempotents (R_145 prm) = {0, 1} :=
  idempotents_trivSqZeroExt (R := R_144 prm) (M := Mod145 prm)

/-- **DART's `SUBSET_000001` for `RING_000145`**: `J(R_145)` is the preimage under
`R_145 = T(R_144, Q/S_ℳ) → R_144` of `J(R_144) = M144₁ ∩ M144₂`; i.e. `x ∈ J(R_145)` iff
`x.fst ∈ M144₁ ∩ M144₂`. -/
@[dart_ring_fact]
theorem R_145_jacobson_eq :
    Ring.jacobson (R_145 prm) = Ideal.comap (TrivSqZeroExt.fstRingHom (R_144 prm) (Mod145 prm))
        (M144₁ prm ⊓ (M144₂ prm)) := by
  ext x
  rw [Ideal.mem_comap, TrivSqZeroExt.fstRingHom_apply, ← R_144_jacobson_eq]
  exact TrivSqZeroExt.mem_jacobson_iff (R := R_144 prm) (M := Mod145 prm)

/-- **Nilpotents** of the trivial extension torch ring: the elements with zero base coordinate. -/
@[dart_ring_fact]
theorem R_145_nilpotents_eq : nilpotents (R_145 prm) = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := R_144 prm) (M := Mod145 prm)

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements (`R_145` is commutative). -/
@[dart_ring_fact]
theorem R_145_primeRadical_eq :
    (primeRadical (R_145 prm) : Set (R_145 prm)) = {x | TrivSqZeroExt.fst x = 0} := by
  rw [primeRadical_eq_nilpotents_of_commRing, R_145_nilpotents_eq]

/-- A unit of the trivial extension `R_144 ⋉ M` is an element whose `R_144`-part is a unit,
i.e. avoids both maximal ideals of `R_144`. -/
theorem R_145_mem_units_iff (x : R_145 prm) :
    x ∈ units (R_145 prm) ↔ TrivSqZeroExt.fst x ∉ M144₁ prm ∧ TrivSqZeroExt.fst x ∉ M144₂ prm := by
  refine (TrivSqZeroExt.isUnit_iff_isUnit_fst (R := R_144 prm) (M := Mod145 prm) (x := x)).trans ?_
  exact R_144_mem_units_iff _

/-- `units (R_145 prm)` as a set (`R_145_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_145_units_eq :
    (units (R_145 prm) : Set (R_145 prm)) =
      {x : R_145 prm | TrivSqZeroExt.fst x ∉ M144₁ prm ∧ TrivSqZeroExt.fst x ∉ M144₂ prm} :=
  Set.ext fun y => R_145_mem_units_iff (x := y)

/-- `a • q ∈ S_ℳ` with `a ∉ ℳ` forces `q ∈ S_ℳ`. -/
theorem R_145_mem_Sloc_of_smul {a : R_144 prm} (ha : a ∉ M144 prm) {q : Q145 prm}
    (h : algebraMap (R_144 prm) (Q145 prm) a * q ∈ Sloc145 prm) : q ∈ Sloc145 prm := by
  have hinj : Function.Injective (algebraMap (R_144 prm) (Q145 prm)) := IsFractionRing.injective
      (R_144 prm) (Q145 prm)
  have ha0 : algebraMap (R_144 prm) (Q145 prm) a ≠ 0 := by
    intro h0
    have h0' : a = 0 := hinj (by rw [h0, map_zero])
    exact ha (h0' ▸ (M144 prm).zero_mem)
  obtain ⟨b, s, hs, heq⟩ := mem_Sloc145.mp h
  refine mem_Sloc145.mpr ⟨b, a * s, ?_, ?_⟩
  · exact fun hm => (M144_isPrime.mem_or_mem hm).elim ha hs
  · have hq : q = (algebraMap (R_144 prm) (Q145 prm) a)⁻¹ * (algebraMap (R_144 prm) (Q145 prm) a *
      q) := by
      rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
    rw [hq, heq, map_mul, mul_inv]
    ring

/-- **Zero divisors** of the trivial-extension torch ring `T(S, Q/S_ℳ)`: the elements whose
`S`-component lies in `ℳ`.  A nonzero `a ∈ ℳ` kills `a⁻¹ + S_ℳ ≠ 0`. -/
theorem R_145_mem_zeroDivisors_iff (x : R_145 prm) :
    x ∈ zeroDivisors (R_145 prm) ↔ TrivSqZeroExt.fst x ∈ M144 prm := by
  have : Nontrivial (Mod145 prm) := Mod145_nontrivial
  have hinj : Function.Injective (algebraMap (R_144 prm) (Q145 prm)) := IsFractionRing.injective
      (R_144 prm) (Q145 prm)
  change x ∈ zeroDivisors (TrivSqZeroExt (R_144 prm) (Mod145 prm)) ↔ _
  rw [mem_zeroDivisors_trivSqZeroExt_iff]
  constructor
  · rintro ⟨m, hm, h⟩
    by_contra ha
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    apply hm
    have h' : (TrivSqZeroExt.fst x • (Submodule.Quotient.mk q : Q145 prm ⧸
        (Subalgebra.toSubmodule (Sloc145 prm)))) = 0 := h
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h'
    change (Submodule.Quotient.mk q : Q145 prm ⧸ (Subalgebra.toSubmodule (Sloc145 prm))) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have h := h'
    exact R_145_mem_Sloc_of_smul ha (by rw [← Algebra.smul_def]; exact h)
  · intro ha
    by_cases ha0 : TrivSqZeroExt.fst x = 0
    · obtain ⟨m, hm⟩ := exists_ne (0 : Mod145 prm)
      exact ⟨m, hm, by rw [ha0, zero_smul]⟩
    have hq0 : algebraMap (R_144 prm) (Q145 prm) (TrivSqZeroExt.fst x) ≠ 0 := by
      intro h0
      exact ha0 (hinj (by simpa using h0))
    refine ⟨(Submodule.Quotient.mk (algebraMap (R_144 prm) (Q145 prm) (TrivSqZeroExt.fst x))⁻¹ :
      Q145 prm ⧸ (Subalgebra.toSubmodule (Sloc145 prm))), ?_, ?_⟩
    · intro hmem
      change (Submodule.Quotient.mk _ :
        Q145 prm ⧸ (Subalgebra.toSubmodule (Sloc145 prm))) = 0 at hmem
      rw [Submodule.Quotient.mk_eq_zero] at hmem
      obtain ⟨b, s, hs, heq⟩ := mem_Sloc145.mp hmem
      have hs0 : algebraMap (R_144 prm) (Q145 prm) s ≠ 0 := by
        intro h0
        have h0' : s = 0 := hinj (by rw [h0, map_zero])
        exact hs (h0' ▸ (M144 prm).zero_mem)
      have key : algebraMap (R_144 prm) (Q145 prm) s = algebraMap (R_144 prm) (Q145 prm) (b *
          TrivSqZeroExt.fst x) := by
        field_simp at heq
        rw [map_mul]
        linear_combination heq
      exact hs (hinj key ▸ (M144 prm).mul_mem_left b ha)
    · change (TrivSqZeroExt.fst x • (Submodule.Quotient.mk _ : Q145 prm ⧸
        (Subalgebra.toSubmodule (Sloc145 prm)))) = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def,
        mul_inv_cancel₀ hq0]
      exact Subalgebra.one_mem _

/-- `zeroDivisors (R_145 prm)` as a set (`R_145_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_145_zeroDivisors_eq :
    (zeroDivisors (R_145 prm) : Set (R_145 prm)) =
      {x : R_145 prm | TrivSqZeroExt.fst x ∈ M144 prm} :=
  Set.ext fun y => R_145_mem_zeroDivisors_iff (x := y)

/-- An element `a` of `R_144` kills a nonzero element of `Q/S_ℳ` exactly when `a ∈ ℳ`. -/
theorem R_145_exists_smul_eq_zero_iff (a : R_144 prm) :
    (∃ m : Mod145 prm, m ≠ 0 ∧ a • m = 0) ↔ a ∈ M144 prm := by
  have : Nontrivial (Mod145 prm) := Mod145_nontrivial
  have h := R_145_mem_zeroDivisors_iff (TrivSqZeroExt.inl a : TrivSqZeroExt (R_144 prm)
      (Mod145 prm))
  change (TrivSqZeroExt.inl a : TrivSqZeroExt (R_144 prm) (Mod145 prm)) ∈
    zeroDivisors (TrivSqZeroExt (R_144 prm) (Mod145 prm)) ↔ _ at h
  rw [mem_zeroDivisors_trivSqZeroExt_iff, TrivSqZeroExt.fst_inl] at h
  exact h

/-- **`SUB_6` (singular ideal) for `RING_000145`**: the elements whose `R_144`-entry lies in `ℳ`.
If `x.fst ∉ ℳ` it acts injectively on `Q/S_ℳ`, so `ann(x)` misses `R·(0, m)`.  If `x.fst ∈ ℳ`,
every nonzero `(c, m)` has a nonzero multiple killed by `x`: `(0, m'')·(c, m) = (0, n)` for `c ≠ 0`
(divisibility, `n ≠ 0` with `x.fst • n = 0`), and for `c = 0` uniseriality compares `R m` with the
kernel of `x.fst`. -/
theorem R_145_mem_singularIdeal_iff (x : R_145 prm) :
    x ∈ singularIdeal (R_145 prm) ↔ TrivSqZeroExt.fst x ∈ M144 prm := by
  have : Nontrivial (Mod145 prm) := Mod145_nontrivial
  let T := TrivSqZeroExt (R_144 prm) (Mod145 prm)
  have hmul : ∀ (m : Mod145 prm) (y : T), (TrivSqZeroExt.inr m : T) * y =
      TrivSqZeroExt.inr (y.fst • m) := by
    intro m y
    refine TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_mul]; simp) ?_
    rw [TrivSqZeroExt.snd_mul]
    simp [op_smul_eq_smul]
  have hmul' : ∀ (m : Mod145 prm) (y : T), y * (TrivSqZeroExt.inr m : T) =
      TrivSqZeroExt.inr (y.fst • m) := by
    intro m y
    rw [mul_comm]
    exact hmul m y
  rw [mem_singularIdeal]
  constructor
  · intro hx
    obtain ⟨m0, hm0⟩ := exists_ne (0 : Mod145 prm)
    have hK : (Ideal.span {(TrivSqZeroExt.inr m0 : T)} : Ideal (R_145 prm)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact fun h => hm0 (TrivSqZeroExt.inr_injective (h.trans (TrivSqZeroExt.inr_zero _).symm))
    obtain ⟨y, ⟨hyl, hyK⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx _ hK)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hyK
    rw [smul_eq_mul] at hy0 hyl
    change (show T from r) * TrivSqZeroExt.inr m0 ≠ 0 at hy0
    rw [hmul'] at hy0
    have hyl' : (show T from r) * TrivSqZeroExt.inr m0 * (show T from x) = 0 :=
      mem_leftAnnihilator_singleton.mp hyl
    rw [hmul', hmul] at hyl'
    refine (R_145_exists_smul_eq_zero_iff _).mp ⟨r.fst • m0, fun h => hy0 (by
      rw [h, TrivSqZeroExt.inr_zero]), ?_⟩
    have := congrArg TrivSqZeroExt.snd hyl'
    simpa using this
  · intro ha
    obtain ⟨n, hn0, hn⟩ := (R_145_exists_smul_eq_zero_iff _).mpr ha
    refine isEssential_of_forall_exists_smul fun y hy => ?_
    by_cases hc : TrivSqZeroExt.fst (show T from y) = 0
    · have hy' : (show T from y) = TrivSqZeroExt.inr (TrivSqZeroExt.snd (show T from y)) :=
        TrivSqZeroExt.ext (by simpa using hc) (by simp)
      set m := TrivSqZeroExt.snd (show T from y)
      have hm0 : m ≠ 0 := fun h => hy (by
        change (show T from y) = 0
        rw [hy', h, TrivSqZeroExt.inr_zero])
      let K : Submodule (R_144 prm) (Mod145 prm) :=
        LinearMap.ker (TrivSqZeroExt.fst (show T from x) • (LinearMap.id : Mod145 prm →ₗ[R_144 prm]
            (Mod145 prm)))
      rcases Mod145_uniserial (R_144 prm ∙ m) K with hle | hle
      · refine ⟨1, by rwa [one_smul], ?_⟩
        rw [one_smul, mem_leftAnnihilator_singleton]
        change (show T from y) * (show T from x) = 0
        rw [hy', hmul]
        have : TrivSqZeroExt.fst (show T from x) • m = 0 := by
          simpa [K] using hle (Submodule.mem_span_singleton_self m)
        rw [this, TrivSqZeroExt.inr_zero]
      · obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hle (show n ∈ K by simpa [K] using hn))
        refine ⟨(show (R_145 prm) from TrivSqZeroExt.inl s), ?_, ?_⟩
        · change (TrivSqZeroExt.inl s : T) * (show T from y) ≠ 0
          rw [hy', hmul', TrivSqZeroExt.fst_inl, hs]
          exact fun h => hn0 (TrivSqZeroExt.inr_injective (h.trans (TrivSqZeroExt.inr_zero _).symm))
        · rw [smul_eq_mul, mem_leftAnnihilator_singleton]
          change (TrivSqZeroExt.inl s : T) * (show T from y) * (show T from x) = 0
          rw [hy', hmul', TrivSqZeroExt.fst_inl, hs, hmul, hn, TrivSqZeroExt.inr_zero]
    · obtain ⟨w, hw⟩ := Mod145_divisible _ hc n
      refine ⟨(show (R_145 prm) from TrivSqZeroExt.inr w), ?_, ?_⟩
      · change (TrivSqZeroExt.inr w : T) * (show T from y) ≠ 0
        rw [hmul, hw]
        exact fun h => hn0 (TrivSqZeroExt.inr_injective (h.trans (TrivSqZeroExt.inr_zero _).symm))
      · rw [smul_eq_mul, mem_leftAnnihilator_singleton]
        change (TrivSqZeroExt.inr w : T) * (show T from y) * (show T from x) = 0
        rw [hmul, hw, hmul, hn, TrivSqZeroExt.inr_zero]

/-- `singularIdeal (R_145 prm)` as a set (`R_145_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_145_singularIdeal_eq :
    (singularIdeal (R_145 prm) : Set (R_145 prm)) =
      {x : R_145 prm | TrivSqZeroExt.fst x ∈ M144 prm} :=
  Set.ext fun y => R_145_mem_singularIdeal_iff (x := y)

/-- The right singular ideal of the commutative ring `R_145`, read off the left one. -/
@[dart_ring_fact]
theorem R_145_singularIdeal_op_eq :
    (singularIdeal (R_145 prm)ᵐᵒᵖ : Set (R_145 prm)ᵐᵒᵖ) =
      MulOpposite.op '' {x : R_145 prm | TrivSqZeroExt.fst x ∈ M144 prm} :=
  coe_singularIdeal_op_eq _ R_145_singularIdeal_eq

end DartLean
