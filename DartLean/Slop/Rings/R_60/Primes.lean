module

public import DartLean.Slop.Rings.R_60.P_23
public import DartLean.Slop.Rings.R_60.P_124
public import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

/-! # Prime ideals and monomial bookkeeping for `RING_000060`

Grams' ring `R = k[M]_T` (`T` = elements of nonzero constant term).  This file proves:

* `exists_nsmul_eq_natCast`: every `m ∈ M` has a positive multiple that is a natural number, so
  `k[M]` is **integral over `k[X]`** (`isIntegral_D1`);
* `algebraMap_X_mem`: every nonzero prime `P` of `R` contains `X` — `P ∩ k[M] ≠ 0` meets `k[X]`
  (going up), in an element `Xⁿ·w` with `w(0) ≠ 0`, so `Xⁿ ∈ P`;
* `eq_maximalIdeal_of_ne_bot` / `dimensionLEOne`: `Spec R = {0, 𝔪}`, since every `Xᵐ` (`m > 0`)
  has a power `Xⁿ`, `n ≥ 1`;
* `suppIdeal` / `mem_of_mono_mem_map`: for an upward-closed exponent set `A` (`A + M ⊆ A`), the
  ideal of `k[M]` of elements supported in `A`; a monomial `Xᵃ` in its extension to `R` has
  `a ∈ A` (clear the unit denominator and read off the coefficient of `Xᵃ`). -/

namespace DartLean

namespace R_60

open R_60 AddMonoidAlgebra

variable {prm : Param}

/-- The monomial `Xᵐ` as an element of `S = k[M]`. -/
noncomputable def mS (m : ℚ≥0) (hm : m ∈ M prm) : S prm := ⟨mono prm m, mono_mem_S hm⟩

theorem one_mem_M (prm : Param) : (1 : ℚ≥0) ∈ M prm := by
  simpa [dy] using dy_mem_M prm 0

theorem mono_nsmul (n : ℕ) (m : ℚ≥0) : mono prm (n • m) = mono prm m ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, mono_add, ih, pow_succ]

theorem mS_add {a b : ℚ≥0} (ha : a ∈ M prm) (hb : b ∈ M prm) :
    mS (a + b) ((M prm).add_mem ha hb) = mS a ha * mS b hb :=
  Subtype.ext (mono_add a b)

theorem mS_nsmul (n : ℕ) {a : ℚ≥0} (ha : a ∈ M prm) :
    mS (n • a) ((M prm).nsmul_mem ha n) = mS a ha ^ n :=
  Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact mono_nsmul n a)

theorem mS_eq {a b : ℚ≥0} (h : a = b) (ha : a ∈ M prm) (hb : b ∈ M prm) : mS a ha = mS b hb := by
  subst h; rfl

theorem constTerm_mS {m : ℚ≥0} (hm : m ∈ M prm) (h0 : m ≠ 0) : constTerm prm (mS m hm) = 0 := by
  rw [mS, constTerm_mono hm, ite_eq_right_iff.mpr (fun h => absurd h h0)]

theorem natCast_mem_M (prm : Param) (n : ℕ) : (n : ℚ≥0) ∈ M prm := by
  simpa using (M prm).nsmul_mem (one_mem_M prm) n

/-- Every element of `M` has a positive multiple in `ℕ`. -/
theorem exists_nsmul_eq_natCast {m : ℚ≥0} (hm : m ∈ M prm) :
    ∃ b : ℕ, 0 < b ∧ ∃ n : ℕ, b • m = n := by
  induction hm using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have hp : 0 < (prm.p i : ℕ) := (prm.p i).property.1.pos
    refine ⟨2 ^ i * (prm.p i : ℕ), by positivity, 1, ?_⟩
    have hne : ((2 : ℚ≥0) ^ i * ((prm.p i : ℕ) : ℚ≥0)) ≠ 0 := by positivity
    rw [nsmul_eq_mul, gen]
    push_cast
    rw [mul_inv_cancel₀ hne]
  | zero => exact ⟨1, one_pos, 0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨b, hb, n, hn⟩ := ihx
    obtain ⟨b', hb', n', hn'⟩ := ihy
    refine ⟨b * b', Nat.mul_pos hb hb', b' * n + b * n', ?_⟩
    rw [smul_add, mul_comm b b', mul_smul, hn, mul_comm b' b, mul_smul, hn']
    push_cast
    simp [nsmul_eq_mul]

/-! ### Integrality over `k[X]` -/

/-- `ℕ ⊆ ℚ≥0` as an additive submonoid. -/
noncomputable abbrev natSub : AddSubmonoid ℚ≥0 := AddMonoidHom.mrange (Nat.castAddMonoidHom ℚ≥0)

theorem mem_natSub {q : ℚ≥0} : q ∈ natSub ↔ ∃ n : ℕ, (n : ℚ≥0) = q := Iff.rfl

/-- `k[X] ⊆ S`. -/
noncomputable def D1 (prm : Param) : Subalgebra prm.k (S prm) :=
  Algebra.adjoin prm.k {mS 1 (one_mem_M prm)}

theorem support_subset_of_mem_D1 {d : S prm} (hd : d ∈ D1 prm) :
    ↑(d : Amb prm).coeff.support ⊆ (natSub : Set ℚ≥0) := by
  induction hd using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    intro a ha
    have : a = 1 := by
      have h := Finset.mem_coe.mp ha
      change a ∈ (mono prm 1).coeff.support at h
      rwa [R_60.mono_coeff_support, Finset.mem_singleton] at h
    exact ⟨1, by simp [this]⟩
  | algebraMap r =>
    intro a ha
    have h := Finset.mem_coe.mp ha
    change a ∈ (algebraMap prm.k (Amb prm) r).coeff.support at h
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply] at h
    have : a = 0 := by
      simpa using Finsupp.support_single_subset h
    exact ⟨0, by simp [this]⟩
  | add x y _ _ hx hy =>
    intro a ha
    have h := Finsupp.support_add (Finset.mem_coe.mp ha)
    rcases Finset.mem_union.mp h with h | h
    · exact hx h
    · exact hy h
  | mul x y _ _ hx hy =>
    classical
    intro a ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp
      (support_coeff_mul_subset (x : Amb prm) (y : Amb prm) (Finset.mem_coe.mp ha))
    exact natSub.add_mem (hx hb) (hy hc)

/-- **`S = k[M]` is integral over `k[X]`.** -/
theorem isIntegral_D1 (s : S prm) : IsIntegral (D1 prm) s := by
  obtain ⟨x, hx⟩ := s
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    obtain ⟨b, hb, n, hn⟩ := exists_nsmul_eq_natCast hm
    refine IsIntegral.of_pow hb ?_
    have hX : (mS 1 (one_mem_M prm)) ^ n ∈ D1 prm := pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) n
    have : (⟨mono prm m, mono_mem_S hm⟩ : S prm) ^ b =
        algebraMap (D1 prm) (S prm) ⟨_, hX⟩ := by
      apply Subtype.ext
      change mono prm m ^ b = (mS 1 (one_mem_M prm) ^ n : S prm)
      rw [← mono_nsmul, hn, ← mS_nsmul n (one_mem_M prm)]
      simp [mS]
    rw [this]
    exact isIntegral_algebraMap
  | algebraMap r =>
    have : (⟨algebraMap prm.k (Amb prm) r, Subalgebra.algebraMap_mem _ r⟩ : S prm) =
        algebraMap (D1 prm) (S prm) (algebraMap prm.k (D1 prm) r) := rfl
    rw [this]
    exact isIntegral_algebraMap
  | add x y hx hy ihx ihy => exact ihx.add ihy
  | mul x y hx hy ihx ihy => exact ihx.mul ihy

/-! ### Every nonzero prime contains `X` -/

/-- `X` as an element of `R_60`. -/
noncomputable def X (prm : Param) : R_60 prm := algebraMap (S prm) (R_60 prm) (mS 1 (one_mem_M prm))

/-- Factor `d = Xᵃ · w` with `a` the least exponent of `d`. -/
theorem eq_mono_mul_divOf (d : Amb prm) (hne : d.coeff.support.Nonempty) :
    d = mono prm (d.coeff.support.min' hne) * divOf d (d.coeff.support.min' hne) := by
  set a := d.coeff.support.min' hne
  have hmod : modOf d a = 0 := by
    ext g
    by_cases hg : ∃ e, g = a + e
    · rw [coeff_modOf_of_exists_add _ _ _ hg]; rfl
    · rw [coeff_modOf_of_not_exists_add _ _ _ hg]
      by_contra hne'
      exact hg ⟨g - a, (add_tsub_cancel_of_le (Finset.min'_le _ _
        (Finsupp.mem_support_iff.mpr hne'))).symm⟩
  have h := divOf_add_modOf d a
  rw [hmod, add_zero] at h
  rw [mono]
  exact h.symm

theorem algebraMap_X_mem (P : Ideal (R_60 prm)) [hP : P.IsPrime] (hP0 : P ≠ ⊥) : X prm ∈ P := by
  classical
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨s, t, rfl⟩ := IsLocalization.exists_mk'_eq (T prm) x
  have hsP : algebraMap (S prm) (R_60 prm) s ∈ P := by
    rw [← IsLocalization.mk'_spec (R_60 prm) s t]
    exact P.mul_mem_right _ hxP
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hx0 (by simp)
  set P' := P.comap (algebraMap (S prm) (R_60 prm))
  have hne := Ideal.under_ne_bot_of_integral_mem (I := P') hs0 hsP (isIntegral_D1 s)
  obtain ⟨d, hdP, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hdP' : algebraMap (S prm) (R_60 prm) (d : S prm) ∈ P := hdP
  have hd0' : ((d : S prm) : Amb prm) ≠ 0 := fun h => hd0 (Subtype.ext (Subtype.ext h))
  have hsupp := support_subset_of_mem_D1 d.property
  set D : Amb prm := ((d : S prm) : Amb prm)
  have hDne : D.coeff.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, Finsupp.support_eq_empty]
    intro h; exact hd0' (by ext g; simp [D, h])
  set a := D.coeff.support.min' hDne with ha
  have haD : a ∈ D.coeff.support := Finset.min'_mem _ _
  obtain ⟨n, hn⟩ := mem_natSub.mp (hsupp haD)
  -- the constant term of `d` vanishes, so `a ≠ 0`
  have hc0 : constTerm prm (d : S prm) = 0 := by
    by_contra hc
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hdP' ((DartLean.R_60.isUnit_algebraMap_iff prm _).mpr hc))
  have ha0 : a ≠ 0 := by
    intro h
    rw [constTerm_apply] at hc0
    exact Finsupp.mem_support_iff.mp (h ▸ haD) hc0
  have hn0 : n ≠ 0 := by rintro rfl; exact ha0 (by rw [← hn]; simp)
  -- the cofactor
  set w : Amb prm := divOf D a
  have hwS : w ∈ S prm := by
    rw [mem_S_iff]
    intro e he
    rw [Finset.mem_coe, support_coeff_divOf, Finset.mem_preimage] at he
    obtain ⟨N, hN⟩ := mem_natSub.mp (hsupp he)
    have hle : n ≤ N := by
      have : (n : ℚ≥0) ≤ N := by rw [hn, hN]; exact le_self_add
      exact_mod_cast this
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    have : e = (j : ℚ≥0) := by
      rw [Nat.cast_add, hn] at hN
      exact (add_left_cancel hN).symm
    rw [this]
    exact natCast_mem_M prm _
  have hwT : constTerm prm ⟨w, hwS⟩ ≠ 0 := by
    rw [constTerm_apply]
    change D.coeff (a + 0) ≠ 0
    rw [add_zero]
    exact Finsupp.mem_support_iff.mp haD
  have haM : a ∈ M prm := by rw [← hn]; exact natCast_mem_M prm n
  have hdeq : (d : S prm) = mS a haM * ⟨w, hwS⟩ := Subtype.ext (eq_mono_mul_divOf D hDne)
  rw [hdeq, map_mul] at hdP'
  have hXa : algebraMap (S prm) (R_60 prm) (mS a haM) ∈ P :=
    (hP.mem_or_mem hdP').resolve_right fun h =>
      hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h ((DartLean.R_60.isUnit_algebraMap_iff prm _).mpr hwT))
  have : mS a haM = mS 1 (one_mem_M prm) ^ n := by
    rw [← mS_nsmul n (one_mem_M prm)]
    exact mS_eq (by rw [← hn]; simp) _ _
  rw [this, map_pow] at hXa
  exact hP.mem_of_pow_mem n hXa

/-- If `X ∈ P` (a prime of `S`), every element of `S` is congruent mod `P` to its constant term. -/
theorem sub_constTerm_mem (P : Ideal (S prm)) [hP : P.IsPrime] (hX : mS 1 (one_mem_M prm) ∈ P)
    (s : S prm) : s - algebraMap prm.k (S prm) (constTerm prm s) ∈ P := by
  obtain ⟨x, hx⟩ := s
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (⟨mono prm 0, mono_mem_S hm⟩ : S prm) = 1 := Subtype.ext (by simp)
      rw [h1, map_one, map_one, sub_self]
      exact P.zero_mem
    · have hc : constTerm prm ⟨mono prm m, mono_mem_S hm⟩ = 0 := constTerm_mS hm hm0
      rw [hc, map_zero, sub_zero]
      obtain ⟨b, hb, n, hn⟩ := exists_nsmul_eq_natCast hm
      have hn0 : n ≠ 0 := by
        rintro rfl
        have : b • m = 0 := by simpa using hn
        rw [nsmul_eq_mul, mul_eq_zero] at this
        rcases this with h | h
        · exact hb.ne' (by exact_mod_cast h)
        · exact hm0 h
      have : (⟨mono prm m, mono_mem_S hm⟩ : S prm) ^ b = mS 1 (one_mem_M prm) ^ n := by
        rw [← mS_nsmul n (one_mem_M prm)]
        apply Subtype.ext
        change mono prm m ^ b = mono prm (n • 1)
        rw [← mono_nsmul, hn]; simp
      have h2 : (⟨mono prm m, mono_mem_S hm⟩ : S prm) ^ b ∈ P := by
        rw [this]; exact P.pow_mem_of_mem hX n (Nat.pos_of_ne_zero hn0)
      exact hP.mem_of_pow_mem b h2
  | algebraMap r =>
    have : (⟨algebraMap prm.k (Amb prm) r, Subalgebra.algebraMap_mem _ r⟩ : S prm) =
        algebraMap prm.k (S prm) r := rfl
    rw [this, show constTerm prm (algebraMap prm.k (S prm) r) = r by
      simp [constTerm], sub_self]
    exact P.zero_mem
  | add x y hx hy ihx ihy =>
    have h : (⟨x + y, add_mem hx hy⟩ : S prm) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [h, map_add, map_add, add_sub_add_comm]
    exact P.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    have h : (⟨x * y, mul_mem hx hy⟩ : S prm) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [h, map_mul, map_mul]
    have : (⟨x, hx⟩ : S prm) * ⟨y, hy⟩ - algebraMap prm.k (S prm) (constTerm prm ⟨x, hx⟩) *
        algebraMap prm.k (S prm) (constTerm prm ⟨y, hy⟩) =
        (⟨x, hx⟩ - algebraMap prm.k (S prm) (constTerm prm ⟨x, hx⟩)) * ⟨y, hy⟩ +
        algebraMap prm.k (S prm) (constTerm prm ⟨x, hx⟩) *
          (⟨y, hy⟩ - algebraMap prm.k (S prm) (constTerm prm ⟨y, hy⟩)) := by ring
    rw [this]
    exact P.add_mem (P.mul_mem_right _ ihx) (P.mul_mem_left _ ihy)

/-- **`Spec R_60 = {0, 𝔪}`.** -/
theorem eq_maximalIdeal_of_ne_bot (P : Ideal (R_60 prm)) [hP : P.IsPrime] (hP0 : P ≠ ⊥) :
    P = IsLocalRing.maximalIdeal (R_60 prm) := by
  refine le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) fun x hx => ?_
  obtain ⟨s, t, rfl⟩ := IsLocalization.exists_mk'_eq (T prm) x
  have hX := algebraMap_X_mem P hP0
  have hs : algebraMap (S prm) (R_60 prm) s ∈ P := by
    have hsc : constTerm prm s = 0 := by
      by_contra hc
      apply (IsLocalRing.mem_maximalIdeal _).mp hx
      have hspec := IsLocalization.mk'_spec (R_60 prm) s t
      have hu : IsUnit (IsLocalization.mk' (R_60 prm) s t * algebraMap (S prm) (R_60 prm) t) := by
        rw [hspec]; exact (DartLean.R_60.isUnit_algebraMap_iff prm s).mpr hc
      exact isUnit_of_mul_isUnit_left hu
    have := sub_constTerm_mem (P.comap (algebraMap (S prm) (R_60 prm))) hX s
    rwa [hsc, map_zero, sub_zero] at this
  have hspec := IsLocalization.mk'_spec (R_60 prm) s t
  have htu : algebraMap (S prm) (R_60 prm) t ∉ P := fun h =>
    hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.map_units (R_60 prm) t))
  rw [← hspec] at hs
  exact (hP.mem_or_mem hs).resolve_right htu

theorem dimensionLEOne : Ring.DimensionLEOne (R_60 prm) :=
  ⟨fun {P} hP0 _ => (eq_maximalIdeal_of_ne_bot P hP0) ▸ IsLocalRing.maximalIdeal.isMaximal _⟩

theorem X_ne_zero : X prm ≠ 0 := by
  intro h
  have := R_60.algebraMap_injective prm (h.trans (map_zero _).symm)
  have h2 := congrArg (fun s : S prm => (s : Amb prm).coeff 1) this
  simp [mS, mono, AddMonoidAlgebra.of'] at h2

theorem X_not_isUnit : ¬ IsUnit (X prm) := by
  rw [X, DartLean.R_60.isUnit_algebraMap_iff, constTerm_mS (one_mem_M prm) one_ne_zero]
  exact fun h => h rfl

theorem not_isField : ¬ IsField (R_60 prm) := fun h => by
  obtain ⟨b, hb⟩ := h.mul_inv_cancel X_ne_zero
  exact X_not_isUnit (IsUnit.of_mul_eq_one _ hb)

end R_60

end DartLean
