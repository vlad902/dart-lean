module

public import DartLean.Slop.Completion.AdicBaire
public import DartLean.Slop.Excellence.JTwoDimOne
public import DartLean.Slop.RingProperties.P_138.Def
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section

/-! # The complete normal case of T_101553

Over a local Japanese integrally closed domain, Eisenstein and a normalized trace make the root
spaces (and root ideals) of a nonsquare element of the maximal ideal finitely generated. In the
complete case, the adic Baire argument then gives a principal ideal of definition, and the
maximal ideal is principal by the determinant trick, so the ring is Noetherian.
-/

namespace DartLean.T101553

section RootSpaces

open Polynomial
open scoped BigOperators


private theorem irreducible_radical {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsIntegrallyClosed R] {x : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hx2 : x ∉ IsLocalRing.maximalIdeal R ^ 2)
    {n : ℕ} (hn : 0 < n) :
    Irreducible (X ^ n - C (algebraMap R (FractionRing R) x)) := by
  let m := IsLocalRing.maximalIdeal R
  have hm := monic_X_pow_sub_C x hn.ne'
  have hi : Irreducible (X ^ n - C x) := by
    apply irreducible_of_eisenstein_criterion (P := m) inferInstance
    · simpa [hm.leadingCoeff] using (Ideal.one_notMem m)
    · intro k hk
      have hk' : k < n := by simpa [degree_X_pow_sub_C hn] using hk
      by_cases hk0 : k = 0
      · subst k
        simpa [coeff_X_pow, hn.ne, coeff_sub] using m.neg_mem hx
      · simp [coeff_X_pow, hk'.ne, coeff_C, hk0]
    · simp [degree_X_pow_sub_C hn, hn]
    · simpa [coeff_sub, coeff_X_pow, hn.ne, m] using hx2
    · exact hm.isPrimitive
  simpa using (hm.irreducible_iff_irreducible_map_fraction_map (K := FractionRing R)).mp hi

private theorem integral_trace_component {R F L : Type*}
    [CommRing R] [Field F] [Field L] [Algebra R F] [Algebra F L]
    [Algebra R L] [IsScalarTower R F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    {θ t : L} {n : ℕ} (hn : 0 < n) {a : F} (ha : a ≠ 0)
    (hθ : θ ^ n = algebraMap F L a) (ht : IsIntegral R t) (r : ℕ) :
    IsIntegral R (algebraMap F L (Algebra.trace F L (t / θ ^ r)) * θ ^ r) := by
  let E := AlgebraicClosure L
  apply (isIntegral_algebraMap_iff (B := E)).mp
  rw [map_mul, ← IsScalarTower.algebraMap_apply F L E, trace_eq_sum_embeddings E,
    Finset.sum_mul]
  apply IsIntegral.sum
  intro σ _
  have hσ : IsIntegral R (σ t) := ht.map (σ.restrictScalars R)
  have he : (algebraMap L E θ / σ θ) ^ n = 1 := by
    rw [div_pow, ← map_pow, ← map_pow, hθ, σ.commutes, ← IsScalarTower.algebraMap_apply]
    exact div_self ((_root_.map_ne_zero (algebraMap F E)).mpr ha)
  have hi : IsIntegral R (algebraMap L E θ / σ θ) :=
    IsIntegral.of_pow hn (he ▸ isIntegral_one)
  convert (hσ.mul (hi.pow r)) using 1
  simp [div_eq_mul_inv, mul_pow, mul_comm, mul_left_comm]

private theorem finite_component {R F L : Type*}
    [CommRing R] [Field F] [Field L] [Algebra R F] [Algebra F L]
    [Algebra R L] [IsScalarTower R F L] [FiniteDimensional F L]
    [Module.Finite R (integralClosure R L)] {θ : L} {a : F} {n : ℕ}
    (hn : 0 < n) (hu : IsUnit (n : R)) (ha : a ≠ 0)
    (hθ : θ ^ n = algebraMap F L a) (hdeg : Module.finrank F L = n) (r : ℕ) :
    ∃ D : Submodule R F, D.FG ∧ ∀ c, c ∈ D ↔ IsIntegral R (c ^ n * a ^ r) := by
  classical
  have hθ0 : θ ≠ 0 := by
    rintro he
    exact ((_root_.map_ne_zero (algebraMap F L)).mpr ha) (hθ.symm.trans (by simp [he, hn.ne']))
  have hnF : (n : F) ≠ 0 := by
    simpa using (hu.map (algebraMap R F)).ne_zero
  have hsep : Algebra.IsSeparable F L := by
    by_contra h
    have hzero := DFunLike.congr_fun (Algebra.trace_eq_zero_of_not_isSeparable h)
      (algebraMap F L 1)
    rw [Algebra.trace_algebraMap, hdeg] at hzero
    exact hnF (by simpa using hzero)
  let π : integralClosure R L →ₗ[R] F :=
    { toFun := fun t => Algebra.trace F L (t.val / θ ^ r) / n
      map_add' := by intro s t; simp [add_div]
      map_smul' := by
        intro s t
        change Algebra.trace F L ((s • (t : L)) / _) / _ = s • (_ / _)
        simp only [div_eq_mul_inv, smul_mul_assoc, LinearMap.map_smul_of_tower] }
  refine ⟨π.range, Submodule.fg_range π, fun c => ?_⟩
  have hpow : (algebraMap F L c * θ ^ r) ^ n = algebraMap F L (c ^ n * a ^ r) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm r n, pow_mul, hθ, map_mul, map_pow, map_pow]
  have hiff : IsIntegral R (algebraMap F L c * θ ^ r) ↔ IsIntegral R (c ^ n * a ^ r) := by
    rw [← isIntegral_algebraMap_iff (A := F) (B := L), ← hpow]
    exact ⟨fun h => h.pow n, IsIntegral.of_pow hn⟩
  rw [← hiff]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := hu
    have hi := integral_trace_component hn ha hθ t.property r
    have hiu : IsIntegral R (algebraMap R L (↑u⁻¹ : R)) := isIntegral_algebraMap
    convert hi.mul hiu using 1
    change algebraMap F L (Algebra.trace F L (t.val / θ ^ r) / n) * θ ^ r = _
    rw [map_units_inv, hu, map_natCast, map_div₀, map_natCast, div_eq_mul_inv]
    ac_rfl
  · intro hc
    refine ⟨⟨_, hc⟩, ?_⟩
    change Algebra.trace F L (algebraMap F L c * θ ^ r / θ ^ r) / n = c
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hθ0), Algebra.trace_algebraMap, hdeg, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hnF

/-- For any exponent, the fraction-field elements whose scaled powers are integral
form a finitely generated module. -/
theorem exists_fg_rootSpace {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsIntegrallyClosed R] (hJ : P138.IsJapanese R) {x : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hx2 : x ∉ IsLocalRing.maximalIdeal R ^ 2)
    {n : ℕ} (hn : 0 < n) (hu : IsUnit (n : R)) (r : ℕ) :
    ∃ D : Submodule R (FractionRing R), D.FG ∧ ∀ c, c ∈ D ↔
      IsIntegral R (c ^ n * algebraMap R (FractionRing R) x ^ r) := by
  classical
  let F := FractionRing R
  let a := algebraMap R F x
  let p : F[X] := X ^ n - C a
  let L := AdjoinRoot p
  have hp : Irreducible p := irreducible_radical hx hx2 hn
  let : Fact (Irreducible p) := ⟨hp⟩
  let θ := AdjoinRoot.root p
  have hθ : θ ^ n = algebraMap F L a := by
    apply sub_eq_zero.mp
    change AdjoinRoot.root p ^ n - AdjoinRoot.of p a = 0
    change (AdjoinRoot.mk p X) ^ n - AdjoinRoot.mk p (C a) = 0
    rw [← map_pow, ← map_sub]
    exact AdjoinRoot.mk_self
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx2 (Ideal.zero_mem _)
  have ha : a ≠ 0 := fun h => hx0 <| (IsFractionRing.injective R F) (h.trans (map_zero _).symm)
  have hfin : Module.Finite F L := Module.Finite.of_basis (AdjoinRoot.powerBasis hp.ne_zero).basis
  have hdeg : Module.finrank F L = n := by
    rw [(AdjoinRoot.powerBasis hp.ne_zero).finrank]
    change (X ^ n - C a).natDegree = n
    exact natDegree_X_pow_sub_C ..
  have := hJ L hfin
  exact finite_component hn hu ha hθ hdeg r

section Local

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    (hJ : P138.IsJapanese R) {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R)
    (hx2 : x ∉ IsLocalRing.maximalIdeal R ^ 2)

include hJ hx hx2 in
/-- The elements whose nth power is divisible by a parameter form a finitely generated ideal. -/
theorem exists_fg_rootIdeal {n : ℕ} (hn : 0 < n) (hu : IsUnit (n : R)) :
    ∃ I : Ideal R, I.FG ∧ ∀ y, y ∈ I ↔ x ∣ y ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let F := FractionRing R
  let f := algebraMap R F
  let a := f x
  have ha : a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr (fun e => hx2 (e ▸ zero_mem _))
  obtain ⟨D, hD, hmem⟩ := exists_fg_rootSpace hJ hx hx2 hn hu k
  let μ := DistribSMul.toLinearMap R F a
  let N := D.map μ
  have key (c : F) : (a * c) ^ (k + 1) = a * (c ^ (k + 1) * a ^ k) := by
    rw [mul_pow, pow_succ a]
    ring
  have hN : N ≤ (Algebra.linearMap R F).range := by
    rintro _ ⟨c, hc, rfl⟩
    apply IsIntegrallyClosed.algebraMap_eq_of_integral
    apply IsIntegral.of_pow hn
    change IsIntegral R ((a * c) ^ (k + 1))
    rw [key]
    exact (isIntegral_algebraMap (R := R) (A := F) (x := x)).mul ((hmem c).mp hc)
  let I := N.comap (Algebra.linearMap R F)
  refine ⟨I, ?_, fun y => ?_⟩
  · apply Submodule.fg_of_fg_map_injective (Algebra.linearMap R F) (IsFractionRing.injective R F)
    rw [show I.map (Algebra.linearMap R F) = N from Submodule.map_comap_eq_of_le hN]
    exact hD.map μ
  · constructor
    · rintro ⟨c, hc, he⟩
      change a * c = f y at he
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ((hmem c).mp hc)
      refine ⟨z, IsFractionRing.injective R F ?_⟩
      change f (y ^ (k + 1)) = f (x * z)
      rw [map_pow, map_mul, ← he, key]
      exact congrArg (a * ·) hz.symm
    · rintro ⟨z, hz⟩
      let c := f y / a
      have he : a * c = f y := mul_div_cancel₀ _ ha
      refine ⟨c, (hmem c).mpr ?_, he⟩
      apply IsIntegrallyClosed.isIntegral_iff.mpr
      refine ⟨z, mul_left_cancel₀ ha ?_⟩
      change a * f z = a * (c ^ (k + 1) * a ^ k)
      rw [← key, he, ← map_pow, hz, map_mul]

include hx hx2 in
private theorem rootCoefficient_mem {n : ℕ} (hn : 2 ≤ n) {c : FractionRing R} {b : R}
    (hb : algebraMap R (FractionRing R) b = c ^ n * algebraMap R (FractionRing R) x) :
    b ∈ IsLocalRing.maximalIdeal R := by
  classical
  let F := FractionRing R
  let f := algebraMap R F
  let m := IsLocalRing.maximalIdeal R
  by_contra hb'
  obtain ⟨u, rfl⟩ : IsUnit b := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hb'
  have hu : f (u : R) ≠ 0 := (u.isUnit.map f).ne_zero
  have hc : c ≠ 0 := by
    intro e
    exact hu (hb.trans (by simp [e, zero_pow (by omega : n ≠ 0)]))
  have hinv : f (x * (↑u⁻¹ : R)) = c⁻¹ ^ n := by
    rw [map_mul, map_units_inv, inv_pow]
    change f (↑u : R) = c ^ n * f x at hb
    rw [← div_eq_mul_inv, div_eq_iff hu]
    rw [hb, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul]
  obtain ⟨v, hv⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by omega : 0 < n) (x := c⁻¹) (IsIntegrallyClosed.isIntegral_iff.mpr ⟨_, hinv⟩)
  have he : v ^ n = x * (↑u⁻¹ : R) := by
    apply IsFractionRing.injective R F
    rw [map_pow, hv]
    exact hinv.symm
  have hvm : v ∈ m := Ideal.IsPrime.mem_of_pow_mem inferInstance n (he ▸ m.mul_mem_right _ hx)
  have hv2 : v ^ n ∈ m ^ 2 := Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow hvm n)
  apply hx2
  simpa [he, mul_assoc] using (m ^ 2).mul_mem_right (u : R) hv2

include hJ hx hx2 in
/-- A fraction preserving the maximal ideal is integral. -/
theorem isIntegral_of_preserves_maximalIdeal (c : FractionRing R)
    (hc : ∀ y ∈ IsLocalRing.maximalIdeal R, ∃ z ∈ IsLocalRing.maximalIdeal R,
      algebraMap R (FractionRing R) z = c * algebraMap R (FractionRing R) y) :
    IsIntegral R c := by
  let F := FractionRing R
  let f := algebraMap R F
  let m := IsLocalRing.maximalIdeal R
  obtain ⟨n, hn, hu⟩ : ∃ n : ℕ, 2 ≤ n ∧ IsUnit (n : R) := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (R := R) (a := -(2 : R)) (b := 3)
      (by ring) with h | h
    · exact ⟨2, le_rfl, by simpa using h⟩
    · exact ⟨3, by decide, by simpa using h⟩
  obtain ⟨D, hD, hmem⟩ := exists_fg_rootSpace hJ hx hx2 (by omega : 0 < n) hu 1
  simp only [pow_one] at hmem
  have h1 : (1 : F) ∈ D := (hmem 1).mpr (by simpa using
    (isIntegral_algebraMap (R := R) (A := F) (x := x)))
  apply isIntegral_of_smul_mem_submodule D (fun h => by simp [h] at h1) hD
  intro t ht
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ((hmem t).mp ht)
  have hbm := rootCoefficient_mem hx hx2 hn hb
  have hcpow (k : ℕ) : ∃ z ∈ m, f z = c ^ k * f b := by
    induction k with
    | zero => exact ⟨b, hbm, by simp⟩
    | succ k ih =>
      obtain ⟨v, hv, he⟩ := ih
      obtain ⟨w, hw, hwv⟩ := hc v hv
      exact ⟨w, hw, hwv.trans (by change c * f v = _; rw [he, pow_succ']; ring)⟩
  obtain ⟨z, _, hz⟩ := hcpow n
  apply (hmem _).mpr
  apply IsIntegrallyClosed.isIntegral_iff.mpr
  refine ⟨z, hz.trans ?_⟩
  change c ^ n * f b = (c * t) ^ n * f x
  rw [show f b = t ^ n * f x from hb, mul_pow, mul_assoc]

end Local

end RootSpaces

section Normal

open AdicBaire

open IsLocalRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

/-- At most one-dimensional local domains have maximal radical for every nonzero
nonunit. -/
theorem radical_span_eq_maximalIdeal [Ring.DimensionLEOne R] {x : R}
    (hx : x ∈ maximalIdeal R) (hx0 : x ≠ 0) :
    (Ideal.span {x}).radical = maximalIdeal R := by
  apply le_antisymm
  · exact ((maximalIdeal.isMaximal R).isPrime.radical_le_iff).mpr
      ((Ideal.span_singleton_le_iff_mem (I := maximalIdeal R)).mpr hx)
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P hP => ?_
    have hne : P ≠ ⊥ := by
      intro hbot
      exact hx0 (by simpa [hbot] using hP.1 (Ideal.subset_span (by simp : x ∈ ({x} : Set R))))
    exact (IsLocalRing.eq_maximalIdeal (hP.2.isMaximal_of_ne_bot hne)).ge

omit [IsDomain R] in
private theorem exists_mem_maximalIdeal_not_square [IsHausdorff (maximalIdeal R) R]
    (hm : maximalIdeal R ≠ ⊥) : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 := by
  by_contra! h
  have he : maximalIdeal R ^ 2 = maximalIdeal R :=
    le_antisymm (by simpa using Ideal.pow_le_pow_right (I := maximalIdeal R) (show 1 ≤ 2 by decide)) h
  have hp (n : ℕ) : maximalIdeal R ^ (n + 1) = maximalIdeal R := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, ← pow_two, he]
  exact hm (le_bot_iff.mp fun y hy => by
    apply IsHausdorff.haus' (I := maximalIdeal R) y
    intro n
    simp only [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    cases n with
    | zero => simp
    | succ n => rwa [hp n])

private theorem maximalIdeal_principal_of_pow [IsIntegrallyClosed R]
    (hJ : P138.IsJapanese R) {x : R} (hx : x ∈ maximalIdeal R)
    (hx2 : x ∉ maximalIdeal R ^ 2) (hpow : ∃ n : ℕ, maximalIdeal R ^ n ≤ Ideal.span {x}) :
    (maximalIdeal R).IsPrincipal := by
  classical
  let m := maximalIdeal R
  let F := FractionRing R
  have hx0 : x ≠ 0 := fun h => hx2 (h ▸ zero_mem _)
  have hxF : algebraMap R F x ≠ 0 := (FaithfulSMul.algebraMap_eq_zero_iff R F).not.mpr hx0
  by_cases hm : m ≤ Ideal.span {x}
  · exact ⟨x, le_antisymm hm ((Ideal.span_singleton_le_iff_mem (I := m)).mpr hx)⟩
  let N := Nat.find hpow
  have hn : m ^ N ≤ Ideal.span {x} := Nat.find_spec hpow
  have hN : 0 < N := by
    by_contra! h
    exact hm (le_trans le_top (by simpa [show N = 0 by omega] using hn))
  have hprev : ¬ m ^ (N - 1) ≤ Ideal.span {x} := Nat.find_min hpow (by omega)
  obtain ⟨y, hy, hyx⟩ := IsConcreteLE.not_le_iff_exists.mp hprev
  let c : F := algebraMap R F y / algebraMap R F x
  have mult (t : R) (ht : t ∈ m) : ∃ z : R, y * t = x * z := by
    have H := Ideal.mul_mem_mul hy ht
    rw [← pow_succ, show N - 1 + 1 = N by omega] at H
    exact Ideal.mem_span_singleton'.mp (hn H) |>.imp fun z hz => by simpa [mul_comm] using hz.symm
  have hbad : ∃ t ∈ m, ∃ z ∉ m, y * t = x * z := by
    by_contra H
    have hint : IsIntegral R c := isIntegral_of_preserves_maximalIdeal hJ hx hx2 c (by
      intro t ht
      obtain ⟨z, hz⟩ := mult t ht
      refine ⟨z, by by_contra hz'; exact H ⟨t, ht, z, hz', hz⟩, ?_⟩
      have hh := congrArg (algebraMap R F) hz
      simp only [map_mul] at hh
      dsimp [c]
      field_simp
      linear_combination -hh)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    apply hyx
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨r, ?_⟩
    apply FaithfulSMul.algebraMap_injective R F
    simp only [map_mul]
    change algebraMap R F r = algebraMap R F y / algebraMap R F x at hr
    exact (eq_div_iff hxF).mp hr
  obtain ⟨t, ht, z, hz, heq⟩ := hbad
  refine ⟨t, le_antisymm (fun s hs => ?_) ((Ideal.span_singleton_le_iff_mem (I := m)).mpr ht)⟩
  obtain ⟨w, hw⟩ := mult s hs
  have hratio : s * z = t * w := by
    apply mul_left_cancel₀ hx0
    linear_combination (-s) * heq + t * hw
  obtain ⟨u, hu⟩ := (IsLocalRing.notMem_maximalIdeal.mp hz).exists_right_inv
  exact Ideal.mem_span_singleton'.mpr ⟨w * u, by linear_combination -u * hratio + s * hu⟩

/-- A normal, complete local N-2 domain of dimension at most one is Noetherian. -/
theorem isNoetherianRing_normal [Ring.DimensionLEOne R] [IsIntegrallyClosed R]
    [IsAdicComplete (maximalIdeal R) R] (hJ : P138.IsJapanese R) :
    IsNoetherianRing R := by
  apply IsNoetherianRing.of_prime
  intro P hP
  by_cases hp : P = ⊥
  · subst P
    exact ⟨∅, by simp⟩
  have hPm : P = maximalIdeal R := IsLocalRing.eq_maximalIdeal (hP.isMaximal_of_ne_bot hp)
  have hm : maximalIdeal R ≠ ⊥ := hPm ▸ hp
  obtain ⟨x, hx, hx2⟩ := exists_mem_maximalIdeal_not_square hm
  obtain ⟨d, hd, hu⟩ : ∃ d : ℕ, 1 < d ∧ IsUnit (d : R) := by
    by_cases h : IsUnit (2 : R)
    · exact ⟨2, by decide, by simpa using h⟩
    · refine ⟨3, by decide, ?_⟩
      have hm2 := (IsLocalRing.mem_maximalIdeal _).mpr h
      by_contra hu
      have hm3 := (IsLocalRing.mem_maximalIdeal _).mpr hu
      have hbad := (maximalIdeal R).sub_mem hm3 hm2
      norm_num at hbad
  have hx0 : x ≠ 0 := fun h => hx2 (h ▸ zero_mem _)
  obtain ⟨n, hn⟩ := exists_pow_le_principal (radical_span_eq_maximalIdeal hx hx0) d hd
    (by
      intro e
      obtain ⟨I, hI, hmem⟩ := exists_fg_rootIdeal hJ hx hx2
        (pow_pos (show 0 < d by omega) e) (by exact_mod_cast hu.pow e)
      exact ⟨I, hI, fun y => (hmem y).trans Ideal.mem_span_singleton.symm⟩)
  rw [hPm]
  exact (maximalIdeal_principal_of_pow hJ hx hx2 ⟨n, hn⟩).fg

end Normal

end DartLean.T101553
