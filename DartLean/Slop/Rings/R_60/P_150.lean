module

public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.Rings.R_60.Primes
public import DartLean.Slop.Completion.PuiseuxAlgebra

@[expose] public section

namespace DartLean

/-! # `RING_000060` is not Henselian (`PROP_000150`)

`T² − T + X` has the simple root `0` mod `𝔪`, so a Henselian `R_60` would contain a root `y`.
Writing `y = s/t` with `s, t ∈ k[M]`, all exponents lie in `(1/N)ℕ` for a common `N`, so
`s, t` come from polynomials `ŝ, t̂ ∈ k[Z]`, `Z = X^{1/N}`, with `ŝ² − ŝ t̂ + Z^N t̂² = 0`.  In the
fraction field of the UFD `k[Z]`, `y = a/b` in lowest terms gives `b ∣ a²`, so `y ∈ k[Z]`; replacing
`y` by `1 − y` if needed, `y(0) = 0`, and then `1 − y` is coprime to `Z` and divides `Z^N`, hence a
constant, forcing `y = 0` and `Z^N = 0`.  Any characteristic. -/

namespace R60Hensel

open Polynomial

variable {k : Type*} [Field k]

theorem false_of_coeff_zero {N : ℕ} {q : k[X]} (hq : q.coeff 0 = 0)
    (h : q ^ 2 - q + X ^ N = 0) : False := by
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr hq
  have hcop : IsCoprime (1 - q) (X ^ N : k[X]) := by
    refine IsCoprime.pow_right ⟨1, r, ?_⟩
    rw [hr]; ring
  have hdvd : (1 - q) ∣ X ^ N := ⟨q, by linear_combination h⟩
  obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp (hcop.isUnit_of_dvd' dvd_rfl hdvd)
  have hqC : q = C (1 - c) := by rw [map_sub, hc.2, map_one]; ring
  have hq0 : q = 0 := by
    rw [hqC, ← coeff_C_zero (a := 1 - c), ← hqC, hq, map_zero]
  rw [hq0] at h
  simp at h

theorem false_of_poly {N : ℕ} (hN : N ≠ 0) {p : k[X]} (h : p ^ 2 - p + X ^ N = 0) : False := by
  have h0 := congrArg (eval 0) h
  simp only [eval_add, eval_sub, eval_pow, eval_X, zero_pow hN, add_zero, eval_zero] at h0
  rw [← coeff_zero_eq_eval_zero] at h0
  rcases mul_eq_zero.mp (show p.coeff 0 * (p.coeff 0 - 1) = 0 by linear_combination h0) with
    h1 | h1
  · exact false_of_coeff_zero h1 h
  · refine false_of_coeff_zero (q := 1 - p) ?_ (by linear_combination h)
    rw [AddMonoidAlgebra.coeff_sub_apply, AddMonoidAlgebra.coeff_one_zero]; linear_combination -h1

/-- **`T² − T + Z^N` has no root in `k(Z)`** (`N ≥ 1`), in cleared-denominator form. -/
theorem false_of_frac {N : ℕ} (hN : N ≠ 0) {s t : k[X]} (ht : t ≠ 0)
    (h : s ^ 2 - s * t + X ^ N * t ^ 2 = 0) : False := by
  let K := FractionRing k[X]
  set y : K := algebraMap k[X] K s / algebraMap k[X] K t
  have ht' : algebraMap k[X] K t ≠ 0 := (IsFractionRing.injective k[X] K).ne_iff.mpr ht |>.trans_eq
    (map_zero _) |> fun h => by simpa using h
  have hyt : y * algebraMap k[X] K t = algebraMap k[X] K s := div_mul_cancel₀ _ ht'
  have hy : y ^ 2 - y + algebraMap k[X] K (X ^ N) = 0 := by
    have h1 := congrArg (algebraMap k[X] K) h
    simp only [map_add, map_sub, map_mul, map_pow, map_zero] at h1
    have h2 : (y ^ 2 - y + algebraMap k[X] K (X ^ N)) * (algebraMap k[X] K t) ^ 2 = 0 := by
      rw [map_pow, ← h1, ← hyt]; ring
    exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 ht')
  set n := IsFractionRing.num k[X] y
  set d := (IsFractionRing.den k[X] y : k[X])
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den k[X] y).property
  have hd0' : algebraMap k[X] K d ≠ 0 := by
    simpa using (IsFractionRing.injective k[X] K).ne hd0
  have hnd : algebraMap k[X] K n / algebraMap k[X] K d = y := IsFractionRing.mk'_num_den' k[X] y
  have heq : n ^ 2 - n * d + X ^ N * d ^ 2 = 0 := by
    apply IsFractionRing.injective k[X] K
    have hyd : y * algebraMap k[X] K d = algebraMap k[X] K n := by
      rw [← hnd]; exact div_mul_cancel₀ _ hd0'
    simp only [map_add, map_sub, map_mul, map_pow, map_zero]
    rw [← hyd]
    rw [map_pow] at hy
    linear_combination (algebraMap k[X] K d) ^ 2 * hy
  have hdu : IsUnit d := by
    refine (IsFractionRing.num_den_reduced k[X] y).pow_left (m := 2) ?_ dvd_rfl
    exact ⟨n - X ^ N * d, by linear_combination heq⟩
  obtain ⟨w, hw⟩ := hdu
  set p := n * ↑w⁻¹
  have hnp : n = p * d := by
    simp only [p, mul_assoc, ← hw, Units.inv_mul, mul_one]
  have hp : p ^ 2 - p + X ^ N = 0 := by
    have : d ^ 2 * (p ^ 2 - p + X ^ N) = 0 := by
      rw [hnp] at heq; linear_combination heq
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hd0)
  exact false_of_poly hN hp

end R60Hensel

namespace R_60

open R_60 R_60

variable {prm : Param}

theorem exists_common_den (F : Finset ℚ≥0) (hF : ∀ a ∈ F, a ∈ M prm) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ∈ F, ∃ n : ℕ, N • a = n := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a F _ ih =>
    obtain ⟨N, hN, hF'⟩ := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    obtain ⟨b, hb, n, hn⟩ := exists_nsmul_eq_natCast (hF a (Finset.mem_insert_self a F))
    refine ⟨b * N, Nat.mul_pos hb hN, fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ⟨N * n, by rw [mul_comm b N, mul_smul, hn]; simp [nsmul_eq_mul]⟩
    · obtain ⟨m, hm⟩ := hF' c hc
      exact ⟨b * m, by rw [mul_smul, hm]; simp [nsmul_eq_mul]⟩

theorem f_apply (N n : ℕ) : DartLean.PuiseuxAlgebra.divD N n = n * (N : ℚ≥0)⁻¹ := rfl

theorem f_injective {N : ℕ} (hN : N ≠ 0) : Function.Injective (DartLean.PuiseuxAlgebra.divD N) := by
  intro a b h
  rw [f_apply, f_apply] at h
  have hN' : ((N : ℚ≥0))⁻¹ ≠ 0 := by simpa using hN
  exact_mod_cast mul_right_cancel₀ hN' h

theorem mem_range_f {N : ℕ} (hN : N ≠ 0) {a : ℚ≥0} {n : ℕ} (h : N • a = n) : a ∈ Set.range (DartLean.PuiseuxAlgebra.divD N) :=
  ⟨n, by
    rw [f_apply, ← h, nsmul_eq_mul, mul_comm, ← mul_assoc, inv_mul_cancel₀ (by simpa using hN),
      one_mul]⟩

/-- `k[Z] → k[ℚ≥0]`, `Z ↦ X^{1/N}`. -/
noncomputable def ψ (prm : Param) (N : ℕ) : Polynomial prm.k →+* Amb prm :=
  (AddMonoidAlgebra.mapDomainRingHom prm.k (DartLean.PuiseuxAlgebra.divD N)).comp
    (RingHom.id (AddMonoidAlgebra prm.k ℕ))

theorem ψ_injective {N : ℕ} (hN : N ≠ 0) : Function.Injective (ψ prm N) :=
  (AddMonoidAlgebra.mapDomain_injective (f_injective hN)).comp
    Function.injective_id

theorem ψ_lift {N : ℕ} (hN : N ≠ 0) (x : Amb prm) (hx : ↑x.coeff.support ⊆ Set.range (DartLean.PuiseuxAlgebra.divD N)) :
    ψ prm N ((RingEquiv.refl (AddMonoidAlgebra prm.k ℕ)).symm
      (AddMonoidAlgebra.comapDomain (DartLean.PuiseuxAlgebra.divD N) (f_injective hN) x)) = x := by
  simp only [ψ, RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, RingEquiv.symm_refl,
    RingEquiv.refl_apply, AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_comapDomain hx (f_injective hN)

theorem ψ_X_pow {N : ℕ} (hN : N ≠ 0) : ψ prm N (Polynomial.X ^ N) = mono prm 1 := by
  simp only [ψ, RingHom.coe_comp, Function.comp_apply, RingHom.id_apply,
    AddMonoidAlgebra.mapDomainRingHom_apply]
  rw [Polynomial.X_pow_eq_monomial]
  erw [AddMonoidAlgebra.mapDomain_single]
  rw [f_apply, mul_inv_cancel₀ (by simpa using hN)]
  rfl

end R_60

open R_60 R_60 in
/-- **`RING_000060` is not Henselian** (`PROP_000150`): `T² − T + X` has the simple root `0`
mod `𝔪` but no root in `R_60`. -/
@[dart_ring_property]
theorem not_P_150_R_60 (prm : R_60.Param) : ¬ P_150 (R_60 prm) := by
  rintro ⟨_, hH⟩
  set x := R_60.X prm
  set F : Polynomial (R_60 prm) := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C x
  have hFm : F.Monic := by
    simp only [F]
    monicity!
  have hx : x ∈ IsLocalRing.maximalIdeal (R_60 prm) :=
    (IsLocalRing.mem_maximalIdeal _).mpr R_60.X_not_isUnit
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian F hFm 0 (by simpa [F] using hx)
    (by simp [F])
  have ha' : a ^ 2 - a + x = 0 := by simpa [F] using ha
  obtain ⟨s, t, rfl⟩ := IsLocalization.exists_mk'_eq (T prm) a
  have hspec := IsLocalization.mk'_spec (R_60 prm) s t
  have hS : s ^ 2 - s * t + mS 1 (one_mem_M prm) * t ^ 2 = 0 := by
    apply R_60.algebraMap_injective prm
    simp only [map_add, map_sub, map_mul, map_pow, map_zero]
    rw [← hspec]
    change _ + x * _ = _
    linear_combination (algebraMap (S prm) (R_60 prm) t) ^ 2 * ha'
  have hA : (s : Amb prm) ^ 2 - (s : Amb prm) * t + mono prm 1 * (t : Amb prm) ^ 2 = 0 :=
    congrArg Subtype.val hS
  classical
  obtain ⟨N, hN, hden⟩ := R_60.exists_common_den
    ((s : Amb prm).coeff.support ∪ ((t : S prm) : Amb prm).coeff.support) (fun a ha => by
      rcases Finset.mem_union.mp ha with h | h
      · exact mem_S_iff.mp s.property h
      · exact mem_S_iff.mp (t : S prm).property h)
  have hN0 : N ≠ 0 := hN.ne'
  have hrange : ∀ y : S prm, (∀ a ∈ (y : Amb prm).coeff.support,
      a ∈ (s : Amb prm).coeff.support ∪ ((t : S prm) : Amb prm).coeff.support) →
      ↑(y : Amb prm).coeff.support ⊆ Set.range (DartLean.PuiseuxAlgebra.divD N) := fun y hy a ha => by
    obtain ⟨n, hn⟩ := hden a (hy a ha)
    exact R_60.mem_range_f hN0 hn
  set sh := (RingEquiv.refl (AddMonoidAlgebra prm.k ℕ)).symm
    (AddMonoidAlgebra.comapDomain (DartLean.PuiseuxAlgebra.divD N) (R_60.f_injective hN0) (s : Amb prm))
  set th := (RingEquiv.refl (AddMonoidAlgebra prm.k ℕ)).symm
    (AddMonoidAlgebra.comapDomain (DartLean.PuiseuxAlgebra.divD N) (R_60.f_injective hN0)
      ((t : S prm) : Amb prm))
  have hs : R_60.ψ prm N sh = s :=
    R_60.ψ_lift hN0 _ (hrange s fun a ha => Finset.mem_union_left _ ha)
  have ht : R_60.ψ prm N th = (t : S prm) :=
    R_60.ψ_lift hN0 _ (hrange t fun a ha => Finset.mem_union_right _ ha)
  have ht0 : th ≠ 0 := by
    intro h0
    have h1 : ((t : S prm) : Amb prm) = 0 := by rw [← ht, h0, map_zero]
    have h2 : (t : S prm) = 0 := Subtype.ext h1
    exact R_60.zero_notMem_T (h2 ▸ t.property)
  have hpoly : sh ^ 2 - sh * th + Polynomial.X ^ N * th ^ 2 = 0 := by
    apply R_60.ψ_injective (prm := prm) hN0
    simp only [map_add, map_sub, map_mul, map_pow, map_zero, hs, ht, R_60.ψ_X_pow hN0]
    exact hA
  exact R60Hensel.false_of_frac hN0 ht0 hpoly

end DartLean
