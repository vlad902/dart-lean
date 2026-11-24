module

public import DartLean.Slop.Rings.R_66.MatrixPrincipal
public import DartLean.Slop.Rings.R_66.Stafford

@[expose] public section

/-! # The Weyl ideal for the full-corner Ore counterexample

The ideal is defined by the coefficient of the linear term after applying the formal
adjoint. Saturation uses powers of `y - 1`. The order in the differential generator
allows the scalar denominator calculation inside the Weyl algebra itself.
-/

namespace DartLean.R_101678.WeylIdeal

open Polynomial R_66

local instance : IsDomain R_66 := R_66_isDomain

private theorem sig_mul (r s : R_66) : sig (r * s) = sig s * sig r := by
  simp only [sig, map_mul, MulOpposite.unop_mul]

private theorem sig_Ymap (p : ℚ[X]) : sig (Ymap p) = Ymap p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, sig, MulOpposite.unop_add] using congrArg₂ (· + ·) hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Ymap, aeval_X, aeval_C, sig_mul]
    simpa [sig, map_pow, AlgHom.commutes] using (Algebra.commutes c (y ^ n)).symm

/-- Operators whose adjoints never produce a nonzero linear coefficient. -/
def I : Submodule R_66 R_66 where
  carrier := {r | ∀ p : ℚ[X], (rep (sig r) p).coeff 1 = 0}
  zero_mem' := by simp [sig]
  add_mem' {r s} hr hs := by
    intro p
    change ((rep (sig (r + s))) p).coeff 1 = 0
    rw [show sig (r + s) = sig r + sig s by simp [sig], map_add, LinearMap.add_apply,
      coeff_add, hr p, hs p, add_zero]
  smul_mem' r s hs := by
    intro p
    change (rep (sig (r * s)) p).coeff 1 = 0
    rw [sig_mul, map_mul]
    exact hs (rep (sig r) p)

abbrev B := (Module.End R_66 I)ᵐᵒᵖ

def a : R_66 := y - 1

private theorem y_sq_mem : y ^ 2 ∈ I := by
  intro p
  have hSig : sig (y ^ 2) = y ^ 2 := by simp [sig]
  rw [hSig, map_pow, rep_y]
  change (X * (X * p)).coeff 1 = 0
  rw [← mul_assoc, ← pow_two, coeff_X_pow_mul']
  simp

private def i₀ : R_66 := 2 + y * x

private theorem sig_i₀ : sig i₀ = 1 - y * x := by
  unfold i₀
  rw [show sig (2 + y * x) = 2 + sig (y * x) by simp [sig, show (2 : R_66) = 1 + 1 by norm_num], sig_mul]
  simp only [sig, negOpHom_x, negOpHom_y, MulOpposite.unop_op]
  rw [neg_mul, x_mul_y, neg_add, show (2 : R_66) = 1 + 1 by norm_num]
  abel

private theorem i₀_mem : i₀ ∈ I := by
  intro p
  rw [sig_i₀, map_sub, map_mul, rep_y, rep_x]
  simp only [map_one]
  change (p - X * derivative p).coeff 1 = 0
  simp [coeff_X_mul, coeff_derivative]

private theorem y_sq_ne_zero : (y : R_66) ^ 2 ≠ 0 := by
  simpa using (Ymap_ne_zero (p := (X : ℚ[X]) ^ 2) (pow_ne_zero _ X_ne_zero))

theorem i_ne_bot : I ≠ ⊥ := by
  intro h
  exact y_sq_ne_zero ((Submodule.mem_bot R_66).1 (h ▸ y_sq_mem))

theorem prodFree : Nonempty ((I × I) ≃ₗ[R_66] (Fin 2 → R_66)) :=
  (R_66.prod_equiv_of_ne_bot i_ne_bot i_ne_bot).map fun e =>
    e.trans (LinearEquiv.finTwoArrow R_66 R_66).symm

def K : Submodule R_66 R_66 := Submodule.span R_66 {a}

abbrev S := R_66 ⧸ K

def iSurj : I →ₗ[R_66] S := K.mkQ.comp I.subtype

theorem a_ne_zero : a ≠ 0 := by
  simpa [a] using (Ymap_ne_zero (p := (X : ℚ[X]) - 1) (X_sub_C_ne_zero (1 : ℚ)))

private theorem y_sq_sub_one_mem_K : y ^ 2 - 1 ∈ K := by
  have h : y ^ 2 - 1 = (y + 1) * a := by unfold a; noncomm_ring
  rw [h]
  exact K.smul_mem (y + 1) (Submodule.mem_span_singleton_self a)

theorem iSurj_surjective : Function.Surjective iSurj := by
  intro s
  obtain ⟨r, rfl⟩ := K.mkQ_surjective s
  refine ⟨⟨r * y ^ 2, I.smul_mem r y_sq_mem⟩, ?_⟩
  change K.mkQ (r * y ^ 2) = K.mkQ r
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero K).2 (by
    simpa only [smul_eq_mul, mul_sub, mul_one] using K.smul_mem r y_sq_sub_one_mem_K)

private theorem pow_mul_mem_span_Ymap (p : ℚ[X]) (r : R_66) :
    ∃ n : ℕ, (Ymap p) ^ n * r ∈ Submodule.span R_66 {Ymap p} := by
  have hord : ord (Ymap p) = 0 := Nat.eq_zero_of_le_zero (ord_le (by simpa only [zero_add, pow_one] using ady_Ymap p))
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_span (I := ⊤) (f₀ := Ymap p) (by trivial)
    (fun g _ _ => by rw [hord]; exact Nat.zero_le _) (c₀ := p) (by simp [hord]) r (by trivial)
  exact ⟨n, by simpa only [map_pow] using hn⟩

theorem s_locally_nilpotent (s : S) : ∃ n : ℕ, a ^ n • s = 0 := by
  obtain ⟨r, rfl⟩ := K.mkQ_surjective s
  obtain ⟨n, hn⟩ := pow_mul_mem_span_Ymap (X - 1) r
  have ha : Ymap (X - 1) = a := by simp [a, Ymap]
  rw [ha] at hn
  exact ⟨n, by rw [← map_smul]; exact (Submodule.Quotient.mk_eq_zero _).2 hn⟩

private theorem factors_polynomial {r s : R_66} (hr : r ≠ 0) (hs : s ≠ 0)
    (h : adAlg ℚ y (r * s) = 0) : adAlg ℚ y r = 0 ∧ adAlg ℚ y s = 0 := by
  obtain ⟨m, n, hm, hn, hmn⟩ := exists_ad_mul_ne_zero hr hs
  have hsum : m + n = 0 := by
    by_contra hne
    exact hmn (ady_pow_eq_zero_of_le (by simpa only [zero_add, pow_one] using h)
      (Nat.pos_of_ne_zero hne))
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hsum
  simpa only [zero_add, pow_one] using ⟨hm, hn⟩

instance : Nontrivial S := by
  have h : (1 : R_66) ∉ K := by
    intro hh
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hh
    change r * a = 1 at hr
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hr
    obtain ⟨p, rfl⟩ := exists_Ymap_of_ady_eq_zero
      (factors_polynomial hr0 a_ne_zero (by rw [hr, ady_one])).1
    have ha : Ymap (X - 1) = a := by simp [a, Ymap]
    have heq : p * (X - 1) = 1 := Ymap_injective (by simpa only [map_mul, ha, map_one])
    have he := congrArg (Polynomial.eval (1 : ℚ)) heq
    simp at he
  exact ⟨⟨K.mkQ 1, 0, fun he => h ((Submodule.Quotient.mk_eq_zero K).1 he)⟩⟩

private theorem polynomial_mem_iff (p : ℚ[X]) :
    Ymap p ∈ I ↔ (X : ℚ[X]) ^ 2 ∣ p := by
  constructor
  · intro hp
    have h (q : ℚ[X]) : (p * q).coeff 1 = 0 := by
      specialize hp q
      rwa [sig_Ymap, rep_Ymap_apply] at hp
    rw [X_pow_dvd_iff]
    intro j hj
    have h0 : p.coeff 0 = 0 := by simpa [coeff_mul_X] using h X
    have h1 : p.coeff 1 = 0 := by simpa using h 1
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact h0
    · exact h1
  · rintro ⟨q, rfl⟩
    rw [mul_comm, map_mul, map_pow, show Ymap X = y by simp [Ymap]]
    exact I.smul_mem _ y_sq_mem

private theorem pow_mul_eq_mul_y_sq (r : R_66) :
    ∃ n : ℕ, ∃ u : R_66, y ^ (2 * n) * r = u * y ^ 2 := by
  obtain ⟨n, hn⟩ := pow_mul_mem_span_Ymap (X ^ 2) r
  have h : Ymap (X ^ 2) = y ^ 2 := by simp [Ymap]
  rw [h] at hn
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hn
  refine ⟨n, u, ?_⟩
  rw [pow_mul]
  exact hu.symm

private theorem end_mul_formula (f : Module.End R_66 I) (i : I) {n : ℕ} {u : R_66}
    (h : y ^ n * i.val = u * y ^ 2) :
    y ^ n * (f i).val = u * (f ⟨y ^ 2, y_sq_mem⟩).val := by
  have he : y ^ n • i = u • (⟨y ^ 2, y_sq_mem⟩ : I) := Subtype.ext h
  have hf := congrArg (fun z => (f z).val) he
  simpa only [map_smul, Submodule.coe_smul, smul_eq_mul] using hf

private theorem invariant_coeff_one (f : Module.End R_66 I) (h : ℚ[X])
    (hf : ∀ i : I, (f i).val = i.val * Ymap h) : h.coeff 1 = 0 := by
  have hmem : i₀ * Ymap h ∈ I := hf ⟨i₀, i₀_mem⟩ ▸ (f ⟨i₀, i₀_mem⟩).property
  specialize hmem 1
  rw [sig_mul, sig_Ymap, sig_i₀, map_mul, map_sub, map_mul, rep_y, rep_x] at hmem
  simp only [map_one] at hmem
  change (rep (Ymap h) (1 - X * derivative 1)).coeff 1 = 0 at hmem
  simpa [rep_Ymap_apply] using hmem

private theorem isUnit_of_dvd_linear_pow (h : ℚ[X]) (n : ℕ)
    (hd : h ∣ (X - 1) ^ n) (hc : h.coeff 1 = 0) : IsUnit h := by
  have hp : Prime (X - 1 : ℚ[X]) := (show Irreducible (X - 1 : ℚ[X]) by
    simpa using irreducible_X_sub_C (1 : ℚ)).prime
  obtain ⟨m, -, ha⟩ := (dvd_prime_pow hp n).mp hd
  obtain ⟨u, hu⟩ := ha.symm
  obtain ⟨c, hcUnit, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hcu, mul_comm] at hu
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, mul_one] at hu
    rw [← hu]
    exact hcUnit.map C
  · exfalso
    have hz : ((X - 1 : ℚ[X]) ^ m).coeff 1 = 0 := by
      have he := congrArg (fun p : ℚ[X] => p.coeff 1) hu
      rw [coeff_C_mul, hc] at he
      exact (mul_eq_zero.mp he).resolve_left hcUnit.ne_zero
    rw [sub_eq_add_neg, ← C_1, ← map_neg, coeff_X_add_C_pow, Nat.choose_one_right] at hz
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr hm.ne')) hz

theorem isUnit_of_saturated (b : B)
    (hb : ∀ i : I, ∃ n : ℕ, ∃ z : I, MulOpposite.unop b z = a ^ n • i) : IsUnit b := by
  let f := MulOpposite.unop b
  obtain ⟨n, i, hi⟩ := hb ⟨y ^ 2, y_sq_mem⟩
  have hi' : (f i).val = a ^ n * y ^ 2 := congrArg Subtype.val hi
  have hfi : (f i).val ≠ 0 := hi' ▸ mul_ne_zero (pow_ne_zero _ a_ne_zero) y_sq_ne_zero
  obtain ⟨m, u, hu⟩ := pow_mul_eq_mul_y_sq i.val
  have hf := end_mul_formula f i hu
  have hleft : y ^ (2 * m) * (f i).val ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (fun he => y_sq_ne_zero (by simp [he]))) hfi
  have hu0 : u ≠ 0 := by
    intro hz
    exact hleft (by rw [hf, hz, zero_mul])
  have hp0 : (f ⟨y ^ 2, y_sq_mem⟩).val ≠ 0 := by
    intro hz
    exact hleft (by rw [hf, hz, mul_zero])
  have hl (v : ℕ) : y ^ v * a ^ n * y ^ 2 = Ymap (X ^ v * (X - 1) ^ n * X ^ 2) := by
    simp [a, Ymap]
  have hpoly' : adAlg ℚ y (u * (f ⟨y ^ 2, y_sq_mem⟩).val) = 0 := by
    rw [← hf, hi', ← mul_assoc, hl, ady_Ymap]
  obtain ⟨p, hp⟩ := exists_Ymap_of_ady_eq_zero (factors_polynomial hu0 hp0 hpoly').2
  have hmember : Ymap p ∈ I := hp ▸ (f ⟨y ^ 2, y_sq_mem⟩).property
  obtain ⟨h, he⟩ := (polynomial_mem_iff p).mp hmember
  have hp' : (f ⟨y ^ 2, y_sq_mem⟩).val = y ^ 2 * Ymap h := by
    rw [hp, he, map_mul, map_pow]
    simp [Ymap]
  have hf' (j : I) : (f j).val = j.val * Ymap h := by
    obtain ⟨k, v, hv⟩ := pow_mul_eq_mul_y_sq j.val
    have hf'' := end_mul_formula f j hv
    rw [hp', ← mul_assoc, ← hv, mul_assoc] at hf''
    exact mul_left_cancel₀ (pow_ne_zero _ (fun he => y_sq_ne_zero (by simp [he]))) hf''
  have hh0 : Ymap h ≠ 0 := by
    intro hz
    exact hfi (by rw [hf' i, hz, mul_zero])
  have hi0 : i.val ≠ 0 := by
    intro hz
    exact hfi (by rw [hf' i, hz, zero_mul])
  have hiPoly : adAlg ℚ y (i.val * Ymap h) = 0 := by
    rw [← hf' i, hi', ← one_mul (a ^ n), ← pow_zero y, hl, ady_Ymap]
  obtain ⟨q, hq⟩ := exists_Ymap_of_ady_eq_zero (factors_polynomial hi0 hh0 hiPoly).1
  have hqmem : Ymap q ∈ I := hq ▸ i.property
  obtain ⟨g, hg⟩ := (polynomial_mem_iff q).mp hqmem
  have hd : h ∣ (X - 1) ^ n := by
    have hh : Ymap (q * h) = Ymap ((X - 1) ^ n * X ^ 2) := by
      rw [map_mul, ← hq, ← hf' i, hi']
      simpa only [pow_zero, one_mul] using hl 0
    have hh' := Ymap_injective hh
    rw [hg, mul_assoc, mul_comm ((X - 1) ^ n)] at hh'
    have hfin := mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℚ))) hh'
    exact ⟨g, hfin.symm.trans (mul_comm _ _)⟩
  have hunit := isUnit_of_dvd_linear_pow h n hd (invariant_coeff_one f h hf')
  obtain ⟨c, hc, hch⟩ := Polynomial.isUnit_iff.mp hunit
  have hf'' (j : I) : f j = c • j := by
    apply Subtype.ext
    rw [hf', ← hch]
    have hcomm := Algebra.commutes c j.val
    simpa [Ymap, Algebra.smul_def] using hcomm.symm
  rw [← isUnit_unop]
  apply (Module.End.isUnit_iff _).mpr
  have hbij : Function.Bijective (fun j : I => c • j) :=
    (LinearEquiv.smulOfNeZero ℚ I c hc.ne_zero).bijective
  change Function.Bijective (fun j : I => f j)
  simpa only [hf''] using hbij

end DartLean.R_101678.WeylIdeal
