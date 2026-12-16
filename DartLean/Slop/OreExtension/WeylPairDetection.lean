module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Polynomial.Div
public import DartLean.Slop.OreExtension.AdNilpotent

@[expose] public section

/-! # Polynomial annihilators of a Weyl pair -/

namespace DartLean

open Polynomial

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem pow_mem_bounded_span (a : Module.End K V) (v : V)
    (p : K[X]) (hp : p.Monic) (hv : aeval a p v = 0) (n : ℕ) :
    (a ^ n) v ∈ Submodule.span K ((fun i : Fin p.natDegree => (a ^ (i : ℕ)) v) '' Set.univ) := by
  let r := (X ^ n : K[X]) %ₘ p
  have he : aeval a r v = (a ^ n) v := by
    have hh := congrArg (fun q : K[X] => aeval a q v) (modByMonic_add_div (X ^ n : K[X]) p)
    rw [mul_comm p] at hh
    simpa [r, mul_apply_eq_comp, hv] using hh
  rw [← he]
  by_cases hr : r = 0
  · simp [hr]
  have hdeg : r.natDegree < p.natDegree :=
    (natDegree_lt_natDegree_iff hr).mpr (degree_modByMonic_lt _ hp)
  rw [aeval_eq_sum_range' hdeg a, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  rw [Finset.mem_range] at hi
  simp only [Algebra.smul_def, mul_apply_eq_comp, Module.algebraMap_end_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩)

private theorem ad_aeval (x d : Module.End K V) (h : d * x - x * d = 1) (p : K[X]) :
    adAlg K d (aeval x p) = aeval x (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    have hc : adAlg K d (algebraMap K (Module.End K V) c) = 0 := by
      rw [adAlg_apply, ← Algebra.commutes c d, sub_self]
    rw [adAlg_mul, hc, zero_mul, zero_add]
    congr 1
    induction n with
    | zero => simp [adAlg_apply]
    | succ n ih =>
      rw [pow_succ, adAlg_mul, ih, derivative_pow_succ]
      simp only [adAlg_apply, h, mul_one, map_mul, map_add, map_pow, aeval_X,
        map_natCast, map_one, derivative_X]
      simp only [derivative_pow, derivative_X, map_mul, map_natCast, map_pow, aeval_X, mul_one]
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]; noncomm_ring

/-- A nonzero vector cannot have polynomial annihilators in both members of a Weyl pair. -/
theorem weylPair_not_monic_annihilators [CharZero K] (x d : Module.End K V)
    (h : d * x - x * d = 1) {v : V} (hv : v ≠ 0)
    {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (hpx : aeval x p v = 0) (hqd : aeval d q v = 0) : False := by
  let f := aeval x p
  let g := aeval x (derivative p)
  have hc : Commute f g := (Commute.all p (derivative p)).map (aeval x)
  have hdf : d * f - f * d = g := ad_aeval x d h p
  have had (n : ℕ) : d * f ^ n - f ^ n * d = (n : Module.End K V) * (f ^ (n-1) * g) := by
    induction n with
    | zero => simp
    | succ n ih =>
      change adAlg K d (f ^ (n + 1)) = _
      rw [pow_succ, adAlg_mul]
      change (d * f ^ n - f ^ n * d) * f + f ^ n * (d * f - f * d) = _
      rw [ih, hdf, Nat.add_sub_cancel]
      cases n with
      | zero => simp
      | succ n =>
        rw [Nat.add_sub_cancel, mul_assoc (↑(n+1) : Module.End K V), mul_assoc (f ^ n) g f, ← hc.eq, ← mul_assoc (f ^ n) f g, ← pow_succ]
        simp only [Nat.cast_succ, add_mul, one_mul]
  have hnil (j : ℕ) : (f ^ (j+1)) ((d ^ j) v) = 0 := by
    induction j with
    | zero => simpa [f] using hpx
    | succ j ih =>
      have hnext : (f ^ (j+1+1)) ((d ^ j) v) = 0 := by
        rw [pow_succ', mul_apply_eq_comp, ih, map_zero]
      have hcomm := sub_eq_iff_eq_add.mp (had (j+1+1))
      have happ := congrArg (fun t : Module.End K V => t ((d ^ j) v)) hcomm
      rw [Nat.add_sub_cancel, (hc.pow_left (j+1)).eq] at happ
      simp only [mul_apply_eq_comp, LinearMap.add_apply, hnext, ih, map_zero, zero_add] at happ
      simpa only [pow_succ', mul_apply_eq_comp] using happ.symm
  let P := p ^ (q.natDegree + 1)
  have hP (j : Fin q.natDegree) : aeval x P ((d ^ (j : ℕ)) v) = 0 := by
    dsimp [P]
    rw [map_pow, show q.natDegree + 1 = (q.natDegree - j) + (j + 1) by omega,
      pow_add, mul_apply_eq_comp, hnil, map_zero]
  let W := Submodule.span K (Set.range fun ij : ℕ × ℕ => (x ^ ij.1) ((d ^ ij.2) v))
  let W₀ := Submodule.span K
    (Set.range fun ij : Fin P.natDegree × Fin q.natDegree =>
      (x ^ (ij.1 : ℕ)) ((d ^ (ij.2 : ℕ)) v))
  have hWW : W ≤ W₀ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have hj := pow_mem_bounded_span d v q hq hqd j
    have hj' : (d ^ j) v ∈ W₀.comap (x ^ i) := by
      refine (Submodule.span_le.mpr ?_) hj
      rintro _ ⟨k, -, rfl⟩
      change (x ^ i) ((d ^ (k : ℕ)) v) ∈ W₀
      refine (Submodule.span_le.mpr ?_) (pow_mem_bounded_span x _ P (hp.pow _) (hP k) i)
      rintro _ ⟨l, -, rfl⟩
      exact Submodule.subset_span ⟨(l,k), rfl⟩
    exact hj'
  have hW₀W : W₀ ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact Submodule.subset_span ⟨(i,j), rfl⟩
  have : Module.Finite K W := by
    rw [le_antisymm hWW hW₀W]
    exact Module.Finite.span_of_finite K (Set.finite_range _)
  have hx : ∀ w ∈ W, x w ∈ W := by
    refine fun w hw => (Submodule.span_le (p := W.comap x)).mpr ?_ hw
    rintro _ ⟨⟨i,j⟩, rfl⟩
    change x ((x ^ i) ((d ^ j) v)) ∈ W
    rw [← mul_apply_eq_comp, ← pow_succ']
    exact Submodule.subset_span ⟨(i+1,j), rfl⟩
  have hd : ∀ w ∈ W, d w ∈ W := by
    refine fun w hw => (Submodule.span_le (p := W.comap d)).mpr ?_ hw
    rintro _ ⟨⟨i,j⟩, rfl⟩
    have hs := ad_aeval x d h (X ^ i)
    simp only [map_pow, aeval_X, adAlg_apply, derivative_pow, map_mul, map_natCast] at hs
    have hh := congrArg (fun t : Module.End K V => t ((d ^ j) v)) (sub_eq_iff_eq_add.mp hs)
    change d ((x ^ i) ((d ^ j) v)) ∈ W
    rw [show d ((x ^ i) ((d ^ j) v)) =
      (i : K) • (x ^ (i-1)) ((d ^ j) v) + (x ^ i) ((d ^ (j+1)) v) by
      simpa [mul_apply_eq_comp, natCast_apply_eq_smul, pow_succ', Nat.cast_smul_eq_nsmul] using hh]
    exact W.add_mem (W.smul_mem _ (Submodule.subset_span ⟨(i-1,j), rfl⟩))
      (Submodule.subset_span ⟨(i,j+1), rfl⟩)
  let xW : Module.End K W := x.restrict hx
  let dW : Module.End K W := d.restrict hd
  have hW : dW * xW - xW * dW = 1 := by
    ext w
    exact congrArg (fun t : Module.End K V => t w) h
  have hvW : v ∈ W := by simpa using
    (Submodule.subset_span (s := Set.range fun ij : ℕ × ℕ => (x ^ ij.1) ((d ^ ij.2) v))
      ⟨(0,0), rfl⟩)
  have : Nontrivial W := ⟨⟨⟨v,hvW⟩, 0, fun he => hv (congrArg Subtype.val he)⟩⟩
  have ht := congrArg (LinearMap.trace K W) hW
  rw [map_sub, LinearMap.trace_mul_comm K dW xW, sub_self, LinearMap.trace_one] at ht
  exact (Nat.cast_ne_zero.mpr (ne_of_gt Module.finrank_pos)) ht.symm

end

section

variable {K A M : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module A M]

/-- Any two nonzero polynomials in the respective members of a Weyl pair have
no common nonzero vector in their kernels on a left module. -/
theorem weylPair_smul_eq_zero (x d : A) (h : d * x - x * d = 1) (v : M)
    {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hx : aeval x p • v = 0) (hd : aeval d q • v = 0) : v = 0 := by
  let : Module K M := Module.compHom M (algebraMap K A)
  let : SMulCommClass A K M := ⟨fun a c m => by
    change a • ((algebraMap K A c) • m) = (algebraMap K A c) • (a • m)
    rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  let F : A →+* Module.End K M := Module.toModuleEnd K M
  have hFC : F.comp (algebraMap K A) = algebraMap K (Module.End K M) := by
    ext c m
    rfl
  have hF (a : A) (p : K[X]) : F (aeval a p) = aeval (F a) p := by
    change F (p.eval₂ (algebraMap K A) a) = p.eval₂ (algebraMap K (Module.End K M)) (F a)
    rw [hom_eval₂, hFC]
  have hrel : F d * F x - F x * F d = 1 := by
    simpa only [map_sub, map_mul, map_one] using congrArg F h
  have hh (a : A) (r : K[X]) (hr : aeval a r • v = 0) :
      aeval (F a) (r * C r.leadingCoeff⁻¹) v = 0 := by
    rw [mul_comm, map_mul, mul_apply_eq_comp, ← hF a r]
    change (aeval (F a) (C r.leadingCoeff⁻¹)) (aeval a r • v) = 0
    rw [hr, map_zero]
  by_contra hv
  exact weylPair_not_monic_annihilators (F x) (F d) hrel hv
    (monic_mul_leadingCoeff_inv hp) (monic_mul_leadingCoeff_inv hq) (hh x p hx) (hh d q hd)

end

open Polynomial

/-- The nonzero polynomials evaluated at one member of a Weyl pair. -/
noncomputable def polynomialDenominators {K A : Type*} [Field K] [Ring A] [Algebra K A] (x : A) :
    Submonoid A := (nonZeroDivisors K[X]).map (aeval x).toRingHom

/-- A Weyl pair detects module vectors using the polynomial denominators of one generator
and their images under an automorphism carrying it to the other generator. -/
theorem weylPair_joint_detection {K A M : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module A M]
    (x d : A) (h : d * x - x * d = 1) (φ : A ≃+* A)
    (hφ : φ x = d) (hK : φ.toRingHom.comp (algebraMap K A) = algebraMap K A)
    (v : M) (s : polynomialDenominators (K := K) x)
    (t : (polynomialDenominators (K := K) x).map φ.toRingHom)
    (hs : (s : A) • v = 0) (ht : (t : A) • v = 0) : v = 0 := by
  obtain ⟨p, hp, hp'⟩ := s.property
  obtain ⟨_, ⟨q, hq, rfl⟩, hq'⟩ := t.property
  have he (r : K[X]) : φ (aeval x r) = aeval d r := by
    change φ.toRingHom (r.eval₂ (algebraMap K A) x) = r.eval₂ (algebraMap K A) d
    rw [hom_eval₂, hK]
    change r.eval₂ (algebraMap K A) (φ x) = _
    rw [hφ]
  have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  apply weylPair_smul_eq_zero x d h v hp0 hq0
  · change aeval x p = (s : A) at hp'
    rwa [hp']
  · change φ (aeval x q) = (t : A) at hq'
    rw [he] at hq'
    simpa only [hq'] using ht

end DartLean
