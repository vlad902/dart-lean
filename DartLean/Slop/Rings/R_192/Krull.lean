module

public import DartLean.Slop.Rings.R_192.Def
public import DartLean.Slop.Rings.R_165.Krull
public import Mathlib.Algebra.Polynomial.Div
public import DartLean.Slop.NCAdicCompletion.PowerSeries

@[expose] public section

/-! # The Magnus algebra `ℚ⟪X, Y⟫` has infinite classical Krull dimension

The free-algebra argument of `DartLean/Slop/Rings/R_165/Krull.lean`, made continuous.

Let `Bₘ = ℚ[tᵢ : i ∈ ℤ/m][y; σₘ]` and `ψₘ : ℚ⟨X, Y⟩ → Bₘ`, `X ↦ t₀`, `Y ↦ y`, be the maps of
`R_165`.  Grade them by a central variable `s`: `Ψₘ : ℚ⟨X, Y⟩ → Bₘ[s]`,
`X ↦ s t₀`, `Y ↦ s y`, so a word of length `d` lands in `sᵈ Bₘ`.  Then `Ψₘ((X, Y)ⁿ) ⊆ (s)ⁿ`,
so `Ψₘ` induces compatible maps `ℚ⟪X, Y⟫ → Bₘ[s] ⧸ (s)ⁿ`.  The ideal `(s)` is strictly
multiplicative (`Bₘ` is a domain and `s` is central), so by `AdicTower.noZeroDivisors_of_tower`
the image of `ℚ⟪X, Y⟫` in `∏ₙ Bₘ[s] ⧸ (s)ⁿ` is a domain and the kernel `Pₘ` is (completely)
prime.  Reducing indices mod `m` gives `P₂ₘ ⊆ Pₘ`, strict because `YᵐX − XYᵐ` lies in `Pₘ` but
not in `P₂ₘ`.  Hence `P₁ ⊋ P₂ ⊋ P₄ ⊋ ⋯`.
-/

namespace DartLean

/-! ### The `(X)`-adic filtration of a polynomial ring over a noncommutative domain -/

namespace PolyXAdic

open Polynomial

variable {B : Type*} [Ring B]

theorem mem_J_pow_iff {n : ℕ} {p : B[X]} : p ∈ NCAdicCompletion.PowerSeries.idealX B ^ n ↔ ∀ i < n, p.coeff i = 0 := by
  constructor
  · intro hp
    induction n generalizing p with
    | zero => intro i hi; omega
    | succ n ih =>
        rw [Submodule.pow_succ] at hp
        refine Submodule.mul_induction_on hp ?_ ?_
        · intro y hy z hz i hi
          obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
          rw [← mul_assoc]
          rcases i with _ | i
          · exact coeff_mul_X_zero _
          · rw [coeff_mul_X, coeff_mul]
            refine Finset.sum_eq_zero fun q hq => ?_
            have := Finset.mem_antidiagonal.mp hq
            rw [ih hy q.1 (by omega), zero_mul]
        · intro y z hy hz i hi
          rw [coeff_add, hy i hi, hz i hi, add_zero]
  · intro hp
    obtain ⟨q, rfl⟩ := X_pow_dvd_iff.mpr hp
    rw [(commute_X_pow q n).eq]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)

theorem mem_J_iff {p : B[X]} : p ∈ NCAdicCompletion.PowerSeries.idealX B ↔ p.coeff 0 = 0 := by
  rw [← Submodule.pow_one (NCAdicCompletion.PowerSeries.idealX B), mem_J_pow_iff]
  exact ⟨fun h => h 0 one_pos, fun h i hi => by rwa [Nat.lt_one_iff.mp hi]⟩

instance : (NCAdicCompletion.PowerSeries.idealX B).IsTwoSided :=
  ⟨fun b ha => by rw [mem_J_iff] at ha ⊢; rw [mul_coeff_zero, ha, zero_mul]⟩

theorem X_mul_C_mem_J (b : B) : (X * C b : B[X]) ∈ NCAdicCompletion.PowerSeries.idealX B := by
  rw [mem_J_iff, coeff_X_mul_zero]

theorem one_notMem_J [Nontrivial B] : (1 : B[X]) ∉ NCAdicCompletion.PowerSeries.idealX B := by
  rw [mem_J_iff, AddMonoidAlgebra.coeff_one_zero]; exact one_ne_zero

/-- **`(X)` is strictly multiplicative** in `B[X]` when `B` has no zero divisors. -/
theorem strictPow_J [NoZeroDivisors B] : AdicTower.StrictPow (NCAdicCompletion.PowerSeries.idealX B) := by
  intro a b u v hu hu' hv hv' huv
  rw [mem_J_pow_iff] at hu hu' hv hv' huv
  have hua : u.coeff a ≠ 0 := fun h => hu' fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    exacts [hu i hi, h]
  have hvb : v.coeff b ≠ 0 := fun h => hv' fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    exacts [hv i hi, h]
  refine mul_ne_zero hua hvb ?_
  have h := huv (a + b) (by omega)
  rw [coeff_mul, Finset.sum_eq_single (a, b)] at h
  · exact h
  · intro q hq hne
    have hq' := Finset.mem_antidiagonal.mp hq
    rcases lt_or_ge q.1 a with h1 | h1
    · rw [hu _ h1, zero_mul]
    · have h2 : q.2 < b := by
        by_contra h2
        exact hne (Prod.ext (by omega) (by omega))
      rw [hv _ h2, mul_zero]
  · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim

/-- `Polynomial.map` preserves the `(X)`-adic filtration. -/
theorem map_mem_J_pow {B' : Type*} [Ring B'] (f : B →+* B') {n : ℕ} {p : B[X]}
    (hp : p ∈ NCAdicCompletion.PowerSeries.idealX B ^ n) : p.map f ∈ NCAdicCompletion.PowerSeries.idealX B' ^ n := by
  rw [mem_J_pow_iff] at hp ⊢
  intro i hi
  rw [coeff_map, hp i hi, map_zero]

end PolyXAdic

namespace R192Krull

open Polynomial R_165 PolyXAdic

local notation "FAlg" => FreeAlgebra ℚ (Fin 2)

/-- The `s`-graded map `Ψₘ : ℚ⟨X, Y⟩ → Bₘ[s]`, `X ↦ s t₀`, `Y ↦ s y`. -/
noncomputable def Psi (m : ℕ) : FAlg →ₐ[ℚ] (Bm m)[X] :=
  FreeAlgebra.lift ℚ fun i => X * C (psi m (FreeAlgebra.ι ℚ i))

@[simp] theorem Psi_ι (m : ℕ) (i : Fin 2) :
    Psi m (FreeAlgebra.ι ℚ i) = X * C (psi m (FreeAlgebra.ι ℚ i)) := by
  simp [Psi]

theorem map_comp_Psi (m : ℕ) :
    (mapRingHom (redB m)).comp (Psi (2 * m) : FAlg →+* (Bm (2 * m))[X]) =
      (Psi m : FAlg →+* (Bm m)[X]) := by
  refine RingHom.ext fun a => ?_
  induction a using FreeAlgebra.induction with
  | grade0 q =>
    exact congrArg (fun f : ℚ →+* (Bm m)[X] => f q)
      (RingHom.ext_rat ((mapRingHom (redB m)).comp
        ((Psi (2 * m) : FAlg →+* (Bm (2 * m))[X]).comp (algebraMap ℚ FAlg)))
        ((Psi m : FAlg →+* (Bm m)[X]).comp (algebraMap ℚ FAlg)))
  | grade1 i =>
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, Psi_ι, coe_mapRingHom,
      Polynomial.map_mul, map_X, map_C]
    rw [← RingHom.comp_apply (redB m), redB_comp_psi]
  | mul a b ha hb => simp only [map_mul] at ha hb ⊢; rw [ha, hb]
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]

/-- `(s c)ᵏ = sᵏ cᵏ` for a central `s`. -/
theorem X_mul_C_pow {B : Type*} [Ring B] (b : B) (k : ℕ) :
    ((X : B[X]) * C b) ^ k = X ^ k * C (b ^ k) := by
  rw [(commute_X (C b)).mul_pow, map_pow]

theorem Psi_w (m k : ℕ) : Psi m (w k) = X ^ (k + 1) * C (psi m (w k)) := by
  have h0 : psi m (w k) = psi m (FreeAlgebra.ι ℚ 1) ^ k * psi m (FreeAlgebra.ι ℚ 0) -
      psi m (FreeAlgebra.ι ℚ 0) * psi m (FreeAlgebra.ι ℚ 1) ^ k := by
    simp only [w, map_sub, map_mul, map_pow]
  have h1 : ∀ (b c : Bm m), X ^ k * C b * (X * C c) = X ^ (k + 1) * C (b * c) := by
    intro b c
    rw [map_mul, pow_succ, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, ← X_mul_C, mul_assoc]
  have h2 : ∀ (b c : Bm m), X * C b * (X ^ k * C c) = X ^ (k + 1) * C (b * c) := by
    intro b c
    rw [map_mul, pow_succ', mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, ← (commute_X_pow (C b) k).eq, mul_assoc]
  rw [h0, w, map_sub, map_mul, map_mul, map_pow, Psi_ι, Psi_ι, X_mul_C_pow, h1, h2, ← mul_sub,
    ← map_sub]

/-- `Ψₘ` on the word presentation `R_192Free` of `ℚ⟨X, Y⟩`. -/
noncomputable def Phi (m : ℕ) : R_192Free →+* (Bm m)[X] :=
  ((Psi m).comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.toAlgHom : R_192Free →ₐ[ℚ] _)

theorem Phi_gen (m : ℕ) (i : Fin 2) :
    Phi m (FA.gen i) = X * C (psi m (FreeAlgebra.ι ℚ i)) := by
  have : FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (FA.gen (K := ℚ) i) =
      FreeAlgebra.ι ℚ i := by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, FA.gen]
  change Psi m (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (FA.gen i)) = _
  rw [this, Psi_ι]

theorem Phi_mem_J {m : ℕ} {a : R_192Free} (ha : a ∈ R_192I) : Phi m a ∈ NCAdicCompletion.PowerSeries.idealX (Bm m) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact Ideal.add_mem _ hx hy)
    (fun c x _ hx => ?_) ha
  · rintro _ ⟨i, rfl⟩
    rw [Phi_gen]; exact X_mul_C_mem_J _
  · rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

theorem Phi_mem_J_pow {m : ℕ} : ∀ {n : ℕ} {a : R_192Free}, a ∈ R_192I ^ n → Phi m a ∈ NCAdicCompletion.PowerSeries.idealX (Bm m) ^ n
  | 0, _, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
  | n + 1, a, ha => by
      rw [Submodule.pow_succ] at ha
      refine Submodule.mul_induction_on ha (fun y hy z hz => ?_)
        (fun _ _ hx hy => by rw [map_add]; exact Ideal.add_mem _ hx hy)
      rw [map_mul, Submodule.pow_succ]
      exact Submodule.mul_mem_mul (Phi_mem_J_pow hy) (Phi_mem_J hz)

/-- Level `n` of the tower: `ℚ⟪X, Y⟫ → ℚ⟨X, Y⟩ ⧸ Iⁿ → Bₘ[s] ⧸ (s)ⁿ`. -/
noncomputable def pi (m n : ℕ) : R_192 →+* (Bm m)[X] ⧸ NCAdicCompletion.PowerSeries.idealX (Bm m) ^ n :=
  (Ideal.Quotient.lift (R_192I ^ n) ((Ideal.Quotient.mk _).comp (Phi m)) fun a ha => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact Phi_mem_J_pow ha).comp
    (R_192.evalHom n)

theorem pi_eq (m n : ℕ) (f : R_192) (u : R_192Free)
    (hu : R_192.coeff f n = Ideal.Quotient.mk (R_192I ^ n) u) :
    pi m n f = Ideal.Quotient.mk _ (Phi m u) := by
  simp only [pi, RingHom.comp_apply, R_192.evalHom_apply, hu, Ideal.Quotient.lift_mk]

theorem pi_compat (m n : ℕ) (f : R_192) (v : (Bm m)[X])
    (h : pi m (n + 1) f = Ideal.Quotient.mk (NCAdicCompletion.PowerSeries.idealX (Bm m) ^ (n + 1)) v) :
    pi m n f = Ideal.Quotient.mk (NCAdicCompletion.PowerSeries.idealX (Bm m) ^ n) v := by
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (R_192.coeff f (n + 1))
  have hu' : R_192.coeff f n = Ideal.Quotient.mk (R_192I ^ n) u := by
    rw [← R_192.coeff_proj, ← hu]; exact Ideal.Quotient.factor_mk _ _
  rw [pi_eq m (n + 1) f u hu.symm, Ideal.Quotient.eq] at h
  rw [pi_eq m n f u hu', Ideal.Quotient.eq]
  exact Ideal.pow_le_pow_right (Nat.le_succ n) h

/-- The joint map `ℚ⟪X, Y⟫ → ∏ₙ Bₘ[s] ⧸ (s)ⁿ`. -/
noncomputable def piAll (m : ℕ) : R_192 →+* ∀ n, (Bm m)[X] ⧸ NCAdicCompletion.PowerSeries.idealX (Bm m) ^ n :=
  RingHom.pi (pi m)

/-- Its image `Sₘ`. -/
abbrev S (m : ℕ) : Type := (piAll m).range

theorem S_noZeroDivisors (m : ℕ) : NoZeroDivisors (S m) := by
  refine ⟨fun {a b} hab => ?_⟩
  refine AdicTower.noZeroDivisors_of_tower (NCAdicCompletion.PowerSeries.idealX (Bm m))
    (fun n => (Pi.evalRingHom _ n).comp (piAll m).range.subtype)
    (fun s hs => Subtype.ext (funext hs)) ?_ strictPow_J a b hab
  rintro n ⟨_, f, rfl⟩ v h
  exact pi_compat m n f v h

instance (m : ℕ) : NoZeroDivisors (S m) := S_noZeroDivisors m

instance (m : ℕ) : Nontrivial (S m) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 := congrArg (fun s : S m => (s : ∀ n, (Bm m)[X] ⧸ NCAdicCompletion.PowerSeries.idealX (Bm m) ^ n) 1) h
  simp only [OneMemClass.coe_one, Pi.one_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at h1
  rw [← map_one (Ideal.Quotient.mk (NCAdicCompletion.PowerSeries.idealX (Bm m) ^ 1)), Ideal.Quotient.eq_zero_iff_mem, Submodule.pow_one] at h1
  exact one_notMem_J h1

/-- `Pₘ = ker (ℚ⟪X, Y⟫ → Sₘ)`. -/
noncomputable def P (m : ℕ) : TwoSidedIdeal R_192 := TwoSidedIdeal.ker (piAll m).rangeRestrict

theorem P_isPrime (m : ℕ) : IsPrimeIdeal (P m) := isPrimeIdeal_ker _

theorem mem_P_iff {m : ℕ} {f : R_192} : f ∈ P m ↔ ∀ n, pi m n f = 0 := by
  rw [P, TwoSidedIdeal.mem_ker]
  constructor
  · intro h n
    exact congrArg (fun s : S m => (s : ∀ n, (Bm m)[X] ⧸ NCAdicCompletion.PowerSeries.idealX (Bm m) ^ n) n) h
  · intro h
    exact Subtype.ext (funext h)

theorem P_le (m : ℕ) : P (2 * m) ≤ P m := fun f hf => by
  rw [mem_P_iff] at hf ⊢
  intro n
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (R_192.coeff f n)
  have h := hf n
  rw [pi_eq _ n f u hu.symm, Ideal.Quotient.eq_zero_iff_mem] at h
  have hmap : Phi m u = (Phi (2 * m) u).map (redB m) := by
    change (Psi m : FAlg →+* (Bm m)[X]) (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm u) = _
    rw [← map_comp_Psi]; rfl
  rw [pi_eq _ n f u hu.symm, Ideal.Quotient.eq_zero_iff_mem, hmap]
  exact map_mem_J_pow (redB m) h

/-- `YᵏX − XYᵏ` in the Magnus algebra. -/
noncomputable def wR (k : ℕ) : R_192 :=
  R_192.ofFree (FreeAlgebra.equivMonoidAlgebraFreeMonoid (w k))

theorem pi_wR (m n k : ℕ) :
    pi m n (wR k) = Ideal.Quotient.mk _ (X ^ (k + 1) * C (psi m (w k))) := by
  rw [pi_eq m n (wR k) (FreeAlgebra.equivMonoidAlgebraFreeMonoid (w k)) rfl, ← Psi_w]
  simp [Phi]

theorem wR_mem (m : ℕ) : wR m ∈ P m := by
  rw [mem_P_iff]
  intro n
  rw [pi_wR]
  have : psi m (w m) = 0 := (TwoSidedIdeal.mem_ker (f := psi m)).mp (w_mem m)
  rw [this, map_zero, mul_zero, map_zero]

theorem wR_notMem (m : ℕ) (hm : 0 < m) : wR m ∉ P (2 * m) := by
  rw [mem_P_iff]
  intro h
  have h1 := h (m + 2)
  rw [pi_wR, Ideal.Quotient.eq_zero_iff_mem, mem_J_pow_iff] at h1
  have h2 := h1 (m + 1) (by omega)
  simp only [coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self, coeff_C_zero] at h2
  exact w_notMem m hm ((TwoSidedIdeal.mem_ker (f := psi (2 * m))).mpr h2)

theorem P_lt (m : ℕ) (hm : 0 < m) : P (2 * m) < P m :=
  lt_of_le_of_ne (P_le m) fun h => wR_notMem m hm (h ▸ wR_mem m)

end R192Krull

end DartLean
