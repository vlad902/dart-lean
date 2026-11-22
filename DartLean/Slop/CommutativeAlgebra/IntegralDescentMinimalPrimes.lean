module

public import DartLean.Slop.CommutativeAlgebra.AnalyticallyUnramified
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

/-! # Integrality of a fraction, detected modulo the minimal primes of a faithfully flat cover

Let `A` be a domain with fraction field `K`, and `S` a Noetherian faithfully flat `A`-algebra
(the motivating case: `S = Â`, the completion of a Noetherian local domain).  For `a, b ∈ A` with
`b ≠ 0`:

> **`isIntegral_div_of_forall_minimalPrimes`**: if, for every minimal prime `P` of `S`, the
> fraction `a / b` becomes integral over the domain `S ⧸ P` (in its fraction field), then `a / b`
> is integral over `A`.

This is the key step ("`⊇`") of the **Mori–Nagata** description of the normalization of a
Noetherian local domain `A`:  `A' = {y ∈ K | y ∈ (Â ⧸ Pᵢ)' for every minimal prime Pᵢ of Â}`
(M. Nagata, *Local Rings* (1962), (33.10); C. Huneke and I. Swanson, *Integral Closure of Ideals,
Rings, and Modules* (2006), proof of Theorem 4.10.5).  It is phrased through the integral closure
of the principal ideal `bA`, in the explicit form

  `aⁿ ∈ b · (a, b)ⁿ⁻¹`,

which is equivalent to `a / b` being integral over `A` (`isIntegral_div_of_pow_mem` and
`pow_mem_of_isIntegral_div`).  The three steps are:

1. over each domain `S ⧸ P`: `āⁿ ∈ b̄ (ā, b̄)ⁿ⁻¹` (`pow_mem_of_isIntegral_div`);
2. multiply these relations over the finitely many minimal primes, and use that the product lies
   in the nilradical (`pow_mem_of_forall_minimalPrimes`);
3. contract the ideal `b (a, b)ᴺ⁻¹` back along the faithfully flat map `A → S`
   (`Ideal.comap_map_eq_self_of_faithfullyFlat`).
-/

namespace DartLean

universe u

open scoped nonZeroDivisors

section Relation

variable {S : Type*} [CommRing S] (x y : S)

/-- The relation "`z = xⁿ - y w` with `w ∈ (x, y)ⁿ⁻¹`, `n ≥ 1`, or `z = 1` with `n = 0`" used to
multiply integral-dependence relations of `x` over the ideal `(y)`. -/
def IntRel (z : S) (n : ℕ) : Prop :=
  (n = 0 ∧ z = 1) ∨
    (1 ≤ n ∧ ∃ w ∈ (Ideal.span {x, y} : Ideal S) ^ (n - 1), z = x ^ n - y * w)

theorem IntRel.mul {z z' : S} {n k : ℕ} (h : IntRel x y z n) (h' : IntRel x y z' k) :
    IntRel x y (z * z') (n + k) := by
  set J : Ideal S := Ideal.span {x, y}
  have hx : x ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have hy : y ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  rcases h with ⟨rfl, rfl⟩ | ⟨hn, w, hw, rfl⟩
  · simpa using h'
  rcases h' with ⟨rfl, rfl⟩ | ⟨hk, w', hw', rfl⟩
  · rw [mul_one, add_zero]; exact Or.inr ⟨hn, w, hw, rfl⟩
  refine Or.inr ⟨by omega, w * x ^ k + x ^ n * w' - y * w * w', ?_, by ring⟩
  refine Ideal.sub_mem _ (Ideal.add_mem _ ?_ ?_) ?_
  · have := Ideal.mul_mem_mul hw (Ideal.pow_mem_pow hx k)
    rw [← pow_add] at this
    have e : n - 1 + k = n + k - 1 := by omega
    rwa [e] at this
  · have := Ideal.mul_mem_mul (Ideal.pow_mem_pow hx n) hw'
    rw [← pow_add] at this
    have e : n + (k - 1) = n + k - 1 := by omega
    rwa [e] at this
  · have := Ideal.mul_mem_mul (Ideal.mul_mem_mul hy hw) hw'
    rw [← pow_succ', ← pow_add] at this
    have e : n - 1 + 1 + (k - 1) = n + k - 1 := by omega
    rwa [e] at this

theorem IntRel.pow {z : S} {n : ℕ} (h : IntRel x y z n) (m : ℕ) : IntRel x y (z ^ m) (n * m) := by
  induction m with
  | zero => exact Or.inl ⟨by simp, by simp⟩
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one]
    exact ih.mul x y h

/-- If `z = xⁿ - y w` as in `IntRel` and `z = 0` with `n ≥ 1`, then `xⁿ ∈ y (x, y)ⁿ⁻¹`. -/
theorem IntRel.pow_mem_of_eq_zero {n : ℕ} (h : IntRel x y 0 n) [Nontrivial S] :
    1 ≤ n ∧ x ^ n ∈ Ideal.span {y} * (Ideal.span {x, y} : Ideal S) ^ (n - 1) := by
  rcases h with ⟨-, h⟩ | ⟨hn, w, hw, h⟩
  · exact absurd h.symm one_ne_zero
  · refine ⟨hn, Ideal.mem_span_singleton_mul.mpr ⟨w, hw, ?_⟩⟩
    rw [eq_comm, sub_eq_zero] at h
    exact h.symm

end Relation

/-- **Step 2.**  In a Noetherian ring `S`, if `xⁿ ∈ y (x, y)ⁿ⁻¹` holds modulo every minimal prime
(for some `n ≥ 1` depending on the prime), then it holds in `S` itself (for some `N ≥ 1`). -/
theorem pow_mem_of_forall_minimalPrimes {S : Type*} [CommRing S] [IsNoetherianRing S]
    [Nontrivial S] (x y : S)
    (h : ∀ P ∈ minimalPrimes S, ∃ n, 1 ≤ n ∧
      x ^ n ∈ Ideal.span {y} * (Ideal.span {x, y} : Ideal S) ^ (n - 1) ⊔ P) :
    ∃ N, 1 ≤ N ∧ x ^ N ∈ Ideal.span {y} * (Ideal.span {x, y} : Ideal S) ^ (N - 1) := by
  classical
  have hfin := minimalPrimes.finite_of_isNoetherianRing S
  -- for each minimal prime, an element `z_P ∈ P` with `IntRel x y z_P n_P`, `n_P ≥ 1`
  have hz : ∀ P ∈ minimalPrimes S, ∃ z ∈ P, ∃ n, 1 ≤ n ∧ IntRel x y z n := by
    intro P hP
    obtain ⟨n, hn, hmem⟩ := h P hP
    obtain ⟨u, hu, p, hp, hup⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨w, hw, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
    refine ⟨x ^ n - y * w, ?_, n, hn, Or.inr ⟨hn, w, hw, rfl⟩⟩
    have : x ^ n - y * w = p := by rw [← hup]; ring
    rw [this]; exact hp
  choose! z hzP n hn hzrel using hz
  set T := hfin.toFinset
  have hprod : ∃ m, IntRel x y (∏ P ∈ T, z P) m := by
    refine Finset.prod_induction _ (fun w => ∃ m, IntRel x y w m) (fun a b ⟨m, ha⟩ ⟨k, hb⟩ =>
      ⟨m + k, ha.mul x y hb⟩) ⟨0, Or.inl ⟨rfl, rfl⟩⟩ fun P hP => ⟨n P, hzrel P ?_⟩
    exact hfin.mem_toFinset.mp hP
  obtain ⟨m, hm⟩ := hprod
  -- the product lies in every minimal prime, hence in the nilradical
  have hmemP : ∀ P ∈ minimalPrimes S, ∏ Q ∈ T, z Q ∈ P := by
    intro P hP
    rw [← Finset.mul_prod_erase T z (hfin.mem_toFinset.mpr hP)]
    exact Ideal.mul_mem_right _ _ (hzP P hP)
  have hnil : IsNilpotent (∏ Q ∈ T, z Q) := by
    have : ∏ Q ∈ T, z Q ∈ (⊥ : Ideal S).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      exact Submodule.mem_sInf.mpr hmemP
    obtain ⟨k, hk⟩ := this
    exact ⟨k, (Ideal.mem_bot).mp hk⟩
  obtain ⟨k, hk⟩ := hnil
  have hrel := hm.pow x y k
  rw [hk] at hrel
  exact ⟨m * k, hrel.pow_mem_of_eq_zero x y⟩

section Domain

variable {D : Type*} [CommRing D] [IsDomain D] {F : Type*} [Field F] [Algebra D F]
  [IsFractionRing D F]

omit [IsDomain D] in
/-- **Step 1.**  Over a domain `D`, if `x / y` is integral over `D` (with `y ≠ 0`), then
`xⁿ ∈ y (x, y)ⁿ⁻¹` for some `n ≥ 1`. -/
theorem pow_mem_of_isIntegral_div {x y : D} (hy : y ≠ 0)
    (h : IsIntegral D (algebraMap D F x / algebraMap D F y)) :
    ∃ n, 1 ≤ n ∧ x ^ n ∈ Ideal.span {y} * (Ideal.span {x, y} : Ideal D) ^ (n - 1) := by
  obtain ⟨p, hmon, hp⟩ := h
  set n := p.natDegree
  have hyF : algebraMap D F y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective D F)).mpr hy
  have hn : 1 ≤ n := by
    by_contra h0
    have h00 : n = 0 := by omega
    have : p = 1 := (Polynomial.Monic.natDegree_eq_zero hmon).mp h00
    simp [this] at hp
  -- `p (x/y) = 0`, multiplied by `yⁿ`: `xⁿ + Σ_{i<n} cᵢ xⁱ yⁿ⁻ⁱ = 0`
  have key : x ^ n + ∑ i ∈ Finset.range n, p.coeff i * x ^ i * y ^ (n - i) = 0 := by
    apply IsFractionRing.injective D F
    rw [map_zero, map_add, map_pow, map_sum]
    have hsum := hmon.as_sum
    have h2 : Polynomial.eval₂ (algebraMap D F) (algebraMap D F x / algebraMap D F y) p *
        algebraMap D F y ^ n = 0 := by rw [hp, zero_mul]
    rw [hsum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      add_mul, Finset.sum_mul] at h2
    rw [← h2]
    congr 1
    · rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hyF)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_mul,
        map_pow, map_pow, div_pow]
      have : algebraMap D F y ^ n = algebraMap D F y ^ i * algebraMap D F y ^ (n - i) := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      field_simp
  refine ⟨n, hn, Ideal.mem_span_singleton_mul.mpr
    ⟨-∑ i ∈ Finset.range n, p.coeff i * x ^ i * y ^ (n - 1 - i), ?_, ?_⟩⟩
  · refine neg_mem (Ideal.sum_mem _ fun i hi => ?_)
    have hi' : i < n := Finset.mem_range.mp hi
    have hxm : x ∈ (Ideal.span {x, y} : Ideal D) := Ideal.subset_span (Set.mem_insert _ _)
    have hym : y ∈ (Ideal.span {x, y} : Ideal D) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have := Ideal.mul_mem_mul (Ideal.pow_mem_pow hxm i) (Ideal.pow_mem_pow hym (n - 1 - i))
    rw [← pow_add] at this
    have heq : i + (n - 1 - i) = n - 1 := by omega
    rw [heq] at this
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ this
  · have hsum : ∑ i ∈ Finset.range n, p.coeff i * x ^ i * y ^ (n - i) =
        y * ∑ i ∈ Finset.range n, p.coeff i * x ^ i * y ^ (n - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have : y ^ (n - i) = y * y ^ (n - 1 - i) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; ring
    rw [mul_neg, ← hsum]
    linear_combination -1 * key

end Domain

section Descent

variable {A : Type u} [CommRing A] [IsDomain A] {K : Type*} [Field K] [Algebra A K]
  [IsFractionRing A K]

omit [IsDomain A] in
/-- `(a, b)ᴺ ≤ (aᴺ) + b (a, b)ᴺ⁻¹` for `N ≥ 1`. -/
theorem span_pair_pow_le (a b : A) {N : ℕ} (hN : 1 ≤ N) :
    (Ideal.span {a, b} : Ideal A) ^ N ≤
      Ideal.span {a ^ N} ⊔ Ideal.span {b} * (Ideal.span {a, b}) ^ (N - 1) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [pow_one, Nat.sub_self, pow_zero, mul_one, pow_one, Ideal.span_insert]
  | succ N hN ih =>
    set J : Ideal A := Ideal.span {a, b}
    have hbJ : Ideal.span {b} ≤ J := Ideal.span_mono (Set.singleton_subset_iff.mpr
      (Set.mem_insert_of_mem _ rfl))
    have haJ : a ∈ J := Ideal.subset_span (Set.mem_insert _ _)
    rw [pow_succ', Nat.add_sub_cancel]
    calc J * J ^ N ≤ J * (Ideal.span {a ^ N} ⊔ Ideal.span {b} * J ^ (N - 1)) :=
          Ideal.mul_mono_right ih
      _ ≤ Ideal.span {a ^ (N + 1)} ⊔ Ideal.span {b} * J ^ N := by
          rw [Ideal.mul_sup]
          refine sup_le ?_ ?_
          · -- `J · (aᴺ) = (a, b) · (aᴺ) ≤ (aᴺ⁺¹) + b Jᴺ`
            rw [show J = Ideal.span {a} ⊔ Ideal.span {b} from Ideal.span_insert _ _, Ideal.sup_mul,
              Ideal.span_singleton_mul_span_singleton, ← pow_succ']
            refine sup_le_sup_left ?_ _
            rw [Ideal.span_singleton_mul_span_singleton]
            rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton_mul]
            exact ⟨a ^ N, Ideal.pow_mem_pow (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)) N, rfl⟩
          · calc J * (Ideal.span {b} * J ^ (N - 1)) = Ideal.span {b} * (J * J ^ (N - 1)) := by
                  ring
              _ = Ideal.span {b} * J ^ N := by
                  rw [← pow_succ']; congr 2; omega
              _ ≤ _ := le_sup_right

omit [IsDomain A] in
/-- **Integrality from `aᴺ ∈ b (a, b)ᴺ⁻¹`.**  In a domain `A` with `b ≠ 0`, this makes `a / b`
integral over `A`: the fractional ideal `M = (a, b)ᴺ⁻¹ / bᴺ⁻¹` is finitely generated and
`(a / b) M ⊆ M`, because `(a, b)ᴺ ≤ b (a, b)ᴺ⁻¹`. -/
theorem isIntegral_div_of_pow_mem {a b : A} (hb : b ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (h : a ^ N ∈ Ideal.span {b} * (Ideal.span {a, b} : Ideal A) ^ (N - 1)) :
    IsIntegral A (algebraMap A K a / algebraMap A K b) := by
  set J : Ideal A := Ideal.span {a, b}
  have hbK : algebraMap A K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb
  have hJN : J ^ N ≤ Ideal.span {b} * J ^ (N - 1) := by
    refine (span_pair_pow_le a b hN).trans (sup_le ?_ le_rfl)
    rwa [Ideal.span_singleton_le_iff_mem]
  -- `M := image of J^(N-1)` in `K`, as an `A`-submodule
  set M : Submodule A K := Submodule.map (Algebra.linearMap A K) (J ^ (N - 1)) with hM
  have hJfg : J.FG := Submodule.fg_span (Set.toFinite _)
  have hMfg : M.FG := (Submodule.FG.pow hJfg (N - 1)).map _
  have hbJ : b ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have haJ : a ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have hne : M ≠ ⊥ := by
    intro h0
    have : algebraMap A K (b ^ (N - 1)) ∈ M :=
      Submodule.mem_map_of_mem (f := Algebra.linearMap A K) (Ideal.pow_mem_pow hbJ _)
    rw [h0, Submodule.mem_bot, map_pow] at this
    exact pow_ne_zero _ hbK this
  refine isIntegral_of_smul_mem_submodule M hne hMfg _ ?_
  rintro _ ⟨z, hz, rfl⟩
  have haz : a * z ∈ J ^ N := by
    have := Ideal.mul_mem_mul haJ hz
    rwa [← pow_succ', Nat.sub_add_cancel hN] at this
  obtain ⟨w, hw, hbw⟩ := Ideal.mem_span_singleton_mul.mp (hJN haz)
  refine ⟨w, hw, ?_⟩
  simp only [Algebra.linearMap_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hbK, ← map_mul, ← map_mul, mul_comm w b, hbw]

/-- **Integrality of a fraction is detected modulo the minimal primes of a Noetherian faithfully
flat cover.**  Let `A` be a domain with fraction field `K`, `S` a Noetherian faithfully flat
`A`-algebra, and `a, b ∈ A` with `b ≠ 0`.  If for every minimal prime `P` of `S` the fraction
`a / b` is integral over the domain `S ⧸ P`, then `a / b` is integral over `A`.

This is the "`⊇`" half of the Mori–Nagata description of the normalization of a Noetherian local
domain (Nagata, *Local Rings* (33.10); Huneke–Swanson, proof of Thm. 4.10.5), with `S = Â`. -/
theorem isIntegral_div_of_forall_minimalPrimes {S : Type u} [CommRing S] [Algebra A S]
    [Module.FaithfullyFlat A S] [IsNoetherianRing S] {a b : A} (hb : b ≠ 0)
    (h : ∀ (P : Ideal S) [P.IsPrime], P ∈ minimalPrimes S → IsIntegral (S ⧸ P)
      (algebraMap (S ⧸ P) (FractionRing (S ⧸ P)) (Ideal.Quotient.mk P (algebraMap A S a)) /
        algebraMap (S ⧸ P) (FractionRing (S ⧸ P)) (Ideal.Quotient.mk P (algebraMap A S b)))) :
    IsIntegral A (algebraMap A K a / algebraMap A K b) := by
  have : Nontrivial S := by
    by_contra hS
    rw [not_nontrivial_iff_subsingleton] at hS
    have := Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (⊥ : Ideal A)
    rw [Subsingleton.elim (Ideal.map (algebraMap A S) ⊥) ⊤, Ideal.comap_top] at this
    exact top_ne_bot this
  set x := algebraMap A S a
  set y := algebraMap A S b
  have hyreg : y ∈ S⁰ :=
    algebraMap_mem_nonZeroDivisors_of_flat ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩
  have hmap : ∀ (T : Type u) [CommRing T] (f : S →+* T) (n : ℕ),
      (Ideal.span {y} * (Ideal.span {x, y} : Ideal S) ^ (n - 1)).map f =
        Ideal.span {f y} * (Ideal.span {f x, f y} : Ideal T) ^ (n - 1) := by
    intro T _ f n
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_pair]
  obtain ⟨N, hN, hxN⟩ := pow_mem_of_forall_minimalPrimes x y fun P hP => by
    have hPp : P.IsPrime := hP.1.1
    have hyP : y ∉ P := fun hyP =>
      Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP) hyP hyreg
    have hy0 : Ideal.Quotient.mk P y ≠ 0 := fun h0 =>
      hyP (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    obtain ⟨n, hn, hmem⟩ := pow_mem_of_isIntegral_div (F := FractionRing (S ⧸ P)) hy0 (h P hP)
    refine ⟨n, hn, ?_⟩
    rw [← map_pow, ← hmap _ (Ideal.Quotient.mk P) n] at hmem
    exact Ideal.mem_quotient_iff_mem_sup.mp hmem
  -- contract along the faithfully flat map
  have hA : a ^ N ∈ Ideal.span {b} * (Ideal.span {a, b} : Ideal A) ^ (N - 1) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S)
      (Ideal.span {b} * (Ideal.span {a, b} : Ideal A) ^ (N - 1)), Ideal.mem_comap, map_pow]
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_pair]
    exact hxN
  exact isIntegral_div_of_pow_mem hb hN hA

end Descent

end DartLean
