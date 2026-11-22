module

public import DartLean.Slop.Modules.NCColonCoherence
public import DartLean.Slop.Rings.R_22.Coords
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.RingTheory.PrincipalIdealDomain
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

namespace DartLean

/-! # `RING_000022` is right coherent (`PROP_000087`)

Read `R_22ᵐᵒᵖ`-modules as right `R_22`-modules and write elements as
`nf h k = h(x) + k(x)·y`.  For generators `gᵢ = nf fᵢ eᵢ` of a right ideal, a relation
`∑ gᵢ rᵢ = 0` with `rᵢ = nf hᵢ kᵢ` means

`∑ fᵢ hᵢ = 0`  and  `∑ (fᵢ kᵢ + hᵢ(0) eᵢ) = 0`.

* The projections `h` of relations form a `ℤ[x]`-submodule `P ⊆ ℤ[x]ⁿ` (`k ↦ c(0) k` absorbs the
  scalar), finitely generated as `ℤ[x]` is Noetherian: generators `hᵐ`, lifted to relations
  `ρₘ = (hᵐ, kᵐ)`.
* `S = Syz(f) = {s | ∑ fᵢ sᵢ = 0}` is finitely generated too: generators `σˡ`, giving relations
  `τₗ = (0, σˡ)`.
* Given a relation `(h, k)`: write `h = ∑ cₘ hᵐ`; then `k' = k - ∑ cₘ(0) kᵐ ∈ S`, say
  `k' = ∑ wₗ σˡ`; split `wₗ = wₗ(0) + x·w'ₗ`; then `x·∑ w'ₗ σˡ ∈ P` (its constant terms vanish),
  `= ∑ c'ₘ hᵐ`, and

  `(h, k) = ∑ ρₘ·cₘ + ∑ ρₘ·(c'ₘ y) + ∑ τₗ·wₗ(0)`.

So every relation module is finitely generated, and `R_22` is right coherent. -/

namespace R_22

open R_22 Polynomial MulOpposite NCColonCoherence

theorem nf_sum {ι : Type*} (s : Finset ι) (p q : ι → Polynomial ℤ) :
    ∑ i ∈ s, nf (p i) (q i) = nf (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj, ih, nf_add]

theorem syz_eq_zero_iff {n : ℕ} (a v : Fin n → R_22ᵐᵒᵖ) :
    syz a v = 0 ↔
      (∑ i, pi (unop (a i)) * pi (unop (v i)) = 0 ∧
        ∑ i, (pi (unop (a i)) * ycoeff (unop (v i)) +
          C ((pi (unop (v i))).coeff 0) * ycoeff (unop (a i))) = 0) := by
  have h : unop (syz a v) = nf (∑ i, pi (unop (a i)) * pi (unop (v i)))
      (∑ i, (pi (unop (a i)) * ycoeff (unop (v i)) +
          C ((pi (unop (v i))).coeff 0) * ycoeff (unop (a i)))) := by
    rw [syz_apply, Finset.unop_sum, ← nf_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [unop_mul]
    conv_lhs => rw [eq_nf (unop (a i)), eq_nf (unop (v i))]
    rw [nf_mul]
  rw [← unop_injective.eq_iff, h, unop_zero, nf_eq_zero_iff]

theorem fg_ker {n : ℕ} (a : Fin n → R_22ᵐᵒᵖ) : (LinearMap.ker (syz a)).FG := by
  set f : Fin n → Polynomial ℤ := fun i => pi (unop (a i)) with hf
  set e : Fin n → Polynomial ℤ := fun i => ycoeff (unop (a i)) with he
  let P : Submodule (Polynomial ℤ) (Fin n → Polynomial ℤ) :=
    { carrier := {h | ∑ i, f i * h i = 0 ∧
        ∃ k : Fin n → Polynomial ℤ, ∑ i, (f i * k i + C ((h i).coeff 0) * e i) = 0}
      zero_mem' := ⟨by simp, 0, by simp⟩
      add_mem' := by
        rintro h₁ h₂ ⟨h₁a, k₁, hk₁⟩ ⟨h₂a, k₂, hk₂⟩
        refine ⟨?_, k₁ + k₂, ?_⟩
        · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h₁a, h₂a, add_zero]
        · simp only [Pi.add_apply, coeff_add, C_add, mul_add, add_mul, Finset.sum_add_distrib]
          rw [Finset.sum_add_distrib] at hk₁ hk₂
          calc _ = (∑ i, f i * k₁ i + ∑ i, C ((h₁ i).coeff 0) * e i) +
                (∑ i, f i * k₂ i + ∑ i, C ((h₂ i).coeff 0) * e i) := by abel
            _ = 0 := by rw [hk₁, hk₂, add_zero]
      smul_mem' := by
        rintro c h ⟨ha, k, hk⟩
        refine ⟨?_, fun i => C (c.coeff 0) * k i, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul]
          rw [← zero_mul c, ← ha, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        · simp only [Pi.smul_apply, smul_eq_mul, mul_coeff_zero, C_mul]
          rw [← mul_zero (C (c.coeff 0)), ← hk, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring }
  let S : Submodule (Polynomial ℤ) (Fin n → Polynomial ℤ) :=
    { carrier := {s | ∑ i, f i * s i = 0}
      zero_mem' := by simp
      add_mem' := by
        intro s₁ s₂ h₁ h₂
        simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at h₁ h₂ ⊢
        rw [h₁, h₂, add_zero]
      smul_mem' := by
        intro c s hs
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hs ⊢
        rw [← mul_zero c, ← hs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hPmem : ∀ h, h ∈ P ↔ (∑ i, f i * h i = 0 ∧
      ∃ k : Fin n → Polynomial ℤ, ∑ i, (f i * k i + C ((h i).coeff 0) * e i) = 0) :=
    fun _ => Iff.rfl
  have hSmem : ∀ s, s ∈ S ↔ ∑ i, f i * s i = 0 := fun _ => Iff.rfl
  obtain ⟨M, hgen, hP⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian P)
  obtain ⟨T, sgen, hS⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian S)
  have hgenP : ∀ m, hgen m ∈ P := fun m => hP ▸ Submodule.subset_span (Set.mem_range_self m)
  have hsgenS : ∀ l, sgen l ∈ S := fun l => hS ▸ Submodule.subset_span (Set.mem_range_self l)
  choose kgen hkgen using fun m => ((hPmem _).mp (hgenP m)).2
  set ρ : Fin M → (Fin n → R_22ᵐᵒᵖ) := fun m i => op (nf (hgen m i) (kgen m i)) with hρ
  set τ : Fin T → (Fin n → R_22ᵐᵒᵖ) := fun l i => op (nf 0 (sgen l i)) with hτ
  refine Submodule.fg_def.mpr ⟨Set.range ρ ∪ Set.range τ,
    (Set.finite_range _).union (Set.finite_range _), le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro w hw
    simp only [Set.mem_union, Set.mem_range] at hw
    rw [SetLike.mem_coe, LinearMap.mem_ker, syz_eq_zero_iff]
    rcases hw with ⟨m, rfl⟩ | ⟨l, rfl⟩
    · simp only [hρ, unop_op, pi_nf, ycoeff_nf]
      exact ⟨((hPmem _).mp (hgenP m)).1, hkgen m⟩
    · simp only [hτ, unop_op, pi_nf, ycoeff_nf, mul_zero, Finset.sum_const_zero, coeff_zero,
        C_0, zero_mul, add_zero, true_and]
      exact (hSmem _).mp (hsgenS l)
  · intro v hv
    rw [LinearMap.mem_ker, syz_eq_zero_iff] at hv
    obtain ⟨hv1, hv2⟩ := hv
    set h : Fin n → Polynomial ℤ := fun i => pi (unop (v i)) with hh
    set k : Fin n → Polynomial ℤ := fun i => ycoeff (unop (v i)) with hk
    have hhP : h ∈ P := ⟨hv1, k, hv2⟩
    rw [← hP, Submodule.mem_span_range_iff_exists_fun] at hhP
    obtain ⟨c, hc⟩ := hhP
    have hci : ∀ i, ∑ m, c m * hgen m i = h i := fun i => by
      have := congrFun hc i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hc0 : ∀ i, ∑ m, C ((c m).coeff 0) * C ((hgen m i).coeff 0) = C ((h i).coeff 0) := by
      intro i
      rw [← hci i, finsetSum_coeff, map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [mul_coeff_zero, C_mul]
    set k' : Fin n → Polynomial ℤ := fun i => k i - ∑ m, C ((c m).coeff 0) * kgen m i with hk'
    have hk'S : k' ∈ S := by
      rw [hSmem]
      have e1 : ∑ i, f i * k i + ∑ i, C ((h i).coeff 0) * e i = 0 := by
        rw [← Finset.sum_add_distrib]; exact hv2
      have e2 : ∀ m, ∑ i, f i * kgen m i + ∑ i, C ((hgen m i).coeff 0) * e i = 0 := by
        intro m; rw [← Finset.sum_add_distrib]; exact hkgen m
      have e3 : ∑ i, f i * k' i =
          ∑ i, f i * k i - ∑ m, C ((c m).coeff 0) * ∑ i, f i * kgen m i := by
        simp only [hk', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
      have e4 : ∑ i, C ((h i).coeff 0) * e i =
          ∑ m, C ((c m).coeff 0) * ∑ i, C ((hgen m i).coeff 0) * e i := by
        simp only [← hc0, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
      have e5 : ∑ m, C ((c m).coeff 0) * ∑ i, f i * kgen m i =
          -∑ m, C ((c m).coeff 0) * ∑ i, C ((hgen m i).coeff 0) * e i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ => by
          rw [eq_neg_of_add_eq_zero_left (e2 m), mul_neg]
      rw [e3, e5, ← e4]
      linear_combination e1
    rw [← hS, Submodule.mem_span_range_iff_exists_fun] at hk'S
    obtain ⟨w, hw⟩ := hk'S
    set sv : Fin n → Polynomial ℤ := ∑ l, (w l).divX • sgen l with hsv
    have hsvS : sv ∈ S := Submodule.sum_mem _ fun l _ => S.smul_mem _ (hsgenS l)
    have hXs : (X : Polynomial ℤ) • sv ∈ P := by
      refine ⟨?_, 0, ?_⟩
      · have := (hSmem _).mp hsvS
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← mul_zero X, ← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      · simp
    rw [← hP, Submodule.mem_span_range_iff_exists_fun] at hXs
    obtain ⟨c', hc'⟩ := hXs
    have hv_eq : v = ∑ m, op (nf (c m) 0) • ρ m + ∑ m, op (nf 0 (c' m)) • ρ m +
        ∑ l, op (nf (C ((w l).coeff 0)) 0) • τ l := by
      funext i
      apply unop_injective
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unop_add,
        Finset.unop_sum, unop_mul, unop_op, hρ, hτ, nf_mul, nf_sum, nf_add]
      conv_lhs => rw [eq_nf (unop (v i))]
      rw [nf_eq_iff]
      constructor
      · change h i = _
        rw [← hci i]
        simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        exact Finset.sum_congr rfl fun m _ => mul_comm _ _
      · have E1 : ∑ m, hgen m i * c' m = X * ∑ l, (w l).divX * sgen l i := by
          have := congrFun hc' i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsv] at this
          rw [← this]
          exact Finset.sum_congr rfl fun m _ => mul_comm _ _
        have E2 : ∑ l, w l * sgen l i = k i - ∑ m, C ((c m).coeff 0) * kgen m i := by
          have := congrFun hw i
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hk'] using this
        have E3 : ∑ l, w l * sgen l i =
            ∑ l, C ((w l).coeff 0) * sgen l i + X * ∑ l, (w l).divX * sgen l i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          conv_lhs => rw [← divX_mul_X_add (w l)]
          ring
        simp only [mul_zero, zero_mul, coeff_zero, C_0, zero_add, add_zero, coeff_C_zero]
        linear_combination -E2 + E3 - E1
    rw [hv_eq]
    refine add_mem (add_mem ?_ ?_) ?_ <;> refine Submodule.sum_mem _ fun j _ => ?_ <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩

end R_22

open R_22 NCColonCoherence in
/-- **`PROP_000087` (coherent) holds on the right for `RING_000022`.** -/
@[dart_ring_property]
theorem P_87_right_R_22 : P_87.right R_22 := by
  intro I hI
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hrange : LinearMap.range (syz a) = I := by rw [range_syz]; exact ha
  set l : (Fin n → R_22ᵐᵒᵖ) →ₗ[R_22ᵐᵒᵖ] I :=
    (syz a).codRestrict I (fun v => hrange ▸ LinearMap.mem_range_self _ v) with hl
  have hlsurj : Function.Surjective l := by
    rintro ⟨x, hx⟩
    rw [← hrange] at hx
    obtain ⟨v, hv⟩ := hx
    exact ⟨v, Subtype.ext hv⟩
  have hlker : (LinearMap.ker l).FG := by
    rw [hl, LinearMap.ker_codRestrict]
    exact fg_ker a
  exact Module.finitePresentation_of_free_of_surjective l hlsurj hlker

end DartLean
