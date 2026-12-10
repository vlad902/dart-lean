module

public import DartLean.Slop.OreExtension.DSimpleSemiprime
public import DartLean.Slop.OreExtension.DiffPolyUniformDimension
public import DartLean.Slop.Injectivity.HullSemisimpleRep
public import DartLean.Slop.PowerSeries.NoetherianPowerSeries
public import DartLean.Slop.Distributive.DistributiveNoetherianDuo

@[expose] public section

/-! # `d`-simple `ℚ`-algebras of finite left uniform dimension are left nonsingular

Let `k` be a `ℚ`-algebra with a derivation `d` such that `k` is `d`-simple (no `d`-stable
two-sided ideals besides `0` and `k`).  If `k` has finite left uniform dimension, then `k` is left
nonsingular.

**Proof.**
1. *A semisimple representation* (`HullSemisimpleRep.exists_rep`): with `E` the injective hull of
   `_k k` and `Λ = End_k(E)`, extending right multiplications gives a ring homomorphism
   `φ : k → T` into a semisimple ring `T` (the opposite of `Λ ⧸ {f | ker f essential}`), with
   kernel inside the left singular ideal; in particular `φ 1 ≠ 0`.
2. *The jet embedding* (`RingDerivation.jet`): `Ψ(a) = ∑ₙ φ(dⁿa / n!) Xⁿ` is a ring homomorphism
   `k → T⟦X⟧` (the divided-power Leibniz rule `RingDerivation.divPow_mul`; this is where
   characteristic `0` enters).  Its kernel lies in `{a | ∀ n, φ(dⁿ a) = 0}`, a `d`-stable two-sided
   ideal not containing `1`, hence `0` by `d`-simplicity: `Ψ` is injective.
3. `T⟦X⟧` is left Noetherian (`isNoetherianRing_powerSeries`), so it has ACC on left annihilators,
   which passes to the subring `k` (`MP_3_P_89`); `k` is semiprime (Posner,
   `RingDerivation.semiprime_of_dSimple`), so Mewborn–Winton kills the left singular ideal
   (`isLeftNonsingular_of_injective_of_P_89`).

Without the derivation the statement is false (Bergman's prime ring of left and right uniform
dimension `1` with nonzero singular ideals, Chatters–Hajarnavis Ex. 1.36), and in characteristic
`2` it fails too (`𝔽₂[ε]/(ε²)`, `d ε = 1`).
-/

namespace DartLean

open Finset PowerSeries

universe u

namespace RingDerivation

variable {k : Type u} [Ring k] [Algebra ℚ k] (d : RingDerivation k)

/-- The divided power `dⁿ a / n!`. -/
noncomputable def divPow (n : ℕ) (a : k) : k := ((n.factorial : ℚ)⁻¹) • (⇑d)^[n] a

/-- **Divided-power Leibniz rule**: `dⁿ(ab)/n! = ∑_{i+j=n} (dⁱa/i!)(dʲb/j!)`. -/
theorem divPow_mul (n : ℕ) (a b : k) :
    d.divPow n (a * b) = ∑ ij ∈ antidiagonal n, d.divPow ij.1 a * d.divPow ij.2 b := by
  unfold divPow
  rw [d.iterate_mul, Finset.smul_sum]
  refine sum_congr rfl fun ij hij => ?_
  rw [mem_antidiagonal] at hij
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  subst hij
  have h := Nat.add_choose_mul_factorial_mul_factorial ij.1 ij.2
  rw [← Nat.choose_symm_add] at h
  have h1 : (ij.1.factorial : ℚ) ≠ 0 := by exact_mod_cast ij.1.factorial_ne_zero
  have h2 : (ij.2.factorial : ℚ) ≠ 0 := by exact_mod_cast ij.2.factorial_ne_zero
  have hc : ((ij.1 + ij.2).choose ij.1 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  rw [← h]
  push_cast
  field_simp

theorem divPow_zero (a : k) : d.divPow 0 a = a := by simp [divPow]

theorem divPow_one_of_pos {n : ℕ} (hn : 0 < n) : d.divPow n (1 : k) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [divPow, Function.iterate_succ_apply, d.map_one, d.iterate_map_zero', smul_zero]

theorem iterate_eq_smul_divPow (n : ℕ) (a : k) :
    (⇑d)^[n] a = (n.factorial : ℚ) • d.divPow n a := by
  have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [divPow, smul_smul, mul_inv_cancel₀ this, one_smul]

/-- **The jet of a ring homomorphism along `d`**: `a ↦ ∑ₙ φ(dⁿ a / n!) Xⁿ`, a ring homomorphism
`k → S⟦X⟧` (the "Taylor expansion" `exp(X d)` followed by `φ`). -/
noncomputable def jet {S : Type*} [Ring S] (φ : k →+* S) : k →+* PowerSeries S where
  toFun a := PowerSeries.mk fun n => φ (d.divPow n a)
  map_one' := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [divPow_zero]
    · rw [coeff_mk, d.divPow_one_of_pos hn, φ.map_zero]
      simp [coeff_one, hn.ne']
  map_mul' a b := by
    ext n
    rw [coeff_mul, coeff_mk, divPow_mul, _root_.map_sum]
    refine sum_congr rfl fun ij _ => ?_
    rw [coeff_mk, coeff_mk, φ.map_mul]
  map_zero' := by
    ext n
    simp [divPow, d.iterate_map_zero', φ.map_zero]
  map_add' a b := by
    ext n
    simp [divPow, d.iterate_map_add', smul_add, φ.map_add]

theorem coeff_jet {S : Type*} [Ring S] (φ : k →+* S) (n : ℕ) (a : k) :
    coeff n (d.jet φ a) = φ (d.divPow n a) :=
  coeff_mk n (fun n => φ (d.divPow n a))

/-- For a `d`-simple `ℚ`-algebra `k`, the jet of any ring homomorphism `φ` with `φ 1 ≠ 0` is
injective: its kernel lies in the `d`-stable ideal `{a | ∀ n, φ(dⁿ a) = 0}`. -/
theorem jet_injective {S : Type*} [Ring S] (φ : k →+* S) (h1 : φ 1 ≠ 0)
    (hds : ∀ I : TwoSidedIdeal k, (∀ a ∈ I, d a ∈ I) → I = ⊥ ∨ I = ⊤) :
    Function.Injective (d.jet φ) := by
  let I : TwoSidedIdeal k := TwoSidedIdeal.mk'
    {a | ∀ n : ℕ, φ ((⇑d)^[n] a) = 0}
    (fun n => by rw [d.iterate_map_zero', φ.map_zero])
    (fun {x y} hx hy n => by rw [d.iterate_map_add', φ.map_add, hx n, hy n, add_zero])
    (fun {x} hx n => by rw [d.iterate_map_neg', φ.map_neg, hx n, neg_zero])
    (fun {r x} hx n => by
      rw [d.iterate_mul, _root_.map_sum]
      refine sum_eq_zero fun ij _ => ?_
      rw [_root_.map_nsmul, φ.map_mul, hx, mul_zero, smul_zero])
    (fun {x r} hx n => by
      rw [d.iterate_mul, _root_.map_sum]
      refine sum_eq_zero fun ij _ => ?_
      rw [_root_.map_nsmul, φ.map_mul, hx, zero_mul, smul_zero])
  have hmem : ∀ a, a ∈ I ↔ ∀ n : ℕ, φ ((⇑d)^[n] a) = 0 := fun a => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  have hI : I = ⊥ := by
    refine (hds I fun a ha => (hmem _).2 fun n => ?_).resolve_right fun htop => h1 ?_
    · rw [← Function.iterate_succ_apply]
      exact (hmem a).1 ha (n + 1)
    · have : (1 : k) ∈ I := htop ▸ TwoSidedIdeal.mem_top _
      simpa using (hmem 1).1 this 0
  rw [injective_iff_map_eq_zero]
  intro a ha
  have : a ∈ I := by
    refine (hmem a).2 fun n => ?_
    have hc := congrArg (coeff n) ha
    rw [coeff_jet, _root_.map_zero] at hc
    rw [d.iterate_eq_smul_divPow, Algebra.smul_def, φ.map_mul, hc, mul_zero]
  rw [hI] at this
  exact (TwoSidedIdeal.mem_bot _).1 this

/-- **A `d`-simple `ℚ`-algebra of finite left uniform dimension is left nonsingular.** -/
theorem isLeftNonsingular_of_dSimple [Nontrivial k]
    (hds : ∀ I : TwoSidedIdeal k, (∀ a ∈ I, d a ∈ I) → I = ⊥ ∨ I = ⊤)
    (hfin : HasFiniteUniformDimension k k) : IsLeftNonsingular k := by
  obtain ⟨T, _, hT, φ, hφ⟩ := HullSemisimpleRep.exists_rep hfin
  have : IsSemisimpleRing Tᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr hT
  have : IsNoetherianRing (PowerSeries Tᵐᵒᵖ) := isNoetherianRing_powerSeries
  have h1 : φ 1 ≠ 0 := by
    intro h
    have hess := mem_singularIdeal.mp (hφ 1 h)
    refine hess ⊤ top_ne_bot (eq_bot_iff.mpr fun r hr => ?_)
    have := (Submodule.mem_inf.mp hr).1
    rw [mem_leftAnnihilator_singleton, mul_one] at this
    exact (Submodule.mem_bot k).mpr this
  exact isLeftNonsingular_of_injective_of_P_89 (d.jet φ) (d.jet_injective φ h1 hds)
    (DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance) (d.semiprime_of_dSimple hds)

omit [Algebra ℚ k] in
/-- `d`-simplicity passes to the opposite ring with the opposite derivation. -/
theorem op_dSimple (hds : ∀ I : TwoSidedIdeal k, (∀ a ∈ I, d a ∈ I) → I = ⊥ ∨ I = ⊤) :
    ∀ J : TwoSidedIdeal kᵐᵒᵖ, (∀ a ∈ J, d.op a ∈ J) → J = ⊥ ∨ J = ⊤ := by
  intro J hJ
  have hJ' : J = TwoSidedIdeal.opOrderIso J.unop :=
    (TwoSidedIdeal.opOrderIso.apply_symm_apply J).symm
  rcases hds J.unop fun a ha => TwoSidedIdeal.mem_unop_iff.mpr
      (hJ _ (TwoSidedIdeal.mem_unop_iff.mp ha)) with h | h
  · exact Or.inl (by rw [hJ', h, map_bot])
  · exact Or.inr (by rw [hJ', h, map_top])

end RingDerivation

end DartLean
