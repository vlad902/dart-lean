module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.RingTheory.Length
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

/-! # Countable simple-injective rings with nonzero socle have IBN

Helpers for `T_101851`.

* `CountableIBN.invariantBasisNumber_of_isTwoSided_length`: a ring with a two-sided ideal of
  finite nonzero length as a left module has IBN. An isomorphism `Rⁿ ≅ Rᵐ` of left modules is
  given by right multiplication by a matrix, so it restricts to `Iⁿ ≅ Iᵐ`, and lengths give
  `n = m`.
* `CountableIBN.finite_of_countable`: in a countable left simple-injective ring no left ideal is
  isomorphic to `ι →₀ W` with `ι` infinite and `W` a simple left ideal. For every `A ⊆ ι`, the
  map "sum of the coordinates in `A`" lands in `W`, so it extends to a right multiplication.
  Distinct sets give distinct multipliers, and `Set ι` is uncountable.
* `CountableIBN.invariantBasisNumber`: apply both to the isotypic component of a simple left
  ideal. It is a two-sided ideal, and by the second point it has finite length.
-/

universe u

namespace DartLean

namespace CountableIBN

open IdealHomExtension

variable {R : Type u} [Ring R]

/-- A ring with a two-sided ideal of finite nonzero length as a left module has invariant basis
number. -/
theorem invariantBasisNumber_of_isTwoSided_length (I : Ideal R) [I.IsTwoSided]
    (h0 : Module.length R I ≠ 0) (htop : Module.length R I ≠ ⊤) : InvariantBasisNumber R := by
  have mem : ∀ {k l : ℕ} (b : (Fin k → R) →ₗ[R] (Fin l → R)) (x : Fin k → I) (j : Fin l),
      b (fun i => (x i : R)) j ∈ I := by
    intro k l b x j
    rw [LinearMap.pi_apply_eq_sum_univ b (fun i => (x i : R))]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (x i).property
  let lift : ∀ {k l : ℕ}, ((Fin k → R) →ₗ[R] (Fin l → R)) → ((Fin k → I) →ₗ[R] (Fin l → I)) :=
    fun b =>
      { toFun := fun x j => ⟨b (fun i => (x i : R)) j, mem b x j⟩
        map_add' := fun x y => by
          funext j
          apply Subtype.ext
          change b ((fun i => (x i : R)) + fun i => (y i : R)) j = _
          rw [map_add]
          rfl
        map_smul' := fun r x => by
          funext j
          apply Subtype.ext
          change b (r • fun i => (x i : R)) j = _
          rw [map_smul]
          rfl }
  have lift_apply : ∀ {k l : ℕ} (b : (Fin k → R) →ₗ[R] (Fin l → R)) (x : Fin k → I) (j : Fin l),
      ((lift b x j : I) : R) = b (fun i => (x i : R)) j := fun _ _ _ => rfl
  refine ⟨fun {n m} a => ?_⟩
  let e : (Fin n → I) ≃ₗ[R] (Fin m → I) :=
    LinearEquiv.ofLinearMap (lift a.toLinearMap) (lift a.symm.toLinearMap)
      (by
        refine LinearMap.ext fun x => funext fun j => Subtype.ext ?_
        simp only [LinearMap.coe_comp, Function.comp_apply, lift_apply, LinearMap.id_coe, id_eq]
        exact congrFun (a.apply_symm_apply (fun i => (x i : R))) j)
      (by
        refine LinearMap.ext fun x => funext fun j => Subtype.ext ?_
        simp only [LinearMap.coe_comp, Function.comp_apply, lift_apply, LinearMap.id_coe, id_eq]
        exact congrFun (a.symm_apply_apply (fun i => (x i : R))) j)
  have hlen := e.length_eq
  rw [Module.length_pi, Module.length_pi, ENat.card_eq_coe_fintype_card,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Fintype.card_fin] at hlen
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hk] at hlen h0
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by exact_mod_cast h0)
  have : n * k = m * k := by exact_mod_cast hlen
  exact Nat.eq_of_mul_eq_mul_right hk0 this

/-- In a countable left simple-injective ring, a left ideal isomorphic to `ι →₀ W` with `W` a
simple left ideal has `ι` finite. -/
theorem finite_of_countable [Countable R] (hsi : P_107.left R) (W : Ideal R)
    [IsSimpleModule R W] (L : Ideal R) {ι : Type*} (e : L ≃ₗ[R] (ι →₀ W)) : Finite ι := by
  classical
  have hsi' : ∀ (T : Ideal R) (f : T →ₗ[R] R), IsSimpleModule R (LinearMap.range f) →
      Extends f := hsi
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  let g : Set ι → ((ι →₀ W) →ₗ[R] W) := fun A =>
    Finsupp.lsum ℕ fun i => if i ∈ A then LinearMap.id else 0
  have hext : ∀ A : Set ι, ∃ G : R →ₗ[R] R, ∀ (x : R) (hx : x ∈ L),
      G x = W.subtype (g A (e ⟨x, hx⟩)) := by
    intro A
    rcases eq_bot_or_eq_top (LinearMap.range (g A ∘ₗ e.toLinearMap)) with h | h
    · refine ⟨0, fun x hx => ?_⟩
      have h0 : g A ∘ₗ e.toLinearMap = 0 := LinearMap.range_eq_bot.mp h
      have : g A (e ⟨x, hx⟩) = 0 := LinearMap.congr_fun h0 ⟨x, hx⟩
      simp [this]
    · have hr : LinearMap.range (W.subtype ∘ₗ (g A ∘ₗ e.toLinearMap)) = W := by
        rw [LinearMap.range_comp, h, Submodule.map_top, Submodule.range_subtype]
      have hs : IsSimpleModule R (LinearMap.range (W.subtype ∘ₗ (g A ∘ₗ e.toLinearMap))) := by
        rw [hr]; infer_instance
      exact hsi' L _ hs
  choose G hG using hext
  have hGmul : ∀ A (x : R), G A x = x * G A 1 := fun A x => by
    rw [← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]
  have hinj : Function.Injective fun A => G A 1 := by
    intro A B hAB
    simp only at hAB
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ A ↔ i ∈ B) := by
      by_contra h
      push Not at h
      exact hne (Set.ext h)
    have : Nontrivial W := IsSimpleModule.nontrivial R W
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    set x : L := e.symm (Finsupp.single i w) with hx
    have hval : ∀ C : Set ι, G C (x : R) = if i ∈ C then (w : R) else 0 := by
      intro C
      rw [hG C (x : R) x.property]
      have : (⟨(x : R), x.property⟩ : L) = x := rfl
      rw [this, hx, LinearEquiv.apply_symm_apply]
      simp only [g, Finsupp.lsum_single]
      split_ifs <;> simp
    have hAB' : G A (x : R) = G B (x : R) := by rw [hGmul A, hGmul B, hAB]
    rw [hval A, hval B] at hAB'
    have hw' : (w : R) ≠ 0 := fun h => hw (Subtype.ext h)
    by_cases hA : i ∈ A
    · have hB : i ∉ B := fun hB => hi ⟨fun _ => hB, fun _ => hA⟩
      simp only [hA, hB, ↓reduceIte] at hAB'
      exact hw' hAB'
    · have hB : i ∈ B := by
        by_contra hB
        exact hi ⟨fun h => (hA h).elim, fun h => (hB h).elim⟩
      simp only [hA, hB, ↓reduceIte] at hAB'
      exact hw' hAB'.symm
  have : Countable (Set ι) := hinj.countable
  have h1 : Cardinal.mk (Set ι) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have h2 : Cardinal.aleph0 ≤ Cardinal.mk ι := Cardinal.aleph0_le_mk ι
  have h3 := Cardinal.cantor (Cardinal.mk ι)
  rw [← Cardinal.mk_set] at h3
  exact absurd (h2.trans_lt h3) (not_lt.mpr h1)

/-- **Countable, left simple-injective, nonzero left socle ⟹ IBN.** -/
theorem invariantBasisNumber [Countable R] (hsi : P_107.left R) (hs : P_100.left R) :
    InvariantBasisNumber R := by
  classical
  have hs' : Ring.socle R ≠ ⊥ := hs
  obtain ⟨W, hW⟩ : ∃ W : Ideal R, IsSimpleModule R W := by
    by_contra h
    push Not at h
    exact hs' (eq_bot_iff.mpr (TauCeti.socle_le fun m hm => (h m hm).elim))
  let I : Ideal R := isotypicComponent R R W
  have hI : IsIsotypicOfType R I W := IsIsotypicOfType.isotypicComponent R R W
  have : I.IsTwoSided :=
    isFullyInvariant_iff_isTwoSided.mp (Submodule.IsFullyInvariant.isotypicComponent R R W)
  obtain ⟨ι, ⟨e⟩⟩ := hI.linearEquiv_finsupp
  have : Finite ι := finite_of_countable hsi W I e
  refine invariantBasisNumber_of_isTwoSided_length I ?_ ?_
  · rw [Ne, Module.length_eq_zero_iff, not_subsingleton_iff_nontrivial,
      Submodule.nontrivial_iff_ne_bot]
    intro hbot
    have hle : W ≤ I := Submodule.le_isotypicComponent W
    rw [hbot, le_bot_iff] at hle
    have : Nontrivial W := IsSimpleModule.nontrivial R W
    rw [Submodule.nontrivial_iff_ne_bot] at this
    exact this hle
  · rw [e.length_eq, Module.length_finsupp, Module.length_eq_one_iff.mpr hW, mul_one]
    exact ENat.card_lt_top_of_finite.ne

end CountableIBN

end DartLean
