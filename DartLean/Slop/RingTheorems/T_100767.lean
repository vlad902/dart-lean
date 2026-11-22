module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.RingTheorems.T_100443

@[expose] public section

universe u

namespace DartLean

/-! # `T_100767` — semiperfect ∧ left Bezout ∧ essential left socle ⟹ left Kasch

**Proof** (a length count).  Let `1 = ε₁ + ⋯ + εₙ` with orthogonal local idempotents `εᵢ`
(semiperfect).  The left socle `S` is essential, so each `R εᵢ` contains a minimal left ideal
`R yᵢ`.  The `R yᵢ` are independent (`yᵢ εⱼ = δᵢⱼ yᵢ`), so `V = ∑ R yᵢ` has length `n`.  `V` is a
finitely generated left ideal, hence `V = R z` (left Bezout), and `z ∈ S` gives `J z = 0`.  Now
`R z = ∑ⱼ R (εⱼ z)`, and each `R (εⱼ z)` is zero or simple: if `t εⱼ z ≠ 0` then `t εⱼ ∉ J`, so
`εⱼ - s t εⱼ ∈ J` for some `s` (`εⱼ` local) and `εⱼ z = s t εⱼ z`.  Comparing lengths,
`n ≤ ℓ(R z) ≤ #{j | εⱼ z ≠ 0}`, so every `εⱼ z ≠ 0` and `R (εⱼ z)` is a minimal left ideal of the
type of `εⱼ`.  Every local idempotent `e` has the type of some `εⱼ` (`e = ∑ e εⱼ e ∉ J`), so every
simple left module (the top of some local `R e`) embeds in `R`: `R` is left Kasch.

Only one finitely generated left ideal is required to be cyclic, and essentiality of the socle is
used only to meet each `R εᵢ`.  By-product: `R ⧸ J ≅ R z ⊆ S`.  Uncited: own proof (a length count in place of multiplicity bookkeeping).  The conclusion f.g. left
socle (`2:99`) also holds but is already derivable from the hypotheses.
-/

namespace BezoutKasch

open ContKasch

variable {R : Type u} [Ring R]

/-- `εⱼ z` is zero or a minimal element when `z` lies in the socle and `εⱼ` is local. -/
theorem isMinElt_mul {e z : R} (he : IsLocalIdempotent e) (hz : z ∈ Ring.socle R)
    (h0 : e * z ≠ 0) : IsMinElt (e * z) := by
  refine ⟨h0, fun t ht => ?_⟩
  have hte : t * e ∉ Ring.jacobson R := fun hJ => ht (by
    rw [← mul_assoc]; exact jacobson_mul_socle_eq_zero hJ hz)
  obtain ⟨s, hs⟩ := exists_sub_mem_of_not_mem he hte
  refine ⟨s, ?_⟩
  have h1 : (e - s * (t * e)) * z = 0 := jacobson_mul_socle_eq_zero hs hz
  rw [sub_mul, sub_eq_zero] at h1
  rw [show s * (t * (e * z)) = s * (t * e) * z by simp only [mul_assoc]]
  exact h1.symm

theorem length_span_le_one {e z : R} (he : IsLocalIdempotent e) (hz : z ∈ Ring.socle R) :
    Module.length R (Ideal.span {e * z}) ≤ 1 := by
  by_cases h0 : e * z = 0
  · have : Subsingleton (Ideal.span {e * z}) := by
      rw [h0, Ideal.span_singleton_eq_bot.mpr rfl]; infer_instance
    rw [Module.length_eq_zero]; exact zero_le_one
  · have : IsSimpleModule R (Ideal.span {e * z}) :=
      isSimpleModule_iff_isAtom.mpr (isMinElt_mul he hz h0).isAtom
    rw [Module.length_eq_one R]

theorem main (h67 : P_67.left R) (h25 : P_25 R) (h101 : P_101.left R) : P_81.left R := by
  classical
  have : IsBezout R := h67
  have hR := isSemiperfectRing_of_P_25 h25
  obtain ⟨n, ε, hc, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  have hεε : ∀ i j, i ≠ j → ε i * ε j = 0 := fun i j hij => hc.ortho hij
  -- a minimal left ideal inside each `R εᵢ`
  have hdata : ∀ i, ∃ y : R, IsMinElt y ∧ y * ε i = y := by
    intro i
    have hf := hloc i
    have hne := h101 (Ideal.span {ε i})
      (fun h0 => hf.ne_zero (Ideal.span_singleton_eq_bot.mp h0))
    have := isSemisimpleModule_of_le_socle
      (inf_le_left : Ring.socle R ⊓ Ideal.span {ε i} ≤ Ring.socle R)
    rcases IsSemisimpleModule.eq_bot_or_exists_simple_le (Ring.socle R ⊓ Ideal.span {ε i}) with
      h0 | ⟨m, hm, hms⟩
    · exact absurd h0 hne
    have hat := isSimpleModule_iff_isAtom.mp hms
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hat.1
    exact ⟨y, isMinElt_of_isAtom hat hy hy0,
      (TauCeti.mem_span_singleton_iff_mul_eq_self hf.isIdempotentElem).mp (hm hy).2⟩
  choose y hy hyε using hdata
  -- `V = ∑ R yᵢ = R z`
  set V : Ideal R := Ideal.span (Set.range y) with hV
  have hVfg : V.FG := ⟨Finset.univ.image y, by simp [hV]⟩
  have hVp : V.IsPrincipal := IsBezout.isPrincipal_of_FG V hVfg
  set z := Submodule.IsPrincipal.generator V with hzdef
  have hVz : V = Ideal.span {z} := (Submodule.IsPrincipal.span_singleton_generator V).symm
  have hzV : z ∈ V := Submodule.IsPrincipal.generator_mem V
  have hVS : V ≤ Ring.socle R := by
    rw [hV, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (hy i).mem_socle
  have hzS : z ∈ Ring.socle R := hVS hzV
  -- lower bound: `n ≤ ℓ(R z)`
  have hlow : (n : ℕ∞) ≤ Module.length R (Ideal.span {z}) := by
    let Φ₀ : (Π i, Ideal.span {y i}) →ₗ[R] R :=
      ∑ i, (Ideal.span {y i}).subtype ∘ₗ LinearMap.proj i
    have hΦ₀ : ∀ x, Φ₀ x = ∑ i, (x i : R) := fun x => by
      simp [Φ₀, LinearMap.sum_apply]
    have hmem : ∀ x, Φ₀ x ∈ Ideal.span {z} := fun x => by
      rw [hΦ₀, ← hVz]
      refine Submodule.sum_mem _ fun i _ => ?_
      have : Ideal.span {y i} ≤ V := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.subset_span ⟨i, rfl⟩
      exact this (x i).property
    let Φ := Φ₀.codRestrict (Ideal.span {z}) hmem
    have hinj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      have hx0 : Φ₀ x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      rw [Submodule.mem_bot]
      funext j
      have hxi : ∀ i, (x i : R) * ε i = x i := fun i => by
        obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.mp (x i).property
        rw [← hc', mul_assoc, hyε]
      have key : Φ₀ x * ε j = x j := by
        rw [hΦ₀, Finset.sum_mul, Finset.sum_eq_single j]
        · exact hxi j
        · intro i _ hij
          rw [← hxi i, mul_assoc, hεε i j hij, mul_zero]
        · simp
      apply Subtype.ext
      rw [← key, hx0, zero_mul]; rfl
    have h1 := Module.length_le_of_injective Φ hinj
    rw [Module.length_pi_of_fintype] at h1
    have hone : ∀ i, Module.length R (Ideal.span {y i}) = 1 := fun i => by
      have : IsSimpleModule R (Ideal.span {y i}) :=
        isSimpleModule_iff_isAtom.mpr (hy i).isAtom
      exact Module.length_eq_one R _
    simpa [hone] using h1
  -- upper bound: `ℓ(R z) ≤ ∑ⱼ ℓ(R εⱼ z)`
  have hup : Module.length R (Ideal.span {z}) ≤
      ∑ j, Module.length R (Ideal.span {ε j * z}) := by
    let Ψ₀ : (Π j, Ideal.span {ε j * z}) →ₗ[R] R :=
      ∑ j, (Ideal.span {ε j * z}).subtype ∘ₗ LinearMap.proj j
    have hΨ₀ : ∀ x, Ψ₀ x = ∑ j, (x j : R) := fun x => by
      simp [Ψ₀, LinearMap.sum_apply]
    have hmem : ∀ x, Ψ₀ x ∈ Ideal.span {z} := fun x => by
      rw [hΨ₀]
      refine Submodule.sum_mem _ fun j _ => ?_
      obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.mp (x j).property
      rw [← hc', ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self z)
    let Ψ := Ψ₀.codRestrict (Ideal.span {z}) hmem
    have hsurj : Function.Surjective Ψ := by
      rintro ⟨w, hw⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hw
      refine ⟨fun j => ⟨c * (ε j * z), Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)⟩,
        Subtype.ext ?_⟩
      change Ψ₀ _ = c * z
      rw [hΨ₀]
      simp only
      rw [← Finset.mul_sum, ← Finset.sum_mul, hc.complete, one_mul]
    have := Module.length_le_of_surjective Ψ hsurj
    rwa [Module.length_pi_of_fintype] at this
  -- every `εⱼ z` is nonzero
  have hne : ∀ j, ε j * z ≠ 0 := by
    intro j0 hj0
    have hle : ∑ j, Module.length R (Ideal.span {ε j * z}) ≤ ((n - 1 : ℕ) : ℕ∞) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have h0 : Module.length R (Ideal.span {ε j0 * z}) = 0 := by
        rw [Module.length_eq_zero_iff, hj0, Ideal.span_singleton_eq_bot.mpr rfl]
        infer_instance
      rw [h0, zero_add]
      calc ∑ j ∈ Finset.univ.erase j0, Module.length R (Ideal.span {ε j * z})
          ≤ (Finset.univ.erase j0).card • (1 : ℕ∞) :=
            Finset.sum_le_card_nsmul _ _ _ fun j _ => length_span_le_one (hloc j) hzS
        _ = ((n - 1 : ℕ) : ℕ∞) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
              nsmul_one]
    have := (hlow.trans hup).trans hle
    have hn : n ≤ n - 1 := by exact_mod_cast this
    have : 0 < n := Fin.pos j0
    omega
  -- Kasch
  refine p81_left_of_forall_isMaximal_ann fun m hm => ?_
  obtain ⟨e, he, h1e, hJ⟩ := exists_local_of_isMaximal hR hm
  have hj : ∃ j, e * 1 * ε j ∉ Ring.jacobson R := by
    by_contra hcon
    push Not at hcon
    apply he.not_mem_jacobson
    have : e = ∑ j, e * 1 * ε j * e := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hc.complete, mul_one, mul_one,
        he.isIdempotentElem.eq]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hcon j)
  obtain ⟨j, hj⟩ := hj
  have htyp := typ_eq_of_not_mem he (hloc j) hj
  have hmin := isMinElt_mul (hloc j) hzS (hne j)
  obtain ⟨k, hk, -, hek⟩ := rel_of_typ_eq (f := 1) he (hloc j) htyp hmin (mul_one _)
    (by rw [← mul_assoc, (hloc j).isIdempotentElem.eq]; exact hne j)
  refine ⟨e * k, hek, fun x hx => ?_⟩
  have hxe : x * e ∈ m := by
    rw [show x * e = x - x * (1 - e) by noncomm_ring]
    exact m.sub_mem hx (m.mul_mem_left x h1e)
  rw [← mul_assoc]
  exact hk.jac_mul (hJ x hxe)

end BezoutKasch

variable {R : Type u} [Ring R]

/-- **T_100767** (matching `T_100767/LOG.yaml`, side codes `2 ∧ 0 ∧ 2 ⟹ 2`): *left Bezout ∧
semiperfect ∧ essential left socle ⟹ left Kasch*. -/
@[dart_ring_theorem]
theorem T_100767 : P_67.left R ∧ P_25 R ∧ P_101.left R → P_81.left R :=
  fun ⟨h67, h25, h101⟩ => BezoutKasch.main h67 h25 h101

/-- **T_100767, mirror** (side codes `3 ∧ 0 ∧ 3 ⟹ 3`). -/
theorem T_100767_mirror : P_67.right R ∧ P_25 R ∧ P_101.right R → P_81.right R :=
  fun ⟨h67, h25, h101⟩ => BezoutKasch.main (R := Rᵐᵒᵖ) h67 ((P_25.symmetric_iff R).mp h25) h101

end DartLean
