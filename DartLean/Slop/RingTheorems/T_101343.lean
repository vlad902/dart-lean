module

public import DartLean.Slop.RingTheorems.T_101343.FPFNakayama
public import DartLean.Slop.FPF.FPFQuotRing
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101343` — right FPF ∧ finite right uniform dimension ∧ ACC on left annihilators ⟹ right simple-injective

**Source** (`T_101343/CITE.yaml`, first step only): T. G. Faticoni, *Localization in finite dimensional FPF rings*, Pacific J. Math. 134
(1988) 79–99, Thm 4.3, Thm 4.6, Cor 4.7: such an `R` has a QF two-sided classical ring of
quotients `Q` (formalized, left-handed, in `T_100738` and `FPF/FPFQuotRing.lean`).
No published source is known for the second step.

**Proof of the second step** (left-handed core `P_107_left_of_FPF`, mirrored: `R` left FPF, `Q` its QF classical quotient ring,
`J = J(Q)`, `e₁, …, eₙ` a complete family of primitive idempotents of `Q`, `Sᵢ` the simple socle
of `Q eᵢ`, `ν` the Nakayama map `Sᵢ ≅ top(Q e_{ν i})`, and `𝒜 = {i | Q eᵢ Q ⊆ R}`).
* (Conductor) if `ε ∈ R` is idempotent and `Q ε ⊆ R + J`, then `Q ε ⊆ R` (both-sided fractions
  and nilpotency of `J`); symmetrically for `ε Q`.
* (Order) if a simple left `Q`-module `W` contains a simple left `R`-submodule, then every
  primitive `f` with `f W ≠ 0` lies in `𝒜`: in `Q / J` the block of `W` is contained in the image
  of `R`, by a common-denominator and descending-chain argument; the conductor step lifts this.
* (FPF) `i ∈ 𝒜 ⟹ ν i ∈ 𝒜`: otherwise there is `x ∈ Sᵢ` with `R x ⊊ Sᵢ`.  For the block
  idempotent `ε = e + ∑ τⱼ σⱼ` of `e = eᵢ` (`σⱼ ∈ e Q (ε - e)`) the cyclic module
  `R / K'`, `K' = R x + ∑ R x σⱼ`, is not a generator (its dual lies in `{a | ε a ∈ J}`), so by
  FPF it is not faithful; its nonzero core is then a two-sided ideal with `Q I₀ = I₀` (right
  Artinian `Q`), and `Q (I₀ e)` contains `Sᵢ` but lies in `R x`.
* (Counting) `ν` is injective on isomorphism classes, so `ν i ∈ 𝒜 ⟹ i ∈ 𝒜`.
* For `f(t) = t u` with simple image `V`: if `V eᵢ ≠ 0` then `V eᵢ` is a simple `R`-submodule of
  `Sᵢ`, so `ν i ∈ 𝒜` and `i ∈ 𝒜`.  Hence `V ε = V` for `ε = ∑_{i ∈ 𝒜} eᵢ`, and `c = u ε ∈ R`
  extends `f`.

The steps live in `T_101343/`: `OrderBlock` (the order step) and `FPFNakayama` (the FPF and
counting steps). The order `R ⊆ Q` is in `FPFQuotRing`, the conductor lemma in `TwoSidedOrders`,
and the idempotent and block lemmas in `SemiprimaryTops`; the Nakayama data `(eᵢ, Sᵢ, ν)` is `exists_nakayama_data`. -/

variable {R : Type u} [Ring R]

open QF101343 FPFQuotRing TwoSidedSpan SemiprimaryTop TwoSidedOrder in
/-- **Left-handed core of T_101343**: a left FPF ring of finite left uniform dimension with the
ACC on right annihilators is left simple-injective. -/
theorem P_107_left_of_FPF (h79 : P_79.{u}.left R) (h85 : P_85.left R) (h89 : P_89.right R) :
    P_107.left R := by
  classical
  obtain ⟨inst⟩ := FPFOre.P_94_right_of_P_79_left h79 h85 h89
  let _ := inst
  have hι := isOrder_ιQ h79 h85 h89
  have := isSemiprimaryRing_quotRing h79 h85 h89
  have := isArtinianRing_op_quotRing h79 h85 h89
  obtain ⟨n, e, S, ν, hcomp, hmax, hSS, hν, hrel⟩ :=
    exists_nakayama_data (injective_quotRing h79 h85 h89)
  have hE : ∀ i, (∀ p q, p * e i * q ∈ Set.range (ιQ (R := R))) →
      ∀ p q, p * e (ν i) * q ∈ Set.range (ιQ (R := R)) := fun i hi =>
    forall_mul_mem_range_of_fpf hι h79 hcomp hmax (hSS i).1 (hSS i).2 (hcomp.idem _) (hmax _)
      (hν i) hi
  have hF := forall_mul_mem_range_of_nu hcomp.idem hrel hE
  intro I f hsimple
  set V := LinearMap.range f with hV
  have hgen : ∀ v ∈ V, ∀ v' ∈ V, v' ≠ 0 → ∃ r : R, r * v' = v := by
    intro v hv v' hv' h0
    obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R
      (show (⟨v', hv'⟩ : V) ≠ 0 from fun h => h0 (congrArg Subtype.val h)) ⟨v, hv⟩
    exact ⟨r, congrArg Subtype.val hr⟩
  -- the blocks met by `V` lie in `𝒜`
  have hblock : ∀ v ∈ V, ∀ j, ιQ v * e j ≠ 0 → ∀ p q, p * e j * q ∈ Set.range (ιQ (R := R)) := by
    intro v hv j hx₀
    set x₀ := ιQ v * e j with hx₀def
    have hv0 : v ≠ 0 := fun h => hx₀ (by rw [hx₀def, h, map_zero, zero_mul])
    have hle : Ideal.span {x₀} ≤ Ideal.span {e j} := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hne := (hSS j).2.2 _ hle (fun h => hx₀ (Ideal.span_singleton_eq_bot.mp h))
    obtain ⟨s₀, ⟨hs₀S, hs₀x⟩, hs₀⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hs₀x
    obtain ⟨a, c, hc, hcq⟩ := hι.left q
    have hmeq : ιQ (a * v) * e j = ιQ c * (q * x₀) := by
      rw [map_mul, ← hcq, hx₀def]; simp only [mul_assoc]
    have hmem : ιQ (a * v) * e j ∈ S j := by
      rw [hmeq]; exact (S j).mul_mem_left _ hs₀S
    have hav : a * v ≠ 0 := fun h => by
      apply hs₀
      apply hc.mul_left_cancel
      rw [mul_zero, ← hmeq, h, map_zero, zero_mul]
    obtain ⟨r', hr'⟩ := hgen v hv (a * v) (V.smul_mem a hv) hav
    have hx₀S : x₀ ∈ S j := by
      rw [hx₀def, ← hr', map_mul, mul_assoc]
      exact (S j).mul_mem_left _ hmem
    have hX : ∀ r : R, ιQ r * x₀ ≠ 0 → ∃ r' : R, ιQ r' * (ιQ r * x₀) = x₀ := by
      intro r hr
      have hrv : r * v ≠ 0 := fun h => hr (by
        rw [hx₀def, ← mul_assoc, ← map_mul, h, map_zero, zero_mul])
      obtain ⟨r'', hr''⟩ := hgen v hv (r * v) (V.smul_mem r hv) hrv
      exact ⟨r'', by rw [hx₀def, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc r'',
        hr'']⟩
    exact hF j (forall_mul_mem_range_of_simple hι (isSimpleModule_span_of_mem (hSS j).1 hx₀S hx₀)
      hX (hcomp.idem _) (hmax _)
      (exists_mul_mul_ne_zero_of_nonempty_linearEquiv (hcomp.idem _) (hmax _) (hSS j).1 (hν j)
        hx₀S hx₀))
  -- `ε = ∑_{𝒜} eᵢ` is the identity on `V`
  set T := Finset.univ.filter (fun j => ∀ p q, p * e j * q ∈ Set.range (ιQ (R := R)))
  set ε := ∑ j ∈ T, e j with hε
  have hVε : ∀ v ∈ V, ιQ v * ε = ιQ v := by
    intro v hv
    conv_rhs => rw [← mul_one (ιQ v), ← hcomp.complete, Finset.mul_sum]
    rw [hε, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => ∀ p q, p * e j * q ∈ Set.range (ιQ (R := R))), left_eq_add]
    refine Finset.sum_eq_zero fun j hj => ?_
    by_contra h
    exact (Finset.mem_filter.mp hj).2 (hblock v hv j h)
  -- extend `ι ∘ f` to `R → Q`
  let _ : Module R (QuotRing R) := Module.compHom _ (ιQ (R := R))
  obtain ⟨E, _, _, ιE, hE'⟩ := exists_isInjectiveHull (R := R) R
  have hinjR : Module.Injective R (QuotRing R) :=
    injective_R h79 h85 h89 isRightQuot_ιQ (fun _ _ => rfl) hE'
  obtain ⟨G, hG⟩ := hinjR.out I.subtype I.injective_subtype
    (LinearMap.toSpanSingleton R (QuotRing R) 1 ∘ₗ f)
  have hGt : ∀ t : I, ιQ (f t) = ιQ (t : R) * G 1 := fun t => by
    have h1 := hG t
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
      Submodule.coe_subtype] at h1
    have h2 : G (t : R) = ιQ (t : R) * G 1 := by
      conv_lhs => rw [show (t : R) = (t : R) • (1 : R) by rw [smul_eq_mul, mul_one], map_smul]
      rfl
    rw [← h2, h1]
    exact (mul_one _).symm
  obtain ⟨c, hc⟩ : G 1 * ε ∈ (ιQ (R := R)).range := by
    rw [hε, Finset.mul_sum]
    refine sum_mem fun j hj => ?_
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hj).2 (G 1) 1
    exact ⟨a, by rw [ha, mul_one]⟩
  refine ⟨LinearMap.toSpanSingleton R R c, fun x hx => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
  apply (isRightQuot_ιQ (R := R)).inj
  rw [map_mul, hc, ← mul_assoc, ← hGt ⟨x, hx⟩, hVε _ (LinearMap.mem_range_self f _)]

/-- **T_101343, mirror** (side codes `2, 2, 3 ⟹ 2`): *left FPF ∧ finite left uniform dimension ∧
ACC on right annihilators ⟹ left simple-injective*. -/
theorem T_101343_left : P_79.{u}.left R ∧ P_85.left R ∧ P_89.right R → P_107.left R :=
  fun ⟨h79, h85, h89⟩ => P_107_left_of_FPF h79 h85 h89

/-- **T_101343** (DaRT side codes `3, 3, 2 ⟹ 3`): *right FPF ∧ finite right uniform dimension ∧
ACC on left annihilators ⟹ right simple-injective*. -/
@[dart_ring_theorem]
theorem T_101343 : P_79.{u}.right R ∧ P_85.right R ∧ P_89.left R → P_107.right R :=
  fun ⟨h79, h85, h89⟩ => P_107_left_of_FPF (R := Rᵐᵒᵖ) h79 h85
    ((RingProperty.left_iff_right_op R).mp h89)

end DartLean
