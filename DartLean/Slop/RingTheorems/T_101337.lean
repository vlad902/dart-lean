module

public import DartLean.Slop.RingTheorems.T_101326
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.ChainConditions.LayerAnnihilatorDCC

@[expose] public section

universe u

namespace DartLean

/-! # `T_101337` — right Bézout ∧ left Goldie ⟹ right Goldie

**Strengthened** from the pending row's conclusion "ACC on right annihilators" (`P_89.right`) to
"right Goldie" (`P_86.right` = finite right uniform dimension ∧ ACC on right annihilators).

**Proof.**  Let `R` be right Bézout (`P_67.right`) and left Goldie (`P_86.left`), `P` its prime
radical, `A = R ⧸ P` and `S = {c | c̄ regular in A}`.

1. *Finite right uniform dimension* is `T_101222` (right Bézout ∧ finite left uniform dimension).
2. *ACC on right annihilators*, equivalently DCC on left annihilators, is
   `LayerAnnihilatorDCC.P_89_right_of_layers` for the chain `I i = Pⁱ`, which
   reaches `0` by Lanski's theorem (`FisherNil.isNilpotent_of_goldie`).  Its inputs:
   * (i) elements of `S` are left cancellable (`BezoutGoldieOre.eq_zero_of_mul_eq_zero`);
   * (ii) `c Pⁱ = Pⁱ` for `c ∈ S`, `i ≥ 1` (`BezoutLayerFinite.exists_mul_eq_of_mem_pow`);
   * DCC on the `S`-divisible left ideals `V` with `Pⁱ⁺¹ ≤ V ≤ Pⁱ`, for every `i ≥ 0`
     (`not_strictAnti_of_isDivLayer`): the image `W` of `V` in the layer `Pⁱ ⧸ Pⁱ⁺¹` is a
     **closed** submodule.  If `W ≤ₑ D` and `m ∈ D`, the colon ideal `(W : m)` contains `P` and
     its image in `A` is essential, so it contains a regular element of `A` (Goldie's theorem for
     the semiprime left Goldie ring `A`, `BezoutLayerFinite.P_86_left_quotient`); `S`-divisibility
     then puts `m` in `W`.  The layer has finite uniform dimension
     (`BezoutLayerFinite.layer_finite`), so closed submodules satisfy DCC
     (`PIRFudOre.not_strictAnti_of_isClosedSubmodule`);
   * DCC on the saturations `{u | ∃ c ∈ S, ∃ a ∈ H, c u - a ∈ P}` of left annihilators: by the
     left Ore condition in `A` (Goldie) a saturation is a left ideal (`satIdeal`), and it is an
     `S`-divisible left ideal between `P` and `R`, so the previous item at `i = 0` applies.

Robson, *Rings in which finitely generated right ideals are principal*, Proc. LMS
(3) 17 (1967) and Goldie (1960) treat only semiprime or two-sided Goldie rings; no published source
is known for the one-sided statement.
-/

variable {R : Type u} [Ring R]

namespace T_101337Aux

open BezoutLayerFinite LayerAnnihilatorDCC

/-- `WellFoundedLT` from the absence of a strictly decreasing `ℕ`-chain. -/
theorem wellFoundedLT_of_not_strictAnti {α : Type*} [Preorder α]
    (h : ∀ f : ℕ → α, ¬ StrictAnti f) : WellFoundedLT α :=
  wellFoundedGT_of_forall_not_strictMono (α := αᵒᵈ) fun f hf => h f hf

/-- The elements regular modulo the prime radical. -/
def S (R : Type u) [Ring R] : Set R :=
  {c | Ideal.Quotient.mk (DartLean.Small.nilRad R) c ∈ nonZeroDivisors (R ⧸ DartLean.Small.nilRad R)}

/-- The image in the layer `Pⁱ ⧸ Pⁱ⁺¹` of a left ideal `V`. -/
def W (i : ℕ) (V : Ideal R) :
    Submodule R (↥(DartLean.Small.nilRad R ^ i) ⧸ Submodule.comap (DartLean.Small.nilRad R ^ i).subtype (DartLean.Small.nilRad R ^ (i + 1))) :=
  (Submodule.comap (DartLean.Small.nilRad R ^ i).subtype V).map (Submodule.mkQ _)

theorem mem_W_iff {i : ℕ} {V : Ideal R} (hV : DartLean.Small.nilRad R ^ (i + 1) ≤ V) {x : R} (hx : x ∈ DartLean.Small.nilRad R ^ i) :
    Submodule.mkQ _ (⟨x, hx⟩ : ↥(DartLean.Small.nilRad R ^ i)) ∈ W i V ↔ x ∈ V := by
  refine ⟨fun h => ?_, fun h => Submodule.mem_map.mpr ⟨⟨x, hx⟩, h, rfl⟩⟩
  obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp h
  have hd : (y : R) - x ∈ DartLean.Small.nilRad R ^ (i + 1) := by
    have := (Submodule.Quotient.eq _).mp hxy
    simpa using this
  have : x = y - (y - x) := by abel
  rw [this]
  exact V.sub_mem hy (hV hd)

theorem smul_mk_eq_zero {i : ℕ} {p : R} (hp : p ∈ primeRadical R) (m : ↥(DartLean.Small.nilRad R ^ i) ⧸
    Submodule.comap (DartLean.Small.nilRad R ^ i).subtype (DartLean.Small.nilRad R ^ (i + 1))) : p • m = 0 := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ m
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact T_101326Aux.mul_mem_pow_succ hp hx

variable (hb : IsBezout Rᵐᵒᵖ) (hg : P_86.left R)
include hb hg

/-- The image in the layer `Pⁱ ⧸ Pⁱ⁺¹` of an `S`-divisible left ideal is a closed submodule. -/
theorem isClosedSubmodule_W {i : ℕ} {V : Ideal R} (hV1 : DartLean.Small.nilRad R ^ (i + 1) ≤ V)
    (hdiv : ∀ c ∈ S R, ∀ z ∈ DartLean.Small.nilRad R ^ i, c * z ∈ V → z ∈ V) : IsClosedSubmodule (W i V) := by
  set π : R →+* R ⧸ DartLean.Small.nilRad R := Ideal.Quotient.mk (DartLean.Small.nilRad R)
  have h86 := P_86_left_quotient hb hg
  have h11 : P_11 (R ⧸ DartLean.Small.nilRad R) := MarkovMaxPICore.P_11_quotient_primeRadical
  have hns := Goldie.isLeftNonsingular_of_semiprime h11 h86.2
  have hπ0 : ∀ x, π x = 0 ↔ x ∈ primeRadical R := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  intro D hD
  refine le_antisymm (fun m hmD => ?_) hD.1
  let J0 : Ideal R := (W i V).comap (LinearMap.toSpanSingleton R _ m)
  have hJ0 : ∀ a, a ∈ J0 ↔ a • m ∈ W i V := fun a => Iff.rfl
  let J : Ideal (R ⧸ DartLean.Small.nilRad R) := J0.map π
  have hJ : IsEssential J := by
    intro K hK
    obtain ⟨kb, hkb, hkb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective kb
    by_cases hbm : b • m ∈ W i V
    · exact (Submodule.ne_bot_iff _).mpr
        ⟨π b, ⟨Ideal.mem_map_of_mem _ ((hJ0 b).mpr hbm), hkb⟩, hkb0⟩
    · have hne : (R ∙ (b • m)) ≠ ⊥ := by
        rw [Ne, Submodule.span_singleton_eq_bot]
        rintro h0
        exact hbm (h0 ▸ Submodule.zero_mem _)
      have hle : (R ∙ (b • m)) ≤ D := by
        rw [Submodule.span_singleton_le_iff_mem]
        exact D.smul_mem b hmD
      obtain ⟨y, ⟨hyW, hyS⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (hD.2 _ hle hne)
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hyS
      refine (Submodule.ne_bot_iff _).mpr ⟨π (r * b), ⟨Ideal.mem_map_of_mem _ ?_, ?_⟩, ?_⟩
      · rw [hJ0, mul_smul]; exact hyW
      · rw [map_mul]; exact K.smul_mem _ hkb
      · intro h0
        rw [hπ0] at h0
        apply hy0
        rw [← mul_smul]
        exact smul_mk_eq_zero h0 m
  obtain ⟨ca, hcaJ, hcareg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential h11 hns h86.1 hJ
  obtain ⟨c, hcJ0, rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp
    hcaJ
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ m
  have hcm : c • Submodule.mkQ _ (⟨x, hx⟩ : ↥(DartLean.Small.nilRad R ^ i)) ∈ W i V := (hJ0 c).mp hcJ0
  rw [← map_smul] at hcm
  have hcx : c * x ∈ V := (mem_W_iff hV1 (Ideal.mul_mem_left _ c hx)).mp hcm
  exact (mem_W_iff hV1 hx).mpr (hdiv c hcareg x hx hcx)

/-- **DCC on `S`-divisible layer ideals**, at every level `i ≥ 0`. -/
theorem not_strictAnti_of_isDivLayer (i : ℕ) {V : ℕ → Ideal R}
    (hV : ∀ n, IsDivLayer (S R) (fun j => DartLean.Small.nilRad R ^ j) i (V n)) (hanti : StrictAnti V) : False := by
  refine PIRFudOre.not_strictAnti_of_isClosedSubmodule (layer_finite hb hg i)
    (A := fun n => W i (V n)) (fun n => isClosedSubmodule_W hb hg (hV n).1 (hV n).2.2)
    fun a b hab => lt_of_le_of_ne (show W i (V b) ≤ W i (V a) from
      Submodule.map_mono (Submodule.comap_mono (hanti hab).le))
      fun heq => (hanti hab).ne ?_
  have heq' : W i (V b) = W i (V a) := heq
  refine le_antisymm (hanti hab).le (fun x hx => ?_)
  have hxi : x ∈ DartLean.Small.nilRad R ^ i := (hV a).2.1 hx
  have : Submodule.mkQ _ (⟨x, hxi⟩ : ↥(DartLean.Small.nilRad R ^ i)) ∈ W i (V a) := (mem_W_iff (hV a).1 hxi).mpr hx
  rw [← heq'] at this
  exact (mem_W_iff (hV b).1 hxi).mp this

omit hb hg in
theorem mem_P_iff {x : R} : x ∈ DartLean.Small.nilRad R ^ 1 ↔ x ∈ primeRadical R := by
  rw [Submodule.pow_one, TwoSidedIdeal.mem_asIdeal]

omit hb hg in
theorem one_mem_S : (1 : R) ∈ S R := by
  simp only [S, Set.mem_ofPred_eq, map_one]
  exact one_mem _

omit hb hg in
theorem mul_mem_S {c d : R} (hc : c ∈ S R) (hd : d ∈ S R) : d * c ∈ S R := by
  simp only [S, Set.mem_ofPred_eq, map_mul] at hc hd ⊢
  exact mul_mem hd hc

/-- The left Ore condition modulo `P` with denominators in `S` (Goldie's theorem for `A`). -/
theorem exists_ore_S {c : R} (hc : c ∈ S R) (r : R) :
    ∃ d ∈ S R, ∃ e : R, d * r - e * c ∈ primeRadical R := by
  have h86 := P_86_left_quotient hb hg
  have h11 : P_11 (R ⧸ DartLean.Small.nilRad R) := MarkovMaxPICore.P_11_quotient_primeRadical
  obtain ⟨u, v, huv⟩ := Goldie.exists_ore h11 h86.2 h86.1 (Ideal.Quotient.mk (DartLean.Small.nilRad R) r) ⟨_, hc⟩
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (u : R ⧸ DartLean.Small.nilRad R)
  obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨d, show Ideal.Quotient.mk (DartLean.Small.nilRad R) d ∈ _ by rw [hd]; exact u.property, e, ?_⟩
  rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul,
    hd, he, huv, sub_self]

/-- The saturation of a left ideal `H` modulo `P`, as a left ideal (left Ore condition in `A`). -/
def satIdeal (H : Ideal R) : Ideal R where
  carrier := sat (S R) (DartLean.Small.nilRad R ^ 1) H
  zero_mem' := ⟨1, one_mem_S, 0,
    H.zero_mem, by simp⟩
  add_mem' := by
    rintro u₁ u₂ ⟨c₁, hc₁, a₁, ha₁, h₁⟩ ⟨c₂, hc₂, a₂, ha₂, h₂⟩
    obtain ⟨d, hd, e, hde⟩ := exists_ore_S hb hg hc₂ c₁
    refine ⟨d * c₁, mul_mem_S hc₁ hd, d * a₁ + e * a₂,
      H.add_mem (H.mul_mem_left _ ha₁) (H.mul_mem_left _ ha₂), ?_⟩
    rw [mem_P_iff] at h₁ h₂ ⊢
    have : d * c₁ * (u₁ + u₂) - (d * a₁ + e * a₂) =
        d * (c₁ * u₁ - a₁) + ((d * c₁ - e * c₂) * u₂ + e * (c₂ * u₂ - a₂)) := by noncomm_ring
    rw [this]
    exact (primeRadical R).add_mem ((primeRadical R).mul_mem_left _ _ h₁)
      ((primeRadical R).add_mem ((primeRadical R).mul_mem_right _ _ hde)
        ((primeRadical R).mul_mem_left _ _ h₂))
  smul_mem' := by
    rintro r u ⟨c, hc, a, ha, h⟩
    obtain ⟨d, hd, e, hde⟩ := exists_ore_S hb hg hc r
    refine ⟨d, hd, e * a, H.mul_mem_left _ ha, ?_⟩
    rw [mem_P_iff] at h ⊢
    have : d * (r • u) - e * a = (d * r - e * c) * u + e * (c * u - a) := by
      rw [smul_eq_mul]; noncomm_ring
    rw [this]
    exact (primeRadical R).add_mem ((primeRadical R).mul_mem_right _ _ hde)
      ((primeRadical R).mul_mem_left _ _ h)

theorem isDivLayer_satIdeal (H : Ideal R) :
    IsDivLayer (S R) (fun j => DartLean.Small.nilRad R ^ j) 0 (satIdeal hb hg H) := by
  refine ⟨fun u hu => ⟨1, one_mem_S, 0, H.zero_mem, by rw [one_mul, sub_zero]; exact hu⟩,
    fun _ _ => by simp only [Submodule.pow_zero, Ideal.one_eq_top, Submodule.mem_top], ?_⟩
  · rintro c hc z - ⟨d, hd, a, ha, h⟩
    exact ⟨d * c, mul_mem_S hc hd, a, ha, by rw [mul_assoc]; exact h⟩

/-- The elements of `S` are left cancellable (Hopfian lemma, `BezoutGoldieOre`). -/
theorem eq_zero_of_mem_S {c : R} (hc : c ∈ S R) {z : R} (hcz : c * z = 0) : z = 0 := by
  refine BezoutGoldieOre.eq_zero_of_mul_eq_zero hb hg (primeRadical R)
    (fun x hx => isNilpotent_of_mem_primeRadical hx) (fun y hy => ?_) hcz
  rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.Quotient.eq_zero_iff_mem] at hy ⊢
  rw [map_mul] at hy
  exact hc.1 _ hy

/-- **ACC on right annihilators** for a right Bézout left Goldie ring
(`LayerAnnihilatorDCC.P_89_right_of_layers`). -/
theorem P_89_right : P_89.right R := by
  have hS1 : (1 : R) ∈ S R := one_mem_S
  obtain ⟨h, hh⟩ := FisherNil.isNilpotent_of_goldie hg (DartLean.Small.nilRad R)
    (fun x hx => isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp hx))
  rw [Ideal.zero_eq_bot] at hh
  refine P_89_right_of_layers (S := S R) (I := fun j => DartLean.Small.nilRad R ^ j)
    (fun c hc z hz => eq_zero_of_mem_S hb hg hc hz) (fun i hi c hc x hx => ?_) hS1
    (fun a b hab => Ideal.pow_le_pow_right hab) hh (fun i _ _ => ?_) ?_
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    refine exists_mul_eq_of_mem_pow hb hg (fun y hy => ?_) k hx
    rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.Quotient.eq_zero_iff_mem] at hy ⊢
    rw [map_mul] at hy
    exact hc.1 _ hy
  · exact wellFoundedLT_of_not_strictAnti fun f hf =>
      not_strictAnti_of_isDivLayer hb hg i (V := fun n => (f n).val) (fun n => (f n).property)
        fun a b hab => hf hab
  · refine wellFoundedLT_of_not_strictAnti fun f hf => ?_
    choose H _ hH using fun n => (f n).property
    refine not_strictAnti_of_isDivLayer hb hg 0 (V := fun n => satIdeal hb hg (H n))
      (fun n => isDivLayer_satIdeal hb hg (H n)) fun a b hab => ?_
    have := hf hab
    rw [← Subtype.coe_lt_coe, hH a, hH b] at this
    exact SetLike.coe_ssubset_coe.mp this

end T_101337Aux

open T_101337Aux in
/-- **T_101337** (matching `T_101337/LOG.yaml`, side codes `3:67 ∧ 2:86 ⟹ 3:86`):
*right Bézout ∧ left Goldie ⟹ right Goldie* (strengthened from `3:89`). -/
@[dart_ring_theorem]
theorem T_101337 : P_67.right R ∧ P_86.left R → P_86.right R := by
  rintro ⟨hb67, hg⟩
  exact T_116.mpr ⟨P_89_right hb67 hg, T_101222 ⟨hb67, hg.1⟩⟩

/-- **T_101337, mirror** (side codes `2:67 ∧ 3:86 ⟹ 2:86`): `T_101337` at `Rᵐᵒᵖ`. -/
theorem T_101337_right : P_67.left R ∧ P_86.right R → P_86.left R := fun ⟨h67, h86⟩ ↦
  P_86.well_defined (RingEquiv.opOp R).symm
    (T_101337 (R := Rᵐᵒᵖ) ⟨P_67.well_defined (RingEquiv.opOp R) h67, h86⟩)

end DartLean
