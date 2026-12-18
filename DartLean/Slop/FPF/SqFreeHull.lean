module

public import DartLean.Slop.FPF.SqFreeIdealBasics
public import DartLean.Slop.FPF.FPFHullFiniteType

@[expose] public section

/-! # Square-free left ideals in left FPF rings

Over a left FPF ring every nonzero left ideal contains a nonzero square-free left ideal
(`exists_sqFree_le`). The endomorphism ring of the injective hull `E` of `R`, modulo the maps
with essential kernel, has a full abelian idempotent (`FPFHullTrace.exists_full_abelianIdem`).
Lift it to a projection `p` of `E`. Then `p E` is square free: an isomorphism between disjoint
nonzero submodules of `p E`, extended by zero over a complement, gives a nonzero square-zero
element of the corner, which is reduced since it is abelian and regular. Fullness writes
`1 ≡ ∑ bᵢ p aᵢ` modulo maps with essential kernel, so on a nonzero left ideal some `p aᵢ` is
injective on a nonzero submodule, which thus embeds in `p E`.
-/

namespace DartLean.FPFSqFree

open QCTypes MulOpposite

universe u

/-- In a regular ring, the corner of an abelian idempotent has no nonzero square-zero
elements. -/
theorem eq_zero_of_corner_sq {S : Type*} [Ring S] (hreg : IsVonNeumannRegular S) {e a : S}
    (hab : IsAbelianIdem e) (he : IsIdempotentElem e) (hea : e * a = a) (hae : a * e = a)
    (ha : a * a = 0) : a = 0 := by
  obtain ⟨b, hb⟩ := hreg a
  set b' := e * b * e
  have hab' : a * b' * a = a := by
    simp only [b', ← mul_assoc, hae]; rw [mul_assoc (a * b), hea, ← hb]
  have hf : IsIdempotentElem (a * b') := by
    change a * b' * (a * b') = a * b'
    rw [← mul_assoc, hab']
  have hef : e * (a * b') = a * b' := by rw [← mul_assoc, hea]
  have hfe : a * b' * e = a * b' := by
    simp only [b', mul_assoc, he.eq]
  have hcomm := hab (a * b') hf hef hfe a
  have hea' : e * a * e = a := by rw [hea, hae]
  rw [hea', hab', ← mul_assoc, ha, zero_mul] at hcomm
  exact hcomm

variable {R : Type u} [Ring R]

section Hull

variable {E : Type u} [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Δ" => QCNonIBN.singularIdeal R E
local notation "Q" => (A ⧸ Δ)
local notation "π" => Ideal.Quotient.mk Δ

/-- The range of a projection lifting an abelian idempotent of the hull quotient is square
free. -/
theorem sqFree_range (hE : Module.Injective R E) {p : A} (hp : IsIdempotentElem p)
    (hab : IsAbelianIdem (op (π p))) : SqFree (LinearMap.range p) := by
  intro X Y hX hY hXY ⟨σ⟩
  by_contra hX0
  have hfix : ∀ y ∈ LinearMap.range p, p y = y := by
    rintro _ ⟨y, rfl⟩; exact congrArg (fun f : A => f y) hp.eq
  have hkp : Disjoint (X ⊔ Y) (LinearMap.ker p) := by
    rw [Submodule.disjoint_def]
    intro x hx hk
    rw [← hfix x (sup_le hX hY hx)]; exact hk
  obtain ⟨C, hkC, hC⟩ := exists_maximal_disjoint_of_le hkp
  have hS : IsEssential (X ⊔ (Y ⊔ C)) := by
    rw [← sup_assoc]; exact isEssential_sup_of_maximal_disjoint hC
  have hXZ : Disjoint X (Y ⊔ C) := hXY.disjoint_sup_right_of_disjoint_sup_left hC.1
  let φ₀ : ↥(X ⊔ (Y ⊔ C)) →ₗ[R] E :=
    Y.subtype ∘ₗ σ.toLinearMap ∘ₗ LinearMap.fst R X ↥(Y ⊔ C) ∘ₗ (sumEquiv hXZ).symm.toLinearMap
  obtain ⟨φ, hφ⟩ := hE.out (X ⊔ (Y ⊔ C)).subtype (X ⊔ (Y ⊔ C)).injective_subtype φ₀
  have hφX : ∀ x (hx : x ∈ X), φ x = σ ⟨x, hx⟩ := by
    intro x hx
    have h1 := hφ ⟨x, Submodule.mem_sup_left hx⟩
    have h2 : (sumEquiv hXZ).symm ⟨x, Submodule.mem_sup_left hx⟩ = (⟨x, hx⟩, 0) := by
      rw [LinearEquiv.symm_apply_eq]; ext; simp [coe_sumEquiv]
    simpa [φ₀, h2] using h1
  have hφZ : ∀ z ∈ Y ⊔ C, φ z = 0 := by
    intro z hz
    have h1 := hφ ⟨z, Submodule.mem_sup_right hz⟩
    have h2 : (sumEquiv hXZ).symm ⟨z, Submodule.mem_sup_right hz⟩ = (0, ⟨z, hz⟩) := by
      rw [LinearEquiv.symm_apply_eq]; ext; simp [coe_sumEquiv]
    simpa [φ₀, h2] using h1
  have hφS : ∀ s ∈ X ⊔ (Y ⊔ C), φ s ∈ Y := by
    intro s hs
    obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp hs
    rw [map_add, hφX x hx, hφZ z hz, add_zero]; exact (σ _).property
  have hsub : X ⊔ (Y ⊔ C) ≤ (C.comap (1 - p)) := by
    refine sup_le ?_ (sup_le ?_ ?_)
    · intro x hx; simp [hfix x (hX hx)]
    · intro y hy; simp [hfix y (hY hy)]
    · intro c hc
      have : p (c - p c) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (congrArg (fun f : A => f c) hp.eq).symm
      simpa using hkC this
  have hsq : π φ * π φ = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, QCNonIBN.mem_singularIdeal]
    refine hS.mono fun s hs => ?_
    change φ (φ s) = 0
    exact hφZ _ (Submodule.mem_sup_left (hφS s hs))
  have hpφ : π p * π φ = π φ := by
    rw [← map_mul, Ideal.Quotient.eq, QCNonIBN.mem_singularIdeal]
    refine hS.mono fun s hs => ?_
    change p (φ s) - φ s = 0
    rw [hfix _ (hY (hφS s hs)), sub_self]
  have hφp : π φ * π p = π φ := by
    rw [← map_mul, Ideal.Quotient.eq, QCNonIBN.mem_singularIdeal]
    refine hS.mono fun s hs => ?_
    change φ (p s) - φ s = 0
    have hc : s - p s ∈ C := by simpa using hsub hs
    rw [← map_sub, ← neg_sub, map_neg, hφZ _ (Submodule.mem_sup_right hc), neg_zero]
  have hφ0 : π φ ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, QCNonIBN.mem_singularIdeal]
    intro hk
    apply hk X hX0
    rw [eq_bot_iff]
    rintro x ⟨hxk, hxX⟩
    have h0 : σ ⟨x, hxX⟩ = 0 := by
      apply Subtype.ext; rw [← hφX x hxX]; exact hxk
    have := congrArg Subtype.val (σ.injective (h0.trans (map_zero σ).symm))
    exact (Submodule.mem_bot R).mpr this
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ := fun x => by
    obtain ⟨y, hy⟩ := InjectiveEndQuotient.regular hE x.unop
    exact ⟨op y, by
      apply unop_injective; simp only [unop_mul, unop_op]; rw [← mul_assoc]; exact hy⟩
  have hidem : IsIdempotentElem (op (π p)) := by
    change op (π p) * op (π p) = op (π p)
    rw [← op_mul, ← map_mul, hp.eq]
  apply hφ0
  have := eq_zero_of_corner_sq hreg hab hidem (a := op (π φ))
    (by rw [← op_mul, hφp]) (by rw [← op_mul, hpφ]) (by rw [← op_mul, hsq, op_zero])
  exact op_injective (this.trans op_zero.symm)

end Hull

/-- **Square-free left ideals.**  Over a left FPF ring every nonzero left ideal contains a
nonzero square-free left ideal. -/
theorem exists_sqFree_le (h79 : P_79.left R) {L : Submodule R R} (hL : L ≠ ⊥) :
    ∃ U ≤ L, U ≠ ⊥ ∧ SqFree U := by
  classical
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  have hE := hι.injective_module
  obtain ⟨e, he, hab, hfull⟩ := FPFHullTrace.exists_full_abelianIdem hι h79
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective e.unop
  have hfi : IsIdempotentElem (Ideal.Quotient.mk (QCNonIBN.singularIdeal R E) f) := by
    rw [hf]; change e.unop * e.unop = e.unop; rw [← unop_mul, he.eq]
  obtain ⟨p, hp, hpf⟩ := InjectiveEndQuotient.lift_idempotent hE f hfi
  have hpe : op (Ideal.Quotient.mk (QCNonIBN.singularIdeal R E) p) = e := by
    rw [hpf, hf, op_unop]
  have hsq := sqFree_range hE hp (hpe ▸ hab)
  have h1mem : (1 : (Module.End R E ⧸ QCNonIBN.singularIdeal R E)ᵐᵒᵖ) ∈ TwoSidedIdeal.span {e} := by
    rw [hfull]; exact TwoSidedIdeal.mem_top _
  obtain ⟨n, a, b, h1⟩ := TwoSidedSpan.exists_sum_of_mem_span h1mem
  choose Ai hAi using fun i => Ideal.Quotient.mk_surjective (a i).unop
  choose Bi hBi using fun i => Ideal.Quotient.mk_surjective (b i).unop
  set G : Module.End R E := ∑ i, Bi i * p * Ai i
  have hG : 1 - G ∈ QCNonIBN.singularIdeal R E := by
    rw [← Ideal.Quotient.eq]
    have := congrArg unop h1
    rw [unop_one, Finset.unop_sum] at this
    rw [map_one, this, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, hAi, hBi, ← hpe]
    simp [unop_mul, mul_assoc]
  set K := LinearMap.ker (1 - G)
  have hK : IsEssential K := hG
  set L' := L.map ι ⊓ K
  have hL'0 : L' ≠ ⊥ := hK _ (fun h => hL ((map_eq_bot_iff_of_injective hι.injective_map).mp h)) ∘
    (fun h => by rw [inf_comm]; exact h)
  have hex : ∃ i, ¬ IsEssentialIn (L' ⊓ LinearMap.ker (p * Ai i)) L' := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ s : Finset (Fin n),
        IsEssentialIn (L' ⊓ s.inf fun i => LinearMap.ker (p * Ai i)) L' := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.inf_empty, inf_top_eq]; exact ⟨le_rfl, fun K' hK' h => by
          rwa [inf_eq_right.mpr hK']⟩
      | insert i s _ ih =>
        rw [Finset.inf_insert]
        have := IsEssentialIn.inf' (hcon i) ih
        rwa [inf_inf_inf_comm, inf_idem] at this
    obtain ⟨x, ⟨⟨hxL, hxk⟩, -⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp
      ((hall Finset.univ).2 L' le_rfl hL'0)
    apply hx0
    have hxK : (1 - G) x = 0 := hxL.2
    have hGx : G x = 0 := by
      simp only [G, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (p * Ai i) x = 0 :=
        (Finset.inf_le (f := fun i => LinearMap.ker (p * Ai i)) (Finset.mem_univ i)) hxk
      rw [mul_assoc, mul_apply_eq_comp, this, map_zero]
    simpa [hGx] using hxK
  obtain ⟨i, hi⟩ := hex
  obtain ⟨V, hVL', hV0, hVk⟩ : ∃ V ≤ L', V ≠ ⊥ ∧ Disjoint V (LinearMap.ker (p * Ai i)) := by
    by_contra hcon
    push Not at hcon
    refine hi ⟨inf_le_left, fun V hV hV0 h0 => hcon V hV hV0 ?_⟩
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxV, hxk⟩
    rw [← h0]; exact ⟨⟨hV hxV, hxk⟩, hxV⟩
  have hVι : V ≤ LinearMap.range ι := hVL'.trans (inf_le_left.trans (LinearMap.map_le_range))
  set g : R →ₗ[R] E := (p * Ai i) ∘ₗ ι
  refine ⟨V.comap ι, fun x hx => ?_, fun h0 => hV0 ?_, ?_⟩
  · obtain ⟨l, hl, hlx⟩ := (hVL'.trans inf_le_left) hx
    rw [← hι.injective_map hlx]; exact hl
  · rw [← Submodule.map_comap_eq_self hVι, h0, Submodule.map_bot]
  · have hinj : Set.InjOn g (V.comap ι) := by
      intro x hx y hy hxy
      apply hι.injective_map
      have hd : ι x - ι y ∈ V ⊓ LinearMap.ker (p * Ai i) :=
        ⟨V.sub_mem hx hy, by
          change (p * Ai i) (ι x - ι y) = 0
          rw [map_sub]; exact sub_eq_zero.mpr hxy⟩
      rw [hVk.eq_bot, Submodule.mem_bot] at hd
      exact sub_eq_zero.mp hd
    refine SqFree.of_map_injOn g hinj (hsq.mono ?_)
    rintro _ ⟨x, -, rfl⟩
    exact ⟨Ai i (ι x), rfl⟩

end DartLean.FPFSqFree
