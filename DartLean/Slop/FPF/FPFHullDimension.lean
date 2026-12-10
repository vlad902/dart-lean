module

public import DartLean.Slop.Regular.PiRegular
public import DartLean.Slop.Regular.CleanContinuous
public import DartLean.Slop.Annihilators.CentralCover
public import DartLean.Slop.Annihilators.Rickart
public import Mathlib.Data.Fintype.Pigeonhole
public import DartLean.Slop.FPF.FPFBilateralDimension
public import DartLean.Slop.Injectivity.InjectiveEndOrthogonalLift
public import DartLean.Slop.FPF.FPFHullFiniteType
public import DartLean.Slop.RingProperties.P_39.Def

@[expose] public section

/-! # Finite uniform dimension for FPF rings -/

/-! ## Finite central idempotents and repeated central covers -/

section

namespace DartLean.FPFHullDimension

/-- An orthogonally finite commutative ring has finitely many idempotents. -/
theorem finite_idempotents_of_orthogonallyFinite {S : Type*} [CommRing S]
    (hfin : OrthogonallyFinite S) : Finite {e : S // IsIdempotentElem e} := by
  classical
  obtain ⟨l, hprim, -, -, hsum⟩ := exists_splitsIntoPrimitives_one hfin
  let T := {e : S // e ∈ l.toFinset}
  let : Fintype T := l.toFinset.fintypeCoeSort
  let classify (x : {e : S // IsIdempotentElem e}) (e : T) : Bool :=
    decide (e.val * x.val = 0)
  refine Finite.of_injective classify (fun x y h => ?_)
  apply Subtype.ext
  have heq : ∀ e ∈ l, e * x.val = e * y.val := by
    intro e he
    have hc := congrFun h (⟨e, List.mem_toFinset.mpr he⟩ : T)
    change decide (e * x.val = 0) = decide (e * y.val = 0) at hc
    have hiff := decide_eq_decide.mp hc
    rcases (hprim e he).mul_eq_zero_or_eq_of_commute x.property (Commute.all _ _) with h0 | h1
    · exact h0.trans (hiff.mp h0).symm
    · rcases (hprim e he).mul_eq_zero_or_eq_of_commute y.property (Commute.all _ _) with h0 | h2
      · exact (hiff.mpr h0).trans h0.symm
      · exact h1.trans h2.symm
  have hs : (l.map (· * x.val)).sum = (l.map (· * y.val)).sum :=
    congrArg List.sum (List.map_congr_left heq)
  simpa [List.sum_map_mul_right, hsum] using hs

variable {S : Type*} [Ring S]

/-- The central cover of a nonzero element in a regular CS ring, with
the annihilator test on its two-sided span. -/
theorem exists_cover_of_isCSRing (hreg : IsVonNeumannRegular S)
    (hcs : IsCSRing S) {p : S} (h0 : p ≠ 0) :
    ∃ d : S, IsIdempotentElem d ∧ d ∈ Set.center S ∧ d ≠ 0 ∧ p * d = p ∧
      ∀ r : S, (∀ s : S, r * s * p = 0) → r * d = 0 := by
  obtain ⟨d, hd, hc, hdp, -, hfaith⟩ := exists_centralCover
    (isSemiprime_of_isVonNeumannRegular hreg)
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg) hcs p
  have hcomm := Semigroup.mem_center_iff.mp hc
  refine ⟨d, hd, hc, fun h => h0 ?_, (hcomm p).trans hdp, ?_⟩
  · rw [← hdp, h, zero_mul]
  · intro r hr
    refine hfaith (r * d) (by rw [mul_assoc, hd.eq]) fun a b => ?_
    rw [show r * d * (a * p * b) = r * (d * a) * p * b by noncomm_ring, hr, zero_mul]

/-- A ring with finite central idempotents, where every nonzero idempotent has
a central cover and no infinite orthogonal family shares a central cover,
is orthogonally finite. The faithful-cover condition is stated in terms of annihilators. -/
theorem orthogonallyFinite_of_no_shared_cover
    (hfin : OrthogonallyFinite (Subring.center S))
    (hcover : ∀ p : S, IsIdempotentElem p → p ≠ 0 →
      ∃ d : S, IsIdempotentElem d ∧ d ∈ Set.center S ∧ d ≠ 0 ∧ p * d = p ∧
        ∀ r : S, (∀ s : S, r * s * p = 0) → r * d = 0)
    (hfamily : ∀ (p : ℕ → S) (d : S), OrthogonalIdempotents p → IsIdempotentElem d →
      d ∈ Set.center S → d ≠ 0 →
      (∀ i, p i * d = p i ∧ ∀ r : S, (∀ s : S, r * s * p i = 0) → r * d = 0) → False) :
    OrthogonallyFinite S := by
  classical
  rintro ⟨p, hp, h0⟩
  choose c hci hcc hc0 hcq hfaith using fun i => hcover (p i) (hp.idem i) (h0 i)
  let f (i : ℕ) : {e : Subring.center S // IsIdempotentElem e} :=
    ⟨⟨c i, hcc i⟩, Subtype.ext (hci i).eq⟩
  let := finite_idempotents_of_orthogonallyFinite hfin
  obtain ⟨d, hi⟩ := Finite.exists_infinite_fiber f
  let := hi
  let j := Infinite.natEmbedding (f ⁻¹' {d})
  have hce (i : ℕ) : c (j i).val = (d.val : S) :=
    congrArg (fun z : {e : Subring.center S // IsIdempotentElem e} => (z.val : S))
      (Set.mem_singleton_iff.mp (j i).property)
  refine hfamily (fun i => p (j i).val) d.val
    ⟨fun i => hp.idem _, fun i k hik => hp.ortho ?_⟩
    (congrArg Subtype.val d.property.eq) d.val.property
    (hce 0 ▸ hc0 (j 0).val) ?_
  · intro h
    exact hik (j.injective (Subtype.ext h))
  · intro i
    rw [← hce i]
    exact ⟨hcq _, hfaith _⟩

end DartLean.FPFHullDimension

end

/-! ## Uniform dimension from orthogonal finiteness of the hull quotient -/

section

namespace DartLean.FPFHullDimension

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Δ" => QCNonIBN.singularIdeal R E
local notation "B" => (A ⧸ Δ)
local notation "π" => Ideal.Quotient.mk Δ

/-- Two endomorphisms of an injective module which agree on an essential submodule
have equal classes modulo the ideal of maps with essential kernel. -/
theorem eq_class_of_eqOn {T : Submodule R E} (hT : IsEssential T) {g k : A}
    (h : ∀ x ∈ T, g x = k x) : π g = π k :=
  Ideal.Quotient.eq.mpr (hT.mono fun x hx => sub_eq_zero.mpr (h x hx))

/-- An independent family of nonzero submodules in an injective module induces
nonzero orthogonal idempotents in its endomorphism ring modulo the essential-kernel ideal. -/
theorem exists_orthogonal_of_independent (hE : Module.Injective R E)
    {I : ℕ → Submodule R E} (h0 : ∀ i, I i ≠ ⊥) (hind : iSupIndep I) :
    ∃ p : ℕ → B, OrthogonalIdempotents p ∧ ∀ i, p i ≠ 0 := by
  classical
  let U := ⨆ i, I i
  obtain ⟨K, hUK, hess⟩ := exists_disjoint_sup_essential U
  let J (i : ℕ) := (⨆ j, ⨆ _ : j ≠ i, I j) ⊔ K
  have hsup (i : ℕ) : I i ⊔ (⨆ j, ⨆ _ : j ≠ i, I j) = U := by
    refine le_antisymm (sup_le (le_iSup I i) (iSup_le fun j => iSup_le fun _ => le_iSup I j)) ?_
    refine iSup_le fun j => ?_
    by_cases h : j = i
    · exact h ▸ le_sup_left
    · exact (le_iSup_of_le j (le_iSup (fun _ : j ≠ i => I j) h)).trans le_sup_right
  have hdis (i : ℕ) : Disjoint (I i) (J i) := (hind i).disjoint_sup_right_of_disjoint_sup_left
    (by rwa [hsup])
  have hcomp (i : ℕ) : I i ⊔ J i = U ⊔ K := by
    dsimp [J]
    rw [← sup_assoc, hsup]
  let f (i : ℕ) := LinearMap.coprod (I i).subtype (J i).subtype
  have hinj (i : ℕ) : Function.Injective (f i) := by
    change Function.Injective ((I i).subtype.coprod (J i).subtype)
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range,
      Submodule.ker_subtype, Submodule.ker_subtype, Submodule.prod_bot]
    simpa using hdis i
  choose g hg using fun i => hE.out (f i) (hinj i)
    ((I i).subtype ∘ₗ LinearMap.fst R (I i) (J i))
  have hgI (i : ℕ) (x : E) (hx : x ∈ I i) : g i x = x := by
    simpa [f] using hg i (⟨x, hx⟩, 0)
  have hgJ (i : ℕ) (x : E) (hx : x ∈ J i) : g i x = 0 := by
    simpa [f] using hg i (0, ⟨x, hx⟩)
  have hmap (i : ℕ) (x : E) (hx : x ∈ U ⊔ K) : g i x ∈ I i := by
    rw [← hcomp i] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, hgI i y hy, hgJ i z hz, add_zero]
    exact hy
  refine ⟨fun i => π (g i), ⟨?_, ?_⟩, ?_⟩
  · intro i
    change π (g i) * π (g i) = π (g i)
    rw [← map_mul]
    exact eq_class_of_eqOn hess fun x hx => hgI i _ (hmap i x hx)
  · intro i j hij
    rw [← map_mul, ← map_zero π]
    apply eq_class_of_eqOn hess
    intro x hx
    exact hgJ i _ (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem hij.symm (hmap j x hx))))
  · intro i hi
    have hgess := (Ideal.Quotient.eq_zero_iff_mem.mp hi : IsEssential (LinearMap.ker (g i)))
    apply hgess (I i) (h0 i)
    rw [eq_bot_iff]
    rintro x ⟨hx, hxI⟩
    exact (hgI i x hxI).symm.trans hx

/-- Orthogonal finiteness of the hull endomorphism quotient forces finite left
uniform dimension. -/
theorem P_85_left_of_orthogonallyFinite {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
    (hfin : OrthogonallyFinite B) : P_85.left R := by
  rintro ⟨I, h0, hind⟩
  have hmap := ι.iSupIndep_map hι.injective_map hind
  have hne (i : ℕ) : (I i).map ι ≠ ⊥ := fun h =>
    h0 i (Submodule.map_injective_of_injective hι.injective_map (h.trans (Submodule.map_bot ι).symm))
  exact hfin (exists_orthogonal_of_independent hι.injective_module hne hmap)

/-- The nonzero central pieces of the hull give independent, nonzero
two-sided ideals in the FPF ring. -/
theorem exists_bilateral_of_central_orthogonal {ι : R →ₗ[R] E}
    (hι : IsInjectiveHull ι) (hf : P_79.left R) {p : ℕ → B}
    (hp : OrthogonalIdempotents p) (h0 : ∀ i, p i ≠ 0) (hc : ∀ i, p i ∈ Set.center B) :
    ∃ I : ℕ → Ideal R, (∀ i, FPFSocle.RightClosed (I i)) ∧ (∀ i, I i ≠ ⊥) ∧ iSupIndep I := by
  obtain ⟨P, hP, hπ⟩ := InjectiveEndQuotient.exists_orthogonal_lift hι.injective_module hp
  let V (i : ℕ) := LinearMap.range (P i)
  have hVind : iSupIndep V := by
    intro i
    have hker : (⨆ j, ⨆ _ : j ≠ i, V j) ≤ LinearMap.ker (P i) := by
      refine iSup_le fun j => iSup_le fun hji => ?_
      rintro _ ⟨y, rfl⟩
      exact LinearMap.congr_fun (hP.ortho hji.symm) y
    refine (Submodule.disjoint_def.mpr ?_ : Disjoint (V i) (LinearMap.ker (P i))).mono_right hker
    rintro _ ⟨y, rfl⟩ hz
    exact (LinearMap.congr_fun (hP.idem i).eq y).symm.trans hz
  let I (i : ℕ) := FPFN0.core ((V i).comap ι)
  refine ⟨fun i => (I i).asIdeal, fun i _ hx r => TwoSidedIdeal.mul_mem_right _ _ _ hx,
    ?_, ?_⟩
  · intro i h
    change (I i).asIdeal = ⊥ at h
    apply FPFHullTrace.core_ne_bot_of_class_ne_zero hι hf (by rw [hπ]; exact h0 i) (by rw [hπ]; exact hc i)
    ext x
    change x ∈ (I i).asIdeal ↔ x ∈ (⊥ : Ideal R)
    rw [h]
  · have hJ := QuasiContIC.iSupIndep_comap ι hι.injective_map hVind
    refine hJ.mono fun i x hx => ?_
    simpa using FPFN0.mem_core.mp hx (1 : R)

/-- Finite left uniform dimension of an FPF ring follows from the absence of
an infinite independent family of nonzero two-sided ideals. Such a family
would arise from an infinite orthogonal central family in the hull quotient.
If the center is orthogonally finite, an infinite orthogonal family in the
hull quotient would have a subsequence sharing a central cover, excluded by
the FPF trace argument. -/
theorem P_85_left_of_no_indep_bilateral (hf : P_79.left R)
    (hbilateral : ∀ I : ℕ → Ideal R, (∀ i, FPFSocle.RightClosed (I i)) →
      (∀ i, I i ≠ ⊥) → ¬ iSupIndep I) :
    P_85.left R := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  let Q := Module.End R E ⧸ QCNonIBN.singularIdeal R E
  apply P_85_left_of_orthogonallyFinite hι
  apply (P_39.symmetric_iff Q).mpr
  have hE := hι.injective_module
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
    (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hE)
  refine orthogonallyFinite_of_no_shared_cover ?_
    (fun p _ h0 => exists_cover_of_isCSRing hreg (InjectiveEndQuotient.isCSRing_op hE) h0) ?_
  · rintro ⟨p, hp, h0⟩
    let f (i : ℕ) : Q := ((p i).val : Qᵐᵒᵖ).unop
    have hfOrth : OrthogonalIdempotents f :=
      ⟨fun i => congrArg (fun z : Subring.center Qᵐᵒᵖ => z.val.unop) (hp.idem i).eq,
        fun i j hij => congrArg (fun z : Subring.center Qᵐᵒᵖ => z.val.unop) (hp.ortho hij.symm)⟩
    have hne (i : ℕ) : f i ≠ 0 := fun h =>
      h0 i (Subtype.ext (MulOpposite.unop_injective h))
    obtain ⟨I, hI, hI0, hInd⟩ := exists_bilateral_of_central_orthogonal hι hf hfOrth hne
      (fun i => MulOpposite.unop_mem_center_iff.mpr (p i).property)
    exact hbilateral I hI hI0 hInd
  · intro p d hp hd hdc hd0 hfull
    exact FPFHullTrace.false_of_orthogonal_full_support hι hf hd hdc hd0 p
      (fun i => ⟨hp.idem i, hfull i⟩) (fun _ _ hij => hp.ortho hij)

theorem P_85_left_of_P_89_right (h79 : P_79.left R) (h89 : P_89.right R) : P_85.left R :=
  P_85_left_of_no_indep_bilateral h79 fun _ hI h0 =>
    FPFBilateralDimension.not_indep_of_ann h79 (Or.inr h89) hI h0

theorem P_85_left_of_P_89_left (h79 : P_79.left R) (h89 : P_89.left R) : P_85.left R :=
  P_85_left_of_no_indep_bilateral h79 fun _ hI h0 =>
    FPFBilateralDimension.not_indep_of_ann h79 (Or.inl h89) hI h0

theorem P_85_left_of_P_81_left (h79 : P_79.left R) (h81 : P_81.left R) : P_85.left R :=
  P_85_left_of_no_indep_bilateral h79 fun _ =>
    FPFBilateralDimension.not_indep_of_finite_primSet h79 h81

theorem P_85_left_of_P_85_right (h79 : P_79.left R) (h85 : P_85.right R) : P_85.left R :=
  P_85_left_of_no_indep_bilateral h79 fun _ =>
    FPFBilateralDimension.not_indep_of_P_85_right h85

end DartLean.FPFHullDimension

end
