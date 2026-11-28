module

public import DartLean.Slop.RingTheorems.T_101343
public import DartLean.Slop.RingTheorems.T_101389
public import DartLean.Slop.RingTheorems.T_78
public import DartLean.Slop.CSContinuous.KaschCSSemiperfect
public import DartLean.Slop.Injectivity.BabaOshiro
public import DartLean.Slop.Injectivity.Dieudonne
public import DartLean.Slop.QuasiFrobenius.PFRing

@[expose] public section

universe u v

namespace DartLean

open MulOpposite QF101343

/-! # Simple-injectivity on both sides of a finite-dimensional left FPF order

Faticoni's quotient-ring theorem gives a two-sided classical order in a quasi-Frobenius
ring. The same-sided simple-injectivity is (T_101343). On the opposite side, simple
images have simple spans over the quotient ring. The order lemma places their right
support in the conductor, and left FPF passes this containment to their left support.
Cutting down the extending multiplier in the quotient ring by that support puts it in
the original ring.

Faticoni's quotient-ring theorem (Theorems 4.3 and 4.6,
Corollary 4.7) supplies the first step. The transfer of opposite-sided
simple-injectivity is proved here. In the semiperfect case, Page's finite-dimension
theorem and the Goldie criterion give the same conclusion with ACC on left annihilators.
-/

namespace QF101515

variable {R : Type u} {Q : Type v} [Ring R] [Ring Q] {ι : R →+* Q}

/-- An ideal map has a multiplier in a self-injective classical left ring of quotients. -/
private theorem exists_multiplier (hι : IsOrder ι) (hinj : Module.Injective Q Q)
    (I : Ideal R) (f : I →ₗ[R] R) : ∃ q : Q, ∀ a : I, ι (f a) = ι a * q := by
  classical
  let graph : I → Q × Q := fun a => (ι a, ι (f a))
  let G : Submodule Q (Q × Q) := Submodule.span Q (Set.range graph)
  let first := (LinearMap.fst Q Q Q).comp G.subtype
  let second := (LinearMap.snd Q Q Q).comp G.subtype
  have hfirst : Function.Injective first := by
    apply (injective_iff_map_eq_zero first).mpr
    intro z hz
    obtain ⟨c, t, ht, -, heq⟩ := Submodule.mem_span_iff_exists_finset_subset.mp z.property
    obtain ⟨s, hs, hden⟩ := exists_left_denom hι.left (fun i => c (t.equivFin.symm i).val)
    have aux (a : t) : ∃ r : R, ι s * c a = ι r := by
      simpa using hden (t.equivFin a)
    choose r hr using aux
    have hg (a : t) : ∃ x : I, graph x = a.val := ht a.property
    choose x hx using hg
    have hpair : (ι s) • z.val = graph (∑ a : t, r a • x a) := by
      rw [← heq, Finset.smul_sum, ← Finset.sum_attach t]
      suffices h : ∀ a : t, ι s • (c a • a.val) = graph (r a • x a) by
        simp only [h]
        apply Prod.ext
        · change (LinearMap.fst Q Q Q) (∑ a ∈ t.attach, graph (r a • x a)) = _
          rw [map_sum, Finset.attach_eq_univ]
          simp [graph]
        · change (LinearMap.snd Q Q Q) (∑ a ∈ t.attach, graph (r a • x a)) = _
          rw [map_sum, Finset.attach_eq_univ]
          simp [graph]
      intro a
      rw [← mul_smul, hr a, ← hx a]
      apply Prod.ext <;> simp [graph, smul_eq_mul]
    have hsum : (∑ a : t, r a • x a) = 0 := by
      apply Subtype.ext
      apply hι.inj
      have := congrArg Prod.fst hpair
      change ι s * first z = ι (↑(∑ a : t, r a • x a) : R) at this
      simpa [hz] using this.symm
    apply Subtype.ext
    rw [hsum] at hpair
    exact hs.smul_eq_zero.mp (hpair.trans (show graph 0 = 0 by ext <;> simp [graph]))
  obtain ⟨g, hg⟩ := hinj.out first hfirst second
  refine ⟨g 1, fun a => ?_⟩
  have hm : graph a ∈ G := Submodule.subset_span (Set.mem_range_self a)
  have h := hg ⟨graph a, hm⟩
  change g (ι a) = ι (f a) at h
  rw [← h]
  simpa [smul_eq_mul] using (g.map_smul (ι a) (1 : Q))

/-- Clearing a denominator shows that a simple cyclic vector stays simple in the order. -/
private theorem simple_span (hι : IsOrder ι) {x : Q} (hx : x ≠ 0)
    (hX : ∀ r : R, ι r * x ≠ 0 → ∃ r' : R, ι r' * (ι r * x) = x) :
    IsSimpleModule Q (Submodule.span Q {x}) := by
  refine isSimpleModule_span_singleton hx fun q hq => ?_
  obtain ⟨a, s, hs, hsa⟩ := hι.left q
  have he : ι s * (q * x) = ι a * x := by rw [← mul_assoc, hsa]
  obtain ⟨r, hr⟩ := hX a fun h => hq (hs.mul_left_cancel (by simpa [h] using he))
  exact ⟨ι r * ι s, by change (ι r * ι s) * (q * x) = x; rw [mul_assoc, he, hr]⟩

/-- If a simple left ideal meets the range of an idempotent, it is that idempotent's top. -/
private theorem top_equiv {e x : Q} {S : Ideal Q} (hS : IsSimpleModule Q S)
    (hmax : (topKernel Q e).IsMaximal) (hxS : x ∈ S) (hx : x ≠ 0) (hex : e * x = x) :
    Nonempty ((Q ⧸ topKernel Q e) ≃ₗ[Q] S) := by
  let z : S := ⟨x, hxS⟩
  let g := LinearMap.toSpanSingleton Q S z
  have hz : z ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hsurj := IsSimpleModule.toSpanSingleton_surjective Q hz
  have hle : topKernel Q e ≤ LinearMap.ker g := by
    intro a ha
    have haJ : a * e ∈ Ring.jacobson Q := mem_topKernel.mp ha
    have h := Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator (R := Q) (M := S) haJ) z
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    have hez : e • z = z := Subtype.ext hex
    rw [← hez, smul_smul]
    exact h
  have hne : LinearMap.ker g ≠ ⊤ := fun he =>
    hz (by simpa [g] using (show 1 ∈ LinearMap.ker g from he ▸ Submodule.mem_top))
  have hker := (hmax.eq_of_le hne hle).symm
  exact ⟨hker ▸ LinearMap.quotKerEquivOfSurjective g hsurj⟩

/-- The simple essential submodule of a left ideal contains its intersection with the socle. -/
private theorem mem_of_mem_socle {S L : Ideal Q} (hess : IsEssentialIn S L)
    {x : Q} (hx : x ∈ Ring.socle Q) (hxL : x ∈ L) : x ∈ S := by
  let M : Ideal Q := Ring.socle Q ⊓ L
  let N : Submodule Q M := Submodule.comap M.subtype S
  have : IsSemisimpleModule Q M := isSemisimpleModule_of_le_socle inf_le_left
  obtain ⟨C, hC⟩ := exists_isCompl N
  have hCM : C.map M.subtype ≤ M := by
    rintro y ⟨z, -, rfl⟩
    exact z.property
  suffices C = ⊥ by
    have hN : N = ⊤ := by simpa [this] using hC.sup_eq_top
    exact show (⟨x, hx, hxL⟩ : M) ∈ N from hN ▸ Submodule.mem_top
  by_contra hC0
  have hCmap : C.map M.subtype ≠ ⊥ := by
    intro h
    apply hC0
    exact Submodule.map_injective_of_injective M.injective_subtype (h.trans (Submodule.map_bot _).symm)
  obtain ⟨y, ⟨hyS, z, hzC, rfl⟩, hy0⟩ :=
    (Submodule.ne_bot_iff _).mp (hess.2 _ (hCM.trans inf_le_right) hCmap)
  exact hy0 (congrArg Subtype.val ((disjoint_iff_inf_le.mp hC.disjoint) ⟨hyS, hzC⟩))

/-- A left FPF two-sided order in a quasi-Frobenius ring is right simple-injective. -/
theorem right_simpleInjective_of_order (hι : IsOrder ι) (hfpf : P_79.{u}.left R)
    [IsArtinianRing Q] [IsArtinianRing Qᵐᵒᵖ] [IsSemiprimaryRing Q]
    (hinj : Module.Injective Q Q) (hinjOp : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ) :
    P_107.right R := by
  classical
  have : IsSemiprimaryRing Qᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff (R := Q)).mpr inferInstance
  let ι' := RingHom.op ι
  have hι' : IsOrder ι' := by
    refine ⟨fun _ _ h => unop_injective (hι.inj (congrArg unop h)), ?_, ?_⟩
    · intro q
      obtain ⟨a, s, hs, h⟩ := hι.left q.unop
      exact ⟨op a, op s, hs.op, congrArg op h⟩
    · intro q
      obtain ⟨a, s, hs, h⟩ := hι.right q.unop
      exact ⟨op a, op s, hs.op, congrArg op h⟩
  obtain ⟨n, e, S, _, hcomp, hmax, hS, -, -⟩ := exists_nakayama_data hinj
  have hmaxOp (j : Fin n) : (topKernel Qᵐᵒᵖ (op (e j))).IsMaximal :=
    isMaximal_topKernel_of_isLocalIdempotent
      (KaschCS.isLocalIdempotent_op (isLocalIdempotent_of_isPrimitiveIdempotent
        (isSemipotentRing_of_injective hinj) (isPrimitiveIdempotent_of_isMaximal_topKernel
          (hcomp.idem j) (hmax j))))
  intro I f hf
  let V := LinearMap.range f
  have hgen (a : Rᵐᵒᵖ) (v : V) (h : a • v ≠ 0) : ∃ b : Rᵐᵒᵖ, b • a • v = v :=
    IsSimpleModule.toSpanSingleton_surjective Rᵐᵒᵖ h v
  have hblock (v : V) (i : Fin n) (hv : e i * ι v.val.unop ≠ 0) :
      ∀ p q, p * e i * q ∈ Set.range ι := by
    let x := e i * ι v.val.unop
    have hxOp : op x ≠ 0 := fun h => hv (congrArg unop h)
    have hX (r : Rᵐᵒᵖ) (hr : ι' r * op x ≠ 0) :
        ∃ r' : Rᵐᵒᵖ, ι' r' * (ι' r * op x) = op x := by
      have hrv : r • v ≠ 0 := by
        intro h
        apply hr
        have h' : v.val.unop * r.unop = 0 := congrArg (unop ∘ Subtype.val) h
        apply unop_injective
        change (e i * ι v.val.unop) * ι r.unop = 0
        rw [mul_assoc, ← map_mul, h', map_zero, mul_zero]
      obtain ⟨r', hh⟩ := hgen r v hrv
      have hh' : (v.val.unop * r.unop) * r'.unop = v.val.unop :=
        congrArg (unop ∘ Subtype.val) hh
      refine ⟨r', unop_injective ?_⟩
      change ((e i * ι v.val.unop) * ι r.unop) * ι r'.unop = e i * ι v.val.unop
      rw [mul_assoc (e i), mul_assoc (e i), ← map_mul, ← map_mul, hh']
    have hspan := simple_span hι' hxOp hX
    have hxSop : op x ∈ Ring.socle Qᵐᵒᵖ :=
      TauCeti.le_socle hspan (Submodule.mem_span_singleton_self _)
    have hxS : x ∈ Ring.socle Q := by
      rw [socle_eq_rightAnnihilatorIdeal_jacobson, mem_rightAnnihilatorIdeal]
      exact P19.jacobson_mul_eq_zero_of_mul_jacobson_eq_zero hinj x
        (Dieudonne.op_mem_socle_op_iff_mem_socleRight.mp hxSop)
    obtain ⟨j, hj⟩ : ∃ j, x * e j ≠ 0 := by
      by_contra! h
      apply hv
      change x = 0
      rw [← mul_one x, ← hcomp.complete, Finset.mul_sum]
      exact Finset.sum_eq_zero fun j _ => h j
    have hAop := forall_mul_mem_range_of_simple hι' hspan hX
      (show IsIdempotentElem (op (e j)) from congrArg op (hcomp.idem j).eq)
      (hmaxOp j) ⟨1, by rw [one_mul]; exact fun h => hj (congrArg unop h)⟩
    have hA (p q : Q) : p * e j * q ∈ Set.range ι := by
      obtain ⟨a, ha⟩ := hAop (op q) (op p)
      refine ⟨a.unop, ?_⟩
      have h : ι a.unop = p * (e j * q) := congrArg unop ha
      rwa [mul_assoc]
    have hxe : x * e j ∈ S j := mem_of_mem_socle (hS j).2
      (Dieudonne.socle_mul_mem hxS _)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    have he : e i * (x * e j) = x * e j := by
      rw [← mul_assoc]; congr 1
      rw [show x = e i * ι v.val.unop from rfl, ← mul_assoc, (hcomp.idem i).eq]
    exact forall_mul_mem_range_of_fpf hι hfpf hcomp hmax (hS j).1 (hS j).2
      (hcomp.idem i) (hmax i) (top_equiv (hS j).1 (hmax i) hxe hj he) hA
  let E := Finset.univ.filter fun i => ∀ p q, p * e i * q ∈ Set.range ι
  let ε := ∑ i ∈ E, e i
  have hε (v : V) : ε * ι v.val.unop = ι v.val.unop := by
    conv_rhs => rw [← one_mul (ι v.val.unop), ← hcomp.complete, Finset.sum_mul]
    rw [show ε = ∑ i ∈ E, e i from rfl, Finset.sum_mul, ←
      Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i => ∀ p q, p * e i * q ∈ Set.range ι), left_eq_add]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_contra h
    exact (Finset.mem_filter.mp hi).2 (hblock v i h)
  obtain ⟨q, hq⟩ := exists_multiplier hι' hinjOp I f
  obtain ⟨c, hc⟩ : ε * q.unop ∈ ι.range := by
    dsimp [ε]
    rw [Finset.sum_mul]
    refine sum_mem fun i hi => ?_
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2 1 q.unop
    exact ⟨a, by simpa using ha⟩
  refine ⟨LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op c), fun t ht => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
  apply unop_injective
  apply hι.inj
  change ι (c * t.unop) = ι ((f ⟨t, ht⟩).unop)
  have h := congrArg unop (hq ⟨t, ht⟩)
  change ι ((f ⟨t, ht⟩).unop) = q.unop * ι t.unop at h
  rw [map_mul, hc, mul_assoc, ← h]
  exact hε ⟨f ⟨t, ht⟩, LinearMap.mem_range_self f _⟩

end QF101515

open FaticoniQF in
/-- A left FPF ring of finite left uniform dimension with ACC on right annihilators is
simple-injective on both sides. -/
@[dart_ring_theorem]
theorem T_101515 {R : Type u} [Ring R] :
    P_79.{u}.left R ∧ P_85.left R ∧ P_89.right R → P_107.left R ∧ P_107.right R := by
  rintro ⟨h79, h85, h89⟩
  refine ⟨P_107_left_of_FPF h79 h85 h89, ?_⟩
  obtain ⟨inst⟩ := FPFOre.P_94_right_of_P_79_left h79 h85 h89
  let _ := inst
  have := isSemiprimaryRing_quotRing h79 h85 h89
  have := isArtinianRing_quotRing h79 h85 h89
  have := isArtinianRing_op_quotRing h79 h85 h89
  have hleft := injective_quotRing h79 h85 h89
  have hright : Module.Injective (QuotRing R)ᵐᵒᵖ (QuotRing R)ᵐᵒᵖ :=
    (T_78_mirror.mp (T_78.mpr ⟨isNoetherianRing_op_quotRing h79 h85 h89, hleft⟩)).2
  exact QF101515.right_simpleInjective_of_order (isOrder_ιQ h79 h85 h89) h79 hleft hright

/-- The right FPF form of the same criterion. -/
theorem T_101515_right {R : Type u} [Ring R] :
    P_79.{u}.right R ∧ P_85.right R ∧ P_89.left R → P_107.right R ∧ P_107.left R := by
  rintro ⟨h79, h85, h89⟩
  obtain ⟨hl, hr⟩ := T_101515 (R := Rᵐᵒᵖ) ⟨h79, h85, P_89.right_op_of_left R h89⟩
  exact ⟨hl, (RingProperty.left_iff_right_op R).mpr hr⟩

/-- A semiperfect left FPF ring with ACC on left annihilators is simple-injective on both sides. -/
@[dart_ring_theorem]
theorem T_101515_2 {R : Type u} [Ring R] :
    P_25 R ∧ P_79.{u}.left R ∧ P_89.left R → P_107.left R ∧ P_107.right R := by
  rintro ⟨h25, h79, h89⟩
  have hG := (T_101389_mirror.mp ⟨h25, h79, h89⟩).2.2
  exact T_101515 ⟨h79, InjectivityRules.P_85_left_of_semiperfect_fpf h25 h79,
    (T_116.mp hG).1⟩

/-- The right FPF form of the semiperfect criterion. -/
theorem T_101515_2_right {R : Type u} [Ring R] :
    P_25 R ∧ P_79.{u}.right R ∧ P_89.right R → P_107.right R ∧ P_107.left R := by
  rintro ⟨h25, h79, h89⟩
  obtain ⟨hl, hr⟩ := T_101515_2 (R := Rᵐᵒᵖ) ⟨P_25.symmetric h25, h79, h89⟩
  exact ⟨hl, (RingProperty.left_iff_right_op R).mpr hr⟩

end DartLean
