module

public import DartLean.Slop.Completion.LinearCompactThreads
public import DartLean.Slop.Completion.LinearCompactSemiperfect
public import DartLean.Slop.Duo.DuoRightIdealChains

@[expose] public section

/-! # Right linear compactness and left ACCP imply left semi-Noetherianity

A left ideal with no maximal submodule equals the product of the radical with that ideal. Choose a right
ideal maximal among those avoiding a nonzero element of that left ideal. Successive radical
decompositions give prefixes whose principal right ideals all meet the resulting coset.
Right linear compactness produces compatible elements, giving a strict principal left chain.
No published source for this rule was found.
-/

namespace DartLean

open MulOpposite LinearCompactThreads

variable {R : Type*} [Ring R]

private theorem exists_maximal_avoiding {S : Type*} [Ring S] {x : S} (hx : x ≠ 0) :
    ∃ B : Ideal S, x ∉ B ∧ ∀ C : Ideal S, B ≤ C → x ∉ C → C = B := by
  obtain ⟨B, -, hB⟩ := zorn_le_nonempty₀ {B : Ideal S | x ∉ B} (fun c hcS hc y hy => by
    refine ⟨sSup c, fun h => ?_, fun z hz => le_sSup hz⟩
    obtain ⟨w, hw, hxw⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).mp h
    exact hcS hw hxw) ⊥ (by simpa using hx)
  exact ⟨B, hB.1, fun C hBC hxC => le_antisymm (hB.2 hxC hBC) hBC⟩

private theorem le_jacobson_smul_of_no_max [IsSemisimpleRing (R ⧸ Ring.jacobson R)] (I : Ideal R)
    (hno : ¬ ∃ M : Ideal R, M ≤ I ∧ M ≠ I ∧ ∀ M' : Ideal R, M ≤ M' → M' ≤ I → M' = M ∨ M' = I) :
    I ≤ Ring.jacobson R • I := by
  let N : Submodule R I := Ring.jacobson R • (⊤ : Submodule R I)
  have hN : N = ⊤ := by
    by_contra hN
    have : Nontrivial (I ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
    have htor : Module.IsTorsionBySet R (I ⧸ N) (Ring.jacobson R : Set R) := by
      rw [Module.isTorsionBySet_quotient_iff]
      intro x r hr
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    let := htor.module
    have : IsSemisimpleModule R (I ⧸ N) :=
      htor.isSemisimpleModule_iff.mp (inferInstance : IsSemisimpleModule _ _)
    obtain ⟨C, hC, -⟩ :=
      (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule R (I ⧸ N))).resolve_left bot_ne_top
    exact hno (DuoRC.exists_maximal_of_isCoatom I
      ((Submodule.isCoatom_comap_iff N.mkQ_surjective).mpr hC))
  have hm := congrArg (Submodule.map I.subtype) hN
  rw [Submodule.map_smul'', Submodule.map_subtype_top] at hm
  exact hm.ge

@[dart_ring_theorem]
theorem T_101835 : P_88.left R ∧ P_170.right R → P_176.left R := by
  rintro ⟨hacc, hlc⟩ I hI
  classical
  by_contra hno
  have hcompact : IsLinearlyCompact Rᵐᵒᵖ Rᵐᵒᵖ := hlc
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    (TauCeti.Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff R).mp
      (isSemisimpleRing_quotient_jacobson hcompact)
  have hIrad := le_jacobson_smul_of_no_max I hno
  obtain ⟨x, hxI, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨B, hxB, hBmax⟩ := exists_maximal_avoiding (x := op x) (by simpa)
  let survives (p : R) : Prop := ∃ i ∈ I, op (p * i) ∉ B
  have hstep (p : R) (hp : survives p) :
      ∃ c ∈ Ring.jacobson R, survives (p * c) := by
    by_contra hbad
    obtain ⟨i, hi, hpi⟩ := hp
    apply hpi
    refine Submodule.smul_induction_on (p := fun y => op (p * y) ∈ B) (hIrad hi) ?_ ?_
    · intro c hc y hy
      by_contra hm
      exact not_exists.mp hbad c ⟨hc, y, hy, by
        rw [mul_assoc]
        exact hm⟩
    · intro a b ha hb
      rw [mul_add, op_add]
      exact add_mem ha hb
  choose c hc hcs using hstep
  let p : ℕ → {p : R // survives p} :=
    Nat.rec ⟨1, x, hxI, by simpa⟩ (fun _ q => ⟨q.val * c q.val q.property, hcs q.val q.property⟩)
  let l (r : R) : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := LinearMap.mulRight _ (op r)
  let X (n : ℕ) : AffineSubspace Rᵐᵒᵖ Rᵐᵒᵖ :=
    (AffineSubspace.mk' (op x) B).comap (l (p n).val).toAffineMap
  have hX (n : ℕ) (y : Rᵐᵒᵖ) : y ∈ X n ↔ y * op (p n).val - op x ∈ B := Iff.rfl
  have hne (n : ℕ) : ∃ y, y ∈ X n := by
    let A : Ideal Rᵐᵒᵖ := Ideal.span {op (p n).val}
    have hm : op x ∈ B ⊔ A := by
      by_contra hn
      have he := hBmax _ le_sup_left hn
      obtain ⟨i, -, hi⟩ := (p n).property
      apply hi
      have hi' : op (i : R) * op (p n).val ∈ A :=
        Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      exact he ▸ (le_sup_right : A ≤ B ⊔ A) hi'
    obtain ⟨b, hb, a, ha, he⟩ := Submodule.mem_sup.mp hm
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    refine ⟨y, (hX n y).mpr ?_⟩
    rw [← he, sub_add_eq_sub_sub_swap, sub_self, zero_sub]
    exact neg_mem hb
  let f (n : ℕ) := (l (c (p n).val (p n).property)).toAffineMap
  have hmap (n : ℕ) : (X (n + 1)).map (f n) ≤ X n := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := AffineSubspace.mem_map.mp hz
    apply (hX n _).mpr
    have hm := (hX (n + 1) y).mp hy
    change y * op (c (p n).val (p n).property) * op (p n).val - op x ∈ B
    rw [mul_assoc, ← op_mul]
    exact hm
  obtain ⟨y, hy, hf⟩ := exists_thread hcompact f X hne hmap
  refine false_of_radical_chain hacc (unop ∘ y) (fun n => c (p n).val (p n).property)
    ?_ (fun n => hc _ _) (fun n => (congrArg unop (hf n)).symm)
  intro hz
  have hy0 := (hX 0 _).mp (hy 0)
  rw [show y 0 = 0 from unop_injective hz, zero_mul, zero_sub, neg_mem_iff] at hy0
  exact hxB hy0

/-- The opposite-ring form of `T_101835`. -/
theorem T_101835_right : P_88.right R ∧ P_170.left R → P_176.right R :=
  fun ⟨hacc, hlc⟩ => T_101835 (R := Rᵐᵒᵖ) ⟨hacc, (RingProperty.left_iff_right_op R).mp hlc⟩

end DartLean
