module

public import DartLean.Slop.RingTheorems.T_102303.Scalar
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Algebra.Module.LinearMap.End

@[expose] public section

/-! # Interpreting cyclic generator decisions on a nonzero additive group -/

namespace DartLean.PrincipallyInjectiveMcCoy

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- An interpretation sends generators to units and elements killed by the original
generator to zero. The carrier contains both kinds of elements. -/
structure Interprets {D : Type u} [Ring D] (b : R) {K : Subring R} (φ : K →+* D) : Prop where
  mem_of_generates : ∀ {a : R}, Generates b a → a ∈ K
  mem_of_mul_eq_zero : ∀ {a : R}, b * a = 0 → a ∈ K
  isUnit_of_generates : ∀ a : K, Generates b (a : R) → IsUnit (φ a)
  eq_zero_of_mul_eq_zero : ∀ a : K, b * (a : R) = 0 → φ a = 0

private def stabilizer {S : Type u} [AddCommGroup S] [Module Rᵐᵒᵖ S]
    (V : AddSubgroup S) : Subring R where
  carrier := {a | ∀ x ∈ V, op a • x ∈ V}
  mul_mem' ha hb x hx := by simpa only [op_mul, mul_smul] using hb _ (ha x hx)
  one_mem' x hx := by simpa using hx
  add_mem' ha hb x hx := by simpa only [op_add, add_smul] using V.add_mem (ha x hx) (hb x hx)
  zero_mem' x _ := by simp
  neg_mem' ha x hx := by simpa only [op_neg, neg_smul] using V.neg_mem (ha x hx)

private def action {S : Type u} [AddCommGroup S] [Module Rᵐᵒᵖ S]
    (V : AddSubgroup S) : stabilizer (R := R) V →+* (Module.End ℤ V)ᵐᵒᵖ where
  toFun a := op ({
    toFun := fun x => ⟨op (a : R) • (x : S), a.property x x.property⟩
    map_add' := fun x y => Subtype.ext (smul_add _ _ _)
    map_smul' := fun n x => Subtype.ext (smul_comm (op (a : R)) n (x : S)) } : Module.End ℤ V)
  map_one' := by
    apply unop_injective
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact one_smul Rᵐᵒᵖ (x : S)
  map_zero' := by
    apply unop_injective
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact zero_smul Rᵐᵒᵖ (x : S)
  map_mul' a b := by
    apply unop_injective
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact mul_smul (op (b : R)) (op (a : R)) (x : S)
  map_add' a b := by
    apply unop_injective
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact add_smul (op (a : R)) (op (b : R)) (x : S)

theorem exists_interpretation (hp : P_95.left R) (hm : P_156.left R) {b : R} (hb : b ≠ 0) :
    ∃ (K : Subring R) (D : Type u) (_rD : Ring D),
      ∃ (_ : Nontrivial D) (φ : K →+* D), Interprets b φ := by
  let L : Ideal Rᵐᵒᵖ := (LinearMap.mulRight Rᵐᵒᵖ (op b)).ker
  have hL (a : R) : op a ∈ L ↔ b * a = 0 := by
    change op (b * a) = 0 ↔ _
    exact op_eq_zero_iff _
  have hLtop : L ≠ ⊤ := by
    intro ht
    exact hb (by simpa using (hL 1).mp (ht ▸ Submodule.mem_top))
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hLtop
  let S := Rᵐᵒᵖ ⧸ M
  have : IsSimpleModule Rᵐᵒᵖ S := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM)
  let π := M.mkQ
  let g (a : R) : S := π (op a)
  have hg (a d : R) : op d • g a = g (a * d) := by
    simp only [g, ← map_smul, smul_eq_mul, ← op_mul]
  have hnonzero {a : R} (ha : Generates b a) : g a ≠ 0 := by
    obtain ⟨d, hd⟩ := ha
    intro h0
    have haM : op a ∈ M := (Submodule.Quotient.mk_eq_zero M).mp h0
    have h1 : op (1 - a * d) ∈ M := hLM ((hL _).mpr (by rw [mul_sub, mul_one, ← mul_assoc, hd, sub_self]))
    have h2 : op (a * d) ∈ M := M.mul_mem_left (op d) haM
    have hsum : (1 - a * d) + a * d = 1 := sub_add_cancel _ _
    exact hM.ne_top (M.eq_top_iff_one.mpr (by simpa only [← op_add, hsum, op_one] using M.add_mem h1 h2))
  let V : AddSubgroup S := AddSubgroup.closure {z | ∃ a : R, Generates b a ∧ g a = z}
  have hgenmem {a : R} (ha : Generates b a) : g a ∈ V :=
    AddSubgroup.subset_closure ⟨a, ha, rfl⟩
  have : Nontrivial V := ⟨⟨⟨g 1, hgenmem ⟨1, by simp⟩⟩, 0,
    fun h => hnonzero (a := 1) ⟨1, by simp⟩ (congrArg Subtype.val h)⟩⟩
  let K := stabilizer (R := R) V
  have hgen {a : R} (ha : Generates b a) : a ∈ K := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨d, hd, rfl⟩ := hz
      rw [hg]
      exact hgenmem ((generates_mul_iff hp hm).mpr ⟨hd, ha⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact V.add_mem hx hy
    | neg x _ hx => rw [smul_neg]; exact V.neg_mem hx
  have hzero {a : R} (ha : b * a = 0) : ∀ x ∈ V, op a • x = 0 := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨d, hd, rfl⟩ := hz
      by_contra hn
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
        ((IsSimpleModule.span_singleton_eq_top Rᵐᵒᵖ hn).symm ▸ Submodule.mem_top (x := g d))
      have ht' : g (d * a * t.unop) = g d := by
        rw [← hg, ← hg, op_unop, ht]
      have hkeep : Generates b (1 - a * t.unop) :=
        ⟨1, by rw [mul_sub, mul_one, ← mul_assoc, ha, zero_mul, sub_zero, mul_one]⟩
      apply hnonzero ((generates_mul_iff hp hm).mpr ⟨hd, hkeep⟩)
      simp only [g, mul_sub, mul_one, op_sub, map_sub]
      exact sub_eq_zero.mpr (by simpa only [mul_assoc] using ht'.symm)
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
    | neg x _ hx => rw [smul_neg, hx, neg_zero]
  let φ := action (R := R) V
  have hkill (a : K) (ha : b * (a : R) = 0) : φ a = 0 := by
    apply unop_injective
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact hzero ha x x.property
  have hfix (a : K) (ha : b * (a : R) = b) : φ a = 1 := by
    have he : b * ((a - 1 : K) : R) = 0 := by change b * ((a : R) - 1) = 0; rw [mul_sub, mul_one, ha, sub_self]
    have h := hkill (a - 1) he
    rw [map_sub, map_one, sub_eq_zero] at h
    exact h
  refine ⟨K, (Module.End ℤ V)ᵐᵒᵖ, inferInstance, inferInstance, φ,
    ⟨hgen, fun ha x hx => hzero ha x hx ▸ V.zero_mem, ?_, hkill⟩⟩
  intro a ha
  obtain ⟨d, hd⟩ := ha
  have hdg := inverse_generates hp hm hd
  obtain ⟨e, he⟩ := hdg
  let d' : K := ⟨d, hgen ⟨e, he⟩⟩
  let e' : K := ⟨e, hgen (inverse_generates hp hm he)⟩
  have had : φ a * φ d' = 1 := by rw [← map_mul]; exact hfix (a * d') (by change b * ((a : R) * d) = b; rwa [← mul_assoc])
  have hde : φ d' * φ e' = 1 := by rw [← map_mul]; exact hfix (d' * e') (by change b * (d * e) = b; rwa [← mul_assoc])
  have hae : φ a = φ e' := by rw [← mul_one (φ a), ← hde, ← mul_assoc, had, one_mul]
  exact ⟨⟨φ a, φ d', had, by rwa [hae]⟩, rfl⟩

end DartLean.PrincipallyInjectiveMcCoy
