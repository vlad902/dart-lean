module

public import DartLean.Slop.Rings.R_206.Def
public import DartLean.Slop.ChainConditions.UniformDimConstructions

@[expose] public section

namespace DartLean

/-! # Uniform dimension of the Kronecker algebra `R_206 = [[ℤ, ℤ²], [0, ℤ]]`: `3` on both sides

`R_206` is the triangular ring `Triangular ℤ ℤ (ℤ²)` of `DartLean/Slop/Triangular/TriangularRing.lean` (the
identity map is a ring isomorphism once `ℤ²` is given its right `ℤ`-action).  The off-diagonal
bimodule `ℤ² = ℤ(1,0) ⊕ ℤ(0,1)` is a sum of two uniform submodules on either side, and `ℤ` acts
faithfully on it, so

* left: `R = [[ℤ, 0], [0, 0]] ⊕ [[0, ℤ(1,0)], [0, 0]] ⊕ [[0, ℤ(0,1)], [0, 0]]` up to essentiality,
  `udim = 1 + 2`;
* right: `R = [[0, ℤ(1,0)], [0, 0]] ⊕ [[0, ℤ(0,1)], [0, 0]] ⊕ [[0, 0], [0, ℤ]]` up to
  essentiality, `udim = 2 + 1`. -/

namespace R_206.Uniform

open MulOpposite

/-- The right `ℤ`-action on `ℤ²` (multiplication, read through `ℤᵐᵒᵖ ≅ ℤ`). -/
abbrev opModule : Module ℤᵐᵒᵖ R_206N :=
  Module.compHom R_206N ((RingEquiv.toOpposite ℤ).symm : ℤᵐᵒᵖ →+* ℤ)

attribute [local instance] opModule

theorem op_smul_def (b : ℤᵐᵒᵖ) (v : R_206N) : b • v = b.unop • v := rfl

/-- The left and right `ℤ`-actions on `ℤ²` commute. -/
abbrev opSMulComm : SMulCommClass ℤ ℤᵐᵒᵖ R_206N where
  smul_comm a b v := by rw [op_smul_def, op_smul_def]; exact smul_comm a b.unop v

attribute [local instance] opSMulComm

/-- `R_206 ≅ Triangular ℤ ℤ R_206N`: the identity on the underlying `(ℤ × ℤ) × ℤ²`. -/
def toTri : R_206 ≃+* Triangular ℤ ℤ R_206N where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem zsmul_val (z : ℤ) (v : R_206N) :
    R_206N.val (z • v) = (z * (R_206N.val v).1, z * (R_206N.val v).2) := by
  change ((z • (R_206N.val v : ℤ × ℤ)) : ℤ × ℤ) = _
  ext <;> simp

section Lines

variable (S : Type*) [Ring S] [Module S R_206N]

/-- The first coordinate line `ℤ × 0 ⊆ ℤ²`. -/
def line₁ (h1 : ∀ c : S, ∃ z : ℤ, ∀ v : R_206N, c • v = z • v) : Submodule S R_206N where
  carrier := {v | (R_206N.val v).2 = 0}
  add_mem' {v w} hv hw := by
    change (R_206N.val v + R_206N.val w).2 = 0
    rw [Prod.snd_add, Set.mem_ofPred_eq.mp hv, Set.mem_ofPred_eq.mp hw, add_zero]
  zero_mem' := rfl
  smul_mem' c v hv := by
    obtain ⟨z, hz⟩ := h1 c
    change (R_206N.val (c • v)).2 = 0
    rw [hz, zsmul_val]
    simp [Set.mem_ofPred_eq.mp hv]

/-- The second coordinate line `0 × ℤ ⊆ ℤ²`. -/
def line₂ (h1 : ∀ c : S, ∃ z : ℤ, ∀ v : R_206N, c • v = z • v) : Submodule S R_206N where
  carrier := {v | (R_206N.val v).1 = 0}
  add_mem' {v w} hv hw := by
    change (R_206N.val v + R_206N.val w).1 = 0
    rw [Prod.fst_add, Set.mem_ofPred_eq.mp hv, Set.mem_ofPred_eq.mp hw, add_zero]
  zero_mem' := rfl
  smul_mem' c v hv := by
    obtain ⟨z, hz⟩ := h1 c
    change (R_206N.val (c • v)).1 = 0
    rw [hz, zsmul_val]
    simp [Set.mem_ofPred_eq.mp hv]

variable {S}

theorem isUniformSum_top (h1 : ∀ c : S, ∃ z : ℤ, ∀ v : R_206N, c • v = z • v)
    (h2 : ∀ z : ℤ, ∃ c : S, ∀ v : R_206N, c • v = z • v) :
    IsUniformSum 2 (⊤ : Submodule S R_206N) := by
  have hval : ∀ v w : R_206N, R_206N.val v = R_206N.val w → v = w := fun _ _ h => h
  have hne : ∀ v : R_206N, v ≠ 0 → R_206N.val v ≠ 0 := fun v hv h => hv h
  have hU : ∀ (U : Submodule S R_206N), U ≠ ⊥ →
      (∀ v ∈ U, ∀ w ∈ U, v ≠ 0 → w ≠ 0 →
        (R_206N.val w).1 * (R_206N.val v).2 = (R_206N.val v).1 * (R_206N.val w).2 ∧
          (R_206N.val w).2 * (R_206N.val v).1 = (R_206N.val v).2 * (R_206N.val w).1 ∧
          (((R_206N.val v).1 ≠ 0 ∧ (R_206N.val w).1 ≠ 0) ∨
            ((R_206N.val v).2 ≠ 0 ∧ (R_206N.val w).2 ≠ 0))) → IsUniformSubmodule U := by
    intro U hU0 h
    refine UDC.isUniformSubmodule_of_forall hU0 fun v hv w hw hv0 hw0 => ?_
    obtain ⟨e1, e2, hor⟩ := h v hv w hw hv0 hw0
    rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨c, hc⟩ := h2 (R_206N.val w).1
      obtain ⟨d, hd⟩ := h2 (R_206N.val v).1
      refine ⟨c, d, ?_, ?_⟩
      · rw [hc, hd]; exact hval _ _ (by rw [zsmul_val, zsmul_val]; exact Prod.ext (mul_comm _ _) e1)
      · rw [hc]; intro h0
        have := congrArg (fun u => (R_206N.val u).1) h0
        simp only [zsmul_val] at this
        exact mul_ne_zero hb ha this
    · obtain ⟨c, hc⟩ := h2 (R_206N.val w).2
      obtain ⟨d, hd⟩ := h2 (R_206N.val v).2
      refine ⟨c, d, ?_, ?_⟩
      · rw [hc, hd]; exact hval _ _ (by rw [zsmul_val, zsmul_val]; exact Prod.ext e2 (mul_comm _ _))
      · rw [hc]; intro h0
        have := congrArg (fun u => (R_206N.val u).2) h0
        simp only [zsmul_val] at this
        exact mul_ne_zero hb ha this
  have hU1 : IsUniformSubmodule (line₁ S h1) := by
    refine hU _ ?_ fun v hv w hw hv0 hw0 => ?_
    · refine (Submodule.ne_bot_iff _).mpr ⟨R_206N.of (1, 0), rfl, fun h => ?_⟩
      have := congrArg (fun u => (R_206N.val u).1) h
      simp at this
    · have hv2 : (R_206N.val v).2 = 0 := hv
      have hw2 : (R_206N.val w).2 = 0 := hw
      refine ⟨by simp [hv2, hw2], by simp [hv2, hw2], Or.inl ⟨?_, ?_⟩⟩
      · intro h; exact hne v hv0 (Prod.ext h hv2)
      · intro h; exact hne w hw0 (Prod.ext h hw2)
  have hU2 : IsUniformSubmodule (line₂ S h1) := by
    refine hU _ ?_ fun v hv w hw hv0 hw0 => ?_
    · refine (Submodule.ne_bot_iff _).mpr ⟨R_206N.of (0, 1), rfl, fun h => ?_⟩
      have := congrArg (fun u => (R_206N.val u).2) h
      simp at this
    · have hv1 : (R_206N.val v).1 = 0 := hv
      have hw1 : (R_206N.val w).1 = 0 := hw
      refine ⟨by simp [hv1, hw1], by simp [hv1, hw1], Or.inr ⟨?_, ?_⟩⟩
      · intro h; exact hne v hv0 (Prod.ext hv1 h)
      · intro h; exact hne w hw0 (Prod.ext hw1 h)
  have hdisj : Disjoint (line₁ S h1) (line₂ S h1) := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    exact hval _ _ (Prod.ext hv2 hv1)
  have htop : line₁ S h1 ⊔ line₂ S h1 = ⊤ := by
    refine eq_top_iff.mpr fun v _ => ?_
    refine Submodule.mem_sup.mpr ⟨R_206N.of ((R_206N.val v).1, 0),
      (show ((R_206N.val v).1, (0 : ℤ)).2 = 0 from rfl), R_206N.of (0, (R_206N.val v).2),
      (show ((0 : ℤ), (R_206N.val v).2).1 = 0 from rfl), ?_⟩
    exact Prod.ext (add_zero _) (zero_add _)
  rw [← htop]
  exact UDC.isUniformSum_two hU1 hU2 hdisj

end Lines

end R_206.Uniform

section

open R_206.Uniform MulOpposite

attribute [local instance] R_206.Uniform.opModule R_206.Uniform.opSMulComm

end

end DartLean
