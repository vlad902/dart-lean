module

public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Framework.StarRingOfAntiHom
public import DartLean.Slop.Rings.R_163.P_156

@[expose] public section

namespace DartLean

/-! # `RING_000163` is involutive (`PROP_000163`, and hence `PROP_000162`)

Camillo–Nielsen's construction (*McCoy rings and zero-divisors*, J. Pure Appl. Algebra **212**
(2008) 599–615, §3) is left–right symmetric.  The letter map `σ`, defined level by level,

* swaps `aᵢ ↔ cᵢ` and `bᵢ ↔ dᵢ` on `Σ₀`, and
* sends `x_S ↦ y_{σS}` and `y_S ↦ x_{σS}` on `Σₙ₊₁` (and is `σ` on the old letters),

is an involution of every `Σₙ`, and, extended anti-multiplicatively, it permutes the defining
relations: the three coefficient families of `f(x)g(x)` are fixed (after reindexing the
antidiagonal), `xa ↔ cy`, `xb ↔ dy`, `xs ↔ sy`, and the tower relation is preserved by
construction.  So it defines an involutive anti-automorphism `sigma163 : R₁₆₃ →+* R₁₆₃ᵐᵒᵖ`. -/

/-- `σ` on the base letters: `aᵢ ↔ cᵢ`, `bᵢ ↔ dᵢ`. -/
def sigGen163 : Gen163 → Gen163
  | .a i => .c i
  | .b i => .d i
  | .c i => .a i
  | .d i => .b i

/-- `σ` on `Σₙ`: `x_S ↦ y_{σS}`, `y_S ↦ x_{σS}`, recursively. -/
def sigSig163 : ∀ n, Sig163 n → Sig163 n
  | 0 => sigGen163
  | n + 1 => Sum.map (sigSig163 n)
      (Sum.elim (fun S => Sum.inr (S.image (sigSig163 n)))
        (fun S => Sum.inl (S.image (sigSig163 n))))

theorem sigSig163_sigSig163 : ∀ (n : ℕ) (v : Sig163 n), sigSig163 n (sigSig163 n v) = v
  | 0, v => by cases v <;> rfl
  | n + 1, Sum.inl v => congrArg Sum.inl (sigSig163_sigSig163 n v)
  | n + 1, Sum.inr (Sum.inl S) => by
      change Sum.inr (Sum.inl ((S.image (sigSig163 n)).image (sigSig163 n))) = _
      rw [Finset.image_image]
      simp [Function.comp_def, sigSig163_sigSig163 n]
  | n + 1, Sum.inr (Sum.inr S) => by
      change Sum.inr (Sum.inr ((S.image (sigSig163 n)).image (sigSig163 n))) = _
      rw [Finset.image_image]
      simp [Function.comp_def, sigSig163_sigSig163 n]

/-- `σ` on `Σ n, Σₙ` (level-preserving). -/
def sigVar163 (v : Var163) : Var163 := ⟨v.1, sigSig163 v.1 v.2⟩

theorem sigVar163_sigVar163 (v : Var163) : sigVar163 (sigVar163 v) = v := by
  obtain ⟨n, v⟩ := v
  exact congrArg (Sigma.mk n) (sigSig163_sigSig163 n v)

@[simp] lemma sigVar163_va (i : ℕ) : sigVar163 (va i) = vc i := rfl
@[simp] lemma sigVar163_vb (i : ℕ) : sigVar163 (vb i) = vd i := rfl
@[simp] lemma sigVar163_vc (i : ℕ) : sigVar163 (vc i) = va i := rfl
@[simp] lemma sigVar163_vd (i : ℕ) : sigVar163 (vd i) = vb i := rfl
@[simp] lemma sigVar163_vx {n : ℕ} (S : Finset (Sig163 n)) :
    sigVar163 (vx S) = vy (S.image (sigSig163 n)) := rfl
@[simp] lemma sigVar163_vy {n : ℕ} (S : Finset (Sig163 n)) :
    sigVar163 (vy S) = vx (S.image (sigSig163 n)) := rfl
lemma sigVar163_mk (n : ℕ) (v : Sig163 n) : sigVar163 ⟨n, v⟩ = ⟨n, sigSig163 n v⟩ := rfl

/-- A relation of the form `u v = 0` in `R₁₆₃`, transported to `R₁₆₃ᵐᵒᵖ` with the factors
swapped. -/
lemma op_v163_mul_eq_zero {u v : Var163} (h : v163 u * v163 v = 0) :
    MulOpposite.op (v163 v) * MulOpposite.op (v163 u) = 0 := by
  rw [← MulOpposite.op_mul, h, MulOpposite.op_zero]

/-- A defining relation `g u * g v ~ 0`, read in `R₁₆₃`. -/
lemma v163_mul_eq_zero_of_rel {u v : Var163} (h : Rel163 (g163 u * g163 v) 0) :
    v163 u * v163 v = 0 := by
  have := mk163_rel h
  rwa [map_mul, map_zero] at this

/-- The anti-endomorphism `σ`, as an algebra map into the opposite ring. -/
noncomputable def sigma163A : R_163 →ₐ[ZMod 2] R_163ᵐᵒᵖ :=
  RingQuot.liftAlgHom (ZMod 2)
    ⟨FreeAlgebra.lift (ZMod 2) (fun v => MulOpposite.op (v163 (sigVar163 v))), by
      intro p q h
      induction h with
      | tower n v =>
          simp only [g163, FreeAlgebra.lift_ι_apply, sigVar163_mk]
          rw [v163_up n (sigSig163 n v)]
          rfl
      | ac n =>
          have key := mk163_rel (Rel163.ac n)
          simp only [map_sum, map_mul, map_zero] at key
          simp only [map_sum, map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, sigVar163_va,
            sigVar163_vc, ← MulOpposite.op_mul, ← Finset.op_sum]
          rw [← Finset.Nat.sum_antidiagonal_swap]
          exact congrArg MulOpposite.op key |>.trans MulOpposite.op_zero
      | adbc n =>
          have key := mk163_rel (Rel163.adbc n)
          simp only [map_sum, map_mul, map_add, map_zero] at key
          simp only [map_sum, map_mul, map_add, g163, FreeAlgebra.lift_ι_apply, map_zero,
            sigVar163_va, sigVar163_vb, sigVar163_vc, sigVar163_vd, ← MulOpposite.op_mul,
            ← MulOpposite.op_add, ← Finset.op_sum]
          rw [← Finset.Nat.sum_antidiagonal_swap]
          simp only [Prod.fst_swap, Prod.snd_swap]
          simp only [add_comm (v163 (vb _) * _)]
          exact congrArg MulOpposite.op key |>.trans MulOpposite.op_zero
      | bd n =>
          have key := mk163_rel (Rel163.bd n)
          simp only [map_sum, map_mul, map_zero] at key
          simp only [map_sum, map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, sigVar163_vb,
            sigVar163_vd, ← MulOpposite.op_mul, ← Finset.op_sum]
          rw [← Finset.Nat.sum_antidiagonal_swap]
          exact congrArg MulOpposite.op key |>.trans MulOpposite.op_zero
      | xa S j =>
          simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, sigVar163_vx,
            sigVar163_va]
          exact op_v163_mul_eq_zero (v163_mul_eq_zero_of_rel (Rel163.cy _ j))
      | xb S j =>
          simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, sigVar163_vx,
            sigVar163_vb]
          exact op_v163_mul_eq_zero (v163_mul_eq_zero_of_rel (Rel163.dy _ j))
      | cy S j =>
          simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, sigVar163_vy,
            sigVar163_vc]
          exact op_v163_mul_eq_zero (v163_mul_eq_zero_of_rel (Rel163.xa _ j))
      | dy S j =>
          simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, sigVar163_vy,
            sigVar163_vd]
          exact op_v163_mul_eq_zero (v163_mul_eq_zero_of_rel (Rel163.xb _ j))
      | @xs n S s hs =>
          simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, sigVar163_vx,
            sigVar163_mk]
          exact op_v163_mul_eq_zero (v163_mul_eq_zero_of_rel
            (Rel163.sy (S.image (sigSig163 n)) (sigSig163 n s) (Finset.mem_image_of_mem _ hs)))
      | @sy n S s hs =>
          simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, sigVar163_vy,
            sigVar163_mk]
          exact op_v163_mul_eq_zero (v163_mul_eq_zero_of_rel
            (Rel163.xs (S.image (sigSig163 n)) (sigSig163 n s)
              (Finset.mem_image_of_mem _ hs)))⟩

/-- **The involutive anti-automorphism of `R₁₆₃`**, `aᵢ ↔ cᵢ`, `bᵢ ↔ dᵢ`, `x_S ↔ y_{σS}`. -/
noncomputable def sigma163 : R_163 →+* R_163ᵐᵒᵖ := sigma163A.toRingHom

@[simp] lemma sigma163_v163 (v : Var163) :
    sigma163 (v163 v) = MulOpposite.op (v163 (sigVar163 v)) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (ZMod 2) _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

lemma sigma163_algebraMap (c : ZMod 2) :
    sigma163 (algebraMap (ZMod 2) R_163 c) = MulOpposite.op (algebraMap (ZMod 2) R_163 c) :=
  (sigma163A.commutes c).trans (MulOpposite.algebraMap_apply c)

theorem antiHomSq_sigma163 : antiHomSq sigma163 = RingHom.id R_163 := by
  ext r
  obtain ⟨z, rfl⟩ := mk163_surjective r
  induction z using FreeAlgebra.induction with
  | grade0 c =>
      rw [AlgHom.commutes, antiHomSq_apply, sigma163_algebraMap, MulOpposite.unop_op,
        sigma163_algebraMap, MulOpposite.unop_op, RingHom.id_apply]
  | grade1 v =>
      change antiHomSq sigma163 (v163 v) = v163 v
      rw [antiHomSq_apply, sigma163_v163, MulOpposite.unop_op, sigma163_v163, MulOpposite.unop_op,
        sigVar163_sigVar163]
  | mul p q hp hq => rw [map_mul, map_mul, hp, hq, map_mul, RingHom.id_apply, RingHom.id_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, RingHom.id_apply, RingHom.id_apply]

/-- `σ (σ r).unop = op r`. -/
lemma sigma163_sigma163 (r : R_163) : sigma163 (sigma163 r).unop = MulOpposite.op r := by
  have := DFunLike.congr_fun antiHomSq_sigma163 r
  rw [antiHomSq_apply, RingHom.id_apply] at this
  exact MulOpposite.unop_injective this

/-- `σ` as a ring isomorphism `R₁₆₃ ≃+* R₁₆₃ᵐᵒᵖ`. -/
noncomputable def sigmaEquiv163 : R_163 ≃+* R_163ᵐᵒᵖ where
  toFun := sigma163
  invFun x := (sigma163 x.unop).unop
  left_inv r := by
    change (sigma163 (sigma163 r).unop).unop = r
    rw [sigma163_sigma163, MulOpposite.unop_op]
  right_inv x := by
    change sigma163 (sigma163 x.unop).unop = x
    rw [sigma163_sigma163, MulOpposite.op_unop]
  map_mul' := map_mul sigma163
  map_add' := map_add sigma163

/-- The involution of `R₁₆₃`. -/
@[instance_reducible]
noncomputable def starRing163 : StarRing R_163 := starRingOfAntiHom sigma163 antiHomSq_sigma163

/-- **`RING_000163` is involutive** (`PROP_000163`). -/
@[dart_ring_property]
theorem P_163_R_163 : P_163 R_163 := ⟨starRing163⟩

/-- **`RING_000163` is anti-isomorphic to itself** (`PROP_000162`). -/
@[dart_ring_property]
theorem P_162_R_163 : P_162 R_163 := ⟨sigmaEquiv163⟩

end DartLean
