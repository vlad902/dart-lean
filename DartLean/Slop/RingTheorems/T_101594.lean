module

public import DartLean.Slop.Duo.DuoINHelpers
public import DartLean.Slop.FPF.FPFKaschHelpers
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingTheorems.T_100403

@[expose] public section

/-! # Armendariz FPF rings and right distributivity

The quotient of the free left module on two generators by the relation `(a,b)` is
faithful over an Armendariz ring. Its trace over a left FPF ring gives the
multiplier decomposition for right distributivity when maximal right ideals are
two-sided.
-/

namespace DartLean

open MulOpposite Polynomial

universe u

variable {R : Type u} [Ring R]

namespace ArmendarizFPF

private theorem mul_eq_zero_of_relation (h : P_155 R) {a b x y : R}
    (hxa : x * a = 0) (hyb : y * b = 0) (hxy : x * b = y * a) : x * b = 0 := by
  let f : R[X] := C x - C y * X
  let g : R[X] := C a + C b * X
  have hfg : f * g = 0 := by
    dsimp [f, g]
    rw [sub_mul, mul_add, mul_add, ← mul_assoc, ← C_mul, mul_assoc (C y),
      X_mul_C, ← mul_assoc (C y), ← C_mul]
    have hyb' : C y * X * (C b * X) = 0 := by
      rw [← mul_assoc, mul_assoc (C y) X, X_mul_C, ← mul_assoc (C y), ← C_mul, hyb]
      simp
    rw [hyb']
    simp [hxa, hxy]
  simpa [f, g, coeff_sub, coeff_add, coeff_C_mul_X, coeff_C] using h f g hfg 0 1

/-- The two-generator quotient by one relation is faithful over an Armendariz ring. -/
theorem faithful_relation (h : P_155 R) (a b : R) :
    FaithfulSMul R ((R × R) ⧸ Submodule.span R {(a, b)}) := by
  let L : Submodule R (R × R) := Submodule.span R {(a, b)}
  constructor
  intro r s hrs
  have hmem (v : R × R) : (r - s) • v ∈ L := by
    apply (Submodule.Quotient.mk_eq_zero L).mp
    rw [Submodule.Quotient.mk_smul, sub_smul, hrs, sub_self]
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp (hmem (0, 1))
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp (hmem (1, 0))
  change (x * a, x * b) = ((r - s) * 0, (r - s) * 1) at hx
  change (y * a, y * b) = ((r - s) * 1, (r - s) * 0) at hy
  obtain ⟨hxa, hxb⟩ := Prod.mk.injEq .. |>.mp hx
  obtain ⟨hya, hyb⟩ := Prod.mk.injEq .. |>.mp hy
  simp only [mul_zero, mul_one] at hxa hxb hya hyb
  exact sub_eq_zero.mp (hxb ▸ mul_eq_zero_of_relation h hxa hyb (hxb.trans hya.symm))

private def multipliers (a b : R) : Ideal Rᵐᵒᵖ :=
  Submodule.comap (LinearMap.mulRight Rᵐᵒᵖ (op a) :
    Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (Ideal.span {op b})

private theorem mem_multipliers {a b p : R} :
    op p ∈ multipliers a b ↔ op (a * p) ∈ Ideal.span {op b} :=
  Iff.rfl

private theorem multipliers_sup_eq_top (ha : P_155 R) (hf : P_79.left R)
    (hq : P_96.right R) (a b : R) : multipliers a b ⊔ multipliers b a = ⊤ := by
  by_contra ht
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ ht
  let Mleft : Ideal R :=
    { carrier := {t | op t ∈ M}
      zero_mem' := M.zero_mem
      add_mem' := M.add_mem
      smul_mem' := fun r t ht => hq M hM (op t) ht (op r) }
  let L : Submodule R (R × R) := Submodule.span R {(a, b)}
  let : FaithfulSMul R ((R × R) ⧸ L) := faithful_relation ha a b
  have h1 := FPFKasch.one_mem_of_trace hf Mleft
    (N := (R × R) ⧸ L) fun f z => by
      obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.Quotient.mk_surjective L z
      let g := f.comp L.mkQ
      let p := g (1, 0)
      let q := g (0, 1)
      have hg (x y : R) : g (x, y) = x * p + y * q := by
        have hxy : (x, y) = x • (1, 0) + y • (0, 1) := by
          simp [Prod.smul_mk, smul_eq_mul]
        conv_lhs => rw [hxy, map_add, map_smul, map_smul]
        rfl
      have hab : a * p + b * q = 0 := by
        rw [← hg]
        change f (Submodule.Quotient.mk (p := L) (a, b)) = 0
        rw [(Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (by simp)), map_zero]
      have hp : op p ∈ multipliers a b :=
        mem_multipliers.mpr (DuoIN.mem_span_op.mpr
          ⟨-q, by rw [unop_op, mul_neg, eq_neg_of_add_eq_zero_left hab]⟩)
      have hq' : op q ∈ multipliers b a :=
        mem_multipliers.mpr (DuoIN.mem_span_op.mpr
          ⟨-p, by rw [unop_op, mul_neg, eq_neg_of_add_eq_zero_right hab]⟩)
      change g (x, y) ∈ Mleft
      rw [hg]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hle (Ideal.mem_sup_left hp)))
        (Ideal.mul_mem_left _ _ (hle (Ideal.mem_sup_right hq')))
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1)

/-- The trace of the faithful quotient supplies a right-ideal distributivity witness. -/
theorem right_distributive (ha : P_155 R) (hf : P_79.left R) (hq : P_96.right R) :
    P_104.right R := by
  intro I J K
  refine le_antisymm (fun z hz => ?_) (sup_le (inf_le_inf_left I le_sup_left)
    (inf_le_inf_left I le_sup_right))
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz.2
  have hm := (Ideal.eq_top_iff_one _).mp (multipliers_sup_eq_top ha hf hq x.unop y.unop)
  obtain ⟨p, hp, q, hq', hpq⟩ := Submodule.mem_sup.mp hm
  have hxp : p * x ∈ Ideal.span {y} := mem_multipliers (a := x.unop) (b := y.unop) (p := p.unop) |>.mp hp
  have hyq : q * y ∈ Ideal.span {x} := mem_multipliers (a := y.unop) (b := x.unop) (p := q.unop) |>.mp hq'
  refine Submodule.mem_sup.mpr ⟨q * (x + y), ⟨I.mul_mem_left _ hz.1, ?_⟩,
    p * (x + y), ⟨I.mul_mem_left _ hz.1, ?_⟩, ?_⟩
  · rw [mul_add]
    exact J.add_mem (J.mul_mem_left _ hx) ((Ideal.span_singleton_le_iff_mem _).mpr hx hyq)
  · rw [mul_add]
    exact K.add_mem ((Ideal.span_singleton_le_iff_mem _).mpr hy hxp) (K.mul_mem_left _ hy)
  · rw [← add_mul, add_comm q p, hpq, one_mul]

end ArmendarizFPF

/-- Under right quasi-duo and left FPF, Armendariz is equivalent to right distributivity.
The converse holds in every right distributive ring by `T_100403`. No published source for the
forward implication is known. -/
@[dart_ring_theorem]
theorem T_101594 : (P_96.right R ∧ P_79.left R ∧ P_155 R) ↔
    (P_96.right R ∧ P_79.left R ∧ P_104.right R) :=
  ⟨fun ⟨hq, hf, ha⟩ => ⟨hq, hf, ArmendarizFPF.right_distributive ha hf hq⟩,
    fun ⟨hq, hf, hd⟩ => ⟨hq, hf, T_100403 (Or.inr hd)⟩⟩

/-- The opposite-ring form of `T_101594`. -/
theorem T_101594_left : (P_96.left R ∧ P_79.right R ∧ P_155 R) ↔
    (P_96.left R ∧ P_79.right R ∧ P_104.left R) := by
  have h155 : P_155 R ↔ P_155 Rᵐᵒᵖ := SymmetricRingProperty.symmetric_iff R P_155
  rw [RingProperty.left_iff_right_op R, RingProperty.right_iff_left_op R, h155,
    RingProperty.left_iff_right_op R]
  exact T_101594

end DartLean
