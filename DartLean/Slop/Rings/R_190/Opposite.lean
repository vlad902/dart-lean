module

public import DartLean.Slop.Rings.R_190.Nil

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DartLean

variable {prm : R_190.Param}

/-! # `RING_000190` is anti-isomorphic to itself

Rowen's relator set is `A², B², AwA, AwB, BwB, BqA` together with the long products of blocks
`B X⁻ⁱ A`.  Reversing all products and simultaneously **swapping the two free generators**
`A ↔ B` maps this set to itself: `AwA ↦ BwB`, `AwB ↦ AwB`, `BqA ↦ BqA`, and a block
`B X⁻ⁱ A ↦ B X⁻ⁱ A`, so a length-`n_k` block product goes to the reversed block product, which is
again one of Rowen's relators.

Hence `R_190 ≃+* R_190ᵐᵒᵖ`, and every left-handed fact about `R_190` transports to the
corresponding right-handed one (`RingProperty.left` ↦ `RingProperty.right`). -/

/-- `ℚ(X) → R_190ᵐᵒᵖ`; a ring hom because `ℚ(X)` is commutative. -/
noncomputable def opE_190 (prm : R_190.Param) : RatFunc ℚ →+* (R_190 prm)ᵐᵒᵖ :=
  (ιR_190 prm).toOpposite fun x y => (Commute.all x y).map (ιR_190 prm)

/-- `ℚ⟨A, B⟩ → R_190ᵐᵒᵖ`, `A ↦ b`, `B ↦ a`. -/
noncomputable def opG_190 (prm : R_190.Param) : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] (R_190 prm)ᵐᵒᵖ :=
  FreeAlgebra.lift ℚ (fun i : Fin 2 =>
    if i = 0 then MulOpposite.op (b_R190 prm) else MulOpposite.op (a_R190 prm))

theorem op_190_sq (prm : R_190.Param) :
    spanE_190 ≫ RingCat.ofHom (opE_190 prm) = spanG_190 ≫ RingCat.ofHom (opG_190 prm).toRingHom := by
  refine RingCat.hom_ext (RingHom.ext fun q => ?_)
  change opE_190 prm (algebraMap ℚ (RatFunc ℚ) q) = opG_190 prm (algebraMap ℚ _ q)
  rw [AlgHom.commutes]
  rfl

/-- The reversal map `T → R_190ᵐᵒᵖ`. -/
noncomputable def opHom_190 (prm : R_190.Param) : Tcat_190 ⟶ RingCat.of (R_190 prm)ᵐᵒᵖ :=
  pushout.desc (RingCat.ofHom (opE_190 prm)) (RingCat.ofHom (opG_190 prm).toRingHom) (op_190_sq prm)

noncomputable def opT_190 (prm : R_190.Param) : T190sub →+* (R_190 prm)ᵐᵒᵖ := (opHom_190 prm).hom

theorem opT_190_ιE (prm : R_190.Param) (x : RatFunc ℚ) : opT_190 prm (ιE_190 x) = MulOpposite.op (ιR_190 prm x) :=
  congrArg (fun f : RingCat.of (RatFunc ℚ) ⟶ RingCat.of (R_190 prm)ᵐᵒᵖ => f.hom x)
    (pushout.inl_desc (RingCat.ofHom (opE_190 prm)) (RingCat.ofHom (opG_190 prm).toRingHom) (op_190_sq prm))

theorem opT_190_ιG (prm : R_190.Param) (x : FreeAlgebra ℚ (Fin 2)) : opT_190 prm (ιG_190 x) = opG_190 prm x :=
  congrArg (fun f : RingCat.of (FreeAlgebra ℚ (Fin 2)) ⟶ RingCat.of (R_190 prm)ᵐᵒᵖ => f.hom x)
    (pushout.inr_desc (RingCat.ofHom (opE_190 prm)) (RingCat.ofHom (opG_190 prm).toRingHom) (op_190_sq prm))

@[simp] theorem opT_190_A (prm : R_190.Param) : opT_190 prm A_190 = MulOpposite.op (b_R190 prm) := by
  rw [A_190, opT_190_ιG, opG_190]; simp

@[simp] theorem opT_190_B (prm : R_190.Param) : opT_190 prm B_190 = MulOpposite.op (a_R190 prm) := by
  rw [B_190, opT_190_ιG, opG_190]; simp

theorem opT_190_bxa (prm : R_190.Param) (j : ℕ) : opT_190 prm (bxa_190 j) = MulOpposite.op (beta_190 prm j) := by
  change opT_190 prm (B_190 * ιE_190 ((RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ))) * A_190) = _
  rw [map_mul, map_mul, opT_190_A, opT_190_B, opT_190_ιE, ← MulOpposite.op_mul,
    ← MulOpposite.op_mul, ← mul_assoc, beta_190_eq]

theorem op_prod_190 (prm : R_190.Param) : ∀ l : List ℕ,
    (l.map fun j => MulOpposite.op (beta_190 prm j)).prod
      = MulOpposite.op (coreProd_190 prm l.reverse)
  | [] => rfl
  | j :: l => by
      rw [List.map_cons, List.prod_cons, op_prod_190 prm l, List.reverse_cons,
        coreProd_190_append, ← MulOpposite.op_mul,
        show coreProd_190 prm [j] = beta_190 prm j by simp [coreProd_190_cons]]

theorem opT_190_gens {p : T190sub} (hp : p ∈ gens_190 prm) : opT_190 prm p = 0 := by
  rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp)
  · rcases hp with rfl | rfl
    · rw [map_mul, opT_190_A, ← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff]
      exact b_R190_sq prm
    · rw [map_mul, opT_190_B, ← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff]
      exact a_R190_sq prm
  · obtain ⟨w, -, -, rfl⟩ := hp
    rw [map_mul, map_mul, opT_190_A, opT_190_ιE, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      ← mul_assoc, MulOpposite.op_eq_zero_iff]
    exact rel_beb_190 prm w
  · obtain ⟨w, hw, hne, rfl⟩ := hp
    rw [map_mul, map_mul, opT_190_A, opT_190_B, opT_190_ιE, ← MulOpposite.op_mul,
      ← MulOpposite.op_mul, ← mul_assoc, MulOpposite.op_eq_zero_iff]
    exact rel_ab_190 hw hne
  · obtain ⟨w, -, -, rfl⟩ := hp
    rw [map_mul, map_mul, opT_190_B, opT_190_ιE, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      ← mul_assoc, MulOpposite.op_eq_zero_iff]
    exact rel_aea_190 prm w
  · obtain ⟨q, hq, hnot, rfl⟩ := hp
    rw [map_mul, map_mul, opT_190_A, opT_190_B, opT_190_ιE, ← MulOpposite.op_mul,
      ← MulOpposite.op_mul, ← mul_assoc, MulOpposite.op_eq_zero_iff]
    exact rel_ba_190 hq hnot
  · obtain ⟨k, hk, l, hl, hlen, rfl⟩ := hp
    rw [show opT_190 prm ((l.map bxa_190).prod)
        = (l.map fun j => MulOpposite.op (beta_190 prm j)).prod by
      rw [← List.prod_hom _ (opT_190 prm), List.map_map]
      congr 1
      exact List.map_congr_left fun j _ => opT_190_bxa prm j]
    rw [op_prod_190, MulOpposite.op_eq_zero_iff]
    exact coreProd_190_eq_zero prm hk (fun i hi => hl i (List.mem_reverse.mp hi)) (by simp [hlen])

theorem opT_190_P {p : T190sub} (hp : p ∈ P_190 prm) : opT_190 prm p = 0 := by
  induction hp using TwoSidedIdeal.span_induction with
  | mem x hx => exact opT_190_gens hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | neg x _ hx => simp [hx]
  | left_absorb a x _ hx => simp [hx]
  | right_absorb x b _ hx => simp [hx]

/-- The anti-endomorphism of `R_190` swapping `a` and `b`, as a ring hom to the opposite ring. -/
noncomputable def opR_190 (prm : R_190.Param) : (R_190 prm) →+* (R_190 prm)ᵐᵒᵖ :=
  RingCon.lift _ (opT_190 prm) (by
    intro x y hxy
    have hm : x - y ∈ P_190 prm := by rwa [TwoSidedIdeal.rel_iff] at hxy
    have h2 := opT_190_P hm
    rw [map_sub, sub_eq_zero] at h2
    exact h2)

@[simp] theorem opR_190_π (prm : R_190.Param) (x : T190sub) : opR_190 prm (π_190 prm x) = opT_190 prm x := rfl

@[simp] theorem opR_190_a (prm : R_190.Param) : opR_190 prm (a_R190 prm) = MulOpposite.op (b_R190 prm) := opT_190_A prm

@[simp] theorem opR_190_b (prm : R_190.Param) : opR_190 prm (b_R190 prm) = MulOpposite.op (a_R190 prm) := opT_190_B prm

@[simp] theorem opR_190_ιR (prm : R_190.Param) (e : RatFunc ℚ) : opR_190 prm (ιR_190 prm e) = MulOpposite.op (ιR_190 prm e) :=
  opT_190_ιE prm e

/-- The reversal as a map `R_190 → R_190`; it is an anti-endomorphism. -/
noncomputable def rev_190 (x : (R_190 prm)) : (R_190 prm) := MulOpposite.unop (opR_190 prm x)

theorem opR_190_eq_op_rev (x : (R_190 prm)) : opR_190 prm x = MulOpposite.op (rev_190 x) := rfl

theorem rev_190_mul (x y : (R_190 prm)) : rev_190 (x * y) = rev_190 y * rev_190 x := by
  change MulOpposite.unop (opR_190 prm (x * y)) = _
  rw [map_mul]
  rfl

theorem rev_190_add (x y : (R_190 prm)) : rev_190 (x + y) = rev_190 x + rev_190 y := by
  change MulOpposite.unop (opR_190 prm (x + y)) = _
  rw [map_add]; rfl

theorem rev_190_neg (x : (R_190 prm)) : rev_190 (-x) = - rev_190 x := by
  change MulOpposite.unop (opR_190 prm (-x)) = _
  rw [map_neg]; rfl

@[simp] theorem rev_190_zero (prm : R_190.Param) : rev_190 (0 : R_190 prm) = 0 := by
  change MulOpposite.unop (opR_190 prm 0) = _
  rw [map_zero]; rfl

@[simp] theorem rev_190_one (prm : R_190.Param) : rev_190 (1 : R_190 prm) = 1 := by
  change MulOpposite.unop (opR_190 prm 1) = _
  rw [map_one]; rfl

@[simp] theorem rev_190_a (prm : R_190.Param) : rev_190 (a_R190 prm) = b_R190 prm := by
  change MulOpposite.unop (opR_190 prm (a_R190 prm)) = _
  rw [opR_190_a]; rfl

@[simp] theorem rev_190_b (prm : R_190.Param) : rev_190 (b_R190 prm) = a_R190 prm := by
  change MulOpposite.unop (opR_190 prm (b_R190 prm)) = _
  rw [opR_190_b]; rfl

@[simp] theorem rev_190_ιR (prm : R_190.Param) (e : RatFunc ℚ) : rev_190 (ιR_190 prm e) = ιR_190 prm e := by
  change MulOpposite.unop (opR_190 prm (ιR_190 prm e)) = _
  rw [opR_190_ιR]; rfl

/-- Reversal is an involution. -/
theorem rev_190_rev (x : (R_190 prm)) : rev_190 (rev_190 x) = x := by
  have hsub : ∀ y ∈ Subring.closure (Set.range (ιR_190 prm) ∪ {a_R190 prm, b_R190 prm}),
      rev_190 (rev_190 y) = y := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem z hz =>
        rcases hz with ⟨e, rfl⟩ | hz
        · rw [rev_190_ιR, rev_190_ιR]
        · rcases hz with rfl | rfl
          · rw [rev_190_a, rev_190_b]
          · rw [rev_190_b, rev_190_a]
    | zero => simp
    | one => simp
    | add p q _ _ hp hq => rw [rev_190_add, rev_190_add, hp, hq]
    | neg p _ hp => rw [rev_190_neg, rev_190_neg, hp]
    | mul p q _ _ hp hq => rw [rev_190_mul, rev_190_mul, hp, hq]
  exact hsub x (by rw [R_190_gen]; trivial)

theorem opR_190_bijective (prm : R_190.Param) : Function.Bijective (opR_190 prm) := by
  constructor
  · intro x y hxy
    have h : rev_190 x = rev_190 y := congrArg MulOpposite.unop hxy
    rw [← rev_190_rev x, ← rev_190_rev y, h]
  · intro z
    refine ⟨rev_190 (MulOpposite.unop z), ?_⟩
    rw [opR_190_eq_op_rev, rev_190_rev]
    rfl

/-- **`RING_000190` is anti-isomorphic to itself**: `R_190 ≃+* R_190ᵐᵒᵖ`. -/
noncomputable def opEquiv_190 (prm : R_190.Param) : (R_190 prm) ≃+* (R_190 prm)ᵐᵒᵖ :=
  RingEquiv.ofBijective (opR_190 prm) (opR_190_bijective prm)

end DartLean
