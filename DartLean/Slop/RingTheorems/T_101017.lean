module

public import DartLean.Slop.FPF.SemiperfectSemiprimeFPF
public import DartLean.Slop.Annihilators.ReducedAnnihilator
public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.FPF.FPFSameSideOre
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101017` — a reduced right FPF ring is left Ikeda–Nakayama

**Citation.** None: this project's own proof.  Ingredients: support idempotents in reduced FPF rings (Faith–Page, *FPF Ring
Theory*, LMS LN 88 (1984), 3.4; `ReducedFPF.exists_support`) and Burgess's Ore condition
for semiprime FPF rings (W. D. Burgess, *On nonsingular right FPF rings*, Comm. Algebra 12 (1984)
1729–1750, Thm 1.3; `FPFSemiprimeOre.exists_right_ore`, T_100737).

**Proof.**  `R` reduced and right FPF; `B`, `C` left ideals and `(B ∩ C) a = 0`.  Reduced rings
satisfy `x y = 0 ⟺ y x = 0`.

1. *Support idempotents*: every left ideal `N` has a central idempotent `u_N`
   with `u_N n = n` on `N` and `z u_N = 0` whenever `z N = 0`; so `N x = 0 ⟺ u_N x = 0`.
2. `a = (1 - u_B) a + u_B (1 - u_C) a + y` with `y = u_B u_C a`; the first two summands lie in
   `r(B)` and `r(C)`.  Suppose `y ≠ 0`.  Then `b y ≠ 0` for some `b ∈ B` and `c b y ≠ 0` for
   some `c ∈ C` (else `y = y u_B = 0`, resp. `b y = b y u_C = 0`).  Put `p = c b ∈ B`, `q = c ∈ C`.
3. `s_p = p + 1 - u_p` is a non-zero-divisor (`s_p x = 0` gives `p x = 0 = (1 - u_p) x`, so
   `x = u_p x = 0`); likewise `s_q`.  Left Ore (Burgess): `α s_q = β s_p` with `α` regular.
4. `w = α s_q u_p u_q = α u_p q = β p u_q ∈ R q ∩ R p ⊆ B ∩ C`, so `w a = 0`, whence
   `u_p u_q a = 0`; but then `p y = u_p u_q p y = p · u_B u_C (u_p u_q a) = 0`, a contradiction.

No classical quotient ring (`Q^l_cl` strongly regular) is formed: the
regular elements `s_p`, `s_q` and the Ore condition suffice.
-/

namespace ReducedFPF

variable {R : Type u} [Ring R]

/-- **Support idempotent.**  In a reduced left FPF ring every left ideal `N` has a central
idempotent `u` with `n u = n` on `N` and `z u = 0` on its right annihilator. -/
theorem exists_support [IsReduced R] (hFPF : P_79.{u}.left R) (N : Ideal R) :
    ∃ u : R, IsIdempotentElem u ∧ (∀ x, x * u = u * x) ∧ (∀ n ∈ N, n * u = n) ∧
      (∀ z, (∀ n ∈ N, n * z = 0) → z * u = 0) := by
  let T : TwoSidedIdeal R := TwoSidedIdeal.mk' {z | ∀ n ∈ N, n * z = 0}
    (fun n _ => mul_zero n)
    (fun hx hy n hn => by rw [mul_add, hx n hn, hy n hn, add_zero])
    (fun hx n hn => by rw [mul_neg, hx n hn, neg_zero])
    (fun {x y} hy n hn => by rw [← mul_assoc]; exact DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero (hy n hn) x)
    (fun {x y} hx n hn => by rw [← mul_assoc, hx n hn, zero_mul])
  have hT : ∀ z, z ∈ T ↔ ∀ n ∈ N, n * z = 0 := fun z => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z
  obtain ⟨u, hu, huc, hTu, hz⟩ := SPFPF.exists_central_idem (DartLean.FPFSameSideOre.P_11_of_isReduced ‹_›) hFPF T
  refine ⟨u, hu, huc, fun n hn => hz n fun t ht => ?_, fun z hzN => hTu z ((hT z).2 hzN)⟩
  exact ReducedAnn.mul_eq_zero_symm ((hT t).1 ht n hn)

end ReducedFPF

namespace ReducedFPFIN

open MulOpposite

variable {R : Type u} [Ring R]

/-- **Support idempotents for left ideals in a reduced right FPF ring.** -/
theorem exists_support [IsReduced R] (h79 : P_79.{u}.left Rᵐᵒᵖ) (B : Ideal R) :
    ∃ u : R, IsIdempotentElem u ∧ (∀ x, x * u = u * x) ∧ (∀ b ∈ B, u * b = b) ∧
      (∀ z, (∀ b ∈ B, z * b = 0) → z * u = 0) := by
  obtain ⟨u, hu, hc, hN, hz⟩ :=
    ReducedFPF.exists_support h79 (Submodule.span Rᵐᵒᵖ (op '' (B : Set R)))
  have hcen : ∀ x : R, x * unop u = unop u * x := fun x => by
    have := congrArg unop (hc (op x))
    simpa using this.symm
  refine ⟨unop u, by have := congrArg unop hu; rw [unop_mul] at this; exact this, hcen, fun b hb => ?_, fun z hzB => ?_⟩
  · have := congrArg unop (hN (op b) (Submodule.subset_span ⟨b, hb, rfl⟩))
    simpa using this
  · have hz' : op z * u = 0 := by
      refine hz (op z) fun n hn => ?_
      induction hn using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b, hb, rfl⟩ := hx
        rw [← op_mul, hzB b hb, op_zero]
      | zero => rw [zero_mul]
      | add x y _ _ hx hy => rw [add_mul, hx, hy, add_zero]
      | smul c x _ hx => rw [smul_eq_mul, mul_assoc, hx, mul_zero]
    have := congrArg unop hz'
    rw [unop_mul, unop_op, unop_zero] at this
    rw [hcen]; exact this

/-- **T_101017, engine** (left-handed IN from right FPF). -/
theorem P_106_left [IsReduced R] (h79 : P_79.{u}.left Rᵐᵒᵖ) : P_106.left R := by
  intro B C a
  refine ⟨fun ha => ?_, ?_⟩
  swap
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]
  have symm : ∀ {x y : R}, x * y = 0 → y * x = 0 := fun h => ReducedAnn.mul_eq_zero_symm h
  obtain ⟨uB, huB, hcB, hBu, hBz⟩ := exists_support h79 B
  obtain ⟨uC, huC, hcC, hCu, hCz⟩ := exists_support h79 C
  set y := uB * uC * a with hy
  have hy0 : y = 0 := by
    by_contra hy0
    have hyB : y * uB = y := by
      rw [hy, mul_assoc, hcB a, ← mul_assoc, mul_assoc uB uC uB, hcB uC, ← mul_assoc, huB.eq]
    have hyC : y * uC = y := by
      rw [hy, mul_assoc, hcC a, ← mul_assoc, mul_assoc uB uC uC, huC.eq]
    obtain ⟨b, hb, hby⟩ : ∃ b ∈ B, b * y ≠ 0 := by
      by_contra! h
      exact hy0 (by rw [← hyB, hBz y fun b hb => symm (h b hb)])
    obtain ⟨c, hc, hcby⟩ : ∃ c ∈ C, c * (b * y) ≠ 0 := by
      by_contra! h
      refine hby ?_
      rw [← hyC, ← mul_assoc, hCz _ fun c hc => symm (h c hc)]
    -- element supports for `p = c b` and `q = c`
    set p := c * b with hp
    obtain ⟨up, hup, hcp, hpu, hpz⟩ := exists_support h79 (Ideal.span {p})
    obtain ⟨uq, huq, hcq, hqu, hqz⟩ := exists_support h79 (Ideal.span {c})
    have hp1 : up * p = p := hpu p (Ideal.mem_span_singleton_self p)
    have hq1 : uq * c = c := hqu c (Ideal.mem_span_singleton_self c)
    have hpz' : ∀ z, z * p = 0 → z * up = 0 := fun z hz => hpz z fun x hx => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [← mul_assoc]; exact DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero hz r
    have hqz' : ∀ z, z * c = 0 → z * uq = 0 := fun z hz => hqz z fun x hx => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [← mul_assoc]; exact DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero hz r
    -- `p + 1 - u_p` is left-cancellable
    have reg : ∀ {p up : R}, IsIdempotentElem up → (∀ x, x * up = up * x) → up * p = p →
        (∀ z, z * p = 0 → z * up = 0) → ∀ x, (p + 1 - up) * x = 0 → x = 0 := by
      intro p up hu hc hp1 hz x hx
      have hpx : p * x = 0 := by
        have := congrArg (up * ·) hx
        rwa [mul_zero, ← mul_assoc, mul_sub, mul_add, mul_one, hp1, hu.eq,
          add_sub_cancel_right] at this
      have h1x : x = up * x := by
        have : (1 - up) * x = 0 := by
          rw [show (1 : R) - up = (p + 1 - up) - p by abel, sub_mul, hx, hpx, sub_zero]
        rw [sub_mul, one_mul, sub_eq_zero] at this
        exact this
      have := hz x (symm hpx)
      rw [hc x] at this
      rw [h1x, this]
    have hsu : ∀ {p up : R}, IsIdempotentElem up → (∀ x, x * up = up * x) → up * p = p →
        (p + 1 - up) * up = p := by
      intro p up hu hc hp1
      rw [sub_mul, add_mul, one_mul, hu.eq, add_sub_cancel_right, hc p, hp1]
    have hregp := reg hup hcp hp1 hpz'
    have hregq := reg huq hcq hq1 hqz'
    have hnzd : op (p + 1 - up) ∈ nonZeroDivisors Rᵐᵒᵖ := by
      refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have := congrArg unop hx
        rw [unop_mul, unop_op, unop_zero] at this
        exact unop_injective (hregp _ (symm this))
      · have := congrArg unop hx
        rw [unop_mul, unop_op, unop_zero] at this
        exact unop_injective (hregp _ this)
    obtain ⟨α', hα', β', hαβ⟩ := FPFSemiprimeOre.exists_right_ore (B := Rᵐᵒᵖ)
      (DartLean.FPFSameSideOre.P_11_of_isReduced (B := Rᵐᵒᵖ) inferInstance) h79 (op (c + 1 - uq)) (op (p + 1 - up)) hnzd
    set α := unop α'
    set β := unop β'
    have hrel : α * (c + 1 - uq) = β * (p + 1 - up) := by
      have := congrArg unop hαβ
      simpa using this
    have hαc : ∀ x, α * x = 0 → x = 0 := fun x hx => by
      have : op x * α' = 0 := by
        rw [show α' = op α from rfl, ← op_mul, hx, op_zero]
      exact op_injective ((mem_nonZeroDivisors_iff.mp hα').2 _ this)
    set w := α * (c + 1 - uq) * (up * uq) with hw
    have hwC : w ∈ C := by
      have : w = α * up * c := by
        rw [hw, hcq up, ← mul_assoc, mul_assoc α _ uq, hsu huq hcq hq1, mul_assoc, hcp c,
          ← mul_assoc]
      rw [this]; exact C.mul_mem_left _ hc
    have hwB : w ∈ B := by
      have : w = β * uq * p := by
        rw [hw, hrel, ← mul_assoc, mul_assoc β _ up, hsu hup hcp hp1, mul_assoc, hcq p,
          ← mul_assoc]
      rw [this]; exact B.mul_mem_left _ (B.mul_mem_left _ hb)
    have hwa := ha w ⟨hwB, hwC⟩
    have hpq : up * uq * a = 0 := by
      rw [hw, mul_assoc, mul_assoc] at hwa
      exact hregq _ (hαc _ hwa)
    have haz : a * (up * uq) = 0 := by
      rw [← mul_assoc, hcp a, mul_assoc, hcq a, ← mul_assoc]; exact hpq
    have hyz : y * (up * uq) = 0 := by rw [hy, mul_assoc, haz, mul_zero]
    have hpq1 : uq * p = p := by rw [hp, ← mul_assoc, hq1]
    have hpy : p * y * (up * uq) = p * y := by
      rw [← mul_assoc, hcp (p * y), ← mul_assoc, hp1, hcq (p * y), ← mul_assoc, hpq1]
    exact hcby (by rw [← mul_assoc, ← hp, ← hpy, mul_assoc, hyz, mul_zero])
  refine ⟨(1 - uB) * a, uB * (1 - uC) * a, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [← mul_assoc, mul_sub, mul_one, hcB, hBu x hx, sub_self, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, hcB, mul_assoc uB, mul_sub, mul_one, hcC, hCu x hx, sub_self,
      mul_zero, zero_mul]
  · have : a = (1 - uB) * a + uB * (1 - uC) * a + y := by rw [hy]; noncomm_ring
    rw [hy0, add_zero] at this
    exact this

end ReducedFPFIN

variable {R : Type u} [Ring R]

/-- **T_101017** (`0:10 ∧ 3:79 ⟹ 2:106`). -/
@[dart_ring_theorem]
theorem T_101017 : P_10 R ∧ P_79.{u}.right R → P_106.left R := fun ⟨h10, h79⟩ =>
  haveI : IsReduced R := h10
  ReducedFPFIN.P_106_left h79

/-- **T_101017, mirror** (`0:10 ∧ 2:79 ⟹ 3:106`). -/
theorem T_101017_right : P_10 R ∧ P_79.{u}.left R → P_106.right R := fun ⟨h10, h79⟩ =>
  haveI : IsReduced R := h10
  ReducedFPFIN.P_106_left (R := Rᵐᵒᵖ) (RingProperty.right_op_of_left R h79)

end DartLean
