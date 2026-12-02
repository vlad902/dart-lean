module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Socle.VRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_101471` — directly irreducible ∧ left V ∧ right ACC on principal ideals ⟹ simple

**Proof** (no published source for the principal-ideal version is known; the annihilator-ACC
version is Hansen, Theorem 1, see `T_101161`).  Let `I` be a two-sided ideal.
1. *Left s-unital.*  Over a left V ring every `a ∈ I` satisfies `a = u a` with `u ∈ I`
   (`exists_mem_mul_self_of_vRing`, Michler–Villamayor Cor. 2.2).  Two elements `a, b` are fixed
   together by `u = u₁ + u₂ - u₂ u₁` (`1 - u = (1 - u₂)(1 - u₁)`), with `u₁ a = a` and `u₂` fixing
   `b - u₁ b`.
2. *Idempotent fixers.*  Start from `e₀ ∈ I` fixing `a, b` and choose `eₙ₊₁ ∈ I` with
   `eₙ₊₁ eₙ = eₙ`.  All `eₙ` fix `a, b`, and `e₀R ⊆ e₁R ⊆ ⋯`.  By right principal ACC some
   `eₙ₊₁ = eₙ t`, whence `eₙ₊₁² = eₙ₊₁ eₙ t = eₙ t = eₙ₊₁`.
3. *A left identity of `I`.*  By right principal ACC choose an idempotent `e ∈ I` with `eR` maximal.
   For `x ∈ I` take an idempotent `f ∈ I` fixing `e, x`; then `eR ⊆ fR`, so `f ∈ eR` and
   `e x = e f x = f x = x`.
4. *`e` is central.*  `r e ∈ I` gives `r e = e r e`.  For `y = e r - e r e` this gives `y s y = 0`
   for every `s`, and a left V ring is semiprime (apply step 1 to the ideal
   `{u | ∀ s, u s y = 0}`), so `e r = e r e = r e`.
5. Directly irreducible: `e = 0` gives `I = 0`, `e = 1` gives `I = R`.

`Nontrivial R` is added (DaRT assumes nontrivial rings; the zero ring satisfies the three
hypotheses but is not simple). -/

namespace T101471

variable {R : Type u} [Ring R]

/-- Over a left V ring every two-sided ideal is left s-unital, elementwise. -/
theorem exists_fix (hV : P_75.left R) (I : TwoSidedIdeal R) {a : R} (ha : a ∈ I) :
    ∃ u ∈ I, u * a = a := by
  obtain ⟨u, hu, h⟩ := exists_mem_mul_self_of_vRing (R := R) hV (I := I.asIdeal)
    (fun x hx r => by
      rw [TwoSidedIdeal.mem_asIdeal] at hx ⊢; exact I.mul_mem_right x r hx)
    (by rwa [TwoSidedIdeal.mem_asIdeal])
  exact ⟨u, by rwa [TwoSidedIdeal.mem_asIdeal] at hu, h.symm⟩

/-- Over a left V ring, two elements of a two-sided ideal have a common left fixer in it. -/
theorem exists_fix_two (hV : P_75.left R) (I : TwoSidedIdeal R) {a b : R} (ha : a ∈ I)
    (hb : b ∈ I) : ∃ u ∈ I, u * a = a ∧ u * b = b := by
  obtain ⟨u₁, hu₁, h₁⟩ := exists_fix hV I ha
  obtain ⟨u₂, hu₂, h₂⟩ := exists_fix hV I (I.sub_mem hb (I.mul_mem_left u₁ b hb))
  refine ⟨u₁ + u₂ - u₂ * u₁, I.sub_mem (I.add_mem hu₁ hu₂) (I.mul_mem_left _ _ hu₁), ?_, ?_⟩
  · calc (u₁ + u₂ - u₂ * u₁) * a = u₁ * a + u₂ * a - u₂ * (u₁ * a) := by noncomm_ring
      _ = a := by rw [h₁]; abel
  · have h₂' : u₂ * b - u₂ * (u₁ * b) = b - u₁ * b := by rw [← mul_sub]; exact h₂
    calc (u₁ + u₂ - u₂ * u₁) * b = u₁ * b + (u₂ * b - u₂ * (u₁ * b)) := by noncomm_ring
      _ = b := by rw [h₂']; abel

/-- The principal right ideal `aR`, as a principal (left) ideal of `Rᵐᵒᵖ`. -/
def rPrin (a : R) : {J : Ideal Rᵐᵒᵖ // J.IsPrincipal} :=
  ⟨Ideal.span {MulOpposite.op a}, ⟨⟨_, rfl⟩⟩⟩

theorem rPrin_le_iff {a b : R} : rPrin a ≤ rPrin b ↔ ∃ c, a = b * c := by
  change Ideal.span {MulOpposite.op a} ≤ Ideal.span {MulOpposite.op b} ↔ _
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.unop, by simpa using (congrArg MulOpposite.unop hc).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨MulOpposite.op c, by simp⟩

/-- Over a left V ring with right principal ACC, two elements of a two-sided ideal have a common
idempotent left fixer in it. -/
theorem exists_idem_fix (hV : P_75.left R) (hA : P_88.right R) (I : TwoSidedIdeal R) {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) : ∃ f ∈ I, IsIdempotentElem f ∧ f * a = a ∧ f * b = b := by
  obtain ⟨u₀, hu₀, h0a, h0b⟩ := exists_fix_two hV I ha hb
  choose nx hnx hnxeq using fun x : {x // x ∈ I} => exists_fix hV I x.property
  let seq : ℕ → {x // x ∈ I} := fun n => Nat.rec ⟨u₀, hu₀⟩ (fun _ x => ⟨nx x, hnx x⟩) n
  let e : ℕ → R := fun n => (seq n).val
  have hstep : ∀ n, e (n + 1) * e n = e n := fun n => hnxeq (seq n)
  have hfix : ∀ n, e n * a = a ∧ e n * b = b := by
    intro n
    induction n with
    | zero => exact ⟨h0a, h0b⟩
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · calc e (n + 1) * a = e (n + 1) * (e n * a) := by rw [ih.1]
          _ = a := by rw [← mul_assoc, hstep, ih.1]
      · calc e (n + 1) * b = e (n + 1) * (e n * b) := by rw [ih.2]
          _ = b := by rw [← mul_assoc, hstep, ih.2]
  have hmono : Monotone fun n => rPrin (e n) :=
    monotone_nat_of_le_succ fun n => rPrin_le_iff.mpr ⟨e n, (hstep n).symm⟩
  obtain ⟨n, hn⟩ := (wellFoundedGT_iff_monotone_chain_condition.mp hA) ⟨_, hmono⟩
  obtain ⟨c, hc⟩ := rPrin_le_iff.mp (hn (n + 1) (Nat.le_succ n)).ge
  refine ⟨e (n + 1), (seq (n + 1)).property, ?_, (hfix (n + 1)).1, (hfix (n + 1)).2⟩
  calc e (n + 1) * e (n + 1) = e (n + 1) * (e n * c) := by rw [← hc]
    _ = e (n + 1) := by rw [← mul_assoc, hstep, hc]

/-- Over a left V ring with right principal ACC, every two-sided ideal has an idempotent left
identity. -/
theorem exists_idem_leftUnit (hV : P_75.left R) (hA : P_88.right R) (I : TwoSidedIdeal R) :
    ∃ e ∈ I, IsIdempotentElem e ∧ ∀ x ∈ I, e * x = x := by
  let S : Set {J : Ideal Rᵐᵒᵖ // J.IsPrincipal} :=
    {J | ∃ f ∈ I, IsIdempotentElem f ∧ J = rPrin f}
  have hS : S.Nonempty := ⟨rPrin 0, 0, I.zero_mem, IsIdempotentElem.zero, rfl⟩
  obtain ⟨J, ⟨e, heI, he, rfl⟩, hmax⟩ := hA.has_min S hS
  refine ⟨e, heI, he, fun x hx => ?_⟩
  obtain ⟨f, hfI, hf, hfe, hfx⟩ := exists_idem_fix hV hA I heI hx
  have hle : rPrin e ≤ rPrin f := rPrin_le_iff.mpr ⟨e, hfe.symm⟩
  have hge : rPrin f ≤ rPrin e := by
    by_contra hne
    exact hmax (rPrin f) ⟨f, hfI, hf, rfl⟩ (lt_of_le_not_ge hle hne)
  obtain ⟨c, hc⟩ := rPrin_le_iff.mp hge
  calc e * x = e * f * x := by rw [mul_assoc, hfx]
    _ = x := by rw [hc, ← mul_assoc, he.eq, ← hc, hfx]

/-- A left V ring is semiprime, in the form `yRy = 0 ⟹ y = 0`. -/
theorem eq_zero_of_mul_mul_self (hV : P_75.left R) {y : R} (hy : ∀ s, y * s * y = 0) :
    y = 0 := by
  let T : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {u | ∀ s, u * s * y = 0}
    (fun s => by simp)
    (fun {u v} hu hv s => by simp [add_mul, hu s, hv s])
    (fun {u} hu s => by simp [neg_mul, hu s])
    (fun {r u} hu s => by rw [mul_assoc r, mul_assoc r, hu s, mul_zero])
    (fun {u r} hu s => by rw [mul_assoc u, hu (r * s)])
  obtain ⟨u, hu, h⟩ := exists_fix hV T (a := y) ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr hy)
  have hu' := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hu 1
  rw [mul_one] at hu'
  rw [← h, hu']

end T101471

variable {R : Type u} [Ring R]

open T101471 in
/-- **T_101471** (DaRT side codes `0:38 ∧ 2:75 ∧ 3:88 ⟹ 0:3`): a directly irreducible left V ring
with ACC on principal right ideals is simple. -/
@[dart_ring_theorem]
theorem T_101471 [Nontrivial R] : P_38 R ∧ P_75.left R ∧ P_88.right R → P_3 R := by
  rintro ⟨hdi, hV, hA⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  obtain ⟨e, heI, he, hfix⟩ := exists_idem_leftUnit hV hA I
  have hee : ∀ X, e * (e * X) = e * X := fun X => by rw [← mul_assoc, he.eq]
  have h1 : ∀ r, r * e = e * r * e := fun r => by
    rw [mul_assoc, hfix (r * e) (I.mul_mem_left r e heI)]
  have h2 : ∀ r, e * r = e * r * e := fun r => by
    have key : ∀ s, (e * r - e * r * e) * s * e = 0 := fun s => by
      rw [mul_assoc _ s e, h1 s]
      simp only [sub_mul, mul_assoc, hee, sub_self]
    have hy : ∀ s, (e * r - e * r * e) * s * (e * r - e * r * e) = 0 := fun s => by
      calc (e * r - e * r * e) * s * (e * r - e * r * e)
          = (e * r - e * r * e) * s * e * (r - r * e) := by noncomm_ring
        _ = 0 := by rw [key, zero_mul]
    exact sub_eq_zero.mp (eq_zero_of_mul_mul_self hV hy)
  have hc : ∀ r, e * r = r * e := fun r => by rw [h2 r, ← h1 r]
  rcases hdi e he hc with rfl | rfl
  · left
    exact eq_bot_iff.mpr fun x hx => by
      rw [TwoSidedIdeal.mem_bot]; simpa using (hfix x hx).symm
  · right
    exact eq_top_iff.mpr fun x _ => by simpa using I.mul_mem_left x 1 heI

/-- The side-swapped mirror of `T_101471`. -/
theorem T_101471_right [Nontrivial R] : P_38 R ∧ P_75.right R ∧ P_88.left R → P_3 R := by
  rintro ⟨hdi, hV, hA⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_3).mpr
    (T_101471 ⟨(SymmetricRingProperty.symmetric_iff' R P_38).mp hdi, hV,
      (RingProperty.left_iff_right_op R).mp hA⟩)

end DartLean
