module

public import DartLean.Slop.Socle.ReversibleSocleMirror
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.RingProperties.P_35.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100915` — reversible ∧ essential right socle ∧ right ACC on annihilators ⟹ essential left socle

**Citation.**  None; no published source is known.

**Proof.**  By Lemma Rev (`RevSocle.isMinElt_of_isRMinElt`), in a reversible ring every `z` with
`zR` a minimal right ideal also has `Rz` a minimal left ideal.  Suppose `x ≠ 0` and no `a x`
generates a minimal left ideal.  Given `z = b x ≠ 0`, the essential right socle gives `r` with
`s = z r` generating a minimal right ideal; `M = l(s) = r(s)` is two-sided with `R/M` a division
ring.
* If `M z = 0`, then `r(z) ⊇ M` and every `t ∉ M` has `tu - 1 ∈ M`, so `ztu = z`: `zR` is
  minimal, so `Rz = R b x` is minimal by Lemma Rev — excluded.
* So some `y ∈ M` has `z' = y z ≠ 0`.  Then `r(z) ⊆ r(z')`, and `r ∈ r(z') ∖ r(z)`
  (`z' r = y s = 0 ≠ s = z r`).
Iterating from `z₀ = x` gives a strictly ascending chain `r(z₀) ⊊ r(z₁) ⊊ ⋯` of right
annihilators, contradicting ACC on right annihilators (`P_89.right`).  Only annihilators of single
elements are used. -/

namespace RevSocle

open ContKasch

variable {R : Type u} [Ring R]

/-- **T_100915 (elementwise)**: reversible ∧ essential right socle ∧ ACC on right annihilators ⟹
essential left socle. -/
theorem P_101_left_of_P_35 (h35 : P_35 R) (hR : P_101.right R) (hacc : P_89.right R) :
    P_101.left R := by
  rw [P_101_left_iff]
  intro x hx
  by_contra hno
  push Not at hno
  -- One step of the chain.
  have step : ∀ b : R, b * x ≠ 0 → ∃ c : R, c * x ≠ 0 ∧ (∀ r, b * x * r = 0 → c * x * r = 0) ∧
      ∃ r, b * x * r ≠ 0 ∧ c * x * r = 0 := by
    intro b hz
    obtain ⟨r, hs⟩ := (P_101_right_iff.mp hR) _ hz
    by_cases hM : ∃ y, y * (b * x * r) = 0 ∧ y * (b * x) ≠ 0
    · obtain ⟨y, hys, hyz⟩ := hM
      refine ⟨y * b, by rwa [mul_assoc], fun r' hr' => ?_, r, hs.1, ?_⟩
      · rw [mul_assoc y, mul_assoc y, hr', mul_zero]
      · simpa [mul_assoc] using hys
    · push Not at hM
      exfalso
      refine hno b (isMinElt_of_isRMinElt h35 ⟨hz, fun t ht => ?_⟩)
      have hts : t * (b * x * r) ≠ 0 := fun h => ht (h35 _ _ (hM t h))
      obtain ⟨u, hu⟩ := hs.2 t (fun h => hts (h35 _ _ h))
      have h1 : (t * u - 1) * (b * x * r) = 0 :=
        h35 _ _ (by rw [mul_sub, mul_one, ← mul_assoc, hu, sub_self])
      have h2 := h35 _ _ (hM _ h1)
      rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at h2
      exact ⟨u, h2⟩
  choose c hc0 hcmono r hr hcr using step
  let g : ℕ → {b : R // b * x ≠ 0} := fun n =>
    Nat.rec ⟨1, by rwa [one_mul]⟩ (fun _ b => ⟨c b.val b.property, hc0 b.val b.property⟩) n
  have hg : ∀ n, (g (n + 1)).val = c (g n).val (g n).property := fun _ => rfl
  let f : ℕ → Set Rᵐᵒᵖ := fun n => {a | a * MulOpposite.op ((g n).val * x) = 0}
  have hop : ∀ (z : R) (a : Rᵐᵒᵖ), a * MulOpposite.op z = 0 ↔ z * a.unop = 0 := fun z a => by
    constructor
    · intro h; simpa using congrArg MulOpposite.unop h
    · intro h; apply MulOpposite.unop_injective; simpa using h
  obtain ⟨n, hn⟩ := hacc f (fun n => ⟨{MulOpposite.op ((g n).val * x)}, by ext; simp [f]⟩)
    (fun n a ha => by
      replace ha := (hop _ _).mp ha
      change a * MulOpposite.op ((g (n + 1)).val * x) = 0
      refine (hop _ _).mpr ?_
      rw [hg]
      exact hcmono _ _ _ ha)
  have h1 : MulOpposite.op (r (g n).val (g n).property) ∈ f (n + 1) := by
    change _ * MulOpposite.op ((g (n + 1)).val * x) = 0
    refine (hop _ _).mpr ?_
    rw [hg]; exact hcr _ _
  exact hr _ _ ((hop _ _).mp (hn h1))

end RevSocle

variable {R : Type u} [Ring R]

/-- **T_100915** (`LOG.yaml`, DaRT side codes `0:35 ∧ 3:101 ∧ 3:89 ⟹ 2:101`): *reversible ∧
essential right socle ∧ ACC on right annihilators ⟹ essential left socle*. -/
@[dart_ring_theorem]
theorem T_100915 : P_35 R ∧ P_101.right R ∧ P_89.right R → P_101.left R :=
  fun ⟨h35, hR, hacc⟩ => RevSocle.P_101_left_of_P_35 h35 hR hacc

/-- The mirror of `T_100915`: *reversible ∧ essential left socle ∧ ACC on left annihilators ⟹
essential right socle* (`T_100915` for `Rᵐᵒᵖ`; `P_35` is left–right symmetric). -/
theorem T_100915_mirror : P_35 R ∧ P_101.left R ∧ P_89.left R → P_101.right R :=
  fun ⟨h35, hL, hacc⟩ =>
    (RingProperty.right_iff_left_op R).mpr
      (T_100915 (R := Rᵐᵒᵖ) ⟨P_35.symmetric h35, (RingProperty.left_iff_right_op R).mp hL,
        (RingProperty.left_iff_right_op R).mp hacc⟩)

end DartLean
