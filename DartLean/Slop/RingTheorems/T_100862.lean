module

public import DartLean.RingProperties.P_35.Def
public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Regular.StablyFiniteLifting
public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.Duo.YuQuasiDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100862` — reversible ∧ essential left socle ⟹ stably finite

**Citation.**  None; no published source is known.

**Proof.**  Let `S = soc(_R R)` and `K = {y | y k = 0 for every minimal left ideal R k}`.

1. *`K S = 0` and `S K = 0`.*  `{s | K s = 0}` is a left ideal (for `y ∈ K`, `y c ∈ K` since
   `c k` is `0` or again generates a minimal left ideal) containing every minimal left ideal, so it
   contains `S`; reversibility turns `y s = 0` into `s y = 0`.
2. *`Mₙ(R/K)` is Dedekind finite, entrywise.*  For minimal `R k`, `l(k)` is a maximal left ideal
   (`R k` is simple) and two-sided (reversibility: `x k = 0 ⟹ k x b = 0 ⟹ x b k = 0`), so `R/l(k)`
   is a division ring, hence stably finite.  For `A B = 1` in `Mₙ(R)`, reducing mod `l(k)` gives
   `B A ≡ 1`, so every entry of `f = 1 - B A` lies in every `l(k)`, i.e. in `K`.
3. *`f = 0`.*  `f` is idempotent.  If row `i` of `f` is nonzero, the essential socle gives `r` with
   `w = r · fᵢ` nonzero and all entries in `S` (one coordinate at a time).  Then `w = w f`
   (as `fᵢ = fᵢ f`), while `(w f)ⱼ = ∑ₗ wₗ fₗⱼ ∈ S K = 0`.  So `B A = 1`.
-/

namespace ReversibleSocle

open ContKasch

variable {R : Type u} [Ring R]

/-- `K`: the elements killing every minimal left ideal. -/
def KillsMin (y : R) : Prop := ∀ k : R, IsMinElt k → y * k = 0

/-- `K · soc(_R R) = 0`. -/
theorem mul_eq_zero_of_mem_socle {y s : R} (hy : KillsMin y) (hs : s ∈ Ring.socle R) :
    y * s = 0 := by
  let A : Ideal R :=
    { carrier := {s | ∀ y : R, KillsMin y → y * s = 0}
      add_mem' := fun {a b} ha hb y hy => by rw [mul_add, ha y hy, hb y hy, add_zero]
      zero_mem' := fun y _ => mul_zero y
      smul_mem' := fun c s hs y hy => by
        rw [smul_eq_mul, ← mul_assoc]
        refine hs _ fun k hk => ?_
        by_cases h0 : c * k = 0
        · rw [mul_assoc, h0, mul_zero]
        · rw [mul_assoc]; exact hy _ (hk.mul_left h0) }
  have hle : Ring.socle R ≤ A := by
    rw [Ring.socle_def]
    refine sSup_le fun p hp x hx y hy => ?_
    by_cases hx0 : x = 0
    · rw [hx0, mul_zero]
    · exact hy x (isMinElt_of_isAtom (isSimpleModule_iff_isAtom.mp hp) hx hx0)
  exact hle hs y hy

variable (h35 : ∀ a b : R, a * b = 0 → b * a = 0)
include h35

theorem isTwoSided_lAnn (k : R) : (DartLean.YuQD.lann k).IsTwoSided :=
  ⟨fun b hx => by
    rw [DartLean.YuQD.mem_lann] at hx ⊢
    exact h35 _ _ (by rw [← mul_assoc, h35 _ _ hx, zero_mul])⟩

omit h35 in
theorem isMaximal_lAnn {k : R} (hk : IsMinElt k) : (DartLean.YuQD.lann k).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h => hk.1 (by simpa using DartLean.YuQD.mem_lann.mp h), ?_⟩
  intro J x hle hx hxJ
  obtain ⟨u, hu⟩ := hk.2 x (fun h => hx (DartLean.YuQD.mem_lann.mpr h))
  have h1 : 1 - u * x ∈ DartLean.YuQD.lann k := DartLean.YuQD.mem_lann.mpr (by rw [sub_mul, one_mul, mul_assoc, hu, sub_self])
  have := J.add_mem (hle h1) (J.mul_mem_left u hxJ)
  rwa [sub_add_cancel] at this

/-- **Step 2**: for `A B = 1` in `Mₙ(R)`, every entry of `B A - 1` kills every minimal left
ideal. -/
theorem killsMin_entry {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = 1) (i j : Fin n) :
    KillsMin ((B * A - 1) i j) := by
  intro k hk
  have := isTwoSided_lAnn h35 k
  have hdiv := isDivisionRing_quotient_of_isMaximal (DartLean.YuQD.lann k) (isMaximal_lAnn hk)
  have := isStablyFiniteRing_of_isDivisionRing hdiv
  let f := (Ideal.Quotient.mk (DartLean.YuQD.lann k)).mapMatrix (m := Fin n)
  have h1 : f A * f B = 1 := by rw [← map_mul, hAB, map_one]
  have h2 : f (B * A - 1) = 0 := by
    rw [map_sub, map_mul, map_one, mul_eq_one_comm.mp h1, sub_self]
  have h3 := congrFun (congrFun h2 i) j
  simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at h3
  exact DartLean.YuQD.mem_lann.mp (Ideal.Quotient.eq_zero_iff_mem.mp h3)

omit h35 in
/-- `soc(_R R)ⁿ` is essential in `Rⁿ`: a nonzero row `v` has a nonzero multiple `r v` with all
entries in the socle. -/
theorem exists_mul_mem_socle (hsoc : IsEssential (Ring.socle R)) {n : ℕ} {v : Fin n → R}
    (hv : v ≠ 0) : ∃ r : R, (∃ j, r * v j ≠ 0) ∧ ∀ j, r * v j ∈ Ring.socle R := by
  have key : ∀ m : ℕ, ∃ r : R, (∃ j, r * v j ≠ 0) ∧
      ∀ j : Fin n, (j : ℕ) < m → r * v j ∈ Ring.socle R := by
    intro m
    induction m with
    | zero =>
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      exact ⟨1, ⟨j, by rwa [one_mul]⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨r, hr0, hrS⟩ := ih
      by_cases hm : m < n
      · by_cases hin : r * v ⟨m, hm⟩ ∈ Ring.socle R
        · refine ⟨r, hr0, fun j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact hrS j hj
          · have : j = ⟨m, hm⟩ := Fin.ext hj
            rw [this]; exact hin
        · have hx0 : r * v ⟨m, hm⟩ ≠ 0 := fun h => hin (h ▸ (Ring.socle R).zero_mem)
          have hne := hsoc (Ideal.span {r * v ⟨m, hm⟩})
            (fun h => hx0 (Ideal.span_singleton_eq_bot.mp h))
          obtain ⟨z, ⟨hzS, hz⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
          obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hz
          refine ⟨t * r, ⟨⟨m, hm⟩, by rwa [mul_assoc]⟩, fun j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · rw [mul_assoc]; exact (Ring.socle R).mul_mem_left t (hrS j hj)
          · have : j = ⟨m, hm⟩ := Fin.ext hj
            rw [this, mul_assoc]; exact hzS
      · exact ⟨r, hr0, fun j _ => hrS j (by omega)⟩
  obtain ⟨r, hr0, hrS⟩ := key n
  exact ⟨r, hr0, fun j => hrS j j.isLt⟩

/-- **Reversible ∧ essential left socle ⟹ stably finite.** -/
theorem isStablyFiniteRing (hsoc : IsEssential (Ring.socle R)) : IsStablyFiniteRing R := by
  refine ⟨fun n => ⟨fun {A B} hAB => ?_⟩⟩
  set f := 1 - B * A with hfdef
  have hK : ∀ i j, KillsMin (f i j) := fun i j => by
    have h := killsMin_entry h35 hAB i j
    intro k hk
    have : f i j = -((B * A - 1) i j) := by
      rw [hfdef, ← neg_sub, Matrix.neg_apply]
    rw [this, neg_mul, h k hk, neg_zero]
  have hff : f * f = f := by
    rw [hfdef, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, mul_assoc B, ← mul_assoc A,
      hAB, one_mul]
    abel
  suffices hf0 : f = 0 by rw [hfdef, sub_eq_zero] at hf0; exact hf0.symm
  by_contra hf0
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (funext h)
  obtain ⟨r, ⟨j, hj⟩, hrS⟩ := exists_mul_mem_socle hsoc hi
  apply hj
  have hrow : f i j = ∑ l, f i l * f l j := by
    conv_lhs => rw [← hff]
    rw [Matrix.mul_apply]
  rw [hrow, Finset.mul_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← mul_assoc]
  exact h35 _ _ (mul_eq_zero_of_mem_socle (hK l j) (hrS l))

end ReversibleSocle

variable {R : Type u} [Ring R]

/-- **T_100862** (`LOG.yaml`, DaRT side codes `0:35 ∧ 2:101 ⟹ 0:42`): *reversible ∧ essential left
socle ⟹ stably finite*. -/
@[dart_ring_theorem]
theorem T_100862 : P_35 R ∧ P_101.left R → P_42 R := fun ⟨h35, hsoc⟩ =>
  ReversibleSocle.isStablyFiniteRing h35 hsoc

/-- The mirror of `T_100862`: *reversible ∧ essential right socle ⟹ stably finite* (`T_100862` for
`Rᵐᵒᵖ`; `P_35` and `P_42` are left–right symmetric). -/
theorem T_100862_right : P_35 R ∧ P_101.right R → P_42 R := fun ⟨h35, hsoc⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_42).mpr
    (T_100862 (R := Rᵐᵒᵖ) ⟨P_35.symmetric h35, hsoc⟩)

end DartLean
