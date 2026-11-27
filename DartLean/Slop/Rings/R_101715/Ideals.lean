module

public import DartLean.Slop.Rings.R_101715.Union
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

/-! # R_101715: the two-sided ideals of the tower `R = ⋃ Rₙ`

For a `StepData` `S` (so every `Bₙ` is a simple domain and `yₙ ≠ 0`):

* **Blair–Tsutsui step** (`layerElt_mem_of_ne_bot`): every nonzero two-sided ideal `J` of
  `Rₙ₊₁ = Rₙ ⊕ Bₙ yₙ` contains the whole layer `Iₙ = Bₙ yₙ`. Proof: for `0 ≠ x ∈ J` (viewed in
  `Bₙ` as `x'`), the set `K = {z ∈ Bₙ | ∀ a c, (a z c) yₙ ∈ J}` is a two-sided ideal of `Bₙ`
  containing `yₙ x' ≠ 0` (as `(a yₙ x' c) yₙ = (a yₙ) · x · (c yₙ)`), hence `K = Bₙ`, so `1 ∈ K`.
* **Classification** (`eq_bot_or_eq_top_or_eq_P`): every two-sided ideal of `R` is `⊥`, `⊤` or
  some `Pⱼ`. A nonzero `T` contains some `P_N` (`exists_P_le_of_ne_bot`); for the least such `j`,
  either `T = Pⱼ`, or `T` contains a nonzero `r ∈ Rⱼ`, which is a unit if `j = 0` and otherwise
  forces `I_{j-1} ⊆ T` by the Blair–Tsutsui step, so `P_{j-1} ⊆ T`, contradicting minimality.
* Corollary: the two-sided ideals of `R` form a chain (`twoSidedIdeal_le_total`).

Lean index convention as in `Union.lean`: the description indexes from 1, so Lean `P S j` is
`Pⱼ₊₁` there.
-/

namespace DartLean

namespace R_101715

namespace StepData

variable (S : StepData) (D : DivRing0)

instance instIsSimpleRingB : IsSimpleRing (S.B D) := S.isSimpleRing D

end StepData

namespace Tower

variable (S : StepData)

/-! ### Layer arithmetic inside a stage -/

@[simp]
theorem layerElt_zero (n : ℕ) : layerElt S n 0 = 0 := (layerHom S n).map_zero

theorem layerElt_add (n : ℕ) (b b' : B S n) :
    layerElt S n (b + b') = layerElt S n b + layerElt S n b' := (layerHom S n).map_add b b'

theorem layerElt_neg (n : ℕ) (b : B S n) : layerElt S n (-b) = -layerElt S n b :=
  (layerHom S n).map_neg b

@[simp]
theorem layerR_zero (n : ℕ) : layerR S n 0 = 0 := (layerRHom S n).map_zero

theorem layerR_add (n : ℕ) (b b' : B S n) : layerR S n (b + b') = layerR S n b + layerR S n b' :=
  (layerRHom S n).map_add b b'

theorem layerR_ne_zero {n : ℕ} {b : B S n} (hb : b ≠ 0) : layerR S n b ≠ 0 := by
  rw [← layerR_zero S n]
  exact (layerR_injective S (S.y_ne_zero _)).ne hb

/-- `layerElt b` viewed in `Bₙ` is `b yₙ`. -/
theorem extEquiv_symm_layerElt (n : ℕ) (b : B S n) :
    ((extEquiv S n).symm (layerElt S n b) : B S n) = b * y S n :=
  toFrac_injective S n (coe_extEquiv_symm S n _)

/-- `Rstep r` viewed in `Bₙ` is `ι r`. -/
theorem extEquiv_symm_Rstep (n : ℕ) (r : Rstage S n) :
    ((extEquiv S n).symm (Rstep S n r) : B S n) = ι S n r :=
  toFrac_injective S n (coe_extEquiv_symm S n _)

theorem extEquiv_symm_ne_zero {n : ℕ} {x : Rstage S (n + 1)} (hx : x ≠ 0) :
    ((extEquiv S n).symm x : B S n) ≠ 0 := by
  intro h
  apply hx
  have : (extEquiv S n).symm x = 0 := Subtype.ext h
  simpa using this

/-- `(a yₙ) · x · (c yₙ) = (a yₙ x c) yₙ`, with `x ∈ Rₙ₊₁` viewed in `Bₙ`. -/
theorem layerElt_mul_mul_layerElt (n : ℕ) (a c : B S n) (x : Rstage S (n + 1)) :
    layerElt S n a * x * layerElt S n c =
      layerElt S n (a * y S n * ((extEquiv S n).symm x : B S n) * c) := by
  apply Subtype.ext
  simp only [Subring.coe_mul, coe_layerElt]
  rw [← coe_extEquiv_symm S n x]
  simp only [← map_mul, mul_assoc]

/-- `(a yₙ)(c yₙ) = (a yₙ c) yₙ`. -/
theorem layerElt_mul_layerElt (n : ℕ) (a c : B S n) :
    layerElt S n a * layerElt S n c = layerElt S n (a * y S n * c) := by
  rw [mul_layerElt, extEquiv_symm_layerElt]

/-- `r · (b yₙ) = (ι r · b) yₙ` for `r ∈ Rₙ`. -/
theorem Rstep_mul_layerElt (n : ℕ) (r : Rstage S n) (b : B S n) :
    Rstep S n r * layerElt S n b = layerElt S n (ι S n r * b) := by
  rw [mul_layerElt, extEquiv_symm_Rstep]

/-- `r · (b yₙ) = (ι r · b) yₙ` inside `R`. -/
theorem ofStage_mul_layerR (n : ℕ) (r : Rstage S n) (b : B S n) :
    ofStage S n r * layerR S n b = layerR S n (ι S n r * b) := by
  rw [layerR, layerR, ← ofStage_Rstep S n r, ← map_mul, Rstep_mul_layerElt]

/-- `(a yₙ)(c yₙ) = (a yₙ c) yₙ` inside `R`. -/
theorem layerR_mul_layerR (n : ℕ) (a c : B S n) :
    layerR S n a * layerR S n c = layerR S n (a * y S n * c) := by
  rw [layerR, layerR, layerR, ← map_mul, layerElt_mul_layerElt]

/-! ### The Blair–Tsutsui step -/

theorem exists_mem_ne_zero_of_ne_bot {A : Type*} [Ring A] {J : TwoSidedIdeal A} (hJ : J ≠ ⊥) :
    ∃ x ∈ J, x ≠ 0 := by
  by_contra h
  push Not at h
  exact hJ (TwoSidedIdeal.ext fun x => ⟨fun hx => (TwoSidedIdeal.mem_bot _).2 (h x hx),
    fun hx => ((TwoSidedIdeal.mem_bot _).1 hx).symm ▸ J.zero_mem⟩)

/-- **Blair–Tsutsui step.** Every nonzero two-sided ideal of `Rₙ₊₁ = Rₙ ⊕ Bₙ yₙ` contains the
layer `Iₙ = Bₙ yₙ`. -/
theorem layerElt_mem_of_ne_bot {n : ℕ} {J : TwoSidedIdeal (Rstage S (n + 1))} (hJ : J ≠ ⊥)
    (b : B S n) : layerElt S n b ∈ J := by
  obtain ⟨x, hxJ, hx0⟩ := exists_mem_ne_zero_of_ne_bot hJ
  set x' := ((extEquiv S n).symm x : B S n)
  have hx' : x' ≠ 0 := extEquiv_symm_ne_zero S hx0
  let K : TwoSidedIdeal (B S n) := TwoSidedIdeal.mk'
    {z | ∀ a c : B S n, layerElt S n (a * z * c) ∈ J}
    (fun a c => by simp)
    (fun {z w} hz hw a c => by
      rw [mul_add, add_mul, layerElt_add]
      exact J.add_mem (hz a c) (hw a c))
    (fun {z} hz a c => by
      rw [mul_neg, neg_mul, layerElt_neg]
      exact J.neg_mem (hz a c))
    (fun {w z} hz a c => by
      rw [← mul_assoc]
      exact hz _ _)
    (fun {z w} hz a c => by simpa only [mul_assoc] using hz a (w * c))
  have hmem : ∀ z, z ∈ K ↔ ∀ a c : B S n, layerElt S n (a * z * c) ∈ J := fun z =>
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z
  have hyx : y S n * x' ∈ K := by
    refine (hmem _).2 fun a c => ?_
    rw [← mul_assoc, ← layerElt_mul_mul_layerElt]
    exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hxJ)
  have hK : K = ⊤ := by
    refine (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left fun h => ?_
    have : y S n * x' ∈ (⊥ : TwoSidedIdeal (B S n)) := h ▸ hyx
    exact mul_ne_zero (S.y_ne_zero _) hx' ((TwoSidedIdeal.mem_bot _).1 this)
  have h1 : (1 : B S n) ∈ K := hK ▸ TwoSidedIdeal.mem_top _
  simpa using (hmem 1).1 h1 b 1

/-! ### Two-sided ideals of `R` -/

/-- If a two-sided ideal `T` of `R` contains a nonzero element of `Rₙ₊₁`, it contains `Iₙ`. -/
theorem layerR_mem_of_ofStage_mem {T : TwoSidedIdeal (R S)} {n : ℕ} {r : Rstage S (n + 1)}
    (hr : r ≠ 0) (hrT : ofStage S (n + 1) r ∈ T) (b : B S n) : layerR S n b ∈ T := by
  have hJ : TwoSidedIdeal.comap (ofStage S (n + 1)) T ≠ ⊥ := by
    intro h
    have : r ∈ TwoSidedIdeal.comap (ofStage S (n + 1)) T := TwoSidedIdeal.mem_comap _ |>.2 hrT
    rw [h, TwoSidedIdeal.mem_bot] at this
    exact hr this
  exact (TwoSidedIdeal.mem_comap _).1 (layerElt_mem_of_ne_bot S hJ b)

/-- If a two-sided ideal `T` of `R` contains a nonzero element of `R_N`, it contains every layer
`Iₘ` with `m ≥ N`. -/
theorem layerR_mem_of_mem_Rsub {T : TwoSidedIdeal (R S)} {x : R S} (hxT : x ∈ T) (hx0 : x ≠ 0)
    {N : ℕ} (hxN : x ∈ Rsub S N) {m : ℕ} (hm : N ≤ m) (b : B S m) : layerR S m b ∈ T := by
  obtain ⟨r, rfl⟩ := (mem_Rsub S).1 hxN
  refine layerR_mem_of_ofStage_mem S (r := Rtrans S N (m + 1) (by omega) r) ?_ ?_ b
  · intro h
    apply hx0
    rw [← ofStage_Rtrans S (show N ≤ m + 1 by omega), h, map_zero]
  · rwa [ofStage_Rtrans]

/-- `Pⱼ ⊆ T` as soon as `T` contains every layer `Iₙ`, `n ≥ j`. -/
theorem P_le_of_layerR_mem {T : TwoSidedIdeal (R S)} {j : ℕ}
    (h : ∀ n, j ≤ n → ∀ b : B S n, layerR S n b ∈ T) : P S j ≤ T :=
  fun _ hx => P_induction S T.zero_mem (fun _ _ => T.add_mem) h hx

/-- Every nonzero two-sided ideal of `R` contains some `Pⱼ`. -/
theorem exists_P_le_of_ne_bot {T : TwoSidedIdeal (R S)} (hT : T ≠ ⊥) : ∃ j, P S j ≤ T := by
  obtain ⟨x, hxT, hx0⟩ := exists_mem_ne_zero_of_ne_bot hT
  obtain ⟨N, hN⟩ := exists_mem_Rsub S x
  exact ⟨N, P_le_of_layerR_mem S fun m hm b => layerR_mem_of_mem_Rsub S hxT hx0 hN hm b⟩

/-- **Classification of two-sided ideals**: every two-sided ideal of `R` is `⊥`, `⊤` or a `Pⱼ`. -/
theorem eq_bot_or_eq_top_or_eq_P (T : TwoSidedIdeal (R S)) :
    T = ⊥ ∨ T = ⊤ ∨ ∃ j, T = P S j := by
  classical
  by_cases hT : T = ⊥
  · exact Or.inl hT
  right
  have hex := exists_P_le_of_ne_bot S hT
  obtain ⟨j, hj, hmin⟩ : ∃ j, P S j ≤ T ∧ ∀ i < j, ¬ P S i ≤ T :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  by_cases hTP : T ≤ P S j
  · exact Or.inr ⟨j, le_antisymm hTP hj⟩
  obtain ⟨x, hxT, hxP⟩ := IsConcreteLE.not_le_iff_exists.1 hTP
  have hr : π S j x ≠ 0 := fun h => hxP ((mem_P S).2 h)
  have hrT : ofStage S j (π S j x) ∈ T := by
    have := T.sub_mem hxT (hj (sub_ofStage_π_mem_P S j x))
    rwa [sub_sub_cancel] at this
  cases j with
  | zero =>
    left
    set r := π S 0 x
    let r' : Rstage S 0 := ⟨(r : stage S 0)⁻¹, mem_Rstage_zero S _⟩
    have hrr' : r * r' = 1 := Subtype.ext (mul_inv_cancel₀ (by exact_mod_cast hr))
    refine (TwoSidedIdeal.one_mem_iff T).1 ?_
    rw [← map_one (ofStage S 0), ← hrr', map_mul]
    exact T.mul_mem_right _ _ hrT
  | succ k =>
    exfalso
    refine hmin k k.lt_succ_self (P_le_of_layerR_mem S fun n hn b => ?_)
    rcases hn.eq_or_lt with rfl | hn
    · exact layerR_mem_of_ofStage_mem S hr hrT b
    · exact hj (layerR_mem_P S hn b)

/-- The two-sided ideals of `R` form a chain. -/
theorem twoSidedIdeal_le_total (T T' : TwoSidedIdeal (R S)) : T ≤ T' ∨ T' ≤ T := by
  rcases eq_bot_or_eq_top_or_eq_P S T with rfl | rfl | ⟨i, rfl⟩
  · exact Or.inl bot_le
  · exact Or.inr le_top
  rcases eq_bot_or_eq_top_or_eq_P S T' with rfl | rfl | ⟨j, rfl⟩
  · exact Or.inr bot_le
  · exact Or.inl le_top
  rcases le_total i j with h | h
  · exact Or.inr (P_antitone S h)
  · exact Or.inl (P_antitone S h)

/-- `P S 0` (`P₁` in the description's indexing) is a nonzero proper ideal. -/
theorem P_zero_ne_bot : P S 0 ≠ ⊥ := by
  intro h
  have : layerR S 0 1 ∈ P S 0 := layerR_mem_P S le_rfl 1
  rw [h, TwoSidedIdeal.mem_bot] at this
  exact layerR_ne_zero S one_ne_zero this

theorem P_ne_top (j : ℕ) : P S j ≠ ⊤ := fun h => one_notMem_P S j (h ▸ TwoSidedIdeal.mem_top _)

end Tower

end R_101715

end DartLean
