module

public import DartLean.Slop.CommutativeAlgebra.MoriCC1
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # The combinatorial core of Roitman's polynomial counterexample (over `𝔽₂`)

M. Roitman, *On polynomial extensions of Mori domains over countable fields*, J. Pure Appl.
Algebra **64** (1990) 315–328, §7 (`K = 𝔽₂`, `F_m = U_{m0} + U_{m1} X`,
`G_n = Σ_{j ≤ 5} V_{nj} Xʲ`).  The ideal `I` of `B = 𝔽₂[U, V]` is spanned in degree 2 by the
coefficients of `F_m G_n` (`m ≠ n`) and the components of `F_n(c) G_n(c)`, `c ∈ 𝔽₂[ε] ∪ 1/𝔽₂ε`,
and contains all cubics.  Written through its degree-2 coefficient matrix `M s t` (the
coefficient of `X_s X_t`), membership of a quadratic form is the predicate `Good M`:

* `M s t = 0` when `s`, `t` are both `U`-variables or both `V`-variables;
* (Hankel) `M (U m 0) (V n (j+1)) = M (U m 1) (V n j)` for `j < 5` — the span of the
  coefficients of `F_m G_n`;
* (diagonal) `M (U n 0) (V n 2) = M (U n 0) (V n 4)` — for `m = n` only the six components of
  `F_n(c)G_n(c)` are killed, which (as Roitman's example computes) leaves exactly this one
  functional.

For linear forms `f, a` (coordinate functions `σ → 𝔽₂`), the coefficient matrix of `f a` is
`π f a`.  The main result `cc1_QZL` is Roitman's Lemma 7.1 in the form needed by the lifting
theorem: the ring `R[ε] = (B/I)[ε]` has the chain condition on annihilators, restricted to
degree-one elements `x = a + bε`, `y = f + gε` (the reduction of arbitrary elements to these is
`QZeroReduction.lean`).  `y x = 0` in `R[ε]` iff `QZL y x`:
`Good (π f a) ∧ Good (π f b + π g a)`.

The proof is not Roitman's (which classifies all annihilators).  After separating `U`- and
`V`-supports, the relation decomposes into blocks `(m, k)` on the finite sets
`(𝔽₂ × 𝔽₂)² × (𝔽₂ × 𝔽₂)⁶`, and a pigeonhole argument (`block_cc1`) shows that such a block
relation has `CC¹` as soon as "zero off the diagonal ⟹ zero on the diagonal", which here is a
characteristic-2 identity (`zb_false_imp_true`). -/

namespace DartLean

namespace R_100231

open MoriCC1

/-- The variables: `U m i = inl (m, i)` (`i < 2`) and `V n j = inr (n, j)` (`j < 6`). -/
abbrev Var := (ℕ × Fin 2) ⊕ (ℕ × Fin 6)

/-- The field `𝔽₂`. -/
abbrev K := ZMod 2

theorem K_cases (x : K) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `s` and `t` are both `U`-variables or both `V`-variables. -/
def SameSide (s t : Var) : Prop := s.isLeft = t.isLeft

/-- Membership of a quadratic form (given by its coefficient matrix) in Roitman's ideal. -/
def Good (M : Var → Var → K) : Prop :=
  (∀ s t, SameSide s t → M s t = 0) ∧
  (∀ m n (j : Fin 5), M (.inl (m, 0)) (.inr (n, j.succ)) = M (.inl (m, 1)) (.inr (n, j.castSucc))) ∧
  ∀ n, M (.inl (n, 0)) (.inr (n, 2)) = M (.inl (n, 0)) (.inr (n, 4))

theorem good_zero : Good 0 := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

theorem Good.add {M N : Var → Var → K} (hM : Good M) (hN : Good N) : Good (M + N) :=
  ⟨fun s t h => by simp [hM.1 s t h, hN.1 s t h],
   fun m n j => by simp [hM.2.1 m n j, hN.2.1 m n j],
   fun n => by simp [hM.2.2 n, hN.2.2 n]⟩

theorem Good.smul {M : Var → Var → K} (hM : Good M) (c : K) : Good (c • M) :=
  ⟨fun s t h => by simp [hM.1 s t h], fun m n j => by simp [hM.2.1 m n j],
   fun n => by simp [hM.2.2 n]⟩

/-- The coefficient matrix of the product of the linear forms with coordinates `f` and `a`. -/
def π (f a : Var → K) : Var → Var → K := fun s t =>
  if s = t then f s * a s else f s * a t + f t * a s

theorem π_comm (f a : Var → K) : π f a = π a f := by
  funext s t; unfold π; split_ifs <;> ring

@[simp] theorem π_zero_left (a : Var → K) : π 0 a = 0 := by funext s t; simp [π]

@[simp] theorem π_zero_right (f : Var → K) : π f 0 = 0 := by funext s t; simp [π]

theorem π_inl_inr (f a : Var → K) (p : ℕ × Fin 2) (q : ℕ × Fin 6) :
    π f a (.inl p) (.inr q) = f (.inl p) * a (.inr q) + f (.inr q) * a (.inl p) := by
  simp [π]

/-- `y x = 0` in `R[ε]` for `x = a + bε`, `y = f + gε` of degree one. -/
def QZL (y x : (Var → K) × (Var → K)) : Prop :=
  Good (π y.1 x.1) ∧ Good (π y.1 x.2 + π y.2 x.1)

theorem QZL_comm (y x : (Var → K) × (Var → K)) : QZL y x ↔ QZL x y := by
  unfold QZL
  rw [π_comm y.1 x.1, π_comm y.1 x.2, π_comm y.2 x.1, add_comm (π x.2 y.1)]

/-! ### Side separation -/

/-- If the `S × S` part of `π f a` vanishes, then `f` or `a` vanishes on `S`. -/
theorem side_sep (S : Var → Prop) {f a : Var → K} (h : ∀ s t, S s → S t → π f a s t = 0) :
    (∀ s, S s → f s = 0) ∨ (∀ s, S s → a s = 0) := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨s, hs, hfs⟩, ⟨t, ht, hat⟩⟩ := hne
  have has : a s = 0 := by
    have := h s s hs hs; simp only [π, ite_true] at this
    exact (mul_eq_zero.mp this).resolve_left hfs
  have hft : f t = 0 := by
    have := h t t ht ht; simp only [π, ite_true] at this
    exact (mul_eq_zero.mp this).resolve_right hat
  have hst : s ≠ t := fun e => hat (e ▸ has)
  have := h s t hs ht
  simp only [π, hst, ite_false, has, hft, mul_zero, add_zero] at this
  exact (mul_ne_zero hfs hat) this

/-! ### An abstract pigeonhole lemma for block relations -/

/-- **Block `CC¹`.**  Let `x_i : ℕ → P`, `y_n : ℕ → Q` be "block vectors" over finite sets and let
`y · x = 0` mean `Rb (m = k) (x m) (y k)` for all blocks `m, k`.  If being zero in an
off-diagonal block implies being zero in a diagonal block, there is no `CC¹`-violating
sequence. -/
theorem block_cc1 {P Q : Type*} [Finite P] [Finite Q] (Rb : Bool → P → Q → Prop)
    (hsub : ∀ p q, Rb false p q → Rb true p q) (X : ℕ → ℕ → P) (Y : ℕ → ℕ → Q)
    (hlt : ∀ n i, i < n → ∀ m k, Rb (decide (m = k)) (X i m) (Y n k))
    (hdiag : ∀ n, ∃ m k, ¬ Rb (decide (m = k)) (X n m) (Y n k)) : False := by
  choose mm kk hmk using hdiag
  let F : ℕ → P × Q × Bool := fun n => (X n (mm n), Y n (kk n), decide (mm n = kk n))
  obtain ⟨⟨p, q, b⟩, hinf⟩ := Finite.exists_infinite_fiber F
  have hinf' : (F ⁻¹' {(p, q, b)}).Infinite := Set.infinite_coe_iff.mp hinf
  obtain ⟨n0, hn0, -⟩ := hinf'.exists_gt 0
  obtain ⟨n1, hn1, h01⟩ := hinf'.exists_gt n0
  obtain ⟨n2, hn2, h12⟩ := hinf'.exists_gt n1
  simp only [Set.mem_preimage, Set.mem_singleton_iff, F, Prod.mk.injEq] at hn0 hn1 hn2
  obtain ⟨hx0, hy0, hb0⟩ := hn0
  obtain ⟨hx1, hy1, hb1⟩ := hn1
  obtain ⟨hx2, hy2, hb2⟩ := hn2
  have hnot : ¬ Rb b p q := by have := hmk n0; rwa [hx0, hy0, hb0] at this
  have hpair : ∀ a c, a < c → F a = (p, q, b) → F c = (p, q, b) →
      Rb (decide (mm a = kk c)) p q := by
    intro a c hac ha hc
    simp only [F, Prod.mk.injEq] at ha hc
    have := hlt c a hac (mm a) (kk c)
    rwa [ha.1, hc.2.1] at this
  have e0 : F n0 = (p, q, b) := by simp [F, hx0, hy0, hb0]
  have e1 : F n1 = (p, q, b) := by simp [F, hx1, hy1, hb1]
  have e2 : F n2 = (p, q, b) := by simp [F, hx2, hy2, hb2]
  cases b
  · -- off-diagonal witnesses: every earlier `m` must equal every later `k`
    have forced : ∀ a c, a < c → F a = (p, q, false) → F c = (p, q, false) → mm a = kk c := by
      intro a c hac ha hc
      by_contra hne
      exact hnot (by have := hpair a c hac ha hc; simpa [hne] using this)
    have h1 := forced n0 n1 h01 e0 e1
    have h2 := forced n0 n2 (h01.trans h12) e0 e2
    have h3 := forced n1 n2 h12 e1 e2
    have : mm n1 = kk n1 := by rw [h3, ← h2, h1]
    simp [this] at hb1
  · have hnot' : ¬ Rb false p q := fun h => hnot (hsub p q h)
    have := hpair n0 n1 h01 e0 e1
    by_cases he : mm n0 = kk n1
    · rw [decide_eq_true he] at this; exact hnot this
    · rw [decide_eq_false he] at this; exact hnot' this

/-! ### The block relation of Roitman's ideal -/

/-- The block relation: `u` is a `U`-block `(a, b)` (two coordinates), `v` a `V`-block `(f, g)`
(six coordinates); `M = a f`, `N = a g + b f` must satisfy the Hankel conditions, and on the
diagonal also the extra condition. -/
def Zb (d : Bool) (u : Fin 2 → K × K) (v : Fin 6 → K × K) : Prop :=
  (∀ j : Fin 5, (u 0).1 * (v j.succ).1 = (u 1).1 * (v j.castSucc).1) ∧
  (∀ j : Fin 5, (u 0).1 * (v j.succ).2 + (u 0).2 * (v j.succ).1 =
    (u 1).1 * (v j.castSucc).2 + (u 1).2 * (v j.castSucc).1) ∧
  (d = true → (u 0).1 * (v 2).1 = (u 0).1 * (v 4).1 ∧
    (u 0).1 * (v 2).2 + (u 0).2 * (v 2).1 = (u 0).1 * (v 4).2 + (u 0).2 * (v 4).1)

/-- The characteristic-2 identity: the Hankel conditions force the diagonal one. -/
theorem char2_identity (a0 a1 b0 b1 f0 f1 f2 f3 f4 f5 g0 g1 g2 g3 g4 g5 : K)
    (h1 : a0 * f1 = a1 * f0) (h2 : a0 * f2 = a1 * f1) (h3 : a0 * f3 = a1 * f2)
    (h4 : a0 * f4 = a1 * f3) (h5 : a0 * f5 = a1 * f4)
    (k1 : a0 * g1 + b0 * f1 = a1 * g0 + b1 * f0) (k2 : a0 * g2 + b0 * f2 = a1 * g1 + b1 * f1)
    (k3 : a0 * g3 + b0 * f3 = a1 * g2 + b1 * f2) (k4 : a0 * g4 + b0 * f4 = a1 * g3 + b1 * f3)
    (k5 : a0 * g5 + b0 * f5 = a1 * g4 + b1 * f4) :
    a0 * f2 = a0 * f4 ∧ a0 * g2 + b0 * f2 = a0 * g4 + b0 * f4 := by
  rcases K_cases a0 with rfl | rfl <;> rcases K_cases a1 with rfl | rfl <;>
    rcases K_cases b0 with rfl | rfl <;> rcases K_cases b1 with rfl | rfl <;>
    simp at * <;> grind

theorem zb_false_imp_true (u : Fin 2 → K × K) (v : Fin 6 → K × K) (h : Zb false u v) :
    Zb true u v := by
  refine ⟨h.1, h.2.1, fun _ => ?_⟩
  obtain ⟨hM, hN, -⟩ := h
  exact char2_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hM 0) (hM 1) (hM 2) (hM 3) (hM 4)
    (hN 0) (hN 1) (hN 2) (hN 3) (hN 4)

/-- The `U`-block `m` of a pair of coordinate functions. -/
def Ublock (c : (Var → K) × (Var → K)) (m : ℕ) : Fin 2 → K × K :=
  fun i => (c.1 (.inl (m, i)), c.2 (.inl (m, i)))

/-- The `V`-block `k` of a pair of coordinate functions. -/
def Vblock (c : (Var → K) × (Var → K)) (k : ℕ) : Fin 6 → K × K :=
  fun j => (c.1 (.inr (k, j)), c.2 (.inr (k, j)))

/-- For `c` supported on `U`-variables and `e` on `V`-variables, `QZL e c` is blockwise. -/
theorem QZL_iff_blocks {c e : (Var → K) × (Var → K)}
    (hc : ∀ q, c.1 (.inr q) = 0 ∧ c.2 (.inr q) = 0)
    (he : ∀ p, e.1 (.inl p) = 0 ∧ e.2 (.inl p) = 0) :
    QZL e c ↔ ∀ m k, Zb (decide (m = k)) (Ublock c m) (Vblock e k) := by
  have side1 : ∀ s t, SameSide s t → π e.1 c.1 s t = 0 := by
    intro s t hst
    rcases s with p | q <;> rcases t with p' | q' <;> simp [SameSide] at hst <;>
      simp [π, (he _).1, (hc _).1]
  have side2 : ∀ s t, SameSide s t → (π e.1 c.2 + π e.2 c.1) s t = 0 := by
    intro s t hst
    rcases s with p | q <;> rcases t with p' | q' <;> simp [SameSide] at hst <;>
      simp [π, (he _).1, (he _).2, (hc _).1, (hc _).2]
  have v1 : ∀ p q, π e.1 c.1 (.inl p) (.inr q) = c.1 (.inl p) * e.1 (.inr q) := by
    intro p q; rw [π_inl_inr]; simp [(he _).1, (hc _).1, mul_comm]
  have v2 : ∀ p q, (π e.1 c.2 + π e.2 c.1) (.inl p) (.inr q) =
      c.1 (.inl p) * e.2 (.inr q) + c.2 (.inl p) * e.1 (.inr q) := by
    intro p q; simp only [Pi.add_apply, π_inl_inr]; simp [(he _).1, (he _).2, (hc _).1,
      (hc _).2, mul_comm, add_comm]
  constructor
  · rintro ⟨⟨-, hH1, hD1⟩, ⟨-, hH2, hD2⟩⟩ m k
    refine ⟨fun j => ?_, fun j => ?_, fun hd => ?_⟩
    · have := hH1 m k j; simp only [v1] at this; exact this
    · have := hH2 m k j; simp only [v2] at this; exact this
    · have hmk : m = k := by simpa using hd
      subst hmk
      have h1 := hD1 m; have h2 := hD2 m; simp only [v1, v2] at h1 h2
      exact ⟨h1, h2⟩
  · intro h
    refine ⟨⟨side1, fun m k j => ?_, fun n => ?_⟩, ⟨side2, fun m k j => ?_, fun n => ?_⟩⟩
    · simp only [v1]; exact (h m k).1 j
    · simp only [v1]; exact ((h n n).2.2 (by simp)).1
    · simp only [v2]; exact (h m k).2.1 j
    · simp only [v2]; exact ((h n n).2.2 (by simp)).2

/-! ### The main case -/

variable {x y : ℕ → (Var → K) × (Var → K)}

/-- Support separation along a violation with nonzero `a₀`-parts: if `a₀` has support on the
side `S`, then all `a_i, b_i` vanish on `T` and all `f_n, g_n` (`n ≥ 1`) vanish on `S`. -/
theorem supports (S T : Var → Prop) (hS : ∀ s t, S s → S t → SameSide s t)
    (hT : ∀ s t, T s → T t → SameSide s t) (hcov : ∀ s, S s ∨ T s)
    (hv : CC1Viol QZL x y) (hy : ∀ n, (y n).1 ≠ 0)
    (h0 : ∃ s, S s ∧ (x 0).1 s ≠ 0) :
    (∀ i s, T s → (x i).1 s = 0 ∧ (x i).2 s = 0) ∧
      ∀ n, 1 ≤ n → ∀ s, S s → (y n).1 s = 0 ∧ (y n).2 s = 0 := by
  obtain ⟨s0, hs0, ha0⟩ := h0
  have hq := hv.1
  -- zero on `S × S` / `T × T` blocks
  have g1 : ∀ n i, i < n → ∀ (U : Var → Prop), (∀ s t, U s → U t → SameSide s t) →
      ∀ s t, U s → U t → π (y n).1 (x i).1 s t = 0 :=
    fun n i hin U hU s t hs ht => (hq n i hin).1.1 s t (hU s t hs ht)
  have g2 : ∀ n i, i < n → ∀ (U : Var → Prop), (∀ s t, U s → U t → SameSide s t) →
      ∀ s t, U s → U t → (π (y n).1 (x i).2 + π (y n).2 (x i).1) s t = 0 :=
    fun n i hin U hU s t hs ht => (hq n i hin).2.1 s t (hU s t hs ht)
  have hfS : ∀ n, 1 ≤ n → ∀ s, S s → (y n).1 s = 0 := fun n hn =>
    (side_sep S (g1 n 0 (by omega) S hS)).resolve_right fun h => ha0 (h s0 hs0)
  have hfT : ∀ n, 1 ≤ n → ∃ s, T s ∧ (y n).1 s ≠ 0 := by
    intro n hn
    by_contra hne; push Not at hne
    exact hy n (funext fun s => (hcov s).elim (hfS n hn s) (hne s))
  have haT : ∀ i s, T s → (x i).1 s = 0 := fun i => by
    obtain ⟨t, ht, hft⟩ := hfT (i + 1) (by omega)
    exact (side_sep T (g1 (i + 1) i (by omega) T hT)).resolve_left fun h => hft (h t ht)
  have hgS : ∀ n, 1 ≤ n → ∀ s, S s → (y n).2 s = 0 := by
    intro n hn
    have hz : ∀ s t, S s → S t → π (y n).2 (x 0).1 s t = 0 := by
      intro s t hs ht
      have h := g2 n 0 (by omega) S hS s t hs ht
      have hf0 : π (y n).1 (x 0).2 s t = 0 := by
        simp only [π]; split_ifs <;> simp [hfS n hn s hs, hfS n hn t ht]
      simpa [hf0] using h
    exact (side_sep S hz).resolve_right fun h => ha0 (h s0 hs0)
  have hbT : ∀ i s, T s → (x i).2 s = 0 := by
    intro i
    obtain ⟨t, ht, hft⟩ := hfT (i + 1) (by omega)
    have hz : ∀ s t, T s → T t → π (y (i + 1)).1 (x i).2 s t = 0 := by
      intro s t hs ht
      have h := g2 (i + 1) i (by omega) T hT s t hs ht
      have hg0 : π (y (i + 1)).2 (x i).1 s t = 0 := by
        simp only [π]; split_ifs <;> simp [haT i s hs, haT i t ht]
      simpa [hg0] using h
    exact (side_sep T hz).resolve_left fun h => hft (h t ht)
  exact ⟨fun i s hs => ⟨haT i s hs, hbT i s hs⟩,
    fun n hn s hs => ⟨hfS n hn s hs, hgS n hn s hs⟩⟩

theorem main_case (hv : CC1Viol QZL x y) (hx : ∀ n, (x n).1 ≠ 0) (hy : ∀ n, (y n).1 ≠ 0) :
    False := by
  obtain ⟨s0, hs0⟩ : ∃ s, (x 0).1 s ≠ 0 := by
    by_contra h; push Not at h; exact hx 0 (funext h)
  have hL : ∀ s t : Var, s.isLeft = true → t.isLeft = true → SameSide s t :=
    fun s t hs ht => by simp [SameSide, hs, ht]
  have hR : ∀ s t : Var, s.isLeft = false → t.isLeft = false → SameSide s t :=
    fun s t hs ht => by simp [SameSide, hs, ht]
  have hcov : ∀ s : Var, s.isLeft = true ∨ s.isLeft = false := fun s => by
    cases s.isLeft <;> simp
  have hcov' : ∀ s : Var, s.isLeft = false ∨ s.isLeft = true := fun s => (hcov s).symm
  rcases hcov s0 with hs | hs
  · obtain ⟨hxs, hys⟩ := supports (fun s => s.isLeft = true) (fun s => s.isLeft = false)
      hL hR hcov hv hy ⟨s0, hs, hs0⟩
    have hc : ∀ i q, (x (i + 1)).1 (.inr q) = 0 ∧ (x (i + 1)).2 (.inr q) = 0 :=
      fun i q => hxs (i + 1) _ rfl
    have he : ∀ n p, (y (n + 1)).1 (.inl p) = 0 ∧ (y (n + 1)).2 (.inl p) = 0 :=
      fun n p => hys (n + 1) (by omega) _ rfl
    refine block_cc1 Zb zb_false_imp_true (fun i => Ublock (x (i + 1)))
      (fun n => Vblock (y (n + 1))) (fun n i hin => ?_) (fun n => ?_)
    · exact (QZL_iff_blocks (hc i) (he n)).mp (hv.1 (n + 1) (i + 1) (by omega))
    · by_contra hne; push Not at hne
      exact hv.2 (n + 1) ((QZL_iff_blocks (hc n) (he n)).mpr hne)
  · obtain ⟨hxs, hys⟩ := supports (fun s => s.isLeft = false) (fun s => s.isLeft = true)
      hR hL hcov' hv hy ⟨s0, hs, hs0⟩
    have hc : ∀ n p, (y (n + 1)).1 (.inr p) = 0 ∧ (y (n + 1)).2 (.inr p) = 0 :=
      fun n p => hys (n + 1) (by omega) _ rfl
    have he : ∀ i q, (x (i + 1)).1 (.inl q) = 0 ∧ (x (i + 1)).2 (.inl q) = 0 :=
      fun i q => hxs (i + 1) _ rfl
    refine block_cc1 (fun d p q => Zb d q p) (fun p q => zb_false_imp_true q p)
      (fun i => Vblock (x (i + 1))) (fun n => Ublock (y (n + 1))) (fun n i hin m k => ?_)
      (fun n => ?_)
    · have := (QZL_iff_blocks (hc n) (he i)).mp
        ((QZL_comm _ _).mp (hv.1 (n + 1) (i + 1) (by omega))) k m
      simpa [eq_comm] using this
    · by_contra hne; push Not at hne
      refine hv.2 (n + 1) ((QZL_comm _ _).mpr ((QZL_iff_blocks (hc n) (he n)).mpr ?_))
      intro m k
      have := hne k m
      simpa [eq_comm] using this

/-- `CC¹` for products of linear forms over `𝔽₂` (the ring `R` itself, Roitman Lemma 7.1
restricted to degree one). -/
theorem cc1_good : CC1 (fun f a : Var → K => Good (π f a)) := by
  rintro x y ⟨hlt, hdiag⟩
  refine main_case (x := fun i => (x i, 0)) (y := fun n => (y n, 0))
    ⟨fun n i hin => ⟨hlt n i hin, by simpa using good_zero⟩,
     fun n h => hdiag n h.1⟩ (fun n h => hdiag n ?_) (fun n h => hdiag n ?_)
  · simp only at h; rw [h]; simpa using good_zero
  · simp only at h; rw [h]; simpa using good_zero

/-- **`CC¹` for `R[ε]` in degree one** (Roitman 1990, Lemma 7.1, as used in Theorem 0.1). -/
theorem cc1_QZL : CC1 QZL := by
  rintro x y hv
  by_cases hfa : ∀ N, ∃ n ≥ N, (x n).1 = 0
  · obtain ⟨s, hs, hsP⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfa)
    refine cc1_good (fun i => (x (s i)).2) (fun n => (y (s n)).1) ⟨fun n i hin => ?_, fun n h => ?_⟩
    · have := (hv.1 _ _ (hs hin)).2; simpa [hsP i] using this
    · exact hv.2 (s n) ⟨by simp [hsP n, good_zero], by simpa [hsP n] using h⟩
  push Not at hfa
  obtain ⟨N, hN⟩ := hfa
  by_cases hff : ∀ M, ∃ n ≥ M, (y n).1 = 0
  · obtain ⟨s, hs, hsP⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hff)
    refine cc1_good (fun i => (x (s i)).1) (fun n => (y (s n)).2) ⟨fun n i hin => ?_, fun n h => ?_⟩
    · have := (hv.1 _ _ (hs hin)).2; simpa [hsP n] using this
    · exact hv.2 (s n) ⟨by simp [hsP n, good_zero], by simpa [hsP n] using h⟩
  push Not at hff
  obtain ⟨N', hN'⟩ := hff
  exact main_case (hv.shift (N + N')) (fun n => hN _ (by omega)) (fun n => hN' _ (by omega))

end R_100231

end DartLean
