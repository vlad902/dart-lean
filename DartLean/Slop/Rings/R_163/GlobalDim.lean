module

public import DartLean.Slop.Rings.R_163.Words
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-! # Global and weak global dimension of `RING_000163`

Camillo–Nielsen's McCoy ring `R = 𝔽₂⟨Σ_∞⟩/(C_∞)` (*McCoy rings and zero-divisors*, J. Pure Appl.
Algebra **212** (2008) 599–615, §3) has **infinite** weak global dimension, hence infinite left and
right global dimension.

The relations `s · y_S = 0` (`s ∈ S`) make the right annihilator of every `y_S` the internal
direct sum `⊕_{S' ∋ y_S} y_{S'} R`, read off from the faithful word representation `rho163`
(a `y`-letter acting on a word only prepends itself, or kills a word headed by some `y_{S'}`
with `y_S ∈ S'`).  So the cyclic right modules `y_S R ≅ R ⧸ r.ann(y_S)` have syzygies that are
direct sums of modules of the same kind, and none is flat (`y_{y_S} ∉ y_{y_S} · r.ann(y_S)` for
word-length reasons): `AnnSumChain.weakGlobalDim_eq_top`, applied in `R_163ᵐᵒᵖ`.  Informally,
`y_{S₁} ⊗ y_{S₂} ⊗ ⋯ ⊗ y_{Sₙ}` with `y_{Sᵢ} ∈ S_{i+1}` is a nonzero class in `Torₙ(𝔽₂, 𝔽₂)`. -/

namespace R_163

/-- The `y`-letters `y_S`, `S ⊆ Σₘ` finite, indexed by `(m, S)`. -/
abbrev L : Type := Σ m : ℕ, Finset (Sig163 m)

/-- The letter `y_S`. -/
def yL (q : L) : Let163 := .y q.1 q.2

/-- `y_S` as an element of `R₁₆₃ᵐᵒᵖ`. -/
noncomputable def gY (q : L) : R_163ᵐᵒᵖ := MulOpposite.op (rep163 (yL q))

/-- The `y_{S'}` with `y_S ∈ S'`. -/
def UpY (q : L) : Set L := {q' | inS163 q'.1 q'.2 (yL q)}

theorem kill_y_iff {m : ℕ} {S : Finset (Sig163 m)} {h : Let163} :
    kill163 (.y m S) h ↔ ∃ m' S', h = .y m' S' ∧ inS163 m' S' (.y m S) := by
  constructor
  · rintro (h1 | h2)
    · exact h1.elim
    · cases h with
      | y m' S' =>
          rcases h2 with ⟨j, hj⟩ | ⟨j, hj⟩ | hin
          · cases hj
          · cases hj
          · exact ⟨m', S', rfl, hin⟩
      | _ => exact h2.elim
  · rintro ⟨m', S', rfl, hin⟩
    exact Or.inr (Or.inr (Or.inr hin))

theorem Phi_mul (q : L) (r : R_163) :
    Phi163 (rep163 (yL q) * r) = actL163 (yL q) (Phi163 r) :=
  Phi163_mul_v163 (vy q.2) r

/-- A `y`-letter only produces words headed by itself. -/
theorem act_y_apply_of_head_ne {m : ℕ} {S : Finset (Sig163 m)} {T : List Let163}
    (hT : ∀ t, T ≠ .y m S :: t) (w : List Let163) : act163 (.y m S) w T = 0 := by
  classical
  cases w with
  | nil =>
      rw [act163_nil, Finsupp.single_apply, ite_eq_right (fun h ↦ hT [] h.symm)]
  | cons h t =>
      by_cases hk : kill163 (.y m S) h
      · rw [act163_cons_of_kill _ hk, Finsupp.zero_apply]
      · rw [act163_cons_of_not_kill _ hk, corr163_y, add_zero, Finsupp.single_apply,
          ite_eq_right (fun h' ↦ hT _ h'.symm)]

theorem actL_y_apply_of_head_ne {m : ℕ} {S : Finset (Sig163 m)} {T : List Let163}
    (hT : ∀ t, T ≠ .y m S :: t) (v : V163) : actL163 (.y m S) v T = 0 :=
  actL163_apply_eq_zero fun w hw ↦ absurd (act_y_apply_of_head_ne hT w) hw

/-- **The right annihilator of `y_S`, on words**: if `y_S r = 0`, every word of `Φ r` is headed by
some `y_{S'}` with `y_S ∈ S'`. -/
theorem head_of_mul_eq_zero {q : L} {r : R_163} (h : rep163 (yL q) * r = 0) :
    ∀ w ∈ (Phi163 r).support, ∃ m' S' t, w = .y m' S' :: t ∧ inS163 m' S' (yL q) := by
  classical
  intro w hw
  by_contra hne
  have hnk : ∀ h t, w = h :: t → ¬ kill163 (yL q) h := by
    rintro h t rfl hk
    obtain ⟨m', S', rfl, hin⟩ := kill_y_iff.1 hk
    exact hne ⟨m', S', t, rfl, hin⟩
  have key : ∀ w', act163 (yL q) w' (yL q :: w) = if w' = w then 1 else 0 := by
    intro w'
    cases w' with
    | nil =>
        rw [act163_nil, Finsupp.single_apply]
        by_cases hw0 : w = []
        · subst hw0; simp
        · rw [ite_eq_right (by simpa [eq_comm] using hw0), ite_eq_right (Ne.symm hw0)]
    | cons h' t' =>
        by_cases hk : kill163 (yL q) h'
        · rw [act163_cons_of_kill _ hk, Finsupp.zero_apply, ite_eq_right]
          rintro rfl
          exact hnk h' t' rfl hk
        · rw [act163_cons_of_not_kill _ hk, yL, corr163_y, add_zero, Finsupp.single_apply]
          by_cases hw' : h' :: t' = w
          · rw [ite_eq_left (by rw [hw']), ite_eq_left hw']
          · rw [ite_eq_right (by simpa using hw'), ite_eq_right hw']
  have h1 := actL163_apply_eq (v := Phi163 r) w key
  rw [← Phi_mul, h, Phi163_zero, Finsupp.zero_apply] at h1
  exact (Finsupp.mem_support_iff.1 hw) h1.symm

theorem hkill (u : L) : ∀ h ∈ UpY u, gY h * gY u = 0 := by
  intro h hh
  rw [gY, gY, ← MulOpposite.op_mul, rep163_mul_of_kill, MulOpposite.op_zero]
  exact kill_y_iff.2 ⟨h.1, h.2, rfl, hh⟩

theorem hann (u : L) (b : R_163ᵐᵒᵖ) (hb : b * gY u = 0) :
    b ∈ Submodule.span R_163ᵐᵒᵖ (gY '' UpY u) := by
  classical
  set r := b.unop
  have hr : rep163 (yL u) * r = 0 := by
    have := congrArg MulOpposite.unop hb
    simpa [gY, r] using this
  have hhead := head_of_mul_eq_zero hr
  have hb' : b = MulOpposite.op (sec163 (Phi163 r)) := by rw [sec163_Phi163]; rfl
  rw [hb', sec163, Finsupp.linearCombination_apply, Finsupp.sum, Finset.op_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  obtain ⟨m', S', t, rfl, hin⟩ := hhead w hw
  rw [word163_cons, MulOpposite.op_smul, MulOpposite.op_mul]
  refine Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  exact ⟨⟨m', S'⟩, hin, rfl⟩

theorem hdirect (u : L) {κ : Type} (s : Finset κ) (h : κ → L) (b : κ → R_163ᵐᵒᵖ)
    (hinj : Set.InjOn h s) (_ : ∀ k ∈ s, h k ∈ UpY u)
    (hsum : ∑ k ∈ s, b k * gY (h k) = 0) : ∀ k ∈ s, b k * gY (h k) = 0 := by
  classical
  have hterm : ∀ k, b k * gY (h k) = MulOpposite.op (rep163 (yL (h k)) * (b k).unop) := by
    intro k; rfl
  have hsumA : ∑ k ∈ s, rep163 (yL (h k)) * (b k).unop = 0 := by
    have := congrArg MulOpposite.unop hsum
    simpa [hterm, Finset.unop_sum] using this
  have hPhi : ∑ k ∈ s, actL163 (yL (h k)) (Phi163 (b k).unop) = 0 := by
    have := congrArg Phi163 hsumA
    simpa only [Phi163_sum, Phi163_zero, Phi_mul] using this
  intro k₀ hk₀
  rw [hterm]
  suffices actL163 (yL (h k₀)) (Phi163 (b k₀).unop) = 0 by
    rw [← Phi_mul] at this
    rw [Phi163_eq_zero this, MulOpposite.op_zero]
  ext T
  rw [Finsupp.zero_apply]
  by_cases hT : ∃ t, T = yL (h k₀) :: t
  · obtain ⟨t, rfl⟩ := hT
    have h0 := congrArg (fun v : V163 ↦ v (yL (h k₀) :: t)) hPhi
    simp only [Finsupp.finsetSum_apply, Finsupp.zero_apply] at h0
    rw [Finset.sum_eq_single k₀ ?_ (fun h ↦ absurd hk₀ h)] at h0
    · exact h0
    · intro k hk hne
      refine actL_y_apply_of_head_ne (fun t' ht' ↦ hne (hinj hk hk₀ ?_)) _
      have := (List.cons.inj ht').1
      simp only [yL, Let163.y.injEq] at this
      obtain ⟨h1, h2⟩ := this
      exact (Sigma.ext h1 h2).symm
  · push Not at hT
    exact actL_y_apply_of_head_ne (fun t ht ↦ hT t ht) _

/-- `y_{{y_S}}`, a member of `UpY ⟨m, S⟩`. -/
def up1 (q : L) : L := ⟨q.1 + 1, {Sig163.yv q.2}⟩

theorem up1_mem (q : L) : up1 q ∈ UpY q := ⟨Sig163.yv q.2, Finset.mem_singleton_self _, rfl⟩

theorem actL_y_apply_single (q q' : L) {z : V163} (hz : z ∈ wordsSat163 (· ≠ [])) :
    actL163 (yL q) z [yL q'] = 0 := by
  classical
  refine actL163_apply_eq_zero fun w hw ↦ ?_
  cases w with
  | nil => exact (Finsupp.mem_supported' _ _).1 hz [] (by simp)
  | cons h t =>
      exfalso
      apply hw
      by_cases hk : kill163 (yL q) h
      · rw [act163_cons_of_kill _ hk, Finsupp.zero_apply]
      · rw [act163_cons_of_not_kill _ hk, yL, corr163_y, add_zero, Finsupp.single_apply,
          ite_eq_right (by simp)]

theorem hbase (u : L) :
    ∃ v, v * gY u = 0 ∧ ∀ l : R_163ᵐᵒᵖ, l * gY u = 0 → v * l ≠ v := by
  classical
  refine ⟨gY (up1 u), hkill u _ (up1_mem u), fun l hl hvl ↦ ?_⟩
  have hspan := hann u l hl
  -- every `l` in the span kills the word `[y₁]` coefficient
  have key : ∀ x ∈ Submodule.span R_163ᵐᵒᵖ (gY '' UpY u), ∀ z ∈ wordsSat163 (· ≠ []),
      rho163 x.unop z [yL (up1 u)] = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨q, -, rfl⟩ := hx
        intro z hz
        have : rho163 (rep163 (yL q)) = actL163 (yL q) := rho163_v163 (vy q.2)
        rw [gY, MulOpposite.unop_op, this]
        exact actL_y_apply_single q _ hz
    | zero => intro z _; simp
    | add x y _ _ hx hy =>
        intro z hz
        rw [MulOpposite.unop_add, map_add, LinearMap.add_apply, Finsupp.add_apply, hx z hz,
          hy z hz, add_zero]
    | smul a x _ hx =>
        intro z hz
        rw [smul_eq_mul, MulOpposite.unop_mul, map_mul, mul_apply_eq_comp]
        exact hx _ (rho163_mem_wordsSat163_ne_nil _ hz)
  have hPhi1 : Phi163 (rep163 (yL (up1 u))) = e163 [yL (up1 u)] := by
    have := Phi_mul (up1 u) 1
    rw [mul_one] at this
    rw [this, Phi163, map_one, one_apply_eq_self, actL163_e163, act163_nil]
  have hA : l.unop * rep163 (yL (up1 u)) = rep163 (yL (up1 u)) := by
    have := congrArg MulOpposite.unop hvl
    simpa [gY] using this
  have h0 := key l hspan (e163 [yL (up1 u)]) (e163_mem_wordsSat163 (by simp))
  have hmul : Phi163 (l.unop * rep163 (yL (up1 u))) =
      rho163 l.unop (Phi163 (rep163 (yL (up1 u)))) := by
    simp only [Phi163, map_mul, mul_apply_eq_comp]
  rw [← hPhi1, ← hmul, hA, hPhi1] at h0
  simp at h0

end R_163

end DartLean
