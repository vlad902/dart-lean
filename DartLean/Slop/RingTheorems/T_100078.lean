module

public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingTheorems.T_100046

@[expose] public section

universe u

namespace DartLean

/-! # `T_100078` — nonsingular + finite uniform dimension ⟹ ACC and DCC on annihilators

**Citation** (`T_100078/CITE.yaml`): T. Y. Lam, *Lectures on Modules and Rings*, Springer GTM 189
(1999), Corollary (7.51′), p. 262: in a right nonsingular ring with `u.dim R_R = n < ∞`, every
chain of right (and of left) annihilators has length `≤ n`.

No strengthening beyond the entry (the both-sided conclusion Lam states is already derivable in
DaRT from this row, `89R ⟺ 90L`).

Proof (left-handed).  In a left nonsingular ring every left annihilator is a closed left ideal
(`isClosedSubmodule_leftAnnihilator`).  Finite uniform dimension gives ACC on closed submodules
(`not_strictMono_of_isClosedSubmodule`, via `T_100046_mirror`) and DCC on them
(`not_strictAnti_of_isClosedSubmodule` below): if `A₀ > A₁ > ⋯` are closed, closedness of
`Aₙ₊₁` yields a nonzero `Cₙ ≤ Aₙ` with `Cₙ ∩ Aₙ₊₁ = 0`, and `C₀, C₁, …` form independent chains
of every length inside `A₀`. -/

section Closed

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **DCC on closed submodules** of a module of finite uniform dimension: there is no strictly
descending `ℕ`-chain of closed submodules. -/
theorem not_strictAnti_of_isClosedSubmodule (hdim : HasFiniteUniformDimension R M)
    {A : ℕ → Submodule R M} (hclosed : ∀ n, IsClosedSubmodule (A n))
    (hA : ∀ n, A (n + 1) < A n) : False := by
  choose C hCle hC0 hCdisj using fun n => (hclosed (n + 1)).exists_disjoint_of_lt (hA n)
  have key : ∀ m k, HasIndepChain m (A k) := by
    intro m
    induction m with
    | zero => intro k; trivial
    | succ m ih =>
      intro k
      exact ⟨C k, A (k + 1), hC0 k, hCle k, (hA k).le, (hCdisj k).symm, ih (k + 1)⟩
  exact udim_ne_top hdim (udim_eq_top_of_forall_hasIndepChain fun m => (key m 0).mono le_top)

end Closed

variable {R : Type u} [Ring R]

/-- A left nonsingular ring of finite left uniform dimension has DCC on left annihilators. -/
theorem P_90_left_of_P_73_left_of_P_85_left (h73 : P_73.left R) (h85 : P_85.left R) :
    P_90.left R := by
  intro f hann hdesc
  by_contra hcon
  push Not at hcon
  choose X hX using hann
  refine not_strictAnti_of_isClosedSubmodule (M := R) h85
    (A := fun n => leftAnnihilator (X n))
    (fun n => isClosedSubmodule_leftAnnihilator h73 (X n)) fun n => ?_
  refine lt_of_le_of_ne (fun x hx => ?_) fun h => hcon n ?_
  · have hx' : x ∈ f (n + 1) := by rw [hX (n + 1)]; exact hx
    have := hdesc n hx'
    rw [hX n] at this
    exact this
  · rw [hX n, hX (n + 1)]
    exact fun x hx => by
      have : x ∈ leftAnnihilator (X n) := hx
      rw [← h] at this
      exact this

/-- Left-handed form of **T_100078**. -/
theorem T_100078_left : P_73.left R ∧ P_85.left R → P_89.left R ∧ P_90.left R := by
  rintro ⟨h73, h85⟩
  have h86 := T_100046_mirror ⟨h85, h73⟩
  exact ⟨P_89_left_of_wellFoundedGT h86.2, P_90_left_of_P_73_left_of_P_85_left h73 h85⟩

/-- **T_100078** (DaRT side codes `3 ∧ 3 ⟹ 3 ∧ 3`): *right nonsingular ∧ finite right uniform
dimension ⟹ ACC and DCC on right annihilators*. -/
@[dart_ring_theorem]
theorem T_100078 : P_73.right R ∧ P_85.right R → P_89.right R ∧ P_90.right R :=
  T_100078_left (R := Rᵐᵒᵖ)

end DartLean
