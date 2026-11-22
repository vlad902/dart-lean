module

public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.Rings.R_170.Struct

@[expose] public section

namespace DartLean

namespace R_170

/-! # `RING_000170` is serial

DART's reason: *"nontrivial summands all have 4 elements, each one has unique submodule of
order 2"*.  Concretely `1 = A + E` splits `R_170` as a left module into

`R·A = {c170 a 0 0 s}`  and  `R·E = {c170 0 p r 0}`,

each with four elements, and each uniserial with chain `0 ⊂ {0, S} ⊂ R·A` respectively
`0 ⊂ {0, P} ⊂ R·E`.  The proofs below are the two structural steps: a submodule of `R·A` either
contains an element with `α ≠ 0` — in which case it is all of `R·A` — or lies inside `{0, S}`,
which has only the two trivial submodules. -/

/-- The projective indecomposable `R·A = {c170 a 0 0 s}`. -/
def IA : Ideal R_170 where
  carrier := {x : R_170 | ρ_170 x = 0 ∧ π_170 x = 0}
  zero_mem' := ⟨map_zero _, map_zero _⟩
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    exact ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, add_zero]⟩
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective c
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective x
    rw [ρ_170_c170, π_170_c170] at hx
    obtain ⟨rfl, rfl⟩ := hx
    rw [smul_eq_mul, c170_mul]
    exact ⟨by simp [ρ_170_c170], by simp [π_170_c170]⟩

/-- The projective indecomposable `R·E = {c170 0 p r 0}`. -/
def IE : Ideal R_170 where
  carrier := {x : R_170 | α_170 x = 0 ∧ σ_170 x = 0}
  zero_mem' := ⟨map_zero _, map_zero _⟩
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    exact ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, add_zero]⟩
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective c
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective x
    rw [α_170_c170, σ_170_c170] at hx
    obtain ⟨rfl, rfl⟩ := hx
    rw [smul_eq_mul, c170_mul]
    exact ⟨by simp [α_170_c170], by simp [σ_170_c170]⟩

/-- The simple socle `{0, S}` of `R·A`. -/
def IS : Ideal R_170 where
  carrier := {x : R_170 | α_170 x = 0 ∧ ρ_170 x = 0 ∧ π_170 x = 0}
  zero_mem' := ⟨map_zero _, map_zero _, map_zero _⟩
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    exact ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2.1, hy.2.1, add_zero],
      by rw [map_add, hx.2.2, hy.2.2, add_zero]⟩
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective c
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective x
    rw [α_170_c170, ρ_170_c170, π_170_c170] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    rw [smul_eq_mul, c170_mul]
    exact ⟨by simp [α_170_c170], by simp [ρ_170_c170], by simp [π_170_c170]⟩

/-- The simple socle `{0, P}` of `R·E`. -/
def IP : Ideal R_170 where
  carrier := {x : R_170 | α_170 x = 0 ∧ ρ_170 x = 0 ∧ σ_170 x = 0}
  zero_mem' := ⟨map_zero _, map_zero _, map_zero _⟩
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    exact ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2.1, hy.2.1, add_zero],
      by rw [map_add, hx.2.2, hy.2.2, add_zero]⟩
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective c
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective x
    rw [α_170_c170, ρ_170_c170, σ_170_c170] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    rw [smul_eq_mul, c170_mul]
    exact ⟨by simp [α_170_c170], by simp [ρ_170_c170], by simp [σ_170_c170]⟩

theorem mem_IA {x : R_170} : x ∈ IA ↔ ρ_170 x = 0 ∧ π_170 x = 0 := Iff.rfl
theorem mem_IE {x : R_170} : x ∈ IE ↔ α_170 x = 0 ∧ σ_170 x = 0 := Iff.rfl
theorem mem_IS {x : R_170} : x ∈ IS ↔ α_170 x = 0 ∧ ρ_170 x = 0 ∧ π_170 x = 0 := Iff.rfl
theorem mem_IP {x : R_170} : x ∈ IP ↔ α_170 x = 0 ∧ ρ_170 x = 0 ∧ σ_170 x = 0 := Iff.rfl

/-! ### `R·A` and `R·E` are uniserial -/

theorem le_or_le_of_le_IA {J : Ideal R_170} (hJ : J ≤ IA) : J ≤ IS ∨ IA ≤ J := by
  by_cases hex : ∃ x ∈ J, α_170 x ≠ 0
  · refine Or.inr ?_
    obtain ⟨x, hxJ, hxa⟩ := hex
    obtain ⟨s, rfl⟩ : ∃ s, x = c170 1 0 0 s := by
      obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
      obtain ⟨hr, hp⟩ := mem_IA.mp (hJ hxJ)
      rw [ρ_170_c170] at hr
      rw [π_170_c170] at hp
      rw [α_170_c170] at hxa
      subst hr; subst hp
      exact ⟨s, by rw [(DartLean.SemiArtinianCompletion.zmod2_cases a).resolve_left hxa]⟩
    intro z hz
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective z
    obtain ⟨hr, hp⟩ := mem_IA.mp hz
    rw [ρ_170_c170] at hr
    rw [π_170_c170] at hp
    subst hr; subst hp
    have := J.smul_mem (c170 a' 0 0 s') hxJ
    rw [smul_eq_mul, c170_mul] at this
    have heq : c170 (a' * 1) (a' * 0 + 0 * 0) (0 * 0) (0 * s + s' * 1) = c170 a' 0 0 s' := by
      rw [c170_eq_iff]; refine ⟨by ring, by ring, by ring, by ring⟩
    rwa [heq] at this
  · refine Or.inl fun x hx => ?_
    push Not at hex
    exact mem_IS.mpr ⟨hex x hx, (mem_IA.mp (hJ hx)).1, (mem_IA.mp (hJ hx)).2⟩

theorem eq_bot_or_le_of_le_IS {J : Ideal R_170} (hJ : J ≤ IS) : J = ⊥ ∨ IS ≤ J := by
  by_cases hex : ∃ x ∈ J, x ≠ 0
  · refine Or.inr ?_
    obtain ⟨x, hxJ, hx0⟩ := hex
    obtain ⟨ha, hr, hp⟩ := mem_IS.mp (hJ hxJ)
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
    rw [α_170_c170] at ha
    rw [ρ_170_c170] at hr
    rw [π_170_c170] at hp
    subst ha; subst hr; subst hp
    have hs : s = 1 := by
      rcases DartLean.SemiArtinianCompletion.zmod2_cases s with rfl | rfl
      · exact absurd c170_zero.symm hx0
      · rfl
    subst hs
    intro z hz
    obtain ⟨ha', hr', hp'⟩ := mem_IS.mp hz
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective z
    rw [α_170_c170] at ha'
    rw [ρ_170_c170] at hr'
    rw [π_170_c170] at hp'
    subst ha'; subst hr'; subst hp'
    rcases DartLean.SemiArtinianCompletion.zmod2_cases s' with rfl | rfl
    · rw [← c170_zero]; exact J.zero_mem
    · exact hxJ
  · refine Or.inl (le_antisymm (fun x hx => ?_) bot_le)
    push Not at hex
    exact hex x hx

theorem uniserial_IA (J K : Ideal R_170) (hJ : J ≤ IA) (hK : K ≤ IA) : J ≤ K ∨ K ≤ J := by
  rcases le_or_le_of_le_IA hJ with hJs | hJfull
  · rcases le_or_le_of_le_IA hK with hKs | hKfull
    · rcases eq_bot_or_le_of_le_IS hJs with rfl | hJmin
      · exact Or.inl bot_le
      · exact Or.inr (hKs.trans hJmin)
    · exact Or.inl (hJ.trans hKfull)
  · exact Or.inr (hK.trans hJfull)

theorem le_or_le_of_le_IE {J : Ideal R_170} (hJ : J ≤ IE) : J ≤ IP ∨ IE ≤ J := by
  by_cases hex : ∃ x ∈ J, ρ_170 x ≠ 0
  · refine Or.inr ?_
    obtain ⟨x, hxJ, hxr⟩ := hex
    obtain ⟨p, rfl⟩ : ∃ p, x = c170 0 p 1 0 := by
      obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
      obtain ⟨ha, hs⟩ := mem_IE.mp (hJ hxJ)
      rw [α_170_c170] at ha
      rw [σ_170_c170] at hs
      rw [ρ_170_c170] at hxr
      subst ha; subst hs
      exact ⟨p, by rw [(DartLean.SemiArtinianCompletion.zmod2_cases r).resolve_left hxr]⟩
    intro z hz
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective z
    obtain ⟨ha, hs⟩ := mem_IE.mp hz
    rw [α_170_c170] at ha
    rw [σ_170_c170] at hs
    subst ha; subst hs
    have := J.smul_mem (c170 0 p' r' 0) hxJ
    rw [smul_eq_mul, c170_mul] at this
    have heq : c170 (0 * 0) (0 * p + p' * 1) (r' * 1) (r' * 0 + 0 * 0) = c170 0 p' r' 0 := by
      rw [c170_eq_iff]; refine ⟨by ring, by ring, by ring, by ring⟩
    rwa [heq] at this
  · refine Or.inl fun x hx => ?_
    push Not at hex
    exact mem_IP.mpr ⟨(mem_IE.mp (hJ hx)).1, hex x hx, (mem_IE.mp (hJ hx)).2⟩

theorem eq_bot_or_le_of_le_IP {J : Ideal R_170} (hJ : J ≤ IP) : J = ⊥ ∨ IP ≤ J := by
  by_cases hex : ∃ x ∈ J, x ≠ 0
  · refine Or.inr ?_
    obtain ⟨x, hxJ, hx0⟩ := hex
    obtain ⟨ha, hr, hs⟩ := mem_IP.mp (hJ hxJ)
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
    rw [α_170_c170] at ha
    rw [ρ_170_c170] at hr
    rw [σ_170_c170] at hs
    subst ha; subst hr; subst hs
    have hp : p = 1 := by
      rcases DartLean.SemiArtinianCompletion.zmod2_cases p with rfl | rfl
      · exact absurd c170_zero.symm hx0
      · rfl
    subst hp
    intro z hz
    obtain ⟨ha', hr', hs'⟩ := mem_IP.mp hz
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective z
    rw [α_170_c170] at ha'
    rw [ρ_170_c170] at hr'
    rw [σ_170_c170] at hs'
    subst ha'; subst hr'; subst hs'
    rcases DartLean.SemiArtinianCompletion.zmod2_cases p' with rfl | rfl
    · rw [← c170_zero]; exact J.zero_mem
    · exact hxJ
  · refine Or.inl (le_antisymm (fun x hx => ?_) bot_le)
    push Not at hex
    exact hex x hx

theorem uniserial_IE (J K : Ideal R_170) (hJ : J ≤ IE) (hK : K ≤ IE) : J ≤ K ∨ K ≤ J := by
  rcases le_or_le_of_le_IE hJ with hJs | hJfull
  · rcases le_or_le_of_le_IE hK with hKs | hKfull
    · rcases eq_bot_or_le_of_le_IP hJs with rfl | hJmin
      · exact Or.inl bot_le
      · exact Or.inr (hKs.trans hJmin)
    · exact Or.inl (hJ.trans hKfull)
  · exact Or.inr (hK.trans hJfull)

/-! ### The decomposition -/

/-- The two projective indecomposables, indexed by `Bool`. -/
def summand : Bool → Ideal R_170 := fun b => if b then IE else IA

theorem disjoint_IA_IE : Disjoint IA IE := by
  rw [disjoint_iff_inf_le]
  intro x hx
  obtain ⟨⟨hr, hp⟩, ⟨ha, hs⟩⟩ := hx
  exact Submodule.mem_bot _ |>.mpr (eq_of_coords ha hp hr hs)

theorem iSup_summand : (⨆ b, summand b) = ⊤ := by
  refine le_antisymm le_top ?_
  intro x _
  have hA : (c170 1 0 0 0 : R_170) ∈ summand false := by
    exact mem_IA.mpr ⟨ρ_170_c170 .., π_170_c170 ..⟩
  have hE : (c170 0 0 1 0 : R_170) ∈ summand true := by
    exact mem_IE.mpr ⟨α_170_c170 .., σ_170_c170 ..⟩
  have h1 : (1 : R_170) ∈ ⨆ b, summand b := by
    have : (1 : R_170) = c170 1 0 0 0 + c170 0 0 1 0 := by
      rw [c170_add, c170_one, c170_eq_iff]
      refine ⟨by ring, by ring, by ring, by ring⟩
    rw [this]
    exact Submodule.add_mem _ (le_iSup summand false hA) (le_iSup summand true hE)
  simpa using Submodule.smul_mem _ x h1

/-- **`PROP_000077` (serial) for `RING_000170`**, on the left. -/
@[dart_ring_property]
theorem P_77_left_R_170 : P_77.left R_170 := by
  refine ⟨Bool, summand, ?_, iSup_summand, ?_⟩
  · rw [iSupIndep_pair (i := false) (j := true) (by decide) (fun k => by cases k <;> simp)]
    exact disjoint_IA_IE
  · intro b J K hJ hK
    cases b
    · exact uniserial_IA J K hJ hK
    · exact uniserial_IE J K hJ hK

/-- **`PROP_000077` (serial) for `RING_000170`**, on the right. -/
@[dart_ring_property]
theorem P_77_right_R_170 : P_77.right R_170 :=
  P_77.well_defined revEquiv P_77_left_R_170

end R_170

end DartLean
