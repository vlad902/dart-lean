module

public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Injectivity.IkedaNakayamaNoetherian
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.RingTheorems.T_100046

@[expose] public section

universe u

namespace DartLean

/-! # `T_100190` — semiprime + ACC on right annihilators ⟹ nonsingular on both sides

**Citation** (`T_100190/CITE.yaml`): A. A. Tuganbaev, *Rings Close to Regular*, Kluwer (2002),
Lemma 13.3(3), p. 116.

No strengthening: the statement is the entry's.  The same-side half (ACC on right annihilators ⟹
right nonsingular) is `T_100046_2` (Mewborn–Winton); the new content is the opposite side,
`P_73_left_of_P_90_left_of_P_11`: **DCC on left annihilators (= ACC on right annihilators,
`T_120`) and semiprime ⟹ left nonsingular**.

Proof of the new half (Tuganbaev 13.3(1),(3)): among the left annihilators `l(F)` of finite
subsets `F` of the left singular ideal `Z`, DCC gives a minimal one; minimality forces
`l(F) ⊆ l(z)` for every `z ∈ Z`, and `l(F)` is a finite intersection of essential left ideals,
hence essential.  If `x ∈ Z` is nonzero, `l(F) ∩ R x` contains some `y ≠ 0`; then `y ∈ Z`, so
`y · s y = 0` for all `s` (`s y ∈ Z`), and semiprimeness gives `y = 0`. -/

variable {R : Type u} [Ring R]

/-- The left annihilator of a finite set of elements with essential left annihilators is
essential. -/
theorem isEssential_leftAnnihilator_finset (F : Finset R)
    (hF : ∀ z ∈ F, IsEssential (leftAnnihilator {z})) :
    IsEssential (leftAnnihilator (F : Set R)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have : leftAnnihilator ((∅ : Finset R) : Set R) = ⊤ := eq_top_iff.mpr fun y _ => by simp
    rw [this]
    exact isEssential_top
  | insert a s _ ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih fun z hz => hF z (Finset.mem_insert_of_mem hz)
    refine IsEssential.mono (fun y hy => ?_) (essential_inf h1 h2)
    rw [mem_leftAnnihilator]
    intro x hx
    rw [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact mem_leftAnnihilator_singleton.mp hy.1
    · exact hy.2 x hx

/-- **DCC on left annihilators + semiprime ⟹ left nonsingular** (Tuganbaev, *Rings Close to
Regular*, Lemma 13.3(1),(3), transcribed to the left). -/
theorem P_73_left_of_P_90_left_of_P_11 (h90 : P_90.left R) (h11 : P_11 R) : P_73.left R := by
  classical
  have hwf := wellFoundedLT_leftAnnSets h90
  -- the family of left annihilators of finite subsets of `Z`
  let S : Set (LeftAnnSets R) := {A | ∃ F : Finset R,
    (∀ z ∈ F, IsEssential (leftAnnihilator {z})) ∧ A.val = {a : R | ∀ x ∈ (F : Set R), a * x = 0}}
  have hS : S.Nonempty := ⟨⟨_, ⟨((∅ : Finset R) : Set R), rfl⟩⟩, ∅, by simp, rfl⟩
  obtain ⟨A, ⟨F, hFZ, hAF⟩, hmin⟩ := hwf.has_min S hS
  -- minimality: `l(F) ⊆ l(z)` for every `z ∈ Z`
  have hsub : ∀ z : R, IsEssential (leftAnnihilator {z}) → ∀ a ∈ leftAnnihilator (F : Set R),
      a * z = 0 := by
    intro z hz a ha
    let B : LeftAnnSets R := ⟨{a : R | ∀ x ∈ ((insert z F : Finset R) : Set R), a * x = 0},
      _, rfl⟩
    have hBS : B ∈ S := ⟨insert z F, fun w hw => by
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hz
      · exact hFZ w hw, rfl⟩
    have hBA : B ≤ A := by
      intro b hb
      rw [hAF]
      exact fun x hx => hb x (by simp [hx])
    have hAB : A ≤ B := by
      by_contra hc
      exact hmin B hBS (lt_of_le_of_ne hBA fun h => hc (h ▸ le_rfl))
    have : a ∈ A.val := by rw [hAF]; exact ha
    exact hAB this z (by simp)
  have hess := isEssential_leftAnnihilator_finset F hFZ
  intro x hx
  by_contra hx0
  have hne : Ideal.span ({x} : Set R) ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨y, ⟨hyA, hyx⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hne)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hyx
  refine hy0 (h11 _ fun s => ?_)
  rw [mul_assoc]
  exact hsub _ (isEssential_leftAnnihilator_mul (isEssential_leftAnnihilator_mul hx r) s) _ hyA

/-- **T_100190** (DaRT side codes `0 ∧ 3 ⟹ 1`): *semiprime ∧ ACC on right annihilators ⟹
nonsingular on both sides*. -/
@[dart_ring_theorem]
theorem T_100190 : P_11 R ∧ P_89.right R → P_73.left R ∧ P_73.right R := by
  rintro ⟨h11, h89⟩
  exact ⟨P_73_left_of_P_90_left_of_P_11 (T_120.mp h89) h11, T_100046_2 ⟨h89, h11⟩⟩

end DartLean
