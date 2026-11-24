module

public import DartLean.Slop.Rings.R_163.ACCPBuffer
public import DartLean.Slop.Rings.R_163.P_163
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Framework.StarChirality

@[expose] public section

namespace DartLean.R163ACCP

/-! # ACC on principal ideals of the McCoy ring

The argument reduces an arbitrary increasing chain to a finite set of
tower letters. The base alphabet is unrestricted.
-/

noncomputable def minLength (x : R_163) (hx : x ≠ 0) : ℕ := by
  classical
  exact (Phi163 x).support.inf' (by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    rw [Finsupp.support_eq_empty] at h
    exact hx (Phi163_eq_zero h)) List.length

lemma minLength_le {x : R_163} (hx : x ≠ 0) {w : List Let163}
    (hw : w ∈ (Phi163 x).support) : minLength x hx ≤ w.length := by
  classical
  exact Finset.inf'_le _ hw

lemma minLength_ge {x : R_163} (hx : x ≠ 0) {n : ℕ}
    (hn : ∀ w ∈ (Phi163 x).support, n ≤ w.length) : n ≤ minLength x hx := by
  classical
  exact Finset.le_inf' _ _ hn

lemma minLength_ge_of_positions (mark : Let163 → Bool) {x : R_163} (hx : x ≠ 0) {n : ℕ}
    (hn : InPositions mark (fun l => n ≤ l.length) x) : n ≤ minLength x hx := by
  apply minLength_ge hx
  intro w hw
  have hi := (Finsupp.mem_supported _ _).1 hn hw
  change n ≤ (positions mark w).length at hi
  simpa only [positions_length] using hi

lemma positions_minLength (mark : Let163 → Bool) {x : R_163} (hx : x ≠ 0) :
    InPositions mark (fun l => minLength x hx ≤ l.length) x := by
  rw [InPositions, Finsupp.mem_supported]
  intro w hw
  change minLength x hx ≤ (positions mark w).length
  rw [positions_length]
  exact minLength_le hx hw

lemma minLength_le_of_eq_mul {x y r : R_163} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : x = r * y) : minLength y hy ≤ minLength x hx := by
  let mark : Let163 → Bool := fun _ => false
  refine minLength_ge_of_positions mark hx ?_
  rw [he]
  exact positions_mul mark (fun u v _ hv => by simpa using Nat.le_add_left_of_le hv)
    (positions_all mark r) (positions_minLength mark hy)

lemma one_constant_of_eq_mul {x y r : R_163} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : x = r * y) (hl : minLength x hx = minLength y hy) :
    Phi163 r [] = 1 := by
  have hcases (c : ZMod 2) : c = 0 ∨ c = 1 := by decide +revert
  rcases hcases (Phi163 r []) with h₀ | h₁
  · let mark : Let163 → Bool := fun _ => false
    have hpos : InPositions mark (fun l => 1 ≤ l.length) r :=
      positive_length_of_constant_zero mark h₀
    have h : InPositions mark (fun l => 1 + minLength y hy ≤ l.length) x := by
      rw [he]
      exact positions_mul mark (fun u v hu hv => by simpa using Nat.add_le_add hu hv)
        hpos (positions_minLength mark hy)
    have hh := minLength_ge_of_positions mark hx h
    omega
  · exact h₁

def GeneratedChain (g : ℕ → R_163) : Prop :=
  ∀ n m : ℕ, n ≤ m → ∃ r, g n = r * g m

/-- Reduce a nonzero ascending chain to generators with one finite tower set.
Each projected generator generates the same principal ideal in the ambient ring. -/
theorem reduce_chain (g : ℕ → R_163) (hg₀ : ∀ n, g n ≠ 0) (hg : GeneratedChain g) :
    ∃ (n : ℕ) (S : Finset Let163) (h : ℕ → R_163),
      (∀ k, InPositions (discard S) Clear (h k)) ∧
      (∀ k, (∃ a, a * g (n + k) = h k) ∧ ∃ a, a * h k = g (n + k)) ∧
      (∀ k l : ℕ, k ≤ l → ∃ r, InPositions (discard S) Clear r ∧ h k = r * h l) := by
  classical
  let d (n : ℕ) := minLength (g n) (hg₀ n)
  have hex : ∃ k, ∃ n, d n = k := ⟨d 0, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec hex
  have hd (k : ℕ) : d (n + k) = d n := by
    apply le_antisymm
    · obtain ⟨r, hr⟩ := hg n (n + k) (Nat.le_add_right _ _)
      exact minLength_le_of_eq_mul (hg₀ _) (hg₀ _) hr
    · rw [hn]
      exact Nat.find_min' hex ⟨_, rfl⟩
  let S := visibleLetters (g n)
  let mark := discard S
  refine ⟨n, S, fun k => retract mark (g (n + k)), fun k => retract_clear mark _, ?_, ?_⟩
  · intro k
    obtain ⟨r, hr⟩ := hg n (n + k) (Nat.le_add_right _ _)
    apply exists_mul_retract_eq_and_eq_mul mark hr (initial_clear (g n))
    exact one_constant_of_eq_mul (hg₀ _) (hg₀ _) hr (hd k).symm
  · intro k l hkl
    obtain ⟨r, hr⟩ := hg (n + k) (n + l) (Nat.add_le_add_left hkl n)
    exact ⟨retract mark r, retract_clear mark _, by simpa only [retract_mul] using congrArg (retract mark) hr⟩

/-- A common finite-tower reduction and a reflected row model imply stationarity. -/
theorem chain_stationary
    (hmodel : ∀ T : Finset Let163, Nonempty (RowModel (retainedSubring T)))
    (g : ℕ → R_163) (hg₀ : ∀ n, g n ≠ 0) (hg : GeneratedChain g) :
    ∃ n : ℕ, ∀ j : ℕ, n ≤ j → Ideal.span {g n} = Ideal.span {g j} := by
  obtain ⟨i, T, h, hclear, heq, hstep⟩ := reduce_chain g hg₀ hg
  obtain ⟨M⟩ := hmodel T
  let h' (k : ℕ) : retainedSubring T := ⟨h k, hclear k⟩
  have hh' : ∀ k l : ℕ, k ≤ l → ∃ r, h' k = r * h' l := by
    intro k l hkl
    obtain ⟨r, hr, he⟩ := hstep k l hkl
    exact ⟨⟨r, hr⟩, Subtype.ext he⟩
  obtain ⟨k, hk⟩ := M.chain_stationary h' hh'
  refine ⟨i + k, fun j hj => le_antisymm ?_ ?_⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    obtain ⟨r, hr⟩ := hg _ _ hj
    exact ⟨r, hr.symm⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    let l := j - i
    have hlj : i + l = j := Nat.add_sub_of_le (by omega)
    have hkl : k ≤ l := by dsimp [l]; omega
    obtain ⟨r, hr⟩ := hk l hkl
    obtain ⟨a, ha⟩ := (heq k).1
    obtain ⟨b, hb⟩ := (heq l).2
    refine ⟨b * (r : R_163) * a, ?_⟩
    have hrr : (r : R_163) * h k = h l := congrArg Subtype.val hr
    rw [mul_assoc, mul_assoc, ha, hrr, hb, hlj]

theorem left_accp_of_rows
    (hmodel : ∀ T : Finset Let163, Nonempty (RowModel (retainedSubring T))) :
    P_88.left R_163 := by
  classical
  change WellFoundedGT {I : Ideal R_163 // I.IsPrincipal}
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro I
  by_cases hex : ∃ i, (I i).val ≠ ⊥
  · obtain ⟨i, hi⟩ := hex
    choose g hg using fun j => (I (i + j)).property.principal
    have hg₀ : ∀ j, g j ≠ 0 := by
      intro j hj
      have h : (I (i + j)).val = ⊥ := by simp [hg j, hj]
      apply hi
      exact le_antisymm (h ▸ I.monotone (Nat.le_add_right i j)) bot_le
    have hstep : GeneratedChain g := by
      intro n m hnm
      have hle : (I (i + n)).val ≤ (I (i + m)).val := I.monotone (Nat.add_le_add_left hnm i)
      rw [hg n, hg m, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton'] at hle
      obtain ⟨r, hr⟩ := hle
      exact ⟨r, hr.symm⟩
    obtain ⟨n, hn⟩ := chain_stationary hmodel g hg₀ hstep
    refine ⟨i + n, fun k hk => Subtype.ext ?_⟩
    have hki : i ≤ k := by omega
    rw [← Nat.add_sub_of_le hki, hg n, hg (k - i)]
    exact hn (k - i) (by omega)
  · refine ⟨0, fun k _ => Subtype.ext ?_⟩
    push Not at hex
    rw [hex 0, hex k]

end DartLean.R163ACCP

namespace DartLean

/-- ACC on principal left ideals of the McCoy ring. -/
@[dart_ring_property]
theorem P_88_left_R_163 : P_88.left R_163 :=
  R163ACCP.left_accp_of_rows R163ACCP.buffered_row_model

/-- The involution exchanges principal left and right ideals. -/
@[dart_ring_property]
theorem P_88_right_R_163 : P_88.right R_163 :=
  RingProperty.right_of_starRing starRing163 P_88_left_R_163

end DartLean
