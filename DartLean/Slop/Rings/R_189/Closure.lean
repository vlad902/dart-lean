module

public import DartLean.Slop.Rings.R_189.Retract
public import DartLean.Slop.Rings.R_189.RegularLocalUnits
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section

namespace DartLean

/-! # Closed sets of points for a left ideal of `R_Y` (`RING_000189`)

`RY Y` is the subring `{x | π_Y x = x} ≅ ℚ + C(E_{F(Y)})` of `R_189`. Fix a left `RY Y`-ideal `L`
(`R_189.IsLIdeal (RY Y) L`). A set `W ⊆ ℝ` is *closed for `L`* when `π_W L ⊆ L`.

The point of this file is that closed sets are plentiful and small: `ClosureData` packages a
closure operator `cl` (monotone, commuting with directed unions, `#(cl S) ≤ max #S ℵ₀`) whose
values are closed. The key input is `mem_of_disjoint`: two witnesses over disjoint new points
force membership, by the orthogonality `R_189.mul_eq_zero_of_pi`.
-/

namespace R_189

open CohnPath Cardinal

/-- The subring `R_Y = {x | π_Y x = x}` of `R_189`. -/
def RY (Y : Set ℝ) : Subring R_189 where
  carrier := {x | pi Y x = x}
  mul_mem' {a b} ha hb := by
    change pi Y _ = _ at ha hb ⊢; rw [map_mul, ha, hb]
  one_mem' := map_one _
  add_mem' {a b} ha hb := by
    change pi Y _ = _ at ha hb ⊢; rw [map_add, ha, hb]
  zero_mem' := map_zero _
  neg_mem' {a} ha := by
    change pi Y _ = _ at ha ⊢; rw [map_neg, ha]

theorem mem_RY {Y : Set ℝ} {x : R_189} : x ∈ RY Y ↔ pi Y x = x := Iff.rfl

theorem RY_mono {Y Z : Set ℝ} (h : Y ⊆ Z) {x : R_189} (hx : x ∈ RY Y) : x ∈ RY Z := by
  rw [mem_RY] at hx ⊢
  rw [← hx, pi_pi_of_subset' h]

theorem pi_mem_RY (Y : Set ℝ) (x : R_189) : pi Y x ∈ RY Y := pi_idem Y x

theorem RY_reg (Y : Set ℝ) : ∀ a ∈ RY Y, ∃ z ∈ RY Y, a * z * a = a := by
  intro a ha
  obtain ⟨z, hz, h⟩ := exists_mul_mul_of_pi ha
  exact ⟨z, hz, h⟩

/-- `W` is closed for `L`. -/
def IsClosedFor (L : AddSubgroup R_189) (W : Set ℝ) : Prop := ∀ x ∈ L, pi W x ∈ L

variable {Y : Set ℝ} {L : AddSubgroup R_189}

/-- **Two witnesses over disjoint new points.** If `y = π_B x = π_B x'` with `x, x' ∈ L` carried
by `B ∪ D` and `B ∪ D'` respectively, and `D ∩ D' = ∅`, then `y ∈ L`. -/
theorem mem_of_disjoint (hL : R_189.IsLIdeal (RY Y) L) {B D D' : Set ℝ} (hDD : Disjoint D D')
    {x x' : R_189} (hx : x ∈ L) (hx' : x' ∈ L) (hxc : pi (B ∪ D) x = x)
    (hxc' : pi (B ∪ D') x' = x') (hy : pi B x = pi B x') : pi B x ∈ L := by
  obtain ⟨y, hydef⟩ : ∃ y, y = pi B x := ⟨_, rfl⟩
  rw [← hydef]
  rw [← hydef] at hy
  have hPQ : (B ∪ D) ∩ (B ∪ D') = B := by
    rw [← Set.union_inter_distrib_left, hDD.inter_eq, Set.union_empty]
  have hBP : B ⊆ B ∪ D := Set.subset_union_left
  have hBQ : B ⊆ B ∪ D' := Set.subset_union_left
  have hxY : pi Y x = x := hL.sub x hx
  have hyY : pi Y y = y := by rw [hydef, pi_pi, Set.inter_comm, ← pi_pi, hxY]
  obtain ⟨n, hn⟩ : ∃ n, n = x - y := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', n' = x' - y := ⟨_, rfl⟩
  have hnP : pi (B ∪ D) n = n := by
    rw [hn, map_sub, hxc, hydef, pi_pi_of_subset' hBP]
  have hnB : pi ((B ∪ D) ∩ (B ∪ D')) n = 0 := by
    rw [hPQ, hn, map_sub, hydef, pi_idem, sub_self]
  have hn'Q : pi (B ∪ D') n' = n' := by
    rw [hn', map_sub, hxc', hy, pi_pi_of_subset' hBQ]
  have hn'B : pi ((B ∪ D) ∩ (B ∪ D')) n' = 0 := by
    rw [hPQ, hn', map_sub, hy, pi_idem, sub_self]
  have hnPY : pi ((B ∪ D) ∩ Y) n = n := by
    rw [← pi_pi, hn, map_sub, hxY, hyY, ← hn, hnP]
  obtain ⟨z, hz, hnzn⟩ := exists_mul_mul_of_pi hnPY
  obtain ⟨m, hm⟩ : ∃ m, m = n * z := ⟨_, rfl⟩
  have hmn : m * n = n := by rw [hm, hnzn]
  have hmPY : pi ((B ∪ D) ∩ Y) m = m := by rw [hm, map_mul, hnPY, hz]
  have hmP : pi (B ∪ D) m = m := by
    rw [← hmPY, pi_pi_of_subset' Set.inter_subset_left]
  have hmB : pi ((B ∪ D) ∩ (B ∪ D')) m = 0 := by rw [hm, map_mul, hnB, zero_mul]
  have hmY : m ∈ RY Y := by
    rw [mem_RY, ← hmPY, pi_pi_of_subset' Set.inter_subset_right]
  have horth : m * n' = 0 := mul_eq_zero_of_pi hmP hmB hn'Q hn'B
  have hnL : n ∈ L := by
    have hx1 : x = n + y := by rw [hn]; abel
    have hx2 : x' = n' + y := by rw [hn']; abel
    have : n = m * (x - x') := by
      rw [hx1, hx2, mul_sub, mul_add, mul_add, horth, hmn]; abel
    rw [this]
    exact hL.mul m hmY _ (L.sub_mem hx hx')
  have : y = x - n := by rw [hn]; abel
  rw [this]
  exact L.sub_mem hx hnL

/-- **Countably many new points suffice.** For each finite `B` there is a countable `H B` such
that every witness carried by `B ∪ D`, with `D` avoiding `H B`, already projects into `L`. -/
theorem exists_H (hL : R_189.IsLIdeal (RY Y) L) (B : Finset ℝ) :
    ∃ H : Set ℝ, H.Countable ∧ ∀ x ∈ L, ∀ D : Finset ℝ, pi (↑B ∪ ↑D) x = x →
      Disjoint (↑D : Set ℝ) H → pi B x ∈ L := by
  classical
  -- the witnesses
  let Wit : R_189 → Prop := fun y =>
    y ∉ L ∧ ∃ x ∈ L, ∃ D : Finset ℝ, pi (↑B ∪ ↑D) x = x ∧ pi B x = y
  let Dy : R_189 → Finset ℝ := fun y =>
    if h : Wit y then Classical.choose (Classical.choose_spec h.2).2 else ∅
  have hDy : ∀ y, Wit y → ∃ x ∈ L, pi (↑B ∪ ↑(Dy y)) x = x ∧ pi B x = y := by
    intro y hy
    have h2 := Classical.choose_spec (Classical.choose_spec hy.2).2
    refine ⟨Classical.choose hy.2, (Classical.choose_spec hy.2).1, ?_⟩
    simp only [Dy, hy, ↓reduceDIte]
    exact h2
  refine ⟨⋃ y ∈ {y | Wit y}, (↑(Dy y) : Set ℝ), ?_, ?_⟩
  · have hc : {y | Wit y}.Countable := by
      refine (countable_fix (B.finite_toSet.countable)).mono ?_
      rintro y ⟨-, x, -, D, -, rfl⟩
      exact pi_idem _ x
    exact hc.biUnion fun y _ => (Dy y).finite_toSet.countable
  · intro x hx D hxD hdisj
    by_contra hy
    have hW : Wit (pi B x) := ⟨hy, x, hx, D, hxD, rfl⟩
    obtain ⟨x', hx', hx'c, hx'y⟩ := hDy _ hW
    refine hy (mem_of_disjoint hL ?_ hx hx' hxD hx'c hx'y.symm)
    exact Set.disjoint_of_subset_right
      (Set.subset_biUnion_of_mem (u := fun y => (↑(Dy y) : Set ℝ)) hW) hdisj

/-! ### The closure operator -/

/-- A closure operator built from a choice of `H`. -/
structure ClosureData (L : AddSubgroup R_189) where
  /-- The countable sets of "new points" attached to a finite set. -/
  H : Finset ℝ → Set ℝ
  countable : ∀ B, (H B).Countable
  prop : ∀ B : Finset ℝ, ∀ x ∈ L, ∀ D : Finset ℝ, pi (↑B ∪ ↑D) x = x →
    Disjoint (↑D : Set ℝ) (H B) → pi B x ∈ L

theorem nonempty_closureData (hL : R_189.IsLIdeal (RY Y) L) : Nonempty (ClosureData L) := by
  choose H hc hp using exists_H hL
  exact ⟨⟨H, hc, hp⟩⟩

namespace ClosureData

variable (C : ClosureData L)

/-- One step of the closure. -/
def step (T : Set ℝ) : Set ℝ := T ∪ ⋃ B ∈ {B : Finset ℝ | ↑B ⊆ T}, C.H B

/-- `n` steps. -/
def iter : ℕ → Set ℝ → Set ℝ
  | 0, S => S
  | n + 1, S => C.step (iter n S)

/-- The closure. -/
def cl (S : Set ℝ) : Set ℝ := ⋃ n, C.iter n S

theorem step_mono {S T : Set ℝ} (h : S ⊆ T) : C.step S ⊆ C.step T := by
  refine Set.union_subset_union h (Set.biUnion_subset_biUnion_left fun B hB => ?_)
  exact (hB : (↑B : Set ℝ) ⊆ S).trans h

theorem subset_step (S : Set ℝ) : S ⊆ C.step S := Set.subset_union_left

theorem iter_mono (n : ℕ) {S T : Set ℝ} (h : S ⊆ T) : C.iter n S ⊆ C.iter n T := by
  induction n with
  | zero => exact h
  | succ n ih => exact C.step_mono ih

theorem iter_le_succ (n : ℕ) (S : Set ℝ) : C.iter n S ⊆ C.iter (n + 1) S := C.subset_step _

theorem iter_monotone (S : Set ℝ) : Monotone fun n => C.iter n S :=
  monotone_nat_of_le_succ fun n => C.iter_le_succ n S

theorem subset_cl (S : Set ℝ) : S ⊆ C.cl S := Set.subset_iUnion (fun n => C.iter n S) 0

theorem cl_mono {S T : Set ℝ} (h : S ⊆ T) : C.cl S ⊆ C.cl T :=
  Set.iUnion_mono fun n => C.iter_mono n h

/-- A finite subset of `cl S` lies in some `iter n S`. -/
theorem exists_iter_of_finset (S : Set ℝ) (B : Finset ℝ) (hB : (↑B : Set ℝ) ⊆ C.cl S) :
    ∃ n, (↑B : Set ℝ) ⊆ C.iter n S := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a B _ ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at hB
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hB.1
      obtain ⟨n, hn⟩ := ih hB.2
      refine ⟨max m n, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨C.iter_monotone S (le_max_left m n) hm,
        hn.trans (C.iter_monotone S (le_max_right m n))⟩

/-- **The closure is closed.** -/
theorem isClosedFor_cl (S : Set ℝ) : IsClosedFor L (C.cl S) := by
  classical
  intro x hx
  obtain ⟨T, hT⟩ := exists_finite_pi_eq x
  set W := C.cl S
  let B : Finset ℝ := T.filter (· ∈ W)
  let D : Finset ℝ := T.filter (· ∉ W)
  have hBW : (↑B : Set ℝ) ⊆ W := fun a ha => (Finset.mem_filter.1 ha).2
  have hBD : (↑B : Set ℝ) ∪ ↑D = ↑T := by
    ext a
    simp only [B, D, Set.mem_union, Finset.mem_coe, Finset.mem_filter]
    tauto
  have hWT : W ∩ ↑T = ↑B := by
    ext a
    simp only [B, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
    tauto
  rw [pi_eq_pi_inter hT, hWT]
  obtain ⟨n, hn⟩ := C.exists_iter_of_finset S B hBW
  refine C.prop B x hx D (by rw [hBD]; exact hT) ?_
  rw [Set.disjoint_left]
  intro a haD haH
  have haW : a ∈ W := by
    refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
    exact Or.inr (Set.mem_biUnion (x := B) hn haH)
  exact (Finset.mem_filter.1 haD).2 haW

/-- **The closure commutes with directed unions.** -/
theorem cl_sUnion {𝒮 : Set (Set ℝ)} (hdir : DirectedOn (· ⊆ ·) 𝒮) (hne : 𝒮.Nonempty) :
    C.cl (⋃₀ 𝒮) = ⋃ S ∈ 𝒮, C.cl S := by
  classical
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun S hS => C.cl_mono
    (Set.subset_sUnion_of_mem hS))
  -- each `iter n (⋃₀ 𝒮)` is the directed union of the `iter n S`
  have key : ∀ n, C.iter n (⋃₀ 𝒮) ⊆ ⋃ S ∈ 𝒮, C.iter n S := by
    intro n
    induction n with
    | zero =>
        intro a ha
        obtain ⟨S, hS, haS⟩ := Set.mem_sUnion.1 ha
        exact Set.mem_biUnion hS haS
    | succ n ih =>
        intro a ha
        rcases ha with ha | ha
        · obtain ⟨S, hS, haS⟩ := Set.mem_iUnion₂.1 (ih ha)
          exact Set.mem_biUnion hS (C.subset_step _ haS)
        · obtain ⟨B, hB, haB⟩ := Set.mem_iUnion₂.1 ha
          -- `B` lies in a single `iter n S`
          have hfin : ∀ B' : Finset ℝ, (↑B' : Set ℝ) ⊆ ⋃ S ∈ 𝒮, C.iter n S →
              ∃ S ∈ 𝒮, (↑B' : Set ℝ) ⊆ C.iter n S := by
            intro B'
            induction B' using Finset.induction_on with
            | empty =>
                intro _
                obtain ⟨S, hS⟩ := hne
                exact ⟨S, hS, by simp⟩
            | insert b B' _ ih' =>
                intro hB'
                rw [Finset.coe_insert, Set.insert_subset_iff] at hB'
                obtain ⟨S₁, hS₁, hb⟩ := Set.mem_iUnion₂.1 hB'.1
                obtain ⟨S₂, hS₂, hB₂⟩ := ih' hB'.2
                obtain ⟨S₃, hS₃, h13, h23⟩ := hdir S₁ hS₁ S₂ hS₂
                refine ⟨S₃, hS₃, ?_⟩
                rw [Finset.coe_insert, Set.insert_subset_iff]
                exact ⟨C.iter_mono n h13 hb, hB₂.trans (C.iter_mono n h23)⟩
          obtain ⟨S, hS, hBS⟩ := hfin B ((hB : (↑B : Set ℝ) ⊆ _).trans ih)
          exact Set.mem_biUnion hS (Or.inr (Set.mem_biUnion (x := B) hBS haB))
  intro a ha
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
  obtain ⟨S, hS, haS⟩ := Set.mem_iUnion₂.1 (key n hn)
  exact Set.mem_biUnion hS (Set.mem_iUnion.2 ⟨n, haS⟩)

/-! ### Size of the closure -/

theorem mk_finsets_le (T : Set ℝ) : #{B : Finset ℝ | (↑B : Set ℝ) ⊆ T} ≤ max ℵ₀ #T := by
  classical
  refine le_trans ?_ (mk_list_le_max T)
  have : {B : Finset ℝ | (↑B : Set ℝ) ⊆ T} ⊆
      Set.range (fun l : List T => (l.map Subtype.val).toFinset) := by
    intro B hB
    refine ⟨B.toList.attach.map fun b => ⟨b.val, hB (Finset.mem_toList.1 b.property)⟩, ?_⟩
    ext a
    simp
  exact (Cardinal.mk_le_mk_of_subset this).trans Cardinal.mk_range_le

theorem mk_step_le (T : Set ℝ) : #(C.step T) ≤ max ℵ₀ #T := by
  refine (Cardinal.mk_union_le _ _).trans ?_
  have h1 : #(⋃ B ∈ {B : Finset ℝ | (↑B : Set ℝ) ⊆ T}, C.H B) ≤ max ℵ₀ #T := by
    refine (Cardinal.mk_biUnion_le _ _).trans ?_
    have h2 : (⨆ B : {B : Finset ℝ | (↑B : Set ℝ) ⊆ T}, #(C.H B.val)) ≤ ℵ₀ :=
      ciSup_le' fun B => Cardinal.mk_le_aleph0_iff.2 (C.countable B.val).to_subtype
    calc _ ≤ max ℵ₀ #T * ℵ₀ := mul_le_mul' (mk_finsets_le T) h2
      _ ≤ max ℵ₀ #T := by
        refine (Cardinal.mul_le_max _ _).trans ?_
        simp
  refine (add_le_add (le_max_right ℵ₀ #T) h1).trans ?_
  rw [Cardinal.add_eq_self (le_max_left _ _)]

theorem mk_iter_le (n : ℕ) (S : Set ℝ) : #(C.iter n S) ≤ max ℵ₀ #S := by
  induction n with
  | zero => exact le_max_right _ _
  | succ n ih =>
      refine (C.mk_step_le _).trans (max_le (le_max_left _ _) ih)

/-- **The closure is small.** -/
theorem mk_cl_le (S : Set ℝ) : #(C.cl S) ≤ max ℵ₀ #S := by
  refine (Cardinal.mk_iUnion_le _).trans ?_
  have h : (⨆ n, #(C.iter n S)) ≤ max ℵ₀ #S := ciSup_le' fun n => C.mk_iter_le n S
  calc _ ≤ ℵ₀ * max ℵ₀ #S := mul_le_mul' (by simp) h
    _ ≤ max ℵ₀ #S := by
      refine (Cardinal.mul_le_max _ _).trans ?_
      simp

end ClosureData

end R_189

end DartLean
