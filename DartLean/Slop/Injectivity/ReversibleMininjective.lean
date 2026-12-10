module

public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.RingProperties.P_35.Def

@[expose] public section

universe u

namespace DartLean

/-! # Failure of right mininjectivity in a reversible ring

Let `R` be reversible (`ab = 0 → ba = 0`) and `kR` a minimal right ideal, `𝔪 = r(k) = l(k)`.
Then `R/𝔪` is a division ring, `𝔪 · l(𝔪) = 0`, and `R` is right mininjective at `k` iff
`l(𝔪) = Rk` (criterion: Nicholson–Yousif, *Mininjective rings*, J. Algebra 187 (1997),
Lemma 1.1).  If it fails there is `y ∈ l(𝔪) ∖ Rk`, and then `Rk ∩ Ry = 0`, `Rk` and `Ry` are
simple left ideals, and `l(y) = 𝔪 = l(k)`: a square `Rk ⊕ Ry` in the left socle.

Everything is proved elementwise.  With `Ann k u := ∀ m, k m = 0 → m u = 0` (`u` is killed by
`𝔪`): an element `c ∉ 𝔪` is left invertible modulo `𝔪`, so `Ann k u → u ∈ R (c u)` whenever
`c u ≠ 0` (`RevMin.inv`).  This argument is used for `T_101887`–`T_101891`.
-/

namespace RevMin

variable {R : Type u} [Ring R]

/-- The data of a failure of right mininjectivity in a reversible ring: `kR` minimal,
`y` with `r(k) ⊆ r(y)` but `y ∉ Rk`. -/
structure Setup (k y : R) : Prop where
  rev : ∀ a b : R, a * b = 0 → b * a = 0
  k_ne : k ≠ 0
  min : ∀ x : R, k * x ≠ 0 → ∃ z, k * x * z = k
  kill : ∀ m : R, k * m = 0 → m * y = 0
  y_nmem : y ∉ Ideal.span ({k} : Set R)

/-- `u` is killed by `𝔪 = r(k)`. -/
def Ann (k u : R) : Prop := ∀ m : R, k * m = 0 → m * u = 0

variable {k y : R}

theorem Ann.mul {u : R} (hu : Ann k u) (r : R) : Ann k (r * u) := by
  intro m hm
  rw [← mul_assoc]
  apply hu
  rw [← mul_assoc, hm, zero_mul]

theorem Ann.add {u v : R} (hu : Ann k u) (hv : Ann k v) : Ann k (u + v) := by
  intro m hm
  rw [mul_add, hu m hm, hv m hm, add_zero]

theorem ann_k (h : Setup k y) : Ann k k := fun _ hm => h.rev _ _ hm

theorem ann_y (h : Setup k y) : Ann k y := h.kill

theorem y_ne (h : Setup k y) : y ≠ 0 := by
  intro h0
  exact h.y_nmem (h0 ▸ Submodule.zero_mem _)

/-- Division-ring step: `c ∉ 𝔪` is left invertible modulo `𝔪`. -/
theorem inv (h : Setup k y) {c u : R} (hc : k * c ≠ 0) (hu : Ann k u) :
    ∃ w, w * (c * u) = u := by
  obtain ⟨z, hz⟩ := h.min c hc
  have hkz : k * z ≠ 0 := by
    intro h0
    have h1 : z * k = 0 := h.rev _ _ h0
    have h2 : c * z * k = 0 := by rw [mul_assoc, h1, mul_zero]
    have h3 := h.rev _ _ h2
    rw [← mul_assoc] at h3
    rw [hz] at h3
    exact h.k_ne h3
  obtain ⟨z', hz'⟩ := h.min z hkz
  have h1 : ∀ v, Ann k v → c * (z * v) = v := fun v hv => by
    have := hv (1 - c * z) (by rw [mul_sub, mul_one, ← mul_assoc, hz, sub_self])
    rw [sub_mul, one_mul, sub_eq_zero] at this
    rw [← mul_assoc]
    exact this.symm
  have h2 : ∀ v, Ann k v → z * (z' * v) = v := fun v hv => by
    have := hv (z * z' - 1) (by rw [mul_sub, mul_one, ← mul_assoc, hz', sub_self])
    rw [sub_mul, one_mul, sub_eq_zero] at this
    rw [← mul_assoc]
    exact this
  refine ⟨z, ?_⟩
  have h3 := h1 (z' * u) (hu.mul z')
  rw [h2 u hu] at h3
  rw [h3, h2 u hu]

/-- `Ru` is a simple left ideal when `𝔪 u = 0`, `u ≠ 0`. -/
theorem atom_span (h : Setup k y) {u : R} (hu0 : u ≠ 0) (hu : Ann k u) :
    IsAtom (Ideal.span ({u} : Set R)) := by
  refine ⟨fun hb => hu0 (Ideal.span_singleton_eq_bot.mp hb), fun N hN => ?_⟩
  by_contra hne
  obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp (hN.le hxN)
  have hkd : k * d ≠ 0 := fun h0 => hx0 (hu d h0)
  obtain ⟨w, hw⟩ := inv h hkd hu
  have hmem : u ∈ N := hw ▸ N.mul_mem_left w hxN
  exact absurd hN (not_lt_of_ge ((Ideal.span_singleton_le_iff_mem N).2 hmem))

theorem atom_k (h : Setup k y) : IsAtom (Ideal.span ({k} : Set R)) :=
  atom_span h h.k_ne (ann_k h)

theorem atom_y (h : Setup k y) : IsAtom (Ideal.span ({y} : Set R)) :=
  atom_span h (y_ne h) (ann_y h)

/-- `Rk ∩ Ry = 0`. -/
theorem inf_eq_bot (h : Setup k y) : Ideal.span ({k} : Set R) ⊓ Ideal.span ({y} : Set R) = ⊥ := by
  by_contra hne
  have h1 := ((atom_k h).le_iff.mp (inf_le_left : _ ≤ Ideal.span ({k} : Set R))).resolve_left hne
  have h2 := ((atom_y h).le_iff.mp (inf_le_right : Ideal.span ({k} : Set R) ⊓ _ ≤ _)).resolve_left
    hne
  apply h.y_nmem
  have : y ∈ Ideal.span ({k} : Set R) ⊓ Ideal.span ({y} : Set R) := by
    rw [h2]; exact Ideal.mem_span_singleton_self y
  rw [h1] at this
  exact this

theorem ann_of_mem_span (h : Setup k y) {u : R} (hu : u ∈ Ideal.span ({k} : Set R)) : Ann k u := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hu
  exact (ann_k h).mul c

theorem ann_of_mem_span' (h : Setup k y) {u : R} (hu : u ∈ Ideal.span ({y} : Set R)) : Ann k u := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hu
  exact (ann_y h).mul c

theorem ann_of_mem_sup (h : Setup k y) {u : R}
    (hu : u ∈ Ideal.span ({k} : Set R) ⊔ Ideal.span ({y} : Set R)) : Ann k u := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
  exact (ann_of_mem_span h ha).add (ann_of_mem_span' h hb)

/-- No simple left ideal contains both `Rk` and `Ry`. -/
theorem false_of_atom_ge (h : Setup k y) {A : Ideal R} (hA : IsAtom A)
    (hk : Ideal.span ({k} : Set R) ≤ A) (hy : Ideal.span ({y} : Set R) ≤ A) : False := by
  have h1 := (hA.le_iff.mp hk).resolve_left (atom_k h).1
  have h2 := (hA.le_iff.mp hy).resolve_left (atom_y h).1
  apply h.y_nmem
  rw [h1]
  exact h2 ▸ Ideal.mem_span_singleton_self y

/-- `l(y) ⊆ l(k)`. -/
theorem mul_k_eq_zero_of_mul_y (h : Setup k y) {x : R} (hx : x * y = 0) : x * k = 0 := by
  by_contra hxk
  have hkx : k * x ≠ 0 := fun h0 => hxk (h.rev _ _ h0)
  obtain ⟨w, hw⟩ := inv h hkx (ann_y h)
  rw [hx, mul_zero] at hw
  exact y_ne h hw.symm

theorem mul_y_eq_zero_of_mul_k (h : Setup k y) {x : R} (hx : x * k = 0) : x * y = 0 :=
  h.kill x (h.rev _ _ hx)

/-- Extract the data from a failure of right mininjectivity in a reversible ring. -/
theorem exists_setup (hrev : ∀ a b : R, a * b = 0 → b * a = 0) (h : ¬ P_179.right R) :
    ∃ k y : R, Setup k y := by
  change ¬ P_179.left Rᵐᵒᵖ at h
  rw [P_179_left_iff_elementwise] at h
  push Not at h
  obtain ⟨a, ha, b, hb, hnc⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, a = MulOpposite.op k := ⟨a.unop, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = MulOpposite.op y := ⟨b.unop, rfl⟩
  have hk0 : k ≠ 0 := by
    intro h0
    apply ha.1
    simp [h0]
  refine ⟨k, y, ⟨hrev, hk0, ?_, ?_, ?_⟩⟩
  · intro x hx
    have hle : (Ideal.span {MulOpposite.op x * MulOpposite.op k} : Ideal Rᵐᵒᵖ) ≤
        Ideal.span {MulOpposite.op k} := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op x, rfl⟩
    have hne' : (Ideal.span {MulOpposite.op x * MulOpposite.op k} : Ideal Rᵐᵒᵖ) ≠ ⊥ := by
      intro h0
      apply hx
      have := Ideal.span_singleton_eq_bot.mp h0
      rw [← MulOpposite.op_mul] at this
      exact MulOpposite.op_injective this
    have heq := (ha.le_iff.mp hle).resolve_left hne'
    have hk : MulOpposite.op k ∈
        (Ideal.span {MulOpposite.op x * MulOpposite.op k} : Ideal Rᵐᵒᵖ) := by
      rw [heq]; exact Ideal.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hk
    refine ⟨c.unop, ?_⟩
    have := congrArg MulOpposite.unop hc
    simpa using this
  · intro m hm
    have h1 : MulOpposite.op m * MulOpposite.op k = 0 := by
      rw [← MulOpposite.op_mul, hm, MulOpposite.op_zero]
    have := congrArg MulOpposite.unop (hb _ h1)
    have h2 : y * m = 0 := by simpa using this
    exact hrev _ _ h2
  · intro hy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hy
    exact hnc (MulOpposite.op c) (by rw [← MulOpposite.op_mul, hc])

end RevMin

end DartLean
