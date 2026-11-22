module

public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs

@[expose] public section

namespace DartLean

universe u v

/-! # Šter's generalization of Bergman's ring: `S(A, F)`

J. Šter, *The clean property is not a Morita invariant*, J. Algebra **420** (2014) 15–38, §4:

> We begin with an algebra `A` over a field `F`.  Denote by `M_ℕ(A)` the ring of all
> countably-infinite matrices over `A` with finite columns.  Define
> `S(A, F) = {A = (aᵢⱼ) ∈ M_ℕ(A) | there exists h(A) ≥ 0 such that aᵢⱼ = a_{i+1,j+1} ∈ F for all
> `i ≥ h(A) + 1`, `j ≥ 1`}.  Then `S(A, F)` is a subring of `M_ℕ(A)`.  Note that, when `A = F`,
> the above definition coincides with Bergman's ring as given in [Šter, *Corner rings of a clean
> ring need not be clean*, Example 3.1].

That last sentence is why this file is generic: `S(F, F)` is DaRT's `RING_000070`
(`Slop/Rings/R_70/Def.lean` builds it over `ℚ`; `Slop/Rings/R_67/Def.lean` needs it over a field
of characteristic 2) and `S(C, F)` for Šter's corner ring `C` is DaRT's `RING_000083`.

## The model, and how "subring" is proved

`M_ℕ(A)`, the column-finite matrices, is `Module.End Aᵐᵒᵖ (ℕ →₀ A)` — the endomorphisms of the
free **right** `A`-module on `ℕ`, with `entry f i j = f (e j) i` (column `j` is the image of the
`j`-th basis vector, and column-finiteness is automatic because `f (e j)` is a `Finsupp`).
Indices are `0`-based; Šter's `j ≥ 1` is "all columns".

The defining condition splits into two independent halves, and each is closed under the ring
operations for its own reason:

* **`IsToeplitzTail`** (`aᵢⱼ = a_{i+1,j+1}` eventually) — exactly as in `RING_000070`, through
  the defect operator `Φ f = σ f τ − f` (`σ : eⱼ ↦ e_{j+1}`, `τ : e_{j+1} ↦ eⱼ`, `e₀ ↦ e₀`,
  `τσ = 1`): `f` has a Toeplitz tail iff `Φ f` has only finitely many nonzero rows
  (`isToeplitzTail_iff_exists_rowsVanish`), and `Φ (fg) = f·Φg + Φf·g + Φf·Φg`, whose three
  summands all have that finite-rank property.
* **`IsFTail`** (the tail entries lie in `F·1`) — because `entry (fg) i j = ∑ₖ aᵢₖ bₖⱼ` and, for
  `i` past the finitely many rows in which the finitely many columns `k < h(g)` of `f` are
  nonzero, every surviving term is a product of two elements of `F·1`.  This is the only place
  the *columns* of `f` being finite is used for this half.

Nothing here needs `F` to be a field or `A` to be an `F`-algebra beyond having a central copy of
`F`: `[CommRing F] [Algebra F A]`.
-/

namespace SterS

variable {A : Type u} [Ring A]

/-- `A^{(ℕ)}`, the free right `A`-module of columns. -/
abbrev W (A : Type u) [Ring A] : Type u := ℕ →₀ A

/-- `M_ℕ(A)`, the column-finite `ω × ω` matrices over `A`. -/
abbrev E (A : Type u) [Ring A] : Type u := Module.End Aᵐᵒᵖ (W A)

/-- The `j`-th basis column. -/
noncomputable def e (j : ℕ) : W A := Finsupp.single j 1

/-- The `(i, j)` entry of the matrix of `f`. -/
noncomputable def entry (f : E A) (i j : ℕ) : A := f (e j) i

theorem entry_def (f : E A) (i j : ℕ) : entry f i j = f (e j) i := rfl

@[simp] theorem entry_add (f g : E A) (i j : ℕ) :
    entry (f + g) i j = entry f i j + entry g i j := rfl

@[simp] theorem entry_neg (f : E A) (i j : ℕ) : entry (-f) i j = -entry f i j := rfl

@[simp] theorem entry_sub (f g : E A) (i j : ℕ) :
    entry (f - g) i j = entry f i j - entry g i j := rfl

@[simp] theorem entry_zero (i j : ℕ) : entry (0 : E A) i j = 0 := rfl

theorem entry_one (i j : ℕ) : entry (1 : E A) i j = if j = i then 1 else 0 := by
  simp [entry, e, Finsupp.single_apply]

/-- Expanding `v` over the basis: `v = ∑ⱼ eⱼ · vⱼ`. -/
theorem sum_smul_e (v : W A) : (v.sum fun j c => (MulOpposite.op c) • e j) = v := by
  simp [e, Finsupp.smul_single, Finsupp.sum_single]

/-- **The action, entrywise**: `(f v)ᵢ = ∑ⱼ aᵢⱼ vⱼ`, a finite sum over the support of `v`. -/
theorem apply_eq_sum (f : E A) (v : W A) (i : ℕ) :
    f v i = ∑ j ∈ v.support, entry f i j * v j := by
  conv_lhs => rw [← sum_smul_e v]
  rw [map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

/-- **The matrix product, entrywise.** -/
theorem entry_mul (f g : E A) (i j : ℕ) :
    entry (f * g) i j = ∑ k ∈ (g (e j)).support, entry f i k * entry g k j :=
  apply_eq_sum f (g (e j)) i

/-! ### Rows that vanish -/

/-- Every row of `f` from the `n`-th on is zero. -/
def RowsVanish (n : ℕ) (f : E A) : Prop := ∀ v : W A, ∀ i, n ≤ i → f v i = 0

theorem RowsVanish.entry {n : ℕ} {f : E A} (H : RowsVanish n f) {i : ℕ} (hi : n ≤ i) (j : ℕ) :
    entry f i j = 0 := H _ i hi

theorem rowsVanish_of_entry {n : ℕ} {f : E A} (H : ∀ i j, n ≤ i → entry f i j = 0) :
    RowsVanish n f := by
  intro v i hi
  rw [apply_eq_sum f v i]
  exact Finset.sum_eq_zero fun j _ => by rw [H i j hi, zero_mul]

theorem RowsVanish.mono {n m : ℕ} {f : E A} (H : RowsVanish n f) (hnm : n ≤ m) :
    RowsVanish m f := fun v i hi => H v i (le_trans hnm hi)

theorem RowsVanish.add {n m : ℕ} {f g : E A} (H : RowsVanish n f) (K : RowsVanish m g) :
    RowsVanish (max n m) (f + g) := by
  intro v i hi
  have h1 := H v i (le_trans (le_max_left n m) hi)
  have h2 := K v i (le_trans (le_max_right n m) hi)
  simp [h1, h2]

theorem RowsVanish.neg {n : ℕ} {f : E A} (H : RowsVanish n f) : RowsVanish n (-f) := by
  intro v i hi
  simp [H v i hi]

theorem RowsVanish.mul_right {n : ℕ} {f : E A} (H : RowsVanish n f) (g : E A) :
    RowsVanish n (f * g) := fun v i hi => H (g v) i hi

/-- **Where column-finiteness is used.**  If rows `≥ n` of `u` vanish then `u v` lies in the span
of `e₀, …, e_{n-1}`, so `f (u v)` lies in the span of the first `n` columns of `f`, each of which
is finitely supported. -/
theorem exists_rowsVanish_mul (f : E A) {n : ℕ} {u : E A} (hu : RowsVanish n u) :
    ∃ m, RowsVanish m (f * u) := by
  classical
  set S : Finset ℕ := (Finset.range n).biUnion fun k => (f (e k)).support with hS
  refine ⟨S.sup id + 1, fun v i hi => ?_⟩
  set w : W A := u v with hw
  have hwsupp : ∀ j ∈ w.support, j < n := by
    intro j hj
    by_contra hcon
    exact (Finsupp.mem_support_iff.1 hj) (hu v j (Nat.not_lt.1 hcon))
  change f w i = 0
  rw [apply_eq_sum f w i]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ∉ (f (e j)).support := by
    intro hmem
    have : i ∈ S := Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (hwsupp j hj), hmem⟩
    have hle : i ≤ S.sup id := Finset.le_sup (f := id) this
    omega
  rw [entry_def, Finsupp.notMem_support_iff.1 hij, zero_mul]

/-! ### The two shifts and the defect operator -/

/-- `σ : eⱼ ↦ e_{j+1}`: multiplying on the left moves every row down by one. -/
noncomputable def shiftUp : E A := Finsupp.lmapDomain A Aᵐᵒᵖ (· + 1)

/-- `τ : e₀ ↦ e₀`, `e_{j+1} ↦ eⱼ`. -/
noncomputable def shiftDown : E A := Finsupp.lmapDomain A Aᵐᵒᵖ Nat.pred

@[simp] theorem shiftUp_single (j : ℕ) (c : A) :
    (shiftUp : E A) (Finsupp.single j c) = Finsupp.single (j + 1) c := by
  simp [shiftUp, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

@[simp] theorem shiftDown_single (j : ℕ) (c : A) :
    (shiftDown : E A) (Finsupp.single j c) = Finsupp.single j.pred c := by
  simp [shiftDown, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem shiftUp_apply (w : W A) (i : ℕ) : (shiftUp : E A) w (i + 1) = w i := by
  simpa [shiftUp, Finsupp.lmapDomain_apply] using
    Finsupp.mapDomain_apply_of_injective (f := fun j : ℕ => j + 1) (add_left_injective 1) w i

theorem shiftUp_apply_zero (w : W A) : (shiftUp : E A) w 0 = 0 := by
  refine Finsupp.mapDomain_of_notMem_range (f := fun j : ℕ => j + 1) w 0 ?_
  rintro ⟨j, hj⟩
  simp at hj

theorem ext_of_single {f g : E A}
    (h : ∀ (j : ℕ) (c : A), f (Finsupp.single j c) = g (Finsupp.single j c)) : f = g :=
  Finsupp.lhom_ext h

theorem shiftDown_mul_shiftUp : (shiftDown : E A) * shiftUp = 1 := by
  refine ext_of_single fun j c => ?_
  simp [mul_apply_eq_comp]

/-- `Φ f = σ f τ − f`, whose `(i+1, j+1)` entry is `aᵢⱼ − a_{i+1,j+1}`. -/
noncomputable def Φ (f : E A) : E A := shiftUp * f * shiftDown - f

theorem entry_shiftUp_mul_mul_shiftDown (f : E A) (i j : ℕ) :
    entry (shiftUp * f * shiftDown) (i + 1) j = entry f i j.pred := by
  change (shiftUp : E A) (f ((shiftDown : E A) (e j))) (i + 1) = _
  rw [e, shiftDown_single, shiftUp_apply]
  rfl

theorem entry_Φ (f : E A) (i j : ℕ) :
    entry (Φ f) (i + 1) (j + 1) = entry f i j - entry f (i + 1) (j + 1) := by
  rw [Φ, entry_sub, entry_shiftUp_mul_mul_shiftDown]
  rfl

theorem entry_Φ_zero_col (f : E A) (i : ℕ) :
    entry (Φ f) (i + 1) 0 = entry f i 0 - entry f (i + 1) 0 := by
  rw [Φ, entry_sub, entry_shiftUp_mul_mul_shiftDown]
  rfl

theorem Φ_add (f g : E A) : Φ (f + g) = Φ f + Φ g := by
  simp only [Φ]
  noncomm_ring

theorem Φ_zero : Φ (0 : E A) = 0 := by
  rw [Φ, mul_zero, zero_mul]
  exact sub_zero (0 : E A)

theorem Φ_neg (f : E A) : Φ (-f) = -Φ f := by
  have h1 : (shiftUp : E A) * (-f) * shiftDown = -(shiftUp * f * shiftDown) := by
    refine LinearMap.ext fun v => ?_
    simp [mul_apply_eq_comp]
  rw [Φ, Φ, h1]
  abel

/-- The cocycle identity `Φ (f g) = f · Φ g + Φ f · g + Φ f · Φ g`, from `τσ = 1`. -/
theorem Φ_mul (f g : E A) : Φ (f * g) = f * Φ g + Φ f * g + Φ f * Φ g := by
  have hkey : (shiftUp : E A) * (f * g) * shiftDown
      = (shiftUp * f * shiftDown) * (shiftUp * g * shiftDown) := by
    calc (shiftUp : E A) * (f * g) * shiftDown
        = shiftUp * f * (shiftDown * shiftUp) * g * shiftDown := by
          rw [shiftDown_mul_shiftUp, mul_one]
          noncomm_ring
      _ = (shiftUp * f * shiftDown) * (shiftUp * g * shiftDown) := by noncomm_ring
  have hfa : f + Φ f = shiftUp * f * shiftDown := by rw [Φ]; abel
  have hga : g + Φ g = shiftUp * g * shiftDown := by rw [Φ]; abel
  have hexp : f * Φ g + Φ f * g + Φ f * Φ g = (f + Φ f) * (g + Φ g) - f * g := by noncomm_ring
  rw [hexp, hfa, hga, ← hkey, Φ]

/-! ### The Toeplitz tail -/

/-- Šter's shift condition: `aᵢⱼ = a_{i+1,j+1}` for all `i` past some `h` and all `j`. -/
def IsToeplitzTail (f : E A) : Prop :=
  ∃ h : ℕ, ∀ i j : ℕ, h ≤ i → entry f (i + 1) (j + 1) = entry f i j

/-- **The operator form**: `f` has a Toeplitz tail iff `Φ f` has only finitely many nonzero rows.
Left to right uses column-finiteness of column `0`; right to left is the entry formula for `Φ`. -/
theorem isToeplitzTail_iff_exists_rowsVanish (f : E A) :
    IsToeplitzTail f ↔ ∃ n, RowsVanish n (Φ f) := by
  constructor
  · rintro ⟨n, hn⟩
    classical
    set c := (f (e 0)).support.sup id with hc
    refine ⟨max (n + 1) (c + 2), rowsVanish_of_entry fun i j hi => ?_⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hi'n : n ≤ i' := by
      have := le_trans (le_max_left (n + 1) (c + 2)) hi
      omega
    match j with
    | 0 =>
        have hcol : ∀ k, c < k → entry f k 0 = 0 := by
          intro k hk
          have : k ∉ (f (e 0)).support := by
            intro hmem
            have hle : k ≤ (f (e 0)).support.sup id := Finset.le_sup (f := id) hmem
            omega
          simpa [entry] using Finsupp.notMem_support_iff.1 this
        have h1 : c < i' := by
          have := le_trans (le_max_right (n + 1) (c + 2)) hi
          omega
        rw [entry_Φ_zero_col, hcol i' h1, hcol (i' + 1) (by omega), sub_zero]
    | (j + 1) =>
        rw [entry_Φ, hn i' j hi'n, sub_self]
  · rintro ⟨n, hn⟩
    refine ⟨n, fun i j hi => ?_⟩
    have := hn.entry (le_trans hi (Nat.le_succ i)) (j + 1)
    rw [entry_Φ] at this
    rw [← sub_eq_zero]
    rw [← neg_eq_zero, neg_sub]
    exact this

theorem isToeplitzTail_zero : IsToeplitzTail (0 : E A) := ⟨0, fun _ _ _ => rfl⟩

theorem isToeplitzTail_one : IsToeplitzTail (1 : E A) := by
  refine ⟨0, fun i j _ => ?_⟩
  rw [entry_one, entry_one]
  by_cases h : j = i <;> simp [h]

theorem IsToeplitzTail.add {f g : E A} (hf : IsToeplitzTail f) (hg : IsToeplitzTail g) :
    IsToeplitzTail (f + g) := by
  obtain ⟨n, hn⟩ := (isToeplitzTail_iff_exists_rowsVanish f).1 hf
  obtain ⟨m, hm⟩ := (isToeplitzTail_iff_exists_rowsVanish g).1 hg
  refine (isToeplitzTail_iff_exists_rowsVanish _).2 ⟨max n m, ?_⟩
  rw [Φ_add]
  exact hn.add hm

theorem IsToeplitzTail.neg {f : E A} (hf : IsToeplitzTail f) : IsToeplitzTail (-f) := by
  obtain ⟨n, hn⟩ := (isToeplitzTail_iff_exists_rowsVanish f).1 hf
  refine (isToeplitzTail_iff_exists_rowsVanish _).2 ⟨n, ?_⟩
  rw [Φ_neg]
  exact hn.neg

theorem IsToeplitzTail.mul {f g : E A} (hf : IsToeplitzTail f) (hg : IsToeplitzTail g) :
    IsToeplitzTail (f * g) := by
  obtain ⟨n, hn⟩ := (isToeplitzTail_iff_exists_rowsVanish f).1 hf
  obtain ⟨m, hm⟩ := (isToeplitzTail_iff_exists_rowsVanish g).1 hg
  obtain ⟨p, hp⟩ := exists_rowsVanish_mul f hm
  refine (isToeplitzTail_iff_exists_rowsVanish _).2 ⟨max (max p n) n, ?_⟩
  rw [Φ_mul]
  exact ((hp.add (hn.mul_right g)).add (hn.mul_right (Φ g))).mono (by
    simp only [max_le_iff]
    omega)

/-! ### The `F`-valued tail -/

variable (F : Type v) [CommRing F] [Algebra F A]

/-- Šter's second requirement: the tail entries lie in `F = F·1 ⊆ A`. -/
def IsFTail (f : E A) : Prop :=
  ∃ h : ℕ, ∀ i j : ℕ, h ≤ i → entry f i j ∈ (algebraMap F A).range

variable {F}

theorem isFTail_zero : IsFTail F (0 : E A) := ⟨0, fun _ _ _ => Subring.zero_mem _⟩

theorem isFTail_one : IsFTail F (1 : E A) := by
  refine ⟨0, fun i j _ => ?_⟩
  rw [entry_one]
  split
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

theorem IsFTail.add {f g : E A} (hf : IsFTail F f) (hg : IsFTail F g) : IsFTail F (f + g) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  exact ⟨max n m, fun i j hi => by
    rw [entry_add]
    exact Subring.add_mem _ (hn i j (le_trans (le_max_left n m) hi))
      (hm i j (le_trans (le_max_right n m) hi))⟩

theorem IsFTail.neg {f : E A} (hf : IsFTail F f) : IsFTail F (-f) := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, fun i j hi => by rw [entry_neg]; exact Subring.neg_mem _ (hn i j hi)⟩

/-- Past the finitely many rows in which the first `n` columns of `f` are nonzero, all those
entries vanish. -/
theorem exists_entry_eq_zero_of_lt (f : E A) (n : ℕ) :
    ∃ N : ℕ, ∀ i k : ℕ, N ≤ i → k < n → entry f i k = 0 := by
  classical
  set S : Finset ℕ := (Finset.range n).biUnion fun k => (f (e k)).support with hS
  refine ⟨S.sup id + 1, fun i k hi hk => ?_⟩
  have hik : i ∉ (f (e k)).support := by
    intro hmem
    have : i ∈ S := Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, hmem⟩
    have hle : i ≤ S.sup id := Finset.le_sup (f := id) this
    omega
  exact Finsupp.notMem_support_iff.1 hik

theorem IsFTail.mul {f g : E A} (hf : IsFTail F f) (hg : IsFTail F g) : IsFTail F (f * g) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  obtain ⟨N, hN⟩ := exists_entry_eq_zero_of_lt f m
  refine ⟨max n N, fun i j hi => ?_⟩
  rw [entry_mul]
  refine Subring.sum_mem _ fun k _ => ?_
  by_cases hk : k < m
  · rw [hN i k (le_trans (le_max_right n N) hi) hk, zero_mul]
    exact Subring.zero_mem _
  · exact Subring.mul_mem _ (hn i k (le_trans (le_max_left n N) hi))
      (hm k j (Nat.not_lt.1 hk))

/-! ### The ring -/

variable (A F)

/-- **Šter's ring `S(A, F)`**, as a subring of the column-finite matrices over `A`. -/
noncomputable def sub : Subring (E A) where
  carrier := {f | IsToeplitzTail f ∧ IsFTail F f}
  one_mem' := ⟨isToeplitzTail_one, isFTail_one⟩
  zero_mem' := ⟨isToeplitzTail_zero, isFTail_zero⟩
  mul_mem' := fun hf hg => ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  neg_mem' := fun hf => ⟨hf.1.neg, hf.2.neg⟩

variable {A F}

theorem mem_sub {f : E A} : f ∈ sub A F ↔ IsToeplitzTail f ∧ IsFTail F f := Iff.rfl

/-- Matrices with only finitely many nonzero rows are in `S(A, F)` when `A = F·1`; in general
they satisfy the Toeplitz half (both sides of Šter's equation are `0` from that row on). -/
theorem isToeplitzTail_of_rowsVanish {n : ℕ} {f : E A} (h : RowsVanish n f) :
    IsToeplitzTail f :=
  ⟨n, fun i j hi => by rw [h.entry (by omega) (j + 1), h.entry hi j]⟩

/-! ### Scalar matrices and matrices with finitely many nonzero entries

These are not part of `S(A, F)`; they are the two ingredients DaRT's `RING_000067` adds on top of
it (`R = T + F ⊆ M_ω(R₇₀)`), and they live here because they are facts about `M_ℕ(A)`. -/

/-- Left multiplication by `a`, as a map of right `A`-modules. -/
def diagLM (a : A) : A →ₗ[Aᵐᵒᵖ] A where
  toFun x := a * x
  map_add' := mul_add a
  map_smul' r x := (mul_assoc a x r.unop).symm

/-- The scalar matrix `a·1`: left multiplication by `a` on every coordinate.  (No centrality is
needed — the left multiplications are a copy of `A` inside the endomorphisms of the *right*
module.) -/
noncomputable def diag (a : A) : E A := Finsupp.mapRange.linearMap (diagLM a)

@[simp] theorem diag_single (a : A) (j : ℕ) (c : A) :
    diag a (Finsupp.single j c) = Finsupp.single j (a * c) := by
  simp [diag, diagLM, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]

theorem diag_apply (a : A) (v : W A) (i : ℕ) : diag a v i = a * v i := rfl

/-- `a ↦ a·1` is a ring homomorphism `A → M_ℕ(A)`. -/
noncomputable def diagHom : A →+* E A where
  toFun := diag
  map_one' := ext_of_single fun j c => by simp
  map_mul' a b := ext_of_single fun j c => by
    simp [mul_apply_eq_comp, mul_assoc]
  map_zero' := ext_of_single fun j c => by simp
  map_add' a b := ext_of_single fun j c => by
    simp [add_mul]

@[simp] theorem diagHom_apply (a : A) : (diagHom : A →+* E A) a = diag a := rfl

theorem entry_diag (a : A) (i j : ℕ) : entry (diag a) i j = if j = i then a else 0 := by
  simp [entry, e, Finsupp.single_apply]

/-- `x` has only finitely many nonzero entries: all of them sit inside `S × S`. -/
def FinEntries (x : E A) : Prop :=
  ∃ S : Finset ℕ, (∀ j, j ∉ S → x (e j) = 0) ∧ ∀ (j i : ℕ), i ∉ S → x (e j) i = 0

theorem FinEntries.apply_eq_zero {x : E A} {S : Finset ℕ}
    (h : ∀ (j i : ℕ), i ∉ S → x (e j) i = 0) (v : W A) {i : ℕ} (hi : i ∉ S) : x v i = 0 := by
  rw [apply_eq_sum x v i]
  exact Finset.sum_eq_zero fun j _ => by rw [entry_def, h j i hi, zero_mul]

theorem finEntries_zero : FinEntries (0 : E A) := ⟨∅, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem FinEntries.add {x y : E A} (hx : FinEntries x) (hy : FinEntries y) :
    FinEntries (x + y) := by
  classical
  obtain ⟨S, hS1, hS2⟩ := hx
  obtain ⟨T, hT1, hT2⟩ := hy
  refine ⟨S ∪ T, fun j hj => ?_, fun j i hi => ?_⟩
  · rw [Finset.mem_union, not_or] at hj
    simp [hS1 j hj.1, hT1 j hj.2]
  · rw [Finset.mem_union, not_or] at hi
    simp [hS2 j i hi.1, hT2 j i hi.2]

theorem FinEntries.neg {x : E A} (hx : FinEntries x) : FinEntries (-x) := by
  obtain ⟨S, h1, h2⟩ := hx
  exact ⟨S, fun j hj => by simp [h1 j hj], fun j i hi => by simp [h2 j i hi]⟩

theorem FinEntries.mul {x y : E A} (hx : FinEntries x) (hy : FinEntries y) :
    FinEntries (x * y) := by
  classical
  obtain ⟨S, hS1, hS2⟩ := hx
  obtain ⟨T, hT1, hT2⟩ := hy
  refine ⟨S ∪ T, fun j hj => ?_, fun j i hi => ?_⟩
  · rw [Finset.mem_union, not_or] at hj
    change x (y (e j)) = 0
    rw [hT1 j hj.2, map_zero]
  · rw [Finset.mem_union, not_or] at hi
    exact FinEntries.apply_eq_zero hS2 _ hi.1

/-- A scalar matrix times a finite matrix is finite. -/
theorem FinEntries.diag_mul (a : A) {x : E A} (hx : FinEntries x) : FinEntries (diag a * x) := by
  obtain ⟨S, h1, h2⟩ := hx
  refine ⟨S, fun j hj => ?_, fun j i hi => ?_⟩
  · change diag a (x (e j)) = 0
    rw [h1 j hj, map_zero]
  · change diag a (x (e j)) i = 0
    rw [diag_apply, h2 j i hi, mul_zero]

/-- A finite matrix times a scalar matrix is finite. -/
theorem FinEntries.mul_diag (a : A) {x : E A} (hx : FinEntries x) : FinEntries (x * diag a) := by
  obtain ⟨S, h1, h2⟩ := hx
  have hkey : ∀ j : ℕ, x (diag a (e j)) = (MulOpposite.op a) • x (e j) := by
    intro j
    have hs : (MulOpposite.op a) • (e j : W A) = Finsupp.single j a := by
      simp [e, Finsupp.smul_single]
    rw [e, diag_single, mul_one, ← hs, map_smul, e]
  refine ⟨S, fun j hj => ?_, fun j i hi => ?_⟩
  · change x (diag a (e j)) = 0
    rw [hkey j, h1 j hj, smul_zero]
  · change x (diag a (e j)) i = 0
    rw [hkey j, Finsupp.smul_apply, h2 j i hi]
    simp

end SterS

end DartLean
