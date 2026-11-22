module

public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import DartLean.Slop.Rings.R_15.Def
public import DartLean.Slop.Endomorphism.EndFinsupp

@[expose] public section

namespace DartLean

/-! # `RING_000070` — Bergman's exchange ring that is not clean

DART's expanded-details page (Šter's form of Bergman's example; J. Šter, *Corner rings of a clean
ring need not be clean*, Comm. Algebra **40** (2012) 1595–1604 = `CITE_000098`, Example 3.1):

> Let `S = CF_ℕ(ℚ)` be the ring of countably infinite column-finite matrices over `ℚ` (a full
> linear ring of transformations on a countably infinite dimensional vector space).  Let `R` be
> the following subring of `S`:
> `{[a_{i,j}] ∈ S | ∃ n_A ∈ ℕ such that a_{i,j} = a_{i+1,j+1} ∀ i ≥ n_A, j ≥ 1}`.
> In other words, starting from the top, there can be finitely many arbitrary rows, then a row
> `[a₁, a₂, …]` followed by `[0, a₁, a₂, …]` and then `[0, 0, a₁, a₂, …]` and so on for all the
> remaining rows.

`CF_ℕ(F)` is `Module.End F (ℕ →₀ F)` — at `F = ℚ` this repo's `R_15` (`E_70_eq_R_15`) — with the
matrix entry `a_{i,j}` of `f` read off as `entry_70 f i j = f (eⱼ) i` (column `j` is the image of
the `j`-th basis vector; column-finiteness is automatic because `f (eⱼ)` is finitely supported).
Indices are `0`-based here; DART's `j ≥ 1` is "all columns".

## The base field is a parameter

DaRT's `RING_000070` is the ring over `ℚ` — that is `R_70 = ↥(R_70sub ℚ)`, and every
`PROP_<n>` cell below is about it.  Nothing in Bergman's construction or in Goodearl's proof
that it is von Neumann regular (*von Neumann Regular Rings*, Example 4.26) uses anything about
the base beyond its being a field, so the whole development — `Def`, `Order`, `Toeplitz`,
`Regular` — is stated for an arbitrary `F`, and the `ℚ` cells are instantiations.  The generic
form is what `RING_000067` consumes, over a field of characteristic `2`
(`DartLean/Slop/EventuallyToeplitz/SterSRegular.lean` transports it to Šter's `S(F, F)`).

## How closure under multiplication is proved

Entrywise the Toeplitz-tail condition is awkward under matrix multiplication.  Instead everything
runs through the two shift operators

* `shiftUp : eⱼ ↦ e_{j+1}` (multiply by the subdiagonal shift on the left: shift all rows down),
* `shiftDown : eⱼ ↦ e_{j-1}` (`e₀ ↦ e₀`), which satisfies `shiftDown * shiftUp = 1`,

and the "defect" operator `Φ f = shiftUp * f * shiftDown - f`, whose `(i+1, j+1)` entry is
`a_{i,j} - a_{i+1,j+1}`.  So (`toeplitz_iff_exists_rowsVanish`)

`f ∈ R ↔ ∃ n, every row of Φ f from the n-th on vanishes`

— the last "finitely many rows" being a *finite-rank* condition on `Φ f`.  Since
`shiftDown * shiftUp = 1`,

`Φ (f g) = f · Φ g + Φ f · g + Φ f · Φ g`,

and each summand has the finite-rank property: for `Φ f · g` and `Φ f · Φ g` trivially, and for
`f · Φ g` because `Φ g` lands in the span of finitely many basis vectors, whose images under `f`
are finitely supported (`exists_rowsVanish_mul` — this is the one place column-finiteness of `f`
is used).  That is the whole content of "`R` is a subring".
-/

open Finsupp

universe u

/-! ### The ambient full linear ring and matrix entries -/

/-- `V = F^{(ℕ)}`, the countably-infinite-dimensional `F`-vector space. -/
abbrev V_70 (F : Type u) [Field F] : Type u := ℕ →₀ F

/-- `S = CF_ℕ(F)`, the column-finite matrices over `F` = `End_F(V)`. -/
abbrev E_70 (F : Type u) [Field F] : Type u := Module.End F (V_70 F)

/-- DART's ambient ring for `RING_000070` *is* its `RING_000015`. -/
theorem E_70_eq_R_15 : E_70 ℚ = R_15 := rfl

variable {F : Type u} [Field F]

/-- The `j`-th basis vector of `V`. -/
noncomputable def e_70 (j : ℕ) : V_70 F := Finsupp.single j 1

/-- The matrix entry `a_{i,j}` of `f`: the `i`-th coordinate of the image of the `j`-th basis
vector. -/
noncomputable def entry_70 (f : E_70 F) (i j : ℕ) : F := f (e_70 j) i

@[simp] theorem entry_70_add (f g : E_70 F) (i j : ℕ) :
    entry_70 (f + g) i j = entry_70 f i j + entry_70 g i j := rfl

@[simp] theorem entry_70_neg (f : E_70 F) (i j : ℕ) :
    entry_70 (-f) i j = -entry_70 f i j := rfl

@[simp] theorem entry_70_sub (f g : E_70 F) (i j : ℕ) :
    entry_70 (f - g) i j = entry_70 f i j - entry_70 g i j := rfl

theorem entry_70_one (i j : ℕ) : entry_70 (1 : E_70 F) i j = if j = i then 1 else 0 := by
  simp [entry_70, e_70, Finsupp.single_apply]

/-! ### Rows that vanish -/

/-- `RowsVanish n h`: every row of the matrix of `h` from the `n`-th on is zero — equivalently,
the range of `h` lies in the span of `e₀, …, e_{n-1}`. -/
def RowsVanish (n : ℕ) (h : E_70 F) : Prop := ∀ v : V_70 F, ∀ i, n ≤ i → h v i = 0

theorem RowsVanish.entry {n : ℕ} {h : E_70 F} (H : RowsVanish n h) {i : ℕ} (hi : n ≤ i) (j : ℕ) :
    entry_70 h i j = 0 := H _ i hi

/-- Rows are determined by the columns: if all entries of `h` in rows `≥ n` vanish, then `h v`
has support inside `[0, n)` for every `v`. -/
theorem rowsVanish_of_entry {n : ℕ} {h : E_70 F} (H : ∀ i j, n ≤ i → entry_70 h i j = 0) :
    RowsVanish n h := by
  intro v i hi
  have hv : v.sum (fun j c => c • e_70 j) = v := by
    simp [e_70, Finsupp.smul_single, Finsupp.sum_single]
  calc h v i = h (v.sum fun j c => c • e_70 j) i := by rw [hv]
    _ = (v.sum fun j c => c • h (e_70 j)) i := by
        rw [map_finsuppSum]
        simp
    _ = ∑ j ∈ v.support, v j * entry_70 h i j := by
        rw [Finsupp.sum]
        rw [Finsupp.finsetSum_apply]
        rfl
    _ = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [H i j hi, mul_zero]

theorem RowsVanish.mono {n m : ℕ} {h : E_70 F} (H : RowsVanish n h) (hnm : n ≤ m) :
    RowsVanish m h := fun v i hi => H v i (le_trans hnm hi)

theorem RowsVanish.add {n m : ℕ} {h k : E_70 F} (H : RowsVanish n h) (K : RowsVanish m k) :
    RowsVanish (max n m) (h + k) := by
  intro v i hi
  have h1 := H v i (le_trans (le_max_left n m) hi)
  have h2 := K v i (le_trans (le_max_right n m) hi)
  simp [h1, h2]

theorem RowsVanish.neg {n : ℕ} {h : E_70 F} (H : RowsVanish n h) : RowsVanish n (-h) := by
  intro v i hi
  simp [H v i hi]

/-- Left-multiplying a "finite-rank" operator by anything keeps it finite-rank on the *right*:
rows `≥ n` of `h * g` vanish as soon as they vanish for `h`. -/
theorem RowsVanish.mul_right {n : ℕ} {h : E_70 F} (H : RowsVanish n h) (g : E_70 F) :
    RowsVanish n (h * g) := fun v i hi => H (g v) i hi

/-- **Where column-finiteness is used.**  If rows `≥ n` of `u` vanish then `u v` lies in the span
of `e₀, …, e_{n-1}`, so `f (u v)` lies in the span of the first `n` columns of `f`, each of which
is finitely supported — hence rows `≥ m` of `f * u` vanish for some `m`. -/
theorem exists_rowsVanish_mul (f : E_70 F) {n : ℕ} {u : E_70 F} (hu : RowsVanish n u) :
    ∃ m, RowsVanish m (f * u) := by
  classical
  set S : Finset ℕ := (Finset.range n).biUnion fun k => (f (e_70 k)).support with hS
  refine ⟨S.sup id + 1, fun v i hi => ?_⟩
  set w : V_70 F := u v with hw
  have hwsupp : ∀ j ∈ w.support, j < n := by
    intro j hj
    by_contra hcon
    exact (Finsupp.mem_support_iff.1 hj) (hu v j (Nat.not_lt.1 hcon))
  have hwsum : w.sum (fun j c => c • e_70 j) = w := by
    simp [e_70, Finsupp.smul_single, Finsupp.sum_single]
  calc (f * u) v i = f w i := rfl
    _ = f (w.sum fun j c => c • e_70 j) i := by rw [hwsum]
    _ = (w.sum fun j c => c • f (e_70 j)) i := by
        rw [map_finsuppSum]
        simp
    _ = ∑ j ∈ w.support, w j * f (e_70 j) i := by
        rw [Finsupp.sum, Finsupp.finsetSum_apply]
        rfl
    _ = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hij : i ∉ (f (e_70 j)).support := by
          intro hmem
          have : i ∈ S := Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (hwsupp j hj), hmem⟩
          have hle : i ≤ S.sup id := Finset.le_sup (f := id) this
          omega
        rw [Finsupp.notMem_support_iff.1 hij, mul_zero]

/-! ### The two shifts -/

/-- `shiftUp : eⱼ ↦ e_{j+1}` — multiplication by the shift matrix on the left moves every row
down by one. -/
noncomputable def shiftUp : E_70 F := Finsupp.lmapDomain F F (· + 1)

/-- `shiftDown : e₀ ↦ e₀`, `e_{j+1} ↦ eⱼ`. -/
noncomputable def shiftDown : E_70 F := Finsupp.lmapDomain F F Nat.pred

@[simp] theorem shiftUp_single (j : ℕ) (c : F) : shiftUp (Finsupp.single j c) =
    Finsupp.single (j + 1) c := by
  simp [shiftUp, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

@[simp] theorem shiftDown_single (j : ℕ) (c : F) : shiftDown (Finsupp.single j c) =
    Finsupp.single j.pred c := by
  simp [shiftDown, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem shiftUp_apply (w : V_70 F) (i : ℕ) : shiftUp w (i + 1) = w i := by
  simpa [shiftUp, Finsupp.lmapDomain_apply] using
    Finsupp.mapDomain_apply_of_injective (f := fun j : ℕ => j + 1) (add_left_injective 1) w i

theorem shiftUp_apply_zero (w : V_70 F) : shiftUp w 0 = 0 := by
  refine Finsupp.mapDomain_of_notMem_range (f := fun j : ℕ => j + 1) w 0 ?_
  rintro ⟨j, hj⟩
  simp at hj

/-- `shiftDown * shiftUp = 1`: shifting down undoes shifting up. -/
theorem shiftDown_mul_shiftUp : (shiftDown : E_70 F) * shiftUp = 1 := by
  refine Finsupp.basisSingleOne.ext fun j => ?_
  simp [Finsupp.basisSingleOne, mul_apply_eq_comp]

/-! ### The defect operator `Φ` -/

/-- `Φ f = shiftUp * f * shiftDown - f`, whose `(i+1, j+1)` entry is `a_{i,j} - a_{i+1,j+1}`. -/
noncomputable def Φ_70 (f : E_70 F) : E_70 F := shiftUp * f * shiftDown - f

theorem entry_shiftUp_mul_mul_shiftDown (f : E_70 F) (i j : ℕ) :
    entry_70 (shiftUp * f * shiftDown) (i + 1) j = entry_70 f i j.pred := by
  change shiftUp (f (shiftDown (e_70 j))) (i + 1) = _
  rw [e_70, shiftDown_single, shiftUp_apply]
  rfl

theorem entry_shiftUp_mul_mul_shiftDown_zero (f : E_70 F) (j : ℕ) :
    entry_70 (shiftUp * f * shiftDown) 0 j = 0 := by
  change shiftUp (f (shiftDown (e_70 j))) 0 = 0
  exact shiftUp_apply_zero _

theorem entry_Φ_70 (f : E_70 F) (i j : ℕ) :
    entry_70 (Φ_70 f) (i + 1) (j + 1) = entry_70 f i j - entry_70 f (i + 1) (j + 1) := by
  rw [Φ_70, entry_70_sub, entry_shiftUp_mul_mul_shiftDown]
  rfl

theorem entry_Φ_70_zero_col (f : E_70 F) (i : ℕ) :
    entry_70 (Φ_70 f) (i + 1) 0 = entry_70 f i 0 - entry_70 f (i + 1) 0 := by
  rw [Φ_70, entry_70_sub, entry_shiftUp_mul_mul_shiftDown]
  rfl

theorem Φ_70_add (f g : E_70 F) : Φ_70 (f + g) = Φ_70 f + Φ_70 g := by
  simp only [Φ_70]
  noncomm_ring

theorem Φ_70_zero : Φ_70 (0 : E_70 F) = 0 := by
  rw [Φ_70, mul_zero, zero_mul]
  exact sub_zero (0 : E_70 F)

theorem Φ_70_neg (f : E_70 F) : Φ_70 (-f) = -Φ_70 f := by
  have h1 : (shiftUp : E_70 F) * (-f) * shiftDown = -(shiftUp * f * shiftDown) := by
    refine LinearMap.ext fun v => ?_
    simp [mul_apply_eq_comp]
  rw [Φ_70, Φ_70, h1]
  abel

/-- The multiplicative cocycle identity, the heart of the construction:
`Φ (f g) = f · Φ g + Φ f · g + Φ f · Φ g`, using `shiftDown * shiftUp = 1`. -/
theorem Φ_70_mul (f g : E_70 F) :
    Φ_70 (f * g) = f * Φ_70 g + Φ_70 f * g + Φ_70 f * Φ_70 g := by
  have hkey : shiftUp * (f * g) * shiftDown
      = (shiftUp * f * shiftDown) * (shiftUp * g * shiftDown) := by
    calc shiftUp * (f * g) * shiftDown
        = shiftUp * f * (shiftDown * shiftUp) * g * shiftDown := by
          rw [shiftDown_mul_shiftUp, mul_one]
          noncomm_ring
      _ = (shiftUp * f * shiftDown) * (shiftUp * g * shiftDown) := by noncomm_ring
  have hfa : f + Φ_70 f = shiftUp * f * shiftDown := by
    rw [Φ_70]; abel
  have hga : g + Φ_70 g = shiftUp * g * shiftDown := by
    rw [Φ_70]; abel
  have hexp : f * Φ_70 g + Φ_70 f * g + Φ_70 f * Φ_70 g
      = (f + Φ_70 f) * (g + Φ_70 g) - f * g := by noncomm_ring
  rw [hexp, hfa, hga, ← hkey, Φ_70]

/-! ### DART's Toeplitz-tail condition -/

/-- DART's defining condition: `a_{i,j} = a_{i+1,j+1}` for all `i` past some `n_A` and all `j`. -/
def Toeplitz_70 (f : E_70 F) : Prop :=
  ∃ n : ℕ, ∀ i j : ℕ, n ≤ i → entry_70 f (i + 1) (j + 1) = entry_70 f i j

/-- **The operator form of DART's condition**: `f` has an eventually-Toeplitz tail iff the defect
`Φ f` has only finitely many nonzero rows.  (Left to right needs column-finiteness of column `0`;
right to left is the entry formula for `Φ`.) -/
theorem toeplitz_iff_exists_rowsVanish (f : E_70 F) :
    Toeplitz_70 f ↔ ∃ n, RowsVanish n (Φ_70 f) := by
  constructor
  · rintro ⟨n, hn⟩
    classical
    set c := (f (e_70 0)).support.sup id with hc
    refine ⟨max (n + 1) (c + 2), rowsVanish_of_entry fun i j hi => ?_⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hi'n : n ≤ i' := by
      have := le_trans (le_max_left (n + 1) (c + 2)) hi
      omega
    match j with
    | 0 =>
        have hcol : ∀ k, c < k → entry_70 f k 0 = 0 := by
          intro k hk
          have : k ∉ (f (e_70 0)).support := by
            intro hmem
            have hle : k ≤ (f (e_70 0)).support.sup id := Finset.le_sup (f := id) hmem
            omega
          simpa [entry_70] using Finsupp.notMem_support_iff.1 this
        have h1 : c < i' := by
          have := le_trans (le_max_right (n + 1) (c + 2)) hi
          omega
        rw [entry_Φ_70_zero_col, hcol i' h1, hcol (i' + 1) (by omega), sub_zero]
    | (j + 1) =>
        rw [entry_Φ_70, hn i' j hi'n, sub_self]
  · rintro ⟨n, hn⟩
    refine ⟨n, fun i j hi => ?_⟩
    have := hn.entry (le_trans hi (Nat.le_succ i)) (j + 1)
    rw [entry_Φ_70] at this
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub]
    exact this

theorem toeplitz_70_zero : Toeplitz_70 (0 : E_70 F) := by
  refine (toeplitz_iff_exists_rowsVanish 0).2 ⟨0, fun v i _ => ?_⟩
  simp [Φ_70]

theorem toeplitz_70_one : Toeplitz_70 (1 : E_70 F) := by
  refine ⟨0, fun i j _ => ?_⟩
  rw [entry_70_one, entry_70_one]
  by_cases h : j = i
  · simp [h]
  · simp [h]

theorem Toeplitz_70.add {f g : E_70 F} (hf : Toeplitz_70 f) (hg : Toeplitz_70 g) :
    Toeplitz_70 (f + g) := by
  obtain ⟨n, hn⟩ := (toeplitz_iff_exists_rowsVanish f).1 hf
  obtain ⟨m, hm⟩ := (toeplitz_iff_exists_rowsVanish g).1 hg
  refine (toeplitz_iff_exists_rowsVanish _).2 ⟨max n m, ?_⟩
  rw [Φ_70_add]
  exact hn.add hm

theorem Toeplitz_70.neg {f : E_70 F} (hf : Toeplitz_70 f) : Toeplitz_70 (-f) := by
  obtain ⟨n, hn⟩ := (toeplitz_iff_exists_rowsVanish f).1 hf
  refine (toeplitz_iff_exists_rowsVanish _).2 ⟨n, ?_⟩
  rw [Φ_70_neg]
  exact hn.neg

theorem Toeplitz_70.mul {f g : E_70 F} (hf : Toeplitz_70 f) (hg : Toeplitz_70 g) :
    Toeplitz_70 (f * g) := by
  obtain ⟨n, hn⟩ := (toeplitz_iff_exists_rowsVanish f).1 hf
  obtain ⟨m, hm⟩ := (toeplitz_iff_exists_rowsVanish g).1 hg
  obtain ⟨p, hp⟩ := exists_rowsVanish_mul f hm
  refine (toeplitz_iff_exists_rowsVanish _).2 ⟨max (max p n) n, ?_⟩
  rw [Φ_70_mul]
  exact ((hp.add (hn.mul_right g)).add (hn.mul_right (Φ_70 g))).mono (by
    simp only [max_le_iff]
    omega)

/-! ### The ring -/

/-- DART's `RING_000070` as a subring of `CF_ℕ(F)`. -/
def R_70sub (F : Type u) [Field F] : Subring (E_70 F) where
  carrier := {f | Toeplitz_70 f}
  one_mem' := toeplitz_70_one
  zero_mem' := toeplitz_70_zero
  mul_mem' := Toeplitz_70.mul
  add_mem' := Toeplitz_70.add
  neg_mem' := Toeplitz_70.neg

theorem mem_R_70sub {f : E_70 F} : f ∈ R_70sub F ↔ Toeplitz_70 f := Iff.rfl

/-- **DART's `RING_000070`**: Bergman's exchange ring that is not clean, in Šter's form. -/
@[implicit_reducible]
def R_70 := ↥(R_70sub ℚ)

noncomputable instance : Ring R_70 := inferInstanceAs (Ring ↥(R_70sub ℚ))

instance : Nontrivial R_70 := inferInstanceAs (Nontrivial ↥(R_70sub ℚ))

/-- Every matrix with only finitely many nonzero rows is (trivially) eventually Toeplitz: both
sides of DART's equation are `0` from that row on. -/
theorem toeplitz_70_of_rowsVanish {n : ℕ} {f : E_70 F} (h : RowsVanish n f) : Toeplitz_70 f :=
  ⟨n, fun i j hi => by rw [h.entry (by omega) (j + 1), h.entry hi j]⟩

/-- **`R_70` contains every rank-one map** `v ↦ v i • w`.  Its matrix is `w` in column `i` and
zeros elsewhere, and `w` is finitely supported, so it has only finitely many nonzero rows. -/
theorem toeplitz_70_rankOne (i : ℕ) (w : V_70 F) : Toeplitz_70 (EndFinsupp.rankOne i w) := by
  classical
  refine toeplitz_70_of_rowsVanish (n := w.support.sup id + 1) fun v k hk => ?_
  have hk' : k ∉ w.support := fun hmem => by
    have hle : k ≤ w.support.sup id := Finset.le_sup (f := id) hmem
    omega
  change (v i • w) k = 0
  rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hk', smul_zero]

attribute [dart_ring] R_70

end DartLean
