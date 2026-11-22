module

public import DartLean.Slop.Rings.R_174.Pairing
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # Splitting closed subspaces of `V = ℕ →₀ ℚ` by row-finite projections

This is the geometric heart of the Baer property of `RCFM_ω(ℚ)` (`RING_000174`,
`PROP_000007`).

**Theorem** (`R_174.exists_isCompl_tailSplit`).  *Let `U ≤ V = ℕ →₀ ℚ` be closed for the standard
pairing (`perp (perp U) = U`).  Then `U` has a complement `C` such that for cofinally many `m`,*
`tail m = (U ⊓ tail m) ⊕ (C ⊓ tail m)`.

The projection onto `C` along `U` then maps `tail m` into `tail m` for those `m`, so it is a
row-and-column-finite matrix, i.e. an idempotent of `RCFM_ω(ℚ)` with kernel exactly `U`; that is
what `P_7.lean` turns into DART's Baer cell.

## Where this proof comes from

Camillo–Costa-Cano–Simón (*Relating properties of a ring and its ring of row and column finite
matrices*, J. Algebra **244** (2001), 435–449) state the fact as Theorem 4, p. 438, attributing
it to Mackey (1945) and Ornstein (1957) — "if `R` is semisimple then `B_Γ(R)` is a Baer ring" —
and prove only the converse.  Ornstein (*Dual vector spaces*, Ann. of Math. **69** (1959),
520–534) reduces the countable-dimensional case to Mackey via his Remark 2.4 (his Theorem 4.3
for "Class C" cardinals is literally an appeal to that remark), so neither paper contains an
argument one can transcribe.

The proof below is **self-contained** and does not follow either.  It is a staircase construction
in the spirit of O'Meara's exchange-property proof for the same ring (*The exchange property for
row and column-finite matrix rings*, J. Algebra **268** (2003), 744–749): build finite-dimensional
blocks `Pᵢ ⊆ U` and `Qᵢ` with
`tail kᵢ = Pᵢ ⊕ Qᵢ ⊕ tail kᵢ₊₁`, `V = ⨁ᵢ (Pᵢ ⊕ Qᵢ)`, and `U = ⨁ᵢ Pᵢ`,
taking care at step `n` to swallow the basis vector `eₙ`, so that the blocks really exhaust `V`.

Closedness of `U` enters at exactly one place, `R_174.exists_keyBound`: the finite-dimensional
"heads" `trunc n u` of elements `u ∈ U` whose next `k − n` coordinates vanish form a decreasing
chain of subspaces of `head n`; it stabilises, and **its limit lies in `U`** precisely because a
vector orthogonal to all of `perp U` lies in `perp (perp U) = U`.  That is what stops the
staircase from drifting off to infinity, and it is what fails for non-closed `U`.
-/

namespace R_174

/-! ### Complements relative to a subspace -/

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- In a vector space, any subspace disjoint from `W` extends to a complement of `W`. -/
theorem exists_isCompl_ge (Y W : Submodule ℚ E) (h : Disjoint Y W) :
    ∃ P, Y ≤ P ∧ IsCompl P W := by
  obtain ⟨Z, hZ⟩ := exists_isCompl (Y ⊔ W)
  refine ⟨Y ⊔ Z, le_sup_left, ⟨?_, ?_⟩⟩
  · rw [disjoint_iff_inf_le]
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx1
    have hzmem : z ∈ (Y ⊔ W) ⊓ Z := by
      refine ⟨?_, hz⟩
      have : z = (y + z) - y := by abel
      rw [this]
      exact sub_mem (Submodule.mem_sup_right hx2) (Submodule.mem_sup_left hy)
    have hz0 : z = 0 := by simpa using hZ.disjoint.le_bot hzmem
    subst hz0
    have : y ∈ Y ⊓ W := ⟨hy, by simpa using hx2⟩
    simpa using h.le_bot this
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have h1 : x ∈ (Y ⊔ W) ⊔ Z := by rw [hZ.codisjoint.eq_top]; trivial
    obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp h1
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp ha
    have : y + w + z = (y + z) + w := by abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.mem_sup.mpr ⟨y, hy, z, hz, rfl⟩) hw

/-- The relative version: inside `M`, a subspace `Y` disjoint from `W ≤ M` extends to a
complement of `W` in `M`. -/
theorem exists_relative_compl {M W Y : Submodule ℚ E} (hW : W ≤ M) (hY : Y ≤ M)
    (h : Disjoint Y W) : ∃ P, Y ≤ P ∧ P ≤ M ∧ Disjoint P W ∧ P ⊔ W = M := by
  have hdisj : Disjoint (Submodule.comap M.subtype Y) (Submodule.comap M.subtype W) := by
    rw [disjoint_iff_inf_le]
    rintro ⟨x, hx⟩ ⟨h1, h2⟩
    have : x ∈ Y ⊓ W := ⟨h1, h2⟩
    have hx0 : x = 0 := by simpa using h.le_bot this
    simp [Submodule.mem_bot, Subtype.ext_iff, hx0]
  obtain ⟨P', hYP', hP'⟩ := exists_isCompl_ge _ _ hdisj
  refine ⟨Submodule.map M.subtype P', ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨⟨y, hY hy⟩, hYP' (by simpa using hy), rfl⟩
  · rintro _ ⟨⟨y, hy⟩, _, rfl⟩; exact hy
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨⟨y, hy⟩, hyP', rfl⟩ := hx1
    have : (⟨y, hy⟩ : M) ∈ P' ⊓ Submodule.comap M.subtype W := ⟨hyP', hx2⟩
    have := hP'.disjoint.le_bot this
    simpa [Submodule.mem_bot, Subtype.ext_iff] using this
  · refine le_antisymm (sup_le (by rintro _ ⟨⟨y, hy⟩, _, rfl⟩; exact hy) hW) ?_
    intro x hx
    have h1 : (⟨x, hx⟩ : M) ∈ P' ⊔ Submodule.comap M.subtype W := by
      rw [hP'.codisjoint.eq_top]; trivial
    obtain ⟨p, hp, w, hw, hpw⟩ := Submodule.mem_sup.mp h1
    have : x = (p : E) + (w : E) := by
      have := congrArg (Subtype.val) hpw
      simpa using this.symm
    rw [this]
    exact Submodule.add_mem_sup ⟨p, hp, rfl⟩ hw

/-- Any subspace `W` contains a subspace `N` disjoint from `U` with `W ≤ U ⊔ N`
(the "regularity" step in O'Meara's argument, which over a field is just complementation). -/
theorem exists_disjoint_sub (U W : Submodule ℚ E) :
    ∃ N, N ≤ W ∧ Disjoint U N ∧ W ≤ U ⊔ N := by
  obtain ⟨N, -, hNW, hNdisj, hNsup⟩ :=
    exists_relative_compl (M := W) (W := U ⊓ W) (Y := ⊥) inf_le_right bot_le disjoint_bot_left
  refine ⟨N, hNW, ?_, ?_⟩
  · rw [disjoint_iff_inf_le]
    rintro z ⟨hz1, hz2⟩
    exact hNdisj.le_bot ⟨hz2, hz1, hNW hz2⟩
  · rw [← hNsup]
    exact sup_le le_sup_right (le_sup_of_le_left inf_le_left)

/-! ### Truncation -/

/-- Truncation of a vector to its first `n` coordinates. -/
noncomputable def trunc (n : ℕ) : VV →ₗ[ℚ] VV where
  toFun v := v.filter (· < n)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

@[simp] theorem trunc_apply (n : ℕ) (v : VV) (i : ℕ) :
    trunc n v i = if i < n then v i else 0 := by
  simp [trunc, Finsupp.filter_apply]

theorem trunc_mem_head (n : ℕ) (v : VV) : trunc n v ∈ head n :=
  mem_head.mpr fun i hi => by simp [trunc_apply, Nat.not_lt.mpr hi]

/-- A subspace of a `head` is finitely generated. -/
theorem fg_of_le_head {M : Submodule ℚ VV} {m : ℕ} (h : M ≤ head m) : M.FG := by
  have hfg := (IsNoetherian.noetherian (Submodule.comap (head m).subtype M)).map (head m).subtype
  rwa [Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact h)] at hfg

/-- Splitting a tail at level `m`. -/
theorem tail_le_band_sup_tail {r m : ℕ} (h : r ≤ m) :
    tail r ≤ (tail r ⊓ head m) ⊔ tail m := by
  intro v hv
  have h1 : trunc m v ∈ tail r ⊓ head m := by
    refine ⟨mem_tail.mpr fun i hi => ?_, trunc_mem_head m v⟩
    rw [trunc_apply, ite_eq_left (lt_of_lt_of_le hi h), mem_tail.mp hv i hi]
  have h2 : v - trunc m v ∈ tail m := by
    refine mem_tail.mpr fun i hi => ?_
    rw [Finsupp.sub_apply, trunc_apply, ite_eq_left hi, sub_self]
  have hrw : v = trunc m v + (v - trunc m v) := by abel
  rw [hrw]
  exact Submodule.add_mem_sup h1 h2

/-! ### The stabilising chain of "heads" -/

/-- `band n k = {v | vᵢ = 0 for n ≤ i < k}`. -/
noncomputable def band (n k : ℕ) : Submodule ℚ VV where
  carrier := {v | ∀ i, n ≤ i → i < k → v i = 0}
  zero_mem' := by intro i _ _; simp
  add_mem' := by
    intro a b ha hb i h1 h2
    simp [Finsupp.add_apply, ha i h1 h2, hb i h1 h2]
  smul_mem' := by
    intro c a ha i h1 h2
    simp [Finsupp.smul_apply, ha i h1 h2]

theorem mem_band {n k : ℕ} {v : VV} : v ∈ band n k ↔ ∀ i, n ≤ i → i < k → v i = 0 := Iff.rfl

theorem band_anti {n k l : ℕ} (h : k ≤ l) : band n l ≤ band n k :=
  fun _ hv i h1 h2 => hv i h1 (lt_of_lt_of_le h2 h)

/-- The space of `n`-heads of elements of `U` whose coordinates in `[n, k)` all vanish. -/
noncomputable def Nsub (U : Submodule ℚ VV) (n k : ℕ) : Submodule ℚ VV :=
  (U ⊓ band n k).map (trunc n)

theorem Nsub_le_head (U : Submodule ℚ VV) (n k : ℕ) : Nsub U n k ≤ head n := by
  rintro _ ⟨u, _, rfl⟩
  exact trunc_mem_head n u

theorem Nsub_anti (U : Submodule ℚ VV) (n : ℕ) {k l : ℕ} (h : k ≤ l) :
    Nsub U n l ≤ Nsub U n k :=
  Submodule.map_mono (inf_le_inf_left _ (band_anti h))

/-- The chain `k ↦ Nsub U n k` is a descending chain in the finite-dimensional space `head n`,
so it stabilises. -/
theorem exists_Nsub_stable (U : Submodule ℚ VV) (n : ℕ) :
    ∃ k₀, n ≤ k₀ ∧ ∀ k, k₀ ≤ k → Nsub U n k = Nsub U n k₀ := by
  classical
  obtain ⟨j₀, hj₀⟩ := IsArtinian.monotone_stabilizes
    (⟨fun j => OrderDual.toDual (Submodule.comap (head n).subtype (Nsub U n (n + j))),
      fun _ _ hab => OrderDual.toDual_le_toDual.mpr
        (Submodule.comap_mono (Nsub_anti U n (Nat.add_le_add_left hab n)))⟩ :
      ℕ →o (Submodule ℚ (head n))ᵒᵈ)
  refine ⟨n + j₀, by omega, fun k hk => ?_⟩
  have hcomap : Submodule.comap (head n).subtype (Nsub U n (n + j₀))
      = Submodule.comap (head n).subtype (Nsub U n (n + (k - n))) := hj₀ (k - n) (by omega)
  rw [show n + (k - n) = k by omega] at hcomap
  have h1 : Submodule.map (head n).subtype
      (Submodule.comap (head n).subtype (Nsub U n (n + j₀))) = Nsub U n (n + j₀) :=
    Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact Nsub_le_head U n _)
  have h2 : Submodule.map (head n).subtype
      (Submodule.comap (head n).subtype (Nsub U n k)) = Nsub U n k :=
    Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact Nsub_le_head U n _)
  rw [← h1, ← h2, hcomap]

/-! ### The key claim: closedness bounds the drift -/

/-- **The one place closedness is used.**  For a closed `U` and a level `n` there is a bound `k₀`
with the following property: once `K ≥ k₀`, *any* subspace `A ≤ U` which is disjoint from
`tail K` and contains `U ⊓ head K` is still disjoint from `tail K` after adjoining any subspace
`F ≤ head n`.

Without closedness this fails: `A + head n` can meet `tail K` for every `K`, and the staircase
below would never terminate. -/
theorem exists_keyBound (U : Submodule ℚ VV) (hU : IsClosedSub U) (n : ℕ) :
    ∃ k₀, n ≤ k₀ ∧ ∀ K, k₀ ≤ K → ∀ A : Submodule ℚ VV, A ≤ U → Disjoint A (tail K) →
      U ⊓ head K ≤ A → ∀ F : Submodule ℚ VV, F ≤ head n → Disjoint (F ⊔ A) (tail K) := by
  obtain ⟨k₀, hk₀n, hstab⟩ := exists_Nsub_stable U n
  -- the stabilised head-space lies inside `U`
  have hNU : Nsub U n k₀ ≤ U := by
    intro a ha
    rw [← hU]
    intro w hw
    obtain ⟨Nw, hNw⟩ := exists_mem_head w
    have hak : a ∈ Nsub U n (max k₀ Nw) := by
      rw [hstab _ (le_max_left _ _)]; exact ha
    obtain ⟨u, ⟨huU, huband⟩, rfl⟩ := hak
    have hu0 : pair u w = 0 := hw u huU
    have hsplit : u = trunc n u + (u - trunc n u) := by abel
    have htail : u - trunc n u ∈ tail (max k₀ Nw) := by
      refine mem_tail.mpr fun i hi => ?_
      rcases lt_or_ge i n with h | h
      · simp [trunc_apply, h]
      · simp only [Finsupp.sub_apply, trunc_apply, ite_eq_right (Nat.not_lt.mpr h), sub_zero]
        exact huband i h hi
    have hwhead : w ∈ head (max k₀ Nw) := head_mono (le_max_right _ _) hNw
    have := pair_eq_zero_of_tail_head htail hwhead
    rw [pair_comm]
    rw [hsplit, pair_add_left, this, add_zero] at hu0
    exact hu0
  refine ⟨k₀, hk₀n, fun K hK A hAU hAdisj hAhead F hF => ?_⟩
  rw [disjoint_iff_inf_le]
  rintro x ⟨hx1, hx2⟩
  rw [Submodule.mem_bot]
  obtain ⟨f, hf, u, hu, rfl⟩ := Submodule.mem_sup.mp hx1
  have hfhead : f ∈ head n := hF hf
  have huU : u ∈ U := hAU hu
  -- `u` vanishes on `[n, K)`
  have huband : u ∈ band n K := by
    intro i h1 h2
    have hx : (f + u) i = 0 := mem_tail.mp hx2 i h2
    rw [Finsupp.add_apply, mem_head.mp hfhead i h1, zero_add] at hx
    exact hx
  -- so its head lies in `U`, hence in `A`
  have ha : trunc n u ∈ U := hNU (by
    rw [← hstab K hK]
    exact ⟨u, ⟨huU, huband⟩, rfl⟩)
  have haA : trunc n u ∈ A :=
    hAhead ⟨ha, head_mono (le_trans hk₀n hK) (trunc_mem_head n u)⟩
  -- and `u` equals its head
  have hdiff : u - trunc n u ∈ A ⊓ tail K := by
    refine ⟨sub_mem hu haA, mem_tail.mpr fun i hi => ?_⟩
    rcases lt_or_ge i n with h | h
    · simp [trunc_apply, h]
    · simp only [Finsupp.sub_apply, trunc_apply, ite_eq_right (Nat.not_lt.mpr h), sub_zero]
      exact huband i h hi
  have hu_eq : u = trunc n u := by
    have := hAdisj.le_bot hdiff
    rw [Submodule.mem_bot, sub_eq_zero] at this
    exact this
  -- so `f + u ∈ head n ≤ head K`, and `head K ⊓ tail K = ⊥`
  have hmem : f + u ∈ head K ⊓ tail K := by
    refine ⟨head_mono (le_trans hk₀n hK) ?_, hx2⟩
    rw [hu_eq]
    exact Submodule.add_mem _ hfhead (trunc_mem_head n u)
  simpa using (disjoint_head_tail K).le_bot hmem

/-! ### The staircase -/

/-- A **stage** of the staircase: a finite-dimensional block `A ⊕ C` complementing `tail k`, with
`A ≤ U` splitting `U` as `A ⊕ (U ⊓ tail k)`. -/
structure Stage (U : Submodule ℚ VV) where
  /-- the current level of the filtration -/
  k : ℕ
  /-- the part of `U` already accounted for -/
  A : Submodule ℚ VV
  /-- the part of the complement already accounted for -/
  C : Submodule ℚ VV
  A_le : A ≤ U
  A_disj_C : Disjoint A C
  compl : IsCompl (A ⊔ C) (tail k)
  U_split : U = A ⊔ (U ⊓ tail k)
  A_disj_tail : Disjoint A (tail k)

/-- A complement of some `tail k` is finite-dimensional, hence finitely generated. -/
theorem fg_of_isCompl_tail {H : Submodule ℚ VV} {k : ℕ} (h : IsCompl H (tail k)) : H.FG := by
  have e1 : (VV ⧸ tail k) ≃ₗ[ℚ] H := Submodule.quotientEquivOfIsCompl (tail k) H h.symm
  have e2 : (VV ⧸ tail k) ≃ₗ[ℚ] head k :=
    Submodule.quotientEquivOfIsCompl (tail k) (head k) (isCompl_head_tail k).symm
  have hfin : Module.Finite ℚ H := Module.Finite.equiv (e2.symm.trans e1)
  exact Module.Finite.iff_fg.mp hfin

/-- The trivial stage. -/
noncomputable def initStage (U : Submodule ℚ VV) : Stage U where
  k := 0
  A := ⊥
  C := ⊥
  A_le := bot_le
  A_disj_C := disjoint_bot_left
  compl := by rw [sup_idem, tail_zero]; exact isCompl_bot_top
  U_split := by rw [tail_zero, inf_top_eq, bot_sup_eq]
  A_disj_tail := disjoint_bot_left

/-- **The inductive step.**  Given a stage and a target vector `x`, one can push the staircase up
one level so that `x` is swallowed by the new block. -/
theorem Stage.step (U : Submodule ℚ VV) (hU : IsClosedSub U) (st : Stage U) (x : VV) :
    ∃ st' : Stage U, st.k < st'.k ∧ st.A ≤ st'.A ∧ st.C ≤ st'.C ∧
      st'.C ≤ st.C ⊔ tail st.k ∧ x ∈ st'.A ⊔ st'.C := by
  obtain ⟨N, hN⟩ := exists_le_head (fg_of_isCompl_tail st.compl)
  have hxtop : x ∈ (st.A ⊔ st.C) ⊔ tail st.k := by rw [st.compl.codisjoint.eq_top]; trivial
  obtain ⟨h, hh, v, hv, hxv⟩ := Submodule.mem_sup.mp hxtop
  obtain ⟨n₀, hn₀⟩ := exists_mem_head v
  obtain ⟨k₀, _, hkey⟩ := exists_keyBound U hU n₀
  refine ?_
  set K := max (max k₀ N) (st.k + 1) with hKdef
  have hK1 : k₀ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKN : N ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKk : st.k < K := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have htailK : tail K ≤ tail st.k := tail_anti (le_of_lt hKk)
  have hAheadK : st.A ≤ head K := le_trans (le_trans le_sup_left hN) (head_mono hKN)
  -- the subspace of `U ⊓ tail st.k` that must be kept inside the new block
  set Y : Submodule ℚ VV := (U ⊓ tail st.k) ⊓ (st.A ⊔ head K) with hYdef
  have hYdisj : Disjoint Y (U ⊓ tail K) := by
    rw [disjoint_iff_inf_le]
    rintro y ⟨⟨-, hy2⟩, ⟨-, hy4⟩⟩
    obtain ⟨a, ha, s, hs, rfl⟩ := Submodule.mem_sup.mp hy2
    exact (disjoint_head_tail K).le_bot ⟨Submodule.add_mem _ (hAheadK ha) hs, hy4⟩
  obtain ⟨P, hYP, hPle, hPdisj, hPsup⟩ :=
    exists_relative_compl (M := U ⊓ tail st.k) (W := U ⊓ tail K) (Y := Y)
      (inf_le_inf_left _ htailK) inf_le_left hYdisj
  have hPU : P ≤ U := le_trans hPle inf_le_left
  have hPtail : P ≤ tail st.k := le_trans hPle inf_le_right
  -- the enlarged `U`-part
  set A' : Submodule ℚ VV := st.A ⊔ P with hA'def
  have hA'le : A' ≤ U := sup_le st.A_le hPU
  have hA'split : U = A' ⊔ (U ⊓ tail K) := by
    conv_lhs => rw [st.U_split, ← hPsup]
    rw [hA'def, sup_assoc]
  have hA'disjtail : Disjoint A' (tail K) := by
    rw [disjoint_iff_inf_le]
    rintro z ⟨hz1, hz2⟩
    obtain ⟨a, ha, p, hp, rfl⟩ := Submodule.mem_sup.mp hz1
    have ha0 : a = 0 := by
      have : a ∈ st.A ⊓ tail st.k := by
        refine ⟨ha, ?_⟩
        have : a = (a + p) - p := by abel
        rw [this]
        exact sub_mem (htailK hz2) (hPtail hp)
      simpa using st.A_disj_tail.le_bot this
    have hp0 : p ∈ P ⊓ (U ⊓ tail K) := ⟨hp, hPU hp, by rw [ha0, zero_add] at hz2; exact hz2⟩
    have := hPdisj.le_bot hp0
    rw [Submodule.mem_bot] at this
    simp [ha0, this]
  have hA'head : U ⊓ head K ≤ A' := by
    rintro z ⟨hz1, hz2⟩
    have hz3 : z ∈ st.A ⊔ (U ⊓ tail st.k) := by rw [← st.U_split]; exact hz1
    obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp hz3
    have hyY : y ∈ Y := by
      refine ⟨hy, ?_⟩
      have : y = (-a) + (a + y) := by abel
      rw [this]
      exact Submodule.add_mem_sup (neg_mem ha) hz2
    exact Submodule.add_mem_sup ha (hYP hyY)
  -- the key bound now keeps `v` away from `tail K`
  have hFle : (Submodule.span ℚ {v} : Submodule ℚ VV) ≤ head n₀ := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact hn₀
  have hdisjFA := hkey K hK1 A' hA'le hA'disjtail hA'head _ hFle
  have hPFdisj : Disjoint (P ⊔ Submodule.span ℚ {v}) (tail K) :=
    hdisjFA.mono_left (sup_le (le_sup_of_le_right le_sup_right) le_sup_left)
  -- the new block `R = P ⊕ Q` inside `tail st.k`
  have hvmem : (Submodule.span ℚ {v} : Submodule ℚ VV) ≤ tail st.k := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact hv
  obtain ⟨R, hPFR, hRle, hRdisj, hRsup⟩ :=
    exists_relative_compl (M := tail st.k) (W := tail K) (Y := P ⊔ Submodule.span ℚ {v})
      htailK (sup_le hPtail hvmem) hPFdisj
  have hPR : P ≤ R := le_trans le_sup_left hPFR
  obtain ⟨Q, -, hQle, hQdisj, hQsup⟩ :=
    exists_relative_compl (M := R) (W := P) (Y := ⊥) hPR bot_le disjoint_bot_left
  have hQtail : Q ≤ tail st.k := le_trans hQle hRle
  set C' : Submodule ℚ VV := st.C ⊔ Q with hC'def
  have hHR : A' ⊔ C' = (st.A ⊔ st.C) ⊔ R := by
    rw [hA'def, hC'def, ← hQsup]
    ac_rfl
  have hRtail : R ≤ tail st.k := hRle
  have hcompl' : IsCompl (A' ⊔ C') (tail K) := by
    rw [hHR]
    constructor
    · rw [disjoint_iff_inf_le]
      rintro z ⟨hz1, hz2⟩
      obtain ⟨w, hw, r, hr, rfl⟩ := Submodule.mem_sup.mp hz1
      have hw0 : w = 0 := by
        have : w ∈ (st.A ⊔ st.C) ⊓ tail st.k := by
          refine ⟨hw, ?_⟩
          have : w = (w + r) - r := by abel
          rw [this]
          exact sub_mem (htailK hz2) (hRtail hr)
        simpa using st.compl.disjoint.le_bot this
      have : r ∈ R ⊓ tail K := ⟨hr, by rw [hw0, zero_add] at hz2; exact hz2⟩
      have hr0 := hRdisj.le_bot this
      rw [Submodule.mem_bot] at hr0
      simp [hw0, hr0]
    · rw [codisjoint_iff, sup_assoc, hRsup, ← codisjoint_iff]
      exact st.compl.codisjoint
  have hACdisj : Disjoint A' C' := by
    rw [disjoint_iff_inf_le]
    rintro z ⟨hz1, hz2⟩
    obtain ⟨a, ha, p, hp, hap⟩ := Submodule.mem_sup.mp hz1
    obtain ⟨c, hc, q, hq, hcq⟩ := Submodule.mem_sup.mp hz2
    have hkey2 : a - c = q - p := by
      have h1 : a + p = c + q := by rw [hap, hcq]
      rw [sub_eq_sub_iff_add_eq_add, h1]
      exact add_comm c q
    have hleft : a - c ∈ (st.A ⊔ st.C) ⊓ tail st.k := by
      refine ⟨sub_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hc), ?_⟩
      rw [hkey2]
      exact sub_mem (hQtail hq) (hPtail hp)
    have hac : a - c = 0 := by simpa using st.compl.disjoint.le_bot hleft
    have hqp : q - p = 0 := by rw [← hkey2, hac]
    have ha0 : a = 0 := by
      have : a ∈ st.A ⊓ st.C := ⟨ha, by rw [sub_eq_zero] at hac; rw [hac]; exact hc⟩
      simpa using st.A_disj_C.le_bot this
    have hp0 : p = 0 := by
      have : p ∈ Q ⊓ P := ⟨by rw [sub_eq_zero] at hqp; rw [← hqp]; exact hq, hp⟩
      simpa using hQdisj.le_bot this
    rw [← hap, ha0, hp0, add_zero]
    exact Submodule.zero_mem _
  refine ⟨⟨K, A', C', hA'le, hACdisj, hcompl', hA'split, hA'disjtail⟩, hKk, ?_, ?_, ?_, ?_⟩
  · exact le_sup_left
  · exact le_sup_left
  · change C' ≤ st.C ⊔ tail st.k
    rw [hC'def]
    exact sup_le_sup_left hQtail _
  · change x ∈ A' ⊔ C'
    rw [← hxv, hHR]
    refine Submodule.add_mem _ (Submodule.mem_sup_left hh) (Submodule.mem_sup_right ?_)
    exact hPFR (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))

/-! ### Iterating the staircase -/

/-- The stage produced by one step. -/
noncomputable def stageNext (U : Submodule ℚ VV) (hU : IsClosedSub U) (st : Stage U) (x : VV) :
    Stage U :=
  (Stage.step U hU st x).choose

theorem stageNext_spec (U : Submodule ℚ VV) (hU : IsClosedSub U) (st : Stage U) (x : VV) :
    st.k < (stageNext U hU st x).k ∧ st.A ≤ (stageNext U hU st x).A ∧
      st.C ≤ (stageNext U hU st x).C ∧
      (stageNext U hU st x).C ≤ st.C ⊔ tail st.k ∧
      x ∈ (stageNext U hU st x).A ⊔ (stageNext U hU st x).C :=
  (Stage.step U hU st x).choose_spec

/-- The staircase: stage `n + 1` swallows the basis vector `eₙ`. -/
noncomputable def stageSeq (U : Submodule ℚ VV) (hU : IsClosedSub U) : ℕ → Stage U
  | 0 => initStage U
  | n + 1 => stageNext U hU (stageSeq U hU n) (Finsupp.single n 1)

/-- **The splitting theorem, from an abstract staircase.** -/
theorem exists_isCompl_tailSplit_of_chain (U : Submodule ℚ VV) (st : ℕ → Stage U)
    (hk : ∀ n, (st n).k < (st (n + 1)).k)
    (_hA : ∀ n, (st n).A ≤ (st (n + 1)).A)
    (hC : ∀ n, (st n).C ≤ (st (n + 1)).C)
    (hCt : ∀ n, (st (n + 1)).C ≤ (st n).C ⊔ tail (st n).k)
    (hx : ∀ n, (Finsupp.single n (1 : ℚ)) ∈ (st (n + 1)).A ⊔ (st (n + 1)).C) :
    ∃ C : Submodule ℚ VV, IsCompl U C ∧
      ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ tail m ≤ (U ⊓ tail m) ⊔ (C ⊓ tail m) := by
  classical
  set C : Submodule ℚ VV := ⨆ n, (st n).C with hCdef
  have hCmono : Monotone fun n => (st n).C := monotone_nat_of_le_succ hC
  have hkmono : Monotone fun n => (st n).k := monotone_nat_of_le_succ fun n => (hk n).le
  have hCle : ∀ n, (st n).C ≤ C := fun n => hCdef ▸ le_iSup (fun m => (st m).C) n
  have hkge : ∀ n, n ≤ (st n).k := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hk m))
  have hdir : Directed (· ≤ ·) fun n => (st n).C := fun a b =>
    ⟨max a b, hCmono (le_max_left a b), hCmono (le_max_right a b)⟩
  have hmemC : ∀ z : VV, z ∈ C ↔ ∃ n, z ∈ (st n).C := by
    intro z
    rw [hCdef]
    exact Submodule.mem_iSup_of_directed _ hdir
  -- `U` meets none of the finite blocks `C n`
  have hUCn : ∀ n, Disjoint U (st n).C := by
    intro n
    rw [disjoint_iff_inf_le]
    rintro z ⟨hz1, hz2⟩
    have hz3 : z ∈ (st n).A ⊔ (U ⊓ tail (st n).k) := by rw [← (st n).U_split]; exact hz1
    obtain ⟨a, ha, t, ht, rfl⟩ := Submodule.mem_sup.mp hz3
    have ht0 : t = 0 := by
      have hmem : t ∈ ((st n).A ⊔ (st n).C) ⊓ tail (st n).k := by
        refine ⟨?_, ht.2⟩
        have hrw : t = (a + t) - a := by abel
        rw [hrw]
        exact sub_mem (Submodule.mem_sup_right hz2) (Submodule.mem_sup_left ha)
      simpa using (st n).compl.disjoint.le_bot hmem
    have hmem2 : a ∈ (st n).A ⊓ (st n).C := ⟨ha, by rw [ht0, add_zero] at hz2; exact hz2⟩
    have ha0 := (st n).A_disj_C.le_bot hmem2
    rw [Submodule.mem_bot] at ha0
    simp [ha0, ht0]
  have hdisjUC : Disjoint U C := by
    rw [disjoint_iff_inf_le]
    rintro z ⟨hz1, hz2⟩
    obtain ⟨n, hn⟩ := (hmemC z).mp hz2
    exact (hUCn n).le_bot ⟨hz1, hn⟩
  have hcodisj : Codisjoint U C := by
    rw [codisjoint_iff, eq_top_iff]
    intro z _
    have hsingle : ∀ i : ℕ, Finsupp.single i (z i) ∈ U ⊔ C := by
      intro i
      rw [← Finsupp.smul_single_one i (z i)]
      refine Submodule.smul_mem _ _ ?_
      exact sup_le (le_sup_of_le_left (st (i + 1)).A_le)
        (le_sup_of_le_right (hCle (i + 1))) (hx i)
    have hz : z = z.sum fun i c => Finsupp.single i c := (Finsupp.sum_single z).symm
    rw [hz, Finsupp.sum]
    exact Submodule.sum_mem _ fun i _ => hsingle i
  -- the blocks of `C` beyond level `n` live in `tail (st n).k`
  have hCt' : ∀ n m, n ≤ m → (st m).C ≤ (st n).C ⊔ tail (st n).k := by
    intro n m hnm
    induction m with
    | zero =>
      have hn : n = 0 := Nat.le_zero.mp hnm
      subst hn; exact le_sup_left
    | succ p ih =>
      rcases Nat.lt_or_ge n (p + 1) with h | h
      · have hnp : n ≤ p := Nat.lt_succ_iff.mp h
        exact le_trans (hCt p)
          (sup_le (ih hnp) (le_sup_of_le_right (tail_anti (hkmono hnp))))
      · have hn : n = p + 1 := le_antisymm hnm h
        subst hn; exact le_sup_left
  have hCsplit : ∀ n, C ≤ (st n).C ⊔ (C ⊓ tail (st n).k) := by
    intro n
    rw [hCdef]
    refine iSup_le fun m => ?_
    rcases Nat.le_total m n with h | h
    · exact le_trans (hCmono h) le_sup_left
    · intro z hz
      obtain ⟨y, hy, t, ht, rfl⟩ := Submodule.mem_sup.mp (hCt' n m h hz)
      refine Submodule.add_mem_sup hy ⟨?_, ht⟩
      have hrw : t = (y + t) - y := by abel
      rw [hrw]
      exact sub_mem (hCle m hz) (hCle n hy)
  refine ⟨C, ⟨hdisjUC, hcodisj⟩, fun n => ⟨(st n).k, hkge n, ?_⟩⟩
  intro v hv
  have hvtop : v ∈ U ⊔ C := by rw [codisjoint_iff.mp hcodisj]; trivial
  obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.mp hvtop
  have hu2 : u ∈ (st n).A ⊔ (U ⊓ tail (st n).k) := by rw [← (st n).U_split]; exact hu
  obtain ⟨a, ha, u2, hu2', rfl⟩ := Submodule.mem_sup.mp hu2
  obtain ⟨cn, hcn, c2, hc2', rfl⟩ := Submodule.mem_sup.mp (hCsplit n hc)
  have hzero : a + cn = 0 := by
    have hmem : a + cn ∈ ((st n).A ⊔ (st n).C) ⊓ tail (st n).k := by
      refine ⟨Submodule.add_mem_sup ha hcn, ?_⟩
      have hrw : a + cn = a + u2 + (cn + c2) - u2 - c2 := by abel
      rw [hrw]
      exact sub_mem (sub_mem hv hu2'.2) hc2'.2
    simpa using (st n).compl.disjoint.le_bot hmem
  have ha0 : a = 0 := by
    have hmem : a ∈ (st n).A ⊓ (st n).C := by
      refine ⟨ha, ?_⟩
      have hrw : a = -cn := by rw [eq_neg_iff_add_eq_zero]; exact hzero
      rw [hrw]
      exact neg_mem hcn
    simpa using (st n).A_disj_C.le_bot hmem
  have hcn0 : cn = 0 := by rw [ha0, zero_add] at hzero; exact hzero
  rw [ha0, hcn0, zero_add, zero_add]
  exact Submodule.add_mem_sup hu2' hc2'

/-- **The splitting theorem.**  Every closed subspace `U` of `V = ℕ →₀ ℚ` has a complement `C`
such that `tail m = (U ⊓ tail m) ⊕ (C ⊓ tail m)` for cofinally many `m`. -/
theorem exists_isCompl_tailSplit (U : Submodule ℚ VV) (hU : IsClosedSub U) :
    ∃ C : Submodule ℚ VV, IsCompl U C ∧
      ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ tail m ≤ (U ⊓ tail m) ⊔ (C ⊓ tail m) := by
  refine exists_isCompl_tailSplit_of_chain U (stageSeq U hU) (fun n => ?_) (fun n => ?_)
    (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · exact (stageNext_spec U hU (stageSeq U hU n) (Finsupp.single n 1)).1
  · exact (stageNext_spec U hU (stageSeq U hU n) (Finsupp.single n 1)).2.1
  · exact (stageNext_spec U hU (stageSeq U hU n) (Finsupp.single n 1)).2.2.1
  · exact (stageNext_spec U hU (stageSeq U hU n) (Finsupp.single n 1)).2.2.2.1
  · exact (stageNext_spec U hU (stageSeq U hU n) (Finsupp.single n 1)).2.2.2.2

end R_174

end DartLean
