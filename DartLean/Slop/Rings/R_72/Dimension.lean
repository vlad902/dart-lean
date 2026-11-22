module

public import DartLean.Slop.Rings.R_72.Properties
public import DartLean.Slop.Rings.R_72.Def
public import DartLean.Slop.RingTheorems.T_544
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Matrix.MatrixColumnLength
public import DartLean.Slop.ChainConditions.CompositionLengthTriangular
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Framework.ZMod

@[expose] public section

namespace DartLean

/-- DART's recorded cardinality `512` (`DIM_000003`). -/
theorem R_72_natCard_eq : Nat.card R_72 = 512 := by
  change Nat.card ↥S_72 = 512
  rw [← Nat.card_eq_of_bijective _ e72Equiv.bijective]
  simp

/-- `DIM_000003`, as a cardinal. -/
@[dart_ring_fact]
theorem R_72_card_eq : Cardinal.mk R_72 = 512 := by
  rw [← Nat.cast_card, R_72_natCard_eq]
  norm_cast

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000072`: **`0`**, recorded by DART
on both sides with reason *"Logic (rings) 544: has Krull dimension (classical) 0 <=== ring is
Artinian on the left or right"*.  That rule is `T_544`, and the Artinian input is
`P_63_left_R_72` (the ring is finite).

Mathlib's `ringKrullDim` is commutative-only and `R_72` is noncommutative, so this uses
`ringClassicalKrullDim`, which `ringClassicalKrullDim_eq_ringKrullDim` shows agrees with it on
commutative rings. -/
@[dart_ring_fact]
theorem R_72_krullDim_eq : ringClassicalKrullDim R_72 = 0 :=
  T_544 (Or.inl P_63_left_R_72)

/-- The same on the right; `ringClassicalKrullDim` is left/right symmetric
(`ringClassicalKrullDim_op`), so this is the same statement read in `R_72ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_72_krullDim_op_eq : ringClassicalKrullDim R_72ᵐᵒᵖ = 0 := by
  rw [ringClassicalKrullDim_op]; exact R_72_krullDim_eq

theorem R_72_jacobson_sq_eq_bot : Ring.jacobson R_72 ^ 2 = ⊥ := by
  rw [jacobson_sq_eq_mul, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  have hx' : x ∈ J_72 := by rw [← R_72_jacobson_eq]; exact hx
  have hy' : y ∈ J_72 := by rw [← R_72_jacobson_eq]; exact hy
  exact J_72_mul_eq_zero hx' hy'

theorem R_72_jacobson_ne_bot : Ring.jacobson R_72 ≠ ⊥ := by
  intro h
  have hmem : (e72 0 0 0 0 1 0 0 0 0 : R_72) ∈ Ring.jacobson R_72 := by
    rw [← SetLike.mem_coe, R_72_jacobson_eq]; exact ⟨1, 0, 0, 0, rfl⟩
  rw [h, Ideal.mem_bot, show (0 : R_72) = e72 0 0 0 0 0 0 0 0 0 from e72_zero, e72_eq_iff_params]
    at hmem
  exact absurd hmem.2.2.2.2.1 (by decide)

/-- **DART's `DIM_000007` for `RING_000072`**, left: Loewy length `2`. -/
@[dart_ring_fact]
theorem R_72_loewyLength_eq : loewyLengthLeft R_72 = 2 :=
  loewyLengthLeft_eq_two_of_finite R_72_jacobson_sq_eq_bot R_72_jacobson_ne_bot

/-- **DART's `DIM_000007` for `RING_000072`**, right: Loewy length `2`. -/
@[dart_ring_fact]
theorem R_72_loewyLength_op_eq : loewyLengthLeft R_72ᵐᵒᵖ = 2 :=
  loewyLengthRight_eq_two_of_finite R_72_jacobson_sq_eq_bot R_72_jacobson_ne_bot

/-! ### Uniform dimension `3` on both sides

Both socles are `J = {a = b = c = d = r = 0}`, with free parameters `p, q, s, t`.  As a **left**
module `J = (p, q)ᵀ ⊕ s ⊕ t`: the column `(p, q)ᵀ` is the simple `M₂(𝔽₂)`-module (`4` elements)
and `s`, `t` are each a copy of the simple `𝔽₂` on which `r` acts.  As a **right** module
`J = p ⊕ q ⊕ (s, t)`, symmetrically.  Each decomposition is a direct sum of three simple
submodules whose sum is the (essential) socle, so `udim = 3` on both sides. -/

namespace R_72

theorem exists_mat_mul (p q p' q' : ZMod 2) (h : ¬ (p = 0 ∧ q = 0)) :
    ∃ a b c d : ZMod 2, a * p + b * q = p' ∧ c * p + d * q = q' := by
  revert p q p' q'; decide

/-- A left ideal cut out by `e72` coordinates. -/
def coordIdeal (P : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → Prop) (h0 : P 0 0 0 0)
    (hadd : ∀ p q s t p' q' s' t', P p q s t → P p' q' s' t' →
      P (p + p') (q + q') (s + s') (t + t'))
    (hmul : ∀ a b c d r p q s t, P p q s t →
      P (a * p + b * q) (c * p + d * q) (r * s) (r * t)) : Ideal R_72 where
  carrier := {x | ∃ p q s t, P p q s t ∧ x = e72 0 0 0 0 p q 0 s t}
  zero_mem' := ⟨0, 0, 0, 0, h0, e72_zero⟩
  add_mem' := by
    rintro _ _ ⟨p, q, s, t, h, rfl⟩ ⟨p', q', s', t', h', rfl⟩
    exact ⟨_, _, _, _, hadd _ _ _ _ _ _ _ _ h h', by rw [e72_add]; simp⟩
  smul_mem' := by
    rintro x _ ⟨p, q, s, t, h, rfl⟩
    obtain ⟨a, b, c, d, p₀, q₀, r, s₀, t₀, rfl⟩ := e72_surjective x
    refine ⟨_, _, _, _, hmul a b c d r p q s t h, ?_⟩
    rw [smul_eq_mul, e72_mul_e72]; simp

theorem mem_coordIdeal {P h0 hadd hmul} {x : R_72} :
    x ∈ coordIdeal P h0 hadd hmul ↔ ∃ p q s t, P p q s t ∧ x = e72 0 0 0 0 p q 0 s t := Iff.rfl

/-- The column `(p, q)ᵀ`. -/
def colPQ : Ideal R_72 := coordIdeal (fun _ _ s t => s = 0 ∧ t = 0) ⟨rfl, rfl⟩
  (fun _ _ _ _ _ _ _ _ h h' => by simp [h.1, h.2, h'.1, h'.2])
  (fun _ _ _ _ _ _ _ _ _ h => by simp [h.1, h.2])

/-- The `s`-entry. -/
def entS : Ideal R_72 := coordIdeal (fun p q _ t => p = 0 ∧ q = 0 ∧ t = 0) ⟨rfl, rfl, rfl⟩
  (fun _ _ _ _ _ _ _ _ h h' => by simp [h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2])
  (fun _ _ _ _ _ _ _ _ _ h => by simp [h.1, h.2.1, h.2.2])

/-- The `t`-entry. -/
def entT : Ideal R_72 := coordIdeal (fun p q s _ => p = 0 ∧ q = 0 ∧ s = 0) ⟨rfl, rfl, rfl⟩
  (fun _ _ _ _ _ _ _ _ h h' => by simp [h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2])
  (fun _ _ _ _ _ _ _ _ _ h => by simp [h.1, h.2.1, h.2.2])

/-- The row `(s, t)`. -/
def rowST : Ideal R_72 := coordIdeal (fun p q _ _ => p = 0 ∧ q = 0) ⟨rfl, rfl⟩
  (fun _ _ _ _ _ _ _ _ h h' => by simp [h.1, h.2, h'.1, h'.2])
  (fun _ _ _ _ _ _ _ _ _ h => by simp [h.1, h.2])

theorem e72_ne_zero_iff {p q s t : ZMod 2} :
    e72 0 0 0 0 p q 0 s t ≠ 0 ↔ ¬ (p = 0 ∧ q = 0 ∧ s = 0 ∧ t = 0) := by
  rw [Ne, e72_zero, e72_eq_iff_params]; simp

theorem isAtom_colPQ : IsAtom colPQ := by
  refine ⟨fun h => ?_, fun L hL => ?_⟩
  · have : e72 0 0 0 0 1 0 0 0 0 ∈ colPQ := ⟨1, 0, 0, 0, ⟨rfl, rfl⟩, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact (e72_ne_zero_iff.mpr (by simp)) this
  · by_contra hL0
    obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
    obtain ⟨p, q, s, t, ⟨rfl, rfl⟩, rfl⟩ := hL.le hyL
    have hpq : ¬ (p = 0 ∧ q = 0) := fun h => e72_ne_zero_iff.mp hy0 ⟨h.1, h.2, rfl, rfl⟩
    refine hL.not_ge fun x hx => ?_
    obtain ⟨p', q', s', t', ⟨rfl, rfl⟩, rfl⟩ := hx
    obtain ⟨a, b, c, d, h1, h2⟩ := exists_mat_mul p q p' q' hpq
    have := L.smul_mem (e72 a b c d 0 0 0 0 0) hyL
    rw [smul_eq_mul, e72_mul_e72] at this
    simpa [h1, h2] using this

theorem isAtom_of_single {I : Ideal R_72} {g : R_72} (hg : g ≠ 0) (hgI : g ∈ I)
    (hI : ∀ x ∈ I, x = 0 ∨ x = g) : IsAtom I := by
  refine ⟨fun h => hg (by rw [h, Submodule.mem_bot] at hgI; exact hgI), fun L hL => ?_⟩
  by_contra hL0
  obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  refine hL.not_ge fun x hx => ?_
  rcases hI x hx with rfl | rfl
  · exact zero_mem _
  · rcases hI y (hL.le hyL) with h | h
    · exact absurd h hy0
    · exact h ▸ hyL

theorem isAtom_entS : IsAtom entS := by
  refine isAtom_of_single (g := e72 0 0 0 0 0 0 0 1 0) (e72_ne_zero_iff.mpr (by simp))
    ⟨0, 0, 1, 0, ⟨rfl, rfl, rfl⟩, rfl⟩ fun x hx => ?_
  obtain ⟨p, q, s, t, ⟨rfl, rfl, rfl⟩, rfl⟩ := hx
  rcases DartLean.SemiArtinianCompletion.zmod2_cases s with rfl | rfl
  · exact Or.inl e72_zero.symm
  · exact Or.inr rfl

theorem isAtom_entT : IsAtom entT := by
  refine isAtom_of_single (g := e72 0 0 0 0 0 0 0 0 1) (e72_ne_zero_iff.mpr (by simp))
    ⟨0, 0, 0, 1, ⟨rfl, rfl, rfl⟩, rfl⟩ fun x hx => ?_
  obtain ⟨p, q, s, t, ⟨rfl, rfl, rfl⟩, rfl⟩ := hx
  rcases DartLean.SemiArtinianCompletion.zmod2_cases t with rfl | rfl
  · exact Or.inl e72_zero.symm
  · exact Or.inr rfl

theorem disjoint_entS_entT : Disjoint entS entT := by
  rw [Submodule.disjoint_def]
  rintro x ⟨p, q, s, t, ⟨rfl, rfl, rfl⟩, rfl⟩ ⟨p', q', s', t', ⟨h1, h2, h3⟩, h⟩
  rw [e72_eq_iff_params] at h
  obtain ⟨-, -, -, -, -, -, -, hs, -⟩ := h
  rw [hs, h3]; exact e72_zero.symm

theorem entS_sup_entT_le : entS ⊔ entT ≤ rowST :=
  sup_le (fun _ ⟨p, q, s, t, h, hx⟩ => ⟨p, q, s, t, ⟨h.1, h.2.1⟩, hx⟩)
    (fun _ ⟨p, q, s, t, h, hx⟩ => ⟨p, q, s, t, ⟨h.1, h.2.1⟩, hx⟩)

theorem disjoint_colPQ_rowST : Disjoint colPQ rowST := by
  rw [Submodule.disjoint_def]
  rintro x ⟨p, q, s, t, ⟨rfl, rfl⟩, rfl⟩ ⟨p', q', s', t', ⟨h1, h2⟩, h⟩
  rw [e72_eq_iff_params] at h
  obtain ⟨-, -, -, -, rfl, rfl, -, -, -⟩ := h
  rw [h1, h2]; exact e72_zero.symm

theorem jacobson_le_sup : Ring.jacobson R_72 ≤ colPQ ⊔ (entS ⊔ entT) := by
  intro x hx
  rw [← SetLike.mem_coe, R_72_jacobson_eq] at hx
  obtain ⟨p, q, s, t, rfl⟩ := hx
  have hsplit : e72 0 0 0 0 p q 0 s t
      = e72 0 0 0 0 p q 0 0 0 + (e72 0 0 0 0 0 0 0 s 0 + e72 0 0 0 0 0 0 0 0 t) := by
    rw [e72_add, e72_add]; simp
  rw [hsplit]
  exact Submodule.add_mem_sup ⟨p, q, 0, 0, ⟨rfl, rfl⟩, rfl⟩
    (Submodule.add_mem_sup ⟨0, 0, s, 0, ⟨rfl, rfl, rfl⟩, rfl⟩ ⟨0, 0, 0, t, ⟨rfl, rfl, rfl⟩, rfl⟩)

end R_72

open R_72 in
/-- **`DIM_000006` (left) for `RING_000072`: uniform dimension `3`.** -/
@[dart_ring_fact]
theorem R_72_udim_eq : udim R_72 R_72 = 3 := by
  have : IsArtinianRing R_72 := isArtinian_of_finite
  refine udim_eq_three_of_isSimpleModule (isSimpleModule_iff_isAtom.mpr isAtom_colPQ)
    (isSimpleModule_iff_isAtom.mpr isAtom_entS) (isSimpleModule_iff_isAtom.mpr isAtom_entT)
    disjoint_entS_entT (disjoint_colPQ_rowST.mono_right entS_sup_entT_le) ?_
  refine IsEssential.mono jacobson_le_sup ?_
  rw [← R_72.socle_eq_jacobson]
  exact isEssential_socle_of_isArtinianRing R_72

namespace R_72

open MulOpposite

theorem exists_row_mul (s t s' t' : ZMod 2) (h : ¬ (s = 0 ∧ t = 0)) :
    ∃ a b c d : ZMod 2, s * a + t * c = s' ∧ s * b + t * d = t' := by
  revert s t s' t'; decide

/-- A right ideal of `R_72` (left ideal of `R_72ᵐᵒᵖ`) cut out by `e72` coordinates on `J`. -/
def coordIdealOp (P : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → Prop) (h0 : P 0 0 0 0)
    (hadd : ∀ p q s t p' q' s' t', P p q s t → P p' q' s' t' →
      P (p + p') (q + q') (s + s') (t + t'))
    (hmul : ∀ a b c d r p q s t, P p q s t →
      P (p * r) (q * r) (s * a + t * c) (s * b + t * d)) : Ideal R_72ᵐᵒᵖ where
  carrier := {x | ∃ p q s t, P p q s t ∧ x = op (e72 0 0 0 0 p q 0 s t)}
  zero_mem' := ⟨0, 0, 0, 0, h0, by rw [← e72_zero, op_zero]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, s, t, h, rfl⟩ ⟨p', q', s', t', h', rfl⟩
    exact ⟨_, _, _, _, hadd _ _ _ _ _ _ _ _ h h', by rw [← op_add, e72_add]; simp⟩
  smul_mem' := by
    rintro x _ ⟨p, q, s, t, h, rfl⟩
    obtain ⟨x, rfl⟩ := op_surjective x
    obtain ⟨a, b, c, d, p₀, q₀, r, s₀, t₀, rfl⟩ := e72_surjective x
    refine ⟨_, _, _, _, hmul a b c d r p q s t h, ?_⟩
    rw [smul_eq_mul, ← op_mul, e72_mul_e72]; simp

def opP : Ideal R_72ᵐᵒᵖ := coordIdealOp (fun _ q s t => q = 0 ∧ s = 0 ∧ t = 0) ⟨rfl, rfl, rfl⟩
  (fun _ _ _ _ _ _ _ _ h h' => by simp [h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2])
  (fun _ _ _ _ _ _ _ _ _ h => by simp [h.1, h.2.1, h.2.2])

def opQ : Ideal R_72ᵐᵒᵖ := coordIdealOp (fun p _ s t => p = 0 ∧ s = 0 ∧ t = 0) ⟨rfl, rfl, rfl⟩
  (fun _ _ _ _ _ _ _ _ h h' => by simp [h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2])
  (fun _ _ _ _ _ _ _ _ _ h => by simp [h.1, h.2.1, h.2.2])

def opST : Ideal R_72ᵐᵒᵖ := coordIdealOp (fun p q _ _ => p = 0 ∧ q = 0) ⟨rfl, rfl⟩
  (fun _ _ _ _ _ _ _ _ h h' => by simp [h.1, h.2, h'.1, h'.2])
  (fun _ _ _ _ _ _ _ _ _ h => by simp [h.1, h.2])

def opPQ : Ideal R_72ᵐᵒᵖ := coordIdealOp (fun _ _ s t => s = 0 ∧ t = 0) ⟨rfl, rfl⟩
  (fun _ _ _ _ _ _ _ _ h h' => by simp [h.1, h.2, h'.1, h'.2])
  (fun _ _ _ _ _ _ _ _ _ h => by simp [h.1, h.2])

theorem op_e72_ne_zero_iff {p q s t : ZMod 2} :
    op (e72 0 0 0 0 p q 0 s t) ≠ 0 ↔ ¬ (p = 0 ∧ q = 0 ∧ s = 0 ∧ t = 0) := by
  rw [Ne, op_eq_zero_iff]; exact e72_ne_zero_iff

theorem isAtom_of_single_op {I : Ideal R_72ᵐᵒᵖ} {g : R_72ᵐᵒᵖ} (hg : g ≠ 0) (hgI : g ∈ I)
    (hI : ∀ x ∈ I, x = 0 ∨ x = g) : IsAtom I := by
  refine ⟨fun h => hg (by rw [h, Submodule.mem_bot] at hgI; exact hgI), fun L hL => ?_⟩
  by_contra hL0
  obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  refine hL.not_ge fun x hx => ?_
  rcases hI x hx with rfl | rfl
  · exact zero_mem _
  · rcases hI y (hL.le hyL) with h | h
    · exact absurd h hy0
    · exact h ▸ hyL

theorem isAtom_opP : IsAtom opP := by
  refine isAtom_of_single_op (g := op (e72 0 0 0 0 1 0 0 0 0)) (op_e72_ne_zero_iff.mpr (by simp))
    ⟨1, 0, 0, 0, ⟨rfl, rfl, rfl⟩, rfl⟩ fun x hx => ?_
  obtain ⟨p, q, s, t, ⟨rfl, rfl, rfl⟩, rfl⟩ := hx
  rcases DartLean.SemiArtinianCompletion.zmod2_cases p with rfl | rfl
  · exact Or.inl (by rw [← e72_zero, op_zero])
  · exact Or.inr rfl

theorem isAtom_opQ : IsAtom opQ := by
  refine isAtom_of_single_op (g := op (e72 0 0 0 0 0 1 0 0 0)) (op_e72_ne_zero_iff.mpr (by simp))
    ⟨0, 1, 0, 0, ⟨rfl, rfl, rfl⟩, rfl⟩ fun x hx => ?_
  obtain ⟨p, q, s, t, ⟨rfl, rfl, rfl⟩, rfl⟩ := hx
  rcases DartLean.SemiArtinianCompletion.zmod2_cases q with rfl | rfl
  · exact Or.inl (by rw [← e72_zero, op_zero])
  · exact Or.inr rfl

theorem isAtom_opST : IsAtom opST := by
  refine ⟨fun h => ?_, fun L hL => ?_⟩
  · have : op (e72 0 0 0 0 0 0 0 1 0) ∈ opST := ⟨0, 0, 1, 0, ⟨rfl, rfl⟩, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact (op_e72_ne_zero_iff.mpr (by simp)) this
  · by_contra hL0
    obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
    obtain ⟨p, q, s, t, ⟨rfl, rfl⟩, rfl⟩ := hL.le hyL
    have hst : ¬ (s = 0 ∧ t = 0) := fun h => op_e72_ne_zero_iff.mp hy0 ⟨rfl, rfl, h.1, h.2⟩
    refine hL.not_ge fun x hx => ?_
    obtain ⟨p', q', s', t', ⟨rfl, rfl⟩, rfl⟩ := hx
    obtain ⟨a, b, c, d, h1, h2⟩ := exists_row_mul s t s' t' hst
    have := L.smul_mem (op (e72 a b c d 0 0 0 0 0)) hyL
    rw [smul_eq_mul, ← op_mul, e72_mul_e72] at this
    simpa [h1, h2] using this

theorem disjoint_opP_opQ : Disjoint opP opQ := by
  rw [Submodule.disjoint_def]
  rintro x ⟨p, q, s, t, ⟨rfl, rfl, rfl⟩, rfl⟩ ⟨p', q', s', t', ⟨h1, h2, h3⟩, h⟩
  rw [op_inj, e72_eq_iff_params] at h
  obtain ⟨-, -, -, -, hp, -, -, -, -⟩ := h
  rw [hp, h1, ← e72_zero, op_zero]

theorem opP_sup_opQ_le : opP ⊔ opQ ≤ opPQ :=
  sup_le (fun _ ⟨p, q, s, t, h, hx⟩ => ⟨p, q, s, t, ⟨h.2.1, h.2.2⟩, hx⟩)
    (fun _ ⟨p, q, s, t, h, hx⟩ => ⟨p, q, s, t, ⟨h.2.1, h.2.2⟩, hx⟩)

theorem disjoint_opST_opPQ : Disjoint opST opPQ := by
  rw [Submodule.disjoint_def]
  rintro x ⟨p, q, s, t, ⟨rfl, rfl⟩, rfl⟩ ⟨p', q', s', t', ⟨h1, h2⟩, h⟩
  rw [op_inj, e72_eq_iff_params] at h
  obtain ⟨-, -, -, -, -, -, -, hs, ht⟩ := h
  rw [hs, ht, h1, h2, ← e72_zero, op_zero]

theorem socle_op_le_sup : Ring.socle R_72ᵐᵒᵖ ≤ opST ⊔ (opP ⊔ opQ) := by
  intro x hx
  rw [← SetLike.mem_coe, R_72_socle_op_eq] at hx
  obtain ⟨x, rfl⟩ := op_surjective x
  obtain ⟨p, q, s, t, hxe⟩ := hx
  simp only [unop_op] at hxe
  subst hxe
  have hsplit : op (e72 0 0 0 0 p q 0 s t)
      = op (e72 0 0 0 0 0 0 0 s t) + (op (e72 0 0 0 0 p 0 0 0 0) + op (e72 0 0 0 0 0 q 0 0 0)) := by
    rw [← op_add, ← op_add, e72_add, e72_add]; simp
  rw [hsplit]
  exact Submodule.add_mem_sup ⟨0, 0, s, t, ⟨rfl, rfl⟩, rfl⟩
    (Submodule.add_mem_sup ⟨p, 0, 0, 0, ⟨rfl, rfl, rfl⟩, rfl⟩ ⟨0, q, 0, 0, ⟨rfl, rfl, rfl⟩, rfl⟩)

end R_72

open R_72 in
/-- **`DIM_000006` (right) for `RING_000072`: uniform dimension `3`.** -/
@[dart_ring_fact]
theorem R_72_udim_op_eq : udim R_72ᵐᵒᵖ R_72ᵐᵒᵖ = 3 := by
  have : Finite R_72ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  have : IsArtinianRing R_72ᵐᵒᵖ := isArtinian_of_finite
  refine udim_eq_three_of_isSimpleModule (isSimpleModule_iff_isAtom.mpr isAtom_opST)
    (isSimpleModule_iff_isAtom.mpr isAtom_opP) (isSimpleModule_iff_isAtom.mpr isAtom_opQ)
    disjoint_opP_opQ (disjoint_opST_opPQ.mono_right opP_sup_opQ_le) ?_
  exact IsEssential.mono socle_op_le_sup (isEssential_socle_of_isArtinianRing R_72ᵐᵒᵖ)

/-! ### Composition length `6` on both sides

`ℓ(R) = ℓ(J) + ℓ(R/J)`: `J` is the socle, of length `udim = 3` (`length_socle_eq_of_udim`), and
`R/J ≅ M₂(𝔽₂) × 𝔽₂` has length `2 + 1`.  The same on the right, with `(M₂(𝔽₂) × 𝔽₂)ᵐᵒᵖ`.  (The
composition factors are three copies of the `4`-element simple and three of the `2`-element
ones.) -/

namespace R_72

/-- `R_72 ↠ M₂(𝔽₂) × 𝔽₂`, with kernel `J`. -/
def toProd : R_72 →+* Matrix (Fin 2) (Fin 2) (ZMod 2) × ZMod 2 := RingHom.prod φ_72 ψ_72

theorem toProd_surjective : Function.Surjective toProd := by
  rintro ⟨A, r⟩
  refine ⟨e72 (A 0 0) (A 0 1) (A 1 0) (A 1 1) 0 0 r 0 0, ?_⟩
  change (φ_72 _, ψ_72 _) = _
  rw [φ_72_e72, ψ_72_e72]
  refine Prod.ext ?_ rfl
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem ker_toProd : RingHom.ker toProd = Ring.jacobson R_72 := by
  ext x
  rw [RingHom.mem_ker, ← SetLike.mem_coe, R_72_jacobson_eq, mem_J_72_iff]
  exact Prod.ext_iff

/-- The quotient map is a semilinear bijection `R_72 ⧸ J → R_72 ⧸ J` over `R_72 ↠ R_72 ⧸ J`. -/
theorem length_quotient_jacobson :
    Module.length R_72 (R_72 ⧸ Ring.jacobson R_72) = 3 := by
  have : RingHomSurjective (Ideal.Quotient.mk (Ring.jacobson R_72)) :=
    ⟨Ideal.Quotient.mk_surjective⟩
  let f : (R_72 ⧸ Ring.jacobson R_72) →ₛₗ[Ideal.Quotient.mk (Ring.jacobson R_72)]
      (R_72 ⧸ Ring.jacobson R_72) :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl }
  rw [length_eq_of_semilinear f Function.bijective_id]
  have e : (R_72 ⧸ Ring.jacobson R_72) ≃+* Matrix (Fin 2) (Fin 2) (ZMod 2) × ZMod 2 :=
    (Ideal.quotEquivOfEq ker_toProd.symm).trans
      (RingHom.quotientKerEquivOfSurjective toProd_surjective)
  rw [length_eq_of_ringEquiv e, length_prod_ring, length_matrix_eq_of_field,
    length_self_eq_one_of_divisionRing]
  rfl

end R_72

/-- **`DIM_000002` (left) for `RING_000072`: composition length `6`.** -/
@[dart_ring_fact]
theorem R_72_length_eq : Module.length R_72 R_72 = 6 := by
  have : IsArtinianRing R_72 := isArtinian_of_finite
  rw [length_eq_add_submodule (Ring.jacobson R_72), R_72.length_quotient_jacobson,
    ← R_72.socle_eq_jacobson, length_socle_eq_of_udim R_72_udim_eq]
  rfl

namespace R_72

open MulOpposite

theorem socle_op_eq_jacobson : Ring.socle R_72ᵐᵒᵖ = Ring.jacobson R_72ᵐᵒᵖ := by
  ext x
  obtain ⟨x, rfl⟩ := op_surjective x
  rw [← SetLike.mem_coe, R_72_socle_op_eq, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff,
    ← SetLike.mem_coe (p := Ring.jacobson R_72), R_72_jacobson_eq]
  rfl

/-- `R_72ᵐᵒᵖ ↠ (M₂(𝔽₂) × 𝔽₂)ᵐᵒᵖ`. -/
def toProdOp : R_72ᵐᵒᵖ →+* (Matrix (Fin 2) (Fin 2) (ZMod 2) × ZMod 2)ᵐᵒᵖ := RingHom.op toProd

theorem toProdOp_surjective : Function.Surjective toProdOp := by
  intro y
  obtain ⟨x, hx⟩ := toProd_surjective y.unop
  exact ⟨op x, by rw [toProdOp, RingHom.op_apply_apply, unop_op, hx, op_unop]⟩

theorem ker_toProdOp : RingHom.ker toProdOp = Ring.jacobson R_72ᵐᵒᵖ := by
  ext x
  obtain ⟨x, rfl⟩ := op_surjective x
  rw [RingHom.mem_ker, toProdOp, RingHom.op_apply_apply, unop_op, op_eq_zero_iff,
    ← RingHom.mem_ker, ker_toProd, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]

theorem length_quotient_jacobson_op :
    Module.length R_72ᵐᵒᵖ (R_72ᵐᵒᵖ ⧸ Ring.jacobson R_72ᵐᵒᵖ) = 3 := by
  have : RingHomSurjective (Ideal.Quotient.mk (Ring.jacobson R_72ᵐᵒᵖ)) :=
    ⟨Ideal.Quotient.mk_surjective⟩
  let f : (R_72ᵐᵒᵖ ⧸ Ring.jacobson R_72ᵐᵒᵖ) →ₛₗ[Ideal.Quotient.mk (Ring.jacobson R_72ᵐᵒᵖ)]
      (R_72ᵐᵒᵖ ⧸ Ring.jacobson R_72ᵐᵒᵖ) :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl }
  rw [length_eq_of_semilinear f Function.bijective_id]
  have e : (R_72ᵐᵒᵖ ⧸ Ring.jacobson R_72ᵐᵒᵖ) ≃+* (Matrix (Fin 2) (Fin 2) (ZMod 2) × ZMod 2)ᵐᵒᵖ :=
    (Ideal.quotEquivOfEq ker_toProdOp.symm).trans
      (RingHom.quotientKerEquivOfSurjective toProdOp_surjective)
  rw [length_eq_of_ringEquiv e, length_prod_ring_op, length_matrix_op_eq_of_field,
    length_self_eq_one_of_divisionRing]
  rfl

end R_72

/-- **`DIM_000002` (right) for `RING_000072`: composition length `6`.** -/
@[dart_ring_fact]
theorem R_72_length_op_eq : Module.length R_72ᵐᵒᵖ R_72ᵐᵒᵖ = 6 := by
  have : Finite R_72ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  have : IsArtinianRing R_72ᵐᵒᵖ := isArtinian_of_finite
  rw [length_eq_add_submodule (Ring.jacobson R_72ᵐᵒᵖ), R_72.length_quotient_jacobson_op,
    ← R_72.socle_op_eq_jacobson, length_socle_eq_of_udim R_72_udim_op_eq]
  rfl

end DartLean
