module

public import DartLean.Slop.ChainConditions.BezoutMatrixFractions
public import DartLean.Slop.Completion.LinearCompactSemiperfect
public import DartLean.Slop.Divisibility.CompactChainOreBasic
public import DartLean.Slop.Divisibility.SemiperfectBezoutOre
public import DartLean.Slop.RingProperties.P_170.Meta
public import DartLean.Slop.RingTheorems.T_520
public import DartLean.Slop.RingTheorems.T_70
public import DartLean.Slop.RingTheorems.T_101287
public import DartLean.Slop.Distributive.SerialSemiprimeNoetherian

@[expose] public section

/-! # Matrix rings over classical quotients of left chain rings

A largest entry of a regular matrix over a left chain ring is regular. If regular
elements are units, its row and column split off, and induction gives a matrix inverse.
The block decomposition uses the idempotent formulation of Warfield's theorem
(*Serial rings and finitely presented modules*, 1975, Theorem 1.14).
-/

namespace DartLean.CompactChainOre

open _root_.Matrix

universe u

private theorem isUnit_reindex {S α β : Type*} [Ring S] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e f : β ≃ α) (X : Matrix α α S)
    (h : IsUnit (X.submatrix e f)) : IsUnit X := by
  obtain ⟨Y, hXY, hYX⟩ := isUnit_iff_exists.mp h
  have eqX : (X.submatrix e f).submatrix e.symm f.symm = X := by
    ext i j
    simp
  refine isUnit_iff_exists.mpr ⟨Y.submatrix f.symm e.symm, ?_, ?_⟩
  · rw [← eqX, submatrix_mul_equiv, hXY, submatrix_one_equiv]
  · rw [← eqX, submatrix_mul_equiv, hYX, submatrix_one_equiv]

private theorem regular_reindex {S α β : Type*} [Ring S] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e f : β ≃ α) {X : Matrix α α S}
    (h : X ∈ nonZeroDivisors (Matrix α α S)) :
    X.submatrix e f ∈ nonZeroDivisors (Matrix β β S) := by
  have eqX : (X.submatrix e f).submatrix e.symm f.symm = X := by
    ext i j
    simp
  refine mem_nonZeroDivisors_iff.mpr ⟨fun Y hy => ?_, fun Y hy => ?_⟩
  · have hy' : X * Y.submatrix f.symm e.symm = 0 := by
      rw [← eqX, submatrix_mul_equiv, hy]
      rfl
    have hz := (mem_nonZeroDivisors_iff.mp h).1 _ hy'
    ext i j
    simpa using congrArg (fun M : Matrix α α S => M (f i) (e j)) hz
  · have hy' : Y.submatrix f.symm e.symm * X = 0 := by
      rw [← eqX, submatrix_mul_equiv, hy]
      rfl
    have hz := (mem_nonZeroDivisors_iff.mp h).2 _ hy'
    ext i j
    simpa using congrArg (fun M : Matrix α α S => M (f i) (e j)) hz

/-- A largest entry of a regular matrix over a left chain ring is itself regular. -/
private theorem regular_pivot {S α : Type*} [Ring S] [Nontrivial S] [Fintype α]
    [DecidableEq α] [Nonempty α]
    (hch : ∀ a b : S, (∃ t, a = t * b) ∨ ∃ t, b = t * a)
    {X : Matrix α α S} (hX : X ∈ nonZeroDivisors (Matrix α α S)) :
    ∃ i j, X i j ∈ nonZeroDivisors S := by
  obtain ⟨⟨i₀, j₀⟩, -, hx⟩ := BezoutOre.exists_max hch (Finset.univ : Finset (α × α))
    Finset.univ_nonempty fun p => X p.1 p.2
  choose c hc using fun i j => hx (i, j) (Finset.mem_univ _)
  let a := X i₀ j₀
  refine ⟨i₀, j₀, mem_nonZeroDivisors_iff.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · let Y : Matrix α α S := Matrix.diagonal fun _ => y
    have hXY : X * Y = 0 := by
      ext i j
      rw [Matrix.mul_diagonal, hc i j, mul_assoc]
      change c i j * (a * y) = 0
      rw [hy, mul_zero]
    have hzero := (mem_nonZeroDivisors_iff.mp hX).1 Y hXY
    simpa [Y] using congrArg (fun M : Matrix α α S => M j₀ j₀) hzero
  · by_contra hy₀
    obtain ⟨z, hz, hzX⟩ := BezoutOre.exists_common_ann hch Finset.univ (X i₀)
      (fun j _ => by rw [hc i₀ j]; exact BezoutOre.exists_ann_mul hch hy₀ hy _) one_ne_zero
    let Y : Matrix α α S := Matrix.single i₀ i₀ z
    have hYX : Y * X = 0 := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
      · by_cases hi : i = i₀
        · subst i
          simpa [Y] using hzX j (Finset.mem_univ j)
        · simp [Y, Matrix.single, Ne.symm hi]
      · intro i' _ hi'
        simp [Y, Matrix.single, Ne.symm hi']
      · simp
    have hzero := (mem_nonZeroDivisors_iff.mp hX).2 Y hYX
    exact hz (by simpa [Y] using congrArg (fun M : Matrix α α S => M i₀ i₀) hzero)

private theorem isUnit_fromBlocks₁₁ {S : Type*} [Ring S]
    {A : Matrix (Fin 1) (Fin 1) S} (hA : IsUnit (A 0 0)) : IsUnit A := by
  obtain ⟨z, hz₁, hz₂⟩ := isUnit_iff_exists.mp hA
  refine isUnit_iff_exists.mpr ⟨Matrix.of fun _ _ => z, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, hz₁, hz₂]

/-- A regular square matrix over a left chain ring is a unit if every regular scalar is a unit. -/
theorem isUnit_regular_matrix_fin {S : Type*} [Ring S] [Nontrivial S]
    (hch : ∀ a b : S, (∃ t, a = t * b) ∨ ∃ t, b = t * a)
    (hreg : ∀ a ∈ nonZeroDivisors S, IsUnit a) :
    ∀ n (X : Matrix (Fin n) (Fin n) S),
      X ∈ nonZeroDivisors (Matrix (Fin n) (Fin n) S) → IsUnit X := by
  intro n
  induction n with
  | zero =>
    intro X _
    rw [Subsingleton.elim X 1]
    exact isUnit_one
  | succ n ih =>
    intro X hX
    obtain ⟨i, j, hp⟩ := regular_pivot hch hX
    let e₀ : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    let i₀ := e₀ (Sum.inl 0)
    let e := e₀.trans (Equiv.swap i₀ i)
    let f := e₀.trans (Equiv.swap i₀ j)
    let W := X.submatrix e f
    have hW : W ∈ nonZeroDivisors _ := regular_reindex e f hX
    let A := W.toBlocks₁₁
    let B := W.toBlocks₁₂
    let C := W.toBlocks₂₁
    let D := W.toBlocks₂₂
    have hA : IsUnit A := isUnit_fromBlocks₁₁ (by
      change IsUnit (X (Equiv.swap i₀ i i₀) (Equiv.swap i₀ j i₀))
      simpa only [Equiv.swap_apply_left] using hreg _ hp)
    obtain ⟨U, hAU, hUA⟩ := isUnit_iff_exists.mp hA
    let V := D - (C * U) * B
    let E := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) S) 0 (C * U) (1 : Matrix (Fin n) (Fin n) S)
    let F := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) S) (U * B) 0 (1 : Matrix (Fin n) (Fin n) S)
    let G := Matrix.fromBlocks A (0 : Matrix (Fin 1) (Fin n) S) 0 V
    have hE : IsUnit E := by
      refine isUnit_iff_exists.mpr ⟨Matrix.fromBlocks 1 0 (-(C * U)) 1, ?_, ?_⟩ <;>
        simp [E, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    have hF : IsUnit F := by
      refine isUnit_iff_exists.mpr ⟨Matrix.fromBlocks 1 (-(U * B)) 0 1, ?_, ?_⟩ <;>
        simp [F, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    have hsplit : E * G * F = W := by
      simp only [E, G, F, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
      have hCA : (C * U) * A = C := by rw [Matrix.mul_assoc, hUA, Matrix.mul_one]
      have hAB : A * (U * B) = B := by rw [← Matrix.mul_assoc, hAU, Matrix.one_mul]
      have hD : C * (U * B) + V = D := by
        change C * (U * B) + (D - (C * U) * B) = D
        rw [← Matrix.mul_assoc]
        abel
      rw [hCA, hAB, hD]
      exact Matrix.fromBlocks_toBlocks W
    have hG : G ∈ nonZeroDivisors _ := by
      obtain ⟨eU, heU⟩ := hE
      obtain ⟨fU, hfU⟩ := hF
      have hInv : (↑eU⁻¹ : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) S) * W *
          (↑fU⁻¹ : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) S) = G := by
        rw [← hsplit, ← heU, ← hfU]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
          Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      exact hInv ▸ (nonZeroDivisors _).mul_mem
        ((nonZeroDivisors _).mul_mem eU⁻¹.isUnit.mem_nonZeroDivisors hW)
        fU⁻¹.isUnit.mem_nonZeroDivisors
    have hV : V ∈ nonZeroDivisors _ := by
      let botRight (Y : Matrix (Fin n) (Fin n) S) :
          Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) S := Matrix.fromBlocks 0 0 0 Y
      have inj (Y : Matrix (Fin n) (Fin n) S) (h : botRight Y = 0) : Y = 0 := by
        ext i j
        exact congrArg (fun M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) S =>
          M (Sum.inr i) (Sum.inr j)) h
      refine mem_nonZeroDivisors_iff.mpr ⟨fun Y hY => inj Y ?_, fun Y hY => inj Y ?_⟩
      · apply (mem_nonZeroDivisors_iff.mp hG).1
        simp [G, botRight, Matrix.fromBlocks_multiply, hY, Matrix.fromBlocks_zero]
      · apply (mem_nonZeroDivisors_iff.mp hG).2
        simp [G, botRight, Matrix.fromBlocks_multiply, hY, Matrix.fromBlocks_zero]
    obtain ⟨V', hVV', hV'V⟩ := isUnit_iff_exists.mp (ih V hV)
    have hGu : IsUnit G := by
      refine isUnit_iff_exists.mpr ⟨Matrix.fromBlocks U 0 0 V', ?_, ?_⟩ <;>
        simp [G, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one, hAU, hUA, hVV', hV'V]
    apply isUnit_reindex e f X
    change IsUnit W
    rw [← hsplit]
    exact (hE.mul hGu).mul hF


section Fractions

open OreLocalization MulOpposite

variable {L : Type u} [Ring L] [OreSet (nonZeroDivisors L)]

local notation "Q" => OreLocalization (nonZeroDivisors L) L
local notation "ι" => (GoldieQuotient.ι : L →+* Q)

/-- A classical left fraction is also a right fraction if the base is right Ore. -/
private theorem right_fraction (hOre : P_94.right L) (x : Q) :
    ∃ s r : L, IsUnit (ι s) ∧ x * ι s = ι r := by
  obtain ⟨O⟩ := hOre
  obtain ⟨a, s, hsa⟩ := GoldieQuotient.exists_mul_eq x
  let d : nonZeroDivisors Lᵐᵒᵖ := ⟨op (s : L), op_mem_nonZeroDivisors s.property⟩
  let t := O.oreDenom (op a) d
  let b := O.oreNum (op a) d
  have he : a * (t : Lᵐᵒᵖ).unop = (s : L) * b.unop := by
    simpa [t, b, d] using congrArg unop (O.ore_eq (op a) d)
  refine ⟨(t : Lᵐᵒᵖ).unop, b.unop,
    GoldieQuotient.isUnit_ι ⟨_, unop_mem_nonZeroDivisors t.property⟩, ?_⟩
  apply (GoldieQuotient.isUnit_ι s).mul_left_cancel
  rw [← mul_assoc, hsa, ← map_mul, he, map_mul]

private theorem matrix_fraction_left {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix α α Q) :
    ∃ s : L, IsUnit (ι s) ∧ ∃ A : Matrix α α L,
      Matrix.diagonal (fun _ => ι s) * X = (RingHom.mapMatrix ι) A := by
  classical
  have hx (x : Q) : ∃ s a : L, IsUnit (ι s) ∧ ι s * x = ι a := by
    obtain ⟨a, s, h⟩ := GoldieQuotient.exists_mul_eq x
    exact ⟨s, a, GoldieQuotient.isUnit_ι s, h⟩
  obtain ⟨s, hu, hs⟩ := BezoutMatrixFractions.exists_common_left_denominator ι hx
    (fun p : α × α => X p.1 p.2) Finset.univ
  choose A hA using fun i j => hs (i, j) (Finset.mem_univ _)
  exact ⟨s, hu, A, Matrix.ext fun i j => (Matrix.diagonal_mul _ _ _ _).trans (hA i j)⟩

private theorem matrix_fraction_right {α : Type*} [Fintype α] [DecidableEq α]
    (hOre : P_94.right L) (X : Matrix α α Q) :
    ∃ s : L, IsUnit (ι s) ∧ ∃ A : Matrix α α L,
      X * Matrix.diagonal (fun _ => ι s) = (RingHom.mapMatrix ι) A := by
  classical
  have hx (x : Qᵐᵒᵖ) : ∃ s a : Lᵐᵒᵖ, IsUnit ((RingHom.op ι) s) ∧ (RingHom.op ι) s * x = (RingHom.op ι) a := by
    obtain ⟨s, a, hU, h⟩ := right_fraction hOre x.unop
    exact ⟨op s, op a, hU.op, by simpa using congrArg op h⟩
  obtain ⟨s, hu, hs⟩ := BezoutMatrixFractions.exists_common_left_denominator (RingHom.op ι) hx
    (fun p : α × α => op (X p.1 p.2)) Finset.univ
  choose A hA using fun i j => hs (i, j) (Finset.mem_univ _)
  refine ⟨s.unop, hu.unop, fun i j => (A i j).unop, Matrix.ext fun i j => ?_⟩
  rw [Matrix.mul_diagonal]
  exact congrArg unop (hA i j)

/-- If both left and right fractions are available, entrywise localization preserves
regularity of square matrices. -/
private theorem regular_mapMatrix {α : Type*} [Fintype α] [DecidableEq α] (hOre : P_94.right L)
    {X : Matrix α α L} (hX : X ∈ nonZeroDivisors _) :
    (RingHom.mapMatrix ι) X ∈ nonZeroDivisors (Matrix α α Q) := by
  let f : Matrix α α L →+* Matrix α α Q := (RingHom.mapMatrix ι)
  have hf : Function.Injective f := fun A B h => Matrix.ext fun i j =>
    GoldieQuotient.ι_injective (congrArg (fun M : Matrix α α Q => M i j) h)
  change f X ∈ nonZeroDivisors _
  refine mem_nonZeroDivisors_iff.mpr ⟨fun Y hY => ?_, fun Y hY => ?_⟩
  · obtain ⟨s, hu, A, hA⟩ := matrix_fraction_right hOre Y
    have hz : X * A = 0 := hf (by
      rw [map_mul, map_zero]
      change f X * f A = 0
      rw [← hA, ← Matrix.mul_assoc, hY, Matrix.zero_mul])
    have h0 := (mem_nonZeroDivisors_iff.mp hX).1 _ hz
    ext i j
    have hc := congrArg (fun M : Matrix α α Q => M i j) hA
    rw [Matrix.mul_diagonal, h0, map_zero, Matrix.zero_apply] at hc
    exact hu.mul_left_eq_zero.mp hc
  · obtain ⟨s, hu, A, hA⟩ := matrix_fraction_left Y
    have hz : A * X = 0 := hf (by
      rw [map_mul, map_zero]
      change f A * f X = 0
      rw [← hA, Matrix.mul_assoc, hY, Matrix.mul_zero])
    have h0 := (mem_nonZeroDivisors_iff.mp hX).2 _ hz
    ext i j
    have hc := congrArg (fun M : Matrix α α Q => M i j) hA
    rw [Matrix.diagonal_mul, h0, map_zero, Matrix.zero_apply] at hc
    exact hu.mul_right_eq_zero.mp hc

/-- Invertibility of localized regular matrices yields the right Ore equations
over the original ring by clearing one right denominator. -/
theorem matrix_rightOre_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    (hOre : P_94.right L)
    (hUnit : ∀ X ∈ nonZeroDivisors (Matrix α α Q), IsUnit X) :
    P_94.right (Matrix α α L) := by
  refine ⟨T_254Aux.oreSetOfExists fun a s => ?_⟩
  let f : Matrix α α L →+* Matrix α α Q := (RingHom.mapMatrix ι)
  let S : Matrix α α L := (s : (Matrix α α L)ᵐᵒᵖ).unop
  let A : Matrix α α L := a.unop
  have hf : Function.Injective f := fun B C h => Matrix.ext fun i j =>
    GoldieQuotient.ι_injective (congrArg (fun M : Matrix α α Q => M i j) h)
  obtain ⟨U, hU⟩ := hUnit _ (regular_mapMatrix hOre (unop_mem_nonZeroDivisors s.property))
  obtain ⟨d, hd, B, hB⟩ := matrix_fraction_right hOre ((↑U⁻¹ : Matrix α α Q) * f A)
  let D : Matrix α α L := Matrix.diagonal fun _ => d
  have hD : D ∈ nonZeroDivisors (Matrix α α L) := by
    have hd' : d ∈ nonZeroDivisors L := by
      refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
      · apply GoldieQuotient.ι_injective
        rw [map_zero]
        exact hd.mul_right_eq_zero.mp (by rw [← map_mul, hx, map_zero])
      · apply GoldieQuotient.ι_injective
        rw [map_zero]
        exact hd.mul_left_eq_zero.mp (by rw [← map_mul, hx, map_zero])
    refine mem_nonZeroDivisors_iff.mpr ⟨fun X h => ?_, fun X h => ?_⟩
    · ext i j
      have hh := congrArg (fun M : Matrix α α L => M i j) h
      rw [Matrix.diagonal_mul] at hh
      exact (mem_nonZeroDivisors_iff.mp hd').1 _ hh
    · ext i j
      have hh := congrArg (fun M : Matrix α α L => M i j) h
      rw [Matrix.mul_diagonal] at hh
      exact (mem_nonZeroDivisors_iff.mp hd').2 _ hh
  refine ⟨⟨op D, op_mem_nonZeroDivisors hD⟩, op B, ?_⟩
  have he : A * D = S * B := hf (by
    simp only [map_mul]
    have hDiag : f D = Matrix.diagonal (fun _ => ι d) := by
      ext i j
      by_cases h : i = j <;> simp [f, D, Matrix.diagonal, h]
    have hU' : (U : Matrix α α Q) = f S := hU
    rw [hDiag, ← hB, ← hU']
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul])
  exact unop_injective (show A * D = S * B from he)

end Fractions


section Blocks

open SerialHelpers NoethSerial

variable {R : Type u} [Ring R]

/-- Warfield's matrix blocks for an orthogonal family with vanishing entries between
nonisomorphic summands. The factors use any one corner from each isomorphism class. -/
private theorem exists_matrix_blocks {κ : Type u} [Fintype κ] {e : κ → R}
    (he : CompleteOrthogonalIdempotents e)
    (hblock : ∀ i j, ¬ Rel e i j → ∀ r, e i * r * e j = 0) :
    ∃ (J : Type u) (C : J → Type u) (_ : ∀ j, Fintype (C j))
      (_ : ∀ j, DecidableEq (C j)) (rep : J → κ),
      Nonempty (R ≃+* ∀ j : J, Matrix (C j) (C j) (he.idem (rep j)).Corner) := by
  classical
  let st : Setoid κ := ⟨Rel e, ⟨Rel.refl he.idem, Rel.symm, Rel.trans⟩⟩
  let J := Quotient st
  let cl (i : κ) : J := Quotient.mk st i
  let rep (j : J) : κ := Quotient.out j
  let C (j : J) := {i : κ // cl i = j}
  let : Fintype J := Fintype.ofFinite J
  let : ∀ j, Fintype (C j) := fun j => Fintype.ofFinite (C j)
  let : ∀ j, DecidableEq (C j) := fun _ => Classical.decEq _
  have hrep (j : J) : cl (rep j) = j := Quotient.out_eq j
  have rel (j : J) (i : C j) : Rel e (rep j) i.val :=
    Quotient.exact ((hrep j).trans i.property.symm)
  choose u v hu₁ hu₂ hv₁ hv₂ huv hvu using rel
  let S (j : J) := (he.idem (rep j)).Corner
  let coord (a : R) (j : J) : Matrix (C j) (C j) (S j) := fun k l =>
    ⟨u j k * a * v j l, (Subsemigroup.mem_corner_iff (he.idem (rep j))).mpr
      ⟨by rw [← mul_assoc, ← mul_assoc, hu₁], by rw [mul_assoc, hv₂]⟩⟩
  have hu_v {j k : J} (i : C j) (l : C k) (h : i.val ≠ l.val) :
      u j i * v k l = 0 := by
    calc
      _ = (u j i * e i.val) * (e l.val * v k l) := by rw [hu₂, hv₁]
      _ = _ := by
        rw [mul_assoc, ← mul_assoc (e i.val), he.ortho h, zero_mul, mul_zero]
  let f : R →+* ∀ j : J, Matrix (C j) (C j) (S j) :=
    { toFun := coord
      map_zero' := by ext j i l; apply Subtype.ext; simp [coord]
      map_add' := fun a b => by
        ext j i l
        apply Subtype.ext
        change u j i * (a + b) * v j l = u j i * a * v j l + u j i * b * v j l
        rw [mul_add, add_mul]
      map_one' := by
        ext j i l
        apply Subtype.ext
        change u j i * 1 * v j l = ((1 : Matrix (C j) (C j) (S j)) i l).val
        rw [mul_one]
        by_cases h : i = l
        · subst l
          rw [Matrix.one_apply_eq, huv]
          rfl
        · rw [Matrix.one_apply_ne h, hu_v i l (fun ha => h (Subtype.ext ha))]
          rfl
      map_mul' := fun a b => by
        ext j i l
        apply Subtype.ext
        change u j i * (a * b) * v j l = (∑ k, coord a j i k * coord b j k l).val
        rw [DartLean.SerialSemiprimeSI.val_sum]
        have term (k : C j) :
            (coord a j i k * coord b j k l).val = (u j i * a) * e k.val * (b * v j l) := by
          change (u j i * a * v j k) * (u j k * b * v j l) = _
          rw [← hvu]
          noncomm_ring
        simp only [term]
        have off (k : κ) (hk : cl k ≠ j) : u j i * a * e k = 0 := by
          have hr : ¬ Rel e (rep j) k := fun h =>
            hk ((Quotient.sound h).symm.trans (hrep j))
          calc
            _ = e (rep j) * (u j i * a) * e k := by rw [← mul_assoc, hu₁]
            _ = _ := hblock _ _ hr _
        rw [← Finset.sum_subtype (Finset.univ.filter fun k => cl k = j)
          (by simp) (fun k => u j i * a * e k * (b * v j l)), Finset.sum_filter]
        have hone (k : κ) :
            (if cl k = j then u j i * a * e k * (b * v j l) else 0) =
              u j i * a * e k * (b * v j l) := by
          by_cases h : cl k = j
          · simp [h]
          · simp [h, off k h]
        simp only [hone]
        rw [← Finset.sum_mul, ← Finset.mul_sum, he.complete, mul_one]
        noncomm_ring }
  have hinj : Function.Injective f := by
    intro a b hab
    have hc (i l : κ) : e i * a * e l = e i * b * e l := by
      by_cases h : cl i = cl l
      · let k : C (cl i) := ⟨i, rfl⟩
        let m : C (cl i) := ⟨l, h.symm⟩
        have hval : u (cl i) k * a * v (cl i) m = u (cl i) k * b * v (cl i) m :=
          congrArg (fun M => (M (cl i) k m).val) hab
        have eqMul (x : R) : e i * x * e l =
            v (cl i) k * (u (cl i) k * x * v (cl i) m) * u (cl i) m := by
          change e k.val * x * e m.val = _
          rw [← hvu (cl i) k, ← hvu (cl i) m]
          noncomm_ring
        rw [eqMul a, eqMul b, hval]
      · have hr : ¬ Rel e i l := fun h' => h (Quotient.sound h')
        rw [hblock _ _ hr a, hblock _ _ hr b]
    have expand (x : R) : x = ∑ i, ∑ l, e i * x * e l := by
      simp only [← Finset.mul_sum, he.complete, mul_one, ← Finset.sum_mul, one_mul]
    rw [expand a, expand b]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => hc i l
  have hsurj : Function.Surjective f := by
    intro M
    let reconstruct (k : J) := ∑ i : C k, ∑ l : C k, v k i * (M k i l).val * u k l
    refine ⟨∑ k, reconstruct k, ?_⟩
    ext j i l
    apply Subtype.ext
    change u j i * (∑ k, reconstruct k) * v j l = (M j i l).val
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
    · simp only [reconstruct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single l]
        · have hz := (Subsemigroup.mem_corner_iff (he.idem (rep j))).mp (M j i l).property
          calc
            _ = (u j i * v j i) * (M j i l).val * (u j l * v j l) := by noncomm_ring
            _ = _ := by rw [huv, huv, hz.1, hz.2]
        · intro l' _ hl'
          calc
            _ = u j i * (v j i * (M j i l').val) * (u j l' * v j l) := by noncomm_ring
            _ = 0 := by rw [hu_v l' l (fun h => hl' (Subtype.ext h)), mul_zero]
        · simp
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun l' _ => ?_
        rw [← mul_assoc (u j i), ← mul_assoc (u j i), hu_v i i' (fun h => hi' (Subtype.ext h.symm))]
        simp
      · simp
    · intro k _ hkj
      simp only [reconstruct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun l' _ => ?_
      have hne : i.val ≠ i'.val := fun h => hkj
        (i'.property.symm.trans ((congrArg cl h).symm.trans i.property))
      rw [← mul_assoc (u j i), ← mul_assoc (u j i), hu_v i i' hne]
      simp
    · simp
  exact ⟨J, C, inferInstance, inferInstance, rep, ⟨RingEquiv.ofBijective f ⟨hinj, hsurj⟩⟩⟩


/-- If matrix rings over nontrivial left chain, right linearly compact rings are
right Ore, the same follows for all left Bézout, right linearly compact rings. -/
private theorem rightOre_of_matrixCorners
    (hMatrix : ∀ (L : Type u) [Ring L] [Nontrivial L], P_76.left L → P_170.right L →
      ∀ (α : Type u) [Fintype α] [DecidableEq α], P_94.right (Matrix α α L))
    (hB : P_67.left R) (hLC : P_170.right R) : P_94.right R := by
  classical
  have h25 : P_25 R := (P_25.symmetric_iff' R).mpr (p25_of_isLinearlyCompact (R := Rᵐᵒᵖ) hLC)
  let : IsBezout R := hB
  let : IsArtinianRing (R ⧸ Ring.jacobson R) := h25.1
  obtain ⟨κ, _, e, he, hcu⟩ := NoethSerial.exists_family_left (T_100836 ⟨h25, hB⟩)
  have hc : ∀ i j, ¬ Rel e i j → ∀ r, e i * r * e j = 0 := fun i j h =>
    PIRBlocks.blockCond_of_isBezout _ _ (he.idem i) (he.idem j)
      (mem_jacobson_of_not_rel he.idem hcu h)
  obtain ⟨J, C, _, _, rep, ⟨φ⟩⟩ := exists_matrix_blocks he hc
  apply PIRPrimaryOre.P_94_right_of_ringEquiv_pi φ
  intro j
  let idem := he.idem (rep j)
  rcases subsingleton_or_nontrivial idem.Corner with hS | hS
  · let : Subsingleton idem.Corner := hS
    refine ⟨T_254Aux.oreSetOfExists (fun _ _ => ⟨1, 0, Subsingleton.elim _ _⟩)⟩
  · let : Nontrivial idem.Corner := hS
    have hch : P_76.left idem.Corner :=
      SerialSemiprimeNoeth.p76_of_lc (SemiperfectBezoutOre.corner_chain idem (hcu (rep j)))
    have idemOp : IsIdempotentElem (MulOpposite.op (e (rep j))) := by
      change MulOpposite.op (e (rep j) * e (rep j)) = _
      rw [idem.eq]
    have hlc : P_170.right idem.Corner :=
      P_170.well_defined (SerialSemiprimeNoeth.opCornerEquiv idem idemOp).symm (MP_7_P_170 idemOp hLC)
    exact hMatrix idem.Corner hch hlc (C j)


/-- Lift the right Ore result for the linearly compact left chain corners to a
left Bézout ring by the matrix block decomposition and denominator clearing. -/
theorem rightOre_of_bezout
    (hL : ∀ (L : Type u) [Ring L] [Nontrivial L], P_76.left L → P_170.right L → P_94.right L)
    (hB : P_67.left R) (hLC : P_170.right R) : P_94.right R := by
  apply rightOre_of_matrixCorners _ hB hLC
  intro L _ _ hch hLc α _ _
  obtain ⟨le⟩ := T_101287 ⟨T_70 hch, T_520 hLc⟩
  let : OreLocalization.OreSet (nonZeroDivisors L) := le
  let Q := OreLocalization (nonZeroDivisors L) L
  let : Nontrivial Q := GoldieQuotient.ι_injective.nontrivial
  have hchQ : P_76.left Q := chain_quotient hch
  refine matrix_rightOre_of_isUnit (hL L hch hLc) fun X hX => ?_
  let e := (Fintype.equivFin α).symm
  apply isUnit_reindex e e X
  apply isUnit_regular_matrix_fin (UniserialNoeth.lc_of_P76 hchQ)
    (fun _ hx => isUnit_of_regular_quotient hx)
  exact regular_reindex e e hX

end Blocks

end DartLean.CompactChainOre
