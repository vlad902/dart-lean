module

public import DartLean.Slop.ChainConditions.BezoutMatrixFractions
public import DartLean.Slop.Matrix.Corner
public import Mathlib.RingTheory.Ideal.Quotient.Defs

@[expose] public section

/-! # The division fractions of a rank-one corner

When an image in a matrix ring contains all the matrix units, each entry of
an image matrix belongs to its diagonal corner image. A matrix left
denominator for a diagonal scalar gives a scalar left denominator by taking
a nonzero entry of the corresponding column. The conjugated matrix units
used here come from Robson, *Rings in which finitely generated right ideals
are principal*, Proc. London Math. Soc. (3) 17 (1967), 617–628, Theorems 4.1
and 4.3, with left and right interchanged.
-/

namespace DartLean.BezoutRankOneCorner

variable {R D : Type*} [Ring R] [DivisionRing D] {n : ℕ}

local notation "Q" => Matrix (Fin n) (Fin n) D

/-- Conjugate (f) so that its conjugated matrix units become the standard ones. -/
def conjugate (f : R →+* Q) (u : Qˣ) : R →+* Q where
  toFun x := (↑u⁻¹ : Q) * f x * (u : Q)
  map_one' := by rw [map_one, mul_one, Units.inv_mul]
  map_mul' x y := by
    rw [map_mul]
    symm
    calc
      _ = ((↑u⁻¹ : Q) * (f x * ((u : Q) * ↑u⁻¹) * f y)) * (u : Q) := by
        noncomm_ring
      _ = _ := by rw [Units.mul_inv, mul_one]
  map_zero' := by rw [map_zero, mul_zero, zero_mul]
  map_add' x y := by rw [map_add, mul_add, add_mul]

theorem conjugate_apply (f : R →+* Q) (u : Qˣ) (x : R) :
    conjugate f u x = (↑u⁻¹ : Q) * f x * (u : Q) := rfl

theorem conjugate_eq_iff (f : R →+* Q) (u : Qˣ) (x : R) (q : Q) :
    conjugate f u x = q ↔ f x = (u : Q) * q * (↑u⁻¹ : Q) := by
  constructor
  · intro h
    rw [← h, conjugate_apply, ← mul_assoc (u : Q), ← mul_assoc (u : Q),
      Units.mul_inv, one_mul, mul_assoc (f x), Units.mul_inv, mul_one]
  · intro h
    rw [conjugate_apply, h, ← mul_assoc (↑u⁻¹ : Q), ← mul_assoc (↑u⁻¹ : Q),
      Units.inv_mul, one_mul, mul_assoc q, Units.inv_mul, mul_one]

variable (f : R →+* Matrix (Fin n) (Fin n) D)
    (u : (Matrix (Fin n) (Fin n) D)ˣ) (j : Fin n) {e : R}
    (he : IsIdempotentElem e)
    (hef : f e = (u : Matrix (Fin n) (Fin n) D) * Matrix.single j j 1 *
      (↑u⁻¹ : Matrix (Fin n) (Fin n) D))

include hef in
private theorem conjugate_corner (x : he.Corner) :
    conjugate f u x.val = Matrix.single j j (conjugate f u x.val j j) := by
  have he' : conjugate f u e = Matrix.single j j 1 := (conjugate_eq_iff f u e _).mpr hef
  calc
    _ = conjugate f u (e * x.val * e) := by
      rw [Corner.mul_val he, Corner.val_mul he]
    _ = _ := by rw [map_mul, map_mul, he', Matrix.single_mul_mul_single, one_mul, mul_one]

/-- The diagonal entry of a conjugated rank-one corner is a unital ring map. -/
def cornerMap : he.Corner →+* D where
  toFun x := conjugate f u x.val j j
  map_one' := by
    change conjugate f u e j j = 1
    rw [(conjugate_eq_iff f u e _).mpr hef, Matrix.single_apply_same]
  map_mul' x y := by
    change conjugate f u (x.val * y.val) j j = _
    conv_lhs =>
      rw [map_mul, conjugate_corner f u j he hef x, conjugate_corner f u j he hef y,
        Matrix.single_mul_single_same, Matrix.single_apply_same]
  map_zero' := by
    change conjugate f u 0 j j = 0
    rw [map_zero]
    rfl
  map_add' x y := by
    change conjugate f u (x.val + y.val) j j = _
    rw [map_add]
    rfl

theorem cornerMap_apply (x : he.Corner) :
    cornerMap f u j he hef x = ((↑u⁻¹ : Q) * f x.val * (u : Q)) j j := rfl

theorem map_corner_eq (x : he.Corner) :
    f x.val = (u : Q) * Matrix.single j j (cornerMap f u j he hef x) * (↑u⁻¹ : Q) :=
  (conjugate_eq_iff f u _ _).mp (conjugate_corner f u j he hef x)

variable (hMU : ∀ i k, ∃ x : R, f x = (u : Matrix (Fin n) (Fin n) D) *
    Matrix.single i k 1 * (↑u⁻¹ : Matrix (Fin n) (Fin n) D))

include hMU in
/-- The conjugated image has all its entries in the image of the rank-one corner. -/
theorem entry_mem_range (x : R) (i k : Fin n) :
    conjugate f u x i k ∈ (cornerMap f u j he hef).range := by
  obtain ⟨a, ha⟩ := hMU j i
  obtain ⟨b, hb⟩ := hMU k j
  let y := Corner.proj he (a * x * b)
  refine ⟨y, ?_⟩
  have hh : conjugate f u (a * x * b) = Matrix.single j j (conjugate f u x i k) := by
    rw [map_mul, map_mul, (conjugate_eq_iff f u a _).mpr ha,
      (conjugate_eq_iff f u b _).mpr hb, Matrix.single_mul_mul_single, one_mul, mul_one]
  change conjugate f u (e * (a * x * b) * e) j j = _
  rw [map_mul, map_mul, hh, (conjugate_eq_iff f u e _).mpr hef]
  simp

include hMU in
/-- Each matrix whose entries lie in the rank-one corner image comes from the ring. -/
theorem mem_conjugate_range_iff (m : Q) :
    m ∈ (conjugate f u).range ↔ ∀ i k, m i k ∈ (cornerMap f u j he hef).range := by
  constructor
  · rintro ⟨x, rfl⟩ i k
    exact entry_mem_range f u j he hef hMU x i k
  · intro hm
    choose x hx using hm
    choose a ha using fun i => hMU i j
    choose b hb using fun k => hMU j k
    let g := conjugate f u
    refine ⟨∑ i, ∑ k, a i * (x i k).val * b k, ?_⟩
    have hterm (i k : Fin n) : g (a i * (x i k).val * b k) = Matrix.single i k (m i k) := by
      have hcorner : g (x i k).val = Matrix.single j j (m i k) := by
        rw [conjugate_corner f u j he hef (x i k)]
        exact congrArg (Matrix.single j j) (hx i k)
      rw [map_mul, map_mul, show g (a i) = _ from (conjugate_eq_iff f u _ _).mpr (ha i),
        hcorner, show g (b k) = _ from (conjugate_eq_iff f u _ _).mpr (hb k)]
      simp
    change g (∑ i, ∑ k, a i * (x i k).val * b k) = m
    simp only [map_sum, hterm, ← Matrix.matrix_eq_sum_single m]

/-- The embedding of matrices over the corner image into the conjugated image. -/
def matrixToConjugateRange (m : Matrix (Fin n) (Fin n) (cornerMap f u j he hef).range) :
    (conjugate f u).range :=
  ⟨m.map Subtype.val, (mem_conjugate_range_iff f u j he hef hMU _).mpr
    (fun i k => (m i k).property)⟩

/-- With all matrix units present, the conjugated image is a matrix ring over the corner image. -/
noncomputable def conjugateRangeEquivMatrix :
    (conjugate f u).range ≃+* Matrix (Fin n) (Fin n) (cornerMap f u j he hef).range := by
  let g : Matrix (Fin n) (Fin n) (cornerMap f u j he hef).range →+* (conjugate f u).range :=
    ((cornerMap f u j he hef).range.subtype.mapMatrix).codRestrict _
      (fun m => (matrixToConjugateRange f u j he hef hMU m).property)
  have hg (m) : (g m).val = m.map Subtype.val := rfl
  refine (RingEquiv.ofBijective g ⟨?_, ?_⟩).symm
  · intro x y hxy
    exact Matrix.map_injective Subtype.val_injective (congrArg Subtype.val hxy)
  · intro m
    let x : Matrix (Fin n) (Fin n) (cornerMap f u j he hef).range :=
      fun i k => ⟨m.val i k, (mem_conjugate_range_iff f u j he hef hMU _).mp m.property i k⟩
    exact ⟨x, Subtype.ext (hg x)⟩

/-- The equivalence preserves the underlying entries. -/
theorem conjugateRangeEquivMatrix_apply (m : (conjugate f u).range) (i k : Fin n) :
    ((conjugateRangeEquivMatrix f u j he hef hMU m i k : (cornerMap f u j he hef).range) : D) =
      m.val i k := by
  have hh := (conjugateRangeEquivMatrix f u j he hef hMU).symm_apply_apply m
  exact congrArg (fun x : (conjugate f u).range => x.val i k) hh

/-- The entrywise quotient of the conjugated image by an ideal of the corner image. -/
noncomputable def matrixQuotientMap (A : Ideal (cornerMap f u j he hef).range) [A.IsTwoSided] :
    (conjugate f u).range →+* Matrix (Fin n) (Fin n) ((cornerMap f u j he hef).range ⧸ A) :=
  (Ideal.Quotient.mk A).mapMatrix.comp (conjugateRangeEquivMatrix f u j he hef hMU).toRingHom

include hMU in
theorem matrixQuotientMap_surjective (A : Ideal (cornerMap f u j he hef).range) [A.IsTwoSided] :
    Function.Surjective (matrixQuotientMap f u j he hef hMU A) := by
  intro m
  choose entries hentries using fun i k => Ideal.Quotient.mk_surjective (m i k)
  let x : Matrix (Fin n) (Fin n) (cornerMap f u j he hef).range := Matrix.of entries
  refine ⟨(conjugateRangeEquivMatrix f u j he hef hMU).symm x, ?_⟩
  ext i k
  change Ideal.Quotient.mk A
    (conjugateRangeEquivMatrix f u j he hef hMU
      ((conjugateRangeEquivMatrix f u j he hef hMU).symm x) i k) = m i k
  rw [RingEquiv.apply_symm_apply]
  exact hentries i k

include hMU in
theorem mem_ker_matrixQuotientMap_iff
    (A : Ideal (cornerMap f u j he hef).range) [A.IsTwoSided] (m : (conjugate f u).range) :
    m ∈ RingHom.ker (matrixQuotientMap f u j he hef hMU A) ↔
      ∀ i k, conjugateRangeEquivMatrix f u j he hef hMU m i k ∈ A := by
  rw [RingHom.mem_ker, ← Matrix.ext_iff]
  exact forall_congr' fun i => forall_congr' fun k => Ideal.Quotient.eq_zero_iff_mem

include hMU in
theorem ker_matrixQuotientMap_ne_bot
    (A : Ideal (cornerMap f u j he hef).range) [A.IsTwoSided] (hA : A ≠ ⊥) :
    RingHom.ker (matrixQuotientMap f u j he hef hMU A) ≠ ⊥ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  let φ := conjugateRangeEquivMatrix f u j he hef hMU
  let m := φ.symm (Matrix.single j j a)
  have hm : m ∈ RingHom.ker (matrixQuotientMap f u j he hef hMU A) := by
    refine (mem_ker_matrixQuotientMap_iff f u j he hef hMU A m).mpr fun i k => ?_
    change φ (φ.symm (Matrix.single j j a)) i k ∈ A
    rw [RingEquiv.apply_symm_apply]
    by_cases h : j = i ∧ j = k
    · obtain ⟨rfl, rfl⟩ := h
      simpa only [Matrix.single_apply_same] using ha
    · rw [Matrix.single_apply_of_ne j j a i k h]
      exact A.zero_mem
  intro hbot
  rw [hbot, Ideal.mem_bot] at hm
  have hzero : (Matrix.single j j a : Matrix (Fin n) (Fin n) _) = 0 := by
    calc
      _ = φ m := (φ.apply_symm_apply _).symm
      _ = 0 := by rw [hm, map_zero]
  exact ha0 (by simpa only [Matrix.single_apply_same, Matrix.zero_apply] using (congrArg (fun z => z j j) hzero))

include hMU in
/-- Each element of the division ring is a left fraction of elements in the corner image. -/
theorem exists_left_fraction
    (hfrac : ∀ x, ∃ s r : R, IsUnit (f s) ∧ f s * x = f r)
    (a : D) : ∃ s r : (cornerMap f u j he hef).range, (s : D) ≠ 0 ∧ (s : D) * a = (r : D) := by
  obtain ⟨s, r, hsu, hsr⟩ := hfrac ((u : Q) * Matrix.single j j a * (↑u⁻¹ : Q))
  let g := conjugate f u
  have hgsu : IsUnit (g s) := by
    rw [conjugate_apply]
    exact ((u⁻¹).isUnit.mul hsu).mul u.isUnit
  have hg : g s * Matrix.single j j a = g r := by
    suffices h : (↑u⁻¹ : Q) * (f s * ((u : Q) * Matrix.single j j a * (↑u⁻¹ : Q))) * (u : Q) =
        g s * Matrix.single j j a by
      rw [hsr] at h
      exact h.symm
    rw [show g s = _ from conjugate_apply f u s]
    calc
      _ = (↑u⁻¹ : Q) * f s * (u : Q) * Matrix.single j j a * ((↑u⁻¹ : Q) * (u : Q)) := by
        noncomm_ring
      _ = _ := by rw [Units.inv_mul, mul_one]
  obtain ⟨i, hi⟩ : ∃ i, g s i j ≠ 0 := by
    by_contra! h
    have hh := congrArg (fun m : Q => m j j) hgsu.val_inv_mul
    change ((↑hgsu.unit⁻¹ : Q) * g s) j j = (1 : Q) j j at hh
    simp [Matrix.mul_apply, h] at hh
  refine ⟨⟨g s i j, entry_mem_range f u j he hef hMU s i j⟩,
    ⟨g r i j, entry_mem_range f u j he hef hMU r i j⟩, hi, ?_⟩
  simpa only [Matrix.mul_single_apply_same] using congrArg (fun m : Q => m i j) hg

end DartLean.BezoutRankOneCorner
