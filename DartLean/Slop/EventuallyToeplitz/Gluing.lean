module

public import DartLean.Slop.RingProperties.P_53.Def
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace DartLean

namespace SterT54

/-! # Gluing clean elements (ring-generic helpers for Šter's Theorem 5.4)

* `IsCleanElem.of_conj`: cleanness is invariant under conjugation by a unit.
* `isCleanElem_of_corner` — **Šter 2014, Lemma 2.1** (Han–Nicholson, *Extensions of clean rings*,
  Comm. Algebra 29 (2001), Lemma on p. 2590) in element form: if every element of the corner
  `gRg` is clean there and `(1−g)x(1−g)` is clean in `(1−g)R(1−g)`, then `x` is clean.
* `isCleanElem_of_schur` — the same gluing for a block matrix, in the order Šter uses in Case 2.2
  of Theorem 5.4: top-left block `P = ε + u` clean, Schur complement `T − R u⁻¹ Q` clean ⟹ the
  whole matrix is clean.  Stated on `Fin k` with the split `Fin k = Fin r ⊔ Fin (k − r)`.
-/

open P53 Matrix

variable {R : Type*} [Ring R]

theorem IsCleanElem.of_one_sub {x : R} (h : IsCleanElem (1 - x)) : IsCleanElem x := by
  obtain ⟨e, U, he, hU, hx⟩ := h
  refine ⟨1 - e, -U, he.one_sub, hU.neg, ?_⟩
  have : x = 1 - (1 - x) := by abel
  rw [this, hx]; abel

/-- Cleanness is invariant under conjugation: if `v x u` is clean with `uv = vu = 1`, so is `x`. -/
theorem IsCleanElem.of_conj {x u v : R} (huv : u * v = 1) (hvu : v * u = 1)
    (h : IsCleanElem (v * x * u)) : IsCleanElem x := by
  obtain ⟨e, U, he, hU, hx⟩ := h
  refine ⟨u * e * v, u * U * v, ?_, ?_, ?_⟩
  · change u * e * v * (u * e * v) = u * e * v
    calc u * e * v * (u * e * v) = u * (e * (v * u) * e) * v := by noncomm_ring
      _ = u * e * v := by rw [hvu, mul_one, he.eq]
  · obtain ⟨U, rfl⟩ := hU
    refine ⟨⟨u * U * v, u * ↑U⁻¹ * v, ?_, ?_⟩, rfl⟩
    · calc u * ↑U * v * (u * ↑U⁻¹ * v) = u * (↑U * (v * u) * ↑U⁻¹) * v := by noncomm_ring
        _ = 1 := by rw [hvu, mul_one, Units.mul_inv, mul_one, huv]
    · calc u * ↑U⁻¹ * v * (u * ↑U * v) = u * (↑U⁻¹ * (v * u) * ↑U) * v := by noncomm_ring
        _ = 1 := by rw [hvu, mul_one, Units.inv_mul, mul_one, huv]
  · calc x = u * (v * x * u) * v := by
          rw [show u * (v * x * u) * v = (u * v) * x * (u * v) by noncomm_ring, huv, one_mul,
            mul_one]
      _ = u * e * v + u * U * v := by rw [hx]; noncomm_ring

/-- The data of a clean decomposition of an element of the corner `gRg`, inside the corner. -/
def CornerClean (g y : R) : Prop :=
  ∃ ε u t : R, IsIdempotentElem ε ∧ g * ε = ε ∧ ε * g = ε ∧ g * u = u ∧ u * g = u ∧
    g * t = t ∧ t * g = t ∧ u * t = g ∧ t * u = g ∧ y = ε + u

/-- A clean element pushed through a non-unital ring map `φ` is clean in the corner at `φ 1`. -/
theorem cornerClean_of_hom {M : Type*} [Ring M] (φ : M →ₙ+* R) {a : M} (ha : IsCleanElem a) :
    CornerClean (φ 1) (φ a) := by
  obtain ⟨e, u, he, ⟨U, rfl⟩, rfl⟩ := ha
  have hl : ∀ y, φ 1 * φ y = φ y := fun y => by rw [← map_mul, one_mul]
  have hr : ∀ y, φ y * φ 1 = φ y := fun y => by rw [← map_mul, mul_one]
  refine ⟨φ e, φ U, φ ↑U⁻¹, ?_, hl _, hr _, hl _, hr _, hl _, hr _, ?_, ?_, map_add φ _ _⟩
  · change φ e * φ e = φ e
    rw [← map_mul, he.eq]
  · rw [← map_mul, Units.mul_inv]
  · rw [← map_mul, Units.inv_mul]

/-- **Šter 2014, Lemma 2.1, element form** (the Han–Nicholson Peirce gluing).  `g` idempotent,
every element of `gRg` clean in `gRg`, and `(1−g)x(1−g) = π + v` with `π` idempotent and `v` a unit
of the corner `(1−g)R(1−g)` (inverse `w`).  Then `x` is clean. -/
theorem isCleanElem_of_corner {g x π v w : R} (hg : IsIdempotentElem g)
    (hcorner : ∀ y, g * y * g = y → CornerClean g y)
    (hπ : IsIdempotentElem π) (hπ1 : (1 - g) * π = π) (hπ2 : π * (1 - g) = π)
    (hv1 : (1 - g) * v = v) (hv2 : v * (1 - g) = v) (hw1 : (1 - g) * w = w)
    (hw2 : w * (1 - g) = w) (hvw : v * w = 1 - g) (hwv : w * v = 1 - g)
    (hd : (1 - g) * x * (1 - g) = π + v) : IsCleanElem x := by
  have hef0 : g * (1 - g) = 0 := hg.mul_one_sub_self
  have hfe0 : (1 - g) * g = 0 := hg.one_sub_mul_self
  have hfe : IsIdempotentElem (1 - g) := hg.one_sub
  set a : R := g * x * g with ha
  set b : R := g * x * (1 - g) with hb
  set c : R := (1 - g) * x * g with hc
  set d : R := (1 - g) * x * (1 - g) with hd'
  have hsum : a + b + c + d = x := by rw [ha, hb, hc, hd']; noncomm_ring
  have hea : g * a = a := by
    have h : g * a = g * g * x * g := by rw [ha]; noncomm_ring
    rw [h, hg.eq]
  have hae : a * g = a := by
    have h : a * g = g * x * (g * g) := by rw [ha]; noncomm_ring
    rw [h, hg.eq]
  have heb : g * b = b := by
    have h : g * b = g * g * x * (1 - g) := by rw [hb]; noncomm_ring
    rw [h, hg.eq]
  have hbf : b * (1 - g) = b := by
    have h : b * (1 - g) = g * x * ((1 - g) * (1 - g)) := by rw [hb]; noncomm_ring
    rw [h, hfe.eq]
  have hfc : (1 - g) * c = c := by
    have h : (1 - g) * c = (1 - g) * (1 - g) * x * g := by rw [hc]; noncomm_ring
    rw [h, hfe.eq]
  have hce : c * g = c := by
    have h : c * g = (1 - g) * x * (g * g) := by rw [hc]; noncomm_ring
    rw [h, hg.eq]
  set a' : R := a - b * w * c with ha'
  have hea' : g * a' = a' := by
    rw [ha', mul_sub]
    have h : g * (b * w * c) = g * b * w * c := by noncomm_ring
    rw [h, hea, heb]
  have hae' : a' * g = a' := by
    rw [ha', sub_mul]
    have h : b * w * c * g = b * w * (c * g) := by noncomm_ring
    rw [h, hae, hce]
  obtain ⟨ε, u, t, hεidem, heε, hεe, heu, hue, het, hte, hut, htu, ha'eq⟩ :=
    hcorner a' (by rw [mul_assoc, hae', hea'])
  have hwe : w * g = 0 := by
    have h1 : w * g = w * (1 - g) * g := by rw [hw2]
    rw [h1, mul_assoc, hfe0, mul_zero]
  have hew : g * w = 0 := by
    have h1 : g * w = g * ((1 - g) * w) := by rw [hw1]
    rw [h1, ← mul_assoc, hef0, zero_mul]
  have hwb : w * b = 0 := by
    have h1 : w * b = w * g * x * (1 - g) := by rw [hb]; noncomm_ring
    rw [h1, hwe, zero_mul, zero_mul]
  have hcw : c * w = 0 := by
    have h1 : c * w = (1 - g) * x * (g * w) := by rw [hc]; noncomm_ring
    rw [h1, hew, mul_zero]
  have hbwv : b * w * v = b := by rw [mul_assoc, hwv, hbf]
  have hvwc : v * (w * c) = c := by rw [← mul_assoc, hvw, hfc]
  have huw : u * w = 0 := by
    have h1 : u * w = u * g * w := by rw [hue]
    rw [h1, mul_assoc, hew, mul_zero]
  have hwu : w * u = 0 := by
    have h1 : w * u = w * (g * u) := by rw [heu]
    rw [h1, ← mul_assoc, hwe, zero_mul]
  have htf : t * (1 - g) = 0 := by
    have h1 : t * (1 - g) = t - t * g := by noncomm_ring
    rw [h1, hte, sub_self]
  have hft : (1 - g) * t = 0 := by
    have h1 : (1 - g) * t = t - g * t := by noncomm_ring
    rw [h1, het, sub_self]
  have hvt : v * t = 0 := by
    have h1 : v * t = v * (1 - g) * t := by rw [hv2]
    rw [h1, mul_assoc, hft, mul_zero]
  have htv : t * v = 0 := by
    have h1 : t * v = t * ((1 - g) * v) := by rw [hv1]
    rw [h1, ← mul_assoc, htf, zero_mul]
  have heps1e : ε * (1 - g) = 0 := by
    have h1 : ε * (1 - g) = ε - ε * g := by noncomm_ring
    rw [h1, hεe, sub_self]
  have hepspi : ε * π = 0 := by
    have h1 : ε * π = ε * ((1 - g) * π) := by rw [hπ1]
    rw [h1, ← mul_assoc, heps1e, zero_mul]
  have hpie : π * g = 0 := by
    have h1 : π * g = π - π * (1 - g) := by noncomm_ring
    rw [h1, hπ2, sub_self]
  have hpieps : π * ε = 0 := by
    have h1 : π * ε = π * (g * ε) := by rw [heε]
    rw [h1, ← mul_assoc, hpie, zero_mul]
  have hEidem : IsIdempotentElem (ε + π) := by
    change (ε + π) * (ε + π) = ε + π
    have hexp : (ε + π) * (ε + π) = ε * ε + ε * π + π * ε + π * π := by noncomm_ring
    rw [hexp, hepspi, hpieps, hεidem.eq, hπ.eq]
    abel
  have huv_inv : (u + v) * (t + w) = 1 := by
    have hexp : (u + v) * (t + w) = u * t + u * w + v * t + v * w := by noncomm_ring
    rw [hexp, hut, huw, hvt, hvw]
    noncomm_ring
  have hinv_uv : (t + w) * (u + v) = 1 := by
    have hexp : (t + w) * (u + v) = t * u + t * v + w * u + w * v := by noncomm_ring
    rw [hexp, htu, htv, hwu, hwv]
    noncomm_ring
  have huv_unit : IsUnit (u + v) := ⟨⟨u + v, t + w, huv_inv, hinv_uv⟩, rfl⟩
  have hbw_sq : b * w * (b * w) = 0 := by
    have h : b * w * (b * w) = b * (w * b) * w := by noncomm_ring
    rw [h, hwb, mul_zero, zero_mul]
  have hwc_sq : w * c * (w * c) = 0 := by
    have h : w * c * (w * c) = w * (c * w) * c := by noncomm_ring
    rw [h, hcw, mul_zero, zero_mul]
  have hL_unit : IsUnit (1 + b * w) :=
    IsNilpotent.isUnit_one_add ⟨2, by rw [pow_two, hbw_sq]⟩
  have hR_unit : IsUnit (1 + w * c) :=
    IsNilpotent.isUnit_one_add ⟨2, by rw [pow_two, hwc_sq]⟩
  have hbwu : b * w * u = 0 := by rw [mul_assoc, hwu, mul_zero]
  have huwc : u * (w * c) = 0 := by rw [← mul_assoc, huw, zero_mul]
  have step1 : (1 + b * w) * (u + v) = u + v + b := by
    have hexp1 : (1 + b * w) * (u + v) = u + v + b * w * u + b * w * v := by noncomm_ring
    rw [hexp1, hbwu, hbwv]
    abel
  have step2 : (u + v + b) * (1 + w * c) = u + v + b + c + b * w * c := by
    have hexp2 : (u + v + b) * (1 + w * c) =
        u + v + b + u * (w * c) + v * (w * c) + b * w * c := by noncomm_ring
    rw [hexp2, huwc, hvwc]
    abel
  have hfact : (1 + b * w) * (u + v) * (1 + w * c) = u + v + b + c + b * w * c := by
    rw [step1]; exact step2
  have haval : a = ε + u + b * w * c := by
    have heq : a - b * w * c = ε + u := by rw [← ha', ha'eq]
    exact sub_eq_iff_eq_add.mp heq
  refine ⟨ε + π, u + v + b + c + b * w * c, hEidem, ?_, ?_⟩
  · rw [← hfact]
    exact (hL_unit.mul huv_unit).mul hR_unit
  · calc x = a + b + c + d := hsum.symm
      _ = (ε + u + b * w * c) + b + c + (π + v) := by rw [haval, hd]
      _ = (ε + π) + (u + v + b + c + b * w * c) := by abel

/-! ### Block matrices on `Fin k = Fin r ⊔ Fin (k − r)` -/

section Blocks

variable {k r : ℕ}

/-- The top-left `r × r` block. -/
def tl (hr : r ≤ k) (A : Matrix (Fin k) (Fin k) R) : Matrix (Fin r) (Fin r) R :=
  A.submatrix (Fin.castLE hr) (Fin.castLE hr)

/-- The index `r + i`. -/
def hi (hr : r ≤ k) (i : Fin (k - r)) : Fin k := ⟨r + i, by omega⟩

/-- The top-right block. -/
def tr (hr : r ≤ k) (A : Matrix (Fin k) (Fin k) R) : Matrix (Fin r) (Fin (k - r)) R :=
  A.submatrix (Fin.castLE hr) (hi hr)

/-- The bottom-left block. -/
def bl (hr : r ≤ k) (A : Matrix (Fin k) (Fin k) R) : Matrix (Fin (k - r)) (Fin r) R :=
  A.submatrix (hi hr) (Fin.castLE hr)

/-- The bottom-right block. -/
def br (hr : r ≤ k) (A : Matrix (Fin k) (Fin k) R) : Matrix (Fin (k - r)) (Fin (k - r)) R :=
  A.submatrix (hi hr) (hi hr)

/-- Schur-complement gluing for `fromBlocks`. -/
theorem isCleanElem_fromBlocks {l m : Type*} [Fintype l] [Fintype m] [DecidableEq l]
    [DecidableEq m] {P ε u v : Matrix l l R} {Q : Matrix l m R} {C : Matrix m l R}
    {D : Matrix m m R} (hε : IsIdempotentElem ε) (huv : u * v = 1) (hvu : v * u = 1)
    (hP : P = ε + u) (h2 : IsCleanElem (D - C * v * Q)) : IsCleanElem (fromBlocks P Q C D) := by
  obtain ⟨ε', U', hε', ⟨W, rfl⟩, hD⟩ := h2
  have hunit : ∀ X Y : Matrix (l ⊕ m) (l ⊕ m) R, X * Y = 1 → Y * X = 1 → IsUnit X :=
    fun X Y h1 h2 => ⟨⟨X, Y, h1, h2⟩, rfl⟩
  have hL : IsUnit (fromBlocks 1 0 (C * v) 1 : Matrix (l ⊕ m) (l ⊕ m) R) :=
    hunit _ (fromBlocks 1 0 (-(C * v)) 1) (by rw [fromBlocks_multiply]; simp)
      (by rw [fromBlocks_multiply]; simp)
  have hR : IsUnit (fromBlocks 1 (v * Q) 0 1 : Matrix (l ⊕ m) (l ⊕ m) R) :=
    hunit _ (fromBlocks 1 (-(v * Q)) 0 1) (by rw [fromBlocks_multiply]; simp)
      (by rw [fromBlocks_multiply]; simp)
  have hM : IsUnit (fromBlocks u 0 0 (W : Matrix m m R) : Matrix (l ⊕ m) (l ⊕ m) R) :=
    hunit _ (fromBlocks v 0 0 ↑W⁻¹) (by rw [fromBlocks_multiply]; simp [huv])
      (by rw [fromBlocks_multiply]; simp [hvu])
  refine ⟨fromBlocks ε 0 0 ε', fromBlocks 1 0 (C * v) 1 * fromBlocks u 0 0 (W : Matrix m m R) *
    fromBlocks 1 (v * Q) 0 1, ?_, (hL.mul hM).mul hR, ?_⟩
  · change _ * _ = _
    rw [fromBlocks_multiply]
    simp [hε.eq, hε'.eq]
  · rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add]
    have hvuQ : u * (v * Q) = Q := by rw [← Matrix.mul_assoc, huv, Matrix.one_mul]
    have hCvu : C * v * u = C := by rw [Matrix.mul_assoc, hvu, Matrix.mul_one]
    rw [hvuQ, hCvu, hP, ← Matrix.mul_assoc]
    congr 1
    rw [← add_assoc, add_comm ε', add_assoc, ← hD]
    abel

/-- **Schur-complement gluing** (Han–Nicholson; Šter 2014, proof of Theorem 5.4, Case 2.2): if the
top-left block is `ε + u` with `ε` idempotent and `u` a unit (inverse `v`), and the Schur
complement `D − C v B` of the other blocks is clean, the matrix is clean.
`A − diag(ε, ε') = [[1, 0], [C v, 1]] · diag(u, u') · [[1, v B], [0, 1]]`. -/
theorem isCleanElem_of_schur (hr : r ≤ k) (A : Matrix (Fin k) (Fin k) R)
    {ε u v : Matrix (Fin r) (Fin r) R} (hε : IsIdempotentElem ε) (huv : u * v = 1)
    (hvu : v * u = 1) (h1 : tl hr A = ε + u)
    (h2 : IsCleanElem (br hr A - bl hr A * v * tr hr A)) : IsCleanElem A := by
  set σ : Fin r ⊕ Fin (k - r) ≃ Fin k := finSumFinEquiv.trans (finCongr (by omega)) with hσ
  have hblocks : A.submatrix σ σ = fromBlocks (tl hr A) (tr hr A) (bl hr A) (br hr A) := by
    refine Matrix.ext fun p q => ?_
    rcases p with p | p <;> rcases q with q | q <;> rfl
  have hc : IsCleanElem (A.submatrix σ σ) := by
    rw [hblocks]
    exact isCleanElem_fromBlocks hε huv hvu h1 h2
  have hA : A = reindexAlgEquiv ℕ R σ (A.submatrix σ σ) := by
    ext i j
    simp [coe_reindexAlgEquiv]
  rw [hA]
  obtain ⟨e, U, he, hU, heq⟩ := hc
  refine ⟨reindexAlgEquiv ℕ R σ e, reindexAlgEquiv ℕ R σ U, ?_, hU.map _, by rw [heq, map_add]⟩
  change _ * _ = _
  rw [← map_mul, he.eq]

end Blocks

end SterT54

end DartLean
