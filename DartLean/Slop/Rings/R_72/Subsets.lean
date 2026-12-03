module

public import DartLean.Slop.Rings.R_72.Def
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Rings.R_72.Basic19
public import DartLean.Slop.Radicals.IdempotentConjugacy
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

namespace DartLean

/-- **DART's `SUBSET_000001` for `RING_000072`**: the Jacobson radical is the set of elements
with `a = b = c = d = r = 0`.

`⊇`: such an element `x` satisfies `(y x z)² = 0` for every `y, z`, so `1 + y x z` is a unit
(inverse `1 - y x z`).  `⊆`: the two surjections `φ_72 : R_72 ↠ M₂(𝔽₂)` and `ψ_72 : R_72 ↠ 𝔽₂`
land in semisimple rings, whose Jacobson radicals are `⊥`. -/
@[dart_ring_fact]
theorem R_72_jacobson_eq : (Ring.jacobson R_72 : Set R_72) = J_72 := by
  ext x
  simp only [SetLike.mem_coe]
  constructor
  · intro hx
    rw [mem_jacobson_iff_isUnit] at hx
    rw [mem_J_72_iff]
    constructor
    · have hj : φ_72 x ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
        rw [mem_jacobson_iff_isUnit]
        intro Y Z
        obtain ⟨y, rfl⟩ := φ_72_surjective Y
        obtain ⟨z, rfl⟩ := φ_72_surjective Z
        simpa using (hx y z).map φ_72
      rw [IsSemisimpleRing.jacobson_eq_bot] at hj
      simpa using hj
    · have hj : ψ_72 x ∈ Ring.jacobson (ZMod 2) := by
        rw [mem_jacobson_iff_isUnit]
        intro Y Z
        obtain ⟨y, rfl⟩ := ψ_72_surjective Y
        obtain ⟨z, rfl⟩ := ψ_72_surjective Z
        simpa using (hx y z).map ψ_72
      rw [IsSemisimpleRing.jacobson_eq_bot] at hj
      simpa using hj
  · intro hx
    rw [mem_jacobson_iff_isUnit]
    intro y z
    have hmem : y * x * z ∈ J_72 := J_72_mul_mem_right z (J_72_mul_mem_left y hx)
    have h0 : (y * x * z) * (y * x * z) = 0 := J_72_mul_eq_zero hmem hmem
    have hkey : (1 + y * x * z) * (1 - y * x * z) = 1 - (y * x * z) * (y * x * z) := by
      noncomm_ring
    have hkey2 : (1 - y * x * z) * (1 + y * x * z) = 1 - (y * x * z) * (y * x * z) := by
      noncomm_ring
    exact ⟨⟨1 + y * x * z, 1 - y * x * z, by rw [hkey, h0, sub_zero],
      by rw [hkey2, h0, sub_zero]⟩, rfl⟩

/-! ### Elementwise subsets of `RING_000072` (in the nine parameters `a b c d p q r s t`) -/

theorem R_72_forall_e72 {P : R_72 → Prop} :
    (∀ x, P x) ↔ ∀ a b c d p q r s t, P (e72 a b c d p q r s t) :=
  ⟨fun h _ _ _ _ _ _ _ _ _ => h _, fun h x => by
    obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective x
    exact h _ _ _ _ _ _ _ _ _⟩

theorem e72_eq_iff_params {a b c d p q r s t a' b' c' d' p' q' r' s' t' : ZMod 2} :
    e72 a b c d p q r s t = e72 a' b' c' d' p' q' r' s' t' ↔
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ p = p' ∧ q = q' ∧ r = r' ∧ s = s' ∧ t = t' :=
  ⟨R_72.e72_inj, by rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl⟩

/-- `e72 a b c d p q r s t` is a unit iff the `2 × 2` block is invertible (`ad + bc = 1` over
`𝔽₂`) and `r = 1`; `p, q, s, t` are free (96 units). -/
theorem R_72_isUnit_e72_iff (a b c d p q r s t : ZMod 2) :
    IsUnit (e72 a b c d p q r s t : R_72) ↔ a * d + b * c = 1 ∧ r = 1 := by
  constructor
  · intro h
    have h1 := h.map φ_72
    have h2 := h.map ψ_72
    rw [φ_72_e72, Matrix.isUnit_iff_isUnit_det] at h1
    rw [ψ_72_e72] at h2
    rw [Matrix.det_fin_two_of] at h1
    have hu : ∀ z : ZMod 2, IsUnit z → z = 1 := by decide
    have key : ∀ a b c d : ZMod 2, a * d - b * c = 1 → a * d + b * c = 1 := by decide
    exact ⟨key _ _ _ _ (hu _ h1), hu _ h2⟩
  · rintro ⟨hdet, rfl⟩
    rw [isUnit_iff_exists]
    refine ⟨e72 d b c a (d * p + b * q) (c * p + a * q) 1 (s * d + t * c) (s * b + t * a),
      ?_, ?_⟩
    · rw [e72_mul_e72, e72_one, e72_eq_iff_params]
      revert hdet; revert a b c d p q s t; decide
    · rw [e72_mul_e72, e72_one, e72_eq_iff_params]
      revert hdet; revert a b c d p q s t; decide


/-- **Units** (`SUBSET_000002`): the elements whose `2 × 2` block has determinant `1` and whose
scalar entry `r` is `1`. -/
@[dart_ring_fact]
theorem R_72_units_eq : units R_72 = {x | (φ_72 x).det = 1 ∧ ψ_72 x = 1} := by
  ext x
  obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective x
  change IsUnit (e72 a b c d p q r s t : R_72) ↔
    (φ_72 (e72 a b c d p q r s t)).det = 1 ∧ ψ_72 (e72 a b c d p q r s t) = 1
  rw [R_72_isUnit_e72_iff, φ_72_e72, ψ_72_e72, Matrix.det_fin_two_of]
  have : ∀ a b c d : ZMod 2, a * d + b * c = 1 ↔ a * d - b * c = 1 := by decide
  rw [this]

/-- **Zero divisors** (`SUBSET_000009`): the non-units. -/
@[dart_ring_fact]
theorem R_72_zeroDivisors_eq : zeroDivisors R_72 = {x | (φ_72 x).det ≠ 1 ∨ ψ_72 x ≠ 1} := by
  rw [zeroDivisors_eq_compl_units_of_finite, R_72_units_eq]
  ext x
  change ¬ ((φ_72 x).det = 1 ∧ ψ_72 x = 1) ↔ _
  rw [not_and_or]
  exact Iff.rfl

/-- **Nilpotents** (`SUBSET_000003`): the elements whose `2 × 2` block squares to zero and whose
scalar entry vanishes (64 elements: 4 nilpotent blocks times the free `p, q, s, t`). -/
@[dart_ring_fact]
theorem R_72_nilpotents_eq : nilpotents R_72 = {x | (φ_72 x) ^ 2 = 0 ∧ ψ_72 x = 0} := by
  ext x
  change IsNilpotent x ↔ (φ_72 x) ^ 2 = 0 ∧ ψ_72 x = 0
  constructor
  · intro h
    have h1 := h.map φ_72
    have h2 := h.map ψ_72
    refine ⟨?_, h2.eq_zero⟩
    rw [isNilpotent_iff_pow_card_eq_zero] at h1
    have hc : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [hc] at h1
    have key : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), A ^ 16 = 0 → A ^ 2 = 0 := by decide
    exact key _ h1
  · rintro ⟨h1, h2⟩
    have hx2 : x ^ 2 ∈ J_72 := by
      rw [mem_J_72_iff, map_pow, map_pow, h1, h2]
      simp
    exact ⟨4, by rw [show 4 = 2 * 2 from rfl, pow_mul, pow_two]; exact J_72_mul_eq_zero hx2 hx2⟩

/-- Helper: the idempotents of `RING_000072`, coordinatewise: `e72 a b c d p q r s t` is idempotent iff
the block `[[a,b],[c,d]]` and `r` are idempotent and `P = (p,q)ᵗ`, `S = (s,t)` satisfy
`A P + P r = P`, `r S + S A = S`. -/
theorem R_72_mem_idempotents_coord_iff (a b c d p q r s t : ZMod 2) :
    (e72 a b c d p q r s t : R_72) ∈ idempotents R_72 ↔
      a * a + b * c = a ∧ a * b + b * d = b ∧ c * a + d * c = c ∧ c * b + d * d = d ∧
      a * p + b * q + p * r = p ∧ c * p + d * q + q * r = q ∧ r * r = r ∧
      r * s + s * a + t * c = s ∧ r * t + s * b + t * d = t := by
  change (e72 a b c d p q r s t * e72 a b c d p q r s t = e72 a b c d p q r s t) ↔ _
  rw [e72_mul_e72, e72_eq_iff_params]

/-- **Right socle** (`SUBSET_000007`): `J_72` (the elements killed on the right by `J`). -/
@[dart_ring_fact]
theorem R_72_socle_op_eq : (Ring.socle R_72ᵐᵒᵖ : Set R_72ᵐᵒᵖ) = {x | x.unop ∈ J_72} := by
  ext x
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  rw [SetLike.mem_coe, op_mem_socle_iff_of_finite]
  simp only [← SetLike.mem_coe, R_72_jacobson_eq, MulOpposite.unop_op, Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective x
    have h1 := h (e72 0 0 0 0 1 0 0 0 0) ⟨1, 0, 0, 0, rfl⟩
    have h2 := h (e72 0 0 0 0 0 1 0 0 0) ⟨0, 1, 0, 0, rfl⟩
    have h3 := h (e72 0 0 0 0 0 0 0 1 0) ⟨0, 0, 1, 0, rfl⟩
    have h4 := h (e72 0 0 0 0 0 0 0 0 1) ⟨0, 0, 0, 1, rfl⟩
    rw [e72_mul_e72, e72_zero, e72_eq_iff_params] at h1 h2 h3 h4
    simp only [mul_zero, add_zero, mul_one, and_self, and_true, true_and, zero_add] at h1 h2 h3 h4
    refine ⟨p, q, s, t, ?_⟩
    rw [e72_eq_iff_params]
    exact ⟨h1.1, h2.1, h1.2, h2.2, rfl, rfl, h3, rfl, rfl⟩
  · intro hx j hj
    exact J_72_mul_eq_zero hx hj

/-- The element `diag(A, r)` of `R_72` with `A = [[a, b], [c, d]]` and `p = q = s = t = 0`. -/
def diag72 (a b c d r : ZMod 2) : R_72 := e72 a b c d 0 0 r 0 0

/-- The eight idempotents `[[a, b], [c, d]]` of `M₂(𝔽₂)`: `0`, `1` and the six of rank `1`. -/
def idem2_72 : List (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :=
  [(0, 0, 0, 0), (1, 0, 0, 1), (1, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0),
    (0, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1)]

theorem mem_idem2_72_iff (a b c d : ZMod 2) :
    (a, b, c, d) ∈ idem2_72 ↔
      a * a + b * c = a ∧ a * b + b * d = b ∧ c * a + d * c = c ∧ c * b + d * d = d := by
  revert a b c d; decide

/-- **Idempotents** of `RING_000072`: the conjugates `y · diag(A, r) · y⁻¹` of the sixteen
elements `diag(A, r)` with `A` one of the eight idempotents of `M₂(𝔽₂)` (`idem2_72`) and
`r ∈ 𝔽₂`.  Such a `diag(A, r)` has the same image as `x` in `R/J ≅ M₂(𝔽₂) × 𝔽₂`, and
idempotents congruent modulo the Jacobson radical are conjugate
(`exists_unit_conj_of_sub_mem_jacobson`). -/
theorem R_72_mem_idempotents_iff (x : R_72) :
    x ∈ idempotents R_72 ↔ ∃ (y : R_72ˣ) (a b c d r : ZMod 2), (a, b, c, d) ∈ idem2_72 ∧
      x = (y : R_72) * diag72 a b c d r * ((y⁻¹ : R_72ˣ) : R_72) := by
  have hr : ∀ r : ZMod 2, r * r = r := by decide
  have hdiag : ∀ a b c d r : ZMod 2, (a, b, c, d) ∈ idem2_72 → IsIdempotentElem (diag72 a b c d r) := by
    intro a b c d r h
    rw [mem_idem2_72_iff] at h
    have := (R_72_mem_idempotents_coord_iff a b c d 0 0 r 0 0).mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by simp, by simp, hr r, by simp, by simp⟩
    exact this
  constructor
  · intro hx
    have hx' : IsIdempotentElem x := hx
    obtain ⟨a, b, c, d, p, q, r, s, t, hxe⟩ := e72_surjective x
    have hc := (R_72_mem_idempotents_coord_iff a b c d p q r s t).mp (hxe ▸ hx)
    have hm : (a, b, c, d) ∈ idem2_72 := (mem_idem2_72_iff ..).mpr ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    have hJ : x - diag72 a b c d r ∈ Ring.jacobson R_72 := by
      rw [← SetLike.mem_coe, R_72_jacobson_eq, mem_J_72_iff, hxe]
      simp only [diag72, map_sub, φ_72_e72, ψ_72_e72, sub_self, and_self]
    obtain ⟨y, hy⟩ := exists_unit_conj_of_sub_mem_jacobson hx' (hdiag a b c d r hm) hJ
    exact ⟨y, a, b, c, d, r, hm, hy⟩
  · rintro ⟨y, a, b, c, d, r, hm, rfl⟩
    change _ * _ = _
    calc ((y : R_72) * diag72 a b c d r * ((y⁻¹ : R_72ˣ) : R_72)) *
          ((y : R_72) * diag72 a b c d r * ((y⁻¹ : R_72ˣ) : R_72))
        = (y : R_72) * (diag72 a b c d r * diag72 a b c d r) * ((y⁻¹ : R_72ˣ) : R_72) := by
          simp only [mul_assoc, Units.inv_mul_cancel_left]
      _ = _ := by rw [(hdiag a b c d r hm).eq]

/-- `idempotents R_72` as a set (`R_72_mem_idempotents_iff`): 82 elements in 16 conjugacy classes
(`idem2_72`). -/
@[dart_ring_fact]
theorem R_72_idempotents_eq :
    idempotents R_72 = {x : R_72 | ∃ (y : R_72ˣ) (a b c d r : ZMod 2), (a, b, c, d) ∈ idem2_72 ∧
      x = (y : R_72) * diag72 a b c d r * ((y⁻¹ : R_72ˣ) : R_72)} :=
  Set.ext fun x => R_72_mem_idempotents_iff x

end DartLean
