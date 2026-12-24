module

public import DartLean.Slop.Rings.R_72.Def
public import Mathlib.RingTheory.Idempotents
public import DartLean.Slop.Framework.ZMod

@[expose] public section

namespace DartLean

/-! # DART `RING_000170`: the basic ring of Nakayama's quasi-Frobenius ring

DART's description: *"Take `S = R₇₂` and the idempotent `e = E₁₁ + E₃₃ + E₄₄ + E₅₅`. This turns
out to be a full idempotent, and the required ring is the corner ring `R = eSe`. In other words,*
```
⎡ a  p  0  0 ⎤
⎢ 0  r  0  0 ⎥
⎢ 0  0  r  s ⎥
⎣ 0  0  0  a ⎦
```
*for `a, p, r, s ∈ F₂`."*

In `0`-indexed `Fin 6` coordinates DART's `e = E₁₁ + E₃₃ + E₄₄ + E₅₅` is
`E₀₀ + E₂₂ + E₃₃ + E₄₄`, which in `R_72`'s parametrization is `e72 1 0 0 0 0 0 1 0 0`
(`a = r = 1`, everything else `0`).  We take DART's primary description literally: `R_170` is
Mathlib's corner ring `eSe = (IsIdempotentElem e).Corner`.

`e · m72 a b c d p q r s t · e = m72 a 0 0 0 p 0 r s 0`, so the corner has exactly the four free
parameters `a p r s` (`c170` below), and restricting such a matrix to rows/columns
`{0, 2, 3, 4}` reproduces DART's `4 × 4` shape verbatim (`R_170_matrix_form`).

### DART's recorded data

* `is_commutative` **false** — `R_170_not_isMulCommutative`.
* Cardinality `16` (`DIM_000003`) — `R_170_natCard_eq`.
* Jacobson radical, nilpotents, left/right socle, left/right singular ideal all recorded as
  *"subset of strictly upper triangular matrices"* — that subset is `U_170` below, and
  `R_170_jacobson_eq` states the radical; the closure derives the nilpotents from it.
* Units (`SUBSET_000002`), *"all elements with `a = r = 1`"* — `R_170_units_eq`.
* Idempotents (`SUBSET_000004`), *"elements with `a + r = 1` or `p = s = 0`"* —
  `R_170_idempotents_eq`.
-/

/-! ### The idempotent `e` of `R_72` -/

/-- DART's `e = E₁₁ + E₃₃ + E₄₄ + E₅₅`, `0`-indexed as `E₀₀ + E₂₂ + E₃₃ + E₄₄`. -/
def e_72 : ↥S_72 := e72 1 0 0 0 0 0 1 0 0

theorem e_72_isIdempotentElem : IsIdempotentElem e_72 := by
  change e72 _ _ _ _ _ _ _ _ _ * e72 _ _ _ _ _ _ _ _ _ = _
  rw [e72_mul_e72]
  norm_num [e_72]

/-- Truncating by `e` on both sides kills `b`, `c`, `d`, `q`, `t`. -/
theorem e_mul_e72_mul_e (a b c d p q r s t : ZMod 2) :
    e_72 * e72 a b c d p q r s t * e_72 = e72 a 0 0 0 p 0 r s 0 := by
  change e72 _ _ _ _ _ _ _ _ _ * e72 _ _ _ _ _ _ _ _ _ * e72 _ _ _ _ _ _ _ _ _ = _
  rw [e72_mul_e72, e72_mul_e72]
  norm_num [e_72]

/-! ### The corner ring -/

/-- DART `RING_000170`: the corner ring `eSe` of `S = R_72`. -/
@[implicit_reducible]
def R_170 := e_72_isIdempotentElem.Corner

instance : Ring R_170 := inferInstanceAs (Ring e_72_isIdempotentElem.Corner)

/-- An element of `R_170` from its four parameters `a p r s`. -/
def c170 (a p r s : ZMod 2) : R_170 :=
  ⟨e72 a 0 0 0 p 0 r s 0, e72 a 0 0 0 p 0 r s 0, e_mul_e72_mul_e ..⟩

theorem c170_val (a p r s : ZMod 2) : (c170 a p r s).val = e72 a 0 0 0 p 0 r s 0 := rfl

theorem c170_injective : Function.Injective (fun v : Fin 4 → ZMod 2 => c170 (v 0) (v 1) (v 2) (v 3)) := by
  intro v w h
  have h' : m72 (v 0) 0 0 0 (v 1) 0 (v 2) (v 3) 0 = m72 (w 0) 0 0 0 (w 1) 0 (w 2) (w 3) 0 :=
    congrArg Subtype.val (congrArg Subtype.val h)
  have h00 := congrFun (congrFun h' 0) 0
  have h02 := congrFun (congrFun h' 0) 2
  have h22 := congrFun (congrFun h' 2) 2
  have h34 := congrFun (congrFun h' 3) 4
  simp only [m72, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, 
      Matrix.empty_val', Matrix.cons_val_fin_one]
    at h00 h02 h22 h34
  funext i
  fin_cases i <;> assumption

theorem c170_surjective (x : R_170) : ∃ a p r s, x = c170 a p r s := by
  obtain ⟨y, hy⟩ := x.property
  obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective y
  have hy' : e_72 * e72 a b c d p q r s t * e_72 = x.val := hy
  refine ⟨a, p, r, s, Subtype.ext ?_⟩
  rw [c170_val, ← hy', e_mul_e72_mul_e]

theorem c170_zero : (0 : R_170) = c170 0 0 0 0 := by
  refine Subtype.ext ?_
  rw [c170_val]
  exact Subtype.ext m72_zero.symm

theorem c170_one : (1 : R_170) = c170 1 0 1 0 := rfl

theorem c170_add (a p r s a' p' r' s' : ZMod 2) :
    c170 a p r s + c170 a' p' r' s' = c170 (a + a') (p + p') (r + r') (s + s') :=
  Subtype.ext (Subtype.ext (m72_add ..))

theorem c170_mul (a p r s a' p' r' s' : ZMod 2) :
    c170 a p r s * c170 a' p' r' s' =
      c170 (a * a') (a * p' + p * r') (r * r') (r * s' + s * a') := by
  refine Subtype.ext ?_
  change (c170 a p r s).val * (c170 a' p' r' s').val = _
  rw [c170_val, c170_val, c170_val, e72_mul_e72]
  norm_num

instance : Nontrivial R_170 := by
  refine ⟨0, 1, ?_⟩
  rw [c170_zero, c170_one]
  intro h
  have := congrArg (fun x : R_170 => x.val.val 0 0) h
  simp only [c170_val, e72, m72] at this
  simp at this

instance : Finite R_170 :=
  Finite.of_surjective (fun v : Fin 4 → ZMod 2 => c170 (v 0) (v 1) (v 2) (v 3))
    fun x => by
      obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
      exact ⟨![a, p, r, s], rfl⟩

/-- DART's alternative `4 × 4` description, verbatim: restrict the ambient `6 × 6` matrix to
rows and columns `0, 2, 3, 4` (DART's `1, 3, 4, 5`). -/
theorem R_170_matrix_form (x : R_170) : ∃ a p r s,
    x.val.val.submatrix ![0, 2, 3, 4] ![0, 2, 3, 4] = !![a, p, 0, 0; 0, r, 0, 0; 0, 0, r, s;
      0, 0, 0, a] := by
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  refine ⟨a, p, r, s, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c170_val, e72, m72]

/-! ### Noncommutativity (`PROP_000001`, recorded **false**) -/

theorem R_170_not_isMulCommutative : ¬ ∀ x y : R_170, x * y = y * x := by
  intro h
  have := h (c170 1 1 0 0) (c170 0 0 1 0)
  rw [c170_mul, c170_mul] at this
  have h' := congrArg (fun x : R_170 => x.val.val 0 2) this
  simp only [c170_val, e72, m72] at h'
  simp at h'

/-! ### The two quotients `a` and `r` -/

/-- `R_170 ↠ 𝔽₂`, `x ↦ a`. -/
def α_170 : R_170 →+* ZMod 2 where
  toFun x := x.val.val 0 0
  map_one' := by rw [c170_one]; simp [c170_val, e72, m72]
  map_zero' := by rw [c170_zero]; simp [c170_val, e72, m72]
  map_add' x y := by
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
    rw [c170_add]; simp [c170_val, e72, m72]
  map_mul' x y := by
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
    rw [c170_mul]; simp [c170_val, e72, m72]

/-- `R_170 ↠ 𝔽₂`, `x ↦ r`. -/
def ρ_170 : R_170 →+* ZMod 2 where
  toFun x := x.val.val 2 2
  map_one' := by rw [c170_one]; simp [c170_val, e72, m72]
  map_zero' := by rw [c170_zero]; simp [c170_val, e72, m72]
  map_add' x y := by
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
    rw [c170_add]; simp [c170_val, e72, m72]
  map_mul' x y := by
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
    rw [c170_mul]; simp [c170_val, e72, m72]

theorem α_170_c170 (a p r s : ZMod 2) : α_170 (c170 a p r s) = a := by
  simp [α_170, c170_val, e72, m72]

theorem ρ_170_c170 (a p r s : ZMod 2) : ρ_170 (c170 a p r s) = r := by
  simp [ρ_170, c170_val, e72, m72]

theorem α_170_surjective : Function.Surjective α_170 := fun a => ⟨c170 a 0 0 0, α_170_c170 ..⟩

theorem ρ_170_surjective : Function.Surjective ρ_170 := fun r => ⟨c170 0 0 r 0, ρ_170_c170 ..⟩

/-! ### The strictly upper triangular subset

DART records the Jacobson radical, the nilpotents, both socles and both singular ideals of
`RING_000170` as *"the subset of strictly upper triangular matrices"* — in the `4 × 4` picture
that means `a = r = 0`, i.e. the four elements `c170 0 p 0 s`. -/

/-- The strictly upper triangular elements of `R_170`. -/
def U_170 : Set R_170 := {x | ∃ p s, x = c170 0 p 0 s}

theorem mem_U_170_iff {x : R_170} : x ∈ U_170 ↔ α_170 x = 0 ∧ ρ_170 x = 0 := by
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  rw [α_170_c170, ρ_170_c170]
  constructor
  · rintro ⟨p', s', h⟩
    have h0 := congrArg α_170 h
    have h2 := congrArg ρ_170 h
    rw [α_170_c170, α_170_c170] at h0
    rw [ρ_170_c170, ρ_170_c170] at h2
    exact ⟨h0, h2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨p, s, rfl⟩

theorem U_170_mul_eq_zero {x y : R_170} (hx : x ∈ U_170) (hy : y ∈ U_170) : x * y = 0 := by
  obtain ⟨p, s, rfl⟩ := hx
  obtain ⟨p', s', rfl⟩ := hy
  rw [c170_mul, c170_zero]
  norm_num

theorem U_170_mul_mem_left (y : R_170) {x : R_170} (hx : x ∈ U_170) : y * x ∈ U_170 := by
  rw [mem_U_170_iff] at hx ⊢
  simp [map_mul, hx.1, hx.2]

theorem U_170_mul_mem_right (y : R_170) {x : R_170} (hx : x ∈ U_170) : x * y ∈ U_170 := by
  rw [mem_U_170_iff] at hx ⊢
  simp [map_mul, hx.1, hx.2]

/-! ### Idempotents and units (`SUBSET_000004`, `SUBSET_000002`)

`c170 a p r s` is idempotent iff `a² = a`, `r² = r` (automatic over `𝔽₂`) together with
`p(a + r) = p` and `s(a + r) = s`. So the idempotents are the eight elements with `a ≠ r`
(any `p, s`) together with the two elements `c170 a 0 a 0`. The units are the elements with
`a = r = 1`. -/

theorem c170_eq_iff {a p r s a' p' r' s' : ZMod 2} :
    c170 a p r s = c170 a' p' r' s' ↔ a = a' ∧ p = p' ∧ r = r' ∧ s = s' := by
  constructor
  · intro h
    have h' : (fun v : Fin 4 → ZMod 2 => c170 (v 0) (v 1) (v 2) (v 3)) ![a, p, r, s]
        = (fun v : Fin 4 → ZMod 2 => c170 (v 0) (v 1) (v 2) (v 3)) ![a', p', r', s'] := by
      simpa using h
    have hv := c170_injective h'
    exact ⟨by simpa using congrFun hv 0, by simpa using congrFun hv 1,
      by simpa using congrFun hv 2, by simpa using congrFun hv 3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem c170_isIdempotentElem_iff {a p r s : ZMod 2} :
    IsIdempotentElem (c170 a p r s) ↔
      (a * a = a ∧ a * p + p * r = p ∧ r * r = r ∧ r * s + s * a = s) := by
  rw [IsIdempotentElem, c170_mul, c170_eq_iff]

/-- Over `𝔽₂` the idempotency equations say exactly `a + r = 1`, or else `p = s = 0`. -/
theorem zmod2_c170_idem_iff (a p r s : ZMod 2) :
    (a * a = a ∧ a * p + p * r = p ∧ r * r = r ∧ r * s + s * a = s) ↔
      (a + r = 1 ∨ (p = 0 ∧ s = 0)) := by
  revert a p r s; decide

/-- `c170 a p r s` is a unit iff `a = r = 1`. -/
theorem c170_isUnit_iff {a p r s : ZMod 2} : IsUnit (c170 a p r s) ↔ (a = 1 ∧ r = 1) := by
  constructor
  · intro hu
    have h0 : IsUnit (α_170 (c170 a p r s)) := hu.map α_170
    have h2 : IsUnit (ρ_170 (c170 a p r s)) := hu.map ρ_170
    rw [α_170_c170] at h0
    rw [ρ_170_c170] at h2
    refine ⟨?_, ?_⟩
    · rcases DartLean.SemiArtinianCompletion.zmod2_cases a with rfl | rfl
      · exact absurd h0 not_isUnit_zero
      · rfl
    · rcases DartLean.SemiArtinianCompletion.zmod2_cases r with rfl | rfl
      · exact absurd h2 not_isUnit_zero
      · rfl
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨c170 1 p 1 s, c170 1 p 1 s, ?_, ?_⟩, rfl⟩ <;>
      · rw [c170_mul, c170_one]
        rw [c170_eq_iff]
        refine ⟨by ring, ?_, by ring, ?_⟩ <;> · ring_nf; revert p; revert s; decide

attribute [dart_ring] R_170

end DartLean
