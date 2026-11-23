module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Attributes
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # DART `RING_000072`: Nakayama's quasi-Frobenius ring that isn't Frobenius

DART's description: *"Let `F₂` be the field of two elements, and consider the subring of matrices
of the form*
```
⎡ a  b  p  0  0  0 ⎤
⎢ c  d  q  0  0  0 ⎥
⎢ 0  0  r  0  0  0 ⎥
⎢ 0  0  0  r  s  t ⎥
⎢ 0  0  0  0  a  b ⎥
⎣ 0  0  0  0  c  d ⎦
```
*with entries in `F₂`."*  (T. Nakayama, *On Frobeniusean algebras. II*, Ann. of Math. **42**
(1941) 1–21; see also Lam, *Lectures on Modules and Rings*, Example (16.19)(4).)

Nine free parameters `a b c d p q r s t`, so `2⁹ = 512` elements — matching DART's recorded
cardinality (`DIM_000003`).

### DART's recorded data

* Cardinality `512` (`DIM_000003`) — `R_72_natCard_eq`.
* Jacobson radical = *"the elements with `a = b = c = d = r = 0`"* (`SUBSET_000001`) —
  `R_72_jacobson_eq`, with the subset itself spelled out as `J_72`.
* Krull dimension `0` (`DIM_000001`) — a consequence of finiteness, see `P_43 R_72`.
-/

/-! ### The parametrized matrix -/

/-- The `6 × 6` matrix pattern cutting out DART's `RING_000072`. -/
def m72 (a b c d p q r s t : ZMod 2) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![a, b, p, 0, 0, 0;
     c, d, q, 0, 0, 0;
     0, 0, r, 0, 0, 0;
     0, 0, 0, r, s, t;
     0, 0, 0, 0, a, b;
     0, 0, 0, 0, c, d]

theorem m72_zero : m72 0 0 0 0 0 0 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m72]

theorem m72_one : m72 1 0 0 1 0 0 1 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m72]

theorem m72_add (a b c d p q r s t a' b' c' d' p' q' r' s' t' : ZMod 2) :
    m72 a b c d p q r s t + m72 a' b' c' d' p' q' r' s' t' =
      m72 (a + a') (b + b') (c + c') (d + d') (p + p') (q + q') (r + r') (s + s') (t + t') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m72]

theorem m72_neg (a b c d p q r s t : ZMod 2) :
    -m72 a b c d p q r s t = m72 (-a) (-b) (-c) (-d) (-p) (-q) (-r) (-s) (-t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m72]

/-- The multiplication rule on the nine parameters. The `(a, b, c, d)` block and the `r` slot
multiply as a `2 × 2` matrix and a scalar respectively — these are the two ring-hom quotients
`φ_72` and `ψ_72` below. -/
theorem m72_mul (a b c d p q r s t a' b' c' d' p' q' r' s' t' : ZMod 2) :
    m72 a b c d p q r s t * m72 a' b' c' d' p' q' r' s' t' =
      m72 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d')
        (a * p' + b * q' + p * r') (c * p' + d * q' + q * r') (r * r')
        (r * s' + s * a' + t * c') (r * t' + s * b' + t * d') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [m72, Matrix.mul_apply, Fin.sum_univ_six]

/-! ### The subring -/

/-- DART's `RING_000072` as a `Subring` of `M₆(𝔽₂)`. -/
def S_72 : Subring (Matrix (Fin 6) (Fin 6) (ZMod 2)) where
  carrier := {M | ∃ a b c d p q r s t, M = m72 a b c d p q r s t}
  one_mem' := ⟨1, 0, 0, 1, 0, 0, 1, 0, 0, m72_one.symm⟩
  zero_mem' := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, m72_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, p, q, r, s, t, rfl⟩ ⟨a', b', c', d', p', q', r', s', t', rfl⟩
    exact ⟨_, _, _, _, _, _, _, _, _, m72_add ..⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, c, d, p, q, r, s, t, rfl⟩ ⟨a', b', c', d', p', q', r', s', t', rfl⟩
    exact ⟨_, _, _, _, _, _, _, _, _, m72_mul ..⟩
  neg_mem' := by
    rintro _ ⟨a, b, c, d, p, q, r, s, t, rfl⟩
    exact ⟨_, _, _, _, _, _, _, _, _, m72_neg ..⟩

theorem mem_S_72 {M : Matrix (Fin 6) (Fin 6) (ZMod 2)} :
    M ∈ S_72 ↔ ∃ a b c d p q r s t, M = m72 a b c d p q r s t := Iff.rfl

/-- DART `RING_000072`. -/
@[implicit_reducible]
def R_72 := ↥S_72

instance : Ring R_72 := inferInstanceAs (Ring ↥S_72)
instance : Nontrivial R_72 := inferInstanceAs (Nontrivial ↥S_72)
instance : Finite R_72 := inferInstanceAs (Finite ↥S_72)

/-- An element of `R_72` from its nine parameters. -/
def e72 (a b c d p q r s t : ZMod 2) : ↥S_72 :=
  ⟨m72 a b c d p q r s t, ⟨a, b, c, d, p, q, r, s, t, rfl⟩⟩

theorem e72_mul_e72 (a b c d p q r s t a' b' c' d' p' q' r' s' t' : ZMod 2) :
    e72 a b c d p q r s t * e72 a' b' c' d' p' q' r' s' t' =
      e72 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d')
        (a * p' + b * q' + p * r') (c * p' + d * q' + q * r') (r * r')
        (r * s' + s * a' + t * c') (r * t' + s * b' + t * d') :=
  Subtype.ext (m72_mul ..)

theorem e72_add (a b c d p q r s t a' b' c' d' p' q' r' s' t' : ZMod 2) :
    e72 a b c d p q r s t + e72 a' b' c' d' p' q' r' s' t' =
      e72 (a + a') (b + b') (c + c') (d + d') (p + p') (q + q') (r + r') (s + s') (t + t') :=
  Subtype.ext (m72_add ..)

theorem e72_one : (1 : ↥S_72) = e72 1 0 0 1 0 0 1 0 0 := Subtype.ext m72_one.symm

theorem e72_zero : (0 : ↥S_72) = e72 0 0 0 0 0 0 0 0 0 := Subtype.ext m72_zero.symm

theorem e72_surjective (x : ↥S_72) :
    ∃ a b c d p q r s t, x = e72 a b c d p q r s t := by
  obtain ⟨M, a, b, c, d, p, q, r, s, t, rfl⟩ := x
  exact ⟨a, b, c, d, p, q, r, s, t, rfl⟩

/-! ### Reading off the parameters

The nine parameters are recovered from the matrix entries, so `m72` is injective. -/

theorem m72_injective : Function.Injective
    (fun v : Fin 9 → ZMod 2 => m72 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) := by
  intro v w h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  have h02 := congrFun (congrFun h 0) 2
  have h12 := congrFun (congrFun h 1) 2
  have h22 := congrFun (congrFun h 2) 2
  have h34 := congrFun (congrFun h 3) 4
  have h35 := congrFun (congrFun h 3) 5
  simp only [m72, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    at h00 h01 h10 h11 h02 h12 h22 h34 h35
  funext i
  fin_cases i <;> assumption

/-- `(𝔽₂)⁹ ≃ R_72`: the nine parameters are a bijective coordinate system. -/
noncomputable def e72Equiv : (Fin 9 → ZMod 2) ≃ ↥S_72 :=
  Equiv.ofBijective (fun v => e72 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    ⟨fun v w h => m72_injective (congrArg Subtype.val h),
      fun x => by
        obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective x
        exact ⟨![a, b, c, d, p, q, r, s, t], rfl⟩⟩

/-! ### The two semisimple quotients

`M ↦ ⎡a b; c d⎤` and `M ↦ r` are surjective ring homomorphisms onto `M₂(𝔽₂)` and `𝔽₂`; their
common kernel is exactly DART's recorded Jacobson radical. -/

/-- The `2 × 2` block quotient `R_72 ↠ M₂(𝔽₂)`. -/
def φ_72 : ↥S_72 →+* Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun x := !![x.val 0 0, x.val 0 1; x.val 1 0, x.val 1 1]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp []
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective x
    obtain ⟨a', b', c', d', p', q', r', s', t', rfl⟩ := e72_surjective y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e72, m72, Matrix.mul_apply, Fin.sum_univ_two]

theorem φ_72_e72 (a b c d p q r s t : ZMod 2) :
    φ_72 (e72 a b c d p q r s t) = !![a, b; c, d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [φ_72, e72, m72]

theorem φ_72_surjective : Function.Surjective φ_72 := by
  intro A
  refine ⟨e72 (A 0 0) (A 0 1) (A 1 0) (A 1 1) 0 0 0 0 0, ?_⟩
  rw [φ_72_e72]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The scalar quotient `R_72 ↠ 𝔽₂`, `M ↦ r`. -/
def ψ_72 : ↥S_72 →+* ZMod 2 where
  toFun x := x.val 2 2
  map_one' := by simp []
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective x
    obtain ⟨a', b', c', d', p', q', r', s', t', rfl⟩ := e72_surjective y
    simp [e72, m72]

theorem ψ_72_e72 (a b c d p q r s t : ZMod 2) : ψ_72 (e72 a b c d p q r s t) = r := by
  simp [ψ_72, e72, m72]

theorem ψ_72_surjective : Function.Surjective ψ_72 :=
  fun r => ⟨e72 0 0 0 0 0 0 r 0 0, ψ_72_e72 ..⟩

/-! ### The Jacobson radical (`SUBSET_000001`)

DART: *"Jacobson radical is the subset with `a = b = c = d = r = 0`."* -/

/-- DART's recorded Jacobson radical of `RING_000072`: the elements with
`a = b = c = d = r = 0`. -/
def J_72 : Set ↥S_72 := {x | ∃ p q s t, x = e72 0 0 0 0 p q 0 s t}

theorem mem_J_72_iff {x : ↥S_72} : x ∈ J_72 ↔ φ_72 x = 0 ∧ ψ_72 x = 0 := by
  constructor
  · rintro ⟨p, q, s, t, rfl⟩
    refine ⟨?_, by simp [ψ_72_e72]⟩
    rw [φ_72_e72]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨h1, h2⟩
    obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective x
    rw [φ_72_e72] at h1
    rw [ψ_72_e72] at h2
    have ha := congrFun (congrFun h1 0) 0
    have hb := congrFun (congrFun h1 0) 1
    have hc := congrFun (congrFun h1 1) 0
    have hd := congrFun (congrFun h1 1) 1
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.zero_apply, Matrix.cons_val_one] at ha hb hc hd
    exact ⟨p, q, s, t, by rw [ha, hb, hc, hd, h2]⟩

/-- Squares vanish on `J_72`, so `J_72` is a nil (indeed square-zero) two-sided ideal. -/
theorem J_72_mul_eq_zero {x y : ↥S_72} (hx : x ∈ J_72) (hy : y ∈ J_72) : x * y = 0 := by
  obtain ⟨p, q, s, t, rfl⟩ := hx
  obtain ⟨p', q', s', t', rfl⟩ := hy
  apply Subtype.ext
  change m72 _ _ _ _ _ _ _ _ _ * m72 _ _ _ _ _ _ _ _ _ = _
  rw [m72_mul]
  simpa using m72_zero

theorem J_72_mul_mem_left (y : ↥S_72) {x : ↥S_72} (hx : x ∈ J_72) : y * x ∈ J_72 := by
  rw [mem_J_72_iff] at hx ⊢
  simp [map_mul, hx.1, hx.2]

theorem J_72_mul_mem_right (y : ↥S_72) {x : ↥S_72} (hx : x ∈ J_72) : x * y ∈ J_72 := by
  rw [mem_J_72_iff] at hx ⊢
  simp [map_mul, hx.1, hx.2]

attribute [dart_ring] R_72

end DartLean
