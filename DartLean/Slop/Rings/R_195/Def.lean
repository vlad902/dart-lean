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

/-! # DART `RING_000195`: Small's Noetherian, non-Ore ring

DART's description:
```
     ⎡ ℤ    ℤ/2   ℤ    ℤ/2 ⎤
R =  ⎢ 0    ℤ/2   0    ℤ/2 ⎥
     ⎢ 0     0    ℤ     0  ⎥
     ⎣ 0     0    0    ℤ/2 ⎦
```
(Source: L. W. Small, *On some questions in Noetherian rings*, Bull. Amer. Math. Soc. **72**
(1966), §3, cited by DART as `CITE_000654`; DART's other citation is `CITE_000655`, p. 354.)  `is_commutative: false`; DART records the ring as
right but **not left** Ore (`PROP_000094`), proved in `P_94.lean`.

⚠ **Citation warning.**  Lam, *Lectures on
Modules and Rings*, Example (10.23) is **not** a source for the ring: LMR (10.23) is an unrelated
corollary, *"If `R` is a right noetherian domain, then `R` is right Ore"* — about domains, which
this ring is not.  Nor is there a drop-in replacement in LMR: (10.27)(e) is only the smaller
`(ℤ, ℤ/p; 0, ℤ/p)` two-sided-Ore building block, and LMR (12.27)/(12.28) — which *is* attributed
to Small — constructs a **different**, triangular ring `R' = (T R; 0 R)` that is *neither* left
nor right Ore, so it does not match DART's chirality for this cell.  Do not "fix" `P_94.lean`'s
right-Ore proof against LMR (12.27); it is a different ring.  DART's own citations for this
ring are `CITE_000654` (Small 1966, §3) and `CITE_000655` (p. 354).

### Why this is not `Matrix (Fin 4) (Fin 4) R` for one `R`

The entries live in *different* rings at different positions (`ℤ` on the diagonal at `(0,0)` and
`(2,2)`, `ℤ/2` at `(1,1)` and `(3,3)`), with the off-diagonal `ℤ/2`-entries carried as
`ℤ`-modules via reduction mod `2`.  `R` is
built as a `Subring` of the product

`Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 4) (Fin 4) (ZMod 2)`,

where the `2 × 2` factor carries the three genuinely-`ℤ` entries `(0,0)`, `(0,2)`, `(2,2)`
(as the upper-triangular pattern `!![a, c; 0, w]`) and the `4 × 4` factor carries the whole
matrix reduced mod `2`.  Both factors are unital on the nose (this is why the `ℤ`-part is
indexed by `Fin 2` and not by `Fin 4`), the reduction `ℤ →+* ZMod 2` makes the two factors
multiply compatibly, and the eight parameters `a b c d u v w z` are read back off the entries —
so the subring is faithfully DART's `R`.  Compare `DartLean/Slop/Rings/R_72/Def.lean`, which does
the same parametrized-image trick for a single-base-ring `6 × 6` pattern.

Parameter dictionary (`m195 a b c d u v w z`):

| parameter | position | ring |
|---|---|---|
| `a` | `(0,0)` | `ℤ` |
| `b` | `(0,1)` | `ℤ/2` |
| `c` | `(0,2)` | `ℤ` |
| `d` | `(0,3)` | `ℤ/2` |
| `u` | `(1,1)` | `ℤ/2` |
| `v` | `(1,3)` | `ℤ/2` |
| `w` | `(2,2)` | `ℤ` |
| `z` | `(3,3)` | `ℤ/2` |

### DART's recorded data

* Jacobson radical (`SUBSET_000001`), nilpotents (`SUBSET_000003`) and prime radical
  (`SUBSET_000011`) are all recorded as *"the subset of strictly upper triangular matrices"*,
  i.e. `a = u = w = z = 0` — `J_195`, with `R_195_jacobson_eq` (the nilpotents then follow in the
  closure).
  `J_195` is a two-sided ideal with `J³ = 0` (`J_195_mul_mul_eq_zero`), so it is *the* largest
  nil ideal and therefore also the prime radical (the prime radical always contains every
  nilpotent ideal and consists of nilpotent elements when it is nilpotent), which is why DART
  records the same set three times.
* Right socle (`SUBSET_000007`, the entries `(0,3), (1,3), (3,3)`) and left socle
  (`SUBSET_000008`, the entries `(0,1), (0,3)`) are the sets `rightSocle_195` / `leftSocle_195`
  defined below; the two equalities `R_195_socle_eq` and `R_195_socle_op_eq` are proved in
  `Socle.lean` (which needs the atom and `2`-torsion machinery of `DartLean/Slop/Socle/SocleSimpleCells.lean`
  and `DartLean/Slop/Socle/SocleZeroCells.lean`, so it cannot live in this file).
-/

/-! ### The parametrized element -/

/-- The eight-parameter pattern cutting out DART's `RING_000195`. -/
def m195 (a : ℤ) (b : ZMod 2) (c : ℤ) (d u v : ZMod 2) (w : ℤ) (z : ZMod 2) :
    Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  (!![a, c;
      0, w],
   !![(a : ZMod 2), b, (c : ZMod 2), d;
      0, u, 0, v;
      0, 0, (w : ZMod 2), 0;
      0, 0, 0, z])

theorem m195_zero : m195 0 0 0 0 0 0 0 0 = 0 := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [m195]

theorem m195_one : m195 1 0 0 0 1 0 1 1 = 1 := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [m195]

theorem m195_add (a b c d u v w z a' b' c' d' u' v' w' z' : _) :
    m195 a b c d u v w z + m195 a' b' c' d' u' v' w' z' =
      m195 (a + a') (b + b') (c + c') (d + d') (u + u') (v + v') (w + w') (z + z') := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [m195]

theorem m195_neg (a b c d u v w z : _) :
    -m195 a b c d u v w z = m195 (-a) (-b) (-c) (-d) (-u) (-v) (-w) (-z) := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [m195]

/-- The multiplication rule on the eight parameters: the four diagonal slots `a, u, w, z`
multiply on their own (these are the four ring-hom quotients `πa, πu, πw, πz` below), and the
off-diagonal slots pick up reductions `ℤ → ℤ/2` of the `a`-slot. -/
theorem m195_mul (a b c d u v w z a' b' c' d' u' v' w' z' : _) :
    m195 a b c d u v w z * m195 a' b' c' d' u' v' w' z' =
      m195 (a * a') ((a : ZMod 2) * b' + b * u') (a * c' + c * w')
        ((a : ZMod 2) * d' + b * v' + d * z') (u * u') (u * v' + v * z') (w * w') (z * z') := by
  refine Prod.ext ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [m195]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [m195]; ring

/-! ### The subring -/

/-- DART's `RING_000195` as a `Subring` of `M₂(ℤ) × M₄(𝔽₂)`. -/
def S_195 : Subring (Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 4) (Fin 4) (ZMod 2)) where
  carrier := {M | ∃ a b c d u v w z, M = m195 a b c d u v w z}
  one_mem' := ⟨1, 0, 0, 0, 1, 0, 1, 1, m195_one.symm⟩
  zero_mem' := ⟨0, 0, 0, 0, 0, 0, 0, 0, m195_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, u, v, w, z, rfl⟩ ⟨a', b', c', d', u', v', w', z', rfl⟩
    exact ⟨_, _, _, _, _, _, _, _, m195_add ..⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, c, d, u, v, w, z, rfl⟩ ⟨a', b', c', d', u', v', w', z', rfl⟩
    exact ⟨_, _, _, _, _, _, _, _, m195_mul ..⟩
  neg_mem' := by
    rintro _ ⟨a, b, c, d, u, v, w, z, rfl⟩
    exact ⟨_, _, _, _, _, _, _, _, m195_neg ..⟩

theorem mem_S_195 {M : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 4) (Fin 4) (ZMod 2)} :
    M ∈ S_195 ↔ ∃ a b c d u v w z, M = m195 a b c d u v w z := Iff.rfl

/-- An element of `S_195` from its eight parameters. -/
def e195 (a : ℤ) (b : ZMod 2) (c : ℤ) (d u v : ZMod 2) (w : ℤ) (z : ZMod 2) : ↥S_195 :=
  ⟨m195 a b c d u v w z, ⟨a, b, c, d, u, v, w, z, rfl⟩⟩

theorem e195_mul (a b c d u v w z a' b' c' d' u' v' w' z' : _) :
    e195 a b c d u v w z * e195 a' b' c' d' u' v' w' z' =
      e195 (a * a') ((a : ZMod 2) * b' + b * u') (a * c' + c * w')
        ((a : ZMod 2) * d' + b * v' + d * z') (u * u') (u * v' + v * z') (w * w') (z * z') :=
  Subtype.ext (m195_mul ..)

theorem e195_add (a b c d u v w z a' b' c' d' u' v' w' z' : _) :
    e195 a b c d u v w z + e195 a' b' c' d' u' v' w' z' =
      e195 (a + a') (b + b') (c + c') (d + d') (u + u') (v + v') (w + w') (z + z') :=
  Subtype.ext (m195_add ..)

theorem e195_one : (1 : ↥S_195) = e195 1 0 0 0 1 0 1 1 := Subtype.ext m195_one.symm

theorem e195_zero : (0 : ↥S_195) = e195 0 0 0 0 0 0 0 0 := Subtype.ext m195_zero.symm

theorem e195_surjective (x : ↥S_195) : ∃ a b c d u v w z, x = e195 a b c d u v w z := by
  obtain ⟨M, a, b, c, d, u, v, w, z, rfl⟩ := x
  exact ⟨a, b, c, d, u, v, w, z, rfl⟩

/-! ### The ring -/

/-- DART `RING_000195`. -/
@[implicit_reducible]
def R_195 := ↥S_195

instance : Ring R_195 := inferInstanceAs (Ring ↥S_195)
instance : Nontrivial R_195 := inferInstanceAs (Nontrivial ↥S_195)

/-! ### The four diagonal quotients

`πa, πw : R ↠ ℤ` and `πu, πz : R ↠ 𝔽₂` read off the four diagonal entries.  Their common kernel
is exactly DART's recorded Jacobson radical. -/

/-- `x ↦ a`, the `(0,0)` entry. -/
def πa : ↥S_195 →+* ℤ where
  toFun x := x.val.1 0 0
  map_one' := by simp []
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    simp [e195, m195]

/-- `x ↦ w`, the `(2,2)` entry. -/
def πw : ↥S_195 →+* ℤ where
  toFun x := x.val.1 1 1
  map_one' := by simp []
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    simp [e195, m195]

/-- `x ↦ u`, the `(1,1)` entry. -/
def πu : ↥S_195 →+* ZMod 2 where
  toFun x := x.val.2 1 1
  map_one' := by simp []
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    simp [e195, m195]

/-- `x ↦ z`, the `(3,3)` entry. -/
def πz : ↥S_195 →+* ZMod 2 where
  toFun x := x.val.2 3 3
  map_one' := by simp []
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    simp [e195, m195]

@[simp] theorem πa_e195 (a b c d u v w z : _) : πa (e195 a b c d u v w z) = a := by
  simp [πa, e195, m195]

@[simp] theorem πw_e195 (a b c d u v w z : _) : πw (e195 a b c d u v w z) = w := by
  simp [πw, e195, m195]

@[simp] theorem πu_e195 (a b c d u v w z : _) : πu (e195 a b c d u v w z) = u := by
  simp [πu, e195, m195]

@[simp] theorem πz_e195 (a b c d u v w z : _) : πz (e195 a b c d u v w z) = z := by
  simp [πz, e195, m195]

theorem πa_surjective : Function.Surjective πa := fun a => ⟨e195 a 0 0 0 0 0 0 0, by simp⟩
theorem πw_surjective : Function.Surjective πw := fun w => ⟨e195 0 0 0 0 0 0 w 0, by simp⟩
theorem πu_surjective : Function.Surjective πu := fun u => ⟨e195 0 0 0 0 u 0 0 0, by simp⟩
theorem πz_surjective : Function.Surjective πz := fun z => ⟨e195 0 0 0 0 0 0 0 z, by simp⟩

/-! ### The strictly upper triangular subset -/

/-- DART's recorded Jacobson radical / nilpotents / prime radical of `RING_000195`: the
**strictly upper triangular** elements, i.e. `a = u = w = z = 0`. -/
def J_195 : Set ↥S_195 := {x | ∃ (b : ZMod 2) (c : ℤ) (d v : ZMod 2), x = e195 0 b c d 0 v 0 0}

theorem mem_J_195_iff {x : ↥S_195} :
    x ∈ J_195 ↔ πa x = 0 ∧ πu x = 0 ∧ πw x = 0 ∧ πz x = 0 := by
  constructor
  · rintro ⟨b, c, d, v, rfl⟩
    simp
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
    simp only [πa_e195, πu_e195, πw_e195, πz_e195] at h1 h2 h3 h4
    exact ⟨b, c, d, v, by rw [h1, h2, h3, h4]⟩

theorem J_195_mul_mem_left (y : ↥S_195) {x : ↥S_195} (hx : x ∈ J_195) : y * x ∈ J_195 := by
  rw [mem_J_195_iff] at hx ⊢
  simp [map_mul, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

theorem J_195_mul_mem_right (y : ↥S_195) {x : ↥S_195} (hx : x ∈ J_195) : x * y ∈ J_195 := by
  rw [mem_J_195_iff] at hx ⊢
  simp [map_mul, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- `J³ = 0`: the strictly upper triangular part is a nilpotent ideal of index `3`. -/
theorem J_195_mul_mul_eq_zero {x y t : ↥S_195} (hx : x ∈ J_195) (hy : y ∈ J_195)
    (ht : t ∈ J_195) : x * y * t = 0 := by
  obtain ⟨b, c, d, v, rfl⟩ := hx
  obtain ⟨b', c', d', v', rfl⟩ := hy
  obtain ⟨b'', c'', d'', v'', rfl⟩ := ht
  rw [e195_mul, e195_mul, e195_zero]
  norm_num

/-- Every strictly upper triangular element is nilpotent (`x³ = 0`). -/
theorem J_195_isNilpotent {x : ↥S_195} (hx : x ∈ J_195) : IsNilpotent x :=
  ⟨3, by rw [pow_succ, pow_succ, pow_one]; exact J_195_mul_mul_eq_zero hx hx hx⟩

/-! ### The socles (`SUBSET_000007` / `SUBSET_000008`)

DART records the **left** socle as the entries `(0,1)` and `(0,3)` and the **right** socle as the
entries `(0,3)`, `(1,3)` and `(3,3)`.  The two sets are named here; the equalities
`R_195_socle_eq` / `R_195_socle_op_eq` are proved in `Socle.lean`, and confirm DART's entries
exactly as recorded, sides included. -/

/-- DART's recorded **left** socle of `RING_000195`: the entries `(0,1)` and `(0,3)`. -/
def leftSocle_195 : Set ↥S_195 := {x | ∃ b d : ZMod 2, x = e195 0 b 0 d 0 0 0 0}

/-- DART's recorded **right** socle of `RING_000195`: the entries `(0,3)`, `(1,3)`, `(3,3)`. -/
def rightSocle_195 : Set ↥S_195 := {x | ∃ d v z : ZMod 2, x = e195 0 0 0 d 0 v 0 z}

/-! ### Noncommutativity (`is_commutative: false`) -/

theorem R_195_not_isCommutative : ¬ ∀ x y : R_195, x * y = y * x := by
  intro hcomm
  have h := hcomm (e195 1 0 0 0 0 0 0 0) (e195 0 1 0 0 0 0 0 0)
  rw [e195_mul, e195_mul] at h
  have h2 := congrArg (fun x : ↥S_195 => x.val.2 0 1) h
  simp [e195, m195] at h2

attribute [dart_ring] R_195

end DartLean
