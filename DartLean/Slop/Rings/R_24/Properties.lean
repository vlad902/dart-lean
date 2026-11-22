module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_24.Opposite
public import DartLean.Slop.RingProperties.P_178.Def
import DartLean.Slop.Rings.R_24.Subsets
public import DartLean.RingProperties.P_36.Def
public import Mathlib.LinearAlgebra.Matrix.Block
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_84.Def
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-! # `R_24`: ring-property facts

Proofs of `P_m` facts about `R_24` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000024` is **not** symmetric (`PROP_000036`)

DART records `PROP_000036` as `false` for `RING_000024`, citing Marks, *Reversible and symmetric
rings*, J. Pure Appl. Algebra **174** (2002) 311–318 — the ring exists precisely to be reversible
but not symmetric.  The witness is the defining relation `xyz = 0` together with `xzy ≠ 0`.

`xzy ≠ 0` is the only thing that needs an argument, and it is *not* a consequence of the
presentation's shape: it says a specific word survives the quotient, which is normally read off a
normal form (`R = 𝔽₂⟨x,y,z⟩/I` is `13`-dimensional with basis `1`, the three letters, the six
`2`-letter words and `xzy, yxz, zyx`).  A **small specialization** replaces the normal form: send

* `x ↦ E₀₁`, `z ↦ E₁₂`, `y ↦ E₂₃`

into the upper-triangular matrices of `M₄(𝔽₂)`.  Every relation dies:

* `I = (SxS)² + (SyS)² + (SzS)²` needs `V·A·V = 0` for the image `A` of an arbitrary `s ∈ S`;
  the image of `S` consists of *upper triangular* matrices, and `E₀₁ A E₀₁ = A₁₀·E₀₁`,
  `E₂₃ A E₂₃ = A₃₂·E₂₃`, `E₁₂ A E₁₂ = A₂₁·E₁₂` all vanish there;
* the three cyclic relations `xyz, yzx, zxy` map to `E₀₁E₂₃E₁₂`, `E₂₃E₁₂E₀₁`, `E₁₂E₀₁E₂₃`, each
  `0` because consecutive indices do not match.

But `xzy ↦ E₀₁E₁₂E₂₃ = E₀₃ ≠ 0`. -/

namespace R_24

/-- The images of `x`, `y`, `z` in `M₄(𝔽₂)`: `E₀₁`, `E₂₃`, `E₁₂`. -/
def M4 : Fin 3 → Matrix (Fin 4) (Fin 4) (ZMod 2)
  | 0 => !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 1 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  | 2 => !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

theorem blockTriangular_M4 (i : Fin 3) :
    (M4 i).BlockTriangular (id : Fin 4 → Fin 4) := by
  fin_cases i <;> decide +kernel

/-- `𝔽₂⟨x,y,z⟩ → M₄(𝔽₂)`. -/
noncomputable def rep4Free : R_24Free →ₐ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  FreeAlgebra.lift (ZMod 2) M4

@[simp] theorem rep4Free_g (i : Fin 3) : rep4Free (R_24.g i) = M4 i := by
  simp [rep4Free, R_24.g, FreeAlgebra.lift_ι_apply]

/-- Everything in the image of `𝔽₂⟨x,y,z⟩` is upper triangular. -/
theorem blockTriangular_rep4Free (s : R_24Free) :
    (rep4Free s).BlockTriangular (id : Fin 4 → Fin 4) := by
  induction s using FreeAlgebra.induction with
  | grade0 r =>
      rw [AlgHom.commutes]
      exact Matrix.blockTriangular_algebraMap r
  | grade1 i =>
      change (rep4Free (R_24.g i)).BlockTriangular _
      rw [rep4Free_g]
      exact blockTriangular_M4 i
  | mul p q hp hq => rw [map_mul]; exact hp.mul hq
  | add p q hp hq => rw [map_add]; exact hp.add hq

/-- The `(SgᵢS)²` relations hold in the specialization: `E₀₁`, `E₂₃`, `E₁₂` each sandwich every
upper-triangular matrix to `0`. -/
theorem M4_mul_mul_M4 (i : Fin 3) {A : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (hA : A.BlockTriangular (id : Fin 4 → Fin 4)) : M4 i * A * M4 i = 0 := by
  have h10 : A 1 0 = 0 := hA (by decide)
  have h21 : A 2 1 = 0 := hA (by decide)
  have h32 : A 3 2 = 0 := hA (by decide)
  fin_cases i
  · change M4 0 * A * M4 0 = 0
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [M4, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_four, h10]
  · change M4 1 * A * M4 1 = 0
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [M4, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_four, h32]
  · change M4 2 * A * M4 2 = 0
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [M4, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_four, h21]

/-- The specialization `R_24 →ₐ[𝔽₂] M₄(𝔽₂)`. -/
noncomputable def rep4 : R_24 →ₐ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  RingQuot.liftAlgHom (ZMod 2) ⟨rep4Free, by
    rintro _ _ (⟨i, s⟩ | ⟨i⟩)
    · rw [map_mul, map_mul, rep4Free_g, map_zero]
      exact M4_mul_mul_M4 i (blockTriangular_rep4Free s)
    · rw [map_mul, map_mul, rep4Free_g, rep4Free_g, rep4Free_g, map_zero]
      fin_cases i <;> decide +kernel⟩

@[simp] theorem rep4_mk (s : R_24Free) : rep4 (mk s) = rep4Free s := by
  rw [rep4, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem rep4_gen (i : Fin 3) : rep4 (gen i) = M4 i := by rw [gen, rep4_mk, rep4Free_g]

/-- **`xzy ≠ 0` in `RING_000024`**: it maps to `E₀₁E₁₂E₂₃ = E₀₃ ≠ 0` in `M₄(𝔽₂)`. -/
theorem gen_xzy_ne_zero : gen 0 * gen 2 * gen 1 ≠ 0 := by
  intro h
  have hM : M4 0 * M4 2 * M4 1 = 0 := by
    rw [← rep4_gen, ← rep4_gen, ← rep4_gen, ← map_mul, ← map_mul, h, map_zero]
  revert hM
  decide +kernel

end R_24

/-- DART records `PROP_000036` (symmetric) as **false** for `RING_000024`: `xyz = 0` is a defining
relation, but `xzy ≠ 0` (the `M₄(𝔽₂)` specialization above). -/
@[dart_ring_property]
theorem not_P_36_R_24 : ¬ P_36 R_24 := by
  dsimp [P_36]
  intro h
  refine R_24.gen_xzy_ne_zero (h (R_24.gen 0) (R_24.gen 1) (R_24.gen 2) ?_)
  simpa using R_24.gen_cyc 0

end

section

/-- `R_24` is finite: it is spanned over `𝔽₂` by the products of at most three generators. -/
@[dart_ring_property]
theorem P_43_R_24 : P_43 R_24 := inferInstanceAs (Finite R_24)

end

section

/-- `R_24` is Artinian on the left, being a finite ring. -/
@[dart_ring_property]
theorem P_63_left_R_24 : P_63.left R_24 := by
  dsimp [P_63, RingProperty.left]
  have h : Finite R_24 := inferInstance
  exact isArtinian_of_finite

/-- `R_24` is Artinian on the right, being a finite ring. -/
@[dart_ring_property]
theorem P_63_right_R_24 : P_63.right R_24 := by
  dsimp [P_63, RingProperty.right]
  have hop : Finite R_24ᵐᵒᵖ := Finite.of_equiv _ (MulOpposite.opEquiv (α := R_24))
  exact isArtinian_of_finite

end

section

/-! ### `RING_000024` is **not left (nor right) duo** (`PROP_000084`): the left ideal `R·x` is not a
right ideal, since `x·z ∉ R·x`.

DART records this as *"as given in source"* (Marks, *Reversible and symmetric rings*).  Here it is
certified by the representation `x ↦ E₀₁, y ↦ 0, z ↦ E₁₂` of `M₃(𝔽₂)`: `xz ↦ E₀₂`, while
`M · E₀₁` has zero `(0,2)` entry for **every** matrix `M`.  The right half follows from
`R_24 ≃+* R_24ᵐᵒᵖ`.

Contrast with `RING_000025 = 𝔽₂[Q₈]` (Marks's Example 7, pp. 316–317), which *is* left and right
duo.  Symmetry is **not** what separates the two: both rings are reversible and *neither* is
symmetric — that is exactly Marks's point, "we now show that even for duo rings, reversible does
not imply symmetric" (p. 316).  What `R_25` has and `R_24` lacks is being a group ring: for `kG`
with `k` commutative and `G` finite, one-sided duo implies `(SI)` (DART's `PROP_000032`), hence
reversibility by Marks's Proposition 6 (p. 316), and left duo is equivalent to right duo via the
involution `g ↦ g⁻¹`.  Reversible never implies duo in general, and `R_24` — Marks's Example 5,
p. 315, "reversible though not symmetric, and clearly not left or right duo" — is the witness.

Reference: Greg Marks, *Reversible and symmetric rings*, Journal of Pure and Applied Algebra,
volume 174, number 3, 2002, pages 311–318. -/

/-- `PROP_000084` (duo) fails for `RING_000024` on the left. -/
@[dart_ring_property]
theorem not_P_84_left_R_24 : ¬ P_84.left R_24 := by
  intro h
  have hts := h (Ideal.span ({R_24.gen 0} : Set R_24))
  have hx : R_24.gen 0 ∈ Ideal.span ({R_24.gen 0} : Set R_24) := Ideal.subset_span rfl
  have hmem : R_24.gen 0 * R_24.gen 2 ∈ Ideal.span ({R_24.gen 0} : Set R_24) :=
    hts.mul_mem_of_left _ hx
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  exact R_24.xz_ne_mul_gen_zero r (by rw [← hr, smul_eq_mul])

/-- `PROP_000084` (duo) fails for `RING_000024` on the right. -/
@[dart_ring_property]
theorem not_P_84_right_R_24 : ¬ P_84.right R_24 := R_24_not_right_of_not_left not_P_84_left_R_24

end

section

namespace R_24

/-- The involution of `R_24` induced by `R_24_opRingEquiv`: `x ↦ x`, `y ↔ z`, reversing words. -/
noncomputable def star' (a : R_24) : R_24 := (opAlgHom a).unop

theorem star'_mul (a b : R_24) : star' (a * b) = star' b * star' a := by
  simp only [star', map_mul]
  rfl

theorem star'_add (a b : R_24) : star' (a + b) = star' a + star' b := by
  simp only [star', map_add]
  rfl

theorem star'_gen (i : Fin 3) : star' (gen i) = gen (swapYZ i) := by
  simp [star']

theorem star'_algebraMap (r : ZMod 2) : star' (algebraMap (ZMod 2) R_24 r) =
    algebraMap (ZMod 2) R_24 r := by
  simp only [star', AlgHom.commutes]
  rfl

theorem star'_star' (a : R_24) : star' (star' a) = a := by
  obtain ⟨s, rfl⟩ := mk_surjective a
  refine FreeAlgebra.induction (ZMod 2) (Fin 3)
    (motive := fun s => star' (star' (mk s)) = mk s) ?_ ?_ ?_ ?_ s
  · intro r
    rw [AlgHom.commutes, star'_algebraMap, star'_algebraMap]
  · intro i
    change star' (star' (gen i)) = gen i
    rw [star'_gen, star'_gen, swapYZ_swapYZ]
  · intro p q hp hq
    rw [map_mul, star'_mul, star'_mul, hp, hq]
  · intro p q hp hq
    rw [map_add, star'_add, star'_add, hp, hq]

end R_24

/-- **`RING_000024` is involutive** (`PROP_000163`): the anti-automorphism
`x ↦ x, y ↔ z` (reversing words) is an involution. -/
@[dart_ring_property]
theorem P_163_R_24 : P_163 R_24 :=
  ⟨{ star := R_24.star'
     star_involutive := R_24.star'_star'
     star_mul := R_24.star'_mul
     star_add := R_24.star'_add }⟩

end

section

namespace R_24

/-! ### `RING_000024` is not subdirectly irreducible (`PROP_000178`)

`𝔽₂·xy` and `𝔽₂·yz` are two-sided ideals (every letter multiplies `xy`, `yz` to `0` on both
sides), and they meet in `0` since `xy`, `yz` are distinct basis words. -/

/-- If every generator annihilates `t` on both sides, then `r t = t r = aug(r) t`. -/
theorem mul_eq_aug_smul_p178 {t : R_24} (hl : ∀ i, gen i * t = 0) (hr : ∀ i, t * gen i = 0)
    (r : R_24) : r * t = aug r • t ∧ t * r = aug r • t := by
  obtain ⟨s, rfl⟩ := mk_surjective r
  refine FreeAlgebra.induction (ZMod 2) (Fin 3)
    (motive := fun s => mk s * t = aug (mk s) • t ∧ t * mk s = aug (mk s) • t) ?_ ?_ ?_ ?_ s
  · intro c
    rw [AlgHom.commutes, AlgHom.commutes]
    simp [Algebra.smul_def, Algebra.commutes]
  · intro i
    change gen i * t = aug (gen i) • t ∧ t * gen i = aug (gen i) • t
    rw [aug_gen, zero_smul]
    exact ⟨hl i, hr i⟩
  · intro p q hp hq
    rw [map_mul, map_mul]
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, hq.1, mul_smul_comm, hp.1, smul_smul, mul_comm]
    · rw [← mul_assoc, hp.2, smul_mul_assoc, hq.2, smul_smul]
  · intro p q hp hq
    rw [map_add, map_add, add_mul, mul_add, hp.1, hq.1, hp.2, hq.2, add_smul]
    exact ⟨rfl, rfl⟩

/-- The two-sided ideal `𝔽₂ · t` for a `t` killed by all generators on both sides. -/
def lineIdeal (t : R_24) (hl : ∀ i, gen i * t = 0) (hr : ∀ i, t * gen i = 0) :
    TwoSidedIdeal R_24 :=
  TwoSidedIdeal.mk' {z | ∃ c : ZMod 2, z = c • t} ⟨0, by simp⟩
    (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (add_smul _ _ _).symm⟩)
    (by rintro _ ⟨a, rfl⟩; exact ⟨-a, (neg_smul _ _).symm⟩)
    (by
      rintro x _ ⟨a, rfl⟩
      exact ⟨aug x * a, by rw [mul_smul_comm, (mul_eq_aug_smul_p178 hl hr x).1, smul_smul, mul_comm]⟩)
    (by
      rintro _ y ⟨a, rfl⟩
      exact ⟨a * aug y, by rw [smul_mul_assoc, (mul_eq_aug_smul_p178 hl hr y).2, smul_smul]⟩)

theorem mem_lineIdeal {t : R_24} {hl hr} {z : R_24} :
    z ∈ lineIdeal t hl hr ↔ ∃ c : ZMod 2, z = c • t :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem xy_ne_yz : gen 0 * gen 1 ≠ gen 1 * gen 2 := by
  intro h
  have : lc (Pi.single 4 1) = lc (Pi.single 6 1) := by
    rw [lc_single, lc_single]
    simpa [mono] using h
  have := congrFun (lc_injective this) 4
  simp at this

theorem xy_kills_right (i : Fin 3) : (gen 0 * gen 1) * gen i = 0 := by
  fin_cases i
  · simpa using gen_mul_mul_gen 0 (gen 1)
  · simp [mul_assoc, gen_sq]
  · simpa using xyz_eq_zero

theorem yz_kills_right (i : Fin 3) : (gen 1 * gen 2) * gen i = 0 := by
  fin_cases i
  · simpa using yzx_eq_zero
  · simpa using gen_mul_mul_gen 1 (gen 2)
  · simp [mul_assoc, gen_sq]

end R_24

/-- **`RING_000024` is not subdirectly irreducible** (`PROP_000178`): a monolith would lie in both
`𝔽₂ xy` and `𝔽₂ yz`, which intersect trivially. -/
@[dart_ring_property]
theorem not_P_178_R_24 : ¬ P_178 R_24 := by
  rintro ⟨I, hI, hmin⟩
  let A := R_24.lineIdeal _ DartLean.R_24.gen_mul_xy R_24.xy_kills_right
  let B := R_24.lineIdeal _ DartLean.R_24.gen_mul_yz R_24.yz_kills_right
  have hA : A ≠ ⊥ := by
    intro h0
    have : R_24.gen 0 * R_24.gen 1 ∈ A := R_24.mem_lineIdeal.mpr ⟨1, by simp⟩
    rw [h0, TwoSidedIdeal.mem_bot] at this
    exact R_24.xy_ne_zero this
  have hB : B ≠ ⊥ := by
    intro h0
    have : R_24.gen 1 * R_24.gen 2 ∈ B := R_24.mem_lineIdeal.mpr ⟨1, by simp⟩
    rw [h0, TwoSidedIdeal.mem_bot] at this
    exact R_24.yz_ne_zero this
  obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI (by
      apply le_antisymm _ bot_le
      intro z hz
      rw [TwoSidedIdeal.mem_bot]; exact hcon z hz)
  obtain ⟨c, hc⟩ := R_24.mem_lineIdeal.mp (hmin A hA hzI)
  obtain ⟨d, hd⟩ := R_24.mem_lineIdeal.mp (hmin B hB hzI)
  have hc1 : c = 1 := by
    rcases (by decide : ∀ e : ZMod 2, e = 0 ∨ e = 1) c with h | h
    · exact absurd (by rw [hc, h, zero_smul]) hz0
    · exact h
  have hd1 : d = 1 := by
    rcases (by decide : ∀ e : ZMod 2, e = 0 ∨ e = 1) d with h | h
    · exact absurd (by rw [hd, h, zero_smul]) hz0
    · exact h
  rw [hc1, one_smul] at hc
  rw [hd1, one_smul] at hd
  exact R_24.xy_ne_yz (hc.symm.trans hd)

end

end DartLean
