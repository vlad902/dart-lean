module

public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_23.Def
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-! # `𝔽₂[x, y]/(x², y²)` is subdirectly irreducible, its quotient `R_23` is not

`KB := 𝔽₂[x, y]/(x², y²)` (the group algebra `𝔽₂[C₂ × C₂]`), realized as the subring of `M₄(𝔽₂)`
given by its regular representation on the basis `1, x, y, xy`. Every nonzero element has a
multiple equal to `xy`, so `(xy)` is the monolith (`P_178_KB`). Killing `xy` gives
`𝔽₂[x, y]/(x, y)² = R_23` (`imageOf_R_23_KB`), which is not subdirectly irreducible. -/

namespace DartLean

namespace R_23

/-- Multiplication by `a + b x + c y + d xy` on the basis `1, x, y, xy`. -/
def mat (a b c d : ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![a, 0, 0, 0; b, a, 0, 0; c, 0, a, 0; d, c, b, a]

theorem mat_mul (a b c d a' b' c' d' : ZMod 2) :
    mat a b c d * mat a' b' c' d' =
      mat (a * a') (a * b' + b * a') (a * c' + c * a') (a * d' + b * c' + c * b' + d * a') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `𝔽₂[x, y]/(x², y²)` inside `M₄(𝔽₂)`. -/
def KB : Subring (Matrix (Fin 4) (Fin 4) (ZMod 2)) where
  carrier := Set.range fun t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 => mat t.1 t.2.1 t.2.2.1 t.2.2.2
  mul_mem' := by
    rintro _ _ ⟨⟨a, b, c, d⟩, rfl⟩ ⟨⟨a', b', c', d'⟩, rfl⟩
    exact ⟨(a * a', a * b' + b * a', a * c' + c * a', a * d' + b * c' + c * b' + d * a'),
      (mat_mul a b c d a' b' c' d').symm⟩
  one_mem' := ⟨(1, 0, 0, 0), by ext i j; fin_cases i <;> fin_cases j <;> simp [mat]⟩
  add_mem' := by
    rintro _ _ ⟨⟨a, b, c, d⟩, rfl⟩ ⟨⟨a', b', c', d'⟩, rfl⟩
    exact ⟨(a + a', b + b', c + c', d + d'), by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mat]⟩
  zero_mem' := ⟨(0, 0, 0, 0), by ext i j; fin_cases i <;> fin_cases j <;> simp [mat]⟩
  neg_mem' := by
    rintro _ ⟨⟨a, b, c, d⟩, rfl⟩
    exact ⟨(-a, -b, -c, -d), by ext i j; fin_cases i <;> fin_cases j <;> simp [mat]⟩

namespace KB

def mk (a b c d : ZMod 2) : KB := ⟨mat a b c d, ⟨(a, b, c, d), rfl⟩⟩

@[simp] theorem val_mk (a b c d : ZMod 2) : (mk a b c d).val = mat a b c d := rfl

theorem exists_eq_mk (x : KB) : ∃ a b c d, x = mk a b c d := by
  obtain ⟨⟨a, b, c, d⟩, h⟩ := x.property
  exact ⟨a, b, c, d, Subtype.ext h.symm⟩

theorem mk_mul (a b c d a' b' c' d' : ZMod 2) :
    mk a b c d * mk a' b' c' d' =
      mk (a * a') (a * b' + b * a') (a * c' + c * a') (a * d' + b * c' + c * b' + d * a') :=
  Subtype.ext (mat_mul a b c d a' b' c' d')

theorem mk_eq_mk {a b c d a' b' c' d' : ZMod 2} :
    mk a b c d = mk a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [val_mk, mat] using congrFun (congrFun h' 0) 0
    · simpa [val_mk, mat] using congrFun (congrFun h' 1) 0
    · simpa [val_mk, mat] using congrFun (congrFun h' 2) 0
    · simpa [val_mk, mat] using congrFun (congrFun h' 3) 0
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem zero_eq_mk : (0 : KB) = mk 0 0 0 0 :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [val_mk, mat])

theorem one_eq_mk : (1 : KB) = mk 1 0 0 0 :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [val_mk, mat])

theorem add_mk (a b c d a' b' c' d' : ZMod 2) :
    mk a b c d + mk a' b' c' d' = mk (a + a') (b + b') (c + c') (d + d') :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [val_mk, mat])

/-- The socle generator `xy`. -/
def s : KB := mk 0 0 0 1

theorem s_ne_zero : s ≠ 0 := by
  rw [s, zero_eq_mk, Ne, mk_eq_mk]; decide

theorem exists_mul_eq_s (x : KB) (hx : x ≠ 0) : ∃ m : KB, m * x = s := by
  obtain ⟨a, b, c, d, rfl⟩ := exists_eq_mk x
  rw [zero_eq_mk, Ne, mk_eq_mk] at hx
  have key : ∀ a b c d : ZMod 2, ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) →
      ∃ a' b' c' d' : ZMod 2, a' * a = 0 ∧ a' * b + b' * a = 0 ∧ a' * c + c' * a = 0 ∧
        a' * d + b' * c + c' * b + d' * a = 1 := by decide
  obtain ⟨a', b', c', d', h⟩ := key a b c d hx
  exact ⟨mk a' b' c' d', by rw [mk_mul, s, mk_eq_mk]; exact h⟩

end KB

/-- `𝔽₂[x, y]/(x², y²)` is subdirectly irreducible, with monolith `(xy)`. -/
theorem P_178_KB : P_178 KB := by
  refine ⟨TwoSidedIdeal.span {KB.s}, fun h => KB.s_ne_zero ?_, fun J hJ => ?_⟩
  · have : KB.s ∈ TwoSidedIdeal.span ({KB.s} : Set KB) := TwoSidedIdeal.subset_span rfl
    rw [h] at this
    exact this
  · rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff]
    obtain ⟨x, hxJ, hx0⟩ : ∃ x ∈ J, x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hJ (eq_bot_iff.mpr fun x hx => hc x hx)
    obtain ⟨m, hm⟩ := KB.exists_mul_eq_s x hx0
    rw [← hm]
    exact J.mul_mem_left m x hxJ

theorem mat_00 (a b c d : ZMod 2) : mat a b c d 0 0 = a := by simp [mat]
theorem mat_10 (a b c d : ZMod 2) : mat a b c d 1 0 = b := by simp [mat]
theorem mat_20 (a b c d : ZMod 2) : mat a b c d 2 0 = c := by simp [mat]

/-- `a + bx + cy + dxy ↦ (a, (b, c))`. -/
def toTfun (z : KB) : T23sub :=
  TrivSqZeroExt.inl (z.val 0 0) + TrivSqZeroExt.inr (z.val 1 0, z.val 2 0)

theorem toTfun_mk (a b c d : ZMod 2) :
    toTfun (KB.mk a b c d) = TrivSqZeroExt.inl a + TrivSqZeroExt.inr (b, c) := by
  rw [toTfun, KB.val_mk, mat_00, mat_10, mat_20]

/-- The quotient map `KB → 𝔽₂ ⋉ 𝔽₂²` (killing `xy`). -/
def toT : KB →+* T23sub where
  toFun := toTfun
  map_one' := by
    rw [KB.one_eq_mk, toTfun_mk]; ext <;> simp
  map_mul' x y := by
    obtain ⟨a, b, c, d, rfl⟩ := KB.exists_eq_mk x
    obtain ⟨a', b', c', d', rfl⟩ := KB.exists_eq_mk y
    rw [KB.mk_mul, toTfun_mk, toTfun_mk, toTfun_mk]
    ext <;> simp
  map_zero' := by
    rw [KB.zero_eq_mk, toTfun_mk]; ext <;> simp
  map_add' x y := by
    obtain ⟨a, b, c, d, rfl⟩ := KB.exists_eq_mk x
    obtain ⟨a', b', c', d', rfl⟩ := KB.exists_eq_mk y
    rw [KB.add_mk, toTfun_mk, toTfun_mk, toTfun_mk]
    ext <;> simp

theorem toT_surjective : Function.Surjective toT := by
  intro t
  refine ⟨KB.mk t.fst t.snd.1 t.snd.2 0, ?_⟩
  change toTfun _ = _
  rw [toTfun_mk]
  ext <;> simp

theorem toT_23_bijective : Function.Bijective toT_23 := by
  constructor
  · intro z w h
    obtain ⟨a, b, c, rfl⟩ := R_23_exists_repr z
    obtain ⟨a', b', c', rfl⟩ := R_23_exists_repr w
    rw [toT_23_repr, toT_23_repr] at h
    have h1 := congrArg TrivSqZeroExt.fst h
    have h2 := congrArg (fun t : T23sub => t.snd.1) h
    have h3 := congrArg (fun t : T23sub => t.snd.2) h
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero,
      zero_add] at h1 h2 h3
    rw [h1, h2, h3]
  · intro t
    exact ⟨π_23 (MvPolynomial.C t.fst + MvPolynomial.C t.snd.1 * MvPolynomial.X 0 +
      MvPolynomial.C t.snd.2 * MvPolynomial.X 1), by rw [toT_23_repr]; ext <;> simp⟩

/-- `R_23` is the quotient of `KB` by its monolith. -/
theorem imageOf_R_23_KB : ImageOf R_23 KB :=
  ⟨((RingEquiv.ofBijective toT_23 toT_23_bijective).symm : T23sub →+* R_23).comp toT,
    (RingEquiv.ofBijective toT_23 toT_23_bijective).symm.surjective.comp toT_surjective⟩

end R_23

end DartLean
