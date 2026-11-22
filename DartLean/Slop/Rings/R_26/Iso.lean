module

public import DartLean.Slop.Rings.R_26.Def
public import DartLean.Slop.Rings.R_30.Def

@[expose] public section

namespace DartLean

/-! # `RING_000026 ≅ RING_000030`

The Dorroh extension `R_26 = D(ℤ, F₂[S])` (`S = {a, b}` the left-zero semigroup) is isomorphic to
the triangular ring `R_30 = [[ℤ, F₂], [0, F₂]]`.  With the idempotent
`e = (0, a)` one has `eRe = F₂`, `eR(1 - e) = 0`, `(1 - e)Re = {0, a + b}` and
`(1 - e)R(1 - e) ≅ ℤ`; the Peirce matrix form gives the isomorphism.  Concretely, writing
`ε` for the augmentation of `T = F₂[S]` and `χ t` for the `b`-coefficient of `t`,
`(n, t) ↦ [[n, χ t], [0, n mod 2 + ε t]]`:
`1 ↦ 1`, `a ↦ E₂₂`, `a + b ↦ E₁₂`, `b ↦ E₂₂ + E₁₂`.
-/

namespace R_26

/-- The forward map `R_26 → R_30`, `(n, t) ↦ [[n, χ t], [0, n mod 2 + ε t]]`. -/
noncomputable def toR30Fun (x : R_26) : R_30 :=
  R_30.mk (x : Unitization ℤ R_26T).fst
    (((x : Unitization ℤ R_26T).fst : ZMod 2) + R_26T.eps (x : Unitization ℤ R_26T).snd)
    (R_26T.coeffHom R_26S.b (x : Unitization ℤ R_26T).snd)

private theorem zsmul_zmod (n : ℤ) (q : ZMod 2) : n • q = (n : ZMod 2) * q := zsmul_eq_mul _ _

private theorem coeffHom_b_mul (t u : R_26T) :
    R_26T.coeffHom R_26S.b (t * u) = R_26T.coeffHom R_26S.b t * R_26T.eps u := by
  rw [R_26T.mul_eq, map_add, R_26T.coeffHom_single, R_26T.coeffHom_single]
  simp

/-- The ring homomorphism `R_26 →+* R_30`. -/
noncomputable def toR30 : R_26 →+* R_30 where
  toFun := toR30Fun
  map_one' := by
    rw [← R_30.mk_one, toR30Fun, R_30.mk_eq_mk_iff]
    refine ⟨rfl, ?_, ?_⟩ <;> simp [Unitization.fst_one, Unitization.snd_one]
  map_mul' x y := by
    simp only [toR30Fun, R_30.mk_mul_mk, R_30.mk_eq_mk_iff]
    refine ⟨Unitization.fst_mul _ _, ?_, ?_⟩
    · rw [Unitization.fst_mul, Unitization.snd_mul, map_add, map_add, map_zsmul, map_zsmul,
        R_26T.eps_mul, zsmul_zmod, zsmul_zmod]
      push_cast
      ring
    · rw [Unitization.snd_mul, map_add, map_add, map_zsmul, map_zsmul, coeffHom_b_mul,
        zsmul_zmod, zsmul_zmod]
      ring
  map_zero' := by
    rw [← R_30.mk_zero, toR30Fun, R_30.mk_eq_mk_iff]
    refine ⟨rfl, ?_, ?_⟩ <;> simp
  map_add' x y := by
    have h1 : ((x + y : R_26) : Unitization ℤ R_26T).fst
        = (x : Unitization ℤ R_26T).fst + (y : Unitization ℤ R_26T).fst := Unitization.fst_add _ _
    have h2 : ((x + y : R_26) : Unitization ℤ R_26T).snd
        = (x : Unitization ℤ R_26T).snd + (y : Unitization ℤ R_26T).snd := Unitization.snd_add _ _
    simp only [toR30Fun, R_30.mk_add_mk, R_30.mk_eq_mk_iff, h1, h2, map_add]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | (push_cast; ring)

theorem toR30_apply (x : R_26) :
    toR30 x = R_30.mk (x : Unitization ℤ R_26T).fst
      (((x : Unitization ℤ R_26T).fst : ZMod 2) + R_26T.eps (x : Unitization ℤ R_26T).snd)
      (R_26T.coeffHom R_26S.b (x : Unitization ℤ R_26T).snd) := rfl

theorem toR30_injective : Function.Injective toR30 := by
  intro x y h
  rw [toR30_apply, toR30_apply, R_30.mk_eq_mk_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have he : R_26T.eps (x : Unitization ℤ R_26T).snd = R_26T.eps (y : Unitization ℤ R_26T).snd := by
    rw [h1] at h2
    exact add_left_cancel h2
  have hsnd : (x : Unitization ℤ R_26T).snd = (y : Unitization ℤ R_26T).snd := by
    rw [R_26T.eq_single_add_single (x : Unitization ℤ R_26T).snd,
      R_26T.eq_single_add_single (y : Unitization ℤ R_26T).snd]
    have h3' : (x : Unitization ℤ R_26T).snd.coeff R_26S.b
        = (y : Unitization ℤ R_26T).snd.coeff R_26S.b := h3
    have ha : (x : Unitization ℤ R_26T).snd.coeff R_26S.a
        = (y : Unitization ℤ R_26T).snd.coeff R_26S.a := by
      have := he
      rw [R_26T.eps_apply, R_26T.eps_apply] at this
      simp only [R_26T.coeffHom_apply] at this
      rw [h3'] at this
      exact add_right_cancel this
    rw [ha, h3']
  exact Unitization.ext h1 hsnd

/-- A preimage of `[[a, n], [0, b]]`: `(a, (b - a - n)·a + n·b)`. -/
noncomputable def ofR30Fun (a : ℤ) (b n : ZMod 2) : R_26 :=
  (Unitization.inl a + Unitization.inr
    (MonoidAlgebra.single R_26S.a (b - (a : ZMod 2) - n) + MonoidAlgebra.single R_26S.b n) :
    Unitization ℤ R_26T)

theorem toR30_ofR30Fun (a : ℤ) (b n : ZMod 2) : toR30 (ofR30Fun a b n) = R_30.mk a b n := by
  rw [toR30_apply, R_30.mk_eq_mk_iff, ofR30Fun]
  simp only [Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
    Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add, map_add,
    R_26T.eps_single, R_26T.coeffHom_single]
  refine ⟨?_, ?_, ?_⟩ <;> simp [R_26S.a_ne_b]

theorem toR30_surjective : Function.Surjective toR30 := by
  intro p
  obtain ⟨a, b, n, rfl⟩ := R_30.exists_mk p
  exact ⟨_, toR30_ofR30Fun a b n⟩

end R_26

/-- **`RING_000026 ≅ RING_000030`**: the Dorroh extension
`D(ℤ, F₂[{a, b}])` is the triangular ring `[[ℤ, F₂], [0, F₂]]`. -/
noncomputable def R_26_ringEquiv_R_30 : R_26 ≃+* R_30 :=
  RingEquiv.ofBijective R_26.toR30 ⟨R_26.toR30_injective, R_26.toR30_surjective⟩

theorem R_26_ringEquiv_R_30_apply (x : R_26) : R_26_ringEquiv_R_30 x = R_26.toR30 x := rfl

theorem R_26_ringEquiv_R_30_a : R_26_ringEquiv_R_30 R_26.a = R_30.mk 0 1 0 := by
  rw [R_26_ringEquiv_R_30_apply, R_26.toR30_apply, R_30.mk_eq_mk_iff]
  simp [R_26T.a]

theorem R_26_ringEquiv_R_30_b : R_26_ringEquiv_R_30 R_26.b = R_30.mk 0 1 1 := by
  rw [R_26_ringEquiv_R_30_apply, R_26.toR30_apply, R_30.mk_eq_mk_iff]
  simp [R_26T.b]

theorem R_26_ringEquiv_R_30_symm_mk (a : ℤ) (b n : ZMod 2) :
    R_26_ringEquiv_R_30.symm (R_30.mk a b n) = R_26.ofR30Fun a b n := by
  rw [RingEquiv.symm_apply_eq, R_26_ringEquiv_R_30_apply, R_26.toR30_ofR30Fun]

end DartLean
