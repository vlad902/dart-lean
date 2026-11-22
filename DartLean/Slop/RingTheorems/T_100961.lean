module

public import DartLean.Slop.Regular.CamilloKhurana

@[expose] public section

namespace DartLean

/-! # `T_100961` — exchange ∧ stable range 1 ⟹ clean

This answers positively the question of G. Călugăreanu and H. F. Pop, *On stable range one
matrices*, Bull. Math. Soc. Sci. Math. Roumanie **65 (113)** (2022), §4: "If an exchange ring `R`
has stable range one, is `R` necessarily a clean ring?". No printed proof is known; the proof below is this project's own. It is elementary Peirce arithmetic.

We prove the **element form**: in a ring of stable range 1 every exchange element is clean
(`ExchangeStableRangeClean.isClean_of_left_exchange`, and `isClean_of_exchange_elem` for DaRT's
right-handed spelling of an exchange element). Nontriviality is not used.

**Proof.** Stable range 1 (`P_27`, DaRT's form `x a + b = 1 ⟹ a + y b ∈ U(R)`) passes to every
corner `eRe` (`CamilloKhurana.exists_isUnit_corner_of_isStableRange1`). Exchange is used in its
*left* form (Nicholson's theorem, `P47.left_exchange_of_right`): for `x` there is an idempotent
`e ∈ Rx` with `f := 1 - e ∈ R(1 - x)`.

1. *Peirce criterion* (`isClean_of_peirce_criterion`). If `E` is idempotent, `F = 1 - E`,
   `E(1-x)E` is a unit of `ERE` and `F = (Fs) x F` for some `s`, then `x` is clean. Indeed
   `(FsF)(FxF) + (FsE)(ExF) = F` is unimodular in `FRF`, so sr1 of `FRF` gives `z ∈ FRF` with
   `σ := FxF + z(FsE)(ExF)` a unit of `FRF`. Put `α := E(x-1)E` and
   `p := E + FxE + z(FsE)α`, an idempotent. Then
   `x - p = (1 - z(FsE)) (α + ExF + σ)`: the first factor is unipotent and the second is
   block upper triangular with unit diagonal blocks.
2. *Main step* (`isClean_of_left_exchange`). Let `e = r x`, `f = s(1 - x) = 1 - e`. Then
   `(fsf)(f(1-x)f) + f(-sex)f = f` is unimodular in `fRf`; sr1 of `fRf` gives `y ∈ fRf` with
   `f(1-x)f - (fyf)(fsexf)` a unit of `fRf`. Put `n := fyfse ∈ fRe` (so `n² = 0`) and conjugate:
   `x' := (1+n) x (1-n)`. Then `f(1 - x')f = f(1-x)f - n x f` is a unit of `fRf`, and
   `e = (er(1-n)) x' e`. Step 1 with `E := f` (corner `C = eRe`) shows `x'` clean, hence so is
   its conjugate `x`.
-/

namespace ExchangeStableRangeClean

variable {R : Type*} [Ring R]

/-- A complementary pair of orthogonal idempotents `e + f = 1`. -/
structure Peirce (e f : R) : Prop where
  ee : e * e = e
  ff : f * f = f
  ef : e * f = 0
  fe : f * e = 0
  sum : e + f = 1

namespace Peirce

variable {e f : R}

theorem of_idem (he : e * e = e) : Peirce e (1 - e) where
  ee := he
  ff := by
    calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
      _ = 1 - e := by rw [he]; noncomm_ring
  ef := by
    calc e * (1 - e) = e - e * e := by noncomm_ring
      _ = 0 := by rw [he]; noncomm_ring
  fe := by
    calc (1 - e) * e = e - e * e := by noncomm_ring
      _ = 0 := by rw [he]; noncomm_ring
  sum := by noncomm_ring

theorem symm (P : Peirce e f) : Peirce f e := ⟨P.ff, P.ee, P.fe, P.ef, by rw [add_comm, P.sum]⟩

theorem ee' (P : Peirce e f) (t : R) : e * (e * t) = e * t := by rw [← mul_assoc, P.ee]
theorem ff' (P : Peirce e f) (t : R) : f * (f * t) = f * t := by rw [← mul_assoc, P.ff]
theorem ef' (P : Peirce e f) (t : R) : e * (f * t) = 0 := by rw [← mul_assoc, P.ef, zero_mul]
theorem fe' (P : Peirce e f) (t : R) : f * (e * t) = 0 := by rw [← mul_assoc, P.fe, zero_mul]

/-- Every element is the sum of its four Peirce components. -/
theorem decomp (P : Peirce e f) (x : R) : x = e * x * e + e * x * f + f * x * e + f * x * f := by
  calc x = (e + f) * x * (e + f) := by rw [P.sum, one_mul, mul_one]
    _ = _ := by noncomm_ring

end Peirce

/-- Normalize a product of Peirce-sandwiched terms: right-associate, then cancel with the
idempotent relations of the pair `P`. -/
local macro "peirce " P:term : tactic =>
  `(tactic| simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_assoc,
    mul_one, one_mul, mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero, zero_sub,
    Peirce.ee $P, Peirce.ff $P, Peirce.ef $P, Peirce.fe $P,
    Peirce.ee' $P, Peirce.ff' $P, Peirce.ef' $P, Peirce.fe' $P])

variable {e f : R}

/-- A unit of the corner `eRe`, spelled `IsUnit (e c e + f)`, has a corner inverse. -/
theorem corner_inv (P : Peirce e f) {c : R} (hu : IsUnit (e * c * e + f)) :
    ∃ v : R, (e * c * e) * (e * v * e) = e ∧ (e * v * e) * (e * c * e) = e := by
  obtain ⟨U, hU⟩ := hu
  have h1 : (e * c * e + f) * ↑U⁻¹ = 1 := by rw [← hU]; exact U.mul_inv
  have h2 : (↑U⁻¹ : R) * (e * c * e + f) = 1 := by rw [← hU]; exact U.inv_mul
  set w : R := ↑U⁻¹
  have huf : (e * c * e + f) * f = f := by peirce P
  have hfu : f * (e * c * e + f) = f := by peirce P
  have hwf : w * f = f := by
    calc w * f = w * ((e * c * e + f) * f) := by rw [huf]
      _ = f := by rw [← mul_assoc, h2, one_mul]
  have hfw : f * w = f := by
    calc f * w = (f * (e * c * e + f)) * w := by rw [hfu]
      _ = f := by rw [mul_assoc, h1, mul_one]
  refine ⟨w, ?_, ?_⟩
  · calc (e * c * e) * (e * w * e) = ((e * c * e + f) * w - f * w) * e := by peirce P; abel
      _ = e := by rw [h1, hfw, ← P.sum]; peirce P
  · calc (e * w * e) * (e * c * e) = e * (w * (e * c * e + f) - w * f) := by peirce P; abel
      _ = e := by rw [h2, hwf, ← P.sum]; peirce P

/-- Block upper triangular elements with unit diagonal blocks are units. -/
theorem isUnit_upper (P : Peirce e f) {a b c : R} (ha : IsUnit (e * a * e + f))
    (hc : IsUnit (f * c * f + e)) : IsUnit (e * a * e + e * b * f + f * c * f) := by
  obtain ⟨v, -, hv1⟩ := corner_inv P.symm hc
  have hfac : e * a * e + e * b * f + f * c * f
      = (1 + (e * b * f) * (f * v * f)) * ((e * a * e + f) * (f * c * f + e)) := by
    have hv1' : f * (v * (f * (c * f))) = f := by simpa only [mul_assoc, P.ff'] using hv1
    have hv1'' : e * (b * (f * (v * (f * (c * f))))) = e * (b * f) := by rw [hv1']
    peirce P
    rw [hv1'']
    abel
  rw [hfac]
  refine IsUnit.mul ?_ (ha.mul hc)
  have hsq : ((e * b * f) * (f * v * f)) * ((e * b * f) * (f * v * f)) = 0 := by peirce P
  have hnil : IsNilpotent (-((e * b * f) * (f * v * f))) :=
    ⟨2, by rw [pow_two, neg_mul_neg, hsq]⟩
  simpa using hnil.isUnit_one_sub

/-- Stable range 1 of the corner `eRe`, with sandwiched arguments and a sandwiched witness. -/
theorem corner_sr1 (h : IsStableRange1 R) (P : Peirce e f) {a b x : R}
    (hx : (e * x * e) * (e * a * e) + e * b * e = e) :
    ∃ y : R, IsUnit (e * a * e + (e * y * e) * (e * b * e) + f) := by
  have hf : f = 1 - e := by rw [← P.sum]; abel
  obtain ⟨y, hy, hu⟩ := CamilloKhurana.exists_isUnit_corner_of_isStableRange1 h P.ee
    (a := e * a * e) (b := e * b * e) (x := e * x * e)
    (by peirce P) (by peirce P) (by peirce P) (by peirce P) (by peirce P) hx
  refine ⟨y, ?_⟩
  rw [hy, hf]
  exact hu

/-- **Peirce criterion.** In a ring of stable range 1, if `e(1-x)e` is a unit of `eRe` and
`f = (fs) x f` for some `s`, then `x` is clean. -/
theorem isClean_of_peirce_criterion (h : IsStableRange1 R) (P : Peirce e f) {x s : R}
    (ha : IsUnit (e * (1 - x) * e + f)) (hb : f = f * s * x * f) :
    ∃ p u : R, IsIdempotentElem p ∧ IsUnit u ∧ x = p + u := by
  -- the unimodular relation in `fRf`
  have hrow : (f * s * f) * (f * x * f) + f * (s * e * x) * f = f := by
    have : (f * s * f) * (f * x * f) + f * (s * e * x) * f = f * s * (e + f) * x * f := by
      peirce P; abel
    rw [this, P.sum, mul_one, ← hb]
  obtain ⟨z, hz⟩ := corner_sr1 h P.symm hrow
  -- the idempotent
  set p : R := e + f * x * e + (f * z * f) * (f * s * e) * (e * (x - 1) * e) with hp
  have hpp : IsIdempotentElem p := by
    change p * p = p
    rw [hp]; peirce P
  refine ⟨p, x - p, hpp, ?_, by abel⟩
  -- `e (x - 1) e` is a unit of `eRe`
  have hα : IsUnit (e * (x - 1) * e + f) := by
    have hsq : (f - e) * (f - e) = 1 := by rw [← P.sum]; peirce P; abel
    have : e * (x - 1) * e + f = (e * (1 - x) * e + f) * (f - e) := by peirce P; abel
    rw [this]
    exact ha.mul ⟨⟨f - e, f - e, hsq, hsq⟩, rfl⟩
  have hσ : IsUnit (f * (x + z * f * s * e * x) * f + e) := by
    have : f * (x + z * f * s * e * x) * f + e
        = f * x * f + (f * z * f) * (f * (s * e * x) * f) + e := by peirce P
    rw [this]; exact hz
  have hU := isUnit_upper P (b := x) hα hσ
  have hN : IsUnit (1 - (f * z * f) * (f * s * e)) := by
    have hsq : ((f * z * f) * (f * s * e)) * ((f * z * f) * (f * s * e)) = 0 := by peirce P
    exact IsNilpotent.isUnit_one_sub ⟨2, by rw [pow_two, hsq]⟩
  have hfac : x - p = (1 - (f * z * f) * (f * s * e)) *
      (e * (x - 1) * e + e * x * f + f * (x + z * f * s * e * x) * f) := by
    have key : e * x * e + e * x * f + f * x * e + f * x * f - p = (1 - (f * z * f) * (f * s * e)) *
        (e * (x - 1) * e + e * x * f + f * (x + z * f * s * e * x) * f) := by
      rw [hp]; peirce P; abel
    rwa [← P.decomp x] at key
  rw [hfac]
  exact hN.mul hU

/-- **Every left exchange element of a ring of stable range 1 is clean**: if `r x` is idempotent
and `r x + s (1 - x) = 1`, then `x` is clean. -/
theorem isClean_of_left_exchange (h : IsStableRange1 R) {x r s : R}
    (hr : IsIdempotentElem (r * x)) (hsum : r * x + s * (1 - x) = 1) :
    ∃ p u : R, IsIdempotentElem p ∧ IsUnit u ∧ x = p + u := by
  obtain ⟨e, he⟩ : ∃ e, r * x = e := ⟨_, rfl⟩
  rw [he] at hr hsum
  have P : Peirce e (1 - e) := Peirce.of_idem hr.eq
  obtain ⟨f, hf⟩ : ∃ f, 1 - e = f := ⟨_, rfl⟩
  rw [hf] at P
  have hsf : s * (1 - x) = f := by
    have : s * (1 - x) = 1 - e := eq_sub_of_add_eq' hsum
    rw [this, hf]
  -- the unimodular relation in `fRf`
  have hrow : (f * s * f) * (f * (1 - x) * f) + f * (-(s * e * x)) * f = f := by
    have h1 : f * s * (1 - x) * f = f := by
      rw [mul_assoc f s, hsf, P.ff, P.ff]
    have : (f * s * f) * (f * (1 - x) * f) + f * (-(s * e * x)) * f
        = f * s * (e + f) * (1 - x) * f := by peirce P; abel
    rw [this, P.sum, mul_one, h1]
  obtain ⟨y, hy⟩ := corner_sr1 h P.symm hrow
  -- the conjugating unipotent
  set n : R := f * y * f * s * e with hn
  have hnn : n * n = 0 := by rw [hn]; peirce P
  set x' : R := (1 + n) * x * (1 - n) with hx'
  -- hypothesis (a) of the Peirce criterion for `x'`
  have ha : IsUnit (f * (1 - x') * f + e) := by
    have : f * (1 - x') * f + e
        = f * (1 - x) * f + (f * y * f) * (f * (-(s * e * x)) * f) + e := by
      rw [hx', hn]; peirce P; abel
    rw [this]; exact hy
  -- hypothesis (b): `e = (e r (1 - n)) x' e`
  have hb : e = e * (e * r * (1 - n)) * x' * e := by
    have h1 : (1 - n) * (1 + n) = 1 := by
      calc (1 - n) * (1 + n) = 1 - n * n := by noncomm_ring
        _ = 1 := by rw [hnn, sub_zero]
    have h2 : e * (e * r * (1 - n)) * x' * e = e * r * x * ((1 - n) * e) := by
      calc e * (e * r * (1 - n)) * x' * e
          = (e * e) * r * ((1 - n) * (1 + n)) * x * ((1 - n) * e) := by rw [hx']; noncomm_ring
        _ = e * r * x * ((1 - n) * e) := by rw [h1, P.ee]; noncomm_ring
    rw [h2, mul_assoc e r x, he, P.ee, hn]
    peirce P
  obtain ⟨p, u, hp, hu, hx'pu⟩ := isClean_of_peirce_criterion h P.symm ha hb
  -- conjugate back
  have h1 : (1 - n) * (1 + n) = 1 := by
    calc (1 - n) * (1 + n) = 1 - n * n := by noncomm_ring
      _ = 1 := by rw [hnn, sub_zero]
  have h2 : (1 + n) * (1 - n) = 1 := by
    calc (1 + n) * (1 - n) = 1 - n * n := by noncomm_ring
      _ = 1 := by rw [hnn, sub_zero]
  have hg : IsUnit (1 + n) := ⟨⟨1 + n, 1 - n, h2, h1⟩, rfl⟩
  have hg' : IsUnit (1 - n) := ⟨⟨1 - n, 1 + n, h1, h2⟩, rfl⟩
  refine ⟨(1 - n) * p * (1 + n), (1 - n) * u * (1 + n), ?_, (hg'.mul hu).mul hg, ?_⟩
  · change (1 - n) * p * (1 + n) * ((1 - n) * p * (1 + n)) = (1 - n) * p * (1 + n)
    calc (1 - n) * p * (1 + n) * ((1 - n) * p * (1 + n))
        = (1 - n) * p * ((1 + n) * (1 - n)) * p * (1 + n) := by noncomm_ring
      _ = (1 - n) * (p * p) * (1 + n) := by rw [h2]; noncomm_ring
      _ = (1 - n) * p * (1 + n) := by rw [hp.eq]
  · calc x = (1 - n) * ((1 + n) * x * (1 - n)) * (1 + n) := by
          calc x = ((1 - n) * (1 + n)) * x * ((1 - n) * (1 + n)) := by rw [h1, one_mul, mul_one]
            _ = _ := by noncomm_ring
      _ = (1 - n) * (p + u) * (1 + n) := by rw [← hx', hx'pu]
      _ = _ := by noncomm_ring

/-- **Every exchange element of a ring of stable range 1 is clean**, in DaRT's (right-handed)
spelling of the exchange condition at `x`: some `x r` is idempotent with
`x r + (1 - x) s = 1`. -/
theorem isClean_of_exchange_elem (h : IsStableRange1 R) {x : R}
    (hx : ∃ r s : R, IsIdempotentElem (x * r) ∧ IsIdempotentElem ((1 - x) * s) ∧
      x * r + (1 - x) * s = 1) :
    ∃ p u : R, IsIdempotentElem p ∧ IsUnit u ∧ x = p + u := by
  obtain ⟨r, s, hr, -, hsum⟩ := P47.left_exchange_of_right (add_sub_cancel x 1) hx
  exact isClean_of_left_exchange h hr hsum

end ExchangeStableRangeClean

/-- **`T_100961`**: an exchange ring of stable range 1 is clean. Answers the question of
Călugăreanu–Pop (2022) positively. -/
@[dart_ring_theorem]
theorem T_100961 {R : Type*} [Ring R] : P_47 R ∧ P_27 R → P_52 R := by
  rintro ⟨hex, hsr⟩ x
  exact ExchangeStableRangeClean.isClean_of_exchange_elem hsr (hex x (1 - x) (add_sub_cancel x 1))

end DartLean
