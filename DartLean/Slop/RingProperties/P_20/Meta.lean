module

public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.RingProperties.P_24.Center
public import DartLean.Slop.Framework.LocalizationMetaProperty

public import DartLean.Slop.Products.PiChainConditions
public import DartLean.Slop.Radicals.JacobsonQuotient
public import DartLean.Slop.Regular.StableRange

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_20` (semiprimary rings: `IsSemiprimaryRing`,
`R ⧸ Ring.jacobson R` semisimple and `Ring.jacobson R` nilpotent)

DART records `MP_1` (Morita invariance), `MP_2` (matrix rings), and `MP_8` (full-idempotent
corners). `MP_2` is proved here directly (`MP_2_P_20`, from Mathlib's `J(Mₙ(R)) = Mₙ(J(R))`), and
`MP_8` in the stronger, unconditional form `MP_7` (the corner `eRe` for an *arbitrary* idempotent
`e`, full or not), with `MP_8` following for free via the generic `MP_8_of_MP_7` bridge; `MP_1` is
then free from `MP_2` + `MP_8` via `DartLean.Morita`'s `MP_1_of_MP_2_and_MP_8`.

## `MP_7_P_20` / `MP_8_P_20`

`IsSemiprimaryRing` bundles two conditions on `R`, and both transport to `eRe` for *any* idempotent
`e` — this is genuinely new infrastructure (in
`DartLean/Slop/Radicals/JacobsonIdempotent.lean` and `DartLean/Slop/Matrix/Corner.lean`), reused verbatim from
`P_24`'s `MP_7_P_24`:

* **Semisimple half.** `Corner.isSemisimpleRing` (the corner of a semisimple ring at *any*
  idempotent is semisimple — pulled out of `P_5`'s `MP_7_P_5`, generalized past `P_5` itself) applied
  to the image idempotent `ē := π e` of `R ⧸ Ring.jacobson R` gives `ē (R ⧸ J(R)) ē` semisimple; then
  `Corner.quotJacobsonEquiv : eRe ⧸ Ring.jacobson eRe ≃+* ē (R ⧸ J(R)) ē` (completing Lam's corner-
  Jacobson equality `J(eRe) = e J(R) e`, (21.10), to a full ring isomorphism via the first
  isomorphism theorem applied to the surjective corner hom `Corner.quotHom`) transports it back.
* **Nilpotent half.** `isNilpotent_jacobson_corner_of_isNilpotent`: if `(Ring.jacobson R) ^ n = 0`
  then `(Ring.jacobson eRe) ^ n = 0` too, by an induction pushing membership in
  `(Ring.jacobson eRe) ^ m` down to `(Ring.jacobson R) ^ m` through the corner embedding — no
  fullness needed here either.

DART only records the full-idempotent case (`METAPROP_000008`); this file proves the strictly
stronger unconditional `MP_7`, matching the pattern already used for `P_64` (Noetherian) and
`P_5`/`P_9` (semisimple/prime corners). -/

/-- **Entrywise ideals and powers.** `Mₙ(I)ᵏ ≤ Mₙ(Iᵏ)`: an entry of a product of `k` matrices with
entries in `I` is a sum of products of `k` elements of `I`. (Only `≤` is needed below, and it needs
no two-sidedness hypothesis.) -/
private theorem matrix_pow_le {R : Type u} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]
    (I : Ideal R) (k : ℕ) : (I.matrix n) ^ k ≤ (I ^ k).matrix n := by
  induction k with
  | zero =>
    rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top,
      Ideal.matrix_top]
  | succ k ih =>
    rw [Submodule.pow_succ, Submodule.pow_succ]
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    rw [Ideal.mem_matrix]
    intro i j
    rw [Matrix.mul_apply]
    exact sum_mem fun b _ =>
      Ideal.mul_mem_mul ((Ideal.mem_matrix _ _ _).1 (ih hx) i b) ((Ideal.mem_matrix _ _ _).1 hy b j)

/-- **Matrix rings over a semiprimary ring are semiprimary.** Direct, with no Morita theory: this
is the classical fact (Lam, *A First Course in Noncommutative Rings*, GTM 131, §23; Anderson–Fuller
§27) that both halves of semiprimarity survive `R ↦ Mₙ(R)`, both of them off `J(Mₙ(R)) = Mₙ(J(R))`
(`DartLean/Slop/Radicals/MatrixJacobson.lean`'s `ring_jacobson_matrix`, itself a repackaging of Mathlib's
`TwoSidedIdeal.matrix_jacobson_bot`):

* **Semisimple half.** `matrixQuotJacobsonEquiv : Mₙ(R) ⧸ J(Mₙ(R)) ≃+* Mₙ(R ⧸ J(R))`, and
  Mathlib's instance `IsSemisimpleRing (Matrix n n _)` makes the target semisimple because
  `R ⧸ J(R)` is.
* **Nilpotent half.** `Mₙ(J(R))ᵏ ≤ Mₙ(J(R)ᵏ) = Mₙ(0) = 0` by `matrix_pow_le` above, at the same
  nilpotency exponent `k`. -/
@[dart_metaproperty]
theorem MP_2_P_20 : MP_2 P_20 := by
  dsimp [MP_2, P_20, RingProperty.left]
  intro R _ n _ hR
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hR.isSemisimpleRing
  refine ⟨matrixQuotJacobsonEquiv.symm.isSemisimpleRing, ?_⟩
  obtain ⟨k, hk⟩ := hR.isNilpotent
  refine ⟨k, ?_⟩
  rw [Submodule.zero_eq_bot] at hk ⊢
  rw [ring_jacobson_matrix, eq_bot_iff]
  calc ((Ring.jacobson R).matrix (Fin n)) ^ k
      ≤ ((Ring.jacobson R) ^ k).matrix (Fin n) := matrix_pow_le _ _
    _ = ⊥ := by rw [hk, Ideal.matrix_bot]

/-- **The corner `eRe` for an *arbitrary* idempotent `e`.** See the module docstring: the
semisimple half transports via `Corner.isSemisimpleRing` + `Corner.quotJacobsonEquiv`, the
nilpotent half via `isNilpotent_jacobson_corner_of_isNilpotent`. No fullness hypothesis on `e` is
needed. -/
@[dart_metaproperty]
theorem MP_7_P_20 : MP_7 P_20 := by
  dsimp [MP_7, P_20, RingProperty.left]
  intro R _ e idem hR
  have hcorner : IsSemisimpleRing (idem.map (Ideal.Quotient.mk (Ring.jacobson R))).Corner :=
    Corner.isSemisimpleRing (idem.map (Ideal.Quotient.mk (Ring.jacobson R)))
  have hquot : IsSemisimpleRing (idem.Corner ⧸ Ring.jacobson idem.Corner) :=
    (Corner.quotJacobsonEquiv idem).symm.isSemisimpleRing
  exact ⟨hquot, isNilpotent_jacobson_corner_of_isNilpotent idem hR.isNilpotent⟩

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_20` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is not needed. -/
@[dart_metaproperty]
theorem MP_8_P_20 : MP_8 P_20 := MP_8_of_MP_7 MP_7_P_20

/-- **Morita invariance of semiprimarity.** Free from `MP_2_P_20`/`MP_8_P_20` via
`DartLean.Morita`'s generic `MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33: every ring Morita
equivalent to `R` is a full-idempotent corner of a matrix ring over `R`). -/
@[dart_metaproperty]
theorem MP_1_P_20 : MP_1 P_20 := MP_1_of_MP_2_and_MP_8 MP_2_P_20 MP_8_P_20

/-! ### The centre (`MP_10`) -/

section CentreSemiprimary

universe u

variable {R : Type u} [Ring R]

private theorem pow_mem_pow' {I : Ideal R} {x : R} (hx : x ∈ I) : ∀ n : ℕ, x ^ n ∈ I ^ n
  | 0 => by
    rw [pow_zero, Submodule.pow_zero, Ideal.one_eq_top]
    trivial
  | n + 1 => by
    rw [pow_succ, Submodule.pow_succ]
    exact Ideal.mul_mem_mul (pow_mem_pow' hx n) hx

private theorem ideal_pow_le_pow {I J : Ideal R} (h : I ≤ J) : ∀ n : ℕ, I ^ n ≤ J ^ n
  | 0 => le_rfl
  | n + 1 => by
    rw [Submodule.pow_succ, Submodule.pow_succ]
    exact Ideal.mul_mono (ideal_pow_le_pow h n) h

/-- **For a semiprimary ring the centre's Jacobson radical is `Z(R) ∩ J(R)`.**

This is the hard half of `MP_10_P_20`, and the exact point where `P_21` (nilpotent radical) alone is
not enough — see `not_MP_10_P_21`.  The argument is the `π`-regularity route of
U. A. First, *Semi-invariant subrings*, J. Algebra **381** (2013) 209–232 (Cor. 4.3, Lemma 4.5),
made explicit:

* `R ⧸ J(R)` is semisimple, hence von Neumann regular, hence its centre `C` is von Neumann regular;
  so the image `z̄` of a central `z` has a *support idempotent* `ε = z̄ c ∈ C` with `z̄ ε = z̄`.
* `J(R)` is nilpotent, so idempotents lift: `ε = π e` for an idempotent `e ∈ R`
  (`exists_isIdempotentElem_eq_of_ker_isNilpotent`).
* `z (1 - e) ∈ J(R)` is then nilpotent and `z` commutes with `1 - e`, so `zᵐ (1 - e) = 0`, i.e.
  `zᵐ = zᵐ e`; while `u := z e + (1 - e)` is a unit of `R` (it is one modulo `J(R)`, with inverse
  `c ε + 1 - ε`), commutes with `e`, and satisfies `zᵏ e = e uᵏ`.  Hence `zᵐ = e uᵐ` **is von
  Neumann regular in `R`**, with weak inverse `e u⁻ᵐ`.
* A *central* regular element has a *central* weak inverse (`Center.exists_central_weakInverse`),
  say `v`; then `f := zᵐ v` is an idempotent **of `Z(R)`** lying in `J(Z(R))` (an ideal of `Z(R)`,
  and `z ∈ J(Z(R))`), so `f = 0` and `zᵐ = f zᵐ = 0`.
* A central nilpotent lies in `J(R)`: `(y z)ᵐ = yᵐ zᵐ = 0`, so `1 + y z` is a unit for every `y`. -/
theorem jacobson_center_le_jacCenter_of_isSemiprimaryRing (h : IsSemiprimaryRing R) :
    Ring.jacobson (Subring.center R) ≤ Center.jacCenter R := by
  intro z hz
  rw [Center.mem_jacCenter]
  obtain ⟨n, hn⟩ := h.isNilpotent
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := h.isSemisimpleRing
  set m := n + 1 with hmdef
  have hm : (Ring.jacobson R) ^ m = ⊥ :=
    le_antisymm (le_of_le_of_eq (Ideal.pow_le_pow_right (by omega)) hn) bot_le
  have hJnil : ∀ x ∈ Ring.jacobson R, x ^ m = 0 := by
    intro x hx
    have hx' : x ^ m ∈ (Ring.jacobson R) ^ m := pow_mem_pow' hx m
    rw [hm] at hx'
    simpa using hx'
  have hzcen : ∀ g : R, g * (z : R) = (z : R) * g := fun g => Subring.mem_center_iff.mp z.property g
  -- the centre of the quotient is von Neumann regular
  have hVNR : IsVonNeumannRegular (R ⧸ Ring.jacobson R) :=
    isVonNeumannRegular_of_isSemisimpleRing _
  obtain ⟨c, hc⟩ := isVonNeumannRegular_center hVNR (Center.toCenterQuot R z)
  set zb := Center.toCenterQuot R z with hzb
  have hzc : zb * zb * c = zb := by rw [mul_right_comm]; exact hc.symm
  set eps := zb * c with hepsdef
  have heps_idem : eps * eps = eps := by
    rw [hepsdef]
    calc zb * c * (zb * c) = zb * zb * c * c := by ring
      _ = zb * c := by rw [hzc]
  have heps_z : zb * eps = zb := by rw [hepsdef, ← mul_assoc]; exact hzc
  -- lift `eps` to an idempotent of `R`
  have hkernil : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (Ring.jacobson R)), IsNilpotent x := by
    intro x hx
    rw [Ideal.mk_ker] at hx
    exact ⟨m, hJnil x hx⟩
  obtain ⟨e, he_idem, he_map⟩ :=
    exists_isIdempotentElem_eq_of_ker_isNilpotent (Ideal.Quotient.mk (Ring.jacobson R)) hkernil
      ((eps : R ⧸ Ring.jacobson R)) (Ideal.Quotient.mk_surjective _)
      (congrArg Subtype.val heps_idem)
  -- `z (1 - e)` dies in the quotient, so `zᵐ = zᵐ e`
  have hz1e : (z : R) * (1 - e) ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, he_map]
    have hzz : Ideal.Quotient.mk (Ring.jacobson R) (z : R) = (zb : R ⧸ Ring.jacobson R) := rfl
    rw [hzz, mul_sub, mul_one]
    have hze : (zb : R ⧸ Ring.jacobson R) * (eps : R ⧸ Ring.jacobson R)
        = (zb : R ⧸ Ring.jacobson R) := congrArg Subtype.val heps_z
    rw [hze, sub_self]
  have hzm_e : (z : R) ^ m = (z : R) ^ m * e := by
    have hcomm : Commute (z : R) (1 - e) := (hzcen (1 - e)).symm
    have h0 : ((z : R) * (1 - e)) ^ m = 0 := hJnil _ hz1e
    rw [hcomm.mul_pow, he_idem.one_sub.pow_succ_eq n, mul_sub, mul_one] at h0
    exact (sub_eq_zero.mp h0)
  -- `u := z e + (1 - e)` is a unit of `R`
  set u : R := (z : R) * e + (1 - e) with hudef
  have heu : e * u = (z : R) * e := by
    have h1 : e * ((z : R) * e) = (z : R) * e := by
      rw [← mul_assoc, hzcen e, mul_assoc, he_idem.eq]
    rw [hudef, mul_add, mul_sub, mul_one, he_idem.eq, sub_self, add_zero, h1]
  have hue : u * e = (z : R) * e := by
    rw [hudef, add_mul, sub_mul, one_mul, mul_assoc, he_idem.eq, sub_self, add_zero]
  have hcomm_eu : Commute e u := by
    change e * u = u * e
    rw [heu, hue]
  have hu : IsUnit u := by
    refine DartLean.isUnit_of_isUnit_quotient_jacobson R ?_
    have hmap : Ideal.Quotient.mk (Ring.jacobson R) u
        = ((zb * eps + (1 - eps) : Subring.center (R ⧸ Ring.jacobson R)) :
            R ⧸ Ring.jacobson R) := by
      rw [hudef, map_add, map_mul, map_sub, map_one, he_map]
      rfl
    rw [hmap]
    have hCunit : IsUnit (zb * eps + (1 - eps)) := by
      refine IsUnit.of_mul_eq_one (c * eps + (1 - eps)) ?_
      rw [hepsdef]
      linear_combination (2 * c + zb * c ^ 2 - zb * c - c ^ 2) * hzc
    exact hCunit.map (Subring.subtype (Subring.center (R ⧸ Ring.jacobson R)))
  -- `zᵏ e = e uᵏ`
  have hpow : ∀ k : ℕ, (z : R) ^ (k + 1) * e = e * u ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa using heu.symm
    | succ k ih =>
      calc (z : R) ^ (k + 1 + 1) * e = ((z : R) * (z : R) ^ (k + 1)) * e := by rw [← pow_succ']
        _ = (z : R) * ((z : R) ^ (k + 1) * e) := by rw [mul_assoc]
        _ = (z : R) * (e * u ^ (k + 1)) := by rw [ih]
        _ = ((z : R) * e) * u ^ (k + 1) := by rw [mul_assoc]
        _ = (e * u) * u ^ (k + 1) := by rw [heu]
        _ = e * u ^ (k + 1 + 1) := by rw [mul_assoc, ← pow_succ']
  have hzm_eu : (z : R) ^ m = e * u ^ m := by rw [hzm_e, hmdef]; exact hpow n
  -- so `zᵐ` is von Neumann regular in `R`
  obtain ⟨U, hU⟩ := hu
  have hUm : ((U ^ m : Rˣ) : R) = u ^ m := by rw [Units.val_pow_eq_pow_val, hU]
  have hcomm_e_um : Commute e ((U ^ m : Rˣ) : R) := by
    rw [hUm]; exact hcomm_eu.pow_right m
  have hcomm_e_uinv : Commute e (((U ^ m)⁻¹ : Rˣ) : R) := hcomm_e_um.units_inv_right
  have hweak : (z : R) ^ m
      = (z : R) ^ m * (e * (((U ^ m)⁻¹ : Rˣ) : R)) * (z : R) ^ m := by
    have h1 : (z : R) ^ m * (e * (((U ^ m)⁻¹ : Rˣ) : R)) = e := by
      rw [hzm_eu, ← hUm]
      calc e * ((U ^ m : Rˣ) : R) * (e * (((U ^ m)⁻¹ : Rˣ) : R))
          = e * (((U ^ m : Rˣ) : R) * e) * (((U ^ m)⁻¹ : Rˣ) : R) := by
            simp only [mul_assoc]
        _ = e * (e * ((U ^ m : Rˣ) : R)) * (((U ^ m)⁻¹ : Rˣ) : R) := by rw [hcomm_e_um.eq]
        _ = (e * e) * (((U ^ m : Rˣ) : R) * (((U ^ m)⁻¹ : Rˣ) : R)) := by
            simp only [mul_assoc]
        _ = e := by rw [he_idem.eq, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    rw [h1, hzm_eu, ← mul_assoc, he_idem.eq]
  -- a central weak inverse; the idempotent it produces lies in `J(Z(R))`, hence is `0`
  have hzmcen : ∀ g : R, g * (z : R) ^ m = (z : R) ^ m * g := fun g =>
    (Commute.pow_right (hzcen g : Commute g (z : R)) m)
  obtain ⟨v, hv⟩ := Center.exists_central_weakInverse hzmcen hweak
  set f : Subring.center R := z ^ m * v with hfdef
  have hfval : (f : R) = (z : R) ^ m * (v : R) := rfl
  have hf_idem : f * f = f := by
    apply Subtype.ext
    change ((z : R) ^ m * (v : R)) * ((z : R) ^ m * (v : R)) = (z : R) ^ m * (v : R)
    calc ((z : R) ^ m * (v : R)) * ((z : R) ^ m * (v : R))
        = ((z : R) ^ m * (v : R) * (z : R) ^ m) * (v : R) := by simp only [mul_assoc]
      _ = (z : R) ^ m * (v : R) := by rw [← hv]
  have hf_mem : f ∈ Ring.jacobson (Subring.center R) := by
    have hzm : z ^ m ∈ Ring.jacobson (Subring.center R) :=
      Ideal.pow_mem_of_mem _ hz m (by omega)
    exact Ideal.mul_mem_right _ _ hzm
  have hf0 : f = 0 := by
    have hunit : IsUnit (1 - f) := by
      have hh := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hf_mem (-1)
      have : (1 : Subring.center R) + (-1) * f = 1 - f := by ring
      rwa [this] at hh
    have hzero : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hf_idem, sub_self]
    obtain ⟨w, hw⟩ := hunit
    have h2 := congrArg (fun x => x * ((w⁻¹ : (Subring.center R)ˣ) : Subring.center R)) hzero
    simp only [zero_mul] at h2
    rw [mul_assoc, ← hw] at h2
    simpa using h2
  have hzm0 : (z : R) ^ m = 0 := by
    have hfz : (z : R) ^ m = (f : R) * (z : R) ^ m := by
      rw [hfval]; exact hv
    rw [hfz, show (f : R) = 0 from congrArg Subtype.val hf0, zero_mul]
  -- a central nilpotent lies in `J(R)`
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  have hnil : IsNilpotent (y * (z : R)) := by
    refine ⟨m, ?_⟩
    have hcomm : Commute y (z : R) := (hzcen y : Commute y (z : R))
    rw [hcomm.mul_pow, hzm0, mul_zero]
  exact hnil.isUnit_one_add

/-- **The centre of a semiprimary ring is semiprimary.**  DART-unrecorded (`METAPROP_000010` has
no record for `PROP_000020`).

U. A. First, *Semi-invariant subrings*, J. Algebra **381** (2013) 209–232, Thm. 4.6 and
Application 1 ("the center of a semiprimary (resp. right perfect) ring is semiprimary (resp. right
perfect)"); the **semiperfect analogue is false**, see `not_MP_10_P_25`.

Both halves are proved separately:
* `Z(R) ⧸ J(Z(R))` is semisimple — Camps–Dicks,
  `Center.isSemisimpleRing_quotient_jacobson_center`, the same input as `MP_10_P_24`;
* `J(Z(R))` is nilpotent — by `jacobson_center_le_jacCenter_of_isSemiprimaryRing` above,
  `J(Z(R)) ⊆ Z(R) ∩ J(R)`, whose `k`-th power vanishes with `J(R)ᵏ`
  (`Center.isNilpotent_jacCenter`). -/
@[dart_metaproperty]
theorem MP_10_P_20 : MP_10 P_20 := by
  dsimp [MP_10, P_20, RingProperty.left]
  intro R _ h
  have hsp : IsSemiprimaryRing R := h
  refine ⟨Center.isSemisimpleRing_quotient_jacobson_center hsp.isSemisimpleRing, ?_⟩
  obtain ⟨k, hk⟩ := Center.isNilpotent_jacCenter (R := R) hsp.isNilpotent
  refine ⟨k, le_antisymm ?_ bot_le⟩
  calc Ring.jacobson (Subring.center R) ^ k
      ≤ Center.jacCenter R ^ k :=
        ideal_pow_le_pow (jacobson_center_le_jacCenter_of_isSemiprimaryRing hsp) k
    _ = ⊥ := hk

end CentreSemiprimary

/-! ### Localizations (`MP_9`) -/

section Localizations

universe u

variable {R : Type u} [CommRing R]

/-- `(1 - a)ᵏ = 1 - a * w` for some `w`: the binomial expansion, run as an induction so that no
binomial coefficients are needed. -/
private theorem exists_one_sub_pow (a : R) : ∀ k : ℕ, ∃ w : R, (1 - a) ^ k = 1 - a * w := by
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w + 1 - a * w, by rw [pow_succ, hw]; ring⟩

/-- **A commutative semiprimary ring is strongly π-regular.**  `R ⧸ J(R)` is semisimple, hence
Artinian, so the descending chain `(s̄ⁿ)` stabilises (`IsArtinian.exists_pow_succ_smul_dvd`):
`sⁿ = sⁿ⁺¹ y` modulo `J(R)`.  The error `sⁿ(1 - s y) ∈ J(R)` is nilpotent, say of exponent `k`,
so `sⁿᵏ (1 - s y)ᵏ = 0`; and `(1 - s y)ᵏ = 1 - s w` for some `w`, which turns that into
`sⁿᵏ = sⁿᵏ⁺¹ w`.

This is the commutative form of "semiprimary ⟹ zero-dimensional": every prime of `R` contains the
nilpotent `J(R)`, and `R ⧸ J(R)` is a finite product of fields. -/
theorem exists_pow_eq_pow_succ_mul_of_isSemiprimaryRing (h : IsSemiprimaryRing R) (s : R) :
    ∃ (m : ℕ) (w : R), s ^ m = s ^ (m + 1) * w := by
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := h.isSemisimpleRing
  obtain ⟨n, y, hy⟩ :=
    IsArtinian.exists_pow_succ_smul_dvd (Ideal.Quotient.mk (Ring.jacobson R) s)
      (1 : R ⧸ Ring.jacobson R)
  obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
  -- `sⁿ (1 - s y') ∈ J(R)`
  have hmem : s ^ n * (1 - s * y') ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one] at hy
    simp only [map_mul, map_sub, map_one, map_pow]
    linear_combination -hy
  -- elements of the nilpotent ideal `J(R)` are nilpotent
  obtain ⟨k, hk⟩ := h.isNilpotent
  have hzero : (s ^ n * (1 - s * y')) ^ k = 0 := by
    have := Ideal.pow_mem_pow hmem k
    rw [hk] at this
    simpa using this
  obtain ⟨w, hw⟩ := exists_one_sub_pow (s * y') k
  refine ⟨n * k, y' * w, ?_⟩
  have hexp : s ^ (n * k) * (1 - s * y' * w) = 0 := by
    rw [← hw, pow_mul, ← mul_pow]
    exact hzero
  linear_combination hexp

/-- **Semiprimarity descends along surjections** (commutative case, which is all `MP_9` needs).
Its shape is the reusable one: a *nilpotent* ideal `N` with semisimple quotient forces
`N = J(T)`, because `J(T) ≤ J(N) = N` (`Ideal.comap_jacobson_of_surjective` against
`IsSemisimpleRing.jacobson_eq_bot`) and `N ≤ nilradical T ≤ J(T)`. -/
theorem isSemiprimaryRing_of_isNilpotent_quotient {T : Type u} [CommRing T] (N : Ideal T)
    (hnil : IsNilpotent N) (hss : IsSemisimpleRing (T ⧸ N)) : IsSemiprimaryRing T := by
  obtain ⟨k, hk⟩ := hnil
  have hle1 : N ≤ Ring.jacobson T := by
    intro x hx
    refine nilradical_le_jacobson T ⟨k, ?_⟩
    have := Ideal.pow_mem_pow hx k
    rw [hk] at this
    simpa using this
  have hle2 : Ring.jacobson T ≤ N := by
    have hcomap : Ideal.comap (Ideal.Quotient.mk N) (Ideal.jacobson (⊥ : Ideal (T ⧸ N)))
        = Ideal.jacobson N := by
      rw [Ideal.comap_jacobson_of_surjective (f := Ideal.Quotient.mk N)
        Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    rw [Ideal.jacobson_bot, IsSemisimpleRing.jacobson_eq_bot, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker] at hcomap
    calc Ring.jacobson T = Ideal.jacobson (⊥ : Ideal T) := Ideal.jacobson_bot.symm
      _ ≤ Ideal.jacobson N := Ideal.jacobson_mono bot_le
      _ = N := hcomap.symm
  have hEq : Ring.jacobson T = N := le_antisymm hle2 hle1
  have : IsSemisimpleRing (T ⧸ N) := hss
  exact ⟨(Ideal.quotEquivOfEq hEq).symm.isSemisimpleRing, by rw [hEq]; exact ⟨k, hk⟩⟩

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000020`).

`MP_9` collapses into `MP_4` here, by the "structure map is surjective" bridge in its
general form (`surjective_algebraMap_localization_of_forall_pow_eq`,
`DartLean/Slop/Framework/LocalizationMetaProperty.lean`, added for this proof): a commutative semiprimary
ring is **strongly π-regular** (`exists_pow_eq_pow_succ_mul_of_isSemiprimaryRing`), so
`R → Localization S` is onto for *every* submonoid `S`.  Semiprimarity then transports along that
surjection (`isSemiprimaryRing_of_isNilpotent_quotient`, applied to the image of `J(R)`).

The mathematical content is that a commutative semiprimary ring is zero-dimensional with finitely
many primes: `J(R)` nilpotent puts every prime over `J(R)`, and `R ⧸ J(R)` is a finite product of
fields; so `Spec R` is finite and discrete, every localization is one of the finitely many "partial
products", and both clauses survive.  Note the sharp contrast with the *semilocal* property `P_24`,
for which `MP_9` is **false** (`not_MP_9_P_24`: `k⟦x,y⟧` localized at `{xⁿ}` has infinitely many
maximal ideals) — nilpotence of `J(R)`, `P_20`'s extra conjunct, is exactly what forbids that.
Lam, *A First Course in Noncommutative Rings*, GTM **131**, §4; Atiyah–Macdonald, Ch. 8. -/
@[dart_metaproperty]
theorem MP_9_P_20 : MP_9 P_20 := by
  dsimp [MP_9, P_20, RingProperty.left]
  intro R _ S _ h
  have hsurj : Function.Surjective (algebraMap R (Localization S)) :=
    surjective_algebraMap_localization_of_forall_pow_eq S
      (exists_pow_eq_pow_succ_mul_of_isSemiprimaryRing h)
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := h.isSemisimpleRing
  set f := algebraMap R (Localization S) with hf
  set N : Ideal (Localization S) := Ideal.map f (Ring.jacobson R) with hN
  have hnil : IsNilpotent N := by
    obtain ⟨k, hk⟩ := h.isNilpotent
    refine ⟨k, ?_⟩
    rw [hN, ← Ideal.map_pow, hk]
    simp
  have hquot : IsSemisimpleRing (Localization S ⧸ N) := by
    have hker : ∀ a ∈ Ring.jacobson R,
        ((Ideal.Quotient.mk N).comp f) a = 0 := by
      intro a ha
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hN]
      exact Ideal.mem_map_of_mem f ha
    let g : R ⧸ Ring.jacobson R →+* Localization S ⧸ N :=
      Ideal.Quotient.lift _ ((Ideal.Quotient.mk N).comp f) hker
    have hgs : Function.Surjective g := by
      intro x
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨r, rfl⟩ := hsurj t
      exact ⟨Ideal.Quotient.mk _ r, rfl⟩
    exact RingHom.isSemisimpleRing_of_surjective g hgs
  exact isSemiprimaryRing_of_isNilpotent_quotient N hnil hquot

end Localizations

/-! ### Products (`MP_5` true, `MP_6` false)

DART-unrecorded (neither `METAPROP_000005` nor `METAPROP_000006` has a record for `PROP_000020`).

Semiprimary `= ` semisimple modulo the radical `+` nilpotent radical, and each conjunct splits at
exactly the same place:

* `J(∏ R i) = ∏ J(R i)` and `(∏ R i) ⧸ J ≅ ∏ (R i ⧸ J(R i))` hold for an **arbitrary** index type
  (`PiIdeal.jacobson_pi`, `PiIdeal.piQuotJacobsonEquiv`).  What needs `ι` finite is that a product
  of semisimple rings is semisimple (`instIsSemisimpleRingForAllRing`).
* Nilpotency needs a **uniform exponent**: `(∏ J i)^n ≤ ∏ (J i ^ n)` (`PiIdeal.pi_pow_le`), so
  `n = Finset.univ.sup` of the coordinate exponents works — and only exists because `ι` is finite.

Both failures are visible at once in `B = ∏_{n ∈ ℕ} 𝔽₂`: a field is semiprimary (`J = 0`), but `B`
is Boolean hence semiprimitive, so `B ⧸ J(B) ≅ B` is not even Artinian, let alone semisimple
(`not_isArtinianRing_quot_jacobson_booleanWitness`).  (For the same witness the nilpotency conjunct
is *not* what fails — `J(B) = 0` is nilpotent; it is the semisimplicity conjunct that breaks.) -/

/-- **Finite products — TRUE.** -/
@[dart_metaproperty]
theorem MP_5_P_20 : MP_5.{u} P_20 := by
  classical
  dsimp [MP_5, P_20, RingProperty.left]
  intro ι _ _ R _ hR
  cases nonempty_fintype ι
  have _ : ∀ i, IsSemisimpleRing (R i ⧸ Ring.jacobson (R i)) := fun i => (hR i).isSemisimpleRing
  refine ⟨PiIdeal.piQuotJacobsonEquiv.symm.isSemisimpleRing, ?_⟩
  have hn : ∀ i, ∃ n, Ring.jacobson (R i) ^ n = ⊥ := by
    intro i
    obtain ⟨n, hn⟩ := (hR i).isNilpotent
    exact ⟨n, by rwa [Submodule.zero_eq_bot] at hn⟩
  choose N hN using hn
  set S := Finset.univ.sup N with hS
  refine ⟨S, ?_⟩
  rw [Submodule.zero_eq_bot, PiIdeal.jacobson_pi]
  refine le_antisymm ?_ bot_le
  refine le_trans (PiIdeal.pi_pow_le (fun i => Ring.jacobson (R i)) S) ?_
  have hbot : ∀ i, Ring.jacobson (R i) ^ S = ⊥ := by
    intro i
    have h1 : N i ≤ S := Finset.le_sup (Finset.mem_univ i)
    have h2 : Ring.jacobson (R i) ^ S
        = Ring.jacobson (R i) ^ N i * Ring.jacobson (R i) ^ (S - N i) := by
      rw [← Ideal.IsTwoSided.pow_add, Nat.add_sub_cancel' h1]
    rw [h2, hN i, Submodule.bot_mul]
  calc Ideal.pi (fun i => Ring.jacobson (R i) ^ S)
      = Ideal.pi (fun i => (⊥ : Ideal (R i))) := congrArg Ideal.pi (funext hbot)
    _ = ⊥ := PiIdeal.pi_bot
    _ ≤ ⊥ := le_rfl

/-- **Quotient rings** (`MP_4`).  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000020`).

**Semiprimary passes to quotients.**  Write `f : R ↠ S := R ⧸ I` and `N := f(J(R))`.

* `N ≤ J(S)` always (`JacobsonQuotient.map_jacobson_le`).
* `S ⧸ N` is a ring quotient of `R ⧸ J(R)` — the composite `R ↠ S ↠ S ⧸ N` kills `J(R)` — hence
  semisimple, hence `J(S ⧸ N) = ⊥`, hence `J(S) ≤ N` (`Ring.jacobson_le_of_eq_bot`).  So
  `J(S) = N` exactly (`JacobsonQuotient.jacobson_eq_map`) and `S ⧸ J(S) ≅ S ⧸ N` is semisimple.
* Nilpotency transports because `Ideal.map` along a *surjection* commutes with ideal powers
  (`DartLean.Ideal.map_pow_of_surjective`, proved in `P_20`'s own `Def.lean`):
  `J(S) ^ n = f(J(R) ^ n) = f(⊥) = ⊥`.

`MP_4`'s hypothesis `I ≠ ⊤` is not needed (the zero ring is semiprimary).  The whole argument is
packaged as `JacobsonQuotient.isSemiprimaryRing` in `DartLean/Slop/Radicals/JacobsonQuotient.lean`, shared
with `P_24`, `P_25` and `P_28`. -/
@[dart_metaproperty]
theorem MP_4_P_20 : MP_4 P_20 := by
  dsimp [MP_4, P_20, RingProperty.left]
  intro R _ I _ hR
  have : IsSemiprimaryRing R := hR
  have : RingHomSurjective I.ringCon.mk' := ⟨I.ringCon.mk'_surjective⟩
  exact JacobsonQuotient.isSemiprimaryRing I.ringCon.mk'

/-! ### `MP_13` (adic completion) is **TRUE** for `P_20` -/

/-- **`MP_13` is TRUE for `P_20` (semiprimary)**, over noncommutative rings.  DART-unrecorded.
For a two-sided ideal `I` of a semiprimary ring the powers `Iⁿ` stabilize
(`DartLean.exists_pow_stable_of_isSemiprimaryRing`: `I ≤ I² ⊔ (I ⊓ J)` since `R ⧸ J` is
semisimple, and `J` is nilpotent), so the completion is a proper quotient `R ⧸ Iᴺ`,
semiprimary by `MP_4_P_20`. -/
@[dart_metaproperty]
theorem MP_13_P_20 : MP_13 P_20 :=
  MP_13_of_MP_4_of_isSemiprimaryRing MP_4_P_20 fun hA ↦ hA

end DartLean
