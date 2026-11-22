module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.RingProperties.P_14.Meta
public import DartLean.Slop.RingProperties.P_29.Meta
public import DartLean.Slop.Products.PiIdealLattice

@[expose] public section

namespace DartLean

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000031`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_31` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_31 : MP_7 P_31 := by
  dsimp [MP_7, P_31, RingProperty.left]
  intro R _ e he h
  have hc := Corner.isVonNeumannRegular (he.map (Ideal.Quotient.mk (Ring.jacobson R))) h
  exact vnr_of_ringEquiv (Corner.quotJacobsonEquiv he).symm hc

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000031`).

`eRe ⧸ J(eRe) ≃+* ē (R ⧸ J(R)) ē` for *any* idempotent `e` (`Corner.quotJacobsonEquiv`,
`DartLean/Slop/Radicals/JacobsonIdempotent.lean`), and von Neumann regularity passes to corners
(`Corner.isVonNeumannRegular`, `DartLean/Slop/Matrix/Corner.lean`).  So `R ⧸ J(R)` regular gives
`ē (R ⧸ J(R)) ē` regular, which transports back along the isomorphism.  (The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_31 : MP_8 P_31 := MP_8_of_MP_7 MP_7_P_31

/-! ### The sharp boundary: a **nil** radical can never refute `MP_10 P_31` -/

/-- **Centres are `π`-regular under a nil radical.**  If `J(R)` is nil and `R` is top regular,
then every central `z` has a *central* weak inverse for some power: `z^{k+1} = z^{k+1} v z^{k+1}`
with `v ∈ Z(R)`.

*Proof.*  Top regularity gives `y` with `j := z - z y z ∈ J(R)`, and `j` is nilpotent, say
`j^{k+1} = 0`.  Since `z` is central, `j = z(1 - yz)` and `(1 - yz)^{k+1} = 1 - zc` for some `c`
(induction, moving every `z` to the front), so `z^{k+1} = z^{k+1}(zc)`, hence
`z^{k+1} = z^{k+1}(zc)^{k+1} = z^{k+1} · c^{k+1} · z^{k+1}`;
`Center.exists_central_weakInverse` upgrades `c^{k+1}` to a central `v`. ∎ -/
theorem exists_central_pow_weakInverse {R : Type u} [Ring R]
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) (h : P_31.left R)
    (z : Subring.center R) :
    ∃ (k : ℕ) (v : Subring.center R), z ^ (k + 1) = z ^ (k + 1) * v * z ^ (k + 1) := by
  dsimp [P_31, RingProperty.left] at h
  have hzc : ∀ g : R, g * (z : R) = (z : R) * g := fun g => Subring.mem_center_iff.mp z.property g
  -- the nilpotent defect
  obtain ⟨y', hy'⟩ := h (Ideal.Quotient.mk (Ring.jacobson R) (z : R))
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  rw [← map_mul, ← map_mul] at hy'
  obtain ⟨k, hk⟩ := hnil _ (Ideal.Quotient.eq.mp hy')
  have hk1 : ((z : R) - (z : R) * y * (z : R)) ^ (k + 1) = 0 := by
    rw [pow_succ, hk, zero_mul]
  -- `j = z (1 - y z)` and `(1 - y z)^m = 1 - z c`
  have hfac : (z : R) - (z : R) * y * (z : R) = (z : R) * (1 - y * (z : R)) := by noncomm_ring
  have hgeom : ∀ m : ℕ, ∃ c : R, (1 - y * (z : R)) ^ m = 1 - (z : R) * c := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨y + c - c * (y * (z : R)), ?_⟩
      rw [pow_succ, hc, hzc y]
      noncomm_ring
  obtain ⟨c, hc⟩ := hgeom (k + 1)
  have hcomm : Commute ((z : R)) (1 - y * (z : R)) := (hzc _).symm
  have hzero : (z : R) ^ (k + 1) * (1 - (z : R) * c) = 0 := by
    rw [← hc, ← hcomm.mul_pow, ← hfac, hk1]
  have hstep : (z : R) ^ (k + 1) = (z : R) ^ (k + 1 + 1) * c := by
    have := sub_eq_zero.mp (by rw [← hzero]; noncomm_ring :
      (z : R) ^ (k + 1) - (z : R) ^ (k + 1 + 1) * c = 0)
    exact this
  have hstep' : (z : R) ^ (k + 1) = (z : R) ^ (k + 1) * ((z : R) * c) := by
    rw [← mul_assoc, ← pow_succ]
    exact hstep
  have hiter : ∀ j : ℕ, (z : R) ^ (k + 1) = (z : R) ^ (k + 1) * ((z : R) * c) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc (z : R) ^ (k + 1) = (z : R) ^ (k + 1) * ((z : R) * c) ^ j := ih
        _ = ((z : R) ^ (k + 1) * ((z : R) * c)) * ((z : R) * c) ^ j := by rw [← hstep']
        _ = (z : R) ^ (k + 1) * ((z : R) * c) ^ (j + 1) := by
              rw [mul_assoc, ← pow_succ' ((z : R) * c) j]
  have hzp : ∀ g : R, g * (z : R) ^ (k + 1) = (z : R) ^ (k + 1) * g := fun g =>
    Subring.mem_center_iff.mp (pow_mem z.property (k + 1)) g
  have hweak : (z : R) ^ (k + 1)
      = (z : R) ^ (k + 1) * c ^ (k + 1) * (z : R) ^ (k + 1) := by
    have hu : ((z : R) * c) ^ (k + 1) = (z : R) ^ (k + 1) * c ^ (k + 1) :=
      Commute.mul_pow (hzc c).symm (k + 1)
    calc (z : R) ^ (k + 1) = (z : R) ^ (k + 1) * ((z : R) * c) ^ (k + 1) := hiter (k + 1)
      _ = (z : R) ^ (k + 1) * ((z : R) ^ (k + 1) * c ^ (k + 1)) := by rw [hu]
      _ = (z : R) ^ (k + 1) * (c ^ (k + 1) * (z : R) ^ (k + 1)) := by rw [hzp (c ^ (k + 1))]
      _ = (z : R) ^ (k + 1) * c ^ (k + 1) * (z : R) ^ (k + 1) := (mul_assoc _ _ _).symm
  obtain ⟨v, hv⟩ := Center.exists_central_weakInverse hzp hweak
  -- transport the weak inverse into the (commutative) centre
  refine ⟨k, v, ?_⟩
  apply Subtype.ext
  push_cast
  exact hv
/-- **If `J(R)` is nil and `R` is top regular, then so is `Z(R)`.**

This is the exact boundary that `not_MP_10_P_31`'s witness has to cross (its radical contains
`diag(p₀, p₁, …)`, which is not nil), and it is the boundary relevant to `MP_10_P_148`
(`P_148/Meta.lean`).

*Proof.*  With `z^{k+1} = z^{k+1} v z^{k+1}` and `v` central
(`exists_central_pow_weakInverse`), `e := z^{k+1}v` is an idempotent of the commutative ring
`Z(R)` with `z^{k+1}e = z^{k+1}`, so `(z - ze)^{k+1} = z^{k+1}(1 - e) = 0`; a nilpotent of a
commutative ring lies in its Jacobson radical, so `z - z·(z^k v)·z = z - ze ∈ J(Z(R))`. ∎ -/
theorem MP_10_P_31_of_forall_isNilpotent {R : Type u} [Ring R]
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) (h : P_31.left R) :
    P_31.left (Subring.center R) := by
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨k, v, hzz⟩ := exists_central_pow_weakInverse hnil h z
  refine ⟨Ideal.Quotient.mk _ (z ^ k * v), ?_⟩
  rw [← map_mul, ← map_mul]
  refine Ideal.Quotient.eq.mpr ?_
  have hEidem : IsIdempotentElem (1 - z ^ (k + 1) * v) := by
    have h1 : (z ^ (k + 1) * v) * (z ^ (k + 1) * v) = z ^ (k + 1) * v := by
      calc (z ^ (k + 1) * v) * (z ^ (k + 1) * v)
          = (z ^ (k + 1) * v * z ^ (k + 1)) * v := by ring
        _ = z ^ (k + 1) * v := by rw [← hzz]
    exact (IsIdempotentElem.one_sub (h1 : IsIdempotentElem _))
  have hnil2 : IsNilpotent (z - z * (z ^ k * v) * z) := by
    refine ⟨k + 1, ?_⟩
    have hfac2 : z - z * (z ^ k * v) * z = z * (1 - z ^ (k + 1) * v) := by ring
    rw [hfac2, mul_pow, hEidem.pow_succ_eq k]
    have : z ^ (k + 1) * (1 - z ^ (k + 1) * v) = 0 := by
      have h2 : z ^ (k + 1) * (z ^ (k + 1) * v) = z ^ (k + 1) := by
        calc z ^ (k + 1) * (z ^ (k + 1) * v) = z ^ (k + 1) * v * z ^ (k + 1) := by ring
          _ = z ^ (k + 1) := hzz.symm
      rw [mul_sub, mul_one, h2, sub_self]
    exact this
  exact nilradical_le_jacobson _ (mem_nilradical.mpr hnil2)

/-- **Under a nil radical, `J(Z(R))` is nil** when `R` is top regular: a central `z` in
`J(Z(R))` has `z^{k+1} = z^{2k+2}v` with `v` central, and `1 - z^{k+1}v` is then a unit of
`Z(R)`, forcing `z^{k+1} = 0`. -/
theorem isNilpotent_of_mem_jacobson_center {R : Type u} [Ring R]
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) (h : P_31.left R)
    {z : Subring.center R} (hz : z ∈ Ring.jacobson (Subring.center R)) : IsNilpotent z := by
  obtain ⟨k, v, hzz⟩ := exists_central_pow_weakInverse hnil h z
  have hmem : z ^ (k + 1) * v ∈ Ring.jacobson (Subring.center R) :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hz _ (Nat.succ_pos k))
  have hunit : IsUnit (1 - z ^ (k + 1) * v) := by
    rw [Ring.mem_jacobson_iff] at hmem
    simpa [sub_eq_add_neg, add_comm] using hmem (-1)
  refine ⟨k + 1, ?_⟩
  have hzero : z ^ (k + 1) * (1 - z ^ (k + 1) * v) = 0 := by
    have : z ^ (k + 1) * (z ^ (k + 1) * v) = z ^ (k + 1) := by
      calc z ^ (k + 1) * (z ^ (k + 1) * v) = z ^ (k + 1) * v * z ^ (k + 1) := by ring
        _ = z ^ (k + 1) := hzz.symm
    rw [mul_sub, mul_one, this, sub_self]
  exact hunit.mul_left_eq_zero.mp hzero

/-- **`J(Z(R)) ⊆ J(R)` when `J(R)` is nil and `R` is top regular** — hence `J(Z(R))` is exactly
`Z(R) ∩ J(R)`.  This answers, in the nil case, the question
("does `J(Z(R)) ⊆ J(R)` hold when `R ⧸ J(R)` is von Neumann regular?"): a central nilpotent
generates a nil left ideal, which lies in `J(R)`. -/
theorem jacobson_center_le_jacobson {R : Type u} [Ring R]
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) (h : P_31.left R)
    {z : Subring.center R} (hz : z ∈ Ring.jacobson (Subring.center R)) :
    (z : R) ∈ Ring.jacobson R := by
  obtain ⟨n, hn⟩ := isNilpotent_of_mem_jacobson_center hnil h hz
  have hn' : ((z : R)) ^ n = 0 := by
    have := congrArg (Subtype.val (p := fun x => x ∈ Subring.center R)) hn
    simpa using this
  refine CenterTopRegular.le_jacobson_of_forall_isNilpotent
    (I := Ideal.span {(z : R)}) (fun x hx => ?_)
    (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  refine ⟨n, ?_⟩
  have hcm : Commute r ((z : R)) := Subring.mem_center_iff.mp z.property r
  rw [hcm.mul_pow, hn', mul_zero]

/-! ### Localizations (`MP_9`) — REFUTED

DART-unrecorded (`METAPROP_000009` has no record for `PROP_000031`).  `MP_9 P_31` is **false**; Formalized as `not_MP_9_P_31` in `MetaRefutations.lean`, with the witness `R_61 = ℚ[X, Y]_{(X, Y)}` at `{xⁿ}` (`R_61/LocalizationAwayX.lean`).

**Shared witness** (the one already used to refute `MP_9` for `P_24`, `not_MP_9_P_24`):
`R = k⟦x, y⟧` (equally `k[x, y]` localized at `(x, y)`) and `S = {xⁿ : n ∈ ℕ}`, so that
`T := Localization S = R[1/x]`.

* `R` is a *local* domain, so `J(R) = 𝔪` and `R ⧸ J(R) ≅ k` is a field.
* `0 ∉ S` (`R` is a domain and `x ≠ 0`), so `Nontrivial T` holds and `MP_9`'s guard does not
  exclude this instance.
* `T` is a **one-dimensional Noetherian UFD, hence a PID, with infinitely many maximal ideals**:
  `R` is a 2-dimensional regular local ring, hence a UFD (Auslander–Buchsbaum), the primes of `T`
  are the primes of `R` missing every power of `x`, and the infinitely many pairwise non-associate
  irreducibles `y - xⁿ` (`n ≥ 1`) give infinitely many height-one — hence, in `T`, *maximal* —
  primes.
* Consequently **`J(T) = 0`**: a nonzero element of the UFD `T` has only finitely many prime
  divisors, so it escapes some `(y - xⁿ)`.  Therefore `T ⧸ J(T) ≅ T`.

**Why `P_31` holds for `R` and fails for `T`.**  `P_31 R` asks `R ⧸ J(R)` to be von Neumann
regular; for the local `R` it is the field `k`.  For `T`, `T ⧸ J(T) ≅ T` is a **domain that is not
a field** (`y` is a nonzero non-unit), and a von Neumann regular domain *is* a field: `a = a t a`
gives `a (1 - t a) = 0`, so `t a = 1` for every `a ≠ 0`.

The mechanism is the "localization manufactures maximal ideals" trick: inverting one element of a
local ring of dimension `≥ 2` turns non-maximal primes into maximal ones, so every property that
asserts *global* control of the maximal spectrum — here, via the structure of `R ⧸ J(R)` —
is a live refutation target.  No new ring is involved (`k⟦x,y⟧` is DART's own `RING_000027`-style
power-series ring and is already recorded from the `P_24` refutation).

Goodearl, *Von Neumann Regular Rings*, 2nd ed., Ch. 1.  Note the contrast with `P_16`/`P_14`, for
which `MP_9` is **true**: there regularity is asked of `R` itself, and it then forces the
localization to be a surjective image of `R`; here it is asked only of `R ⧸ J(R)`, which localizing
can wreck by opening up new maximal ideals.
-/

universe u

/-! ## Products (`MP_5`/`MP_6`) — **TRUE, and true for arbitrary products**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000031`). -/

/-- **An arbitrary product of top-regular rings is top regular.**

`P_31` is exactly "`R ⧸ J(R)` is von Neumann regular", i.e. the second conjunct of `P_50`
(semiregular), so this is the `MP_6_P_50` argument with the idempotent-lifting half deleted.
Two ingredients, neither needing finiteness: `J(∏ᵢRᵢ) = ∏ᵢJ(Rᵢ)` with the induced
`(∏ᵢRᵢ) ⧸ J ≃+* ∏ᵢ (Rᵢ ⧸ J(Rᵢ))` (`PiIdeal.jacobson_pi` / `PiIdeal.piQuotJacobsonEquiv`), and the fact that `x = x * y * x` is solved independently in each coordinate — a
coordinatewise-witnessed condition, so only `Classical.choice` is used. -/
@[dart_metaproperty]
theorem MP_6_P_31 : MP_6.{u} P_31 := by
  classical
  dsimp [MP_6, P_31, RingProperty.left]
  intro ι _ R _ h
  have hreg : ∀ x : (∀ i, R i ⧸ Ring.jacobson (R i)), ∃ y, x = x * y * x := by
    intro x
    choose y hy using fun i => h i (x i)
    exact ⟨y, funext hy⟩
  exact vnr_of_ringEquiv PiIdeal.piQuotJacobsonEquiv.symm hreg

/-- **Finite products.**  The special case of `MP_6_P_31` via the generic bridge `MP_5_of_MP_6`. -/
@[dart_metaproperty]
theorem MP_5_P_31 : MP_5.{u} P_31 := MP_5_of_MP_6 MP_6_P_31

/-! ## Matrix rings (`MP_2`) and Morita invariance (`MP_1`) — **TRUE**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000031`). -/

/-- **`Mₙ(R)` is top regular whenever `R` is.**

Two ingredients, both already in the repo:
`Mₙ(R) ⧸ J(Mₙ(R)) ≃+* Mₙ(R ⧸ J(R))` (`matrixQuotJacobsonEquiv`, resting on
`J(Mₙ R) = Mₙ(J R)`, `DartLean/Slop/Radicals/MatrixJacobson.lean`), and von Neumann regularity passing to
matrix rings (`MP_2_P_14`, i.e. Goodearl, *Von Neumann Regular Rings*, 2nd ed., Thm. 1.7).  So
`R ⧸ J(R)` regular gives `Mₙ(R ⧸ J(R))` regular, which transports back along the isomorphism.

This is the same recipe as (`P_21`, `P_28`, `P_29`, `P_30`, `P_97`) applied to the regularity
condition instead of a chain/nilpotence condition. -/
@[dart_metaproperty]
theorem MP_2_P_31 : MP_2 P_31 := by
  dsimp [MP_2, P_31, RingProperty.left]
  intro R _ n hn h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmat : ∀ x : Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R),
      ∃ y : Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R), x = x * y * x :=
    MP_2_P_14 (R := R ⧸ Ring.jacobson R) n hn h
  exact vnr_of_ringEquiv (matrixQuotJacobsonEquiv (R := R) (n := Fin n)).symm hmat

/-- **Morita invariance** (`MP_1`).  DART-unrecorded (`METAPROP_000001` has no record for
`PROP_000031`).

Free from `MP_2_P_31` and `MP_8_P_31` through the generic `MP_1_of_MP_2_and_MP_8` bridge
(`DartLean/Slop/Matrix/Morita.lean`): a ring Morita equivalent to `R` is isomorphic to a *full* corner of
some `Mₙ(R)`.  Classically this is the statement that both `J(-)` and von Neumann regularity are
Morita invariant (Lam, *Lectures on Modules and Rings*, GTM 189, (18.44); Goodearl, Ch. 1). -/
@[dart_metaproperty]
theorem MP_1_P_31 : MP_1 P_31 := MP_1_of_MP_2_and_MP_8 MP_2_P_31 MP_8_P_31

/-- **Quotient rings** (`MP_4`) — **TRUE**.  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000031`).

Two hypothesis-free ingredients compose:

* the "top" of a surjective image is a surjective image of the top: `f(J(R)) ⊆ J(S)` always
  (`Ring.le_comap_jacobson`), so `R → S → S ⧸ J(S)` factors through `R ⧸ J(R)` as a *surjection*
  (`quotJacobsonTopHom`/`quotJacobsonTopHom_surjective`, `P_29/Meta.lean`).  Note this needs none
  of the semisimplicity that `JacobsonQuotient.jacobson_eq_map` requires — `J(S)` may be
  strictly larger than `f(J(R))`, which only makes the top *smaller*, and that is harmless here.
* von Neumann regularity passes to surjective images, by the same one-line transport as
  `MP_4_P_14`: `x = f q`, pick `y` with `q = q y q`, then `x = x (f y) x`.

So `S ⧸ J(S)` is a surjective image of the regular ring `R ⧸ J(R)`, hence regular.  `MP_4`'s
properness hypothesis `I ≠ ⊤` is **not** used (the zero ring is vacuously regular) — the same free
upgrade over DART's wording noted for `MP_4_P_14`. -/
@[dart_metaproperty]
theorem MP_4_P_31 : MP_4 P_31 := by
  dsimp [MP_4, P_31, RingProperty.left]
  intro R _ I _ h x
  have : RingHomSurjective I.ringCon.mk' := ⟨I.ringCon.mk'_surjective⟩
  obtain ⟨q, rfl⟩ := quotJacobsonTopHom_surjective I.ringCon.mk' x
  obtain ⟨y, hy⟩ := h q
  exact ⟨quotJacobsonTopHom I.ringCon.mk' y, by rw [← map_mul, ← map_mul, ← hy]⟩

/-! ### Power series rings (`MP_14`) -/

/-- **`R⟦X⟧` is top regular whenever `R` is.**  DART-unrecorded (`METAPROP_000014` has no record
for `PROP_000031`).

Flagged as a likely-free follow-up when `DartLean/Slop/PowerSeries/PowerSeriesRegular.lean` was built, and it
is: `P_31` asks only that `R ⧸ J(R)` be von Neumann regular, and
`powerSeriesQuotJacobsonEquiv : R⟦X⟧ ⧸ J(R⟦X⟧) ≃+* R ⧸ J(R)` identifies the two tops, so
`vnr_of_ringEquiv` finishes it.

Sharp contrast with `P_14` (plain von Neumann regularity), for which `MP_14` is **false** for
every nontrivial `R` (`¬ MP_14 P_14`, via `X_pow_ne_X_pow_mul`): `X` is never `X·y·X`, but `X`
dies in the top since `X ∈ J(R⟦X⟧)`.  DART records `MP_12` false for `PROP_000031`. -/
@[dart_metaproperty]
theorem MP_14_P_31 : MP_14 P_31 := by
  dsimp [MP_14, P_31, RingProperty.left]
  intro R _ hR
  exact vnr_of_ringEquiv (powerSeriesQuotJacobsonEquiv (R := R)).symm hR

/-! ### `MP_13` (adic completion) is **TRUE** for `P_31` -/

/-- **`MP_13` is TRUE for `P_31` (top regular).**  DART-unrecorded.  `R̂ ⧸ J(R̂) ≃+* (R ⧸ I) ⧸
J(R ⧸ I)` (`NCAdicCompletion.quotJacobsonEquiv`), and `R ⧸ I` is top regular (`MP_4_P_31`). -/
@[dart_metaproperty]
theorem MP_13_P_31 : MP_13 P_31 := by
  intro R _ I _ hI hR
  have h : P_31.left (R ⧸ I) := NCAdicCompletion.left_quotient_of_MP_4 MP_4_P_31 I hI hR
  set e := NCAdicCompletion.quotJacobsonEquiv I
  intro x
  obtain ⟨y, hy⟩ := h (e x)
  refine ⟨e.symm y, e.injective ?_⟩
  rw [map_mul, map_mul, RingEquiv.apply_symm_apply, ← hy]

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP_16`): `P_31` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). Membership
`d ∈ J(R)` is encoded as `∀ r, 1 + r d` is a unit. -/
@[dart_metaproperty]
theorem MP_16_P_31 : MP_16 P_31 := by
  refine ⟨{.all (.ex (.all (.ex (.eqs {(1 + X 2 * (X 0 - X 0 * X 1 * X 0)) * X 3 - 1,
    X 3 * (1 + X 2 * (X 0 - X 0 * X 1 * X 0)) - 1}))))}, fun {R} _ _ ↦ ?_⟩
  have key : P_31.left R ↔ ∀ a : R, ∃ y, a - a * y * a ∈ Ring.jacobson R := by
    change (∀ x : R ⧸ Ring.jacobson R, ∃ y, x = x * y * x) ↔ _
    refine ⟨fun h a ↦ ?_, fun h x ↦ ?_⟩
    · obtain ⟨y, hy⟩ := h (Ideal.Quotient.mk _ a)
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨y, Ideal.Quotient.eq.mp (by simpa using hy)⟩
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, hy⟩ := h a
      exact ⟨Ideal.Quotient.mk _ y, by simpa using Ideal.Quotient.eq.mpr hy⟩
  simp only [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left, isUnit_iff_exists] at key
  simpa [EquationSystem.Realize, Fin.snoc, sub_eq_zero] using key

end MP16

end DartLean
