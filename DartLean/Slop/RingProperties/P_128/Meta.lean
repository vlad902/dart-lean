module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_128.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerCommQuotient
public import DartLean.Slop.Products.PiNilpotencyIndex
public import DartLean.Slop.Framework.LocalStalkEngines

@[expose] public section

namespace DartLean

universe u

/-! # Metaproperties of `P_128` ("rad-nil")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000128`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000128`).

`PROP_000128` ("rad-nil") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_128.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_128 : MP_10 P_128 := MP_10_of_isMulCommutative P_128 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000128`).

`PROP_000128` ("rad-nil") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_128.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_128 : MP_8 P_128 := MP_8_of_isMulCommutative P_128 fun ⟨h, _⟩ ↦ h

/-- **Any corner (`MP_7`).**  DART-unrecorded (`METAPROP_000007` has no record for
`PROP_000128`).

For a commutative `R` the corner `eRe` is the quotient `R ⧸ (1 - e)`
(`Corner.commQuotientEquiv`), so this is `MP_4` **restricted to complementary-idempotent
ideals** — and that restriction is essential:

> **rad-nil is *not* stable under arbitrary quotients.**  `R = ℤ_(p)[x]` is rad-nil, since
> `J(A[x]) = Nil(A)[x]` for every commutative `A` (Amitsur; Lam, *A First Course in
> Noncommutative Rings*, (5.1)), so `J(R) = 0 = Nil(R)`; but `R ⧸ (x) ≅ ℤ_(p)` is local with
> `J = pℤ_(p) ≠ 0 = Nil`.  So neither `MP_7_of_quotient_of_isMulCommutative` nor
> `MP_7_of_MP_15_of_isMulCommutative` applies here.  Nor does the localization bridge: DART
> itself records `METAPROP_000009` **false** for `PROP_000128` (`ℤ` is rad-nil, `ℤ_(p)` is not).

What makes the idempotent case work is that `Spec R = V(e) ⊔ V(1 - e)` is a *clopen* partition:
`e (1 - e) = 0`, so every prime contains exactly one of `e`, `1 - e`.  Concretely, the proof is
elementwise and needs no ideal theory beyond `Ring.mem_jacobson_iff`
(`x ∈ J(R) ↔ ∀ y, IsUnit (x y + 1)`):

* if `x̄ ∈ J(R ⧸ (1-e))` then `x e ∈ J(R)`, because an inverse of `(x z + 1)` *modulo* `1 - e`,
  say `u` with `e (x z + 1) u = e`, is completed to the honest inverse `e u + (1 - e)` of
  `x e z + 1` in `R` (expand: the cross terms die since `e (1 - e) = 0`);
* the hypothesis then makes `x e` nilpotent, `(x e)^{n+1} = x^{n+1} e = 0`, and since `ē = 1`
  in the quotient this says `x̄^{n+1} = 0`;
* the reverse inclusion `Nil ⊆ J` holds in every commutative ring (`nilradical_le_jacobson`).

The `e = 0` instance is covered: the zero ring has `J = Nil = ⊤`. -/
@[dart_metaproperty]
theorem MP_7_P_128 : MP_7 P_128 := by
  dsimp [MP_7, RingProperty.left]
  intro R _ e he h
  obtain ⟨hcomm, hrad⟩ := h
  let : CommRing R := IsMulCommutative.instCommRing
  refine P_128.well_defined (Corner.commQuotientEquiv he) ⟨inferInstance, ?_⟩
  set I : Ideal R := Ideal.span ({1 - e} : Set R) with hI
  have h2 : e * e = e := he.eq
  have hmke : Ideal.Quotient.mk I e = 1 := by
    have h0 : Ideal.Quotient.mk I ((1 : R) - e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Ideal.subset_span rfl)
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0.symm
  ext y
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    -- Step 1: `x * e` lies in the Jacobson radical of `R`.
    have hj : x * e ∈ Ring.jacobson R := by
      rw [Ring.mem_jacobson_iff]
      intro z
      rw [Ring.mem_jacobson_iff] at hy
      obtain ⟨v, hv⟩ := (hy (Ideal.Quotient.mk I z)).exists_right_inv
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective v
      have hmul : Ideal.Quotient.mk I ((x * z + 1) * u) = 1 := by
        rw [map_mul, map_add, map_mul, map_one]; exact hv
      -- `e u` is an honest inverse of `x e z + 1` after completing it by `1 - e`.
      have hkey : e * ((x * z + 1) * u) = e := by
        have hsub : Ideal.Quotient.mk I ((x * z + 1) * u - 1) = 0 := by
          rw [map_sub, hmul, map_one, sub_self]
        obtain ⟨d, hd⟩ :=
          Ideal.mem_span_singleton'.mp (hI ▸ Ideal.Quotient.eq_zero_iff_mem.mp hsub)
        have hz : e * (d * (1 - e)) = 0 := by
          calc e * (d * (1 - e)) = d * (e - e * e) := by ring
            _ = 0 := by rw [h2, sub_self, mul_zero]
        rw [hd] at hz
        linear_combination hz
      refine IsUnit.of_mul_eq_one (e * u + (1 - e)) ?_
      calc (x * e * z + 1) * (e * u + (1 - e))
          = (e * e) * (x * z * u) + x * z * (e - e * e) + e * u + (1 - e) := by ring
        _ = e * ((x * z + 1) * u) + (1 - e) := by rw [h2]; ring
        _ = e + (1 - e) := by rw [hkey]
        _ = 1 := by ring
    -- Step 2: hence `x * e` is nilpotent, and `x̄` is nilpotent in the quotient.
    have hnil : IsNilpotent (x * e) := by
      have hmem : x * e ∈ ({x : R | IsNilpotent x} : Set R) := by rw [← hrad]; exact hj
      simpa using hmem
    obtain ⟨n, hn⟩ := hnil
    refine ⟨n + 1, ?_⟩
    have hpow : (x * e) ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
    have hxe : x ^ (n + 1) * e = (x * e) ^ (n + 1) := by rw [mul_pow, he.pow_succ_eq]
    rw [← map_pow]
    have hq : Ideal.Quotient.mk I (x ^ (n + 1)) = Ideal.Quotient.mk I (x ^ (n + 1) * e) := by
      rw [map_mul, hmke, mul_one]
    rw [hq, hxe, hpow, map_zero]
  · intro hy
    exact nilradical_le_jacobson (R ⧸ I) (mem_nilradical.mpr hy)

/-! ## Products (`MP_5`/`MP_6`) — `MP_5` **TRUE**, `MP_6` **FALSE**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000128`). -/

/-- **Finite products — TRUE.**  Both sides of `J(R) = Nil(R)` are computed coordinatewise:
`J(∏ᵢRᵢ) = ∏ᵢJ(Rᵢ)` needs no finiteness (`PiIdeal.jacobson_pi`), and the *nilpotents* of a product
are the tuples of nilpotents precisely when the index type is finite — the sup of the finitely many
individual degrees is a single degree that kills the whole tuple
(`PiNilIndex.isNilpotent_pi_of_finite`).  That sup is exactly what breaks for `MP_6`. -/
@[dart_metaproperty]
theorem MP_5_P_128 : MP_5.{u} P_128 := by
  classical
  dsimp [MP_5, P_128, RingProperty.left]
  intro ι _ _ R _ hR
  cases nonempty_fintype ι
  choose hcomm hset using hR
  refine ⟨⟨⟨fun a b => funext fun i => (hcomm i).is_comm.comm (a i) (b i)⟩⟩, ?_⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hx
    rw [PiIdeal.jacobson_pi, Ideal.mem_pi] at hx
    refine PiNilIndex.isNilpotent_pi_of_finite fun i => ?_
    have := (Set.ext_iff.mp (hset i) (x i)).mp (by simpa using hx i)
    simpa using this
  · intro hx
    rw [PiIdeal.jacobson_pi]
    refine (Ideal.mem_pi _ _).mpr fun i => ?_
    have hxi : IsNilpotent (x i) := hx.map (Pi.evalRingHom R i)
    have := (Set.ext_iff.mp (hset i) (x i)).mpr (by simpa using hxi)
    simpa using this

/-! ### Quotient rings (`MP_4`) — REFUTED

DART-unrecorded (`METAPROP_000004` has no record for `PROP_000128`).  **A commutative ring whose radical is exactly its nilradical can have a quotient for which that fails.**

*The general principle.*  For any set `V` of variables, the polynomial ring `ℤ[X_v : v ∈ V]` is
**semiprimitive**: it is a domain, so its units are `ℤˣ = {±1}`, and if `f` lay in the radical then
`1 + f * f` would be a unit, forcing `f ^ 2 ∈ {0, -2}` — impossible for `f ≠ 0` (a square in a
polynomial ring over `ℤ` is either `0` or has positive degree, or is a nonnegative integer).  Since
every commutative ring `A` is a quotient of `ℤ[X_a : a ∈ A]` (send `X_a ↦ a`, which is onto), we get:

> **every commutative ring is a homomorphic image of a semiprimitive ring.**

Hence *no* property that (i) holds for every semiprimitive ring and (ii) fails for some commutative
ring can satisfy `MP_4`.  Properties whose whole content is "`J(R)` is small" — `P_6`, `P_21`,
`P_22`, `P_26`, `P_97`, `P_128` — are all of this shape.  (DART already records `METAPROP_000004`
false for `PROP_000006` with relation 13, which is the same phenomenon.)

*The witness.*  Take `A := ℤ_S`, the integers localized at the complement of `(2) ∪ (3)` — this is
DART's own **`RING_000055`**, a countable semilocal PID whose only maximal ideals are `2A` and `3A`,
so `J(A) = 6A` and `A ⧸ J(A) ≅ 𝔽₂ × 𝔽₃`.  Put `R := ℤ[X_a : a ∈ A]`, which surjects onto `A` by
`X_a ↦ a` with proper kernel, and has `J(R) = ⊥`.

DART's ring table already records `RING_000055` as **failing** `PROP_000021`, `PROP_000022`,
`PROP_000026`, `PROP_000097` and `PROP_000128` — so this one quotient refutes `MP_4` for all five
at once, and the refutation is consistent with DART's own data.

`P_128` is a `commutative_only` property, so `P_128.left` is `IsMulCommutative` together with
`(J(R) : Set R) = {x | IsNilpotent x}`; both rings here are commutative, so that conjunct is
harmless.  `P_128 R` holds because `J(R) = ⊥ = {0}` and `R` is a domain, hence reduced, so its
nilpotents are exactly `{0}`.  `P_128 A` fails because `J(A) = 6A ≠ {0}` while `A` is a domain, so
its set of nilpotents is `{0}`.  So `MP_4 P_128` is **false**.

No Lean theorem is stated: formalizing `J(ℤ[X_v]) = ⊥` for an infinite variable set plus the
surjection onto the witness would be a large amount of machinery for a fact that is not in doubt.
Anything asserting `MP_4 P_128` is false. -/

/-- **Amitsur's theorem, commutative case.**  For *any* commutative ring `R`,
`J(R[X]) = Nil(R[X])`, i.e. `R[X]` is always rad-nil — no hypothesis on `R` at all.

This is the commutative shadow of Amitsur's `J(R[X]) = N[X]` with `N = J(R[X]) ∩ R` nil (Lam,
*A First Course in Noncommutative Rings*, Thm. 5.10; Amitsur, *Canad. J. Math.* **8** (1956)
355–361).  The noncommutative statement is a genuine wall for this repo (see the `P_6`/`P_21`/
`P_22`/`P_26` entries in the `MP_12` column), but the commutative case needs none of it: Mathlib's
`Polynomial.isUnit_iff_coeff_isUnit_isNilpotent` (a polynomial over a commutative ring is a unit
iff its constant term is a unit and all higher coefficients are nilpotent) does all the work.

`⊆`: if `f ∈ J(R[X])` then `1 - f·X` is a unit, so every coefficient of `f·X` above degree `0` —
that is, every coefficient of `f` — is nilpotent, hence `f` is nilpotent
(`Polynomial.isNilpotent_iff`).  `⊇`: nilpotents always lie in the Jacobson radical. -/
theorem jacobson_polynomial_eq_setOf_isNilpotent (R : Type*) [CommRing R] :
    (Ring.jacobson (Polynomial R) : Set (Polynomial R)) =
      {f : Polynomial R | IsNilpotent f} := by
  ext f
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hf
    have hu : IsUnit (f * (-Polynomial.X) + 1) := Ring.mem_jacobson_iff.mp hf _
    rw [Polynomial.isNilpotent_iff]
    intro i
    have h2 := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp hu).2 (i + 1)
      (Nat.succ_ne_zero i)
    have hc : (f * (-Polynomial.X) + 1).coeff (i + 1) = -(f.coeff i) := by
      rw [mul_neg, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_mul_X,
        Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero i), add_zero]
    rw [hc] at h2
    simpa using h2.neg
  · intro hf
    refine Ring.mem_jacobson_iff.mpr fun y ↦ ?_
    exact ((Commute.all f y).isNilpotent_mul_right hf).isUnit_add_one

/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000128`).

`MP_12 P_128` holds **vacuously strongly**: by `jacobson_polynomial_eq_setOf_isNilpotent` above,
`R[X]` is rad-nil for *every* commutative ring `R`, whether or not `R` itself is.  So the
hypothesis `P_128 R` is not used at all beyond supplying commutativity.

The recorded facts around `PROP_000128` include
`METAPROP_000003` (subrings) and `METAPROP_000009` (localizations) both **false**, so `P_128` is a
fragile property; `METAPROP_000012` is the opposite extreme — unconditionally true. -/
@[dart_metaproperty]
theorem MP_12_P_128 : MP_12 P_128 := by
  dsimp [MP_12, P_128, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, _⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, jacobson_polynomial_eq_setOf_isNilpotent R⟩

/-! ### Power series (`METAPROP_000014`) — **REFUTED.**

**Derived by the closure**: `¬ MP_14 P_128` (witness `ℚ`).

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000128`).

The polynomial and power series columns point in exactly opposite directions here, for the reason
already catalogued in `DartLean/Slop/PowerSeries/PowerSeriesJacobson.lean`: `J(R[X])` is always *nil*
(Amitsur), whereas `J(R⟦X⟧)` is always *large* — `mem_jacobson_powerSeries_iff` says
`f ∈ J(R⟦X⟧) ↔ constantCoeff f ∈ J(R)`, so `X ∈ J(R⟦X⟧)` for **every** ring `R`
(`X_mem_jacobson_powerSeries`).  But `X` is not nilpotent in `R⟦X⟧` whenever `R` is nontrivial
(`not_isNilpotent_X_powerSeries`), since `coeff n (Xⁿ) = 1 ≠ 0`.

So `Nil(R⟦X⟧) ⊊ J(R⟦X⟧)` for every nontrivial `R`, and *any* nontrivial rad-nil commutative ring
is a counterexample: e.g. `R = ULift ℚ` (or `ℤ`, DART's `RING_000005`), where `J(R) = 0 = Nil(R)`
so `P_128 R` holds, while `X ∈ J(R⟦X⟧) \ Nil(R⟦X⟧)` so `P_128 R⟦X⟧` fails.

Anything asserting `MP_14 P_128` is false.  (Contrast `MP_12_P_128` above, which
is true for *every* commutative `R`.) -/

/-- **`MP_11` ("is local") is TRUE for `P_128` (rad-nil).**  DART-unrecorded.  A *local* rad-nil
ring has nil maximal ideal, hence is zero-dimensional; so if every stalk is rad-nil, `R` is
zero-dimensional (`krullDimLE_zero_of_forall_maximal`), and then `J(R) = Nil(R)`
(`Ring.jacobson_eq_nilradical_of_krullDimLE_zero`). -/
@[dart_metaproperty]
theorem MP_11_P_128 : MP_11 P_128 := by
  dsimp only [MP_11]
  intro R _ _ H
  have h0 : Ring.KrullDimLE 0 R := krullDimLE_zero_of_forall_maximal fun m hm => by
    obtain ⟨_, hP⟩ := @H m hm.isPrime
    refine krullDimLE_zero_of_isLocalRing_of_jacobson_nil fun x hx => ?_
    rw [Ideal.jacobson_bot] at hx
    exact (Set.ext_iff.mp hP x).mp hx
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  ext x
  change x ∈ Ring.jacobson R ↔ IsNilpotent x
  rw [Ring.jacobson_eq_nilradical_of_krullDimLE_zero R, mem_nilradical]

end DartLean
