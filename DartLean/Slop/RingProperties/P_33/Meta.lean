module

public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.Products.PiUpperTriangular
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

namespace DartLean

universe u

/-! # Metaproperties of `P_33` (NI ring: nilpotents form a two-sided ideal)

DART records `PROP_000033` as having `MP_3` (subrings), `MP_5` (finite products), and `MP_10`
(center, via the `MP_10_of_MP_3` bridge). Notably `MP_6` (*arbitrary* products) is **not** recorded
by DART for this property (no `METAPROP_000006` entry at all in
`dart_data/db/ringapp/property/PROP_000033/metaproperties.yaml`), and for good reason: the
finite-product argument below crucially uses `Finset.sup` to find a single exponent that works
uniformly across all (finitely many) coordinates, and there is no reason such a uniform bound
should exist across an *infinite* family (e.g. one coordinate could need arbitrarily large
nilpotency-closure exponents as the index grows). We do not attempt `MP_6` here. -/

/-- Given a nilpotent value at each index of a *finite* index type, produces a single exponent
that kills every one of them (`Finset.sup` of the per-index nilpotency-witnessing exponents). This
is exactly the step that needs `Finite ι` — it has no analogue for an infinite index type. -/
private theorem exists_uniform_exponent {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, MonoidWithZero (R i)] {x : ∀ i, R i} (h : ∀ i, IsNilpotent (x i)) :
    ∃ K, ∀ i, x i ^ K = 0 := by
  classical
  cases nonempty_fintype ι
  exact ⟨Finset.univ.sup (fun i => (h i).choose),
    fun i => pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ i)) (h i).choose_spec⟩

/-- **Subrings.** Nilpotency of a subring element `x` is equivalent to nilpotency of its value
`x.1` (via `IsNilpotent.map_iff` along the injective inclusion `S.subtype`), so each conjunct of
`P_33` transfers directly from `R` to `S`. -/
@[dart_metaproperty]
theorem MP_3_P_33 : MP_3 P_33 := by
  dsimp [MP_3, P_33, RingProperty.left]
  intro R _ S hR
  obtain ⟨hadd, hleft, hright⟩ := hR
  have hnil : ∀ x : S, IsNilpotent x ↔ IsNilpotent x.val :=
    fun x => (IsNilpotent.map_iff S.subtype_injective).symm
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb
    rw [hnil] at ha hb ⊢
    exact hadd a.val b.val ha hb
  · intro a r ha
    rw [hnil] at ha ⊢
    exact hleft a.val r.val ha
  · intro a r ha
    rw [hnil] at ha ⊢
    exact hright a.val r.val ha

/-- **The center.** A free specialization of `MP_3_P_33` via the generic `MP_10_of_MP_3` bridge:
the center is itself a subring. -/
@[dart_metaproperty]
theorem MP_10_P_33 : MP_10 P_33 := MP_10_of_MP_3 MP_3_P_33

/-- **Finite products.** Each conjunct of `P_33` is proved componentwise using
`exists_uniform_exponent` to promote the (a priori different, per-coordinate) nilpotency-closure
exponents to a single global one. -/
@[dart_metaproperty]
theorem MP_5_P_33 : MP_5 P_33 := by
  dsimp [MP_5, P_33, RingProperty.left]
  intro ι _ _ R _ hR
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb
    have ha' : ∀ i, IsNilpotent (a i) := fun i => ha.map (Pi.evalRingHom R i)
    have hb' : ∀ i, IsNilpotent (b i) := fun i => hb.map (Pi.evalRingHom R i)
    have hab : ∀ i, IsNilpotent ((a + b) i) := fun i => (hR i).1 (a i) (b i) (ha' i) (hb' i)
    obtain ⟨K, hK⟩ := exists_uniform_exponent hab
    exact ⟨K, funext fun i => by simpa using hK i⟩
  · intro a r ha
    have ha' : ∀ i, IsNilpotent (a i) := fun i => ha.map (Pi.evalRingHom R i)
    have hra : ∀ i, IsNilpotent ((r * a) i) := fun i => (hR i).2.1 (a i) (r i) (ha' i)
    obtain ⟨K, hK⟩ := exists_uniform_exponent hra
    exact ⟨K, funext fun i => by simpa using hK i⟩
  · intro a r ha
    have ha' : ∀ i, IsNilpotent (a i) := fun i => ha.map (Pi.evalRingHom R i)
    have har : ∀ i, IsNilpotent ((a * r) i) := fun i => (hR i).2.2 (a i) (r i) (ha' i)
    obtain ⟨K, hK⟩ := exists_uniform_exponent har
    exact ⟨K, funext fun i => by simpa using hK i⟩

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000033`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_33` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_33 : MP_7 P_33 := by
  dsimp [MP_7, P_33, RingProperty.left]
  intro R _ e he h
  obtain ⟨hadd, hleft, hright⟩ := h
  refine ⟨fun a b ha hb ↦ ?_, fun a r ha ↦ ?_, fun a r ha ↦ ?_⟩
  · exact (Corner.isNilpotent_coe_iff he).1
      (hadd a.val b.val ((Corner.isNilpotent_coe_iff he).2 ha) ((Corner.isNilpotent_coe_iff he).2 hb))
  · exact (Corner.isNilpotent_coe_iff he).1
      (hleft a.val r.val ((Corner.isNilpotent_coe_iff he).2 ha))
  · exact (Corner.isNilpotent_coe_iff he).1
      (hright a.val r.val ((Corner.isNilpotent_coe_iff he).2 ha))

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000033`).

Nilpotence in `eRe` is nilpotence in `R` (`Corner.isNilpotent_coe_iff`), and the corner shares
`R`'s `+` and `*`, so each of the three closure conditions defining an NI ring restricts from `R`
to `eRe` verbatim.  (The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_33 : MP_8 P_33 := MP_8_of_MP_7 MP_7_P_33

/-! ### Localizations (`MP_9`) -/

/-- Every commutative ring is an NI ring: its nilpotent elements are exactly the nilradical, an
ideal.  Elementwise this is `Commute.isNilpotent_add` together with the two multiplication
closure rules, all of which hold in a commutative ring with no hypothesis. -/
theorem P_33_of_isMulCommutative (R : Type u) [Ring R] (hc : IsMulCommutative R) :
    P_33 R := by
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨fun a b ha hb => (Commute.all a b).isNilpotent_add ha hb,
    fun a r ha => ?_, fun a r ha => ?_⟩
  · exact (Commute.all r a).isNilpotent_mul_left ha
  · exact (Commute.all a r).isNilpotent_mul_right ha

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000033`).

Degenerate but real: `MP_9` only ever evaluates a property on *commutative* rings, where the set
of nilpotents is the nilradical and is an ideal outright, so `Localization S` is an NI ring with
the hypothesis on `R` never used.  (The "commutative shadow" of "NI" is "all commutative rings".)
See `DartLean.MP_9_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_9_P_33 : MP_9 P_33 :=
  MP_9_of_forall_isMulCommutative P_33 P_33_of_isMulCommutative

/-! ### `MP_11`, `MP_15` — both free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated algebras) each conclude the
property for a **commutative** ring, so a property enjoyed by *every* commutative ring gets both
for free, with the hypothesis entirely unused.  Since the property (2-primal / NI) holds for every
commutative ring (`P_33_of_isMulCommutative`), this closes both DART-unrecorded pairs.  `MP_13` is
*not* free: the completion `NCAdicCompletion` of a noncommutative ring need not be commutative,
and it is refuted (`not_MP_13_P_33` in `MetaRefutations.lean`). -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000033`).  Degenerate, exactly as `MP_9_P_33`/`MP_10_P_33`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_33 : MP_11 P_33 :=
  MP_11_of_forall_isMulCommutative P_33 P_33_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000033`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_33 : MP_15 P_33 :=
  MP_15_of_forall_isMulCommutative P_33 P_33_of_isMulCommutative

/-! ### Arbitrary products (`MP_6`) — **REFUTED**

DART-unrecorded (`METAPROP_000006` has no record for `PROP_000033`).  The file header above conjectured this; here is the witness.

The obstruction is exactly the one `MP_5_P_33` sidesteps with `Finset.sup`: `IsNilpotent` in
`∏ R i` demands a **single** exponent killing every coordinate at once.  A family of NI rings whose
nilpotency indices grow without bound therefore has a product in which two nilpotent elements can
have a non-nilpotent sum, even though each *factor* keeps its nilpotents closed under addition.

The family is `UT_{d+1}(𝔽₂)`, upper triangular matrices of growing size
(`DartLean/Slop/Products/PiUpperTriangular.lean`).  Each is NI because its nilpotent elements are precisely
the kernel of the diagonal ring homomorphism `UT_n → 𝔽₂ⁿ` (a matrix with zero diagonal is strictly
upper triangular, hence nilpotent; conversely a nilpotent matrix has nilpotent, hence zero,
diagonal entries).  In the `d`-th factor the even and odd halves `a_d`, `b_d` of the shift matrix
satisfy `a_d ^ 2 = b_d ^ 2 = 0` while `(a_d + b_d) ^ d ≠ 0`, so the tuples `a`, `b` are nilpotent
of *uniform* index `2` in the product while `a + b` is not nilpotent at all.

Note that the `PiNilpotencyIndex` family `ℤ/2^{i+1}` cannot serve here: those factors are
commutative, and a product of *commutative* NI rings is always NI, by the binomial theorem. -/

/-- **The product of the family is not NI**: `a` and `b` are nilpotent of uniform index `2`, but
`a + b` has unbounded index across the coordinates, hence is not nilpotent. -/
theorem not_P_33_UTProd : ¬ P_33 UpperTri.UTProd.{u} := fun h =>
  UpperTri.not_isNilpotent_evenElt_add_oddElt.{u}
    (h.1 _ _ UpperTri.isNilpotent_evenElt UpperTri.isNilpotent_oddElt)

end DartLean
