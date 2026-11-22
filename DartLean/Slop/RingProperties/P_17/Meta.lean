module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.RingProperties.P_16.Meta
public import DartLean.Slop.RingProperties.P_9.Meta
public import DartLean.Slop.RingTheorems.T_145

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_17` (fully prime)

DART records `MP_4` (quotient rings) — the only positive metaproperty fact for `PROP_000017`.

Identical shape to `P_16`'s `MP_4_P_16` (see that file's docstring): `P_17 R` says "every proper
two-sided ideal `I` of `R` has `P_9 (R ⧸ I.asIdeal)`", so `MP_4_P_17` reduces to the same
correspondence-theorem bookkeeping (`DartLean/Slop/Framework/QuotientCorrespondence.lean`), just with `P_9`
in place of `P_11`. -/

/-- **Quotients of fully-prime rings are fully prime.** Pure isomorphism-theorem bookkeeping via
`DartLean/Slop/Framework/QuotientCorrespondence.lean`; no ring theory specific to primeness is needed beyond
`P_9`'s own `well_defined`. -/
@[dart_metaproperty]
theorem MP_4_P_17 : MP_4 P_17 := by
  dsimp [MP_4, P_17]
  intro R _ I _ h K hK
  have hI' : TwoSidedIdeal.comap I.ringCon.mk' K ≠ ⊤ := TwoSidedIdeal.comap_mk'_ne_top hK
  exact P_9.well_defined (TwoSidedIdeal.quotientQuotientEquiv I K) (h _ hI')

/-! ### The centre (`MP_10`) -/

/-- **The centre of a fully prime ring is fully prime.**  DART-unrecorded (`METAPROP_000010` has
no record for `PROP_000017`).

The centre is in fact a **field** (or the zero ring, when `R` is trivial):

* fully prime ⟹ fully semiprime, so `Z(R)` is von Neumann regular by `MP_10_P_16`'s engine
  (`isVonNeumannRegular_central_of_p16` + `isVonNeumannRegular_center_of_forall_central`);
* taking `I = ⊥` in the hypothesis says `R` is a **prime** ring, so `Z(R)` has no zero divisors by
  the already-formalized `MP_10_P_9` ("the centre of a prime ring is a domain");
* a commutative von Neumann regular ring without zero divisors is a field: `a = a x a` gives
  `a * (x * a - 1) = 0`, so `x * a = 1` unless `a = 0`.

And a field is fully prime: its only proper two-sided ideal is `⊥`, and from `a * b ∈ ⊥` with
`a ≠ 0` we get `b = a⁻¹ (a b) ∈ ⊥`.  (The zero-ring case never needs the hypothesis: there every
ideal is `⊤`, so the quantifier is vacuous.)

Classical: a fully prime ring has its ideals linearly ordered and, being prime with all ideals
idempotent, has a regular centre; cf. J. Lambek, *Lectures on Rings and Modules*, §4.3, and
Blair's characterisation of fully prime rings. -/
@[dart_metaproperty]
theorem MP_10_P_17 : MP_10 P_17 := by
  dsimp [MP_10, RingProperty.left]
  intro R _ h
  have hZ : IsVonNeumannRegular (Subring.center R) :=
    isVonNeumannRegular_center_of_forall_central
      (isVonNeumannRegular_central_of_p16 (DartLean.T_145 h))
  intro I hI
  rw [prime_quotient_iff]
  intro a b hab
  by_cases ha : a = 0
  · exact Or.inl (ha ▸ I.zero_mem)
  -- `a ≠ 0` forces `R` to be nontrivial, so `⊥ ≠ ⊤` and the hypothesis applies at `I = ⊥`
  have hnt : (⊥ : TwoSidedIdeal R) ≠ ⊤ := by
    intro hbot
    refine ha (Subtype.ext ?_)
    have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := hbot ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_bot] at h1
    have : (a : R) = (a : R) * 1 := by rw [mul_one]
    rw [h1, mul_zero] at this
    simpa using this
  have hP9R : P_9 R := by
    intro x y hxy
    have := (prime_quotient_iff _).mp (h ⊥ hnt) x y (fun r => by
      rw [TwoSidedIdeal.mem_bot]; exact hxy r)
    rwa [TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot] at this
  have hP9Z : P_9 (Subring.center R) := MP_10_P_9 hP9R
  -- `a` is a unit of the centre
  obtain ⟨x, hx⟩ := hZ a
  have hunit : x * a = 1 := by
    rcases hP9Z a (x * a - 1) (fun r => by
      have : a * r * (x * a - 1) = r * (a * (x * a) - a) := by ring
      rw [this, ← mul_assoc, ← hx]; ring) with h0 | h0
    · exact absurd h0 ha
    · linear_combination (norm := ring_nf) h0
  refine Or.inr ?_
  have hb : b = (x * (a * b)) := by rw [← mul_assoc, hunit, one_mul]
  rw [hb]
  exact I.mul_mem_left _ _ (by simpa using hab 1)

/-! ### Localizations (`MP_9`) -/

/-- **The commutative shadow of "fully prime" is "field".**  For a nontrivial commutative `R`,
`P_17 R` forces `R` to be a field: `P_17 ⟹ P_16` gives a weak inverse `a = a x a` for every `a`
(`isVonNeumannRegular_of_p16`), and taking `I = ⊥` in the hypothesis says `R` is a prime ring,
which for `a ≠ 0` turns `a * r * (x a - 1) = 0` into `x a = 1`.

(The nontriviality hypothesis cannot be dropped: the zero ring satisfies `P_17` vacuously — every
ideal there is `⊤` — but is not a field.  It is also exactly why `MP_9_of_isField` is *not*
applicable here: `P_17` does not imply `IsField` for general rings either, since every simple ring,
e.g. `M₂(k)`, is fully prime.) -/
theorem isField_of_p17 {R : Type u} [CommRing R] [Nontrivial R] (h : P_17 R) : IsField R := by
  have hnt : (⊥ : TwoSidedIdeal R) ≠ ⊤ := by
    intro hbot
    have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := hbot ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_bot] at h1
    exact one_ne_zero h1
  have hP9R : P_9 R := by
    intro x y hxy
    have := (prime_quotient_iff _).mp (h ⊥ hnt) x y (fun r => by
      rw [TwoSidedIdeal.mem_bot]; exact hxy r)
    rwa [TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot] at this
  have hreg : IsVonNeumannRegular R := isVonNeumannRegular_of_p16 (DartLean.T_145 h)
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨x, hx⟩ := hreg a
  rcases hP9R a (x * a - 1) (fun r => by linear_combination (norm := ring_nf) (-r) * hx) with
    h0 | h0
  · exact absurd h0 ha
  · exact ⟨x, by linear_combination h0⟩

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000017`).

The "commutative shadow" route, as for `P_2`/`P_3`/`P_4`: `MP_9` only ever evaluates a
property on *commutative* rings, and there `P_17` means "`R` is a field" (`isField_of_p17`).
`Nontrivial (Localization S)` forces `0 ∉ S` (`zero_notMem_of_nontrivial_localization`), hence
also `Nontrivial R`, hence `S` consists of units and `IsLocalization.atUnits` identifies
`Localization S` with `R` itself.  Bourbaki, *Commutative Algebra* II §2 no. 1; the fully-prime
side is Lambek, *Lectures on Rings and Modules*, §4.3. -/
@[dart_metaproperty]
theorem MP_9_P_17 : MP_9 P_17 := by
  dsimp [MP_9, RingProperty.left]
  intro R _ S _ h
  have h0 : (0 : R) ∉ S := zero_notMem_of_nontrivial_localization S
  have hR : Nontrivial R := by
    rcases subsingleton_or_nontrivial R with hs | hn
    · exact absurd ((Subsingleton.elim (0 : R) 1) ▸ S.one_mem) h0
    · exact hn
  exact P_17.well_defined
    (IsLocalization.atUnits R S (S := Localization S)
      (le_isUnit_submonoid_of_isField (isField_of_p17 h) S)).toRingEquiv h

/-! ### Arbitrary idempotent corners (`MP_7`)

DART-unrecorded (`METAPROP_000007` has no record for `PROP_000017`).  **True, with no fullness hypothesis**, by exactly the engine built for `P_16`
(`Corner.push`, `DartLean/Slop/Matrix/CornerMorita.lean`'s `TwoSidedIdeals` section): the two proofs
differ only in whether the Peirce expansion `a₁ r b₁ = (a · proj r · b)₁` is applied with `b = a`
(semiprime) or with an independent `b` (prime). -/

/-- **`MP_7` for `P_17` (fully prime), for an *arbitrary* idempotent.**  Given a proper two-sided
ideal `J` of `eRe` and `a, b ∈ eRe` with `a (eRe) b ⊆ J`, push `J` forward to the proper two-sided
ideal `push J` of `R`; `a R b ⊆ push J` by `Corner.mem_push_of_corner_mul`, `P_17 R`
splits, and `Corner.mem_of_val_mem_push` brings the winning side back down to `J`.

Classical background: the two-sided ideal lattices of `R` and `eRe` are related by the adjoint pair
`J ↦ push J`, `I ↦ e I e`, and primeness of ideals is preserved in both directions; see Lam,
*A First Course in Noncommutative Rings*, GTM **131**, §10, and Lambek, *Lectures on Rings and
Modules*, §4.3. -/
@[dart_metaproperty]
theorem MP_7_P_17 : MP_7 P_17 := by
  dsimp [MP_7, RingProperty.left]
  intro R _ e idem hR J hJ
  rw [prime_quotient_iff]
  intro a b hab
  have hsplit := (prime_quotient_iff _).mp (hR _ (Corner.push_ne_top idem hJ)) a.val b.val
    (fun r => Corner.mem_push_of_corner_mul idem hab r)
  rcases hsplit with h | h
  · exact Or.inl (Corner.mem_of_val_mem_push idem h)
  · exact Or.inr (Corner.mem_of_val_mem_push idem h)

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_17` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_17 : MP_8 P_17 := MP_8_of_MP_7 MP_7_P_17

universe u

/-! ### Matrix rings (`MP_2`) and Morita invariance (`MP_1`) -/

/-- **Matrix rings** (`MP_2`).  DART-unrecorded (`METAPROP_000002` has no record for
`PROP_000017`).

Same two inputs as `MP_2_P_16`, with "prime" in place of "semiprime":

* every proper two-sided ideal of `Mₙ(R)` is `Mₙ(I)` for a proper `I` of `R`, by Mathlib's order
  isomorphism `TwoSidedIdeal.orderIsoMatrix` (packaged as `MatrixPrimeIdeal.exists_eq_matrix`);
* `Mₙ(I)` is prime whenever `I` is (`MatrixPrimeIdeal.prime_matrix`, Lam, *A First Course in
  Noncommutative Rings*, GTM 131, §10; McConnell–Robson, *Noncommutative Noetherian Rings*, §1.1):
  the matrix units give `A i j * x * B k l ∈ I` for all indices at once, so if some entry
  `A i₀ j₀ ∉ I` then primeness of `I` forces every entry of `B` into `I`.

`prime_quotient_iff` (`P_17/Def.lean`) converts between `P_9` of the quotient and the elementwise
ideal-membership form used above. -/
@[dart_metaproperty]
theorem MP_2_P_17 : MP_2 P_17 := by
  dsimp [MP_2, P_17, RingProperty.left]
  intro R _ m hm hR J hJ
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨I, rfl, hprop⟩ := MatrixPrimeIdeal.exists_eq_matrix J
  refine (prime_quotient_iff _).mpr fun A B hAB ↦ ?_
  exact MatrixPrimeIdeal.prime_matrix I
    ((prime_quotient_iff I).mp (hR I (hprop hJ))) A B hAB

/-- **Morita invariance** (`MP_1`).  DART-unrecorded (`METAPROP_000001` has no record for
`PROP_000017`).

Free from `MP_2_P_17` and `MP_8_P_17` via the generic `MP_1_of_MP_2_and_MP_8` bridge
(`DartLean/Slop/Matrix/Morita.lean`): a ring Morita equivalent to `R` is isomorphic to a *full* corner of
some `Mₙ(R)`. -/
@[dart_metaproperty]
theorem MP_1_P_17 : MP_1 P_17 := MP_1_of_MP_2_and_MP_8 MP_2_P_17 MP_8_P_17

/-! ### `MP_13` (adic completion) is **TRUE** for `P_17` -/

/-- **`MP_13` is TRUE for `P_17` (fully prime).**  DART-unrecorded.  Fully prime implies fully
semiprime (`T_145`), so every two-sided ideal is idempotent (`mul_self_eq_of_P_16`) and the
completion is `R ⧸ I` (`MP_13_of_MP_4_of_mul_self`), fully prime by `MP_4_P_17`. -/
@[dart_metaproperty]
theorem MP_13_P_17 : MP_13 P_17 :=
  DartLean.MP_13_of_MP_4_of_mul_self MP_4_P_17 fun hA I _ hI =>
    mul_self_eq_of_P_16 (T_145 hA) I hI

end DartLean
