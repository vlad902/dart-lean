module

public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingTheorems.T_552
public import DartLean.Slop.RingTheorems.T_555
public import DartLean.Slop.Injectivity.UtumiAnnihilatorSplitting
public import DartLean.Slop.RingTheorems.T_89

@[expose] public section

universe u

namespace DartLean

/-! # Semi-Artinian + *continuous* ⟹ perfect: a strengthening of `LOG_000553`

DART's `LOG_000553` reads *"semi-Artinian on the right AND self-injective on the left or right
`===>` perfect on the left"*, formalized here (with this repo's mirroring) as

```lean
theorem T_553_mirror : P_177.left R ∧ (P_80.left R ∨ P_80.right R) → P_82.right R
```

The disjunct on which the sides of the two hypotheses *agree* — `P_80.left`, i.e. DART's
"self-injective on the right", the same side as `PROP_000177` — needs strictly less than
self-injectivity.  Reading the proof in `DartLean/Slop/RingTheorems/T_553.lean`, left
self-injectivity of `R` is used only twice, and only through `S := R ⧸ J(R)`:

* `S` is von Neumann regular (Utumi);
* `S` is left CS (Utumi).

Both already hold for a **continuous** ring (`P_92` = `IsCSRing` ∧ `IsC2Ring`, DART
`PROP_000092`): CS + C2 makes `R` semiregular (`isSemiregularRing_of_isCSRing_of_isC2`), whence
`S` is regular (`isVonNeumannRegular_quotient_of_isSemiregularRing`), and `S` is left CS by
`CleanContinuous.isCSRing_quotient_jacobson`.  The socle input
`socle_eq_top_of_isCSRing_of_semiArtinian` then applies unchanged.

Since a left self-injective ring is left continuous (`DartLean.T_89`), this genuinely
generalises the `P_80.left` disjunct of `T_553`.  It does **not** generalise the `P_80.right`
disjunct: that one is proved by Baer interpolation for `Rᵐᵒᵖ`, and the socle argument used here
needs the CS condition on the *same* side as the semi-Artinian hypothesis.
-/

variable {R : Type u} [Ring R]

/-- **`R ⧸ J(R)` is semisimple for a left continuous, (left) semi-Artinian ring.**

The `P_80.left` half of `T_553` with "left self-injective" weakened to "left continuous". -/
theorem isSemisimpleRing_quotient_jacobson_of_semiArtinian_of_continuous
    (hsemiart : P_177.left R) (hcs : IsCSRing R) (hC2 : IsC2Ring R) :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  have hsaS : P_177.left (R ⧸ Ring.jacobson R) := p177_quotient _ hsemiart
  have hsemiprime : ∀ a : R ⧸ Ring.jacobson R, (∀ r, a * r * a = 0) → a = 0 :=
    DartLean.Goldie.semiprime_of_jacobson_eq_bot (Ring.jacobson_quotient_jacobson R)
  have hess : ∀ K : Ideal (R ⧸ Ring.jacobson R), K ≠ ⊥ →
      Ring.socle (R ⧸ Ring.jacobson R) ⊓ K ≠ ⊥ := T_552_mirror hsaS
  have hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R) :=
    isVonNeumannRegular_quotient_of_isSemiregularRing
      (isSemiregularRing_of_isCSRing_of_isC2 hcs hC2)
  have htop : Ring.socle (R ⧸ Ring.jacobson R) = ⊤ :=
    socle_eq_top_of_isCSRing_of_semiArtinian hreg hsemiprime
      (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg)
      (CleanContinuous.isCSRing_quotient_jacobson hcs hC2) hsaS hess
  exact (socle_eq_top_iff_isSemisimpleRing _).mp htop

/-- **The strengthened rule**: *(left) semi-Artinian + (left) continuous ⟹ (right) perfect.*

`P_92.left R ∧ P_177.left R → P_82.right R`, i.e. in DART's own spelling *"semi-Artinian on the
right AND continuous on the right `===>` perfect on the left"*.  This implies the same-side
disjunct of `LOG_000553`, since a self-injective ring is continuous.

The T-nilpotence conjunct of `P_82.right` follows from semi-Artinianity alone, as
`T_555_mirror`, and the semilocal conjunct is
`isSemisimpleRing_quotient_jacobson_of_semiArtinian_of_continuous`. -/
theorem semiArtinian_continuous_perfect (h : P_92.left R ∧ P_177.left R) : P_82.right R := by
  obtain ⟨hcont, hsemiart⟩ := h
  obtain ⟨hcs, hC2⟩ := (p92_left_iff R).mp hcont
  refine ⟨?_, T_555_mirror hsemiart⟩
  refine (SymmetricRingProperty.symmetric_iff R P_24).mp ?_
  change IsArtinianRing (R ⧸ Ring.jacobson R)
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_of_semiArtinian_of_continuous hsemiart hcs hC2
  infer_instance

/-- The `P_80.left` disjunct of `T_553` is a special case of `semiArtinian_continuous_perfect`. -/
theorem p82_right_of_p177_left_of_p80_left (hsemiart : P_177.left R) (hinj : P_80.left R) :
    P_82.right R :=
  semiArtinian_continuous_perfect ⟨DartLean.T_89 hinj, hsemiart⟩

end DartLean
