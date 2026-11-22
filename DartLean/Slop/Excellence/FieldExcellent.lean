module

public import DartLean.Slop.Excellence.Excellence
public import DartLean.Slop.Excellence.UniversallyJapanese
public import DartLean.Slop.RingProperties.P_132.Meta

@[expose] public section

namespace DartLean

universe u

/-! # A field is excellent, and excellence ascends to its finite-type algebras

Every DART ring of the shape `k[x₁,…,x_n]/I` for a field `k` is recorded as Jacobson, catenary,
universally catenary, universally Japanese, excellent, …  All of those come from one place: a
field is an excellent ring, and each of the three conjuncts of excellence (G-ring, J-2,
universally catenary) ascends along a finite-type ring map, hence to any finitely generated
algebra over a field and to any of its quotients.

The base cases are all already available in this repo:

* **G-ring** and **J-2**: a field is a Noetherian *complete local* ring (its maximal ideal is
  `⊥`, and `IsAdicComplete ⊥` is automatic), so `isGrothendieckRing_of_isAdicComplete` and
  `DartLean.IsJ2.of_isAdicComplete` (Stacks 07PX(2)/07PJ(2)) apply verbatim.
* **Universally catenary**: a field is Artinian local, hence Cohen-Macaulay
  (`isCohenMacaulayLocalRing_of_isRegularLocalRing`), and a Noetherian Cohen-Macaulay ring is
  universally catenary (`isUniversallyCatenaryRing_of_isCohenMacaulayRing`, Matsumura 17.9).

The ascent steps are `IsGrothendieckRing.of_finiteType` (Stacks 07PV — Grothendieck's theorem),
`IsJ2.of_finiteType` (Stacks 07QU) and `IsUniversallyCatenaryRing.of_finiteType`.
-/

variable (K : Type u) [Field K]

/-- A field is its own `⊥`-adic completion, so it is a complete Noetherian local ring. -/
theorem isAdicComplete_maximalIdeal_of_field :
    IsAdicComplete (IsLocalRing.maximalIdeal K) K := by
  rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance

/-- A field is Cohen-Macaulay. -/
theorem isCohenMacaulayRing_of_field : IsCohenMacaulayRing K :=
  have : IsCohenMacaulayLocalRing K := isCohenMacaulayLocalRing_of_isRegularLocalRing
  IsCohenMacaulayRing.of_isCohenMacaulayLocalRing K

/-- A field is a G-ring: it is a complete Noetherian local ring (Stacks 07PX(2)). -/
theorem isGrothendieckRing_of_field : IsGrothendieckRing K :=
  have := isAdicComplete_maximalIdeal_of_field K
  isGrothendieckRing_of_isAdicComplete K

/-- A field is J-2: it is a complete Noetherian local ring (Stacks 07PJ(2)). -/
theorem isJ2_of_field : IsJ2 K :=
  have := isAdicComplete_maximalIdeal_of_field K
  DartLean.IsJ2.of_isAdicComplete K

/-- A field is universally catenary: it is Noetherian and Cohen-Macaulay. -/
theorem isUniversallyCatenaryRing_of_field : IsUniversallyCatenaryRing K :=
  have := isCohenMacaulayRing_of_field K
  isUniversallyCatenaryRing_of_isCohenMacaulayRing (R := K)

variable {K}
variable (A : Type u) [CommRing A] [Algebra K A] (hft : Algebra.FiniteType K A)

include hft

/-- A finitely generated algebra over a field is a G-ring (Stacks 07PV). -/
theorem isGrothendieckRing_of_finiteType_field : IsGrothendieckRing A :=
  (isGrothendieckRing_of_field K).of_finiteType hft

/-- A finitely generated algebra over a field is J-2 (Stacks 07QU). -/
theorem isJ2_of_finiteType_field : IsJ2 A :=
  (isJ2_of_field K).of_finiteType hft

/-- A finitely generated algebra over a field is universally catenary. -/
theorem isUniversallyCatenaryRing_of_finiteType_field : IsUniversallyCatenaryRing A :=
  have h : IsUniversallyCatenaryRing K := isUniversallyCatenaryRing_of_field K
  h.of_finiteType hft

/-- A finitely generated algebra over a field is catenary — the `A`-instance of universal
catenarity. -/
theorem isCatenaryOrder_of_finiteType_field :
    IsCatenaryOrder (PrimeSpectrum A) :=
  isUniversallyCatenaryRing_of_finiteType_field A hft A (inferInstance : Algebra.FiniteType A A)

omit hft

/-- **Universally Japanese from G-ring + J-2** (Stacks 07QV, via `P139.isJapanese_of_isN1`):
if `R` is a G-ring which is J-2, then every finite-type `R`-algebra which is a domain is N-2. -/
theorem universallyJapanese_of_isGrothendieckRing_of_isJ2 {R : Type u} [CommRing R]
    (hG : IsGrothendieckRing R) (hJ2 : IsJ2 R) :
    ∀ (B : Type u) [CommRing B] [Algebra R B], Algebra.FiniteType R B → IsDomain B →
      P138.IsJapanese B :=
  fun _ _ _ hftB _ ↦
    P139.isJapanese_of_isGrothendieckRing_of_finiteType hG hftB (hJ2.of_finiteType hftB)

end DartLean
