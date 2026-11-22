module

public import DartLean.RingMetaProperty
public import Mathlib.RingTheory.LocalProperties.Reduced
public import DartLean.RingProperties.P_115.Def
public import DartLean.Slop.RingProperties.P_119.Def
public import DartLean.Slop.RingProperties.P_120.Def
public import DartLean.Slop.RingProperties.P_129.Def
public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.RingTheorems.T_287
public import DartLean.Slop.RingTheorems.T_304
public import DartLean.Slop.RingTheorems.T_329
public import DartLean.Slop.RingTheorems.T_362
public import DartLean.Slop.RingTheorems.T_396
public import DartLean.Slop.RingTheorems.T_510

@[expose] public section

universe u

namespace DartLean

/-!
# `MP_5`/`MP_6` for the local-ring-completion family

DART-unrecorded infrastructure. for `MP_5` ("stable under finite products")
and `MP_6` ("stable under arbitrary products").

Six DART properties in this family — `PROP_000115` (regular local), `PROP_000119` (analytically
normal), `PROP_000120` (analytically unramified), `PROP_000129` (local complete intersection),
`PROP_000143` (complete local) and `PROP_000150` (Henselian local) — all *definitionally* require
the ring itself to be local, not merely that its localizations are nice.  In this repo that is
already recorded as a proved implication into `P_23` (`IsLocalRing`) for each of the six:
`T_282`, `T_375`, `T_466`, `T_361`, `T_367`, `T_397` respectively.

Localness is exactly what a product destroys: `∏_{i ∈ ι} R_i` with two distinct indices and all
factors nontrivial carries the nontrivial idempotent `Pi.single i 1`, while a local ring has only
the idempotents `0` and `1` (`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`, in
`DartLean/Slop/Rings/R_100004/Def.lean`).  So all six fail `MP_5` already at `ι = Fin 2`
(two copies of a field), and `MP_6` follows for free by contraposing `MP_5_of_MP_6`.

This file supplies the two reusable halves of that argument:

* `PiLocalObstruction.not_isLocalRing_pi` / `PiLocalObstruction.not_MP_5_of_isLocalRing` — the
  generic engine, applicable to *any* `RingProperty` whose predicate forces `IsLocalRing`
  (so also to `P_23` itself and to the other "no nontrivial idempotent" properties);
* `PiLocalObstruction.P_115_of_field`, …, `P_150_of_field` — the positive witnesses: every field
  satisfies all six, chained through the repo's existing DART theorems rather than reproved.
-/

namespace PiLocalObstruction

/-! ### The generic obstruction -/

/-- **A product of at least two nontrivial rings is never local.**  With `i ≠ j` the element
`e = Pi.single i 1` is an idempotent that is neither `0` (it is `1` in coordinate `i`) nor `1`
(it is `0` in coordinate `j`), whereas a local ring has no idempotents besides `0` and `1`. -/
theorem not_isLocalRing_pi {ι : Type u} (R : ι → Type u) [∀ i, Ring (R i)]
    [∀ i, Nontrivial (R i)] {i j : ι} (hij : i ≠ j) : ¬ IsLocalRing (∀ i, R i) := by
  classical
  intro hloc
  set e : (∀ i, R i) := fun k ↦ if k = i then 1 else 0 with he
  have hidem : IsIdempotentElem e := by
    funext k
    by_cases hk : k = i <;> simp [he, hk]
  rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hidem with h | h
  · have h1 : (1 : R i) = 0 := by simpa [he] using congrFun h i
    exact one_ne_zero h1
  · have h0 : (0 : R j) = 1 := by simpa [he, hij.symm] using congrFun h j
    exact zero_ne_one h0

/-- **Generic `MP_5` refutation for any property that forces localness.**  Given

* `hloc` : the property implies `IsLocalRing`, and
* a single nontrivial witness ring `W` satisfying it,

`MP_5` fails: the square `W × W` (indexed by `ULift Bool`) would have to satisfy the property,
hence be local, contradicting `not_isLocalRing_pi`. -/
theorem not_MP_5_of_isLocalRing {P : RingProperty}
    (hloc : ∀ {A : Type u} [Ring A], P.left A → IsLocalRing A)
    (W : Type u) [Ring W] [Nontrivial W] (hW : P.left W) : ¬ MP_5 P := by
  intro h
  dsimp [MP_5] at h
  have hP : P.left (∀ _ : ULift.{u} Bool, W) := h (fun _ ↦ W) (fun _ ↦ hW)
  refine not_isLocalRing_pi (fun _ : ULift.{u} Bool ↦ W)
    (i := ULift.up true) (j := ULift.up false) ?_ (hloc hP)
  simp

/-- `MP_6` version of `not_MP_5_of_isLocalRing`, via the bridge `MP_5_of_MP_6`. -/
theorem not_MP_6_of_isLocalRing {P : RingProperty}
    (hloc : ∀ {A : Type u} [Ring A], P.left A → IsLocalRing A)
    (W : Type u) [Ring W] [Nontrivial W] (hW : P.left W) : ¬ MP_6 P :=
  fun h ↦ not_MP_5_of_isLocalRing hloc W hW (MP_5_of_MP_6 h)

/-- **The packaged refutation.**  A property that (a) forces `IsLocalRing` and (b) holds for every
field fails `MP_5`, witnessed by `ℚ × ℚ`.  All six members of the local-completion family are of
this shape. -/
theorem not_MP_5_of_isLocalRing_of_field {P : RingProperty}
    (hloc : ∀ {A : Type u} [Ring A], P.left A → IsLocalRing A)
    (hfield : ∀ (K : Type u) [Field K], P.left K) : ¬ MP_5 P :=
  not_MP_5_of_isLocalRing hloc (ULift.{u} ℚ) (hfield _)

/-- `MP_6` version of `not_MP_5_of_isLocalRing_of_field`, via `MP_5_of_MP_6`. -/
theorem not_MP_6_of_isLocalRing_of_field {P : RingProperty}
    (hloc : ∀ {A : Type u} [Ring A], P.left A → IsLocalRing A)
    (hfield : ∀ (K : Type u) [Field K], P.left K) : ¬ MP_6 P :=
  fun h ↦ not_MP_5_of_isLocalRing_of_field hloc hfield (MP_5_of_MP_6 h)

/-! ### The positive witnesses: a field satisfies all six -/

variable (K : Type u) [Field K]

/-- A field is a field. (`P_54`'s predicate is literally `IsField`.) -/
theorem P_54_of_field : P_54 K := Field.toIsField K

/-- A field is regular local (`T_304`: field ⟹ regular local). -/
theorem P_115_of_field : P_115 K := T_304 (P_54_of_field K)

/-- A field is a local complete intersection (`T_287`: regular local ⟹ l.c.i.). -/
theorem P_129_of_field : P_129 K := T_287 (P_115_of_field K)

/-- A field is von Neumann regular: `x = x * x⁻¹ * x` away from `0`, and `0 = 0 * 0 * 0`. -/
theorem P_14_of_field : P_14 K := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  · exact ⟨x⁻¹, by field_simp⟩

/-- A field is a normal ring (`T_329`: commutative + von Neumann regular ⟹ normal). -/
theorem P_118_of_field : P_118 K :=
  T_329 ⟨(inferInstance : IsMulCommutative K), P_14_of_field K⟩

/-- A field has nilpotent Jacobson radical: it is `⊥`. -/
theorem P_21_of_field : P_21 K :=
  ⟨1, by simp [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.maximalIdeal_eq_bot]⟩

/-- A field is a complete local ring (`T_362`: commutative + local + nilpotent radical ⟹
complete local; the maximal ideal is `⊥`, so the adic topology is discrete). -/
theorem P_143_of_field : P_143 K :=
  T_362 ⟨(inferInstance : IsMulCommutative K), (inferInstance : IsLocalRing K),
    P_21_of_field K⟩

/-- A field is Henselian local (`T_396`: complete local ⟹ Henselian). -/
theorem P_150_of_field : P_150 K := T_396 (P_143_of_field K)

/-- A field is analytically normal (`T_510`: complete local + normal ⟹ analytically normal). -/
theorem P_119_of_field : P_119 K := T_510 ⟨P_143_of_field K, P_118_of_field K⟩

end PiLocalObstruction

/-- The residue field of a local ring is a normal ring. -/
theorem isNormalRing_quotient_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R] :
    IsNormalRing (R ⧸ IsLocalRing.maximalIdeal R) := by
  let := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  obtain ⟨_, h⟩ := PiLocalObstruction.P_118_of_field (R ⧸ IsLocalRing.maximalIdeal R)
  exact fun p hp => h p

/-- A normal ring is reduced: every localization at a maximal ideal is a domain, hence reduced,
and reducedness is a local property (`isReduced_ofLocalizationMaximal`).  This is the ring-level
content of `T_309` (`P_118 ⟹ P_10`), factored out so it can also be applied to a *completion*,
which is what turns "analytically normal" into "analytically unramified". -/
theorem IsNormalRing.isReduced {A : Type u} [CommRing A] (h : IsNormalRing A) : IsReduced A := by
  refine isReduced_ofLocalizationMaximal A ?_
  intro J hJ
  have : J.IsPrime := hJ.isPrime
  have : IsDomain (Localization.AtPrime J) := (h J this).1
  infer_instance

/-- **Analytically normal ⟹ analytically unramified** (`P_119 ⟹ P_120`): a normal ring is
reduced (`IsNormalRing.isReduced`), applied to the `𝔪`-adic completion.  DART records no `LOG`
rule for this implication. -/
theorem P_120_of_P_119 {R : Type u} [Ring R] (h : P_119 R) : P_120 R := by
  obtain ⟨hcomm, hloc, hnorm⟩ := h
  exact ⟨hcomm, hloc, hnorm.isReduced⟩

namespace PiLocalObstruction

/-- A field is analytically unramified. -/
theorem P_120_of_field (K : Type u) [Field K] : P_120 K := P_120_of_P_119 (P_119_of_field K)

end PiLocalObstruction

end DartLean
