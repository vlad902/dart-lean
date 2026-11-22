module

public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_14` (von Neumann regular)

DART records `MP_1` (Morita invariance), `MP_2` (matrix rings), `MP_5`/`MP_6` (finite/arbitrary
products, the former via the generic `MP_5_of_MP_6` bridge), and `MP_7`/`MP_8` (corner rings `eRe`,
the full-idempotent case via the generic `MP_8_of_MP_7` bridge from the stronger unconditional
`MP_7`). `MP_2` is proved directly below (`exists_gen_inverse`: every rectangular matrix over a
regular ring has a generalized inverse), and `MP_1` is then free from `MP_2` + `MP_8` via
`DartLean.Morita`'s `MP_1_of_MP_2_and_MP_8`.

`MP_7` and `MP_6` are both direct, and both already had their essential content sitting in
`DartLean/Slop/Regular/VonNeumannRegular.lean`/`DartLean/Slop/Matrix/Corner.lean` from earlier `T_<n>` work:
`Corner.isVonNeumannRegular` is exactly `MP_7` unwrapped (no fullness needed), so DART's recorded
`MP_8` (the full-idempotent case) is a free specialization via the generic bridge, matching the
`P_14 ⟹ P_6` reuse hint in the worklist but via a *stronger* route that never touches `P_6`/the
Jacobson radical at all. -/

section Matrices

variable {R : Type u} [Ring R]

/-- **The one-column case of the generalized-inverse theorem.** For a column `C : Mₘₓ₁(R)` over a
von Neumann regular ring there is a row `Z : M₁ₓₘ(R)` with `C * Z * C = C`.

`(C * Z * C) i 0 = C i 0 * (∑ p, Z 0 p * C p 0)`, so what is needed is an element `u` of the
finitely generated left ideal `I = ∑ₚ R·(C p 0)` with `C i 0 * u = C i 0` for every `i` — exactly
the idempotent generator of `I` produced by `exists_idempotent_gen_of_vonNeumannRegular`, written
out as a linear combination `u = ∑ z p • C p 0` of the generators. -/
private theorem exists_col_gen_inverse (hreg : IsVonNeumannRegular R) {m : ℕ}
    (C : Matrix (Fin m) (Fin 1) R) : ∃ Z : Matrix (Fin 1) (Fin m) R, C * Z * C = C := by
  classical
  set v : Fin m → R := fun p => C p 0 with hv
  have hfg : (Ideal.span (Set.range v)).FG :=
    ⟨(Set.finite_range v).toFinset, by simp⟩
  obtain ⟨u, huI, hu⟩ := exists_idempotent_gen_of_vonNeumannRegular hreg _ hfg
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 huI
  have hu' : ∑ p, z p * C p 0 = u := by
    rw [← hz]; simp [hv, smul_eq_mul]
  set Z : Matrix (Fin 1) (Fin m) R := Matrix.of (fun _ p => z p) with hZdef
  refine ⟨Z, Matrix.ext fun i j => ?_⟩
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  calc (C * Z * C) i 0
      = C i 0 * ∑ p, z p * C p 0 := by
        simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc, hZdef]
    _ = C i 0 * u := by rw [hu']
    _ = C i 0 := hu (v i) (Ideal.subset_span ⟨i, rfl⟩)

/-- **Every rectangular matrix over a von Neumann regular ring has a generalized inverse**:
`∃ X, A * X * A = A` for `A : Mₘₓₖ(R)`. This is the matrix form of Goodearl, *Von Neumann Regular
Rings*, Theorem 1.7 (`R` regular ⟹ `Mₙ(R)` regular), proved here by the classical elementary
column induction rather than through the module-theoretic route.

Induction on the number of columns `k`. Split `A = [B | C]` (`C` the last column) and take a
generalized inverse `Y` of `B` by induction, with `E := B * Y` (so `E * B = B`). Apply the
one-column case to `D := (1 - E) * C`, giving `F := D * Z` with `F * D = D`, and set
`G := E + F * (1 - E)`. Then

* `G * B = B` (because `(1 - E) * B = 0`), and
* `G * C = E * C + F * D = E * C + D = C`,

so `G * A = A`; and `G` is visibly of the form `A * X`, namely
`G = B * (Y - Y * C * W) + C * W` with `W := Z * (1 - E)`, which is `A * X` for the matrix `X`
whose first `k` rows are `Y - Y * C * W` and whose last row is `W`. Hence `A * X * A = G * A = A`. -/
private theorem exists_gen_inverse (hreg : IsVonNeumannRegular R) (m : ℕ) :
    ∀ (k : ℕ) (A : Matrix (Fin m) (Fin k) R), ∃ X : Matrix (Fin k) (Fin m) R, A * X * A = A := by
  intro k
  induction k with
  | zero => exact fun A => ⟨0, Matrix.ext fun _ j => Fin.elim0 j⟩
  | succ k ih =>
    intro A
    -- `A = [B | C]`, with `C` the last column; all the auxiliary matrices below are introduced
    -- as plain locals carrying their defining equation (rather than by `set`, whose let-bindings
    -- `rw` silently unfolds).
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin m) (Fin k) R, ∀ i j, B i j = A i j.castSucc :=
      ⟨A.submatrix id Fin.castSucc, fun _ _ => rfl⟩
    obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin m) (Fin 1) R, ∀ i j, C i j = A i (Fin.last k) :=
      ⟨Matrix.of fun i _ => A i (Fin.last k), fun _ _ => rfl⟩
    obtain ⟨Y, hY⟩ := ih B
    obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin m) (Fin m) R, E = B * Y := ⟨_, rfl⟩
    have hEB : E * B = B := by rw [hE]; exact hY
    obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin m) (Fin 1) R, D = (1 - E) * C := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ := exists_col_gen_inverse hreg D
    obtain ⟨F, hF⟩ : ∃ F : Matrix (Fin m) (Fin m) R, F = D * Z := ⟨_, rfl⟩
    have hFD : F * D = D := by rw [hF]; exact hZ
    obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin 1) (Fin m) R, W = Z * (1 - E) := ⟨_, rfl⟩
    obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin k) (Fin m) R, U = Y - Y * C * W := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin m) (Fin m) R, G = E + F * (1 - E) := ⟨_, rfl⟩
    have hEBzero : (1 - E) * B = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hEB, sub_self]
    have hGB : G * B = B := by
      rw [hG, Matrix.add_mul, hEB, Matrix.mul_assoc, hEBzero, Matrix.mul_zero, add_zero]
    have hGC : G * C = C := by
      rw [hG, Matrix.add_mul, Matrix.mul_assoc, ← hD, hFD, hD, Matrix.sub_mul, Matrix.one_mul]
      abel
    have hGsplit : B * U + C * W = G := by
      rw [hU, Matrix.mul_sub, ← Matrix.mul_assoc B (Y * C) W, ← Matrix.mul_assoc B Y C, ← hE,
        Matrix.mul_assoc E C W, hG, hF, Matrix.mul_assoc D Z (1 - E), ← hW, hD,
        Matrix.mul_assoc (1 - E) C W, Matrix.sub_mul, Matrix.one_mul]
      abel
    obtain ⟨X, hX1, hX2⟩ : ∃ X : Matrix (Fin (k + 1)) (Fin m) R,
        (∀ j i, X j.castSucc i = U j i) ∧ (∀ i, X (Fin.last k) i = W 0 i) :=
      ⟨Matrix.of (Fin.lastCases (fun i => W 0 i) fun j i => U j i),
        fun _ _ => by simp, fun _ => by simp⟩
    have hAX : A * X = B * U + C * W := by
      refine Matrix.ext fun i l => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.add_apply, Matrix.mul_apply,
        Matrix.mul_apply, Fin.sum_univ_one]
      simp [hX1, hX2, hB, hC]
    have hGA : G * A = A := by
      refine Matrix.ext fun i j => ?_
      induction j using Fin.lastCases with
      | last =>
        have h := congrFun (congrFun hGC i) 0
        rw [Matrix.mul_apply] at h ⊢
        simpa [hC] using h
      | cast j =>
        have h := congrFun (congrFun hGB i) j
        rw [Matrix.mul_apply] at h ⊢
        simpa [hB] using h
    exact ⟨X, by rw [hAX, hGsplit, hGA]⟩

end Matrices

/-- **Matrix rings.** Direct, with no Morita theory: `Mₙ(R)` is von Neumann regular whenever `R`
is (Goodearl, *Von Neumann Regular Rings*, Theorem 1.7; Lam, *A First Course in Noncommutative
Rings*, GTM 131, (4.x)). This is the square case of `exists_gen_inverse` above. -/
@[dart_metaproperty]
theorem MP_2_P_14 : MP_2 P_14 := by
  dsimp [MP_2, P_14, RingProperty.left]
  intro R _ n _ hR A
  obtain ⟨X, hX⟩ := exists_gen_inverse hR n n A
  exact ⟨X, hX.symm⟩

/-- **Arbitrary products.** Given `x : ∀ i, R i`, choice picks a witness `y i` for each factor's
regularity of `x i`; `y := fun i ↦ y i` witnesses regularity of `x` since `∀ i, R i`'s ring
operations are pointwise, so `x = x * y * x` reduces to the per-factor equalities by `funext`. No
finiteness needed. -/
@[dart_metaproperty]
theorem MP_6_P_14 : MP_6 P_14 := by
  dsimp [MP_6, P_14, RingProperty.left, IsVonNeumannRegular]
  intro ι _ R _ hR x
  choose y hy using fun i ↦ hR i (x i)
  exact ⟨y, funext hy⟩

@[dart_metaproperty]
theorem MP_5_P_14 : MP_5 P_14 := MP_5_of_MP_6 MP_6_P_14

/-- **The corner `eRe` for an arbitrary idempotent.** `Corner.isVonNeumannRegular`, proved earlier
for `T_574`/`P_14`'s own theory, is exactly this fact with *no* fullness hypothesis on `e`.

DART records only `METAPROP_000008` (the full-idempotent case) for `PROP_000014`; this is the
stronger, unconditional statement. -/
@[dart_metaproperty]
theorem MP_7_P_14 : MP_7 P_14 := by
  dsimp [MP_7, P_14, RingProperty.left]
  intro R _ e idem hR
  exact Corner.isVonNeumannRegular idem hR

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_14` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_14 : MP_8 P_14 := MP_8_of_MP_7 MP_7_P_14

/-- **Morita invariance.** Von Neumann regularity is classically a Morita invariant (regularity is
equivalent to every module being flat, and flatness transfers along a Morita equivalence — Lam,
*A First Course in Noncommutative Rings*, Ch. 18; Goodearl, *Von Neumann Regular Rings*, Ch. 1).
Here it is obtained instead from `MP_2_P_14`/`MP_8_P_14` via `DartLean.Morita`'s generic
`MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33). -/
@[dart_metaproperty]
theorem MP_1_P_14 : MP_1 P_14 := MP_1_of_MP_2_and_MP_8 MP_2_P_14 MP_8_P_14

/-- **Quotients.** Regularity transports along any surjective ring hom: given `x` in the
quotient, lift a preimage `r` along the surjective quotient map `I.ringCon.mk'`, and push a weak
inverse of `r` in `R` through the same map.

`I ≠ ⊤` is never used (`_` in the `intro` below) — the unconditional version is a genuine free
upgrade over DART's own `METAPROP_000004` wording. -/
@[dart_metaproperty]
theorem MP_4_P_14 : MP_4 P_14 := by
  dsimp [MP_4, P_14, RingProperty.left]
  intro R _ I _ h x
  obtain ⟨r, rfl⟩ := I.ringCon.mk'_surjective x
  obtain ⟨y, hy⟩ := h r
  exact ⟨I.ringCon.mk' y, by rw [← map_mul, ← map_mul, ← hy]⟩

/-- **The center.** `isVonNeumannRegular_center` (`DartLean/Slop/Regular/VonNeumannRegular.lean`) is
exactly this fact, unwrapped — a genuine theorem (not a trivial specialization), classically due
to Goodearl/Lam; see that file for the argument. -/
@[dart_metaproperty]
theorem MP_10_P_14 : MP_10 P_14 := by
  dsimp [MP_10, P_14, RingProperty.left]
  intro R _ h
  exact isVonNeumannRegular_center h

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000014`).

Regularity localizes with no hypotheses at all: `Localization S` is a surjective image of `R`
by `surjective_algebraMap_localization_of_isVonNeumannRegular`, and regularity passes to surjective
images (the same one-line transport as `MP_4_P_14`).  Goodearl, *Von Neumann Regular Rings*,
2nd ed., Ch. 1. -/
@[dart_metaproperty]
theorem MP_9_P_14 : MP_9 P_14 := by
  dsimp [MP_9, P_14, RingProperty.left]
  intro R _ S _ h z
  obtain ⟨r, rfl⟩ := surjective_algebraMap_localization_of_isVonNeumannRegular h S z
  obtain ⟨y, hy⟩ := h r
  exact ⟨algebraMap R (Localization S) y, by rw [← map_mul, ← map_mul, ← hy]⟩

/-! ## `MP_15` (finitely generated algebras) is **FALSE** for `P_14` — derived by the closure

DART-unrecorded (`METAPROP_000015` has no record for `PROP_000014`).

**Rule I.** `MP_15` is *strictly stronger* than `MP_12` and `MP_4` restricted to commutative
rings: both `R[X]` and every quotient `R ⧸ I` are finite-type `R`-algebras (and `MP_15`, unlike
`MP_4`, has no properness hypothesis on `I`). So any **commutative** counterexample to either
metaproperty is automatically a counterexample to `MP_15`.  DART records `METAPROP_000012` (polynomial rings) **false** for
`PROP_000014`, with a commutative witness available.

**Witness: `k` any field, `A = k[X]`.**  `A` is a finite-type `k`-algebra, `k` is von Neumann
regular, and `X = X * a * X = a * X²` is impossible by degree, so `A` is not.  (Equivalently: a
commutative von Neumann regular ring has Krull dimension `0`, while `dim k[X] = 1`.)

Generic machinery: `DartLean/Slop/Framework/FiniteTypeMetaProperty.lean` (`not_MP_15_of_polynomial`,
`not_MP_15_of_quotient`, `not_MP_15_of_fails_on_subsingleton`). -/

/-- **Von Neumann regularity is a local property** (for commutative rings).  DART-unrecorded
(`METAPROP_000011` has no record for `PROP_000014`).

For a commutative ring, `IsVonNeumannRegular R` says exactly that `(a) = (a²)` for every `a`
(from `a = a * y * a = a² y` and, trivially, `a² ∈ (a)`).  Ideal equality is checked stalkwise
(`Ideal.eq_of_localization_maximal`) and extension of a principal ideal is principal
(`Ideal.map_span`), so the hypothesis "`R_𝔪` is von Neumann regular for every maximal `𝔪`" gives
`(a)·R_𝔪 = (a²)·R_𝔪` for all `𝔪`, hence `(a) = (a²)` in `R`, hence `a = a * c * a`.

Equivalently: a commutative ring is von Neumann regular iff every localization at a maximal ideal
is a field.  Goodearl, *Von Neumann Regular Rings*, 2nd ed., Ch. 1; Bourbaki, *Commutative
Algebra* II §5 (absolutely flat rings).

Note the trivial ring is von Neumann regular, so the generic
`not_MP_11_of_fails_on_subsingleton` refutation does not apply. -/
@[dart_metaproperty]
theorem MP_11_P_14 : MP_11 P_14 :=
  MP_11_of_maximal P_14 fun {R} _ H a => by
    have hspan : Ideal.span {a} = Ideal.span {a * a} := by
      refine Ideal.eq_of_localization_maximal fun P hP => ?_
      rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, map_mul]
      set b := algebraMap R (Localization.AtPrime P) a with hb
      obtain ⟨c, hc⟩ := @H P hP b
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mem_span_singleton.mpr ⟨c, by linear_combination hc⟩
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mem_span_singleton.mpr ⟨b, rfl⟩
    have hmem : a ∈ Ideal.span ({a * a} : Set R) := by
      rw [← hspan]; exact Ideal.subset_span rfl
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨c, by linear_combination hc⟩

/-! ### Power series rings (`MP_14`) — REFUTED

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000014`).  `MP_14 P_14` is **false** for the most robust possible reason: *no* power series ring
over a nontrivial ring is von Neumann regular.  `X = X * y * X` would say
`X = X * (y * X)` with `y * X` of vanishing constant coefficient, and comparing the coefficient of
`X¹` gives `1 = 0` (`not_isVonNeumannRegular_powerSeries`,
`DartLean/Slop/PowerSeries/PowerSeriesRegular.lean`).  A field is already a witness.

Equivalently and more conceptually: von Neumann regular rings are semiprimitive (`P_14 ⟹ P_6`),
whereas `X ∈ J(R⟦X⟧) ≠ ⊥` always (`X_mem_jacobson_powerSeries`) — the same mechanism that refutes
`MP_14` for `P_6`/`P_21`/`P_22`.  DART already records `MP_12 P_14` false, so both extension
columns fail for regularity.

Goodearl, *Von Neumann Regular Rings*, 2nd ed. (Krieger 1991), Ch. 1: a regular ring has zero
Jacobson radical, which `R⟦X⟧` never does. -/

/-- A field is von Neumann regular (the witness half of the `MP_14` refutation). -/
theorem QWitness.isVonNeumannRegular : IsVonNeumannRegular QWitness.{u} := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  · exact ⟨x⁻¹, by rw [mul_inv_cancel₀ hx, one_mul]⟩

/-! ### `MP_13` (adic completion) is **TRUE** for `P_14` -/

/-- **`MP_13` is TRUE for `P_14` (von Neumann regular).**  DART-unrecorded.  In a von Neumann
regular ring every two-sided ideal is idempotent, so the `I`-adic completion is `R ⧸ I`
(`MP_13_of_MP_4_of_vnr`), again regular (`MP_4_P_14`). -/
@[dart_metaproperty]
theorem MP_13_P_14 : MP_13 P_14 :=
  DartLean.MP_13_of_MP_4_of_vnr MP_4_P_14 fun hA => hA

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP_16`): `P_14` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). -/
@[dart_metaproperty]
theorem MP_16_P_14 : MP_16 P_14 := by
  refine ⟨{.all (.ex (.eqs {X 0 * X 1 * X 0 - X 0}))}, fun {R} _ _ ↦ ?_⟩
  simp [EquationSystem.Realize, Fin.snoc, P_14, IsVonNeumannRegular, sub_eq_zero, eq_comm]

end MP16

end DartLean
