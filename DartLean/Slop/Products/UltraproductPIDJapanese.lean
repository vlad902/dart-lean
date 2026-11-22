module

public import DartLean.Slop.Products.UltraproductLocal
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import DartLean.Slop.RingProperties.P_138.Def

@[expose] public section

/-!
# Ultraproducts of characteristic-zero PIDs are N-2

For a family `A i` of principal ideal domains of characteristic `0` and an ultrafilter `U`, the
ultraproduct `V = (∏ A i) ⧸ nilGerm U` is N-2 (`P138.IsJapanese`), by a direct Łoś argument:
a finite extension `L` of `Frac V` embeds into the ultraproduct `Ω = ∏_U B i` of finite extensions
`B i` of `Frac (A i)`, the integral closures `C i` of `A i` in `B i` are free of uniformly bounded
rank, and integrality transfers coordinatewise in both directions, so the ultraproduct of bases of
the `C i` spans the integral closure of `V` in `L`.

This replaces Lyu's Lemma 18 (Henselian defectless valuation rings) for ultraproducts of DVRs such
as `∏_U ℤ_p`.
-/

namespace DartLean

namespace UltraN2

open UPi Polynomial Filter

/-- `X ^ e + ∑_{j < e} c j X ^ j`. -/
noncomputable def monOf {R : Type*} [CommRing R] (e : ℕ) (c : ℕ → R) : R[X] :=
  X ^ e + ∑ j ∈ Finset.range e, C (c j) * X ^ j

theorem monOf_monic {R : Type*} [CommRing R] [Nontrivial R] (e : ℕ) (c : ℕ → R) :
    (monOf e c).Monic := by
  apply monic_X_pow_add
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun j hj => ?_)
  exact (degree_C_mul_X_pow_le j (c j)).trans_lt (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj))

theorem map_monOf {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (e : ℕ) (c : ℕ → R) :
    (monOf e c).map f = monOf e (fun j => f (c j)) := by
  simp [monOf, Polynomial.map_sum]

theorem monOf_coeff {R : Type*} [CommRing R] {P : R[X]} (hP : P.Monic) :
    monOf P.natDegree P.coeff = P := hP.as_sum.symm

section Maps

variable {ι : Type*} (U : Ultrafilter ι) (A B : ι → Type*) [∀ i, CommRing (A i)]
  [∀ i, CommRing (B i)] [∀ i, Algebra (A i) (B i)]

/-- The ultraproduct `∏_U A i`. -/
abbrev UP : Type _ := (∀ i, A i) ⧸ nilGerm (R := A) U

/-- The coordinatewise algebra map `∏ A i → ∏ B i`. -/
noncomputable def piMap : (∀ i, A i) →+* ∀ i, B i :=
  RingHom.pi fun i => (algebraMap (A i) (B i)).comp (Pi.evalRingHom A i)

theorem piMap_apply (x : ∀ i, A i) (i : ι) : piMap A B x i = algebraMap (A i) (B i) (x i) := rfl

theorem le_comap_piMap : nilGerm (R := A) U ≤ (nilGerm (R := B) U).comap (piMap A B) := by
  intro x hx
  rw [Ideal.mem_comap, mem_nilGerm]
  refine Filter.mem_of_superset (mem_nilGerm.1 hx) fun i hi => ?_
  have hi' : x i = 0 := hi
  change algebraMap (A i) (B i) (x i) = 0
  rw [hi', map_zero]

/-- The induced map of ultraproducts. -/
noncomputable def upMap : UP U A →+* UP U B :=
  Ideal.quotientMap _ (piMap A B) (le_comap_piMap U A B)

/-- The ultraproduct of the algebras `B i` as an algebra over the ultraproduct of the `A i`. -/
@[instance_reducible]
noncomputable def upAlgebra : Algebra (UP U A) (UP U B) := (upMap U A B).toAlgebra

attribute [local instance] upAlgebra

variable {A B}

theorem mk_eq_zero_iff {x : ∀ i, A i} :
    Ideal.Quotient.mk (nilGerm (R := A) U) x = 0 ↔ ∀ᶠ i in (U : Filter ι), x i = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilGerm]
  rfl

theorem mk_eq_mk_iff {x y : ∀ i, A i} :
    Ideal.Quotient.mk (nilGerm (R := A) U) x = Ideal.Quotient.mk _ y ↔
      ∀ᶠ i in (U : Filter ι), x i = y i := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  simp [sub_eq_zero]

theorem algebraMap_mk (x : ∀ i, A i) :
    algebraMap (UP U A) (UP U B) (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (fun i => algebraMap (A i) (B i) (x i)) := rfl

/-- **Łoś for polynomial evaluation.** -/
theorem aeval_mk_map (P : (∀ i, A i)[X]) (x : ∀ i, B i) :
    aeval (Ideal.Quotient.mk (nilGerm (R := B) U) x)
        (P.map (Ideal.Quotient.mk (nilGerm (R := A) U))) =
      Ideal.Quotient.mk _ (fun i => aeval (x i) (P.map (Pi.evalRingHom A i))) := by
  have h1 : (algebraMap (UP U A) (UP U B)).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk (nilGerm (R := B) U)).comp (piMap A B) := RingHom.ext fun _ => rfl
  rw [aeval_def, eval₂_map, h1, ← hom_eval₂]
  congr 1
  funext i
  rw [aeval_def, eval₂_map]
  exact hom_eval₂ P (piMap A B) (Pi.evalRingHom B i) x

/-- **Integrality transfers up.** -/
theorem isIntegral_mk [∀ i, Nontrivial (A i)] {x : ∀ i, B i} (N : ℕ)
    (h : ∀ᶠ i in (U : Filter ι), ∃ P : (A i)[X], P.Monic ∧ P.natDegree ≤ N ∧ aeval (x i) P = 0) :
    IsIntegral (UP U A) (Ideal.Quotient.mk (nilGerm (R := B) U) x) := by
  classical
  -- pad to degree exactly `N`
  have h' : ∀ᶠ i in (U : Filter ι), ∃ P : (A i)[X], P.Monic ∧ P.natDegree = N ∧
      aeval (x i) P = 0 := by
    refine h.mono fun i ⟨P, hm, hd, he⟩ => ⟨X ^ (N - P.natDegree) * P, (monic_X_pow _).mul hm,
      ?_, by simp [he]⟩
    rw [(monic_X_pow _).natDegree_mul hm, natDegree_X_pow]
    omega
  let P : ∀ i, (A i)[X] := fun i => if hi : ∃ P : (A i)[X], P.Monic ∧ P.natDegree = N ∧
      aeval (x i) P = 0 then hi.choose else X ^ N
  let Q : (∀ i, A i)[X] := monOf N fun j i => (P i).coeff j
  have hQ : ∀ i, Q.map (Pi.evalRingHom A i) = monOf N (P i).coeff := fun i => by
    rw [map_monOf]; rfl
  refine ⟨Q.map (Ideal.Quotient.mk _), by rw [map_monOf]; exact monOf_monic _ _, ?_⟩
  rw [← aeval_def, aeval_mk_map, mk_eq_zero_iff]
  refine h'.mono fun i hi => ?_
  have hPi : P i = hi.choose := by simp only [P, dite_eq_left hi]
  obtain ⟨hm, hd, he⟩ := hi.choose_spec
  generalize hi.choose = R at hPi hm hd he
  subst hd
  rw [hQ, hPi, monOf_coeff hm, he]

/-- **Integrality transfers down.** -/
theorem eventually_isIntegral {x : ∀ i, B i}
    (h : IsIntegral (UP U A) (Ideal.Quotient.mk (nilGerm (R := B) U) x)) :
    ∀ᶠ i in (U : Filter ι), IsIntegral (A i) (x i) := by
  obtain ⟨Q, hQm, hQ⟩ := h
  obtain ⟨Q', hQ'map, -, hQ'm⟩ := lifts_and_natDegree_eq_and_monic
    (map_surjective _ Ideal.Quotient.mk_surjective Q) hQm
  rw [← hQ'map, ← aeval_def, aeval_mk_map, mk_eq_zero_iff] at hQ
  exact hQ.mono fun i hi => ⟨_, hQ'm.map _, hi⟩

end Maps

/-- **An ultraproduct of fields is a field.** -/
theorem nilGerm_isMaximal {ι : Type*} (U : Ultrafilter ι) (B : ι → Type*) [∀ i, Field (B i)] :
    (nilGerm (R := B) U).IsMaximal := by
  refine Ideal.Quotient.maximal_of_isField _ ⟨exists_pair_ne _, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hu : IsUnit (Ideal.Quotient.mk (nilGerm (R := B) U) x) := by
    rw [UltraLocal.isUnit_mk_iff]
    have : ¬ ∀ᶠ i in (U : Filter ι), x i = 0 := fun h => ha ((mk_eq_zero_iff U).2 h)
    rw [← Ultrafilter.eventually_not] at this
    exact this.mono fun i hi => isUnit_iff_ne_zero.2 hi
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  exact ⟨b, hb⟩


instance nilGerm_isMaximal_inst {ι : Type*} (U : Ultrafilter ι) (B : ι → Type*) [∀ i, Field (B i)] :
    (nilGerm (R := B) U).IsMaximal := nilGerm_isMaximal U B

/-- The ultraproduct of fields, as a field. -/
noncomputable instance fieldUP {ι : Type*} (U : Ultrafilter ι) (B : ι → Type*) [∀ i, Field (B i)] :
    Field (UP U B) := Ideal.Quotient.field _

instance isDomain_UP {ι : Type*} (U : Ultrafilter ι) (A : ι → Type*) [∀ i, CommRing (A i)]
    [∀ i, IsDomain (A i)] : IsDomain (UP U A) :=
  haveI := nilGerm_isPrime (R := A) U
  Ideal.Quotient.isDomain _

/-! ### One coordinate: a finite extension of the fraction field of a PID -/

section Coord

variable {A : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [CharZero A]
  {B : Type*} [Field B] [Algebra A B] [Algebra (FractionRing A) B]
  [IsScalarTower A (FractionRing A) B] [FiniteDimensional (FractionRing A) B]

/-- The integral closure of a characteristic-zero PID in a finite extension of its fraction field
is free of rank the degree. -/
theorem exists_integral_basis :
    ∃ b : Fin (Module.finrank (FractionRing A) B) → B, (∀ k, IsIntegral A (b k)) ∧
      ∀ x : B, IsIntegral A x → ∃ c : Fin (Module.finrank (FractionRing A) B) → A,
        x = ∑ k, c k • b k := by
  have : Module.IsTorsionFree A B := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq A (FractionRing A) B]
    exact (algebraMap (FractionRing A) B).injective.comp (IsFractionRing.injective _ _)
  have : Module.Free A (integralClosure A B) :=
    IsIntegralClosure.module_free A (FractionRing A) B (integralClosure A B)
  have : Module.Finite A (integralClosure A B) :=
    IsIntegralClosure.finite A (FractionRing A) B (integralClosure A B)
  let bas := Module.finBasisOfFinrankEq A (integralClosure A B)
    (IsIntegralClosure.rank A (FractionRing A) B (integralClosure A B))
  refine ⟨fun k => (bas k : B), fun k => (bas k).property, fun x hx => ⟨bas.repr ⟨x, hx⟩, ?_⟩⟩
  have h := congrArg (fun y : integralClosure A B => (y : B)) (bas.sum_repr ⟨x, hx⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
  exact h.symm

/-- An integral element satisfies a monic polynomial of degree at most the field degree. -/
theorem exists_monic_natDegree_le (x : B) (hx : IsIntegral A x) :
    ∃ P : A[X], P.Monic ∧ P.natDegree ≤ Module.finrank (FractionRing A) B ∧ aeval x P = 0 := by
  refine ⟨minpoly A x, minpoly.monic hx, ?_, minpoly.aeval A x⟩
  have h := minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing A) hx
  rw [← natDegree_map_eq_of_injective (IsFractionRing.injective A (FractionRing A)), ← h]
  exact minpoly.natDegree_le x

end Coord

/-- Every element of `K[X]/(g)` is a `K`-combination of `root ^ j`, `j < D`, when
`deg g ≤ D`. -/
theorem AdjoinRoot.exists_eq_sum {K : Type*} [Field K] {g : K[X]} (hg : g ≠ 0) {D : ℕ}
    (hD : g.natDegree ≤ D) (y : AdjoinRoot g) :
    ∃ q : ℕ → K, y = ∑ j ∈ Finset.range D, q j • AdjoinRoot.root g ^ j := by
  rcases subsingleton_or_nontrivial (AdjoinRoot g) with h | h
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨p, hp, rfl⟩ := (AdjoinRoot.powerBasis hg).exists_eq_aeval y
  rw [AdjoinRoot.powerBasis_dim] at hp
  rw [AdjoinRoot.powerBasis_gen, aeval_eq_sum_range' (hp.trans_le hD)]
  exact ⟨p.coeff, rfl⟩

/-! ### The fraction field of the ultraproduct acting on an ultraproduct of fields -/

section Frac

attribute [local instance] upAlgebra

variable {ι : Type*} (U : Ultrafilter ι) (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
  (B : ι → Type*) [∀ i, Field (B i)] [∀ i, Algebra (A i) (B i)]
  [∀ i, Algebra (FractionRing (A i)) (B i)] [∀ i, IsScalarTower (A i) (FractionRing (A i)) (B i)]

theorem algebraMap_coord_injective (i : ι) : Function.Injective (algebraMap (A i) (B i)) := by
  rw [IsScalarTower.algebraMap_eq (A i) (FractionRing (A i)) (B i)]
  exact (algebraMap (FractionRing (A i)) (B i)).injective.comp (IsFractionRing.injective _ _)

theorem upMap_injective : Function.Injective (algebraMap (UP U A) (UP U B)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [algebraMap_mk, mk_eq_zero_iff] at ha
  rw [mk_eq_zero_iff]
  exact ha.mono fun i hi => algebraMap_coord_injective A B i (by rw [hi, map_zero])

/-- `Frac (∏_U A i)` acting on `∏_U B i`. -/
@[instance_reducible]
noncomputable def algK : Algebra (FractionRing (UP U A)) (UP U B) :=
  (IsFractionRing.lift (upMap_injective U A B)).toAlgebra

attribute [local instance] algK

theorem algK_tower : IsScalarTower (UP U A) (FractionRing (UP U A)) (UP U B) :=
  ⟨fun x y z => by
    rw [Algebra.smul_def x y, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    congr 1
    exact IsFractionRing.lift_algebraMap _ x⟩

/-- `∏_U Frac (A i)` is the image of `Frac (∏_U A i)`. -/
theorem exists_algebraMap_eq (q : ∀ i, FractionRing (A i)) :
    ∃ κ : FractionRing (UP U A), algebraMap _ (UP U B) κ =
      Ideal.Quotient.mk _ (fun i => algebraMap (FractionRing (A i)) (B i) (q i)) := by
  choose a s hs using fun i => IsLocalization.exists_mk'_eq (nonZeroDivisors (A i)) (q i)
  have hs0 : Ideal.Quotient.mk (nilGerm (R := A) U) (fun i => (s i : A i)) ≠ 0 := by
    rw [Ne, mk_eq_zero_iff]
    intro h
    obtain ⟨i, hi⟩ := h.exists
    exact nonZeroDivisors.coe_ne_zero (s i) hi
  refine ⟨IsLocalization.mk' _ (Ideal.Quotient.mk _ a) ⟨_, mem_nonZeroDivisors_of_ne_zero hs0⟩, ?_⟩
  change IsFractionRing.lift (upMap_injective U A B) _ = _
  rw [IsFractionRing.lift_mk', div_eq_iff ((map_ne_zero_iff _ (upMap_injective U A B)).2 hs0)]
  change Ideal.Quotient.mk _ (fun i => algebraMap (A i) (B i) (a i)) = _ * Ideal.Quotient.mk _
    (fun i => algebraMap (A i) (B i) (s i))
  rw [← map_mul, mk_eq_mk_iff]
  refine Filter.Eventually.of_forall fun i => ?_
  change _ = algebraMap (FractionRing (A i)) (B i) (q i) * algebraMap (A i) (B i) (s i)
  rw [IsScalarTower.algebraMap_apply (A i) (FractionRing (A i)) (B i) (s i), ← map_mul, ← hs i,
    IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply]

end Frac

/-! ### The core finiteness argument -/

section Core

attribute [local instance] upAlgebra algK algK_tower

variable {ι : Type*} (U : Ultrafilter ι) (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
  [∀ i, IsPrincipalIdealRing (A i)] [∀ i, CharZero (A i)]
  (B : ι → Type*) [∀ i, Field (B i)] [∀ i, Algebra (A i) (B i)]
  [∀ i, Algebra (FractionRing (A i)) (B i)] [∀ i, IsScalarTower (A i) (FractionRing (A i)) (B i)]

/-- **Core.** If `L` embeds `Frac (∏_U A i)`-linearly into an ultraproduct `∏_U B i` of finite
extensions of bounded degree of the `Frac (A i)`, each spanned by powers `θ i ^ j` (`j < D`), and
`[θ]` is in the image, then the integral closure of `∏_U A i` in `L` is module-finite. -/
theorem finite_integralClosure_core (θ : ∀ i, B i) (D : ℕ)
    (hB : ∀ᶠ i in (U : Filter ι), FiniteDimensional (FractionRing (A i)) (B i) ∧
      Module.finrank (FractionRing (A i)) (B i) ≤ D ∧
      ∀ y : B i, ∃ q : ℕ → FractionRing (A i), y = ∑ j ∈ Finset.range D, q j • θ i ^ j)
    {L : Type*} [Field L] [Algebra (UP U A) L] [Algebra (FractionRing (UP U A)) L]
    [IsScalarTower (UP U A) (FractionRing (UP U A)) L]
    (φ : L →ₐ[FractionRing (UP U A)] UP U B) (α : L) (hα : φ α = Ideal.Quotient.mk _ θ) :
    Module.Finite (UP U A) (integralClosure (UP U A) L) := by
  classical
  have hφ : Function.Injective φ := φ.toRingHom.injective
  let ψ : L →ₐ[UP U A] UP U B := φ.restrictScalars (UP U A)
  have hψ : Function.Injective ψ := hφ
  have hψc : ∀ a : UP U A, φ (algebraMap (UP U A) L a) = algebraMap (UP U A) (UP U B) a :=
    fun a => ψ.commutes a
  set Pr : ι → Prop := fun i => FiniteDimensional (FractionRing (A i)) (B i) ∧
      Module.finrank (FractionRing (A i)) (B i) ≤ D ∧
      ∀ y : B i, ∃ q : ℕ → FractionRing (A i), y = ∑ j ∈ Finset.range D, q j • θ i ^ j with hPr
  -- every element of `∏_U B i` is in the range of `φ`
  have hrange : ∀ y : ∀ i, B i, ∃ l : L, φ l = Ideal.Quotient.mk _ y := by
    intro y
    have : ∀ i, ∃ q : ℕ → FractionRing (A i),
        Pr i → y i = ∑ j ∈ Finset.range D, q j • θ i ^ j := fun i => by
      by_cases h : Pr i
      · exact (h.2.2 (y i)).imp fun q hq _ => hq
      · exact ⟨0, fun h' => absurd h' h⟩
    choose q hq using this
    choose κ hκ using fun j => exists_algebraMap_eq U A B (fun i => q i j)
    refine ⟨∑ j ∈ Finset.range D, κ j • α ^ j, ?_⟩
    have hterm : ∀ j, φ (κ j • α ^ j) = Ideal.Quotient.mk (nilGerm (R := B) U)
        (fun i => algebraMap (FractionRing (A i)) (B i) (q i j) * θ i ^ j) := fun j => by
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, hα, hκ, ← map_pow, ← map_mul]
      rfl
    rw [map_sum, Finset.sum_congr rfl fun j _ => hterm j, ← map_sum, mk_eq_mk_iff]
    refine hB.mono fun i hi => ?_
    rw [hq i hi, Finset.sum_apply]
    simp only [Algebra.smul_def]
  -- coordinatewise integral bases
  have hbas : ∀ i, ∃ (r : ℕ) (b : Fin r → B i), Pr i → r = Module.finrank (FractionRing (A i)) (B i) ∧
      (∀ k, IsIntegral (A i) (b k)) ∧
      ∀ x : B i, IsIntegral (A i) x → ∃ c : Fin r → A i, x = ∑ k, c k • b k := fun i => by
    by_cases h : Pr i
    · have := h.1
      obtain ⟨b, hb1, hb2⟩ := exists_integral_basis (A := A i) (B := B i)
      exact ⟨_, b, fun _ => ⟨rfl, hb1, hb2⟩⟩
    · exact ⟨0, fun k => 0, fun h' => absurd h' h⟩
  choose r b hb using hbas
  obtain ⟨m, hm⟩ := exists_setOf_eq_mem U (fun i => (⟨min (r i) D, by omega⟩ : Fin (D + 1)))
  have hS : ∀ᶠ i in (U : Filter ι), Pr i ∧ r i = m := by
    refine (hB.and hm).mono fun i ⟨hi, hmi⟩ => ⟨hi, ?_⟩
    have hmi' : min (r i) D = m := congrArg Fin.val hmi
    have := (hb i hi).1
    have := hi.2.1
    omega
  let β : Fin m → ∀ i, B i := fun k i => if h : r i = m then b i (Fin.cast h.symm k) else 0
  choose γ hγ using fun k => hrange (β k)
  -- the `γ k` are integral
  have hγint : ∀ k, IsIntegral (UP U A) (γ k) := fun k => by
    rw [← isIntegral_algHom_iff ψ hψ]
    change IsIntegral _ (φ (γ k))
    rw [hγ k]
    refine isIntegral_mk U D (hS.mono fun i ⟨hi, hri⟩ => ?_)
    have := hi.1
    have hβ : β k i = b i (Fin.cast hri.symm k) := dite_eq_left hri
    obtain ⟨P, hPm, hPd, hPe⟩ := exists_monic_natDegree_le (A := A i) (β k i)
      (hβ ▸ (hb i hi).2.1 _)
    exact ⟨P, hPm, hPd.trans hi.2.1, hPe⟩
  -- they span the integral closure
  let v : Fin m → integralClosure (UP U A) L := fun k => ⟨γ k, hγint k⟩
  refine Module.Finite.of_surjective (Fintype.linearCombination (UP U A) v) fun w => ?_
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (φ w)
  have hxint : IsIntegral (UP U A) (Ideal.Quotient.mk (nilGerm (R := B) U) x) := by
    rw [hx]
    exact (isIntegral_algHom_iff ψ hψ).2 w.property
  have hcoef : ∀ i, ∃ c : Fin m → A i, (Pr i ∧ r i = m ∧ IsIntegral (A i) (x i)) →
      x i = ∑ k, algebraMap (A i) (B i) (c k) * β k i := fun i => by
    by_cases h : Pr i ∧ r i = m ∧ IsIntegral (A i) (x i)
    · obtain ⟨hi, hri, hxi⟩ := h
      obtain ⟨c, hc⟩ := (hb i hi).2.2 (x i) hxi
      refine ⟨fun k => c (Fin.cast hri.symm k), fun _ => ?_⟩
      rw [hc]
      refine Fintype.sum_equiv (finCongr hri) _ _ fun k => ?_
      simp only [β, hri, ↓reduceDIte, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Algebra.smul_def]
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hcoef
  refine ⟨fun k => Ideal.Quotient.mk _ (fun i => c i k), Subtype.ext (hφ ?_)⟩
  have hterm : ∀ k, φ ((Ideal.Quotient.mk (nilGerm (R := A) U) fun i => c i k) • γ k) =
      Ideal.Quotient.mk (nilGerm (R := B) U)
        (fun i => algebraMap (A i) (B i) (c i k) * β k i) := fun k => by
    rw [Algebra.smul_def, map_mul, hψc, hγ, algebraMap_mk, ← map_mul]
    rfl
  rw [Fintype.linearCombination_apply, ← hx, AddSubmonoidClass.coe_finsetSum]
  simp_rw [SetLike.val_smul]
  rw [map_sum, Finset.sum_congr rfl fun k _ => hterm k, ← map_sum, mk_eq_mk_iff]
  refine (hS.and (eventually_isIntegral U hxint)).mono fun i ⟨⟨hi, hri⟩, hxi⟩ => ?_
  rw [Finset.sum_apply, hc i ⟨hi, hri, hxi⟩]

end Core

/-! ### The main theorem -/

section Main

attribute [local instance] upAlgebra algK algK_tower Polynomial.fact_irreducible_factor

universe u

variable {ι : Type u} (U : Ultrafilter ι) (A : ι → Type u) [∀ i, CommRing (A i)]
  [∀ i, IsDomain (A i)]

/-- The `i`-th coordinate of a polynomial over `∏ A i`, over `Frac (A i)`. -/
noncomputable def coordPoly (Fh : (∀ i, A i)[X]) (i : ι) : (FractionRing (A i))[X] :=
  (Fh.map (Pi.evalRingHom A i)).map (algebraMap (A i) (FractionRing (A i)))

/-- The field generated by a root of an irreducible factor of `coordPoly`. -/
abbrev coordField (Fh : (∀ i, A i)[X]) (i : ι) : Type u :=
  AdjoinRoot (factor (coordPoly A Fh i))

instance charZero_UP [∀ i, CharZero (A i)] : CharZero (UP U A) := ⟨fun m n h => by
  rw [← map_natCast (Ideal.Quotient.mk (nilGerm (R := A) U)),
    ← map_natCast (Ideal.Quotient.mk (nilGerm (R := A) U)) n, mk_eq_mk_iff] at h
  obtain ⟨i, hi⟩ := h.exists
  exact Nat.cast_injective (R := A i) (by simpa using hi)⟩

/-- **An ultraproduct of characteristic-zero PIDs is N-2.** -/
theorem isJapanese [∀ i, IsPrincipalIdealRing (A i)] [∀ i, CharZero (A i)] :
    P138.IsJapanese (UP U A) := by
  classical
  intro L _ _ _ _ hfin
  have : CharZero (FractionRing (UP U A)) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (UP U A) (FractionRing (UP U A)))
  have : FiniteDimensional (FractionRing (UP U A)) L := hfin
  let pb := Field.powerBasisOfFiniteOfSeparable (FractionRing (UP U A)) L
  have hfint : IsIntegral (FractionRing (UP U A)) pb.gen := .of_finite _ _
  set f := minpoly (FractionRing (UP U A)) pb.gen with hf
  have hn : 0 < f.natDegree := minpoly.natDegree_pos hfint
  have hfm : f.Monic := minpoly.monic hfint
  obtain ⟨b, hbM, hbF⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (UP U A)) f
  set F := IsLocalization.integerNormalization (nonZeroDivisors (UP U A)) f
  obtain ⟨Fh, hFh⟩ := map_surjective (Ideal.Quotient.mk (nilGerm (R := A) U))
    Ideal.Quotient.mk_surjective F
  have hb0 : algebraMap (UP U A) (FractionRing (UP U A)) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero hbM)
  have hcoef : F.coeff f.natDegree ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff f.natDegree) hbF
    simp only [coeff_map, h, map_zero, AddMonoidAlgebra.coeff_smul_apply, hfm.coeff_natDegree] at this
    rw [Algebra.smul_def, mul_one] at this
    exact hb0 this.symm
  have hS1 : ∀ᶠ i in (U : Filter ι), (Fh.coeff f.natDegree) i ≠ 0 := by
    have : ¬ ∀ᶠ i in (U : Filter ι), (Fh.coeff f.natDegree) i = 0 := by
      rw [← mk_eq_zero_iff, ← coeff_map, hFh]
      exact hcoef
    rwa [← Ultrafilter.eventually_not] at this
  -- coordinatewise facts
  have hG : ∀ i, (Fh.coeff f.natDegree) i ≠ 0 → coordPoly A Fh i ≠ 0 ∧
      (coordPoly A Fh i).natDegree ≠ 0 ∧ (coordPoly A Fh i).natDegree ≤ Fh.natDegree := by
    intro i hi
    have hc : (coordPoly A Fh i).coeff f.natDegree ≠ 0 := by
      rw [coordPoly, coeff_map, coeff_map]
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hi
    refine ⟨fun h => hc (by rw [h, coeff_zero]), ?_, ?_⟩
    · exact (hn.trans_le (le_natDegree_of_ne_zero hc)).ne'
    · exact (natDegree_map_le).trans natDegree_map_le
  let θ : ∀ i, coordField A Fh i := fun i => AdjoinRoot.root _
  have hroot : aeval (Ideal.Quotient.mk (nilGerm (R := coordField A Fh) U) θ) f = 0 := by
    have h1 : aeval (Ideal.Quotient.mk (nilGerm (R := coordField A Fh) U) θ) F = 0 := by
      rw [← hFh, aeval_mk_map, mk_eq_zero_iff]
      refine hS1.mono fun i hi => ?_
      obtain ⟨-, hdeg, -⟩ := hG i hi
      obtain ⟨g, hg⟩ := factor_dvd_of_natDegree_ne_zero hdeg
      rw [← aeval_map_algebraMap (FractionRing (A i))]
      change aeval (AdjoinRoot.root _) (coordPoly A Fh i) = 0
      refine (congrArg (aeval (AdjoinRoot.root _)) hg).trans ?_
      rw [map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    have h2 : aeval (Ideal.Quotient.mk (nilGerm (R := coordField A Fh) U) θ)
        (F.map (algebraMap (UP U A) (FractionRing (UP U A)))) = 0 := by
      rw [aeval_map_algebraMap]
      exact h1
    have hsm : b • f = C (algebraMap (UP U A) (FractionRing (UP U A)) b) * f := by
      rw [← smul_eq_C_mul, algebraMap_smul]
    rw [hbF, hsm, map_mul, aeval_C, mul_eq_zero] at h2
    exact h2.resolve_left ((_root_.map_ne_zero _).2 hb0)
  refine finite_integralClosure_core U A (coordField A Fh) θ Fh.natDegree ?_
    (pb.lift _ hroot) pb.gen (pb.lift_gen _ hroot)
  refine hS1.mono fun i hi => ?_
  obtain ⟨hG0, hdeg, hle⟩ := hG i hi
  have hne : factor (coordPoly A Fh i) ≠ 0 := (irreducible_factor _).ne_zero
  have hdvd := factor_dvd_of_natDegree_ne_zero hdeg
  have hfle : (factor (coordPoly A Fh i)).natDegree ≤ Fh.natDegree :=
    (natDegree_le_of_dvd hdvd hG0).trans hle
  refine ⟨(AdjoinRoot.powerBasis hne).finite, ?_, fun y => AdjoinRoot.exists_eq_sum hne hfle y⟩
  rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim]
  exact hfle

end Main

end UltraN2

end DartLean
