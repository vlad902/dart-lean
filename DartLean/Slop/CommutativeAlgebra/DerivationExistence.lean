module

public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Localization.FractionRing
public import DartLean.Slop.CommutativeAlgebra.RegularityDerivations

@[expose] public section

universe u v w

open Polynomial IntermediateField

namespace DartLean

/-! # Existence of derivations (Stacks 07PH)

Stacks [07PH](https://stacks.math.columbia.edu/tag/07PH) (= Algebra, Lemma 15.49.5) says: *let `p`
be a prime, `B` a domain with `p = 0` in `B` which is of finite type over a Noetherian complete
local ring, and `f ∈ B` an element which is not a `p`-th power in `Frac B`; then there is a
derivation `D : B → B` with `D f ≠ 0`.*  It is the input that makes the characteristic-`p` half of
"a Noetherian complete local ring is a G-ring" (Stacks 07PS, via 07PR) work.

This file proves everything in 07PH except the choice of an auxiliary subfield, i.e. it proves the
statement **relative to a subfield `F` of `Frac B` that contains all `p`-th powers together with
the image of a ring over which `B` is module-finite**:

* `exists_derivation_apply_eq_one` — the field-theoretic core.  If `L` has characteristic `p`,
  `F ⊆ L` is a subfield with `L ^ p ⊆ F` and `L / F` is finite, then every `f ∈ L \ F` admits an
  `F`-derivation `D : L → L` with `D f = 1`.  No `p`-basis theory: `F⟮f⟯ ≅ F[X] ⧸ (X ^ p - f ^ p)`
  carries `d/dX`, and each further step `M ↝ M⟮x⟯` is free because `x ^ p ∈ F` is killed
  (`exists_derivation_adjoin_simple`).
* `exists_derivation_ne_zero_of_notMem` / `…_of_notMem_subfield` — the descent to `B`, i.e.
  Stacks [07PE(3)](https://stacks.math.columbia.edu/tag/07PE): a common denominator `g` for the
  values of `D` on a finite set of `A`-module generators makes `g • D` preserve `B`, because `D`
  is `F`-linear and `A` maps into `F`.
* `exists_derivation_ne_zero_of_notMem_pow` — the special case `F = L ^ p`, which is *exactly*
  07PH whenever `B` is module-finite over a subring consisting of `p`-th powers.  This covers
  Stacks 07PR over a perfect residue field, where `B` is finite over `k⟦x₁ ^ p, …, x_n ^ p⟧`.

**07PH in general** (i.e. for imperfect `k` of infinite `p`-degree) is now **complete**; the
remaining inputs live in three companion files:

* `DartLean/Slop/CommutativeAlgebra/SubfieldIntersection.lean` — Stacks 07P3 and **07P4(2)**
  (`mem_spanCoeff_of_forall`), which is what turns "the family of `k'` has intersection `k ^ p`"
  into "`f` avoids one of the `L ^ p · K_{k'}`".  No tower of primitive extensions is needed.
* `DartLean/Slop/PowerSeries/PowerSeriesSubfield.lean` — `k⟦x⟧` is module-finite over `k'⟦x ^ p⟧`
  (`finite_coeffSubring`), `k ^ p⟦x ^ p⟧` is exactly the set of `p`-th powers
  (`exists_pow_of_mem_coeffSubring`), and the division lemma `Frac (A_{k'}) ∩ A = A_{k'}`
  (`mem_coeffSubring_of_mul_mem`).  `exists_derivation_ne_zero_of_notMem_pow_mvPowerSeries`
  there **is** 07PH whenever `[k : k ^ p] < ∞`.
* `DartLean/Slop/CommutativeAlgebra/PBasis.lean` — Stacks **07P2**, existence of a `p`-basis, and the resulting
  directed family of finite-index subfields with intersection `k ^ p`
  (`PBasis.exists_isDirectedInter`).

The general capstone is
`exists_derivation_ne_zero_of_notMem_pow_mvPowerSeries_of_injective` in
`DartLean/Slop/CommutativeAlgebra/DerivationExistenceGeneral.lean`.
-/

/-- Transport a derivation along an algebra isomorphism. -/
noncomputable def Derivation.congr {R A B : Type*} [CommSemiring R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (D : Derivation R A A) : Derivation R B B :=
  Derivation.liftOfRightInverse (f := (e : A →ₐ[R] B)) (f_inv := e.symm)
    (fun b ↦ by simp) (d := D) (fun x hx ↦ by
      have : x = 0 := by simpa using congrArg e.symm hx
      simp [this])

@[simp]
theorem Derivation.congr_apply {R A B : Type*} [CommSemiring R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (D : Derivation R A A) (a : A) :
    Derivation.congr e D (e a) = e (D a) :=
  Derivation.liftOfRightInverse_apply (f := (e : A →ₐ[R] B)) _ _ a

section Step

variable {p : ℕ} {F K L : Type*} [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

/-- Auxiliary form of the extension step.  If `x ∉ K` and `x ^ p = c' ∈ K`, then the minimal
polynomial of `x` over `K` is `X ^ p - C c'`, so any `F`-derivation `d` of `K[X]` killing that
polynomial descends to `K⟮x⟯ ≅ K[X] ⧸ (X ^ p - C c')`. -/
theorem exists_derivation_adjoin_simple_aux [hp : Fact p.Prime] [CharP L p]
    (x : L) (hx : x ∉ (⊥ : IntermediateField K L)) (c' : K) (hcL : algebraMap K L c' = x ^ p)
    (d : Derivation F K[X] K[X]) (hdg : d ((X : K[X]) ^ p - C c') = 0) :
    ∃ D' : Derivation F ↥K⟮x⟯ ↥K⟮x⟯, ∀ q : K[X],
      D' ((aeval (AdjoinSimple.gen K x)).restrictScalars F q)
        = (aeval (AdjoinSimple.gen K x)).restrictScalars F (d q) := by
  have hpne : p ≠ 0 := hp.out.ne_zero
  have hroot : (aeval x) ((X : K[X]) ^ p - C c') = 0 := by simp [hcL]
  have hmonic : ((X : K[X]) ^ p - C c').Monic := monic_X_pow_sub_C c' hpne
  have hxint : IsIntegral K x := ⟨_, hmonic, hroot⟩
  have hirr : Irreducible ((X : K[X]) ^ p - C c') := by
    refine irreducible_X_pow_sub_C_of_prime hp.out (fun b hb ↦ hx ?_)
    rw [IntermediateField.mem_bot]
    refine ⟨b, ?_⟩
    have h0 : (algebraMap K L b - x) ^ p = 0 := by
      rw [sub_pow_char _ (p := p), ← map_pow, hb, hcL, sub_self]
    have := pow_eq_zero_iff hpne |>.mp h0
    linear_combination this
  have hmin : minpoly K x = (X : K[X]) ^ p - C c' :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm
  set φ : K[X] →ₐ[F] ↥K⟮x⟯ := (aeval (AdjoinSimple.gen K x)).restrictScalars F with hφdef
  have hφcoe : ∀ q : K[X], ((φ q : ↥K⟮x⟯) : L) = aeval x q := by
    intro q; simp [hφdef]
  have hφ : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ K⟮x⟯.toSubalgebra := hy
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hxint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hy'
    obtain ⟨q, hq⟩ := hy'
    exact ⟨q, Subtype.ext (by rw [hφcoe]; exact hq)⟩
  have hgzero : φ ((X : K[X]) ^ p - C c') = 0 := by
    apply Subtype.ext
    rw [hφcoe]
    simpa using hroot
  have hd : ∀ q : K[X], φ q = 0 → φ (d q) = 0 := by
    intro q hq
    have hax : (aeval x) q = 0 := by rw [← hφcoe, hq]; rfl
    have hdvd : minpoly K x ∣ q := minpoly.dvd K x hax
    rw [hmin] at hdvd
    obtain ⟨r, rfl⟩ := hdvd
    rw [Derivation.leibniz, hdg]
    simp [smul_eq_mul, hgzero]
  exact ⟨Derivation.liftOfSurjective hφ hd, fun q ↦ Derivation.liftOfSurjective_apply hφ hd q⟩

/-- **The extension step for `p`-th roots.**  If `x ^ p` already lies in the base field `F`, then
every `F`-derivation of `K` extends to `K⟮x⟯`.  This is the elementary fact behind Stacks
[07PH](https://stacks.math.columbia.edu/tag/07PH): the minimal polynomial of `x` over `K` is
`X ^ p - x ^ p`, whose coefficients are killed by `D`, so the coefficientwise extension of `D` to
`K[X]` (which sends `X` to `0`) preserves the kernel of `K[X] → K⟮x⟯`. -/
theorem exists_derivation_adjoin_simple [hp : Fact p.Prime] [CharP L p]
    (D : Derivation F K K) (x : L) (c : F) (hc : algebraMap F L c = x ^ p) :
    ∃ D' : Derivation F ↥K⟮x⟯ ↥K⟮x⟯,
      ∀ a : K, D' (algebraMap K ↥K⟮x⟯ a) = algebraMap K ↥K⟮x⟯ (D a) := by
  set c' : K := algebraMap F K c with hc'def
  have hcL : algebraMap K L c' = x ^ p := by
    rw [hc'def, ← IsScalarTower.algebraMap_apply]; exact hc
  by_cases hx : x ∈ (⊥ : IntermediateField K L)
  · -- `x` already lies in `K`, so `K⟮x⟯ = ⊥ ≅ K` and we merely transport `D`.
    have hbot : K⟮x⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr hx
    let e : ↥K⟮x⟯ ≃ₐ[K] K :=
      (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv K L)
    refine ⟨Derivation.congr ((e.symm).restrictScalars F) D, fun a ↦ ?_⟩
    have h1 : (e.symm.restrictScalars F) a = algebraMap K ↥K⟮x⟯ a := by
      simpa using e.symm.commutes a
    have h2 : (e.symm.restrictScalars F) (D a) = algebraMap K ↥K⟮x⟯ (D a) := by
      simpa using e.symm.commutes (D a)
    rw [← h1, Derivation.congr_apply, h2]
  · have hdg : D.polyLift ((X : K[X]) ^ p - C c') = 0 := by
      rw [map_sub, Derivation.polyLift_X_pow, Derivation.polyLift_C, hc'def,
        Derivation.map_algebraMap]
      simp
    obtain ⟨D', hD'⟩ := exists_derivation_adjoin_simple_aux (F := F) x hx c' hcL D.polyLift hdg
    refine ⟨D', fun a ↦ ?_⟩
    have hCa : ∀ b : K, ((aeval (AdjoinSimple.gen K x)).restrictScalars F) (C b)
        = algebraMap K ↥K⟮x⟯ b := by
      intro b
      apply Subtype.ext
      simp only [AlgHom.coe_restrictScalars', aeval_C]
    rw [← hCa a, hD' (C a), Derivation.polyLift_C, hCa (D a)]

/-- The base case: a derivation of `F⟮f⟯` sending `f` to `1`, when `f ^ p ∈ F` but `f ∉ F`.
Here we transport `d/dX` instead of the coefficientwise derivation. -/
theorem exists_derivation_adjoin_gen [hp : Fact p.Prime] [CharP L p] [CharP F p]
    (f : L) (hf : f ∉ (⊥ : IntermediateField F L)) (c : F) (hc : algebraMap F L c = f ^ p) :
    ∃ D : Derivation F ↥F⟮f⟯ ↥F⟮f⟯, D (AdjoinSimple.gen F f) = 1 := by
  have hdg : (Polynomial.derivative' (R := F)) ((X : F[X]) ^ p - C c) = 0 := by
    change Polynomial.derivative ((X : F[X]) ^ p - C c) = 0
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero]
    simp
  obtain ⟨D, hD⟩ :=
    exists_derivation_adjoin_simple_aux (F := F) (K := F) f hf c hc
      (Polynomial.derivative' (R := F)) hdg
  refine ⟨D, ?_⟩
  have hX : (AdjoinSimple.gen F f) = ((aeval (AdjoinSimple.gen F f)).restrictScalars F) (X : F[X]) := by
    simp
  rw [hX, hD (X : F[X])]
  change ((aeval (AdjoinSimple.gen F f)).restrictScalars F)
    (Polynomial.derivative (X : F[X])) = 1
  simp

end Step

section Core

variable {p : ℕ} {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **The field-theoretic heart of Stacks [07PH](https://stacks.math.columbia.edu/tag/07PH).**
Let `L` be a field of characteristic `p` which is finite over a subfield `F` containing all
`p`-th powers.  Then any element of `L` outside `F` is detected by an `F`-derivation of `L`.

The proof is elementary: `F⟮f⟯ = F[X] ⧸ (X ^ p - f ^ p)` carries the derivation `d/dX`, and any
`F`-derivation of an intermediate field `M` extends to `M⟮x⟯` because `x ^ p ∈ F` is killed. -/
theorem exists_derivation_apply_eq_one [hp : Fact p.Prime] [CharP L p] [FiniteDimensional F L]
    (hpow : ∀ x : L, ∃ c : F, algebraMap F L c = x ^ p)
    {f : L} (hf : f ∉ (⊥ : IntermediateField F L)) :
    ∃ D : Derivation F L L, D f = 1 := by
  have : CharP F p := by
    constructor
    intro n
    rw [← CharP.cast_eq_zero_iff L p n, ← map_natCast (algebraMap F L) n,
      map_eq_zero_iff _ (algebraMap F L).injective]
  obtain ⟨c, hc⟩ := hpow f
  obtain ⟨D₀, hD₀⟩ := exists_derivation_adjoin_gen (p := p) f hf c hc
  have hfM : ∀ M : IntermediateField ↥F⟮f⟯ L, f ∈ M := fun M ↦ by
    have h := M.algebraMap_mem (AdjoinSimple.gen F f)
    rwa [AdjoinSimple.algebraMap_gen] at h
  have key : ∀ M : IntermediateField ↥F⟮f⟯ L, ∃ D : Derivation F ↥M ↥M, D ⟨f, hfM M⟩ = 1 := by
    refine IntermediateField.induction_on_adjoin ?_ ?_
    · let e : ↥(⊥ : IntermediateField ↥F⟮f⟯ L) ≃ₐ[↥F⟮f⟯] ↥F⟮f⟯ := IntermediateField.botEquiv ↥F⟮f⟯ L
      refine ⟨Derivation.congr (e.symm.restrictScalars F) D₀, ?_⟩
      have h1 : (e.symm.restrictScalars F) (AdjoinSimple.gen F f)
          = (⟨f, hfM ⊥⟩ : ↥(⊥ : IntermediateField ↥F⟮f⟯ L)) := by
        have := e.symm.commutes (AdjoinSimple.gen F f)
        simp only [AlgEquiv.coe_restrictScalars] at this ⊢
        rw [show algebraMap ↥F⟮f⟯ ↥F⟮f⟯ (AdjoinSimple.gen F f) = AdjoinSimple.gen F f from rfl] at this
        rw [this]
        apply Subtype.ext
        rfl
      rw [← h1, Derivation.congr_apply, hD₀]
      simp
    · intro M x ih
      obtain ⟨D, hD⟩ := ih
      obtain ⟨c', hc'⟩ := hpow x
      have : IsScalarTower F ↥M L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      obtain ⟨D', hD'⟩ := exists_derivation_adjoin_simple (F := F) (K := ↥M) (L := L) D x c' hc'
      refine ⟨D', ?_⟩
      have hgoal : D' (algebraMap ↥M ↥M⟮x⟯ ⟨f, hfM M⟩) = 1 := by
        rw [hD' ⟨f, hfM M⟩, hD, map_one]
      exact hgoal
  obtain ⟨D, hD⟩ := key ⊤
  refine ⟨Derivation.congr
    ((IntermediateField.topEquiv (F := ↥F⟮f⟯) (E := L)).restrictScalars F) D, ?_⟩
  have htop : ((IntermediateField.topEquiv (F := ↥F⟮f⟯) (E := L)).restrictScalars F)
      (⟨f, hfM ⊤⟩ : ↥(⊤ : IntermediateField ↥F⟮f⟯ L)) = f := by
    exact rfl
  have hkey := Derivation.congr_apply
    ((IntermediateField.topEquiv (F := ↥F⟮f⟯) (E := L)).restrictScalars F) D ⟨f, hfM ⊤⟩
  rw [htop, hD, map_one] at hkey
  exact hkey

end Core

section Corestrict

variable {B L : Type*} [CommRing B] [CommRing L] [Algebra B L]

/-- The `B`-valued function underlying a derivation `B → L` all of whose values lie in `B`. -/
noncomputable def derivationPreimage (D : Derivation ℤ B L)
    (h : ∀ b : B, ∃ b' : B, algebraMap B L b' = D b) (b : B) : B := (h b).choose

@[simp]
theorem algebraMap_derivationPreimage (D : Derivation ℤ B L)
    (h : ∀ b : B, ∃ b' : B, algebraMap B L b' = D b) (b : B) :
    algebraMap B L (derivationPreimage D h b) = D b := (h b).choose_spec

/-- Corestrict a derivation `B → L` all of whose values lie in (the image of) `B`. -/
noncomputable def Derivation.corestrict (D : Derivation ℤ B L)
    (h : ∀ b : B, ∃ b' : B, algebraMap B L b' = D b)
    (hinj : Function.Injective (algebraMap B L)) : Derivation ℤ B B where
  toFun := derivationPreimage D h
  map_add' b₁ b₂ := hinj (by simp)
  map_smul' n b := hinj (by simp [Algebra.smul_def])
  map_one_eq_zero' := hinj (by simp)
  leibniz' b₁ b₂ := hinj (by simp [Algebra.smul_def, D.leibniz])

@[simp]
theorem Derivation.algebraMap_corestrict (D : Derivation ℤ B L)
    (h : ∀ b : B, ∃ b' : B, algebraMap B L b' = D b)
    (hinj : Function.Injective (algebraMap B L)) (b : B) :
    algebraMap B L (Derivation.corestrict D h hinj b) = D b :=
  algebraMap_derivationPreimage D h b

end Corestrict

section Descent

variable {A B L F : Type*} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]
  [Field L] [Algebra B L] [IsFractionRing B L] [Field F] [Algebra F L]
variable {p : ℕ}

/-- A finite set of elements of the fraction field of `B` admits a common denominator in `B`. -/
theorem exists_common_denominator (T : Finset L) :
    ∃ g : B, g ≠ 0 ∧ ∀ t ∈ T, ∃ b : B, algebraMap B L b = algebraMap B L g * t := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert t T _ht ih =>
      obtain ⟨g, hg, hgT⟩ := ih
      obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := B) t
      have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
      have hdL : algebraMap B L d ≠ 0 := fun hcon ↦ hd0 (IsFractionRing.injective B L (by rw [map_zero]; exact hcon))
      refine ⟨g * d, mul_ne_zero hg hd0, fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · refine ⟨g * n, ?_⟩
        rw [← hnd, map_mul, map_mul]
        field_simp
      · obtain ⟨b, hb⟩ := hgT u hu
        exact ⟨d * b, by rw [map_mul, hb, map_mul]; ring⟩

/-- If `B` is a finite `A`-algebra, `L = Frac B`, and `F ⊆ L` is a subfield containing all `p`-th
powers and the image of `A`, then `L` is a finite extension of `F`.  Indeed `L` is spanned over
`F` by any finite set of `A`-module generators of `B`, since `1 / c = (1 / c ^ p) * c ^ (p - 1)`. -/
theorem finiteDimensional_of_module_finite [Module.Finite A B] (hp : p ≠ 0)
    (hpow : ∀ x : L, ∃ c : F, algebraMap F L c = x ^ p)
    (hA : ∀ a : A, ∃ c : F, algebraMap F L c = algebraMap B L (algebraMap A B a)) :
    FiniteDimensional F L := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule A B).FG)
  have hB : ∀ b : B, algebraMap B L b ∈
      Submodule.span F ((s.image (algebraMap B L) : Finset L) : Set L) := by
    intro b
    have hb : b ∈ (⊤ : Submodule A B) := trivial
    rw [← hs] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨x, hx, rfl⟩)
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | smul a x _ ih =>
        obtain ⟨c, hc⟩ := hA a
        have hrw : algebraMap B L (a • x) = c • algebraMap B L x := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, hc]
        rw [hrw]
        exact Submodule.smul_mem _ c ih
  refine Module.Finite.of_fg_top ⟨s.image (algebraMap B L), ?_⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨x, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := B) y
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdL : algebraMap B L d ≠ 0 := fun hcon ↦ hd0 (IsFractionRing.injective B L (by rw [map_zero]; exact hcon))
  obtain ⟨e, he⟩ := hpow (algebraMap B L d)
  have he0 : algebraMap F L e ≠ 0 := by rw [he]; exact pow_ne_zero _ hdL
  have hpp : (algebraMap B L d) ^ p = algebraMap B L d * (algebraMap B L d) ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : algebraMap B L x / algebraMap B L d
      = (e⁻¹ : F) • algebraMap B L (x * d ^ (p - 1)) := by
    rw [Algebra.smul_def, map_inv₀, he, hpp, map_mul, map_pow]
    field_simp
  rw [key]
  exact Submodule.smul_mem _ _ (hB _)

/-- **Stacks [07PH](https://stacks.math.columbia.edu/tag/07PH), relative form.**  Let `B` be a
domain of characteristic `p`, module-finite over a ring `A`, with fraction field `L`, and let
`F ⊆ L` be a subfield containing every `p`-th power of `L` and the image of `A`.  Then every
element of `B` whose image in `L` avoids `F` is detected by a derivation `D : B → B`.

The two ingredients are `exists_derivation_apply_eq_one` (a derivation of `L` over `F` with
`D f = 1`) and clearing denominators: `D` is `F`-linear, hence `A`-linear, so a single common
denominator `g` for the values of `D` on a finite set of `A`-module generators of `B` makes
`g • D` preserve `B`.  This is the mechanism of Stacks
[07PE(3)](https://stacks.math.columbia.edu/tag/07PE). -/
theorem exists_derivation_ne_zero_of_notMem [Module.Finite A B] [hp : Fact p.Prime] [CharP L p]
    (hpow : ∀ x : L, ∃ c : F, algebraMap F L c = x ^ p)
    (hA : ∀ a : A, ∃ c : F, algebraMap F L c = algebraMap B L (algebraMap A B a))
    {f : B} (hf : algebraMap B L f ∉ (⊥ : IntermediateField F L)) :
    ∃ D : Derivation ℤ B B, D f ≠ 0 := by
  classical
  have hinj : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  have : FiniteDimensional F L :=
    finiteDimensional_of_module_finite (A := A) hp.out.ne_zero hpow hA
  obtain ⟨D, hD⟩ := exists_derivation_apply_eq_one (p := p) hpow hf
  have hDA : ∀ a : A, D (algebraMap B L (algebraMap A B a)) = 0 := fun a ↦ by
    obtain ⟨c, hc⟩ := hA a
    rw [← hc, Derivation.map_algebraMap]
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule A B).FG)
  obtain ⟨g, hg0, hgspec⟩ :=
    exists_common_denominator (B := B) (s.image (fun b ↦ D (algebraMap B L b)))
  set E : Derivation ℤ B L := g • ((Derivation.restrictScalars ℤ D).compAlgebraMap B) with hEdef
  have hE : ∀ b : B, E b = algebraMap B L g * D (algebraMap B L b) := by
    intro b
    rw [hEdef]
    simp [Algebra.smul_def]
  have hEmem : ∀ b : B, ∃ b' : B, algebraMap B L b' = E b := by
    intro b
    have hb : b ∈ (⊤ : Submodule A B) := trivial
    rw [← hs] at hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨b', hb'⟩ := hgspec _ (Finset.mem_image_of_mem _ hx)
        exact ⟨b', by rw [hb', hE]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
        obtain ⟨u, hu⟩ := ihx
        obtain ⟨v, hv⟩ := ihy
        exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩
    | smul a x _ ih =>
        obtain ⟨u, hu⟩ := ih
        refine ⟨a • u, ?_⟩
        have hax : algebraMap B L (a • x)
            = algebraMap B L (algebraMap A B a) * algebraMap B L x := by
          rw [Algebra.smul_def, map_mul]
        rw [Algebra.smul_def, map_mul, hu, hE, hE, hax, Derivation.leibniz, hDA]
        simp only [smul_eq_mul]
        ring
  refine ⟨Derivation.corestrict E hEmem hinj, ?_⟩
  intro hzero
  have h1 := Derivation.algebraMap_corestrict E hEmem hinj f
  rw [hzero, map_zero, hE, hD, mul_one] at h1
  exact hg0 (hinj (by rw [map_zero]; exact h1.symm))

/-- `Subfield`-flavoured restatement of `exists_derivation_ne_zero_of_notMem`. -/
theorem exists_derivation_ne_zero_of_notMem_subfield [Module.Finite A B] [Fact p.Prime]
    [CharP L p] (F : Subfield L) (hpow : ∀ x : L, x ^ p ∈ F)
    (hA : ∀ a : A, algebraMap B L (algebraMap A B a) ∈ F)
    {f : B} (hf : algebraMap B L f ∉ F) :
    ∃ D : Derivation ℤ B B, D f ≠ 0 := by
  refine exists_derivation_ne_zero_of_notMem (A := A) (F := ↥F) (p := p)
    (fun x ↦ ⟨⟨x ^ p, hpow x⟩, rfl⟩) (fun a ↦ ⟨⟨_, hA a⟩, rfl⟩) ?_
  intro hmem
  rw [IntermediateField.mem_bot] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact hf (hc ▸ c.property)

/-- **Stacks [07PH](https://stacks.math.columbia.edu/tag/07PH), in the form the char-`p`
G-ring argument uses it.**  Let `B` be a domain of characteristic `p` with fraction field `L`,
module-finite over a subring `A` *all of whose elements are `p`-th powers in `L`*.  Then every
`f ∈ B` which is not a `p`-th power in `L` is detected by a derivation `D : B → B`.

The hypothesis on `A` holds, for instance, for `B` finite over `A = k⟦x₁ ^ p, …, x_n ^ p⟧` with
`k` perfect, which is the case of Stacks 07PR with a perfect residue field: there `A` is exactly
the ring of `p`-th powers of `k⟦x₁, …, x_n⟧`.  For imperfect `k` one must instead feed
`exists_derivation_ne_zero_of_notMem_subfield` the subfield `L ^ p · Frac (k'⟦x^p⟧)` for a
suitable finite-index subfield `k' ⊆ k`; see the module docstring. -/
theorem exists_derivation_ne_zero_of_notMem_pow [Module.Finite A B] [hp : Fact p.Prime]
    [CharP L p] (hApow : ∀ a : A, ∃ u : L, u ^ p = algebraMap B L (algebraMap A B a))
    {f : B} (hf : ∀ u : L, u ^ p ≠ algebraMap B L f) :
    ∃ D : Derivation ℤ B B, D f ≠ 0 := by
  have : ExpChar L p := ExpChar.prime hp.out
  refine exists_derivation_ne_zero_of_notMem_subfield (A := A) (p := p)
    (frobenius L p).fieldRange (fun x ↦ ⟨x, rfl⟩) (fun a ↦ ?_) ?_
  · obtain ⟨u, hu⟩ := hApow a
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    exact hf u hu

end Descent

end DartLean
