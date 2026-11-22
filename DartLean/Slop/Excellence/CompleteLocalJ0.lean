module

public import DartLean.Slop.CommutativeAlgebra.GenericSmoothness
public import DartLean.Slop.Excellence.GeomRegularFibre
public import DartLean.Slop.Excellence.N2Japanese

@[expose] public section

universe u

namespace DartLean

open IsLocalRing Polynomial

open scoped TensorProduct

/-! # Stacks [07PI]: a Noetherian complete local domain is J-0 -/

/-! ## Clearing denominators in a module-finite extension of domains -/

section Denominators

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]

/-- In a domain `B` with an injective map from `A`, a nonzero element `s` which is integral over
`A` divides a nonzero element of (the image of) `A`.

Take a nonzero polynomial `q` over `A` with `q s = 0` and of minimal degree; then `q.coeff 0 ≠ 0`
(otherwise divide by `X`, using that `B` is a domain and `s ≠ 0`), and
`q.coeff 0 = s * (- (divX q) s)`. -/
theorem exists_dvd_algebraMap_of_isIntegral {s : B} (hs : s ≠ 0) (hint : IsIntegral A s) :
    ∃ a : A, a ≠ 0 ∧ s ∣ algebraMap A B a := by
  classical
  have hA : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h1 : (1 : B) = 0 := by
      rw [← map_one (algebraMap A B), ← map_zero (algebraMap A B), Subsingleton.elim (1 : A) 0]
    exact one_ne_zero h1
  obtain ⟨q₀, hq₀m, hq₀⟩ := hint
  have key : ∀ n : ℕ, ∀ q : A[X], q ≠ 0 → q.natDegree ≤ n → Polynomial.aeval s q = 0 →
      ∃ a : A, a ≠ 0 ∧ s ∣ algebraMap A B a := by
    intro n
    induction n with
    | zero =>
        intro q hq0 hdeg hq
        by_cases h0 : q.coeff 0 = 0
        · exact absurd (by
            have : q = Polynomial.C (q.coeff 0) := (Polynomial.eq_C_of_natDegree_le_zero hdeg)
            rw [this, h0, map_zero]) hq0
        · refine ⟨q.coeff 0, h0, ?_⟩
          have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
          rw [hqC] at hq
          simp only [Polynomial.aeval_C] at hq
          exact ⟨0, by rw [hq, mul_zero]⟩
    | succ n ih =>
        intro q hq0 hdeg hq
        by_cases h0 : q.coeff 0 = 0
        · -- `q = X * divX q`
          have hqe : Polynomial.X * q.divX = q := by
            have := Polynomial.X_mul_divX_add q
            rw [h0, map_zero, add_zero] at this
            exact this
          have hd0 : q.divX ≠ 0 := by
            intro hcon
            rw [hcon, mul_zero] at hqe
            exact hq0 hqe.symm
          have hs' : Polynomial.aeval s q.divX = 0 := by
            have hmul : s * Polynomial.aeval s q.divX = 0 := by
              have : Polynomial.aeval s (Polynomial.X * q.divX) = 0 := by rw [hqe]; exact hq
              simpa using this
            rcases mul_eq_zero.mp hmul with h | h
            · exact absurd h hs
            · exact h
          have hdd : q.divX.natDegree ≤ n := by
            have h1 : q.natDegree ≠ 0 := by
              intro hcon
              refine hq0 ?_
              have hc : q = Polynomial.C (q.coeff 0) :=
                Polynomial.eq_C_of_natDegree_le_zero (le_of_eq hcon)
              rw [hc, h0, map_zero]
            have := Polynomial.natDegree_divX_eq_natDegree_tsub_one (p := q)
            omega
          exact ih q.divX hd0 hdd hs'
        · refine ⟨q.coeff 0, h0, ⟨-(Polynomial.aeval s q.divX), ?_⟩⟩
          have hx := Polynomial.X_mul_divX_add q
          have h2 : Polynomial.aeval s (Polynomial.X * q.divX + Polynomial.C (q.coeff 0)) = 0 := by
            rw [hx]; exact hq
          simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h2
          have h3 : algebraMap A B (q.coeff 0) = -(s * Polynomial.aeval s q.divX) :=
            eq_neg_of_add_eq_zero_right (by rw [← h2])
          rw [h3]; ring
  exact key q₀.natDegree q₀ hq₀m.ne_zero le_rfl hq₀

end Denominators

section Denominators2

variable {A B L : Type*} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
  [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A B L]

/-- **Clearing denominators.**  If `B` is module-finite over `A` (domains, `A → B` injective) and
`L = Frac B`, then every `x ∈ L` can be written as `b / a` with `b ∈ B` and `a ∈ A` nonzero. -/
theorem exists_algebraMap_mul_eq_algebraMap (x : L) :
    ∃ (a : A) (b : B), a ≠ 0 ∧ algebraMap A L a * x = algebraMap B L b := by
  obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero hv
  have hvL : algebraMap B L v ≠ 0 := fun h ↦ hv0 (IsFractionRing.injective B L (by simpa using h))
  have hint : IsIntegral A v := Algebra.IsIntegral.isIntegral (R := A) v
  obtain ⟨a, ha0, t, ht⟩ := exists_dvd_algebraMap_of_isIntegral hv0 hint
  refine ⟨a, t * u, ha0, ?_⟩
  rw [IsScalarTower.algebraMap_apply A B L, ht, map_mul, map_mul]
  field_simp

end Denominators2

/-! ## J-0 for a regular ring -/

/-- A Noetherian regular domain is J-0: its regular locus is everything. -/
theorem isJ0_of_isRegularRing (R : Type u) [CommRing R] [IsDomain R] [IsRegularRing R] :
    IsJ0 R := by
  refine ⟨Set.univ, isOpen_univ, ⟨⟨⊥, Ideal.isPrime_bot⟩, trivial⟩, ?_⟩
  intro q _
  exact IsRegularRing.isRegularLocalRing_localization q.asIdeal

/-! ## Adjoining one element: `C[b] ⊆ B` has fraction field `M(z)` -/

section Adjoin

open IntermediateField

variable {C B L M : Type u} [CommRing C] [IsDomain C] [CommRing B] [IsDomain B] [Field L]
  [Algebra C B] [Algebra B L] [IsFractionRing B L] [Algebra C L] [IsScalarTower C B L]
  [Field M] [Algebra C M] [IsFractionRing C M] [Algebra M L] [IsScalarTower C M L]

omit [IsDomain C] [IsDomain B] [IsFractionRing B L] [IsFractionRing C M] in
/-- `C[b] ⊆ B` maps into the subfield `M(z) ⊆ L`, where `z` is the image of `b`. -/
theorem algebraMap_mem_adjoin_simple (b : B) :
    ∀ x ∈ Algebra.adjoin C ({b} : Set B),
      algebraMap B L x ∈ M⟮algebraMap B L b⟯ := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact IntermediateField.mem_adjoin_simple_self _ _
  | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply C B L, IsScalarTower.algebraMap_apply C M L]
      exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- The induced ring map `C[b] → M(z)`. -/
def adjoinHom (b : B) :
    ↥(Algebra.adjoin C ({b} : Set B)) →+* ↥(M⟮algebraMap B L b⟯) where
  toFun x := ⟨algebraMap B L (x : B), algebraMap_mem_adjoin_simple (M := M) b x.val x.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

omit [IsDomain C] [IsDomain B] [IsFractionRing B L] [IsFractionRing C M] in
@[simp]
theorem coe_adjoinHom (b : B) (x : ↥(Algebra.adjoin C ({b} : Set B))) :
    ((adjoinHom (M := M) (L := L) b x : ↥(M⟮algebraMap B L b⟯)) : L) = algebraMap B L (x : B) :=
  rfl

omit [IsDomain B] in
/-- **`Frac (C[b]) = M(z)`.**  Every element of `M(z)` is a polynomial in `z` with coefficients in
`M = Frac C`; clearing the (finitely many) denominators writes it as a ratio of elements of
`C[b]`.  The `C[b]`-algebra structure on `M(z)` is described by `halg`. -/
theorem isFractionRing_adjoin (b : B) (hb : IsIntegral C b)
    [Algebra ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯)]
    (halg : ∀ x : ↥(Algebra.adjoin C ({b} : Set B)),
      ((algebraMap ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯) x :
          ↥(M⟮algebraMap B L b⟯)) : L) = algebraMap B L (x : B)) :
    IsFractionRing ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯) := by
  classical
  have hzint : IsIntegral M (algebraMap B L b) :=
    (hb.map (IsScalarTower.toAlgHom C B L)).tower_top (A := M)
  have hinj : Function.Injective
      (algebraMap ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯)) := by
    intro x y hxy
    have h : algebraMap B L (x : B) = algebraMap B L (y : B) := by
      rw [← halg x, ← halg y, hxy]
    exact Subtype.ext (IsFractionRing.injective B L h)
  have _ : FaithfulSMul ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  refine IsFractionRing.of_field _ _ fun y ↦ ?_
  -- `y` is a polynomial in `z` with coefficients in `M`
  have hsub : (M⟮algebraMap B L b⟯).toSubalgebra = Algebra.adjoin M {algebraMap B L b} :=
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hzint.isAlgebraic
  have hy : (y : L) ∈ Algebra.adjoin M ({algebraMap B L b} : Set L) := by
    rw [← hsub]; exact y.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨q, hq⟩ := hy
  obtain ⟨d, hd, hdq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors C) q
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hnum : (Polynomial.aeval b (IsLocalization.integerNormalization (nonZeroDivisors C) q)) ∈
      Algebra.adjoin C ({b} : Set B) := Polynomial.aeval_mem_adjoin_singleton C b
  have hdenL : ((algebraMap ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯)
      (algebraMap C _ d) : ↥(M⟮algebraMap B L b⟯)) : L) = algebraMap C L d := by
    rw [halg]
    exact (IsScalarTower.algebraMap_apply C B L d).symm
  have hdL0 : algebraMap C L d ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply C M L]
    intro hcon
    have h2 : algebraMap C M d = 0 :=
      (map_eq_zero_iff (algebraMap M L) (algebraMap M L).injective).mp hcon
    exact hd0 (IsFractionRing.injective C M (by rw [h2, map_zero]))
  have hden0 : (algebraMap ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯)
      (algebraMap C _ d)) ≠ 0 := by
    intro hcon
    apply hdL0
    rw [← hdenL, hcon]
    rfl
  refine ⟨⟨_, hnum⟩, algebraMap C _ d, ?_⟩
  rw [eq_div_iff hden0]
  refine Subtype.ext ?_
  have hnumL : ((algebraMap ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯)
      ⟨_, hnum⟩ : ↥(M⟮algebraMap B L b⟯)) : L) =
      Polynomial.aeval (algebraMap B L b)
        (IsLocalization.integerNormalization (nonZeroDivisors C) q) := by
    rw [halg]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom C B L) b _).symm
  have hPq : Polynomial.aeval (algebraMap B L b)
      (IsLocalization.integerNormalization (nonZeroDivisors C) q) =
      algebraMap C L d * (y : L) := by
    have h1 : Polynomial.aeval (algebraMap B L b)
        ((IsLocalization.integerNormalization (nonZeroDivisors C) q).map (algebraMap C M)) =
        Polynomial.aeval (algebraMap B L b)
          (IsLocalization.integerNormalization (nonZeroDivisors C) q) :=
      Polynomial.aeval_map_algebraMap M (algebraMap B L b) _
    rw [← h1, hdq]
    have hsm : d • q = Polynomial.C (algebraMap C M d) * q := by
      rw [Algebra.smul_def, Polynomial.algebraMap_apply]
    rw [hsm, map_mul, Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply C M L]
    exact congrArg (fun t : L ↦ algebraMap C L d * t) hq
  push_cast
  rw [hnumL, hdenL, hPq]
  ring

end Adjoin

/-! ## The inseparable step -/

section PthRoot

open IntermediateField

/-- **Stacks [07PG] in `AdjoinRoot` form.**  If `T` is a localization of `C` in which `D β`
becomes a unit and `T` is regular, then `T[X] ⧸ (X ^ p - β)` is a regular ring. -/
theorem isRegularRing_adjoinRoot_map {C : Type u} [CommRing C]
    (T : Type u) [CommRing T] [IsRegularRing T] [Algebra C T]
    (D : Derivation ℤ C C) (W : Submonoid C) [IsLocalization W T]
    (β : C) (hunit : IsUnit (algebraMap C T (D β))) (n : ℕ) :
    IsRegularRing (AdjoinRoot (((Polynomial.X : C[X]) ^ n - Polynomial.C β).map
      (algebraMap C T))) := by
  have hmap : ((Polynomial.X : C[X]) ^ n - Polynomial.C β).map (algebraMap C T) =
      (Polynomial.X : T[X]) ^ n - Polynomial.C (algebraMap C T β) := by simp
  rw [hmap]
  have hDu : IsUnit ((derivLocalization D W T) (algebraMap C T β)) := by
    rw [derivLocalization_algebraMap]; exact hunit
  exact isRegularRing_quotient_X_pow_sub_of_derivation (derivLocalization D W T)
    (algebraMap C T β) hDu n

/-- **The inseparable step of Stacks [07PI].**  `C` is a J-0 domain which is module-finite over
`A₀ = k⟦x₁,…,x_e⟧`, `M = Frac C`, and `z = ` image of `b ∈ B` is a `p`-th root of an element `β`
of `C` which does not lie in `M`.  Then `C[b]` is J-0. -/
theorem isJ0_adjoin_pth_root
    (A₀ : Type u) [CommRing A₀] [IsDomain A₀] [IsRegularRing A₀] (p : ℕ) [hp : Fact p.Prime]
    [CharP A₀ p] (hA : HasDerivationDetectingNonPow A₀ p)
    {C B L M : Type u} [CommRing C] [IsDomain C] [CommRing B] [IsDomain B] [Field L]
    [Algebra A₀ C] [Module.Finite A₀ C] (hAC : Function.Injective (algebraMap A₀ C))
    [Algebra C B] [Algebra B L] [IsFractionRing B L] [Algebra C L] [IsScalarTower C B L]
    [Field M] [Algebra C M] [IsFractionRing C M] [Algebra M L] [IsScalarTower C M L]
    [CharP M p]
    (b : B) (hbint : IsIntegral C b)
    (hzM : algebraMap B L b ∉ (algebraMap M L).range)
    (β : C) (hβ : (algebraMap B L b) ^ p = algebraMap C L β)
    (hC : IsJ0 C) : IsJ0 ↥(Algebra.adjoin C ({b} : Set B)) := by
  classical
  have _ : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A₀ C
  have _ : Module.Finite C ↥(Algebra.adjoin C ({b} : Set B)) :=
    Module.Finite.iff_fg.mpr hbint.fg_adjoin_singleton
  have _ : IsNoetherianRing ↥(Algebra.adjoin C ({b} : Set B)) :=
    Algebra.FiniteType.isNoetherianRing C ↥(Algebra.adjoin C ({b} : Set B))
  have hCL : Function.Injective (algebraMap C L) := by
    rw [IsScalarTower.algebraMap_eq C M L, RingHom.coe_comp]
    exact (algebraMap M L).injective.comp (IsFractionRing.injective C M)
  have hCB : Function.Injective (algebraMap C B) := by
    have h := hCL
    rw [IsScalarTower.algebraMap_eq C B L, RingHom.coe_comp] at h
    exact Function.Injective.of_comp h
  have _ : CharP L p := charP_of_injective_ringHom (algebraMap M L).injective p
  have _ : ExpChar L p := ExpChar.prime hp.out
  -- `b ^ p = β` already in `B`
  have hbp : b ^ p = algebraMap C B β := by
    apply IsFractionRing.injective B L
    rw [map_pow, hβ, IsScalarTower.algebraMap_apply C B L]
  -- `β` is not a `p`-th power in `M`
  have hnotpow : ∀ y : M, y ^ p ≠ algebraMap C M β := by
    intro y hy
    refine hzM ⟨y, ?_⟩
    have h1 : (algebraMap M L y) ^ p = (algebraMap B L b) ^ p := by
      rw [← map_pow, hy, ← IsScalarTower.algebraMap_apply C M L, ← hβ]
    have h2 : frobenius L p (algebraMap M L y) = frobenius L p (algebraMap B L b) := by
      simpa [frobenius_def] using h1
    exact frobenius_inj L p h2
  -- Stacks 07PH: a derivation detecting `β`
  obtain ⟨D, hD⟩ := hA C hAC M β hnotpow
  obtain ⟨g, hg0, hgreg⟩ := isJ0_iff_exists_ne_zero.mp hC
  have hgD0 : g * D β ≠ 0 := mul_ne_zero hg0 hD
  -- localize `C` at `g * D β`; the result is regular and `D β` becomes a unit
  have _ : IsRegularRing (Localization.Away (algebraMap C (Localization.Away g) (D β))) :=
    TauCeti.IsRegularRing.of_isLocalization (R := Localization.Away g)
      (Submonoid.powers (algebraMap C (Localization.Away g) (D β))) _
  have hTaway : IsLocalization.Away (g * D β)
      (Localization.Away (algebraMap C (Localization.Away g) (D β))) := inferInstance
  have hTloc : IsLocalization (Submonoid.powers (g * D β))
      (Localization.Away (algebraMap C (Localization.Away g) (D β))) := hTaway
  have hunit : IsUnit (algebraMap C
      (Localization.Away (algebraMap C (Localization.Away g) (D β))) (D β)) := by
    have hu : IsUnit (algebraMap C
        (Localization.Away (algebraMap C (Localization.Away g) (D β))) (g * D β)) :=
      IsLocalization.map_units _
        (⟨g * D β, Submonoid.mem_powers _⟩ : Submonoid.powers (g * D β))
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu
  have hfm : ((Polynomial.X : C[X]) ^ p - Polynomial.C β).Monic :=
    Polynomial.monic_X_pow_sub_C β hp.out.ne_zero
  have hregAR : IsRegularRing (AdjoinRoot
      (((Polynomial.X : C[X]) ^ p - Polynomial.C β).map
        (algebraMap C (Localization.Away (algebraMap C (Localization.Away g) (D β)))))) :=
    isRegularRing_adjoinRoot_map _ D (Submonoid.powers (g * D β)) β hunit p
  -- `AdjoinRoot f ≃ₐ[C] C[b]`
  have hb0 : Polynomial.eval₂ (Algebra.ofId C B : C →+* B) b
      ((Polynomial.X : C[X]) ^ p - Polynomial.C β) = 0 := by
    simp [hbp, Algebra.ofId]
  have haev : Polynomial.aeval (algebraMap B L b)
      ((Polynomial.X : M[X]) ^ p - Polynomial.C (algebraMap C M β)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      ← IsScalarTower.algebraMap_apply C M L, ← hβ, sub_self]
  have hminpoly : minpoly M (algebraMap B L b) =
      (Polynomial.X : M[X]) ^ p - Polynomial.C (algebraMap C M β) :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime hp.out hnotpow) haev
      (Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero)).symm
  have hψinj : Function.Injective
      (AdjoinRoot.liftAlgHom ((Polynomial.X : C[X]) ^ p - Polynomial.C β) (Algebra.ofId C B) b hb0) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.mk_eq_zero]
    have hqb : Polynomial.aeval b q = 0 := by rw [Polynomial.aeval_def]; simpa using hx
    have hqL : Polynomial.aeval (algebraMap B L b) (q.map (algebraMap C M)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap M]
      have hcomp : Polynomial.aeval ((IsScalarTower.toAlgHom C B L) b) q
          = (IsScalarTower.toAlgHom C B L) (Polynomial.aeval b q) :=
        Polynomial.aeval_algHom_apply _ b q
      rw [hqb, map_zero] at hcomp
      exact hcomp
    have hdvd := minpoly.dvd M (algebraMap B L b) hqL
    rw [hminpoly] at hdvd
    have hfmapM : ((Polynomial.X : C[X]) ^ p - Polynomial.C β).map (algebraMap C M) =
        (Polynomial.X : M[X]) ^ p - Polynomial.C (algebraMap C M β) := by simp
    have h1 : (q %ₘ ((Polynomial.X : C[X]) ^ p - Polynomial.C β)).map (algebraMap C M) =
        (q.map (algebraMap C M)) %ₘ
          (((Polynomial.X : C[X]) ^ p - Polynomial.C β).map (algebraMap C M)) :=
      Polynomial.map_modByMonic _ hfm
    rw [hfmapM] at h1
    have h2 : (q.map (algebraMap C M)) %ₘ
        ((Polynomial.X : M[X]) ^ p - Polynomial.C (algebraMap C M β)) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd
        (Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero)).mpr hdvd
    have h3 : (q %ₘ ((Polynomial.X : C[X]) ^ p - Polynomial.C β)).map (algebraMap C M) = 0 := by
      rw [h1, h2]
    have h4 : q %ₘ ((Polynomial.X : C[X]) ^ p - Polynomial.C β) = 0 :=
      Polynomial.map_injective _ (IsFractionRing.injective C M) (by simpa using h3)
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hfm).mp h4
  have hψrange : (AdjoinRoot.liftAlgHom ((Polynomial.X : C[X]) ^ p - Polynomial.C β)
      (Algebra.ofId C B) b hb0).range = Algebra.adjoin C ({b} : Set B) := by
    rw [← Algebra.map_top, ← AdjoinRoot.adjoinRoot_eq_top, ← Algebra.adjoin_image]
    congr 1
    rw [Set.image_singleton]
    congr 1
    simp [AdjoinRoot.liftAlgHom, AdjoinRoot.lift_root]
  let e₁ : AdjoinRoot ((Polynomial.X : C[X]) ^ p - Polynomial.C β) ≃ₐ[C]
      ↥(Algebra.adjoin C ({b} : Set B)) :=
    (AlgEquiv.ofInjective _ hψinj).trans (Subalgebra.equivOfEq _ _ hψrange)
  -- transport regularity to a principal localization of `C[b]`
  have hreg2 : IsRegularRing (↥(Algebra.adjoin C ({b} : Set B)) ⊗[C]
      (Localization.Away (algebraMap C (Localization.Away g) (D β)))) := by
    refine IsRegularRing.of_ringEquiv (R := AdjoinRoot
      (((Polynomial.X : C[X]) ^ p - Polynomial.C β).map
        (algebraMap C (Localization.Away (algebraMap C (Localization.Away g) (D β)))))) ?_
    refine (adjoinRootTensorEquiv _ _).symm.trans ?_
    exact ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := C)
        (A₁ := Localization.Away (algebraMap C (Localization.Away g) (D β)))) e₁).trans
      (Algebra.TensorProduct.comm C _ ↥(Algebra.adjoin C ({b} : Set B)))).toRingEquiv
  have hmap : Algebra.algebraMapSubmonoid ↥(Algebra.adjoin C ({b} : Set B))
      (Submonoid.powers (g * D β)) =
      Submonoid.powers (algebraMap C ↥(Algebra.adjoin C ({b} : Set B)) (g * D β)) :=
    Submonoid.map_powers _ _
  have hloc : IsLocalization
      (Submonoid.powers (algebraMap C ↥(Algebra.adjoin C ({b} : Set B)) (g * D β)))
      (↥(Algebra.adjoin C ({b} : Set B)) ⊗[C]
        (Localization.Away (algebraMap C (Localization.Away g) (D β)))) := by
    rw [← hmap]
    exact IsLocalization.tensor _ _
  have hregfinal : IsRegularRing (Localization.Away
      (algebraMap C ↥(Algebra.adjoin C ({b} : Set B)) (g * D β))) := by
    refine IsRegularRing.of_ringEquiv (R := ↥(Algebra.adjoin C ({b} : Set B)) ⊗[C]
      (Localization.Away (algebraMap C (Localization.Away g) (D β)))) ?_
    exact (IsLocalization.algEquiv
      (Submonoid.powers (algebraMap C ↥(Algebra.adjoin C ({b} : Set B)) (g * D β)))
      (↥(Algebra.adjoin C ({b} : Set B)) ⊗[C]
        (Localization.Away (algebraMap C (Localization.Away g) (D β))))
      (Localization.Away
        (algebraMap C ↥(Algebra.adjoin C ({b} : Set B)) (g * D β)))).toRingEquiv
  refine isJ0_iff_exists_ne_zero.mpr
    ⟨algebraMap C ↥(Algebra.adjoin C ({b} : Set B)) (g * D β), ?_, hregfinal⟩
  intro hcon
  refine hgD0 (hCB ?_)
  have := congrArg (Subtype.val) hcon
  simpa using this

end PthRoot

/-! ## The induction on `[Frac B : Frac C]` -/

section Induction

open IntermediateField

variable (A₀ : Type u) [CommRing A₀] [IsDomain A₀] [IsRegularRing A₀]
  (p : ℕ) [hp : Fact p.Prime] [CharP A₀ p]
  (B : Type u) [CommRing B] [IsDomain B] [Algebra A₀ B] [Module.Finite A₀ B]
  (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A₀ L]
  [IsScalarTower A₀ B L]

/-- **The engine of Stacks [07PI] in equal characteristic `p`.**  Induction on `[Frac B : Frac C]`
for an intermediate ring `C`: at each step one either finishes by Stacks
[07PB](https://stacks.math.columbia.edu/tag/07PB) (if `Frac B / Frac C` is separable) or replaces
`C` by `C[b]` for a suitable `b ∈ B`, either separable over `Frac C` or a `p`-th root. -/
theorem isJ0_of_isJ0_of_finrank_le (hA : HasDerivationDetectingNonPow A₀ p)
    (hAB : Function.Injective (algebraMap A₀ B)) :
    ∀ (n : ℕ) (C : Type u) [CommRing C] [IsDomain C] [Algebra A₀ C] [Module.Finite A₀ C]
      [Algebra C B] [IsScalarTower A₀ C B] [Algebra C L] [IsScalarTower C B L]
      (M : Type u) [Field M] [Algebra C M] [IsFractionRing C M] [Algebra M L]
      [IsScalarTower C M L] [Algebra A₀ M] [IsScalarTower A₀ C M] [IsScalarTower A₀ M L]
      [Module.Finite M L],
      Module.finrank M L ≤ n → IsJ0 C → IsJ0 B := by
  intro n
  induction n with
  | zero =>
      intro C _ _ _ _ _ _ _ _ M _ _ _ _ _ _ _ _ _ hfin _
      have := Module.finrank_pos (R := M) (M := L)
      omega
  | succ n ih =>
      intro C _ _ _ _ _ _ _ _ M _ _ _ _ _ _ _ _ _ hfin hC
      -- basic bookkeeping
      have hAC : Function.Injective (algebraMap A₀ C) := by
        have h := hAB
        rw [IsScalarTower.algebraMap_eq A₀ C B, RingHom.coe_comp] at h
        exact Function.Injective.of_comp h
      have hCL : Function.Injective (algebraMap C L) := by
        rw [IsScalarTower.algebraMap_eq C M L, RingHom.coe_comp]
        exact (algebraMap M L).injective.comp (IsFractionRing.injective C M)
      have hCB : Function.Injective (algebraMap C B) := by
        have h := hCL
        rw [IsScalarTower.algebraMap_eq C B L, RingHom.coe_comp] at h
        exact Function.Injective.of_comp h
      have hAM : Function.Injective (algebraMap A₀ M) := by
        rw [IsScalarTower.algebraMap_eq A₀ C M, RingHom.coe_comp]
        exact (IsFractionRing.injective C M).comp hAC
      have _ : Module.Finite C B := Module.Finite.of_restrictScalars_finite A₀ C B
      have _ : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A₀ C
      have _ : CharP M p := charP_of_injective_algebraMap hAM p
      by_cases hsep : Algebra.IsSeparable M L
      · exact isJ0_of_isJ0_of_isSeparable hCB M L hC
      -- `L / M` is not separable; find `b ∈ B` whose image generates a proper step up
      have hIM : Algebra.IsIntegral M L := Algebra.IsIntegral.of_finite M L
      obtain ⟨b, hzM, hcase⟩ : ∃ b : B,
          algebraMap B L b ∉ (algebraMap M L).range ∧
          (IsSeparable M (algebraMap B L b) ∨
            ∃ β : C, (algebraMap B L b) ^ p = algebraMap C L β) := by
        by_cases hpi : IsPurelyInseparable M L
        · -- purely inseparable: adjoin a `p`-th root
          have _ : ExpChar M p := ExpChar.prime hp.out
          have hne : ∃ γ : L, γ ∉ (algebraMap M L).range := by
            by_contra hcon
            push Not at hcon
            refine hsep ⟨fun x ↦ ?_⟩
            obtain ⟨m, hm⟩ := hcon x
            rw [← hm]
            exact mem_separableClosure_iff.mp
              (IntermediateField.algebraMap_mem (separableClosure M L) m)
          obtain ⟨γ₀, hγ₀⟩ := hne
          obtain ⟨γ, hγM, hγp⟩ := exists_pow_notMem_range (M := M) (L := L) p hγ₀
          -- scale into `B`
          obtain ⟨a, b₁, ha0, hab⟩ := exists_algebraMap_mul_eq_algebraMap (A := A₀) (B := B) (L := L) γ
          have haM : algebraMap A₀ L a = algebraMap M L (algebraMap A₀ M a) := by
            rw [← IsScalarTower.algebraMap_apply A₀ M L]
          have ha0' : algebraMap A₀ M a ≠ 0 := fun h ↦ ha0 (hAM (by rw [h, map_zero]))
          have haL0 : algebraMap M L (algebraMap A₀ M a) ≠ 0 :=
            fun h ↦ ha0' ((map_eq_zero_iff _ (algebraMap M L).injective).mp h)
          have hb₁ : algebraMap B L b₁ = algebraMap M L (algebraMap A₀ M a) * γ := by
            rw [← hab, haM]
          -- `b₁` is not in `M` and its `p`-th power lies in `M`
          have hb₁M : algebraMap B L b₁ ∉ (algebraMap M L).range := by
            rintro ⟨m, hm⟩
            refine hγM ⟨m / algebraMap A₀ M a, ?_⟩
            rw [map_div₀, hm, hb₁]
            exact mul_div_cancel_left₀ γ haL0
          obtain ⟨m, hm⟩ := hγp
          have hb₁p : (algebraMap B L b₁) ^ p =
              algebraMap M L ((algebraMap A₀ M a) ^ p * m) := by
            rw [hb₁, mul_pow, ← map_pow, ← hm, map_mul, map_pow]
          -- clear the denominator of `m` to land in `C`
          obtain ⟨u, v, hv, hmuv⟩ := IsFractionRing.div_surjective (A := C) m
          have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero hv
          have hvM : algebraMap C M v ≠ 0 := fun h ↦ hv0 (IsFractionRing.injective C M (by
            rw [h, map_zero]))
          have hvL0 : algebraMap M L (algebraMap C M v) ≠ 0 :=
            fun h ↦ hvM ((map_eq_zero_iff _ (algebraMap M L).injective).mp h)
          refine ⟨algebraMap C B v * b₁, ?_,
            Or.inr ⟨v ^ (p - 1) * u * (algebraMap A₀ C a) ^ p, ?_⟩⟩
          · rintro ⟨w, hw⟩
            refine hb₁M ⟨w / algebraMap C M v, ?_⟩
            rw [map_div₀, hw, map_mul, ← IsScalarTower.algebraMap_apply C B L,
              IsScalarTower.algebraMap_apply C M L]
            exact mul_div_cancel_left₀ _ hvL0
          · have hp1 : p - 1 + 1 = p := Nat.succ_pred_eq_of_pos hp.out.pos
            have huv : algebraMap C M u = m * algebraMap C M v := by
              rw [← hmuv]; field_simp
            have hvp : (algebraMap C M v) ^ p =
                (algebraMap C M v) ^ (p - 1) * algebraMap C M v := by
              rw [← pow_succ, hp1]
            have key : (algebraMap C M v) ^ p * ((algebraMap A₀ M a) ^ p * m) =
                algebraMap C M (v ^ (p - 1) * u * (algebraMap A₀ C a) ^ p) := by
              rw [map_mul, map_mul, map_pow, map_pow, huv,
                ← IsScalarTower.algebraMap_apply A₀ C M, hvp]
              ring
            rw [map_mul, ← IsScalarTower.algebraMap_apply C B L, mul_pow, hb₁p,
              IsScalarTower.algebraMap_apply C M L (v ^ (p - 1) * u * (algebraMap A₀ C a) ^ p),
              IsScalarTower.algebraMap_apply C M L v, ← map_pow, ← map_mul]
            exact congrArg (algebraMap M L) key
        · -- not purely inseparable: adjoin a separable element
          have hex : ∃ x : L, IsSeparable M x ∧ x ∉ (algebraMap M L).range := by
            by_contra hcon
            push Not at hcon
            exact hpi ⟨hIM, fun x hx ↦ hcon x hx⟩
          obtain ⟨x, hxsep, hxM⟩ := hex
          obtain ⟨a, b₁, ha0, hab⟩ := exists_algebraMap_mul_eq_algebraMap (A := A₀) (B := B) (L := L) x
          have haM : algebraMap A₀ L a = algebraMap M L (algebraMap A₀ M a) := by
            rw [← IsScalarTower.algebraMap_apply A₀ M L]
          have ha0' : algebraMap A₀ M a ≠ 0 := fun h ↦ ha0 (hAM (by rw [h, map_zero]))
          have haL0 : algebraMap M L (algebraMap A₀ M a) ≠ 0 :=
            fun h ↦ ha0' ((map_eq_zero_iff _ (algebraMap M L).injective).mp h)
          have hb₁ : algebraMap B L b₁ = algebraMap M L (algebraMap A₀ M a) * x := by
            rw [← hab, haM]
          refine ⟨b₁, ?_, Or.inl ?_⟩
          · rintro ⟨w, hw⟩
            refine hxM ⟨w / algebraMap A₀ M a, ?_⟩
            rw [map_div₀, hw, hb₁]
            exact mul_div_cancel_left₀ x haL0
          · rw [hb₁, ← mem_separableClosure_iff]
            exact mul_mem (IntermediateField.algebraMap_mem _ _)
              (mem_separableClosure_iff.mpr hxsep)
      -- set up `C' = C[b] ⊆ B` and `M' = M(z) ⊆ L`
      have _ : Algebra.IsIntegral C B := Algebra.IsIntegral.of_finite C B
      have hbint : IsIntegral C b := Algebra.IsIntegral.isIntegral (R := C) b
      let : Algebra ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯) :=
        (adjoinHom (M := M) (L := L) b).toAlgebra
      have halg : ∀ x : ↥(Algebra.adjoin C ({b} : Set B)),
          ((algebraMap ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯) x :
            ↥(M⟮algebraMap B L b⟯)) : L) = algebraMap B L (x : B) := fun _ ↦ rfl
      have _ : IsFractionRing ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯) :=
        isFractionRing_adjoin b hbint halg
      have _ : Module.Finite C ↥(Algebra.adjoin C ({b} : Set B)) :=
        Module.Finite.iff_fg.mpr hbint.fg_adjoin_singleton
      have _ : Module.Finite A₀ ↥(Algebra.adjoin C ({b} : Set B)) :=
        Module.Finite.trans (R := A₀) C ↥(Algebra.adjoin C ({b} : Set B))
      have _ : IsScalarTower A₀ ↥(Algebra.adjoin C ({b} : Set B)) B :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : IsScalarTower ↥(Algebra.adjoin C ({b} : Set B)) B L :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : IsScalarTower ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯) L :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : IsScalarTower A₀ ↥(M⟮algebraMap B L b⟯) L :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : IsScalarTower C ↥(M⟮algebraMap B L b⟯) L :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : IsScalarTower A₀ ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯) := by
        refine IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext ?_
        exact IsScalarTower.algebraMap_apply A₀ B L a
      have _ : IsScalarTower C ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯) := by
        refine IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext ?_
        exact IsScalarTower.algebraMap_apply C B L c
      have _ : IsScalarTower C M ↥(M⟮algebraMap B L b⟯) := by
        refine IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext ?_
        exact IsScalarTower.algebraMap_apply C M L c
      have _ : Module.Finite ↥(M⟮algebraMap B L b⟯) L :=
        Module.Finite.of_restrictScalars_finite M ↥(M⟮algebraMap B L b⟯) L
      have hCC' : Function.Injective
          (algebraMap C ↥(Algebra.adjoin C ({b} : Set B))) := by
        intro x y hxy
        exact hCB (congrArg Subtype.val hxy)
      -- `[M(z) : M] ≥ 2`
      have hge2 : 2 ≤ Module.finrank M ↥(M⟮algebraMap B L b⟯) := by
        have h1 : Module.finrank M ↥(M⟮algebraMap B L b⟯) ≠ 1 := by
          intro h
          rw [IntermediateField.finrank_eq_one_iff,
            IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot] at h
          obtain ⟨m, hm⟩ := h
          exact hzM ⟨m, hm⟩
        have h2 : 0 < Module.finrank M ↥(M⟮algebraMap B L b⟯) := Module.finrank_pos
        omega
      have htower : Module.finrank M ↥(M⟮algebraMap B L b⟯) *
          Module.finrank ↥(M⟮algebraMap B L b⟯) L = Module.finrank M L :=
        Module.finrank_mul_finrank M ↥(M⟮algebraMap B L b⟯) L
      have hpos : 0 < Module.finrank ↥(M⟮algebraMap B L b⟯) L := Module.finrank_pos
      have hle : Module.finrank ↥(M⟮algebraMap B L b⟯) L ≤ n := by nlinarith
      -- `C[b]` is J-0
      have hJC' : IsJ0 ↥(Algebra.adjoin C ({b} : Set B)) := by
        rcases hcase with hsepz | ⟨β, hβ⟩
        · have _ : Algebra.IsSeparable M ↥(M⟮algebraMap B L b⟯) :=
            (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable M L).mpr hsepz
          exact isJ0_of_isJ0_of_isSeparable hCC' M ↥(M⟮algebraMap B L b⟯) hC
        · exact isJ0_adjoin_pth_root A₀ p hA hAC b hbint hzM β hβ hC
      exact ih ↥(Algebra.adjoin C ({b} : Set B)) ↥(M⟮algebraMap B L b⟯) hle hJC'

end Induction

/-! ## The main theorem -/

section Main

/-- A domain which is module-finite (via an injective map) over a power series ring `Λ⟦x₁,…,x_e⟧`
with `Λ` regular local and either a field or of characteristic zero, is J-0.

This is the form of Stacks [07PI](https://stacks.math.columbia.edu/tag/07PI) that Stacks
[032D](https://stacks.math.columbia.edu/tag/032D) feeds. -/
theorem isJ0_of_moduleFinite_mvPowerSeries (e : ℕ) (Λ : Type u) [CommRing Λ]
    [IsRegularLocalRing Λ] (hcase : IsField Λ ∨ CharZero Λ)
    (B : Type u) [CommRing B] [IsDomain B] [Algebra (MvPowerSeries (Fin e) Λ) B]
    [Module.Finite (MvPowerSeries (Fin e) Λ) B]
    (hinj : Function.Injective (algebraMap (MvPowerSeries (Fin e) Λ) B)) : IsJ0 B := by
  classical
  have _ : IsRegularRing (MvPowerSeries (Fin e) Λ) := isRegularRing_of_isRegularLocalRing _
  have _ : FaithfulSMul (MvPowerSeries (Fin e) Λ) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have hBL : Function.Injective (algebraMap (MvPowerSeries (Fin e) Λ) (FractionRing B)) := by
    rw [IsScalarTower.algebraMap_eq (MvPowerSeries (Fin e) Λ) B (FractionRing B), RingHom.coe_comp]
    exact (IsFractionRing.injective B (FractionRing B)).comp hinj
  have _ : FaithfulSMul (MvPowerSeries (Fin e) Λ) (FractionRing B) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hBL
  let : Algebra (FractionRing (MvPowerSeries (Fin e) Λ)) (FractionRing B) :=
    FractionRing.liftAlgebra (MvPowerSeries (Fin e) Λ) (FractionRing B)
  have _ : IsScalarTower (MvPowerSeries (Fin e) Λ) (FractionRing (MvPowerSeries (Fin e) Λ))
      (FractionRing B) :=
    FractionRing.isScalarTower_liftAlgebra (MvPowerSeries (Fin e) Λ) (FractionRing B)
  have _ : Module.Finite (FractionRing (MvPowerSeries (Fin e) Λ)) (FractionRing B) :=
    moduleFinite_of_moduleFinite_of_isFractionRing (A := MvPowerSeries (Fin e) Λ) (R := B)
      (FractionRing (MvPowerSeries (Fin e) Λ)) (FractionRing B)
  by_cases hz : CharZero Λ
  · -- characteristic zero: every finite extension of `Frac Λ⟦x⟧` is separable
    have _ : CharZero (MvPowerSeries (Fin e) Λ) :=
      (RingHom.charZero_iff (MvPowerSeries.C_injective (σ := Fin e) (R := Λ))).mp hz
    have _ : CharZero (FractionRing (MvPowerSeries (Fin e) Λ)) :=
      (RingHom.charZero_iff (IsFractionRing.injective (MvPowerSeries (Fin e) Λ)
        (FractionRing (MvPowerSeries (Fin e) Λ)))).mp inferInstance
    exact isJ0_of_isJ0_of_isSeparable hinj (FractionRing (MvPowerSeries (Fin e) Λ))
      (FractionRing B) (isJ0_of_isRegularRing _)
  · -- equal characteristic `p`: run the induction
    have hfield : IsField Λ := hcase.resolve_right hz
    let : Field Λ := hfield.toField
    obtain ⟨p, hp, hcp⟩ : ∃ p : ℕ, p.Prime ∧ CharP Λ p := by
      rcases CharP.exists' Λ with h | ⟨p, hp, hcp⟩
      · exact absurd h hz
      · exact ⟨p, hp.out, hcp⟩
    have _ : Fact p.Prime := ⟨hp⟩
    have _ : CharP Λ p := hcp
    have _ : CharP (MvPowerSeries (Fin e) Λ) p :=
      charP_of_injective_algebraMap (MvPowerSeries.C_injective (σ := Fin e) (R := Λ)) p
    exact isJ0_of_isJ0_of_finrank_le (MvPowerSeries (Fin e) Λ) p B (FractionRing B)
      (hasDerivationDetectingNonPow_mvPowerSeries e Λ p) hinj
      (Module.finrank (FractionRing (MvPowerSeries (Fin e) Λ)) (FractionRing B))
      (MvPowerSeries (Fin e) Λ) (FractionRing (MvPowerSeries (Fin e) Λ)) le_rfl
      (isJ0_of_isRegularRing _)

/-- **Stacks [07PI]** (Lemma 15.49.6): a Noetherian complete local domain is J-0. -/
@[stacks 07PI]
theorem isJ0_of_isAdicComplete (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] : IsJ0 A := by
  obtain ⟨e, Λ, _, _, _, _, F, hinj, hfin, hcase⟩ := exists_mvPowerSeries_injective_finite A
  let : Algebra (MvPowerSeries (Fin e) Λ) A := F.toAlgebra
  have _ : Module.Finite (MvPowerSeries (Fin e) Λ) A := hfin
  exact isJ0_of_moduleFinite_mvPowerSeries e Λ hcase A hinj

/-- **Stacks [07PI]**, in the form consumed by Nagata's criterion: a domain which is module-finite
over a Noetherian complete local domain is J-0. -/
theorem isJ0_of_module_finite_of_isAdicComplete {A B : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
    (hinj : Function.Injective (algebraMap A B)) : IsJ0 B := by
  obtain ⟨e, Λ, _, _, _, _, F, hinjF, hfin, hcase⟩ := exists_mvPowerSeries_injective_finite A
  let : Algebra (MvPowerSeries (Fin e) Λ) A := F.toAlgebra
  have _ : Module.Finite (MvPowerSeries (Fin e) Λ) A := hfin
  let : Algebra (MvPowerSeries (Fin e) Λ) B := ((algebraMap A B).comp F).toAlgebra
  have _ : IsScalarTower (MvPowerSeries (Fin e) Λ) A B :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Finite (MvPowerSeries (Fin e) Λ) B :=
    Module.Finite.trans (R := MvPowerSeries (Fin e) Λ) A B
  exact isJ0_of_moduleFinite_mvPowerSeries e Λ hcase B (hinj.comp hinjF)

end Main

end DartLean
