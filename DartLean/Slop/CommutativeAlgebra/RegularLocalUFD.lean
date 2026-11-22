module

public import DartLean.Slop.Modules.LocallyPrincipal
public import DartLean.Slop.Excellence.Nagata
public import DartLean.Slop.Dimension.StablyFreeBaseChange
public import DartLean.Slop.Divisibility.StablyFreeIdeal
public import Mathlib.RingTheory.Ideal.UFD
public import MathlibPRs.PR29802.RingTheory.RegularLocalRing.Localization

@[expose] public section

/-!
# The Auslander–Buchsbaum theorem: a regular local ring is a UFD

`DartLean.uniqueFactorizationMonoid_of_isRegularLocalRing`.

The proof is Kaplansky's (Matsumura, *Commutative Ring Theory*, Thm. 20.3), by induction on
`ringKrullDim R`.  For `dim R = 0` the ring is a field.  Otherwise pick `x ∈ 𝔪 \ 𝔪²`; then
`R ⧸ (x)` is again regular local, hence a domain, so `x` is a prime element, and by Nagata's
criterion (`DartLean.Nagata.uniqueFactorizationMonoid_of_away`) it suffices to prove that
`S = R[1/x]` is a UFD.  By Kaplansky's criterion this reduces to producing a prime element in
every nonzero prime `Q` of `S`: take a minimal prime `P` of a principal ideal `(a) ≤ Q`, so
`P` has height one.  At every maximal ideal `𝔫` of `S` the localization `S_𝔫` is a localization of
`R` at a prime strictly below `𝔪`, hence regular local of smaller dimension, hence a UFD by
induction; so `P S_𝔫` is a height-one prime of a UFD and therefore principal.  Thus `P` is
projective, and since `P` is the base change of an ideal of `R` of finite projective dimension it
is in fact stably free — hence principal, and its generator is the required prime element.
-/

universe u

open CategoryTheory IsLocalRing TensorProduct

namespace DartLean

section BaseChange

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S]

/-- For a flat `R`-algebra `S` and an ideal `Q` of `R`, the base change `S ⊗[R] Q` is the extended
ideal `Q S`. -/
noncomputable def baseChangeIdealEquiv (Q : Ideal R) :
    (S ⊗[R] Q) ≃ₗ[S] ↥(Q.map (algebraMap R S)) := by
  set Φ : S ⊗[R] Q →ₗ[S] S :=
    (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ
      LinearMap.baseChange S (Submodule.subtype (Q : Submodule R R)) with hΦ
  have happ : ∀ (s : S) (q : Q), Φ (s ⊗ₜ q) = s * algebraMap R S q := by
    intro s q
    simp [hΦ, Algebra.smul_def, mul_comm]
  have hinj : Function.Injective Φ := by
    refine (TensorProduct.AlgebraTensorModule.rid R S S).injective.comp ?_
    simpa only [LinearMap.baseChange_eq_lTensor] using
      Module.Flat.lTensor_preserves_injective_linearMap (M := S) _
        (Submodule.injective_subtype (Q : Submodule R R))
  have hrange : LinearMap.range Φ = Q.map (algebraMap R S) := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨t, rfl⟩
      induction t using TensorProduct.inductionOn with
      | tmul s q => rw [happ]; exact Ideal.mul_mem_left _ s (Ideal.mem_map_of_mem _ q.property)
      | add a b ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
    · rw [Ideal.map_le_iff_le_comap]
      intro q hq
      exact ⟨1 ⊗ₜ ⟨q, hq⟩, by rw [happ]; simp⟩
  exact (LinearEquiv.ofInjective Φ hinj).trans (LinearEquiv.ofEq _ _ hrange)

end BaseChange

variable {R : Type u} [CommRing R]

private theorem ufd_aux : ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
    ringKrullDim R ≤ n → UniqueFactorizationMonoid R := by
  intro n
  induction n with
  | zero =>
    intro R _ _ hdim
    have hsf : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
      (isRegularLocalRing_iff R).mp ‹_›
    have hn : ringKrullDim R = 0 := by
      refine le_antisymm (by simpa using hdim) ?_
      rw [← hsf]
      exact_mod_cast Nat.zero_le _
    have hfield : IsField R := by
      simpa [← (isRegularLocalRing_iff R).mp ‹_›, Submodule.spanFinrank_eq_zero_iff_eq_bot,
        IsNoetherian.noetherian, ← isField_iff_maximalIdeal_eq] using hn
    let : Field R := hfield.toField
    infer_instance
  | succ n ih =>
    intro R _ _ hdim
    by_cases hfield : IsField R
    · let : Field R := hfield.toField
      infer_instance
    -- choose `x ∈ 𝔪 \ 𝔪²`
    obtain ⟨x, hxm, hxm2⟩ := IsConcreteLE.exists_of_lt ((maximalIdeal_sq_lt_maximalIdeal R).mpr hfield)
    have hx0 : x ≠ 0 := fun h ↦ hxm2 (h ▸ zero_mem _)
    obtain ⟨hregq, hdimq⟩ := quotient_span_singleton R hxm hxm2
    have hspanprime : (Ideal.span {x}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
    have hxprime : Prime x := (Ideal.span_singleton_prime hx0).mp hspanprime
    refine Nagata.uniqueFactorizationMonoid_of_away (Localization.Away x) hxprime ?_
    set S := Localization.Away x with hSdef
    have hle : Submonoid.powers x ≤ nonZeroDivisors R :=
      powers_le_nonZeroDivisors_of_noZeroDivisors hx0
    have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hle
    have : IsNoetherianRing S := IsLocalization.isNoetherianRing (Submonoid.powers x) S (by infer_instance)
    have hflat : Module.Flat R S := IsLocalization.flat S (Submonoid.powers x)
    -- Kaplansky's criterion for `S`
    rw [UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime]
    intro Q hQ hQp
    obtain ⟨a, haQ, ha0⟩ := Q.ne_bot_iff.mp hQ
    obtain ⟨P, hPmin, hPQ⟩ :=
      Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).mpr haQ)
    have hPp : P.IsPrime := hPmin.1.1
    have haP : a ∈ P := hPmin.1.2 (Ideal.mem_span_singleton_self a)
    have hPne : P ≠ ⊥ := fun h ↦ ha0 (by simpa [h] using haP)
    -- `P` has height one
    have hPheight : P.height = 1 := by
      refine le_antisymm ?_ ?_
      · exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {a}) P hPmin
      · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
        exact hPne
    -- every localization of `P` at a maximal ideal of `S` is free
    have hlocfree : ∀ (I : Ideal S) (_ : I.IsMaximal),
        Module.Free (Localization.AtPrime I) (P.map (algebraMap S (Localization.AtPrime I))) := by
      intro I hI
      set A := Localization.AtPrime I with hA
      have hIp : I.IsPrime := hI.isPrime
      have hqp : (Ideal.comap (algebraMap R S) I).IsPrime := inferInstance
      have hAloc : IsLocalization.AtPrime A (Ideal.comap (algebraMap R S) I) :=
        IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
          (Submonoid.powers x) A I
      have hAreg : IsRegularLocalRing A :=
        IsRegularLocalRing.of_isLocalization R (Ideal.comap (algebraMap R S) I) A
      -- `dim A < dim R`
      have hxnq : x ∉ Ideal.comap (algebraMap R S) I := by
        intro hmem
        exact hI.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
          (IsLocalization.map_units S ⟨x, Submonoid.mem_powers x⟩))
      have hqlt : Ideal.comap (algebraMap R S) I < maximalIdeal R :=
        lt_of_le_of_ne (le_maximalIdeal hqp.ne_top) (fun h ↦ hxnq (h ▸ hxm))
      have hheightlt : (Ideal.comap (algebraMap R S) I).height < (maximalIdeal R).height :=
        Ideal.height_strict_mono_of_isPrime_of_isPrime hqlt
      have hdimA : ringKrullDim A ≤ n := by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Ideal.comap (algebraMap R S) I) A]
        have hmax : ((maximalIdeal R).height : WithBot ℕ∞) = ringKrullDim R :=
          maximalIdeal_height_eq_ringKrullDim (R := R)
        have h1 : (maximalIdeal R).height ≤ (n : ℕ∞) + 1 := by
          have := hmax ▸ hdim
          exact_mod_cast this
        have h2 : (Ideal.comap (algebraMap R S) I).height ≤ (n : ℕ∞) :=
          (ENat.lt_add_one_iff (by simp)).mp (lt_of_lt_of_le hheightlt h1)
        exact_mod_cast h2
      have hUFD : UniqueFactorizationMonoid A := ih A hdimA
      by_cases hPI : P ≤ I
      · have hdisj : Disjoint (I.primeCompl : Set S) (P : Set S) :=
          Set.disjoint_compl_left_iff_subset.mpr hPI
        have hmapprime : (P.map (algebraMap S A)).IsPrime :=
          IsLocalization.isPrime_of_isPrime_disjoint I.primeCompl A P hPp hdisj
        have hcomap : (P.map (algebraMap S A)).under S = P :=
          IsLocalization.under_map_of_isPrime_disjoint I.primeCompl A hPp hdisj
        have hmapheight : (P.map (algebraMap S A)).height = 1 := by
          rw [← IsLocalization.height_under I.primeCompl (P.map (algebraMap S A))]
          rw [hcomap]
          exact hPheight
        have : (P.map (algebraMap S A)).IsPrincipal :=
          UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hmapheight
        exact free_of_isPrincipal _
      · have : P.map (algebraMap S A) = ⊤ := by
          obtain ⟨y, hyP, hyI⟩ := IsConcreteLE.not_le_iff_exists.mp hPI
          exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hyP)
            ((IsLocalization.AtPrime.isUnit_to_map_iff A I y).mpr hyI)
        rw [this]
        exact free_of_isPrincipal _
    have hprojP : Module.Projective S P := projective_of_free_localized P hlocfree
    -- `P` is the base change of an ideal of `R`
    set Q₀ : Ideal R := P.comap (algebraMap R S) with hQ₀
    have hQ₀fin : Module.Finite R Q₀ := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    have hmapeq : Q₀.map (algebraMap R S) = P := IsLocalization.map_under (Submonoid.powers x) S P
    have hiso : (S ⊗[R] Q₀) ≃ₗ[S] ↥P :=
      (baseChangeIdealEquiv S Q₀).trans (LinearEquiv.ofEq _ _ hmapeq)
    obtain ⟨m, hm⟩ := (projectiveDimension_ne_top_iff (ModuleCat.of R Q₀)).mp
      (projectiveDimension_ne_top_of_isRegularLocalRing (ModuleCat.of R Q₀))
    have hprojbc : Module.Projective S (S ⊗[R] Q₀) := Module.Projective.of_equiv hiso.symm
    have hstab : Module.IsStablyFree S (S ⊗[R] Q₀) := isStablyFree_baseChange m Q₀ hm hprojbc
    have hstabP : Module.IsStablyFree S P := Module.IsStablyFree.equiv hiso
    have hfinP : Module.Finite S P := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    obtain ⟨g, hg⟩ := isPrincipal_of_isStablyFree P hPne
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact hPne (by simpa using hg)
    have hgP : g ∈ P := by rw [hg]; exact Ideal.mem_span_singleton_self g
    have hPspan : P = Ideal.span {g} := hg
    exact ⟨g, hPQ hgP, (Ideal.span_singleton_prime hg0).mp (hPspan ▸ hPp)⟩

/-- **Auslander–Buchsbaum**: a regular local ring is a unique factorization domain. -/
theorem uniqueFactorizationMonoid_of_isRegularLocalRing (R : Type u) [CommRing R]
    [IsRegularLocalRing R] : UniqueFactorizationMonoid R := by
  obtain ⟨m, hm⟩ := FiniteRingKrullDim.ringKrullDim_eq_nat R
  exact ufd_aux m R (le_of_eq hm)

end DartLean
