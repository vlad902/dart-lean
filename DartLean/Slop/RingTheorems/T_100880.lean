module

public import DartLean.Slop.Injectivity.PIRSimpleInjective
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.RingProperties.P_63.Def

@[expose] public section

/-! # `T_100880` — left PIR + right Noetherian + right co-Hopfian ⟹ left Artinian

**Citation** (`T_100880/CITE.yaml`): A. V. Jategaonkar, *Left Principal Ideal Rings*, Lecture
Notes in Math. 123 (Springer, 1970), Ch. II, Thm 8.1 ("Goldie's fourth theorem"): a ring with
every left ideal principal and ACC on nilpotent right ideals is a finite direct sum of prime
left PIRs and primary left and right Artinian rings.  This generalizes A. W. Goldie,
*Non-commutative principal ideal rings*, Arch. Math. 13 (1962) 213–221, Theorem C (stated there
for right PIRs that are left Noetherian, the mirror of our sides).  The remaining step — a
regular element of a prime factor is a unit by co-Hopficity, so the factor is its own Goldie
quotient ring, hence simple Artinian — is immediate.

**Proof** (`T100880.isArtinianRing_of_coHopfian`, left-handed: every left ideal principal,
right Noetherian, every `x` with `x y = 0 → y = 0` a unit).
* Let `N` be the largest nilpotent ideal (`PIRJohnson.exists_largest_nilpotent`).  Then
  `N = ⋂ Pᵢ` for finitely many pairwise comaximal primes (`PIRSemiprimeSplit.exists_prime_split`)
  and `⋂ Pᵢˢ = 0` for some `s` (`NCAdicCompletion.PrincipalReduction.exists_iInf_pow_eq_bot`).
* So `R` embeds as a left module in `∏ R ⧸ Pᵢˢ`, and it suffices that each ring `B = R ⧸ Pᵢˢ`
  is left Artinian.  `W = Pᵢ ⧸ Pᵢˢ` is nilpotent with `B ⧸ W` prime.
* `W ≠ 0`: `B` is Artinian by Goldie's Lemma 3.5
  (`PIRSimpleInjective.isArtinianRing_of_nilpotent_prime`; this is where right Noetherian is
  used).
* `W = 0`: `B` is a prime left Noetherian ring.  It is right co-Hopfian: with `1 = t + u`,
  `t ∈ T = Pᵢˢ`, `u ∈ U = ⋂_{j ≠ i} Pⱼˢ`, `T ∩ U = 0`, a right-regular `c̄ ∈ B` lifts to
  `x = c u + t`, which has zero right annihilator in `R`, hence is a unit.  So every regular
  element of `B` is a unit, and Goldie's theorem makes `B` semisimple
  (`Goldie.isSemisimpleRing_of_forall_isUnit`).

Right Noetherian cannot simply be dropped from this argument: it is used only in the
`W ≠ 0` factors, where co-Hopficity of `B` says nothing about elements regular modulo `W`.
-/

namespace DartLean

namespace T100880

universe u

open _root_.Ideal

variable {R : Type u} [Ring R]

/-- **Left PIR + right Noetherian + right co-Hopfian ⟹ left Artinian** (Goldie 1962). -/
theorem isArtinianRing_of_coHopfian [IsPrincipalIdealRing R] (hrn : IsNoetherianRing Rᵐᵒᵖ)
    (hco : ∀ x : R, (∀ y : R, x * y = 0 → y = 0) → IsUnit x) : IsArtinianRing R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Finite R := Finite.of_subsingleton
    infer_instance
  obtain ⟨N, hN2, ⟨k, hk⟩, -, hsemi⟩ := PIRJohnson.exists_largest_nilpotent (R := R)
  have hNtop : N ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ N ^ k := by
      rw [h, Ideal.top_pow]
      exact Submodule.mem_top
    rw [hk, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  obtain ⟨m, P, hP2, hNP, -, hPprime, hcom, hinf⟩ :=
    PIRSemiprimeSplit.exists_prime_split N hNtop hsemi
  have := hP2
  obtain ⟨s, hs⟩ :=
    NCAdicCompletion.PrincipalReduction.exists_iInf_pow_eq_bot N hk P hNP hcom hinf.le
  -- every factor `R ⧸ P j ^ s` is an Artinian `R`-module
  have hfac : ∀ j, IsArtinian R (R ⧸ P j ^ s) := by
    intro j
    set T : Ideal R := P j ^ s with hTdef
    set U : Ideal R := ⨅ i ∈ Finset.univ.erase j, P i ^ s with hUdef
    have hsup : T ⊔ U = ⊤ := Ideal.sup_iInf_eq_top fun i hi ↦
      pow_sup_pow_eq_top (hcom j i (Ne.symm (Finset.ne_of_mem_erase hi)))
    have hinfTU : T ⊓ U = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => ?_
      rw [← hs]
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
      refine (Submodule.mem_iInf _).mpr fun i => ?_
      by_cases hij : i = j
      · exact hij ▸ hx1
      · exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx2 i)
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    suffices hB : IsArtinianRing (R ⧸ T) from
      (show R ⧸ T →ₛₗ[Ideal.Quotient.mk T] R ⧸ T from
        ⟨.id _, fun _ _ ↦ rfl⟩).isArtinian_iff_of_bijective Function.bijective_id |>.mpr hB
    by_cases hs0 : s = 0
    · have hT : T = ⊤ := by rw [hTdef, hs0, Submodule.pow_zero, Ideal.one_eq_top]
      have : Subsingleton (R ⧸ T) := Ideal.Quotient.subsingleton_iff.mpr hT
      have : Finite (R ⧸ T) := Finite.of_subsingleton
      infer_instance
    have hTP : T ≤ P j := Ideal.pow_le_self hs0
    set π := Ideal.Quotient.mk T
    have : IsPrincipalIdealRing (R ⧸ T) :=
      IsPrincipalIdealRing.of_surjective π Ideal.Quotient.mk_surjective
    have hrnB : IsNoetherianRing (R ⧸ T)ᵐᵒᵖ :=
      isNoetherianRing_of_surjective Rᵐᵒᵖ (R ⧸ T)ᵐᵒᵖ (RingHom.op π) fun z => by
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z.unop
        exact ⟨MulOpposite.op x, MulOpposite.unop_injective (by simpa using hx)⟩
    set W : Ideal (R ⧸ T) := (P j).map π
    have hmemW : ∀ z : R, π z ∈ W ↔ z ∈ P j := by
      intro z
      refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem π h⟩
      obtain ⟨p, hp, hpz⟩ :=
        (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp h
      have hpz' : p - z ∈ T := Ideal.Quotient.eq.mp hpz
      have := sub_mem hp (hTP hpz')
      rwa [sub_sub_cancel] at this
    have hWs : W ^ s = ⊥ := by
      refine le_bot_iff.mp ((PIRSimpleInjective.map_pow_le_of_surjective π
        Ideal.Quotient.mk_surjective (P j) s).trans ?_)
      rw [Ideal.map_quotient_self]
    have hprimeW : ∀ x y : R ⧸ T, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W := by
      intro x y h
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hmemW, hmemW]
      exact hPprime j x y fun r => (hmemW _).mp (by simpa only [map_mul] using h (π r))
    by_cases hW : W = ⊥
    swap
    · exact PIRSimpleInjective.isArtinianRing_of_nilpotent_prime hrnB W hWs hprimeW hW
    -- `W = 0`: `R ⧸ T` is prime left Noetherian with regular elements units
    have hprimeB : ∀ x y : R ⧸ T, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0 := by
      intro x y h
      have := hprimeW x y fun r => by rw [hW, Submodule.mem_bot]; exact h r
      simpa only [hW, Submodule.mem_bot] using this
    have hsemiB := Goldie.semiprime_of_prime hprimeB
    have hwf : WellFoundedGT (Submodule (R ⧸ T) (R ⧸ T)) :=
      Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
    obtain ⟨t, ht, u, hu, htu⟩ : ∃ t ∈ T, ∃ u ∈ U, t + u = 1 :=
      Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := (1 : R)))
    have hπu : π u = 1 := by
      have := congrArg π htu
      rwa [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr ht, zero_add] at this
    have huT : ∀ y ∈ T, u * y = 0 := by
      intro y hy
      have h1 : u * y ∈ T := T.mul_mem_left u hy
      have h2 : u * y ∈ U := by
        refine (Submodule.mem_iInf _).mpr fun i => (Submodule.mem_iInf _).mpr fun hi => ?_
        exact Ideal.mul_mem_right y _ ((Submodule.mem_iInf _).mp
          ((Submodule.mem_iInf _).mp hu i) hi)
      have : u * y ∈ T ⊓ U := Submodule.mem_inf.mpr ⟨h1, h2⟩
      rwa [hinfTU, Submodule.mem_bot] at this
    have hss : IsSemisimpleRing (R ⧸ T) := by
      refine Goldie.isSemisimpleRing_of_forall_isUnit hsemiB
        (Goldie.isLeftNonsingular_of_semiprime hsemiB inferInstance)
        (hasFiniteUniformDimension_of_wellFoundedGT hwf) fun q hq => ?_
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hx : ∀ y : R, (c * u + t) * y = 0 → y = 0 := by
        intro y hy
        have hyT : y ∈ T := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          refine (mem_nonZeroDivisors_iff.mp hq).1 _ ?_
          have := congrArg π hy
          rwa [map_mul, map_add, map_mul, hπu, mul_one,
            Ideal.Quotient.eq_zero_iff_mem.mpr ht, add_zero, map_zero] at this
        have e1 : y = t * y := by
          calc y = (t + u) * y := by rw [htu, one_mul]
            _ = t * y := by rw [add_mul, huT y hyT, add_zero]
        have e2 : (c * u + t) * y = t * y := by
          rw [add_mul, mul_assoc, huT y hyT, mul_zero, zero_add]
        rw [e1, ← e2, hy]
      have hunit := (hco _ hx).map π
      rwa [map_add, map_mul, hπu, mul_one, Ideal.Quotient.eq_zero_iff_mem.mpr ht,
        add_zero] at hunit
    infer_instance
  -- `R` embeds in `∏ R ⧸ P j ^ s`
  let φ : R →ₗ[R] (∀ j : Fin m, R ⧸ P j ^ s) := LinearMap.pi fun j => Submodule.mkQ _
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [← hs]
    refine (Submodule.mem_iInf _).mpr fun j => ?_
    have := congrFun (LinearMap.mem_ker.1 hx) j
    simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using this
  exact isArtinian_of_injective φ hinj

end T100880

variable {R : Type u} [Ring R]

/-- **`T_100880`** (DaRT side codes): left PIR ∧ right Noetherian ∧ right co-Hopfian ⟹ left
Artinian. -/
@[dart_ring_theorem]
theorem T_100880 : P_66.left R ∧ P_64.right R ∧ P_83.right R → P_63.left R := by
  rintro ⟨h66, h64, h83⟩
  have : IsPrincipalIdealRing R := h66
  refine T100880.isArtinianRing_of_coHopfian h64 fun x hx => ?_
  have := h83 (MulOpposite.op x) fun y hy =>
    MulOpposite.unop_injective (hx _ (MulOpposite.op_injective (by simpa using hy)))
  simpa using this.unop

/-- The mirror of `T_100880`: right PIR ∧ left Noetherian ∧ left co-Hopfian ⟹ right Artinian. -/
theorem T_100880_mirror : P_66.right R ∧ P_64.left R ∧ P_83.left R → P_63.right R := by
  rintro ⟨h66, h64, h83⟩
  refine T_100880 (R := Rᵐᵒᵖ) ⟨h66, ?_, ?_⟩
  · have : IsNoetherianRing R := h64
    exact isNoetherianRing_of_ringEquiv _ (RingEquiv.opOp R)
  · intro x hx
    have := h83 x.unop.unop fun y hy => by
      have := hx (MulOpposite.op (MulOpposite.op y)) (by
        apply MulOpposite.unop_injective; apply MulOpposite.unop_injective; simpa using hy)
      simpa using congrArg (fun z => z.unop.unop) this
    exact (this.map (RingEquiv.opOp R).toRingHom)

end DartLean
