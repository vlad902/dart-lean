module

public import DartLean.Slop.RingTheorems.T_100072
public import DartLean.Slop.RingTheorems.T_77
public import DartLean.Slop.FPF.LeftPIRFPF
public import DartLean.Slop.RingTheorems.T_101385

@[expose] public section

universe u

/-! # Top regular left principal ideal FPF rings are right principal ideal rings

A left PIR is left Noetherian, so top regularity is enough for semilocality.
Johnson's decomposition gives prime and nonprime primary left PIR factors. In a prime factor
every maximal two-sided ideal has Artinian quotient and a normal generator. Noetherian induction
propagates normality to all nonzero two-sided ideals. This transfers left boundedness to the
right, giving right Noetherianity and right principality.

In a nonprime primary factor, let `W` be its nilpotent prime radical. The right annihilator
of `W / J(R) W` lies in `W`: otherwise it contains a regular element modulo `W`, which
acts surjectively on the right by Jategaonkar's divisibility lemma, contradicting Nakayama.
A regular element of `J(R/W)` would then produce a faithful two-generator module all of
whose maps to the ring have image in `W`, contradicting left FPF. Thus the prime quotient
is semisimple, the factor is left Artinian, and Faith–Page gives the quasi-Frobenius property.

The proof combines existing results and the two factor arguments above. No published source
for the rule is known. -/

namespace DartLean.SLPIRFPF

open MulOpposite

variable {R : Type u} [Ring R] [IsPrincipalIdealRing R]

omit [IsPrincipalIdealRing R] in
private theorem of_span_mem {I : Ideal R} {a : R} (hI : I = Ideal.span {a}) {x : R} (hx : x ∈ I) :
    ∃ r : R, r * a = x := Ideal.mem_span_singleton'.mp (hI ▸ hx)

/-- In a prime left PIR with right Ore, a nonzero two-sided ideal with Artinian quotient
has a normal generator. -/
theorem normal_of_artinian_quotient (hp : P_9 R)
    (hore : ∀ x s : R, s ∈ nonZeroDivisors R → ∃ t ∈ nonZeroDivisors R, ∃ b, x * t = s * b)
    (I : Ideal R) [I.IsTwoSided] [IsArtinian R (R ⧸ I)] (hI0 : I ≠ ⊥)
    {m : R} (hm : I = Ideal.span {m}) : ∀ x ∈ I, ∃ y : R, m * y = x := by
  have hmI : m ∈ I := hm ▸ Ideal.mem_span_singleton_self m
  have hmreg : m ∈ nonZeroDivisors R := by
    obtain ⟨b, hbI, hb⟩ := LPIRFPFPrime.exists_regular hp I hI0
    obtain ⟨r, hr⟩ := of_span_mem hm hbI
    exact LPIRFPFPrime.regular_of_mul hp (hr ▸ hb)
  intro x hx
  by_contra hx'
  obtain ⟨t, ht, b, hxt⟩ := hore x m hmreg
  let A : Ideal R := Ideal.span {t} ⊔ Ideal.span {b}
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal A).principal
  obtain ⟨v, hv⟩ := of_span_mem ha
    ((show Ideal.span {t} ≤ A from le_sup_left) (Ideal.mem_span_singleton_self t))
  obtain ⟨q, hq⟩ := of_span_mem ha
    ((show Ideal.span {b} ≤ A from le_sup_right) (Ideal.mem_span_singleton_self b))
  have hareg : a ∈ nonZeroDivisors R := LPIRFPFPrime.regular_of_mul hp (hv ▸ ht)
  have hvreg : v ∈ nonZeroDivisors R :=
    (GoldieBezout.mem_nonZeroDivisors_of_mul (Goldie.semiprime_of_prime hp)
      (T_10 (R := R) (show IsNoetherianRing R from inferInstance)).2 GoldieQuotient.hasFiniteUniformDimension_of_isNoetherianRing
      (hv ▸ ht)).1
  have hvnu : ¬ IsUnit v := by
    rintro ⟨u, rfl⟩
    apply hx'
    refine ⟨q * (↑u⁻¹ : R), ?_⟩
    apply sub_eq_zero.mp
    apply ht.2
    rw [sub_mul, mul_assoc, mul_assoc, ← hv, ← mul_assoc (↑u⁻¹ : R), Units.inv_mul,
      one_mul, hq, ← hxt, hv, sub_self]
  have hma : ∃ d ∈ I, m * a = d * t := by
    have haA : a ∈ A := ha ▸ Ideal.mem_span_singleton_self a
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp haA
    obtain ⟨l, hl⟩ := Ideal.mem_span_singleton'.mp hz
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hw
    obtain ⟨s, hs⟩ := of_span_mem hm (I.mul_mem_right k hmI)
    refine ⟨m * l + s * x, I.add_mem (I.mul_mem_right l hmI) (I.mul_mem_left s hx), ?_⟩
    rw [← hl, ← hk, mul_add, add_mul, ← mul_assoc m l, ← mul_assoc m k, ← hs,
      mul_assoc s m, ← hxt, ← mul_assoc s x]
  obtain ⟨d, hdI, hda⟩ := hma
  have hmdu : m = d * v := by
    apply sub_eq_zero.mp
    apply hareg.2
    rw [sub_mul, hda, mul_assoc, hv, sub_self]
  have hdiv (y : R) (hy : y ∈ I) : ∃ z ∈ I, y = z * v := by
    obtain ⟨s, hs⟩ := of_span_mem hm hy
    exact ⟨s * d, I.mul_mem_left s hdI, by rw [← hs, hmdu, mul_assoc]⟩
  let f : R →ₗ[R] R := LinearMap.toSpanSingleton R R v
  let g : (R ⧸ I) →ₗ[R] (R ⧸ I) :=
    I.mapQ I f (fun y hy => I.mul_mem_right v hy)
  have hg (y : R) : g (I.mkQ y) = I.mkQ (y * v) := rfl
  have hginj : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro y hy
    obtain ⟨y, rfl⟩ := I.mkQ_surjective y
    rw [LinearMap.mem_ker, hg, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    obtain ⟨z, hz, heq⟩ := hdiv (y * v) hy
    have hyz : y = z := sub_eq_zero.mp (hvreg.2 _ (by rw [sub_mul, heq, sub_self]))
    exact (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero I).mpr (hyz ▸ hz))
  obtain ⟨y, hy⟩ := IsArtinian.surjective_of_injective_endomorphism g hginj (I.mkQ 1)
  obtain ⟨y, rfl⟩ := I.mkQ_surjective y
  rw [hg, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hy
  obtain ⟨z, _, hz⟩ := hdiv _ hy
  have hunit : (y - z) * v = 1 := by rw [sub_mul, ← hz, sub_sub_cancel]
  have hinv : v * (y - z) = 1 := by
    apply sub_eq_zero.mp
    apply hvreg.2
    rw [sub_mul, mul_assoc, hunit, one_mul, mul_one, sub_self]
  exact hvnu (isUnit_iff_exists.mpr ⟨y - z, hinv, hunit⟩)

omit [IsPrincipalIdealRing R] in
private theorem jacobson_le_max (M : Ideal R) [M.IsTwoSided] (hMt : M ≠ ⊤)
    (hM : ∀ N : Ideal R, N.IsTwoSided → M < N → N = ⊤) : Ring.jacobson R ≤ M := by
  by_contra hJ
  have htop : M ⊔ Ring.jacobson R = ⊤ :=
    hM _ inferInstance (lt_of_le_of_ne le_sup_left fun h => hJ (h ▸ le_sup_right))
  obtain ⟨m, hm, j, hj, hsum⟩ := Submodule.mem_sup.mp (htop ▸ (Submodule.mem_top : (1 : R) ∈ ⊤))
  have heq : m = 1 - j := eq_sub_of_add_eq hsum
  exact hMt (M.eq_top_of_isUnit_mem hm (heq ▸ isUnit_one_sub_of_mem_jacobson hj))

private theorem all_normal (hp : P_9 R) (h24 : P_24 R)
    (hore : ∀ x s : R, s ∈ nonZeroDivisors R → ∃ t ∈ nonZeroDivisors R, ∃ b, x * t = s * b) :
    ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ →
    ∃ a ∈ nonZeroDivisors R, I = Ideal.span {a} ∧ ∀ x ∈ I, ∃ y : R, a * y = x := by
  classical
  intro I
  induction I using WellFoundedGT.induction with
  | _ I ih =>
    intro hI hI0
    let _ : I.IsTwoSided := hI
    by_cases hIt : I = ⊤
    · exact ⟨1, one_mem _, by simp [hIt], fun x _ => ⟨x, one_mul x⟩⟩
    obtain ⟨M, hM2, hIM, hMt, hM⟩ := Lenagan.exists_max hIt
    let _ : M.IsTwoSided := hM2
    have hMJ := jacobson_le_max M hMt hM
    have : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
    have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
      IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
    have := Lenagan.isSemisimpleModule_quotient (Ring.jacobson R)
    have : IsArtinian R (R ⧸ M) := isArtinian_of_surjective _ (Submodule.factor hMJ)
      (Submodule.factor_surjective hMJ)
    obtain ⟨m, hm⟩ := (IsPrincipalIdealRing.principal M).principal
    have hmI : m ∈ M := hm ▸ Ideal.mem_span_singleton_self m
    have hM0 : M ≠ ⊥ := fun h => hI0 (le_bot_iff.mp (h ▸ hIM))
    have hnorm := normal_of_artinian_quotient hp hore M hM0 hm
    let K : Ideal R :=
      { carrier := {x | m * x ∈ I}
        zero_mem' := by simp
        add_mem' := fun hx hy => by simpa only [Set.mem_ofPred_eq, mul_add] using I.add_mem hx hy
        smul_mem' := by
          intro r x hx
          obtain ⟨s, hs⟩ := of_span_mem hm (M.mul_mem_right r hmI)
          change m * (r * x) ∈ I
          rw [← mul_assoc, ← hs, mul_assoc]
          exact I.mul_mem_left s hx }
    have hKr : K.IsTwoSided := ⟨fun {x} r hx => by
      change m * (x * r) ∈ I
      rw [← mul_assoc]
      exact I.mul_mem_right r hx⟩
    have hIK : I ≤ K := fun x hx => I.mul_mem_left m hx
    have hne : I ≠ K := by
      intro heq
      obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
      obtain ⟨c, hc, hcr⟩ := LPIRFPFPrime.exists_regular hp I hI0
      obtain ⟨v, hv⟩ := of_span_mem ha hc
      have har := LPIRFPFPrime.regular_of_mul hp (hv ▸ hcr)
      obtain ⟨y, hy⟩ := hnorm a (hIM (ha ▸ Ideal.mem_span_singleton_self a))
      have hyK : y ∈ K := by
        change m * y ∈ I
        rw [hy, ha]
        exact Ideal.mem_span_singleton_self a
      obtain ⟨z, hz⟩ := of_span_mem ha (heq.symm ▸ hyK)
      have hmul : m * z = 1 := by
        apply sub_eq_zero.mp
        apply har.2
        rw [sub_mul, mul_assoc, hz, hy, one_mul, sub_self]
      exact hMt ((Ideal.eq_top_iff_one M).mpr (hmul ▸ M.mul_mem_right z hmI))
    obtain ⟨a, har, ha, hanorm⟩ := ih K (lt_of_le_of_ne hIK hne) hKr
      (fun h => hI0 (le_bot_iff.mp (h ▸ hIK)))
    have hmreg : m ∈ nonZeroDivisors R := by
      obtain ⟨c, hc, hcr⟩ := LPIRFPFPrime.exists_regular hp M hM0
      obtain ⟨v, hv⟩ := of_span_mem hm hc
      exact LPIRFPFPrime.regular_of_mul hp (hv ▸ hcr)
    have hmaI : m * a ∈ I := (ha ▸ Ideal.mem_span_singleton_self a : a ∈ K)
    refine ⟨m * a, mul_mem hmreg har, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hmaI), ?_⟩
    · intro x hx
      obtain ⟨y, hy⟩ := hnorm x (hIM hx)
      have hyK : y ∈ K := by
        change m * y ∈ I
        rwa [hy]
      obtain ⟨z, hz⟩ := of_span_mem ha hyK
      obtain ⟨w, hw⟩ := of_span_mem hm (M.mul_mem_right z hmI)
      exact Ideal.mem_span_singleton'.mpr ⟨w, by rw [← mul_assoc, hw, mul_assoc, hz, hy]⟩
    · intro x hx
      obtain ⟨y, hy⟩ := hnorm x (hIM hx)
      have hyK : y ∈ K := by
        change m * y ∈ I
        rwa [hy]
      obtain ⟨z, hz⟩ := hanorm y hyK
      exact ⟨z, by rw [mul_assoc, hz, hy]⟩

/-- Semilocal prime left principal ideal FPF rings are right principal ideal rings. -/
theorem P_66_right_of_prime (hp : P_9 R) (h24 : P_24 R) (h79 : P_79.left R) :
    P_66.right R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton Rᵐᵒᵖ := inferInstance
    exact ⟨fun I => ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩
  have hp' := P_9.symmetric hp
  have h79' : P_79.right Rᵐᵒᵖ := P_79.well_defined (RingEquiv.opOp R) h79
  have h86 := (T_606 (R := Rᵐᵒᵖ) ⟨hp', h79'⟩).1
  have hore (x s : R) (hs : s ∈ nonZeroDivisors R) :
      ∃ t ∈ nonZeroDivisors R, ∃ b, x * t = s * b := by
    obtain ⟨t, b, h⟩ := Goldie.exists_ore (R := Rᵐᵒᵖ) (Goldie.semiprime_of_prime hp')
      h86.2 h86.1 (op x) ⟨op s, op_mem_nonZeroDivisors hs⟩
    exact ⟨unop t, unop_mem_nonZeroDivisors t.property, unop b, congrArg unop h⟩
  have hright (E : Ideal Rᵐᵒᵖ) (hE : IsEssential E) :
      ∃ x : R, x ≠ 0 ∧ ∀ r : R, op (r * x) ∈ E := by
    obtain ⟨c, hcE, hcr⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential
      (Goldie.semiprime_of_prime hp') (Goldie.isLeftNonsingular_of_semiprime
        (Goldie.semiprime_of_prime hp') h86.2) h86.1 hE
    have hEs : IsEssential (Ideal.span {c.unop} : Ideal R) := by
      change IsEssential (R ∙ c.unop)
      rw [LinearMap.span_singleton_eq_range]
      exact Goldie.isEssential_range_mulRight GoldieQuotient.hasFiniteUniformDimension_of_isNoetherianRing
        (unop_mem_nonZeroDivisors hcr).2
    obtain ⟨I, hI, hI0, hIc⟩ := FPFNoetherianPrime.isLeftBounded_of_leftFPF h79 hp _ hEs
    obtain ⟨a, ha, hIa, hright⟩ := all_normal hp h24 hore I hI hI0
    have haI : a ∈ I := hIa ▸ Ideal.mem_span_singleton_self a
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp (hIc haI)
    have hxreg := (GoldieBezout.mem_nonZeroDivisors_of_mul (Goldie.semiprime_of_prime hp)
      (T_10 (R := R) (show IsNoetherianRing R from inferInstance)).2 GoldieQuotient.hasFiniteUniformDimension_of_isNoetherianRing
      (hx ▸ ha)).1
    obtain ⟨t, ht⟩ := hright _ (I.mul_mem_left x haI)
    have hat : a = c.unop * t := by
      apply sub_eq_zero.mp
      apply hxreg.1
      rw [mul_sub, ← mul_assoc, hx, ht, sub_self]
    refine ⟨a, nonZeroDivisors.ne_zero ha, fun r => ?_⟩
    obtain ⟨q, hq⟩ := hright _ (I.mul_mem_left r haI)
    rw [← hq, hat, mul_assoc, op_mul, op_unop]
    exact E.mul_mem_left _ hcE
  have hrn := LPIRFPFPrime.isNoetherianRing_op hp hore hright
  have hlb : P_67.left R := ((T_49 (R := R)).mp (show IsPrincipalIdealRing R from inferInstance)).2
  exact (T_49 (R := Rᵐᵒᵖ)).mpr ⟨hrn, T_100353
    ⟨T_29 hp', h86, P_67.well_defined (RingEquiv.opOp R) hlb⟩⟩

/-- A nonprime primary semilocal left PIR that is left FPF is left Artinian. -/
theorem isArtinianRing_of_primary (h24 : P_24 R) (h79 : P_79.left R)
    (W : Ideal R) [W.IsTwoSided] {t : ℕ} (ht : W ^ t = ⊥) (hW : W ≠ ⊥)
    (hprime : ∀ x y : R, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) :
    IsArtinianRing R := by
  classical
  let π : R →+* R ⧸ W := Ideal.Quotient.mk W
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  let _ : RingHomSurjective π := ⟨hsurj⟩
  have hWJ : W ≤ Ring.jacobson R := DartLean.CenterTopRegular.le_jacobson_of_forall_isNilpotent
    fun x hx => ⟨t, by have h := Ideal.pow_mem_pow hx t; rwa [ht, Submodule.mem_bot] at h⟩
  have hWt : W ≠ ⊤ := by
    rintro rfl
    exact hW (by rwa [Ideal.top_pow] at ht)
  have hp : P_9 (R ⧸ W) := by
    intro x y h
    obtain ⟨x, rfl⟩ := hsurj x
    obtain ⟨y, rfl⟩ := hsurj y
    simpa only [π, Ideal.Quotient.eq_zero_iff_mem] using hprime x y fun r =>
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_mul] using h (π r))
  have hsl : P_24 (R ⧸ W) := NCAdicCompletion.left_quotient_of_MP_4 MP_4_P_24 W hWt h24
  apply PIRSimpleInjective.isArtinianRing_of_isSemisimpleRing_quotient W ht
  have : IsArtinianRing ((R ⧸ W) ⧸ Ring.jacobson (R ⧸ W)) := hsl
  -- It suffices to show that the radical of the prime quotient vanishes.
  suffices hJ : Ring.jacobson (R ⧸ W) = ⊥ by
    have : IsArtinianRing ((R ⧸ W) ⧸ (⊥ : Ideal (R ⧸ W))) :=
      (Ideal.quotEquivOfEq hJ).isArtinianRing
    have : IsArtinianRing (R ⧸ W) := (RingEquiv.quotientBot (R ⧸ W)).isArtinianRing
    exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hJ
  have : IsPrincipalIdealRing (R ⧸ W) := IsPrincipalIdealRing.of_surjective π hsurj
  by_contra hJ
  obtain ⟨d, hdJ, hd⟩ := LPIRFPFPrime.exists_regular hp _ hJ
  obtain ⟨c, rfl⟩ := hsurj d
  have hcJ : c ∈ Ring.jacobson R := by
    rw [Ring.jacobson_quotient_of_le hWJ] at hdJ
    obtain ⟨j, hj, hje⟩ := hdJ
    have hcW : j - c ∈ W := Ideal.Quotient.eq.mp hje
    simpa using (Ring.jacobson R).sub_mem hj (hWJ hcW)
  obtain ⟨-, hcreg⟩ := PIRPrimaryOre.le_span_and_mul_eq_zero W ht hd
  let JW : Ideal R := Ring.jacobson R * W
  have hproper : ¬ W ≤ JW := by
    intro h
    exact hW ((IsNoetherian.noetherian W).eq_bot_of_le_jacobson_smul
      (by simpa only [Ideal.smul_eq_mul] using h))
  -- The right annihilator of `W / J W` is exactly `W`.
  let K : Ideal R :=
    { carrier := {v | ∀ w ∈ W, w * v ∈ JW}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy w hw; rw [mul_add]; exact JW.add_mem (hx w hw) (hy w hw)
      smul_mem' := by
        intro r x hx w hw
        rw [smul_eq_mul, ← mul_assoc]
        exact hx _ (W.mul_mem_right r hw) }
  have hKr : K.IsTwoSided :=
    ⟨fun {x} r hx w hw => by rw [← mul_assoc]; exact JW.mul_mem_right r (hx w hw)⟩
  have hKW : K ≤ W := by
    let _ : K.IsTwoSided := hKr
    by_contra hn
    have hn' : K.map π ≠ ⊥ := by
      intro h
      apply hn
      intro x hx
      have hm := Ideal.mem_map_of_mem π hx
      rw [h, Submodule.mem_bot] at hm
      exact Ideal.Quotient.eq_zero_iff_mem.mp hm
    obtain ⟨v, hvK, hv⟩ := LPIRFPFPrime.exists_regular hp (K.map π) hn'
    obtain ⟨a, haK, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp hvK
    apply hproper
    intro w hw
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp
      ((PIRPrimaryOre.le_span_and_mul_eq_zero W ht hv).1 hw)
    have hzW : z ∈ W := Ideal.Quotient.eq_zero_iff_mem.mp <|
      hv.2 _ (by rw [← map_mul, hz]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hw)
    exact hz ▸ haK z hzW
  obtain ⟨w, hw⟩ := (IsPrincipalIdealRing.principal W).principal
  have hkill (v : R) (h : w * v ∈ JW) : v ∈ W := by
    apply hKW
    intro z hz
    obtain ⟨r, rfl⟩ := of_span_mem hw hz
    rw [mul_assoc]
    exact JW.mul_mem_left r h
  have hwW : w ∈ W := hw ▸ Ideal.mem_span_singleton_self w
  -- Faithful two-generator test module with relation `c e₁ + w e₂ = 0`.
  let L : Submodule R (R × R) := Submodule.span R {((c, w) : R × R)}
  let q := L.mkQ
  have hfinite : Module.Finite R ((R × R) ⧸ L) := inferInstance
  have hfaith : FaithfulSMul R ((R × R) ⧸ L) := by
    refine ⟨fun {a b} he => ?_⟩
    have h : ((a - b) • (q (0, 1) : (R × R) ⧸ L)) = 0 := by
      rw [sub_smul, he, sub_self]
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
    have hrc : r * c = 0 := by simpa [smul_eq_mul] using congrArg Prod.fst hr
    have hr0 := hcreg r hrc
    have hsub : a - b = 0 := by simpa [hr0] using (congrArg Prod.snd hr).symm
    exact sub_eq_zero.mp hsub
  have hmaps (f : ((R × R) ⧸ L) →ₗ[R] R) (z : (R × R) ⧸ L) :
      f z ∈ W := by
    let x := f (q (1, 0))
    let y := f (q (0, 1))
    have hrel : c * x + w * y = 0 := by
      have he : (c • ((1, 0) : R × R)) + w • ((0, 1) : R × R) = (c, w) := by
        ext <;> simp
      change c • f (q (1, 0)) + w • f (q (0, 1)) = 0
      have hc : f (q (c • ((1, 0) : R × R))) = c • f (q (1, 0)) := by rw [map_smul, map_smul]
      have hw' : f (q (w • ((0, 1) : R × R))) = w • f (q (0, 1)) := by rw [map_smul, map_smul]
      rw [← hc, ← hw', ← map_add, ← map_add, he, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span rfl), map_zero]
    have hcx : c * x ∈ W := by
      rw [eq_neg_of_add_eq_zero_left hrel]
      exact W.neg_mem (W.mul_mem_right y hwW)
    have hxW : x ∈ W := Ideal.Quotient.eq_zero_iff_mem.mp <|
      hd.1 _ (by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hcx)
    have hyW : y ∈ W := hkill y (by
      rw [eq_neg_of_add_eq_zero_right hrel]
      exact JW.neg_mem (Ideal.mul_mem_mul hcJ hxW))
    obtain ⟨⟨a, b⟩, rfl⟩ := L.mkQ_surjective z
    have hab : (a, b) = a • ((1, 0) : R × R) + b • ((0, 1) : R × R) := by
      ext <;> simp
    rw [hab, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    exact W.add_mem (W.mul_mem_left a hxW) (W.mul_mem_left b hyW)
  obtain ⟨n, f, z, hz⟩ := FaithPage.exists_trace_eq_one (h79 _ hfinite hfaith)
  exact hWt ((Ideal.eq_top_iff_one W).mpr
    (hz ▸ W.sum_mem fun i _ => hmaps (f i) (z i)))

end DartLean.SLPIRFPF

namespace DartLean

open MulOpposite

variable {R : Type u} [Ring R]

/-- A semilocal left principal ideal FPF ring is a right principal ideal ring. -/
theorem T_101392_of_semilocal (h24 : P_24 R) (h66 : P_66.left R) (h79 : P_79.left R) :
    P_66.right R := by
  have : IsPrincipalIdealRing R := h66
  by_cases hnt : Nontrivial R
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton Rᵐᵒᵖ := inferInstance
    exact ⟨fun I => ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩
  obtain ⟨ι, _, T, _, ⟨φ⟩, hprim⟩ := PIRSocleFactor.exists_primary_decomposition (R := R)
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact one_ne_zero (φ.injective (Subsingleton.elim _ _))
  refine LeftPIRCoherent.right_of_ringEquiv φ.symm
    (LeftPIRCoherent.right_pi MP_5_P_66 fun i => ?_)
  have hf : P_79.left (R ⧸ T i) :=
    LeftPIRCoherent.left_of_pi MP_100001_P_79 (P_79.well_defined φ h79) i
  have hs : P_24 (R ⧸ T i) := by
    have : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
    have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
      IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
    have := JacobsonQuotient.isSemisimpleRing_quotient_jacobson (Ideal.Quotient.mk (T i))
    exact (inferInstance : IsArtinianRing ((R ⧸ T i) ⧸ Ring.jacobson (R ⧸ T i)))
  have hpir : IsPrincipalIdealRing (R ⧸ T i) :=
    IsPrincipalIdealRing.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨W, hW₂, ⟨s, hsW⟩, hWp⟩ := hprim i
  by_cases hW : W = ⊥
  · subst hW
    exact SLPIRFPF.P_66_right_of_prime (fun a b hab => by simpa using hWp a b (by simpa using hab)) hs hf
  · have hart : IsArtinianRing (R ⧸ T i) := SLPIRFPF.isArtinianRing_of_primary hs hf W hsW hW hWp
    have hqf : P_19 (R ⧸ T i) := T_77_left.mpr ⟨(show IsNoetherianRing (R ⧸ T i) from inferInstance), T_231
      ⟨hf, T256.p22_of_isArtinianRing hart, T256.p25_of_isArtinianRing hart⟩⟩
    exact T_101385 ⟨hpir, (LeftPIRFPF.fpf_of_P_19 hqf).2⟩

/-- Top regularity suffices because a left PIR is left Noetherian. -/
@[dart_ring_theorem]
theorem T_101392 : P_31 R ∧ P_66.left R ∧ P_79.left R → P_66.right R := by
  rintro ⟨h31, h66, h79⟩
  exact T_101392_of_semilocal (T_100072_left ⟨(T_49.mp h66).1, h31⟩) h66 h79

/-- The opposite-ring form gives left principality. -/
theorem T_101392_right : P_31 R ∧ P_66.right R ∧ P_79.right R → P_66.left R := by
  rintro ⟨h31, h66, h79⟩
  exact P_66.well_defined (RingEquiv.opOp R).symm
    (T_101392 (R := Rᵐᵒᵖ) ⟨P_31.symmetric h31, h66, h79⟩)

end DartLean
