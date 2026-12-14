module

public import DartLean.Slop.Completion.LinearCompactCyclic
public import DartLean.Slop.Completion.LinearCompactDual
public import DartLean.Slop.Completion.LinearCompactExtension
public import DartLean.Slop.Duo.IdealSectionRanks
public import DartLean.Slop.Injectivity.ResidueFieldHullSectionRanks
public import DartLean.Slop.Modules.SemisimpleSections
public import DartLean.Slop.RingTheorems.T_102199.CommutatorIdeals
public import DartLean.Slop.RingTheorems.T_102199.LocalCases
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.Socle.LoewyLength

@[expose] public section

/-! # Compactness and section ranks of finite commutator truncations -/

/-! ## Finite semisimple sections of the commutator quotient -/

namespace DartLean.T102199

universe u v

/-- Semisimple-section finiteness over a quotient ring implies the same finiteness
for the restricted scalars. -/
theorem FiniteSemisimpleSections.restrictQuotientScalars {R : Type u} [Ring R]
    (I : Ideal R) [I.IsTwoSided] {M : Type v} [AddCommGroup M] [Module R M]
    [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]
    (hM : FiniteSemisimpleSections (R ⧸ I) M) : FiniteSemisimpleSections R M := by
  intro C D hs
  let C' : Submodule (R ⧸ I) M := DartLean.Submodule.ofRestrictScalars C
  let : IsScalarTower R (R ⧸ I) C' := Submodule.isScalarTower C'
  let D₀ : Submodule R C' := D
  let D' := DartLean.Submodule.ofRestrictScalars (J := I) D₀
  let e₀ : (C' ⧸ D₀) ≃ₗ[R] C' ⧸ D' := Submodule.Quotient.restrictScalarsEquiv R D'
  let e : (C ⧸ D) ≃ₗ[R] C' ⧸ D' := e₀
  let : Module.Finite (R ⧸ I) (C' ⧸ D') := hM C' D'
    (DartLean.isSemisimpleModule_quotient_iff.mpr (e.isSemisimpleModule_iff.mp hs))
  have : Module.Finite R (C' ⧸ D') := Module.Finite.trans (R ⧸ I) (C' ⧸ D')
  exact Module.Finite.equiv e.symm

/-- The proper commutator quotient has finite semisimple sections under the local
duo and left self-injectivity hypotheses. -/
theorem finiteSemisimpleSections_commutatorQuotient {R : Type u} [Ring R] [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hi : P_80.left R)
    (hK : commutatorIdeal R ≠ ⊤) (hs : IsSimpleModule R (Ring.socle R))
    (he : IsEssential (Ring.socle R)) :
    letI : (commutatorIdeal R).IsTwoSided := hl _
    FiniteSemisimpleSections R (R ⧸ commutatorIdeal R) := by
  let K := commutatorIdeal R
  let : K.IsTwoSided := hl K
  let A := R ⧸ K
  let E := leftAnnihilator (K : Set R)
  let : Module A E := (commutatorAnnihilator_isTorsionBySet hl hr).module
  let : IsMulCommutative A := isMulCommutative_commutatorQuotient
  let : CommRing A := IsMulCommutative.instCommRing
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hK
  let : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk K)
    Ideal.Quotient.mk_surjective
  obtain ⟨S, _, _, ι, hS, hι⟩ := exists_commutatorQuotient_injectiveHull hl hr hi hK hs he
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS
  have heq : I = _root_.IsLocalRing.maximalIdeal A := _root_.IsLocalRing.eq_maximalIdeal hI
  subst I
  obtain ⟨β, hβ⟩ := exists_surjective_commutatorQuotient_end_unop hl hr hi
  exact (ScalarHull.finiteSemisimpleSections_of_end_surjection
    (hι.comp_linearEquiv e.symm) β hβ).restrictQuotientScalars K

end DartLean.T102199

/-! ## Finite truncations of the commutator filtration

The annihilator of a commutator power controls the closed ideals containing its
double annihilator. A compact annihilator and finite semisimple sections of the
truncation supply the input to the separated quotient argument.
-/

namespace DartLean.T102199

universe u v

variable {R : Type u} [Ring R]

theorem exists_redundant_mod_of_finiteSemisimpleSections [IsLocalRing R]
    (K : Ideal R) (hK : FiniteSemisimpleSections R (R ⧸ K)) (a : ℕ → R) :
    ∃ n, a n ∈ Ideal.span (a '' {i | i ≠ n}) ⊔ K := by
  let _ : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_of_P_24 (T_96 (R := R)
      (inferInstance : IsLocalRing R)).1
  obtain ⟨n, hn⟩ := exists_redundant_of_finite_radical_top
    (fun C => hK C _ (isSemisimpleModule_radical_top C)) (fun n => K.mkQ (a n))
  have hn' : K.mkQ (a n) ∈ Submodule.map K.mkQ (Ideal.span (a '' {i | i ≠ n})) := by
    rwa [Submodule.map_span, Set.image_image]
  obtain ⟨x, hx, hxa⟩ := Submodule.mem_map.mp hn'
  refine ⟨n, Submodule.mem_sup.mpr ⟨x, hx, a n - x, ?_, by abel⟩⟩
  apply (Submodule.Quotient.mk_eq_zero K).mp
  change K.mkQ (a n - x) = 0
  rw [map_sub, hxa, sub_self]

/-- The left annihilator of the (n)-th commutator power. -/
def commutatorPowerAnnihilator (n : ℕ) : Ideal R :=
  leftAnnihilator (commutatorIdeal R ^ n : Ideal R)

/-- The closed envelope of the (n)-th commutator power. -/
def closedCommutatorPower (hl : P_84.left R) (n : ℕ) : Ideal R :=
  doubleRightAnnihilator hl (commutatorIdeal R ^ n)

theorem closedCommutatorPower_eq (hl : P_84.left R) (hr : P_84.right R) (n : ℕ) :
    closedCommutatorPower hl n =
      @rightAnnihilatorIdeal R _ (commutatorPowerAnnihilator n) (hl _) := by
  ext x
  simp only [closedCommutatorPower, doubleRightAnnihilator, mem_rightAnnihilatorIdeal]
  constructor <;> intro hx a ha
  · exact hx a ((mul_pow_commutatorIdeal_eq_zero_iff hl hr n a).mpr ha)
  · exact hx a ((mul_pow_commutatorIdeal_eq_zero_iff hl hr n a).mp ha)

theorem isClosedIdeal_of_closedCommutatorPower_le (hl : P_84.left R) (hr : P_84.right R)
    (hinj : P_80.left R) {s : R} (hs0 : s ≠ 0)
    (hs : ∀ t : R, t ≠ 0 → ∃ a : R, a * t = s) (n : ℕ)
    (hW : IsLinearlyCompact R (commutatorPowerAnnihilator n : Ideal R)) (I : Ideal R)
    (hle : closedCommutatorPower hl n ≤ I) : IsClosedIdeal I :=
  isClosedIdeal_of_rightAnnihilatorIdeal_le hl hr hinj hs0 hs _ I hW
    (closedCommutatorPower_eq hl hr n ▸ hle)

theorem commutatorIdeal_pow_le_closedCommutatorPower (hl : P_84.left R) (hr : P_84.right R)
    (n : ℕ) : commutatorIdeal R ^ n ≤ closedCommutatorPower hl n := by
  rw [closedCommutatorPower_eq hl hr]
  exact fun _ hx _ ha => ha _ hx

section CompactLayers

variable {M : Type v} [AddCommGroup M] [Module R M]
variable [IsSemisimpleRing (R ⧸ Ring.jacobson R)]

/-- A module killed by an ideal has compact cyclic submodules if the quotient
regular module is compact. -/
theorem linearlyCompact_of_ideal_smul_top_eq_bot
    (J : Ideal R) (hQ : IsLinearlyCompact R (R ⧸ J))
    (hM : FiniteSemisimpleSections R M) (hJ : J • (⊤ : Submodule R M) = ⊥) :
    IsLinearlyCompact R M := by
  refine linearlyCompact_of_cyclic_of_finite_semisimple_sections (fun x => ?_) hM
  let f : R →ₗ[R] (Submodule.span R {x}) :=
    (LinearMap.toSpanSingleton R M x).codRestrict _ fun r =>
      Submodule.smul_mem _ r (Submodule.mem_span_singleton_self x)
  have hker : J ≤ f.ker := by
    intro r hr
    have h := Submodule.smul_mem_smul hr (Submodule.mem_top : x ∈ (⊤ : Submodule R M))
    rw [hJ] at h
    exact Subtype.ext ((Submodule.mem_bot R).mp h)
  let g := J.liftQ f hker
  refine hQ.of_surjective g fun ⟨y, hy⟩ => ?_
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨J.mkQ a, Subtype.ext ha⟩

/-- Finite filtration by the powers of an ideal transfers compactness from the
quotient regular module when all semisimple sections are finite. -/
theorem linearlyCompact_of_ideal_pow_smul_top_eq_bot
    (J : Ideal R) [J.IsTwoSided] (hQ : IsLinearlyCompact R (R ⧸ J))
    (hM : FiniteSemisimpleSections R M) (n : ℕ) (hJ : J ^ n • (⊤ : Submodule R M) = ⊥) :
    IsLinearlyCompact R M := by
  induction n generalizing M with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hJ
    let _ : Subsingleton M := ⟨fun x y =>
      ((Submodule.mem_bot R).mp (hJ ▸ Submodule.mem_top : x ∈ (⊥ : Submodule R M))).trans
        ((Submodule.mem_bot R).mp (hJ ▸ Submodule.mem_top : y ∈ (⊥ : Submodule R M))).symm⟩
    exact IsLinearlyCompact.of_subsingleton
  | succ n ih =>
    let A : Submodule R M := J • ⊤
    have hA : J ^ n • (⊤ : Submodule R A) = ⊥ := by
      apply (Submodule.map_injective_of_injective A.subtype_injective)
      rw [Submodule.map_smul'', Submodule.map_subtype_top, Submodule.map_bot, ← Submodule.mul_smul]
      rwa [show J ^ n * J = J ^ (n + 1) by rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]]
    refine IsLinearlyCompact.of_submodule_quotient
      (ih (hM.of_injective A.subtype A.subtype_injective) hA) ?_
    apply linearlyCompact_of_ideal_smul_top_eq_bot J hQ (hM.of_surjective A.mkQ A.mkQ_surjective)
    rw [← LinearMap.range_eq_top.mpr A.mkQ_surjective, ← Submodule.map_top, ← Submodule.map_smul'']
    exact (Submodule.map_le_iff_le_comap.mpr (by rw [← LinearMap.ker, A.ker_mkQ])).antisymm
      bot_le

end CompactLayers

/-- Linear compactness over a quotient ring descends to the original scalars:
every submodule over the original ring is stable under the quotient action. -/
theorem isLinearlyCompact_quotient_restrictScalars
    (L : Ideal R) [L.IsTwoSided] (h : IsLinearlyCompact (R ⧸ L) (R ⧸ L)) :
    IsLinearlyCompact R (R ⧸ L) := by
  intro ι I c hfin
  let J (i : ι) : Ideal (R ⧸ L) :=
    { carrier := I i
      add_mem' := (I i).add_mem
      zero_mem' := (I i).zero_mem
      smul_mem' := fun a b hb => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (b := a)
        exact (I i).smul_mem r hb }
  exact h ι J c hfin

/-- A commutative cyclic quotient embedded in the left regular module is
linearly compact if the left regular module has a monolith generator. -/
theorem isLinearlyCompact_quotient_leftAnnihilator_of_commutative [IsLocalRing R]
    (hl : P_84.left R) (hinj : P_80.left R) {s w : R}
    (hs : s ≠ 0) (hgen : ∀ t : R, t ≠ 0 → ∃ a : R, a * t = s) (hw : w ≠ 0)
    [(leftAnnihilator {w}).IsTwoSided]
    (hcomm : IsMulCommutative (R ⧸ leftAnnihilator {w})) :
    IsLinearlyCompact R (R ⧸ leftAnnihilator {w}) := by
  let L := leftAnnihilator ({w} : Set R)
  let q := Ideal.Quotient.mk L
  let _ : L.IsTwoSided := inferInstanceAs (leftAnnihilator {w}).IsTwoSided
  let f : R →ₗ[R] R := LinearMap.mulRight R w
  have hker : f.ker = L := by ext x; simp [f, L]
  let e : (R ⧸ L) →ₗ[R] R := L.liftQ f hker.ge
  have he : Function.Injective e :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hker.le)
  have e_mul (r : R) (x : R ⧸ L) : e (q r * x) = r * e x := e.map_smul r x
  have e_q (x : R) : e (q x) = x * w := rfl
  obtain ⟨c, hc⟩ := hgen w hw
  have hc' : e (q c) = s := (e_q c).trans hc
  have hc0 : q c ≠ 0 := fun h => hs (hc'.symm.trans (h ▸ e.map_zero))
  have : Nontrivial (R ⧸ L) := ⟨⟨q c, 0, hc0⟩⟩
  have : IsLocalRing (R ⧸ L) := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (b := a)
    have h := IsLocalRing.isUnit_or_isUnit_one_sub_self r
    exact h.imp (IsUnit.map q) (fun h => by simpa [map_sub] using h.map q)
  have hgenQ (t : R ⧸ L) (ht : t ≠ 0) : ∃ a, a * t = q c := by
    obtain ⟨a, ha⟩ := hgen (e t) fun h => ht (he (h.trans e.map_zero.symm))
    exact ⟨q a, he (by rw [e_mul, ha, hc'])⟩
  have hS : P_100.left (R ⧸ L) := by
    let I : Ideal (R ⧸ L) := Ideal.span {q c}
    have hI : IsAtom I := by
      refine isAtom_iff_le_of_ge.mpr ⟨mt Ideal.span_singleton_eq_bot.mp hc0, fun J hJ _ => ?_⟩
      obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
      obtain ⟨a, ha⟩ := hgenQ t ht0
      exact (Ideal.span_singleton_le_iff_mem _).mpr (ha ▸ J.mul_mem_left a ht)
    have hcS := TauCeti.le_socle ((isSimpleModule_iff_isAtom).mpr hI)
      (Ideal.mem_span_singleton_self (q c))
    change q c ∈ Ring.socle (R ⧸ L) at hcS
    exact fun h => hc0 (by rwa [h, Ideal.mem_bot] at hcS)
  have h80 : P_80.left (R ⧸ L) := quotient_leftAnnihilator_singleton_injective hl hinj w
  have h91 := T_230 ⟨T_252_mirror ⟨(inferInstance : IsLocalRing (R ⧸ L)), hS⟩,
    P_107_left_of_P_80_left h80⟩
  exact isLinearlyCompact_quotient_restrictScalars L
    (LinearCompactDual.P_170_left_of_P_91_left_of_P_80_right h91
      (RingProperty.right_of_isMulCommutative hcomm h80))

/-- Identify the cyclic submodule of an ideal with the quotient by its
generator's left annihilator. -/
noncomputable def cyclicEquivQuotLeftAnnihilator (W : Ideal R) (w : W) :
    (R ⧸ leftAnnihilator {(w : R)}) ≃ₗ[R] Submodule.span R {w} := by
  let f : R →ₗ[R] (Submodule.span R {w} : Submodule R W) :=
    (LinearMap.toSpanSingleton R W w).codRestrict _ fun x =>
      Submodule.smul_mem _ x (Submodule.mem_span_singleton_self w)
  have hker : f.ker = leftAnnihilator {(w : R)} := by
    ext r
    constructor
    · intro hr
      exact mem_leftAnnihilator_singleton.mpr (congrArg (fun z : Submodule.span R {w} =>
        ((z : W) : R)) hr)
    · intro hr
      exact Subtype.ext (Subtype.ext (mem_leftAnnihilator_singleton.mp hr))
  have hfs : Function.Surjective f := fun ⟨x, hx⟩ => by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨r, Subtype.ext hr⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hfs)

theorem linearlyCompact_commutatorPowerAnnihilator_one [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hinj : P_80.left R) {s : R}
    (hs : s ≠ 0) (hgen : ∀ t : R, t ≠ 0 → ∃ a : R, a * t = s)
    (hW : FiniteSemisimpleSections R (commutatorPowerAnnihilator (R := R) 1 : Ideal R)) :
    IsLinearlyCompact R (commutatorPowerAnnihilator (R := R) 1 : Ideal R) := by
  let _ : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_of_P_24 (T_96 (R := R)
      (inferInstance : IsLocalRing R)).1
  refine linearlyCompact_of_cyclic_of_finite_semisimple_sections (fun w => ?_) hW
  by_cases hw : (w : R) = 0
  · have hw' : w = 0 := Subtype.ext hw
    rw [hw', Submodule.span_singleton_eq_bot.mpr rfl]
    exact IsLinearlyCompact.of_subsingleton
  let _ := hl (leftAnnihilator {(w : R)})
  have hwH : commutatorIdeal R ≤ leftAnnihilator {(w : R)} := by
    intro r hr
    refine mem_leftAnnihilator_singleton.mpr ?_
    exact (mul_pow_commutatorIdeal_eq_zero_iff hl ‹P_84.right R› 1 w).mpr w.property
      r (by simpa only [Submodule.pow_one] using hr)
  have hcomm : IsMulCommutative (R ⧸ leftAnnihilator {(w : R)}) := by
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (b := a)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (b := b)
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hwH (sub_mul_comm_mem_commutatorIdeal x y))
  have hc := isLinearlyCompact_quotient_leftAnnihilator_of_commutative hl hinj hs hgen hw hcomm
  let e := cyclicEquivQuotLeftAnnihilator _ w
  exact hc.of_surjective e.toLinearMap e.surjective

/-- In the nilpotent-commutator case, finite semisimple sections suffice for
linear compactness. The closed envelope of the commutator ideal is nilpotent,
and its quotient is already compact from the first commutator annihilator. -/
theorem linearlyCompact_of_commutator_pow_eq_bot [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hinj : P_80.left R) {s : R}
    (hs : s ≠ 0) (hgen : ∀ t : R, t ≠ 0 → ∃ a : R, a * t = s)
    (hSF : FiniteSemisimpleSections R R) (n : ℕ) (hn : commutatorIdeal R ^ n = ⊥) :
    IsLinearlyCompact R R := by
  let _ : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_of_P_24 (T_96 (R := R)
      (inferInstance : IsLocalRing R)).1
  let K := closedCommutatorPower hl 1
  let _ := hl K
  let W : Ideal R := commutatorPowerAnnihilator 1
  have hW : IsLinearlyCompact R W := linearlyCompact_commutatorPowerAnnihilator_one
    hl hr hinj hs hgen (hSF.of_injective W.subtype W.subtype_injective)
  have hQ := isLinearlyCompact_quotient_module_of_closed_above hinj K
    (fun I hle => isClosedIdeal_of_closedCommutatorPower_le hl hr hinj hs hgen 1 hW I hle)
  have hpow (m : ℕ) : K ^ m ≤ closedCommutatorPower hl m := by
    let _ := hl (commutatorIdeal R)
    induction m with
    | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top, ← Ideal.one_eq_top (R := R),
        ← Submodule.pow_zero (commutatorIdeal R)]
      exact commutatorIdeal_pow_le_closedCommutatorPower hl hr 0
    | succ m ih =>
      rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      exact (Ideal.mul_mono ih le_rfl).trans
        (mul_doubleRightAnnihilator_commutatorIdeal_pow_le hl m 1)
  have hKn : K ^ n = ⊥ := by
    refine le_antisymm ((hpow n).trans ?_) bot_le
    rw [closedCommutatorPower, hn, doubleRightAnnihilator]
    intro x hx
    rw [Ideal.mem_bot]
    have h1 : (1 : R) ∈ @rightAnnihilatorIdeal R _ ⊥ (hl ⊥) := by
      intro a ha
      rw [Ideal.mem_bot.mp ha, zero_mul]
    simpa using hx 1 h1
  exact linearlyCompact_of_ideal_pow_smul_top_eq_bot K hQ hSF n (by rw [hKn, Submodule.bot_smul])

theorem map_commutatorIdeal_of_surjective {A : Type u} [Ring A]
    (f : R →+* A) (hf : Function.Surjective f) :
    Ideal.map f (commutatorIdeal R) = commutatorIdeal A := by
  have h : f '' {x : R | ∃ a b : R, a * b - b * a = x} =
      {x : A | ∃ a b : A, a * b - b * a = x} := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
      exact ⟨f a, f b, by rw [map_sub, map_mul, map_mul]⟩
    · rintro ⟨a, b, rfl⟩
      obtain ⟨a, rfl⟩ := hf a
      obtain ⟨b, rfl⟩ := hf b
      exact ⟨a * b - b * a, ⟨a, b, rfl⟩, by rw [map_sub, map_mul, map_mul]⟩
  exact (Ideal.map_span f _).trans (congrArg Ideal.span h)

theorem duo_of_surjective {A : Type u} [Ring A] (f : R →+* A)
    (hf : Function.Surjective f) (hl : P_84.left R) : P_84.left A := by
  intro I
  refine ⟨fun {a} b ha => ?_⟩
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  have := hl (Ideal.comap f I)
  have h : x * y ∈ Ideal.comap f I := Ideal.mul_mem_right y _ ha
  exact (map_mul f x y) ▸ h

theorem duo_right_of_surjective {A : Type u} [Ring A] (f : R →+* A)
    (hf : Function.Surjective f) (hr : P_84.right R) : P_84.right A :=
  duo_of_surjective (f.op) (fun y => by
    obtain ⟨x, hx⟩ := hf y.unop
    exact ⟨MulOpposite.op x, congrArg MulOpposite.op hx⟩) hr

theorem map_ideal_mul_of_surjective {A : Type u} [Ring A] (f : R →+* A)
    (hf : Function.Surjective f) (I J : Ideal R) :
    Ideal.map f (I * J) = Ideal.map f I * Ideal.map f J := by
  apply le_antisymm
  · refine (Ideal.map_le_iff_le_comap).mpr ?_
    exact Ideal.mul_le.mpr fun x hx y hy => by
      change f (x * y) ∈ Ideal.map f I * Ideal.map f J
      rw [map_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem f hx) (Ideal.mem_map_of_mem f hy)
  · refine Ideal.mul_le.mpr fun x hx y hy => ?_
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hx
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hy
    rw [← map_mul]
    exact Ideal.mem_map_of_mem f (Ideal.mul_mem_mul ha hb)

theorem map_ideal_pow_of_surjective {A : Type u} [Ring A] (f : R →+* A)
    (hf : Function.Surjective f) (I : Ideal R) [I.IsTwoSided] [(Ideal.map f I).IsTwoSided]
    (n : ℕ) : Ideal.map f (I ^ n) = Ideal.map f I ^ n := by
  induction n with
  | zero => rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, Ideal.map_top]
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ, Ideal.IsTwoSided.pow_succ,
      map_ideal_mul_of_surjective f hf, ih]

/-- Every nonzero cyclic submodule of the annihilator of a commutator power
is a left self-injective cyclic quotient with nilpotent commutator ideal. -/
theorem linearlyCompact_commutatorPowerAnnihilator [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hinj : P_80.left R) {s : R}
    (hs : s ≠ 0) (hgen : ∀ t : R, t ≠ 0 → ∃ a : R, a * t = s) (n : ℕ)
    (hSF : FiniteSemisimpleSections R (commutatorPowerAnnihilator (R := R) n : Ideal R)) :
    IsLinearlyCompact R (commutatorPowerAnnihilator (R := R) n : Ideal R) := by
  let _ : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_of_P_24 (T_96 (R := R)
      (inferInstance : IsLocalRing R)).1
  let W : Ideal R := commutatorPowerAnnihilator n
  refine linearlyCompact_of_cyclic_of_finite_semisimple_sections (fun (w : W) => ?_) hSF
  by_cases hw : (w : R) = 0
  · have hw' : w = 0 := Subtype.ext hw
    rw [hw', Submodule.span_singleton_eq_bot.mpr rfl]
    exact IsLinearlyCompact.of_subsingleton
  let L := leftAnnihilator ({(w : R)} : Set R)
  let _ := hl L
  let q := Ideal.Quotient.mk L
  let e := cyclicEquivQuotLeftAnnihilator W w
  have he (r : R) : ((e (q r) : W) : R) = r * w := rfl
  obtain ⟨c, hc⟩ := hgen w hw
  have hc0 : q c ≠ 0 := fun h => hs (by rw [← hc, ← he c, h, map_zero]; rfl)
  have : Nontrivial (R ⧸ L) := ⟨⟨q c, 0, hc0⟩⟩
  have : IsLocalRing (R ⧸ L) := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (b := a)
    exact (IsLocalRing.isUnit_or_isUnit_one_sub_self r).imp
      (IsUnit.map q) (fun h => by simpa [map_sub] using h.map q)
  have hgenQ (t : R ⧸ L) (ht : t ≠ 0) : ∃ a, a * t = q c := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (b := t)
    have hrw : r * w ≠ 0 := fun h =>
      ht (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_leftAnnihilator_singleton.mpr h))
    obtain ⟨a, ha⟩ := hgen (r * w) hrw
    refine ⟨q a, e.injective (Subtype.ext (Subtype.ext ?_))⟩
    rw [← map_mul, he, he, mul_assoc, ha, hc]
  have h80 : P_80.left (R ⧸ L) :=
    quotient_leftAnnihilator_singleton_injective hl hinj w
  have hSFQ : FiniteSemisimpleSections (R ⧸ L) (R ⧸ L) :=
    ((hSF.of_injective _ (Submodule.subtype_injective (Submodule.span R {w}))).of_injective
      e.toLinearMap e.injective).of_quotientScalars L
  have hN : commutatorIdeal (R ⧸ L) ^ n = ⊥ := by
    have hm : Function.Surjective q := Ideal.Quotient.mk_surjective
    let _ := hl (commutatorIdeal R)
    let _ := (duo_of_surjective q hm hl) (Ideal.map q (commutatorIdeal R))
    rw [← map_commutatorIdeal_of_surjective q hm, ← map_ideal_pow_of_surjective q hm]
    apply (Ideal.map_eq_bot_iff_le_ker _).mpr
    intro r hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_leftAnnihilator_singleton.mpr
      ((mul_pow_commutatorIdeal_eq_zero_iff hl ‹P_84.right R› n w).mpr w.property _ hr))
  exact (isLinearlyCompact_quotient_restrictScalars L
    (linearlyCompact_of_commutator_pow_eq_bot (duo_of_surjective q Ideal.Quotient.mk_surjective hl)
      (duo_right_of_surjective q Ideal.Quotient.mk_surjective hr) h80 hc0 hgenQ hSFQ n hN)
    ).of_surjective e.toLinearMap e.surjective

end DartLean.T102199

/-! ## Finite semisimple sections of commutator-power truncations -/

namespace DartLean.T102199

open _root_.Cardinal MulOpposite

universe u

variable {R : Type u} [Ring R]

local notation "H" => commutatorIdeal R

private theorem duoRightAnnihilator_top (hl : P_84.left R) :
    duoRightAnnihilator hl (⊤ : Ideal R) = ⊥ := by
  ext x
  constructor
  · intro hx
    exact (Submodule.mem_bot R).mpr (by simpa only [one_mul] using hx 1 Submodule.mem_top)
  · intro hx
    rw [(Submodule.mem_bot R).mp hx]
    exact zero_mem _

private theorem duoRightAnnihilator_bot (hl : P_84.left R) :
    duoRightAnnihilator hl (⊥ : Ideal R) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _ a ha
  rw [(Submodule.mem_bot R).mp ha, zero_mul]

private theorem duoRightAnnihilator_pow_eq (hl : P_84.left R) (hr : P_84.right R) (n : ℕ) :
    duoRightAnnihilator hl (H ^ n) = commutatorPowerAnnihilator (R := R) n := by
  ext x
  exact mul_pow_commutatorIdeal_eq_zero_iff hl hr n x

private theorem sectionRank_quotient_growth [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hi : Module.Injective R R)
    (hs : IsSimpleModule R (Ring.socle R)) (n : ℕ) {κ : Cardinal.{u}}
    (hκ : SectionRank R (R ⧸ H ^ n) κ) (hinf : ℵ₀ ≤ κ) :
    ∃ ν, κ < ν ∧ SectionRank R (commutatorPowerAnnihilator (R := R) n : Ideal R) ν := by
  let e := idealSection_topEquiv (H ^ n)
  obtain ⟨ν, hlt, hν⟩ := (hκ.of_injective e.symm.toLinearMap e.symm.injective).annihilator_growth
    hl hr hi hs le_top hinf
  have he : IdealSection (duoRightAnnihilator hl (H ^ n))
      (duoRightAnnihilator hl (⊤ : Ideal R)) ≃ₗ[R] (commutatorPowerAnnihilator n : Ideal R) := by
    rw [duoRightAnnihilator_top, duoRightAnnihilator_pow_eq hl hr]
    exact idealSection_botEquiv _
  exact ⟨ν, hlt, hν.of_injective he.toLinearMap he.injective⟩

private theorem sectionRank_annihilator_growth [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hi : Module.Injective R R)
    (hs : IsSimpleModule R (Ring.socle R)) (n : ℕ) {κ : Cardinal.{u}}
    (hκ : SectionRank R (commutatorPowerAnnihilator (R := R) n : Ideal R) κ)
    (hinf : ℵ₀ ≤ κ) :
    ∃ ν, κ < ν ∧ SectionRank R (R ⧸ closedCommutatorPower hl n) ν := by
  let W : Ideal R := commutatorPowerAnnihilator n
  let e := idealSection_botEquiv W
  obtain ⟨ν, hlt, hν⟩ := (hκ.of_injective e.symm.toLinearMap e.symm.injective).annihilator_growth
    hl hr hi hs bot_le hinf
  have he : IdealSection (duoRightAnnihilator hl (⊥ : Ideal R)) (duoRightAnnihilator hl W)
      ≃ₗ[R] R ⧸ closedCommutatorPower hl n := by
    rw [duoRightAnnihilator_bot, closedCommutatorPower_eq hl hr]
    exact idealSection_topEquiv _
  exact ⟨ν, hlt, hν.of_injective he.toLinearMap he.injective⟩

private theorem sectionRank_closed_le_power (hl : P_84.left R) (hr : P_84.right R)
    (n : ℕ) {κ : Cardinal.{u}} (hκ : SectionRank R (R ⧸ closedCommutatorPower hl n) κ) :
    SectionRank R (R ⧸ H ^ n) κ :=
  hκ.of_surjective (Submodule.factor (commutatorIdeal_pow_le_closedCommutatorPower hl hr n))
    (Submodule.factor_surjective _)

private noncomputable def idealSection_equiv_mapMkQ (A B : Ideal R) :
    IdealSection A B ≃ₗ[R] Submodule.map B.mkQ A := by
  let f := B.mkQ.comp A.subtype
  have hk : Submodule.comap A.subtype B = f.ker := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hr : f.range = Submodule.map B.mkQ A := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  exact (Submodule.quotEquivOfEq _ _ hk).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr))

private theorem finiteSemisimpleSections_opposite_commutatorQuotient [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hSF : FiniteSemisimpleSections R (R ⧸ H)) :
    FiniteSemisimpleSections Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ DuoSocle.opIdealOrderIso hl hr H) := by
  let opI := DuoSocle.opIdealOrderIso hl hr
  apply finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mpr
  intro κ hκ
  let e : IdealSection (opI (⊤ : Ideal R)) (opI H) ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ ⧸ opI H := by
    rw [opI.map_top]
    exact idealSection_topEquiv _
  let f := idealSection_topEquiv H
  exact finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mp hSF κ
    (((hκ.of_injective e.symm.toLinearMap e.symm.injective).unopposite hl hr le_top
      ).of_injective f.toLinearMap f.injective)

private theorem commutatorLayer_torsion (hl : P_84.left R) (n : ℕ) :
    Module.IsTorsionBySet R (IdealSection (H ^ n) (H ^ (n + 1))) (H : Set R) := by
  let _ := hl H
  let A := H ^ n
  let B := H ^ (n + 1)
  intro x h
  obtain ⟨a, rfl⟩ := (Submodule.comap A.subtype B).mkQ_surjective x
  apply (Submodule.Quotient.mk_eq_zero (Submodule.comap A.subtype B)).mpr
  change h.val * a.val ∈ B
  rw [show B = H * A from Ideal.IsTwoSided.pow_succ (I := H) n]
  exact Ideal.mul_mem_mul h.property a.property

private theorem commutatorDual_torsion (hl : P_84.left R) (hr : P_84.right R)
    {M : Type u} [AddCommGroup M] [Module R M] (hM : Module.IsTorsionBySet R M (H : Set R)) :
    Module.IsTorsionBySet Rᵐᵒᵖ (M →ₗ[R] R) (DuoSocle.opIdealOrderIso hl hr H : Set Rᵐᵒᵖ) := by
  intro f h
  apply LinearMap.ext
  intro x
  change f x * h.val.unop = 0
  exact (mul_pow_commutatorIdeal_eq_zero_iff hl hr 1 (f x)).mp (by
    intro a ha
    rw [Submodule.pow_one] at ha
    change a • f x = 0
    rw [← f.map_smul, hM (x := x) (a := ⟨a, ha⟩), map_zero]) _
    (by rw [Submodule.pow_one]; exact h.property)

private theorem sectionRank_dual_to_commutatorPowerAnnihilator [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hi : Module.Injective R R)
    {M : Type u} [AddCommGroup M] [Module R M] (n : ℕ)
    (j : M →ₗ[R] R ⧸ H ^ n) (hj : Function.Injective j) {ν : Cardinal.{u}}
    (hν : SectionRank Rᵐᵒᵖ (M →ₗ[R] R) ν) :
    SectionRank R (commutatorPowerAnnihilator (R := R) n : Ideal R) ν := by
  let B := H ^ n
  let f := LinearMap.lcomp Rᵐᵒᵖ R j
  have hf : Function.Surjective f := fun g => by
    obtain ⟨t, ht⟩ := hi.out j hj g
    exact ⟨t, LinearMap.ext ht⟩
  let q := idealSection_topEquiv B
  let g := LinearMap.lcomp Rᵐᵒᵖ R q.toLinearMap
  have hg : Function.Injective g := LinearMap.lcomp_injective_of_surjective _ q.surjective
  let d := idealSection_dualOppositeEquiv hl hr hi (B := B) (A := ⊤) le_top
  have hle : duoRightAnnihilator hl (⊤ : Ideal R) ≤ duoRightAnnihilator hl B := by
    rw [duoRightAnnihilator_top]
    exact bot_le
  have h' := (((hν.of_surjective f hf).of_injective g hg).of_injective
    d.symm.toLinearMap d.symm.injective).unopposite hl hr hle
  have eW : IdealSection (duoRightAnnihilator hl B) (duoRightAnnihilator hl (⊤ : Ideal R))
      ≃ₗ[R] (commutatorPowerAnnihilator n : Ideal R) := by
    change IdealSection (duoRightAnnihilator hl (H ^ n)) _ ≃ₗ[R] _
    rw [duoRightAnnihilator_top, duoRightAnnihilator_pow_eq hl hr]
    exact idealSection_botEquiv _
  exact h'.of_injective eW.toLinearMap eW.injective

/-- If an ideal kills a module, finite semisimple sections of its regular quotient
give finite semisimple sections of each cyclic submodule. -/
theorem cyclic_finiteSemisimpleSections_of_torsion {M : Type u}
    [AddCommGroup M] [Module R M] (I : Ideal R)
    (hI : FiniteSemisimpleSections R (R ⧸ I))
    (h : Module.IsTorsionBySet R M (I : Set R)) (z : M) :
    FiniteSemisimpleSections R (Submodule.span R {z}) := by
  let f := (LinearMap.toSpanSingleton R M z).codRestrict (Submodule.span R {z})
    fun x => Submodule.smul_mem _ x (Submodule.mem_span_singleton_self z)
  let g := I.liftQ f fun a ha => Subtype.ext (h (x := z) (a := ⟨a, ha⟩))
  apply hI.of_surjective g
  intro x
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
  exact ⟨I.mkQ a, Subtype.ext ha⟩

private theorem exists_commutator_sectionRank_dual_bound [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hi : Module.Injective R R)
    (hs : IsSimpleModule R (Ring.socle R)) (hSF : FiniteSemisimpleSections R (R ⧸ H))
    {M : Type u} [AddCommGroup M] [Module R M] (hM : Module.IsTorsionBySet R M (H : Set R)) :
    ∃ ν, SectionRank Rᵐᵒᵖ (M →ₗ[R] R) ν ∧
      ∀ κ, SectionRank R M κ → κ ≤ max ℵ₀ ν := by
  let _ : IsDivisionRing (R ⧸ Ring.jacobson R) := ⟨inferInstance, fun _ => isUnit_iff_ne_zero.mpr⟩
  let _ : IsDivisionRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    ⟨inferInstance, fun _ => isUnit_iff_ne_zero.mpr⟩
  let opI := DuoSocle.opIdealOrderIso hl hr
  have hD := commutatorDual_torsion hl hr hM
  refine exists_sectionRank_dual_bound (R := R) (S := Rᵐᵒᵖ) (M := M) (E := R) hi ?_ ?_ ?_
  · exact cyclic_finiteSemisimpleSections_of_torsion H hSF hM
  · exact cyclic_finiteSemisimpleSections_of_torsion (opI H)
      (finiteSemisimpleSections_opposite_commutatorQuotient hl hr hSF) hD
  · intro Q _ _ _ _
    obtain ⟨hJ, hle, _⟩ := duo_dual_rank hl hr hs Q
    exact ⟨hJ, hle⟩

private theorem commutatorLayer_sectionRank_bound [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hi : Module.Injective R R)
    (hs : IsSimpleModule R (Ring.socle R)) (hSF : FiniteSemisimpleSections R (R ⧸ H))
    (n : ℕ) :
    ∃ ν, SectionRank R (commutatorPowerAnnihilator (R := R) (n + 1) : Ideal R) ν ∧
      ∀ κ, SectionRank R (IdealSection (H ^ n) (H ^ (n + 1))) κ → κ ≤ max ℵ₀ ν := by
  let A := H ^ n
  let B := H ^ (n + 1)
  let M := IdealSection A B
  have hM : Module.IsTorsionBySet R M (H : Set R) := commutatorLayer_torsion hl n
  obtain ⟨ν, hν, hbound⟩ := exists_commutator_sectionRank_dual_bound hl hr hi hs hSF hM
  let e := idealSection_equiv_mapMkQ A B
  let j := (Submodule.map B.mkQ A).subtype.comp e.toLinearMap
  have hj : Function.Injective j := (Submodule.map B.mkQ A).subtype_injective.comp e.injective
  exact ⟨ν, sectionRank_dual_to_commutatorPowerAnnihilator hl hr hi (n + 1) j hj hν, hbound⟩

/-- Finiteness of semisimple sections passes from the commutator quotient to all
finite quotients by its powers. -/
theorem finiteSemisimpleSections_commutatorPower [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hi : Module.Injective R R)
    (hs : IsSimpleModule R (Ring.socle R)) (hSF : FiniteSemisimpleSections R (R ⧸ H))
    (n : ℕ) : FiniteSemisimpleSections R (R ⧸ H ^ n) := by
  let _ := hl H
  let _ : IsDivisionRing (R ⧸ Ring.jacobson R) := ⟨inferInstance, fun _ => isUnit_iff_ne_zero.mpr⟩
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    intro C D _
    let _ := Submodule.Quotient.subsingleton_iff.mpr (rfl : (⊤ : Ideal R) = ⊤)
    exact Module.Finite.of_finite
  | succ n ih =>
    let A := H ^ n
    let B := H ^ (n + 1)
    have hBA : B ≤ A := Ideal.pow_le_pow_right (Nat.le_succ n)
    let U := Submodule.map B.mkQ A
    let e := idealSection_equiv_mapMkQ A B
    let q := Submodule.quotientQuotientEquivQuotient B A hBA
    obtain ⟨ν, hν, hbound⟩ := commutatorLayer_sectionRank_bound hl hr hi hs hSF n
    have htrunc (κ : Cardinal.{u}) (hκ : SectionRank R (R ⧸ B) κ) : κ ≤ max ℵ₀ ν := by
      obtain ⟨a, b, ha, hb, rfl⟩ := hκ.cut U
      have ha' := hbound a (ha.of_injective e.symm.toLinearMap e.symm.injective)
      have hb' := finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mp ih b
        (hb.of_injective q.toLinearMap q.injective)
      exact add_le_of_le le_sup_left ha' (hb'.le.trans le_sup_left)
    have hνfin : ν < ℵ₀ := by
      by_contra! hνinf
      obtain ⟨τ, hlt, hτ⟩ := sectionRank_annihilator_growth hl hr hi hs (n + 1) hν hνinf
      exact hlt.not_ge ((htrunc τ (sectionRank_closed_le_power hl hr _ hτ)).trans
        (max_le hνinf le_rfl))
    apply finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mpr
    intro κ hκ
    by_contra! hinf
    obtain ⟨τ, hκτ, hτ⟩ := sectionRank_quotient_growth hl hr hi hs (n + 1) hκ hinf
    obtain ⟨μ, hτμ, hμ⟩ := sectionRank_annihilator_growth hl hr hi hs (n + 1) hτ
      (hinf.trans hκτ.le)
    exact (hinf.trans_lt (hκτ.trans hτμ)).not_ge
      ((htrunc μ (sectionRank_closed_le_power hl hr _ hμ)).trans (max_le le_rfl hνfin.le))

/-- The annihilator of each commutator power has finite semisimple sections. -/
theorem finiteSemisimpleSections_commutatorPowerAnnihilator [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hi : Module.Injective R R)
    (hs : IsSimpleModule R (Ring.socle R)) (hSF : FiniteSemisimpleSections R (R ⧸ H))
    (n : ℕ) : FiniteSemisimpleSections R (commutatorPowerAnnihilator (R := R) n : Ideal R) := by
  apply finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mpr
  intro κ hκ
  by_contra! hinf
  obtain ⟨ν, hlt, hν⟩ := sectionRank_annihilator_growth hl hr hi hs n hκ hinf
  exact (hinf.trans_lt hlt).not_ge (finiteSemisimpleSections_iff_sectionRank_lt_aleph0.mp
    (finiteSemisimpleSections_commutatorPower hl hr hi hs hSF n) ν
    (sectionRank_closed_le_power hl hr n hν)).le

end DartLean.T102199
