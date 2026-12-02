module

public import DartLean.Slop.RingTheorems.T_101441
public import DartLean.Slop.RingTheorems.T_101440.PrincipalMaximal
public import DartLean.Slop.RingTheorems.T_606
public import DartLean.Slop.RingTheorems.T_207
public import DartLean.Slop.ChainConditions.GoldieBezoutSymmetry
public import DartLean.Slop.RingTheorems.T_101325
public import DartLean.Slop.RingProperties.P_24.Meta

@[expose] public section

/-! # Semilocal right Noetherian right FPF rings

In a semilocal ring the annihilator quotients of simple modules are semisimple, so radical
absorption and triangular splitting reduce the symmetry question to the prime case.
In the prime case normal generators for the
maximal two-sided ideals give the same conclusion for all nonzero ideals by induction.
Their factors are right Noetherian by the same induction. A same-side bound then sends
an essential right ideal injectively to a right ideal containing a nonzero two-sided ideal.

At a maximal two-sided ideal, its generator trace supplies a single surjection onto the
regular module by packing columns in the matrix block of the semisimple quotient. The
surjection splits and finite uniform dimension makes it an isomorphism. Finite faithful
presentations then show that the regular generator also generates on the opposite side.
No published statement under these semilocal hypotheses is known. -/

universe u

namespace DartLean

namespace SemilocalFPFNoetherian

open FPFNoetherianPrime FPFNoetherianSemiprime PIFPFNoetherian

variable {R : Type u} [Ring R]

/-- Every simple module over a semilocal ring has a semisimple annihilator quotient. -/
theorem semisimple_quotient_annihilator_of_semilocal (h24 : P_24 R) {T : Type u}
    [AddCommGroup T] [Module R T] [IsSimpleModule R T] :
    IsSemisimpleRing (R ⧸ Module.annihilator R T) := by
  let I := Module.annihilator R T
  have hJ : Ring.jacobson R ≤ I := IsSemisimpleModule.jacobson_le_annihilator R T
  have hS : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  let p := Ideal.Quotient.factor hJ
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  exact p.isSemisimpleRing_of_surjective hp

/-- A nonzero maximal two-sided ideal in a prime semilocal left Noetherian left FPF
ring is generated on both sides by the same element. -/
theorem normal_generator_of_max [IsNoetherianRing R]
    (h24 : P_24 R) (h9 : P_9 R) (hF : P_79.{u}.left R)
    (M : Ideal R) [M.IsTwoSided] (hM0 : M ≠ ⊥) (hM1 : M ≠ ⊤)
    (hmax : ∀ I : Ideal R, I.IsTwoSided → M < I → I = ⊤) :
    ∃ c ∈ nonZeroDivisors R,
      (∀ a, a ∈ M ↔ ∃ b, c * b = a) ∧ (∀ a, a ∈ M ↔ ∃ b, b * c = a) := by
  classical
  have hGoldie : P_86.left R := T_10 (inferInstanceAs (IsNoetherianRing R))
  have hsp := Goldie.semiprime_of_prime h9
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  obtain ⟨n, D, d, hD, hd, ⟨φ⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R ⧸ Ring.jacobson R)
  let A (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) (D i)
  let _ : ∀ i, DivisionRing (D i) := hD
  have : ∀ i, NeZero (d i) := hd
  let p : R →+* ∀ i, A i := φ.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson R))
  have hp : Function.Surjective p := φ.surjective.comp Ideal.Quotient.mk_surjective
  have hpK : RingHom.ker p = Ring.jacobson R := by
    ext x
    change φ (Ideal.Quotient.mk (Ring.jacobson R) x) = 0 ↔ _
    rw [map_eq_zero_iff φ φ.injective, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨k, hk⟩ : ∃ k : Fin n, M.map (coord p k) ≠ ⊤ := by
    by_contra h
    push Not at h
    apply hM1
    apply eq_top_of_supported_diagonals p hpK
    intro i j
    have hj : Matrix.single j j (1 : D i) ∈ M.map (coord p i) := (h i).symm ▸ Submodule.mem_top
    obtain ⟨r, hr, hri⟩ := Ideal.mem_map_iff_of_surjective (coord p i)
      (coord_surjective p hp i) |>.mp hj
    obtain ⟨s, hs⟩ := hp (Pi.single i (1 : A i))
    refine ⟨s * r, M.mul_mem_left s hr, ?_⟩
    rw [map_mul, hs]
    funext l
    by_cases hl : l = i
    · subst l
      simp only [Pi.mul_apply, Pi.single_eq_same, one_mul]
      exact hri
    · simp only [Pi.mul_apply, Pi.single_eq_of_ne hl, zero_mul]
  have hMap : (M.map (coord p k)).IsTwoSided := ⟨fun {x} r hx => by
    obtain ⟨a, ha, rfl⟩ := Ideal.mem_map_iff_of_surjective (coord p k)
      (coord_surjective p hp k) |>.mp hx
    obtain ⟨s, rfl⟩ := coord_surjective p hp k r
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (M.mul_mem_right s ha)⟩
  have hBot : M.map (coord p k) = ⊥ :=
    ((isSimpleRing_iff_isTwoSided_imp.mp (inferInstance : IsSimpleRing (A k))).2 _ hMap)
      |>.resolve_right hk
  have hMle : M ≤ RingHom.ker (coord p k) := by
    intro x hx
    have hh := Ideal.mem_map_of_mem (coord p k) hx
    rwa [hBot] at hh
  have hkprop : RingHom.ker (coord p k) ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ RingHom.ker (coord p k) := h ▸ Submodule.mem_top
    exact one_ne_zero ((coord p k).map_one.symm.trans h1)
  have heq : M = RingHom.ker (coord p k) :=
    eq_of_le_of_not_lt hMle (fun h => hkprop (hmax _ inferInstance h))
  subst M
  obtain ⟨g, hg⟩ := exists_surjective_linearMap_ker_coord h9 hF p hp hpK k hM0
  obtain ⟨c, hc⟩ := hg 1
  let J := RingHom.ker (coord p k)
  have hgc (r : R) : g (r • c) = r := by rw [map_smul, hc, smul_eq_mul, mul_one]
  let m := LinearMap.mulRight R c.val
  have hm : Function.Injective m := by
    intro r s h
    have he : r • c = s • c := Subtype.ext h
    exact (hgc r).symm.trans ((congrArg g he).trans (hgc s))
  have hEss := GoldieQuotientHelpers.isEssential_range_of_injective hGoldie.1 hm
  have hgzero (x : J) (hx : g x = 0) : x = 0 := by
    by_contra hx0
    have hxv : x.val ≠ 0 := fun h => hx0 (Subtype.ext h)
    let L : Ideal R := Ideal.span {x.val}
    have hL : L ≠ ⊥ := fun h => hxv
      ((Submodule.mem_bot R).mp (h ▸ Ideal.mem_span_singleton_self x.val))
    obtain ⟨y, ⟨hyM, hyL⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hEss L hL)
    obtain ⟨a, ha⟩ := hyM
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hyL
    have he : b • x = a • c := Subtype.ext (hb.trans ha.symm)
    have hbb := congrArg g he
    rw [map_smul, hx, smul_zero, hgc] at hbb
    exact hy0 (by rw [← ha, ← hbb, map_zero])
  have hgInj : Function.Injective g := by
    intro x y heqg
    apply sub_eq_zero.mp
    apply hgzero
    rw [map_sub, heqg, sub_self]
  have hspan : J = Ideal.span {c.val} := by
    apply le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr c.property))
    intro a ha
    let x : J := ⟨a, ha⟩
    have hz : g x • c = x := hgInj (hgc (g x))
    exact Ideal.mem_span_singleton'.mpr ⟨g x, congrArg Subtype.val hz⟩
  have hcR : c.val ∈ nonZeroDivisors R :=
    Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot hGoldie.1
      (Goldie.isLeftNonsingular_of_semiprime hsp hGoldie.2)
      (fun r hr => hm (hr.trans (m.map_zero).symm))
  exact ⟨c.val, hcR, normal_of_principal_ker_coord hF p hp hpK k c.val hcR hspan,
    fun a => by
      change a ∈ J ↔ _
      rw [hspan, Ideal.mem_span_singleton']⟩

/-- Semilocality passes to any quotient by a two-sided ideal. -/
theorem semilocal_quotient (h24 : P_24 R) (I : Ideal R) [I.IsTwoSided] : P_24 (R ⧸ I) := by
  have h : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h
  have : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
  have := JacobsonQuotient.isSemisimpleRing_quotient_jacobson (Ideal.Quotient.mk I)
  exact inferInstanceAs (IsArtinianRing ((R ⧸ I) ⧸ Ring.jacobson (R ⧸ I)))

/-- The factor by a maximal two-sided ideal of a semilocal ring is semisimple. -/
theorem semisimple_maxFactor (h24 : P_24 R) (I : Ideal R) [I.IsTwoSided] (hI1 : I ≠ ⊤)
    (hmax : ∀ J : Ideal R, J.IsTwoSided → I < J → J = ⊤) :
    IsSemisimpleRing (R ⧸ I) := by
  have hsimple := quotient_simple_of_max I hI1 hmax
  have h24I := semilocal_quotient h24 I
  have hJac := T_207Aux.jacobson_eq_bot_of_isSimpleRing (R := R ⧸ I)
  let q := Ideal.Quotient.mk (Ring.jacobson (R ⧸ I))
  have hq : Function.Bijective q := ⟨fun a b hab => by
    apply sub_eq_zero.mp
    have h : q (a - b) = 0 := (q.map_sub a b).trans (sub_eq_zero.mpr hab)
    exact (Submodule.mem_bot _).mp (hJac ▸ Ideal.Quotient.eq_zero_iff_mem.mp h),
    Ideal.Quotient.mk_surjective⟩
  have : IsSemisimpleRing ((R ⧸ I) ⧸ Ring.jacobson (R ⧸ I)) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24I
  exact (RingEquiv.ofBijective q hq).symm.isSemisimpleRing

/-- A nonzero two-sided ideal has a regular right generator, and all right ideals containing
it are finitely generated. Both assertions follow by induction on ascending ideals. -/
theorem normal_and_fg_of_le [IsNoetherianRing R] (h24 : P_24 R) (h9 : P_9 R)
    (hF : P_79.{u}.left R) (I : Ideal R) (hI : I.IsTwoSided) (hI0 : I ≠ ⊥) :
    (∃ d ∈ nonZeroDivisors R, ∀ a, a ∈ I ↔ ∃ b, d * b = a) ∧
      ∀ E : Ideal Rᵐᵒᵖ, (∀ x ∈ I, MulOpposite.op x ∈ E) → E.FG := by
  classical
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  have : I.IsTwoSided := hI
  by_cases hI1 : I = ⊤
  · subst I
    refine ⟨⟨1, Submonoid.one_mem _, fun a => ⟨fun _ => ⟨a, one_mul _⟩,
      fun _ => Submodule.mem_top⟩⟩, fun E hE => ?_⟩
    rw [(Ideal.eq_top_iff_one E).mpr (hE 1 Submodule.mem_top)]
    exact ⟨{1}, by simp⟩
  obtain ⟨M, hM, hIM, hM1, hmax⟩ := Lenagan.exists_max hI1
  have : M.IsTwoSided := hM
  have hM0 : M ≠ ⊥ := fun h => hI0 (le_bot_iff.mp (h ▸ hIM))
  obtain ⟨c, hcR, hc, hc'⟩ := normal_generator_of_max h24 h9 hF M hM0 hM1 hmax
  let K : Ideal R :=
    { carrier := {a | c * a ∈ I}
      zero_mem' := by change c * 0 ∈ I; rw [mul_zero]; exact I.zero_mem
      add_mem' := fun {a b} ha hb => by
        change c * (a + b) ∈ I
        rw [mul_add]
        exact I.add_mem ha hb
      smul_mem' := fun r a ha => by
        change c * (r * a) ∈ I
        obtain ⟨s, hs⟩ := (hc' _).mp ((hc _).mpr ⟨r, rfl⟩)
        rw [← mul_assoc, ← hs, mul_assoc]
        exact I.mul_mem_left s ha }
  have hK2 : K.IsTwoSided := ⟨fun {a} r ha => by
    change c * (a * r) ∈ I
    rw [← mul_assoc]
    exact I.mul_mem_right r ha⟩
  have hIK : I ≤ K := fun a ha => I.mul_mem_left c ha
  have hneq : K ≠ I := by
    intro heq
    have hfaith : FaithfulSMul R I := by
      refine ⟨fun {a b} hab => sub_eq_zero.mp ?_⟩
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
      refine (h9 (a - b) x fun r => ?_).resolve_right hx0
      have hh := congrArg Subtype.val (hab ⟨r * x, I.mul_mem_left r hx⟩)
      change a * (r * x) = b * (r * x) at hh
      rw [mul_assoc, sub_mul, hh, sub_self]
    have h1 := FPFKasch.one_mem_of_trace (N := I) hF M (fun g a => by
      obtain ⟨b, hb⟩ := (hc _).mp (hIM a.property)
      have hbK : b ∈ K := show c * b ∈ I from hb.symm ▸ a.property
      have hbI : b ∈ I := heq ▸ hbK
      have ha : a = c • (⟨b, hbI⟩ : I) := Subtype.ext hb.symm
      rw [ha, map_smul, smul_eq_mul]
      exact M.mul_mem_right _ ((hc c).mpr ⟨1, mul_one _⟩))
    exact hM1 ((Ideal.eq_top_iff_one M).mpr h1)
  have hIK' : I < K := lt_of_le_of_ne hIK (Ne.symm hneq)
  have hK0 : K ≠ ⊥ := fun h => hI0 (le_bot_iff.mp (h ▸ hIK))
  obtain ⟨⟨d, hdR, hd⟩, hKfg⟩ := ih K hIK' hK2 hK0
  refine ⟨⟨c * d, Submonoid.mul_mem _ hcR hdR, fun a => ?_⟩, fun E hE => ?_⟩
  · constructor
    · intro ha
      obtain ⟨b, hb⟩ := (hc _).mp (hIM ha)
      have hbK : b ∈ K := show c * b ∈ I from hb.symm ▸ ha
      obtain ⟨x, hx⟩ := (hd _).mp hbK
      exact ⟨x, by rw [mul_assoc, hx, hb]⟩
    · rintro ⟨b, rfl⟩
      rw [mul_assoc]
      exact (hd _).mpr ⟨b, rfl⟩
  · let m : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := LinearMap.mulRight Rᵐᵒᵖ (MulOpposite.op c)
    let L : Ideal Rᵐᵒᵖ := LinearMap.range m
    have hL : L = Ideal.span {MulOpposite.op c} := (LinearMap.span_singleton_eq_range _ _ _).symm
    let p : Rᵐᵒᵖ →+* (R ⧸ M)ᵐᵒᵖ := (Ideal.Quotient.mk M).op
    have hp : Function.Surjective p := fun a => by
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective a.unop
      exact ⟨MulOpposite.op x, MulOpposite.unop_injective hx⟩
    have hker : RingHom.ker p = L := by
      ext a
      change p a = 0 ↔ _
      rw [hL, Ideal.mem_span_singleton']
      constructor
      · intro ha
        obtain ⟨b, hb⟩ := (hc a.unop).mp
          (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg MulOpposite.unop ha))
        exact ⟨MulOpposite.op b, MulOpposite.unop_injective hb⟩
      · rintro ⟨b, hb⟩
        exact MulOpposite.unop_injective (Ideal.Quotient.eq_zero_iff_mem.mpr
          ((hc _).mpr ⟨b.unop, congrArg MulOpposite.unop hb⟩))
    have hss : IsSemisimpleRing ((R ⧸ M)ᵐᵒᵖ) :=
      isSemisimpleRing_mulOpposite_iff.mpr (semisimple_maxFactor h24 M hM1 hmax)
    have hquot : IsNoetherianRing ((Rᵐᵒᵖ) ⧸ RingHom.ker p) :=
      isNoetherianRing_of_ringEquiv ((R ⧸ M)ᵐᵒᵖ)
        (RingHom.quotientKerEquivOfSurjective (f := p) hp).symm
    have hmod : IsNoetherian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ L) := by
      rw [← hker]
      exact PISemiprimeNoetherian.isNoetherian_quotient _
    have hK_E : (Submodule.comap m E).FG := hKfg _ fun x hx => hE (c * x) hx
    refine Submodule.fg_of_fg_map_of_fg_inf_ker L.mkQ (IsNoetherian.noetherian _) ?_
    rw [Submodule.ker_mkQ, inf_comm, ← Submodule.map_comap_eq]
    exact hK_E.map m

/-- Opposite-side symmetry for a prime semilocal Noetherian FPF ring. -/
theorem right_of_prime [IsNoetherianRing R] (h24 : P_24 R) (h9 : P_9 R)
    (hF : P_79.{u}.left R) : P_64.right R ∧ P_79.{u}.right R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨inferInstanceAs (IsNoetherianRing Rᵐᵒᵖ), LeftPIRFPF.fpf_of_subsingleton.2⟩
  have hsp := Goldie.semiprime_of_prime h9
  have hGoldie : P_86.left R := T_10 (inferInstanceAs (IsNoetherianRing R))
  have hGoldie' := (T_606 (R := Rᵐᵒᵖ) ⟨P_9.symmetric h9,
    (RingProperty.left_iff_right_op R).mp hF⟩).1
  have hsp' := Goldie.semiprime_of_prime (P_9.symmetric h9)
  have hN : IsNoetherianRing Rᵐᵒᵖ := by
    refine ⟨fun X => ?_⟩
    obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential X
    obtain ⟨a, ha, haR⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hsp'
      (Goldie.isLeftNonsingular_of_semiprime hsp' hGoldie'.2) hGoldie'.1 hess
    have haR' := DartLean.unop_mem_nonZeroDivisors haR
    obtain ⟨D, hD, hD0, hDa⟩ := isLeftBounded_of_leftFPF hF h9 (Ideal.span {a.unop})
      (by
        have h := Goldie.isEssential_range_mulRight hGoldie.1 (mem_nonZeroDivisors_iff.mp haR').2
        apply h.mono
        rintro _ ⟨b, rfl⟩
        exact Ideal.mem_span_singleton'.mpr ⟨b, rfl⟩)
    obtain ⟨⟨d, hdR, hd⟩, hDfg⟩ := normal_and_fg_of_le h24 h9 hF D hD hD0
    have hdD : d ∈ D := (hd _).mpr ⟨1, mul_one _⟩
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hDa hdD)
    have hbR := (GoldieBezout.mem_nonZeroDivisors_of_mul hsp hGoldie.2 hGoldie.1
      (hb.symm ▸ hdR)).1
    let m : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := LinearMap.mulRight Rᵐᵒᵖ (MulOpposite.op b)
    have hm : Function.Injective m := by
      intro x y heq
      apply MulOpposite.unop_injective
      apply sub_eq_zero.mp
      apply (mem_nonZeroDivisors_iff.mp hbR).1
      rw [mul_sub]
      exact sub_eq_zero.mpr (congrArg MulOpposite.unop heq)
    have hfgMap : (Submodule.map m (X ⊔ C)).FG := hDfg _ (fun x hx => by
      obtain ⟨y, rfl⟩ := (hd x).mp hx
      refine ⟨MulOpposite.op y * a, ?_, ?_⟩
      · change MulOpposite.op y • a ∈ X ⊔ C
        exact (X ⊔ C).smul_mem _ ha
      · apply MulOpposite.unop_injective
        change b * (a.unop * y) = d * y
        rw [← mul_assoc, hb])
    have hfg := Submodule.fg_of_fg_map_injective m hm hfgMap
    refine Submodule.fg_of_fg_map_of_fg_inf_ker C.mkQ ?_ ?_
    · have hEq : Submodule.map C.mkQ X = Submodule.map C.mkQ (X ⊔ C) := by
        rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq]
      rw [hEq]
      exact hfg.map C.mkQ
    · rw [Submodule.ker_mkQ, disjoint_iff.mp hdisj]
      exact Submodule.fg_bot
  exact ⟨hN, (T_101325_left ⟨inferInstanceAs (IsNoetherianRing R), hN, h9, hF⟩).2.2⟩

/-- Semiprime rings reduce to the directly irreducible prime corners. -/
theorem right_of_semiprime [IsNoetherianRing R] (h24 : P_24 R) (hsp : P_11 R)
    (hF : P_79.{u}.left R) : P_64.right R ∧ P_79.{u}.right R := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨inferInstanceAs (IsNoetherianRing Rᵐᵒᵖ), LeftPIRFPF.fpf_of_subsingleton.2⟩
  obtain ⟨s, hs, hortho, hsum⟩ := exists_blocks_le (1 : R) IsIdempotentElem.one Set.one_mem_center
  have hco : CompleteOrthogonalIdempotents (fun i : s => (i : R)) :=
    { idem := fun i => (hs i i.property).1.1
      ortho := fun i j hij => hortho i i.property j j.property (fun h => hij (Subtype.ext h))
      complete := by rw [Finset.sum_coe_sort s (fun x => x)]; exact hsum }
  have : Nonempty s := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hempty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => h.false ⟨x, hx⟩
    rw [hempty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  let φ := hco.ringEquivOfIsMulCentral (fun i => (hs i i.property).1.2.1)
  have hcorner : ∀ i : s, P_64.right (hco.idem i).Corner ∧ P_79.{u}.right (hco.idem i).Corner := by
    intro i
    have hb := (hs i i.property).1
    have he := hco.idem i
    have hc := hb.2.1
    have : IsNoetherianRing he.Corner := MP_7_P_64 he (inferInstanceAs (IsNoetherianRing R))
    have hf := P_79_left_corner he hc hF
    exact right_of_prime (MP_7_P_24 he h24)
      (FPFGoldie.P_9_of_fpf_of_P_38 (MP_7_P_11 he hsp) hf (P_38_corner he hc hb.2.2.2)) hf
  exact ⟨LeftPIRCoherent.right_of_ringEquiv φ.symm
    (LeftPIRCoherent.right_pi MP_5_P_64 fun i => (hcorner i).1),
    LeftPIRCoherent.right_of_ringEquiv φ.symm
      (LeftPIRCoherent.right_pi MP_5_P_79 fun i => (hcorner i).2)⟩

/-- Left-handed proof after splitting the prime radical support. -/
theorem right_of_left (h24 : P_24 R) (hN : P_64.left R) (hF : P_79.{u}.left R) :
    P_64.right R ∧ P_79.{u}.right R := by
  have : IsNoetherianRing R := hN
  have h24' := semilocal_quotient h24 (Small.nilRad R)
  obtain ⟨e, he, hc, hQF, hsp⟩ :=
    exists_qf_semiprime_split hF
      (fun T => semisimple_quotient_annihilator_of_semilocal h24' (T := T))
  have hcc : 1 - e ∈ Set.center R := by
    rw [Semigroup.mem_center_iff]
    intro r
    rw [mul_sub, sub_mul, mul_one, one_mul, Semigroup.mem_center_iff.mp hc]
  have : IsNoetherianRing (he.one_sub).Corner := MP_7_P_64 he.one_sub hN
  obtain ⟨hNC, hFC⟩ := right_of_semiprime (MP_7_P_24 he.one_sub h24) hsp
    (P_79_left_corner he.one_sub hcc hF)
  exact right_of_split he hc hQF hNC hFC

end SemilocalFPFNoetherian

variable {R : Type u} [Ring R]

/-- A semilocal right Noetherian right FPF ring is left Noetherian and left FPF. -/
@[dart_ring_theorem]
theorem T_101440 :
    P_24 R ∧ P_64.right R ∧ P_79.{u}.right R → P_64.left R ∧ P_79.{u}.left R := by
  rintro ⟨h24, hN, hF⟩
  have h := SemilocalFPFNoetherian.right_of_left (P_24.symmetric h24) hN hF
  exact ⟨(RingProperty.left_iff_right_op R).mpr h.1, (RingProperty.left_iff_right_op R).mpr h.2⟩

/-- Mirror of `T_101440`. -/
theorem T_101440_mirror :
    P_24 R ∧ P_64.left R ∧ P_79.{u}.left R → P_64.right R ∧ P_79.{u}.right R :=
  fun ⟨h24, hN, hF⟩ => SemilocalFPFNoetherian.right_of_left h24 hN hF

end DartLean
