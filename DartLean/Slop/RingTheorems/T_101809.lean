module

public import DartLean.Slop.Regular.RegularCountablyGenerated
public import DartLean.Slop.RingTheorems.T_101575
public import DartLean.Slop.Regular.RegularSocleHereditary
public import DartLean.Slop.Modules.PrincipalProjective

@[expose] public section

/-! # Same-side heredity and FI-injectivity give opposite-side heredity

Such a ring is regular and its socle quotient is strongly regular. Projective left ideals
decompose into cyclic summands (Goodearl, *Von Neumann Regular Rings*, Proposition 2.6 and its
preceding paragraph). FI-injectivity extends the cyclic coordinate projections and gives
orthogonal generators. For a right ideal, apply this decomposition to the inverse image of
its image in the socle quotient. Shrinking each idempotent inside its own corner puts it in the
right ideal while preserving its image. The resulting direct sum leaves a semisimple complement.

No published source for the full implication is known.
-/

namespace DartLean
namespace HereditaryFI

open MulOpposite

variable {R : Type*} [Ring R]

private theorem orthogonal_generators (hreg : IsVonNeumannRegular R) (hfi : P_108.left R)
    (L : Ideal R) (hproj : Module.Projective R L) :
    ∃ (B : Set (Ideal R)) (c : B → R), (∀ i, IsIdempotentElem (c i)) ∧
      Pairwise (fun i j => c i * c j = 0) ∧ (⨆ i, Ideal.span {c i}) = L := by
  classical
  obtain ⟨B, hBInd, hBPrin, hBsup⟩ := exists_cyclic_decomposition hreg L hproj
  let others (i : B) : Ideal R := sSup (B \ {i.val})
  have hdis (i : B) : Disjoint i.val (others i) := hBInd i.property
  have hsup (i : B) : i.val ⊔ others i = L := by
    refine le_antisymm (sup_le ((le_sSup i.property).trans_eq hBsup)
      ((sSup_le_sSup Set.sdiff_subset).trans_eq hBsup)) ?_
    rw [← hBsup]
    apply sSup_le
    intro J hJ
    by_cases h : J = i.val
    · exact h ▸ le_sup_left
    · exact (le_sSup (show J ∈ B \ {i.val} from ⟨hJ, h⟩)).trans le_sup_right
  have coord (i : B) :
      ∃ p : L →ₗ[R] R, LinearMap.range p = i.val ∧
        (∀ x : L, (x : R) ∈ i.val → p x = x) ∧
        ∀ x : L, (x : R) ∈ others i → p x = 0 := by
    let F : (i.val × others i) →ₗ[R] R := i.val.subtype.coprod (others i).subtype
    have hrange : LinearMap.range F = L := by
      rw [show LinearMap.range F = i.val ⊔ others i by
        simp [F, LinearMap.range_coprod], hsup i]
    have hinj : Function.Injective F := by
      apply LinearMap.ker_eq_bot.mp
      rw [show LinearMap.ker F = ⊥ by
        dsimp only [F]
        rw [LinearMap.ker_coprod_of_disjoint_range, Submodule.ker_subtype, Submodule.ker_subtype,
          Submodule.prod_bot]
        simpa using hdis i]
    let E : (i.val × others i) ≃ₗ[R] L :=
      (LinearEquiv.ofInjective F hinj).trans (LinearEquiv.ofEq _ _ hrange)
    have hE (u : i.val × others i) : (E u : R) = (u.1 : R) + (u.2 : R) := rfl
    let p : L →ₗ[R] R := i.val.subtype ∘ₗ LinearMap.fst R _ _ ∘ₗ E.symm.toLinearMap
    have hleft (x : L) (hx : (x : R) ∈ i.val) : p x = x := by
      have hh : E (⟨x, hx⟩, 0) = x := Subtype.ext (by rw [hE]; simp)
      rw [← hh]
      simp only [p, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        LinearMap.fst_apply, Submodule.subtype_apply]
      rw [hh]
    have hright (x : L) (hx : (x : R) ∈ others i) : p x = 0 := by
      have hh : E (0, ⟨x, hx⟩) = x := Subtype.ext (by rw [hE]; simp)
      rw [← hh]
      simp only [p, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        LinearMap.fst_apply, map_zero]
    refine ⟨p, le_antisymm ?_ ?_, hleft, hright⟩
    · rintro _ ⟨x, rfl⟩
      exact (E.symm x).1.property
    · intro x hx
      let xL : L := ⟨x, (le_sup_left.trans_eq (hsup i)) hx⟩
      exact ⟨xL, hleft xL hx⟩
  choose p hp hleft hright using coord
  have fg (i : B) : i.val.FG := (hBPrin i.val i.property).fg
  choose e he hE using fun i => exists_isIdempotentElem_span_eq_of_fg hreg i.val (fg i)
  choose g hg using fun i => hfi L (p i) (hp i ▸ fg i)
  let c (i : B) := g i 1 * e i
  have hmul (i : B) (x : L) : (x : R) * c i = p i x := by
    have hgi : (x : R) * g i 1 = g i x := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    change (x : R) * (g i 1 * e i) = _
    rw [← mul_assoc, hgi, hg i x x.property]
    apply (TauCeti.mem_span_singleton_iff_mul_eq_self (he i)).mp
    rw [← hE i, ← hp i]
    exact LinearMap.mem_range_self _ x
  have hci (i : B) : c i ∈ i.val := by
    rw [hE i]
    exact Ideal.mem_span_singleton'.mpr ⟨g i 1, rfl⟩
  have cle (i : B) : i.val ≤ L := (le_sSup i.property).trans_eq hBsup
  have hciL (i : B) : c i ∈ L := cle i (hci i)
  have hec (i : B) : e i * c i = e i := by
    have hei : e i ∈ i.val := by rw [hE i]; exact Ideal.mem_span_singleton_self _
    rw [hmul i (⟨e i, cle i hei⟩ : L)]
    exact hleft i ⟨e i, cle i hei⟩ hei
  refine ⟨B, c, fun i => ?_, fun i j hij => ?_, ?_⟩
  · exact (hmul i ⟨c i, hciL i⟩).trans (hleft i _ (hci i))
  · exact (hmul j ⟨c i, hciL i⟩).trans (hright j _
      ((le_sSup (show i.val ∈ B \ {j.val} from ⟨i.property, fun h => hij
        (Subtype.ext h)⟩)) (hci i)))
  · have hspan (i : B) : Ideal.span {c i} = i.val := by
      refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr (hci i)) ?_
      rw [hE i]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨e i, hec i⟩)
    simp only [hspan, ← sSup_eq_iSup', hBsup]

private theorem mul_mem_of_reduced_regular {A : Type*} [Ring A] [IsReduced A]
    (hreg : IsVonNeumannRegular A) (I : Ideal Aᵐᵒᵖ) {x : A}
    (hx : op x ∈ I) (r : A) : op (r * x) ∈ I := by
  obtain ⟨y, hy⟩ := hreg x
  let e := x * y
  have hex : e * x = x := hy.symm
  have he : IsIdempotentElem e := by
    change x * y * (x * y) = x * y
    rw [← mul_assoc, hex]
  have hmem : op e ∈ I := I.mul_mem_left (op y) hx
  have hEq : e * (r * x) = r * x := by rw [← mul_assoc, IsIdempotentElem.mul_comm_of_isReduced he r, mul_assoc, hex]
  exact (congrArg op hEq) ▸ I.mul_mem_left (op (r * x)) hmem

private theorem shrink {A : Type*} [Ring A] (π : R →+* A) (hreg : IsVonNeumannRegular R)
    {c y : R} (hc : IsIdempotentElem c) (hy : π y = π c) :
    ∃ d : R, IsIdempotentElem d ∧ c * d = d ∧ d * c = d ∧ π d = π c ∧ y * d = d := by
  let a := (y - c) * c
  have hac : a * c = a := by rw [mul_assoc, hc.eq]
  have hπa : π a = 0 := by simp [a, hy]
  obtain ⟨u, hu⟩ := hreg a
  let p := c * u * a
  have hp : IsIdempotentElem p := by
    change (c * u * a) * (c * u * a) = c * u * a
    calc _ = c * u * ((a * c) * u * a) := by noncomm_ring
      _ = _ := by rw [hac, ← hu]
  have hpc : p * c = p := by rw [mul_assoc, hac]
  have hcp : c * p = p := by
    change c * (c * u * a) = c * u * a
    rw [← mul_assoc c (c * u) a, ← mul_assoc c c u, hc.eq]
  let d := c - p
  have hcd : c * d = d := by rw [mul_sub, hc.eq, hcp]
  have hdc : d * c = d := by rw [sub_mul, hc.eq, hpc]
  refine ⟨d, ?_, hcd, hdc, by simp [d, p, hπa], ?_⟩
  · change d * (c - p) = d
    rw [mul_sub, hdc, show d * p = 0 by rw [sub_mul, hcp, hp.eq, sub_self], sub_zero]
  · have hzero : (y - c) * d = 0 := by
      change (y - c) * (c - c * u * a) = 0
      calc
        _ = a - a * u * a := by dsimp only [a]; noncomm_ring
        _ = 0 := by rw [← hu, sub_self]
    rwa [sub_mul, hcd, sub_eq_zero] at hzero

private theorem projective_span_orthogonal {A : Type*} [Ring A] {ι : Type*} (d : ι → A)
    (hd : ∀ i, IsIdempotentElem (d i)) (horth : Pairwise fun i j => d i * d j = 0) :
    Module.Projective A (⨆ i, Ideal.span {d i} : Ideal A) := by
  classical
  let J (i : ι) : Ideal A := Ideal.span {d i}
  have hind : iSupIndep J := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero J).mpr (by
    intro s x hx hz j hj
    have orth (i : ι) (hi : i ∈ s) (h : i ≠ j) : x i * d j = 0 := by
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hx i hi)
      rw [← ha, mul_assoc, horth h, mul_zero]
    have hjfix : x j * d j = x j :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self (hd j)).mp (hx j hj)
    have hh := congrArg (· * d j) hz
    rw [Finset.sum_mul, zero_mul] at hh
    rwa [Finset.sum_eq_single j (fun i hi h => orth i hi h) (fun h => False.elim (h hj)), hjfix] at hh)
  have hproj (i : ι) : Module.Projective A (J i) := projective_span_singleton_of_isIdempotentElem (hd i)
  let E : (Π₀ i, J i) ≃ₗ[A] ↥(⨆ i, J i) :=
    (LinearEquiv.ofInjective _ hind.dfinsupp_lsum_injective).trans
      (LinearEquiv.ofEq _ _ (Submodule.iSup_eq_range_dfinsupp_lsum J).symm)
  exact Module.Projective.of_equiv E

/-- A projective ideal whose sum with the socle covers an ideal supplies its projectivity. -/
private theorem projective_of_le_sup_socle {A : Type*} [Ring A] (hreg : IsVonNeumannRegular A)
    {Q I : Ideal A} (hQI : Q ≤ I) (hI : I ≤ Q ⊔ Ring.socle A)
    (hQ : Module.Projective A Q) : Module.Projective A I := by
  let N := I ⊓ Ring.socle A
  have : IsSemisimpleModule A N :=
    IsSemisimpleModule.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective inf_le_right)
  let V : Submodule A N := Submodule.comap N.subtype Q
  obtain ⟨U, hU⟩ := exists_isCompl V
  let U' : Ideal A := U.map N.subtype
  have hUle : U' ≤ N := by
    rintro _ ⟨x, hx, rfl⟩
    exact x.property
  have hUss : IsSemisimpleModule A U' := IsSemisimpleModule.of_injective
    (Submodule.inclusion (hUle.trans inf_le_right)) (Submodule.inclusion_injective _)
  have hUproj : Module.Projective A U' :=
    RegularSocleHereditary.projective_of_isSemisimpleModule_ideal hreg U'
  have hdis : Disjoint Q U' := by
    apply Submodule.disjoint_def.mpr
    rintro _ hx ⟨z, hz, rfl⟩
    exact congrArg Subtype.val (Submodule.disjoint_def.mp hU.disjoint z hx hz)
  have hsup : Q ⊔ U' = I := by
    refine le_antisymm (sup_le hQI (hUle.trans inf_le_left)) ?_
    intro x hx
    obtain ⟨y, hy, z, hz, hEq⟩ := Submodule.mem_sup.mp (hI hx)
    have hzI : z ∈ I := by
      have hh : z = x - y := by rw [← hEq, add_comm y z, add_sub_cancel_right]
      rw [hh]
      exact I.sub_mem hx (hQI hy)
    let zN : N := ⟨z, hzI, hz⟩
    have hzVU : zN ∈ V ⊔ U := by rw [hU.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hzVU
    exact Submodule.mem_sup.mpr ⟨y + a, Q.add_mem hy ha, b, ⟨b, hb, rfl⟩,
      by rw [add_assoc, ← Submodule.coe_add, hab, hEq]⟩
  exact projective_of_sup_of_inf_eq_bot hsup hdis.eq_bot

theorem rightHereditary (hher : P_70.left R) (hfi : P_108.left R) : P_70.right R := by
  classical
  intro I
  have hreg : IsVonNeumannRegular R := T_100104_left.mp ⟨T_160 hfi, T_59 (T_58 hher)⟩
  let A := R ⧸ Ring.socle R
  let π : R →+* A := Ideal.Quotient.mk (Ring.socle R)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hS : P_12 A := stronglyRegular_quotient_socle hreg
    (fun e he => offDiagonal_mem_socle hher hfi hreg he)
  let : IsReduced A := hS.2
  let pull (J : Ideal Aᵐᵒᵖ) : Ideal R :=
    { carrier := {x | op (π x) ∈ J}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change op (π (x + y)) ∈ J
        exact (map_add π x y) ▸ J.add_mem hx hy
      smul_mem' := by
        intro r x hx
        change op (π (r * x)) ∈ J
        rw [map_mul]
        exact mul_mem_of_reduced_regular hS.1 J hx (π r) }
  let L : Ideal R := pull (Ideal.map π.op I)
  obtain ⟨B, c, hci, hco, hcsup⟩ := orthogonal_generators hreg hfi L (hher L)
  have hcl (i : B) : c i ∈ L :=
    hcsup ▸ Submodule.mem_iSup_of_mem i (Ideal.mem_span_singleton_self _)
  have hπop : Function.Surjective π.op := fun z => by
    obtain ⟨r, hr⟩ := hπ z.unop
    exact ⟨op r, congrArg op hr⟩
  have lift (i : B) : ∃ y : R, op y ∈ I ∧ π y = π (c i) := by
    obtain ⟨z, hz, heq⟩ := (Ideal.mem_map_iff_of_surjective π.op hπop).mp (hcl i)
    exact ⟨z.unop, hz, congrArg unop heq⟩
  choose y hyI hy using lift
  choose d hdi hcd hdc hπd hyd using fun i => shrink π hreg (hci i) (hy i)
  have hdI (i : B) : op (d i) ∈ I :=
    (congrArg op (hyd i)) ▸ I.mul_mem_left (op (d i)) (hyI i)
  have hdorth : Pairwise fun i j => op (d i) * op (d j) = 0 := by
    intro i j hij
    change op (d j * d i) = 0
    have hzero : d j * d i = 0 := by
      calc
        d j * d i = (d j * c j) * (c i * d i) := by rw [hdc, hcd]
        _ = d j * (c j * c i) * d i := by noncomm_ring
        _ = 0 := by rw [hco hij.symm, mul_zero, zero_mul]
    rw [hzero, op_zero]
  let Q : Ideal Rᵐᵒᵖ := ⨆ i, Ideal.span {op (d i)}
  have hQ : Module.Projective Rᵐᵒᵖ Q :=
    projective_span_orthogonal (fun i => op (d i)) (fun i => congrArg op (hdi i).eq) hdorth
  have hQI : Q ≤ I := iSup_le fun i => (Ideal.span_singleton_le_iff_mem _).mpr (hdI i)
  have hLQ : L ≤ pull (Ideal.map π.op Q) := by
    rw [← hcsup]
    apply iSup_le
    intro i
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change op (π (c i)) ∈ Ideal.map π.op Q
    rw [← hπd i]
    exact Ideal.mem_map_of_mem π.op (Submodule.mem_iSup_of_mem i (Ideal.mem_span_singleton_self _))
  apply projective_of_le_sup_socle (isVonNeumannRegular_op hreg) hQI _ hQ
  intro x hx
  have hxL : x.unop ∈ L := Ideal.mem_map_of_mem π.op hx
  obtain ⟨z, hz, heq⟩ := (Ideal.mem_map_iff_of_surjective π.op hπop).mp (hLQ hxL)
  have hs : x.unop - z.unop ∈ Ring.socle R := by
    apply (Ideal.Quotient.eq_zero_iff_mem (I := Ring.socle R)).mp
    change π (x.unop - z.unop) = 0
    rw [map_sub, sub_eq_zero]
    exact (congrArg unop heq).symm
  have hs' : x - z ∈ Ring.socle Rᵐᵒᵖ :=
    SimpleInjectiveRules.op_mem_socle_op (isSemiprime_of_isVonNeumannRegular hreg) hs
  exact Submodule.mem_sup.mpr ⟨z, hz, x - z, hs', by abel⟩

end HereditaryFI

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101809 : P_70.left R ∧ P_108.left R → P_70.right R :=
  fun ⟨hher, hfi⟩ => HereditaryFI.rightHereditary hher hfi

/-- The right hereditary and right FI-injective form. -/
theorem T_101809_mirror : P_70.right R ∧ P_108.right R → P_70.left R :=
  fun h => (P_70.left_iff_right_op R).mpr (T_101809 (R := Rᵐᵒᵖ) h)

end DartLean
