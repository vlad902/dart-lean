module

public import DartLean.Slop.RingTheorems.T_101483.OreHeredity
public import DartLean.Slop.Modules.ProjectiveQuotientTransfer
public import DartLean.Slop.Distributive.DistributivePiRegularHelpers
public import DartLean.Slop.Distributive.DistributiveCrossNoetherian
public import DartLean.Slop.ChainConditions.BassTheoremP
public import DartLean.Slop.RingTheorems.T_58
public import DartLean.Slop.RingTheorems.T_59
public import DartLean.Slop.Dimension.SemihereditaryRightFlat
public import DartLean.Slop.RingTheorems.T_101123
public import DartLean.Slop.RingTheorems.T_101006
public import DartLean.Slop.Duo.DuoINLocal
public import DartLean.Slop.Distributive.PIRDistributive

@[expose] public section

/-! # Right distributive left hereditary rings

A right distributive left hereditary ring is right hereditary.
Left heredity passes to Pierce stalks by idempotence of the kernel, and to
Brungs's right chain localizations of the domain stalks by extension of scalars.
Bass's lemma for nonzero projectives makes every nonzero right ideal of each
chain localization a principal power of its radical. A coordinate of an
opposite-side projective splitting isolates each maximal right ideal containing
a given nonzero element. This gives finite character and right Noetherianity
of the domain stalks. The finitely generated parts of a right ideal on central
idempotents are projective, and a splitting on the left supplies the coefficients
for a splitting of the right ideal into their direct sum.

The proof uses Brungs,
*Rings with a distributive lattice of right ideals* (1976), Theorem 1,
for the localizations. That theorem and Bergman and Dicks,
*Universal derivations and universal ring constructions* (1978), Theorem 5.3,
give inputs for the argument. The implication is a project proof.
-/

namespace DartLean
namespace T101483

open MulOpposite AbelianSAMax DistribPiReg

universe u
variable {R : Type u} [Ring R]

/-- Left heredity passes to every Pierce stalk. -/
theorem hereditary_pierce (m : Ideal (Subring.center R)) (h : P_70.left R) :
    P_70.left (R ⧸ pierceIdeal m) := by
  let π := Ideal.Quotient.mk (pierceIdeal m)
  apply ProjQuot.forall_projective_of_surjective π Ideal.Quotient.mk_surjective _ h
  intro a ha
  obtain ⟨e, heM, he, hae⟩ := Ideal.Quotient.eq_zero_iff_mem.mp ha
  exact Ideal.subset_span ⟨a, e, ha, mk_eq_zero_of_mem he heM, hae.symm⟩

/-- In a ring with central idempotents and principal idempotent left annihilators,
the Pierce stalks at maximal central ideals are domains. -/
theorem domain_pierce (m : Ideal (Subring.center R)) (hm : m.IsMaximal)
    (hab : P_40 R) (h72 : P_72.left R) : IsDomain (R ⧸ pierceIdeal m) := by
  let π := Ideal.Quotient.mk (pierceIdeal m)
  have h1 : (1 : R ⧸ pierceIdeal m) ≠ 0 := by
    intro h
    rw [← map_one π, Ideal.Quotient.eq_zero_iff_mem] at h
    obtain ⟨e, heM, _, heq⟩ := h
    rw [one_mul] at heq
    replace heq : e = 1 := Subtype.ext heq
    exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (heq ▸ heM))
  let : Nontrivial (R ⧸ pierceIdeal m) := ⟨1, 0, h1⟩
  let : NoZeroDivisors (R ⧸ pierceIdeal m) :=
    ⟨fun {x y} hxy => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      change π b * π a = 0 at hxy
      rw [← map_mul] at hxy
      obtain ⟨d, hd, hdm, hdba⟩ := exists_of_mk_eq_zero hm hxy
      obtain ⟨e, he, heAnn⟩ := P_72_left_iff_exists_isIdempotentElem.mp h72 a
      have hce (r : R) : r * e = e * r := (hab e he r).symm
      let eZ : Subring.center R := ⟨e, Subring.mem_center_iff.mpr hce⟩
      have heZ : IsIdempotentElem eZ := Subtype.ext he.eq
      have hAnn (z : R) : z * a = 0 ↔ z ∈ Ideal.span {e} := by
        rw [← heAnn, mem_leftAnnihilator_singleton]
      by_cases heM : eZ ∈ m
      · left
        have hba : (b * (d : R)) * a = 0 := by
          rw [mul_assoc, ← (Subring.mem_center_iff.mp d.property a), ← mul_assoc, hdba]
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp ((hAnn _).mp hba)
        have hproj := congrArg π hz
        change π (z * (eZ : R)) = π (b * (d : R)) at hproj
        rwa [map_mul, map_mul, mk_eq_zero_of_mem heZ heM, mul_zero,
          mk_eq_one_of_notMem hm.isPrime hd hdm, mul_one, eq_comm] at hproj
      · right
        have hproj := congrArg π ((hAnn e).mpr (Ideal.mem_span_singleton_self e))
        change π ((eZ : R) * a) = π 0 at hproj
        rwa [map_mul, mk_eq_one_of_notMem hm.isPrime heZ heM, one_mul, map_zero] at hproj⟩
  exact NoZeroDivisors.to_isDomain _

/-- Opposite heredity and distributivity already give projectivity for finitely
generated right ideals. -/
theorem semihereditary_right (hd : P_104.right R) (h70 : P_70.left R) : P_71.right R := by
  have h71 := T_58 h70
  exact P_71_right_of_P_71_left_of_P_87_right h71 (T_101123 ⟨hd, .inl (T_59 h71)⟩)

/-- A projective nonzero ideal contains an element outside its Jacobson radical multiple. -/
private theorem exists_notMem_radical_mul (I : Ideal R) (hI : I ≠ ⊥)
    [Module.Projective R I] : ∃ x ∈ I, x ∉ Ring.jacobson R * I := by
  let : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hI
  by_contra! h
  apply jacobson_smul_top_ne_top_of_projective (R := R) I
  have he :
      (Ring.jacobson R • (⊤ : Submodule R I)).map I.subtype = Ring.jacobson R * I := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    rfl
  apply (Submodule.map_injective_of_injective I.injective_subtype)
  rw [he, Submodule.map_top, Submodule.range_subtype]
  exact le_antisymm Ideal.mul_le_right h

/-- In a right chain domain the radical is principal on the right, provided left ideals are
projective. -/
theorem exists_radical_generator [IsDomain R] [IsLocalRing R] (hchain : P_76.right R)
    (hhered : P_70.left R) (hJ : Ring.jacobson R ≠ ⊥) :
    ∃ t : R, t ≠ 0 ∧ ¬ IsUnit t ∧
      Ring.jacobson Rᵐᵒᵖ = Ideal.span {op t} := by
  let J := Ring.jacobson R
  let : Module.Projective R J := hhered J
  obtain ⟨t, ht, hn⟩ := exists_notMem_radical_mul J hJ
  have ht0 : t ≠ 0 := fun ht0 => hn (ht0 ▸ (J * J).zero_mem)
  have htu : ¬ IsUnit t := TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp ht
  refine ⟨t, ht0, htu, le_antisymm (fun y hy => ?_) ?_⟩
  · have hyJ : y.unop ∈ J := TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hy
    rcases hchain (Ideal.span {y}) (Ideal.span {op t}) with h | h
    · exact h (Ideal.mem_span_singleton_self y)
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self (op t)))
      have htc : y.unop * c.unop = t := congrArg unop hc
      by_cases hcU : IsUnit c
      · obtain ⟨v, rfl⟩ := hcU
        exact Ideal.mem_span_singleton'.mpr ⟨↑v⁻¹, by rw [← hc, ← mul_assoc, Units.inv_mul, one_mul]⟩
      · exact False.elim (hn (htc ▸ Ideal.mul_mem_mul hyJ
          (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr
            (fun h => hcU (show IsUnit (op c.unop) from h.op)))))
  · exact (Ideal.span_singleton_le_iff_mem _).mpr
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr ht)

/-- Each nonzero right ideal of a left hereditary right chain domain is a
principal power of the radical. -/
theorem local_ideals [IsDomain R] [IsLocalRing R] (hchain : P_76.right R)
    (hhered : P_70.left R) (I : Ideal Rᵐᵒᵖ) :
    I = ⊥ ∨ ∃ n : ℕ, I = Ring.jacobson Rᵐᵒᵖ ^ n ∧ I.IsPrincipal := by
  classical
  let J := Ring.jacobson Rᵐᵒᵖ
  let : IsLocalRing Rᵐᵒᵖ := inferInstance
  by_cases hJ : Ring.jacobson R = ⊥
  · by_cases hI : I = ⊥
    · exact Or.inl hI
    · obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff _).mp hI
      have hxU : IsUnit x := by
        by_contra hn
        have hxj : x.unop ∈ Ring.jacobson R :=
          TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp
            (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hn)
        rw [hJ, Submodule.mem_bot] at hxj
        exact hx0 (unop_injective (hxj.trans unop_zero.symm))
      rw [I.eq_top_of_isUnit_mem hxI hxU]
      exact Or.inr ⟨0, by rw [Submodule.pow_zero, Ideal.one_eq_top], top_isPrincipal⟩
  obtain ⟨t, ht0, htu, ht⟩ := exists_radical_generator hchain hhered hJ
  have ht' : J = Ideal.span {op t} := ht
  let : (Ideal.span {op t} : Ideal Rᵐᵒᵖ).IsTwoSided := ht' ▸
    (inferInstance : J.IsTwoSided)
  have hpow (n : ℕ) : J ^ n = Ideal.span {(op t) ^ n} := by
    rw [ht', Ideal.span_singleton_pow]
  let P : Ideal R :=
    { carrier := {x | ∀ n : ℕ, op x ∈ J ^ n}
      zero_mem' := fun n => (J ^ n).zero_mem
      add_mem' := fun hx hy n => (J ^ n).add_mem (hx n) (hy n)
      smul_mem' := fun r x hx n => (J ^ n).mul_mem_right (op r) (hx n) }
  have hP : P = ⊥ := by
    by_contra hP'
    let : Module.Projective R P := hhered P
    obtain ⟨x, hx, hxn⟩ := exists_notMem_radical_mul P hP'
    have hxJ : op x ∈ J := by simpa only [Submodule.pow_one] using hx 1
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (ht' ▸ hxJ :
      op x ∈ Ideal.span {op t})
    have hyP : y.unop ∈ P := by
      intro n
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (hpow (n + 1) ▸ hx (n + 1))
      have hcancel : y = z * (op t) ^ n := by
        have htOp : op t ≠ 0 := by simpa using ht0
        apply mul_right_cancel₀ htOp
        rw [hy, mul_assoc, ← pow_succ, hz]
      rw [hpow n]
      exact Ideal.mem_span_singleton'.mpr ⟨z, hcancel.symm⟩
    have hx' : t * y.unop = x := congrArg unop hy
    exact hxn (hx' ▸ Ideal.mul_mem_mul
      (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr htu) hyP)
  by_cases hI : I = ⊥
  · exact Or.inl hI
  have hex : ∃ n : ℕ, ¬I ≤ J ^ (n + 1) := by
    obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff _).mp hI
    by_contra! h
    have hxP : x.unop ∈ P := by
      intro n
      cases n with
      | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
      | succ n => exact h n hxI
    rw [hP, Submodule.mem_bot] at hxP
    exact hx0 (unop_injective (hxP.trans unop_zero.symm))
  let n := Nat.find hex
  have hn : I ≤ J ^ n := by
    cases h : n with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
    | succ k => exact not_not.mp (Nat.find_min hex (by omega : k < Nat.find hex))
  obtain ⟨x, hxI, hxJ⟩ := IsConcreteLE.not_le_iff_exists.mp (Nat.find_spec hex)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hpow n ▸ hn hxI)
  have hcu : IsUnit c := by
    by_contra hncu
    apply hxJ
    change x ∈ J ^ (n + 1)
    rw [← hc, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hncu)
      (hpow n ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨c, rfl⟩ := hcu
  have hnI : (op t) ^ n ∈ I := by
    have he : (↑c⁻¹ : Rᵐᵒᵖ) * x = (op t) ^ n := by
      rw [← hc, ← mul_assoc, Units.inv_mul, one_mul]
    exact he ▸ I.mul_mem_left _ hxI
  have heq : I = Ideal.span {(op t) ^ n} :=
    le_antisymm ((hpow n) ▸ hn) ((Ideal.span_singleton_le_iff_mem _).mpr hnI)
  exact Or.inr ⟨n, heq.trans (hpow n).symm, ⟨⟨(op t) ^ n, heq⟩⟩⟩

section MaximalLocalization

open DistributiveNoetherianDuo OreLocalization nonZeroDivisors

variable {D : Type u} [Ring D] [IsDomain D] [OreSet D⁰]

/-- The ring of left fractions at a maximal left ideal inherits right heredity. -/
theorem hereditary_loc (hd : P_104.left D) (hh : P_70.right D)
    {M : Ideal D} (hM : M.IsMaximal) :
    P_70.right (loc (good_of_distrib hd hM)) := by
  let g := good_of_distrib hd hM
  let S : Submonoid Dᵐᵒᵖ :=
    { carrier := {x | x.unop ∉ M}
      one_mem' := g.one
      mul_mem' := fun hx hy => g.mul hy hx }
  let f := RingHom.op (ιA g)
  have hf : Function.Injective f := by
    intro x y h
    apply unop_injective
    exact ι_injective (congrArg Subtype.val (congrArg unop h))
  refine hereditary_of_right_fractions (f := f) hh hf S ?_ ?_ ?_
  · intro s
    exact isUnit_op.mpr (DistributiveCrossNoeth.isUnit_ιA g s.property)
  · intro b
    obtain ⟨s, a, hs, he⟩ := b.unop.property
    exact ⟨op a, ⟨op s, hs⟩, unop_injective (Subtype.ext he)⟩
  · intro s t
    obtain ⟨u, v, hu, he⟩ := g.ore s.val.unop t.val.unop t.property
    exact ⟨⟨op u, hu⟩, op v, unop_injective he⟩

/-- Nonzero left ideals of the maximal localizations are principal radical powers. -/
theorem local_ideals_loc (hd : P_104.left D) (hh : P_70.right D)
    {M : Ideal D} (hM : M.IsMaximal) (I : Ideal (loc (good_of_distrib hd hM))) :
    I = ⊥ ∨ ∃ n : ℕ, I = Ring.jacobson (loc (good_of_distrib hd hM)) ^ n ∧ I.IsPrincipal := by
  let g := good_of_distrib hd hM
  let : IsLocalRing (loc g) := DistributiveCrossNoeth.isLocalRing_loc hd g
  let : IsDomain (loc g) := inferInstance
  let V := loc g
  let : IsLocalRing Vᵐᵒᵖ := inferInstance
  let e := RingEquiv.opOp V
  let k : Ideal Vᵐᵒᵖᵐᵒᵖ := I.map e.toRingHom
  have hc : P_76.right Vᵐᵒᵖ := RingProperty.right_op_of_left V (loc_uniserial hd g)
  rcases local_ideals hc (hereditary_loc hd hh hM) k with hb | ⟨n, hn, hp⟩
  · left
    have he := congrArg (Ideal.map e.symm.toRingHom) hb
    simpa [k, Ideal.map_map] using he
  · right
    have he := congrArg (Ideal.map e.symm.toRingHom) hn
    have hJ : (Ring.jacobson Vᵐᵒᵖᵐᵒᵖ).map e.symm.toRingHom = Ring.jacobson V := by
      have h := Ideal.map_jacobson_of_bijective (f := e.symm.toRingHom)
        (I := (⊥ : Ideal Vᵐᵒᵖᵐᵒᵖ)) e.symm.bijective
      simpa [Ideal.jacobson_bot, Ideal.map_bot] using h
    let : ((Ring.jacobson Vᵐᵒᵖᵐᵒᵖ).map e.symm.toRingHom).IsTwoSided :=
      hJ ▸ Ring.instIsTwoSidedJacobson V
    rw [Ideal.map_pow_of_surjective _ e.symm.surjective, hJ] at he
    have he' : I = Ring.jacobson V ^ n := by simpa [k, Ideal.map_map] using he
    obtain ⟨⟨a, ha⟩⟩ := hp
    have ha' : k = Ideal.span {a} := ha
    have hI := congrArg (Ideal.map e.symm.toRingHom) ha'
    rw [Ideal.map_span, Set.image_singleton] at hI
    exact ⟨n, he', ⟨⟨e.symm a, by simpa [k, Ideal.map_map] using hI⟩⟩⟩

private theorem duo_loc (hd : P_104.left D) (hh : P_70.right D)
    {M : Ideal D} (hM : M.IsMaximal) : P_84.left (loc (good_of_distrib hd hM)) := by
  intro I
  rcases local_ideals_loc hd hh hM I with h | ⟨n, hn, _⟩
  · rw [h]; infer_instance
  · rw [hn]; infer_instance

/-- Left duo follows by checking principal left ideals in the maximal localizations. -/
theorem duo_of_domain (hd : P_104.left D) (hh : P_70.right D) : P_84.left D := by
  have hgen (a r : D) : ∃ s : D, a * r = s * a := by
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    obtain ⟨s, hs⟩ := DistributiveCrossNoeth.exists_eq_ι_of_forall hd
      (q := ι (a * r) * (ι a)⁻¹) fun M hM => by
        let g := good_of_distrib hd hM
        obtain ⟨W, hW⟩ := DuoIN.duoL (duo_loc hd hh hM) (ιA g a) (ιA g r)
        have hW' : ι a * ι r = (W : Qt D) * ι a := congrArg Subtype.val hW
        have he : ι (a * r) * (ι a)⁻¹ = W := by
          rw [map_mul, hW', mul_assoc, mul_inv_cancel₀ (ι_ne_zero ha), mul_one]
        rw [he]
        exact W.property
    exact ⟨s, ι_injective (by rw [map_mul ι s, ← hs, mul_assoc,
      inv_mul_cancel₀ (ι_ne_zero ha), mul_one])⟩
  intro I
  constructor
  intro a r ha
  obtain ⟨s, hs⟩ := hgen a r
  rw [hs]
  exact I.mul_mem_left s ha

private theorem mem_radical_loc_iff (hd : P_104.left D) {M : Ideal D} (hM : M.IsMaximal)
    (a : D) :
    ιA (good_of_distrib hd hM) a ∈ Ring.jacobson (loc (good_of_distrib hd hM)) ↔ a ∈ M := by
  let g := good_of_distrib hd hM
  let : IsLocalRing (loc g) := DistributiveCrossNoeth.isLocalRing_loc hd g
  rw [TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit]
  constructor
  · intro h
    by_contra hn
    exact h (DistributiveCrossNoeth.isUnit_ιA g hn)
  · exact fun h hu => DistributiveCrossNoeth.notMem_of_isUnit g hu h

/-- A nonzero element is contained in finitely many maximal left ideals.
A left-linear coordinate on the corresponding opposite ideal isolates each
maximal ideal in the set of maximal ideals containing that element. -/
theorem isolates_maximal_of_domain (hd : P_104.left D) (hh : P_70.right D)
    {a : D} (ha : a ≠ 0) {M : Ideal D} (hM : M.IsMaximal) :
    ∃ z : D, z ∉ M ∧ ∀ N : Ideal D, N.IsMaximal → a ∈ N → N ≠ M → z ∈ N := by
  classical
  let g := good_of_distrib hd hM
  let V := loc g
  let φ := ιA g
  let L := Ideal.span ({φ a} : Set V)
  let J := Ring.jacobson V
  have haV : φ a ≠ 0 := fun h => ha (ι_injective ((congrArg Subtype.val h).trans (map_zero ι).symm))
  have hL : L ≠ ⊥ := fun h => haV ((Submodule.mem_bot V).1 (h ▸ Ideal.mem_span_singleton_self _))
  obtain ⟨k, hk, -⟩ := (local_ideals_loc hd hh hM L).resolve_left hL
  change L = J ^ k at hk
  let : L.IsTwoSided := hk.symm ▸ (inferInstance : (J ^ k).IsTwoSided)
  have hn : φ a ∉ J * L := by
    intro hn
    obtain ⟨s, hs, he⟩ := Ideal.mem_mul_span_singleton.mp hn
    have hs1 : s = 1 := mul_right_cancel₀ haV (by simpa using he)
    exact (Ideal.ne_top_iff_one J).mp (Ring.jacobson_lt_top V).ne (hs1 ▸ hs)
  let K := L.comap φ
  let Ko := FPFSocle.opIdeal K (fun _ hz r => show φ (_ * r) ∈ L from
    by rw [map_mul]; exact L.mul_mem_right _ hz)
  let : Module.Projective Dᵐᵒᵖ Ko := hh Ko
  have hKa : op a ∈ Ko := Ideal.mem_span_singleton_self _
  let a' : Ko := ⟨op a, hKa⟩
  obtain ⟨s, hs⟩ := Module.projective_def.mp (hh Ko)
  let c (i : Ko) := (s a' i).unop
  have hrec : (a : D) = ∑ i ∈ (s a').support, i.val.unop * c i := by
    have he := congrArg (fun z : Ko => opAddEquiv.symm z.val) (hs a')
    symm
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_smul, id, map_sum, opAddEquiv_symm_apply, smul_eq_mul, unop_mul, unop_op, a', c] using he
  obtain ⟨i, hi, hci⟩ : ∃ i ∈ (s a').support, c i ∉ M := by
    by_contra! h
    apply hn
    rw [hrec, map_sum]
    apply Ideal.sum_mem
    intro i hi
    rw [map_mul]
    have hci : φ (c i) ∈ J := (mem_radical_loc_iff hd hM _).mpr (h i hi)
    have hleft : φ i.val.unop ∈ L := i.property
    rw [hk] at hleft ⊢
    rw [← Ideal.IsTwoSided.pow_succ]
    rw [Ideal.IsTwoSided.pow_add]
    simpa only [Submodule.pow_one] using Ideal.mul_mem_mul hleft hci
  refine ⟨c i, hci, fun N hN haN hNM => ?_⟩
  have hMN : ¬M ≤ N := by
    intro h
    exact hNM (hM.eq_of_le hN.ne_top h).symm
  obtain ⟨u, huM, huN⟩ := IsConcreteLE.not_le_iff_exists.mp hMN
  let e := u ^ k
  have hpN (n : ℕ) : u ^ n ∉ N := by
    induction n with
    | zero => simpa only [pow_zero] using (good_of_distrib hd hN).one
    | succ n ih =>
      rw [pow_succ]
      exact (good_of_distrib hd hN).mul ih huN
  have heN : e ∉ N := hpN k
  have heJ : φ e ∈ J ^ k := by
    change φ (u ^ k) ∈ J ^ k
    rw [map_pow]
    exact Ideal.pow_mem_pow (mem_radical_loc_iff hd hM u |>.mpr huM) k
  obtain ⟨r, hr⟩ := DuoIN.duoL (duo_of_domain hd hh) a e
  have hrK : r ∈ K := by
    change φ r ∈ L
    have hra : φ r * φ a ∈ J ^ k * L := by
      rw [← map_mul, ← hr, map_mul, hk]
      exact Ideal.mul_mem_mul (hk ▸ Ideal.mem_span_singleton_self (φ a)) heJ
    obtain ⟨z, hz, he⟩ := Ideal.mem_mul_span_singleton.mp hra
    have he' : z = φ r := mul_right_cancel₀ haV he
    exact he' ▸ (hk.symm ▸ hz)
  let r' : Ko := ⟨op r, hrK⟩
  let f := (Finsupp.lapply i).comp s
  have hre : op e • a' = op a • r' := Subtype.ext (congrArg op hr)
  have heq := congrArg (fun z : Ko => (f z).unop) hre
  change (f (op e • a')).unop = (f (op a • r')).unop at heq
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, unop_mul, unop_mul] at heq
  have hmem : c i * e ∈ N := heq.symm ▸ N.mul_mem_left _ haN
  exact (DuoDistributive.mem_or_mem_of_isMaximal hN
    (DistributiveQuasiDuo.P_96_left_of_P_104_left hd N hN) hmem).resolve_right heN

/-- Compactness of the maximal-ideal cover generated by the isolating coordinates. -/
theorem finite_maximal_of_domain (hd : P_104.left D) (hh : P_70.right D) {a : D} (ha : a ≠ 0) :
    Finite {M : Ideal D // M.IsMaximal ∧ a ∈ M} := by
  classical
  let X := {M : Ideal D // M.IsMaximal ∧ a ∈ M}
  have hx (M : X) := isolates_maximal_of_domain hd hh ha M.property.1
  choose c hc using hx
  let S := Set.range c ∪ {a}
  have hS : Ideal.span S = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    have haM : a ∈ M := hle (Ideal.subset_span (Or.inr rfl))
    exact (hc ⟨M, hM, haM⟩).1 (hle (Ideal.subset_span (Or.inl (Set.mem_range_self _))))
  obtain ⟨F, hF, h1⟩ := Submodule.mem_span_finite_of_mem_span
    (show (1 : D) ∈ Ideal.span S from hS ▸ Submodule.mem_top)
  have hcF (M : X) : c M ∈ F := by
    have hnon : ¬Ideal.span (F : Set D) ≤ M.val := by
      intro h
      exact (good_of_distrib hd M.property.1).one (h h1)
    obtain ⟨z, hzF, hzM⟩ : ∃ z ∈ F, z ∉ M.val := by
      by_contra! h
      exact hnon (Ideal.span_le.mpr h)
    rcases hF (Finset.mem_coe.mpr hzF) with ⟨N, rfl⟩ | hz
    · by_cases hNM : M.val = N.val
      · rwa [Subtype.ext hNM]
      · exact (hzM ((hc N).2 M.val M.property.1 M.property.2 hNM)).elim
    · exfalso
      exact hzM (Set.mem_singleton_iff.mp hz ▸ M.property.2)
  apply Finite.of_injective (fun M : X => (⟨c M, hcF M⟩ : F))
  intro M N h
  apply Subtype.ext
  by_contra hMN
  have he : c M = c N := congrArg Subtype.val h
  exact (hc N).1 (he ▸ (hc M).2 N.val N.property.1 N.property.2 (Ne.symm hMN))

private theorem mem_map_loc (I : Ideal D) {M : Ideal D} (g : Good M)
    (X : loc g) (hX : X ∈ I.map (ιA g)) :
    ∃ s x : D, s ∉ M ∧ x ∈ I ∧ ι s * (X : Qt D) = ι x := by
  let J : Ideal (loc g) :=
    { carrier := {X | ∃ s x : D, s ∉ M ∧ x ∈ I ∧ ι s * (X : Qt D) = ι x}
      zero_mem' := ⟨1, 0, g.one, I.zero_mem, by simp⟩
      add_mem' := by
        rintro X Y ⟨s, x, hs, hx, hsX⟩ ⟨t, y, ht, hy, htY⟩
        obtain ⟨u, v, hu, he⟩ := g.ore s t ht
        refine ⟨u * s, u * x + v * y, g.mul hu hs,
          I.add_mem (I.mul_mem_left u hx) (I.mul_mem_left v hy), ?_⟩
        change ι (u * s) * ((X : Qt D) + (Y : Qt D)) = _
        rw [mul_add, map_mul ι u s, mul_assoc, hsX, ← map_mul ι u s, he,
          map_mul ι v t, mul_assoc, htY, map_add, map_mul, map_mul]
      smul_mem' := by
        rintro Y X ⟨s, x, hs, hx, hsX⟩
        obtain ⟨t, y, ht, htY⟩ := Y.property
        obtain ⟨u, v, hu, he⟩ := g.ore y s hs
        refine ⟨u * t, v * x, g.mul hu ht, I.mul_mem_left v hx, ?_⟩
        change ι (u * t) * ((Y : Qt D) * (X : Qt D)) = _
        rw [map_mul ι u t, mul_assoc, ← mul_assoc (ι t), htY, ← mul_assoc,
          ← map_mul ι u y, he, map_mul ι v s, mul_assoc, hsX, map_mul] }
  refine (show I.map (ιA g) ≤ J from Ideal.map_le_iff_le_comap.mpr ?_) hX
  intro x hx
  exact ⟨1, x, g.one, hx, by simp⟩

/-- The maximal left localizations detect membership in any left ideal. -/
theorem mem_of_mem_maximal_loc (hd : P_104.left D) (I : Ideal D) (a : D)
    (h : ∀ (M : Ideal D) (hM : M.IsMaximal),
      ιA (good_of_distrib hd hM) a ∈ I.map (ιA (good_of_distrib hd hM))) :
    a ∈ I := by
  let K : Ideal D := Submodule.comap (LinearMap.mulRight D a) I
  by_contra hna
  have hK : K ≠ ⊤ := (Ideal.ne_top_iff_one K).mpr fun h =>
    hna (by
      change (1 : D) * a ∈ I at h
      simpa only [one_mul] using h)
  obtain ⟨M, hM, hKM⟩ := Ideal.exists_le_maximal _ hK
  let g := good_of_distrib hd hM
  obtain ⟨s, x, hs, hx, he⟩ := mem_map_loc I g _ (h M hM)
  have he' : s * a = x := ι_injective (by simpa only [map_mul, coe_ιA] using he)
  exact hs (hKM (show s * a ∈ I from he'.symm ▸ hx))

/-- A left distributive right hereditary domain is left Noetherian. -/
theorem noetherian_of_domain (hd : P_104.left D) (hh : P_70.right D) :
    IsNoetherianRing D := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]
    exact Submodule.fg_bot
  obtain ⟨a, haI, ha⟩ := (Submodule.ne_bot_iff _).mp hI
  let X := {M : Ideal D // M.IsMaximal ∧ a ∈ M}
  let : Finite X := finite_maximal_of_domain hd hh ha
  let : Fintype X := Fintype.ofFinite X
  have hgen (M : X) : ∃ b ∈ I,
      Ideal.map (ιA (good_of_distrib hd M.property.1)) I =
        Ideal.span {ιA (good_of_distrib hd M.property.1) b} := by
    let g := good_of_distrib hd M.property.1
    rcases local_ideals_loc hd hh M.property.1 (Ideal.map (ιA g) I) with h | ⟨k, hk, hpr⟩
    · exact ⟨0, I.zero_mem, by simpa only [map_zero, Ideal.span_singleton_zero] using h⟩
    · obtain ⟨⟨z, hz⟩⟩ := hpr
      change Ideal.map (ιA g) I = Ideal.span {z} at hz
      obtain ⟨s, b, hs, hb, he⟩ := mem_map_loc I g z (hz ▸ Ideal.mem_span_singleton_self z)
      have he' : ιA g s * z = ιA g b := Subtype.ext he
      have hspan : Ideal.span {z} = Ideal.span {ιA g b} := by
        obtain ⟨v, hv⟩ := DistributiveCrossNoeth.isUnit_ιA g hs
        apply le_antisymm
        · apply (Ideal.span_singleton_le_iff_mem _).mpr
          exact Ideal.mem_span_singleton'.mpr ⟨↑v⁻¹, by
            rw [← he', ← hv, ← mul_assoc, Units.inv_mul, one_mul]⟩
        · apply (Ideal.span_singleton_le_iff_mem _).mpr
          exact Ideal.mem_span_singleton'.mpr ⟨ιA g s, he'⟩
      exact ⟨b, hb, hz.trans hspan⟩
  choose b hbI hb using hgen
  let F : Finset D := insert a (Finset.univ.image b)
  let L : Ideal D := Ideal.span (F : Set D)
  have hLI : L ≤ I := by
    apply Ideal.span_le.mpr
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx
    · exact haI
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hx
    exact hbI M
  refine ⟨F, le_antisymm hLI ?_⟩
  intro x hx
  apply mem_of_mem_maximal_loc hd L x
  intro M hM
  let g := good_of_distrib hd hM
  by_cases haM : a ∈ M
  · let m : X := ⟨M, hM, haM⟩
    have hbL : b m ∈ L := Ideal.subset_span (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m))))
    apply (show Ideal.map (ιA g) I ≤ L.map (ιA g) from by
      rw [hb m]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hbL))
    exact Ideal.mem_map_of_mem _ hx
  · have haL : a ∈ L := Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    have ht : L.map (ιA g) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ haL) (DistributiveCrossNoeth.isUnit_ιA g haM)
    rw [ht]
    exact Submodule.mem_top

end MaximalLocalization

section PierceGluing

open scoped DirectSum

open DistributiveNoetherianDuo

local notation "Z" => Subring.center R
local notation "Q_" m => R ⧸ pierceIdeal m
local notation "π_" m => Ideal.Quotient.mk (pierceIdeal m)

private theorem abelian_of_right_distributive (hd : P_104.right R) : P_40 R :=
  (P_40.symmetric_iff R).mpr (P_40_of_distrib (R := Rᵐᵒᵖ) hd)

private theorem noetherian_and_duo_pierce (hd : P_104.right R) (hh : P_70.left R)
    {m : Ideal Z} (hm : m.IsMaximal) :
    IsNoetherianRing (Q_ m)ᵐᵒᵖ ∧ P_84.right (Q_ m) := by
  let : IsDomain (Q_ m) :=
    domain_pierce m hm (abelian_of_right_distributive hd) (T_59 (T_58 hh))
  have hdm := PIRDistributive.P_104_right_of_surjective (π_ m) Ideal.Quotient.mk_surjective hd
  have hhm := hereditary_pierce m hh
  have hhop := RingProperty.right_op_of_left (Q_ m) hhm
  let : OreLocalization.OreSet (nonZeroDivisors (Q_ m)ᵐᵒᵖ) :=
    (nonempty_oreSet_of_distrib hdm).some
  exact ⟨noetherian_of_domain hdm hhop, duo_of_domain hdm hhop⟩

/-- The original ring is right duo, since each Pierce stalk is. -/
theorem duo_right (hd : P_104.right R) (hh : P_70.left R) : P_84.right R := by
  apply P_84_right_of_exists
  intro a b
  have h := patch (fun e : Z => IsIdempotentElem e ∧ ∃ r, (b * a) * (e : R) = a * r)
    (fun _ h => h.1) ⟨IsIdempotentElem.zero, 0, by simp⟩
    (fun e d ⟨he, r, hr⟩ ⟨hd, s, hs⟩ => ⟨he.add_sub_mul hd, r + s - r * d, by
      push_cast
      rw [mul_sub, mul_add, mul_sub, mul_add, ← mul_assoc, ← mul_assoc, hr, hs]⟩) (fun m hm => by
        obtain ⟨r', hr'⟩ := DuoIN.duoL (noetherian_and_duo_pierce hd hh hm).2
          (op ((π_ m) a)) (op ((π_ m) b))
        obtain ⟨r, hrr⟩ := Ideal.Quotient.mk_surjective (unop r')
        have hrm : (π_ m) b * (π_ m) a = (π_ m) a * (π_ m) r := by
          rw [hrr]
          exact congrArg unop hr'
        have hz : (π_ m) (b * a - a * r) = 0 := by rw [map_sub, map_mul, map_mul, hrm, sub_self]
        obtain ⟨e, he, hem, heq⟩ := exists_of_mk_eq_zero hm hz
        refine ⟨e, ⟨he, r * e, ?_⟩, hem⟩
        rw [sub_mul, sub_eq_zero] at heq
        simpa only [mul_assoc] using heq)
  obtain ⟨-, r, hr⟩ := h
  exact ⟨r, by simpa using hr⟩

/-- Pierce stalks detect right ideal membership. -/
private theorem mem_of_pierce (I : Ideal Rᵐᵒᵖ) (a : R)
    (h : ∀ (m : Ideal Z), m.IsMaximal → op ((π_ m) a) ∈ I.map (RingHom.op (π_ m))) :
    op a ∈ I := by
  have hp := patch (fun e : Z => IsIdempotentElem e ∧ op (a * (e : R)) ∈ I)
    (fun _ h => h.1) ⟨IsIdempotentElem.zero, by simp⟩
    (fun e d ⟨he, ha⟩ ⟨hd, hb⟩ => ⟨he.add_sub_mul hd, by
      push_cast
      rw [mul_sub, mul_add, op_sub, op_add, ← mul_assoc]
      exact I.sub_mem (I.add_mem ha hb) (show op (a * (e : R) * (d : R)) ∈ I from
        by rw [op_mul]; exact I.mul_mem_left _ ha)⟩) (fun m hm => by
        have hsurj : Function.Surjective (RingHom.op (π_ m)) := fun z => by
          obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z.unop
          exact ⟨op x, congrArg op hx⟩
        obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp (h m hm)
        have hz : (π_ m) (a - b.unop) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact (congrArg unop hba).symm
        obtain ⟨e, he, hem, heq⟩ := exists_of_mk_eq_zero hm hz
        refine ⟨e, ⟨he, ?_⟩, hem⟩
        rw [sub_mul, sub_eq_zero] at heq
        rw [heq, op_mul, op_unop]
        exact I.mul_mem_left _ hb)
  simpa using hp.2

private theorem op_proj_surj (m : Ideal Z) : Function.Surjective (RingHom.op (π_ m)) := by
  intro z
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (unop z)
  exact ⟨op x, congrArg op hx⟩

/-- Distinct Pierce kernels can be separated by an idempotent of the centre. -/
private theorem exists_sep_idem {m n : Ideal Z} (hm : m.IsMaximal) (hn : n.IsMaximal)
    (hne : pierceIdeal m ≠ pierceIdeal n) :
    ∃ d : Z, IsIdempotentElem d ∧ d ∈ m ∧ d ∉ n := by
  by_contra! h
  apply hne
  apply le_antisymm
  · rintro x ⟨e, hem, he, hex⟩
    exact ⟨e, h e he hem, he, hex⟩
  · rintro x ⟨e, hen, he, hex⟩
    refine ⟨e, ?_, he, hex⟩
    by_contra hem
    have h1 : 1 - e ∈ m := by
      apply (hm.isPrime.mem_or_mem (show e * (1 - e) ∈ m from ?_)).resolve_left hem
      rw [mul_sub, mul_one, he.eq, sub_self]
      exact m.zero_mem
    have h2 := h (1 - e) he.one_sub h1
    exact hn.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using n.add_mem h2 hen))

noncomputable local instance {ι : Type u} : AddCommGroup (ι →₀ R) :=
  Finsupp.instAddCommGroup

/-- An element with nonzero germ is a unit on a punctured clopen neighborhood
of its Pierce point. The points omitted are exactly those with the same kernel. -/
private theorem punctured_unit (hd : P_104.right R) (hh : P_70.left R)
    {m : Ideal Z} (hm : m.IsMaximal) {a : R} (ha : (π_ m) a ≠ 0) :
    ∃ e : Z, IsIdempotentElem e ∧ e ∉ m ∧
      ∀ n : Ideal Z, n.IsMaximal → e ∉ n → pierceIdeal n ≠ pierceIdeal m → IsUnit ((π_ n) a) := by
  classical
  let v : Option (pierceIdeal m) → R
    | none => a
    | some x => x
  let L := Ideal.span (Set.range v)
  let vL (i : Option (pierceIdeal m)) : L := ⟨v i, Ideal.subset_span (Set.mem_range_self i)⟩
  let p := Finsupp.linearCombination R vL
  have hp : Function.Surjective p := by
    intro y
    have hy : (y : R) ∈ LinearMap.range (Finsupp.linearCombination R v) := by
      rw [Finsupp.range_linearCombination]
      exact y.property
    obtain ⟨c, hc⟩ := hy
    refine ⟨c, Subtype.ext ?_⟩
    have he : L.subtype.comp p = Finsupp.linearCombination R v := by
      apply Finsupp.lhom_ext
      intro i
      simp [p, vL]
    rw [← he] at hc
    exact hc
  let : Module.Projective R L := hh L
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p (LinearMap.id : L →ₗ[R] L) hp
  let f : L →ₗ[R] R := (Finsupp.lapply none).comp s
  let a' := vL none
  have hrec : (a : R) = ∑ i ∈ (s a').support, s a' i * v i := by
    have he := congrArg (fun g : L →ₗ[R] L => (g a' : R)) hs
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, p, Finsupp.linearCombination_apply,
      Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, vL, a', v] using he.symm
  have hf₀ : (π_ m) (f a') = 1 := by
    have he := congrArg (π_ m) hrec
    rw [map_sum] at he
    have hsum : (∑ i ∈ (s a').support, (π_ m) (s a' i * v i)) =
        (π_ m) (f a') * (π_ m) a := by
      rw [Finset.sum_eq_single none]
      · rw [map_mul]
        rfl
      · intro i _ hi
        cases i with
        | none => exact (hi rfl).elim
        | some x =>
          rw [map_mul, show (π_ m) (v (some x)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr x.property,
            mul_zero]
      · intro hn
        have hz : s a' none = 0 := Finsupp.notMem_support_iff.mp hn
        rw [hz, zero_mul, map_zero]
    rw [hsum] at he
    let : IsDomain (Q_ m) := domain_pierce m hm (abelian_of_right_distributive hd) (T_59 (T_58 hh))
    exact mul_right_cancel₀ ha (by simpa only [one_mul] using he.symm)
  have hzero : (π_ m) (f a' - 1) = 0 := by rw [map_sub, hf₀, map_one, sub_self]
  obtain ⟨e, he, hem, hkill⟩ := exists_of_mk_eq_zero hm hzero
  refine ⟨e, he, hem, fun n hn hen hne => ?_⟩
  have hfn : (π_ n) (f a') = 1 := by
    have h := congrArg (π_ n) hkill
    rwa [map_mul, mk_eq_one_of_notMem hn.isPrime he hen, mul_one, map_sub, map_one,
      map_zero, sub_eq_zero] at h
  obtain ⟨d, hd', hdm, hdn⟩ := exists_sep_idem hm hn (Ne.symm hne)
  have hdK : (d : R) ∈ pierceIdeal m := ⟨d, hdm, hd', by rw [← Subring.coe_mul, hd'.eq]⟩
  let d' := vL (some ⟨d, hdK⟩)
  have hs : a • d' = (d : R) • a' :=
    Subtype.ext ((Subring.mem_center_iff.mp d.property) a)
  have hf := congrArg f hs
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hf
  have hf' := congrArg (π_ n) hf
  rw [map_mul, map_mul, hfn, mk_eq_one_of_notMem hn.isPrime hd' hdn, mul_one] at hf'
  let : IsDomain (Q_ n) := domain_pierce n hn (abelian_of_right_distributive hd) (T_59 (T_58 hh))
  exact IsUnit.of_mul_eq_one _ hf'

private def cornerProjection (e : Z) : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
  LinearMap.mulRight _ (op (e : R))

private theorem cornerProjection_op (e : Z) (x : R) :
    cornerProjection e (op x) = op ((e : R) * x) := rfl

private theorem fg_neighborhood (hd : P_104.right R) (hh : P_70.left R)
    (I : Ideal Rᵐᵒᵖ) {a : R} (haI : op a ∈ I)
    {m : Ideal Z} (hm : m.IsMaximal) (ha : (π_ m) a ≠ 0) :
    ∃ e : Z, IsIdempotentElem e ∧ e ∉ m ∧ (Submodule.map (cornerProjection e) I).FG := by
  classical
  let f := RingHom.op (π_ m)
  let : IsNoetherianRing (Q_ m)ᵐᵒᵖ := (noetherian_and_duo_pierce hd hh hm).1
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian (I.map f) : (I.map f).FG)
  have hex (x : (F : Set (Q_ m)ᵐᵒᵖ)) : ∃ y : Rᵐᵒᵖ, y ∈ I ∧ f y = x := by
    apply (Ideal.mem_map_iff_of_surjective f (op_proj_surj m)).mp
    exact hF ▸ Ideal.subset_span x.property
  choose y hy using hex
  let J : Ideal Rᵐᵒᵖ := Ideal.span (insert (op a) (Set.range y))
  have haJ : op a ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have hJ : J ≤ I := by
    apply Ideal.span_le.mpr
    rintro z (rfl | ⟨x, rfl⟩)
    · exact haI
    · exact (hy x).1
  have hJfg : J.FG := Submodule.fg_span ((Set.finite_range y).insert _)
  have heq : J.map f = I.map f := by
    refine le_antisymm (Ideal.map_mono hJ) ?_
    rw [← hF]
    apply Ideal.span_le.mpr
    intro x hx
    let z : (F : Set (Q_ m)ᵐᵒᵖ) := ⟨x, hx⟩
    change (z : (Q_ m)ᵐᵒᵖ) ∈ J.map f
    rw [← (hy z).2]
    exact Ideal.mem_map_of_mem f (Ideal.subset_span (Set.mem_insert_of_mem
      _ (Set.mem_range_self z)))
  obtain ⟨e, he, hem, hp⟩ := punctured_unit hd hh hm ha
  let P : Ideal Rᵐᵒᵖ := Submodule.map (cornerProjection e) I
  let L : Ideal Rᵐᵒᵖ := Submodule.map (cornerProjection e) J
  suffices hPL : P ≤ L by
    refine ⟨e, he, hem, ?_⟩
    change P.FG
    rw [le_antisymm hPL (Submodule.map_mono hJ)]
    exact Submodule.FG.map (cornerProjection e) hJfg
  rintro x ⟨z, hzI, rfl⟩
  change op ((e : R) * z.unop) ∈ L
  apply mem_of_pierce
  intro n hn
  by_cases hen : e ∈ n
  · rw [map_mul, mk_eq_zero_of_mem he hen, zero_mul, op_zero]
    exact Ideal.zero_mem _
  let fn := RingHom.op (π_ n)
  have hzJ : fn z ∈ J.map fn := by
    by_cases hne : pierceIdeal n = pierceIdeal m
    · obtain ⟨w, hwJ, hw⟩ := (Ideal.mem_map_iff_of_surjective f (op_proj_surj m)).mp
        (heq.symm ▸ Ideal.mem_map_of_mem f hzI)
      apply (Ideal.mem_map_iff_of_surjective fn (op_proj_surj n)).mpr
      refine ⟨w, hwJ, ?_⟩
      apply unop_injective
      apply Ideal.Quotient.eq.mpr
      rw [hne]
      exact Ideal.Quotient.eq.mp (congrArg unop hw)
    · have hau : IsUnit (fn (op a)) := isUnit_op.mpr (hp n hn hen hne)
      rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem fn haJ) hau]
      exact Submodule.mem_top
  obtain ⟨w, hwJ, hw⟩ := (Ideal.mem_map_iff_of_surjective fn (op_proj_surj n)).mp hzJ
  refine (Ideal.mem_map_iff_of_surjective fn (op_proj_surj n)).mpr
    ⟨cornerProjection e w, Submodule.mem_map_of_mem hwJ, ?_⟩
  change fn (op ((e : R) * w.unop)) = _
  change op ((π_ n) ((e : R) * w.unop)) = _
  have heqN : (π_ n) w.unop = (π_ n) z.unop := congrArg unop hw
  rw [map_mul, heqN, ← map_mul]

/-- Left heredity splits the ideal of central idempotents on which a fixed
right ideal is finitely generated. Its coordinates give a splitting of the
right ideal into a direct sum of finitely generated projective pieces. -/
theorem hereditary_right (hd : P_104.right R) (hh : P_70.left R) :
    P_70.right R := by
  classical
  intro I
  let ι := {e : Z // IsIdempotentElem e ∧ (Submodule.map (cornerProjection e) I).FG}
  let e (i : ι) : R := i.val
  let K : Ideal R := Ideal.span (Set.range e)
  let v (i : ι) : K := ⟨e i, Ideal.subset_span (Set.mem_range_self i)⟩
  let p := Finsupp.linearCombination R v
  have hp : Function.Surjective p := by
    intro y
    have hy : (y : R) ∈ LinearMap.range (Finsupp.linearCombination R e) := by
      rw [Finsupp.range_linearCombination]
      exact y.property
    obtain ⟨c, hc⟩ := hy
    refine ⟨c, Subtype.ext ?_⟩
    have he : K.subtype.comp p = Finsupp.linearCombination R e := by
      apply Finsupp.lhom_ext
      intro i
      simp [p, v]
    rw [← he] at hc
    exact hc
  let : Module.Projective R K := hh K
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p (LinearMap.id : K →ₗ[R] K) hp
  let w (i : ι) := s (v i) i
  have hec (i : ι) (y : R) : y * e i = e i * y :=
    Subring.mem_center_iff.mp i.val.property y
  have hwe : ∀ i : ι, e i * w i = w i := by
    intro i
    have hv : e i • v i = v i := Subtype.ext (congrArg (fun z : Z => (z : R)) i.property.1.eq)
    have h := congrArg (fun x : K => s x i) hv
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, w] using h
  have hdw (d : Z) (hdK : (d : R) ∈ K) (i : ι) :
      (d : R) * w i = s ⟨d, hdK⟩ i * e i := by
    let d' : K := ⟨d, hdK⟩
    have hde : (d : R) • v i = e i • d' :=
      Subtype.ext ((Subring.mem_center_iff.mp d.property (e i)).symm)
    have h := congrArg (fun x : K => s x i) hde
    rw [s.map_smul, s.map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, ← hec] at h
    exact h
  have hfix (x : I) : ∃ d : Z, ∃ hdK : (d : R) ∈ K, (d : R) * x.val.unop = x.val.unop := by
    let C : Ideal Z := Ideal.comap (Subring.center R).subtype K
    let N : Ideal Z :=
      { carrier := {d | (d : R) * x.val.unop = 0}
        zero_mem' := zero_mul _
        add_mem' := fun ha hb => by change (_ + _) * _ = 0; rw [add_mul, ha, hb, zero_add]
        smul_mem' := fun c a ha => by
          change ((c : R) * (a : R)) * x.val.unop = 0
          rw [mul_assoc, ha, mul_zero] }
    have htop : C ⊔ N = ⊤ := by
      by_contra hnot
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hnot
      by_cases hx : (π_ m) x.val.unop = 0
      · obtain ⟨d, _, hdm, hdx⟩ := exists_of_mk_eq_zero hm hx
        apply hdm
        apply hle
        apply le_sup_right (a := C)
        change (d : R) * x.val.unop = 0
        rwa [← (Subring.mem_center_iff.mp d.property)]
      · obtain ⟨d, hd, hdm, hfg⟩ := fg_neighborhood hd hh I x.property hm hx
        exact hdm (hle ((show C ≤ C ⊔ N from le_sup_left) (show d ∈ C from
          Ideal.subset_span (Set.mem_range_self (⟨d, hd, hfg⟩ : ι)))))
    obtain ⟨d, hdC, t, htN, heq⟩ := Submodule.mem_sup.mp
      (htop ▸ Submodule.mem_top : (1 : Z) ∈ C ⊔ N)
    have hx := congrArg (fun c : Z => (c : R) * x.val.unop) heq
    change ((d : R) + (t : R)) * x.val.unop = 1 * x.val.unop at hx
    have ht : (t : R) * x.val.unop = 0 := htN
    rw [add_mul, ht, add_zero, one_mul] at hx
    exact ⟨d, hdC, hx⟩
  choose d hdK hdX using hfix
  let d' (x : I) : K := ⟨d x, hdK x⟩
  let P (i : ι) : Ideal Rᵐᵒᵖ := Submodule.map (cornerProjection i.val) I
  let : ∀ i : ι, Module.Projective Rᵐᵒᵖ (P i) :=
    fun i => semihereditary_right hd hh (P i) i.property.2
  let : Module.Projective Rᵐᵒᵖ (⨁ i : ι, P i) :=
    Module.Projective.directSum_iff.mpr inferInstance
  let : I.IsTwoSided := duo_right hd hh I
  let b (i : ι) : I →ₗ[Rᵐᵒᵖ] P i :=
    ((LinearMap.mulRight _ (op (w i))).comp I.subtype).codRestrict (P i) fun x => by
      have hmem : op (w i * x.val.unop) ∈ I := I.mul_mem_right (op (w i)) x.property
      exact ⟨_, hmem, by
        apply unop_injective
        change e i * (w i * x.val.unop) = w i * x.val.unop
        rw [← mul_assoc, hwe]⟩
  have hbx (x : I) (i : ι) :
      (b i x).val.unop = (s (d' x) i * e i) * x.val.unop := by
    change w i * x.val.unop = (s (d' x) i * e i) * x.val.unop
    rw [← hdw (d x) (hdK x)]
    calc w i * x.val.unop = w i * ((d x : R) * x.val.unop) := by rw [hdX]
      _ = ((d x : R) * w i) * x.val.unop := by
        rw [← mul_assoc, Subring.mem_center_iff.mp (d x).property]
  let F (x : I) := (s (d' x)).support
  have hz (x : I) (i : ι) (hi : i ∉ F x) : b i x = 0 := by
    apply Subtype.ext
    apply unop_injective
    rw [hbx, Finsupp.notMem_support_iff.mp hi, zero_mul, zero_mul]
    rfl
  let a (x : I) : ⨁ i : ι, P i := DFinsupp.mk (F x) (fun i => b i.val x)
  have ha (x : I) (i : ι) : a x i = b i x := by
    by_cases h : i ∈ F x
    · exact DFinsupp.mk_of_mem h
    · simp only [a, DFinsupp.mk_of_notMem h, hz x i h]
  let j : I →ₗ[Rᵐᵒᵖ] (⨁ i : ι, P i) :=
    { toFun := a
      map_add' := fun x y => by
        apply DFinsupp.ext
        intro i
        change a (x + y) i = a x i + a y i
        simp only [ha, map_add]
      map_smul' := fun c x => by
        apply DFinsupp.ext
        intro i
        change a (c • x) i = c • a x i
        simp only [ha, map_smul] }
  have hPI (i : ι) : P i ≤ I :=
    fun _ ⟨x, hx, he⟩ => he ▸ I.mul_mem_right _ hx
  let q := DirectSum.toModule Rᵐᵒᵖ ι I (fun i => Submodule.inclusion (hPI i))
  refine Module.Projective.of_split j q ?_
  apply LinearMap.ext
  intro x
  have hex : a x = ∑ i ∈ F x, DirectSum.of (fun i : ι => P i) i (b i x) := by
    apply DFinsupp.ext
    intro i
    by_cases hi : i ∈ F x
    · rw [ha, DFinsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i hi]
      · exact (DFinsupp.single_eq_same (β := fun i : ι => (P i : Type u)) (i := i) (b := b i x)).symm
      · intro k _ hk
        exact DFinsupp.single_eq_of_ne (Ne.symm hk)
    · rw [ha, hz _ _ hi, DFinsupp.finsetSum_apply]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      exact DFinsupp.single_eq_of_ne (fun he : i = k => hi (he.symm ▸ hk))
  change q (a x) = x
  apply Subtype.ext
  apply unop_injective
  rw [hex, map_sum]
  simp only [Submodule.coe_sum]
  have hq (i : ι) : q (DirectSum.of (fun i : ι => P i) i (b i x)) =
      Submodule.inclusion (hPI i) (b i x) :=
    DirectSum.toModule_lof Rᵐᵒᵖ i _
  simp only [hq, Submodule.inclusion_apply]
  change (opAddEquiv.symm : Rᵐᵒᵖ ≃+ R) (∑ i ∈ F x, (b i x).val) = x.val.unop
  simp only [map_sum, opAddEquiv_symm_apply, hbx]
  have hrec : ((d x : Z) : R) = ∑ i ∈ F x, s (d' x) i * e i := by
    have he := congrArg (fun g : K →ₗ[R] K => (g (d' x) : R)) hs
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, p, Finsupp.linearCombination_apply,
      Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, v, d', F] using he.symm
  rw [← Finset.sum_mul, ← hrec, hdX]

end PierceGluing

end T101483

/-- A right distributive left hereditary ring is right hereditary. -/
@[dart_ring_theorem]
theorem T_101483 {R : Type u} [Ring R] :
    P_104.right R ∧ P_70.left R → P_70.right R :=
  fun ⟨hd, hh⟩ => T101483.hereditary_right hd hh

/-- A left distributive right hereditary ring is left hereditary. -/
theorem T_101483_mirror {R : Type u} [Ring R] :
    P_104.left R ∧ P_70.right R → P_70.left R := fun ⟨hd, hh⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T_101483 (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R hd, hh⟩)

end DartLean
