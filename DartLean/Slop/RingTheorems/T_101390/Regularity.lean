module

public import DartLean.Slop.Injectivity.HullSemisimpleRep
public import DartLean.Slop.RingTheorems.T_101310
public import DartLean.Slop.RingTheorems.T_101309
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.FPF.FPFNoetherianOre
public import DartLean.Slop.FPF.FPFOreHelpers
public import DartLean.Slop.ChainConditions.GoldieQuotientHelpers
public import DartLean.Slop.PI.PIRules
public import DartLean.Slop.Injectivity.InjectiveDirectlyFiniteStablyFinite

@[expose] public section

/-! # Regular elements of FPF Goldie rings of finite opposite uniform dimension

In the injective hull representation, the image of the ring is a right order in a semisimple ring.
On the right module killed by the left singular ideal, an essential extension of a kernel of
left multiplication must be trivial. Nilpotence then lets the kernels stabilize in the whole ring.
-/

namespace DartLean.FPFRegularity

open MulOpposite HullSemisimpleRep

universe u

variable {R : Type u} [Ring R]

abbrev LeftRegular (s : R) := ∀ x : R, x * s = 0 → x = 0

section Hull

variable {E : Type u} [AddCommGroup E] [Module R E] {ι : R →ₗ[R] E}
variable (hι : IsInjectiveHull ι)

theorem isUnit_rep_iff (h85 : P_85.left R) {s : R} :
    IsUnit (rep hι s) ↔ LeftRegular s := by
  let f := ext hι s
  constructor
  · intro hs x hx
    have hu : IsUnit (Ideal.Quotient.mk (QCNonIBN.singularIdeal R E) f) := hs.unop
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (I := QCNonIBN.singularIdeal R E)
      (↑(hu.unit⁻¹) : Module.End R E ⧸ QCNonIBN.singularIdeal R E)
    have hess : IsEssential (LinearMap.ker (g * f - 1)) := by
      change g * f - 1 ∈ QCNonIBN.singularIdeal R E
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hg]
      exact sub_eq_zero.mpr ((congrArg (fun z : Module.End R E ⧸ QCNonIBN.singularIdeal R E =>
        (↑(hu.unit⁻¹) : Module.End R E ⧸ QCNonIBN.singularIdeal R E) * z)
        hu.unit_spec.symm).trans hu.unit.inv_mul)
    have he : IsUnit (g * f) := by
      simpa using InjectiveStablyFinite.isUnit_one_add_of_isEssential_ker hι.injective_module hess
    have hgf : (g * f) (ι x) = (g * f) 0 := by
      simp [f, ext_apply, hx]
    exact hι.injective_map ((((Module.End.isUnit_iff _).mp he).1 hgf).trans (map_zero ι).symm)
  · intro hs
    have hfin := FPFDeltaStar.hasFiniteUniformDimension_of_isEssential h85
      hι.injective_map hι.essential_range
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot]
      by_contra h
      obtain ⟨y, ⟨⟨x, rfl⟩, hy⟩, hy0⟩ :=
        (Submodule.ne_bot_iff _).mp (hι.essential_range _ h)
      exact hy0 (by rw [hs x (hι.injective_map ((ext_apply hι s x).symm.trans
        ((LinearMap.mem_ker.mp hy).trans (map_zero ι).symm))), map_zero])
    have hs' : IsUnit f := by
      have hi : Module.Injective R (LinearMap.range f) :=
        injective_of_linearEquiv (LinearEquiv.ofInjective f hinj) hι.injective_module
      obtain ⟨C, hC⟩ := exists_isCompl_of_injective hi
      have ht := eq_top_of_isCompl_of_isEssential hC
        (GoldieQuotientHelpers.isEssential_range_of_injective hfin hinj)
      exact (Module.End.isUnit_iff _).mpr ⟨hinj, LinearMap.range_eq_top.mp ht⟩
    exact (hs'.map (Ideal.Quotient.mk _)).op

theorem rep_eq_zero_iff {r : R} :
    rep hι r = 0 ↔ r ∈ DartLean.singularIdeal R := by
  refine ⟨mem_singularIdeal_of_rep_eq_zero hι, fun hr => ?_⟩
  apply unop_injective
  change Ideal.Quotient.mk (QCNonIBN.singularIdeal R E) (ext hι r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change IsEssential (LinearMap.ker (ext hι r))
  have he : IsEssential (leftAnnihilator ({r} : Set R)) := mem_singularIdeal.mp hr
  refine QCNonIBN.mem_singularIdeal_of_comp hι.injective_map hι.essential_range
    (ρ := LinearMap.mulRight R r) (ext_apply hι r) ?_
  convert he using 1
  ext x
  exact LinearMap.mem_ker.trans mem_leftAnnihilator_singleton.symm

theorem rep_frac (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (q : (Module.End R E ⧸ QCNonIBN.singularIdeal R E)ᵐᵒᵖ) :
    ∃ a s : R, LeftRegular s ∧ q * rep hι s = rep hι a := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (unop q)
  let y := f (ι 1)
  let M := LinearMap.range ι ⊔ Submodule.span R {y}
  have hιM (x : R) : ι x ∈ M := Submodule.mem_sup_left ⟨x, rfl⟩
  have hyM : y ∈ M := Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  have : Module.Finite R M := by
    refine Module.Finite.iff_fg.mpr ((Submodule.FG.sup ?_ (Submodule.fg_span_singleton y)))
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := R) (M := R)).map ι
  let j := LinearMap.codRestrict M ι hιM
  have hj : Function.Injective j := fun _ _ h => hι.injective_map (congrArg Subtype.val h)
  have hjess : IsEssential (LinearMap.range j) := by
    have he := (isEssentialIn_top_iff.mpr hι.essential_range).inf_of_le (le_top : M ≤ ⊤)
    rw [inf_eq_right.mpr (le_sup_left : LinearMap.range ι ≤ M)] at he
    convert he.isEssential_comap_subtype using 1
    ext ⟨m, hm⟩
    simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.subtype_apply]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩,
      fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  obtain ⟨θ, hθ⟩ := FPFDeltaStar.faticoni h79 h85 hj hjess
  obtain ⟨g, hg⟩ := hι.injective_module.out M.subtype M.injective_subtype (ι ∘ₗ θ)
  let s := θ (j 1)
  let a := θ ⟨y, hyM⟩
  have hgs (x : R) : g (ι x) = ι (x * s) := by
    have h : j x = x • j 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    calc
      g (ι x) = ι (θ (j x)) := hg (j x)
      _ = ι (x * s) := by rw [h, map_smul, smul_eq_mul]
  have hs : LeftRegular s := fun x hx => hj (hθ (by
    have h : θ (j x) = x * s := hι.injective_map ((hg (j x)).symm.trans (hgs x))
    rw [h, hx, map_zero, map_zero]))
  refine ⟨a, s, hs, unop_injective ?_⟩
  change Ideal.Quotient.mk _ (ext hι s) * unop q = Ideal.Quotient.mk _ (ext hι a)
  rw [← hf]
  have hgs' : Ideal.Quotient.mk (QCNonIBN.singularIdeal R E) (ext hι s) =
      Ideal.Quotient.mk _ g := Ideal.Quotient.eq.mpr
    (QCNonIBN.mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range
      fun x => by rw [LinearMap.sub_apply, ext_apply, hgs, sub_self])
  rw [hgs', ← map_mul, Ideal.Quotient.eq]
  apply QCNonIBN.mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range
  intro x
  rw [LinearMap.sub_apply, sub_eq_zero]
  have hx : ι x = x • ι 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have hgy : g y = ι a := hg ⟨y, hyM⟩
  rw [mul_apply_eq_comp, ext_apply, hx, map_smul, map_smul, ← show y = f (ι 1) from rfl,
    hgy, ← map_smul, smul_eq_mul]

end Hull

section Order

variable {Q : Type*} [Ring Q] {φ : R →+* Q}

theorem leftRegular_mul {a b : R} (ha : LeftRegular a) (hb : LeftRegular b) :
    LeftRegular (a * b) := fun x hx => ha x (hb (x * a) (by rwa [mul_assoc]))

/-- An essential right ideal of the order contains a denominator. The condition on `I`
expresses essentiality after modding out the kernel of the representation. -/
theorem exists_mem_leftRegular [IsSemisimpleRing Qᵐᵒᵖ] (I : Ideal Rᵐᵒᵖ)
    (hfrac : ∀ q : Q, ∃ a s : R, LeftRegular s ∧ q * φ s = φ a)
    (hunit : ∀ s : R, LeftRegular s → IsUnit (φ s))
    (hore : ∀ a s : R, LeftRegular s →
      ∃ t b : R, LeftRegular t ∧ a * t = s * b)
    (hker : ∀ a : R, φ a = 0 → op a ∈ I)
    (hI : ∀ a : R, φ a ≠ 0 → ∃ b : R, op (a * b) ∈ I ∧ φ (a * b) ≠ 0) :
    ∃ s : R, op s ∈ I ∧ LeftRegular s := by
  let J : Ideal Qᵐᵒᵖ :=
    { carrier := {q | ∃ a : R, op a ∈ I ∧ ∃ s : R, LeftRegular s ∧ q.unop * φ s = φ a}
      zero_mem' := ⟨0, by simp, 1, fun x hx => by simpa using hx, by simp⟩
      add_mem' := by
        rintro q q' ⟨a, ha, s, hs, hq⟩ ⟨a', ha', s', hs', hq'⟩
        obtain ⟨t, b, ht, he⟩ := hore s' s hs
        refine ⟨a * b + a' * t, I.add_mem (I.mul_mem_left (op b) ha)
          (I.mul_mem_left (op t) ha'), s' * t, leftRegular_mul hs' ht, ?_⟩
        change (q.unop + q'.unop) * φ (s' * t) = φ (a * b + a' * t)
        rw [add_mul, map_add]
        congr 1
        · rw [he, map_mul, ← mul_assoc, hq, ← map_mul]
        · rw [map_mul, ← mul_assoc, hq', ← map_mul]
      smul_mem' := by
        rintro z q ⟨a, ha, s, hs, hq⟩
        obtain ⟨c, v, hv, hz⟩ := hfrac z.unop
        obtain ⟨t, b, ht, he⟩ := hore c s hs
        refine ⟨a * b, I.mul_mem_left (op b) ha, v * t, leftRegular_mul hv ht, ?_⟩
        change q.unop * z.unop * φ (v * t) = φ (a * b)
        rw [map_mul, mul_assoc, ← mul_assoc z.unop, hz, ← map_mul, he,
          map_mul, ← mul_assoc, hq, map_mul] }
  have htop : J = ⊤ := by
    obtain ⟨K, hK⟩ := exists_isCompl J
    by_contra hJ
    have hK0 : K ≠ ⊥ := fun h => hJ (by simpa [h] using hK.sup_eq_top)
    obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).mp hK0
    obtain ⟨a, s, hs, hq'⟩ := hfrac q.unop
    have ha : φ a ≠ 0 := fun h =>
      hq0 (unop_injective ((hunit s hs).mul_right_cancel (hq'.trans (h.trans (zero_mul _).symm))))
    have haK : op (φ a) ∈ K := hq' ▸ K.mul_mem_left (op (φ s)) hq
    obtain ⟨b, hbI, hb0⟩ := hI a ha
    have hbK : op (φ (a * b)) ∈ K := by
      rw [map_mul, op_mul]
      exact K.mul_mem_left _ haK
    have hbJ : op (φ (a * b)) ∈ J :=
      ⟨a * b, hbI, 1, fun x hx => by simpa using hx, by simp⟩
    exact hb0 (op_injective ((Submodule.disjoint_def.mp hK.disjoint) _ hbJ hbK))
  have h : (1 : Qᵐᵒᵖ) ∈ J := htop ▸ Submodule.mem_top
  obtain ⟨a, ha, s, hs, he⟩ := h
  exact ⟨s, by
    have hb : φ (s - a) = 0 := by simpa [map_sub, sub_eq_zero] using he
    simpa using I.add_mem (hker (s - a) hb) ha, hs⟩

end Order

open AnnihilatorTransfer

/-- The left annihilator of the left singular ideal, as a right submodule of `R`. -/
abbrev leftSingularAnnihilator (R : Type u) [Ring R] : Submodule Rᵐᵒᵖ Rᵐᵒᵖ :=
  killedBy (PIROre.opIdeal (DartLean.singularIdeal R).asIdeal)

private theorem exists_pow_stable (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (h89 : P_89.left R)
    (hdim : HasFiniteUniformDimension Rᵐᵒᵖ (leftSingularAnnihilator R)) (d : R) :
    ∃ n : ℕ, ∀ x : R, d ^ (n + 1) * x = 0 → d ^ n * x = 0 := by
  let Z := PIROre.opIdeal (DartLean.singularIdeal R).asIdeal
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  let φ := rep hι
  let := HullSemisimpleRep.isSemisimpleRing hι h85
  let B (k n : ℕ) : Submodule Rᵐᵒᵖ Rᵐᵒᵖ :=
    killedBy (Z ^ k) ⊓ LinearMap.ker (LinearMap.mulRight Rᵐᵒᵖ (op (d ^ n)))
  have hB (k n : ℕ) (x : R) : op x ∈ B k n ↔
      (∀ a ∈ Z ^ k, x * a.unop = 0) ∧ d ^ n * x = 0 := by
    constructor
    · intro h
      exact ⟨fun a ha => by simpa using congrArg unop (h.1 a ha),
        by simpa using congrArg unop h.2⟩
    · intro h
      exact ⟨fun a ha => unop_injective (by simpa using h.1 a ha),
        unop_injective (by simpa using h.2)⟩
  have hmono (k : ℕ) : Monotone (B k) := by
    intro m n hmn x hx
    obtain ⟨hxZ, hx0⟩ := (hB k m x.unop).mp (by simpa using hx)
    have h : d ^ n * x.unop = 0 := by
      rw [← Nat.sub_add_cancel hmn, pow_add, mul_assoc, hx0, mul_zero]
    simpa using (hB k n x.unop).mpr ⟨hxZ, h⟩
  let D := leftSingularAnnihilator R
  have hD (n : ℕ) : B 1 n ≤ D := by
    intro x hx a ha
    have hz := ((hB 1 n x.unop).mp (by simpa using hx)).1 a (by
      rwa [Submodule.pow_one])
    exact unop_injective (by simpa using hz)
  let C (n : ℕ) : Submodule Rᵐᵒᵖ D := (B 1 n).comap D.subtype
  obtain ⟨N, hN⟩ := T_101309Aux.exists_isEssentialIn_of_monotone hdim C
    (fun _ _ hmn => Submodule.comap_mono (hmono 1 hmn))
  have hbase : ∀ n, B 1 n ≤ B 1 N := by
    intro n
    by_cases hn : N ≤ n
    · intro x hx
      let I : Ideal Rᵐᵒᵖ := (B 1 N).comap (LinearMap.mulRight Rᵐᵒᵖ x)
      have hI (a : R) : op a ∈ I ↔ op (x.unop * a) ∈ B 1 N := by
        simp only [I, Submodule.mem_comap, LinearMap.mulRight_apply, op_mul, op_unop]
      have hker (a : R) (ha : φ a = 0) : op a ∈ I := by
        have haZ : op a ∈ Z ^ 1 := by
          rw [Submodule.pow_one]
          exact TwoSidedIdeal.mem_asIdeal.mpr ((rep_eq_zero_iff hι).mp ha)
        have hxa : x.unop * a = 0 := ((hB 1 n x.unop).mp (by simpa using hx)).1 (op a) haZ
        rw [hI, hxa, op_zero]
        exact (B 1 N).zero_mem
      have hex (a : R) (ha : φ a ≠ 0) :
          ∃ b : R, op (a * b) ∈ I ∧ φ (a * b) ≠ 0 := by
        by_cases ham : op a ∈ I
        · exact ⟨1, by simpa using ham, by simpa using ha⟩
        have ha0 : op (x.unop * a) ≠ 0 := fun h =>
          ham ((hI a).mpr (h ▸ (B 1 N).zero_mem))
        have haB : op (x.unop * a) ∈ B 1 n := by
          rw [op_mul, op_unop, ← smul_eq_mul]
          exact (B 1 n).smul_mem (op a) hx
        let xa : D := ⟨op (x.unop * a), hD n haB⟩
        have hxa : xa ∈ C n := haB
        have hxa0 : xa ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
        obtain ⟨b, hb, hb'⟩ := exists_smul_mem_of_isEssentialIn (hN n hn) hxa hxa0
        have hb0 : b • op (x.unop * a) ≠ 0 := fun h => hb (Subtype.ext h)
        have hbN : b • op (x.unop * a) ∈ B 1 N := hb'
        have he : b • op (x.unop * a) = op (x.unop * (a * b.unop)) := by
          apply unop_injective
          rw [smul_eq_mul, unop_mul, unop_op, unop_op, mul_assoc]
        rw [he] at hb0 hbN
        exact ⟨b.unop, (hI _).mpr hbN, fun hab => hb0 (by
          have haZ : op (a * b.unop) ∈ Z ^ 1 := by
            rw [Submodule.pow_one]
            exact TwoSidedIdeal.mem_asIdeal.mpr ((rep_eq_zero_iff hι).mp hab)
          have hxa : x.unop * (a * b.unop) = 0 :=
            ((hB 1 n x.unop).mp (by simpa using hx)).1 _ haZ
          rw [hxa, op_zero])⟩
      obtain ⟨s, hsI, hs⟩ := exists_mem_leftRegular (φ := φ) I (rep_frac hι h79 h85)
        (fun _ hs => (isUnit_rep_iff hι h85).mpr hs) (FPFOre.exists_mul_eq_mul h79 h85) hker hex
      have hs0 := ((hB 1 N _).mp ((hI s).mp hsI)).2
      have hxN : op x.unop ∈ B 1 N := (hB 1 N x.unop).mpr
        ⟨((hB 1 n x.unop).mp (by simpa using hx)).1,
          hs _ (by simpa [mul_assoc] using hs0)⟩
      simpa using hxN
    · exact hmono 1 (Nat.le_of_not_ge hn)
  have hstable : ∀ k : ℕ, ∃ m, ∀ n, B k n ≤ B k m := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, fun n x hx => ?_⟩
      have hp := ((hB 0 n x.unop).mp (by simpa using hx)).1 1 (by
        rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
      have he : x = 0 := unop_injective (by simpa using hp)
      rw [he]
      exact (B 0 0).zero_mem
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨N + m, fun n => ?_⟩
      by_cases hn : n ≤ N + m
      · exact hmono _ hn
      intro x hx
      obtain ⟨hxZ, hx0⟩ := (hB (k + 1) n x.unop).mp (by simpa using hx)
      have hkilled (a : Rᵐᵒᵖ) (ha : a ∈ Z ^ k) : d ^ N * x.unop * a.unop = 0 := by
        have hxa : op (x.unop * a.unop) ∈ B 1 n := by
          refine (hB 1 n _).mpr ⟨fun b hb => ?_, by rw [← mul_assoc, hx0, zero_mul]⟩
          rw [Submodule.pow_one] at hb
          rw [mul_assoc]
          exact hxZ (b * a) (by
            have hp : Z ^ (k + 1) = Z * Z ^ k := by
              rw [Nat.add_comm, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
            rw [hp]
            exact Ideal.mul_mem_mul hb ha)
        simpa only [mul_assoc] using ((hB 1 N _).mp (hbase n hxa)).2
      have hxn : op (d ^ N * x.unop) ∈ B k (n - N) := by
        refine (hB k (n - N) _).mpr ⟨hkilled, ?_⟩
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), hx0]
      have he := ((hB k m _).mp (hm _ hxn)).2
      have : op x.unop ∈ B (k + 1) (N + m) := (hB _ _ _).mpr
        ⟨hxZ, by rw [add_comm N m, pow_add, mul_assoc, he]⟩
      simpa using this
  obtain ⟨k, hk⟩ := isNilpotent_of_wellFoundedGT_leftAnnihilator
    (wellFoundedGT_leftAnnihilatorPoset h89) (I := (DartLean.singularIdeal R).asIdeal)
    (fun _ ha r => (DartLean.singularIdeal R).asIdeal.mul_mem_right r ha)
    (fun _ ha => mem_singularIdeal.mp ha)
  have hZ : Z ^ k = ⊥ := FPFNoeth.opIdeal_pow_eq_bot (by rwa [Ideal.zero_eq_bot] at hk)
  obtain ⟨n, hn⟩ := hstable k
  refine ⟨n, fun x hx => ((hB _ _ _).mp (hn _ ((hB _ _ _).mpr ⟨?_, hx⟩))).2⟩
  intro a ha
  rw [hZ, Submodule.mem_bot] at ha
  rw [ha, unop_zero, mul_zero]

/-- Finite right uniform dimension of the left annihilator of the singular ideal suffices
to make the one-sided Ore denominators regular. -/
theorem mem_nonZeroDivisors_of_finiteSingularAnnihilator
    (h79 : P_79.{u}.left R) (h86 : P_86.left R)
    (hdim : HasFiniteUniformDimension Rᵐᵒᵖ (leftSingularAnnihilator R))
    {s : R} (hs : LeftRegular s) : s ∈ nonZeroDivisors R := by
  refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy => ?_, hs⟩
  have h89 : P_89.left R := P_89_left_of_wellFoundedGT h86.2
  obtain ⟨n, hn⟩ := exists_pow_stable h79 h86.1 h89 hdim s
  obtain ⟨a, b, ha, hb⟩ := FPFOre.exists_mul_eq_mul h79 h86.1 y (s ^ n)
    (FPFOre.leftReg_pow hs n)
  have hb0 : s ^ (n + 1) * b = 0 := by
    rw [pow_succ', mul_assoc, ← hb, ← mul_assoc, hy, zero_mul]
  exact ha y (hb.trans (hn b hb0))

/-- Finite opposite uniform dimension makes the one-sided Ore denominators regular. -/
theorem mem_nonZeroDivisors (h79 : P_79.{u}.left R) (h86 : P_86.left R)
    (h85 : P_85.right R) {s : R} (hs : LeftRegular s) : s ∈ nonZeroDivisors R :=
  mem_nonZeroDivisors_of_finiteSingularAnnihilator h79 h86
    (PIRules.hasFiniteUniformDimension_of_injective _ (leftSingularAnnihilator R).injective_subtype h85) hs

end DartLean.FPFRegularity
