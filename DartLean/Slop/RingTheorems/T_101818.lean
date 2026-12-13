module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingTheorems.T_100725
public import DartLean.Slop.ChainConditions.GoldieAnnihilatorTransfer

/-!
# `T_101818` — mixed ACC and a right socle force locality and a nilpotent radical

Let `S` be a nonzero simple right ideal contained in every nonzero right ideal, supplied by
right uniformity and the nonzero right socle. Left multiplication acts on `S`; its kernel is the
right singular ideal, since every nonzero right ideal is essential and hence meets `S`. Mewborn–
Winton makes this kernel nilpotent under ACC on right annihilators (Chatters–Hajarnavis,
*Rings with Chain Conditions*, Theorem 1.6).

The image lies in the division ring `End_R(S)`. ACC on principal left ideals forces it to be
closed under inverses: for an inverse `e` of a nonzero image, the principal left ideals generated
by `eⁿ(s)` stabilize for `0 ≠ s ∈ S`; injectivity of evaluation at `s` then puts `e` in the
image. Thus nonzero images lift to units modulo a nilpotent ideal, so `R` is local. Finally,
`J(R)` equals that nilpotent kernel.
-/

@[expose] public section

namespace DartLean

open MulOpposite

private theorem t101818_exists_preimage_inv {R : Type*} [Ring R]
    {S : Ideal Rᵐᵒᵖ} [IsSimpleModule Rᵐᵒᵖ S] (hS0 : S ≠ ⊥)
    (hacc : P_88.left R) (ρ : R →+* Module.End Rᵐᵒᵖ S)
    (hact : ∀ (r : R) (s : S), unop ((ρ r) s).val = r * s.val.unop)
    (a : R) (ha : ρ a ≠ 0) :
  ∃ c : R, ρ c = (ρ a)⁻¹ := by
  classical
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
  let s' : S := ⟨s, hs⟩
  have heval : Function.Injective (fun f : Module.End Rᵐᵒᵖ S => f s') := by
    intro f g hfg
    by_contra hne
    have hfg0 : f - g ≠ 0 := sub_ne_zero.mpr hne
    have hinj : Function.Injective (f - g : S →ₗ[Rᵐᵒᵖ] S) :=
      LinearMap.injective_of_ne_zero hfg0
    have hz : (f - g) s' = 0 := by simp [hfg]
    have hsz : (f - g) s' = (f - g) 0 := by simpa using hz
    have hs'0 : s' = 0 := hinj hsz
    exact hs0 (congrArg Subtype.val hs'0)
  let e : Module.End Rᵐᵒᵖ S := (ρ a)⁻¹
  let v : ℕ → R := fun n => ((e ^ n) s').val.unop
  have hpow (n : ℕ) : ρ a * e ^ (n + 1) = e ^ n := by
    rw [pow_succ']
    simp [e, ha]
  have hv (n : ℕ) : v n = a * v (n + 1) := by
    have heq := congrArg (fun f : Module.End Rᵐᵒᵖ S => (f s').val.unop) (hpow n)
    simpa [v, hact, mul_apply_eq_comp] using heq.symm
  have hstep (n : ℕ) : Ideal.span {v n} ≤ Ideal.span {v (n + 1)} := by
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    rw [hv n]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  let C : ℕ →o {I : Ideal R // I.IsPrincipal} :=
    { toFun := fun n => ⟨Ideal.span {v n}, ⟨v n, by simp⟩⟩
      monotone' := fun n m hnm =>
        Subtype.mk_le_mk.mpr (monotone_nat_of_le_succ hstep hnm) }
  obtain ⟨N, hN⟩ := hacc.monotone_chain_condition C
  have hspan : Ideal.span {v (N + 1)} = Ideal.span {v N} :=
    (congrArg Subtype.val (hN (N + 1) (Nat.le_succ N))).symm
  have hvspan : v (N + 1) ∈ Ideal.span {v N} := by
    rw [← hspan]
    exact Ideal.subset_span rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hvspan
  have heq : (e ^ (N + 1)) s' = (ρ c * e ^ N) s' := by
    apply Subtype.ext
    apply unop_injective
    have hc' : v (N + 1) = c * v N := hc.symm
    simpa [v, hact, mul_apply_eq_comp] using hc'
  have hEnd : e ^ (N + 1) = ρ c * e ^ N := heval heq
  have hEnd' : e * e ^ N = ρ c * e ^ N := by
    simpa only [pow_succ'] using hEnd
  have heUnit : IsUnit e := by
    exact ⟨⟨e, ρ a, inv_mul_cancel₀ ha, mul_inv_cancel₀ ha⟩, rfl⟩
  have hpUnit : IsUnit (e ^ N) := heUnit.pow N
  have hp0 : e ^ N ≠ 0 := hpUnit.ne_zero
  have heq' : e = ρ c := hpUnit.mul_right_cancel hEnd'
  exact ⟨c, heq'.symm⟩

private theorem t101818_nilpotent_of_mem {R : Type*} [Ring R] {I : Ideal R}
    (hI : IsNilpotent I) {x : R} (hx : x ∈ I) : IsNilpotent x := by
  obtain ⟨n, hn⟩ := hI
  refine ⟨n, ?_⟩
  have hmem := Ideal.pow_mem_pow hx n
  simpa [hn] using hmem

private theorem t101818_conclude {R : Type*} [Ring R] [Nontrivial R]
    {S₀ : Ideal Rᵐᵒᵖ} [IsSimpleModule Rᵐᵒᵖ S₀] (hS0 : S₀ ≠ ⊥)
    (hS₀le : ∀ I : Ideal Rᵐᵒᵖ, I ≠ ⊥ → S₀ ≤ I)
    (h88 : P_88.left R) (h89 : P_89.right R) :
    P_23 R ∧ P_21 R := by
  have hSessential : IsEssential S₀ := by
    intro I hI
    have hle := hS₀le I hI
    rw [inf_eq_left.mpr hle]
    exact hS0
  have hstable : ∀ (r : R) (s : S₀), op (r * s.val.unop) ∈ S₀ := by
    intro r s
    let f : S₀ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
      { toFun := fun x => op (r * x.val.unop)
        map_add' := by intro x y; apply op_injective; simp [mul_add]
        map_smul' := by
          intro c x
          apply op_injective
          simp [smul_eq_mul, mul_assoc] }
    by_cases hf : f = 0
    · have hzero : f s = 0 := by rw [hf]; simp
      have : r * s.val.unop = 0 := by simpa [f] using congrArg unop hzero
      simp [this]
    · have hinj : Function.Injective f := LinearMap.injective_of_ne_zero hf
      let e : S₀ ≃ₗ[Rᵐᵒᵖ] LinearMap.range f := LinearEquiv.ofInjective f hinj
      have hrange : IsSimpleModule Rᵐᵒᵖ (LinearMap.range f) :=
        e.isSimpleModule_iff.mp (inferInstance : IsSimpleModule Rᵐᵒᵖ S₀)
      have hrange0 : (LinearMap.range f : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) ≠ ⊥ := by
        intro hbot
        apply hf
        ext x
        have hx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
        have : f x = 0 := by simpa [hbot] using hx
        exact this
      have hSle : S₀ ≤ LinearMap.range f := hS₀le (LinearMap.range f) hrange0
      let T : Submodule Rᵐᵒᵖ (LinearMap.range f) :=
        Submodule.comap (LinearMap.range f).subtype S₀
      have hT0 : T ≠ ⊥ := by
        obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
        let z' : LinearMap.range f := ⟨z, hSle hz⟩
        intro hbot
        have hzT : z' ∈ T := by
          change (LinearMap.range f).subtype z' ∈ S₀
          simpa [z'] using hz
        have : z' = 0 := by simpa [hbot] using hzT
        exact hz0 (congrArg Subtype.val this)
      have hTtop : T = ⊤ :=
        (hrange.toIsSimpleOrder.eq_bot_or_eq_top T).resolve_left hT0
      have hfmem : (⟨f s, ⟨s, rfl⟩⟩ : LinearMap.range f) ∈ T := by
        rw [hTtop]
        trivial
      have : (LinearMap.range f).subtype ⟨f s, ⟨s, rfl⟩⟩ ∈ S₀ := hfmem
      simpa [f] using this
  let act (r : R) : S₀ →ₗ[Rᵐᵒᵖ] S₀ :=
    { toFun := fun s => ⟨op (r * s.val.unop), hstable r s⟩
      map_add' := by
        intro s t
        apply Subtype.ext
        apply op_injective
        simp [mul_add]
      map_smul' := by
        intro c s
        apply Subtype.ext
        apply op_injective
        simp [smul_eq_mul, mul_assoc] }
  let ρ : R →+* Module.End Rᵐᵒᵖ S₀ :=
    { toFun := act
      map_one' := by
        ext s
        simp [act]
      map_mul' := by
        intro a b
        ext s
        simp [act, mul_apply_eq_comp, mul_assoc]
      map_zero' := by
        ext s
        simp [act]
      map_add' := by
        intro a b
        ext s
        simp [act, mul_add] }
  have hρact (r : R) (s : S₀) :
      unop ((ρ r) s).val = r * s.val.unop := by
    simp [ρ, act]
  let Z : Ideal R := GoldieAnnihilatorTransfer.rightSingularIdeal R
  have hZnil : IsNilpotent Z := GoldieAnnihilatorTransfer.rightSingularIdeal_nilpotent h89
  have hker : ∀ r : R, r ∈ RingHom.ker ρ ↔ r ∈ Z := by
    intro r
    rw [RingHom.mem_ker]
    constructor
    · intro hr
      have hrkill : ∀ s ∈ S₀, r * s.unop = 0 := by
        intro s hs
        have := congrArg (fun f : Module.End Rᵐᵒᵖ S₀ => f ⟨s, hs⟩) hr
        have hval : (ρ r) ⟨s, hs⟩ = 0 := by simpa using this
        have := congrArg unop (congrArg Subtype.val hval)
        simpa [hρact] using this
      apply TwoSidedIdeal.mem_unop_iff.mpr
      rw [mem_singularIdeal]
      apply IsEssential.mono (N := S₀) ?_ hSessential
      intro s hs
      rw [mem_leftAnnihilator_singleton]
      have := hrkill s hs
      simpa using congrArg op this
    · intro hr
      have hz : op r ∈ singularIdeal Rᵐᵒᵖ := TwoSidedIdeal.mem_unop_iff.mp hr
      have hess := mem_singularIdeal.mp hz
      have hmeet : S₀ ⊓ leftAnnihilator ({op r} : Set Rᵐᵒᵖ) ≠ ⊥ := by
        simpa [inf_comm] using hess S₀ hS0
      have hann : leftAnnihilator ({op r} : Set Rᵐᵒᵖ) ≠ ⊥ := by
        intro hbot
        apply hmeet
        rw [hbot, inf_bot_eq]
      have hSann := hS₀le (leftAnnihilator ({op r} : Set Rᵐᵒᵖ)) hann
      have hrkill : ∀ s ∈ S₀, r * s.unop = 0 := by
        intro s hs
        have hsann : s ∈ leftAnnihilator ({op r} : Set Rᵐᵒᵖ) := hSann hs
        have hmul := mem_leftAnnihilator_singleton.mp hsann
        have := congrArg unop hmul
        simpa using this
      apply RingHom.mem_ker.mpr
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      change op (r * s.val.unop) = 0
      exact congrArg op (hrkill s s.property)
  have hρnontrivial : (1 : Module.End Rᵐᵒᵖ S₀) ≠ 0 := by
    exact one_ne_zero
  have hunit_lift {a : R} (ha : ρ a ≠ 0) : IsUnit a := by
    obtain ⟨c, hc⟩ := t101818_exists_preimage_inv hS0 h88 ρ hρact a ha
    have hac : ρ (a * c) = 1 := by rw [map_mul, hc, mul_inv_cancel₀ ha]
    have hca : ρ (c * a) = 1 := by rw [map_mul, hc, inv_mul_cancel₀ ha]
    have hnilac : IsNilpotent (1 - a * c) :=
      t101818_nilpotent_of_mem hZnil (by
        apply (hker (1 - a * c)).mp
        apply RingHom.mem_ker.mpr
        simp [map_sub, map_one, hac])
    have hnilca : IsNilpotent (1 - c * a) :=
      t101818_nilpotent_of_mem hZnil (by
        apply (hker (1 - c * a)).mp
        apply RingHom.mem_ker.mpr
        simp [map_sub, map_one, hca])
    have huac : IsUnit (a * c) := by simpa only [sub_sub_cancel] using hnilac.isUnit_one_sub
    have huca : IsUnit (c * a) := by simpa only [sub_sub_cancel] using hnilca.isUnit_one_sub
    obtain ⟨u, hu⟩ := huac.exists_right_inv
    obtain ⟨v, hv⟩ := huca.exists_left_inv
    exact isUnit_iff_exists_and_exists.mpr
      ⟨⟨c * u, by rwa [← mul_assoc]⟩, ⟨v * c, by rwa [mul_assoc]⟩⟩
  have hlocal : IsLocalRing R :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => by
      by_cases ha : ρ a = 0
      · right
        apply hunit_lift
        intro hzero
        have h1 : (1 : Module.End Rᵐᵒᵖ S₀) = 0 := by
          calc
            1 = ρ (1 : R) := (map_one ρ).symm
            _ = ρ (a + (1 - a)) := by simp
            _ = ρ a + ρ (1 - a) := map_add ρ _ _
            _ = ρ (1 - a) := by rw [ha, zero_add]
            _ = 0 := hzero
        exact hρnontrivial h1
      · exact Or.inl (hunit_lift ha))
  have hJle : Ring.jacobson R ≤ Z := by
    intro x hxJ
    by_contra hxZ
    have hρx : ρ x ≠ 0 := by
      intro hzero
      exact hxZ ((hker x).mp (RingHom.mem_ker.mpr hzero))
    obtain ⟨c, hc⟩ := t101818_exists_preimage_inv hS0 h88 ρ hρact x hρx
    have hunit : IsUnit (1 + (-c) * x) :=
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hxJ) (-c)
    have hnil : IsNilpotent (1 + (-c) * x) :=
      t101818_nilpotent_of_mem hZnil (by
        apply (hker (1 + (-c) * x)).mp
        apply RingHom.mem_ker.mpr
        rw [map_add, map_mul, map_one]
        have hcomp : ρ c * ρ x = 1 := by
          rw [hc]
          exact inv_mul_cancel₀ hρx
        have hcancel : ρ (-c) * ρ x = -1 := by
          ext s
          apply unop_injective
          have hcxs : c * (x * s.val.unop) = s.val.unop := by
            have hcompS := congrArg
              (fun f : Module.End Rᵐᵒᵖ S₀ => (f s).val.unop) hcomp
            simpa [hρact, mul_apply_eq_comp] using hcompS
          calc
            (-c) * (x * s.val.unop) = -(c * (x * s.val.unop)) := by rw [neg_mul]
            _ = -s.val.unop := by rw [hcxs]
        calc
          1 + ρ (-c) * ρ x = 1 + (-1) := congrArg (fun z => 1 + z) hcancel
          _ = 0 := add_neg_cancel (1 : Module.End Rᵐᵒᵖ S₀))
    exact hnil.not_isUnit hunit
  have hZle : Z ≤ Ring.jacobson R :=
    CenterTopRegular.le_jacobson_of_forall_isNilpotent
      (fun x hx => t101818_nilpotent_of_mem hZnil hx)
  have hJ : Ring.jacobson R = Z := le_antisymm hJle hZle
  refine ⟨hlocal, ?_⟩
  change IsNilpotent (Ring.jacobson R)
  rw [hJ]
  exact hZnil

/-- **T_101818**: ACC on principal left ideals, ACC on right annihilators, right uniformity,
and nonzero right socle imply that the ring is local with nilpotent Jacobson radical. -/
@[dart_ring_theorem]
theorem T_101818 {R : Type*} [Ring R] :
    P_88.left R ∧ P_89.right R ∧ P_105.right R ∧ P_100.right R →
      P_23 R ∧ P_21 R := by
  rintro ⟨h88, h89, h105, h100⟩
  have hntRop : Nontrivial Rᵐᵒᵖ := h105.1
  obtain ⟨x, y, hxy⟩ := hntRop.exists_pair_ne
  have hntR : Nontrivial R :=
    ⟨⟨x.unop, y.unop, fun h => hxy (congrArg op h)⟩⟩
  obtain ⟨S₀, hS₀, hS₀le⟩ :=
    exists_isAtom_le_of_P_105_of_P_100 (R := Rᵐᵒᵖ) h105 h100
  have hS : IsSimpleModule Rᵐᵒᵖ S₀ := isSimpleModule_iff_isAtom.mpr hS₀
  exact @t101818_conclude R _ hntR S₀ hS hS₀.1 hS₀le h88 h89

end DartLean
