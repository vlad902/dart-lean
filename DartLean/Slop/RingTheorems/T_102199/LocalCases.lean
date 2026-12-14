module

public import DartLean.RingProperties.P_80.Def
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.Injectivity.AbelianCSMinimalFactor
public import DartLean.Slop.Injectivity.LocalSimpleInjectiveSocle
public import DartLean.Slop.Injectivity.SimpleInjective
public import DartLean.Slop.NewMetaProperties.MP_100001
public import DartLean.Slop.PI.PIRegularSelfInjective
public import DartLean.Slop.QuasiFrobenius.PFRing
public import DartLean.Slop.QuasiFrobenius.QuasiFrobeniusSymmetry
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingTheorems.T_100588
public import DartLean.Slop.RingTheorems.T_100706
public import DartLean.Slop.RingTheorems.T_100907
public import DartLean.Slop.RingTheorems.T_101526
public import DartLean.Slop.RingTheorems.T_230
public import DartLean.Slop.RingTheorems.T_252
public import DartLean.Slop.RingTheorems.T_475
public import DartLean.Slop.RingTheorems.T_71
public import DartLean.Slop.RingTheorems.T_90
public import DartLean.Slop.Socle.SocleAtom
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # Reduction to the local proper commutator case -/

/-! ## Reduction to local central factors

In a semicommutative left self-injective ring with essential left socle, the local
idempotents are pairwise orthogonal and detect every nonzero element. A minimal
left ideal in a nonzero principal left ideal supplies such an idempotent via its
injective hull. Left self-injectivity then patches the right Baer extensions from
these corners.
-/

namespace DartLean.T102199

open MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem exists_localIdempotent_of_atom (hinj : Module.Injective R R)
    {S : Ideal R} (hS : IsAtom S) :
    ∃ e : R, IsLocalIdempotent e ∧ S ≤ Ideal.span {e} := by
  obtain ⟨E, hSE, -, ⟨E', hE'⟩, -⟩ := exists_isCompl_isEssentialIn_of_injective hinj S
  obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hE'
  exact ⟨e, isLocalIdempotent_of_isPrimitiveIdempotent (isSemipotentRing_of_injective hinj)
    (TauCeti.isPrimitiveIdempotent_of_isIndecomposableModule he
      (isIndecomposableModule_of_isEssentialIn_isSimpleModule
        (isSimpleModule_iff_isAtom.mpr hS) hSE)), hSE.le⟩

/-- Local right self-injectivity for semicommutative left self-injective rings
with essential left socle implies the same result without the locality hypothesis. -/
theorem rightSelfInjective_of_local
    (localCase : ∀ (A : Type u) [Ring A] [IsLocalRing A],
      P_32 A → P_80.left A → P_101.left A → P_80.right A)
    (hsc : P_32 R) (hinj : P_80.left R) (hsoc : P_101.left R) :
    P_80.right R := by
  let F := {e : R // IsLocalIdempotent e}
  have he (i : F) : IsIdempotentElem (i : R) := i.property.isIdempotentElem
  have hcomm (i : F) (x : R) : (i : R) * x = x * (i : R) :=
    T_180 hsc i (he i) x
  have hcent (i : F) : (i : R) ∈ Set.center R :=
    Semigroup.mem_center_iff.mpr fun x => (hcomm i x).symm
  have hloc (i : F) : IsLocalRing (he i).Corner :=
    (isLocalIdempotent_iff.mp i.property).2
  have horth : Pairwise fun i j : F => (i : R) * (j : R) = 0 := by
    have either (i j : F) : (i : R) * (j : R) = 0 ∨ (i : R) * (j : R) = i := by
      let _ : IsLocalRing (he i).Corner := hloc i
      let π := PIRegularSI.cproj (he i) (hcent i)
      exact (IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing ((he j).map π)).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    intro i j hij
    rcases either i j with h | h
    · exact h
    · rcases either j i with h' | h'
      · exact (i.property.ne_zero (h.symm.trans ((hcomm i j).trans h'))).elim
      · exact (hij (Subtype.ext (h.symm.trans ((hcomm i j).trans h')))).elim
  have hfaith (x : R) (hx : ∀ i : F, x * (i : R) = 0) : x = 0 := by
    by_contra hx0
    have hspan : Ideal.span ({x} : Set R) ≠ ⊥ :=
      mt Ideal.span_singleton_eq_bot.mp hx0
    obtain ⟨S, hS, hSle⟩ := SocleAtom.exists_isAtom_le_of_le_socle inf_le_left
      (hsoc _ hspan)
    obtain ⟨e, heloc, hSe⟩ := exists_localIdempotent_of_atom hinj hS
    obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.ne_bot
    have hse : s * e = s :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self heloc.isIdempotentElem).mp (hSe hs)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp (hSle hs)).2
    exact hs0 (by rw [← hse, ← hr, mul_assoc, hx ⟨e, heloc⟩, mul_zero])
  have hop (i : F) : IsIdempotentElem (op (i : R)) := by
    change op (i : R) * op (i : R) = op (i : R)
    rw [← op_mul, (he i).eq]
  have hopcent (i : F) : op (i : R) ∈ Set.center Rᵐᵒᵖ :=
    Semigroup.mem_center_iff.mpr fun x =>
      unop_injective (hcomm i x.unop)
  refine PIRegularSI.injective_of_central_family (w := fun i : F => op (i : R))
    hop hopcent ?_ ?_ ?_
  · intro x hx
    apply unop_injective
    exact hfaith x.unop fun i =>
      (hcomm i x.unop).symm.trans (congrArg unop (hx i))
  · intro c hc
    have hc' (i : F) : (i : R) * (c i).unop = (c i).unop :=
      (hcomm i (c i).unop).trans (congrArg unop (hc i))
    obtain ⟨m, hm⟩ := exists_mul_eq_of_orthogonal' (ι := F)
      (Module.Baer.of_injective hinj) (h := fun i => (i : R)) (fun _ _ hij => horth hij)
      hc'
    exact ⟨op m, fun i => unop_injective ((hcomm i m).symm.trans (hm i))⟩
  · intro i
    let _ : IsLocalRing (he i).Corner := hloc i
    have hC := localCase (he i).Corner (MP_7_P_32 (he i) hsc)
      (PIRegularSI.injective_corner (he i) (hcent i) hinj)
      (AbelianCSMinimalFactor.left_corner_of_MP_100001 MP_100001_P_101 (he i) (hcomm i) hsoc)
    exact P_80.well_defined (opCornerEquiv' (he i) (hop i)) hC

end DartLean.T102199

/-! ## Duality and duo properties in the local case

The essential socle in a nonzero local ring gives the left Kasch property.
With left self-injectivity this yields left duality and hence principal
injectivity on the right. Semicommutativity then gives the duo property on
each side.
-/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R] [IsLocalRing R]

private theorem socle_ne_bot (hsoc : P_101.left R) : Ring.socle R ≠ ⊥ := by
  simpa using hsoc ⊤ top_ne_bot

theorem simple_socle_of_local (hinj : P_80.left R) (hsoc : P_101.left R) :
    IsSimpleModule R (Ring.socle R) :=
  LocalSimpleInjectiveSocle.isSimpleModule_socle
    (P_107_left_of_P_80_left hinj) (socle_ne_bot hsoc)

/-- Every nonzero principal left ideal contains a fixed nonzero socle
element of a local left self-injective ring with essential socle. -/
theorem exists_socle_generator (hinj : P_80.left R) (hsoc : P_101.left R) :
    ∃ s ∈ Ring.socle R, s ≠ 0 ∧ ∀ t : R, t ≠ 0 → ∃ a : R, a * t = s := by
  have hS := isSimpleModule_iff_isAtom.mp (simple_socle_of_local hinj hsoc)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.ne_bot
  refine ⟨s, hs, hs0, fun t ht => ?_⟩
  let T : Ideal R := Ideal.span {t}
  have hT : T ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ht
  have hmeet := hsoc T hT
  have hST : Ring.socle R ⊓ T = Ring.socle R :=
    (hS.le_iff_eq hmeet).mp inf_le_left
  exact Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp (hST.symm ▸ hs)).2

theorem dual_duo_of_local (hsc : P_32 R) (hinj : P_80.left R) (hsoc : P_101.left R) :
    P_91.left R ∧ P_84.left R ∧ P_84.right R := by
  have hdual := T_230 ⟨T_252_mirror ⟨(inferInstance : IsLocalRing R), socle_ne_bot hsoc⟩,
    P_107_left_of_P_80_left hinj⟩
  exact ⟨hdual, T_100706 ⟨hsc, T_475 hdual⟩, T_100706_mirror ⟨hsc, T_90_mirror hinj⟩⟩

end DartLean.T102199

/-! ## Right self-injectivity from left linear compactness

The two annihilator identities used in Lam's finite Baer argument (15.3) follow from left
duality and left self-injectivity. Left linear compactness combines the resulting finite
extensions of a right ideal map into a single left multiplier.
-/

namespace DartLean.T102199

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- Left self-injectivity solves finitely satisfiable systems of cosets of right annihilators. -/
theorem exists_mul_sub_eq_zero_of_finitely_solvable (h80 : P_80.left R) {ι : Type u}
    (S : ι → Set R) (c : ι → R)
    (hfin : ∀ F : Finset ι, ∃ d : R, ∀ i ∈ F, ∀ b ∈ S i, b * (d - c i) = 0) :
    ∃ d : R, ∀ i, ∀ b ∈ S i, b * (d - c i) = 0 := by
  classical
  have : Module.Injective R R := h80
  let J := Σ i : ι, S i
  let a (j : J) : PUnit.{u + 1} →₀ R := Finsupp.single PUnit.unit j.2.val
  let m (j : J) : R := j.2.val * c j.1
  obtain ⟨y, hy⟩ := SerialInjectiveLC.exists_solution_of_injective a m (by
    intro F
    obtain ⟨d, hd⟩ := hfin (F.image Sigma.fst)
    refine ⟨fun _ => d, fun j hj => ?_⟩
    have he := hd j.1 (Finset.mem_image_of_mem _ hj) j.2.val j.2.property
    rw [mul_sub, sub_eq_zero] at he
    simpa [a, m, Finsupp.linearCombination_single, smul_eq_mul] using he)
  refine ⟨y PUnit.unit, fun i b hb => ?_⟩
  have he := hy ⟨i, ⟨b, hb⟩⟩
  simp only [a, m, Finsupp.linearCombination_single, smul_eq_mul] at he
  rw [mul_sub, he, sub_self]

/-- A left self-injective, left dual and left linearly compact ring is right self-injective. -/
theorem rightSelfInjective_of_leftLinearlyCompact (h80 : P_80.left R) (h91 : P_91.left R)
    (h170 : P_170.left R) : P_80.right R := by
  classical
  refine Module.Baer.injective fun (I : Ideal Rᵐᵒᵖ) (f : I →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) => ?_
  have hfinite (s : Finset I) : ∃ c : R, ∀ x ∈ s, (f x).unop = c * (x : Rᵐᵒᵖ).unop := by
    let x (i : Fin s.card) : I := s.equivFin.symm i
    let a (i : Fin s.card) : R := (x i : Rᵐᵒᵖ).unop
    let b (i : Fin s.card) : R := (f (x i)).unop
    have hcompat (t : Fin s.card → R) (ht : ∑ i, a i * t i = 0) : ∑ i, b i * t i = 0 := by
      have hz : (∑ i, op (t i) • x i) = 0 := by
        apply Subtype.ext
        apply unop_injective
        simpa [a, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] using ht
      have := congrArg (fun y : I => (f y).unop) hz
      simpa [b, map_sum, map_smul, smul_eq_mul] using this
    obtain ⟨c, hc⟩ := P19.exists_mul_eq_of_dual
      (fun L z hz => (h91 L).subset hz) (fun _ _ hz => exists_sum_of_leftAnn_le h80 hz) hcompat
    refine ⟨c, fun y hy => ?_⟩
    simpa [a, b, x] using hc (s.equivFin ⟨y, hy⟩)
  have hsingle (x : I) : ∃ c : R, (f x).unop = c * (x : Rᵐᵒᵖ).unop := by
    obtain ⟨c, hc⟩ := hfinite {x}
    exact ⟨c, hc x (Finset.mem_singleton_self x)⟩
  choose c hc using hsingle
  obtain ⟨d, hd⟩ := h170 I (fun x => leftAnnihilator {(x : Rᵐᵒᵖ).unop}) c (fun s => by
    obtain ⟨e, he⟩ := hfinite s
    exact ⟨e, fun x hx => mem_leftAnnihilator_singleton.mpr (by rw [sub_mul, ← he x hx, ← hc x,
      sub_self])⟩)
  refine ⟨LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op d), fun x hx => unop_injective ?_⟩
  have he := mem_leftAnnihilator_singleton.mp (hd ⟨x, hx⟩)
  rwa [sub_mul, ← hc, sub_eq_zero] at he

end DartLean.T102199

/-! ## Local duo rings with a unit commutator

Incomparable principal left ideals force both coefficients of any relation between their
generators to lie in the Jacobson radical. Comparing the right-multiplication coefficients on
the generators and their sums then forces those coefficients to be central modulo the radical.
A unit commutator rules this out. The resulting serial decomposition lets us apply the
existing linear-compactness and injectivity results.
-/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

private theorem leftCoeff (hduo : P_84.left R) (x r : R) : ∃ c : R, c * x = x * r := by
  let _ : (Ideal.span {x} : Ideal R).IsTwoSided := hduo _
  exact Ideal.mem_span_singleton'.mp
    (Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self x))

variable [IsLocalRing R]

private theorem firstCoeff_mem_jacobson {x y a b : R} (hxy : x ∉ Ideal.span {y})
    (h : a * x + b * y = 0) : a ∈ Ring.jacobson R := by
  refine IsLocalRing.mem_jacobson_of_not_isUnit fun ha => hxy ?_
  obtain ⟨v, hv⟩ := ha.exists_left_inv
  refine Ideal.mem_span_singleton'.mpr ⟨v * (-b), ?_⟩
  have hh : a * x = -(b * y) := eq_neg_of_add_eq_zero_left h
  calc
    v * (-b) * y = v * (-(b * y)) := by rw [mul_assoc, neg_mul]
    _ = x := by rw [← hh, ← mul_assoc, hv, one_mul]

private theorem commutator_mem_jacobson_of_leftCoeff (hduo : P_84.left R) {x y a r : R}
    (hxy : x ∉ Ideal.span {y}) (hyx : y ∉ Ideal.span {x}) (ha : a * x = x * r) (d : R) :
    d * a - a * d ∈ Ring.jacobson R := by
  rcases IsLocalRing.isUnit_or_mem_jacobson d with hd | hd
  · obtain ⟨b, hb⟩ := leftCoeff hduo y r
    obtain ⟨c, hc⟩ := leftCoeff hduo (x + y) r
    obtain ⟨e, he⟩ := leftCoeff hduo (d * x + y) r
    have h₁ : (a - c) * x + (b - c) * y = 0 := by
      rw [mul_add, add_mul, ← ha, ← hb] at hc
      calc
        _ = (a * x + b * y) - (c * x + c * y) := by rw [sub_mul, sub_mul]; abel
        _ = 0 := by rw [hc, sub_self]
    have h₂ : (d * a - e * d) * x + (b - e) * y = 0 := by
      rw [mul_add, add_mul, mul_assoc d, ← ha, ← hb] at he
      calc
        _ = (d * (a * x) + b * y) - (e * (d * x) + e * y) := by
          rw [sub_mul, sub_mul, mul_assoc d, mul_assoc e]; abel
        _ = 0 := by rw [he, sub_self]
    have hac := firstCoeff_mem_jacobson hxy h₁
    have hbc : b - c ∈ Ring.jacobson R :=
      firstCoeff_mem_jacobson hyx (by rw [add_comm]; exact h₁)
    have hde := firstCoeff_mem_jacobson hxy h₂
    have hbe : b - e ∈ Ring.jacobson R :=
      firstCoeff_mem_jacobson hyx (by rw [add_comm]; exact h₂)
    have hea : e - a ∈ Ring.jacobson R := by
      have hh := (Ring.jacobson R).sub_mem ((Ring.jacobson R).sub_mem hbc hbe) hac
      convert hh using 1
      abel
    convert (Ring.jacobson R).add_mem hde ((Ring.jacobson R).mul_mem_right d hea) using 1
    noncomm_ring
  · exact (Ring.jacobson R).sub_mem
      ((Ring.jacobson R).mul_mem_right a hd) ((Ring.jacobson R).mul_mem_left a hd)

/-- A unit commutator forces the left ideal lattice of a local left duo ring to be a chain. -/
theorem leftUniserial_of_isUnit_commutator (hduo : P_84.left R) {s t : R}
    (hunit : IsUnit (s * t - t * s)) : P_76.left R := by
  intro I J
  by_contra h
  push Not at h
  obtain ⟨x, hxI, hxJ⟩ := not_le_iff_exists_mem_notMem.mp h.1
  obtain ⟨y, hyJ, hyI⟩ := not_le_iff_exists_mem_notMem.mp h.2
  have hxy : x ∉ Ideal.span {y} :=
    fun hx => hxJ ((Ideal.span_singleton_le_iff_mem J).mpr hyJ hx)
  have hyx : y ∉ Ideal.span {x} :=
    fun hy => hyI ((Ideal.span_singleton_le_iff_mem I).mpr hxI hy)
  obtain ⟨a, ha⟩ := leftCoeff hduo x s
  obtain ⟨b, hb⟩ := leftCoeff hduo x t
  have hJ := commutator_mem_jacobson_of_leftCoeff hduo hxy hyx hb a
  have hab : (a * b - b * a) * x = x * (s * t - t * s) := by
    rw [sub_mul, mul_sub]
    have hab₁ : a * b * x = x * (s * t) := by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    have hab₂ : b * a * x = x * (t * s) := by rw [mul_assoc, ha, ← mul_assoc, hb, mul_assoc]
    rw [hab₁, hab₂]
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  obtain ⟨c, hc⟩ := leftCoeff hduo x v
  have hfix : ((a * b - b * a) * c) * x = x := by
    rw [mul_assoc, hc, ← mul_assoc, hab, mul_assoc, hv, mul_one]
  have hu := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson ((Ring.jacobson R).mul_mem_right c hJ)
  apply hxJ
  have hxzero : (1 - (a * b - b * a) * c) * x = 0 := by rw [sub_mul, one_mul, hfix, sub_self]
  have hx0 : x = 0 := hu.mul_right_eq_zero.mp hxzero
  exact hx0 ▸ J.zero_mem

/-- A left self-injective, left dual local left duo ring with a unit commutator is right
self-injective. -/
theorem rightSelfInjective_of_isUnit_commutator (hduo : P_84.left R) (hinj : P_80.left R)
    (hdual : P_91.left R) {s t : R} (hunit : IsUnit (s * t - t * s)) : P_80.right R := by
  have hleft := (T_71.mp (leftUniserial_of_isUnit_commutator hduo hunit)).2
  have hright := T_100871 ⟨hleft, T_90_mirror hinj⟩
  have hcompact := T_100588 ⟨hduo, T_100907_mirror ⟨hright, hinj⟩⟩
  have hserial : P_77.right R ∧ P_80.right R :=
    T_101526_right.mp ⟨hright, T_475 hdual, hcompact⟩
  exact hserial.2

end DartLean.T102199
