module

public import DartLean.Slop.FPF.FPFNoetherianPrimeInvertible
public import Mathlib.Algebra.Algebra.Operations
public import DartLean.Slop.PI.PISemiprimeNoetherian
public import DartLean.Slop.QuasiFrobenius.OsofskyPF
public import Mathlib.RingTheory.Finiteness.Projective
public import DartLean.Slop.Injectivity.FaithPage
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import DartLean.Slop.NCAdicCompletion.Op

/-! # Projectivity, heredity and FPF symmetry from one-sided FPF -/

@[expose] public section

universe u v w

/-! ## Projectivity of two-sided ideals from one-sided FPF

For a two-sided ideal I in a prime right Noetherian right FPF ring, let D be
its left dual in the Goldie quotient and S its left order. Right FPF gives
DI = R. The product ID is a finitely generated right ideal of S.
Clearing a left denominator of its finite generating set and applying right
FPF to the resulting right ideal of R gives 1 ∈ ID.
-/

namespace DartLean.FPFNoetherianPrime

open MulOpposite OreLocalization


variable {R : Type u} [Ring R] [OreSet (nonZeroDivisors R)]

local notation "Q" => OreLocalization (nonZeroDivisors R) R
local notation "ι" => (GoldieQuotient.ι : R →+* Q)

/-- Finite form of the trace identity for right ideals containing a regular element. -/
private theorem traceSum [IsNoetherianRing Rᵐᵒᵖ] (hfpf : P_79.{u}.right R)
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (J : Ideal Rᵐᵒᵖ) {c : R}
    (hcJ : op c ∈ J) (hc : c ∈ nonZeroDivisors R) :
    ∃ (n : ℕ) (p : Fin n → Q) (v : Fin n → J),
      (∀ i (y : J), p i * ι (y : Rᵐᵒᵖ).unop ∈ Set.range ι) ∧
        (∑ i, p i * ι (v i : Rᵐᵒᵖ).unop) = 1 := by
  have hfaith : FaithfulSMul Rᵐᵒᵖ J := ⟨fun {a b} h => by
    have e := congrArg (fun z : J => (z : Rᵐᵒᵖ).unop) (h ⟨op c, hcJ⟩)
    simp only [Submodule.coe_smul, smul_eq_mul, unop_mul, unop_op] at e
    exact unop_injective ((mem_nonZeroDivisors_iff.mp hc).1 _ (by rw [mul_sub, e, sub_self])
      |> sub_eq_zero.mp)⟩
  obtain ⟨n, f, hf⟩ := hfpf J inferInstance hfaith
  obtain ⟨v, hv⟩ := hf 1
  have hsum : (1 : Rᵐᵒᵖ) = ∑ k, f (Pi.single k (v k)) := by
    rw [← hv, ← map_sum]
    congr 1
    exact (Finset.univ_sum_single v).symm
  choose p hp using fun k => exists_mul_eq_of_linearMap hsemi J hcJ hc
    (f ∘ₗ LinearMap.single Rᵐᵒᵖ (fun _ => J) k)
  refine ⟨n, p, v, fun i y => ⟨_, (hp i y).symm⟩, ?_⟩
  have e := congrArg (fun z : Rᵐᵒᵖ => ι z.unop) hsum
  simp only [unop_one, map_one, Finset.unop_sum, map_sum] at e
  rw [e]
  exact Finset.sum_congr rfl fun i _ => hp i (v i)

private theorem exists_commonLeftDenominator (s : Finset Q) :
    ∃ c ∈ nonZeroDivisors R, ∀ q ∈ s, ι c * q ∈ Set.range ι := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Submonoid.one_mem _, by simp⟩
  | @insert q s _ ih =>
    obtain ⟨c, hc, hcs⟩ := ih
    obtain ⟨r, d, hd⟩ := GoldieQuotient.exists_mul_eq q
    obtain ⟨a, t, ha⟩ := OreLocalization.oreCondition c d
    refine ⟨(t : R) * c, Submonoid.mul_mem _ t.property hc, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · refine ⟨a * r, ?_⟩
      calc
        ι (a * r) = ι a * (ι (d : R) * x) := by rw [map_mul, hd]
        _ = ι ((t : R) * c) * x := by rw [← mul_assoc, ← map_mul, ha]
    · obtain ⟨u, hu⟩ := hcs x hx
      exact ⟨(t : R) * u, by rw [map_mul, map_mul, hu, mul_assoc]⟩

/-- The left dual of a right ideal in the quotient ring, as an additive subgroup. -/
def leftDual (I : Ideal Rᵐᵒᵖ) : AddSubgroup Q where
  carrier := {q | ∀ x : I, q * ι (x : Rᵐᵒᵖ).unop ∈ Set.range ι}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb x
    obtain ⟨r, hr⟩ := ha x
    obtain ⟨s, hs⟩ := hb x
    exact ⟨r + s, by rw [map_add, hr, hs, add_mul]⟩
  neg_mem' := by
    intro a ha x
    obtain ⟨r, hr⟩ := ha x
    exact ⟨-r, by rw [map_neg, hr, neg_mul]⟩

/-- The left order of a right ideal in the quotient ring. -/
private def leftOrder (I : Ideal Rᵐᵒᵖ) : Subring Q where
  carrier := {q | ∀ x : I, ∃ y : I, q * ι (x : Rᵐᵒᵖ).unop = ι (y : Rᵐᵒᵖ).unop}
  zero_mem' := fun _ => ⟨0, by simp⟩
  one_mem' := fun x => ⟨x, one_mul _⟩
  add_mem' := by
    intro a b ha hb x
    obtain ⟨r, hr⟩ := ha x
    obtain ⟨s, hs⟩ := hb x
    exact ⟨r + s, by rw [add_mul, hr, hs]; simp⟩
  neg_mem' := by
    intro a ha x
    obtain ⟨r, hr⟩ := ha x
    exact ⟨-r, by rw [neg_mul, hr]; simp⟩
  mul_mem' := by
    intro a b ha hb x
    obtain ⟨r, hr⟩ := hb x
    obtain ⟨s, hs⟩ := ha r
    exact ⟨s, by rw [mul_assoc, hr, hs]⟩

private theorem numerator_mem_order {I : Ideal Rᵐᵒᵖ} [I.IsTwoSided] (r : R) :
    ι r ∈ leftOrder I := by
  intro x
  exact ⟨⟨(x : Rᵐᵒᵖ) * op r, I.mul_mem_right _ x.property⟩, by
    simp only [unop_mul, unop_op, map_mul]⟩

private theorem dual_mul_order {I : Ideal Rᵐᵒᵖ} {q s : Q} (hq : q ∈ leftDual I)
    (hs : s ∈ leftOrder I) : q * s ∈ leftDual I := by
  intro x
  obtain ⟨y, hy⟩ := hs x
  rw [mul_assoc, hy]
  exact hq y

private theorem numerator_mul_dual (I : Ideal Rᵐᵒᵖ) (r : R) {q : Q} (hq : q ∈ leftDual I) :
    ι r * q ∈ leftDual I := by
  intro x
  obtain ⟨z, hz⟩ := hq x
  exact ⟨r * z, by rw [map_mul, hz, mul_assoc]⟩

private theorem ideal_mul_dual_mem_order {I : Ideal Rᵐᵒᵖ} (x : I) {q : Q} (hq : q ∈ leftDual I) :
    ι (x : Rᵐᵒᵖ).unop * q ∈ leftOrder I := by
  intro y
  obtain ⟨z, hz⟩ := hq y
  exact ⟨op z • x, by
    rw [mul_assoc, ← hz]
    simp only [SetLike.val_smul, smul_eq_mul, unop_mul, unop_op, map_mul]⟩


/-- The numerator image of a right ideal in the quotient ring. -/
noncomputable def numeratorIdeal (I : Ideal Rᵐᵒᵖ) : Submodule ℤ Q :=
  (I.toAddSubgroup.map
    ((RingHom.toAddMonoidHom ι).comp (opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom)).toIntSubmodule

private theorem numeratorIdeal_mem_iff {I : Ideal Rᵐᵒᵖ} {q : Q} :
    q ∈ numeratorIdeal I ↔ ∃ x : I, ι (x : Rᵐᵒᵖ).unop = q := by
  change (∃ y : Rᵐᵒᵖ, y ∈ I ∧ ι y.unop = q) ↔ _
  exact ⟨fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩, fun ⟨y, h⟩ => ⟨y, y.property, h⟩⟩

private theorem numerator_mem_numeratorIdeal {I : Ideal Rᵐᵒᵖ} (x : I) :
    ι (x : Rᵐᵒᵖ).unop ∈ numeratorIdeal I := numeratorIdeal_mem_iff.mpr ⟨x, rfl⟩

/-- The product of an ideal with its left dual contains one under right FPF. -/
theorem one_mem_numeratorIdeal_mul_leftDual_of_rightFPF [IsNoetherianRing Rᵐᵒᵖ]
    (hfpf : P_79.{u}.right R)
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (I : Ideal Rᵐᵒᵖ) [I.IsTwoSided] {c : R} (hcI : op c ∈ I)
    (hc : c ∈ nonZeroDivisors R) :
    (1 : Q) ∈ numeratorIdeal I * (leftDual I).toIntSubmodule := by
  classical
  let L := numeratorIdeal I
  let D := (leftDual I).toIntSubmodule
  let S := (leftOrder I).toAddSubgroup.toIntSubmodule
  let E := L * D
  obtain ⟨n, p, v, hp, htrace⟩ := traceSum hfpf hsemi I hcI hc
  have hpe (i) : p i ∈ D := hp i
  obtain ⟨generators, hg⟩ := (Module.Finite.fg_top (R := Rᵐᵒᵖ) (M := I))
  let e : generators × Fin n → Q := fun j => ι (((j.1 : generators) : I) : Rᵐᵒᵖ).unop * p j.2
  have he (j) : e j ∈ E :=
    Submodule.mul_mem_mul (numerator_mem_numeratorIdeal _) (hpe j.2)
  let F := Submodule.span ℤ (Set.range e)
  have hFE : F ≤ E := Submodule.span_le.mpr (Set.range_subset_iff.mpr he)
  have hES : E ≤ S := Submodule.mul_le.mpr fun l hl q hq => by
    obtain ⟨x, rfl⟩ := numeratorIdeal_mem_iff.mp hl
    exact ideal_mul_dual_mem_order x hq
  have hSE : S * E ≤ E := by
    rw [← mul_assoc]
    apply Submodule.smul_mono_left
    exact Submodule.mul_le.mpr fun s hs l hl => by
      obtain ⟨x, rfl⟩ := numeratorIdeal_mem_iff.mp hl
      obtain ⟨y, hy⟩ := (show s ∈ leftOrder I from hs) x
      exact numeratorIdeal_mem_iff.mpr ⟨y, hy.symm⟩
  have hEL : L ≤ E * L := by
    intro l hl
    rw [← mul_one l, ← htrace, Finset.mul_sum]
    apply Submodule.sum_mem
    intro i _
    rw [← mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hl (hpe i))
      (numerator_mem_numeratorIdeal (v i))
  have hFS : F * S = E := by
    apply le_antisymm
    · calc
        F * S ≤ E * S := Submodule.smul_mono_left hFE
        _ = L * (D * S) := mul_assoc _ _ _
        _ ≤ L * D := Submodule.smul_mono le_rfl (Submodule.mul_le.mpr fun _ hq _ hs =>
          dual_mul_order hq hs)
    · refine Submodule.mul_le.mpr fun l hl q hq => ?_
      obtain ⟨x, rfl⟩ := numeratorIdeal_mem_iff.mp hl
      have hx : x ∈ Submodule.span Rᵐᵒᵖ (generators : Set I) := hg ▸ Submodule.mem_top
      obtain ⟨f, hfx⟩ := Submodule.mem_span_finset'.mp hx
      rw [← hfx]
      simp only [Submodule.coe_sum, Finset.unop_sum, map_sum, Finset.sum_mul]
      apply Submodule.sum_mem
      intro a _
      simp only [SetLike.val_smul, smul_eq_mul, unop_mul, map_mul, mul_assoc]
      let t := ι (f a).unop * q
      have ht : t ∈ D := numerator_mul_dual I (f a).unop hq
      change ι ((a : I) : Rᵐᵒᵖ).unop * t ∈ F * S
      have hcomb : ι ((a : I) : Rᵐᵒᵖ).unop * t =
          ∑ i, e (a, i) * (ι (v i : Rᵐᵒᵖ).unop * t) := by
        simp only [e, ← mul_assoc]
        rw [← Finset.sum_mul]
        simp only [mul_assoc (ι ((a : I) : Rᵐᵒᵖ).unop)]
        rw [← Finset.mul_sum, htrace, mul_one]
      rw [hcomb]
      exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul
        (Submodule.subset_span ⟨(a, i), rfl⟩) (ideal_mul_dual_mem_order (v i) ht)
  obtain ⟨d, hd, hdclear⟩ := exists_commonLeftDenominator
    (Finset.univ.image e)
  have hFc : ∀ x ∈ F, ι d * x ∈ Set.range ι := by
    change F ≤ ((RingHom.range ι).toAddSubgroup.toIntSubmodule).comap
      (AddMonoidHom.mulLeft (ι d)).toIntLinearMap
    exact Submodule.span_le.mpr fun x ⟨i, hi⟩ => hi ▸ hdclear (e i) (Finset.mem_image.mpr ⟨i, by simp, rfl⟩)
  let X : Set R := {r | ∃ z ∈ E, ι r = ι d * z}
  have hER : ∀ z ∈ E, ∀ r : R, z * ι r ∈ E := by
    intro z hz r
    rw [← hFS] at hz ⊢
    exact Submodule.mul_induction_on hz
      (fun f hf s hs => by
        rw [mul_assoc]
        exact Submodule.mul_mem_mul hf ((leftOrder I).mul_mem hs (numerator_mem_order r)))
      (fun a b ha hb => by rw [add_mul]; exact (F * S).add_mem ha hb)
  let J := rightIdealOf X
    ⟨0, E.zero_mem, by simp⟩
    (fun a b ⟨ea, hea, ha⟩ ⟨eb, heb, hb⟩ => ⟨ea + eb, E.add_mem hea heb, by
      rw [map_add, ha, hb, mul_add]⟩)
    (fun a r ⟨ea, hea, ha⟩ => ⟨ea * ι r, hER ea hea r, by rw [map_mul, ha, mul_assoc]⟩)
  have hLc : ι c ∈ L := numerator_mem_numeratorIdeal (⟨op c, hcI⟩ : I)
  have hLcE : ι c ∈ E := by
    rw [← mul_one (ι c)]
    exact Submodule.mul_mem_mul hLc ((leftOrder I).one_mem |> fun h => by
      intro x
      exact ⟨(x : Rᵐᵒᵖ).unop, by simp⟩)
  have hdcJ : op (d * c) ∈ J := ⟨ι c, hLcE, by rw [unop_op, map_mul]⟩
  obtain ⟨m, p', v', hp', htrace'⟩ := traceSum hfpf hsemi J hdcJ (Submonoid.mul_mem _ hd hc)
  have hpc (i : Fin m) : p' i * ι d ∈ S := by
    have hpcF : ∀ f ∈ F, (p' i * ι d) * f ∈ S := by
      intro f hf
      obtain ⟨r, hr⟩ := hFc f hf
      have hrJ : op r ∈ J := ⟨f, hFE hf, hr⟩
      obtain ⟨a, ha⟩ := hp' i ⟨op r, hrJ⟩
      change ι a = p' i * ι r at ha
      rw [mul_assoc, ← hr, ← ha]
      exact numerator_mem_order a
    have hpcE : ∀ z ∈ E, (p' i * ι d) * z ∈ S := by
      intro z hz
      rw [← hFS] at hz
      exact Submodule.mul_induction_on hz
        (fun f hf s hs => by
          rw [← mul_assoc]
          exact (leftOrder I).mul_mem (hpcF f hf) hs)
        (fun a b ha hb => by rw [mul_add]; exact S.add_mem ha hb)
    intro x
    have hxl := hEL (numerator_mem_numeratorIdeal x)
    have hix : (p' i * ι d) * ι (x : Rᵐᵒᵖ).unop ∈ L := by
      exact Submodule.mul_induction_on hxl
        (fun f hf s hs => by
          rw [← mul_assoc]
          obtain ⟨y, rfl⟩ := numeratorIdeal_mem_iff.mp hs
          obtain ⟨z, hz⟩ := (show p' i * ι d * f ∈ leftOrder I from hpcE f hf) y
          exact numeratorIdeal_mem_iff.mpr ⟨z, hz.symm⟩)
        (fun a b ha hb => by rw [mul_add]; exact L.add_mem ha hb)
    obtain ⟨z, hz⟩ := numeratorIdeal_mem_iff.mp hix
    exact ⟨z, hz.symm⟩
  have hone : (1 : Q) ∈ E := by
    rw [← htrace']
    apply Submodule.sum_mem
    intro i _
    obtain ⟨z, hz, hi⟩ := (show (v' i : Rᵐᵒᵖ) ∈ J from (v' i).property)
    rw [hi, ← mul_assoc]
    exact hSE (Submodule.mul_mem_mul (hpc i) hz)
  exact hone

/-- The left-dual product criterion for right projectivity. -/
theorem rightProjective_of_one_mem_numeratorIdeal_mul_leftDual
    (I : Ideal Rᵐᵒᵖ) (hone : (1 : Q) ∈ numeratorIdeal I * (leftDual I).toIntSubmodule) :
    Module.Projective Rᵐᵒᵖ I := by
  classical
  let E := numeratorIdeal I * (leftDual I).toIntSubmodule
  let K : AddSubgroup Q :=
    { carrier := {z | ∃ s : I →ₗ[Rᵐᵒᵖ] (I →₀ Rᵐᵒᵖ),
        ∀ x : I, ι ((Finsupp.linearCombination Rᵐᵒᵖ (id : I → I) (s x) : I) : Rᵐᵒᵖ).unop =
          z * ι (x : Rᵐᵒᵖ).unop}
      zero_mem' := ⟨0, fun x => by simp⟩
      add_mem' := by
        rintro z₁ z₂ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
        exact ⟨s₁ + s₂, fun x => by simp [map_add, h₁, h₂, add_mul]⟩
      neg_mem' := by
        rintro z ⟨s, h⟩
        refine ⟨-s, fun x => ?_⟩
        simp only [LinearMap.neg_apply, map_neg, Submodule.coe_neg, unop_neg, neg_mul]
        exact congrArg Neg.neg (h x) }
  have hEK : E ≤ K.toIntSubmodule := Submodule.mul_le.mpr fun l hl q hq => by
    obtain ⟨b, rfl⟩ := numeratorIdeal_mem_iff.mp hl
    have hφ : ∀ x : I, ∃ r : R, ι r = q * ι (x : Rᵐᵒᵖ).unop :=
      show q ∈ leftDual I from hq
    let φ : I →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
      { toFun := fun x => op (hφ x).choose
        map_add' := fun x y => unop_injective (GoldieQuotient.ι_injective (by
          change ι (hφ (x + y)).choose = ι ((hφ x).choose + (hφ y).choose)
          rw [(hφ _).choose_spec, map_add, (hφ x).choose_spec, (hφ y).choose_spec]
          simp only [Submodule.coe_add, unop_add, map_add, mul_add]))
        map_smul' := fun r x => unop_injective (GoldieQuotient.ι_injective (by
          change ι (hφ (r • x)).choose = ι ((hφ x).choose * r.unop)
          rw [(hφ _).choose_spec, map_mul, (hφ x).choose_spec]
          simp only [SetLike.val_smul, smul_eq_mul, unop_mul, map_mul, mul_assoc])) }
    refine ⟨(Finsupp.lsingle b).comp φ, fun x => ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      Finsupp.linearCombination_single, id, SetLike.val_smul, smul_eq_mul, unop_mul, map_mul]
    change ι (b : Rᵐᵒᵖ).unop * ι (hφ x).choose = _
    rw [(hφ x).choose_spec, mul_assoc]
  obtain ⟨s, hs⟩ := hEK hone
  exact Module.projective_def.mpr ⟨s, fun x =>
    Subtype.ext (unop_injective (GoldieQuotient.ι_injective (by simpa using hs x)))⟩

/-- Right FPF makes every two-sided ideal containing a regular element projective on the right. -/
theorem rightProjective_of_rightFPF [IsNoetherianRing Rᵐᵒᵖ]
    (hfpf : P_79.{u}.right R)
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (I : Ideal Rᵐᵒᵖ) [I.IsTwoSided] {c : R} (hcI : op c ∈ I)
    (hc : c ∈ nonZeroDivisors R) : Module.Projective Rᵐᵒᵖ I :=
  rightProjective_of_one_mem_numeratorIdeal_mul_leftDual I
    (one_mem_numeratorIdeal_mul_leftDual_of_rightFPF hfpf hsemi I hcI hc)

/-- Numerator images turn opposite-side ideal products into products in the original order. -/
theorem numeratorIdeal_mul (I J : Ideal Rᵐᵒᵖ) :
    numeratorIdeal (I * J) = numeratorIdeal J * numeratorIdeal I := by
  apply le_antisymm
  · intro z hz
    obtain ⟨x, rfl⟩ := numeratorIdeal_mem_iff.mp hz
    exact Submodule.smul_induction_on x.property
      (fun r hr s hs => by
        rw [smul_eq_mul, unop_mul, map_mul]
        exact Submodule.mul_mem_mul (numerator_mem_numeratorIdeal ⟨s, hs⟩)
          (numerator_mem_numeratorIdeal ⟨r, hr⟩))
      (fun a b ha hb => by
        rw [unop_add, map_add]
        exact (numeratorIdeal J * numeratorIdeal I).add_mem ha hb)
  · refine Submodule.mul_le.mpr ?_
    rintro a ha b hb
    obtain ⟨x, rfl⟩ := numeratorIdeal_mem_iff.mp ha
    obtain ⟨y, rfl⟩ := numeratorIdeal_mem_iff.mp hb
    exact numeratorIdeal_mem_iff.mpr
      ⟨⟨(y : Rᵐᵒᵖ) * (x : Rᵐᵒᵖ), Ideal.mul_mem_mul y.property x.property⟩, by
        simp only [unop_mul, map_mul]⟩

/-- The separated adic filtration needed in the one-sided FPF argument.

The proof is driven by a regular element in an ideal and does not assume that
the ideal has a maximal or simple Artinian quotient. -/
theorem iInf_pow_eq_bot_of_rightFPF [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hfpf : P_79.{u}.right R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (I : Ideal Rᵐᵒᵖ) [I.IsTwoSided] (hItop : I ≠ ⊤) {c : R} (hcI : op c ∈ I)
    (hc : c ∈ nonZeroDivisors R) : (⨅ n : ℕ, I ^ n) = ⊥ := by
  classical
  let L := numeratorIdeal I
  let D := (leftDual I).toIntSubmodule
  let R₀ := (RingHom.range ι).toAddSubgroup.toIntSubmodule
  have base_mem (r : R) : ι r ∈ R₀ := ⟨r, rfl⟩
  have one_base : (1 : Q) ∈ R₀ := by simpa only [map_one] using base_mem 1
  have one_dual : (1 : Q) ∈ D := fun x => ⟨(x : Rᵐᵒᵖ).unop, by simp⟩
  have hD₀ : D * R₀ = D := by
    refine le_antisymm (Submodule.mul_le.mpr ?_) (fun d hd => ?_)
    · rintro d hd _ ⟨r, rfl⟩
      exact dual_mul_order hd (numerator_mem_order r)
    · simpa only [mul_one] using Submodule.mul_mem_mul hd one_base
  have h₀D : R₀ * D ≤ D := by
    refine Submodule.mul_le.mpr ?_
    rintro _ ⟨r, rfl⟩ _ hq
    exact numerator_mul_dual I r hq
  have h₀L : R₀ * L = L := by
    refine le_antisymm (Submodule.mul_le.mpr ?_) (fun a ha => ?_)
    · rintro _ ⟨r, rfl⟩ _ hx
      obtain ⟨x, rfl⟩ := numeratorIdeal_mem_iff.mp hx
      obtain ⟨y, hy⟩ := (numerator_mem_order r : ι r ∈ leftOrder I) x
      exact numeratorIdeal_mem_iff.mpr ⟨y, hy.symm⟩
    · simpa only [one_mul] using Submodule.mul_mem_mul one_base ha
  have hDL : D * L = R₀ := by
    obtain ⟨n, p, v, hp, hs⟩ := traceSum hfpf (Goldie.semiprime_of_prime hprime) I hcI hc
    refine le_antisymm (Submodule.mul_le.mpr ?_) ?_
    · intro d hd x hx
      obtain ⟨y, rfl⟩ := numeratorIdeal_mem_iff.mp hx
      exact (show d ∈ leftDual I from hd) y
    · rintro _ ⟨r, rfl⟩
      rw [← mul_one (ι r), ← hs, Finset.mul_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [← mul_assoc]
        exact Submodule.mul_mem_mul (numerator_mul_dual I r (hp i))
          (numerator_mem_numeratorIdeal (v i))
  have hneq : D ≠ R₀ := by
    intro h
    have hL : L = R₀ := by rw [h, h₀L] at hDL; exact hDL
    have hon : (1 : Q) ∈ L := hL ▸ one_base
    obtain ⟨x, hx⟩ := numeratorIdeal_mem_iff.mp hon
    have ex : (x : Rᵐᵒᵖ) = 1 := unop_injective (GoldieQuotient.ι_injective (by
      rwa [unop_one, map_one]))
    exact hItop ((Ideal.eq_top_iff_one I).mpr (ex ▸ x.property))
  have h₀Lpow (n : ℕ) : R₀ * L ^ (n + 1) = L ^ (n + 1) := by
    induction n with
    | zero => simpa only [zero_add, Submodule.pow_one] using h₀L
    | succ n ih => rw [L.pow_succ, ← mul_assoc, ih, ← L.pow_succ]
  have h₀Dpow (n : ℕ) : R₀ * D ^ (n + 1) ≤ D ^ (n + 1) := by
    induction n with
    | zero => simpa only [zero_add, Submodule.pow_one] using h₀D
    | succ n ih =>
      rw [D.pow_succ, ← mul_assoc]
      exact Submodule.smul_mono_left ih
  have hcancel (n : ℕ) : D ^ (n + 1) * L ^ (n + 1) = R₀ := by
    induction n with
    | zero => simpa only [zero_add, Submodule.pow_one] using hDL
    | succ n ih =>
      rw [D.pow_succ, L.pow_succ' (Nat.succ_ne_zero n), mul_assoc,
        ← mul_assoc D, hDL, h₀Lpow n, ih]
  have hstrict (n : ℕ) : D ^ (n + 1) < D ^ (n + 1 + 1) := by
    refine lt_of_le_of_ne ?_ (fun he => hneq ?_)
    · intro q hq
      rw [D.pow_succ, ← mul_one q]
      exact Submodule.mul_mem_mul hq one_dual
    · calc
        D = D * R₀ := hD₀.symm
        _ = D ^ (n + 1 + 1) * L ^ (n + 1) := by
          rw [D.pow_succ' (Nat.succ_ne_zero n), mul_assoc, hcancel]
        _ = R₀ := by rw [← he, hcancel]
  have himage (n : ℕ) : numeratorIdeal (I ^ (n + 1)) = L ^ (n + 1) := by
    induction n with
    | zero => simp only [zero_add, Submodule.pow_one, L]
    | succ n ih =>
      rw [Ideal.IsTwoSided.pow_succ, numeratorIdeal_mul, ih]; rfl
  by_contra hn
  let K : Ideal Rᵐᵒᵖ := ⨅ n : ℕ, I ^ n
  have hprimeOp : ∀ a b : Rᵐᵒᵖ, (∀ r : Rᵐᵒᵖ, a * r * b = 0) → a = 0 ∨ b = 0 := by
    intro a b h
    have h' := hprime b.unop a.unop fun r => by
      have e := congrArg unop (h (op r))
      simpa only [unop_mul, unop_op, unop_zero, mul_assoc] using e
    rcases h' with hb | ha
    · exact Or.inr (unop_injective (by simpa only [unop_zero] using hb))
    · exact Or.inl (unop_injective (by simpa only [unop_zero] using ha))
  have hKmul : ∀ a ∈ K, ∀ r : Rᵐᵒᵖ, a * r ∈ K := by
    intro a ha r
    exact (Submodule.mem_iInf _).mpr fun n => (I ^ n).mul_mem_right r
      ((Submodule.mem_iInf _).mp ha n)
  obtain ⟨d, hd, hdreg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
    (Goldie.semiprime_of_prime hprimeOp) inferInstance
    (Goldie.isEssential_of_prime hprimeOp hKmul hn)
  have hdq : IsUnit (ι d.unop) :=
    GoldieQuotient.isUnit_ι ⟨d.unop, DartLean.unop_mem_nonZeroDivisors hdreg⟩
  have hclear (n : ℕ) : ∀ q ∈ D ^ (n + 1), q * ι d.unop ∈ R₀ := by
    intro q hq
    rw [← hcancel n, ← himage n]
    exact Submodule.mul_mem_mul hq (numerator_mem_numeratorIdeal
      (⟨d, (Submodule.mem_iInf _).mp hd (n + 1)⟩ : ↥(I ^ (n + 1))))
  let J (n : ℕ) : Ideal R := {
    carrier := {r | ∃ q ∈ D ^ (n + 1), ι r = q * ι d.unop}
    zero_mem' := ⟨0, (D ^ (n + 1)).zero_mem, by simp⟩
    add_mem' := by
      rintro a b ⟨p, hp, hpa⟩ ⟨q, hq, hqb⟩
      exact ⟨p + q, (D ^ (n + 1)).add_mem hp hq, by rw [map_add, hpa, hqb, add_mul]⟩
    smul_mem' := by
      rintro r a ⟨p, hp, hpa⟩
      exact ⟨ι r * p, h₀Dpow n (Submodule.mul_mem_mul (base_mem r) hp), by
        rw [smul_eq_mul, map_mul, hpa, mul_assoc]⟩ }
  let : WellFoundedGT (Ideal R) := Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  apply not_strictMono_of_wellFoundedGT J
  refine strictMono_nat_of_lt_succ fun n => lt_of_le_of_ne ?_ ?_
  · rintro r ⟨q, hq, e⟩
    exact ⟨q, (hstrict n).le hq, e⟩
  · intro e
    apply (hstrict n).not_ge
    intro q hq
    obtain ⟨r, hr⟩ := hclear (n + 1) q hq
    have hr' : r ∈ J (n + 1) := ⟨q, hq, hr⟩
    obtain ⟨p, hp, hpr⟩ := (show r ∈ J n from e ▸ hr')
    have hpq : p = q := hdq.mul_right_cancel (hpr.symm.trans hr)
    simpa only [hpq] using hp

end DartLean.FPFNoetherianPrime

/-! ## Heredity from one-sided FPF and semisimple prime factors -/

namespace DartLean.FPFNoetherianPrime

open MulOpposite


/-- In a left Noetherian ring whose nonzero prime factors are semisimple,
quotients by all nonzero two-sided ideals are Artinian as left modules. -/
theorem isArtinian_of_semisimple_primeFactors {R : Type u} [Ring R] [IsNoetherianRing R]
    (hfactor : ∀ P : Ideal R, ∀ [P.IsTwoSided], Lenagan.IsPrimeTS P → P ≠ ⊥ → P ≠ ⊤ →
      IsSemisimpleRing (R ⧸ P))
    (I : Ideal R) (hI2 : I.IsTwoSided) (hI0 : I ≠ ⊥) : IsArtinian R (R ⧸ I) := by
  classical
  have : WellFoundedGT (Ideal R) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  by_cases hI1 : I = ⊤
  · subst hI1
    infer_instance
  have : I.IsTwoSided := hI2
  by_cases hprime : Lenagan.IsPrimeTS I
  · have : IsSemisimpleRing (R ⧸ I) := hfactor I hprime hI0 hI1
    have := Lenagan.isSemisimpleModule_quotient I
    infer_instance
  unfold Lenagan.IsPrimeTS at hprime
  push Not at hprime
  obtain ⟨a, b, hab, ha, hb⟩ := hprime
  let J := (I.toTwoSided ⊔ TwoSidedIdeal.span {a}).asIdeal
  let K := (I.toTwoSided ⊔ TwoSidedIdeal.span {b}).asIdeal
  have hIJ : I ≤ J := by
    rw [← Ideal.asIdeal_toTwoSided I]
    exact TwoSidedIdeal.asIdeal.monotone le_sup_left
  have hIK : I ≤ K := by
    rw [← Ideal.asIdeal_toTwoSided I]
    exact TwoSidedIdeal.asIdeal.monotone le_sup_left
  have haJ : a ∈ J := TwoSidedIdeal.asIdeal.monotone
    (le_sup_right : TwoSidedIdeal.span {a} ≤ I.toTwoSided ⊔ TwoSidedIdeal.span {a})
    (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span rfl))
  have hbK : b ∈ K := TwoSidedIdeal.asIdeal.monotone
    (le_sup_right : TwoSidedIdeal.span {b} ≤ I.toTwoSided ⊔ TwoSidedIdeal.span {b})
    (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span rfl))
  have hltJ : I < J := lt_of_le_of_ne hIJ fun e => ha (e ▸ haJ)
  have hltK : I < K := lt_of_le_of_ne hIK fun e => hb (e ▸ hbK)
  have hJK : J * K ≤ I := by
    refine Ideal.mul_le.mpr fun r hr s hs => ?_
    exact Ideal.mem_toTwoSided.mp (PISemiprimeNoetherian.mul_mem_of_sup_span
      (fun t => Ideal.mem_toTwoSided.mpr (hab t))
      (TwoSidedIdeal.mem_asIdeal.mp hr) (TwoSidedIdeal.mem_asIdeal.mp hs))
  have hjArt : IsArtinian R (R ⧸ J) := ih J hltJ inferInstance
    (fun e => hI0 (le_bot_iff.mp (e ▸ hIJ)))
  have hkArt : IsArtinian R (R ⧸ K) := ih K hltK inferInstance
    (fun e => hI0 (le_bot_iff.mp (e ▸ hIK)))
  let L : Submodule R (R ⧸ I) := Submodule.map I.mkQ K
  rw [isArtinian_iff_submodule_quotient L]
  refine ⟨?_, (Submodule.quotientQuotientEquivQuotient I K hIK).isArtinian_iff.mpr hkArt⟩
  refine Lenagan.isArtinian_of_annihilated_of_isArtinian_quotient J fun m hm x => ?_
  obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp x.property
  apply Subtype.ext
  rw [Submodule.coe_smul, ← he, ← map_smul, Submodule.mkQ_apply, smul_eq_mul,
    Submodule.coe_zero, Submodule.Quotient.mk_eq_zero]
  exact hJK (Ideal.mul_mem_mul hm hz)

/-- For the one-sided Noetherian-prime FPF theorem, the local argument need
only prove semisimplicity of the nonzero prime factors. -/
theorem hereditary_of_rightFPF_of_semisimple_primeFactors {R : Type u} [Ring R]
    (hNl : P_64.left R) (hNr : P_64.right R) (hprime : P_9 R) (hfpf : P_79.{u}.right R)
    (hfactor : ∀ P : Ideal Rᵐᵒᵖ, ∀ [P.IsTwoSided], Lenagan.IsPrimeTS P → P ≠ ⊥ → P ≠ ⊤ →
      IsSemisimpleRing (Rᵐᵒᵖ ⧸ P)) : P_70.left R ∧ P_70.right R := by
  rcases subsingleton_or_nontrivial R with htriv | hR
  · exact ⟨projective_of_subsingleton, projective_of_subsingleton⟩
  have : IsNoetherianRing R := hNl
  have : IsNoetherianRing Rᵐᵒᵖ := hNr
  have hsemi := Goldie.semiprime_of_prime hprime
  let := GoldieQuotient.oreSet hsemi
  have hprimeOp : P_9 Rᵐᵒᵖ := (P_9.symmetric_iff R).mp hprime
  have hright : P_70.right R := Lenagan.isLeftHereditary_of_primeFactors hfactor
    (fun I hI2 hI0 => by
      have : I.IsTwoSided := hI2
      obtain ⟨c, hc, hreg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
        (Goldie.semiprime_of_prime hprimeOp) inferInstance (Goldie.isEssential_of_prime hprimeOp
          (fun _ ha t => I.mul_mem_right t ha) hI0)
      exact rightProjective_of_rightFPF hfpf hsemi I (by simpa only [op_unop] using hc)
        (DartLean.unop_mem_nonZeroDivisors hreg))
    (isArtinian_of_semisimple_primeFactors hfactor)
    (isLeftBounded_of_leftFPF hfpf hprimeOp)
  refine ⟨?_, hright⟩
  have h1 := (globalDimension_le_one_iff Rᵐᵒᵖ).mpr hright
  rw [← globalDimension_eq_globalDimension_op R] at h1
  exact (globalDimension_le_one_iff R).mp h1

end DartLean.FPFNoetherianPrime

/-! ## Hereditary ideals and FPF symmetry -/


namespace DartLean.FPFHereditaryTrace


variable {R : Type u} [Ring R]

/-- The trace of a finite projective module is idempotent. -/
theorem traceIdeal_mul_self {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    traceIdeal R M * traceIdeal R M = traceIdeal R M := by
  classical
  let I : Ideal R := traceIdeal R M
  have hp : I * I ≤ I := Ideal.mul_le.mpr fun a ha b hb => I.mul_mem_left a hb
  apply le_antisymm hp
  obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  change (⨆ l : M →ₗ[R] R, LinearMap.range l) ≤ _
  refine iSup_le fun l => ?_
  rintro _ ⟨x, rfl⟩
  have hx : f (g x) = x := LinearMap.congr_fun hfg x
  have hexp : x = ∑ i : Fin n, g x i • f (Pi.single i 1) := calc
    x = f (g x) := hx.symm
    _ = ∑ i, f (Pi.single i (g x i)) := by rw [← map_sum, Finset.univ_sum_single]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hs : (Pi.single i (g x i) : Fin n → R) = g x i • Pi.single i 1 := by
        ext j
        by_cases hj : j = i <;> simp [Pi.single, hj, smul_eq_mul]
      rw [hs, map_smul]
  have hexp' := congrArg l hexp
  rw [map_sum] at hexp'
  rw [hexp']
  refine (I * I).sum_mem fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  exact Ideal.mul_mem_mul
    (mem_traceIdeal_of_apply (LinearMap.proj i ∘ₗ g) x)
    (mem_traceIdeal_of_apply l (f (Pi.single i 1)))

/-- A trace equal to the unit ideal is realized by a finite generator map. -/
theorem generator_of_traceIdeal_eq_top {M : Type v} [AddCommGroup M] [Module R M]
    (h : traceIdeal R M = ⊤) :
    ∃ (n : ℕ) (f : (Fin n → M) →ₗ[R] R), Function.Surjective f := by
  classical
  have h1 : (1 : R) ∈ ⨆ l : M →ₗ[R] R, LinearMap.range l := by
    rw [← traceIdeal, h]
    exact Submodule.mem_top
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp h1
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ 1).mp hs
  choose x hx using fun l : {l // l ∈ s} => (μ l.val).property
  let θ : ({l // l ∈ s} → M) →ₗ[R] R :=
    ∑ l : {l // l ∈ s}, (l.val : M →ₗ[R] R) ∘ₗ LinearMap.proj l
  have hθ : θ x = 1 := by
    change (∑ l : {l // l ∈ s}, (l.val : M →ₗ[R] R) ∘ₗ LinearMap.proj l) x = 1
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, hx]
    exact (Finset.sum_attach s (fun i => ((μ i : R)))).trans hμ
  have hsurj : Function.Surjective θ := fun a => ⟨a • x, by rw [map_smul, hθ, smul_eq_mul, mul_one]⟩
  let e := Fintype.equivFin {l // l ∈ s}
  let ψ := LinearEquiv.piCongrLeft R (fun _ : Fin (Fintype.card {l // l ∈ s}) => M) e
  exact ⟨_, θ ∘ₗ ψ.symm.toLinearMap, hsurj.comp ψ.symm.surjective⟩

/-- A nonzero projective left ideal generates whenever there are no nonzero proper
idempotent two-sided ideals. -/
theorem ideal_generator [IsNoetherianRing R]
    (hn : ∀ (I : Ideal R), I.IsTwoSided → I ≠ ⊥ → I * I = I → I = ⊤)
    (J : Ideal R) (hJ : J ≠ ⊥) [Module.Projective R J] :
    ∃ (n : ℕ) (f : (Fin n → J) →ₗ[R] R), Function.Surjective f := by
  apply generator_of_traceIdeal_eq_top
  refine hn _ ⟨fun r h => traceIdeal_mul_mem h r⟩ ?_ traceIdeal_mul_self
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ J, a ≠ 0 := by
    by_contra h
    push Not at h
    apply hJ (le_antisymm ?_ bot_le)
    intro x hx
    rw [Submodule.mem_bot]
    exact h x hx
  intro h
  have hm : a ∈ traceIdeal R J := mem_traceIdeal_of_apply J.subtype ⟨a, ha⟩
  rw [h, Submodule.mem_bot] at hm
  exact hne hm

section BoundTransfer

variable [IsNoetherianRing R] [OreLocalization.OreSet (nonZeroDivisors R)]

local notation "Q" => OreLocalization (nonZeroDivisors R) R
local notation "ι" => (GoldieQuotient.ι : R →+* Q)

/-- If a regular principal right ideal contains a two-sided ideal which generates
on the left, then the same two-sided ideal lies in the corresponding principal left ideal. -/
theorem exists_left_multiple_of_right_bound
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (I : Ideal R) [I.IsTwoSided] {b : R} (hbI : b ∈ I) (hb : b ∈ nonZeroDivisors R)
    (hgen : ∃ (n : ℕ) (g : (Fin n → I) →ₗ[R] R), Function.Surjective g)
    {c : R} (hc : c ∈ nonZeroDivisors R)
    (hbound : ∀ x ∈ I, ∃ a : R, c * a = x) (x : R) (hx : x ∈ I) :
    ∃ a : R, a * c = x := by
  classical
  obtain ⟨n, g, v, hsum⟩ := FaithPage.exists_trace_eq_one hgen
  choose q hq using fun i =>
    FPFNoetherianPrime.exists_mul_eq_of_leftLinearMap hsemi I hbI hb (g i)
  have hone : ∑ i, ι (v i : R) * q i = (1 : Q) := by
    have h := congrArg ι hsum
    rw [map_sum, map_one] at h
    simpa only [hq] using h
  let u := (GoldieQuotient.isUnit_ι (B := R) ⟨c, hc⟩).unit
  choose w hw using fun i => hbound (v i : R) (v i).property
  have hquot (i : Fin n) : (↑u⁻¹ : Q) * ι (v i : R) = ι (w i) := by
    rw [← hw i, map_mul, ← mul_assoc]
    change (↑u⁻¹ : Q) * (↑u : Q) * ι (w i) = ι (w i)
    rw [Units.inv_mul, one_mul]
  have hterm (i : Fin n) :
      ι x * (↑u⁻¹ : Q) * (ι (v i : R) * q i) = ι (g i ⟨x * w i, I.mul_mem_right _ hx⟩) := by
    rw [mul_assoc (ι x) (↑u⁻¹ : Q), ← mul_assoc (↑u⁻¹ : Q), hquot,
      ← mul_assoc, ← map_mul]
    exact hq i ⟨x * w i, I.mul_mem_right _ hx⟩
  let a := ∑ i, g i ⟨x * w i, I.mul_mem_right _ hx⟩
  have ha : ι x * (↑u⁻¹ : Q) = ι a := calc
    _ = ι x * (↑u⁻¹ : Q) * (∑ i, ι (v i : R) * q i) := by rw [hone, mul_one]
    _ = _ := by rw [Finset.mul_sum, map_sum]; exact Finset.sum_congr rfl fun i _ => hterm i
  refine ⟨a, GoldieQuotient.ι_injective ?_⟩
  rw [map_mul, ← ha, mul_assoc]
  change ι x * ((↑u⁻¹ : Q) * (↑u : Q)) = ι x
  rw [Units.inv_mul, mul_one]

end BoundTransfer

section FPF

open OreLocalization

variable [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
variable [OreSet (nonZeroDivisors R)]

local notation "Q" => OreLocalization (nonZeroDivisors R) R
local notation "ι" => (GoldieQuotient.ι : R →+* Q)

omit [IsNoetherianRing R] in
private theorem exists_right_clear
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (z : Q) :
    ∃ c ∈ nonZeroDivisors R, ∃ a : R, z * ι c = ι a := by
  obtain ⟨b, s, hsz⟩ := GoldieQuotient.exists_mul_eq z
  obtain ⟨c, hc, a, he⟩ := FPFNoetherianPrime.exists_right_ore hsemi b s.property
  refine ⟨c, hc, a, (GoldieQuotient.isUnit_ι s).mul_left_cancel ?_⟩
  rw [← mul_assoc, hsz, ← map_mul, he, map_mul]

omit [IsNoetherianRing R] in
private theorem exists_common_right_clear
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (F : Finset Q) :
    ∃ c ∈ nonZeroDivisors R, ∀ z ∈ F, z * ι c ∈ Set.range ι := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, Submonoid.one_mem _, by simp⟩
  | @insert z F _ ih =>
    obtain ⟨c, hc, hF⟩ := ih
    obtain ⟨d, hd, a, hz⟩ := exists_right_clear hsemi z
    obtain ⟨u, hu, v, he⟩ := FPFNoetherianPrime.exists_right_ore hsemi c hd
    refine ⟨c * u, mul_mem hc hu, fun w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨a * v, by rw [map_mul, he, map_mul, ← mul_assoc, hz]⟩
    · obtain ⟨b, hb⟩ := hF w hw
      exact ⟨b * u, by rw [map_mul, map_mul, ← mul_assoc, hb]⟩

omit [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] in
private theorem exists_functional_at_ne_zero {N : Type u} [AddCommGroup N] [Module Q N]
    [IsSemisimpleRing Q] {y : N} (hy : y ≠ 0) :
    ∃ f : N →ₗ[Q] Q, f y ≠ 0 := by
  let g := LinearMap.toSpanSingleton Q N y
  let p := LinearMap.range g
  have hy₀ : y ∈ p := ⟨1, by simp [g]⟩
  obtain ⟨q, hq⟩ := exists_isCompl p
  have : Module.Projective Q (LinearMap.range g) := Module.projective_of_isSemisimpleRing Q _
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g.rangeRestrict LinearMap.id
    g.surjective_rangeRestrict
  refine ⟨s ∘ₗ p.projectionOnto q hq, ?_⟩
  have hy₁ : p.projectionOnto q hq y = (⟨y, hy₀⟩ : p) :=
    Submodule.projectionOnto_apply_left hq ⟨y, hy₀⟩
  intro h0
  change s (p.projectionOnto q hq y) = 0 at h0
  rw [hy₁] at h0
  have he := LinearMap.congr_fun hs (⟨y, hy₀⟩ : p)
  change g.rangeRestrict (s ⟨y, hy₀⟩) = ⟨y, hy₀⟩ at he
  have he' := congrArg Subtype.val he
  apply hy
  simpa only [h0, map_zero, Submodule.coe_zero] using he'.symm

/-- For a prime Noetherian ring, left boundedness and the generator property of every
nonzero left ideal imply left FPF. -/
theorem leftFPF_of_leftBounds_of_ideal_generators [Nontrivial R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hbound : ∀ c ∈ nonZeroDivisors R, ∃ I : Ideal R, I.IsTwoSided ∧ I ≠ ⊥ ∧
      ∀ b ∈ I, ∃ a : R, a * c = b)
    (hgen : ∀ J : Ideal R, J ≠ ⊥ →
      ∃ (n : ℕ) (f : (Fin n → J) →ₗ[R] R), Function.Surjective f) : P_79.{u}.left R := by
  classical
  intro M _ _ hfinite hfaith
  have hsemi := Goldie.semiprime_of_prime hprime
  let N := OreLocalization (nonZeroDivisors R) M
  let : IsSemisimpleRing Q := GoldieQuotient.isSemisimpleRing hsemi
  obtain ⟨n, m, hspan⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let j (z : M) : N := z /ₒ (1 : nonZeroDivisors R)
  have hnot : ∃ z : M, j z ≠ 0 := by
    by_contra h
    push Not at h
    have ht (i : Fin n) : ∃ s : R, s ∈ nonZeroDivisors R ∧ s • m i = 0 := by
      have hz := h (m i)
      change m i /ₒ (1 : nonZeroDivisors R) = 0 at hz
      have hz' := hz.symm
      rw [OreLocalization.zero_def, oreDiv_eq_iff] at hz'
      obtain ⟨s, t, he, _⟩ := hz'
      exact ⟨s, s.property, by simpa only [smul_zero, Submonoid.smul_def] using he⟩
    choose c hc hcm using ht
    choose I hI hI0 hIc using fun i => hbound (c i) (hc i)
    let J := ⨅ i, I i
    have hcommon (F : Finset (Fin n)) :
        ∃ c ∈ nonZeroDivisors R, ∀ i ∈ F, c ∈ I i := by
      induction F using Finset.induction_on with
      | empty => exact ⟨1, Submonoid.one_mem _, by simp⟩
      | @insert i F _ ih =>
        obtain ⟨a, ha, hF⟩ := ih
        obtain ⟨b, hb, hbreg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
          hsemi inferInstance
          (Goldie.isEssential_of_prime hprime (fun x hx r => (hI i).mul_mem_of_left r hx) (hI0 i))
        refine ⟨a * b, mul_mem ha hbreg, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (I _).mul_mem_left _ hb
        · exact (hI j).mul_mem_of_left b (hF j hj)
    obtain ⟨e, he, heI⟩ := hcommon Finset.univ
    have heJ : e ∈ J := (Submodule.mem_iInf I).mpr fun i => heI i (Finset.mem_univ _)
    have hJ0 : J ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.mem_bot] at heJ
      exact nonZeroDivisors.ne_zero he heJ
    have hJann (d : R) (hd : d ∈ J) : ∀ z : M, d • z = 0 := by
      intro z
      have hz : z ∈ Submodule.span R (Set.range m) := hspan ▸ Submodule.mem_top
      induction hz using Submodule.span_induction generalizing d with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        have hh : d ∈ I i := (iInf_le I i) hd
        obtain ⟨a, ha⟩ := hIc i d hh
        rw [← ha, mul_smul, hcm i, smul_zero]
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add, hx d hd, hy d hd, add_zero]
      | smul a x _ hx =>
        rw [← mul_smul]
        exact hx _ ((Submodule.mem_iInf I).mpr fun i => (hI i).mul_mem_of_left a ((iInf_le I i) hd))
    apply hJ0 (le_antisymm ?_ bot_le)
    intro d hd
    rw [Submodule.mem_bot]
    exact hfaith.eq_of_smul_eq_smul fun z => by rw [hJann d hd z, zero_smul]
  obtain ⟨z₀, hz₀⟩ := hnot
  obtain ⟨f, hf⟩ := exists_functional_at_ne_zero (R := R) hz₀
  let q (z : M) := f (j z)
  have hadd (x y : M) : q (x + y) = q x + q y := by
    change f ((x + y) /ₒ (1 : nonZeroDivisors R)) = _
    rw [← add_oreDiv, map_add]
  have hsmul (a : R) (z : M) : q (a • z) = ι a * q z := by
    change f ((a • z) /ₒ (1 : nonZeroDivisors R)) = _
    rw [← smul_oreDiv_one]
    have he : a • (z /ₒ (1 : nonZeroDivisors R)) =
        ι a • (z /ₒ (1 : nonZeroDivisors R)) := (oreDiv_one_smul _ _).symm
    rw [he, map_smul]
    rfl
  obtain ⟨d, hd, hclear⟩ := exists_common_right_clear hsemi
    (Finset.univ.image fun i => q (m i))
  have hall (z : M) : q z * ι d ∈ Set.range ι := by
    have hz : z ∈ Submodule.span R (Set.range m) := hspan ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hclear _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    | zero => exact ⟨0, by simp [q, j]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, hadd, add_mul]⟩
    | smul a x _ hx =>
      obtain ⟨b, hb⟩ := hx
      exact ⟨a * b, by rw [map_mul, hb, hsmul, mul_assoc]⟩
  choose out hout using hall
  let g : M →ₗ[R] R :=
    { toFun := out
      map_add' x y := GoldieQuotient.ι_injective (by rw [map_add, hout, hout, hout, hadd, add_mul])
      map_smul' a x := GoldieQuotient.ι_injective (by
        change ι (out (a • x)) = ι (a * out x)
        rw [hout, map_mul, hout, hsmul, mul_assoc]) }
  have hG : LinearMap.range g ≠ ⊥ := by
    intro h
    have hg : g z₀ ∈ LinearMap.range g := ⟨z₀, rfl⟩
    rw [h, Submodule.mem_bot] at hg
    apply hf
    change out z₀ = 0 at hg
    have he : q z₀ * ι d = 0 := by rw [← hout, hg, map_zero]
    exact (GoldieQuotient.isUnit_ι ⟨d, hd⟩).mul_right_cancel (by simpa only [zero_mul] using he)
  obtain ⟨k, l, hl⟩ := hgen (LinearMap.range g) hG
  refine ⟨k, l ∘ₗ LinearMap.pi (fun i => g.rangeRestrict ∘ₗ LinearMap.proj i),
    hl.comp ?_⟩
  intro v
  choose w hw using fun i => g.surjective_rangeRestrict (v i)
  refine ⟨w, ?_⟩
  funext i
  exact hw i

/-- Once the left ideals are projective, right FPF gives left FPF under the
no-idempotent-ideals condition supplied by the separated ideal powers. -/
theorem leftFPF_of_rightFPF_of_leftHereditary [Nontrivial R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hfpf : P_79.{u}.right R) (hher : P_70.left R)
    (hn : ∀ (I : Ideal R), I.IsTwoSided → I ≠ ⊥ → I * I = I → I = ⊤) :
    P_79.{u}.left R := by
  have hgen (J : Ideal R) (hJ : J ≠ ⊥) :
      ∃ (n : ℕ) (f : (Fin n → J) →ₗ[R] R), Function.Surjective f := by
    have : Module.Projective R J := hher J
    exact ideal_generator hn J hJ
  refine leftFPF_of_leftBounds_of_ideal_generators hprime ?_ hgen
  intro c hc
  open MulOpposite in
  have hop : ∀ a b : Rᵐᵒᵖ, (∀ r : Rᵐᵒᵖ, a * r * b = 0) → a = 0 ∨ b = 0 := by
    intro a b h
    have h' : ∀ r : R, b.unop * r * a.unop = 0 := fun r => by
      simpa only [unop_mul, unop_op, unop_zero, mul_assoc] using congrArg unop (h (op r))
    rcases hprime _ _ h' with e | e
    · exact Or.inr (unop_injective e)
    · exact Or.inl (unop_injective e)
  have hu : MulOpposite.op c ∈ nonZeroDivisors Rᵐᵒᵖ :=
    DartLean.op_mem_nonZeroDivisors hc
  have hdim : HasFiniteUniformDimension Rᵐᵒᵖ Rᵐᵒᵖ :=
    hasFiniteUniformDimension_of_wellFoundedGT
      (Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance)
  obtain ⟨B, hB, hB0, hBc⟩ := FPFNoetherianPrime.isLeftBounded_of_leftFPF
    (R := Rᵐᵒᵖ) hfpf hop _ (Goldie.isEssential_range_mulRight hdim
      (mem_nonZeroDivisors_iff.mp hu).2)
  let I : Ideal R :=
    { carrier := {a | MulOpposite.op a ∈ B}
      zero_mem' := B.zero_mem
      add_mem' := fun ha hb => B.add_mem ha hb
      smul_mem' := fun _ _ hb => hB.mul_mem_of_left _ hb }
  have hI : I.IsTwoSided := ⟨fun b ha => B.mul_mem_left (MulOpposite.op b) ha⟩
  have hI0 : I ≠ ⊥ := by
    intro e
    apply hB0 (le_antisymm ?_ bot_le)
    intro x hx
    have hx' : x.unop ∈ I := hx
    rw [e, Submodule.mem_bot] at hx'
    rw [Submodule.mem_bot]
    exact MulOpposite.unop_injective hx'
  have hbound (x : R) (hx : x ∈ I) : ∃ a : R, c * a = x := by
    obtain ⟨a, ha⟩ := hBc hx
    exact ⟨a.unop, congrArg MulOpposite.unop ha⟩
  let : I.IsTwoSided := hI
  have hsemi := Goldie.semiprime_of_prime hprime
  obtain ⟨b, hbI, hb⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
    hsemi inferInstance
    (Goldie.isEssential_of_prime hprime (fun a ha r => I.mul_mem_right r ha) hI0)
  exact ⟨I, hI, hI0, exists_left_multiple_of_right_bound hsemi I hbI hb (hgen I hI0) hc hbound⟩

/-- A nonzero idempotent two-sided ideal cannot be proper when its adic powers are
separated by right FPF. -/
theorem eq_top_of_idempotent_of_rightFPF [Nontrivial R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hfpf : P_79.{u}.right R) (I : Ideal R) [I.IsTwoSided]
    (hI : I ≠ ⊥) (heidem : I * I = I) : I = ⊤ := by
  open MulOpposite in
  classical
  by_contra ht
  let J := NCAdicCompletion.opIdeal I
  have hJtop : J ≠ ⊤ := by
    intro e
    apply ht (eq_top_iff.mpr ?_)
    intro a _
    have h : op a ∈ J := e ▸ Submodule.mem_top
    exact h
  have hJidem : J * J = J := by
    change NCAdicCompletion.opIdeal I * NCAdicCompletion.opIdeal I = _
    rw [← NCAdicCompletion.opIdeal_mul I I]
    ext z
    change z.unop ∈ I * I ↔ z.unop ∈ I
    rw [heidem]
  have hsemi := Goldie.semiprime_of_prime hprime
  obtain ⟨c, hcI, hc⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
    hsemi inferInstance
    (Goldie.isEssential_of_prime hprime (fun a ha b => I.mul_mem_right b ha) hI)
  have hcJ : op c ∈ J := hcI
  have hsep := FPFNoetherianPrime.iInf_pow_eq_bot_of_rightFPF hfpf hprime J hJtop hcJ hc
  have hp (n : ℕ) : J ≤ J ^ n := by
    induction n with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact le_top
    | succ n ih =>
      rw [Ideal.IsTwoSided.pow_succ]
      calc
        J = J * J := hJidem.symm
        _ ≤ J * J ^ n := Ideal.mul_mono le_rfl ih
  have hle : J ≤ ⨅ n : ℕ, J ^ n := le_iInf hp
  have hz := hle hcJ
  rw [hsep, Submodule.mem_bot] at hz
  exact nonZeroDivisors.ne_zero hc (op_injective hz)

/-- Heredity on the opposite side closes the FPF symmetry conclusion. -/
theorem leftFPF_of_rightFPF_of_hereditary [Nontrivial R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hfpf : P_79.{u}.right R) (hher : P_70.left R) : P_79.{u}.left R :=
  leftFPF_of_rightFPF_of_leftHereditary hprime hfpf hher
    (fun I hI => by
      let : I.IsTwoSided := hI
      exact eq_top_of_idempotent_of_rightFPF hprime hfpf I)

end FPF

end DartLean.FPFHereditaryTrace
