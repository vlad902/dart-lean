module

public import DartLean.Slop.Rings.R_125.Def
public import DartLean.Slop.Rings.R_66.P_148
import DartLean.Slop.OreExtension.DiffPolyLift

/-! # The second Weyl algebra is not a left max ring

For a left module over the first Weyl algebra, adjoin a polynomial variable. The second Weyl
pair acts by multiplication by that variable and differentiation. The submodules of this
polynomial module correspond to the submodules of the original module via their constants.
For a polynomial in a submodule, differentiation and division by positive integers recover
all its positive-degree coefficients by induction on a degree bound. Subtracting these terms
then recovers the constant term.
-/

namespace DartLean

open Polynomial

namespace R_125

section

variable {M : Type} [AddCommGroup M]

private noncomputable local instance : AddCommGroup (ℕ →₀ M) := Finsupp.instAddCommGroup

private noncomputable def shift : AddMonoid.End (ℕ →₀ M) :=
  Finsupp.mapDomain.addMonoidHom Nat.succ

private theorem shift_single (n : ℕ) (m : M) :
    shift (Finsupp.single n m) = Finsupp.single (n + 1) m :=
  Finsupp.mapDomain_single

private noncomputable def diff : AddMonoid.End (ℕ →₀ M) :=
  Finsupp.liftAddHom fun n =>
    (Finsupp.singleAddHom (n - 1)).comp (n • AddMonoidHom.id M)

private theorem diff_single (n : ℕ) (m : M) :
    diff (Finsupp.single n m) = Finsupp.single (n - 1) (n • m) := by
  exact Finsupp.liftAddHom_apply_single _ _ _

private theorem diff_single_succ (n : ℕ) (m : M) :
    diff (Finsupp.single (n + 1) m) = Finsupp.single n ((n + 1) • m) := by
  simp only [diff_single, add_tsub_cancel_right]

private theorem diff_shift : diff (M := M) * shift = shift * diff + 1 := by
  refine Finsupp.addHom_ext fun n m => ?_
  change diff (shift (Finsupp.single n m)) =
    shift (diff (Finsupp.single n m)) + Finsupp.single n m
  rw [shift_single, diff_single_succ, diff_single, shift_single]
  cases n with
  | zero => simp
  | succ n => rw [add_tsub_cancel_right, ← Finsupp.single_add, succ_nsmul]

private theorem diff_apply (p : ℕ →₀ M) (n : ℕ) :
    diff p n = (n + 1) • p (n + 1) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq, nsmul_add]
  | single i m =>
    cases i with
    | zero => simp [diff_single]
    | succ i =>
      rw [diff_single_succ, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h : i = n
      · simp [h]
      · simp [h]

variable [Module R_66 M]

private noncomputable def coeffAction : R_66 →+* AddMonoid.End (ℕ →₀ M) :=
  Module.toAddMonoidEnd R_66 (ℕ →₀ M)

private theorem coeffAction_single (a : R_66) (n : ℕ) (m : M) :
    coeffAction a (Finsupp.single n m) = Finsupp.single n (a • m) :=
  Finsupp.smul_single a n m

private theorem shift_comm (a : R_66) : Commute (coeffAction (M := M) a) shift := by
  refine Finsupp.addHom_ext fun n m => ?_
  change coeffAction a (shift (Finsupp.single n m)) =
    shift (coeffAction a (Finsupp.single n m))
  simp only [shift_single, coeffAction_single]

private theorem diff_comm (a : R_66) : Commute diff (coeffAction (M := M) a) := by
  refine Finsupp.addHom_ext fun n m => ?_
  change diff (coeffAction a (Finsupp.single n m)) = coeffAction a (diff (Finsupp.single n m))
  simp only [diff_single, coeffAction_single]
  exact congrArg (Finsupp.single (n - 1)) ((DistribSMul.toAddMonoidHom M a).map_nsmul n m).symm

private noncomputable def polynomialAction : R_66[X] →+* AddMonoid.End (ℕ →₀ M) :=
  Polynomial.eval₂RingHom' coeffAction shift shift_comm

private theorem polynomialAction_C (a : R_66) :
    polynomialAction (M := M) (C a) = coeffAction a :=
  Polynomial.eval₂_C _ _

private theorem polynomialAction_X : polynomialAction (M := M) X = shift :=
  Polynomial.eval₂_X _ _

private theorem diff_polynomialAction (p : R_66[X]) :
    diff (M := M) * polynomialAction p =
      polynomialAction p * diff + polynomialAction (R_125.derivative p) := by
  change _ = _ + polynomialAction (Polynomial.derivative p)
  induction p using Polynomial.induction_on with
  | C a =>
    rw [polynomialAction_C, derivative_C, map_zero, add_zero]
    exact diff_comm a
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq]
    abel
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_add,
      map_mul polynomialAction (C a * X ^ n) X,
      map_mul polynomialAction (Polynomial.derivative (C a * X ^ n)) X, polynomialAction_X,
      ← mul_assoc, ih, add_mul, mul_assoc (polynomialAction (C a * X ^ n)) diff,
      diff_shift, mul_add, mul_one, ← mul_assoc]
    abel

private noncomputable def weylAction : R_125 →+* AddMonoid.End (ℕ →₀ M) :=
  DiffPoly.lift polynomialAction diff diff_polynomialAction

private noncomputable local instance polynomialModule : Module R_125 (ℕ →₀ M) :=
  Module.compHom (ℕ →₀ M) (weylAction (M := M))

private noncomputable def polyVar : R_125 := DiffPoly.C derivative X

private noncomputable def derivVar : R_125 := DiffPoly.X derivative

private theorem ι_smul (a : R_66) (p : ℕ →₀ M) :
    ι a • p = a • p := by
  change DiffPoly.lift (polynomialAction (M := M)) diff diff_polynomialAction
    (DiffPoly.C derivative (C a)) p = _
  rw [DiffPoly.lift_C, polynomialAction_C]
  rfl

private theorem shift_smul (p : ℕ →₀ M) : polyVar • p = shift p := by
  change DiffPoly.lift (polynomialAction (M := M)) diff diff_polynomialAction
    (DiffPoly.C derivative X) p = _
  rw [DiffPoly.lift_C, polynomialAction_X]

private theorem diff_smul (p : ℕ →₀ M) : derivVar • p = diff p := by
  change DiffPoly.lift (polynomialAction (M := M)) diff diff_polynomialAction
    (DiffPoly.X derivative) p = _
  rw [DiffPoly.lift_X]

/-- The submodule of constant coefficients of a Weyl submodule. -/
private def constants (U : Submodule R_125 (ℕ →₀ M)) : Submodule R_66 M where
  carrier := {m | Finsupp.single 0 m ∈ U}
  zero_mem' := by simp
  add_mem' {m m'} hm hm' := by
    change Finsupp.single 0 (m + m') ∈ U
    rw [Finsupp.single_add]
    exact U.add_mem hm hm'
  smul_mem' a m hm := by
    change Finsupp.single 0 (a • m) ∈ U
    rw [← Finsupp.smul_single, ← ι_smul]
    exact U.smul_mem _ hm

private theorem single_mem_of_mem_constants (U : Submodule R_125 (ℕ →₀ M))
    {m : M} (hm : m ∈ constants U) (n : ℕ) : Finsupp.single n m ∈ U := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    rw [← shift_single, ← shift_smul]
    exact U.smul_mem _ ih

private theorem mem_of_coeff_mem (U : Submodule R_125 (ℕ →₀ M)) (p : ℕ →₀ M)
    (hp : ∀ i, p i ∈ constants U) : p ∈ U := by
  rw [← Finsupp.sum_single p]
  exact U.sum_mem fun i _ => single_mem_of_mem_constants U (hp i) i

private theorem mem_of_succ_nsmul_mem (N : Submodule R_66 M) (n : ℕ) {m : M}
    (hm : (n + 1) • m ∈ N) : m ∈ N := by
  let q : ℚ := (n + 1 : ℕ)
  have hq : q ≠ 0 := by positivity
  rw [← Nat.cast_smul_eq_nsmul R_66] at hm
  have heq : algebraMap ℚ R_66 q = ((n + 1 : ℕ) : R_66) := map_natCast _ _
  rw [← heq] at hm
  have h := N.smul_mem (algebraMap ℚ R_66 q⁻¹) hm
  rwa [← mul_smul, ← map_mul, inv_mul_cancel₀ hq, map_one, one_smul] at h

private theorem coeff_mem_constants (U : Submodule R_125 (ℕ →₀ M)) (p : ℕ →₀ M)
    (hp : p ∈ U) (i : ℕ) : p i ∈ constants U := by
  suffices ∀ d (p : ℕ →₀ M), p ∈ U → (∀ j, d ≤ j → p j = 0) →
      ∀ i, p i ∈ constants U by
    apply this (p.support.sup id + 1) p hp
    intro j hj
    by_contra hj0
    have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hj0)
    change j ≤ p.support.sup id at this
    omega
  intro d
  induction d with
  | zero =>
    intro p _ h i
    rw [h i (Nat.zero_le i)]
    exact (constants U).zero_mem
  | succ d ih =>
    intro p hp h i
    have hd : diff p ∈ U := by rw [← diff_smul]; exact U.smul_mem _ hp
    have hpos (j : ℕ) : p (j + 1) ∈ constants U := by
      have hder := ih (diff p) hd (fun k hk => by
        rw [diff_apply, h (k + 1) (Nat.succ_le_succ hk), nsmul_zero]) j
      rw [diff_apply] at hder
      exact mem_of_succ_nsmul_mem (constants U) j hder
    cases i with
    | succ i => exact hpos i
    | zero =>
      have he : p.erase 0 ∈ U := mem_of_coeff_mem U _ (fun j => by
        cases j with
        | zero => simp
        | succ j => simpa using hpos j)
      change Finsupp.single 0 (p 0) ∈ U
      rw [← Finsupp.erase_add_single 0 p] at hp
      exact (U.add_mem_iff_right he).mp hp

/-- Polynomials whose coefficients belong to a fixed submodule of the original module. -/
private def polynomials (N : Submodule R_66 M) : Submodule R_125 (ℕ →₀ M) where
  carrier := {p | ∀ i, p i ∈ N}
  zero_mem' := by simp
  add_mem' {p q} hp hq i := N.add_mem (hp i) (hq i)
  smul_mem' r p hp := by
    change ∀ i, p i ∈ N at hp
    have hshift (p : ℕ →₀ M) (hp : ∀ i, p i ∈ N) (i : ℕ) : shift p i ∈ N := by
      cases i with
      | zero =>
        change Finsupp.mapDomain Nat.succ p 0 ∈ N
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
        exact N.zero_mem
      | succ i =>
        change Finsupp.mapDomain Nat.succ p (i + 1) ∈ N
        rw [Finsupp.mapDomain_apply_of_injective Nat.succ_injective]
        exact hp i
    have hpol (q : R_66[X]) (p : ℕ →₀ M) (hp : ∀ i, p i ∈ N) (i : ℕ) :
        polynomialAction q p i ∈ N := by
      induction q using Polynomial.induction_on generalizing p with
      | C a =>
        rw [polynomialAction_C]
        exact N.smul_mem a (hp i)
      | add q t hq ht =>
        rw [map_add]
        exact N.add_mem (hq p hp) (ht p hp)
      | monomial n a ih =>
        rw [pow_succ, ← mul_assoc, map_mul, polynomialAction_X]
        exact ih (shift p) (hshift p hp)
    have hdiff (n : ℕ) (i : ℕ) : (diff ^ n) p i ∈ N := by
      induction n generalizing i with
      | zero => exact hp i
      | succ n ih =>
        rw [pow_succ']
        change diff ((diff ^ n) p) i ∈ N
        rw [diff_apply]
        exact N.nsmul_mem (ih (i + 1)) (i + 1)
    intro i
    change DiffPoly.liftAdd polynomialAction diff (show ℕ →₀ R_66[X] from r) p i ∈ N
    generalize (show ℕ →₀ R_66[X] from r) = q
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q t hq ht =>
      rw [map_add]
      exact N.add_mem hq ht
    | single n a =>
      rw [DiffPoly.liftAdd_single]
      exact hpol a ((diff ^ n) p) (hdiff n) i

private def constantsIso : Submodule R_125 (ℕ →₀ M) ≃o Submodule R_66 M where
  toFun := constants
  invFun := polynomials
  left_inv U := Submodule.ext fun p =>
    ⟨mem_of_coeff_mem U p, fun hp i => coeff_mem_constants U p hp i⟩
  right_inv N := Submodule.ext fun m => by
    change (∀ i, Finsupp.single 0 m i ∈ N) ↔ m ∈ N
    refine ⟨fun h => by simpa using h 0, fun h i => ?_⟩
    by_cases hi : 0 = i <;> simp [hi, h]
  map_rel_iff' {U V} :=
    ⟨fun h p hp => mem_of_coeff_mem V p (fun i => h (coeff_mem_constants U p hp i)),
      fun h _ hm => h hm⟩

end

end R_125

/-- The second Weyl algebra over `ℚ` is not a left max ring. -/
@[dart_ring_property]
public theorem not_P_148_left_R_125 : ¬ P_148.left R_125 := by
  intro h
  apply not_P_148_left_R_66
  intro M _ _ hM
  have := hM
  let : AddCommGroup (ℕ →₀ M) := Finsupp.instAddCommGroup
  let : Module R_125 (ℕ →₀ M) := R_125.polynomialModule
  have hPoly : Nontrivial (ℕ →₀ M) := (Finsupp.single_injective 0).nontrivial
  obtain ⟨U, hU⟩ := h (ℕ →₀ M) hPoly
  exact ⟨R_125.constantsIso U, (R_125.constantsIso.isCoatom_iff U).mpr hU⟩

end DartLean
