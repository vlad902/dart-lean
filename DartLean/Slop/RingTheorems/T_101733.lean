module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.Divisibility.ACCPChain
public import DartLean.Slop.Duo.DuoINLocal
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

/-! # ACC on principal right ideals of a right-duo domain

Right duo permits transport of factors past each nonzero element. A transport taking a nonunit
to a unit would give a strict ascending chain of principal left ideals by iterating the inverse
unit. Thus iterating the transports along a right chain yields a strict left chain.
No published source for this rule was found.
-/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

private theorem no_left_chain [IsDomain R] (hacc : P_88.left R) (a c : ℕ → R)
    (ha : ∀ n, a (n + 1) ≠ 0) (hc : ∀ n, ¬ IsUnit (c n))
    (hstep : ∀ n, a n = c n * a (n + 1)) : False := by
  apply not_wellFoundedGT_isPrincipal_of_span_chain a _ _ hacc
  · intro n
    exact Ideal.mem_span_singleton'.mpr ⟨c n, (hstep n).symm⟩
  · intro n h
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
    apply hc n
    apply IsUnit.of_mul_eq_one_right d
    apply mul_right_cancel₀ (ha n)
    rw [mul_assoc, ← hstep, hd, one_mul]

private theorem exists_transport [IsDomain R] (hduo : P_84.right R) (hacc : P_88.left R)
    (b : R) : ∃ f : R →*₀ R, Function.Injective f ∧ (∀ x, IsUnit (f x) → IsUnit x) ∧
      ∀ x, x * b = b * f x := by
  classical
  by_cases hb : b = 0
  · subst b
    exact ⟨MonoidWithZeroHom.id R, fun _ _ h => h, fun _ h => h, fun x => by simp⟩
  have hex : ∀ x : R, ∃ y, x * b = b * y := by
    intro x
    obtain ⟨y, hy⟩ := DuoIN.duoL (R := Rᵐᵒᵖ) hduo (op b) (op x)
    exact ⟨unop y, congrArg unop hy⟩
  choose f hf using hex
  let F : R →*₀ R :=
    { toFun := f
      map_one' := mul_left_cancel₀ hb (by rw [← hf, one_mul, mul_one])
      map_zero' := mul_left_cancel₀ hb (by rw [← hf, zero_mul, mul_zero])
      map_mul' := fun x y => mul_left_cancel₀ hb (by
        rw [← hf, mul_assoc, hf y, ← mul_assoc, hf x, mul_assoc]) }
  refine ⟨F, ?_, ?_, hf⟩
  · intro x y heq
    apply mul_right_cancel₀ hb
    rw [hf x, hf y]
    exact congrArg (b * ·) heq
  · intro x hu
    obtain ⟨u, hu⟩ := hu
    by_contra hx
    let a : ℕ → R := fun n => b * (↑u⁻¹ : R) ^ n
    refine no_left_chain hacc a (fun _ => x)
      (fun n => mul_ne_zero hb (pow_ne_zero _ (Units.ne_zero _))) (fun _ => hx) ?_
    intro n
    change b * (↑u⁻¹ : R) ^ n = x * (b * (↑u⁻¹ : R) ^ (n + 1))
    have hu' : (↑u : R) = f x := hu
    have hup : (↑u : R) * (↑u⁻¹ : R) ^ (n + 1) = (↑u⁻¹ : R) ^ n := by
      rw [pow_succ', ← mul_assoc, Units.mul_inv, one_mul]
    rw [← mul_assoc, hf x, ← hu', mul_assoc, hup]

@[dart_ring_theorem]
theorem T_101733 : P_8 R ∧ P_84.right R ∧ P_88.left R → P_88.right R := by
  rintro ⟨hd, hduo, hacc⟩
  let : IsDomain R := hd
  change WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨I, hI⟩ => ?_⟩
  choose g hg using fun n => (I n).property.principal
  have hnot (n : ℕ) : g (n + 1) ∉ (I n).val := by
    intro hm
    apply (hI n).not_ge
    change (I (n + 1)).val ≤ (I n).val
    rw [hg]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hm
  have hfactor (n : ℕ) : ∃ b, b * g (n + 2) = g (n + 1) := by
    have hm : g (n + 1) ∈ (I (n + 2)).val := (hI (n + 1)).le (by
      rw [hg]; exact Ideal.mem_span_singleton_self _)
    rw [hg] at hm
    exact Ideal.mem_span_singleton'.mp hm
  choose b hb using hfactor
  have hbunit (n : ℕ) : ¬ IsUnit (unop (b n)) := by
    intro hu
    obtain ⟨u, hu⟩ := hu.op
    rw [op_unop] at hu
    apply hnot (n + 1)
    have hm : g (n + 1) ∈ (I (n + 1)).val := by rw [hg]; exact Ideal.mem_span_singleton_self _
    have he : (↑u⁻¹ : Rᵐᵒᵖ) * g (n + 1) = g (n + 2) := by
      rw [← hb, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [← he]
    exact Ideal.mul_mem_left _ _ hm
  have hgzero (n : ℕ) : unop (g (n + 1)) ≠ 0 := by
    intro he
    apply hnot n
    rw [show g (n + 1) = 0 from unop_injective he]
    exact zero_mem _
  choose transport hinj hunit htransport using exists_transport hduo hacc
  let F : ℕ → R →*₀ R :=
    Nat.rec (MonoidWithZeroHom.id R) (fun n f => (transport (f (unop (b n)))).comp f)
  have hFinj : ∀ n, Function.Injective (F n) := by
    intro n
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih => exact (hinj _).comp ih
  have hFunit : ∀ n x, IsUnit (F n x) → IsUnit x := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => exact fun x h => ih x (hunit _ _ h)
  let a := fun n => F n (unop (g (n + 1)))
  let c := fun n => F n (unop (b n))
  refine no_left_chain hacc a c ?_ (fun n h => hbunit n (hFunit _ _ h)) ?_
  · intro n h
    apply hgzero (n + 1)
    apply hFinj (n + 1)
    exact h.trans (map_zero _).symm
  · intro n
    change F n (unop (g (n + 1))) =
      F n (unop (b n)) * transport (F n (unop (b n))) (F n (unop (g (n + 2))))
    rw [← htransport, ← map_mul, ← unop_mul, hb]

/-- The opposite-ring form of `T_101733`. -/
theorem T_101733_left : P_8 R ∧ P_84.left R ∧ P_88.right R → P_88.left R := by
  rintro ⟨hd, hl, hacc⟩
  let : IsDomain R := hd
  exact (RingProperty.left_iff_right_op R).mpr
    (T_101733 (R := Rᵐᵒᵖ) ⟨(inferInstance : IsDomain Rᵐᵒᵖ), (RingProperty.left_iff_right_op R).mp hl, hacc⟩)

end DartLean
