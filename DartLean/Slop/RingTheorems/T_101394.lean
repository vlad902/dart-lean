module

public import DartLean.RingProperties.P_35.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

/-! # Reversible left Bézout rings with right ACCP have finite left uniform dimension -/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

private theorem separate_generators (hrev : P_35 R) [IsBezout R] {x y : R}
    (h : Disjoint (Ideal.span {x}) (Ideal.span {y})) :
    ∃ q : R, q * x = x ∧ q * y = 0 := by
  have hspan : (Ideal.span {x, y} : Ideal R) = Ideal.span {x} ⊔ Ideal.span {y} := by
    rw [← Ideal.span_union]
    rfl
  obtain ⟨d, hd⟩ := (inferInstance : (Ideal.span {x, y} : Ideal R).IsPrincipal)
  have hsum : Ideal.span {d} = Ideal.span {x} ⊔ Ideal.span {y} := hd.symm.trans hspan
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Submodule.mem_sup.mp (hsum ▸ Ideal.mem_span_singleton_self d)
  have split (w : R) (hw : w ∈ Ideal.span ({d} : Set R)) :
      ∃ r : R, r * u + r * v = w := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hw
    exact ⟨r, by rw [← mul_add, huv, hr]⟩
  have zero_of_mem (z : R) (hzx : z ∈ Ideal.span ({x} : Set R))
      (hzy : z ∈ Ideal.span ({y} : Set R)) : z = 0 :=
    by
      have hz : z ∈ (⊥ : Ideal R) := h.le_bot (show z ∈ Ideal.span {x} ⊓ Ideal.span {y} from ⟨hzx, hzy⟩)
      simpa using hz
  have left_mem : Ideal.span ({x} : Set R) ≤ Ideal.span {d} := by rw [hsum]; exact le_sup_left
  have right_mem : Ideal.span ({y} : Set R) ≤ Ideal.span {d} := by rw [hsum]; exact le_sup_right
  obtain ⟨q, hq⟩ := split u (left_mem hu)
  have hqv : q * v = 0 := zero_of_mem _ (by
    rw [show q * v = u - q * u from eq_sub_of_add_eq (by rwa [add_comm])]
    exact sub_mem hu (Ideal.mul_mem_left _ _ hu)) (Ideal.mul_mem_left _ _ hv)
  have hqu : q * u = u := by simpa [hqv] using hq
  obtain ⟨r, hr⟩ := split x (left_mem (Ideal.mem_span_singleton_self x))
  obtain ⟨s, hs⟩ := split y (right_mem (Ideal.mem_span_singleton_self y))
  have hrv : r * v = 0 := zero_of_mem _ (by
    rw [show r * v = x - r * u from eq_sub_of_add_eq (by rwa [add_comm])]
    exact sub_mem (Ideal.mem_span_singleton_self x) (Ideal.mul_mem_left _ _ hu))
    (Ideal.mul_mem_left _ _ hv)
  have hsu : s * u = 0 := zero_of_mem _ (Ideal.mul_mem_left _ _ hu) (by
    rw [show s * u = y - s * v from eq_sub_of_add_eq hs]
    exact sub_mem (Ideal.mem_span_singleton_self y) (Ideal.mul_mem_left _ _ hv))
  have extend {a b : R} (hab : a * b = 0) (c : R) : a * (c * b) = 0 := by
    apply hrev
    rw [mul_assoc, hrev _ _ hab, mul_zero]
  have hqu' : (1 - q) * u = 0 := by rw [sub_mul, one_mul, hqu, sub_self]
  rw [hrv, add_zero] at hr
  rw [hsu, zero_add] at hs
  refine ⟨q, ?_, hs ▸ extend hqv s⟩
  have hz : (1 - q) * x = 0 := hr ▸ extend hqu' r
  rw [sub_mul, one_mul, sub_eq_zero] at hz
  exact hz.symm

/-- A reversible left Bézout ring with ACC on principal right ideals has finite left uniform
dimension. -/
@[dart_ring_theorem]
theorem T_101394 : P_35 R ∧ P_67.left R ∧ P_88.right R → P_85.left R := by
  classical
  rintro ⟨hrev, hbez, hacc⟩ ⟨f, hne, hind⟩
  have : IsBezout R := hbez
  have : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := hacc
  choose x hx hxne using fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hne n)
  let a (n : ℕ) : R := ∑ j ∈ Finset.range n, x j
  let chain (n : ℕ) : {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
    ⟨Ideal.span {op (a n)}, ⟨op (a n), rfl⟩⟩
  refine not_strictMono_of_wellFoundedGT chain (strictMono_nat_of_lt_succ fun n => ?_)
  have hdis : Disjoint (Ideal.span ({a n} : Set R)) (Ideal.span {x n}) := by
    refine ((hind n).symm).mono ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hx n)))
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.sum_mem _ fun j hj => ?_))
    have hjn : j ≠ n := Nat.ne_of_lt (Finset.mem_range.mp hj)
    have hle : f j ≤ ⨆ k ≠ n, f k := le_iSup_of_le j (le_iSup (fun _ : j ≠ n => f j) hjn)
    exact hle (hx j)
  obtain ⟨q, hqa, hqx⟩ := separate_generators hrev hdis
  have hass : a (n + 1) = a n + x n := Finset.sum_range_succ _ _
  refine lt_of_le_not_ge (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) fun hle => ?_
  · apply Ideal.mem_span_singleton'.mpr
    refine ⟨op q, unop_injective ?_⟩
    change a (n+1) * q = a n
    rw [hass, add_mul, hrev _ _ hqx, add_zero]
    have hz : (1 - q) * a n = 0 := by rw [sub_mul, one_mul, hqa, sub_self]
    have hz' := hrev _ _ hz
    rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hz'
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self _))
    have ht' : a n * t.unop = a n + x n := (congrArg unop ht).trans hass
    have hz : (1 - q) * a n = 0 := by rw [sub_mul, one_mul, hqa, sub_self]
    have hh := congrArg ((1 - q) * ·) ht'
    rw [← mul_assoc, hz, zero_mul, mul_add, hz, zero_add, sub_mul, one_mul, hqx, sub_zero] at hh
    exact hxne n hh.symm

end DartLean
