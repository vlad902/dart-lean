module

public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.Duo.DuoINLocal
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Maximal left ideals of a left duo, right dual ring

In a left duo ring with right duality (`K = r(l(K))` for every right ideal `K`):
* `exists_mul_eq_right`: the ring is also right duo (`t s ∈ s R`);
* `exists_elem`: every maximal left ideal `m` is `r(s)` for some `s ≠ 0` with `R s` minimal, so
  `l(s)` is a maximal left ideal.  (Right duality at `m` gives `s ≠ 0` with `s m = 0`; left duo
  and the decomposition `1 = a + v x` with `a ∈ m` give `r(s) = m` and minimality of `R s`.)
-/

namespace DuoDualKasch

variable {R : Type u} [Ring R]

/-- Right duality, elementwise: if `x` is killed by everything that kills the right ideal `B`
on the left, then `x ∈ B`. -/
theorem op_mem_of_dual (hdual : P_91.right R) (B : Ideal Rᵐᵒᵖ) (x : R)
    (h : ∀ y : R, (∀ b ∈ B, y * unop b = 0) → y * x = 0) : op x ∈ B := by
  have hB := hdual B
  rw [← SetLike.mem_coe, ← hB]
  intro y hy
  have : unop y * x = 0 := h (unop y) fun b hb => by simpa using congrArg unop (hy b hb)
  simpa using congrArg op this

/-- Left duo ∧ right dual ⟹ right duo: `t s ∈ s R`. -/
theorem exists_mul_eq_right (hduo : P_84.left R) (hdual : P_91.right R) (s t : R) :
    ∃ c : R, t * s = s * c := by
  have hmem := op_mem_of_dual hdual (Ideal.span {op s}) (t * s) fun y hy => by
    have hys : y * s = 0 := by simpa using hy (op s) (Ideal.mem_span_singleton_self _)
    have hl : y ∈ leftAnnihilator ({s} : Set R) := by simpa using hys
    have := hduo (leftAnnihilator ({s} : Set R))
    have := (leftAnnihilator ({s} : Set R)).mul_mem_right t hl
    simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq] at this
    rw [← mul_assoc, this]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨unop c, by simpa using congrArg unop hc.symm⟩

/-- A maximal two-sided ideal `m` and a nonmember: `1 = a + v x` with `a ∈ m`. -/
theorem exists_eq_add_mul_of_not_mem {m : Ideal R} (hm : m.IsMaximal) {x : R} (hx : x ∉ m) :
    ∃ a v : R, a ∈ m ∧ 1 = a + v * x := by
  have htop : m ⊔ Ideal.span {x} = ⊤ :=
    hm.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hx (h ▸ Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self x)))
  have h1 : (1 : R) ∈ m ⊔ Ideal.span {x} := htop ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  exact ⟨a, v, ha, hab.symm⟩

/-- **Step 2.**  For a maximal left ideal `m` some `s ≠ 0` has `r(s) = m` and `l(s)` maximal. -/
theorem exists_elem (hduo : P_84.left R) (hdual : P_91.right R) {m : Ideal R} (hm : m.IsMaximal) :
    ∃ s : R, s ≠ 0 ∧ (∀ x : R, s * x = 0 ↔ x ∈ m) ∧
      (leftAnnihilator ({s} : Set R)).IsMaximal := by
  have := hduo m
  -- `m` as a right ideal
  let B : Ideal Rᵐᵒᵖ :=
    { carrier := {y | unop y ∈ m}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simpa using m.add_mem ha hb
      smul_mem' := fun c y hy => by
        change unop (c * y) ∈ m
        rw [unop_mul]; exact m.mul_mem_right _ hy }
  have hex : ∃ s : R, s ≠ 0 ∧ ∀ x ∈ m, s * x = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := op_mem_of_dual hdual B 1 fun y hy => by
      by_contra hy0
      obtain ⟨x, hx, hxne⟩ := hcon y (by simpa using hy0)
      exact hxne (by simpa using hy (op x) (by simpa [B] using hx))
    exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa [B] using h1))
  obtain ⟨s, hs0, hsm⟩ := hex
  -- `r(s) = m`
  have hr : ∀ x : R, s * x = 0 ↔ x ∈ m := by
    intro x
    refine ⟨fun hx => ?_, hsm x⟩
    by_contra hxm
    obtain ⟨a, v, ha, h1⟩ := exists_eq_add_mul_of_not_mem hm hxm
    obtain ⟨t, ht⟩ := DartLean.DuoIN.duoL hduo s v
    apply hs0
    calc s = s * (a + v * x) := by rw [← h1, mul_one]
      _ = s * a + t * (s * x) := by rw [mul_add, ← mul_assoc, ht, mul_assoc]
      _ = 0 := by rw [hsm a ha, hx, mul_zero, add_zero]
  refine ⟨s, hs0, hr, MinInjKasch.isMaximal_leftAnnihilator_of_isAtom
    (MinInjKasch.isAtom_span_of_forall hs0 fun y hy => ?_)⟩
  obtain ⟨u, hu⟩ := exists_mul_eq_right hduo hdual s y
  have hum : u ∉ m := fun h => hy (by rw [hu, (hr u).2 h])
  obtain ⟨a, v, ha, h1⟩ := exists_eq_add_mul_of_not_mem hm hum
  obtain ⟨w, hw⟩ := DartLean.DuoIN.duoL hduo s v
  refine ⟨w, ?_⟩
  calc w * (y * s) = w * s * u := by rw [hu, mul_assoc]
    _ = s * (a + v * u) := by rw [mul_add, (hr a).2 ha, zero_add, ← mul_assoc, hw]
    _ = s := by rw [← h1, mul_one]

end DuoDualKasch

end DartLean
