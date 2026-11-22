module

public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.Duo.DuoINLocal

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_101106` — left duo ∧ right dual ∧ semilocal ⟹ left Kasch

**Citation.**  None; this project's own proof.

**Proof.**
1. Left duo: every left ideal is two-sided, so `sR ⊆ Rs`.  Right dual (`K = r(l(K))` for every
   right ideal `K`) and left duo give `Rs ⊆ sR`: `l(s)` is two-sided, so `r(l(s)) = sR` is a left
   ideal.  Every maximal left ideal `m` is two-sided.
2. Right duality at the right ideal `m`: `r(l(m)) = m ≠ R`, so some `s ≠ 0` has `s m = 0`.  Then
   `r(s) = m` (if `s x = 0` with `x ∉ m`, write `1 = a + v x`, `a ∈ m`; `s v = t s`, so
   `s = s v x = t s x = 0`), and `Rs` is a minimal left ideal (`y s ≠ 0` gives `y s = s u`
   with `u ∉ m`; `1 = a + v u`, `s v = w s`, so `s = s v u = w y s`), hence `l(s)` is a
   maximal left ideal.
3. `m ↦ l(s_m)` is injective on maximal left ideals: if `l(s_m) = l(s_n)`, right duality at
   `s_n R` gives `s_m = s_n c`; for `x ∈ n`, `c x ∈ n`, so `s_m x = 0`, `x ∈ m`, and `n = m`.
4. Semilocal: there are finitely many cores `{x | xR ⊆ m}` of maximal left ideals, and the core
   of a two-sided `m` is `m` itself.  So the injection of step 3 is a bijection, and every maximal
   left ideal is `l(s)` with `s ≠ 0`: `R` is left Kasch. -/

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

/-- **T_101106, core.** -/
theorem P_81_left (hduo : P_84.left R) (hdual : P_91.right R) (h24 : P_24 R) : P_81.left R := by
  classical
  let Max := {m : Ideal R // m.IsMaximal}
  have hch : ∀ m : Max, ∃ s : R, s ≠ 0 ∧ (∀ x : R, s * x = 0 ↔ x ∈ m.val) ∧
      (leftAnnihilator ({s} : Set R)).IsMaximal := fun m => exists_elem hduo hdual m.property
  choose s hs0 hsr hsl using hch
  let F : Max → Max := fun m => ⟨leftAnnihilator {s m}, hsl m⟩
  have hFinj : Function.Injective F := by
    intro m n hmn
    have hl : ∀ y : R, y * s m = 0 ↔ y * s n = 0 := fun y => by
      have := congrArg (fun p : Max => y ∈ p.val) hmn
      simpa [F] using this
    have hmem := op_mem_of_dual hdual (Ideal.span {op (s n)}) (s m) fun y hy =>
      (hl y).2 (by simpa using hy (op (s n)) (Ideal.mem_span_singleton_self _))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    have hc' : s m = s n * unop c := by simpa using congrArg unop hc.symm
    have hnm : n.val ≤ m.val := fun x hx => by
      rw [← hsr m, hc', mul_assoc, (hsr n _).2 (n.val.mul_mem_left _ hx)]
    exact (Subtype.ext (n.property.eq_of_le m.property.ne_top hnm)).symm
  -- finitely many maximal left ideals
  have hfin : Finite Max := by
    set S := {P : Set R | ∃ m : Ideal R, m.IsMaximal ∧ P = {x | ∀ r, x * r ∈ m}}
    have : Finite S := (MinInjKasch.finite_setOf_coreL h24).to_subtype
    have hcore : ∀ m : Max, (m.val : Set R) = {x | ∀ r, x * r ∈ m.val} := fun m => by
      have := hduo m.val
      ext x
      exact ⟨fun hx r => m.val.mul_mem_right r hx, fun hx => by simpa using hx 1⟩
    refine Finite.of_injective (fun m : Max => (⟨(m.val : Set R), m.val, m.property, hcore m⟩ : S)) ?_
    intro m n h
    exact Subtype.ext (SetLike.coe_injective (congrArg Subtype.val h))
  have hFsurj : Function.Surjective F := Finite.injective_iff_surjective.1 hFinj
  refine p81_left_of_forall_isMaximal_ann fun m hm => ?_
  obtain ⟨n, hn⟩ := hFsurj ⟨m, hm⟩
  refine ⟨s n, hs0 n, fun x hx => ?_⟩
  have : x ∈ (F n).val := by rw [hn]; exact hx
  simpa [F] using this

end DuoDualKasch

variable {R : Type u} [Ring R]

/-- **T_101106** (matching `T_101106/LOG.yaml`, side codes `2:84 ∧ 3:91 ∧ 0:24 ⟹ 2:81`):
*left duo ∧ right dual ∧ semilocal ⟹ left Kasch.* -/
@[dart_ring_theorem]
theorem T_101106 : P_84.left R ∧ P_91.right R ∧ P_24 R → P_81.left R :=
  fun ⟨hduo, hdual, h24⟩ => DuoDualKasch.P_81_left hduo hdual h24

/-- **T_101106, mirror** (`3:84 ∧ 2:91 ∧ 0:24 ⟹ 3:81`). -/
theorem T_101106_mirror : P_84.right R ∧ P_91.left R ∧ P_24 R → P_81.right R :=
  fun ⟨hduo, hdual, h24⟩ => T_101106 (R := Rᵐᵒᵖ)
    ⟨hduo, RingProperty.right_op_of_left R hdual, P_24.symmetric h24⟩

end DartLean
