module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.RingTheorems.T_160

@[expose] public section

universe u

namespace DartLean

/-! # `T_100535` — a commutative FI-injective ring has the unique generator property

**No citation.**  The argument is original to this project, simplified here: in the commutative
case the two multipliers can be written down.

* Let `Ra = Rb`, `a = v b`, `b = w a`.  Take `K` maximal with `K ∩ Rb = 0`, so `Rb ⊕ K` is
  essential.  FI applied to the projection `K ⊕ Rb → Rb` gives `c` with
  `Kc = 0`, `bc = b`; `l(c²) = l(c)` by maximality, so P-injectivity gives `c = c²y`, and
  `e = cy` is an idempotent with `be = b`, `Ke = 0`.
* `u = ve + (1 - e)` and `u' = we + (1 - e)` satisfy `bu = a`, `au' = b` and fix `K`, so
  `u'u - 1` kills the essential ideal `Rb ⊕ K`: it is singular, hence in `J(R)`
  (`Z(R) = J(R)` for a P-injective ring, Nicholson–Yousif *QF Rings* Thm 5.14).  So `u'u` is a
  unit, hence so is `u`, and `a = ub`. -/

namespace FICommUGP

variable {R : Type u} [Ring R]

/-- **A commutative left FI-injective ring is (left) UGP.** -/
theorem p157_of_comm_of_p108_left (hcomm : ∀ x y : R, x * y = y * x) (h : P_108.left R) :
    P_157.left R := by
  have hpi := T_160 h
  have hP := (P_95_iff R).1 hpi
  intro a b hab
  obtain ⟨v, hv⟩ : ∃ v : R, a = v * b := by
    have : a ∈ {x : R | ∃ r : R, x = r * a} := ⟨1, (one_mul a).symm⟩
    rw [hab] at this
    exact this
  obtain ⟨w, hw⟩ : ∃ w : R, b = w * a := by
    have : b ∈ {x : R | ∃ r : R, x = r * b} := ⟨1, (one_mul b).symm⟩
    rw [← hab] at this
    exact this
  set L : Ideal R := Ideal.span {b}
  obtain ⟨K, -, hmax⟩ := exists_maximal_disjoint_of_le (a := (⊥ : Ideal R)) (b := L) (by simp)
  obtain ⟨c, hcK, hcL⟩ :=
    FIInjective.exists_mul_of_disjoint h hmax.1.symm ⟨{b}, by simp [L]⟩
  have hbc : b * c = b := hcL b (Ideal.mem_span_singleton_self b)
  -- `l(c²) ⊆ l(c)`
  have hcc : ∀ x : R, x * (c * c) = 0 → x * c = 0 := by
    set K' : Ideal R := LinearMap.ker (LinearMap.mulRight R (c * c))
    have hdisj : Disjoint L K' := by
      rw [Submodule.disjoint_def]
      intro x hxL hxK
      have hx : x * (c * c) = 0 := hxK
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hxL
      rwa [smul_eq_mul, ← mul_assoc, mul_assoc s b c, hbc, mul_assoc s b c, hbc] at hx
    have hKK' : K ≤ K' := by
      intro x hx
      change x * (c * c) = 0
      rw [← mul_assoc, hcK x hx, zero_mul]
    intro x hx
    exact hcK x (hmax.2 hdisj hKK' hx)
  obtain ⟨y, hy⟩ := hP (c * c) c hcc
  set e : R := c * y with he_def
  have hbe : b * e = b := by
    have hby : b * y = b := by
      calc b * y = b * c * c * y := by rw [hbc, hbc]
        _ = b * c := by rw [mul_assoc, mul_assoc, ← mul_assoc c c y, ← hy]
        _ = b := hbc
    rw [he_def, ← mul_assoc, hbc, hby]
  have hKe : ∀ k ∈ K, k * e = 0 := fun k hk => by rw [he_def, ← mul_assoc, hcK k hk, zero_mul]
  have hae : a * e = a := by rw [hv, mul_assoc, hbe]
  set u : R := v * e + (1 - e)
  set u' : R := w * e + (1 - e)
  have hbu : b * u = a := by
    rw [mul_add, mul_sub, mul_one, hbe, sub_self, add_zero, ← mul_assoc, hcomm b v, mul_assoc,
      hbe, hv]
  have hau : a * u' = b := by
    rw [mul_add, mul_sub, mul_one, hae, sub_self, add_zero, ← mul_assoc, hcomm a w, mul_assoc,
      hae, hw]
  have hKu : ∀ k ∈ K, k * u = k := fun k hk => by
    rw [mul_add, mul_sub, mul_one, hKe k hk, sub_zero, ← mul_assoc, hcomm k v, mul_assoc,
      hKe k hk, mul_zero, zero_add]
  have hKu' : ∀ k ∈ K, k * u' = k := fun k hk => by
    rw [mul_add, mul_sub, mul_one, hKe k hk, sub_zero, ← mul_assoc, hcomm k w, mul_assoc,
      hKe k hk, mul_zero, zero_add]
  -- `u * u' - 1` kills the essential ideal `Rb ⊕ K`.
  set z : R := u * u' - 1
  have hz : IsEssential (leftAnnihilator {z}) := by
    refine IsEssential.mono ?_ (isEssential_sup_of_maximal_disjoint hmax)
    intro x hx
    rw [mem_leftAnnihilator_singleton]
    obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hl
    have h1 : s • b * (u * u') = s • b := by
      rw [smul_eq_mul, ← mul_assoc, mul_assoc s b u, hbu, mul_assoc, hau]
    have h2 : k * (u * u') = k := by rw [← mul_assoc, hKu k hk, hKu' k hk]
    rw [add_mul, mul_sub, mul_sub, mul_one, mul_one, h1, h2, sub_self, sub_self, add_zero]
  have hzJ : -z ∈ Ring.jacobson R :=
    (Ring.jacobson R).neg_mem (mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi hz)
  obtain ⟨⟨t, t', ht1, ht2⟩, hteq⟩ := isUnit_one_sub_of_mem_jacobson hzJ
  have ht : t = u * u' := by rw [show t = (1 - -z) from hteq]; simp [z]
  subst ht
  refine ⟨u, ⟨⟨u, u' * t', ?_, ?_⟩, rfl⟩, ?_⟩
  · rw [← mul_assoc, ht1]
  · rw [mul_assoc, hcomm t' u, ← mul_assoc, hcomm u' u, ht1]
  · rw [← hbu, hcomm]

end FICommUGP

variable {R : Type u} [Ring R]

/-- A commutative left FI-injective ring is UGP on both sides. -/
theorem T_100535_mirror : P_1 R ∧ P_108.left R → P_157.left R ∧ P_157.right R :=
  fun ⟨hc, hfi⟩ =>
    have hl := FICommUGP.p157_of_comm_of_p108_left (fun x y => hc.is_comm.comm x y) hfi
    ⟨hl, (RingProperty.left_iff_right_of_isMulCommutative hc).1 hl⟩

/-- **T_100535** (side codes `0 ∧ 3 ⟹ 1`): *commutative ∧ right FI-injective ⟹ UGP on both sides*.
For a commutative ring the two sides of FI-injectivity coincide. -/
@[dart_ring_theorem]
theorem T_100535 : P_1 R ∧ P_108.right R → P_157.left R ∧ P_157.right R := fun ⟨hc, hfi⟩ =>
  T_100535_mirror ⟨hc, (RingProperty.left_iff_right_of_isMulCommutative hc).2 hfi⟩

end DartLean
