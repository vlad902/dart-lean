module

public import DartLean.Ring
public import DartLean.Slop.Rings.R_112.Regular
public import DartLean.Slop.Rings.R_112.Properties
import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

namespace DartLean

/-! # Units, nilpotents and zero divisors of `RING_000112 = ℚ⟨a, b⟩/(a²)`

The nilpotents and zero divisors are described through the zero-product theorem
`R_112.mul_a_and_a_mul_eq_zero`: the nilpotents are `Ra ∩ aR` and the zero divisors are
`Ra ∪ aR`.  The units are `ℚˣ + (Ra ∩ aR)`. -/

/-- **Nilpotents of `R_112`** are `Ra ∩ aR`. -/
@[dart_ring_fact]
theorem R_112_nilpotents_eq :
    nilpotents R_112 =
      Set.range (fun r : R_112 => r * R_112.a) ∩ Set.range (fun r : R_112 => R_112.a * r) := by
  ext x
  constructor
  · rintro ⟨n, hn⟩
    by_cases hx : x = 0
    · subst hx
      exact ⟨⟨0, zero_mul _⟩, ⟨0, mul_zero _⟩⟩
    · classical
      have hex : ∃ n, x ^ n = 0 := ⟨n, hn⟩
      have hk0 : x ^ Nat.find hex = 0 := Nat.find_spec hex
      obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
        rw [h0, pow_zero] at hk0
        exact one_ne_zero hk0
      have hmne : x ^ m ≠ 0 := by
        intro h
        have := Nat.find_min' hex h
        omega
      rw [hm] at hk0
      have h1 : x * x ^ m = 0 := by rw [← pow_succ']; exact hk0
      have h2 : x ^ m * x = 0 := by rw [← pow_succ]; exact hk0
      obtain ⟨h1a, -⟩ := R_112.mul_a_and_a_mul_eq_zero h1 hx hmne
      obtain ⟨-, h2a⟩ := R_112.mul_a_and_a_mul_eq_zero h2 hmne hx
      obtain ⟨u, hu⟩ := R_112.eq_mul_a_of_mul_a_eq_zero h1a
      obtain ⟨v, hv⟩ := R_112.eq_a_mul_of_a_mul_eq_zero h2a
      exact ⟨⟨u, hu.symm⟩, ⟨v, hv.symm⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    refine ⟨2, ?_⟩
    have : x * x = 0 := by
      simp only [] at hr hs
      calc x * x = (r * R_112.a) * (R_112.a * s) := by rw [hr, hs]
        _ = 0 := by rw [mul_assoc, ← mul_assoc R_112.a, R_112.a_mul_a]; simp
    rw [pow_two]; exact this

/-- **Zero divisors of `R_112`** are `Ra ∪ aR`. -/
@[dart_ring_fact]
theorem R_112_zeroDivisors_eq :
    zeroDivisors R_112 =
      Set.range (fun r : R_112 => r * R_112.a) ∪ Set.range (fun r : R_112 => R_112.a * r) := by
  ext x
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · subst hx0
      exact Or.inl ⟨0, zero_mul _⟩
    · rw [Set.mem_ofPred_eq, mem_nonZeroDivisors_iff] at hx
      simp only [not_and_or, not_forall] at hx
      rcases hx with ⟨s, hs, hs0⟩ | ⟨s, hs, hs0⟩
      · obtain ⟨h, -⟩ := R_112.mul_a_and_a_mul_eq_zero hs hx0 hs0
        obtain ⟨u, hu⟩ := R_112.eq_mul_a_of_mul_a_eq_zero h
        exact Or.inl ⟨u, hu.symm⟩
      · obtain ⟨-, h⟩ := R_112.mul_a_and_a_mul_eq_zero hs hs0 hx0
        obtain ⟨u, hu⟩ := R_112.eq_a_mul_of_a_mul_eq_zero h
        exact Or.inr ⟨u, hu.symm⟩
  · intro hx
    rw [Set.mem_ofPred_eq, mem_nonZeroDivisors_iff]
    rintro h
    rcases hx with ⟨r, hr⟩ | ⟨r, hr⟩ <;> simp only [] at hr <;> subst hr
    · exact R_112.a_ne_zero (h.1 R_112.a (by rw [mul_assoc, R_112.a_mul_a, mul_zero]))
    · refine R_112.a_ne_zero (h.2 R_112.a ?_)
      rw [← mul_assoc, R_112.a_mul_a, zero_mul]

namespace R_112

/-- **`ℚ ⊕ R·b` has only scalar units.**  If `(c + s·b)·q = 1` with `q ∈ ℚ ⊕ R·b`, then `s = 0`:
a longest word of `c + s·b` that is nonempty ends in `b`, so concatenating it with a longest word
of `q` creates no `aa`, and its coefficient in the product cannot cancel. -/
theorem eq_zero_of_const_add_mul_b_mul_eq_one {c c' : ℚ} {s s' : R_112}
    (h : (algebraMap ℚ R_112 c + s * R_112.b) * (algebraMap ℚ R_112 c' + s' * R_112.b) = 1) :
    s = 0 := by
  set p := algebraMap ℚ R_112 c + s * R_112.b with hp
  set q := algebraMap ℚ R_112 c' + s' * R_112.b
  by_contra hs
  have hsb : s * R_112.b ≠ 0 := fun h0 => hs (mul_b_eq_zero h0)
  obtain ⟨w, hw⟩ := support_nonempty hsb
  have hwlast : w.getLast? = some 1 := (Finsupp.mem_supported ℚ _).1 (ev_mul_b_mem s) hw
  have hev_p : ∀ u : Word, u ≠ [] → ev p u = ev (s * R_112.b) u := by
    intro u hu
    rw [hp, ev_add, ev_algebraMap, Finsupp.add_apply, Finsupp.single_apply,
      ite_eq_right (Ne.symm hu), zero_add]
  have hwne : w ≠ [] := by rintro rfl; simp at hwlast
  have hwp : w ∈ (ev p).support := by
    rw [Finsupp.mem_support_iff, hev_p w hwne]; exact Finsupp.mem_support_iff.mp hw
  have hp0 : p ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact zero_ne_one h
  have hq0 : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact zero_ne_one h
  obtain ⟨w₀, hw₀, hw₀max⟩ := Finset.exists_max_image (ev p).support List.length
    (support_nonempty hp0)
  obtain ⟨w₁, hw₁, hw₁max⟩ := Finset.exists_max_image (ev q).support List.length
    (support_nonempty hq0)
  have hw₀ne : w₀ ≠ [] := by
    rintro rfl
    have := hw₀max w hwp
    simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at this
    exact hwne this
  have hw₀sb : w₀ ∈ (ev (s * R_112.b)).support := by
    rw [Finsupp.mem_support_iff, ← hev_p w₀ hw₀ne]; exact Finsupp.mem_support_iff.mp hw₀
  have hlast : w₀.getLast? = some 1 := (Finsupp.mem_supported ℚ _).1 (ev_mul_b_mem s) hw₀sb
  have hc := ev_mul_coeff (uniq_of_max hw₀max hw₁max)
    (reduced_append_of_getLast_ne (reduced_of_mem_support_ev hw₀)
      (reduced_of_mem_support_ev hw₁) (by rw [hlast]; decide))
  rw [h, ev_one, Finsupp.single_apply, ite_eq_right (by simp [hw₀ne])] at hc
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hw₀) (Finsupp.mem_support_iff.mp hw₁) hc.symm

/-- For an inverse pair `u, v`, the element `a·v·a` vanishes: `x := v·a·u` squares to zero, so the
zero-product theorem puts `x` in `aR`, i.e. `a·x = 0`. -/
theorem a_mul_mul_a_eq_zero_of_inv {u v : R_112} (huv : u * v = 1) :
    R_112.a * v * R_112.a = 0 := by
  have hx : (v * R_112.a * u) * (v * R_112.a * u) = 0 := by
    calc (v * R_112.a * u) * (v * R_112.a * u) = v * R_112.a * (u * v) * R_112.a * u := by
          noncomm_ring
      _ = 0 := by rw [huv, mul_one, mul_assoc v, R_112.a_mul_a]; simp
  have hax : R_112.a * (v * R_112.a * u) = 0 := by
    by_cases hx0 : v * R_112.a * u = 0
    · rw [hx0, mul_zero]
    · exact (mul_a_and_a_mul_eq_zero hx hx0 hx0).2
  calc R_112.a * v * R_112.a = R_112.a * (v * R_112.a * u) * v := by
        rw [show R_112.a * (v * R_112.a * u) * v = R_112.a * v * R_112.a * (u * v) by
          noncomm_ring, huv, mul_one]
    _ = 0 := by rw [hax, zero_mul]

/-- **Right side of the unit theorem.**  If `u·v = 1`, then `u·a = c·a` for a
scalar `c`.  Write `u = p + t·a`, `v = q + t'·a` with `p, q ∈ ℚ ⊕ R·b` (`decomp_right`).  Then
`u·a = p·a`, and `a = u·v·a = p·q·a + t·(a·v·a) = p·q·a`, so `p·q = 1` by injectivity of right
multiplication by `a` on `ℚ ⊕ R·b`; hence `p` is a scalar. -/
theorem mul_a_eq_algebraMap_mul_a_of_inv {u v : R_112} (huv : u * v = 1) :
    ∃ c : ℚ, u * R_112.a = algebraMap ℚ R_112 c * R_112.a := by
  obtain ⟨c, s, t, hu⟩ := decomp_right u
  obtain ⟨c', s', t', hv⟩ := decomp_right v
  have hava : R_112.a * v * R_112.a = 0 := a_mul_mul_a_eq_zero_of_inv huv
  have haqa : R_112.a * (algebraMap ℚ R_112 c' + s' * R_112.b) * R_112.a = 0 := by
    have : R_112.a * (algebraMap ℚ R_112 c' + s' * R_112.b) * R_112.a
        = R_112.a * v * R_112.a - R_112.a * t' * (R_112.a * R_112.a) := by
      rw [hv]; noncomm_ring
    rw [this, hava, R_112.a_mul_a]; simp
  set P := algebraMap ℚ R_112 c + s * R_112.b with hP
  set Q := algebraMap ℚ R_112 c' + s' * R_112.b with hQ
  have hpq : P * Q * R_112.a = R_112.a := by
    have key : (P + t * R_112.a) * (Q + t' * R_112.a) * R_112.a
        = P * Q * R_112.a + P * t' * (R_112.a * R_112.a) + t * (R_112.a * Q * R_112.a)
          + t * R_112.a * t' * (R_112.a * R_112.a) := by noncomm_ring
    calc P * Q * R_112.a = (P + t * R_112.a) * (Q + t' * R_112.a) * R_112.a := by
          rw [key, R_112.a_mul_a, haqa]; simp
      _ = u * v * R_112.a := by rw [hu, hv]
      _ = R_112.a := by rw [huv, one_mul]
  -- `1 - p·q ∈ ℚ ⊕ R·b` is killed by right multiplication by `a`.
  have hexp : 1 - P * Q = algebraMap ℚ R_112 (1 - c * c')
      + (-(algebraMap ℚ R_112 c * s' + s * algebraMap ℚ R_112 c' + s * R_112.b * s'))
        * R_112.b := by
    rw [map_sub, map_one, map_mul]
    calc 1 - P * Q = 1 - (algebraMap ℚ R_112 c * algebraMap ℚ R_112 c'
          + algebraMap ℚ R_112 c * s' * R_112.b + s * (R_112.b * algebraMap ℚ R_112 c')
          + s * R_112.b * s' * R_112.b) := by rw [hP, hQ]; noncomm_ring
      _ = 1 - (algebraMap ℚ R_112 c * algebraMap ℚ R_112 c'
          + algebraMap ℚ R_112 c * s' * R_112.b + s * (algebraMap ℚ R_112 c' * R_112.b)
          + s * R_112.b * s' * R_112.b) := by rw [Algebra.commutes c' R_112.b]
      _ = _ := by noncomm_ring
  have hzero := eq_zero_of_const_add_mul_b_mul_a
    (by rw [← hexp, sub_mul, one_mul, hpq, sub_self])
  rw [← hexp, sub_eq_zero] at hzero
  have hs0 : s = 0 :=
    eq_zero_of_const_add_mul_b_mul_eq_one (c := c) (c' := c') (s' := s') hzero.symm
  refine ⟨c, ?_⟩
  rw [hu, hP, hs0, zero_mul, add_zero, add_mul, mul_assoc t, R_112.a_mul_a, mul_zero, add_zero]

/-- **Left side of the unit theorem**, by word reversal. -/
theorem a_mul_eq_algebraMap_mul_a_of_inv {u v : R_112} (hvu : v * u = 1) :
    ∃ c : ℚ, R_112.a * u = algebraMap ℚ R_112 c * R_112.a := by
  have h1 : rev u * rev v = 1 := by rw [← rev_mul, hvu, rev_one]
  obtain ⟨c, hc⟩ := mul_a_eq_algebraMap_mul_a_of_inv h1
  refine ⟨c, ?_⟩
  have := congrArg rev hc
  rwa [rev_mul, rev_mul, rev_rev, rev_a, rev_algebraMap, ← Algebra.commutes] at this

theorem eps_a : eps R_112.a = 0 := eps_gen 0

end R_112

/-- **Units of `R_112`** are `ℚˣ + (Ra ∩ aR)`: a nonzero scalar plus a nilpotent
(`R_112_nilpotents_eq`).  Conversely `N = Ra ∩ aR` has square zero, so `c + n` has inverse
`c⁻¹ - c⁻²·n`. -/
@[dart_ring_fact]
theorem R_112_units_eq :
    units R_112 = {u | ∃ c : ℚ, c ≠ 0 ∧ ∃ n ∈ Set.range (fun r : R_112 => r * R_112.a) ∩
      Set.range (fun r : R_112 => R_112.a * r), u = algebraMap ℚ R_112 c + n} := by
  ext u
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨c, hc⟩ := R_112.mul_a_eq_algebraMap_mul_a_of_inv w.mul_inv
    obtain ⟨c', hc'⟩ := R_112.a_mul_eq_algebraMap_mul_a_of_inv w.inv_mul
    set u : R_112 := (w : R_112)
    have hr : (u - algebraMap ℚ R_112 c) * R_112.a = 0 := by rw [sub_mul, hc, sub_self]
    obtain ⟨r, hr'⟩ := R_112.eq_mul_a_of_mul_a_eq_zero hr
    have hl : R_112.a * (u - algebraMap ℚ R_112 c') = 0 := by
      rw [mul_sub, hc', Algebra.commutes, sub_self]
    obtain ⟨r', hl'⟩ := R_112.eq_a_mul_of_a_mul_eq_zero hl
    have hepsc : R_112.eps u = c := by
      have := congrArg R_112.eps hr'
      rw [map_sub, map_mul, R_112.eps_a, mul_zero, AlgHom.commutes, sub_eq_zero] at this
      exact this
    have hepsc' : R_112.eps u = c' := by
      have := congrArg R_112.eps hl'
      rw [map_sub, map_mul, R_112.eps_a, zero_mul, AlgHom.commutes, sub_eq_zero] at this
      exact this
    have hcc : c = c' := hepsc.symm.trans hepsc'
    subst hcc
    refine ⟨c, ?_, u - algebraMap ℚ R_112 c, ⟨⟨r, hr'.symm⟩, ⟨r', hl'.symm⟩⟩, by abel⟩
    intro h0
    have h1 := congrArg R_112.eps (w.mul_inv)
    rw [map_mul, map_one] at h1
    change R_112.eps u * _ = 1 at h1
    rw [hepsc, h0, zero_mul] at h1
    exact zero_ne_one h1
  · rintro ⟨c, hc, n, ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩, rfl⟩
    have hnn : (r * R_112.a) * (r * R_112.a) = 0 := by
      simp only [] at hs
      calc r * R_112.a * (r * R_112.a) = r * R_112.a * (R_112.a * s) := by rw [hs]
        _ = r * (R_112.a * R_112.a) * s := by noncomm_ring
        _ = 0 := by rw [R_112.a_mul_a]; simp
    have hu : IsUnit (algebraMap ℚ R_112 c) :=
      (isUnit_iff_ne_zero.mpr hc).map (algebraMap ℚ R_112)
    exact IsNilpotent.isUnit_add_left_of_commute ⟨2, by rw [pow_two]; exact hnn⟩ hu
      (Algebra.commutes c _).symm

end DartLean
