module

public import DartLean.RingProperties.P_65.Def
public import DartLean.RingProperties.P_113.Def
public import DartLean.Slop.RingProperties.P_27.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100246` — a principal ideal domain of stable range one is Euclidean

**Citation** (`T_100246/CITE.yaml`): D. Estes and J. Ohm, *Stable range in commutative rings*,
J. Algebra 7 (1967), Theorem 5.3, p. 350: a principal ideal domain of stable range one is
Euclidean.

**Statement vs entry:** same row.  Only the left-hand PID hypothesis is used (for a commutative
ring the two sides coincide).

**Proof** (a variant of Estes–Ohm's, with the well-founded relation "proper divisor" in place of
a counting norm).  Let `b ≠ 0` and `(a, b) = (g)`; write `a = g a'`, `b = g b'`, `g = x a + y b`,
so `x a' + y b' = 1` after cancelling `g`.  Stable range one gives `z` with `a' + z y b'` a unit,
so `a + d b` (`d = z y`) is an associate of `g` and hence divides `b`.  If `b ∣ a` take remainder
`0`; otherwise the remainder `a + d b = a - b (-d)` is a *proper* divisor of `b`.  The relation
`r x y :⟺ y ≠ 0 ∧ (x = 0 ∨ x is a proper divisor of y)` is well founded because a PID satisfies
ACC on principal ideals (`WfDvdMonoid`); it is bounded by the `ℕ`-valued `size` (number of prime
factors `+ 1`), as `P_113` requires. -/

namespace EstesOhm

variable {R : Type u} [CommRing R]

/-- The Euclidean relation: `x` is `0` or a proper divisor of the nonzero `y`. -/
def rel (x y : R) : Prop := y ≠ 0 ∧ (x = 0 ∨ DvdNotUnit x y)

theorem rel_wellFounded [WfDvdMonoid R] : WellFounded (rel (R := R)) := by
  have h0 : Acc (rel (R := R)) 0 := ⟨_, fun z hz ↦ (hz.1 rfl).elim⟩
  refine ⟨fun y ↦ ?_⟩
  induction y using (wellFounded_dvdNotUnit (α := R)).induction with
  | _ y ih =>
    refine ⟨_, fun x hx ↦ ?_⟩
    rcases hx.2 with rfl | hd
    · exact h0
    · exact ih x hd

/-- The division step of Estes–Ohm. -/
theorem exists_div [IsDomain R] [IsPrincipalIdealRing R]
    (hsr : ∀ a b x : R, x * a + b = 1 → ∃ y : R, IsUnit (a + y * b)) (a : R) {b : R}
    (hb : b ≠ 0) : ∃ q : R, rel (a - b * q) b := by
  by_cases hba : b ∣ a
  · obtain ⟨q, rfl⟩ := hba
    exact ⟨q, hb, Or.inl (sub_self _)⟩
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.span ({a, b} : Set R))).principal
  have hga : g ∣ a := Ideal.mem_span_singleton.mp (by
    rw [← Ideal.submodule_span_eq, ← hg]; exact Ideal.subset_span (by simp))
  have hgb : g ∣ b := Ideal.mem_span_singleton.mp (by
    rw [← Ideal.submodule_span_eq, ← hg]; exact Ideal.subset_span (by simp))
  have hgmem : g ∈ Ideal.span ({a, b} : Set R) := by
    rw [hg]; exact Submodule.mem_span_singleton_self g
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp hgmem
  obtain ⟨a', rfl⟩ := hga
  obtain ⟨b', rfl⟩ := hgb
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hb
  have h1 : x * a' + y * b' = 1 := by
    apply mul_left_cancel₀ hg0
    linear_combination hxy
  obtain ⟨z, hz⟩ := hsr a' (y * b') x h1
  have hdiv : g * a' + z * y * (g * b') ∣ g * b' := by
    obtain ⟨u, hu⟩ := hz
    refine ⟨↑u⁻¹ * b', ?_⟩
    have : g * a' + z * y * (g * b') = g * u := by rw [hu]; ring
    rw [this, mul_assoc, ← mul_assoc (u : R), Units.mul_inv, one_mul]
  refine ⟨-(z * y), hb, Or.inr (dvdNotUnit_of_dvd_of_not_dvd ?_ fun h ↦ hba ?_)⟩
  · convert hdiv using 1; ring
  · have : g * b' ∣ g * a' - g * b' * -(z * y) + g * b' * -(z * y) :=
      dvd_add h (dvd_mul_right _ _)
    simpa using this

open Classical in
/-- A PID of stable range one carries a Euclidean structure. -/
@[instance_reducible]
noncomputable def isEuclideanDomain [IsDomain R] [IsPrincipalIdealRing R]
    (hsr : ∀ a b x : R, x * a + b = 1 → ∃ y : R, IsUnit (a + y * b)) : IsEuclideanDomain R where
  nontrivial := inferInstance
  quotient a b := if hb : b = 0 then 0 else (exists_div hsr a hb).choose
  remainder a b := a - b * (if hb : b = 0 then 0 else (exists_div hsr a hb).choose)
  quotient_zero a := by simp
  quotient_mul_add_remainder_eq a b := by ring
  r := rel
  r_wellFounded := rel_wellFounded
  remainder_lt a b hb := by
    simp only [hb, dite_false]
    exact (exists_div hsr a hb).choose_spec
  mul_left_not_lt a b hb := by
    rintro ⟨ha, h⟩
    rcases h with h | ⟨-, c, hc, hac⟩
    · exact mul_ne_zero ha hb h
    · refine hc (IsUnit.of_mul_eq_one b (mul_left_cancel₀ ha ?_))
      rw [mul_one, mul_comm c b, ← mul_assoc]
      exact hac.symm

open Classical in
/-- An `ℕ`-valued bound for `rel`: `0 ↦ 0` and `x ≠ 0 ↦` (number of prime factors) `+ 1`. -/
noncomputable def size [IsDomain R] [UniqueFactorizationMonoid R] (x : R) : ℕ :=
  if x = 0 then 0 else (UniqueFactorizationMonoid.factors x).card + 1

theorem size_lt_of_rel [IsDomain R] [UniqueFactorizationMonoid R] {x y : R} (h : rel x y) :
    size x < size y := by
  obtain ⟨hy, hx | ⟨hx0, c, hc, rfl⟩⟩ := h
  · simp [size, hx, hy]
  · have hc0 : c ≠ 0 := by rintro rfl; simp at hy
    have hcard := Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_mul hx0 hc0)
    have hpos : 0 < (UniqueFactorizationMonoid.factors c).card :=
      Multiset.card_pos.mpr ((UniqueFactorizationMonoid.factors_pos hc0).mpr hc).ne'
    simp only [size, hx0, hy, ite_false, hcard, Multiset.card_add]
    omega

end EstesOhm

variable {R : Type u} [Ring R]

/-- **T_100246**: commutative ∧ principal ideal domain (both sides) ∧ stable range one ⟹ Euclidean
domain. -/
@[dart_ring_theorem]
theorem T_100246 : P_1 R ∧ (P_65.left R ∧ P_65.right R) ∧ P_27 R → P_113 R := by
  rintro ⟨hcomm, ⟨⟨hdom, hpid⟩, -⟩, hsr⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have : IsDomain R := hdom
  have : IsPrincipalIdealRing R := hpid
  exact ⟨hcomm, EstesOhm.isEuclideanDomain hsr, EstesOhm.size, fun _ _ h => EstesOhm.size_lt_of_rel h⟩

end DartLean
