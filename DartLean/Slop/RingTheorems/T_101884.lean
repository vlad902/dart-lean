module

public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingTheorems.T_460
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

universe u

namespace DartLean

/-! # `T_101884` — commutative ∧ CS ⟹ mininjective

**Citation** (`T_101884/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Mininjective rings*,
J. Algebra 187 (1997), p. 573, Proposition 4.12 ("In particular, a commutative min-CS ring is
mininjective"). The paper only needs the min-CS hypothesis (simple ideals essential in summands),
which is implied by CS.

Proof (commutative case, elementwise form of mininjectivity): let `Ra` be a minimal ideal and
`ann a ⊆ ann b`, `b ≠ 0`. CS gives a summand `D` with `Ra ≤ₑ D`, and `1 = d + e'` with `d ∈ D`,
`e' ∈ D'`; as `e' a ∈ D ∩ D' = 0` we get `e' b = 0`, so `b = d b ∈ D`. Hence `Ra` meets `Rb`
nontrivially: `r b = s a ≠ 0`. Then `r a ≠ 0`, minimality of `Ra` gives `u r a = a`, so
`(1 - u r) b = 0` and `b = u r b = a (u s)`. -/

variable {R : Type u} [Ring R]

theorem T_101884_comm (hcomm : ∀ x y : R, x * y = y * x) (hcs : IsCSRing R) (a : R)
    (ha : IsAtom (Ideal.span ({a} : Set R))) (b : R) (hb : ∀ x : R, x * a = 0 → x * b = 0) :
    ∃ c : R, b = a * c := by
  by_cases hb0 : b = 0
  · exact ⟨0, by simp [hb0]⟩
  obtain ⟨D, ⟨D', hc⟩, hess⟩ := hcs (Ideal.span {a})
  have haD : a ∈ D := hess.le (Ideal.subset_span rfl)
  obtain ⟨d, hd, e', he', hde⟩ : ∃ d ∈ D, ∃ e' ∈ D', d + e' = 1 :=
    Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top)
  have he'a : e' * a = 0 := by
    have h1 : e' * a ∈ D := D.mul_mem_left e' haD
    have h2 : e' * a ∈ D' := by rw [hcomm]; exact D'.mul_mem_left a he'
    exact (Submodule.mem_bot R).mp (hc.disjoint.le_bot ⟨h1, h2⟩)
  have hbD : b ∈ D := by
    have : b = d * b := by
      have := hb e' he'a
      calc b = (d + e') * b := by rw [hde, one_mul]
        _ = d * b := by rw [add_mul, this, add_zero]
    rw [this, hcomm]; exact D.mul_mem_left b hd
  have hne : Ideal.span ({b} : Set R) ≠ ⊥ := by simpa using hb0
  obtain ⟨y, hy1, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (hess.2 _ ((Ideal.span_singleton_le_iff_mem _).2 hbD) hne)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hy1).1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hy1).2
  have hra : r * a ≠ 0 := fun h => hy0 (by rw [← hr]; exact hb r h)
  have hle : Ideal.span ({r * a} : Set R) ≤ Ideal.span ({a} : Set R) := by
    exact (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton'.2 ⟨r, rfl⟩)
  have heq : Ideal.span ({r * a} : Set R) = Ideal.span ({a} : Set R) :=
    (ha.le_iff.1 hle).resolve_left fun h => hra (Ideal.span_singleton_eq_bot.1 h)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (heq.symm ▸ Ideal.mem_span_singleton_self a : a ∈ Ideal.span ({r * a} : Set R))
  have h1 : (1 - u * r) * a = 0 := by rw [sub_mul, one_mul, mul_assoc, hu, sub_self]
  have h2 := hb _ h1
  refine ⟨u * s, ?_⟩
  calc b = u * (r * b) := by
        rw [sub_mul, one_mul, mul_assoc] at h2; exact sub_eq_zero.mp h2
    _ = a * (u * s) := by rw [hr, ← hs, hcomm s a, ← mul_assoc, hcomm u a, mul_assoc]

/-- **T_101884, left-handed form**: a commutative ring that is CS is left mininjective. -/
theorem T_101884_left : P_1 R → P_110.left R → P_179.left R := fun h1 h110 => by
  have hcomm : ∀ x y : R, x * y = y * x := fun x y => (h1 : IsMulCommutative R).is_comm.comm x y
  rw [P_179_left_iff_elementwise]
  intro a ha b hb
  exact T_101884_comm hcomm (isCSRing_of_P_110 h110) a ha b hb

/-- **T_101884** (`0:1 ∧ 3:110 ⟹ 3:179`): commutative and CS ⟹ mininjective. -/
@[dart_ring_theorem]
theorem T_101884 : P_1 R ∧ P_110.right R → P_179.right R := fun ⟨h1, h110⟩ =>
  RingProperty.right_of_isMulCommutative h1
    ((RingProperty.left_iff_right_of_isMulCommutative h1).mpr h110 |> T_101884_left h1)

end DartLean
