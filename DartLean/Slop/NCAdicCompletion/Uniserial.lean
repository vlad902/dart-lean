module

public import DartLean.Slop.NCAdicCompletion.Engines

/-! # `I`-adic completions of uniserial domains and chain rings

Three facts about `R̂ = NCAdicCompletion I R` (`I` two-sided):

* `isMulCommutative`: `R̂` is commutative when `R` is (levelwise).
* `isDomain_of_uniserial`: if `R` is a domain whose left ideals are totally ordered and `I ≠ R`,
  then `R̂` is a domain.  *Proof.*  Let `x, y ≠ 0`, with `x` nonzero at level `a` and `y` nonzero
  at level `b`, and let `X, Y ∈ R` lift the levels `b + a`.  Then `X ∉ Iᵃ`, so `Iᵃ ⊆ R X`
  (uniserial), and `I^{b+a} = Iᵇ Iᵃ ⊆ Iᵇ X`.  If `Y X ∈ I^{b+a}` then `Y X = z X` with `z ∈ Iᵇ`,
  and cancelling `X ≠ 0` gives `Y = z ∈ Iᵇ`, a contradiction; so `(y x).val (b + a) ≠ 0`.
  No case split on whether the filtration stabilizes or on `⋂ Iⁿ` is needed.
* `exists_ker_evalRingHom_le`: if the left ideals of `R̂` are totally ordered, every nonzero left
  ideal `J` of `R̂` contains some `ker (R̂ → R ⧸ Iⁿ)`, since `⋂ₙ ker (R̂ → R ⧸ Iⁿ) = 0`.  So every
  proper quotient of `R̂` by a nonzero ideal is a quotient of some `R ⧸ Iⁿ`; this is what makes
  "almost maximal valuation ring" (`P_165`) pass to completions (cf. E. Matlis, *Injective modules
  over Prüfer rings*, Nagoya Math. J. 15 (1959) 57–69: an almost maximal valuation domain is
  maximal iff complete in its ideal topology).

Also `DartLean.left_completion_of_MP_4_of_pow_stable`, the one-ring form of
`MP_13_of_MP_4_of_stable`. -/

@[expose] public section

universe u

namespace NCAdicCompletion

namespace Uniserial

variable {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided]

omit [I.IsTwoSided] in
/-- The completion of a commutative ring is commutative. -/
theorem isMulCommutative (hR : IsMulCommutative R) : IsMulCommutative (NCAdicCompletion I R) :=
  ⟨⟨fun x y ↦ ext fun n ↦ by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.val n)
    rw [val_mul, val_mul, ← ha, ← hb, ← map_mul, ← map_mul, hR.is_comm.comm a b]⟩⟩

omit [I.IsTwoSided] in
theorem exists_val_ne_zero {x : NCAdicCompletion I R} (hx : x ≠ 0) : ∃ n, x.val n ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (ext fun n ↦ h n)

/-- A lift of a level of `x` lies outside every lower power at which `x` is nonzero. -/
theorem lift_notMem_pow {x : NCAdicCompletion I R} {a n : ℕ} (han : a ≤ n) {X : R}
    (hX : Ideal.Quotient.mk _ X = x.val n) (ha : x.val a ≠ 0) : X ∉ I ^ a := by
  intro hmem
  apply ha
  rw [← x.property han, ← hX, transitionMap_ideal_mk, Ideal.Quotient.eq_zero_iff_mem,
    smul_top_eq_pow]
  exact hmem

/-- `Iᵃ ⊆ R X` gives `I^{b+a} ⊆ Iᵇ X` elementwise. -/
theorem exists_eq_mul_of_mem_pow_add {X : R} {a b : ℕ} (hT : I ^ a ≤ Ideal.span {X}) {w : R}
    (hw : w ∈ I ^ (b + a)) : ∃ z ∈ I ^ b, w = z * X := by
  rw [Ideal.IsTwoSided.pow_add] at hw
  refine Submodule.smul_induction_on (p := fun w ↦ ∃ z ∈ I ^ b, w = z * X)
    (show w ∈ I ^ b • I ^ a from hw) (fun p hp q hq ↦ ?_) (fun w₁ w₂ h₁ h₂ ↦ ?_)
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hT hq)
    exact ⟨p * r, Ideal.mul_mem_right _ _ hp, by rw [smul_eq_mul, ← hr, mul_assoc]⟩
  · obtain ⟨z₁, hz₁, rfl⟩ := h₁
    obtain ⟨z₂, hz₂, rfl⟩ := h₂
    exact ⟨z₁ + z₂, Submodule.add_mem _ hz₁ hz₂, (add_mul _ _ _).symm⟩

variable {I}

/-- **No zero divisors in the completion of a uniserial domain.** -/
theorem mul_ne_zero_of_uniserial [NoZeroDivisors R] (hchain : ∀ J K : Ideal R, J ≤ K ∨ K ≤ J)
    {x y : NCAdicCompletion I R} (hx : x ≠ 0) (hy : y ≠ 0) : y * x ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_val_ne_zero I hx
  obtain ⟨b, hb⟩ := exists_val_ne_zero I hy
  obtain ⟨X, hX⟩ := Ideal.Quotient.mk_surjective (x.val (b + a))
  obtain ⟨Y, hY⟩ := Ideal.Quotient.mk_surjective (y.val (b + a))
  have hXa : X ∉ I ^ a := lift_notMem_pow I (by omega) hX ha
  have hYb : Y ∉ I ^ b := lift_notMem_pow I (by omega) hY hb
  have hT : I ^ a ≤ Ideal.span {X} := by
    rcases hchain (I ^ a) (Ideal.span {X}) with h | h
    · exact h
    · exact (hXa (h (Ideal.mem_span_singleton_self X))).elim
  intro h0
  have hv : (y * x).val (b + a) = 0 := by rw [h0]; rfl
  rw [val_mul, ← hX, ← hY, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, smul_top_eq_pow] at hv
  obtain ⟨z, hz, hzX⟩ := exists_eq_mul_of_mem_pow_add I hT hv
  have hX0 : X ≠ 0 := fun h ↦ hXa (h ▸ Submodule.zero_mem _)
  have hsub : (Y - z) * X = 0 := by rw [sub_mul, hzX, sub_self]
  rcases mul_eq_zero.mp hsub with h | h
  · exact hYb (by rw [sub_eq_zero.mp h]; exact hz)
  · exact hX0 h

variable (I)

/-- **The completion of a (left) uniserial domain at a proper ideal is a domain.** -/
theorem isDomain_of_uniserial [IsDomain R] (hchain : ∀ J K : Ideal R, J ≤ K ∨ K ≤ J)
    (hI : I ≠ ⊤) : IsDomain (NCAdicCompletion I R) := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : Nontrivial (NCAdicCompletion I R) := (evalOneRingHom_surjective I).nontrivial
  have : NoZeroDivisors (NCAdicCompletion I R) := ⟨fun {x y} h ↦ by
    by_contra hne
    push Not at hne
    exact mul_ne_zero_of_uniserial hchain hne.2 hne.1 h⟩
  exact NoZeroDivisors.to_isDomain _

omit [I.IsTwoSided] in
/-- **Nonzero ideals of a uniserial completion are open.**  If the left ideals of `R̂` are totally
ordered, every nonzero left ideal contains the kernel of some `R̂ → R ⧸ Iⁿ`. -/
theorem exists_ker_evalRingHom_le
    (hchain : ∀ J K : Ideal (NCAdicCompletion I R), J ≤ K ∨ K ≤ J)
    {J : Ideal (NCAdicCompletion I R)} (hJ : J ≠ ⊥) : ∃ n, RingHom.ker (evalRingHom I n) ≤ J := by
  by_contra h
  push Not at h
  refine hJ (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot _).mpr (ext fun n ↦ ?_))
  rcases hchain (RingHom.ker (evalRingHom I n)) J with h' | h'
  · exact (h n h').elim
  · exact RingHom.mem_ker.mp (h' hx)

end Uniserial

end NCAdicCompletion

namespace DartLean

open _root_.NCAdicCompletion

/-- One-ring form of `MP_13_of_MP_4_of_stable`: if `P` passes to proper quotients, `P.left A`, and
the powers of the proper two-sided ideal `I` stabilize, then `P.left Â`. -/
theorem left_completion_of_MP_4_of_pow_stable {P : RingProperty} (h4 : MP_4.{u} P) {A : Type u}
    [Ring A] (I : Ideal A) [I.IsTwoSided] (hI : I ≠ ⊤) (hA : P.left A) (N : ℕ)
    (hN : ∀ n, N ≤ n → I ^ n = I ^ N) : P.left (NCAdicCompletion I A) := by
  have hN' : ∀ n, max N 1 ≤ n → I ^ n = I ^ (max N 1) := fun n hn ↦ by
    rw [hN n (le_of_max_le_left hn), hN _ (le_max_left _ _)]
  have hne : (I ^ (max N 1) • ⊤ : Ideal A) ≠ ⊤ := fun h ↦ hI (eq_top_iff.mpr (by
    rw [← h, Ideal.smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_self (by omega)))
  exact P.well_defined (equivQuotientOfPowStable I _ hN').symm
    (left_quotient_of_MP_4 h4 _ hne hA)

end DartLean
