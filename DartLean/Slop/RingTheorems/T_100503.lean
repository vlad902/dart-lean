module

public import DartLean.Slop.Distributive.QRingRefutations
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingProperties.P_175.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100503` — a ?-ring has neither ACC nor DCC on annihilators, so is not Goldie

**Citation:** none found (own argument, A159; it uses only the
definition of arithmetical rings, C. U. Jensen, *Arithmetical rings*, Acta Math. Acad. Sci.
Hungar. 17 (1966) 115–123).

Proof (`QRing.false_of_ann_pow_stable`): if every chain `ann t ⊆ ann t² ⊆ ⋯` had a non-strict
step, then for `t ∉ P` and `x ∈ P` arithmeticity gives `x = tⁿ q` with `q ∈ P`
(`InjectivityRules.exists_eq_mul_of_not_mem`), so `t x = 0` forces `x = 0`: every element
outside `P` is injective on `P`.  Then `ann p₀ ⊆ P` for `0 ≠ p₀ ∈ P`, so `ann p₀` lies in every
maximal ideal; but by (L1) the ideals above `ann p₀` form a chain, so `R` would be local.
DCC on annihilators fails too: `ann ann (tⁿ)` is a descending chain of annihilators, and
stabilizing it stabilizes `ann (tⁿ) = ann ann ann (tⁿ)`.

**Strengthening.** DaRT's row concludes "not right Goldie" (side `3`).  The theorem gives the
stronger: not ACC annihilator and not DCC annihilator, on both sides, hence not Goldie on either
side.  The h-local clause of `P_175` is not used. -/

variable {R : Type u} [Ring R]

/-- Core: in a ?-ring, some chain `ann t ⊆ ann t² ⊆ ⋯` (left annihilators) is strictly ascending
at every step. -/
theorem T_100503.exists_strict (h : P_175 R) :
    ∃ t : R, ∀ n : ℕ, ∃ r : R, r * t ^ (n + 1) = 0 ∧ r * t ^ n ≠ 0 := by
  obtain ⟨hcomm, harith, ⟨P, hP0, hP, hmin, hch, -, -⟩, hnl⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  by_contra hcon
  push Not at hcon
  exact QRing.false_of_ann_pow_stable hP hmin hch ((P_159_iff_arithCriterion R).mp harith) hP0 hnl
    hcon

theorem T_100503.not_P_89_left (h : P_175 R) : ¬ P_89.left R := by
  obtain ⟨t, ht⟩ := T_100503.exists_strict h
  intro h89
  obtain ⟨n, hn⟩ := h89 (fun n => {a : R | ∀ x ∈ ({t ^ n} : Set R), a * x = 0})
    (fun n => ⟨_, rfl⟩) (fun n a ha x hx => by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [pow_succ, ← mul_assoc, ha _ rfl, zero_mul])
  obtain ⟨r, hr, hr0⟩ := ht n
  exact hr0 (hn (fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact hr) _ rfl)

theorem T_100503.not_P_90_left (h : P_175 R) : ¬ P_90.left R := by
  obtain ⟨t, ht⟩ := T_100503.exists_strict h
  have hcomm : ∀ a b : R, a * b = b * a := fun a b => h.1.is_comm.comm a b
  intro h90
  let A : ℕ → Set R := fun n => {a : R | a * t ^ n = 0}
  have hA : ∀ n, A n ⊆ A (n + 1) := fun n a ha => by
    change a * t ^ (n + 1) = 0
    rw [pow_succ, ← mul_assoc, show a * t ^ n = 0 from ha, zero_mul]
  obtain ⟨n, hn⟩ := h90 (fun n => {a : R | ∀ x ∈ A n, a * x = 0}) (fun n => ⟨_, rfl⟩)
    (fun n a ha x hx => ha x (hA n hx))
  obtain ⟨r, hr, hr0⟩ := ht n
  have htn : t ^ n ∈ {a : R | ∀ x ∈ A n, a * x = 0} := fun x hx => by
    rw [hcomm]; exact hx
  exact hr0 (by rw [hcomm]; exact hn htn r hr)

theorem T_100503.not_P_86_left (h : P_175 R) : ¬ P_86.left R := by
  obtain ⟨t, ht⟩ := T_100503.exists_strict h
  rintro ⟨-, hwf⟩
  let f : ℕ → {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} :=
    fun n => ⟨leftAnnihilator {t ^ n}, _, rfl⟩
  have hlt : ∀ n, f n < f (n + 1) := by
    intro n
    obtain ⟨r, hr, hr0⟩ := ht n
    refine lt_of_le_not_ge (fun a ha => ?_) (fun hle => hr0 ?_)
    · have ha' : a * t ^ n = 0 := mem_leftAnnihilator.mp ha _ rfl
      exact mem_leftAnnihilator.mpr fun x hx => by
        rw [Set.mem_singleton_iff] at hx
        rw [hx, pow_succ, ← mul_assoc, ha', zero_mul]
    · have : r ∈ (f n : Ideal R) := hle (mem_leftAnnihilator.mpr fun x hx => by
        rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hr)
      exact mem_leftAnnihilator.mp this _ rfl
  obtain ⟨n, hn⟩ := hwf.not_rel_apply_succ f
  exact hn (hlt n)

/-- **T_100503** (DaRT side codes `0 ⟹ ¬1` on ACC annihilator, DCC annihilator and Goldie): a ?-ring
has neither ACC nor DCC on annihilators and is not Goldie, on either side. -/
@[dart_ring_theorem]
theorem T_100503 : P_175 R →
    ¬ P_89.left R ∧ ¬ P_89.right R ∧ ¬ P_90.left R ∧ ¬ P_90.right R ∧
      ¬ P_86.left R ∧ ¬ P_86.right R := by
  intro h
  have hop : P_175 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff R P_175).mp h
  exact ⟨T_100503.not_P_89_left h, T_100503.not_P_89_left hop, T_100503.not_P_90_left h,
    T_100503.not_P_90_left hop, T_100503.not_P_86_left h, T_100503.not_P_86_left hop⟩

end DartLean
