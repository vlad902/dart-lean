module

public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.Duo.YuQuasiDuo
public import DartLean.Slop.RingProperties.P_33.Def

@[expose] public section

universe u

namespace DartLean

namespace SemiprimeCentralMinimal

/-! # Semiprime rings whose minimal left ideals are central factors (T_100604, T_100605)

In a semiprime ring, suppose that for every idempotent `e` generating a minimal left ideal `R e`,
the element `e` is "killed on the wrong side" by nilpotents: `e = s x` with `x² = 0` forces
`e = 0` (`hkill`).  Then every such `e` is central, and `R` is simple-injective on both sides.

* `central_of_semiprime` — if `(1 - e) R e = 0` and `R` is semiprime then `e` is central.
* `P_107_left_of_central` / `P_107_left_and_right_of_central` — semiprime and every minimal left
  ideal `R e` has `e` central ⟹ simple-injective on the left (and right).
* `central_of_kill` — the `hkill` hypothesis makes every minimal idempotent central.
* `P_107_of_P_11_of_P_96_left` (T_100604), `P_107_of_P_11_of_P_33` (T_100605).
-/

variable {R : Type u} [Ring R]

/-- If `(1 - e) r e = 0` for all `r` and `R` is semiprime, then `e` is central:
`y = e r (1 - e)` has `y s y = e r ((1 - e) (s e) ...) = 0`. -/
theorem central_of_semiprime (h11 : P_11 R) {e : R}
    (hx : ∀ r : R, (1 - e) * r * e = 0) (r : R) : e * r = r * e := by
  have hre : ∀ r : R, r * e = e * r * e := fun r => by
    have := hx r
    rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at this
    exact this
  have hy : e * r * (1 - e) = 0 := h11 _ fun s => by
    calc e * r * (1 - e) * s * (e * r * (1 - e))
        = e * r * ((1 - e) * s * e) * r * (1 - e) := by noncomm_ring
      _ = 0 := by rw [hx s, mul_zero, zero_mul, zero_mul]
  rw [mul_sub, mul_one, sub_eq_zero] at hy
  rw [hre r]; exact hy

/-- **Central minimal idempotents ⟹ left simple-injective.**  Let `f : T → R` have simple image
`L = R e` (Brauer), `e` central.  Then `f t = e f t = f (t e)`.  If `T e = 0` then `f = 0`;
otherwise `R (t e) = R e` for some `t`, so `e ∈ T` and `f t = f (t e) = t f(e)`. -/
theorem P_107_left_of_central (h11 : P_11 R)
    (hc : ∀ e : R, IsIdempotentElem e → IsAtom (Ideal.span ({e} : Set R)) →
      ∀ r : R, e * r = r * e) :
    P_107.left R := by
  rw [P_107_left_iff]
  intro T f hs
  have hL : IsAtom (LinearMap.range f) := isSimpleModule_iff_isAtom.mp hs
  obtain ⟨e, he, -, hLe⟩ := exists_isIdempotentElem_of_isAtom h11 hL
  have hcen := hc e he (hLe ▸ hL)
  have hte : ∀ t ∈ T, t * e ∈ T := fun t ht => by rw [← hcen]; exact T.mul_mem_left e ht
  have hfe : ∀ (t : R) (ht : t ∈ T), f ⟨t, ht⟩ = f ⟨t * e, hte t ht⟩ := by
    intro t ht
    have hmem : f ⟨t, ht⟩ ∈ Ideal.span ({e} : Set R) := hLe ▸ LinearMap.mem_range_self f _
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
    have h1 : e * f ⟨t, ht⟩ = f ⟨t, ht⟩ := by rw [hcen, ← hs, mul_assoc, he.eq]
    rw [← h1, ← smul_eq_mul, ← map_smul]
    congr 1
    exact Subtype.ext (by simp [hcen t])
  by_cases h0 : ∀ t ∈ T, t * e = 0
  · refine ⟨0, fun t ht => ?_⟩
    rw [hfe t ht, mul_zero]
    have : (⟨t * e, hte t ht⟩ : T) = 0 := Subtype.ext (h0 t ht)
    rw [this, map_zero]
  · push Not at h0
    obtain ⟨t₀, ht₀, hne⟩ := h0
    have hle : Ideal.span ({t₀ * e} : Set R) ≤ Ideal.span {e} :=
      (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e))
    have hne' : Ideal.span ({t₀ * e} : Set R) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hne
    have heq := ((hLe ▸ hL : IsAtom (Ideal.span ({e} : Set R))).le_iff.mp hle).resolve_left hne'
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (heq ▸ Ideal.mem_span_singleton_self e :
      e ∈ Ideal.span ({t₀ * e} : Set R))
    have heT : e ∈ T := by
      rw [← hs, ← hcen]; exact T.mul_mem_left s (T.mul_mem_left e ht₀)
    refine ⟨f ⟨e, heT⟩, fun t ht => ?_⟩
    have : (⟨t * e, hte t ht⟩ : T) = t • ⟨e, heT⟩ := Subtype.ext rfl
    rw [hfe t ht, this, map_smul, smul_eq_mul]

open MulOpposite in
/-- **Central minimal idempotents ⟹ simple-injective on both sides.**  In a semiprime ring a
minimal right ideal `g R` gives a minimal left ideal `R g`, so the hypothesis passes to `Rᵐᵒᵖ`. -/
theorem P_107_left_and_right_of_central (h11 : P_11 R)
    (hc : ∀ e : R, IsIdempotentElem e → IsAtom (Ideal.span ({e} : Set R)) →
      ∀ r : R, e * r = r * e) :
    P_107.left R ∧ P_107.right R := by
  refine ⟨P_107_left_of_central h11 hc, P_107_left_of_central (P_11.symmetric h11) ?_⟩
  intro g hg hI r
  have hgu : IsIdempotentElem g.unop := by
    change g.unop * g.unop = g.unop
    rw [← unop_mul, hg.eq]
  have hatom := SimpleInjectiveRules.isAtom_of_isAtom_op h11 hgu (by simpa using hI)
  apply unop_injective
  simp [hc _ hgu hatom r.unop]

/-- **The killing hypothesis makes minimal idempotents central.**  For `x = (1 - e) r e` we have
`x² = 0` and `R x ⊆ R e`; minimality gives `R x = 0` or `e ∈ R x`, and the latter is excluded by
`hkill`.  Then `central_of_semiprime`. -/
theorem central_of_kill (h11 : P_11 R)
    (hkill : ∀ x e s : R, x * x = 0 → IsIdempotentElem e → e = s * x → e = 0)
    (e : R) (he : IsIdempotentElem e) (hI : IsAtom (Ideal.span ({e} : Set R))) (r : R) :
    e * r = r * e := by
  refine central_of_semiprime h11 (fun r => ?_) r
  set x := (1 - e) * r * e with hxdef
  have hxx : x * x = 0 := by
    have : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    calc x * x = (1 - e) * r * (e * (1 - e)) * r * e := by rw [hxdef]; noncomm_ring
      _ = 0 := by rw [this, mul_zero, zero_mul, zero_mul]
  have hle : Ideal.span ({x} : Set R) ≤ Ideal.span {e} :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e))
  rcases hI.le_iff.mp hle with h | h
  · rwa [Ideal.span_singleton_eq_bot] at h
  · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (h ▸ Ideal.mem_span_singleton_self e :
      e ∈ Ideal.span ({x} : Set R))
    have he0 := hkill x e s hxx he hs.symm
    exact absurd (by rw [he0]; simp) hI.1

/-- **T_100604 core.**  Semiprime ∧ left quasi-duo ⟹ simple-injective on both sides. -/
theorem P_107_of_P_11_of_P_96_left (h11 : P_11 R) (h96 : P_96.left R) :
    P_107.left R ∧ P_107.right R := by
  refine P_107_left_and_right_of_central h11 (central_of_kill h11 fun x e s hxx he hes => ?_)
  have hx : x ∈ Ring.jacobson R :=
    YuQD.isNilpotent_mem_jacobson_of_P_96_left h96 ⟨2, by rw [pow_two, hxx]⟩
  have heJ : e ∈ Ring.jacobson R := hes ▸ Ideal.mul_mem_left _ s hx
  have hu : IsUnit (1 + (-1) * e) :=
    (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp heJ) (-1)
  have h0 : e * (1 + (-1) * e) = 0 := by
    rw [mul_add, mul_one, neg_one_mul, mul_neg, he.eq, add_neg_cancel]
  exact (hu.mul_left_eq_zero).mp h0

/-- **T_100605 core.**  Semiprime ∧ NI ⟹ simple-injective on both sides. -/
theorem P_107_of_P_11_of_P_33 (h11 : P_11 R) (h33 : P_33 R) :
    P_107.left R ∧ P_107.right R :=
  P_107_left_and_right_of_central h11 (central_of_kill h11 fun x e s hxx he hes =>
    he.eq_zero_of_isNilpotent (hes ▸ h33.2.1 x s ⟨2, by rw [pow_two, hxx]⟩))

end SemiprimeCentralMinimal

end DartLean
