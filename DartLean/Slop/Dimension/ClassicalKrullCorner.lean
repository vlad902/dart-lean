module

public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Matrix.Corner

@[expose] public section

namespace DartLean

/-! # Classical Krull dimension of a corner ring

For an idempotent `e` of a ring `R`, the prime two-sided ideals of the corner `eRe` embed
order-preservingly into those of `R`: a prime `Q` of `eRe` goes to the largest two-sided ideal
`P(Q) = {r | e s r t e ∈ Q for all s, t}` of `R` whose compression `e P e` lies in `Q`.  Since
`P(Q) ∩ eRe = Q`, the map is strictly monotone, so

* `ringClassicalKrullDim_corner_le` — `dim (eRe) ≤ dim R`;
* `ringClassicalKrullDim_le_of_cornerOf` — the same along DaRT's `CORNER_OF` relation.

(This is the injective half of the standard bijection between the primes of `R` not containing
`e` and the primes of `eRe`; only that elementary half is needed here.)
-/

namespace CornerKrull

variable {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- The compression `r ↦ e r e` into the corner. -/
def cp (r : R) : he.Corner := ⟨e * r * e, ⟨r, rfl⟩⟩

theorem cp_val (r : R) : (cp he r).val = e * r * e := rfl

theorem cp_corner (q : he.Corner) : cp he q.val = q :=
  Subtype.ext (by rw [cp_val, DartLean.Corner.mul_val, DartLean.Corner.val_mul])

/-- The pull-back `P(Q) = {r | ∀ s t, e s r t e ∈ Q}` of a two-sided ideal of the corner. -/
def pull (Q : TwoSidedIdeal he.Corner) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r : R | ∀ s t : R, cp he (s * r * t) ∈ Q}
    (fun s t => by
      have : cp he (s * 0 * t) = 0 := Subtype.ext (by
        change e * (s * 0 * t) * e = 0; simp)
      rw [this]; exact Q.zero_mem)
    (fun {x y} hx hy s t => by
      have : cp he (s * (x + y) * t) = cp he (s * x * t) + cp he (s * y * t) :=
        Subtype.ext (by
          change e * (s * (x + y) * t) * e = e * (s * x * t) * e + e * (s * y * t) * e
          noncomm_ring)
      rw [this]; exact Q.add_mem (hx s t) (hy s t))
    (fun {x} hx s t => by
      have : cp he (s * -x * t) = -cp he (s * x * t) :=
        Subtype.ext (by
          change e * (s * -x * t) * e = -(e * (s * x * t) * e)
          noncomm_ring)
      rw [this]; exact Q.neg_mem (hx s t))
    (fun {x y} hy s t => by
      have : s * (x * y) * t = (s * x) * y * t := by noncomm_ring
      rw [this]; exact hy _ t)
    (fun {x y} hx s t => by
      have : s * (x * y) * t = s * x * (y * t) := by noncomm_ring
      rw [this]; exact hx s _)

theorem mem_pull {Q : TwoSidedIdeal he.Corner} {r : R} :
    r ∈ pull he Q ↔ ∀ s t : R, cp he (s * r * t) ∈ Q := by
  rw [pull, TwoSidedIdeal.mem_mk']; rfl

/-- `P(Q) ∩ eRe = Q`, in the form `q.1 ∈ P(Q) ↔ q ∈ Q`. -/
theorem val_mem_pull {Q : TwoSidedIdeal he.Corner} (q : he.Corner) :
    q.val ∈ pull he Q ↔ q ∈ Q := by
  rw [mem_pull]
  refine ⟨fun h => by simpa [cp_corner] using h 1 1, fun hq s t => ?_⟩
  have : cp he (s * q.val * t) = cp he s * q * cp he t := Subtype.ext (by
    change e * (s * q.val * t) * e = e * s * e * q.val * (e * t * e)
    have hq : q.val = e * q.val * e := by rw [DartLean.Corner.mul_val, DartLean.Corner.val_mul]
    conv_lhs => rw [hq]
    simp only [mul_assoc])
  rw [this]
  exact Q.mul_mem_right _ _ (Q.mul_mem_left _ _ hq)

theorem pull_le_pull_iff {Q Q' : TwoSidedIdeal he.Corner} : pull he Q ≤ pull he Q' ↔ Q ≤ Q' := by
  refine ⟨fun h q hq => (val_mem_pull he q).1 (h ((val_mem_pull he q).2 hq)), fun h r hr => ?_⟩
  rw [mem_pull] at hr ⊢
  exact fun s t => h (hr s t)

theorem isPrimeIdeal_pull {Q : TwoSidedIdeal he.Corner} (hQ : IsPrimeIdeal Q) :
    IsPrimeIdeal (pull he Q) := by
  refine ⟨fun htop => hQ.1 ?_, fun a b hab => ?_⟩
  · rw [← TwoSidedIdeal.one_mem_iff, ← val_mem_pull he, htop]; trivial
  · by_contra hne
    simp only [not_or, mem_pull, not_forall] at hne
    obtain ⟨⟨s, t, hst⟩, ⟨s', t', hst'⟩⟩ := hne
    refine (hQ.2 (cp he (s * a * t)) (cp he (s' * b * t')) fun c => ?_).elim hst hst'
    have key := (mem_pull he).1 (hab (t * c.val * s')) s t'
    have : cp he (s * a * t) * c * cp he (s' * b * t') =
        cp he (s * (a * (t * c.val * s') * b) * t') := Subtype.ext (by
      change e * (s * a * t) * e * c.val * (e * (s' * b * t') * e) =
        e * (s * (a * (t * c.val * s') * b) * t') * e
      have hc : c.val = e * c.val * e := by rw [DartLean.Corner.mul_val, DartLean.Corner.val_mul]
      conv_rhs => rw [hc]
      simp only [mul_assoc])
    rw [this]; exact key

/-- **The classical Krull dimension of a corner `eRe` is at most that of `R`.** -/
theorem ringClassicalKrullDim_corner_le :
    ringClassicalKrullDim he.Corner ≤ ringClassicalKrullDim R := by
  refine Order.krullDim_le_of_strictMono
    (fun Q : {Q : TwoSidedIdeal he.Corner // IsPrimeIdeal Q} =>
      (⟨pull he Q.val, isPrimeIdeal_pull he Q.property⟩ : {P : TwoSidedIdeal R // IsPrimeIdeal P})) ?_
  intro Q Q' h
  refine lt_of_le_not_ge ?_ ?_
  · exact (pull_le_pull_iff he).mpr h.le
  · intro h'
    exact h.not_ge ((pull_le_pull_iff he).mp h')

end CornerKrull

/-- **`CORNER_OF` lowers the classical Krull dimension**: if `A ≅ eBe` then `dim A ≤ dim B`. -/
theorem ringClassicalKrullDim_le_of_cornerOf {A B : Type*} [Ring A] [Ring B] (h : CornerOf A B) :
    ringClassicalKrullDim A ≤ ringClassicalKrullDim B := by
  obtain ⟨e, he, ⟨φ⟩⟩ := h
  rw [ringClassicalKrullDim_eq_of_ringEquiv φ]
  exact CornerKrull.ringClassicalKrullDim_corner_le he

/-- Full corners in particular. -/
theorem ringClassicalKrullDim_le_of_fullCornerOf {A B : Type*} [Ring A] [Ring B]
    (h : FullCornerOf A B) : ringClassicalKrullDim A ≤ ringClassicalKrullDim B := by
  obtain ⟨e, he, -, hφ⟩ := h
  exact ringClassicalKrullDim_le_of_cornerOf ⟨e, he, hφ⟩

end DartLean
