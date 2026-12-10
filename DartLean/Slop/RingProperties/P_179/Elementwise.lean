module

public import DartLean.Slop.RingProperties.P_179.Def
public import DartLean.Slop.Injectivity.PInjective

@[expose] public section

universe u

namespace DartLean

/-! # Elementwise form of `P_179` (mininjective)

Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), Lemma 2.1, mirrored to this repo's left-handed
convention: `R` is left mininjective iff `r(l(a)) = aR` whenever `Ra` is a minimal left ideal,
i.e. `l(a) ⊆ l(b)` forces `b ∈ aR`. -/

variable {R : Type u} [Ring R]

/-- **Elementwise form of left mininjectivity** (Nicholson–Yousif, Lemma 2.1, mirrored). -/
theorem P_179_left_iff_elementwise : P_179.left R ↔ ∀ a : R, IsAtom (Ideal.span ({a} : Set R)) →
    ∀ b : R, (∀ x : R, x * a = 0 → x * b = 0) → ∃ c : R, b = a * c := by
  constructor
  · intro h a ha
    exact (extends_span_singleton_iff a).mp (h _ ha)
  · intro h T hT f
    obtain ⟨a, haT, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT.1
    obtain rfl : Ideal.span ({a} : Set R) = T :=
      (hT.le_iff.1 ((Ideal.span_singleton_le_iff_mem _).2 haT)).resolve_left
        fun h => ha0 (Ideal.span_singleton_eq_bot.1 h)
    exact (extends_span_singleton_iff a).mpr (h a hT) f

/-- **Left mininjective, elementwise**: if `Rk` is a minimal left ideal and `l(k) ⊆ l(b)`, then
`b ∈ kR`. -/
theorem exists_eq_mul_of_P_179 (hmi : P_179.left R) (k b : R)
    (hk : IsAtom (Ideal.span ({k} : Set R))) (hb : ∀ x : R, x * k = 0 → x * b = 0) :
    ∃ c : R, b = k * c :=
  P_179_left_iff_elementwise.1 hmi k hk b hb

end DartLean
