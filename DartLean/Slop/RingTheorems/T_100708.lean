module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingTheorems.T_100708.FieldIdempotentJ0

@[expose] public section

universe u

namespace DartLean

/-! # `T_100708` — commutative ∧ semiprime ∧ nonzero socle ⟹ J-0

**Proof.**  This project's own (Brauer's lemma; a search of DaRT's publications found no
statement of the rule).  Let `R` be commutative and semiprime with a minimal ideal `I`, and
`0 ≠ a ∈ I`.  Semiprimeness gives `r` with `b = a r a ≠ 0`; minimality gives `R b = I ∋ a`, so
`a = s b`.  Then `e = s r a ∈ I` satisfies `e a = a`, hence `e² = e ≠ 0`, and `I = R e`.  For
any `c`, `c e ∈ I` is `0` or generates `I ∋ e`: `R e` is a field.  So `e` is an idempotent with
`eR` a field, and `D(e)` is a nonempty open set of points `𝔭` with `R_𝔭` a field
(`FieldIdemJ0.P_142_of_idem`): `R` is J-0.

Semiprime is needed: `k[x]/(x²)` has nonzero socle and is not J-0.  Since `R` is commutative the
side of the socle is immaterial; `T_100708_right` is the right-socle form.
-/

namespace SemiprimeSocleJ0

variable {R : Type u} [CommRing R]

/-- **Brauer's lemma, commutative semiprime form**: a nonzero socle contains a nonzero idempotent
`e` with `eR` a field. -/
theorem exists_field_idem (h11 : P_11 R) (h100 : Ring.socle R ≠ ⊥) :
    ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ c : R, c * e = 0 ∨ ∃ y, c * e * y = e := by
  obtain ⟨I, hIs, hI0⟩ : ∃ I : Ideal R, IsSimpleModule R I ∧ I ≠ ⊥ := by
    by_contra hcon
    push Not at hcon
    exact h100 (eq_bot_iff.mpr (TauCeti.socle_le fun I hI => (hcon I hI).le))
  have hat : IsAtom I := isSimpleModule_iff_isAtom.mp hIs
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  have hgen : ∀ x ∈ I, x ≠ 0 → I ≤ Ideal.span {x} := fun x hx hx0 => by
    rcases hat.le_iff.mp ((Ideal.span_singleton_le_iff_mem I).mpr hx) with h | h
    · exact absurd (h ▸ Ideal.mem_span_singleton_self x) (by simpa using hx0)
    · exact h.ge
  obtain ⟨r, hr⟩ : ∃ r, a * r * a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ha0 (h11 a hcon)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp
    (hgen _ (I.mul_mem_left _ haI) hr haI)
  set e := s * r * a with he
  have hea : e * a = a := by rw [he]; linear_combination hs
  have heI : e ∈ I := I.mul_mem_left _ haI
  have hidem : IsIdempotentElem e := by
    change e * e = e
    linear_combination (s * r) * hea
  have he0 : e ≠ 0 := fun h => ha0 (by rw [← hea, h, zero_mul])
  refine ⟨e, hidem, he0, fun c => ?_⟩
  by_cases hce : c * e = 0
  · exact Or.inl hce
  · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp
      (hgen _ (I.mul_mem_left _ heI) hce heI)
    exact Or.inr ⟨y, by rw [mul_comm]; exact hy⟩

end SemiprimeSocleJ0

variable {R : Type u} [Ring R]

/-- **T_100708** (matching `T_100708/LOG.yaml`, side codes `0:1 ∧ 0:11 ∧ 2:100 ⟹ 0:142`):
*commutative ∧ semiprime ∧ nonzero (left) socle ⟹ J-0.* -/
@[dart_ring_theorem]
theorem T_100708 : P_1 R ∧ P_11 R ∧ P_100.left R → P_142 R := by
  rintro ⟨h1, h11, h100⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨e, hidem, he0, he⟩ := SemiprimeSocleJ0.exists_field_idem h11 h100
  exact FieldIdemJ0.P_142_of_idem hidem he0 he

/-- **T_100708, right socle** (`0:1 ∧ 0:11 ∧ 3:100 ⟹ 0:142`). -/
theorem T_100708_right : P_1 R ∧ P_11 R ∧ P_100.right R → P_142 R := by
  rintro ⟨h1, h11, h100⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact T_100708 ⟨h1, h11, P_100.well_defined (RingEquiv.toOpposite R).symm h100⟩

end DartLean
