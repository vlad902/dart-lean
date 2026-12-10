module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.Socle.Brauer

@[expose] public section

universe u

namespace DartLean

/-! # `T_101875` — semiprime ⟹ left mininjective

**Citation** (`T_101875/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Mininjective rings*,
J. Algebra 187 (1997), p. 550 (Example/remark following Lemma 1.1): "If all minimal right ideals of
a ring `R` are summands ... then `R` is right mininjective. In particular, every semiprime ring is
right and left mininjective."

Proof: by Brauer's lemma (`exists_isIdempotentElem_of_isAtom`) a minimal left ideal `T` of a
semiprime ring is `R e` with `e` idempotent, so any `f : T → R` satisfies `f (x) = f (x e) = x f(e)`
and is right multiplication by `f e`. -/

variable {R : Type u} [Ring R]

/-- **T_101875, left-handed form**: semiprime ⟹ left mininjective. -/
theorem T_101875_left : P_11 R → P_179.left R := fun h11 => by
  rw [MinInjKasch.P_179_left_iff_exists_mul]
  intro K hK f
  obtain ⟨e, he, -, rfl⟩ := exists_isIdempotentElem_of_isAtom h11 (isSimpleModule_iff_isAtom.mp hK)
  refine ⟨(f ⟨e, Ideal.subset_span rfl⟩), fun x hx => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  have : (⟨r * e, hx⟩ : Ideal.span ({e} : Set R)) =
      r • (⟨e, Ideal.subset_span rfl⟩ : Ideal.span ({e} : Set R)) := rfl
  have hfe : f ⟨e, Ideal.subset_span rfl⟩ = e * f ⟨e, Ideal.subset_span rfl⟩ := by
    have h2 : (⟨e, Ideal.subset_span rfl⟩ : Ideal.span ({e} : Set R)) =
        e • (⟨e, Ideal.subset_span rfl⟩ : Ideal.span ({e} : Set R)) :=
      Subtype.ext he.eq.symm
    conv_lhs => rw [h2]
    rw [map_smul, smul_eq_mul]
  rw [this, map_smul, smul_eq_mul, mul_assoc, ← hfe]

/-- **T_101875** (`0:11 ⟹ 2:179`): semiprime ⟹ mininjective on the left. -/
@[dart_ring_theorem]
theorem T_101875 : P_11 R → P_179.left R := T_101875_left

/-- Right-handed mirror of `T_101875` (not tagged; the rule engine mirrors automatically). -/
theorem T_101875_right : P_11 R → P_179.right R := fun h =>
  T_101875_left (R := Rᵐᵒᵖ) (P_11.symmetric h)

end DartLean
