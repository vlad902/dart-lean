module

public import DartLean.RingProperties.P_68.Def
public import DartLean.Slop.Rings.R_37.Def
public import DartLean.Slop.Rings.R_37.EntireBezout
public import Mathlib.RingTheory.Bezout

@[expose] public section

namespace DartLean

open Complex

/-! # `RING_000037` is a **Bézout domain** (`PROP_000068`)

DART records `PROP_000068` for `RING_000037` (the ring of entire functions on `ℂ`) citing
T. Y. Lam, *Exercises in Classical Ring Theory*, 2nd ed., p. 286; the theorem is Helmer's
(*Divisibility properties of integral functions*, Duke Math. J. **6** (1940) 345–356).

The ring is a domain by the identity theorem (`instIsDomainR_37`); the Bézout property is
`DartLean.R_37.exists_gcd_bezout` (`DartLean/Slop/Rings/R_37/EntireBezout.lean`) transported to the
bundled subring.  Note this is *strictly stronger* than what the "only finitely generated ideals
are principal" reading might suggest: `R_37` is emphatically **not** a principal ideal ring
(`not_P_66_left_R_37`) — it is not even Noetherian.
-/

/-- **The ring of entire functions is Bézout**: every two-generated ideal is principal, the
generator being the Weierstrass gcd. -/
instance R_37_isBezout : IsBezout R_37 := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro f g
  by_cases hf : f = 0
  · subst hf
    exact ⟨⟨g, by rw [show ({(0 : R_37), g} : Set R_37) = insert 0 {g} from rfl,
      Ideal.span_insert_zero]⟩⟩
  by_cases hg : g = 0
  · subst hg
    exact ⟨⟨f, Ideal.span_pair_zero f⟩⟩
  have hf0 : ∃ z, (f : ℂ → ℂ) z ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf (R_37.eq_zero_iff.mpr hc)
  have hg0 : ∃ z, (g : ℂ → ℂ) z ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg (R_37.eq_zero_iff.mpr hc)
  obtain ⟨d, p, q, a, b, hd, hp, hq, ha, hb, hfp, hgq, hab⟩ :=
    R_37.exists_gcd_bezout (R_37.differentiable f) (R_37.differentiable g) hf0 hg0
  refine ⟨⟨⟨d, hd⟩, le_antisymm ?_ ?_⟩⟩
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr
        ⟨⟨p, hp⟩, R_37.ext fun z => by simpa using congrFun hfp z⟩
    · exact Ideal.mem_span_singleton.mpr
        ⟨⟨q, hq⟩, R_37.ext fun z => by simpa using congrFun hgq z⟩
  · rw [Ideal.span_le]
    rintro x rfl
    exact Ideal.mem_span_pair.mpr ⟨⟨a, ha⟩, ⟨b, hb⟩, R_37.ext fun z => by simpa using hab z⟩

/-- `PROP_000068` ("Bézout domain") holds for `RING_000037` on the left. -/
@[dart_ring_property]
theorem P_68_left_R_37 : P_68.left R_37 := ⟨instIsDomainR_37, R_37_isBezout⟩

/-- `PROP_000068` ("Bézout domain") holds for `RING_000037` on the right — the cell DART
actually records.  `R_37` is commutative. -/
@[dart_ring_property]
theorem P_68_right_R_37 : P_68.right R_37 :=
  RingProperty.right_of_isMulCommutative inferInstance P_68_left_R_37

end DartLean
