module

public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.QuasiFrobenius.INQuasiFrobenius

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000198`: *"ring is Ikeda-Nakayama on the left and right AND ring is perfect on the
right ===> ring is quasi-Frobenius."*

Side codes, transcribed literally: `PROP_000106` (Ikeda–Nakayama) has side code `1` (**L&R**), so
it appears as `P_106.left R ∧ P_106.right R`; `PROP_000082` (perfect) has side code `3` ("on the
right"), hence `P_82.right R`; `PROP_000019` (quasi-Frobenius) is symmetric, so the conclusion is
the bare `P_19 R`.

The mathematics is Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J. Algebra **226** (2000),
1001–1010, **Theorem 13** (DART's `CITE_000036`), reproduced as Nicholson–Yousif,
*Quasi-Frobenius Rings*, Cambridge Tracts 158 (2003), **Theorem 6.39**, (5) ⟹ (1): *`R` is
quasi-Frobenius if and only if `R` is a left perfect, left and right IN ring.*  The published
statement says **left** perfect; DART's right-perfect form is the same theorem applied to `Rᵐᵒᵖ`
(the IN hypothesis is a mirror-invariant conjunction and `P_19` is symmetric), so DART is correct
as recorded.

Accordingly the proof below is literally "N&Y Theorem 6.39 (5) ⟹ (1), read in `Rᵐᵒᵖ`": that
theorem is `IkedaNakayama.p19_of_p82_left_of_IN`, the result shared with `T_199`.  It is fully
proved, in `DartLean/Slop/QuasiFrobenius/INQuasiFrobenius.lean` on top of `DartLean/Slop/QuasiFrobenius/NakayamaKasch.lean`
(N&Y Lemma 4.11 (4)) and `DartLean/Slop/Injectivity/AB5Star.lean` (N&Y Lemma 6.28 + Corollary 6.27). -/
@[dart_ring_theorem]
theorem T_198 : (P_106.left R ∧ P_106.right R) ∧ P_82.right R → P_19 R := by
  rintro ⟨⟨hINl, hINr⟩, hperf⟩
  refine (SymmetricRingProperty.symmetric_iff' R P_19).mpr ?_
  exact IkedaNakayama.p19_of_p82_left_of_IN (R := Rᵐᵒᵖ) hperf hINr
    ((RingProperty.left_iff_right_op R).mp hINl)

end DartLean
