module

public import DartLean.Slop.PI.PInjCSPIHelpers
public import DartLean.Slop.Distributive.DistributiveNoetherianDuo
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.RingProperties.P_51.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101185` — left Artinian ∧ left P-injective ∧ PI ⟹ right CS

**Literature.**  None found for the statement; this is the project's own proof.  It uses
I. Kaplansky, *Rings with a polynomial identity*, Bull. Amer. Math. Soc. 54 (1948) 575–580
(a primitive PI ring, in particular a PI division ring, is finite-dimensional over its centre).

**Proof** (left-module form `PInjCSPI.isCSRing_of_P_51`, for `A = Rᵐᵒᵖ`: `A` is Artinian on both
sides because a left Artinian left P-injective ring is right Artinian (`LOG_000417`), right
P-injective, PI).
1. `A` is semiprimary: `1 = Σ εᵢ` with local `εᵢ`; every row `A εᵢ` is uniform (as in `T_101170`,
   step 2; `PInjCS.uniform_row`, via right Kasch).
2. **Every row has the extension property** (`PInjCSPI.extProp_of_family`, in
   `DartLean/Slop/PI/PInjCSPIHelpers.lean`), by well-founded induction on
   `X ≤ A εᵢ`.  A map `X → A ε_k` is right multiplication on `J X` by induction; the correction
   kills `J X`, so lands in the simple socle `S = A s` of `A ε_k`.  With `Δ = End_A(S)` and
   `E ⊆ Δ` the image of `ε_k A ε_k` (right multiplication), the realized maps form an
   `E`-subspace `W` of the `Δ`-coordinates of `Hom(X, S)`; step 3 of `T_101170` and induction give the
   "every coordinate is hit" condition, and `PInjCSPI.exists_pi` (every left
   `E`-functional on `Δ` is `π (· d)` for one `π`, via `B = E K` with a central `E`-basis and a
   `K`-dimension count) turns it into `W = Hom`.  Here `K` is the centre of the primitive PI ring
   `A ⧸ ann(S)` (Kaplansky, `PInjCSPI.exists_field_end`), and `[Δ : E] < ∞` because `A` is right
   Noetherian (`PInjCSPI.Row.finite_E`).
3. Uniform rows with the extension property give a left CS ring (`PInjCS.isCSRing_of_extends`).

The proof only uses "every residue division ring of `R` is
finite over its centre"; no DaRT property states that. -/

open PInjCS

namespace PInjCSPI

variable {A : Type u} [Ring A]

/-- **T_101185 in left-module form**: an Artinian, right P-injective PI ring is left CS. -/
theorem isCSRing_of_P_51 [IsArtinianRing A] [IsArtinianRing Aᵐᵒᵖ] (h95 : P_95.right A) (h51 : P_51 A) :
    IsCSRing A := by
  obtain ⟨n, ε, hε, hloc⟩ := SemiprimaryINDual.exists_idempotents (R := A)
  exact isCSRing_of_extends hε (fun i => uniform_row h95 (fun _ => hloc i))
    (fun i => extProp_of_family h95 h51 hε hloc i)

end PInjCSPI

variable {R : Type u} [Ring R]

/-- **T_101185** (DaRT side codes `2, 2, 0 ⟹ 3`): a left Artinian, left principally injective PI ring
is right CS. -/
@[dart_ring_theorem]
theorem T_101185 : P_63.left R ∧ P_95.left R ∧ P_51 R → P_110.right R :=
  fun ⟨h63, h95, h51⟩ =>
    have : IsArtinianRing R := h63
    have : IsArtinianRing Rᵐᵒᵖ := isArtinianRing_op_of_pInjective
      (DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance) h95
    have : IsArtinianRing Rᵐᵒᵖᵐᵒᵖ := (RingEquiv.opOp R).isArtinianRing
    fun I _ => PInjCSPI.isCSRing_of_P_51 (A := Rᵐᵒᵖ) (RingProperty.right_op_of_left R h95)
      ((SymmetricRingProperty.symmetric_iff' R P_51).mp h51) I

/-- Mirror of T_101185 (= T_101186, DaRT side codes `3, 3, 0 ⟹ 2`): a right Artinian, right
principally injective PI ring is left CS. -/
theorem T_101185_right : P_63.right R ∧ P_95.right R ∧ P_51 R → P_110.left R :=
  fun ⟨h63, h95, h51⟩ =>
    have : IsArtinianRing Rᵐᵒᵖ := h63
    have : IsArtinianRing Rᵐᵒᵖᵐᵒᵖ := isArtinianRing_op_of_pInjective
      (DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance) h95
    have : IsArtinianRing R := (RingEquiv.opOp R).symm.isArtinianRing
    fun I _ => PInjCSPI.isCSRing_of_P_51 h95 h51 I

end DartLean
