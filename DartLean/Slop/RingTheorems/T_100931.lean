module

public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.Algebra.Star.Pi

@[expose] public section

universe u

namespace DartLean

/-! # `T_100931` — finite ∧ semisimple ⟹ involutive

**Proof.**  By Wedderburn–Artin (`IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing`),
`R ≅ ∏ᵢ M_{dᵢ}(Dᵢ)` with division rings `Dᵢ`.  Each `Dᵢ` is finite (a corner entry of a finite
ring), hence a field by Wedderburn's little theorem (`littleWedderburn`).  Over a commutative ring
the transpose is an involution of `M_d`, i.e. the conjugate transpose for the trivial star
(`starRingOfComm`), and a product of rings with involution has the coordinatewise involution.
Transport along the isomorphism (`P_163.well_defined`).

"Finite" cannot be dropped: a semisimple ring `M_n(D)` with `D` a division ring not
anti-isomorphic to itself has no anti-automorphism.  A search of DaRT's publications and the held
papers found no source stating this rule; the argument above is this project's.
-/

variable {R : Type u} [Ring R]

/-- **T_100931** (matching `T_100931/LOG.yaml`): *finite ∧ semisimple ⟹ involutive.* -/
@[dart_ring_theorem]
theorem T_100931 : P_43 R ∧ P_5 R → P_163 R := by
  rintro ⟨hfin, hss⟩
  have : Finite R := hfin
  have : IsSemisimpleRing R := hss
  classical
  obtain ⟨n, D, d, _, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R
  have hfinP : Finite (Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) := Finite.of_equiv R e.toEquiv
  have hfinD : ∀ i, Finite (D i) := fun i => by
    have h0 : 0 < d i := Nat.pos_of_ne_zero (hd i).out
    refine Finite.of_surjective (fun f : Π i, Matrix (Fin (d i)) (Fin (d i)) (D i) =>
      f i ⟨0, h0⟩ ⟨0, h0⟩) fun x => ⟨Pi.single i (Matrix.of fun _ _ => x), ?_⟩
    simp
  have hcomm : ∀ i (a b : D i), a * b = b * a := fun i =>
    (littleWedderburn (D i)).mul_comm
  let _ : ∀ i, StarRing (D i) := fun i =>
    { star := id
      star_involutive := fun _ => rfl
      star_mul := fun a b => hcomm i a b
      star_add := fun _ _ => rfl }
  exact P_163.well_defined e.symm ⟨inferInstance⟩

end DartLean
