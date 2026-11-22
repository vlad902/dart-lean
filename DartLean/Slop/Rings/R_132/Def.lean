module

public import DartLean.Slop.Polynomial.MvPolynomialSpanX
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import DartLean.Attributes
public import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # DART `RING_000132`: Samuel's UFD having a non-UFD power series ring

DaRT: *Let `F` be a perfect field of characteristic `2`.  The ring `R` is the ring
`𝔽[x,y,z]/(x² + y³ + z⁷)` localized at `(x,y,z)`.*  (DaRT writes `F` in the hypothesis and `𝔽`
in the formula; they are the same field.)

`F` is a **material** parameter — a perfect field of characteristic `2` — collected in
`R_132.Param`, and the ring is an explicit function of an arbitrary `prm : R_132.Param.{u}`;
nothing below unfolds the choice to the witness `𝔽₂`.

`𝔽[x,y,z]` is `MvPolynomial (Fin 3) F` with `x = X 0`, `y = X 1`, `z = X 2`; the hypersurface
ring `A_132 = 𝔽[x,y,z]/(x² + y³ + z⁷)` is `R_132Poly ⧸ (f_132)`, and `(x,y,z)` becomes the
maximal ideal `m_132` of `A_132` — maximal because it is the kernel of the surjection
`A_132 → F` evaluating all three variables at `0`.  `R_132` is `Localization.AtPrime m_132`. -/

/-- DaRT's free parameter for `RING_000132`: a **perfect field of characteristic 2**. -/
structure R_132.Param where
  /-- The base field. -/
  F : Type u
  [field : Field F]
  [perfect : PerfectField F]
  [char : CharP F 2]

attribute [instance] R_132.Param.field R_132.Param.perfect R_132.Param.char

/-- Vacuity guard: an empty `Param` would make every cell about `R_132` vacuously true.  The
witness is `𝔽₂`, lifted into `Type u` (finite, hence perfect). -/
instance R_132.Param.nonempty : Nonempty R_132.Param.{u} := ⟨{ F := ULift.{u} (ZMod 2) }⟩

/-- `𝔽[x, y, z]`, with `x = X 0`, `y = X 1`, `z = X 2`. -/
abbrev R_132Poly (prm : R_132.Param.{u}) : Type u := MvPolynomial (Fin 3) prm.F

/-- Samuel's polynomial `x² + y³ + z⁷`. -/
noncomputable def f_132 (prm : R_132.Param.{u}) : R_132Poly prm := X 0 ^ 2 + X 1 ^ 3 + X 2 ^ 7

/-- The hypersurface ring `A_132 = 𝔽[x, y, z]/(x² + y³ + z⁷)`. -/
@[implicit_reducible]
noncomputable def A_132 (prm : R_132.Param.{u}) : Type u :=
  R_132Poly prm ⧸ Ideal.span {f_132 prm}

noncomputable instance (prm : R_132.Param.{u}) : CommRing (A_132 prm) :=
  inferInstanceAs (CommRing (R_132Poly prm ⧸ Ideal.span {f_132 prm}))

/-- The residue map `𝔽[x, y, z] → A_132`. -/
noncomputable def π_132 (prm : R_132.Param.{u}) : R_132Poly prm →+* A_132 prm := Ideal.Quotient.mk _

theorem π_132_surjective (prm : R_132.Param.{u}) : Function.Surjective (π_132 prm) :=
  Ideal.Quotient.mk_surjective

/-- **The ideal `(x, y, z) ⊆ A_132`.** -/
noncomputable def m_132 (prm : R_132.Param.{u}) : Ideal (A_132 prm) :=
  Ideal.span {π_132 prm (X 0), π_132 prm (X 1), π_132 prm (X 2)}

/-! ### `(x, y, z)` is maximal -/

theorem range_X_fin_three (prm : R_132.Param.{u}) :
    (Set.range (X : Fin 3 → R_132Poly prm)) = {X 0, X 1, X 2} := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- `f_132 = x² + y³ + z⁷` evaluates to `0` at the origin. -/
theorem eval_zero_f_132 (prm : R_132.Param.{u}) : eval 0 (f_132 prm) = 0 := by simp [f_132]

/-- The evaluation `A_132 → 𝔽` at the origin. -/
noncomputable def ε_132 (prm : R_132.Param.{u}) : A_132 prm →+* prm.F :=
  Ideal.Quotient.lift _ (eval (0 : Fin 3 → prm.F)) <| by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [map_mul, eval_zero_f_132, zero_mul]

@[simp] theorem ε_132_π (prm : R_132.Param.{u}) (p : R_132Poly prm) :
    ε_132 prm (π_132 prm p) = eval 0 p := rfl

theorem ε_132_surjective (prm : R_132.Param.{u}) : Function.Surjective (ε_132 prm) :=
  fun a => ⟨π_132 prm (C a), by simp⟩

theorem ker_ε_132 (prm : R_132.Param.{u}) : RingHom.ker (ε_132 prm) = m_132 prm := by
  apply le_antisymm
  · intro a ha
    obtain ⟨p, rfl⟩ := π_132_surjective prm a
    rw [RingHom.mem_ker, ε_132_π] at ha
    have hp : p ∈ Ideal.span (Set.range (X : Fin 3 → R_132Poly prm)) :=
      mem_span_X_of_eval_zero ha
    rw [range_X_fin_three] at hp
    have : Ideal.map (π_132 prm) (Ideal.span ({X 0, X 1, X 2} : Set (R_132Poly prm))) = m_132 prm := by
      rw [Ideal.map_span, m_132]; congr 1; simp [Set.image_insert_eq]
    exact this ▸ Ideal.mem_map_of_mem _ hp
  · rw [m_132, Ideal.span_le]
    rintro a (rfl | rfl | rfl) <;> simp [RingHom.mem_ker]

instance m_132_isMaximal (prm : R_132.Param.{u}) : (m_132 prm).IsMaximal :=
  ker_ε_132 prm ▸ RingHom.ker_isMaximal_of_surjective (ε_132 prm) (ε_132_surjective prm)

/-- **DART `RING_000132`**: `𝔽[x, y, z]/(x² + y³ + z⁷)` localized at `(x, y, z)`. -/
@[implicit_reducible]
noncomputable def R_132 (prm : R_132.Param.{u}) : Type u := Localization.AtPrime (m_132 prm)

noncomputable instance (prm : R_132.Param.{u}) : CommRing (R_132 prm) :=
  inferInstanceAs (CommRing (Localization.AtPrime (m_132 prm)))

noncomputable instance (prm : R_132.Param.{u}) : IsLocalRing (R_132 prm) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime (m_132 prm)))

instance (prm : R_132.Param.{u}) : Nontrivial (R_132 prm) := inferInstance

attribute [dart_ring] R_132

section

/-- `A_132 = 𝔽[x,y,z]/(x²+y³+z⁷)` is Noetherian: a surjective image of the Noetherian polynomial
ring `𝔽[x,y,z]` (Hilbert basis theorem). -/
noncomputable instance instIsNoetherianRing_A_132 (prm : R_132.Param.{u}) :
    IsNoetherianRing (A_132 prm) :=
  isNoetherianRing_of_surjective (R_132Poly prm) (A_132 prm) (π_132 prm) (π_132_surjective prm)

/-- **`PROP_000064` (Noetherian) holds for `RING_000132`**: `R_132` is the localization
`Localization.AtPrime (m_132 prm)` of the Noetherian ring `A_132 prm`, hence Noetherian. -/
noncomputable instance instIsNoetherianRing_R_132 (prm : R_132.Param.{u}) :
    IsNoetherianRing (R_132 prm) := by
  dsimp [R_132]
  infer_instance

end

end DartLean
