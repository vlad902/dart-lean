module

public import DartLean.Slop.Polynomial.MvPolynomialSpanX
public import Mathlib.Algebra.Field.ULift
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import DartLean.Attributes

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # DART `RING_000214`: an ACCP ring whose polynomial ring is not ACCP

DaRT: *Let `K` be a field and `X_1, X_2, …` be indeterminates over `K`.  Let
`R_0 = K[X_1, X_2, …] / ({X_n(X_{n-1} - X_n) ∣ n ≥ 2})`.  Let `x_n` denote the image of `X_n`
in `R_0`.  Let `R` be the localization of `R_0` at the ideal `(x_1, x_2, …)`.*

`K` is a free parameter, so `R_214` is an explicit function of `R_214.Param`; nothing below
unfolds `R_214.Param.nonempty`'s witness `ℚ`.

The variables are indexed by `ℕ+ = {1, 2, …}`, exactly DaRT's index set, and the relation family
is written as `X_{n+1}(X_n - X_{n+1})` for `n : ℕ+`, which enumerates DaRT's
`X_n(X_{n-1} - X_n)` for `n ≥ 2` without any truncated subtraction.

"Localization at the ideal `(x_1, x_2, …)`" is localization at the complement of that ideal,
i.e. `Localization.AtPrime`: `m_214` is in fact *maximal*, being the kernel of the surjection
`R_0 → K` induced by `X_n ↦ 0` (`ev_214`, `m_214_eq_ker`). -/

/-- DaRT's free parameter for `RING_000214`: a **field** `K`.  DaRT states no further
hypothesis. -/
structure R_214.Param where
  /-- The coefficient field. -/
  K : Type u
  [field : Field K]

attribute [instance] R_214.Param.field

/-- Vacuity guard: an empty `Param` would make every cell about `R_214` vacuously true.  The
witness is `ℚ`, lifted into `Type u`. -/
instance R_214.Param.nonempty : Nonempty R_214.Param.{u} := ⟨{ K := ULift.{u} ℚ }⟩

/-- `K[X_1, X_2, …]`, the polynomial ring on the countably many indeterminates `X_n`, `n ≥ 1`. -/
abbrev R_214Poly (prm : R_214.Param.{u}) : Type u := MvPolynomial ℕ+ prm.K

/-- The defining ideal `({X_n(X_{n-1} - X_n) ∣ n ≥ 2}) ◁ K[X_1, X_2, …]`, enumerated as
`X_{n+1}(X_n - X_{n+1})` for `n : ℕ+`. -/
noncomputable def I_214 (prm : R_214.Param.{u}) : Ideal (R_214Poly prm) :=
  Ideal.span (Set.range fun n : ℕ+ => X (n + 1) * (X n - X (n + 1)))

theorem I_214_le_ker_eval_zero (prm : R_214.Param.{u}) :
    I_214 prm ≤ RingHom.ker (eval (0 : ℕ+ → prm.K)) := by
  rw [I_214, Ideal.span_le]
  rintro _ ⟨n, rfl⟩
  simp [SetLike.mem_coe, RingHom.mem_ker]

/-- DaRT's `R_0 = K[X_1, X_2, …] / ({X_n(X_{n-1} - X_n) ∣ n ≥ 2})`. -/
@[implicit_reducible]
noncomputable def R_214Base (prm : R_214.Param.{u}) : Type u := R_214Poly prm ⧸ I_214 prm

noncomputable instance (prm : R_214.Param.{u}) : CommRing (R_214Base prm) :=
  inferInstanceAs (CommRing (R_214Poly prm ⧸ I_214 prm))

/-- The residue map `K[X_1, X_2, …] → R_0`. -/
noncomputable def π_214 (prm : R_214.Param.{u}) : R_214Poly prm →+* R_214Base prm :=
  Ideal.Quotient.mk (I_214 prm)

theorem π_214_surjective (prm : R_214.Param.{u}) : Function.Surjective (π_214 prm) :=
  Ideal.Quotient.mk_surjective

/-- `x_n`, the image of `X_n` in `R_0`. -/
noncomputable def x_214 (prm : R_214.Param.{u}) (n : ℕ+) : R_214Base prm := π_214 prm (X n)

/-- The map `R_0 → K` induced by `X_n ↦ 0`. -/
noncomputable def ev_214 (prm : R_214.Param.{u}) : R_214Base prm →+* prm.K :=
  Ideal.Quotient.lift (I_214 prm) (eval (0 : ℕ+ → prm.K))
    fun _ ha => RingHom.mem_ker.mp (I_214_le_ker_eval_zero prm ha)

@[simp]
theorem ev_214_π (prm : R_214.Param.{u}) (f : R_214Poly prm) :
    ev_214 prm (π_214 prm f) = eval 0 f := rfl

theorem ev_214_surjective (prm : R_214.Param.{u}) : Function.Surjective (ev_214 prm) :=
  fun c => ⟨π_214 prm (C c), by simp⟩

/-- DaRT's ideal `(x_1, x_2, …) ◁ R_0`. -/
noncomputable def m_214 (prm : R_214.Param.{u}) : Ideal (R_214Base prm) :=
  Ideal.span (Set.range (x_214 prm))

theorem m_214_eq_ker (prm : R_214.Param.{u}) : m_214 prm = RingHom.ker (ev_214 prm) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (fun a ha => ?_)
  · rintro _ ⟨n, rfl⟩
    simp [SetLike.mem_coe, RingHom.mem_ker, x_214]
  · obtain ⟨f, rfl⟩ := π_214_surjective prm a
    have hf : eval (0 : ℕ+ → prm.K) f = 0 := by
      simpa using RingHom.mem_ker.mp ha
    have hmem := Ideal.mem_map_of_mem (π_214 prm) (mem_span_X_of_eval_zero hf)
    rw [Ideal.map_span, ← Set.range_comp] at hmem
    exact hmem

instance m_214_isMaximal (prm : R_214.Param.{u}) : (m_214 prm).IsMaximal := by
  rw [m_214_eq_ker]
  exact RingHom.ker_isMaximal_of_surjective (ev_214 prm) (ev_214_surjective prm)

instance m_214_isPrime (prm : R_214.Param.{u}) : (m_214 prm).IsPrime :=
  (m_214_isMaximal prm).isPrime

/-- **DART `RING_000214`**: the localization of `R_0` at the ideal `(x_1, x_2, …)`. -/
@[implicit_reducible]
noncomputable def R_214 (prm : R_214.Param.{u}) : Type u := Localization.AtPrime (m_214 prm)

noncomputable instance (prm : R_214.Param.{u}) : CommRing (R_214 prm) :=
  inferInstanceAs (CommRing (Localization.AtPrime (m_214 prm)))

instance (prm : R_214.Param.{u}) : IsLocalRing (R_214 prm) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime (m_214 prm)))

/-- `R_214` is an `R_214Base`-algebra, and *the* localization of `R_214Base` at `m_214`.

**Both instances or neither.** Once a non-`Localization` `Algebra` instance is in scope,
`Localization.isLocalization` stops matching for `R_214 prm`, so declaring the `Algebra`
instance alone breaks every downstream `IsLocalization` lookup.  `R_212/Def.lean` records the
same pair for its own ring. -/
noncomputable instance (prm : R_214.Param.{u}) : Algebra (R_214Base prm) (R_214 prm) :=
  inferInstanceAs (Algebra (R_214Base prm) (Localization.AtPrime (m_214 prm)))

instance (prm : R_214.Param.{u}) : IsLocalization (m_214 prm).primeCompl (R_214 prm) :=
  inferInstanceAs (IsLocalization (m_214 prm).primeCompl (Localization.AtPrime (m_214 prm)))

instance (prm : R_214.Param.{u}) : Nontrivial (R_214 prm) := inferInstance

attribute [dart_ring] R_214

end DartLean
