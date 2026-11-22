module

public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.PowerSeries.Inverse
public import DartLean.Attributes
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open Cardinal MvPolynomial

namespace DartLean

/-! # `RING_000061`: `ℚ[X, Y]` localized at `(X, Y)`

DART's `RING_000061` is the local ring `ℚ[X, Y]_{(X, Y)}` — the standard example of a
`2`-dimensional regular local ring that is *not* complete.

`ℚ[X, Y]` is `MvPolynomial (Fin 2) ℚ`, and the maximal ideal `(X, Y)` is presented as the kernel
of evaluation at the origin (`m_61`), which makes maximality free
(`RingHom.ker_isMaximal_of_surjective`) and is definitionally "zero constant term".

Also set up here, because the interesting facts about `R_61` all go through it: the ring map
`psi_61 : R_61 →+* ℚ⟦T⟧` induced by `X ↦ 0`, `Y ↦ T`.  It exists because a polynomial off `m_61`
has nonzero constant term, hence maps to a unit of `ℚ⟦T⟧`.  It is the cheap substitute for the
isomorphism `R_61 ⧸ (X) ≅ ℚ[Y]_{(Y)}`: a homomorphism is all that is needed to detect `Y`-adic
orders, and it is far less work to build than an isomorphism.
-/

/-- `ℚ[X, Y]`, the polynomial ring that `R_61` localizes.

An `abbrev`, not a `def`: it must stay reducible so that Mathlib's `MvPolynomial` simp set keeps
firing on it.  Only `R_61` itself — the DART ring — is an opaque `def`. -/
abbrev Q2_61 := MvPolynomial (Fin 2) ℚ

instance : Countable Q2_61 :=
  Function.Injective.countable
    (f := fun p : Q2_61 ↦ (show AddMonoidAlgebra ℚ (Fin 2 →₀ ℕ) from p).coeff)
    fun a b h ↦ by
      change (show AddMonoidAlgebra ℚ (Fin 2 →₀ ℕ) from a).coeff = _ at h
      exact AddMonoidAlgebra.coeff_injective h

instance : Infinite Q2_61 :=
  Infinite.of_injective (MvPolynomial.C (σ := Fin 2) (R := ℚ)) (MvPolynomial.C_injective _ _)

/-- `X`, the first variable of `ℚ[X, Y]`. -/
noncomputable def X_61 : Q2_61 := MvPolynomial.X 0

/-- `Y`, the second variable of `ℚ[X, Y]`. -/
noncomputable def Y_61 : Q2_61 := MvPolynomial.X 1

/-- The maximal ideal `(X, Y) ⊆ ℚ[X, Y]`, as the kernel of evaluation at the origin — i.e. the
polynomials with zero constant term. -/
noncomputable def m_61 : Ideal Q2_61 := RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ))

theorem mem_m_61 {f : Q2_61} : f ∈ m_61 ↔ MvPolynomial.eval (0 : Fin 2 → ℚ) f = 0 := Iff.rfl

instance m_61_isMaximal : m_61.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun r ↦ ⟨MvPolynomial.C r, by simp⟩

instance m_61_isPrime : m_61.IsPrime := m_61_isMaximal.isPrime

/-- DART's `RING_000061`: `ℚ[X, Y]_{(X, Y)}`. -/
@[implicit_reducible]
noncomputable def R_61 := Localization.AtPrime m_61

noncomputable instance : CommRing R_61 := by unfold R_61; infer_instance
noncomputable instance : Algebra Q2_61 R_61 := by unfold R_61; infer_instance
instance : IsLocalization.AtPrime R_61 m_61 := by unfold R_61; infer_instance
instance : IsLocalRing R_61 := by unfold R_61; infer_instance

instance R_61_isDomain : IsDomain R_61 :=
  IsLocalization.isDomain_localization m_61.primeCompl_le_nonZeroDivisors

instance R_61_isNoetherianRing : IsNoetherianRing R_61 :=
  IsLocalization.isNoetherianRing m_61.primeCompl R_61 (inferInstance : IsNoetherianRing Q2_61)

/-- The structure map `ℚ[X, Y] → R_61` is injective: `m_61`'s complement consists of
nonzerodivisors in a domain. -/
theorem R_61_algebraMap_injective : Function.Injective (algebraMap Q2_61 R_61) :=
  IsLocalization.injective R_61 m_61.primeCompl_le_nonZeroDivisors

instance R_61_countable : Countable R_61 :=
  Function.Surjective.countable
    (f := fun p : Q2_61 × m_61.primeCompl ↦ IsLocalization.mk' R_61 p.1 p.2)
    fun z ↦ by
      obtain ⟨p, hp⟩ := IsLocalization.mk'_surjective m_61.primeCompl z
      exact ⟨p, hp⟩

instance R_61_infinite : Infinite R_61 :=
  Infinite.of_injective _ R_61_algebraMap_injective

/-! ### The order map `R_61 → ℚ⟦T⟧` -/

/-- `ℚ[X, Y] → ℚ⟦T⟧`, `X ↦ 0`, `Y ↦ T`. -/
noncomputable def phi_61 : Q2_61 →+* PowerSeries ℚ :=
  (MvPolynomial.aeval (R := ℚ) ![(0 : PowerSeries ℚ), PowerSeries.X]).toRingHom

@[simp] theorem phi_61_X : phi_61 X_61 = 0 := by simp [phi_61, X_61]

@[simp] theorem phi_61_Y : phi_61 Y_61 = PowerSeries.X := by simp [phi_61, Y_61]

/-- The constant term of `phi_61 f` is the value of `f` at the origin: both sides are ring
homomorphisms `ℚ[X, Y] → ℚ` agreeing on the constants and on the two variables. -/
theorem constantCoeff_phi_61 (f : Q2_61) :
    PowerSeries.constantCoeff (phi_61 f) = MvPolynomial.eval (0 : Fin 2 → ℚ) f := by
  revert f
  suffices h : (PowerSeries.constantCoeff.comp phi_61) = MvPolynomial.eval (0 : Fin 2 → ℚ) from
    fun f ↦ congrFun (congrArg DFunLike.coe h) f
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
  · simp [phi_61]
  · fin_cases i <;> simp [phi_61]

/-- Off `m_61` a polynomial has nonzero constant term, so its image in `ℚ⟦T⟧` is a unit. -/
theorem isUnit_phi_61_of_notMem {s : Q2_61} (hs : s ∈ m_61.primeCompl) : IsUnit (phi_61 s) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_phi_61]
  exact isUnit_iff_ne_zero.mpr (by simpa [mem_m_61] using hs)

/-- **The order map.** `R_61 → ℚ⟦T⟧` sending `X ↦ 0` and `Y ↦ T`, obtained from `phi_61` by the
universal property of the localization. -/
noncomputable def psi_61 : R_61 →+* PowerSeries ℚ :=
  IsLocalization.lift (M := m_61.primeCompl) (g := phi_61) fun y ↦ isUnit_phi_61_of_notMem y.property

@[simp] theorem psi_61_algebraMap (f : Q2_61) : psi_61 (algebraMap Q2_61 R_61 f) = phi_61 f :=
  IsLocalization.lift_eq _ f

/-- `x`, the image of `X` in `R_61`. -/
noncomputable def x_61 : R_61 := algebraMap Q2_61 R_61 X_61

/-- `y`, the image of `Y` in `R_61`. -/
noncomputable def y_61 : R_61 := algebraMap Q2_61 R_61 Y_61

@[simp] theorem psi_61_x : psi_61 x_61 = 0 := by simp [x_61]

@[simp] theorem psi_61_y : psi_61 y_61 = PowerSeries.X := by simp [y_61]

theorem x_61_ne_zero : x_61 ≠ 0 := by
  intro h
  have hX : X_61 = 0 := R_61_algebraMap_injective (by simpa [x_61] using h)
  exact MvPolynomial.X_ne_zero (R := ℚ) (σ := Fin 2) 0 hX

/-! ### Krull dimension -/

/-! ### Subsets -/

/-- `x` is a nonunit: `X ∈ m_61`, and an element of the prime stays a nonunit after localizing
at that prime. -/
theorem X_61_mem_m_61 : X_61 ∈ m_61 := by
  rw [mem_m_61]
  simp [X_61]

theorem x_61_not_isUnit : ¬ IsUnit x_61 := by
  intro h
  have h' : IsUnit (algebraMap Q2_61 R_61 X_61) := h
  have h2 := (IsLocalization.AtPrime.isUnit_to_map_iff R_61 m_61 X_61).mp h'
  exact h2 X_61_mem_m_61

/-- `R_61` is not a field: `x` is a nonzero nonunit. -/
theorem R_61_not_isField : ¬ IsField R_61 := by
  intro hF
  obtain ⟨b, hb⟩ := hF.mul_inv_cancel x_61_ne_zero
  exact x_61_not_isUnit (IsUnit.of_mul_eq_one b hb)

attribute [dart_ring] R_61

end DartLean
