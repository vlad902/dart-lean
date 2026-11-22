module

public import DartLean.Slop.Rings.R_43.Def
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.KrullDimNilKernel
public import Mathlib.RingTheory.KrullDimension.PID

@[expose] public section

open TrivSqZeroExt

namespace DartLean

/-- DART's recorded cardinality `ℵ₀` for `RING_000043`. -/
@[dart_ring_fact]
theorem R_43_card_eq : Cardinal.mk R_43 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 _

/-- **DART's recorded classical Krull dimension `1` for `RING_000043`**: the square-zero ideal is
nil, so `Spec R_43 ≅ Spec ℤ`, and `ℤ` is a PID that is not a field. -/
@[dart_ring_fact]
theorem R_43_krullDim_eq : ringClassicalKrullDim R_43 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  change ringKrullDim (TrivSqZeroExt ℤ R_43M) = 1
  rw [← ringKrullDim_quotient_of_le_nilradical _ R_43_kerIdeal_le_nilradical,
    ringKrullDim_eq_of_ringEquiv (TrivInt.quotKerEquiv R_43M),
    ringKrullDim_eq_of_ringEquiv (ULift.ringEquiv : ULift ℤ ≃+* ℤ)]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one ℤ (by
    simpa using (Int.not_isField))

/-- DART's `DIM_000002` (composition length) for `RING_000043`: `∞`.  `R_43` is a
commutative ring of nonzero Krull dimension (`R_43_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_43_length_eq : Module.length R_43 R_43 = ⊤ := by
  have hnt : Nontrivial R_43 := by unfold R_43; infer_instance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_43_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000043`, **right** value: `∞`.
`R_43` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_43_length_op_eq : Module.length R_43ᵐᵒᵖ R_43ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_43]; exact R_43_length_eq

/-- The `2`-component of `⨁_p ℤ/pℤ`. -/
noncomputable def R_43M.coordTwo : R_43M →+ ZMod 2 :=
  DFinsupp.evalAddMonoidHom (β := fun p : Nat.Primes => ZMod (p : ℕ)) R_43M.primeTwo

theorem R_43M.coordTwo_zsmul (r : ℤ) (x : R_43M) :
    R_43M.coordTwo (r • x) = (r : ZMod 2) * R_43M.coordTwo x := by
  rw [map_zsmul, zsmul_eq_mul]

theorem R_43M.coordTwo_single : R_43M.coordTwo (R_43M.single R_43M.primeTwo 1) = 1 :=
  DirectSum.of_eq_same (β := fun p : Nat.Primes => ZMod (p : ℕ)) R_43M.primeTwo (1 : ZMod 2)

/-- **`DIM_000005` for `RING_000043`: weak global dimension `∞`.**  `(0, e₂)` (with `e₂` the
generator of the `ℤ/2` summand) is a loop at the kernel of `R_43 ↠ 𝔽₂`, `(n, x) ↦ n mod 2`: that
kernel kills `e₂`, and the `2`-coordinate splits off `𝔽₂`
(`GlobalDimNonReduced.weakGlobalDim_tsze_eq_top_char`). -/
@[dart_ring_fact]
theorem R_43_weakGlobalDim_eq : weakGlobalDim R_43 = ⊤ := by
  have hsm : ∀ (a : ℤ), (a : ZMod 2) = 0 →
      a • R_43M.single R_43M.primeTwo 1 = 0 := by
    intro a ha
    have : a • R_43M.single R_43M.primeTwo 1 = R_43M.single R_43M.primeTwo (a • (1 : ZMod 2)) :=
      (map_zsmul (DirectSum.of (fun p : Nat.Primes => ZMod (p : ℕ)) R_43M.primeTwo) a
        (1 : ZMod 2)).symm
    have h0 : a • (1 : ZMod 2) = 0 := by rw [zsmul_eq_mul, mul_one]; exact ha
    rw [this]
    exact R_43M.single_eq_zero_iff.2 h0
  exact GlobalDimNonReduced.weakGlobalDim_tsze_eq_top_char (Int.castRingHom (ZMod 2))
    ZMod.intCast_surjective R_43M.coordTwo R_43M.coordTwo_zsmul
    (fun a x ha => by
      change R_43M.coordTwo (a • x) = 0
      rw [R_43M.coordTwo_zsmul]; simp only [eq_intCast] at ha; rw [ha, zero_mul])
    R_43M.coordTwo_single (fun a ha => hsm a (by simpa using ha))
    (fun a ha => hsm a (by simpa using ha))

/-- **`DIM_000004` for `RING_000043`: global dimension `∞`** (both sides, `R_43` being
commutative). -/
@[dart_ring_fact]
theorem R_43_globalDimension_eq : globalDimension.{0} R_43 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_43_weakGlobalDim_eq

end DartLean
