module

public import DartLean.Slop.Rings.R_61.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial

@[expose] public section

open Cardinal MvPolynomial

namespace DartLean

@[dart_ring_fact]
theorem R_61_card_eq : Cardinal.mk R_61 = ℵ₀ :=
  Cardinal.mk_eq_aleph0 R_61

/-- `ringKrullDim R_61 = 2`, DART's recorded classical Krull dimension for `RING_000061`.

`ringKrullDim` of a localization at a prime is that prime's height
(`IsLocalization.AtPrime.ringKrullDim_eq_height`), so this is `height (X, Y) = 2` in `ℚ[X, Y]`:

* `≤`: `Ideal.height_le_ringKrullDim_of_isPrime` together with
  `MvPolynomial.ringKrullDim_of_isNoetherianRing`, which gives `dim ℚ[X, Y] = dim ℚ + 2 = 2`;
* `≥`: the chain `⊥ < (X) < (X, Y)`, twice `Ideal.height_add_one_le_of_lt_of_isPrime`.  Here
  `(X)` is presented as `RingHom.ker phi_61` — prime because `ℚ⟦T⟧` is a domain — which is
  contained in `m_61` because the constant term of `phi_61 f` is `f`'s value at the origin
  (`constantCoeff_phi_61`), and properly so because `Y ∈ m_61` maps to `T ≠ 0`. -/
@[dart_ring_fact]
theorem R_61_krullDim_eq : ringClassicalKrullDim R_61 = 2 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have hloc : ringKrullDim R_61 = m_61.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height m_61 R_61
  have hdim : ringKrullDim Q2_61 = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp [ringKrullDim_eq_zero_of_field]
  have : (RingHom.ker phi_61).IsPrime := RingHom.ker_isPrime phi_61
  have hup : (m_61.height : WithBot ℕ∞) ≤ 2 := by
    rw [← hdim]; exact Ideal.height_le_ringKrullDim_of_isPrime
  have hK_le : RingHom.ker phi_61 ≤ m_61 := by
    intro f hf
    rw [RingHom.mem_ker] at hf
    rw [mem_m_61, ← constantCoeff_phi_61, hf, map_zero]
  have h1 : (⊥ : Ideal Q2_61) < RingHom.ker phi_61 := by
    refine lt_of_le_of_ne bot_le (fun h ↦ ?_)
    have hmem : X_61 ∈ RingHom.ker phi_61 := by rw [RingHom.mem_ker]; exact phi_61_X
    rw [← h] at hmem
    exact MvPolynomial.X_ne_zero (R := ℚ) (σ := Fin 2) 0 hmem
  have h2 : RingHom.ker phi_61 < m_61 := by
    refine lt_of_le_of_ne hK_le (fun h ↦ ?_)
    have hY : Y_61 ∈ m_61 := by rw [mem_m_61]; simp [Y_61]
    rw [← h, RingHom.mem_ker, phi_61_Y] at hY
    exact PowerSeries.X_ne_zero hY
  have e1 : (1 : ℕ∞) ≤ (RingHom.ker phi_61).height := by
    have := Ideal.height_add_one_le_of_lt_of_isPrime h1
    simpa using this
  have e2 : (2 : ℕ∞) ≤ m_61.height := by
    have h3 := Ideal.height_add_one_le_of_lt_of_isPrime h2
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ (RingHom.ker phi_61).height + 1 := by gcongr
      _ ≤ m_61.height := h3
  have hge : (2 : WithBot ℕ∞) ≤ (m_61.height : WithBot ℕ∞) := by
    have := (WithBot.coe_le_coe (a := (2 : ℕ∞)) (b := m_61.height)).mpr e2
    simpa using this
  rw [hloc]
  exact le_antisymm hup hge

/-- DART's `DIM_000002` (composition length) for `RING_000061`: `∞`.  `R_61` is a
commutative ring of nonzero Krull dimension (`R_61_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_61_length_eq : Module.length R_61 R_61 = ⊤ := by
  have hnt : Nontrivial R_61 := by unfold R_61; infer_instance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_61_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000061`, **right** value: `∞`.
`R_61` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_61_length_op_eq : Module.length R_61ᵐᵒᵖ R_61ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_61]; exact R_61_length_eq

end DartLean
