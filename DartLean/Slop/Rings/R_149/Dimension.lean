module

public import DartLean.Slop.Rings.R_149.KillX
public import DartLean.Slop.Rings.R_149.Properties
public import DartLean.Slop.Dimension.KrullDimNilKernel
public import TauCeti.RingTheory.KrullDimension.PowerSeries
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UniformDimConstructions
public import DartLean.Slop.QuasiFrobenius.MininjectiveKaschSocle

@[expose] public section

universe u

namespace DartLean

open R_149

namespace R_149

open MvPowerSeries R_149

variable (prm : R_149.Param.{u})

/-- A lift of the 0/1 series `∑ g(n) yⁿ ∈ k[[y]]` to `k[[x, y]]`, supported on the `x`-free
monomials. -/
noncomputable def sec (g : ℕ → Bool) : R_149Series prm :=
  fun m => if m 0 = 0 ∧ g (m 1) = true then 1 else 0

theorem coeff_kill_sec (g : ℕ → Bool) (n : ℕ) :
    PowerSeries.coeff n (kill prm (sec prm g)) = if g n = true then 1 else 0 := by
  have h1 : PowerSeries.coeff n (kill prm (sec prm g)) =
      MvPowerSeries.coeff (Finsupp.embDomain eY (Finsupp.single () n)) (sec prm g) :=
    MvPowerSeries.coeff_killCompl _ _
  have h2 : Finsupp.embDomain eY (Finsupp.single () n) = Finsupp.single (1 : Fin 2) n := by
    have := embDomain_eq (m := Finsupp.single (1 : Fin 2) n) (by simp)
    simpa using this
  rw [h1, h2]
  change (if (Finsupp.single (1 : Fin 2) n) 0 = 0 ∧ g ((Finsupp.single (1 : Fin 2) n) 1) = true
    then (1 : prm.k) else 0) = _
  simp

end R_149

/-- **`#R_149 prm = 𝔠`** (DART `DIM_000003`): for any countably infinite field `k`, the quotient
of `k[[x, y]]` is of cardinality `𝔠` (`≤` since it is a quotient of `ℕ² → k`; `≥` since it maps
onto-and-splits `k[[y]]`, which contains `ℕ → Bool`). -/
@[dart_ring_fact]
theorem R_149_card_eq (prm : R_149.Param.{u}) : Cardinal.mk (R_149 prm) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · refine (Cardinal.mk_le_of_surjective (π_149_surjective prm)).trans ?_
    have hk : Cardinal.mk prm.k = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 _
    have hm : Cardinal.mk (Fin 2 →₀ ℕ) = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 _
    change Cardinal.mk ((Fin 2 →₀ ℕ) → prm.k) ≤ _
    rw [Cardinal.mk_arrow, hk, hm]
    simp [Cardinal.aleph0_power_aleph0]
  · have hb : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
      rw [Cardinal.mk_arrow]
      simp [Cardinal.two_power_aleph0]
    have hb' : Cardinal.lift.{u} (Cardinal.mk (ℕ → Bool)) = Cardinal.continuum := by
      rw [hb]; simp
    have hinj : Function.Injective (fun g : ℕ → Bool => π_149 prm (R_149.sec prm g)) := by
      intro g h hgh
      have h1 : kill prm (R_149.sec prm g) = kill prm (R_149.sec prm h) := by
        rw [← φ₀_π, ← φ₀_π]
        exact congrArg (φ₀ prm) hgh
      funext n
      have h2 := congrArg (PowerSeries.coeff n) h1
      rw [R_149.coeff_kill_sec, R_149.coeff_kill_sec] at h2
      cases hg : g n <;> cases hh : h n <;> simp_all
    have := Cardinal.lift_mk_le_lift_mk_of_injective hinj
    rw [hb] at this
    simpa using this

/-- **`ringKrullDim R_149 = 1`** (DART `DIM_000001`): `φ₀ : R_149 ↠ k[[y]]` has kernel `(x)` with
`x² = 0`, so it preserves Krull dimension, and `dim k[[y]] = dim k + 1 = 1`. -/
@[dart_ring_fact]
theorem R_149_krullDim_eq (prm : R_149.Param.{u}) : ringClassicalKrullDim (R_149 prm) = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have hker : RingHom.ker (R_149.φ₀ prm) ≤ nilradical (R_149 prm) := by
    rw [R_149.ker_φ₀, Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨2, by rw [pow_two, x_149_mul_self]; exact Submodule.zero_mem _⟩
  rw [← ringKrullDim_eq_of_surjective_of_ker_le_nilradical _ (R_149.φ₀_surjective prm) hker,
    PowerSeries.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

section
/-- **DART's `DIM_000006` for `RING_000149`**: uniform dimension `2`, for every countably
infinite field `k` (the ring is commutative, so this is both cells). -/
@[dart_ring_fact]
theorem R_149_udim_eq (prm : R_149.Param.{u}) : udim (R_149 prm) (R_149 prm) = 2 :=
  UDC.udim_eq_two_of_comm (R_149.φ₀ prm) (g := x_149 prm) (z := y_149 prm)
    (fun r h => by rw [← R_149.ker_φ₀]; exact h)
    (DartLean.MinInjKasch.isUniformSubmodule_of_isAtom (isAtom_span_x_149 prm))
    (by rw [mul_comm]; exact R_149.x_mul_y prm)
    (by rw [R_149.φ₀_y]; exact PowerSeries.X_ne_zero)
end

end DartLean
