module

public import DartLean.Slop.Rings.R_141.N2Charts
public import DartLean.Slop.Excellence.MvPolynomialInfiniteN2
public import DartLean.Slop.CommutativeAlgebra.GoldmanDVR
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_141.Def
public import Mathlib.Data.Finsupp.Encodable
public import DartLean.Slop.RingProperties.P_153.Def

@[expose] public section

/-! # `R_141`: ring-property facts

Proofs of `P_m` facts about `R_141` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

universe u

/-- `RING_000141 × PROP_000138`: the non-`h`-local Bézout domain `(k[G⁺])_T` is N-2, for every
coefficient field `k` (any characteristic).  Polynomial charts (`R_141.exists_chart`: at every
maximal ideal, `R` is a localization of a polynomial ring `k[y_0, …, y_N][x_0, x_1, …]` at
elements outside the ideal) glue the N-2 property of the base rings `k[y_0, …, y_N]`
(`R_141.isN2_of_charts`).  The gluing descends along a finite set of generators of `L / Frac R`
(a scaled `K`-basis), not a primitive element, so no separability is needed. -/
@[dart_ring_property]
theorem P_138_R_141 (prm : R_141.Param.{u}) : P_138 (R_141 prm) :=
  InfPolyN2.P_138_of_isN2 (R := (R_141 prm)) R_141.isN2

end

section

universe u

variable (prm : R_141.Param.{u})

open R_141

/-! ### `RING_000141` is a Goldman domain (`PROP_000145`)

Take `u = X^𝟙`.  A nonzero element is a unit times `X^s` (`R_141.exists_eq_unit_mul_mo`), and `s`
is eventually constant, hence bounded by some `B`; then `X^s ∣ X^{B·𝟙} = uᴮ`.  So every nonzero
element divides a power of `u`, i.e. `Frac R = R[u⁻¹]` (`P_145_of_forall_dvd_pow`). -/

/-- **`RING_000141` is a Goldman domain.** -/
@[dart_ring_property]
theorem P_145_R_141 : P_145 (R_141 prm) := by
  refine P_145_of_forall_dvd_pow (R := (R_141 prm)) (mo prm.k one141) (mo_ne_zero _) fun b hb => ?_
  obtain ⟨s, v, hv, rfl⟩ := exists_eq_unit_mul_mo (r := (b : Localization (T141sub prm.k))) hb
  obtain ⟨N, c, hc⟩ := s.property.2
  set B : ℕ := (Finset.range N).sup (fun k => ((s : ℕ → ℤ) k).toNat) ⊔ c.toNat
  have hle : ∀ k, (s : ℕ → ℤ) k ≤ ((B • one141 : Pos_141) : ℕ → ℤ) k := by
    intro k
    rw [Pos_nsmul_coe, one141_coe, mul_one]
    have h0 := P_141_nonneg s k
    by_cases hk : k < N
    · have := Finset.le_sup (α := ℕ) (f := fun k => ((s : ℕ → ℤ) k).toNat) (Finset.mem_range.mpr hk)
      have h2 : (((Finset.range N).sup (fun k => ((s : ℕ → ℤ) k).toNat) : ℕ) : ℤ) ≤ B := by
        exact_mod_cast le_sup_left
      omega
    · rw [hc k (by omega)]
      have h2 : (c.toNat : ℤ) ≤ B := by exact_mod_cast le_sup_right
      omega
  obtain ⟨w, hw⟩ := mo_dvd_of_le (𝕜 := prm.k) hle
  refine ⟨B, ((↑hv.unit⁻¹ : Localization (T141sub prm.k)) * w : Localization (T141sub prm.k)), ?_⟩
  change mo prm.k one141 ^ B = v * mo prm.k s * (↑hv.unit⁻¹ * w)
  rw [← mo_nsmul, hw]
  calc mo prm.k s * w = (v * ↑hv.unit⁻¹) * (mo prm.k s * w) := by rw [hv.mul_val_inv, one_mul]
    _ = v * mo prm.k s * (↑hv.unit⁻¹ * w) := by ring

end

section

universe u


/-- The positive cone `G⁺` of eventually constant integer sequences is countable: each such
sequence is a constant plus a finitely supported sequence. -/
theorem countable_Pos_141 : Countable Pos_141 := by
  have hr : Set.Countable (Set.range (fun p : ℤ × (ℕ →₀ ℤ) => fun n : ℕ => p.1 + p.2 n)) :=
    Set.countable_range _
  refine (hr.mono ?_).to_subtype
  rintro g ⟨-, N, c, hN⟩
  refine ⟨(c, Finsupp.ofSupportFinite (fun n => g n - c) ?_), ?_⟩
  · refine (Set.finite_Iio N).subset fun n hn => ?_
    by_contra h
    exact hn (by simp [hN n (not_lt.mp h)])
  · funext n
    simp

/-- `G⁺` is infinite: it contains the constant sequences. -/
theorem infinite_Pos_141 : Infinite Pos_141 :=
  Infinite.of_injective
    (fun n : ℕ => (⟨fun _ => (n : ℤ), fun _ => by positivity, 0, n, fun _ _ => rfl⟩ : Pos_141))
    fun a b h => by
      have := congrArg (fun g : Pos_141 => (g : ℕ → ℤ) 0) h
      simpa using this

/-- `#k[G⁺] = #k ⊔ ℵ₀`: `k[G⁺]` is `G⁺ →₀ k` with `G⁺` countably infinite. -/
theorem mk_A_141 (k : Type u) [Field k] : Cardinal.mk (A_141 k) = Cardinal.mk k ⊔ Cardinal.aleph0 := by
  have := countable_Pos_141
  have := infinite_Pos_141
  rw [Cardinal.mk_congr (AddMonoidAlgebra.coeffEquiv (R := k) (M := Pos_141)),
    Cardinal.mk_finsupp_lift_of_infinite, Cardinal.mk_eq_aleph0 Pos_141, Cardinal.lift_aleph0,
    Cardinal.lift_uzero, sup_comm]

/-- `#(k[G⁺])_T = #k[G⁺]`: the localization sits between `k[G⁺]` and `k[G⁺] × T`. -/
theorem mk_localization_141 (k : Type u) [Field k] :
    Cardinal.mk (Localization (T141sub k)) = Cardinal.mk (A_141 k) := by
  have hA : Cardinal.aleph0 ≤ Cardinal.mk (A_141 k) := mk_A_141 k ▸ le_sup_right
  refine le_antisymm ?_ (Cardinal.mk_le_of_injective
    (IsLocalization.injective (Localization (T141sub k)) (T_141_le_nonZeroDivisors k)))
  calc Cardinal.mk (Localization (T141sub k)) ≤ Cardinal.mk ((A_141 k) × (T141sub k)) :=
        Cardinal.mk_le_of_surjective
          (f := fun p : (A_141 k) × (T141sub k) => IsLocalization.mk' (Localization (T141sub k)) p.1 p.2)
          (fun x => by
            obtain ⟨a, s, h⟩ := IsLocalization.exists_mk'_eq (T141sub k) x
            exact ⟨(a, s), h⟩)
    _ ≤ Cardinal.mk ((A_141 k) × (A_141 k)) :=
        Cardinal.mk_le_of_injective (f := Prod.map id Subtype.val)
          (Function.Injective.prodMap Function.injective_id Subtype.val_injective)
    _ = Cardinal.mk (A_141 k) := by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hA]

/-- `PROP_000149` (countable) for `RING_000141`, **as a function of the parameter**: `R_141 prm`
is countable exactly when the coefficient field `k` is (`#R = #k ⊔ ℵ₀`).  So the cell varies
across DaRT's family (e.g. `k = ℚ`: countable; `k = ℝ`: not). -/
theorem R_141_countable_iff (prm : R_141.Param.{u}) : P_149 (R_141 prm) ↔ Countable prm.k := by
  change Countable (Localization (T141sub prm.k)) ↔ _
  rw [← Cardinal.mk_le_aleph0_iff, ← Cardinal.mk_le_aleph0_iff, mk_localization_141, mk_A_141]
  simp

end

section

universe u

variable {𝕜 : Type*} [Field 𝕜] (prm : R_141.Param.{u})

open R_141

/-! ### `RING_000141` is an almost Dedekind domain (`PROP_000153`)

For a maximal ideal `𝔪`, `R_141.exists_uniformizer` gives `π ∈ 𝔪` (`X^{eₙ}` or `X^𝟙`) with every
nonzero element equal to `π^k` up to factors outside `𝔪`.  In `R_𝔪` those factors are units, so
every nonzero element is a unit times a power of the non-unit `π`, and `R_𝔪` is a DVR
(`R_141.isDiscreteValuationRing_of_forall_eq_unit_mul_pow`). -/

namespace R_141

theorem isDiscreteValuationRing_localization (𝔪 : Ideal (R_141 prm))
    (hm : 𝔪.IsMaximal) [𝔪.IsPrime] [IsDomain (Localization.AtPrime 𝔪)] :
    IsDiscreteValuationRing (Localization.AtPrime 𝔪) := by
  obtain ⟨π, hπ, hπ0, hrel⟩ := exists_uniformizer hm
  have hinj : Function.Injective (algebraMap (R_141 prm) (Localization.AtPrime 𝔪)) :=
    IsLocalization.injective (R := (R_141 prm)) (M := 𝔪.primeCompl)
      (Localization.AtPrime 𝔪) 𝔪.primeCompl_le_nonZeroDivisors
  refine isDiscreteValuationRing_of_forall_eq_unit_mul_pow
    (π := algebraMap (R_141 prm) (Localization.AtPrime 𝔪) π)
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔪 π).mpr hπ)
    (fun h => hπ0 (hinj (h.trans (map_zero _).symm))) fun z hz => ?_
  obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl z
  have hspec := IsLocalization.mk'_spec (Localization.AtPrime 𝔪) r t
  have hr : r ≠ 0 := by
    rintro rfl
    exact hz (by simp)
  obtain ⟨k, a, b, ha, hb, hab⟩ := hrel r hr
  set Ua := (IsLocalization.map_units (Localization.AtPrime 𝔪) (⟨a, ha⟩ : 𝔪.primeCompl)).unit
  set Ub := (IsLocalization.map_units (Localization.AtPrime 𝔪) (⟨b, hb⟩ : 𝔪.primeCompl)).unit
  set Ut := (IsLocalization.map_units (Localization.AtPrime 𝔪) t).unit
  refine ⟨k, Ub * (Ut * Ua)⁻¹, ?_⟩
  have e1 : IsLocalization.mk' (Localization.AtPrime 𝔪) r t * ↑(Ut * Ua)
      = ↑Ub * algebraMap (R_141 prm) (Localization.AtPrime 𝔪) π ^ k := by
    rw [Units.val_mul]
    simp only [Ua, Ub, Ut, IsUnit.unit_spec]
    rw [← mul_assoc, hspec, ← map_pow, mul_comm, ← map_mul, hab, map_mul]
  change IsLocalization.mk' (Localization.AtPrime 𝔪) r t = _
  rw [(Units.eq_mul_inv_iff_mul_eq _).mpr e1, Units.val_mul]
  ring

end R_141

/-- **`RING_000141` is an almost Dedekind domain.** -/
@[dart_ring_property]
theorem P_153_R_141 : P_153 (R_141 prm) := by
  refine ⟨CommMagma.to_isCommutative, inferInstance, Or.inr fun 𝔪 hm => ?_⟩
  exact R_141.isDiscreteValuationRing_localization _ 𝔪 hm

end

end DartLean
