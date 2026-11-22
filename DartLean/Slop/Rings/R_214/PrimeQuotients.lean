module

public import DartLean.Slop.Excellence.LocalizationExcellent
public import DartLean.Slop.Rings.R_214.Primes

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # Every prime of `RING_000214` lies over a localization of `K[t]`

Every prime `P` of `R_214` contains some `Q_k = ker θ_k` with `1 ≤ k ≤ ∞` (`exists_Q_le`, with
`Q_1 ⊆ 𝔪 ⊆ Q_0` to avoid `k = 0`).  For such `k`, `ρ_k : S → K[t]` is surjective (`x₁ ↦ t`), so
`θ_k` factors through the surjection `f_k : R_214 → K[t]_{M_k}`, `M_k = ρ_k(S ∖ 𝔪)`, and
`ker f_k ⊆ Q_k ⊆ P`.  `K[t]_{M_k}` is a localization of a finite-type `K`-algebra, hence
universally catenary and universally Japanese; both properties pass to `R_214 ⧸ ker f_k`, and
`PrimeQuotientCover` lifts them to `R_214` (Stacks-style "check below every prime"). -/

namespace R_214

variable (prm : R_214.Param.{u})

theorem θ_algebraMap_ne_zero (k : ℕ∞) (s : (m_214 prm).primeCompl) :
    θ prm k (algebraMap (R_214Base prm) (R_214 prm) s) ≠ 0 := by
  rw [θ_algebraMap, ← map_zero (algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K)))]
  exact (IsFractionRing.injective (Polynomial prm.K) _).ne (ρ_ne_zero_of_mem prm _ s.property)

theorem maximalIdeal_le_Q_zero : IsLocalRing.maximalIdeal (R_214 prm) ≤ Q prm 0 := by
  intro y hy
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (m_214 prm).primeCompl y
  have ha : a ∈ m_214 prm := (IsLocalization.AtPrime.mk'_mem_maximal_iff _ _ _ _).mp hy
  rw [Q, RingHom.mem_ker]
  change θ prm 0 (IsLocalization.mk' (R_214 prm) a s) = 0
  have hspec := IsLocalization.mk'_spec (R_214 prm) a s
  have h2 := congrArg (θ prm 0) hspec
  rw [map_mul, θ_algebraMap (f := a), ρ_zero_eq_zero_of_mem prm ha, map_zero] at h2
  exact (mul_eq_zero.mp h2).resolve_right (θ_algebraMap_ne_zero prm 0 s)

theorem exists_Q_le_one (p : Ideal (R_214 prm)) [p.IsPrime] :
    ∃ k : ℕ∞, 1 ≤ k ∧ Q prm k ≤ p := by
  obtain ⟨k, hk⟩ := exists_Q_le prm p
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨1, le_rfl, le_trans ?_ ((maximalIdeal_le_Q_zero prm).trans hk)⟩
    exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
  · exact ⟨k, Order.one_le_iff_ne_zero.mpr hk0, hk⟩

theorem ρ_surjective {k : ℕ∞} (hk : 1 ≤ k) : Function.Surjective (ρ prm k) := by
  intro p
  induction p using Polynomial.induction_on with
  | C a => exact ⟨π_214 prm (C a), by simp [ρ_π]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | monomial n a h =>
    obtain ⟨y, hy⟩ := h
    refine ⟨y * x_214 prm 1, ?_⟩
    rw [map_mul, hy, ρ_x, pt, ite_eq_left (by simpa using hk), pow_succ, mul_assoc]

/-- `M_k = ρ_k(S ∖ 𝔪) ⊆ K[t]`. -/
noncomputable def Mk (k : ℕ∞) : Submonoid (Polynomial prm.K) :=
  (m_214 prm).primeCompl.map (ρ prm k)

theorem le_comap_Mk (k : ℕ∞) : (m_214 prm).primeCompl ≤ (Mk prm k).comap (ρ prm k) :=
  fun _ hs => Submonoid.mem_map_of_mem _ hs

/-- `f_k : R_214 → K[t]_{M_k}`. -/
noncomputable def fk (k : ℕ∞) : R_214 prm →+* Localization (Mk prm k) :=
  IsLocalization.map (M := (m_214 prm).primeCompl) (T := Mk prm k) _ (ρ prm k)
    (le_comap_Mk prm k)

theorem fk_surjective {k : ℕ∞} (hk : 1 ≤ k) : Function.Surjective (fk prm k) := by
  intro z
  obtain ⟨⟨p, ⟨m, hm⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Mk prm k) z
  obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.mp hm
  obtain ⟨a, rfl⟩ := ρ_surjective prm hk p
  refine ⟨IsLocalization.mk' (R_214 prm) a (⟨s, hs⟩ : (m_214 prm).primeCompl), ?_⟩
  rw [fk, IsLocalization.map_mk']

/-- `K[t]_{M_k} → K(t)`. -/
noncomputable def gk (k : ℕ∞) : Localization (Mk prm k) →+* FractionRing (Polynomial prm.K) :=
  IsLocalization.lift (M := Mk prm k) (g := algebraMap (Polynomial prm.K) _) fun m => by
    obtain ⟨s, hs, hm⟩ := Submonoid.mem_map.mp m.property
    refine Ne.isUnit ?_
    rw [← hm, ← map_zero (algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K)))]
    exact (IsFractionRing.injective (Polynomial prm.K) _).ne (ρ_ne_zero_of_mem prm _ hs)

theorem gk_comp_fk (k : ℕ∞) : (gk prm k).comp (fk prm k) = θ prm k := by
  refine IsLocalization.ringHom_ext (m_214 prm).primeCompl (RingHom.ext fun a => ?_)
  simp only [RingHom.comp_apply, fk, gk, IsLocalization.map_eq, IsLocalization.lift_eq,
    θ_algebraMap]

theorem ker_fk_le (k : ℕ∞) : RingHom.ker (fk prm k) ≤ Q prm k := fun y hy => by
  rw [Q, RingHom.mem_ker, ← gk_comp_fk, RingHom.comp_apply, RingHom.mem_ker.mp hy, map_zero]

theorem isUniversallyCatenaryRing_loc (k : ℕ∞) :
    IsUniversallyCatenaryRing (Localization (Mk prm k)) :=
  (isUniversallyCatenaryRing_of_finiteType_field (K := prm.K) (Polynomial prm.K)
    inferInstance).of_isLocalization (Mk prm k) _

theorem P_139_loc (k : ℕ∞) : P_139 (Localization (Mk prm k)) :=
  P_139_of_isLocalization (Polynomial prm.K)
    (isGrothendieckRing_of_finiteType_field (K := prm.K) (Polynomial prm.K) inferInstance)
    (isJ2_of_finiteType_field (K := prm.K) (Polynomial prm.K) inferInstance) (Mk prm k) _

end R_214

end DartLean
