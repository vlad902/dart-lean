module

public import DartLean.Slop.Rings.R_138.Jacobian
public import DartLean.Slop.CommutativeAlgebra.DerivationExtension
public import DartLean.Slop.CommutativeAlgebra.RegularityDerivations
public import DartLean.Slop.Rings.R_138.RegularLocal
public import DartLean.Slop.Rings.R_138.AdjoinFractionRegular

@[expose] public section

namespace DartLean

open MvPolynomial IsLocalRing

/-! # `RING_000138`: `R[α_k]` is normal, hence `B` is integrally closed

`α_k = G_{k+1}/q_k^{ε_k}`, so `D_k := R[α_k] ≅ R[X]/(h_k)` with
`h_k = q_k^{ε_k}X − G_{k+1}` (`AdjoinFractionRegular.lean`; the coprimality input is
`q_pow_dvd_of_dvd_G_pow_mul_138`).  `R[X]` is a regular ring (`Rsub_138` is a three-dimensional
regular local ring, `RegularLocal.lean`, plus Auslander–Buchsbaum–Serre), so the Jacobian
criterion applies at each prime of `D_k`:

* at a prime `𝔮` with `q_k ∉ 𝔮` the derivation `d/dX` gives `∂h_k/∂X = q_k^{ε_k} ∉ 𝔮`;
* at a prime `𝔮` with `q_k ∈ 𝔮` lying over `𝔭 ≠ 𝔪_R` we have `G_{k+1} ∈ 𝔭`, hence — by
  `eq_maximalIdeal_of_mem_138`, which is Nishimura's Lemma 1.1 — `z_{1(k+1)} ∉ 𝔭` or
  `z_{2(k+1)} ∉ 𝔭`, and then
  `exists_pderiv_G_notMem_138` supplies `j` with `∂G_{k+1}/∂z_j ∉ 𝔭`, so
  `∂h_k/∂z_j ≡ −∂G_{k+1}/∂z_j ∉ 𝔮` (here `ε_k = k+1 ≥ 2` is used);
* at a prime over `𝔪_R` the regular pair `z₁, z₂` of `AdjoinFractionRegular.lean` applies.

So `D_k` is normal (`isNormalRing_of_forall_isPrime`, Stacks 0C22) and, being a domain,
integrally closed; `B = ⋃_k D_k` is then integrally closed as well. -/

/-! ### `R` as a subring of `Q(R)`

`Rsub_138` is a `Subalgebra S_138 L_138`; `Polynomial ↥Rsub_138` then suffers from an instance
diamond (`Subalgebra.toSemiring` versus `(Subalgebra.toCommRing).toSemiring`), which makes
`Ideal`s and quotients of it unusable.  Passing to the underlying `Subring` fixes this, and every
instance transfers by `inferInstanceAs` because the two carriers are definitionally equal. -/

/-- `R = S_N`, as a **subring** of `Q(R)`. -/
noncomputable def RB_138 : Subring L_138 := Rsub_138.toSubring

noncomputable instance RB_138_algebra : Algebra S_138 RB_138 :=
  inferInstanceAs (Algebra S_138 Rsub_138)

instance RB_138_isLocalization : IsLocalization N_138.primeCompl RB_138 :=
  inferInstanceAs (IsLocalization N_138.primeCompl Rsub_138)

instance RB_138_isLocalRing : IsLocalRing RB_138 := inferInstanceAs (IsLocalRing Rsub_138)

instance RB_138_isNoetherianRing : IsNoetherianRing RB_138 :=
  inferInstanceAs (IsNoetherianRing Rsub_138)

instance RB_138_isRegularRing : IsRegularRing RB_138 := inferInstanceAs (IsRegularRing Rsub_138)

/-! ### `h_k` and `D_k = R[α_k]` -/

/-- `q_k^{ε_k}`, in `R`. -/
noncomputable def Qk_138 (k : ℕ) : RB_138 := algebraMap S_138 RB_138 (q_138 k ^ (k + 1))

/-- `G_{k+1}`, in `R`. -/
noncomputable def Gk_138 (k : ℕ) : RB_138 := algebraMap S_138 RB_138 (G_138 (k + 1))

/-- `h_k = q_k^{ε_k}X − G_{k+1} ∈ R[X]`. -/
noncomputable def hpoly_138 (k : ℕ) : Polynomial RB_138 :=
  Polynomial.C (Qk_138 k) * Polynomial.X - Polynomial.C (Gk_138 k)

theorem coe_Qk_138 (k : ℕ) :
    algebraMap RB_138 L_138 (Qk_138 k) = algebraMap S_138 L_138 (q_138 k ^ (k + 1)) := rfl

theorem coe_Gk_138 (k : ℕ) :
    algebraMap RB_138 L_138 (Gk_138 k) = algebraMap S_138 L_138 (G_138 (k + 1)) := rfl

theorem Rsub_algebraMap_injective_138 : Function.Injective (algebraMap RB_138 L_138) :=
  fun _ _ h => Subtype.ext h

/-- `q_k^{ε_k}·α_k = G_{k+1}` in `Q(R)`. -/
theorem Qk_mul_alpha_138 (k : ℕ) :
    algebraMap RB_138 L_138 (Qk_138 k) * alpha_138 k
      = algebraMap RB_138 L_138 (Gk_138 k) := by
  rw [coe_Qk_138, coe_Gk_138]
  exact algebraMap_q_pow_mul_alpha_138 k

/-- The coprimality input for the pseudo-division, transported from `S` to `R`. -/
theorem Qk_dvd_of_dvd_Gk_pow_mul_138 (k m : ℕ) (c : RB_138)
    (h : Qk_138 k ∣ Gk_138 k ^ m * c) : Qk_138 k ∣ c := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj N_138.primeCompl c
  obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj N_138.primeCompl d
  have hs' : c * algebraMap S_138 RB_138 (s : S_138) = algebraMap S_138 RB_138 a := hs
  have ht' : d * algebraMap S_138 RB_138 (t : S_138) = algebraMap S_138 RB_138 b := ht
  have hinj : Function.Injective (algebraMap S_138 RB_138) :=
    IsLocalization.injective RB_138 N_138.primeCompl_le_nonZeroDivisors
  have hS : q_138 k ^ (k + 1) * (b * (s : S_138)) = G_138 (k + 1) ^ m * (a * (t : S_138)) := by
    refine hinj ?_
    have e1 : algebraMap S_138 RB_138 (q_138 k ^ (k + 1) * (b * (s : S_138)))
        = Qk_138 k * (algebraMap S_138 RB_138 b * algebraMap S_138 RB_138 (s : S_138)) := by
      rw [Qk_138, map_mul, map_mul]
    have e2 : algebraMap S_138 RB_138 (G_138 (k + 1) ^ m * (a * (t : S_138)))
        = Gk_138 k ^ m *
          (algebraMap S_138 RB_138 a * algebraMap S_138 RB_138 (t : S_138)) := by
      rw [Gk_138, map_mul, map_mul, map_pow]
    rw [e1, e2, ← hs', ← ht']
    linear_combination (-(algebraMap S_138 RB_138 (t : S_138) *
      algebraMap S_138 RB_138 (s : S_138))) * hd
  obtain ⟨e, he⟩ := q_pow_dvd_of_dvd_G_pow_mul_138 k m (a * (t : S_138)) ⟨b * (s : S_138), hS.symm⟩
  obtain ⟨w, hw⟩ := (IsLocalization.map_units RB_138
    (⟨(s : S_138) * (t : S_138), (s * t).property⟩ : N_138.primeCompl)).exists_right_inv
  refine ⟨algebraMap S_138 RB_138 e * w, ?_⟩
  have hst : algebraMap S_138 RB_138 ((s : S_138) * (t : S_138)) * w = 1 := hw
  have hat : algebraMap S_138 RB_138 (a * (t : S_138)) = Qk_138 k * algebraMap S_138 RB_138 e := by
    rw [he, map_mul, Qk_138]
  calc c = c * (algebraMap S_138 RB_138 ((s : S_138) * (t : S_138)) * w) := by
        rw [hst, mul_one]
    _ = (c * algebraMap S_138 RB_138 (s : S_138)) * algebraMap S_138 RB_138 (t : S_138) * w := by
        rw [map_mul]; ring
    _ = algebraMap S_138 RB_138 (a * (t : S_138)) * w := by rw [hs', map_mul]
    _ = Qk_138 k * (algebraMap S_138 RB_138 e * w) := by rw [hat]; ring

/-! ### `D_k = R[α_k] ≅ R[X]/(h_k)` -/

/-- `D_k = R[α_k] ⊆ Q(R)`. -/
noncomputable def Dk_138 (k : ℕ) : Subring L_138 :=
  ((Polynomial.aeval (alpha_138 k) : Polynomial RB_138 →ₐ[RB_138] L_138) :
    Polynomial RB_138 →+* L_138).range

theorem aeval_hpoly_138 (k : ℕ) :
    Polynomial.aeval (alpha_138 k) (hpoly_138 k) = 0 := by
  rw [hpoly_138, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
    Qk_mul_alpha_138, sub_self]

/-- **`ker (aeval α_k) = (h_k)`** (pseudo-division, `AdjoinFractionRegular.lean`). -/
theorem ker_aeval_alpha_138 (k : ℕ) :
    RingHom.ker ((Polynomial.aeval (alpha_138 k) : Polynomial RB_138 →ₐ[RB_138] L_138) :
        Polynomial RB_138 →+* L_138)
      = Ideal.span ({hpoly_138 k} : Set (Polynomial RB_138)) := by
  refine le_antisymm (fun f hf => ?_) ?_
  · rw [Ideal.mem_span_singleton]
    exact dvd_of_aeval_eq_zero Rsub_algebraMap_injective_138 (Qk_mul_alpha_138 k)
      (Qk_dvd_of_dvd_Gk_pow_mul_138 k) hf
  · rw [Ideal.span_le]
    rintro _ rfl
    exact aeval_hpoly_138 k

/-- `R[X]/(h_k) ≃ R[α_k]`. -/
noncomputable def EkEquiv_138 (k : ℕ) :
    (Polynomial RB_138 ⧸ Ideal.span ({hpoly_138 k} : Set (Polynomial RB_138)))
      ≃+* Dk_138 k :=
  (Ideal.quotEquivOfEq (ker_aeval_alpha_138 k).symm).trans (RingHom.quotientKerEquivRange _)

instance Dk_138_isDomain (k : ℕ) : IsDomain (Dk_138 k) :=
  inferInstance

instance Ek_138_isDomain (k : ℕ) :
    IsDomain (Polynomial RB_138 ⧸ Ideal.span ({hpoly_138 k} : Set (Polynomial RB_138))) :=
  (EkEquiv_138 k).toMulEquiv.isDomain_iff.mpr (Dk_138_isDomain k)

/-! ### Regularity away from the closed fibre -/

/-- `(h_k) ⊆ R[X]`. -/
noncomputable abbrev Ik_138 (k : ℕ) : Ideal (Polynomial RB_138) :=
  Ideal.span ({hpoly_138 k} : Set (Polynomial RB_138))

/-- `∂/∂z_j` on `R`, obtained from `pderiv` on `S` by `DartLean/Slop/CommutativeAlgebra/DerivationExtension.lean`. -/
noncomputable def derivR_138 (j : Fin 3) : Derivation ℤ RB_138 RB_138 :=
  derivLocalization ((pderiv (Sum.inr j) : Derivation ℚ S_138 S_138).restrictScalars ℤ)
    N_138.primeCompl RB_138

theorem derivR_138_algebraMap (j : Fin 3) (s : S_138) :
    derivR_138 j (algebraMap S_138 RB_138 s)
      = algebraMap S_138 RB_138 (pderiv (Sum.inr j) s) :=
  derivLocalization_algebraMap _ _ _ s

/-- `∂/∂z_j` on `R[X]` (acting trivially on `X`). -/
noncomputable def derivZ_138 (j : Fin 3) :
    Derivation ℤ (Polynomial RB_138) (Polynomial RB_138) :=
  Derivation.polyLift (derivR_138 j)

theorem derivZ_hpoly_138 (k : ℕ) (j : Fin 3) :
    derivZ_138 j (hpoly_138 k)
      = Polynomial.X * Polynomial.C (derivR_138 j (Qk_138 k))
        - Polynomial.C (derivR_138 j (Gk_138 k)) := by
  rw [hpoly_138, derivZ_138, map_sub, Derivation.leibniz, Derivation.polyLift_X,
    Derivation.polyLift_C, Derivation.polyLift_C]
  simp [smul_eq_mul]

/-- `d/dX` on `R[X]`. -/
noncomputable def derivX_138 : Derivation ℤ (Polynomial RB_138) (Polynomial RB_138) :=
  (Polynomial.derivative' : Derivation RB_138 (Polynomial RB_138) (Polynomial RB_138)).restrictScalars ℤ

theorem derivX_hpoly_138 (k : ℕ) :
    derivX_138 (hpoly_138 k) = Polynomial.C (Qk_138 k) := by
  change Polynomial.derivative (hpoly_138 k) = _
  rw [hpoly_138]
  simp

/-- **Away from the closed fibre, some derivation survives on `h_k`.**  This is the Jacobian
input: at a prime `P ∋ h_k` of `R[X]` whose contraction to `R` is not `𝔪_R`, either
`q_k^{ε_k} = ∂h_k/∂X ∉ P`, or `q_k ∈ P` and then Nishimura's Lemma 1.1 (through
`eq_maximalIdeal_of_mem_138`) forces `z_{1(k+1)} ∉ P` or `z_{2(k+1)} ∉ P`, so `exists_pderiv_G_notMem_138` produces
a `z_j`-derivative of `G_{k+1}` outside `P`. -/
theorem exists_deriv_notMem_138 {k : ℕ} (hk : 1 ≤ k) {P : Ideal (Polynomial RB_138)}
    (hP : P.IsPrime) (hh : hpoly_138 k ∈ P)
    (hne : P.comap (Polynomial.C : RB_138 →+* Polynomial RB_138) ≠ maximalIdeal RB_138) :
    ∃ D : Derivation ℤ (Polynomial RB_138) (Polynomial RB_138), D (hpoly_138 k) ∉ P := by
  by_cases hQk : Polynomial.C (Qk_138 k) ∈ P
  case neg => exact ⟨derivX_138, by rw [derivX_hpoly_138]; exact hQk⟩
  set 𝔭 : Ideal RB_138 := P.comap (Polynomial.C : RB_138 →+* Polynomial RB_138) with h𝔭def
  set 𝔮 : Ideal S_138 := 𝔭.comap (algebraMap S_138 RB_138) with h𝔮def
  have h𝔭p : 𝔭.IsPrime := Ideal.comap_isPrime _ _
  have h𝔮p : 𝔮.IsPrime := Ideal.comap_isPrime _ _
  have h𝔮N : 𝔮 ≤ N_138 := fun s hs =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff RB_138 N_138 s).1
      (IsLocalRing.le_maximalIdeal h𝔭p.ne_top hs)
  have hQ𝔭 : Qk_138 k ∈ 𝔭 := hQk
  have hqS : q_138 k ∈ 𝔮 := h𝔮p.mem_of_pow_mem (k + 1) hQ𝔭
  have hG𝔭 : Gk_138 k ∈ 𝔭 := by
    change Polynomial.C (Gk_138 k) ∈ P
    have he : Polynomial.C (Gk_138 k)
        = Polynomial.C (Qk_138 k) * Polynomial.X - hpoly_138 k := by rw [hpoly_138]; ring
    rw [he]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hQk) hh
  have hGS : G_138 (k + 1) ∈ 𝔮 := hG𝔭
  have hzz : ∀ i : Fin 3, zz_138 i (k + 1) ∈ 𝔮 → zz_138 i k ∈ 𝔮 := by
    intro i hi
    have he : zz_138 i k = zz_138 i (k + 1) - aa_138 i k * q_138 k ^ (k + 1) := by
      rw [zz_138_succ]; ring
    rw [he]
    exact Ideal.sub_mem _ hi
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hqS _ (by omega)))
  have h0 : zz_138 0 (k + 1) ∉ 𝔮 ∨ zz_138 1 (k + 1) ∉ 𝔮 := by
    by_contra hcon
    push Not at hcon
    exact hne (eq_maximalIdeal_of_mem_138 h𝔭p hqS (hzz 0 hcon.1) (hzz 1 hcon.2))
  obtain ⟨j, hj⟩ := exists_pderiv_G_notMem_138 h𝔮p h𝔮N h0
  refine ⟨derivZ_138 j, ?_⟩
  rw [derivZ_hpoly_138]
  intro hcon
  have hQd : derivR_138 j (Qk_138 k) ∈ 𝔭 := by
    have hd : derivR_138 j (Qk_138 k)
        = algebraMap S_138 RB_138 (pderiv (Sum.inr j) (q_138 k ^ (k + 1))) := by
      rw [Qk_138, derivR_138_algebraMap]
    have hmem : pderiv (Sum.inr j) (q_138 k ^ (k + 1)) ∈ 𝔮 := by
      rw [pderiv_pow]
      exact Ideal.mul_mem_right _ _
        (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hqS _ (by omega)))
    rw [hd]
    exact hmem
  have hGd : Polynomial.C (derivR_138 j (Gk_138 k)) ∈ P := by
    have he : Polynomial.C (derivR_138 j (Gk_138 k))
        = Polynomial.X * Polynomial.C (derivR_138 j (Qk_138 k))
          - (Polynomial.X * Polynomial.C (derivR_138 j (Qk_138 k))
            - Polynomial.C (derivR_138 j (Gk_138 k))) := by ring
    rw [he]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hQd) hcon
  refine hj ?_
  have hd : derivR_138 j (Gk_138 k)
      = algebraMap S_138 RB_138 (pderiv (Sum.inr j) (G_138 (k + 1))) := by
    rw [Gk_138, derivR_138_algebraMap]
  have : derivR_138 j (Gk_138 k) ∈ 𝔭 := hGd
  rw [hd] at this
  exact this

end DartLean
