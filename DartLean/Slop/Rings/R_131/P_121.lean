module

public import DartLean.Slop.Rings.R_131.CuspPresentationGorenstein
public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.Slop.Rings.R_131.GRing

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_131

open R_131

/-! # `RING_000131` is Gorenstein (`PROP_000121`)

Every local ring `(R_131)_P` is a localization of `Bᵢ = T[Wᵢ⁻¹] = Fᵢ[xᵢ², xᵢ³]` (`GRing.lean`).
`Bᵢ` is a cusp over the field `Fᵢ`: the map `Θ : Bᵢ → K[t]` (`K = Frac ℚ[x]`) sending `xᵢ ↦ t` and
every other `xⱼ` to the constant `xⱼ` is defined on `Bᵢ` (the denominators `Wᵢ` do not involve
`xᵢ`, so become nonzero constants), sends `Fᵢ` to constants and `xᵢ², xᵢ³ ↦ t², t³`.  So
`Bᵢ ≅ Fᵢ[a][b] ⧸ (b² − a³)` is Gorenstein (`R_131.isGorensteinRing`), and
`(R_131)_P ≅ (Bᵢ)_{P Bᵢ}` is a Gorenstein local ring. -/

/-- `K = Frac ℚ[x₀, x₁, …]`. -/
abbrev K : Type := FractionRing (MvPolynomial ℕ ℚ)

/-- `ρᵢ : ℚ[x] → K[t]`, `xᵢ ↦ t`, `xⱼ ↦ xⱼ` (constant) for `j ≠ i`. -/
noncomputable def ρ (i : ℕ) : MvPolynomial ℕ ℚ →+* Polynomial K :=
  eval₂Hom (Polynomial.C.comp (algebraMap ℚ K))
    (fun j => if j = i then Polynomial.X else Polynomial.C (algebraMap (MvPolynomial ℕ ℚ) K (X j)))

theorem C_algebraMap_eq (f : MvPolynomial ℕ ℚ) :
    Polynomial.C (algebraMap (MvPolynomial ℕ ℚ) K f) =
      eval₂ (Polynomial.C.comp (algebraMap ℚ K))
        (fun j => Polynomial.C (algebraMap (MvPolynomial ℕ ℚ) K (X j))) f := by
  have : (Polynomial.C.comp (algebraMap (MvPolynomial ℕ ℚ) K)) =
      eval₂Hom (Polynomial.C.comp (algebraMap ℚ K))
        (fun j => Polynomial.C (algebraMap (MvPolynomial ℕ ℚ) K (X j))) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => by simp)
    exact RingHom.congr_fun (Subsingleton.elim
      ((Polynomial.C.comp (algebraMap (MvPolynomial ℕ ℚ) K)).comp MvPolynomial.C)
      ((eval₂Hom (Polynomial.C.comp (algebraMap ℚ K))
        (fun j => Polynomial.C (algebraMap (MvPolynomial ℕ ℚ) K (X j)))).comp MvPolynomial.C)) r
  exact RingHom.congr_fun this f

/-- On polynomials not involving `xᵢ`, `ρᵢ` is the constant embedding. -/
theorem ρ_eq_C {i : ℕ} {f : MvPolynomial ℕ ℚ} (hf : ∀ m ∈ f.support, m i = 0) :
    ρ i f = Polynomial.C (algebraMap (MvPolynomial ℕ ℚ) K f) := by
  rw [C_algebraMap_eq, ρ, coe_eval₂Hom, eval₂_eq, eval₂_eq]
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := by
    rintro rfl
    exact Finsupp.mem_support_iff.mp hj (hf d hd)
  simp [hji]

theorem ρ_X_pow (i n : ℕ) : ρ i ((X i : MvPolynomial ℕ ℚ) ^ n) = Polynomial.X ^ n := by
  simp [ρ]

/-- `ρᵢ` on `T`. -/
noncomputable def ΘT (i : ℕ) : T131sub →+* Polynomial K :=
  (ρ i).comp (T131sub.val : T131sub →ₐ[ℚ] MvPolynomial ℕ ℚ).toRingHom

theorem ΘT_of_mem_Tp {i : ℕ} {t : T131sub} (ht : t ∈ Tp i) :
    ΘT i t = Polynomial.C (algebraMap (MvPolynomial ℕ ℚ) K t) :=
  ρ_eq_C ht

theorem isUnit_ΘT (i : ℕ) (w : W i) : IsUnit (ΘT i w) := by
  obtain ⟨hwT, hw0⟩ := mem_W w.property
  rw [ΘT_of_mem_Tp hwT]
  refine Polynomial.isUnit_C.mpr (Ne.isUnit ?_)
  intro h
  apply hw0
  apply Subtype.ext
  exact IsFractionRing.injective (MvPolynomial ℕ ℚ) K (h.trans (map_zero _).symm)

/-- `Θ : Bᵢ → K[t]`. -/
noncomputable def Θ (i : ℕ) : B i →+* Polynomial K :=
  IsLocalization.lift (M := W i) (S := B i) (isUnit_ΘT i)

theorem Θ_algebraMap (i : ℕ) (t : T131sub) : Θ i (algebraMap T131sub (B i) t) = ΘT i t :=
  IsLocalization.lift_eq _ _

/-- `Tp i ↪ K`. -/
noncomputable def gTp (i : ℕ) : Tp i →+* K :=
  (algebraMap (MvPolynomial ℕ ℚ) K).comp
    ((T131sub.val : T131sub →ₐ[ℚ] MvPolynomial ℕ ℚ).toRingHom.comp
      ((Tp i).val : Tp i →ₐ[ℚ] T131sub).toRingHom)

theorem gTp_injective (i : ℕ) : Function.Injective (gTp i) :=
  (IsFractionRing.injective (MvPolynomial ℕ ℚ) K).comp
    (Subtype.val_injective.comp Subtype.val_injective)

/-- `ι : Fᵢ ↪ K`. -/
noncomputable def ι (i : ℕ) : F i →+* K := IsFractionRing.lift (gTp_injective i)

theorem Θ_algebraMap_F (i : ℕ) (c : F i) :
    Θ i (algebraMap (F i) (B i) c) = Polynomial.C (ι i c) := by
  have h : (Θ i).comp (algebraMap (F i) (B i)) = Polynomial.C.comp (ι i) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Tp i)) (RingHom.ext fun x => ?_)
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [algebraMap_F_B, ← algebraMap_Tp_B, Θ_algebraMap, ΘT_of_mem_Tp (t := algebraMap (Tp i) T131sub x) x.property, ι,
      IsFractionRing.lift_algebraMap]
    rfl
  exact RingHom.congr_fun h c

/-- **`Bᵢ` is Gorenstein.** -/
theorem isGorensteinRing_B (i : ℕ) : IsGorensteinRing (B i) := by
  refine R_131.isGorensteinRing (Θ i) (ι i) (Θ_algebraMap_F i)
    (u := algebraMap T131sub (B i) (Xsq i)) (v := algebraMap T131sub (B i) (Xcu i)) ?_ ?_ ?_ ?_
  · rw [Θ_algebraMap]; exact ρ_X_pow i 2
  · rw [Θ_algebraMap]; exact ρ_X_pow i 3
  · rw [← map_pow, ← map_pow]
    congr 1
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, coe_Xsq, coe_Xcu]
    ring
  · exact Adj_eq_top i

/-- **Every local ring of `R_131` is Gorenstein.** -/
theorem isGorensteinLocalRing_atPrime (P : Ideal (Localization S_131)) [hP : P.IsPrime] :
    IsGorensteinLocalRing (Localization.AtPrime P) := by
  obtain ⟨i, hle⟩ := exists_W_le_primeCompl P
  set q := Ideal.comap (algebraMap T131sub (Localization S_131)) P with hqdef
  have hq : q.IsPrime := Ideal.IsPrime.comap _
  have hdisj : Disjoint (W i : Set T131sub) (q : Set T131sub) := by
    rw [Set.disjoint_left]
    intro w hw hwq
    exact hle hw hwq
  set Q' := Ideal.map (algebraMap T131sub (B i)) q with hQ'def
  have hQ' : Q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (W i) (B i) q hq hdisj
  have hcomap : Q'.comap (algebraMap T131sub (B i)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (W i) (B i) hq hdisj
  have hG : IsGorensteinLocalRing (Localization.AtPrime Q') :=
    (isGorensteinRing_def (B i)).mp (isGorensteinRing_B i) Q' hQ'
  have h1 : IsLocalization.AtPrime (Localization.AtPrime P) q :=
    IsLocalization.isLocalization_atPrime_localization_atPrime S_131 P
  have hM : (Q'.comap (algebraMap T131sub (B i))).primeCompl = q.primeCompl := by
    ext x
    simp only [Ideal.mem_primeCompl_iff, hcomap]
  have h2 : IsLocalization q.primeCompl (Localization.AtPrime Q') := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (W i)
      (Localization.AtPrime Q') Q'
    change IsLocalization (Ideal.primeCompl _) _ at this
    rwa [hM] at this
  have := h1
  have := h2
  let e : Localization.AtPrime Q' ≃+* Localization.AtPrime P :=
    IsLocalization.ringEquivOfRingEquiv (M := q.primeCompl) (T := q.primeCompl)
      (Localization.AtPrime Q') (Localization.AtPrime P) (RingEquiv.refl T131sub) (by simp)
  exact IsGorensteinLocalRing.of_ringEquiv e

end R_131

/-- **`RING_000131` is Gorenstein** (`PROP_000121`): Noetherian, and every local ring is a
localization of the plane cusp `Fᵢ[a, b] ⧸ (b² − a³)` over a field. -/
@[dart_ring_property]
theorem P_121_R_131 : P_121 R_131 :=
  ⟨⟨⟨mul_comm⟩⟩, R_131.isNoetherianRing_localization,
    (isGorensteinRing_def _).mpr fun P _ => R_131.isGorensteinLocalRing_atPrime P⟩

end DartLean
