module

public import DartLean.Slop.Rings.R_212.Def
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.MvPolynomial.Localization
public import MathlibPRs.PR29534.RingTheory.RegularLocalRing.GlobalDimension

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

namespace R_212

variable (K : Type u) [Field K] (n : ℕ)

/-- `ρᵢ` kills the first `i` variables of `K[X₀, …, X_{n-1}]`. -/
noncomputable def ρ (i : ℕ) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun j => if (j : ℕ) < i then 0 else X j

/-- `𝔭ᵢ = (X₀, …, X_{i-1})`, as the kernel of `ρᵢ`. -/
noncomputable def 𝔭 (i : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  RingHom.ker (ρ K n i).toRingHom

instance 𝔭_isPrime (i : ℕ) : (𝔭 K n i).IsPrime :=
  RingHom.ker_isPrime (ρ K n i).toRingHom

theorem ρ_comp (i : ℕ) : (ρ K n (i + 1)).comp (ρ K n i) = ρ K n (i + 1) := by
  refine MvPolynomial.algHom_ext fun j => ?_
  by_cases h : (j : ℕ) < i
  · have h' : (j : ℕ) < i + 1 := by omega
    simp only [AlgHom.coe_comp, Function.comp_apply, ρ, aeval_X, h, h', ↓reduceIte, map_zero]
  · simp [ρ, h]

theorem 𝔭_lt (i : ℕ) (hi : i < n) : 𝔭 K n i < 𝔭 K n (i + 1) := by
  refine lt_of_le_of_ne (fun a ha => ?_) fun h => ?_
  · change ρ K n (i + 1) a = 0
    change ρ K n i a = 0 at ha
    rw [← ρ_comp, AlgHom.comp_apply, ha, map_zero]
  · have h1 : X ⟨i, hi⟩ ∈ 𝔭 K n (i + 1) := by
      change ρ K n (i + 1) (X ⟨i, hi⟩) = 0
      simp [ρ]
    rw [← h] at h1
    change ρ K n i (X ⟨i, hi⟩) = 0 at h1
    simp [ρ, X_ne_zero] at h1

/-- The origin `𝔪 = ker(constantCoeff)`. -/
noncomputable abbrev 𝔪 : Ideal (MvPolynomial (Fin n) K) := RingHom.ker (constantCoeff (σ := Fin n) (R := K))

instance 𝔪_isPrime : (𝔪 K n).IsPrime := RingHom.ker_isPrime _

theorem 𝔭_le_𝔪 (i : ℕ) : 𝔭 K n i ≤ 𝔪 K n := by
  intro a ha
  change ρ K n i a = 0 at ha
  have : (constantCoeff : MvPolynomial (Fin n) K →+* K).comp (ρ K n i).toRingHom = constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [ρ]) fun j => ?_
    by_cases h : (j : ℕ) < i <;> simp [ρ, h]
  rw [RingHom.mem_ker, ← this, RingHom.comp_apply]
  change constantCoeff (ρ K n i a) = 0
  rw [ha, map_zero]

theorem le_height_𝔭 (i : ℕ) (hi : i ≤ n) : (i : ℕ∞) ≤ (𝔭 K n i).height := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := Ideal.height_add_one_le_of_lt_of_isPrime (𝔭_lt K n i (by omega))
    push_cast
    exact le_trans (by gcongr; exact ih (by omega)) this

theorem le_height_𝔪 : (n : ℕ∞) ≤ (𝔪 K n).height :=
  (le_height_𝔭 K n n le_rfl).trans (Ideal.height_mono (𝔭_le_𝔪 K n n))

/-- **The local ring of `K[X₀, …, X_{n-1}]` at the origin has global dimension `≥ n`**
(regular local of dimension `ht 𝔪 ≥ n`). -/
theorem le_globalDimension :
    (n : WithBot ℕ∞) ≤ globalDimension.{u} (Localization.AtPrime (𝔪 K n)) := by
  rw [IsRegularLocalRing.globalDimension_eq_ringKrullDim.{u, u},
    IsLocalization.AtPrime.ringKrullDim_eq_height (𝔪 K n)]
  exact_mod_cast le_height_𝔪 K n

end R_212

namespace R_212

open R_212

variable (prm : R_212.Param.{u}) (n : ℕ)

/-- The coefficient ring `K[Y_n, Y_{n+1}, …]` (re-indexed from `0`). -/
abbrev B : Type u := MvPolynomial ℕ prm.K

/-- Its fraction field `K' = K(Y_n, Y_{n+1}, …)`. -/
abbrev K' : Type u := FractionRing (B prm)

/-- `K'[Y₀, …, Y_{n-1}]`. -/
abbrev A : Type u := MvPolynomial (Fin n) (K' prm)

/-- `K'[Y₀, …, Y_{n-1}]` localized at the origin. -/
abbrev L : Type u := Localization.AtPrime (𝔪 (K' prm) n)

/-- Index split `ℕ → Fin n ⊕ ℕ`: `j ↦ inl j` for `j < n`, `j ↦ inr (j - n)` otherwise. -/
def e (j : ℕ) : Fin n ⊕ ℕ := if h : j < n then .inl ⟨j, h⟩ else .inr (j - n)

theorem e_of_lt (j : ℕ) (h : j < n) : e n j = .inl ⟨j, h⟩ := by simp [e, h]

theorem e_add (m : ℕ) : e n (m + n) = .inr m := by
  simp [e, show ¬ m + n < n by omega]

/-- `K[X, Y] → K[Y]`: kill every `Xₖ`, rename `Y_j` along `e`. -/
noncomputable def F₀ : R_212Poly prm →ₐ[prm.K] MvPolynomial (Fin n ⊕ ℕ) prm.K :=
  aeval (Sum.elim 0 fun j => X (e n j))

theorem I_212_le_ker_F₀ : I_212 prm ≤ RingHom.ker (F₀ prm n).toRingHom := by
  rw [I_212, Ideal.span_le]
  rintro _ ⟨k, m, -, rfl⟩
  simp [F₀]

/-- `F : R_0 → K[Y]`, killing all `xₖ`. -/
noncomputable def F : R_212Base prm →+* MvPolynomial (Fin n ⊕ ℕ) prm.K :=
  Ideal.Quotient.lift (I_212 prm) (F₀ prm n).toRingHom fun _ h => I_212_le_ker_F₀ prm n h

@[simp] theorem F_π (f : R_212Poly prm) : F prm n (π_212 prm f) = F₀ prm n f := rfl

/-- A section `H : K[Y] → R_0` of `F`. -/
noncomputable def H : MvPolynomial (Fin n ⊕ ℕ) prm.K →+* R_212Base prm :=
  (π_212 prm).comp
    (aeval (Sum.elim (fun i : Fin n => X (.inr (i : ℕ))) fun m => X (.inr (m + n)))).toRingHom

theorem F_comp_H : (F prm n).comp (H prm n) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun c => by simp [H, F₀]) fun i => ?_
  rcases i with i | m
  · simp [H, F₀, e_of_lt n i i.isLt]
  · simp [H, F₀, e_add]

/-- The ideal `Z` of elements killed by `y_m - 1` for all large `m`. -/
def Z : Ideal (R_212Base prm) where
  carrier := {r | ∀ᶠ m in Filter.atTop, (y_212 prm m - 1) * r = 0}
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb] with m h1 h2
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_add, h1, h2, add_zero]
  zero_mem' := by simp
  smul_mem' c a ha := by
    filter_upwards [ha] with m h
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    rw [mul_left_comm, h, mul_zero]

theorem x_mem_Z (k : ℕ) : x_212 prm k ∈ Z prm := by
  change ∀ᶠ m in Filter.atTop, (y_212 prm m - 1) * x_212 prm k = 0
  filter_upwards [Filter.eventually_ge_atTop k] with m hm
  rw [x_212, y_212, ← map_one (π_212 prm), ← map_sub, ← map_mul, π_212,
    Ideal.Quotient.eq_zero_iff_mem, mul_comm]
  exact Ideal.subset_span ⟨k, m, hm, rfl⟩

theorem sub_H_F_mem (r : R_212Base prm) : r - H prm n (F prm n r) ∈ Z prm := by
  obtain ⟨f, rfl⟩ := π_212_surjective prm r
  rw [← Ideal.Quotient.eq]
  change ((Ideal.Quotient.mk (Z prm)).comp (π_212 prm)) f =
    ((Ideal.Quotient.mk (Z prm)).comp ((H prm n).comp ((F prm n).comp (π_212 prm)))) f
  congr 1
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
  · simp [H, F₀]
  rcases i with k | j
  · simp only [RingHom.comp_apply, F_π, F₀, aeval_X, Sum.elim_inl, Pi.zero_apply, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (x_mem_Z prm k)
  · by_cases h : j < n
    · simp [H, F₀, e_of_lt n j h]
    · have : j = (j - n) + n := by omega
      simp only [RingHom.comp_apply, F_π, F₀, aeval_X, Sum.elim_inr]
      rw [this, e_add]
      simp [H, ← this]

/-- `g : R_0 → K'[Y₀, …, Y_{n-1}]`. -/
noncomputable def g : R_212Base prm →+* A prm n :=
  (MvPolynomial.map (algebraMap (B prm) (K' prm))).comp
    ((sumAlgEquiv prm.K (Fin n) ℕ).toRingEquiv.toRingHom.comp (F prm n))

/-- `G : R_0 → L`. -/
noncomputable def G : R_212Base prm →+* L prm n := (algebraMap (A prm n) (L prm n)).comp (g prm n)

theorem isUnit_of_constantCoeff (p : A prm n) (hp : constantCoeff p ≠ 0) :
    IsUnit (algebraMap (A prm n) (L prm n) p) :=
  IsLocalization.map_units (L prm n) (⟨p, hp⟩ : (𝔪 (K' prm) n).primeCompl)

theorem constantCoeff_sumAlgEquiv (q : MvPolynomial (Fin n ⊕ ℕ) prm.K) :
    constantCoeff (constantCoeff (sumAlgEquiv prm.K (Fin n) ℕ q)) = constantCoeff q := by
  have : (constantCoeff.comp constantCoeff).comp
      (sumAlgEquiv prm.K (Fin n) ℕ).toRingEquiv.toRingHom = constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun c => by simp) fun i => ?_
    rcases i with i | i <;> simp
  exact congrArg (fun φ : MvPolynomial (Fin n ⊕ ℕ) prm.K →+* prm.K => φ q) this

theorem constantCoeff_F (r : R_212Base prm) : constantCoeff (F prm n r) = evM_212 prm r := by
  obtain ⟨f, rfl⟩ := π_212_surjective prm r
  rw [F_π, evM_212_π]
  have : (constantCoeff : MvPolynomial (Fin n ⊕ ℕ) prm.K →+* prm.K).comp (F₀ prm n).toRingHom =
      eval 0 := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [F₀]) fun i => ?_
    rcases i with i | i <;> simp [F₀]
  exact congrArg (fun φ : R_212Poly prm →+* prm.K => φ f) this

theorem constantCoeff_g (r : R_212Base prm) :
    constantCoeff (g prm n r) =
      algebraMap (B prm) (K' prm) (constantCoeff (sumAlgEquiv prm.K (Fin n) ℕ (F prm n r))) := by
  simp [g, constantCoeff_map]

theorem isUnit_G_of_notMem_M (s : R_212Base prm) (hs : s ∉ M_212 prm) : IsUnit (G prm n s) := by
  refine isUnit_of_constantCoeff prm n (g prm n s) fun h0 => hs ?_
  rw [constantCoeff_g, (IsFractionRing.injective (B prm) (K' prm)).eq_iff' (map_zero _)] at h0
  rw [M_212_eq_ker, RingHom.mem_ker, ← constantCoeff_F prm n, ← constantCoeff_sumAlgEquiv, h0,
    map_zero]

theorem isUnit_G_y_sub_one (m : ℕ) : IsUnit (G prm n (y_212 prm (m + n) - 1)) := by
  refine isUnit_of_constantCoeff prm n (g prm n (y_212 prm (m + n) - 1)) fun h0 => ?_
  rw [constantCoeff_g, (IsFractionRing.injective (B prm) (K' prm)).eq_iff' (map_zero _)] at h0
  simp only [y_212, map_sub, map_one, F_π, F₀, aeval_X, Sum.elim_inr, e_add,
    sumAlgEquiv_X_inr, constantCoeff_C] at h0
  simpa using congrArg (eval (0 : ℕ → prm.K)) h0

theorem exists_of_G_eq_zero (r : R_212Base prm) (h : G prm n r = 0) :
    ∃ m, (y_212 prm (m + n) - 1) * r = 0 := by
  have hinj : Function.Injective (algebraMap (A prm n) (L prm n)) :=
    IsLocalization.injective (L prm n) (Ideal.primeCompl_le_nonZeroDivisors (𝔪 (K' prm) n))
  have hmap : Function.Injective (MvPolynomial.map (σ := Fin n)
      (algebraMap (B prm) (K' prm))) :=
    MvPolynomial.map_injective _ (IsFractionRing.injective (B prm) (K' prm))
  have hF : F prm n r = 0 := by
    have h1 : g prm n r = 0 := hinj (by rw [map_zero]; exact h)
    have h2 := hmap (h1.trans (map_zero _).symm)
    exact (sumAlgEquiv prm.K (Fin n) ℕ).injective (h2.trans (map_zero _).symm)
  have hZ := sub_H_F_mem prm n r
  rw [hF, map_zero, sub_zero] at hZ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hZ
  exact ⟨N, hN _ (by omega)⟩

theorem g_H_symm (x : MvPolynomial (Fin n) (B prm)) :
    g prm n (H prm n ((sumAlgEquiv prm.K (Fin n) ℕ).symm x)) =
      MvPolynomial.map (algebraMap (B prm) (K' prm)) x := by
  have := congrArg (fun φ : MvPolynomial (Fin n ⊕ ℕ) prm.K →+* _ =>
    φ ((sumAlgEquiv prm.K (Fin n) ℕ).symm x)) (F_comp_H prm n)
  simp only [RingHom.comp_apply, RingHom.id_apply] at this
  simp [g, this]

theorem isUnit_map_C (c : B prm) (hc : c ∈ nonZeroDivisors (B prm)) :
    IsUnit (algebraMap (A prm n) (L prm n)
      (MvPolynomial.map (algebraMap (B prm) (K' prm)) (C c))) := by
  refine isUnit_of_constantCoeff prm n _ ?_
  rw [map_C, constantCoeff_C]
  exact (IsFractionRing.injective (B prm) (K' prm)).ne_iff' (map_zero _) |>.mpr
    (nonZeroDivisors.ne_zero hc)

/-- The submonoid of `R_0` that becomes invertible in `L`. -/
noncomputable def U : Submonoid (R_212Base prm) := (IsUnit.submonoid (L prm n)).comap (G prm n)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem isLocalization_U :
    letI := (G prm n).toAlgebra
    IsLocalization (U prm n) (L prm n) := by
  let _ := (G prm n).toAlgebra
  have hmap : ∀ x, algebraMap (R_212Base prm) (L prm n) x = G prm n x := fun _ => rfl
  rw [isLocalization_iff]
  refine ⟨fun m => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · rw [hmap]; exact m.property
  · obtain ⟨⟨p, q⟩, hz⟩ := IsLocalization.surj (𝔪 (K' prm) n).primeCompl z
    let Mon : Submonoid (MvPolynomial (Fin n) (B prm)) := (nonZeroDivisors (B prm)).map C
    have : IsLocalization Mon (A prm n) := MvPolynomial.isLocalization _ _
    obtain ⟨⟨p', ⟨_, c1, hc1, rfl⟩⟩, hp⟩ := IsLocalization.surj Mon p
    obtain ⟨⟨q', ⟨_, c2, hc2, rfl⟩⟩, hq⟩ := IsLocalization.surj Mon (q : A prm n)
    change p * MvPolynomial.map (algebraMap (B prm) (K' prm)) (C c1) =
      MvPolynomial.map (algebraMap (B prm) (K' prm)) p' at hp
    change (q : A prm n) * MvPolynomial.map (algebraMap (B prm) (K' prm)) (C c2) =
      MvPolynomial.map (algebraMap (B prm) (K' prm)) q' at hq
    let σ := (sumAlgEquiv prm.K (Fin n) ℕ).symm
    have hu : H prm n (σ (q' * C c1)) ∈ U prm n := by
      change IsUnit (G prm n _)
      rw [G, RingHom.comp_apply, g_H_symm, map_mul, ← hq, map_mul, map_mul]
      exact ((IsLocalization.map_units (L prm n) q).mul (isUnit_map_C prm n c2 hc2)).mul
        (isUnit_map_C prm n c1 hc1)
    refine ⟨⟨H prm n (σ (p' * C c2)), ⟨_, hu⟩⟩, ?_⟩
    change z * G prm n (H prm n ((sumAlgEquiv prm.K (Fin n) ℕ).symm (q' * C c1))) =
      G prm n (H prm n ((sumAlgEquiv prm.K (Fin n) ℕ).symm (p' * C c2)))
    rw [G, RingHom.comp_apply, RingHom.comp_apply, g_H_symm, g_H_symm]
    simp only [map_mul]
    rw [← hp, ← hq]
    simp only [map_mul]
    linear_combination (algebraMap (A prm n) (L prm n)
      (MvPolynomial.map (algebraMap (B prm) (K' prm)) (C c2)) *
      algebraMap (A prm n) (L prm n)
      (MvPolynomial.map (algebraMap (B prm) (K' prm)) (C c1))) * hz
  · rw [hmap, hmap, ← sub_eq_zero, ← map_sub] at h
    obtain ⟨m, hm⟩ := exists_of_G_eq_zero prm n _ h
    refine ⟨⟨_, isUnit_G_y_sub_one prm n m⟩, ?_⟩
    change (y_212 prm (m + n) - 1) * x = (y_212 prm (m + n) - 1) * y
    rw [← sub_eq_zero, ← mul_sub, hm]

theorem S_212_le_U : S_212 prm ≤ U prm n := by
  intro s hs
  have h2 : s ∈ ((M_212 prm : Set (R_212Base prm)) ∪ Q_212 prm)ᶜ := by rw [← coe_S_212]; exact hs
  exact isUnit_G_of_notMem_M prm n s fun h => h2 (Or.inl h)

end R_212

end DartLean
