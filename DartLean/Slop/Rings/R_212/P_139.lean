module

public import DartLean.Slop.RingProperties.P_139.Def
public import Mathlib.Algebra.DualNumber
public import DartLean.Slop.Rings.R_212.P_23
public import DartLean.Slop.Rings.R_212.WeakGlobalDim

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `RING_000212` is not universally Japanese (`PROP_000139`)

Map `R₀ → K[T] = K[T₀, T₁, …]` by `A ↦ 0`, `B_{2i} ↦ T_i²`, `B_{2i+1} ↦ T_i³`.  An element of
`S` does not vanish at `T = 0` (its value there is `evM`), so the map extends to
`ψ : R_212 → O = K[T]_{(T)}`.  Its image `A = ψ(R_212) = K[T_i², T_i³]_Σ` is a domain and a
finite-type (quotient) `R_212`-algebra.  It is not N-1: the elements `t_i = T_i³/T_i² ∈ Frac A` are
integral (`t_i² = T_i²`), and if `n` elements generated the integral closure `C`, write
`t_i = Σⱼ a_{ij} c_j` (`i ≤ n`).  Integral elements land in the integrally closed `O`, and the
"first-order part at the origin" maps `θ_k : O → K[ε]`, `T_k ↦ ε`, `T_m ↦ 0`, are constant on
`A` (all its generators have no linear term).  Taking `ε`-parts gives
`δ_{ik} = Σⱼ a_{ij}(0) · β_{jk}`: `n + 1` independent vectors in the span of `n`.  (DaRT's
write-up localizes at both points `T = 0`, `T = 1`; one point suffices here.) -/

namespace R_212

variable (prm : R_212.Param.{u})

/-- The origin of `K[T]`. -/
noncomputable def origin : Ideal (DartLean.R_212.B prm) := RingHom.ker (eval (0 : ℕ → prm.K))

instance : (origin prm).IsPrime := RingHom.ker_isPrime _

/-- `O = K[T]_{(T)}`. -/
abbrev OT := Localization.AtPrime (origin prm)

/-- `A ↦ 0`, `B_{2i} ↦ T_i²`, `B_{2i+1} ↦ T_i³`. -/
noncomputable def cuspVal : ℕ ⊕ ℕ → DartLean.R_212.B prm :=
  Sum.elim 0 fun n => if n % 2 = 0 then X (n / 2) ^ 2 else X (n / 2) ^ 3

noncomputable def cuspPoly : R_212Poly prm →+* DartLean.R_212.B prm := (aeval (cuspVal prm)).toRingHom

theorem I_le_ker_cuspPoly : I_212 prm ≤ RingHom.ker (cuspPoly prm) := by
  rw [I_212, Ideal.span_le]
  rintro _ ⟨k, n, -, rfl⟩
  simp [cuspPoly, cuspVal]

noncomputable def cuspBase : R_212Base prm →+* DartLean.R_212.B prm :=
  Ideal.Quotient.lift _ (cuspPoly prm) fun _ ha => I_le_ker_cuspPoly prm ha

theorem eval_zero_cuspBase (f : R_212Base prm) : eval 0 (cuspBase prm f) = evM_212 prm f := by
  obtain ⟨F, rfl⟩ := π_212_surjective prm f
  change eval 0 (cuspPoly prm F) = eval 0 F
  have : (eval (0 : ℕ → prm.K)).comp (cuspPoly prm) = eval 0 := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [cuspPoly]) (fun j => ?_)
    rcases j with k | n
    · simp [cuspPoly, cuspVal]
    · by_cases h : n % 2 = 0 <;> simp [cuspPoly, cuspVal, h]
  exact RingHom.congr_fun this F

theorem cuspBase_mem (s : S_212 prm) : cuspBase prm s ∈ (origin prm).primeCompl := fun h =>
  evM_212_ne_zero_of_mem_S prm s.property (by rw [← eval_zero_cuspBase]; exact RingHom.mem_ker.mp h)

/-- `ψ : R_212 → O`. -/
noncomputable def ψc : R_212 prm →+* OT prm :=
  IsLocalization.lift (M := S_212 prm) (g := (algebraMap (DartLean.R_212.B prm) (OT prm)).comp (cuspBase prm))
    fun s => IsLocalization.map_units (OT prm) (⟨_, cuspBase_mem prm s⟩ : (origin prm).primeCompl)

theorem ψc_algebraMap (f : R_212Base prm) :
    ψc prm (algebraMap _ _ f) = algebraMap (DartLean.R_212.B prm) (OT prm) (cuspBase prm f) :=
  IsLocalization.lift_eq _ f

theorem cuspBase_y_even (i : ℕ) : cuspBase prm (y_212 prm (2 * i)) = X i ^ 2 := by
  change cuspPoly prm (X (Sum.inr (2 * i))) = _
  simp [cuspPoly, cuspVal]

theorem cuspBase_y_odd (i : ℕ) : cuspBase prm (y_212 prm (2 * i + 1)) = X i ^ 3 := by
  change cuspPoly prm (X (Sum.inr (2 * i + 1))) = _
  have h1 : (2 * i + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp [cuspPoly, cuspVal, h2]

/-! ### The first-order maps `θ_k : O → K[ε]` -/

noncomputable def θPoly (k : ℕ) : DartLean.R_212.B prm →+* DualNumber prm.K :=
  (aeval fun m => if m = k then (DualNumber.eps : DualNumber prm.K) else 0).toRingHom

theorem fst_θPoly (k : ℕ) (g : DartLean.R_212.B prm) : (θPoly prm k g).fst = eval 0 g := by
  have : (TrivSqZeroExt.fstHom prm.K prm.K prm.K).toRingHom.comp (θPoly prm k) = eval 0 := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [θPoly]) (fun m => ?_)
    by_cases h : m = k <;> simp [θPoly, h]
  exact RingHom.congr_fun this g

noncomputable def θ (k : ℕ) : OT prm →+* DualNumber prm.K :=
  IsLocalization.lift (M := (origin prm).primeCompl) (g := θPoly prm k) fun g => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_θPoly]
    exact isUnit_iff_ne_zero.mpr fun h => g.property (RingHom.mem_ker.mpr h)

theorem θ_algebraMap (k : ℕ) (g : DartLean.R_212.B prm) : θ prm k (algebraMap _ _ g) = θPoly prm k g :=
  IsLocalization.lift_eq _ g

theorem θ_X (k i : ℕ) :
    θ prm k (algebraMap (DartLean.R_212.B prm) (OT prm) (X i)) = if i = k then (DualNumber.eps : DualNumber prm.K) else 0 := by
  rw [θ_algebraMap]; simp [θPoly]

/-- `θ_k ∘ ψ` is the constant map `evM'`. -/
theorem θ_ψc (k : ℕ) (r : R_212 prm) :
    θ prm k (ψc prm r) = TrivSqZeroExt.inl (evM_212' prm r) := by
  have h : (θ prm k).comp (ψc prm)
      = (TrivSqZeroExt.inlHom prm.K prm.K).comp (evM_212' prm) := by
    refine IsLocalization.ringHom_ext (S_212 prm) ?_
    refine Ideal.Quotient.ringHom_ext ?_
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply]
      change θ prm k (ψc prm (algebraMap _ _ (π_212 prm (C c)))) = _
      rw [ψc_algebraMap, θ_algebraMap]
      change θPoly prm k (cuspPoly prm (C c)) = _
      rw [evM_212'_algebraMap]
      change _ = TrivSqZeroExt.inl (evM_212 prm (π_212 prm (C c)))
      rw [evM_212_π, eval_C]
      simp [θPoly, cuspPoly, TrivSqZeroExt.algebraMap_eq_inl]
    · simp only [RingHom.comp_apply]
      change θ prm k (ψc prm (algebraMap _ _ (π_212 prm (X j)))) =
        TrivSqZeroExt.inl (evM_212' prm (algebraMap _ _ (π_212 prm (X j))))
      rw [ψc_algebraMap, θ_algebraMap, evM_212'_algebraMap, evM_212_π]
      change θPoly prm k (cuspPoly prm (X j)) = _
      have he : ∀ m : ℕ, ((if m = k then (DualNumber.eps : DualNumber prm.K) else 0)) ^ 2 = 0 :=
        fun m => by split_ifs <;> simp [sq]
      rcases j with a | n
      · simp [θPoly, cuspPoly, cuspVal]
      · by_cases h : n % 2 = 0
        · simp only [cuspPoly, cuspVal, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
            Sum.elim_inr, h, ite_true, θPoly, map_pow, he, eval_X, Pi.zero_apply]
          rfl
        · simp only [cuspPoly, cuspVal, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
            Sum.elim_inr, h, ite_false, θPoly, map_pow, eval_X, Pi.zero_apply]
          rw [pow_succ, he, zero_mul]
          rfl
  exact RingHom.congr_fun h r

/-! ### The image `A` -/

/-- `A = ψ(R_212) ⊆ O`. -/
noncomputable abbrev Acusp := (ψc prm).range

noncomputable instance : Algebra (R_212 prm) (Acusp prm) := (ψc prm).rangeRestrict.toAlgebra

theorem finiteType_Acusp : Algebra.FiniteType (R_212 prm) (Acusp prm) :=
  Algebra.FiniteType.of_surjective
    (Algebra.ofId (R_212 prm) (Acusp prm)) (ψc prm).rangeRestrict_surjective

theorem algebraMap_KT_OT_injective : Function.Injective (algebraMap (DartLean.R_212.B prm) (OT prm)) :=
  IsLocalization.injective (OT prm) (origin prm).primeCompl_le_nonZeroDivisors

/-- `T_i²` and `T_i³` as elements of `A`. -/
noncomputable def sqA (i : ℕ) : Acusp prm :=
  ⟨algebraMap (DartLean.R_212.B prm) (OT prm) (X i ^ 2), ⟨algebraMap _ _ (y_212 prm (2 * i)), by
    rw [ψc_algebraMap, cuspBase_y_even]⟩⟩

noncomputable def cubeA (i : ℕ) : Acusp prm :=
  ⟨algebraMap (DartLean.R_212.B prm) (OT prm) (X i ^ 3), ⟨algebraMap _ _ (y_212 prm (2 * i + 1)), by
    rw [ψc_algebraMap, cuspBase_y_odd]⟩⟩

theorem sqA_ne_zero (i : ℕ) : sqA prm i ≠ 0 := by
  intro h
  have h1 : (algebraMap (DartLean.R_212.B prm) (OT prm) (X i ^ 2)) = 0 := by
    simpa [sqA] using congrArg Subtype.val h
  exact pow_ne_zero 2 (X_ne_zero i)
    (algebraMap_KT_OT_injective prm (h1.trans (map_zero _).symm))

theorem cubeA_sq (i : ℕ) : cubeA prm i ^ 2 = sqA prm i ^ 3 := by
  apply Subtype.ext
  simp only [cubeA, sqA, SubmonoidClass.coe_pow]
  rw [← map_pow, ← map_pow]
  ring_nf

/-- **`A` is not N-1.** -/
theorem not_finite_integralClosure :
    ¬ Module.Finite (Acusp prm) (integralClosure (Acusp prm) (FractionRing (Acusp prm))) := by
  intro hfin
  set A := Acusp prm
  set L := FractionRing A
  set F := FractionRing (OT prm)
  have : IsIntegrallyClosed (OT prm) :=
    isIntegrallyClosed_of_isLocalization (OT prm) (origin prm).primeCompl
      (origin prm).primeCompl_le_nonZeroDivisors
  set ι : A →+* OT prm := (ψc prm).range.subtype
  have hj0 : Function.Injective ((algebraMap (OT prm) F).comp ι) :=
    (IsFractionRing.injective (OT prm) F).comp Subtype.val_injective
  set j : L →+* F := IsFractionRing.lift hj0
  have hjA : ∀ a : A, j (algebraMap A L a) = algebraMap (OT prm) F (ι a) := fun a =>
    IsFractionRing.lift_algebraMap hj0 a
  -- integral elements land in `O`
  have hO : ∀ c : L, IsIntegral A c → ∃ o : OT prm, algebraMap (OT prm) F o = j c := by
    rintro c ⟨p, hp, hroot⟩
    have hint : IsIntegral (OT prm) (j c) := by
      refine ⟨p.map ι, hp.map ι, ?_⟩
      rw [Polynomial.eval₂_map]
      have := congrArg j hroot
      rw [Polynomial.hom_eval₂, map_zero] at this
      convert this using 2
      ext a
      exact (hjA a).symm
    exact IsIntegrallyClosed.isIntegral_iff.mp hint
  -- the integral elements `t_i = T_i³ / T_i²`
  set t : ℕ → L := fun i => algebraMap A L (cubeA prm i) / algebraMap A L (sqA prm i)
  have hsq0 : ∀ i, algebraMap A L (sqA prm i) ≠ 0 := fun i h =>
    sqA_ne_zero prm i (IsFractionRing.injective A L (h.trans (map_zero _).symm))
  have ht_int : ∀ i, IsIntegral A (t i) := by
    intro i
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (sqA prm i), Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, t]
    rw [div_pow, div_sub' (pow_ne_zero 2 (hsq0 i)), ← map_pow, cubeA_sq, map_pow]
    rw [div_eq_zero_iff]; left; ring
  have hjt : ∀ i, j (t i) = algebraMap (OT prm) F (algebraMap (DartLean.R_212.B prm) (OT prm) (X i)) := by
    intro i
    simp only [t, map_div₀, hjA]
    have hx0 : algebraMap (OT prm) F (algebraMap (DartLean.R_212.B prm) (OT prm) (X i)) ≠ 0 := by
      intro h
      apply X_ne_zero (R := prm.K) i
      apply algebraMap_KT_OT_injective prm
      apply IsFractionRing.injective (OT prm) F
      rw [h, map_zero, map_zero]
    rw [div_eq_iff (by
      change algebraMap (OT prm) F (algebraMap (DartLean.R_212.B prm) (OT prm) (X i ^ 2)) ≠ 0
      rw [map_pow, map_pow]; exact pow_ne_zero 2 hx0)]
    change algebraMap (OT prm) F (algebraMap (DartLean.R_212.B prm) (OT prm) (X i ^ 3)) =
      _ * algebraMap (OT prm) F (algebraMap (DartLean.R_212.B prm) (OT prm) (X i ^ 2))
    simp only [map_pow]; ring
  -- generators
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := A)
    (M := integralClosure A L)
  choose o ho using fun j' : Fin n => hO (f j' : L) (f j').property
  -- coefficients
  have hcoef : ∀ i : Fin (n + 1), ∃ a : Fin n → A,
      algebraMap (DartLean.R_212.B prm) (OT prm) (X (i : ℕ)) = ∑ j', ι (a j') * o j' := by
    intro i
    have hmem : (⟨t i, ht_int i⟩ : integralClosure A L) ∈ Submodule.span A (Set.range f) := by
      rw [hf]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hmem
    refine ⟨a, ?_⟩
    have h1 := congrArg (fun z : integralClosure A L => j (z : L)) ha
    have hc : ((∑ x, a x • f x : integralClosure A L) : L)
        = ∑ x, algebraMap A L (a x) * (f x : L) := by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Subalgebra.coe_smul, Algebra.smul_def]
    simp only at h1
    rw [hc, hjt, map_sum] at h1
    simp only [map_mul, hjA, ← ho] at h1
    apply IsFractionRing.injective (OT prm) F
    rw [← h1, map_sum]
    simp [map_mul]
  choose a ha using hcoef
  -- the scalars `a_{ij}(0)` and the vectors `β_j`
  set e : A → prm.K := fun z => (θ prm 0 (ι z)).fst
  have hθA : ∀ (k : ℕ) (z : A), θ prm k (ι z) = TrivSqZeroExt.inl (e z) := by
    intro k z
    obtain ⟨r, hr⟩ := z.property
    have h1 : ι z = ψc prm r := hr.symm
    simp only [e, h1, θ_ψc, TrivSqZeroExt.fst_inl]
  set β : Fin n → (Fin (n + 1) → prm.K) := fun j' k => (θ prm (k : ℕ) (o j')).snd
  have hrow : ∀ i : Fin (n + 1), Pi.single i 1 = ∑ j', e (a i j') • β j' := by
    intro i
    funext k
    have h1 := congrArg (fun z => (θ prm (k : ℕ) z).snd) (ha i)
    simp only [map_sum, map_mul, hθA, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, add_zero] at h1
    rw [θ_X] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, β]
    rw [Pi.single_apply]
    convert h1 using 1
    · by_cases hik : k = i
      · subst hik; simp
      · have hik' : (i : ℕ) ≠ (k : ℕ) := fun h => hik (Fin.ext h.symm)
        simp [hik, hik']
  have hspan : (⊤ : Submodule prm.K (Fin (n + 1) → prm.K)) ≤ Submodule.span prm.K (Set.range β) := by
    rw [← (Pi.basisFun prm.K (Fin (n + 1))).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply, hrow i]
    exact Submodule.sum_mem _ fun j' _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', rfl⟩)
  have h1 := Submodule.finrank_mono hspan
  rw [finrank_top, Module.finrank_fin_fun] at h1
  have h2 := finrank_range_le_card (R := prm.K) β
  rw [Fintype.card_fin] at h2
  have : Module.finrank prm.K (Submodule.span prm.K (Set.range β)) ≤ n := h2
  omega

end R_212

/-- **`RING_000212` is not universally Japanese.** -/
@[dart_ring_property]
theorem not_P_139_R_212 (prm : R_212.Param.{u}) : ¬ P_139 (R_212 prm) := by
  rintro ⟨_, h⟩
  have hJ := h (R_212.Acusp prm) (R_212.finiteType_Acusp prm) inferInstance
  exact R_212.not_finite_integralClosure prm (hJ _ inferInstance)

end DartLean
