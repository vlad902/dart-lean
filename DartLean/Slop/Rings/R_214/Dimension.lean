module

public import DartLean.Slop.Rings.R_214.Def
public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.Tactic.PNatToNat
public import DartLean.Slop.Rings.R_214.AnnPair
public import DartLean.Slop.Framework.CardinalityTools

@[expose] public section

open MvPolynomial Polynomial

namespace DartLean

namespace R_214

variable (prm : R_214.Param.{u})

/-- The defining relation of `R_214Base`, read off through `x_214`:
`x_{n+1}(x_n - x_{n+1}) = 0`. -/
theorem x_rel (n : ℕ+) :
    x_214 prm (n + 1) * (x_214 prm n - x_214 prm (n + 1)) = 0 := by
  have hmem : X (n + 1) * (X n - X (n + 1)) ∈ I_214 prm := Ideal.subset_span ⟨n, rfl⟩
  have h0 := (Ideal.Quotient.eq_zero_iff_mem (I := I_214 prm)).mpr hmem
  have : π_214 prm (X (n + 1) * (X n - X (n + 1))) = 0 := h0
  simpa [π_214, x_214, map_mul, map_sub] using this

noncomputable instance : Algebra prm.K (R_214Base prm) := by unfold R_214Base; infer_instance

/-- The base subalgebra `K[x_1] ⊆ R_214Base`. -/
noncomputable def A (prm : R_214.Param.{u}) : Subalgebra prm.K (R_214Base prm) :=
  Algebra.adjoin prm.K {x_214 prm 1}

/-- The induction step, stated for arbitrary named `m n : ℕ+` with `n = m + 1`: if `x_m` is
integral over `A` then so is `x_n`, since `x_n` is a root of the monic quadratic `T(T - x_m)`
(`x_rel`), hence integral over the integral closure of `A`, hence (by transitivity) over `A`
itself. -/
theorem isIntegral_succ {m n : ℕ+} (hmn : n = m + 1)
    (hm : IsIntegral (A prm) (x_214 prm m)) : IsIntegral (A prm) (x_214 prm n) := by
  set C := integralClosure (A prm) (R_214Base prm) with hCdef
  have hmC : x_214 prm m ∈ C := hm
  set c : C := ⟨x_214 prm m, hmC⟩ with hcdef
  set p : Polynomial C := Polynomial.X * (Polynomial.X - Polynomial.C c) with hpdef
  have hmonic : p.Monic := Polynomial.monic_X.mul (Polynomial.monic_X_sub_C c)
  have heval : Polynomial.aeval (x_214 prm n) p = 0 := by
    have hrel : x_214 prm n * (x_214 prm m - x_214 prm n) = 0 := by
      have hr := x_rel prm m
      rwa [← hmn] at hr
    have hcx : (algebraMap C (R_214Base prm) c) = x_214 prm m := rfl
    have hcomp : Polynomial.aeval (x_214 prm n) p
        = x_214 prm n * (x_214 prm n - x_214 prm m) := by
      simp [hpdef, hcx]
    rw [hcomp]
    linear_combination -hrel
  have hCintegral : IsIntegral C (x_214 prm n) := ⟨p, hmonic, heval⟩
  exact isIntegral_trans (R := A prm) (x_214 prm n) hCintegral

theorem isIntegral_x_aux : ∀ k : ℕ,
    IsIntegral (A prm) (x_214 prm ⟨k + 1, k.succ_pos⟩)
  | 0 => isIntegral_algebraMap (R := A prm) (x := ⟨x_214 prm 1, Algebra.subset_adjoin rfl⟩)
  | (k + 1) =>
      isIntegral_succ prm (m := ⟨k + 1, k.succ_pos⟩) (n := ⟨k + 2, (k + 1).succ_pos⟩) rfl
        (isIntegral_x_aux k)

/-- `R_214Base` is generated, as a `K`-algebra, by the range of `x_214`: `π_214` (as the algebra
quotient map `mkₐ`) sends the free generators `X n` of `R_214Poly` to `x_214 prm n`, so by
uniqueness of `aeval` it *is* `aeval (x_214 prm)`, whose range is `Algebra.adjoin K (range
(x_214 prm))` (`MvPolynomial.aeval_range`) and which is surjective (`π_214` is). -/
theorem adjoin_range_x_eq_top :
    Algebra.adjoin prm.K (Set.range (x_214 prm)) = ⊤ := by
  have heq : Ideal.Quotient.mkₐ prm.K (I_214 prm)
      = (MvPolynomial.aeval (x_214 prm) : R_214Poly prm →ₐ[prm.K] R_214Base prm) := by
    rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ prm.K (I_214 prm))]
    congr 1
  have hsurj : Function.Surjective
      (MvPolynomial.aeval (x_214 prm) : R_214Poly prm →ₐ[prm.K] R_214Base prm) := by
    rw [← heq]
    exact Ideal.Quotient.mkₐ_surjective prm.K (I_214 prm)
  rw [← MvPolynomial.aeval_range]
  exact (AlgHom.range_eq_top _).mpr hsurj

theorem isIntegral_x (n : ℕ+) : IsIntegral (A prm) (x_214 prm n) := by
  have h : n = ⟨n.val - 1 + 1, by omega⟩ := by
    apply Subtype.ext
    exact (Nat.sub_add_cancel n.property).symm
  rw [h]
  exact isIntegral_x_aux prm (n.val - 1)

/-- Every `x_n` is integral over `A` (`isIntegral_x`), and `R_214Base` is generated over `K` by
their range (`adjoin_range_x_eq_top`); since the integral elements over `A` form a subalgebra
containing `A` (hence `K`) and all the `x_n`, that subalgebra is everything. -/
theorem integralClosure_eq_top :
    integralClosure (A prm) (R_214Base prm) = ⊤ := by
  have hle : (⊤ : Subalgebra prm.K (R_214Base prm))
      ≤ (integralClosure (A prm) (R_214Base prm)).restrictScalars prm.K := by
    rw [← adjoin_range_x_eq_top]
    refine Algebra.adjoin_le ?_
    rintro x ⟨n, rfl⟩
    exact isIntegral_x prm n
  have htop : (integralClosure (A prm) (R_214Base prm)).restrictScalars prm.K = ⊤ :=
    top_le_iff.mp hle
  apply SetLike.coe_injective
  have h1 : ((integralClosure (A prm) (R_214Base prm)).restrictScalars prm.K
      : Set (R_214Base prm)) = (integralClosure (A prm) (R_214Base prm) : Set (R_214Base prm)) :=
    rfl
  rw [← h1, htop]
  simp

instance isIntegral_A : Algebra.IsIntegral (A prm) (R_214Base prm) :=
  integralClosure_eq_top_iff.mp (integralClosure_eq_top prm)

/-- **`ringKrullDim R_214Base ≤ ringKrullDim A`**: since `R_214Base` is integral over `A`,
`comap (algebraMap A R_214Base) : PrimeSpectrum R_214Base → PrimeSpectrum A` is strictly monotone
(incomparability for integral extensions, `Ideal.IsIntegral.under_lt_under`), so it maps chains of
primes to chains of the same length. -/
theorem ringKrullDim_le_ringKrullDim_A :
    ringKrullDim (R_214Base prm) ≤ ringKrullDim (A prm) := by
  apply Order.krullDim_le_of_strictMono
    (PrimeSpectrum.comap (algebraMap (A prm) (R_214Base prm)))
  intro P Q hPQ
  exact Ideal.IsIntegral.under_lt_under (R := A prm) (I := P.asIdeal) (hPQ : P.asIdeal < Q.asIdeal)

/-- **`ringKrullDim A ≤ 1`**: `A = Algebra.adjoin K {x_1}` is the range of `aeval (x_1) :
K[T] →ₐ[K] R_214Base`, hence isomorphic to a quotient of `K[T]`, whose Krull dimension is `≤
ringKrullDim K[T] = ringKrullDim K + 1 = 1`. -/
theorem ringKrullDim_A_le_one : ringKrullDim (A prm) ≤ 1 := by
  set f : Polynomial prm.K →ₐ[prm.K] R_214Base prm := Polynomial.aeval (x_214 prm 1) with hfdef
  have hAeq : A prm = f.range := by
    rw [A]; exact Algebra.adjoin_singleton_eq_range_aeval prm.K (x_214 prm 1)
  have he : (A prm) ≃ₐ[prm.K] Polynomial prm.K ⧸ RingHom.ker f :=
    (Subalgebra.equivOfEq (A prm) f.range hAeq).trans (Ideal.quotientKerEquivRange f).symm
  rw [ringKrullDim_eq_of_ringEquiv he.toRingEquiv]
  calc ringKrullDim (Polynomial prm.K ⧸ RingHom.ker f)
      ≤ ringKrullDim (Polynomial prm.K) := ringKrullDim_quotient_le _
    _ = ringKrullDim prm.K + 1 := Polynomial.ringKrullDim_of_isNoetherianRing
    _ = 0 + 1 := by rw [ringKrullDim_eq_zero_of_field]
    _ = 1 := by norm_num

theorem ringKrullDim_le_one : ringKrullDim (R_214Base prm) ≤ 1 :=
  (ringKrullDim_le_ringKrullDim_A prm).trans (ringKrullDim_A_le_one prm)

/-! ### The lower bound: `height (m_214) ≥ 1`

`ψ`, the `K`-algebra hom `R_214Base → K[T]` sending `x_1 ↦ T` and `x_n ↦ 0` for `n ≠ 1`, is
well-defined (it kills `I_214`'s generators, each of which has an `x_{n+1}` factor, `n + 1 ≠ 1`).
Its kernel is prime (`K[T]` is a domain), contained in `m_214` (since `ev_214`, which cuts out
`m_214`, factors as "evaluate the image polynomial at `0`" composed with `ψ`), and *strictly*
contained (`x_1 ∈ m_214 \ ker ψ`, as `ψ (x_1) = T ≠ 0`).  This gives an explicit prime strictly
below `m_214`, so its height is `≥ 1`. -/

/-- `ψ₀ : K[X_1, X_2, …] → K[T]`, `X_n ↦ T` if `n = 1` else `0`. -/
noncomputable def ψ0 (prm : R_214.Param.{u}) : R_214Poly prm →+* Polynomial prm.K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun n : ℕ+ => if n = 1 then Polynomial.X else 0)

theorem ψ0_X (n : ℕ+) : ψ0 prm (X n) = if n = 1 then Polynomial.X else 0 :=
  MvPolynomial.eval₂Hom_X' _ _ n

theorem ψ0_vanish : ∀ a ∈ I_214 prm, ψ0 prm a = 0 := by
  have hle : I_214 prm ≤ RingHom.ker (ψ0 prm) := by
    rw [I_214, Ideal.span_le]
    rintro _ ⟨n, rfl⟩
    have hne : (n + 1 : ℕ+) ≠ 1 := by
      intro h
      have : (n + 1 : ℕ+).val = (1 : ℕ+).val := by rw [h]
      simp at this
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_mul, map_sub, ψ0_X, ite_eq_right hne, zero_mul]
  intro a ha
  exact hle ha

/-- `ψ : R_214Base → K[T]`, `x_1 ↦ T`, `x_n ↦ 0` for `n ≠ 1`. -/
noncomputable def ψ (prm : R_214.Param.{u}) : R_214Base prm →+* Polynomial prm.K :=
  Ideal.Quotient.lift (I_214 prm) (ψ0 prm) (ψ0_vanish prm)

theorem ψ_x (n : ℕ+) : ψ prm (x_214 prm n) = if n = 1 then Polynomial.X else 0 := by
  change Ideal.Quotient.lift (I_214 prm) (ψ0 prm) (ψ0_vanish prm)
      (Ideal.Quotient.mk (I_214 prm) (X n)) = _
  rw [Ideal.Quotient.lift_mk]
  exact ψ0_X prm n

theorem ψ_x_one : ψ prm (x_214 prm 1) = Polynomial.X := by
  rw [ψ_x]; simp

/-- `ev_214` factors as "evaluate at `0`" composed with `ψ`: both send every `x_n ↦ 0`. -/
theorem ev_214_eq_eval_comp_ψ :
    ev_214 prm = (Polynomial.evalRingHom (0 : prm.K)).comp (ψ prm) := by
  have hlift : (Polynomial.evalRingHom (0 : prm.K)).comp (ψ0 prm)
      = (eval (0 : ℕ+ → prm.K) : R_214Poly prm →+* prm.K) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ψ0]
    · intro n
      simp only [RingHom.comp_apply, ψ0_X, MvPolynomial.eval_X]
      split <;> simp
  apply RingHom.ext
  intro a
  obtain ⟨f, rfl⟩ := π_214_surjective prm a
  rw [ev_214_π, RingHom.comp_apply]
  have hψf : ψ prm (π_214 prm f) = ψ0 prm f := by
    change Ideal.Quotient.lift (I_214 prm) (ψ0 prm) (ψ0_vanish prm)
        (Ideal.Quotient.mk (I_214 prm) f) = ψ0 prm f
    rw [Ideal.Quotient.lift_mk]
  rw [hψf]
  exact (RingHom.congr_fun hlift f).symm

theorem ker_ψ_le_m : RingHom.ker (ψ prm) ≤ m_214 prm := by
  rw [m_214_eq_ker]
  intro a ha
  rw [RingHom.mem_ker] at ha ⊢
  rw [ev_214_eq_eval_comp_ψ, RingHom.comp_apply, ha]
  simp

theorem ker_ψ_ne_m : RingHom.ker (ψ prm) ≠ m_214 prm := by
  intro heq
  have hmem : x_214 prm 1 ∈ m_214 prm := by
    rw [m_214]; exact Ideal.subset_span ⟨1, rfl⟩
  rw [← heq, RingHom.mem_ker, ψ_x_one] at hmem
  exact Polynomial.X_ne_zero hmem

instance ker_ψ_isPrime : (RingHom.ker (ψ prm)).IsPrime :=
  RingHom.ker_isPrime (ψ prm)

/-- **The height of `m_214` is `≥ 1`**: `ker ψ` is an explicit prime strictly below it. -/
theorem one_le_height_m : (1 : ℕ∞) ≤ (m_214 prm).height := by
  have hlt : RingHom.ker (ψ prm) < m_214 prm :=
    lt_of_le_of_ne (ker_ψ_le_m prm) (ker_ψ_ne_m prm)
  calc (1 : ℕ∞) = 0 + 1 := by rw [zero_add]
    _ ≤ (RingHom.ker (ψ prm)).height + 1 := by
        gcongr
        exact zero_le
    _ ≤ (m_214 prm).height := Ideal.height_add_one_le_of_lt_of_isPrime hlt

/-- **`(m_214).height = 1`**: combining the lower bound (`one_le_height_m`) with the upper bound
from `height ≤ ringKrullDim ≤ 1` (`ringKrullDim_le_one`). -/
theorem height_m_eq_one : (m_214 prm).height = 1 := by
  have h1 : ((m_214 prm).height : WithBot ℕ∞) ≤ ringKrullDim (R_214Base prm) :=
    Ideal.height_le_ringKrullDim_of_ne_top (m_214_isMaximal prm).ne_top
  have h3 : ((m_214 prm).height : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) :=
    h1.trans (ringKrullDim_le_one prm)
  have h4 : (m_214 prm).height ≤ (1 : ℕ∞) := by exact_mod_cast h3
  exact le_antisymm h4 (one_le_height_m prm)

end R_214

/-- **DART `DIM_000001` for `RING_000214` is `1`**: `R_214` is the localization of `R_214Base` at
the maximal ideal `m_214`, whose height is `1` (`R_214.height_m_eq_one`) — `1` from an explicit
prime (`ker ψ`) strictly below `m_214`, and `≤ 1` since `R_214Base` is integral over the
polynomial-ring quotient `A = K[x_1]` (`R_214.ringKrullDim_le_one`). -/
@[dart_ring_fact]
theorem R_214_krullDim_eq (prm : R_214.Param.{u}) : ringClassicalKrullDim (R_214 prm) = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  unfold R_214
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (m_214 prm)
    (Localization.AtPrime (m_214 prm)), R_214.height_m_eq_one]
  rfl

/-- The right-hand `DIM_000001` cell: `ringClassicalKrullDim` is left/right symmetric. -/
@[dart_ring_fact]
theorem R_214_krullDim_op_eq (prm : R_214.Param.{u}) :
    ringClassicalKrullDim (R_214 prm)ᵐᵒᵖ = 1 := by
  rw [ringClassicalKrullDim_op]; exact R_214_krullDim_eq prm

/-- **`RING_000214` has cardinality `max ℵ₀ #K`** (`DIM_000003`).  `R_214` is a localization of a
quotient of `K[xₙ | n ≥ 1]`, so `#R_214 ≤ max ℵ₀ #K`; conversely `K` embeds, and `R_214` is
infinite, having Krull dimension `1` (`R_214_krullDim_eq`). -/
@[dart_ring_fact]
theorem R_214_card_eq (prm : R_214.Param.{u}) :
    Cardinal.mk (R_214 prm) = max Cardinal.aleph0 (Cardinal.mk prm.K) := by
  have : Infinite (R_214 prm) :=
    infinite_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans (R_214_krullDim_eq _))]; exact one_ne_zero)
  refine CardFam.mk_eq_max_of_le ((algebraMap (R_214Base prm) (R_214 prm)).comp
    ((π_214 prm).comp MvPolynomial.C)) ?_
  refine (IsLocalization.cardinalMk_le (m_214 prm).primeCompl).trans ?_
  exact (Cardinal.mk_le_of_surjective (π_214_surjective prm)).trans CardFam.mk_mvPolynomial_le₀

/-- **`DIM_000005` for `RING_000214`: weak global dimension `∞`.**  `a = x₂`, `b = x₁ − x₂` form
an Osofsky annihilator pair (`ann a = (b)`, `ann b = (a)`, both in `𝔪`), see `R_214/AnnPair.lean`. -/
@[dart_ring_fact]
theorem R_214_weakGlobalDim_eq (prm : R_214.Param.{u}) : weakGlobalDim (R_214 prm) = ⊤ :=
  GlobalDimNonReduced.weakGlobalDim_eq_top_of_ann_pair (R_214.ann_a prm) (R_214.ann_b prm)
    (R_214.span_sup_ne_top prm)

/-- **`DIM_000004` for `RING_000214`: global dimension `∞`** (`w.gl.dim ≤ gl.dim`). -/
@[dart_ring_fact]
theorem R_214_globalDimension_eq (prm : R_214.Param.{u}) : globalDimension.{u} (R_214 prm) = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top (R_214_weakGlobalDim_eq prm)

end DartLean
