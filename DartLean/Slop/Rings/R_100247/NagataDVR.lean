module

public import DartLean.Slop.CommutativeAlgebra.DerivationExtension
public import DartLean.Slop.Excellence.JTwoDimOne
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.PowerSeries.Order

@[expose] public section

/-! # Nagata's non-excellent DVR

Let `K = 𝔽₂(x₀, x₁, x₂, …)` and let `∂ₘ = ∂/∂xₘ` (a derivation of `K`). For each `N` put
`E N = {a ∈ K : ∂ₘ a = 0 for all m ≥ N}`. This is a subfield containing `K²` and `x₀, …, x_{N-1}`
but not `x_N, x_{N+1}, …`. The ring

`V = { f ∈ K⟦t⟧ : ∃ N, every coefficient of f lies in E N }`

is a discrete valuation ring with uniformizer `t`: every `f` with nonzero constant term is a unit
of `V`, because the coefficients of `f⁻¹` lie in the same subfield `E N`. This is (a variant of) the
classical example of Nagata of a non-excellent DVR of characteristic `2`, whose completion `K⟦t⟧`
is purely inseparable of infinite degree over it: H. Matsumura, *Commutative Algebra*, 2nd ed.,
Benjamin/Cummings 1980, (34.B) Example, p. 260. (Nagata uses `K²(x₁, …, x_N)` in place of
`E N`; only the properties listed above are used.)

Main results:

* `R_100247.NagataDVR.isDiscreteValuationRing` — `V` is a DVR;
* `R_100247.NagataDVR.isJ2` — hence `V` is J-2 (a Noetherian local ring of dimension `1`, Stacks 07PJ,
  via `isJ2_of_krullDimLE_one_of_finite_isMaximal`);
* `R_100247.NagataDVR.mem_of_mul_mem` — `Frac V ∩ K⟦t⟧ = V`;
* `R_100247.NagataDVR.mem_of_forall_coeff_sq` — a power series all of whose coefficients are squares lies
  in `V`.
-/

namespace DartLean

namespace R_100247.NagataDVR

open PowerSeries

attribute [local instance 2000] Ring.toIntAlgebra

/-- The polynomial ring `𝔽₂[x₀, x₁, …]`. -/
abbrev A : Type := MvPolynomial ℕ (ZMod 2)

/-- The field `K = 𝔽₂(x₀, x₁, …)`. -/
abbrev K : Type := FractionRing A

instance : CharP K 2 := charP_of_injective_algebraMap (IsFractionRing.injective A K) 2

/-- The variable `xᵢ ∈ K`. -/
noncomputable def x (i : ℕ) : K := algebraMap A K (MvPolynomial.X i)

/-- The partial derivative `∂/∂xₘ` on `K`. -/
noncomputable def D (m : ℕ) : Derivation ℤ K K :=
  derivLocalization ((MvPolynomial.pderiv m : Derivation (ZMod 2) A A).restrictScalars ℤ)
    (nonZeroDivisors A) K

theorem D_x (m i : ℕ) : D m (x i) = if i = m then 1 else 0 := by
  rw [x, D, derivLocalization_algebraMap]
  simp only [Derivation.coe_restrictScalars, MvPolynomial.pderiv_X, Pi.single_apply]
  split_ifs <;> simp

theorem D_sq (m : ℕ) (a : K) : D m (a ^ 2) = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [pow_two, Derivation.leibniz]
  change a * D m a + a * D m a = 0
  rw [← two_mul, h2, zero_mul]

/-- The subfield `E N = {a | ∂ₘ a = 0 for all m ≥ N}`. -/
noncomputable def E (N : ℕ) : Subfield K where
  carrier := {a | ∀ m, N ≤ m → D m a = 0}
  zero_mem' := fun m _ => map_zero _
  one_mem' := fun m _ => Derivation.map_one_eq_zero _
  add_mem' := fun ha hb m hm => by rw [map_add, ha m hm, hb m hm, add_zero]
  neg_mem' := fun ha m hm => by rw [map_neg, ha m hm, neg_zero]
  mul_mem' := fun {a b} ha hb m hm => by
    rw [Derivation.leibniz, ha m hm, hb m hm, smul_zero, smul_zero, add_zero]
  inv_mem' := fun a ha m hm => by
    by_cases h0 : a = 0
    · rw [h0, inv_zero, map_zero]
    have h1 := congrArg (D m) (mul_inv_cancel₀ h0)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, ha m hm, smul_zero, add_zero,
      smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left h0

theorem mem_E {N : ℕ} {a : K} : a ∈ E N ↔ ∀ m, N ≤ m → D m a = 0 := Iff.rfl

theorem E_mono {N N' : ℕ} (h : N ≤ N') : E N ≤ E N' := fun _ ha m hm => ha m (h.trans hm)

theorem sq_mem_E (N : ℕ) (a : K) : a ^ 2 ∈ E N := fun m _ => D_sq m a

theorem x_mem_E {i N : ℕ} (h : i < N) : x i ∈ E N := fun m hm => by
  rw [D_x, ite_eq_right (by omega)]

theorem x_notMem_E {i N : ℕ} (h : N ≤ i) : x i ∉ E N := fun hx => by
  have := hx i h
  rw [D_x, ite_eq_left rfl] at this
  exact one_ne_zero this

/-! ### The ring `V` -/

/-- **Nagata's DVR** `V = ⋃_N E N⟦t⟧ ⊆ K⟦t⟧`. -/
noncomputable def V : Subring (PowerSeries K) where
  carrier := {f | ∃ N, ∀ i, coeff i f ∈ E N}
  zero_mem' := ⟨0, fun i => by simp⟩
  one_mem' := ⟨0, fun i => by
    rw [coeff_one]; split_ifs
    · exact (E 0).one_mem
    · exact (E 0).zero_mem⟩
  add_mem' := by
    rintro f g ⟨N, hN⟩ ⟨N', hN'⟩
    exact ⟨max N N', fun i => by
      rw [map_add]
      exact add_mem (E_mono (le_max_left _ _) (hN i)) (E_mono (le_max_right _ _) (hN' i))⟩
  neg_mem' := by
    rintro f ⟨N, hN⟩
    exact ⟨N, fun i => by rw [map_neg]; exact neg_mem (hN i)⟩
  mul_mem' := by
    rintro f g ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨max N N', fun i => ?_⟩
    rw [coeff_mul]
    exact sum_mem fun p _ => mul_mem (E_mono (le_max_left _ _) (hN _))
      (E_mono (le_max_right _ _) (hN' _))

theorem mem_V {f : PowerSeries K} : f ∈ V ↔ ∃ N, ∀ i, coeff i f ∈ E N := Iff.rfl

theorem X_mem_V : (X : PowerSeries K) ∈ V :=
  ⟨0, fun i => by
    rw [coeff_X]; split_ifs
    · exact (E 0).one_mem
    · exact (E 0).zero_mem⟩

theorem C_mem_V {a : K} {N : ℕ} (ha : a ∈ E N) : C a ∈ V :=
  ⟨N, fun i => by
    rw [coeff_C]; split_ifs
    · exact ha
    · exact (E N).zero_mem⟩

theorem C_x_mem_V (i : ℕ) : C (x i) ∈ V := C_mem_V (x_mem_E (Nat.lt_succ_self i))

/-- A power series all of whose coefficients are squares lies in `V`. -/
theorem mem_of_forall_coeff_sq {f : PowerSeries K} (h : ∀ i, ∃ b, coeff i f = b ^ 2) : f ∈ V :=
  ⟨0, fun i => by obtain ⟨b, hb⟩ := h i; rw [hb]; exact sq_mem_E 0 b⟩

theorem mem_of_X_pow_mul_mem {f : PowerSeries K} {n : ℕ} (h : X ^ n * f ∈ V) : f ∈ V := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun i => ?_⟩
  have := hN (i + n)
  rwa [coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel] at this

theorem divXPowOrder_mem {f : PowerSeries K} (h : f ∈ V) : divXPowOrder f ∈ V := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun i => by rw [coeff_divXPowOrder]; exact hN _⟩

theorem inv_mem_V {f : PowerSeries K} (h : f ∈ V) : f⁻¹ ∈ V := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [coeff_inv]
    split_ifs with hn
    · exact (E N).inv_mem (by rw [← coeff_zero_eq_constantCoeff_apply]; exact hN 0)
    · refine mul_mem (neg_mem ((E N).inv_mem (by rw [← coeff_zero_eq_constantCoeff_apply]; exact hN 0)))
        (sum_mem fun p hp => ?_)
      split_ifs with hp2
      · exact mul_mem (hN _) (ih _ hp2)
      · exact (E N).zero_mem

/-- An element of `V` with nonzero constant coefficient is a unit of `V`. -/
theorem isUnit_of_constantCoeff_ne_zero {f : V} (hf : constantCoeff (f : PowerSeries K) ≠ 0) :
    IsUnit f := by
  refine IsUnit.of_mul_eq_one (b := (⟨_, inv_mem_V f.property⟩ : V)) (Subtype.ext ?_)
  exact PowerSeries.mul_inv_cancel _ hf

instance : IsDomain V := inferInstance

/-- The uniformizer `t ∈ V`. -/
noncomputable def t : V := ⟨X, X_mem_V⟩

theorem exists_associated (f : V) (hf : f ≠ 0) : ∃ n : ℕ, Associated (t ^ n) f := by
  have hf' : (f : PowerSeries K) ≠ 0 := fun h => hf (Subtype.ext h)
  set g : V := ⟨divXPowOrder (f : PowerSeries K), divXPowOrder_mem f.property⟩
  have hg : IsUnit g := isUnit_of_constantCoeff_ne_zero (by
    change constantCoeff (divXPowOrder (f : PowerSeries K)) ≠ 0
    rwa [Ne, constantCoeff_divXPowOrder_eq_zero_iff])
  refine ⟨(f : PowerSeries K).order.toNat, hg.unit, Subtype.ext ?_⟩
  change (X : PowerSeries K) ^ (f : PowerSeries K).order.toNat * divXPowOrder (f : PowerSeries K) = f
  exact X_pow_order_mul_divXPowOrder

theorem irreducible_t : Irreducible t := by
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · obtain ⟨u, hu⟩ := h.exists_right_inv
    have := congrArg (fun f : V => constantCoeff (f : PowerSeries K)) hu
    simp [t] at this
  · have h0 := congrArg (fun f : V => coeff 0 (f : PowerSeries K)) hab
    have h1 := congrArg (fun f : V => coeff 1 (f : PowerSeries K)) hab
    simp only [t, coeff_zero_X, Subring.coe_mul] at h0 h1
    rw [coeff_X, ite_eq_left rfl, coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons,
      Finset.Nat.antidiagonal_zero] at h1
    simp only [Finset.sum_map, Finset.sum_singleton, Function.Embedding.coe_prodMap,
      Function.Embedding.coeFn_mk, Prod.map_fst, Prod.map_snd] at h1
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h0
    rcases mul_eq_zero.mp h0.symm with ha | hb
    · right
      refine isUnit_of_constantCoeff_ne_zero ?_
      rw [← coeff_zero_eq_constantCoeff_apply]
      intro hb
      simp [ha, hb] at h1
    · left
      refine isUnit_of_constantCoeff_ne_zero ?_
      rw [← coeff_zero_eq_constantCoeff_apply]
      intro ha
      simp [ha, hb] at h1

/-- **`V` is a discrete valuation ring.** -/
theorem isDiscreteValuationRing : IsDiscreteValuationRing V :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨t, irreducible_t, fun hx => exists_associated _ hx⟩

/-- **`V` is J-2**: it is a Noetherian local ring of dimension one (Stacks
[07PJ](https://stacks.math.columbia.edu/tag/07PJ)). -/
theorem isJ2 : IsJ2 V := by
  have := isDiscreteValuationRing
  refine isJ2_of_krullDimLE_one_of_finite_isMaximal V ?_
  refine Set.Subsingleton.finite fun I hI J hJ => ?_
  exact (IsLocalRing.eq_maximalIdeal hI).trans (IsLocalRing.eq_maximalIdeal hJ).symm

/-- **`Frac V ∩ K⟦t⟧ = V`**: if `b ∈ V` is nonzero and `b * g ∈ V` then `g ∈ V`. -/
theorem mem_of_mul_mem {b g : PowerSeries K} (hb : b ∈ V) (hb0 : b ≠ 0) (h : b * g ∈ V) :
    g ∈ V := by
  obtain ⟨n, u, hu⟩ := exists_associated ⟨b, hb⟩ (fun h => hb0 (congrArg Subtype.val h))
  have hu' : (t : PowerSeries K) ^ n * (u : V) = b := congrArg Subtype.val hu
  have h1 : (X : PowerSeries K) ^ n * (((u : V) : PowerSeries K) * g) ∈ V := by
    rw [← mul_assoc, show (X : PowerSeries K) = (t : PowerSeries K) from rfl, hu']
    exact h
  have h2 := V.mul_mem ((u⁻¹ : Vˣ) : V).property (mem_of_X_pow_mul_mem h1)
  rwa [← mul_assoc, ← Subring.coe_mul, Units.inv_mul, OneMemClass.coe_one, one_mul] at h2

end R_100247.NagataDVR

end DartLean
