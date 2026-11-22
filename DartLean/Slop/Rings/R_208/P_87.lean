module

public import DartLean.Slop.Modules.Coherent
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Rings.R_208.Def
public import DartLean.Slop.Products.PiChainConditions

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000208` is not coherent (`PROP_000087` is **false**)

DART records `PROP_000087` (coherent) as **false** for `RING_000208`, with the reason *"By
construction it exhibits an element `x` with non-f.g. annihilator"*.  This is the whole point of
the ring: each factor `Rₙ = ℚ[x, y₁, …, yₙ]/(xy₁, …, xyₙ)` is Noetherian, hence coherent, but the
product is not.  It is Soublin's classical example as presented in S. Glaz, *Commutative Coherent
Rings*, Springer LNM 1371 (1989), §2.3–2.4.

The proof is the one DART sketches.  Put `u = (⟦x⟧, ⟦x⟧, …) ∈ R_208`.  Coherence forces
`ann(u)` to be finitely generated (`fg_leftAnnihilator_singleton_of_coherent`); annihilators in a
product are coordinatewise (`PiIdeal.proj_leftAnnihilator`), so `m` generators of `ann(u)` would
give `m` generators of `ann_{Rₙ}(⟦x⟧)` **for every `n`**.  But `ann_{Rₙ}(⟦x⟧)` is the image of
`(y₁, …, yₙ)` and needs at least `n` generators: applying the `ℚ`-linear functionals
`λⱼ f = coefficient of the monomial yⱼ in f` to a representation `yᵢ = ∑ₖ aₖ gₖ + hᵢ` turns `m`
generators into `m` vectors of `ℚⁿ` spanning `ℚⁿ`.  Taking `n = m + 1` is the contradiction.
-/

namespace R_208

/-! ### The functionals `λⱼ`

`λⱼ f` is the coefficient of the *pure* monomial `yⱼ` in `f` — i.e. the `x`-free part of the
`yⱼ`-coefficient.  Two facts drive the argument: `λⱼ` kills `(x)` (hence `I_208 n`), and `λⱼ` is
"multiplicative up to evaluation at the origin" on polynomials with no `y`-free part. -/

/-- In `σ →₀ ℕ`, the only ways to write the degree-one monomial `yⱼ` as a product are
`1 · yⱼ` and `yⱼ · 1`. -/
theorem eq_zero_or_eq_zero_of_add_eq_single_one {σ : Type*} {j : σ} {a b : σ →₀ ℕ}
    (h : a + b = Finsupp.single j 1) : a = 0 ∨ b = 0 := by
  classical
  have key : ∀ i, a i + b i = if j = i then 1 else 0 := by
    intro i
    have := congrArg (fun f : σ →₀ ℕ => f i) h
    simpa [Finsupp.single_apply] using this
  rcases Nat.eq_zero_or_pos (a j) with hj | hj
  · left
    refine Finsupp.ext fun i => ?_
    by_cases hij : j = i
    · subst hij; simpa using hj
    · have := key i; simp [hij] at this; simp; omega
  · right
    refine Finsupp.ext fun i => ?_
    by_cases hij : j = i
    · subst hij; have := key j; simp at this; simp; omega
    · have := key i; simp [hij] at this; simp; omega

/-- A product of two polynomials without constant term has no degree-one monomials. -/
theorem coeff_single_one_mul_eq_zero {σ S : Type*} [CommSemiring S] (j : σ)
    {u v : MvPolynomial σ S} (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) :
    (u * v).coeff (Finsupp.single j 1) = 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rcases eq_zero_or_eq_zero_of_add_eq_single_one hp with h | h
  · rw [h, ← MvPolynomial.constantCoeff_eq, hu, zero_mul]
  · rw [h, ← MvPolynomial.constantCoeff_eq, hv, mul_zero]

/-- **Multiplicativity of the degree-one coefficient.**  If `g` has no constant term then the
coefficient of `yⱼ` in `a * g` only sees the constant term of `a`. -/
theorem coeff_single_one_mul {σ S : Type*} [CommRing S] (j : σ) (a : MvPolynomial σ S)
    {g : MvPolynomial σ S} (hg : constantCoeff g = 0) :
    (a * g).coeff (Finsupp.single j 1) = constantCoeff a * g.coeff (Finsupp.single j 1) := by
  have ha : a = C (constantCoeff a) + (a - C (constantCoeff a)) := by ring
  have ha0 : constantCoeff (a - C (constantCoeff a)) = 0 := by simp
  rw [ha, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    coeff_single_one_mul_eq_zero j ha0 hg, add_zero, MvPolynomial.coeff_C_mul]
  simp

variable {n : ℕ}

/-- `lam208 j f` is the coefficient of the pure monomial `yⱼ` in `f`, as an additive map. -/
noncomputable def lam208 (j : Fin n) : Poly208 n →+ ℚ :=
  (Polynomial.lcoeff ℚ 0).toAddMonoidHom.comp (coeffAddMonoidHom (Finsupp.single j 1))

theorem lam208_apply (j : Fin n) (f : Poly208 n) :
    lam208 j f = (f.coeff (Finsupp.single j 1)).coeff 0 := rfl

/-- `cc208 a = a(0, 0, …, 0)`: set `x` and every `yᵢ` to `0`. -/
noncomputable def cc208 (a : Poly208 n) : ℚ := (constantCoeff a).coeff 0

theorem lam208_mul (j : Fin n) (a : Poly208 n) {g : Poly208 n} (hg : constantCoeff g = 0) :
    lam208 j (a * g) = cc208 a * lam208 j g := by
  rw [lam208_apply, lam208_apply, coeff_single_one_mul j a hg, Polynomial.mul_coeff_zero, cc208]

/-- `λⱼ` kills the ideal `(x)`: every coefficient of a multiple of `x` is divisible by `x`. -/
theorem lam208_eq_zero_of_mem_A_208 (j : Fin n) {f : Poly208 n} (hf : f ∈ A_208 n) :
    lam208 j f = 0 := by
  obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hf
  rw [lam208_apply, x208, MvPolynomial.coeff_C_mul, Polynomial.mul_coeff_zero,
    Polynomial.coeff_X_zero, zero_mul]

theorem lam208_X (i j : Fin n) : lam208 j (X i) = if i = j then 1 else 0 := by
  classical
  rw [lam208_apply, MvPolynomial.coeff_X]
  by_cases h : i = j
  · subst h; simp
  · have h' : (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ Finsupp.single j 1 := fun hcon =>
      h (Finsupp.single_left_injective one_ne_zero hcon)
    simp [h, h']

/-! ### The annihilator of `⟦x⟧` in a single factor -/

/-- `⟦f⟧ · ⟦x⟧ = 0` in `Rₙ` exactly when `f` has no `y`-free part: `x·f ∈ (x) ∩ (y⃗)` reduces to
`x·f ∈ (y⃗)`, and `(y⃗)` is prime with `x ∉ (y⃗)`. -/
theorem mk_mul_mk_x208_eq_zero_iff {f : Poly208 n} :
    Ideal.Quotient.mk (I_208 n) f * Ideal.Quotient.mk (I_208 n) (x208 n) = 0 ↔
      constantCoeff f = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, I_208_eq_inf, Submodule.mem_inf]
  constructor
  · rintro ⟨-, hB⟩
    rw [mem_B_208_iff, map_mul, x208, MvPolynomial.constantCoeff_C] at hB
    exact (mul_eq_zero.mp hB).resolve_right Polynomial.X_ne_zero
  · intro h
    refine ⟨Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _), ?_⟩
    rw [mem_B_208_iff, map_mul, h, zero_mul]

/-- **The key lower bound.**  The annihilator of `⟦x⟧` in `Rₙ` cannot be generated by fewer than
`n` elements.

Lift generators `ḡ₁, …, ḡ_m` to `g₁, …, g_m ∈ (y₁, …, yₙ)` and write
`yᵢ = ∑ₖ aₖ gₖ + hᵢ` with `hᵢ ∈ I_208 n`.  Applying `λⱼ` kills `hᵢ` (it lies in `(x)`) and turns
`aₖ gₖ` into `aₖ(0) · λⱼ gₖ`, so the standard basis vector `eᵢ ∈ ℚⁿ` lies in the span of the `m`
vectors `vₖ = (λ₁gₖ, …, λₙgₖ)`.  Hence those `m` vectors span `ℚⁿ` and `n ≤ m`. -/
theorem span_ne_ann_x208_of_lt {n m : ℕ} (hmn : m < n) (G : Fin m → Factor208 n) :
    Ideal.span (Set.range G) ≠
      leftAnnihilator ({Ideal.Quotient.mk (I_208 n) (x208 n)} : Set (Factor208 n)) := by
  classical
  intro heq
  choose g hg using fun k : Fin m => Ideal.Quotient.mk_surjective (G k)
  have hgB : ∀ k, constantCoeff (g k) = 0 := by
    intro k
    have hmem : G k ∈
        leftAnnihilator ({Ideal.Quotient.mk (I_208 n) (x208 n)} : Set (Factor208 n)) :=
      heq ▸ Ideal.subset_span ⟨k, rfl⟩
    rw [mem_leftAnnihilator_singleton, ← hg k] at hmem
    exact mk_mul_mk_x208_eq_zero_iff.mp hmem
  set w : Fin m → (Fin n → ℚ) := fun k j => lam208 j (g k) with hw
  have hmemspan : ∀ i : Fin n,
      (Pi.single i 1 : Fin n → ℚ) ∈ Submodule.span ℚ (Set.range w) := by
    intro i
    have hXmem : Ideal.Quotient.mk (I_208 n) (X i) ∈ Ideal.span (Set.range G) := by
      rw [heq, mem_leftAnnihilator_singleton]
      exact mk_mul_mk_x208_eq_zero_iff.mpr (by simp)
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hXmem
    choose a ha using fun k : Fin m => Ideal.Quotient.mk_surjective (c k)
    have hdiff : (X i : Poly208 n) - ∑ k, a k * g k ∈ I_208 n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
      simp only [map_mul, ha, hg]
      rw [hc, sub_self]
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun k => cc208 (a k), ?_⟩
    funext j
    have h0 : lam208 j ((X i : Poly208 n) - ∑ k, a k * g k) = 0 :=
      lam208_eq_zero_of_mem_A_208 j (I_208_le_A_208 n hdiff)
    rw [map_sub, sub_eq_zero] at h0
    have key : lam208 j ((X i : Poly208 n)) = ∑ k, cc208 (a k) * lam208 j (g k) := by
      rw [h0, map_sum]
      exact Finset.sum_congr rfl fun k _ => lam208_mul j (a k) (hgB k)
    rw [lam208_X] at key
    simp only [hw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [← key]
    exact if_congr eq_comm rfl rfl
  have htop : Submodule.span ℚ (Set.range w) = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    have hy : y = ∑ i, y i • (Pi.single i 1 : Fin n → ℚ) := by
      funext j
      simp [Pi.single_apply]
    rw [hy]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmemspan i)
  have hsurj : Function.Surjective (Fintype.linearCombination ℚ w) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact htop
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
  omega

/-- The element `x = (⟦x₁⟧, ⟦x₂⟧, …) ∈ R_208` of DART's description. -/
noncomputable def u208 : R_208 := fun N => Ideal.Quotient.mk (I_208 (N + 1)) (x208 (N + 1))

theorem u208_apply (N : ℕ) :
    u208 N = Ideal.Quotient.mk (I_208 (N + 1)) (x208 (N + 1)) := rfl

end R_208

/-! ### `R_208` is not coherent -/

/-! Both sides, as DART records them (`has_on_left = has_on_right = false`).  `R_208` is
commutative, so the right-hand reading transports from the left-hand one. -/

open R_208 in
/-- `PROP_000087` for `RING_000208`, **left**. -/
@[dart_ring_property]
theorem not_P_87_left_R_208 : ¬ P_87.left R_208 := by
  classical
  intro hcoh
  obtain ⟨m, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (fg_leftAnnihilator_singleton_of_coherent (R := R_208) hcoh u208)
  have hG' : Ideal.span (Set.range G) = leftAnnihilator ({u208} : Set R_208) := hG
  refine span_ne_ann_x208_of_lt (m := m) (n := m + 1) (Nat.lt_succ_self m)
    (fun k => G k m) ?_
  have h1 : PiIdeal.proj (leftAnnihilator ({u208} : Set R_208)) m
      = leftAnnihilator ({u208 m} : Set (Factor208 (m + 1))) := by
    rw [PiIdeal.proj_leftAnnihilator, PiIdeal.projSet, Set.image_singleton]
  rw [← hG', u208_apply] at h1
  rw [← h1, PiIdeal.proj, Ideal.map_span, ← Set.range_comp]
  rfl

/-- `PROP_000087` for `RING_000208`, **right**. -/
@[dart_ring_property]
theorem not_P_87_right_R_208 : ¬ P_87.right R_208 :=
  fun h => DartLean.not_P_87_left_R_208
    ((RingProperty.left_iff_right_of_isMulCommutative (P := P_87)
      (⟨⟨mul_comm⟩⟩ : IsMulCommutative R_208)).mpr h)

end DartLean
