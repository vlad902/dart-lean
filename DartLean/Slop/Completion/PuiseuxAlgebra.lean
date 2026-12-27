module

public import DartLean.Slop.Completion.DerivativeKrull
public import Mathlib.Algebra.MonoidAlgebra.Ideal
public import Mathlib.Data.NNRat.Floor

@[expose] public section

/-! # The Puiseux monoid algebra `ℚ[x_k^{ℚ≥0} : k ∈ ℕ]`

`A = ℚ[Γ]` with `Γ = ℕ →₀ ℚ≥0` is the monoid algebra of Puiseux monomials in countably many
variables `x₀, x₁, …`.  Its *origin ideal* `𝔪₀` (coefficient at the exponent `0` vanishes) is
maximal and idempotent (`x^γ = x^{γ/2} · x^{γ/2}`).

Every finite set of elements lives in the image of a polynomial ring `ℚ[u₀, u₁, …]` under
`uₖ ↦ xₖ^{1/D}` for a common denominator `D` (`clearDen`); this lets polynomial arguments
(`DerivativeKrull`) be applied to `A`. -/

namespace DartLean

namespace PuiseuxAlgebra

open MvPolynomial

/-- The exponent monoid `ℕ →₀ ℚ≥0`. -/
abbrev Γ : Type := ℕ →₀ ℚ≥0

/-- The Puiseux monoid algebra `ℚ[x_k^{ℚ≥0} : k ∈ ℕ]`. -/
abbrev A : Type := AddMonoidAlgebra ℚ Γ

/-- The character of `Γ` detecting the zero exponent. -/
noncomputable def χ : Multiplicative Γ →* ℚ where
  toFun γ := if γ.toAdd = 0 then 1 else 0
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a.toAdd = 0 <;> by_cases hb : b.toAdd = 0 <;> simp [ha, hb]

/-- Evaluation at the origin: the coefficient of `x⁰`. -/
noncomputable def ε : A →+* ℚ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℚ) χ (fun _ _ => Commute.all _ _)

theorem ε_single (γ : Γ) (c : ℚ) :
    ε (AddMonoidAlgebra.single γ c) = if γ = 0 then c else 0 := by
  simp [ε, AddMonoidAlgebra.liftNCRingHom_single, χ, eq_comm]

theorem ε_apply (f : A) : ε f = f.coeff 0 := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, AddMonoidAlgebra.coeff_add, add_apply]
  | single γ c =>
    rw [ε_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [eq_comm]

theorem ε_surjective : Function.Surjective ε := fun c =>
  ⟨AddMonoidAlgebra.single 0 c, by simp [ε_single]⟩

/-- The origin ideal of `A`. -/
noncomputable def 𝔪₀ : Ideal A := RingHom.ker ε

instance 𝔪₀_isMaximal : 𝔪₀.IsMaximal := RingHom.ker_isMaximal_of_surjective ε ε_surjective

theorem mem_𝔪₀ {f : A} : f ∈ 𝔪₀ ↔ f.coeff 0 = 0 := by
  rw [𝔪₀, RingHom.mem_ker, ε_apply]

/-- Halving an exponent. -/
noncomputable def half (γ : Γ) : Γ := Finsupp.mapRange (· / 2) (by simp) γ

theorem half_add_half (γ : Γ) : half γ + half γ = γ := by
  ext k; simp [half, add_halves]

theorem half_ne_zero {γ : Γ} (h : γ ≠ 0) : half γ ≠ 0 := by
  intro h'; exact h (by rw [← half_add_half γ, h', add_zero])

theorem single_mem_𝔪₀ {γ : Γ} (h : γ ≠ 0) (c : ℚ) : AddMonoidAlgebra.single γ c ∈ 𝔪₀ := by
  rw [mem_𝔪₀, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [h, eq_comm]

/-- **The origin ideal is idempotent**: `x^γ = x^{γ/2} x^{γ/2}`. -/
theorem 𝔪₀_le_sq : 𝔪₀ ≤ 𝔪₀ ^ 2 := by
  intro f hf
  have hspan : f ∈ Ideal.span (AddMonoidAlgebra.of' ℚ Γ '' {γ | γ ≠ 0}) := by
    refine AddMonoidAlgebra.mem_ideal_span_of'_image.mpr fun m hm => ⟨m, ?_, 0, by simp⟩
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hm) (mem_𝔪₀.mp hf)
  refine (Ideal.span_le.mpr ?_) hspan
  rintro _ ⟨γ, hγ, rfl⟩
  have : AddMonoidAlgebra.of' ℚ Γ γ =
      AddMonoidAlgebra.single (half γ) 1 * AddMonoidAlgebra.single (half γ) 1 := by
    rw [AddMonoidAlgebra.single_mul_single, half_add_half, mul_one]; rfl
  rw [SetLike.mem_coe, this, pow_two]
  exact Ideal.mul_mem_mul (single_mem_𝔪₀ (half_ne_zero hγ) 1) (single_mem_𝔪₀ (half_ne_zero hγ) 1)


/-! ### Clearing denominators: `ℚ[u₀, u₁, …] → A`, `uₖ ↦ xₖ^{1/D}` -/

section ClearDen

/-- `n ↦ n / D`. -/
noncomputable def divD (D : ℕ) : ℕ →+ ℚ≥0 :=
  (AddMonoidHom.mulRight ((D : ℚ≥0)⁻¹)).comp (Nat.castAddMonoidHom ℚ≥0)

/-- Rescaling of exponents by `1 / D`. -/
noncomputable def φ (D : ℕ) : (ℕ →₀ ℕ) →+ Γ := Finsupp.mapRange.addMonoidHom (divD D)

theorem φ_apply (D : ℕ) (β : ℕ →₀ ℕ) (k : ℕ) : φ D β k = (β k : ℚ≥0) / D := by
  simp [φ, divD, div_eq_mul_inv]

theorem φ_injective {D : ℕ} (hD : 0 < D) : Function.Injective (φ D) := by
  intro β β' h
  ext k
  have := congrArg (· k) h
  simp only [φ_apply] at this
  have hD' : (D : ℚ≥0) ≠ 0 := by exact_mod_cast hD.ne'
  exact_mod_cast (div_left_inj₀ hD').mp this

/-- The ring map `ℚ[u₀, u₁, …] → A`, `uₖ ↦ xₖ^{1/D}`. -/
noncomputable def ι (D : ℕ) : MvPolynomial ℕ ℚ →+* A :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (φ D)

theorem ι_monomial (D : ℕ) (β : ℕ →₀ ℕ) (c : ℚ) :
    ι D (monomial β c) = AddMonoidAlgebra.single (φ D β) c := by
  rw [← single_eq_monomial]
  simp [ι]

theorem ι_injective {D : ℕ} (hD : 0 < D) : Function.Injective (ι D) :=
  AddMonoidAlgebra.mapDomain_injective (φ_injective hD)

theorem ι_X_pow (D : ℕ) (hD : 0 < D) (k c : ℕ) :
    ι D (X k ^ (c * D)) = AddMonoidAlgebra.single (Finsupp.single k (c : ℚ≥0)) 1 := by
  rw [X_pow_eq_monomial, ι_monomial]
  congr 1
  ext j
  rw [φ_apply]
  by_cases h : j = k
  · subst h
    have hD' : (D : ℚ≥0) ≠ 0 := by exact_mod_cast hD.ne'
    simp [hD']
  · simp [Ne.symm h]

theorem ε_ι (D : ℕ) (hD : 0 < D) (p : MvPolynomial ℕ ℚ) : ε (ι D p) = constantCoeff p := by
  have : ε.comp (ι D) = constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, constantCoeff_C]
      rw [← monomial_zero', ι_monomial, ε_single, map_zero]
      simp
    · intro k
      simp only [RingHom.comp_apply, constantCoeff_X]
      rw [show (X k : MvPolynomial ℕ ℚ) = monomial (Finsupp.single k 1) 1 from rfl, ι_monomial,
        ε_single, ite_eq_right_iff]
      intro h
      have hD' : (D : ℚ≥0) ≠ 0 := by exact_mod_cast hD.ne'
      have := congrArg (· k) h
      simp [φ_apply, hD'] at this
  exact congrArg (· p) this

/-- Every element whose exponents all lie in `(1/D)ℕ` comes from `ℚ[u]`. -/
theorem exists_ι_eq {D : ℕ} (hD : 0 < D) (f : A)
    (hf : ∀ γ ∈ (AddMonoidAlgebra.coeff f).support, ∀ k, ∃ n : ℕ, γ k * D = n) :
    ∃ p, ι D p = f := by
  classical
  have hD' : (D : ℚ≥0) ≠ 0 := by exact_mod_cast hD.ne'
  have hpre : ∀ γ ∈ (AddMonoidAlgebra.coeff f).support, ∃ β, φ D β = γ := by
    intro γ hγ
    refine ⟨Finsupp.mapRange (fun q : ℚ≥0 => ⌊q * D⌋₊) (by simp) γ, ?_⟩
    ext k
    obtain ⟨n, hn⟩ := hf γ hγ k
    rw [φ_apply, Finsupp.mapRange_apply, hn, Nat.floor_natCast, ← hn, mul_div_cancel_right₀ _ hD']
  choose β hβ using hpre
  refine ⟨∑ γ ∈ (AddMonoidAlgebra.coeff f).support.attach,
    monomial (β γ.val γ.property) (AddMonoidAlgebra.coeff f γ.val), ?_⟩
  rw [map_sum]
  simp_rw [ι_monomial, hβ]
  conv_rhs => rw [← AddMonoidAlgebra.ofCoeff_coeff f, ← Finsupp.sum_single (AddMonoidAlgebra.coeff f)]
  rw [Finsupp.sum, AddMonoidAlgebra.ofCoeff_sum,
    Finset.sum_attach _ (fun i => AddMonoidAlgebra.single i (AddMonoidAlgebra.coeff f i))]
  rfl

/-- A common denominator for finitely many elements of `A`. -/
theorem exists_common_den (s : Finset A) :
    ∃ D : ℕ, 0 < D ∧ ∀ f ∈ s, ∀ γ ∈ (AddMonoidAlgebra.coeff f).support, ∀ k, ∃ n : ℕ,
      γ k * D = n := by
  classical
  refine ⟨∏ f ∈ s, ∏ γ ∈ (AddMonoidAlgebra.coeff f).support, ∏ k ∈ γ.support, (γ k).den,
    Finset.prod_pos fun f _ => Finset.prod_pos fun γ _ => Finset.prod_pos fun k _ =>
      (γ k).den_pos, ?_⟩
  intro f hf γ hγ k
  by_cases hk : k ∈ γ.support
  · have hdvd : (γ k).den ∣ ∏ f ∈ s, ∏ γ ∈ (AddMonoidAlgebra.coeff f).support,
        ∏ k ∈ γ.support, (γ k).den :=
      (Finset.dvd_prod_of_mem (fun k => (γ k).den) hk).trans
        ((Finset.dvd_prod_of_mem (fun γ : Γ => ∏ k ∈ γ.support, (γ k).den) hγ).trans
        (Finset.dvd_prod_of_mem (fun f : A => ∏ γ ∈ (AddMonoidAlgebra.coeff f).support,
          ∏ k ∈ γ.support, (γ k).den) hf))
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨(γ k).num * t, ?_⟩
    rw [ht, Nat.cast_mul, ← mul_assoc, NNRat.mul_den_eq_num, Nat.cast_mul]
  · exact ⟨0, by rw [Finsupp.notMem_support_iff.mp hk, zero_mul, Nat.cast_zero]⟩

end ClearDen

/-! ### The monomial filtration and the ideal `I₀ = (x₀, x₁, …)` -/

section Filtration

/-- Exponents dominating an integral exponent of total degree at least `m`. -/
def U (m : ℕ) : Set Γ := {γ | ∃ α : ℕ →₀ ℕ, m ≤ α.degree ∧ ∀ k, (α k : ℚ≥0) ≤ γ k}

/-- The monomial ideal spanned by the exponents in `U m`. -/
noncomputable def W (m : ℕ) : Ideal A := Ideal.span (AddMonoidAlgebra.of' ℚ Γ '' U m)

/-- The variable `xₖ`. -/
noncomputable def x (k : ℕ) : A := AddMonoidAlgebra.single (Finsupp.single k 1) 1

/-- The ideal `(x₀, x₁, …)` of `A`. -/
noncomputable def I₀ : Ideal A := Ideal.span (Set.range x)

theorem W_mul (a b : ℕ) : W a * W b ≤ W (a + b) := by
  rw [W, W, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, ⟨γ, ⟨α, hα, hαγ⟩, rfl⟩, _, ⟨γ', ⟨α', hα', hαγ'⟩, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨γ + γ', ⟨α + α', ?_, fun k => ?_⟩, ?_⟩
  · rw [map_add]; omega
  · simp only [add_apply, Nat.cast_add]; exact add_le_add (hαγ k) (hαγ' k)
  · simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

theorem W_zero : W 0 = ⊤ := by
  rw [eq_top_iff, ← Ideal.span_singleton_one, Ideal.span_le, Set.singleton_subset_iff]
  refine Ideal.subset_span ⟨0, ⟨0, le_rfl, fun k => by simp⟩, ?_⟩
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]

theorem I₀_le_W_one : I₀ ≤ W 1 := by
  rw [I₀, Ideal.span_le]
  rintro _ ⟨k, rfl⟩
  refine Ideal.subset_span ⟨Finsupp.single k 1, ⟨Finsupp.single k 1, by simp, fun j => ?_⟩, rfl⟩
  by_cases h : j = k
  · subst h; simp
  · simp [Ne.symm h]

theorem I₀_pow_le (m : ℕ) : I₀ ^ m ≤ W m := by
  induction m with
  | zero => rw [W_zero]; exact le_top
  | succ m ih => rw [pow_succ]; exact (Ideal.mul_mono ih I₀_le_W_one).trans (W_mul m 1)

theorem x_mem_𝔪₀ (k : ℕ) : x k ∈ 𝔪₀ :=
  single_mem_𝔪₀ (Finsupp.single_ne_zero.mpr one_ne_zero) 1

theorem I₀_le_𝔪₀ : I₀ ≤ 𝔪₀ := Ideal.span_le.mpr fun _ ⟨k, hk⟩ => hk ▸ x_mem_𝔪₀ k

/-- Pulling the monomial filtration back along `ι D` gives powers of the ideal of variables. -/
theorem mem_pow_of_ι_mem_W {D : ℕ} (hD : 0 < D) {p : MvPolynomial ℕ ℚ} {m : ℕ}
    (h : ι D p ∈ W m) : p ∈ idealOfVars ℕ ℚ ^ (D * m) := by
  classical
  refine (mem_pow_idealOfVars_iff (D * m) p).mpr fun β hβ => ?_
  have hsupp : φ D β ∈ (AddMonoidAlgebra.coeff (ι D p)).support := by
    change φ D β ∈ (Finsupp.mapDomain (φ D) (AddMonoidAlgebra.coeff p)).support
    rw [Finsupp.mapDomain_support_of_injective (φ_injective hD)]
    exact Finset.mem_image_of_mem _ hβ
  obtain ⟨γ', ⟨α, hα, hαγ⟩, d, hd⟩ := AddMonoidAlgebra.mem_ideal_span_of'_image.mp h _ hsupp
  have hle : D • α ≤ β := by
    intro k
    have h1 : (α k : ℚ≥0) ≤ β k / D := by
      rw [← φ_apply, hd, add_apply]; exact (hαγ k).trans le_add_self
    have hD' : (0 : ℚ≥0) < D := by exact_mod_cast hD
    rw [le_div_iff₀ hD'] at h1
    simp only [smul_apply, smul_eq_mul]
    exact_mod_cast (by rw [mul_comm]; exact_mod_cast h1 : ((D * α k : ℕ) : ℚ≥0) ≤ β k)
  calc D * m ≤ D * α.degree := Nat.mul_le_mul_left D hα
    _ = (D • α).degree := by rw [map_nsmul, smul_eq_mul]
    _ ≤ β.degree := Finsupp.degree_mono hle

end Filtration

/-! ### The obstruction in `A` -/

section Obstruction

/-- An element of `(span s)²` is `∑_{a,b ∈ s} c_{ab} a b`. -/
theorem exists_of_mem_span_sq {B : Type*} [CommRing B] (s : Finset B) {q : B}
    (hq : q ∈ Ideal.span (s : Set B) ^ 2) :
    ∃ c : B → B → B, q = ∑ a ∈ s, ∑ b ∈ s, c a b * a * b := by
  classical
  rw [pow_two] at hq
  refine Submodule.mul_induction_on hq (fun y hy z hz => ?_) (fun y z ⟨c, hc⟩ ⟨c', hc'⟩ => ?_)
  · obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.mp hy
    obtain ⟨g, -, rfl⟩ := Submodule.mem_span_finset.mp hz
    refine ⟨fun a b => f a * g b, ?_⟩
    simp only [smul_eq_mul, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · exact ⟨c + c', by simp only [hc, hc', Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩

/-- The partial sums `Yₘ = ∑_{k<m} xₖ^{k+1}` of the de Smit–Lenstra element. -/
noncomputable def Y (m : ℕ) : A :=
  ∑ k ∈ Finset.range m, AddMonoidAlgebra.single (Finsupp.single k ((k + 1 : ℕ) : ℚ≥0)) 1

/-- The projection `ℚ[u₀, u₁, …] → ℚ[X₀, …, X_{n-1}]` killing `uₖ` for `k ≥ n`. -/
noncomputable def proj (n : ℕ) : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  aeval fun k => if h : k < n then X ⟨k, h⟩ else 0

theorem constantCoeff_proj (n : ℕ) (f : MvPolynomial ℕ ℚ) :
    constantCoeff (proj n f) = constantCoeff f := by
  have : (constantCoeff : MvPolynomial (Fin n) ℚ →+* ℚ).comp (proj n).toRingHom =
      constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [proj]
    · intro k; simp only [proj, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_X, constantCoeff_X]
      split_ifs <;> simp
  exact congrArg (· f) this

theorem proj_mem_pow (n K : ℕ) {f : MvPolynomial ℕ ℚ} (hf : f ∈ idealOfVars ℕ ℚ ^ K) :
    proj n f ∈ idealOfVars (Fin n) ℚ ^ K := by
  have hle : (idealOfVars ℕ ℚ).map (proj n).toRingHom ≤ idealOfVars (Fin n) ℚ := by
    rw [idealOfVars, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    simp only [proj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    split_ifs
    · exact Ideal.subset_span ⟨_, rfl⟩
    · exact Ideal.zero_mem _
  have := Ideal.mem_map_of_mem (proj n).toRingHom hf
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle K this

/-- **The obstruction in `A`.**  If `w ∉ 𝔪₀`, `G₀ ⊆ 𝔪₀` is finite and `m ≥ (|G₀| + 1)² + 2`,
then `w · Yₘ ∉ (G₀)² + I₀^m`. -/
theorem not_mul_Y_mem (G₀ : Finset A) (hG₀ : ∀ g ∈ G₀, g ∈ 𝔪₀) (w : A) (hw : w ∉ 𝔪₀)
    (m : ℕ) (hm : (G₀.card + 1) * (G₀.card + 1) + 2 ≤ m)
    (hmem : w * Y m ∈ Ideal.span (G₀ : Set A) ^ 2 ⊔ I₀ ^ m) : False := by
  classical
  set n := G₀.card + 1 with hn
  obtain ⟨q, hq, h, hh, hqh⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨c, rfl⟩ := exists_of_mem_span_sq G₀ hq
  set s : Finset A := {w} ∪ G₀ ∪ (G₀ ×ˢ G₀).image (fun p => c p.1 p.2) with hs
  obtain ⟨D, hD, hden⟩ := exists_common_den s
  have pre : ∀ f ∈ s, ∃ p, ι D p = f := fun f hf => exists_ι_eq hD f (hden f hf)
  let pre' : A → MvPolynomial ℕ ℚ := fun f => if hf : f ∈ s then (pre f hf).choose else 0
  have hpre' : ∀ f ∈ s, ι D (pre' f) = f := fun f hf => by
    simp only [pre', hf, ↓reduceDIte]; exact (pre f hf).choose_spec
  have hws : w ∈ s := by simp [hs]
  have hGs : ∀ a ∈ G₀, a ∈ s := fun a ha => by simp [hs, ha]
  have hcs : ∀ a ∈ G₀, ∀ b ∈ G₀, c a b ∈ s := fun a ha b hb => by
    simp only [hs, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    exact Or.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  let Y' : MvPolynomial ℕ ℚ := ∑ k ∈ Finset.range m, X k ^ ((k + 1) * D)
  have hY' : ι D Y' = Y m := by
    simp only [Y', map_sum, map_pow, Y]
    exact Finset.sum_congr rfl fun k _ => by rw [← map_pow, ι_X_pow D hD]
  let Q' : MvPolynomial ℕ ℚ := ∑ a ∈ G₀, ∑ b ∈ G₀, pre' (c a b) * pre' a * pre' b
  have hQ' : ι D Q' = ∑ a ∈ G₀, ∑ b ∈ G₀, c a b * a * b := by
    simp only [Q', map_sum, map_mul]
    exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
      rw [hpre' _ (hcs a ha b hb), hpre' _ (hGs a ha), hpre' _ (hGs b hb)]
  let h' : MvPolynomial ℕ ℚ := pre' w * Y' - Q'
  have hh' : ι D h' = h := by
    simp only [h', map_sub, map_mul, hY', hQ', hpre' w hws, ← hqh, add_sub_cancel_left]
  have hh'mem : h' ∈ idealOfVars ℕ ℚ ^ (D * m) :=
    mem_pow_of_ι_mem_W hD (hh' ▸ I₀_pow_le m hh)
  -- project to `n` variables
  set G'' : Finset (MvPolynomial (Fin n) ℚ) := G₀.image fun a => proj n (pre' a) with hG''
  have hcoeff : ∀ f ∈ s, constantCoeff (proj n (pre' f)) = ε f := fun f hf => by
    rw [constantCoeff_proj, ← ε_ι D hD, hpre' f hf]
  have hprojY : proj n Y' = ∑ i : Fin n, X i ^ (((i : ℕ) + 1) * D) := by
    simp only [Y', map_sum, map_pow, proj, aeval_X]
    have hnm : n ≤ m := by nlinarith
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr hnm), ← Fin.sum_univ_eq_sum_range]
    · exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    · intro k _ hk
      rw [Finset.mem_range, not_lt] at hk
      simp only [show ¬ k < n by omega, ↓reduceDIte]
      exact zero_pow (by positivity)
  have hmain : proj n (pre' w) * ∑ i : Fin n, X i ^ (((i : ℕ) + 1) * D) ∈
      Ideal.span (G'' : Set (MvPolynomial (Fin n) ℚ)) ^ 2 ⊔ idealOfVars (Fin n) ℚ ^ (D * m) := by
    have heq : proj n (pre' w) * ∑ i : Fin n, X i ^ (((i : ℕ) + 1) * D) =
        proj n Q' + proj n h' := by
      rw [← hprojY, ← map_mul, ← map_add]; congr 1; simp only [h']; ring
    rw [heq]
    refine Submodule.add_mem_sup ?_ (proj_mem_pow n _ hh'mem)
    simp only [Q', map_sum, map_mul]
    refine Ideal.sum_mem _ fun a ha => Ideal.sum_mem _ fun b hb => ?_
    rw [mul_assoc, pow_two]
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ?_ ?_) <;>
      exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ‹_›))
  refine DerivativeKrull.not_mul_sum_pow_mem G'' ?_ ?_ (proj n (pre' w)) ?_
    (fun i => ((i : ℕ) + 1) * D) (fun i => Nat.mul_pos (Nat.succ_pos _) hD) (D * m) ?_ hmain
  · intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
    rw [hcoeff a (hGs a ha)]
    exact hG₀ a ha
  · exact (Finset.card_image_le).trans_lt (by omega)
  · rw [hcoeff w hws]; exact hw
  · have hsum : ∑ i : Fin n, ((i : ℕ) + 1) * D ≤ ∑ _i : Fin n, n * D :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right D (by omega)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    nlinarith

end Obstruction

end PuiseuxAlgebra

end DartLean
