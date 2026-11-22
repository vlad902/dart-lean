module

public import DartLean.Slop.Localization.GaussianLocalization

@[expose] public section

namespace DartLean

namespace GaussApprox

open Complex

/-! # Approximation and Bézout arithmetic for `V₁ = ℤ[i]_(2−i)` and `V = V₁ ∩ V₂`

Two facts about `RING_000154`'s coefficient rings are needed to describe its ideal lattice, and
both are pure Gaussian-integer arithmetic:

* **Density.**  `ℤ[i]` is dense in `V₁` for the `(2−i)`-adic topology, so
  `V = V₁ ∩ V₂` is dense too: whenever `y/x ∈ V₁` there is a Gaussian integer `δ` with
  `δx − y ∈ V₁` (`exists_gaussInt_mul_sub_mem_V₁`).  This is what makes the `V`-submodule lattice
  of `ℚ(i)/V₁` a **chain** — a `V`-submodule is automatically a `V₁`-submodule.
* **Bézout.**  Every nonzero element of `V` is a unit of `V` times a Gaussian integer
  (`exists_gaussInt_assoc`), because a fraction in lowest terms lying in `V₁ ∩ V₂` has a
  denominator prime to both `2−i` and `2+i`, hence invertible in `V`.  So `V` is Bézout, with
  `gcd` computed in `ℤ[i]` (`Vcap_bezout`).
-/

/-- `2 − i`, as a complex number. -/
abbrev piC : ℂ := ((piGauss : GaussianInt) : ℂ)

theorem gaussInt_mem_Vcap (a : GaussianInt) : (a : ℂ) ∈ Vcap :=
  ⟨gaussInt_mem_gaussLoc _ a, gaussInt_mem_gaussLoc _ a⟩

theorem ne_zero_of_not_dvd {p b : GaussianInt} (hp : ¬ p ∣ b) : (b : ℂ) ≠ 0 := fun h =>
  hp (GaussianInt.toComplex_eq_zero.mp h ▸ dvd_zero p)

theorem inv_mem_gaussLoc {p : GaussianInt} (hp : Prime p) {b : GaussianInt} (hb : ¬ p ∣ b) :
    ((b : ℂ))⁻¹ ∈ gaussLoc p hp :=
  mem_gaussLoc.mpr ⟨1, b, hb, by
    rw [GaussianInt.toComplex_one, inv_mul_cancel₀ (ne_zero_of_not_dvd hb)]⟩

/-- Every nonzero Gaussian integer is `p^k · c` with `p ∤ c`. -/
theorem exists_pow_factor {p : GaussianInt} (hp : Prime p) {b : GaussianInt} (hb : b ≠ 0) :
    ∃ (k : ℕ) (c : GaussianInt), ¬ p ∣ c ∧ b = p ^ k * c :=
  WfDvdMonoid.max_power_factor hb hp.irreducible

/-- Every element of `ℚ(i)` lands in `V₁` after multiplying by a power of `2 − i`. -/
theorem exists_pow_mul_mem_V₁ {x : ℂ} (hx : x ∈ GaussRat) : ∃ n : ℕ, piC ^ n * x ∈ V₁ := by
  obtain ⟨a, b, hb, hxb⟩ := hx
  obtain ⟨k, c, hc, rfl⟩ := exists_pow_factor prime_piGauss hb
  refine ⟨k, mem_gaussLoc.mpr ⟨a, c, hc, ?_⟩⟩
  have hcast : ((piGauss ^ k * c : GaussianInt) : ℂ) = piC ^ k * (c : ℂ) := by
    rw [GaussianInt.toComplex_mul, map_pow]
  rw [hcast] at hxb
  rw [mul_comm (piC ^ k) x, mul_assoc, ← hxb]

/-- **`ℤ[i]` is `(2−i)`-adically dense in `V₁`.** -/
theorem exists_gaussInt_approx {u : ℂ} (hu : u ∈ V₁) (n : ℕ) :
    ∃ (δ : GaussianInt) (t : ℂ), t ∈ V₁ ∧ u - (δ : ℂ) = piC ^ n * t := by
  have hu' := hu
  obtain ⟨p, q, hq, hup⟩ := hu'
  obtain ⟨e, f, hef⟩ :=
    ((prime_piGauss.coprime_iff_not_dvd.mpr hq).symm.pow_right (n := n) : IsCoprime q (piGauss ^ n))
  refine ⟨p * e, u * (f : ℂ), Subring.mul_mem _ hu (gaussInt_mem_gaussLoc _ f), ?_⟩
  have hcast : ((p * e : GaussianInt) : ℂ) = (p : ℂ) * (e : ℂ) := GaussianInt.toComplex_mul _ _
  have hef' : (e : ℂ) * (q : ℂ) + (f : ℂ) * piC ^ n = 1 := by
    have := congrArg (fun z : GaussianInt => (z : ℂ)) hef
    simpa [GaussianInt.toComplex_add, GaussianInt.toComplex_mul, map_pow] using this
  rw [hcast]
  linear_combination (e : ℂ) * hup - u * hef'

/-- **Density, in the form used for the ideal lattice**: if `y/x ∈ V₁` then some Gaussian-integer
multiple of `x` agrees with `y` modulo `V₁`. -/
theorem exists_gaussInt_mul_sub_mem_V₁ {x y : ℂ} (hx : x ∈ GaussRat) (hx0 : x ≠ 0)
    (h : y * x⁻¹ ∈ V₁) : ∃ δ : GaussianInt, (δ : ℂ) * x - y ∈ V₁ := by
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_V₁ hx
  obtain ⟨δ, t, ht, hδ⟩ := exists_gaussInt_approx h n
  refine ⟨δ, ?_⟩
  have hy : y = (y * x⁻¹) * x := by field_simp
  have hkey : (δ : ℂ) * x - y = -(t * (piC ^ n * x)) := by
    rw [hy]
    linear_combination (-x) * hδ
  rw [hkey]
  exact Subring.neg_mem _ (Subring.mul_mem _ ht hn)

/-! ### `V = V₁ ∩ V₂` is Bézout -/

/-- Every element of `V` is a Gaussian integer divided by a **unit of `V`**. -/
theorem exists_gaussInt_assoc {z : ℂ} (hz : z ∈ Vcap) :
    ∃ a b : GaussianInt, ¬ piGauss ∣ b ∧ ¬ piGaussBar ∣ b ∧ z * (b : ℂ) = (a : ℂ) := by
  obtain ⟨a₁, b₁, hb₁, hz₁⟩ := hz.1
  obtain ⟨a₂, b₂, hb₂, hz₂⟩ := hz.2
  have hb₁0 : b₁ ≠ 0 := fun h => hb₁ (h ▸ dvd_zero _)
  obtain ⟨k, c, hc, hb₁eq⟩ := exists_pow_factor prime_piGaussBar hb₁0
  have hcpi : ¬ piGauss ∣ c := fun hd => hb₁ (hb₁eq ▸ hd.mul_left _)
  -- `π̄ᵏ ∣ a₁`, because `a₁ b₂ = a₂ b₁ = a₂ π̄ᵏ c` and `π̄ ∤ b₂`
  have hcross : a₁ * b₂ = a₂ * b₁ := by
    apply GaussianInt.toComplex_injective
    rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_mul, ← hz₁, ← hz₂]
    ring
  have hdvd : piGaussBar ^ k ∣ a₁ * b₂ := by
    rw [hcross, hb₁eq]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right dvd_rfl c) a₂
  obtain ⟨a', ha'⟩ : piGaussBar ^ k ∣ a₁ :=
    prime_piGaussBar.pow_dvd_of_dvd_mul_right k hb₂ hdvd
  refine ⟨a', c, hcpi, hc, ?_⟩
  have hbar0 : ((piGaussBar : GaussianInt) : ℂ) ≠ 0 := by
    intro h
    exact absurd (GaussianInt.toComplex_eq_zero.mp h) (by decide)
  have hpow0 : ((piGaussBar : GaussianInt) : ℂ) ^ k ≠ 0 := pow_ne_zero _ hbar0
  have hz₁' : z * (((piGaussBar : GaussianInt) : ℂ) ^ k * (c : ℂ))
      = ((piGaussBar : GaussianInt) : ℂ) ^ k * (a' : ℂ) := by
    rw [← map_pow, ← GaussianInt.toComplex_mul, ← GaussianInt.toComplex_mul, ← hb₁eq, ← ha', hz₁]
  refine mul_left_cancel₀ hpow0 ?_
  calc ((piGaussBar : GaussianInt) : ℂ) ^ k * (z * (c : ℂ))
      = z * (((piGaussBar : GaussianInt) : ℂ) ^ k * (c : ℂ)) := by ring
    _ = ((piGaussBar : GaussianInt) : ℂ) ^ k * (a' : ℂ) := hz₁'

/-- **Bézout for `V`, elementwise**: `gcd` computed in `ℤ[i]` works, because every element of `V`
is a Gaussian integer times a unit of `V`. -/
theorem Vcap_bezout (α β : ↥Vcap) :
    ∃ γ u v s t : ↥Vcap, γ = u * α + v * β ∧ α = s * γ ∧ β = t * γ := by
  obtain ⟨a, b, hb1, hb2, hab⟩ := exists_gaussInt_assoc α.property
  obtain ⟨a', b', hb1', hb2', hab'⟩ := exists_gaussInt_assoc β.property
  have hbinv : ((b : ℂ))⁻¹ ∈ Vcap :=
    ⟨inv_mem_gaussLoc prime_piGauss hb1, inv_mem_gaussLoc prime_piGaussBar hb2⟩
  have hbinv' : ((b' : ℂ))⁻¹ ∈ Vcap :=
    ⟨inv_mem_gaussLoc prime_piGauss hb1', inv_mem_gaussLoc prime_piGaussBar hb2'⟩
  have hb0 : ((b : ℂ)) ≠ 0 := ne_zero_of_not_dvd hb1
  have hb0' : ((b' : ℂ)) ≠ 0 := ne_zero_of_not_dvd hb1'
  classical
  set g : GaussianInt := EuclideanDomain.gcd a a' with hg
  obtain ⟨qa, hqa⟩ : g ∣ a := EuclideanDomain.gcd_dvd_left a a'
  obtain ⟨qb, hqb⟩ : g ∣ a' := EuclideanDomain.gcd_dvd_right a a'
  have hbez : (g : ℂ) = (a : ℂ) * (EuclideanDomain.gcdA a a' : GaussianInt)
      + (a' : ℂ) * (EuclideanDomain.gcdB a a' : GaussianInt) := by
    have := congrArg (fun z : GaussianInt => (z : ℂ)) (EuclideanDomain.gcd_eq_gcd_ab a a')
    simpa [GaussianInt.toComplex_add, GaussianInt.toComplex_mul] using this
  refine ⟨⟨(g : ℂ), gaussInt_mem_Vcap g⟩,
    ⟨(b : ℂ) * (EuclideanDomain.gcdA a a' : GaussianInt),
      Subring.mul_mem _ (gaussInt_mem_Vcap b) (gaussInt_mem_Vcap _)⟩,
    ⟨(b' : ℂ) * (EuclideanDomain.gcdB a a' : GaussianInt),
      Subring.mul_mem _ (gaussInt_mem_Vcap b') (gaussInt_mem_Vcap _)⟩,
    ⟨(qa : ℂ) * ((b : ℂ))⁻¹, Subring.mul_mem _ (gaussInt_mem_Vcap qa) hbinv⟩,
    ⟨(qb : ℂ) * ((b' : ℂ))⁻¹, Subring.mul_mem _ (gaussInt_mem_Vcap qb) hbinv'⟩, ?_, ?_, ?_⟩
  · refine Subtype.ext ?_
    change (g : ℂ) = _
    rw [hbez]
    push_cast
    linear_combination (EuclideanDomain.gcdA a a' : GaussianInt) * hab.symm
      + (EuclideanDomain.gcdB a a' : GaussianInt) * hab'.symm
  · refine Subtype.ext ?_
    change (α : ℂ) = ((qa : ℂ) * ((b : ℂ))⁻¹) * (g : ℂ)
    have hacast : (a : ℂ) = (g : ℂ) * (qa : ℂ) := by
      rw [← GaussianInt.toComplex_mul, ← hqa]
    rw [show ((qa : ℂ) * ((b : ℂ))⁻¹) * (g : ℂ) = ((g : ℂ) * (qa : ℂ)) * ((b : ℂ))⁻¹ by ring,
      ← hacast, ← hab, mul_inv_cancel_right₀ hb0]
  · refine Subtype.ext ?_
    change (β : ℂ) = ((qb : ℂ) * ((b' : ℂ))⁻¹) * (g : ℂ)
    have hacast : (a' : ℂ) = (g : ℂ) * (qb : ℂ) := by
      rw [← GaussianInt.toComplex_mul, ← hqb]
    rw [show ((qb : ℂ) * ((b' : ℂ))⁻¹) * (g : ℂ) = ((g : ℂ) * (qb : ℂ)) * ((b' : ℂ))⁻¹ by ring,
      ← hacast, ← hab', mul_inv_cancel_right₀ hb0']

/-- **`V = V₁ ∩ V₂` is a Bézout ring.** -/
instance isBezout_Vcap : IsBezout ↥Vcap := by
  classical
  refine ⟨fun I hI => ?_⟩
  obtain ⟨S, hS⟩ := hI
  suffices h : ∀ T : Finset ↥Vcap, ∃ g : ↥Vcap, Ideal.span (T : Set ↥Vcap) = Ideal.span {g} by
    obtain ⟨g, hg⟩ := h S
    exact ⟨⟨g, by rw [← hS]; exact hg⟩⟩
  intro T
  induction T using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a T _ ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨γ, u, v, s, t, hγ, hs, ht⟩ := Vcap_bezout a g
      refine ⟨γ, ?_⟩
      rw [Finset.coe_insert, Ideal.span_insert, hg]
      refine le_antisymm (sup_le ?_ ?_) ?_
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mem_span_singleton'.mpr ⟨s, hs.symm⟩
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mem_span_singleton'.mpr ⟨t, ht.symm⟩
      · rw [Ideal.span_le, Set.singleton_subset_iff, hγ]
        exact Submodule.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)))
          (Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)))

/-- `ℤ[i] →+* V`. -/
def gaussIntToVcap : GaussianInt →+* ↥Vcap where
  toFun c := ⟨(c : ℂ), gaussInt_mem_Vcap c⟩
  map_one' := Subtype.ext GaussianInt.toComplex_one
  map_mul' a b := Subtype.ext (GaussianInt.toComplex_mul a b)
  map_zero' := Subtype.ext GaussianInt.toComplex_zero
  map_add' a b := Subtype.ext (GaussianInt.toComplex_add a b)

@[simp] theorem coe_gaussIntToVcap (c : GaussianInt) : ((gaussIntToVcap c : ↥Vcap) : ℂ) = (c : ℂ) :=
  rfl

/-- **`V = V₁ ∩ V₂` is a principal ideal ring** — a semilocal PID.  Every element of `V` is a
Gaussian integer times a unit of `V`, so an ideal of `V` is generated by a generator of its
contraction to `ℤ[i]`. -/
instance isPrincipalIdealRing_Vcap : IsPrincipalIdealRing ↥Vcap := by
  classical
  refine ⟨fun J => ?_⟩
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.comap gaussIntToVcap J)).principal
  refine ⟨gaussIntToVcap g, ?_⟩
  have hgJ : gaussIntToVcap g ∈ J := by
    have : g ∈ Ideal.comap gaussIntToVcap J := by rw [hg]; exact Ideal.mem_span_singleton_self g
    exact this
  refine le_antisymm (fun β hβ => ?_) ?_
  · obtain ⟨a, b, hb1, hb2, hab⟩ := exists_gaussInt_assoc β.property
    have hbinv : ((b : ℂ))⁻¹ ∈ Vcap :=
      ⟨inv_mem_gaussLoc prime_piGauss hb1, inv_mem_gaussLoc prime_piGaussBar hb2⟩
    have haJ : gaussIntToVcap a ∈ J := by
      have hmul : gaussIntToVcap a = β * gaussIntToVcap b := Subtype.ext (by
        simp only [coe_gaussIntToVcap, Subring.coe_mul]
        rw [hab])
      rw [hmul]
      exact Ideal.mul_mem_right _ _ hβ
    have hamem : a ∈ Ideal.comap gaussIntToVcap J := haJ
    rw [hg] at hamem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hamem
    refine Ideal.mem_span_singleton'.mpr
      ⟨gaussIntToVcap c * ⟨((b : ℂ))⁻¹, hbinv⟩, Subtype.ext ?_⟩
    have hb0 : ((b : ℂ)) ≠ 0 := ne_zero_of_not_dvd hb1
    have hca : (c : ℂ) * (g : ℂ) = (a : ℂ) := by
      have := congrArg (fun z : GaussianInt => (z : ℂ)) hc
      simpa [GaussianInt.toComplex_mul] using this
    simp only [coe_gaussIntToVcap, Subring.coe_mul]
    rw [show ((c : ℂ) * ((b : ℂ))⁻¹) * (g : ℂ) = ((c : ℂ) * (g : ℂ)) * ((b : ℂ))⁻¹ by ring, hca,
      ← hab, mul_inv_cancel_right₀ hb0]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hgJ

end GaussApprox

end DartLean
