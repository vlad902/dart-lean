module

public import DartLean.Slop.Rings.R_230.Subsets
public import DartLean.RingProperties.P_67.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_139.Meta
public import DartLean.Slop.FPF.RestrictedProduct
public import DartLean.Slop.Products.UltraproductPIDUniversallyJapanese
public import DartLean.Slop.Products.UltraproductLocal
public import DartLean.Slop.Excellence.UltraJ1Transfer
public import DartLean.Slop.Rings.R_208.PiValuationNotCatenaryUnit
public import Mathlib.RingTheory.ZMod.LocalRing

@[expose] public section

/-! # `R_230`: ring-property facts -/

namespace DartLean

open Filter UPi

section

/-! ### Bézout

At a coordinate where both entries are integers take the integer gcd, and elsewhere use that `ℚ`
is a field. -/

namespace R_230

theorem exists_gcd (x y : ℚ) : ∃ g u v p q : ℚ, u * x + v * y = g ∧ p * g = x ∧ q * g = y ∧
    (x ∈ (Int.castRingHom ℚ).range → y ∈ (Int.castRingHom ℚ).range →
      ∀ z ∈ [g, u, v, p, q], z ∈ (Int.castRingHom ℚ).range) := by
  by_cases h : x ∈ (Int.castRingHom ℚ).range ∧ y ∈ (Int.castRingHom ℚ).range
  · obtain ⟨⟨a, rfl⟩, b, rfl⟩ := h
    obtain ⟨p, hp⟩ := Int.gcd_dvd_left a b
    obtain ⟨q, hq⟩ := Int.gcd_dvd_right a b
    have hg := Int.gcd_eq_gcd_ab a b
    refine ⟨((Int.gcd a b : ℤ) : ℚ), (Int.gcdA a b : ℤ), (Int.gcdB a b : ℤ), p, q, ?_, ?_, ?_,
      fun _ _ => by simp [-Int.cast_natCast, -RingHom.mem_range]⟩
    · rw [hg]
      push_cast
      simp only [eq_intCast]
      ring
    · rw [eq_intCast]
      exact_mod_cast (mul_comm _ _).trans hp.symm
    · rw [eq_intCast]
      exact_mod_cast (mul_comm _ _).trans hq.symm
  · by_cases hx : x = 0
    · exact ⟨y, 0, 1, 0, 1, by simp, by simp [hx], by simp, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    · exact ⟨x, 1, 0, 1, y / x, by simp, by simp, div_mul_cancel₀ y hx,
        fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

end R_230

@[dart_ring_property]
theorem P_67_left_R_230 : P_67.left R_230 := by
  change IsBezout R_230
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro a b
  choose g u v p q hg hp hq hint using fun i => R_230.exists_gcd (a.val i) (b.val i)
  have hmem : ∀ z : ℕ → ℚ, (∀ i, z i ∈ [g i, u i, v i, p i, q i]) → z ∈ R_230.subring :=
    fun z hz => R_230.mem_of_finite (a.property.union b.property) fun i hi => by
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hi
      exact hint i hi.1 hi.2 _ (hz i)
  let G : R_230 := ⟨g, hmem g fun _ => by simp⟩
  refine ⟨G, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.mem_span_singleton'.mpr ⟨⟨p, hmem p fun _ => by simp⟩, Subtype.ext (funext hp)⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨⟨q, hmem q fun _ => by simp⟩, Subtype.ext (funext hq)⟩
  · change Ideal.span {G} ≤ _
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_pair.mpr ⟨⟨u, hmem u fun _ => by simp⟩, ⟨v, hmem v fun _ => by simp⟩,
      Subtype.ext (funext hg)⟩

end

section

/-! ### Finitely pseudo-Frobenius

A nonzero ideal of a PID `D` is free of rank one, so one functional has value `1` on it: this is
the uniform trace certificate of `P_79_left_of_restrictedProduct_of_uniform_trace`. -/

namespace R_230

instance : IsPrincipalIdealRing (Int.castRingHom ℚ).range :=
  IsPrincipalIdealRing.of_surjective _ (Int.castRingHom ℚ).rangeRestrict_surjective

/-- `R_230` as a restricted product. -/
def equivRestrictedProduct :
    RestrictedProduct (fun _ : ℕ => ℚ) (fun _ => ((Int.castRingHom ℚ).range : Set ℚ)) cofinite ≃+*
      R_230 where
  toFun x := ⟨x.val, x.property⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem exists_denom {ι : Type*} [Finite ι] (x : ι → ℚ) : ∃ d : (Int.castRingHom ℚ).range,
    d ≠ 0 ∧ ∀ j, x j * (d : ℚ) ∈ (Int.castRingHom ℚ).range := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  refine ⟨⟨((d : ℤ) : ℚ), intCast_mem_range _⟩, fun h => ?_, fun j => ?_⟩
  · have h0 : ((d : ℤ) : ℚ) = 0 := congrArg Subtype.val h
    exact nonZeroDivisors.ne_zero d.property (by exact_mod_cast h0)
  · obtain ⟨z, hz⟩ := hd j
    refine ⟨z, ?_⟩
    rw [mul_comm]
    simpa [Submonoid.smul_def] using hz

end R_230

@[dart_ring_property]
theorem P_79_left_R_230 : P_79.left R_230 := by
  refine P_79.well_defined R_230.equivRestrictedProduct
    (P_79_left_of_restrictedProduct_of_uniform_trace _ (fun x => ?_)
      (fun _ => R_230.exists_denom) fun _ => ⟨1, fun I hI _ => ?_⟩)
  · obtain ⟨d, hd, h⟩ := R_230.exists_denom fun _ : Unit => x
    exact ⟨d, hd, mul_comm x _ ▸ h ()⟩
  · let e := Ideal.isoBaseOfIsPrincipal hI
    exact ⟨fun _ => e.symm.toLinearMap, fun _ => e 1, by simp⟩

end

section

/-- The socle `⊕ ℚ` is essential: a nonzero entry `xᵢ` gives `δᵢ ∈ xR`. -/
@[dart_ring_property]
theorem P_101_left_R_230 : P_101.left R_230 := by
  intro K hK hcon
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).1 hK
  obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ 0 := by
    by_contra! h
    exact hx0 (Subtype.ext (funext h))
  have hspan : R_230.single i 1 ∈ Ideal.span {x} :=
    SubringPiSocle.single_mem_span R_230.single_mem hi 1
  have hmem : R_230.single i 1 ∈ Ring.socle R_230 ⊓ K :=
    ⟨by
      rw [R_230_socle_eq]
      exact (Set.finite_singleton i).subset fun j hj => by_contra fun h =>
        hj (Pi.single_eq_of_ne h _),
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxK) hspan⟩
  rw [hcon] at hmem
  have h1 : (Pi.single i 1 : ℕ → ℚ) i = 0 :=
    congrFun (congrArg Subtype.val (Ideal.mem_bot.mp hmem)) i
  simp at h1

end

section

/-- A prime `Q` contains every element vanishing along some ultrafilter on `ℕ`, so it contains the
kernel of an evaluation onto `ℚ` or of a surjection onto an ultraproduct of `ℤ`'s; both are
universally Japanese. -/
@[dart_ring_property]
theorem P_139_R_230 : P_139 R_230 := by
  refine P_139_of_forall_isPrime_exists_quotient fun Q hQ => ?_
  obtain ⟨U, hUQ⟩ := UltraN2.exists_nilGerm_le (Q.comap R_230.ofInt)
  have key : ∀ x : R_230, (∀ᶠ i in (U : Filter ℕ), x.val i = 0) → x ∈ Q := by
    intro x hx
    refine (hQ.mem_or_mem (x := R_230.ofInt (ind _ {i | x.val i = 0})) ?_).resolve_left
      (ind_notMem_of_nilGerm_le (Ideal.comap_isPrime R_230.ofInt Q) hUQ hx)
    rw [R_230.ofInt_ind_mul fun _ hi => hi]
    exact Q.zero_mem
  rcases U.le_cofinite_or_eq_pure with hU | ⟨i, rfl⟩
  · exact ⟨RingHom.ker (R_230.ψ hU), fun x hx => key x (R_230.eventually_eq_zero_of_ψ hU hx),
      P_139_quotient_ker _ (R_230.ψ_surjective hU) (UltraN2.P_139_UP U fun _ => ℤ)⟩
  · exact ⟨RingHom.ker (R_230.ev i), fun x hx => key x hx,
      P_139_quotient_ker _ (R_230.ev_surjective i) (P_139_of_field ℚ)⟩

end

section

/-- `3 · 5 - 14 = 1`, but `5 - 14y` is not `±1` at any coordinate where `y` is an integer. -/
@[dart_ring_property]
theorem not_P_27_R_230 : ¬ P_27 R_230 := by
  intro h
  obtain ⟨y, hy⟩ := h 5 (-14) 3 (by norm_num)
  have h1 := hy.map (R_230.ψ R_230.Uf_le)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (R_230.ψ R_230.Uf_le y)
  have h2 : R_230.ψ R_230.Uf_le (5 + y * -14) = Ideal.Quotient.mk _ (5 + b * -14) := by
    simp only [map_add, map_mul, map_neg, map_ofNat, hb]
  rw [h2, UltraLocal.isUnit_mk_iff] at h1
  obtain ⟨i, hi⟩ := Filter.nonempty_of_mem h1
  have h3 : IsUnit (5 + b i * -14) := hi
  rw [Int.isUnit_iff] at h3
  omega

end

section

/-! ### Not a Jacobson ring

`R_230 ↠ ∏_𝒰 ℤ ↠ ∏_𝒰 ℤ/2ⁿ⁺¹`, a local ring in which `2` is neither a unit nor nilpotent. -/

namespace R_230

/-- The coordinates `ℤ/2ⁿ⁺¹`. -/
abbrev Z (n : ℕ) := ZMod (2 ^ (n + 1))

/-- The ultraproduct `∏_𝒰 ℤ/2ⁿ⁺¹`. -/
abbrev V := (∀ n, Z n) ⧸ nilGerm (R := Z) PiIntJ1.Uf

instance : IsLocalRing V := UltraLocal.isLocalRing PiIntJ1.Uf

/-- Coordinatewise reduction on the ultraproduct. -/
noncomputable def red : (ℕ → ℤ) ⧸ nilGerm (R := fun _ : ℕ => ℤ) PiIntJ1.Uf →+* V :=
  Ideal.quotientMap _ (RingHom.pi fun n => (Int.castRingHom (Z n)).comp (Pi.evalRingHom _ n))
    fun a ha => mem_nilGerm.mpr (mem_of_superset (mem_nilGerm.mp ha) fun n hn => by
      have hn : a n = 0 := hn
      change ((a n : ℤ) : Z n) = 0
      rw [hn, Int.cast_zero])

theorem red_surjective : Function.Surjective red := by
  refine Ideal.quotientMap_surjective fun b => ?_
  choose a ha using fun n => ZMod.intCast_surjective (b n)
  exact ⟨a, funext ha⟩

theorem not_isUnit_two : ¬ IsUnit (2 : V) := by
  intro h
  have h' : IsUnit (Ideal.Quotient.mk (nilGerm (R := Z) PiIntJ1.Uf) 2) := by rwa [map_ofNat]
  obtain ⟨n, hn⟩ := Filter.nonempty_of_mem ((UltraLocal.isUnit_mk_iff _).mp h')
  have hn : IsUnit ((2 : ℕ) : Z n) := hn
  rw [ZMod.isUnit_iff_coprime] at hn
  exact absurd (Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 n.succ_ne_zero) hn) (by norm_num)

theorem two_notMem_nilradical : (2 : V) ∉ nilradical V := by
  rw [mem_nilradical]
  rintro ⟨k, hk⟩
  have h' : Ideal.Quotient.mk (nilGerm (R := Z) PiIntJ1.Uf) (2 ^ k) = 0 := by
    rwa [map_pow, map_ofNat]
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilGerm] at h'
  obtain ⟨n, hn, hkn⟩ := Filter.nonempty_of_mem (Filter.inter_mem h' (PiIntJ1.tail_mem_Uf k))
  have hn : (2 : Z n) ^ k = 0 := hn
  have h2 : ((2 ^ k : ℕ) : Z n) = 0 := by exact_mod_cast hn
  rw [ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (by norm_num)] at h2
  exact absurd hkn (by simp only [Set.mem_ofPred_eq]; omega)

end R_230

@[dart_ring_property]
theorem not_P_125_R_230 : ¬ P_125 R_230 := by
  rintro ⟨_, hjac⟩
  exact not_isJacobsonRing_of_surjective_isLocalRing (R_230.red.comp (R_230.ψ R_230.Uf_le))
    (R_230.red_surjective.comp (R_230.ψ_surjective R_230.Uf_le)) R_230.not_isUnit_two
    R_230.two_notMem_nilradical hjac

end

section

/-! ### Not catenary and not J-1

Both obstructions live in the ultraproduct `∏_𝒰 ℤ`, at primes given by the growth of the `2`-adic
order (`PiValCat`, `PiPrimeOrderJ1`). -/

namespace R_230

theorem finiteMultiplicity_two (_ : ℕ) (a : ℤ) (ha : a ≠ 0) : FiniteMultiplicity 2 a :=
  FiniteMultiplicity.of_prime_left Int.prime_two ha

theorem dvd_total_two (_ : ℕ) (a b : ℤ) : ∃ u, ¬ 2 ∣ u ∧ (a ∣ b * u ∨ b ∣ a * u) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨1, by norm_num, Or.inr (by simp)⟩
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨1, by norm_num, Or.inl (by simp)⟩
  obtain ⟨a', ha', hna⟩ := (finiteMultiplicity_two 0 a ha).exists_eq_pow_mul_and_not_dvd
  obtain ⟨b', hb', hnb⟩ := (finiteMultiplicity_two 0 b hb).exists_eq_pow_mul_and_not_dvd
  rcases le_total (multiplicity 2 a) (multiplicity 2 b) with h | h
  · refine ⟨a', hna, Or.inl ?_⟩
    rw [ha', hb', mul_assoc, mul_comm b']
    exact mul_dvd_mul (pow_dvd_pow 2 h) (dvd_mul_right _ _)
  · refine ⟨b', hnb, Or.inr ?_⟩
    rw [ha', hb', mul_assoc, mul_comm a']
    exact mul_dvd_mul (pow_dvd_pow 2 h) (dvd_mul_right _ _)

end R_230

@[dart_ring_property]
theorem not_P_131_R_230 : ¬ P_131 R_230 := by
  rintro ⟨_, hcat⟩
  obtain ⟨p, q, hpq, h⟩ := PiValCat.exists_noCover_ultra' (A := fun _ : ℕ => ℤ) (fun _ => 2)
    PiIntJ1.Uf (fun _ => Int.prime_two) R_230.finiteMultiplicity_two R_230.dvd_total_two
    (h := id) PiIntJ1.tail_mem_Uf
  obtain ⟨hpq', h'⟩ := noCover_comap _ (R_230.ψ_surjective R_230.Uf_le) hpq h
  exact not_isCatenaryOrder_of_noCover hpq' h' hcat

@[dart_ring_property]
theorem not_P_141_R_230 : ¬ P_141 R_230 := by
  rintro ⟨_, hopen⟩
  refine UltraJ1.not_isOpen_regularLocus_of_surjective_ultra (A := fun _ : ℕ => ℤ) (fun _ => 2)
    PiIntJ1.Uf (fun _ => Int.prime_two) R_230.finiteMultiplicity_two (h := id) PiIntJ1.tail_mem_Uf
    (R_230.ψ R_230.Uf_le) (R_230.ψ_surjective _) 1
    (fun g h1 => (PiPrimeOrderJ1.Q_isPrime (fun _ => Int.prime_two) g).ne_top
      ((Ideal.eq_top_iff_one _).mpr h1))
    (fun P hP hle _ a ha => ?_) hopen
  have hZ := R_230.eventually_eq_zero_of_ψ R_230.Uf_le ha
  exact ⟨R_230.ofInt (ind _ {i | a.val i = 0}), ind _ {i | a.val i = 0}, R_230.ψ_ofInt _ _,
    ind_notMem_of_nilGerm_le hP hle hZ, R_230.ofInt_ind_mul fun _ hi => hi⟩

end

end DartLean
