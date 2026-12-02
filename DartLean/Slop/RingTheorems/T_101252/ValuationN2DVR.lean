module

public import DartLean.Slop.Valuation.PruferIntegralClosure
public import DartLean.Slop.RingProperties.P_141.Def

@[expose] public section

/-!
# N-2 Prüfer domains with a J-0 point are J-1 (T_101252)

* `PruferJ1.false_of_dvr`: an N-2 valuation domain `V` admits no injective ring map
  `j : V → A` into a DVR that sends some `π ∈ V` to a uniformizer and some non-unit `d` of `V` to a
  unit.  (Such a `j` is `V ↪ V_P` for a prime `0 ≠ P ⊊ 𝔪` with `V_P` a DVR.)  This is the half of
  S. Lyu, *The Japanese and universally Japanese properties for valuation rings and Prüfer
  domains*, J. Algebra (2025), arXiv:2502.12357, **Lemma 18** that is needed, proved directly
  instead of through Bourbaki's ramification theory: in `L = K(√π)` the `√π`-coordinates of
  integral elements form the `V`-module `I = {c ∈ K : c²π ∈ V}`, which N-2 forces to be finitely
  generated, hence principal, while `d` shows it is not.  Consequence
  (`PruferJ1.eq_of_isRegularLocalRing`): in an N-2 Prüfer domain a nonzero regular prime is
  maximal.
* `PruferJ1.exists_sq_mul_bound_atDVR`: the same `√t` construction over `D` itself, with `t` a
  uniformizer of a DVR point `Q`, gives `σ ∉ Q` with `c²t ∈ D_P ⟹ c ∈ D_P` at every `P ∌ σ`.
* `PruferJ1.isDVR_or_exists_prime`: a valuation domain in which `t ∈ 𝔪` is not `x²w` with `x` a
  non-unit is a DVR or has a nonzero prime avoiding `t`.
* `PruferJ1.isOpen_regularLocus`: these combine to J-0 ⟹ J-1 for N-2 Prüfer domains.
-/

universe u

namespace DartLean

namespace PruferJ1

open Polynomial IsLocalRing IsDiscreteValuationRing

section Parity

variable {V A : Type u} [CommRing V] [IsDomain V] [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A]

/-- **Parity obstruction.** If `j : V → A` is injective into a DVR, `j π` is a uniformizer and
`j u` a unit, then `π u` is not a square in `Frac V`. -/
theorem sq_ne_mul (j : V →+* A) (hj : Function.Injective j) {π : V} (hπ : Irreducible (j π))
    {u : V} (hu : IsUnit (j u)) (c : FractionRing V) :
    c ^ 2 ≠ algebraMap V (FractionRing V) π * algebraMap V (FractionRing V) u := by
  intro h
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := V) c
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap V (FractionRing V) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V (FractionRing V))).mpr hb0
  have hV : a ^ 2 = π * u * b ^ 2 := by
    apply IsFractionRing.injective V (FractionRing V)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hb')] at h
    simpa only [map_mul, map_pow] using h
  have hA := congrArg j hV
  simp only [map_mul, map_pow] at hA
  have hjb : j b ≠ 0 := (map_ne_zero_iff _ hj).mpr hb0
  have hja : j a ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hA
    exact mul_ne_zero (mul_ne_zero hπ.ne_zero hu.ne_zero) (pow_ne_zero 2 hjb) hA.symm
  obtain ⟨m, hm⟩ : ∃ m : ℕ, addVal A (j a) = m :=
    ENat.ne_top_iff_exists.mp (fun h => hja (addVal_eq_top_iff.mp h)) |>.imp fun _ h => h.symm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, addVal A (j b) = n :=
    ENat.ne_top_iff_exists.mp (fun h => hjb (addVal_eq_top_iff.mp h)) |>.imp fun _ h => h.symm
  have hval := congrArg (addVal A) hA
  have hu0 : addVal A (j u) = 0 := by
    simpa using addVal_eq_zero_of_unit (R := A) hu.unit
  rw [addVal_mul, addVal_mul, addVal_pow, addVal_pow, addVal_uniformizer hπ, hu0, hm, hn] at hval
  simp only [nsmul_eq_mul, add_zero] at hval
  have : ((2 * m : ℕ) : ℕ∞) = ((1 + 2 * n : ℕ) : ℕ∞) := by
    push_cast; exact hval
  have := ENat.natCast_inj.mp this
  omega

end Parity

section Core

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]

/-- Over a valuation ring, a finitely generated `V`-submodule of `Frac V` consists of multiples of
one of its elements. -/
theorem exists_gen_of_fg {M : Submodule V (FractionRing V)} (hM : M.FG) :
    ∃ c0 ∈ M, ∀ c ∈ M, ∃ r : V, c = algebraMap V (FractionRing V) r * c0 := by
  classical
  obtain ⟨S, rfl⟩ := hM
  suffices H : ∀ S : Finset (FractionRing V), ∃ c0 ∈ Submodule.span V (S : Set (FractionRing V)),
      ∀ s ∈ S, ∃ r : V, s = algebraMap V (FractionRing V) r * c0 by
    obtain ⟨c0, hc0, hS⟩ := H S
    refine ⟨c0, hc0, fun c hc => ?_⟩
    induction hc using Submodule.span_induction with
    | mem x hx => exact hS x hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact ⟨r + t, by rw [map_add, add_mul]⟩
    | smul a x _ hx =>
      obtain ⟨r, rfl⟩ := hx
      exact ⟨a * r, by rw [Algebra.smul_def, map_mul, mul_assoc]⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert a S ha ih =>
    obtain ⟨c0, hc0, hS⟩ := ih
    have hmono : Submodule.span V (S : Set (FractionRing V)) ≤
        Submodule.span V (↑(insert a S) : Set (FractionRing V)) :=
      Submodule.span_mono (by simp [Set.subset_insert])
    have ha' : a ∈ Submodule.span V (↑(insert a S) : Set (FractionRing V)) :=
      Submodule.subset_span (by simp)
    by_cases h0 : c0 = 0
    · refine ⟨a, ha', fun s hs => ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨1, by simp⟩
      · obtain ⟨r, rfl⟩ := hS s hs
        exact ⟨0, by simp [h0]⟩
    by_cases ha0 : a = 0
    · refine ⟨c0, hmono hc0, fun s hs => ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨0, by simp [ha0]⟩
      · exact hS s hs
    rcases ValuationRing.isInteger_or_isInteger V (a / c0) with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨c0, hmono hc0, fun s hs => ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨r, by rw [hr, div_mul_cancel₀ _ h0]⟩
      · exact hS s hs
    · refine ⟨a, ha', fun s hs => ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨1, by simp⟩
      · obtain ⟨t, rfl⟩ := hS s hs
        refine ⟨t * r, ?_⟩
        rw [map_mul, hr, inv_div, mul_assoc, div_mul_cancel₀ _ ha0]

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

/-- **Core of `eq_of_isRegularLocalRing`** (the needed half of Lyu, Lemma 18).  An N-2 valuation domain `V` has no
injective ring map `j` into a DVR sending some `π` to a uniformizer and some non-unit `d` to a
unit. -/
theorem false_of_dvr (hN2 : IsN2 V) (j : V →+* A) (hj : Function.Injective j) {π : V}
    (hπ : Irreducible (j π)) {d : V} (hd : d ∈ maximalIdeal V) (hdu : IsUnit (j d)) : False := by
  classical
  set K := FractionRing V
  set πK : K := algebraMap V K π with hπK
  have hπ0 : πK ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr
    (fun h => hπ.ne_zero (by rw [h, map_zero]))
  -- `π` is not a square
  have hnsq : ∀ b : K, b ^ 2 ≠ πK := fun b h =>
    sq_ne_mul j hj hπ (u := 1) (by simp) b (by rw [h, map_one, mul_one])
  set f : K[X] := X ^ 2 - C πK with hf
  have hirr : Irreducible f := irreducible_X_pow_sub_C_of_prime Nat.prime_two hnsq
  have hf0 : f ≠ 0 := hirr.ne_zero
  have : Fact (Irreducible f) := ⟨hirr⟩
  set L := AdjoinRoot f
  set x : L := AdjoinRoot.root f
  have hx2 : x ^ 2 = algebraMap K L πK := by
    have h := AdjoinRoot.aeval_eq (f := f) f
    rw [AdjoinRoot.mk_self] at h
    simp only [hf, map_sub, map_pow, aeval_X, aeval_C] at h
    exact sub_eq_zero.mp h
  set pb := AdjoinRoot.powerBasis hf0
  have hdim : pb.dim = 2 := by
    simp [pb, hf]
  have : Module.Finite K L := pb.finite
  set B : Module.Basis (Fin 2) K L := pb.basis.reindex (finCongr hdim)
  have hB0 : B 0 = 1 := by simp [B, pb]
  have hB1 : B 1 = x := by simp [B, pb, x]
  have hdecomp : ∀ y : L, y = algebraMap K L (B.repr y 0) + algebraMap K L (B.repr y 1) * x := by
    intro y
    conv_lhs => rw [← B.sum_repr y]
    rw [Fin.sum_univ_two, hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one]
  set φ : L →ₗ[K] K := B.coord 1
  have hφ : ∀ c0 c1 : K, φ (algebraMap K L c0 + algebraMap K L c1 * x) = c1 := by
    intro c0 c1
    have : algebraMap K L c0 + algebraMap K L c1 * x = c0 • B 0 + c1 • B 1 := by
      rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one]
    rw [this, map_add, map_smul, map_smul]
    simp [φ, Module.Basis.coord_apply]
  -- N-2
  have hfin : Module.Finite V (integralClosure V L) := hN2 K L inferInstance
  set ψ : integralClosure V L →ₗ[V] K :=
    (φ.restrictScalars V).comp (integralClosure V L).val.toLinearMap
  set M : Submodule V K := LinearMap.range ψ
  have hMfg : M.FG := by
    change (LinearMap.range ψ).FG
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map ψ
  -- (e) `{c : c²π ∈ V} ⊆ M`
  have hmem : ∀ c : K, (∃ v : V, algebraMap V K v = c ^ 2 * πK) → c ∈ M := by
    rintro c ⟨v, hv⟩
    set z : L := algebraMap K L c * x
    have hz : IsIntegral V z := by
      refine ⟨X ^ 2 - C v, monic_X_pow_sub_C v two_ne_zero, ?_⟩
      rw [← aeval_def, map_sub, map_pow, aeval_X, aeval_C,
        IsScalarTower.algebraMap_apply V K L, hv, mul_pow, hx2, map_mul, map_pow, sub_self]
    refine ⟨⟨z, hz⟩, ?_⟩
    change φ z = c
    have : z = algebraMap K L 0 + algebraMap K L c * x := by rw [map_zero, zero_add]
    rw [this, hφ]
  -- (f) `M ⊆ {c : c²π ∈ V}`
  have hbound : ∀ y : L, IsIntegral V y → ∃ v : V, algebraMap V K v = (φ y) ^ 2 * πK := by
    intro y hy
    set c0 := B.repr y 0
    set c1 := B.repr y 1
    have hy' : y = algebraMap K L c0 + algebraMap K L c1 * x := hdecomp y
    have hc1 : φ y = c1 := by rw [hy', hφ]
    rw [hc1]
    by_cases hc10 : c1 = 0
    · exact ⟨0, by simp [hc10]⟩
    set e : K := c0 ^ 2 - c1 ^ 2 * πK
    set q : K[X] := C 1 * X ^ 2 + C (-(2 * c0)) * X + C e
    have hqdeg : q.natDegree = 2 := natDegree_quadratic one_ne_zero
    have hqmon : q.Monic := leadingCoeff_quadratic one_ne_zero
    have hq0 : q ≠ 0 := hqmon.ne_zero
    have hqy : aeval y q = 0 := by
      simp only [q, e, map_add, map_mul, aeval_C, aeval_X, map_one, one_mul, map_sub, map_pow]
      have h2 : algebraMap K L (-(2 * c0)) = -(2 * algebraMap K L c0) := by
        rw [map_neg, map_mul, map_ofNat]
      rw [h2, hy']
      linear_combination (algebraMap K L c1) ^ 2 * hx2
    have hyK : IsIntegral K y := Algebra.IsIntegral.isIntegral y
    have hdvd : minpoly K y ∣ q := minpoly.dvd K y hqy
    have hnot : y ∉ (algebraMap K L).range := by
      rintro ⟨k, hk⟩
      apply hnsq ((k - c0) / c1)
      apply (algebraMap K L).injective
      have hx : x = algebraMap K L ((k - c0) / c1) := by
        have hc1L : algebraMap K L c1 ≠ 0 := (_root_.map_ne_zero _).mpr hc10
        rw [map_div₀, map_sub, hk, hy', eq_div_iff hc1L]
        ring
      rw [map_pow, ← hx, hx2]
    have hdeg1 : (minpoly K y).natDegree ≠ 1 := fun h => hnot (minpoly.natDegree_eq_one_iff.mp h)
    have hdegpos := minpoly.natDegree_pos hyK
    have hdegle : (minpoly K y).natDegree ≤ 2 := hqdeg ▸ Polynomial.natDegree_le_of_dvd hdvd hq0
    have hmin : q = minpoly K y :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyK) hqmon hdvd (by omega)
    have : IsIntegrallyClosed V := (ValuationRing.integers V K).isIntegrallyClosed
    have hcoeff := congrArg (fun p : K[X] => p.coeff 0) hmin
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hy, coeff_map] at hcoeff
    simp only [q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_zero, coeff_C_zero] at hcoeff
    replace hcoeff : e = algebraMap V K ((minpoly V y).coeff 0) := by simpa using hcoeff
    set v0 := (minpoly V y).coeff 0
    -- `hcoeff : e = algebraMap V K v0`
    by_contra hcon
    rcases ValuationRing.isInteger_or_isInteger V (c1 ^ 2 * πK) with ⟨v, hv⟩ | ⟨w, hw⟩
    · exact hcon ⟨v, hv⟩
    have hne : c1 ^ 2 * πK ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc10) hπ0
    have hwm : w ∈ maximalIdeal V := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨w', rfl⟩
      apply hcon
      refine ⟨↑w'⁻¹, ?_⟩
      have h1 : algebraMap V K (↑w'⁻¹ * ↑w') = 1 := by rw [Units.inv_mul, map_one]
      rw [map_mul, hw] at h1
      exact (eq_inv_of_mul_eq_one_left h1).trans (inv_inv _)
    have hu : IsUnit (1 + v0 * w) := by
      have := isUnit_one_sub_self_of_mem_nonunits (-(v0 * w))
        (by rw [← mem_maximalIdeal]; exact neg_mem (Ideal.mul_mem_left _ _ hwm))
      simpa using this
    apply sq_ne_mul j hj hπ (u := 1 + v0 * w) (hu.map j) (c0 / c1)
    rw [map_add, map_one, map_mul, ← hcoeff, hw]
    simp only [e]
    field_simp
    ring
  -- conclusion
  have h1M : (1 : K) ∈ M := hmem 1 ⟨π, by rw [one_pow, one_mul]⟩
  obtain ⟨c0, hc0M, hgen⟩ := exists_gen_of_fg hMfg
  have hc00 : c0 ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hgen 1 h1M
    simp at hr
  obtain ⟨⟨y, hyint⟩, hy⟩ := hc0M
  obtain ⟨w0, hw0⟩ := hbound y hyint
  change φ y = c0 at hy
  rw [hy] at hw0
  have hw0u : ¬ IsUnit (j w0) := fun hu =>
    sq_ne_mul j hj hπ hu (c0 * πK) (by rw [hw0]; ring)
  have hd0 : d ≠ 0 := fun h => by simp [h] at hdu
  have hdK : algebraMap V K d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr hd0
  rcases ValuationRing.dvd_total w0 (d ^ 2) with ⟨e, he⟩ | ⟨e, he⟩
  · apply hw0u
    have : IsUnit (j (d ^ 2)) := by rw [map_pow]; exact hdu.pow 2
    rw [he, map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  · have hcM : c0 / algebraMap V K d ∈ M := hmem _ ⟨e, by
      rw [div_pow, div_mul_eq_mul_div, ← hw0, he, map_mul, map_pow,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hdK)]⟩
    obtain ⟨r, hr⟩ := hgen _ hcM
    have hdr : algebraMap V K (d * r) = 1 := by
      rw [map_mul]
      rw [div_eq_iff hdK] at hr
      refine mul_left_cancel₀ hc00 ?_
      linear_combination (-1 : K) * hr
    have hdr' : d * r = 1 := IsFractionRing.injective V K (by rw [hdr, map_one])
    exact (mem_maximalIdeal d).mp hd ⟨⟨d, r, hdr', by rw [mul_comm]; exact hdr'⟩, rfl⟩

end Core

section Prufer

variable {D : Type u} [CommRing D] [IsDomain D]

/-- Primes contained in a common maximal ideal of a Prüfer domain form a chain. -/
theorem le_total_of_le_maximal (hpr : IsPrufer D) {𝔪 P Q : Ideal D} [𝔪.IsMaximal] (hP : P.IsPrime)
    (hQ : Q.IsPrime) (hP𝔪 : P ≤ 𝔪) (hQ𝔪 : Q ≤ 𝔪) : P ≤ Q ∨ Q ≤ P := by
  set V := Localization.AtPrime 𝔪
  have : IsDomain V := IsLocalization.isDomain_localization 𝔪.primeCompl_le_nonZeroDivisors
  have : ValuationRing V := valuationRing_localization_atPrime hpr 𝔪
  have hdis : ∀ {I : Ideal D}, I ≤ 𝔪 → Disjoint (𝔪.primeCompl : Set D) I := fun hI =>
    Set.disjoint_left.mpr fun x hx hxI => hx (hI hxI)
  have hP' := IsLocalization.under_map_of_isPrime_disjoint 𝔪.primeCompl V hP (hdis hP𝔪)
  have hQ' := IsLocalization.under_map_of_isPrime_disjoint 𝔪.primeCompl V hQ (hdis hQ𝔪)
  rcases (inferInstance : @Std.Total (Ideal V) (· ≤ ·)).total (P.map (algebraMap D V))
    (Q.map (algebraMap D V)) with h | h
  · left
    rw [← hP', ← hQ']
    exact Ideal.comap_mono h
  · right
    rw [← hP', ← hQ']
    exact Ideal.comap_mono h

/-- In a Prüfer domain the localization at a nonzero prime with Noetherian localization is a
DVR. -/
theorem isDiscreteValuationRing_of_isRegularLocalRing (hpr : IsPrufer D) {P : Ideal D}
    [P.IsPrime] (hP0 : P ≠ ⊥) (hreg : IsRegularLocalRing (Localization.AtPrime P)) :
    IsDomain (Localization.AtPrime P) ∧ IsDiscreteValuationRing (Localization.AtPrime P) := by
  set A := Localization.AtPrime P
  have : IsDomain A := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have : ValuationRing A := valuationRing_localization_atPrime hpr P
  have : IsNoetherianRing A := by have := hreg; infer_instance
  have hnf : ¬ IsField A := by
    intro hf
    apply hP0
    have h := IsLocalization.AtPrime.under_maximalIdeal A P
    rw [(IsLocalRing.isField_iff_maximalIdeal_eq).mp hf] at h
    rw [← h, eq_bot_iff]
    intro x hx
    have hx0 : algebraMap D A x = 0 := hx
    exact (IsLocalization.injective A P.primeCompl_le_nonZeroDivisors) (hx0.trans (map_zero _).symm)
  have hV : ValuationRing A := valuationRing_localization_atPrime hpr P
  exact ⟨inferInstance, ((IsDiscreteValuationRing.TFAE A hnf).out 2 1).mp hV⟩

/-- In a Prüfer domain, a nonzero prime `P` with `D_P` regular has no nonzero prime strictly
below it. -/
theorem eq_of_le_of_isRegularLocalRing (hpr : IsPrufer D) {P Q : Ideal D} [P.IsPrime]
    (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hQP : Q ≤ P)
    (hreg : IsRegularLocalRing (Localization.AtPrime P)) : Q = P := by
  have hP0 : P ≠ ⊥ := fun h => hQ0 (le_bot_iff.mp (h ▸ hQP))
  obtain ⟨_, _⟩ := isDiscreteValuationRing_of_isRegularLocalRing hpr hP0 hreg
  set A := Localization.AtPrime P
  have hdis : Disjoint (P.primeCompl : Set D) Q :=
    Set.disjoint_left.mpr fun x hx hxQ => hx (hQP hxQ)
  have hQ'p : (Q.map (algebraMap D A)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl A Q hQ hdis
  have hQ'0 : Q.map (algebraMap D A) ≠ ⊥ := by
    obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ0
    intro h
    have : algebraMap D A q = 0 := by
      rw [← Submodule.mem_bot (R := A), ← h]; exact Ideal.mem_map_of_mem _ hq
    exact hq0 ((IsLocalization.injective A P.primeCompl_le_nonZeroDivisors)
      (this.trans (map_zero _).symm))
  have hmax : (Q.map (algebraMap D A)).IsMaximal := IsPrime.to_maximal_ideal hQ'0
  have heq : Q.map (algebraMap D A) = maximalIdeal A := IsLocalRing.eq_maximalIdeal hmax
  have h1 := IsLocalization.under_map_of_isPrime_disjoint P.primeCompl A hQ hdis
  rw [heq, IsLocalization.AtPrime.under_maximalIdeal A P] at h1
  exact h1.symm

/-- **Nonzero regular primes are maximal.**  In an N-2 Prüfer domain, a nonzero prime with regular
localization is maximal. -/
theorem eq_of_isRegularLocalRing (hpr : IsPrufer D) (hN2 : IsN2 D) {P 𝔪 : Ideal D} [P.IsPrime]
    [𝔪.IsMaximal] (hP0 : P ≠ ⊥) (hreg : IsRegularLocalRing (Localization.AtPrime P))
    (hle : P ≤ 𝔪) : P = 𝔪 := by
  by_contra hne
  obtain ⟨d0, hd0𝔪, hd0P⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hle hne)
  obtain ⟨_, _⟩ := isDiscreteValuationRing_of_isRegularLocalRing hpr hP0 hreg
  set V := Localization.AtPrime 𝔪
  set A := Localization.AtPrime P
  have : IsDomain V := IsLocalization.isDomain_localization 𝔪.primeCompl_le_nonZeroDivisors
  have : ValuationRing V := valuationRing_localization_atPrime hpr 𝔪
  have hN2V : IsN2 V := hN2.localization _ 𝔪.primeCompl_le_nonZeroDivisors
  have hunit : ∀ y : 𝔪.primeCompl, IsUnit (algebraMap D A y) := fun y =>
    (IsLocalization.AtPrime.isUnit_to_map_iff A P y).mpr fun hy => y.property (hle hy)
  set j : V →+* A := IsLocalization.lift (M := 𝔪.primeCompl) (g := algebraMap D A) hunit
  have hjD : ∀ a : D, j (algebraMap D V a) = algebraMap D A a := fun a =>
    IsLocalization.lift_eq hunit a
  have hinjA := IsLocalization.injective A P.primeCompl_le_nonZeroDivisors
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl z
    have hspec := IsLocalization.mk'_spec V a s
    have h1 := congrArg j hspec
    rw [map_mul, hz, zero_mul, hjD] at h1
    have ha : a = 0 := hinjA (h1.symm.trans (map_zero _).symm)
    change IsLocalization.mk' V a s = 0
    rw [ha, IsLocalization.mk'_zero]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl ϖ
  change IsLocalization.mk' A a s = ϖ at hs
  have hspec := IsLocalization.mk'_spec A a s
  rw [hs] at hspec
  have hπ : Irreducible (j (algebraMap D V a)) := by
    rw [hjD, ← hspec]
    exact (associated_mul_unit_right ϖ _ (IsLocalization.map_units A s)).irreducible hϖ
  have hd : algebraMap D V d0 ∈ maximalIdeal V :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff V 𝔪 d0).mpr hd0𝔪
  have hdu : IsUnit (j (algebraMap D V d0)) := by
    rw [hjD]; exact (IsLocalization.AtPrime.isUnit_to_map_iff A P d0).mpr hd0P
  exact false_of_dvr hN2V j hj hπ hd hdu


end Prufer

section Uniform

/-- **Parity in a DVR.**  If `t` is a uniformizer and `p² - a²t = e d²` with `d ≠ 0`, then
`d ∣ a`. -/
theorem dvd_of_sq_sub_sq_mul {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {t : A} (ht : Irreducible t) {p a d e : A} (h : p ^ 2 - a ^ 2 * t = e * d ^ 2) (hd : d ≠ 0) :
    d ∣ a := by
  by_contra hda
  obtain ⟨w, hw⟩ := (ValuationRing.dvd_total d a).resolve_left hda
  have hwu : ¬ IsUnit w := fun hu => hda (by rw [hw]; exact (associated_mul_unit_left a w hu).dvd)
  have hwm : w ∈ maximalIdeal A := (mem_maximalIdeal w).mpr hwu
  rw [(irreducible_iff_uniformizer t).mp ht, Ideal.mem_span_singleton] at hwm
  obtain ⟨w1, rfl⟩ := hwm
  have ha0 : a ≠ 0 := by rintro rfl; exact hd (by rw [hw, zero_mul])
  have hp2 : p ^ 2 = a ^ 2 * t * (1 + e * t * w1 ^ 2) := by
    rw [hw] at h; linear_combination h
  have hu : IsUnit (1 + e * t * w1 ^ 2) := by
    have htm : t ∈ maximalIdeal A := (mem_maximalIdeal t).mpr ht.not_isUnit
    have := isUnit_one_sub_self_of_mem_nonunits (-(e * t * w1 ^ 2))
      (by rw [← mem_maximalIdeal]; exact neg_mem (Ideal.mul_mem_right _ _
        (Ideal.mul_mem_left _ _ htm)))
    simpa using this
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hp2
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) ht.ne_zero) hu.ne_zero hp2.symm
  obtain ⟨m, hm⟩ : ∃ m : ℕ, addVal A p = m :=
    ENat.ne_top_iff_exists.mp (fun h => hp0 (addVal_eq_top_iff.mp h)) |>.imp fun _ h => h.symm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, addVal A a = n :=
    ENat.ne_top_iff_exists.mp (fun h => ha0 (addVal_eq_top_iff.mp h)) |>.imp fun _ h => h.symm
  have hval := congrArg (addVal A) hp2
  have hu0 : addVal A (1 + e * t * w1 ^ 2) = 0 := by
    simpa using addVal_eq_zero_of_unit (R := A) hu.unit
  rw [addVal_mul, addVal_mul, addVal_pow, addVal_pow, addVal_uniformizer ht, hu0, hm, hn] at hval
  simp only [nsmul_eq_mul, add_zero] at hval
  have : ((2 * m : ℕ) : ℕ∞) = ((2 * n + 1 : ℕ) : ℕ∞) := by
    push_cast; exact hval
  have := ENat.natCast_inj.mp this
  omega

/-- **Valuation-ring dichotomy.**  Let `t` be a nonzero non-unit of a valuation domain `V` that is
not of the form `x² w` with `x` a non-unit.  Then `V` is a DVR (with uniformizer `t`), or some
nonzero prime of `V` avoids `t`. -/
theorem isDVR_or_exists_prime {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] {t : V}
    (ht : t ∈ maximalIdeal V) (ht0 : t ≠ 0) (hsq : ∀ x w : V, t = x ^ 2 * w → IsUnit x) :
    IsDiscreteValuationRing V ∨ ∃ p : Ideal V, p.IsPrime ∧ p ≠ ⊥ ∧ t ∉ p := by
  classical
  have htu : ¬ IsUnit t := (mem_maximalIdeal t).mp ht
  have hirr : Irreducible t := by
    refine ⟨htu, fun a b hab => ?_⟩
    by_contra h
    push Not at h
    obtain ⟨ha, hb⟩ := h
    rcases ValuationRing.dvd_total a b with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact ha (hsq a w (by rw [hab, hw]; ring))
    · exact hb (hsq b w (by rw [hab, hw]; ring))
  have hmax : ∀ x ∈ maximalIdeal V, t ∣ x := by
    intro x hx
    rcases ValuationRing.dvd_total t x with h | ⟨z, hz⟩
    · exact h
    · rcases ValuationRing.dvd_total x z with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact absurd (hsq x w (by rw [hz, hw]; ring)) ((mem_maximalIdeal x).mp hx)
      · have hzu := hsq z w (by rw [hz, hw]; ring)
        rw [hz]
        exact (associated_mul_unit_left x z hzu).dvd
  by_cases H : ∃ x : V, x ≠ 0 ∧ ∀ n : ℕ, t ^ n ∣ x
  · right
    obtain ⟨x, hx0, hx⟩ := H
    have hdisj : Disjoint ((Ideal.span {x} : Ideal V) : Set V) (Submonoid.powers t) := by
      rw [Set.disjoint_left]
      rintro _ hn ⟨n, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hn
      have h1 : t ^ n * t ∣ t ^ n * 1 := by rw [← pow_succ, mul_one]; exact (hx (n + 1)).trans hn
      exact htu (isUnit_of_dvd_one ((mul_dvd_mul_iff_left (pow_ne_zero n ht0)).mp h1))
    obtain ⟨p, hp, hxp, hdp⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
    refine ⟨p, hp, fun hp0 => hx0 ?_, fun htp => Set.disjoint_left.mp hdp htp
      (Submonoid.mem_powers t)⟩
    have := hxp (Ideal.mem_span_singleton_self x)
    rwa [hp0, Ideal.mem_bot] at this
  · left
    push Not at H
    refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨t, hirr, fun {x} hx => ?_⟩
    have hex : ∃ n, ¬ t ^ n ∣ x := H x hx
    have hn0 : ¬ t ^ Nat.find hex ∣ x := Nat.find_spec hex
    have hpos : Nat.find hex ≠ 0 := by
      intro h; apply hn0; rw [h, pow_zero]; exact one_dvd x
    have hprev : t ^ (Nat.find hex - 1) ∣ x :=
      not_not.mp (Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex))
    generalize Nat.find hex = N at hn0 hpos hprev
    obtain ⟨y, hy⟩ := hprev
    have hyu : IsUnit y := by
      by_contra hyu
      obtain ⟨z, rfl⟩ := hmax y ((mem_maximalIdeal y).mpr hyu)
      apply hn0
      refine ⟨z, ?_⟩
      rw [hy, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpos)]
    exact ⟨N - 1, by rw [hy]; exact associated_mul_unit_right (t ^ (N - 1)) y hyu⟩

variable {D : Type u} [CommRing D] [IsDomain D]

/-- **Uniform N-2 bound near a DVR point.**  Let `D` be an N-2 domain and `Q` a
prime with `D_Q` a DVR with uniformizer `t ∈ D`.  Then there is `σ ∉ Q` such that at every prime
`P ∌ σ`: if `c ∈ Frac D` has `c²t ∈ D_P`, then `c ∈ D_P`.  (In `L = K(√t)` the `√t`-coordinates of
the integral closure of `D` form a finitely generated `D`-module, whose generators lie in `D_Q` by
parity; `σ` clears their denominators.) -/
theorem exists_sq_mul_bound_atDVR (hN2 : IsN2 D) {Q : Ideal D} [Q.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime Q)] {t : D}
    (ht : Irreducible (algebraMap D (Localization.AtPrime Q) t)) :
    ∃ σ ∉ Q, ∀ P : Ideal D, P.IsPrime → σ ∉ P → ∀ c : FractionRing D,
      (∃ s ∉ P, ∃ v : D, algebraMap D (FractionRing D) v =
        algebraMap D (FractionRing D) s * (c ^ 2 * algebraMap D (FractionRing D) t)) →
      ∃ s ∉ P, ∃ v : D, algebraMap D (FractionRing D) v = algebraMap D (FractionRing D) s * c := by
  classical
  set A := Localization.AtPrime Q
  set j : D →+* A := algebraMap D A
  have hj : Function.Injective j := IsLocalization.injective A Q.primeCompl_le_nonZeroDivisors
  set K := FractionRing D
  let : Algebra A K := (IsLocalization.lift (S := A) (g := algebraMap D K) fun s =>
    IsLocalization.map_units (M := nonZeroDivisors D) K ⟨s, Q.primeCompl_le_nonZeroDivisors s.property⟩).toAlgebra
  have : IsScalarTower D A K := IsScalarTower.of_algebraMap_eq fun d =>
    (IsLocalization.lift_eq _ d).symm
  have : IsFractionRing A K :=
    IsFractionRing.isFractionRing_of_isLocalization Q.primeCompl A K Q.primeCompl_le_nonZeroDivisors
  set πK : K := algebraMap D K t with hπK
  have hπ0 : πK ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr
    (fun h => ht.ne_zero (by rw [h, map_zero]))
  have hnsq : ∀ b : K, b ^ 2 ≠ πK := fun b h =>
    sq_ne_mul j hj ht (u := 1) (by simp) b (by rw [h, map_one, mul_one])
  set f : K[X] := X ^ 2 - C πK with hf
  have hirr : Irreducible f := irreducible_X_pow_sub_C_of_prime Nat.prime_two hnsq
  have hf0 : f ≠ 0 := hirr.ne_zero
  have : Fact (Irreducible f) := ⟨hirr⟩
  set L := AdjoinRoot f
  set x : L := AdjoinRoot.root f
  have hx2 : x ^ 2 = algebraMap K L πK := by
    have h := AdjoinRoot.aeval_eq (f := f) f
    rw [AdjoinRoot.mk_self] at h
    simp only [hf, map_sub, map_pow, aeval_X, aeval_C] at h
    exact sub_eq_zero.mp h
  set pb := AdjoinRoot.powerBasis hf0
  have hdim : pb.dim = 2 := by
    simp [pb, hf]
  have : Module.Finite K L := pb.finite
  set B : Module.Basis (Fin 2) K L := pb.basis.reindex (finCongr hdim)
  have hB0 : B 0 = 1 := by simp [B, pb]
  have hB1 : B 1 = x := by simp [B, pb, x]
  have hdecomp : ∀ y : L, y = algebraMap K L (B.repr y 0) + algebraMap K L (B.repr y 1) * x := by
    intro y
    conv_lhs => rw [← B.sum_repr y]
    rw [Fin.sum_univ_two, hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one]
  set φ : L →ₗ[K] K := B.coord 1
  have hφ : ∀ c0 c1 : K, φ (algebraMap K L c0 + algebraMap K L c1 * x) = c1 := by
    intro c0 c1
    have : algebraMap K L c0 + algebraMap K L c1 * x = c0 • B 0 + c1 • B 1 := by
      rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one]
    rw [this, map_add, map_smul, map_smul]
    simp [φ, Module.Basis.coord_apply]
  have hfin : Module.Finite D (integralClosure D L) := hN2 K L inferInstance
  set ψ : integralClosure D L →ₗ[D] K :=
    (φ.restrictScalars D).comp (integralClosure D L).val.toLinearMap
  set M : Submodule D K := LinearMap.range ψ
  have hMfg : M.FG := by
    change (LinearMap.range ψ).FG
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map ψ
  -- `{c : c²t ∈ D} ⊆ M`
  have hmem : ∀ c : K, (∃ v : D, algebraMap D K v = c ^ 2 * πK) → c ∈ M := by
    rintro c ⟨v, hv⟩
    set z : L := algebraMap K L c * x
    have hz : IsIntegral D z := by
      refine ⟨X ^ 2 - C v, monic_X_pow_sub_C v two_ne_zero, ?_⟩
      rw [← aeval_def, map_sub, map_pow, aeval_X, aeval_C,
        IsScalarTower.algebraMap_apply D K L, hv, mul_pow, hx2, map_mul, map_pow, sub_self]
    refine ⟨⟨z, hz⟩, ?_⟩
    change φ z = c
    have : z = algebraMap K L 0 + algebraMap K L c * x := by rw [map_zero, zero_add]
    rw [this, hφ]
  -- the `√t`-coordinate of an integral element lies in `D_Q`
  have hloc : ∀ y : L, IsIntegral D y →
      ∃ s ∉ Q, ∃ v : D, algebraMap D K v = algebraMap D K s * φ y := by
    intro y hy
    set c0 := B.repr y 0
    set c1 := B.repr y 1
    have hy' : y = algebraMap K L c0 + algebraMap K L c1 * x := hdecomp y
    have hc1 : φ y = c1 := by rw [hy', hφ]
    rw [hc1]
    by_cases hc10 : c1 = 0
    · exact ⟨1, Q.ne_top_iff_one.mp ‹Q.IsPrime›.ne_top, 0, by simp [hc10]⟩
    set e : K := c0 ^ 2 - c1 ^ 2 * πK
    set q : K[X] := C 1 * X ^ 2 + C (-(2 * c0)) * X + C e
    have hqdeg : q.natDegree = 2 := natDegree_quadratic one_ne_zero
    have hqmon : q.Monic := leadingCoeff_quadratic one_ne_zero
    have hq0 : q ≠ 0 := hqmon.ne_zero
    have hqy : aeval y q = 0 := by
      simp only [q, e, map_add, map_mul, aeval_C, aeval_X, map_one, one_mul, map_sub, map_pow]
      have h2 : algebraMap K L (-(2 * c0)) = -(2 * algebraMap K L c0) := by
        rw [map_neg, map_mul, map_ofNat]
      rw [h2, hy']
      linear_combination (algebraMap K L c1) ^ 2 * hx2
    have hyK : IsIntegral K y := Algebra.IsIntegral.isIntegral y
    have hdvd : minpoly K y ∣ q := minpoly.dvd K y hqy
    have hnot : y ∉ (algebraMap K L).range := by
      rintro ⟨k, hk⟩
      apply hnsq ((k - c0) / c1)
      apply (algebraMap K L).injective
      have hx : x = algebraMap K L ((k - c0) / c1) := by
        have hc1L : algebraMap K L c1 ≠ 0 := (_root_.map_ne_zero _).mpr hc10
        rw [map_div₀, map_sub, hk, hy', eq_div_iff hc1L]
        ring
      rw [map_pow, ← hx, hx2]
    have hdeg1 : (minpoly K y).natDegree ≠ 1 := fun h => hnot (minpoly.natDegree_eq_one_iff.mp h)
    have hdegpos := minpoly.natDegree_pos hyK
    have hdegle : (minpoly K y).natDegree ≤ 2 := hqdeg ▸ Polynomial.natDegree_le_of_dvd hdvd hq0
    have hmin : q = minpoly K y :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyK) hqmon hdvd (by omega)
    have : IsScalarTower D A L := IsScalarTower.of_algebraMap_eq fun d => by
      change algebraMap D L d = algebraMap K L (algebraMap A K (algebraMap D A d))
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    have hyA : IsIntegral A y := hy.tower_top
    have hcoeff := congrArg (fun p : K[X] => p.coeff 0) hmin
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hyA, coeff_map] at hcoeff
    simp only [q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_zero, coeff_C_zero] at hcoeff
    replace hcoeff : e = algebraMap A K ((minpoly A y).coeff 0) := by simpa using hcoeff
    set v0 := (minpoly A y).coeff 0
    -- clear denominators
    obtain ⟨p, d0, hd0, hpd⟩ := IsFractionRing.div_surjective (A := D) c0
    obtain ⟨a, d1, hd1, had⟩ := IsFractionRing.div_surjective (A := D) c1
    have hd0' : d0 ≠ 0 := nonZeroDivisors.ne_zero hd0
    have hd1' : d1 ≠ 0 := nonZeroDivisors.ne_zero hd1
    have hd0K : algebraMap D K d0 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr hd0'
    have hd1K : algebraMap D K d1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr hd1'
    have hDd : j (d0 * d1) ≠ 0 := (map_ne_zero_iff _ hj).mpr (mul_ne_zero hd0' hd1')
    have hjeq : j (p * d1) ^ 2 - j (a * d0) ^ 2 * j t = v0 * j (d0 * d1) ^ 2 := by
      apply IsFractionRing.injective A K
      simp only [j, map_sub, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
      have h' : (algebraMap D K p / algebraMap D K d0) ^ 2 -
          (algebraMap D K a / algebraMap D K d1) ^ 2 * πK = algebraMap A K v0 := by
        rw [hpd, had]; exact hcoeff
      field_simp at h'
      linear_combination h'
    obtain ⟨z, hz⟩ := dvd_of_sq_sub_sq_mul ht hjeq hDd
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective Q.primeCompl z
    change IsLocalization.mk' A r s = z at hrs
    have hspec := IsLocalization.mk'_spec A r s
    rw [hrs] at hspec
    have hD2 : a * d0 * s = d0 * d1 * r := hj (by
      rw [map_mul, hz, map_mul (j) (d0 * d1) r, ← hspec]; ring)
    have hD3 : a * s = d1 * r := by
      apply mul_left_cancel₀ hd0'
      linear_combination hD2
    refine ⟨s, s.property, r, ?_⟩
    rw [← had]
    field_simp
    have := congrArg (algebraMap D K) hD3
    simp only [map_mul] at this
    linear_combination -this
  -- a common denominator `σ` for `M`
  obtain ⟨G, hG⟩ := hMfg
  have hGden : ∀ G' : Finset K, (G' : Set K) ⊆ M →
      ∃ σ ∉ Q, ∀ g ∈ G', ∃ v : D, algebraMap D K v = algebraMap D K σ * g := by
    intro G'
    induction G' using Finset.induction_on with
    | empty => exact fun _ => ⟨1, Q.ne_top_iff_one.mp ‹Q.IsPrime›.ne_top, by simp⟩
    | insert g G' hg ih =>
      intro hsub
      obtain ⟨σ, hσ, hG'⟩ := ih (fun y hy => hsub (by simp [hy]))
      obtain ⟨⟨y, hy⟩, hyg⟩ := hsub (by simp : g ∈ ((insert g G' : Finset K) : Set K))
      change φ y = g at hyg
      obtain ⟨s, hs, v, hv⟩ := hloc y hy
      rw [hyg] at hv
      refine ⟨σ * s, fun h => (‹Q.IsPrime›.mem_or_mem h).elim hσ hs, fun g' hg' => ?_⟩
      rcases Finset.mem_insert.mp hg' with rfl | hg'
      · exact ⟨σ * v, by rw [map_mul, map_mul, hv]; ring⟩
      · obtain ⟨v', hv'⟩ := hG' g' hg'
        exact ⟨v' * s, by rw [map_mul, map_mul, hv']; ring⟩
  obtain ⟨σ, hσQ, hσG⟩ := hGden G (by rw [← hG]; exact Submodule.subset_span)
  have hσM : ∀ m ∈ M, ∃ v : D, algebraMap D K v = algebraMap D K σ * m := by
    intro m hm
    rw [← hG] at hm
    induction hm using Submodule.span_induction with
    | mem y hy => exact hσG y hy
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨v, hv⟩ := hy
      obtain ⟨w, hw⟩ := hz
      exact ⟨v + w, by rw [map_add, hv, hw]; ring⟩
    | smul b y _ hy =>
      obtain ⟨v, hv⟩ := hy
      exact ⟨b * v, by rw [Algebra.smul_def, map_mul, hv]; ring⟩
  refine ⟨σ, hσQ, fun P hP hσP c ⟨s, hsP, v, hv⟩ => ?_⟩
  have hcM : algebraMap D K s * c ∈ M :=
    hmem _ ⟨s * v, by rw [map_mul, hv]; ring⟩
  obtain ⟨v', hv'⟩ := hσM _ hcM
  exact ⟨σ * s, fun h => (hP.mem_or_mem h).elim hσP hsP, v', by rw [hv', map_mul]; ring⟩

/-- The uniform N-2 bound at a nonzero regular point of a Prüfer domain. -/
theorem exists_sq_mul_bound (hpr : IsPrufer D) (hN2 : IsN2 D) {Q : Ideal D} [Q.IsPrime]
    (hQ0 : Q ≠ ⊥) (hreg : IsRegularLocalRing (Localization.AtPrime Q)) {t : D}
    (ht : Irreducible (algebraMap D (Localization.AtPrime Q) t)) :
    ∃ σ ∉ Q, ∀ P : Ideal D, P.IsPrime → σ ∉ P → ∀ c : FractionRing D,
      (∃ s ∉ P, ∃ v : D, algebraMap D (FractionRing D) v =
        algebraMap D (FractionRing D) s * (c ^ 2 * algebraMap D (FractionRing D) t)) →
      ∃ s ∉ P, ∃ v : D, algebraMap D (FractionRing D) v = algebraMap D (FractionRing D) s * c := by
  obtain ⟨_, _⟩ := isDiscreteValuationRing_of_isRegularLocalRing hpr hQ0 hreg
  exact exists_sq_mul_bound_atDVR hN2 ht

/-- **T_101252, ring-theoretic form.**  An N-2 Prüfer domain whose regular locus contains a
nonempty open set (J-0) has open regular locus (J-1). -/
theorem isOpen_regularLocus (hpr : IsPrufer D) (hN2 : IsN2 D)
    (h0 : ∃ U : Set (PrimeSpectrum D), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus D) :
    IsOpen (regularLocus D) := by
  classical
  obtain ⟨U, hU, ⟨p, hp⟩, hUR⟩ := h0
  obtain ⟨_, ⟨f, rfl⟩, hpf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hpf (zero_mem _)
  have hD : ∀ q : PrimeSpectrum D, f ∉ q.asIdeal → q ∈ regularLocus D := fun q hq =>
    hUR (hfU ((PrimeSpectrum.mem_basicOpen _ _).mpr hq))
  set K := FractionRing D
  rw [isOpen_iff_forall_mem_open]
  intro Q hQ
  suffices h : ∃ g : D, g ∉ Q.asIdeal ∧ ∀ P : PrimeSpectrum D, g ∉ P.asIdeal → P ∈ regularLocus D by
    obtain ⟨g, hgQ, hg⟩ := h
    exact ⟨PrimeSpectrum.basicOpen g, fun P hP => hg P hP, (PrimeSpectrum.basicOpen g).isOpen,
      hgQ⟩
  by_cases hfQ : f ∉ Q.asIdeal
  · exact ⟨f, hfQ, hD⟩
  rw [not_not] at hfQ
  have hQ0 : Q.asIdeal ≠ ⊥ := fun h => hf0 (by rw [h, Ideal.mem_bot] at hfQ; exact hfQ)
  obtain ⟨_, _⟩ := isDiscreteValuationRing_of_isRegularLocalRing hpr hQ0 hQ
  set A := Localization.AtPrime Q.asIdeal
  have hinjA := IsLocalization.injective A Q.asIdeal.primeCompl_le_nonZeroDivisors
  -- a uniformizer `t ∈ D` of `D_Q`
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨⟨t, s⟩, hs⟩ := IsLocalization.mk'_surjective Q.asIdeal.primeCompl ϖ
  change IsLocalization.mk' A t s = ϖ at hs
  have hspec := IsLocalization.mk'_spec A t s
  rw [hs] at hspec
  have ht : Irreducible (algebraMap D A t) := by
    rw [← hspec]
    exact (associated_mul_unit_right ϖ _ (IsLocalization.map_units A s)).irreducible hϖ
  have ht0 : t ≠ 0 := fun h => ht.ne_zero (by rw [h, map_zero])
  -- near `Q`, every prime containing `f` contains `t`
  obtain ⟨s0, hs0Q, hW⟩ : ∃ s0 ∉ Q.asIdeal, ∀ P : Ideal D, P.IsPrime → s0 ∉ P → f ∈ P → t ∈ P := by
    have hfA : algebraMap D A f ≠ 0 := (map_ne_zero_iff _ hinjA).mpr hf0
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hfA ht
    obtain ⟨⟨r, s0⟩, hr⟩ := IsLocalization.mk'_surjective Q.asIdeal.primeCompl (↑u⁻¹ : A)
    change IsLocalization.mk' A r s0 = ↑u⁻¹ at hr
    have hspec' := IsLocalization.mk'_spec A r s0
    rw [hr] at hspec'
    have key : t ^ n * s0 = f * r := hinjA (by
      rw [map_mul, map_mul, map_pow, hu, ← hspec']
      have := u.mul_inv
      linear_combination (-(algebraMap D A t ^ n * algebraMap D A s0)) * this)
    refine ⟨s0, s0.property, fun P hP hs0 hfP => ?_⟩
    have hmem : t ^ n * s0 ∈ P := key ▸ P.mul_mem_right r hfP
    exact hP.mem_of_pow_mem n ((hP.mem_or_mem hmem).resolve_right hs0)
  obtain ⟨σ, hσQ, hσ⟩ := exists_sq_mul_bound hpr hN2 hQ0 hQ ht
  refine ⟨s0 * σ, fun h => (Q.isPrime.mem_or_mem h).elim hs0Q hσQ, fun P hgP => ?_⟩
  have hs0P : (s0 : D) ∉ P.asIdeal := fun h => hgP (P.asIdeal.mul_mem_right _ h)
  have hσP : σ ∉ P.asIdeal := fun h => hgP (P.asIdeal.mul_mem_left _ h)
  by_contra hreg
  have hfP : f ∈ P.asIdeal := by
    by_contra h; exact hreg (hD P h)
  have htP : t ∈ P.asIdeal := hW _ P.isPrime hs0P hfP
  set V := Localization.AtPrime P.asIdeal
  have : IsDomain V := IsLocalization.isDomain_localization P.asIdeal.primeCompl_le_nonZeroDivisors
  have : ValuationRing V := valuationRing_localization_atPrime hpr P.asIdeal
  have hinjV := IsLocalization.injective V P.asIdeal.primeCompl_le_nonZeroDivisors
  have htV : algebraMap D V t ∈ maximalIdeal V :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff V _ t).mpr htP
  have htV0 : algebraMap D V t ≠ 0 := (map_ne_zero_iff _ hinjV).mpr ht0
  have hsq : ∀ x w : V, algebraMap D V t = x ^ 2 * w → IsUnit x := by
    intro x w hxw
    by_contra hxu
    obtain ⟨⟨a, s1⟩, rfl⟩ := IsLocalization.mk'_surjective P.asIdeal.primeCompl x
    obtain ⟨⟨w1, s2⟩, rfl⟩ := IsLocalization.mk'_surjective P.asIdeal.primeCompl w
    have haP : a ∈ P.asIdeal := by
      by_contra ha
      exact hxu ((IsLocalization.AtPrime.isUnit_mk'_iff V P.asIdeal a s1).mpr ha)
    have e1 := IsLocalization.mk'_spec V a s1
    have e2 := IsLocalization.mk'_spec V w1 s2
    have hDe : t * ((s1 : D) ^ 2 * s2) = a ^ 2 * w1 := hinjV (by
      simp only [map_mul, map_pow]
      rw [hxw, ← e1, ← e2]
      ring)
    have hs1 : (s1 : D) ≠ 0 := fun h => s1.property (h ▸ P.asIdeal.zero_mem)
    have hs2 : (s2 : D) ≠ 0 := fun h => s2.property (h ▸ P.asIdeal.zero_mem)
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, zero_mul] at hDe
      exact mul_ne_zero ht0 (mul_ne_zero (pow_ne_zero 2 hs1) hs2) hDe
    have haK : algebraMap D K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr ha0
    obtain ⟨s, hsP, v, hv⟩ := hσ P.asIdeal P.isPrime hσP
      (algebraMap D K s1 / algebraMap D K a) ⟨s2, s2.property, w1, by
        have := congrArg (algebraMap D K) hDe
        simp only [map_mul, map_pow] at this
        field_simp
        linear_combination -this⟩
    have hva : v * a = s * s1 := IsFractionRing.injective D K (by
      rw [map_mul, map_mul, hv]; field_simp; ring)
    have hmem : s * (s1 : D) ∈ P.asIdeal := hva ▸ P.asIdeal.mul_mem_left v haP
    exact (P.isPrime.mem_or_mem hmem).elim hsP s1.property
  rcases isDVR_or_exists_prime htV htV0 hsq with hdvr | ⟨p', hp', hp'0, htp'⟩
  · exact hreg (inferInstance : IsRegularLocalRing V)
  · set P' := p'.comap (algebraMap D V)
    have hP'prime : P'.IsPrime := Ideal.comap_isPrime _ _
    have hP'le : P' ≤ P.asIdeal := by
      rw [← IsLocalization.AtPrime.under_maximalIdeal V P.asIdeal]
      exact Ideal.comap_mono (le_maximalIdeal hp'.ne_top)
    have htP' : t ∉ P' := htp'
    have hP'0 : P' ≠ ⊥ := by
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp'0
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.asIdeal.primeCompl z
      have haP' : a ∈ P' := by
        change algebraMap D V a ∈ p'
        rw [← IsLocalization.mk'_spec V a s]
        exact p'.mul_mem_right _ hz
      intro h
      rw [h, Ideal.mem_bot] at haP'
      exact hz0 (by change IsLocalization.mk' V a s = 0; rw [haP', IsLocalization.mk'_zero])
    have hP'sing : (⟨P', hP'prime⟩ : PrimeSpectrum D) ∉ regularLocus D := fun hreg' => by
      obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
      have : P'.IsPrime := hP'prime
      have heq := eq_of_isRegularLocalRing hpr hN2 (P := P') hP'0 hreg' (hP'le.trans hPM)
      exact htP' (heq ▸ hPM htP)
    have hfP' : f ∈ P' := by
      by_contra h; exact hP'sing (hD ⟨P', hP'prime⟩ h)
    exact htP' (hW P' hP'prime (fun h => hs0P (hP'le h)) hfP')

end Uniform

end PruferJ1

end DartLean
