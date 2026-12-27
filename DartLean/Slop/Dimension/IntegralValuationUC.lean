module

public import DartLean.Slop.Dimension.UniversallyCatenaryValuationHull

@[expose] public section

/-! # Universal catenarity from an integral valuation-ring extension

Main result: `IntegralValuationUC.isUniversallyCatenaryRing_of_valuationRing` — if `R → V` is
injective and integral, `V` is a valuation ring, and every prime of `R` has finite height, then `R`
is universally catenary.  Typical use: a domain whose integral closure is a finite-dimensional
valuation ring (no residue-field or `V = R + 𝔪V` condition, compare
`UCHull.isUniversallyCatenaryRing_of_valuationHull`).

The proof reuses the grading of `UCPrufer.isCatenaryOrder_of_locallyChain_of_height_ne_top`.  For
primes `P ⊆ Q` of a finite-type `R`-algebra `A`, embed `V` into `Ω = (Frac(A ⧸ P))^alg` over `R`
(`exists_ringHom`: `V ⧸ 𝔓` for a prime `𝔓` over `P ∩ R` is algebraic over `R ⧸ (P ∩ R)`), put
`D' = (A ⧸ P)[V] ⊆ Ω` (integral over `A ⧸ P`) and take a prime `𝔮'` of `D'` over `Q ⧸ P`.
* `relTrdeg_le_of_le_of_valuationRing` (dimension inequality): divide a relation over `R` by a
  coefficient of least value in `V`, reduce modulo `𝔮'`, and use that algebraic independence
  over `R ⧸ (Q ∩ R)` survives the integral extension by the image of `V`
  (`AlgebraicIndependent.extendScalars_of_isIntegral`).
* `exists_prime_between_of_valuationRing` (going-between): apply
  `UCPrufer.exists_prime_between` to the `V`-algebra `D'` (a valuation ring is a chain ring at
  every prime) and pull back.
* `le_total_of_valuationRing`: the primes of `R` form a chain (lying over).
-/

namespace DartLean
namespace IntegralValuationUC
open UCPrufer

universe u

section Embed

variable {R V A : Type*} [CommRing R] [CommRing V] [Algebra R V] [Algebra.IsIntegral R V]
  [CommRing A] [Algebra R A]

/-- The algebraic closure of the fraction field of `A ⧸ P`. -/
abbrev Ω (P : Ideal A) [P.IsPrime] := AlgebraicClosure (FractionRing (A ⧸ P))

/-- `A ⧸ P → Ω P` is injective. -/
theorem algebraMap_quot_injective (P : Ideal A) [P.IsPrime] :
    Function.Injective (algebraMap (A ⧸ P) (Ω P)) := by
  rw [IsScalarTower.algebraMap_eq (A ⧸ P) (FractionRing (A ⧸ P)) (Ω P), RingHom.coe_comp]
  exact (algebraMap (FractionRing (A ⧸ P)) (Ω P)).injective.comp
    (IsFractionRing.injective (A ⧸ P) (FractionRing (A ⧸ P)))

/-- An `R`-compatible ring map `V → Ω P` (through `V ⧸ 𝔓`, `𝔓` a prime of `V` over `P ∩ R`). -/
theorem exists_ringHom (hRV : Function.Injective (algebraMap R V)) (P : Ideal A) [P.IsPrime] :
    ∃ φ : V →+* Ω P, ∀ r : R,
      φ (algebraMap R V r) = algebraMap (A ⧸ P) (Ω P) (Ideal.Quotient.mk P (algebraMap R A r)) := by
  obtain ⟨𝔓, -, h𝔓, h𝔓c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (P.comap (algebraMap R A)) (⊥ : Ideal V) (by
      intro x hx
      have : algebraMap R V x = 0 := hx
      rw [hRV (this.trans (map_zero _).symm)]
      exact Ideal.zero_mem _)
  let k := R ⧸ 𝔓.comap (algebraMap R V)
  let g : k →+* Ω P := (algebraMap (A ⧸ P) (Ω P)).comp
    (Ideal.quotientMap P (algebraMap R A) h𝔓c.le)
  let : Algebra k (Ω P) := g.toAlgebra
  have hinj1 : Function.Injective (algebraMap k (V ⧸ 𝔓)) :=
    Ideal.algebraMap_quotient_injective
  have hinj2 : Function.Injective (algebraMap k (Ω P)) :=
    (algebraMap_quot_injective P).comp (Ideal.quotientMap_injective' h𝔓c.ge)
  have : Module.IsTorsionFree k (V ⧸ 𝔓) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj1
  have : Module.IsTorsionFree k (Ω P) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj2
  have : Algebra.IsIntegral k (V ⧸ 𝔓) := inferInstance
  have : Algebra.IsAlgebraic k (V ⧸ 𝔓) := Algebra.IsIntegral.isAlgebraic
  let f : (V ⧸ 𝔓) →ₐ[k] Ω P := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk 𝔓), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk 𝔓 (algebraMap R V r) =
      algebraMap k (V ⧸ 𝔓) (Ideal.Quotient.mk _ r) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, f.commutes]
  rfl

/-- In a valuation ring, among finitely many elements whose images under a ring hom `φ` are not all
zero, one with nonzero image divides all of them. -/
theorem exists_dvd_all_of_ne_zero [IsDomain V] [ValuationRing V] {L ι : Type*} [CommRing L]
    [IsDomain L] (φ : V →+* L) (a : ι → V) (T : Finset ι) {i₀ : ι} (hi₀ : i₀ ∈ T)
    (h0 : φ (a i₀) ≠ 0) : ∃ i ∈ T, φ (a i) ≠ 0 ∧ ∀ j ∈ T, a i ∣ a j := by
  classical
  obtain ⟨i, hi, hmin⟩ := UCHull.exists_dvd_all a (T.filter fun j => φ (a j) ≠ 0)
    ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, h0⟩⟩
  obtain ⟨hiT, hi0⟩ := Finset.mem_filter.mp hi
  refine ⟨i, hiT, hi0, fun j hj => ?_⟩
  by_cases hj0 : φ (a j) = 0
  · rcases ValuationRing.dvd_total (a i) (a j) with h | ⟨c, hc⟩
    · exact h
    · exact absurd (by rw [hc, map_mul, hj0, zero_mul]) hi0
  · exact hmin j (Finset.mem_filter.mpr ⟨hj, hj0⟩)

/-- **Dimension inequality from an integral valuation-ring extension.** If `R → V` is injective
and integral with `V` a valuation ring, then for primes `P ⊆ Q` of a finite-type `R`-algebra `A`,
`trdeg_{κ(Q ∩ R)} κ(Q) ≤ trdeg_{κ(P ∩ R)} κ(P)`. -/
theorem relTrdeg_le_of_le_of_valuationRing [IsDomain V] [ValuationRing V] [Algebra.FiniteType R A]
    (hRV : Function.Injective (algebraMap R V)) {P Q : Ideal A} [hP : P.IsPrime] [hQ : Q.IsPrime]
    (hPQ : P ≤ Q) : relTrdeg R Q ≤ relTrdeg R P := by
  classical
  obtain ⟨z, hind, -⟩ := exists_lift_basis (R := R) Q
  refine card_le_relTrdeg P ((algebraicIndependent_mk_iff P z).mpr fun G hG m₀ => ?_)
  by_contra hm₀
  let D := A ⧸ P
  obtain ⟨φV, hφVR⟩ := exists_ringHom hRV P
  let πA : A →+* Ω P := (algebraMap D (Ω P)).comp (Ideal.Quotient.mk P)
  have hπA : ∀ x : A, πA x = 0 ↔ x ∈ P := fun x => by
    simp only [πA, RingHom.comp_apply]
    rw [← map_zero (algebraMap D (Ω P)), (algebraMap_quot_injective P).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  -- Step 1: normalize `G` in `V`.
  set a : (Fin (relTrdeg R Q) →₀ ℕ) → V := fun n => algebraMap R V (G.coeff n) with ha
  have hφa : ∀ n, φV (a n) = πA (algebraMap R A (G.coeff n)) := fun n => hφVR _
  have hm₀s : m₀ ∈ G.support := MvPolynomial.mem_support_iff.mpr fun h => hm₀ (by
    rw [h, Ideal.mem_comap, map_zero]; exact P.zero_mem)
  obtain ⟨i₀, hi₀, hφ₀, hdvd⟩ := exists_dvd_all_of_ne_zero φV a G.support hm₀s (by
    rw [hφa, Ne, hπA]; exact hm₀)
  choose! c hc using hdvd
  have ha₀ : a i₀ ≠ 0 := fun h => hφ₀ (by rw [h, map_zero])
  have hc₀ : c i₀ = 1 := by
    have := hc i₀ hi₀
    exact (mul_right_eq_self₀.mp this.symm).resolve_right ha₀
  -- the relation in `Ω P`
  let w : (Fin (relTrdeg R Q) →₀ ℕ) → Ω P := fun n => ∏ i ∈ n.support, πA (z i) ^ n i
  have hrelF : ∑ n ∈ G.support, φV (c n) * w n = 0 := by
    have h0 : πA (MvPolynomial.aeval z G) = 0 := (hπA _).mpr hG
    rw [MvPolynomial.map_aeval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq] at h0
    have h1 : ∀ n ∈ G.support, (πA.comp (algebraMap R A)) (G.coeff n) * ∏ i ∈ n.support,
        πA (z i) ^ n i = φV (a i₀) * (φV (c n) * w n) := by
      intro n hn
      rw [RingHom.comp_apply, ← hφa, ← mul_assoc, ← map_mul, ← hc n hn]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum] at h0
    exact (mul_eq_zero.mp h0).resolve_left hφ₀
  -- Step 2: `D' = D[φV(V)] ⊆ Ω P` is integral over `D`; a prime of `D'` over `Q ⧸ P`.
  let D' : Subalgebra D (Ω P) := Algebra.adjoin D (Set.range φV)
  have hint : ∀ v : V, IsIntegral D (φV v) := by
    intro v
    refine IsIntegral.map_of_comp_eq ((Ideal.Quotient.mk P).comp (algebraMap R A)) φV ?_
      (Algebra.IsIntegral.isIntegral (R := R) v)
    ext r
    simp only [RingHom.comp_apply]
    rw [hφVR]
  have hD'int : Algebra.IsIntegral D D' := by
    refine ⟨fun y => ?_⟩
    have hle : D' ≤ integralClosure D (Ω P) :=
      Algebra.adjoin_le fun y hy => by
        obtain ⟨v, rfl⟩ := hy
        exact hint v
    exact (isIntegral_algHom_iff D'.val Subtype.val_injective).mp (hle y.property)
  let 𝔮 : Ideal D := Q.map (Ideal.Quotient.mk P)
  have h𝔮 : 𝔮.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hPQ)
  have hmem𝔮 : ∀ x : A, Ideal.Quotient.mk P x ∈ 𝔮 ↔ x ∈ Q := fun x => Ideal.mem_quotient_iff_mem hPQ
  obtain ⟨𝔮', -, h𝔮', h𝔮'u⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔮 (⊥ : Ideal D') (by
    intro x hx
    have h1 : algebraMap D D' x = 0 := hx
    have h2 : algebraMap D (Ω P) x = 0 := by
      have := congrArg Subtype.val h1
      simpa using this
    rw [(algebraMap_quot_injective P) (h2.trans (map_zero _).symm)]
    exact 𝔮.zero_mem)
  let ψ : V →+* D' := φV.codRestrict D' fun v => Algebra.subset_adjoin ⟨v, rfl⟩
  let θ : A →+* D' := (algebraMap D D').comp (Ideal.Quotient.mk P)
  have hzero : ∑ n ∈ G.support, ψ (c n) * ∏ i ∈ n.support, θ (z i) ^ n i = 0 := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
      SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, ZeroMemClass.coe_zero]
    exact hrelF
  have hψR : ∀ r : R, ψ (algebraMap R V r) = θ (algebraMap R A r) := fun r =>
    Subtype.ext (hφVR r)
  -- Step 3: reduce modulo `𝔮'`.
  have hθQ : 𝔮'.comap θ = Q := by
    ext x
    change Ideal.Quotient.mk P x ∈ Ideal.under D 𝔮' ↔ _
    rw [h𝔮'u]
    exact hmem𝔮 x
  let C := D' ⧸ 𝔮'
  have : IsDomain C := Ideal.Quotient.isDomain 𝔮'
  let κ : A ⧸ Q →+* C := Ideal.quotientMap 𝔮' θ hθQ.ge
  have hκ : Function.Injective κ := Ideal.quotientMap_injective' hθQ.le
  let k := R ⧸ Q.comap (algebraMap R A)
  let : Algebra k C := (κ.comp (algebraMap k (A ⧸ Q))).toAlgebra
  let κa : (A ⧸ Q) →ₐ[k] C := { κ with commutes' := fun _ => rfl }
  have hind' : AlgebraicIndependent k (κ ∘ Ideal.Quotient.mk Q ∘ z) := hind.map' (f := κa) hκ
  let ρ : V →+* C := (Ideal.Quotient.mk 𝔮').comp ψ
  let S : Subalgebra k C := Algebra.adjoin k (Set.range ρ)
  have hρint : ∀ v : V, IsIntegral k (ρ v) := by
    intro v
    refine IsIntegral.map_of_comp_eq (Ideal.Quotient.mk (Q.comap (algebraMap R A))) ρ ?_
      (Algebra.IsIntegral.isIntegral (R := R) v)
    ext r
    simp only [RingHom.comp_apply, ρ, hψR]
    rfl
  have hSint : Algebra.IsIntegral k S := by
    refine ⟨fun y => ?_⟩
    have hle : S ≤ integralClosure k C :=
      Algebra.adjoin_le fun y hy => by
        obtain ⟨v, rfl⟩ := hy
        exact hρint v
    exact (isIntegral_algHom_iff S.val Subtype.val_injective).mp (hle y.property)
  have hindS : AlgebraicIndependent S (κ ∘ Ideal.Quotient.mk Q ∘ z) :=
    hind'.extendScalars_of_isIntegral S
  let H : MvPolynomial (Fin (relTrdeg R Q)) S := ∑ n ∈ G.support,
    MvPolynomial.monomial n ⟨ρ (c n), Algebra.subset_adjoin ⟨c n, rfl⟩⟩
  have hH : MvPolynomial.aeval (κ ∘ Ideal.Quotient.mk Q ∘ z) H = 0 := by
    have hx : ∀ i, (κ ∘ Ideal.Quotient.mk Q ∘ z) i = Ideal.Quotient.mk 𝔮' (θ (z i)) :=
      fun i => Ideal.quotientMap_mk
    have := congrArg (Ideal.Quotient.mk 𝔮') hzero
    rw [map_zero, map_sum] at this
    rw [← this, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
    simp only [hx, map_pow]
    rfl
  have hH0 : H = 0 := (injective_iff_map_eq_zero _).mp hindS H hH
  have hcoef : H.coeff i₀ = 1 := by
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq, hi₀,
      ↓reduceIte, hc₀]
    exact Subtype.ext (by simp [ρ])
  have : Nontrivial C := Ideal.Quotient.nontrivial_iff.mpr h𝔮'.ne_top
  exact one_ne_zero (hcoef.symm.trans (by simp [hH0]))

/-- A valuation ring is a chain ring at every prime. -/
theorem locallyChain_of_valuationRing' [IsDomain V] [ValuationRing V] (q : Ideal V) [q.IsPrime] :
    LocallyChain q := fun a b => by
  rcases ValuationRing.dvd_total a b with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact ⟨1, one_notMem q, d, Or.inr (by rw [hd]; ring)⟩
  · exact ⟨1, one_notMem q, d, Or.inl (by rw [hd]; ring)⟩

/-- **Going-between from an integral valuation-ring extension.** If `R → V` is injective and
integral with `V` a valuation ring, `P ⊆ Q` are primes of an `R`-algebra `A`, and `𝔯` is a prime
of `R` between `P ∩ R` and `Q ∩ R`, then `𝔯 = Q' ∩ R` for a prime `P ⊆ Q' ⊆ Q`. -/
theorem exists_prime_between_of_valuationRing [IsDomain V] [ValuationRing V]
    (hRV : Function.Injective (algebraMap R V)) {P Q : Ideal A} [hP : P.IsPrime] [hQ : Q.IsPrime]
    (hPQ : P ≤ Q) (r : Ideal R) [hr : r.IsPrime] (hpr : P.comap (algebraMap R A) ≤ r)
    (hrq : r ≤ Q.comap (algebraMap R A)) :
    ∃ Q' : Ideal A, Q'.IsPrime ∧ P ≤ Q' ∧ Q' ≤ Q ∧ Q'.comap (algebraMap R A) = r := by
  let D := A ⧸ P
  obtain ⟨φV, hφVR⟩ := exists_ringHom hRV P
  let D' : Subalgebra D (Ω P) := Algebra.adjoin D (Set.range φV)
  have hint : ∀ v : V, IsIntegral D (φV v) := by
    intro v
    refine IsIntegral.map_of_comp_eq ((Ideal.Quotient.mk P).comp (algebraMap R A)) φV ?_
      (Algebra.IsIntegral.isIntegral (R := R) v)
    ext r
    simp only [RingHom.comp_apply]
    rw [hφVR]
  have hD'int : Algebra.IsIntegral D D' := by
    refine ⟨fun y => ?_⟩
    have hle : D' ≤ integralClosure D (Ω P) :=
      Algebra.adjoin_le fun y hy => by
        obtain ⟨v, rfl⟩ := hy
        exact hint v
    exact (isIntegral_algHom_iff D'.val Subtype.val_injective).mp (hle y.property)
  have hDinj : Function.Injective (algebraMap D D') := fun x y h =>
    algebraMap_quot_injective P (congrArg Subtype.val h)
  let 𝔮 : Ideal D := Q.map (Ideal.Quotient.mk P)
  have h𝔮 : 𝔮.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hPQ)
  have hmem𝔮 : ∀ x : A, Ideal.Quotient.mk P x ∈ 𝔮 ↔ x ∈ Q := fun x => Ideal.mem_quotient_iff_mem hPQ
  obtain ⟨𝔮', -, h𝔮', h𝔮'u⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔮 (⊥ : Ideal D') (by
    intro x hx
    rw [hDinj ((show algebraMap D D' x = 0 from hx).trans (map_zero _).symm)]
    exact 𝔮.zero_mem)
  let ψ : V →+* D' := φV.codRestrict D' fun v => Algebra.subset_adjoin ⟨v, rfl⟩
  let θ : A →+* D' := (algebraMap D D').comp (Ideal.Quotient.mk P)
  have hψθ : ψ.comp (algebraMap R V) = θ.comp (algebraMap R A) :=
    RingHom.ext fun r => Subtype.ext (hφVR r)
  have hθQ : 𝔮'.comap θ = Q := by
    ext x
    change Ideal.Quotient.mk P x ∈ Ideal.under D 𝔮' ↔ _
    rw [h𝔮'u]
    exact hmem𝔮 x
  have hθ0 : (⊥ : Ideal D').comap θ = P := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem]
    change algebraMap D D' (Ideal.Quotient.mk P x) = 0 ↔ _
    rw [← map_zero (algebraMap D D'), hDinj.eq_iff]
  -- the primes of `V` under `⊥` and `𝔮'`
  have hcomapR : ∀ I : Ideal D', (I.comap ψ).comap (algebraMap R V) =
      (I.comap θ).comap (algebraMap R A) := fun I => by
    rw [Ideal.comap_comap, Ideal.comap_comap, hψθ]
  have h0R : ((⊥ : Ideal D').comap ψ).comap (algebraMap R V) = P.comap (algebraMap R A) := by
    rw [hcomapR, hθ0]
  have hQR : (𝔮'.comap ψ).comap (algebraMap R V) = Q.comap (algebraMap R A) := by
    rw [hcomapR, hθQ]
  have htot := (ValuationRing.iff_ideal_total.mp (inferInstance : ValuationRing V)).total
  obtain ⟨r₀, -, hr₀, hr₀c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral r (⊥ : Ideal V) (by
    intro x hx
    have : algebraMap R V x = 0 := hx
    rw [hRV (this.trans (map_zero _).symm)]
    exact r.zero_mem)
  obtain ⟨rV, hrV, h0rV, hrV𝔮, hrVc⟩ : ∃ rV : Ideal V, rV.IsPrime ∧
      (⊥ : Ideal D').comap ψ ≤ rV ∧ rV ≤ 𝔮'.comap ψ ∧ rV.comap (algebraMap R V) = r := by
    by_cases h1 : r₀ ≤ (⊥ : Ideal D').comap ψ
    · refine ⟨_, Ideal.comap_isPrime (⊥ : Ideal D') ψ, le_rfl, Ideal.comap_mono bot_le, ?_⟩
      rw [h0R]
      refine le_antisymm hpr ?_
      rw [← hr₀c, ← h0R]
      exact Ideal.comap_mono h1
    by_cases h2 : 𝔮'.comap ψ ≤ r₀
    · refine ⟨_, Ideal.comap_isPrime 𝔮' ψ, Ideal.comap_mono bot_le, le_rfl, ?_⟩
      rw [hQR]
      refine le_antisymm ?_ hrq
      rw [← hr₀c, ← hQR]
      exact Ideal.comap_mono h2
    exact ⟨r₀, hr₀, (htot _ _).resolve_right h1, (htot _ _).resolve_left h2, hr₀c⟩
  let : Algebra V D' := ψ.toAlgebra
  have : IsDomain D' := inferInstance
  obtain ⟨Q'', hQ'', -, hQ''𝔮', hQ''c⟩ := UCPrufer.exists_prime_between (R := V) (A := D')
    (P := ⊥) (Q := 𝔮') bot_le (locallyChain_of_valuationRing' _) rV h0rV hrV𝔮
  refine ⟨Q''.comap θ, Ideal.comap_isPrime Q'' θ, ?_, ?_, ?_⟩
  · exact hθ0.symm.le.trans (Ideal.comap_mono bot_le)
  · exact (Ideal.comap_mono hQ''𝔮').trans hθQ.le
  · rw [← hcomapR]
    exact (congrArg (Ideal.comap (algebraMap R V)) hQ''c).trans hrVc

/-- The primes of `R` form a chain when `R` has an integral extension `V` that is a valuation
ring (lying over). -/
theorem le_total_of_valuationRing [IsDomain V] [ValuationRing V]
    (hRV : Function.Injective (algebraMap R V)) (a b : PrimeSpectrum R) : a ≤ b ∨ b ≤ a := by
  have hlo : ∀ p : PrimeSpectrum R, ∃ pV : Ideal V, pV.comap (algebraMap R V) = p.asIdeal :=
    fun p => by
      obtain ⟨pV, -, -, hpV⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal
        (⊥ : Ideal V) (by
          intro x hx
          have : algebraMap R V x = 0 := hx
          rw [hRV (this.trans (map_zero _).symm)]
          exact p.asIdeal.zero_mem)
      exact ⟨pV, hpV⟩
  obtain ⟨aV, haV⟩ := hlo a
  obtain ⟨bV, hbV⟩ := hlo b
  rcases (ValuationRing.iff_ideal_total.mp (inferInstance : ValuationRing V)).total aV bV with h | h
  · left
    change a.asIdeal ≤ b.asIdeal
    rw [← haV, ← hbV]
    exact Ideal.comap_mono h
  · right
    change b.asIdeal ≤ a.asIdeal
    rw [← haV, ← hbV]
    exact Ideal.comap_mono h

/-- In a ring whose primes form a chain, a covering `p ⋖ q` raises the height by exactly one. -/
theorem height_eq_of_covBy_of_total (htot : ∀ a b : PrimeSpectrum R, a ≤ b ∨ b ≤ a)
    {p q : PrimeSpectrum R} (h : p ⋖ q) : Order.height q = Order.height p + 1 := by
  refine le_antisymm ?_ (Order.height_add_one_le h.1)
  rw [Order.height_eq_iSup_lt_height q]
  refine iSup₂_le fun y hy => ?_
  gcongr
  rcases htot y p with h1 | h1
  · exact h1
  · rcases h1.lt_or_eq with h2 | h2
    · exact absurd hy (h.2 h2)
    · exact le_of_eq h2.symm

/-- **Catenarity of finite-type algebras.** If `R → V` is injective and integral with `V` a
valuation ring and every prime of `R` has finite height, every finite-type `R`-algebra is
catenary.  Same grading as `UCPrufer.isCatenaryOrder_of_locallyChain_of_height_ne_top`, with the
dimension inequality and going-between supplied by `V`. -/
theorem isCatenaryOrder_of_valuationRing [IsDomain V] [ValuationRing V] [Algebra.FiniteType R A]
    (hRV : Function.Injective (algebraMap R V)) (hfin : ∀ x : PrimeSpectrum R, Order.height x ≠ ⊤) :
    IsCatenaryOrder (PrimeSpectrum A) := by
  classical
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := R) (A := A)
  set f := algebraMap R A
  let H : PrimeSpectrum A → ℕ := fun P => (Order.height (PrimeSpectrum.comap f P)).toNat
  let g : PrimeSpectrum A → ℕ := fun P => H P + (t.card - relTrdeg R P.asIdeal)
  have hbound : ∀ P : PrimeSpectrum A, relTrdeg R P.asIdeal ≤ t.card :=
    fun P => relTrdeg_le_card P.asIdeal t ht
  have hcmono : ∀ P Q : PrimeSpectrum A, P ≤ Q → PrimeSpectrum.comap f P ≤ PrimeSpectrum.comap f Q :=
    fun P Q h => Ideal.comap_mono (f := f) h
  have Hlt : ∀ P Q : PrimeSpectrum A, PrimeSpectrum.comap f P < PrimeSpectrum.comap f Q →
      H P < H Q := by
    intro P Q h
    have h1 := Order.height_strictMono h (lt_top_iff_ne_top.mpr (hfin _))
    simp only [H]
    rw [← ENat.natCast_toNat (hfin (PrimeSpectrum.comap f P)),
      ← ENat.natCast_toNat (hfin (PrimeSpectrum.comap f Q))] at h1
    exact_mod_cast h1
  have hcov : ∀ P Q : PrimeSpectrum A, P ⋖ Q → g Q = g P + 1 := by
    intro P Q hPQ
    have hle : P.asIdeal ≤ Q.asIdeal := hPQ.1.le
    have hbetw : ∀ Q' : Ideal A, Q'.IsPrime → P.asIdeal ≤ Q' → Q' ≤ Q.asIdeal →
        Q' ≠ P.asIdeal → Q' = Q.asIdeal := by
      intro Q' hQ' h1 h2 h3
      by_contra h4
      exact hPQ.2 (c := ⟨Q', hQ'⟩)
        (lt_of_le_of_ne h1 fun h => h3 (congrArg PrimeSpectrum.asIdeal h).symm)
        (lt_of_le_of_ne h2 fun h => h4 (congrArg PrimeSpectrum.asIdeal h))
    rcases (hcmono P Q hPQ.1.le).eq_or_lt with heq | hlt
    · have hc : Q.asIdeal.comap f = P.asIdeal.comap f := (congrArg PrimeSpectrum.asIdeal heq).symm
      have hH : H Q = H P := by simp only [H, heq]
      have h1 := relTrdeg_lt_of_lt_of_comap_eq (R := R) (P := P.asIdeal) (Q := Q.asIdeal) hPQ.1 hc
      obtain ⟨x, hxQ, hxP⟩ := exists_mem_notMem_of_lt (show P.asIdeal < Q.asIdeal from hPQ.1)
      have h2 := relTrdeg_le_add_of_minimal (R := R) hle {x} (by simpa using hxQ)
        fun Q' hQ' h1 h2 _ h4 => hbetw Q' hQ' h1 h2 fun h => hxP (h ▸ h4 (by simp))
      have := hbound P
      have := hbound Q
      simp only [g, hH, Finset.card_singleton] at h2 ⊢
      omega
    · have hcov' : PrimeSpectrum.comap f P ⋖ PrimeSpectrum.comap f Q := by
        refine ⟨hlt, fun r h1 h2 => ?_⟩
        obtain ⟨Q', hQ', hPQ', hQ'Q, hQ'c⟩ :=
          exists_prime_between_of_valuationRing hRV hle r.asIdeal h1.le h2.le
        have hne1 : Q' ≠ P.asIdeal := by
          rintro rfl
          exact h1.ne (PrimeSpectrum.ext hQ'c)
        have hne2 : Q' ≠ Q.asIdeal := by
          rintro rfl
          exact h2.ne (PrimeSpectrum.ext hQ'c.symm)
        exact hne2 (hbetw Q' hQ' hPQ' hQ'Q hne1)
      have hH : H Q = H P + 1 := by
        simp only [H]
        rw [height_eq_of_covBy_of_total (le_total_of_valuationRing hRV) hcov',
          ENat.toNat_add (hfin _) (by simp)]
        simp
      have h1 := relTrdeg_le_of_le_of_valuationRing hRV hle
      have h2 := relTrdeg_le_add_of_minimal (R := R) hle ∅ (by simp)
        fun Q' hQ' h1 h2 h3 _ => by
          refine hbetw Q' hQ' h1 h2 ?_
          rintro rfl
          apply hlt.ne
          refine PrimeSpectrum.ext (le_antisymm (Ideal.comap_mono hle) fun r hr => ?_)
          exact h3 r hr
      have := hbound P
      have := hbound Q
      simp only [g, hH, Finset.card_empty, add_zero] at h2 ⊢
      omega
  refine isCatenaryOrder_of_grade g ?_ hcov
  intro P Q hPQ
  have hle : P.asIdeal ≤ Q.asIdeal := hPQ.le
  rcases (hcmono P Q hPQ.le).eq_or_lt with heq | hlt
  · have hc : Q.asIdeal.comap f = P.asIdeal.comap f := (congrArg PrimeSpectrum.asIdeal heq).symm
    have hH : H Q = H P := by simp only [H, heq]
    have h1 := relTrdeg_lt_of_lt_of_comap_eq (R := R) (P := P.asIdeal) (Q := Q.asIdeal) hPQ hc
    have := hbound P
    simp only [g, hH]
    omega
  · have h1 := Hlt P Q hlt
    have h2 := relTrdeg_le_of_le_of_valuationRing hRV hle
    have := hbound P
    simp only [g]
    omega

end Embed

/-- **Universal catenarity from an integral valuation-ring extension.** Let `R → V` be injective
and integral, with `V` a valuation ring, and let every prime of `R` have finite height.  Then `R`
is universally catenary.  (The primes of `V` over a prime of `R` are unique, so the height
condition of A. Bouvier, D. E. Dobbs, M. Fontana, *Universally catenarian integral domains*,
Adv. Math. 72 (1988), Thm 6.1, holds trivially; the proof here is self-contained.) -/
theorem isUniversallyCatenaryRing_of_valuationRing {R : Type u} (V : Type*) [CommRing R]
    [CommRing V] [IsDomain V] [ValuationRing V] [Algebra R V] [Algebra.IsIntegral R V]
    (hRV : Function.Injective (algebraMap R V)) (hfin : ∀ x : PrimeSpectrum R, Order.height x ≠ ⊤) :
    IsUniversallyCatenaryRing R :=
  fun _ _ _ _ => isCatenaryOrder_of_valuationRing (V := V) hRV hfin

end IntegralValuationUC
end DartLean
