module

public import DartLean.Slop.Excellence.JacobianExcellent
public import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

universe u

open IsLocalRing Polynomial

namespace DartLean

attribute [local instance 2000] Ring.toIntAlgebra

/-! # The weak Jacobian condition from enough derivations (Matsumura, *Commutative Algebra*,
Theorems 98 and 100)

* `exists_mul_derivation_eq_zero_of_isIntegral` — if `D` is a `B`-derivation of a `ℚ`-algebra `S`
  and `a ∈ S` is integral over `B`, then `D a` is killed by some nonzero element of `S` (take a
  polynomial of least degree with nonzero leading coefficient killing `a`; its derivative does not
  kill `a`).
* `derivation_eq_zero_of_mem_minimalPrimes_of_finite` — **Matsumura Th. 98**: in a Noetherian
  local domain `A` containing a field `k` of characteristic zero with residue field finite over
  `k`, a `k`-derivation killing a system of
  parameters is zero.  The proof passes to the completion `Â`, which is finite over the power series
  ring in the parameters (Cohen, Stacks 032D), on which the extended derivation vanishes.
* `exists_jacobian_data_of_derivations`, `hasWeakJacobianCondition_of_derivations_of_finite` —
  **Matsumura Th. 100 (i)**: a Noetherian local ring `R` containing a field `k` of characteristic
  zero, with residue field finite over `k`, `dim R ≤ n`, and derivations `∂₁, …, ∂_n` over `k`
  with elements `x₁, …, x_n` such that `∂_i x_j = δ_ij` satisfies `(WJ)`, with Jacobian
  derivations that are `R`-linear combinations of the `∂ᵢ`.  The `_of_finite`-free names are the
  special case of a coefficient field (`k` maps onto the residue field).
-/

section Integral

/-- If `D` is a `B`-derivation of a ring `S` in which every positive integer is invertible, and
`a` is integral over `B`, then `z * D a = 0` for some `z ≠ 0`. -/
theorem exists_mul_derivation_eq_zero_of_isIntegral {B S : Type*} [CommRing B] [CommRing S]
    [Nontrivial S] [Algebra B S] (hS : ∀ m : ℕ, m ≠ 0 → IsUnit (m : S)) (D : Derivation B S S)
    {a : S} (ha : IsIntegral B a) : ∃ z : S, z ≠ 0 ∧ z * D a = 0 := by
  classical
  let good : B[X] → Prop := fun p ↦ aeval a p = 0 ∧ algebraMap B S (p.coeff p.natDegree) ≠ 0
  have hex : ∃ m, ∃ p : B[X], good p ∧ p.natDegree = m := by
    obtain ⟨p, hmon, hp⟩ := ha
    refine ⟨_, p, ⟨hp, ?_⟩, rfl⟩
    rw [← Polynomial.leadingCoeff, hmon.leadingCoeff, map_one]
    exact one_ne_zero
  set m := Nat.find hex with hm
  obtain ⟨p, ⟨hp0, hplead⟩, hpdeg⟩ := Nat.find_spec hex
  have hmin : ∀ q : B[X], good q → m ≤ q.natDegree := fun q hq ↦
    Nat.find_min' hex ⟨q, hq, rfl⟩
  have hdeg_pos : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, aeval_C] at hp0
    rw [h0] at hplead
    exact hplead hp0
  refine ⟨aeval a (derivative p), ?_, ?_⟩
  · intro hz
    have hcoeff : (derivative p).coeff (p.natDegree - 1) = p.coeff p.natDegree * p.natDegree := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hdeg_pos)]
      push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hdeg_pos)]
      ring
    have hne : algebraMap B S ((derivative p).coeff (p.natDegree - 1)) ≠ 0 := by
      rw [hcoeff, map_mul, map_natCast]
      intro h
      apply hplead
      obtain ⟨u, hu⟩ := hS _ hdeg_pos
      have := congrArg (· * (↑u⁻¹ : S)) h
      simpa [← hu, mul_assoc] using this
    have hdeg' : (derivative p).natDegree = p.natDegree - 1 := by
      refine le_antisymm (Polynomial.natDegree_derivative_le p) ?_
      refine Polynomial.le_natDegree_of_ne_zero fun h ↦ hne ?_
      rw [h, map_zero]
    have := hmin (derivative p) ⟨hz, by rwa [hdeg']⟩
    omega
  · have h := D.map_aeval p a
    rw [hp0, D.map_zero, smul_eq_mul] at h
    exact h.symm

end Integral

section Th98

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A]
  [IsNoetherianRing A] [Algebra k A]

open MvPowerSeries in
/-- **Matsumura, *Commutative Algebra*, Theorem 98** (the form used in Theorem 100): let `A` be a
Noetherian local domain containing a field `k` of characteristic zero, with residue field finite
over `k` (Matsumura: algebraic over `k`), and `y₁, …, y_d` elements generating an ideal with radical `𝔪`.  A derivation of `A` killing
`k` and all `yᵢ` is zero.

Proof: extend `D` to the completion `Â` (Stacks 07PE); `Â` is finite over the image of
`k⟦Y₁,…,Y_d⟧`, `Yᵢ ↦ yᵢ` (Stacks 032D, `finite_of_mvPowerSeries_eval_of_finite`); the extended derivation
kills that image (it kills `k` and the `yᵢ`, and `Â` is `𝔪̂`-adically separated), so for `a ∈ A`
some nonzero `z ∈ Â` has `z · D a = 0` (`exists_mul_derivation_eq_zero_of_isIntegral`); as `Â` is
flat over the domain `A`, `D a = 0`. -/
theorem derivation_eq_zero_of_mem_minimalPrimes_of_finite
    (hres : Module.Finite k (ResidueField A))
    {d : ℕ} (y : Fin d → A) (hsop : maximalIdeal A ∈ (Ideal.span (Set.range y)).minimalPrimes)
    (D : Derivation ℤ A A) (hk : ∀ c, D (algebraMap k A c) = 0) (hy : ∀ i, D (y i) = 0) :
    D = 0 := by
  classical
  set Ah := localCompletion A
  set ι := algebraMap A Ah
  set c : k →+* Ah := ι.comp (algebraMap k A) with hc
  have : IsLocalHom c := isLocalHom_of_field c
  have : IsAdicComplete (maximalIdeal k) k := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
  have hmap : maximalIdeal Ah = (maximalIdeal A).map ι := AdicCompletion.maximalIdeal_eq_map
  have hres' : ((IsLocalRing.residue Ah).comp c).Finite := by
    have h : (IsLocalRing.residue Ah).comp c =
        (ResidueField.map ι).comp (algebraMap k (ResidueField A)) := by
      rw [hc, ← RingHom.comp_assoc, ← ResidueField.map_comp_residue, RingHom.comp_assoc]
      rfl
    rw [h]
    exact (RingHom.Finite.of_surjective _ (AdicCompletion.residueField_map_bijective A).2).comp
      (RingHom.finite_algebraMap.mpr hres)
  set t : Fin d → Ah := fun i ↦ ι (y i) with ht
  have hyle : Ideal.span (Set.range y) ≤ maximalIdeal A := hsop.1.2
  have htm : ∀ i, t i ∈ maximalIdeal Ah := fun i ↦
    hmap ▸ Ideal.mem_map_of_mem _ (hyle (Ideal.subset_span ⟨i, rfl⟩))
  -- the ideal `(t)` of `Â` is `𝔪̂`-primary
  have hrad : maximalIdeal A ≤ (Ideal.span (Set.range y)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun Q ⟨hQ, hQp⟩ ↦ ?_
    obtain ⟨Q', hQ'min, hQ'le⟩ := Ideal.exists_minimalPrimes_le hQ
    have hQ'p : Q'.IsPrime := hQ'min.1.1
    have : Q' = maximalIdeal A := by
      refine le_antisymm (IsLocalRing.le_maximalIdeal hQ'p.ne_top) ?_
      exact hsop.2 ⟨hQ'p, hQ'min.1.2⟩ (IsLocalRing.le_maximalIdeal hQ'p.ne_top)
    rw [← this]; exact hQ'le
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (IsNoetherian.noetherian _)
  have htspan : Ideal.span (Set.range t) = (Ideal.span (Set.range y)).map ι := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  have hsop' : maximalIdeal Ah ∈ (Ideal.span (Set.range t) ⊔
      (maximalIdeal k).map c).minimalPrimes := by
    rw [IsLocalRing.maximalIdeal_eq_bot (R := k), Ideal.map_bot, sup_bot_eq]
    refine ⟨⟨inferInstance, ?_⟩, fun Q ⟨hQ, hQle⟩ hQm ↦ ?_⟩
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact htm i
    · have hpow : maximalIdeal Ah ^ N ≤ Q := by
        rw [hmap, ← Ideal.map_pow]
        exact (Ideal.map_mono hN).trans (htspan ▸ hQle)
      exact hQ.le_of_pow_le hpow
  have hart := IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ hsop'
  obtain ⟨F, hFC0, hFX⟩ := MvPowerSeries.exists_ringHom_of_isAdicComplete
    (I := maximalIdeal Ah) c htm
  have hFC : ∀ x, F (MvPowerSeries.C x) = c x := fun x => RingHom.congr_fun hFC0 x
  have hfin : F.Finite := finite_of_mvPowerSeries_eval_of_finite c hres' t htm hart F hFC hFX
  -- the extended derivation
  set Dh : Derivation ℤ Ah Ah := derivAdicCompletion D (maximalIdeal A)
  have hDh : ∀ a, Dh (ι a) = ι (D a) := fun a ↦ derivAdicCompletion_algebraMap D _ a
  have hDhc : ∀ x, Dh (c x) = 0 := fun x ↦ by
    rw [hc, RingHom.comp_apply, hDh, hk, map_zero]
  have hDht : ∀ i, Dh (t i) = 0 := fun i ↦ by rw [ht, hDh, hy, map_zero]
  have hpowmem : ∀ n (b : MvPowerSeries (Fin d) k), Dh (F b) ∈ maximalIdeal Ah ^ n := by
    intro n
    induction n with
    | zero => intro b; simp
    | succ n ih =>
      intro b
      have hb : b - MvPowerSeries.C (MvPowerSeries.constantCoeff b) ∈
          maximalIdeal (MvPowerSeries (Fin d) k) := by
        rw [MvPowerSeries.mem_maximalIdeal_iff]
        simp
      rw [MvPowerSeries.maximalIdeal_eq_span_range_X, Ideal.mem_span_range_iff_exists_fun] at hb
      obtain ⟨e, he⟩ := hb
      have hbe : b = MvPowerSeries.C (MvPowerSeries.constantCoeff b) +
          ∑ i, e i * MvPowerSeries.X i := by rw [he]; ring
      rw [hbe, map_add, map_sum, Dh.map_add, hFC, hDhc, zero_add, map_sum]
      refine Ideal.sum_mem _ fun i _ ↦ ?_
      rw [map_mul, Dh.leibniz, hFX, hDht, smul_zero, zero_add, smul_eq_mul, pow_succ']
      exact Ideal.mul_mem_mul (htm i) (ih _)
  have hFzero : ∀ b, Dh (F b) = 0 := by
    intro b
    refine IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal Ah) Ah) _ fun n ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact hpowmem n b
  -- `Dh` as a derivation over the power series ring
  let : Algebra (MvPowerSeries (Fin d) k) Ah := F.toAlgebra
  let D' : Derivation (MvPowerSeries (Fin d) k) Ah Ah := Derivation.mk'
    { toFun := Dh
      map_add' := Dh.map_add
      map_smul' := fun b x ↦ by
        rw [Algebra.smul_def, RingHom.id_apply, Dh.leibniz, smul_eq_mul, smul_eq_mul,
          RingHom.algebraMap_toAlgebra, hFzero, mul_zero, add_zero, Algebra.smul_def,
          RingHom.algebraMap_toAlgebra] }
    (fun a b ↦ Dh.leibniz a b)
  have hD' : ∀ x, D' x = Dh x := fun _ ↦ rfl
  have hS : ∀ m : ℕ, m ≠ 0 → IsUnit (m : Ah) := fun m hm ↦ by
    rw [← map_natCast c m]
    exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hm)).map c
  ext a
  rw [zero_apply]
  have hint : IsIntegral (MvPowerSeries (Fin d) k) (ι a) := hfin.to_isIntegral (ι a)
  obtain ⟨z, hz0, hz⟩ := exists_mul_derivation_eq_zero_of_isIntegral hS D' hint
  rw [hD', hDh] at hz
  by_contra hDa
  have hreg : IsSMulRegular Ah (D a) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hDa)
  apply hz0
  apply hreg
  change (D a) • z = (D a) • (0 : Ah)
  rw [smul_zero, Algebra.smul_def, mul_comm]
  exact hz

omit [CharZero k] [IsDomain A] [IsNoetherianRing A] in
/-- A coefficient field `k` (every element is congruent to an element of `k` modulo `𝔪`) makes
the residue field a finite (indeed one-dimensional) `k`-module. -/
theorem module_finite_residueField_of_forall_sub_mem
    (hres : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ maximalIdeal A) :
    Module.Finite k (ResidueField A) :=
  Module.Finite.of_surjective (Algebra.linearMap k (ResidueField A)) fun z ↦ by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨c, hc⟩ := hres a
    exact ⟨c, (Ideal.Quotient.eq.2 hc).symm⟩

/-- `derivation_eq_zero_of_mem_minimalPrimes_of_finite` when `k` maps onto the residue field. -/
theorem derivation_eq_zero_of_mem_minimalPrimes
    (hres : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ maximalIdeal A)
    {d : ℕ} (y : Fin d → A) (hsop : maximalIdeal A ∈ (Ideal.span (Set.range y)).minimalPrimes)
    (D : Derivation ℤ A A) (hk : ∀ c, D (algebraMap k A c) = 0) (hy : ∀ i, D (y i) = 0) :
    D = 0 :=
  derivation_eq_zero_of_mem_minimalPrimes_of_finite
    (module_finite_residueField_of_forall_sub_mem hres) y hsop D hk hy

end Th98

section Quotient

variable {R : Type*} [CommRing R]

/-- A derivation of `R` mapping an ideal `P` into itself descends to `R ⧸ P`. -/
noncomputable def derivQuotient (D : Derivation ℤ R R) (P : Ideal R) (h : ∀ x ∈ P, D x ∈ P) :
    Derivation ℤ (R ⧸ P) (R ⧸ P) :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      (QuotientAddGroup.lift P.toAddSubgroup
        ((Ideal.Quotient.mk P).toAddMonoidHom.comp D.toAddMonoidHom) fun x hx ↦ by
          simpa [Ideal.Quotient.eq_zero_iff_mem] using h x hx))
    (fun a b ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      change Ideal.Quotient.mk P (D (a * b)) = _
      rw [D.leibniz]
      simp only [smul_eq_mul, map_add, map_mul]
      rfl)

theorem derivQuotient_mk (D : Derivation ℤ R R) (P : Ideal R) (h : ∀ x ∈ P, D x ∈ P) (x : R) :
    derivQuotient D P h (Ideal.Quotient.mk P x) = Ideal.Quotient.mk P (D x) := rfl

end Quotient

section Th100

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [Algebra k R] {n : ℕ} (δ : Fin n → Derivation ℤ R R)

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- The combination `∑ᵢ wᵢ ∂ᵢ`. -/
theorem sum_smul_derivation_apply (w : Fin n → R) (x : R) :
    (∑ i, w i • δ i) x = ∑ i, w i * δ i x := by
  have h : ⇑(∑ i, w i • δ i) = ∑ i, ⇑(w i • δ i) :=
    map_sum (FunLike.coeAddMonoidHom (Derivation ℤ R R)) _ _
  rw [h, Finset.sum_apply]
  simp

omit [CharZero k] [IsNoetherianRing R] in
/-- The residue field of a quotient `R ⧸ P` of a local `k`-algebra `R` is a quotient of that of
`R`, so it is finite over `k` when that of `R` is. -/
theorem module_finite_residueField_quotient (hres : Module.Finite k (ResidueField R))
    (P : Ideal R) [IsLocalRing (R ⧸ P)] : Module.Finite k (ResidueField (R ⧸ P)) := by
  have : IsLocalHom (Ideal.Quotient.mkₐ k P) :=
    ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective).map_nonunit⟩
  refine Module.Finite.of_surjective (ResidueField.mapAlgHom (Ideal.Quotient.mkₐ k P)).toLinearMap
    fun z ↦ ?_
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨IsLocalRing.residue R a, rfl⟩

/-- The kernel step of Matsumura Th. 100: with `P = (g₁, …, g_m)` prime, `A = R ⧸ P`, `K = Frac A`,
and `y = (ỹ mod P)` a system of parameters of `A`, a vector `w ∈ Kⁿ` with
`∑ᵢ wᵢ ∂ᵢ gⱼ ≡ 0` and `∑ᵢ wᵢ ∂ᵢ ỹₗ ≡ 0 (mod P)` for all `j, l` is zero: clearing denominators,
`∑ wᵢ ∂ᵢ` preserves `P`, descends to a `k`-derivation of `A` killing `y`, hence vanishes
(`derivation_eq_zero_of_mem_minimalPrimes`), and it sends `xᵢ` to `wᵢ`. -/
theorem wj_eq_zero_of_mulVec_eq_zero_of_finite
    (hres : Module.Finite k (ResidueField R))
    (hδk : ∀ i c, δ i (algebraMap k R c) = 0) (x : Fin n → R)
    (hδx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (P : Ideal R) [hP : P.IsPrime] [IsLocalRing (R ⧸ P)] {m : ℕ} (g : Fin m → R)
    (hg : Ideal.span (Set.range g) = P) {d : ℕ} (yt : Fin d → R)
    (hsop : maximalIdeal (R ⧸ P) ∈
      (Ideal.span (Set.range fun l ↦ Ideal.Quotient.mk P (yt l))).minimalPrimes)
    (w : Fin n → FractionRing (R ⧸ P))
    (hM : ∀ j, ∑ i, algebraMap (R ⧸ P) (FractionRing (R ⧸ P))
      (Ideal.Quotient.mk P (δ i (g j))) * w i = 0)
    (hN : ∀ l, ∑ i, algebraMap (R ⧸ P) (FractionRing (R ⧸ P))
      (Ideal.Quotient.mk P (δ i (yt l))) * w i = 0) :
    w = 0 := by
  classical
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  -- clear denominators
  obtain ⟨⟨e, he⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (R ⧸ P))
    Finset.univ w
  choose w0 hw0 using fun i ↦ hint i (Finset.mem_univ i)
  choose wt hwt using fun i ↦ Ideal.Quotient.mk_surjective (I := P) (w0 i)
  set Dt : Derivation ℤ R R := ∑ i, wt i • δ i with hDt
  have hDt_apply : ∀ z, Dt z = ∑ i, wt i * δ i z := fun z ↦ sum_smul_derivation_apply δ wt z
  have hinjK : Function.Injective (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))) := IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P))
  -- `ψ (Dt z) = e * ∑ ψ(∂ᵢ z) wᵢ`
  have hψ : ∀ z, algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) ((Ideal.Quotient.mk P) (Dt z)) =
      algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) e * ∑ i, algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) ((Ideal.Quotient.mk P) (δ i z)) * w i := by
    intro z
    rw [hDt_apply, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, hwt, hw0, Algebra.smul_def]
    ring
  have hDtg : ∀ j, Dt (g j) ∈ P := by
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hinjK
    rw [hψ, hM, mul_zero, map_zero]
  have hDtP : ∀ z ∈ P, Dt z ∈ P := by
    intro z hz
    rw [← hg] at hz
    refine Submodule.span_induction (p := fun z _ ↦ Dt z ∈ P) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact P.add_mem ha hb)
      (fun a b hbs hb ↦ ?_) hz
    · rintro _ ⟨j, rfl⟩; exact hDtg j
    · have hbP : b ∈ P := hg ▸ hbs
      rw [smul_eq_mul, Dt.leibniz, smul_eq_mul, smul_eq_mul]
      exact P.add_mem (P.mul_mem_left _ hb) (P.mul_mem_right _ hbP)
  set Dbar := derivQuotient Dt P hDtP
  have hDbark : ∀ c, Dbar (algebraMap k (R ⧸ P) c) = 0 := by
    intro c
    change (Ideal.Quotient.mk P) (Dt (algebraMap k R c)) = 0
    rw [hDt_apply]
    simp [hδk]
  have hDbary : ∀ l, Dbar ((Ideal.Quotient.mk P) (yt l)) = 0 := by
    intro l
    change (Ideal.Quotient.mk P) (Dt (yt l)) = 0
    apply hinjK
    rw [hψ, hN, mul_zero, map_zero]
  have hD0 : Dbar = 0 := derivation_eq_zero_of_mem_minimalPrimes_of_finite
    (module_finite_residueField_quotient hres P) _ hsop Dbar hDbark hDbary
  funext i
  have h1 : Dbar (Ideal.Quotient.mk P (x i)) = Ideal.Quotient.mk P (wt i) := by
    change Ideal.Quotient.mk P (Dt (x i)) = _
    rw [hDt_apply]
    simp [hδx]
  rw [hD0, zero_apply, hwt] at h1
  have h2 := hw0 i
  rw [← h1, map_zero, Algebra.smul_def] at h2
  have he0 : algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) e ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors he
  exact (mul_eq_zero.mp h2.symm).resolve_left he0

/-- `wj_eq_zero_of_mulVec_eq_zero_of_finite` when `k` maps onto the residue field. -/
theorem wj_eq_zero_of_mulVec_eq_zero
    (hres : ∀ a : R, ∃ c : k, a - algebraMap k R c ∈ maximalIdeal R)
    (hδk : ∀ i c, δ i (algebraMap k R c) = 0) (x : Fin n → R)
    (hδx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (P : Ideal R) [hP : P.IsPrime] [IsLocalRing (R ⧸ P)] {m : ℕ} (g : Fin m → R)
    (hg : Ideal.span (Set.range g) = P) {d : ℕ} (yt : Fin d → R)
    (hsop : maximalIdeal (R ⧸ P) ∈
      (Ideal.span (Set.range fun l ↦ Ideal.Quotient.mk P (yt l))).minimalPrimes)
    (w : Fin n → FractionRing (R ⧸ P))
    (hM : ∀ j, ∑ i, algebraMap (R ⧸ P) (FractionRing (R ⧸ P))
      (Ideal.Quotient.mk P (δ i (g j))) * w i = 0)
    (hN : ∀ l, ∑ i, algebraMap (R ⧸ P) (FractionRing (R ⧸ P))
      (Ideal.Quotient.mk P (δ i (yt l))) * w i = 0) :
    w = 0 :=
  wj_eq_zero_of_mulVec_eq_zero_of_finite δ (module_finite_residueField_of_forall_sub_mem hres)
    hδk x hδx P g hg yt hsop w hM hN

/-- **Matsumura, *Commutative Algebra*, Theorem 100 (i)**, in explicit form: let `R` be a
Noetherian local ring containing a field `k` of characteristic zero with residue field finite over
`k`, with
`dim R ≤ n`, and let `∂₁, …, ∂_n` be derivations of `R` killing `k`, with elements
`x₁, …, x_n` such that `∂ᵢ xⱼ = δᵢⱼ`.  Then `R` satisfies the weak Jacobian condition `(WJ)`,
with Jacobian derivations of the form `∑ₗ w_{jl} ∂ₗ` (`w_{jl} ∈ R`): every prime `P` carries
`r ≥ ht P` elements `fᵢ ∈ P` with `det ((∑ₗ w_{jl} ∂ₗ) fᵢ) ∉ P`.

For a prime `P = (g₁, …, g_m)` put `A = R ⧸ P`, `K = Frac A` and `M = (∂ᵢ gⱼ mod P) ∈ K^{m × n}`.
By `wj_eq_zero_of_mulVec_eq_zero`, `ker M` meets the kernel of the `d × n` matrix
`(∂ᵢ ỹₗ mod P)` (`y` a system of parameters of `A`, `d = dim A`) trivially, so
`n - rank M ≤ d ≤ n - ht P`.  From `rank M ≥ ht P` we read off `r = rank M` elements
`fₐ ∈ P` and derivations `D_b` (linear combinations of the `gⱼ` and of the `∂ᵢ`) whose Jacobian
matrix is `ε² · 1` modulo `P` for some `ε ≠ 0`. -/
theorem exists_jacobian_data_of_derivations
    (hres : Module.Finite k (ResidueField R))
    (hdim : ringKrullDim R ≤ n)
    (hδk : ∀ i c, δ i (algebraMap k R c) = 0) (x : Fin n → R)
    (hδx : ∀ i j, δ i (x j) = if i = j then 1 else 0) (P : Ideal R) [hP : P.IsPrime] :
    ∃ (r : ℕ) (f : Fin r → R) (w : Fin r → Fin n → R), (∀ i, f i ∈ P) ∧
      (Matrix.of fun i j ↦ (∑ l, w j l • δ l) (f i)).det ∉ P ∧ P.height ≤ r := by
  classical
  have : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
  have : IsLocalRing (R ⧸ P) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  set ψ : R →+* FractionRing (R ⧸ P) :=
    (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mk P) with hψdef
  have hψP : ∀ z, ψ z = 0 ↔ z ∈ P := by
    intro z
    rw [hψdef, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  -- generators of `P`
  obtain ⟨gs, hgs⟩ := (inferInstance : IsNoetherianRing R).noetherian P
  set m := gs.card
  let g : Fin m → R := fun j ↦ (gs.equivFin.symm j : R)
  have hgrange : Set.range g = (gs : Set R) := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩; exact (gs.equivFin.symm j).property
    · intro hz; exact ⟨gs.equivFin ⟨z, hz⟩, by simp [g]⟩
  have hg : Ideal.span (Set.range g) = P := by rw [hgrange]; exact hgs
  have hgP : ∀ j, g j ∈ P := fun j ↦ hg ▸ Ideal.subset_span ⟨j, rfl⟩
  -- a system of parameters of `R ⧸ P`
  obtain ⟨ys, hys, hyscard⟩ :=
    Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal (R ⧸ P))
  set d := ys.card
  choose yt hyt using fun l : Fin d ↦
    Ideal.Quotient.mk_surjective (I := P) (ys.equivFin.symm l : R ⧸ P)
  have hyrange : Set.range (fun l ↦ Ideal.Quotient.mk P (yt l)) = (ys : Set (R ⧸ P)) := by
    ext z
    constructor
    · rintro ⟨l, rfl⟩; simp only [hyt]; exact (ys.equivFin.symm l).property
    · intro hz; exact ⟨ys.equivFin ⟨z, hz⟩, by simp [hyt]⟩
  have hsop : maximalIdeal (R ⧸ P) ∈
      (Ideal.span (Set.range fun l ↦ Ideal.Quotient.mk P (yt l))).minimalPrimes := by
    rw [hyrange]; exact hys
  -- the two Jacobian matrices over `K`
  let M : Matrix (Fin m) (Fin n) (FractionRing (R ⧸ P)) := Matrix.of fun j i ↦ ψ (δ i (g j))
  let Nm : Matrix (Fin d) (Fin n) (FractionRing (R ⧸ P)) := Matrix.of fun l i ↦ ψ (δ i (yt l))
  have hker : ∀ w, M.mulVec w = 0 → Nm.mulVec w = 0 → w = 0 := by
    intro w h1 h2
    refine wj_eq_zero_of_mulVec_eq_zero_of_finite δ hres hδk x hδx P g hg yt hsop w (fun j ↦ ?_)
      (fun l ↦ ?_)
    · have := congrFun h1 j
      simpa [M, Matrix.mulVec, dotProduct, hψdef] using this
    · have := congrFun h2 l
      simpa [Nm, Matrix.mulVec, dotProduct, hψdef] using this
  have hkerd : Module.finrank (FractionRing (R ⧸ P)) (LinearMap.ker M.mulVecLin) ≤ d := by
    let f := Nm.mulVecLin.domRestrict (LinearMap.ker M.mulVecLin)
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨w, hw⟩ hfw
      rw [LinearMap.mem_ker] at hw hfw
      rw [Submodule.mem_bot, Subtype.ext_iff]
      exact hker w hw (by simpa [f] using hfw)
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  set s := Matrix.rank M with hsdef
  have hsn : n ≤ s + d := by rw [hsdef, ← Matrix.finrank_range_mulVecLin]; omega
  -- `ht P + d ≤ n`
  have hPd : P.height + d ≤ n := by
    have h1 := Ideal.height_add_ringKrullDim_quotient_le P
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hyscard] at h1
    have h2 : ((P.height + d : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) :=
      (by exact_mod_cast h1 : ((P.height + d : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim R).trans
        (by exact_mod_cast hdim)
    exact_mod_cast h2
  have hPs : P.height ≤ s := by
    have h3 : P.height + d ≤ (s : ℕ∞) + d := hPd.trans (by exact_mod_cast hsn)
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top d)).mp h3
  -- dual data for the range of `M`
  set V := LinearMap.range M.mulVecLin with hV
  have hVs : Module.finrank (FractionRing (R ⧸ P)) V = s := by rw [hV, hsdef, Matrix.finrank_range_mulVecLin]
  let bV : Module.Basis (Fin s) (FractionRing (R ⧸ P)) V := Module.finBasisOfFinrankEq _ V hVs
  choose wv hwv using fun b : Fin s ↦ LinearMap.mem_range.mp (bV b).property
  obtain ⟨πV, hπV⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
  let lam : Fin s → (Fin m → FractionRing (R ⧸ P)) →ₗ[FractionRing (R ⧸ P)]
      FractionRing (R ⧸ P) := fun a ↦ (bV.coord a).comp πV
  have hlam : ∀ a b, lam a (bV b : Fin m → FractionRing (R ⧸ P)) = if a = b then 1 else 0 := by
    intro a b
    have h1 : πV (bV b : Fin m → FractionRing (R ⧸ P)) = bV b := by
      have := LinearMap.congr_fun hπV (bV b)
      simpa using this
    simp only [lam, LinearMap.comp_apply, h1, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  let Lam : Fin s → Fin m → FractionRing (R ⧸ P) := fun a j ↦ lam a (Pi.single j 1)
  have hLam : ∀ a v, lam a v = ∑ j, v j * Lam a j := by
    intro a v
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Lam, smul_eq_mul]
    congr 3
    ext j'
    simp [Pi.single_apply, eq_comm]
  -- clear denominators
  let Fam : (Fin s × Fin m) ⊕ (Fin s × Fin n) → FractionRing (R ⧸ P) :=
    Sum.elim (fun p ↦ Lam p.1 p.2) (fun p ↦ wv p.1 p.2)
  obtain ⟨⟨e, he⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (R ⧸ P))
    Finset.univ Fam
  choose Z hZ using fun t ↦ hint t (Finset.mem_univ t)
  choose Zt hZt using fun t ↦ Ideal.Quotient.mk_surjective (I := P) (Z t)
  set ε := algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) e with hε
  have hε0 : ε ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors he
  have hψZ : ∀ t, ψ (Zt t) = ε * Fam t := by
    intro t
    rw [hψdef, RingHom.comp_apply, hZt, hZ, Algebra.smul_def]
  let f : Fin s → R := fun a ↦ ∑ j, Zt (Sum.inl (a, j)) * g j
  let D : Fin s → Derivation ℤ R R := fun b ↦ ∑ i, Zt (Sum.inr (b, i)) • δ i
  have hfP : ∀ a, f a ∈ P := fun a ↦ Ideal.sum_mem _ fun j _ ↦ P.mul_mem_left _ (hgP j)
  have hDg : ∀ b j, ψ (D b (g j)) = ε * (bV b : Fin m → FractionRing (R ⧸ P)) j := by
    intro b j
    rw [sum_smul_derivation_apply, map_sum, ← hwv b]
    simp only [map_mul, hψZ, Fam, Sum.elim_inr, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, M, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hDf : ∀ a b, ψ (D b (f a)) = ε ^ 2 * (if a = b then 1 else 0) := by
    intro a b
    have h1 : ψ (D b (f a)) = ∑ j, ψ (Zt (Sum.inl (a, j))) * ψ (D b (g j)) := by
      simp only [f, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        (hψP _).2 (hgP _), zero_mul, add_zero]
    rw [h1, ← hlam a b, hLam]
    simp only [hψZ, hDg, Fam, Sum.elim_inl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine ⟨s, f, fun b i ↦ Zt (Sum.inr (b, i)), hfP, ?_, hPs⟩
  change (Matrix.of fun i j ↦ D j (f i)).det ∉ P
  intro hdet
  have h0 := (hψP _).2 hdet
  rw [RingHom.map_det] at h0
  have hmat : ψ.mapMatrix (Matrix.of fun i j ↦ D j (f i)) =
      (ε ^ 2) • (1 : Matrix (Fin s) (Fin s) (FractionRing (R ⧸ P))) := by
    ext a b
    simp [hDf, Matrix.one_apply]
  rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one] at h0
  exact pow_ne_zero _ (pow_ne_zero _ hε0) h0

/-- **Matsumura, *Commutative Algebra*, Theorem 100 (i)**, with residue field finite over `k`:
the conclusion of `exists_jacobian_data_of_derivations` is `(WJ)`. -/
theorem hasWeakJacobianCondition_of_derivations_of_finite
    (hres : Module.Finite k (ResidueField R))
    (hdim : ringKrullDim R ≤ n)
    (hδk : ∀ i c, δ i (algebraMap k R c) = 0) (x : Fin n → R)
    (hδx : ∀ i j, δ i (x j) = if i = j then 1 else 0) :
    HasWeakJacobianCondition R := fun P _ ↦ by
  obtain ⟨r, f, w, hf, hdet, hr⟩ :=
    exists_jacobian_data_of_derivations δ hres hdim hδk x hδx P
  exact ⟨r, f, fun j ↦ ∑ l, w j l • δ l, hf, hdet, hr⟩

/-- **Matsumura, *Commutative Algebra*, Theorem 100 (i)** with `k` a coefficient field. -/
theorem hasWeakJacobianCondition_of_derivations
    (hres : ∀ a : R, ∃ c : k, a - algebraMap k R c ∈ maximalIdeal R)
    (hdim : ringKrullDim R ≤ n)
    (hδk : ∀ i c, δ i (algebraMap k R c) = 0) (x : Fin n → R)
    (hδx : ∀ i j, δ i (x j) = if i = j then 1 else 0) :
    HasWeakJacobianCondition R :=
  hasWeakJacobianCondition_of_derivations_of_finite δ
    (module_finite_residueField_of_forall_sub_mem hres) hdim hδk x hδx

end Th100

end DartLean
