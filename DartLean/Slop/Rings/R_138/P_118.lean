module

public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.Rings.R_138.Normal
public import DartLean.Slop.Divisibility.SubringCover
public import DartLean.Slop.CommutativeAlgebra.JacobianLocal
public import DartLean.Slop.CommutativeAlgebra.NormalLocus
public import DartLean.Slop.CommutativeAlgebra.RegularPairLocalization
public import DartLean.Slop.CommutativeAlgebra.NormalAscent

@[expose] public section

section

/-!
### The preimage of a smaller subring inside a bigger one

For subrings `T ≤ U` of a ring `R`, the preimage `T.comap U.subtype` — a subring of `↥U` — is
isomorphic to `T` itself.  Mathlib has the submodule version
(`Submodule.comapSubtypeEquivOfLe`) but not the subring one; it is what lets a statement about
`↥T` (for instance integral closedness) be fed to a lemma about subrings of `↥U`.
-/

namespace Subring

variable {R : Type*} [Ring R]

/-- For subrings `T ≤ U` of `R`, the preimage of `T` in `U` is isomorphic to `T`. -/
@[simps! apply]
def comapSubtypeRingEquivOfLe {T U : Subring R} (h : T ≤ U) :
    ↥(T.comap U.subtype) ≃+* ↥T where
  toFun x := ⟨(x : R), x.property⟩
  invFun x := ⟨⟨(x : R), h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end Subring

end

namespace DartLean

open MvPolynomial IsLocalRing

/-! ### `D_k = R[α_k]` as a subring between `S[α_k]` and `B` -/

/-- `aeval α_k` sends `X` to `α_k` (with the ring-hom coercion used by `Dk_138`). -/
theorem aeval_X_138 (k : ℕ) :
    ((Polynomial.aeval (alpha_138 k) : Polynomial RB_138 →ₐ[RB_138] L_138) :
      Polynomial RB_138 →+* L_138) Polynomial.X = alpha_138 k :=
  Polynomial.aeval_X _

/-- `aeval α_k` sends `C a` to `a` (with the ring-hom coercion used by `Dk_138`). -/
theorem aeval_C_138 (k : ℕ) (a : RB_138) :
    ((Polynomial.aeval (alpha_138 k) : Polynomial RB_138 →ₐ[RB_138] L_138) :
      Polynomial RB_138 →+* L_138) (Polynomial.C a) = (a : L_138) :=
  Polynomial.aeval_C _ _

/-- `R ⊆ D_k`. -/
theorem Rsub_le_Dk_138 (k : ℕ) {x : L_138} (hx : x ∈ Rsub_138) : x ∈ Dk_138 k :=
  ⟨Polynomial.C (⟨x, hx⟩ : RB_138), by rw [aeval_C_138]⟩

/-- The image of `S` lands in `D_k`. -/
theorem algebraMap_mem_Dk_138 (k : ℕ) (s : S_138) :
    algebraMap S_138 L_138 s ∈ Dk_138 k :=
  Rsub_le_Dk_138 k (Rsub_138.algebraMap_mem s)

/-- `α_k ∈ D_k`. -/
theorem alpha_mem_Dk_138 (k : ℕ) : alpha_138 k ∈ Dk_138 k :=
  ⟨Polynomial.X, aeval_X_138 k⟩

/-- `D_k`, as an `S`-subalgebra of `Q(R)`. -/
noncomputable def DkAlg_138 (k : ℕ) : Subalgebra S_138 L_138 where
  carrier := (Dk_138 k : Set L_138)
  mul_mem' := (Dk_138 k).mul_mem
  add_mem' := (Dk_138 k).add_mem
  one_mem' := (Dk_138 k).one_mem
  zero_mem' := (Dk_138 k).zero_mem
  algebraMap_mem' := algebraMap_mem_Dk_138 k

/-- `S[α_k] ⊆ D_k = R[α_k]`. -/
theorem Adj_le_Dk_138 (k : ℕ) {x : L_138} (hx : x ∈ Adj_138 k) : x ∈ Dk_138 k := by
  have hle : Adj_138 k ≤ DkAlg_138 k :=
    Algebra.adjoin_le (by simpa [DkAlg_138] using alpha_mem_Dk_138 k)
  exact hle hx

/-- `B_k = R[α_0,…,α_k] ⊆ D_k = R[α_k]`: each earlier `α_j` already lies in `S[α_k]`. -/
theorem Bk_le_Dk_138 (k : ℕ) : Bk_138 k ≤ Dk_138 k := by
  refine Subring.closure_le.2 ?_
  rintro x (hx | ⟨j, hj, rfl⟩)
  · exact Rsub_le_Dk_138 k hx
  · exact Adj_le_Dk_138 k (alpha_mem_Adj_of_le_138 hj)

/-- `D_k ⊆ B`. -/
theorem Dk_le_Bsub_138 (k : ℕ) : Dk_138 k ≤ Bsub_138 := by
  rintro x ⟨f, rfl⟩
  induction f using Polynomial.induction_on with
  | C a => rw [aeval_C_138]; exact Rsub_le_Bsub_138 a.property
  | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X_138]
      exact Bsub_138.mul_mem ih (alpha_mem_Bsub_138 k)
  | add p q hp hq => rw [map_add]; exact Bsub_138.add_mem hp hq

/-- `R ⊆ S[α_k]` with `S ∖ N`-denominators. -/
theorem Rsub_le_AdjLoc_138 (k : ℕ) {x : L_138} (hx : x ∈ Rsub_138) : x ∈ AdjLoc_138 k := by
  obtain ⟨a, s, hs, rfl⟩ := hx
  refine ⟨s, hs, ?_⟩
  have hs0 : algebraMap S_138 L_138 s ≠ 0 := algebraMap_ne_zero_of_notMem_N_138 hs
  have he : algebraMap S_138 L_138 s *
      (algebraMap S_138 L_138 a * (algebraMap S_138 L_138 s)⁻¹)
      = algebraMap S_138 L_138 a := by field_simp
  rw [he]
  exact Subalgebra.algebraMap_mem _ a

/-- `α_k ∈ S[α_k]`, with denominator `1`. -/
theorem alpha_mem_AdjLoc_138 (k : ℕ) : alpha_138 k ∈ AdjLoc_138 k :=
  ⟨1, one_notMem_N_138, by
    rw [map_one, one_mul]
    exact alpha_mem_Adj_of_le_138 (le_refl k)⟩

/-- **`D_k = R[α_k]` has `S ∖ N`-denominators over `S[α_k]`.**  This is what lets the regular
pair `z₁, z₂` be checked in `S[α_k]`, where `AdjoinFractionRegular.lean` applies. -/
theorem Dk_le_AdjLoc_138 (k : ℕ) : Dk_138 k ≤ AdjLoc_138 k := by
  rintro x ⟨f, rfl⟩
  induction f using Polynomial.induction_on with
  | C a => rw [aeval_C_138]; exact Rsub_le_AdjLoc_138 k a.property
  | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X_138]
      exact (AdjLoc_138 k).mul_mem ih (alpha_mem_AdjLoc_138 k)
  | add p q hp hq => rw [map_add]; exact (AdjLoc_138 k).add_mem hp hq

/-! ### The regular pair `z₁, z₂` on `D_k` -/

/-- `z_i`, as an element of `D_k = R[α_k]`. -/
noncomputable def zD_138 (k : ℕ) (i : Fin 3) : Dk_138 k :=
  ⟨algebraMap S_138 L_138 (za_138 i), algebraMap_mem_Dk_138 k (za_138 i)⟩

/-- `z_i` in `D_k` is `z_i` in `Q(R)`. -/
theorem coe_zD_138 (k : ℕ) (i : Fin 3) :
    (zD_138 k i : L_138) = algebraMap S_138 L_138 (za_138 i) := rfl

/-- `z₁ ≠ 0` in `D_k`. -/
theorem zD_138_zero_ne_zero (k : ℕ) : zD_138 k 0 ≠ 0 := by
  intro h
  have h0 : algebraMap S_138 L_138 (za_138 0) = 0 := congrArg Subtype.val h
  have h1 : za_138 0 = 0 :=
    IsFractionRing.injective S_138 L_138 (by rw [h0, map_zero])
  exact MvPolynomial.X_ne_zero (Sum.inr (0 : Fin 3)) h1

/-- **`z₂` is a nonzerodivisor on `D_k ⧸ z₁D_k`**, in divisibility form.  Both `x` and `c` have
`S ∖ N`-denominators over `S[α_k]` (`Dk_le_AdjLoc_138`), where `AdjoinFractionRegular.lean`'s
`exists_mul_of_mul_eq_mul_of_mem_adjoin` applies: the prime `z₂` does not divide
`q_k^{ε_k}X − G_{k+1}` modulo `z₁`, because `G_{k+1} ∉ (z₁,z₂)S`. -/
theorem exists_mul_zD_zero_138 (k : ℕ) {x c : Dk_138 k}
    (heq : (x : L_138) * algebraMap S_138 L_138 (za_138 1)
      = algebraMap S_138 L_138 (za_138 0) * (c : L_138)) :
    ∃ d : Dk_138 k, (x : L_138) = algebraMap S_138 L_138 (za_138 0) * (d : L_138) := by
  obtain ⟨s, hs, hxs⟩ := Dk_le_AdjLoc_138 k x.property
  obtain ⟨t, ht, hct⟩ := Dk_le_AdjLoc_138 k c.property
  have hst : s * t ∉ N_138 := mul_notMem_N_138 hs ht
  have hst0 : algebraMap S_138 L_138 (s * t) ≠ 0 := algebraMap_ne_zero_of_notMem_N_138 hst
  have ha : algebraMap S_138 L_138 (s * t) * (x : L_138) ∈ Adj_138 k := by
    have he : algebraMap S_138 L_138 (s * t) * (x : L_138)
        = algebraMap S_138 L_138 t * (algebraMap S_138 L_138 s * (x : L_138)) := by
      rw [map_mul]; ring
    rw [he]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ t) hxs
  have hb : algebraMap S_138 L_138 (s * t) * (c : L_138) ∈ Adj_138 k := by
    have he : algebraMap S_138 L_138 (s * t) * (c : L_138)
        = algebraMap S_138 L_138 s * (algebraMap S_138 L_138 t * (c : L_138)) := by
      rw [map_mul]; ring
    rw [he]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ s) hct
  have hmul : algebraMap S_138 L_138 (za_138 1) *
      (algebraMap S_138 L_138 (s * t) * (x : L_138))
      = algebraMap S_138 L_138 (za_138 0) *
        (algebraMap S_138 L_138 (s * t) * (c : L_138)) := by
    linear_combination (algebraMap S_138 L_138 (s * t)) * heq
  obtain ⟨d, hd, hdeq⟩ := exists_mul_of_mul_eq_mul_of_mem_adjoin
    (IsFractionRing.injective S_138 L_138) (algebraMap_q_pow_mul_alpha_138 k)
    (q_pow_dvd_of_dvd_G_pow_mul_138 k) MvPolynomial.prime_X
    span_za_138_isPrime za_one_notMem_span_za_zero_138 (G_succ_notMem_span_za_138 k)
    ha hb hmul
  refine ⟨⟨d * (algebraMap S_138 L_138 (s * t))⁻¹, ?_⟩, ?_⟩
  · exact Subring.mul_mem _ (Adj_le_Dk_138 k hd)
      (Rsub_le_Dk_138 k (inv_algebraMap_mem_Rsub_138 hst))
  · have hdeq' : algebraMap S_138 L_138 (s * t) * (x : L_138)
        = algebraMap S_138 L_138 (za_138 0) * d := hdeq
    change (x : L_138) = algebraMap S_138 L_138 (za_138 0) *
      (d * (algebraMap S_138 L_138 (s * t))⁻¹)
    field_simp
    linear_combination hdeq'

/-- **`z₁, z₂` is a regular pair on `D_k = R[α_k]`.** -/
theorem isRegularPair_zD_138 (k : ℕ) : IsRegularPair (zD_138 k 0) (zD_138 k 1) where
  isSMulRegular := by
    intro a b hab
    simp only [smul_eq_mul] at hab
    exact mul_left_cancel₀ (zD_138_zero_ne_zero k) hab
  dvd_of_dvd_mul u hu := by
    obtain ⟨v, hv⟩ := hu
    have hvL : algebraMap S_138 L_138 (za_138 1) * (u : L_138)
        = algebraMap S_138 L_138 (za_138 0) * (v : L_138) := by
      have h := congrArg (Subtype.val (p := fun y : L_138 => y ∈ Dk_138 k)) hv
      rw [Subring.coe_mul, Subring.coe_mul, coe_zD_138, coe_zD_138] at h
      exact h
    obtain ⟨d, hd⟩ := exists_mul_zD_zero_138 k (x := u) (c := v) (by linear_combination hvL)
    exact ⟨d, Subtype.ext hd⟩

/-! ### `E_k = R[X]/(h_k)` is normal, hence `D_k` is integrally closed -/

/-- `EkEquiv_138` with the quotient's `CommRing`-derived ring structure.  `EkEquiv_138` is built
from `RingHom.quotientKerEquivRange`, which is stated for a plain `Ring`, so its type mentions
`Ideal.Quotient.semiring` where the generic lemmas about `≃+*` between commutative rings expect
`CommRing.toCommSemiring.toSemiring`; the two are definitionally equal, and this ascription is
what lets unification see it. -/
noncomputable def EkEquivC_138 (k : ℕ) :
    (Polynomial RB_138 ⧸ Ik_138 k) ≃+* Dk_138 k := EkEquiv_138 k

/-- `z_i`, as an element of `E_k = R[X]/(h_k)`. -/
noncomputable def zE_138 (k : ℕ) (i : Fin 3) : Polynomial RB_138 ⧸ Ik_138 k :=
  Ideal.Quotient.mk (Ik_138 k) (Polynomial.C (algebraMap S_138 RB_138 (za_138 i)))

/-- `R[X]/(h_k) ≃ R[α_k]` carries `z_i` to `z_i`. -/
theorem EkEquivC_zE_138 (k : ℕ) (i : Fin 3) : EkEquivC_138 k (zE_138 k i) = zD_138 k i := by
  refine Subtype.ext ?_
  change ((Polynomial.aeval (alpha_138 k) : Polynomial RB_138 →ₐ[RB_138] L_138) :
      Polynomial RB_138 →+* L_138) (Polynomial.C (algebraMap S_138 RB_138 (za_138 i)))
    = algebraMap S_138 L_138 (za_138 i)
  rw [aeval_C_138]
  rfl

/-- `z₁ ≠ 0` in `E_k = R[X]/(h_k)`. -/
theorem zE_138_zero_ne_zero (k : ℕ) : zE_138 k 0 ≠ 0 := by
  intro h
  refine zD_138_zero_ne_zero k ?_
  rw [← EkEquivC_zE_138 k 0, h, map_zero]

/-- **`z₁, z₂` is a regular pair on `E_k = R[X]/(h_k)`**, transported from `D_k`. -/
theorem isRegularPair_zE_138 (k : ℕ) : IsRegularPair (zE_138 k 0) (zE_138 k 1) := by
  have h := IsRegularPair.of_ringEquiv (A := ↥(Dk_138 k))
    (B := Polynomial RB_138 ⧸ Ik_138 k) (EkEquivC_138 k).symm (isRegularPair_zD_138 k)
  have e0 : (EkEquivC_138 k).symm (zD_138 k 0) = zE_138 k 0 :=
    (EkEquivC_138 k).symm_apply_eq.2 (EkEquivC_zE_138 k 0).symm
  have e1 : (EkEquivC_138 k).symm (zD_138 k 1) = zE_138 k 1 :=
    (EkEquivC_138 k).symm_apply_eq.2 (EkEquivC_zE_138 k 1).symm
  rwa [e0, e1] at h

/-- Over the closed fibre of `R`, the images of `z₁, z₂, z₃` lie in the prime. -/
theorem zE_mem_of_comap_eq_138 {k : ℕ} {Q : Ideal (Polynomial RB_138 ⧸ Ik_138 k)}
    (hm : (Q.comap (Ideal.Quotient.mk (Ik_138 k))).comap
      (Polynomial.C : RB_138 →+* Polynomial RB_138) = maximalIdeal RB_138) (i : Fin 3) :
    zE_138 k i ∈ Q := by
  have hmem : algebraMap S_138 RB_138 (za_138 i) ∈
      (Q.comap (Ideal.Quotient.mk (Ik_138 k))).comap
        (Polynomial.C : RB_138 →+* Polynomial RB_138) := by
    rw [hm]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff RB_138 N_138 (za_138 i)).2
      (za_138_mem_N i)
  rw [Ideal.mem_comap, Ideal.mem_comap] at hmem
  exact hmem

/-- **`E_k = R[X]/(h_k)` is a normal ring for `k ≥ 1`.**

`isNormalRing_of_forall_isPrime` (Stacks 0C22) asks, at each prime `Q`, either for an integrally
closed localization or for a regular pair in its maximal ideal.  Away from the closed fibre of
`R` the Jacobian criterion at one prime (`isRegularLocalRing_localization_of_derivation`, Stacks
07PF) applies with the derivation of `exists_deriv_notMem_138`, and a regular local ring is an
integrally closed domain.  Over the closed fibre `z₁, z₂` is the regular pair
(`isRegularPair_zE_138`, localized by `isRegularPair_localization`). -/
theorem Ek_138_isNormalRing {k : ℕ} (hk : 1 ≤ k) :
    IsNormalRing (Polynomial RB_138 ⧸ Ik_138 k) := by
  refine isNormalRing_of_forall_isPrime _ fun Q hQ => ?_
  have := hQ
  have hPp : (Q.comap (Ideal.Quotient.mk (Ik_138 k))).IsPrime := Ideal.comap_isPrime _ _
  have hh : hpoly_138 k ∈ Q.comap (Ideal.Quotient.mk (Ik_138 k)) := by
    have hz : (Ideal.Quotient.mk (Ik_138 k)) (hpoly_138 k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    rw [Ideal.mem_comap, hz]
    exact Q.zero_mem
  by_cases hm : (Q.comap (Ideal.Quotient.mk (Ik_138 k))).comap
      (Polynomial.C : RB_138 →+* Polynomial RB_138) = maximalIdeal RB_138
  · have hx := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q
      (zE_138 k 0)).2 (zE_mem_of_comap_eq_138 hm 0)
    have hy := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q
      (zE_138 k 1)).2 (zE_mem_of_comap_eq_138 hm 1)
    refine Or.inr ⟨_, _, hx, hy, ?_⟩
    exact isRegularPair_localization (isRegularPair_zE_138 k) (zE_138_zero_ne_zero k)
      Q.primeCompl_le_nonZeroDivisors _
  · obtain ⟨D, hD⟩ := exists_deriv_notMem_138 hk hPp hh hm
    have hreg : IsRegularLocalRing (Localization.AtPrime Q) :=
      isRegularLocalRing_localization_of_derivation D Q hD
    exact Or.inl ⟨isDomain_of_isRegularLocalRing _,
      IsRegularLocalRing.isIntegrallyClosed _⟩

/-- **`D_k = R[α_k]` is an integrally closed domain for `k ≥ 1`.** -/
theorem Dk_138_isIntegrallyClosed {k : ℕ} (hk : 1 ≤ k) : IsIntegrallyClosed (Dk_138 k) :=
  have : IsIntegrallyClosed (Polynomial RB_138 ⧸ Ik_138 k) :=
    (Ek_138_isNormalRing hk).isIntegrallyClosed
  IsIntegrallyClosed.of_equiv (R := Polynomial RB_138 ⧸ Ik_138 k) (S := ↥(Dk_138 k))
    (EkEquivC_138 k)

/-! ### Reduction of the cell to normality of `B` -/

/-- **`A = B_M` is integrally closed as soon as `B` is**: `A` is a localization of `B` at a
submonoid of nonzerodivisors, and integral closedness of a domain passes to such a localization
(`isIntegrallyClosed_of_isLocalization`).  Together with `Bsub_138_isIntegrallyClosed` this is the
instance `R_138_isIntegrallyClosed` below. -/
theorem isIntegrallyClosed_R_138_of_Bsub_138 (h : IsIntegrallyClosed Bsub_138) :
    IsIntegrallyClosed R_138 :=
  have := h
  isIntegrallyClosed_of_isLocalization (R := Bsub_138) R_138 M_138.primeCompl
    M_138.primeCompl_le_nonZeroDivisors

/-- **The cell reduces to `IsIntegrallyClosed B`.**  `A = B_M` is a localization of `B` at a
submonoid of nonzerodivisors, and `A_p` is a further such localization; integral closedness of a
domain passes to both (`isIntegrallyClosed_of_isLocalization`). -/
theorem P_118_of_isIntegrallyClosed_Bsub_138 (h : IsIntegrallyClosed Bsub_138) :
    P_118 R_138 := by
  have hA : IsIntegrallyClosed R_138 := isIntegrallyClosed_R_138_of_Bsub_138 h
  refine ⟨CommMagma.to_isCommutative, fun p hp => ?_⟩
  have := hp
  exact ⟨IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors,
    isIntegrallyClosed_of_isLocalization (R := R_138) (Localization.AtPrime p) p.primeCompl
      p.primeCompl_le_nonZeroDivisors⟩

/-! ### `B` is integrally closed -/

/-- **`B = ⋃_k R[α_k]` is an integrally closed domain.**

`D_k := R[α_k] ≅ R[X]/(h_k)` with `h_k = q_k^{ε_k}X − G_{k+1}` (`EkEquiv_138`), and

* `R = S_N` is a three-dimensional regular local ring (`Rsub_138_isRegularLocalRing`), so `R[X]`
  is regular;
* the singular locus of `D_k` lies over `𝔪_R`, because `(q_k, z_{1k}, z_{2k})R` is
  `𝔪_R`-primary — that is `eq_maximalIdeal_of_mem_138`, i.e. Nishimura's Lemma 1.1
  (`nishimura_11_138`) — and because the Jacobian matrix of `(z_{1(k+1)},z_{2(k+1)},z_{3(k+1)})`
  is invertible (`det_jac_notMem_N_138`); the surviving derivation is
  `exists_deriv_notMem_138`;
* over `𝔪_R` the regular pair `z₁, z₂` of `DartLean/Slop/Rings/R_138/AdjoinFractionRegular.lean` applies, so
  `isNormalRing_of_forall_isPrime` (Stacks 0C22) makes `D_k` normal, hence integrally closed;
* `B = ⋃_k D_k` is the directed union of the `D_k` (`mem_Bk_of_mem_Bsub_138` plus
  `Bk_le_Dk_138`), so `SubringCover.isIntegrallyClosed_of_cover` finishes: an integral dependence
  relation and a fraction only involve finitely many elements of `B`, hence live in a single
  `D_k`.

This route avoids Nishimura's Theorem 1.4 (`Â ≅ K[[ζ]]/(ζ₁ζ₂)`) and faithfully-flat descent
of regularity entirely. -/
theorem Bsub_138_isIntegrallyClosed : IsIntegrallyClosed Bsub_138 := by
  classical
  refine SubringCover.isIntegrallyClosed_of_cover fun s => ?_
  have hex : ∀ x : Bsub_138, ∃ k, (x : L_138) ∈ Bk_138 k := fun x => mem_Bk_of_mem_Bsub_138 x.property
  choose F hF using hex
  refine ⟨(Dk_138 (max 1 (s.sup F))).comap Bsub_138.subtype, ?_, fun x hx => ?_⟩
  · have : IsIntegrallyClosed (Dk_138 (max 1 (s.sup F))) :=
      Dk_138_isIntegrallyClosed (le_max_left 1 _)
    exact IsIntegrallyClosed.of_equiv
      (R := ↥(Dk_138 (max 1 (s.sup F))))
      (S := ↥((Dk_138 (max 1 (s.sup F))).comap Bsub_138.subtype))
      (Subring.comapSubtypeRingEquivOfLe (Dk_le_Bsub_138 (max 1 (s.sup F)))).symm
  · exact Bk_le_Dk_138 _
      (Bk_138_mono (le_trans (Finset.le_sup hx) (le_max_right 1 (s.sup F))) (hF x))

/-- **`A = B_M` is an integrally closed domain** — `Bsub_138_isIntegrallyClosed` pushed along the
localization `B → B_M` (`isIntegrallyClosed_R_138_of_Bsub_138`).  Stated as an instance because
`isN2_of_charZero` (`DartLean/Slop/Excellence/N2Japanese.lean`) consumes it as one; see
`Slop/Rings/R_138/Nagata032E.lean`. -/
instance R_138_isIntegrallyClosed : IsIntegrallyClosed R_138 :=
  isIntegrallyClosed_R_138_of_Bsub_138 Bsub_138_isIntegrallyClosed

/-- **DART's `RING_000138 × PROP_000118`: `A = B_M` is normal.**

Jun-ichi Nishimura, *A few examples of local rings, I*, Kyoto J. Math. **52** (2012) 51–87,
Example 2.5 (p. 64–65): *"Because `Sing(Â) = V((ζ₁,ζ₂))`, the regular locus `Reg(A)` of `A` is
`Spec(A) ∖ {m}` (cf. (1.4.2)).  Thus `A` is a normal Nagata local domain, which is not
analytically normal."* -/
@[dart_ring_property]
theorem P_118_R_138 : P_118 R_138 :=
  P_118_of_isIntegrallyClosed_Bsub_138 Bsub_138_isIntegrallyClosed

end DartLean
