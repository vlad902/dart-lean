module

public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_154.Properties
public import DartLean.Slop.RingTheorems.T_100030
public import DartLean.Slop.Rings.R_154.P_generated
public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open Complex Matrix

namespace DartLean

/-- DART's recorded subset `Idempotents = {0,1}` (`PROP_000037`, strongly connected).
In Puninski's pair description `(α, v)² = (α², ᾱv + αv)`, so `α² = α` forces `α ∈ {0,1}` (`V` is
a domain); `α = 0` then forces `v ∈ V₁`, i.e. the class is `0`, and `α = 1` gives `2v ≡ v`, i.e.
`v ∈ V₁` again, so the class is `1`. -/
@[dart_ring_fact]
theorem R_154_idempotents_eq : idempotents R_154 = {0, 1} := by
  ext e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  change IsIdempotentElem e ↔ _
  constructor
  · intro he
    obtain ⟨x, rfl⟩ := R_154.mk_surjective e
    obtain ⟨X, hXmem⟩ := x
    have hx10 : X 1 0 = 0 := hXmem.1
    have hx00 : X 0 0 = (starRingEnd ℂ) (X 1 1) := hXmem.2.2.1
    have hmm : R_154.mk (⟨X, hXmem⟩ * ⟨X, hXmem⟩) = R_154.mk ⟨X, hXmem⟩ := by
      rw [map_mul]; exact he
    have hrel := (RingCon.eq (c := R_154Ideal.ringCon)).mp hmm
    rw [TwoSidedIdeal.rel_iff, R_154Ideal, TwoSidedIdeal.mem_mk'] at hrel
    obtain ⟨h11, h01⟩ := hrel
    have e11 : X 1 1 * X 1 1 - X 1 1 = 0 := by
      have h : (X * X - X) 1 1 = 0 := h11
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hx10] using h
    have e01 : X 0 0 * X 0 1 + X 0 1 * X 1 1 - X 0 1 ∈ V₁ := by
      have h : (X * X - X) 0 1 ∈ V₁ := h01
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    have hcases : X 1 1 = 0 ∨ X 1 1 = 1 := by
      rcases mul_eq_zero.mp (show X 1 1 * (X 1 1 - 1) = 0 by linear_combination e11) with h | h
      · exact Or.inl h
      · exact Or.inr (by linear_combination h)
    rcases hcases with h | h
    · refine Or.inl ?_
      have h00 : X 0 0 = 0 := by rw [hx00, h, map_zero]
      refine (RingCon.eq (c := R_154Ideal.ringCon)).mpr ?_
      rw [TwoSidedIdeal.rel_iff, sub_zero, R_154Ideal, TwoSidedIdeal.mem_mk']
      refine ⟨h, ?_⟩
      have hneg : -(X 0 1) ∈ V₁ := by
        have hz : X 0 0 * X 0 1 + X 0 1 * X 1 1 - X 0 1 = -(X 0 1) := by rw [h00, h]; ring
        rwa [hz] at e01
      simpa using Subring.neg_mem _ hneg
    · refine Or.inr ?_
      have h00 : X 0 0 = 1 := by rw [hx00, h, map_one]
      have hx01 : X 0 1 ∈ V₁ := by
        have hz : X 0 0 * X 0 1 + X 0 1 * X 1 1 - X 0 1 = X 0 1 := by rw [h00, h]; ring
        rwa [hz] at e01
      have hone : R_154.mk ⟨X, hXmem⟩ = R_154.mk 1 := by
        refine (RingCon.eq (c := R_154Ideal.ringCon)).mpr ?_
        rw [TwoSidedIdeal.rel_iff, R_154Ideal, TwoSidedIdeal.mem_mk']
        refine ⟨?_, ?_⟩
        · change (X - 1) 1 1 = 0
          rw [Matrix.sub_apply, Matrix.one_apply_eq, h, sub_self]
        · change (X - 1) 0 1 ∈ V₁
          rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero]
          exact hx01
      rw [hone, map_one]
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-! ### The Jacobson radical of `RING_000154`

`J(R_154) = ker (R_154 ↠ V ⧸ (5))`, where `V = V₁ ∩ V₂`.  `⊇` is `R_154_ker_red5_le_jacobson`.
`⊆`: push `z ∈ J` to `α = α(z) ∈ J(V)`; writing `α·b = a` with `a, b` Gaussian integers and `b` a
unit of `V`, the Gaussian integer `a` lies in `J(V)`.  For each prime `p ∈ {2 - i, 2 + i}`, if
`p ∤ a` then `a` is invertible modulo `p`, so some `1 + t a ∈ (p)` (`t ∈ ℤ[i]`), and `1 + t a` is a
unit of `V ⊆ ℤ[i]_(p)`, impossible for a multiple of `p`.  So `(2 - i)(2 + i) = 5 ∣ a`. -/

section JacobsonR154

open Complex GaussApprox

/-- If `1 + t a` is a unit of `ℤ[i]_(p)` for every Gaussian integer `t`, then `p ∣ a`. -/
theorem gaussInt_dvd_of_units {p : GaussianInt} (hp : Prime p) {a : GaussianInt}
    (H : ∀ t : GaussianInt, ∃ w ∈ gaussLoc p hp, w * ((1 + t * a : GaussianInt) : ℂ) = 1) :
    p ∣ a := by
  by_contra hpa
  have hmax : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have ha : a ∉ Ideal.span {p} := fun h => hpa (Ideal.mem_span_singleton.mp h)
  obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv ha
  have hpi : p ∣ i := Ideal.mem_span_singleton.mp hi
  obtain ⟨w, hw, hwe⟩ := H (-y)
  have hone : (1 + -y * a : GaussianInt) = i := by linear_combination -hyi
  rw [hone] at hwe
  exact notMem_gaussLoc hp (a := 1) (b := i) hpi (fun h => hp.not_isUnit (isUnit_of_dvd_one h))
    (by rw [GaussianInt.toComplex_one]; exact hwe) hw

theorem not_piGaussBar_dvd_piGauss : ¬ piGaussBar ∣ piGauss := by
  intro h
  have h1 : piGaussBar ∣ (⟨0, -2⟩ : GaussianInt) := by
    have : (⟨0, -2⟩ : GaussianInt) = piGauss - piGaussBar := by decide
    rw [this]
    exact dvd_sub h dvd_rfl
  have h2 : piGauss ∣ (⟨0, 2⟩ : GaussianInt) := by
    have := star_dvd_star_iff.mpr h1
    simpa using this
  apply not_piGauss_dvd_neg_two_i
  have : (⟨0, -2⟩ : GaussianInt) = -⟨0, 2⟩ := by decide
  rw [this]
  exact (dvd_neg).mpr h2

/-- A Gaussian integer `a ∈ J(V)` is divisible by `5`. -/
theorem five_dvd_of_units {a : GaussianInt}
    (H : ∀ t : GaussianInt, ∃ u : ↥Vcap, (u : ℂ) * ((1 + t * a : GaussianInt) : ℂ) = 1) :
    (5 : GaussianInt) ∣ a := by
  have h1 : piGauss ∣ a := gaussInt_dvd_of_units prime_piGauss fun t => by
    obtain ⟨u, hu⟩ := H t
    exact ⟨u, u.property.1, hu⟩
  have h2 : piGaussBar ∣ a := gaussInt_dvd_of_units prime_piGaussBar fun t => by
    obtain ⟨u, hu⟩ := H t
    exact ⟨u, u.property.2, hu⟩
  obtain ⟨a', rfl⟩ := h1
  have h3 : piGaussBar ∣ a' :=
    (prime_piGaussBar.dvd_or_dvd h2).resolve_left not_piGaussBar_dvd_piGauss
  obtain ⟨a'', rfl⟩ := h3
  exact ⟨a'', by rw [← piGauss_mul_piGaussBar]; ring⟩

/-- `α ∈ V` all of whose `1 + s α` (`s ∈ V`) are units lies in `(5)`. -/
theorem mem_I5_of_units (α : ↥Vcap) (hJ : ∀ s : ↥Vcap, IsUnit (1 + s * α)) : α ∈ I5 := by
  obtain ⟨a, b, hb1, hb2, hab⟩ := exists_gaussInt_assoc α.property
  set bV : ↥Vcap := ⟨(b : ℂ), gaussInt_mem_Vcap b⟩ with hbV
  have H : ∀ t : GaussianInt, ∃ u : ↥Vcap, (u : ℂ) * ((1 + t * a : GaussianInt) : ℂ) = 1 := by
    intro t
    obtain ⟨u, hu⟩ := (hJ (gaussIntToVcap t * bV)).exists_right_inv
    refine ⟨u, ?_⟩
    have := congrArg Subtype.val hu
    simp only [Subring.coe_mul, Subring.coe_add, Subring.coe_one, coe_gaussIntToVcap, hbV] at this
    rw [GaussianInt.toComplex_add, GaussianInt.toComplex_mul, GaussianInt.toComplex_one]
    linear_combination this - (u : ℂ) * (t : ℂ) * hab
  obtain ⟨c, rfl⟩ := five_dvd_of_units H
  have hbinv : ((b : ℂ))⁻¹ ∈ Vcap :=
    ⟨inv_mem_gaussLoc prime_piGauss hb1, inv_mem_gaussLoc prime_piGaussBar hb2⟩
  have hb0 : (b : ℂ) ≠ 0 := ne_zero_of_not_dvd hb1
  refine Ideal.mem_span_singleton'.mpr ⟨⟨(c : ℂ) * (b : ℂ)⁻¹, Subring.mul_mem _ (gaussInt_mem_Vcap c) hbinv⟩, ?_⟩
  apply Subtype.ext
  rw [Subring.coe_mul, coe_five_Vcap]
  have hab' : (α : ℂ) * b = 5 * c := by
    rw [hab, GaussianInt.toComplex_mul, five_C_eq]
  field_simp
  linear_combination -hab'

/-- **`SUBSET_000001` (Jacobson radical) for `RING_000154`**: `J(R_154) = ker (R_154 ↠ V ⧸ (5))`,
i.e. the elements whose `α`-part lies in `5V`. -/
@[dart_ring_fact]
theorem R_154_jacobson_eq : Ring.jacobson R_154 = RingHom.ker R_154_red5 := by
  refine le_antisymm (fun z hz => ?_) R_154_ker_red5_le_jacobson
  have hα : R_154.alphaHom z ∈ I5 := by
    refine mem_I5_of_units _ fun s => ?_
    obtain ⟨y, rfl⟩ := R_154.alphaHom_surjective s
    have := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hz) y
    simpa using this.map R_154.alphaHom
  rw [RingHom.mem_ker, R_154_red5, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact hα

end JacobsonR154

/-- An element of `R_154` is a unit iff its reduction to `V ⧸ (5)` is a unit (the kernel of that
reduction is the Jacobson radical). -/
theorem R_154_mem_units_iff (x : R_154) : x ∈ units R_154 ↔ IsUnit (R_154_red5 x) :=
  isUnit_iff_isUnit_map_of_ker_le_jacobson R_154_red5 R_154_red5_surjective
    fun _ hy => R_154_ker_red5_le_jacobson hy

/-- `units R_154` as a set (`R_154_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_154_units_eq :
    (units R_154 : Set R_154) = {x : R_154 | IsUnit (R_154_red5 x)} :=
  Set.ext fun y => R_154_mem_units_iff (x := y)

/-- **Nilpotents** of `R_154`: the pairs `(0, v)`, i.e. the kernel of the `α`-part. -/
theorem R_154_mem_nilpotents_iff (x : R_154) : x ∈ nilpotents R_154 ↔ R_154.alphaHom x = 0 := by
  constructor
  · intro hx
    exact (IsNilpotent.map hx R_154.alphaHom).eq_zero
  · intro hx
    obtain ⟨A, rfl⟩ := R_154.mk_surjective x
    rw [R_154.alphaHom_mk, Subtype.ext_iff] at hx
    change (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 at hx
    obtain ⟨h10, -, h00, -⟩ := A.property
    rw [hx, map_zero] at h00
    have hAA : A * A = 0 := by
      apply Subtype.ext
      change (A : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) = 0
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h00, hx]
    exact ⟨2, by rw [pow_two, ← map_mul, hAA, map_zero]⟩

/-- `nilpotents R_154` as a set (`R_154_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_154_nilpotents_eq :
    (nilpotents R_154 : Set R_154) = {x : R_154 | R_154.alphaHom x = 0} :=
  Set.ext fun y => R_154_mem_nilpotents_iff (x := y)

/-- The prime radical of `R_154`: its nilpotents, `R_154` being 2-primal (`T_100030`). -/
@[dart_ring_fact]
theorem R_154_primeRadical_eq :
    (primeRadical R_154 : Set R_154) = {x : R_154 | R_154.alphaHom x = 0} :=
  (T_100030 P_34_R_154).trans R_154_nilpotents_eq

open R_154 Complex in
/-- **Zero divisors** of `R_154`: exactly the non-units.  If `α = 0` the element squares to zero;
if `α ≠ 0` is not a unit of `V = V₁ ∩ V₂`, then `α⁻¹ ∉ V₁` or `ᾱ⁻¹ ∉ V₁`, and `(0, α⁻¹)·(α, v)` or
`(α, v)·(0, ᾱ⁻¹)` is `(0, 1) = 0` with a nonzero factor `(0, w)`, `w ∉ V₁`. -/
@[dart_ring_fact]
theorem R_154_zeroDivisors_eq : zeroDivisors R_154 = (units R_154)ᶜ := by
  ext x
  constructor
  · intro hx hu
    exact hx hu.mem_nonZeroDivisors
  intro hx hreg
  exfalso
  obtain ⟨A, rfl⟩ := R_154.mk_surjective x
  have hker : ∀ z : R_154, alphaHom z = 0 → z ∈ Ring.jacobson R_154 := fun z hz =>
    R_154_ker_red5_le_jacobson (by
      change Ideal.Quotient.mk I5 (alphaHom z) = 0
      rw [hz, map_zero])
  have hA := val_eq_elem A
  by_cases hα : alpha A = 0
  · -- `α = 0`: the element squares to zero, so it is `0`
    have hsq : R_154.mk A * R_154.mk A = 0 := by
      rw [← map_mul, mk_eq_zero_iff]
      change ((A : Matrix (Fin 2) (Fin 2) ℂ) * A) 1 1 = 0 ∧ ((A : Matrix (Fin 2) (Fin 2) ℂ) * A) 0 1 ∈ V₁
      rw [hA, hα]
      constructor <;> simp [elem, Matrix.mul_apply, Fin.sum_univ_two]
    have h0 : R_154.mk A = 0 := (mem_nonZeroDivisors_iff.mp hreg).1 _ hsq
    exact absurd (h0 ▸ hreg) (zero_notMem_nonZeroDivisors)
  · have hαV : alpha A ∈ Vcap := alpha_mem A
    have hαQ : alpha A ∈ GaussRat := Vcap_le_GaussRat hαV
    have hcases : (alpha A)⁻¹ ∉ V₁ ∨ ((starRingEnd ℂ) (alpha A))⁻¹ ∉ V₁ := by
      by_contra h
      push Not at h
      obtain ⟨h1, h2⟩ := h
      have h2' : (alpha A)⁻¹ ∈ V₂ := by
        have := conj_mem_V₂ h2
        rwa [map_inv₀, Complex.conj_conj] at this
      have hu : IsUnit (alphaHom (R_154.mk A)) := by
        rw [alphaHom_mk]
        refine ⟨⟨⟨alpha A, hαV⟩, ⟨(alpha A)⁻¹, h1, h2'⟩, ?_, ?_⟩, rfl⟩ <;>
          apply Subtype.ext <;> simp [hα]
      exact hx ((isUnit_iff_isUnit_map_of_ker_le_jacobson alphaHom alphaHom_surjective
        hker).mpr hu)
    rcases hcases with hw | hw
    · have hwQ : (alpha A)⁻¹ ∈ GaussRat := inv_mem_GaussRat hαQ hα
      let B : R_154Sub := ⟨elem 0 (alpha A)⁻¹, elem_mem (Subring.zero_mem _) hwQ⟩
      have hB0 : R_154.mk B ≠ 0 := by
        rw [Ne, mk_eq_zero_iff]
        exact fun h => hw (by simpa [B, vee] using h.2)
      apply hB0
      refine (mem_nonZeroDivisors_iff.mp hreg).2 _ ?_
      rw [← map_mul, mk_eq_zero_iff]
      change ((elem 0 (alpha A)⁻¹) * (A : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = 0 ∧
        ((elem 0 (alpha A)⁻¹) * (A : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 ∈ V₁
      rw [hA]
      refine ⟨by simp [elem, Matrix.mul_apply, Fin.sum_univ_two], ?_⟩
      simp [elem, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hα]
    · have hcα : (starRingEnd ℂ) (alpha A) ≠ 0 := by
        rwa [Ne, map_eq_zero]
      have hwQ : ((starRingEnd ℂ) (alpha A))⁻¹ ∈ GaussRat :=
        inv_mem_GaussRat (conj_mem_GaussRat hαQ) hcα
      let B : R_154Sub := ⟨elem 0 ((starRingEnd ℂ) (alpha A))⁻¹,
        elem_mem (Subring.zero_mem _) hwQ⟩
      have hB0 : R_154.mk B ≠ 0 := by
        rw [Ne, mk_eq_zero_iff]
        exact fun h => hw (by simpa [B, vee] using h.2)
      apply hB0
      refine (mem_nonZeroDivisors_iff.mp hreg).1 _ ?_
      rw [← map_mul, mk_eq_zero_iff]
      change ((A : Matrix (Fin 2) (Fin 2) ℂ) * (elem 0 ((starRingEnd ℂ) (alpha A))⁻¹)) 1 1 = 0 ∧
        ((A : Matrix (Fin 2) (Fin 2) ℂ) * (elem 0 ((starRingEnd ℂ) (alpha A))⁻¹)) 0 1 ∈ V₁
      rw [hA]
      refine ⟨by simp [elem, Matrix.mul_apply, Fin.sum_univ_two], ?_⟩
      simp [elem, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hcα]

section
open Complex R_154 GaussApprox
/-- **`SUB_8`**: the left socle of `R_154` is `R·(0, 1/π)`. -/
@[dart_ring_fact]
theorem R_154_socle_eq : Ring.socle R_154 = Ideal.span {u_154} := by
  rw [socle_eq_sSup_atoms]
  refine le_antisymm (sSup_le fun A hA => ?_) (le_sSup isAtom_socleIdeal)
  have hne : A ⊓ socleIdeal ≠ ⊥ := by
    rw [inf_comm]
    exact socleIdeal_inf_ne_bot hA.1
  rcases hA.le_iff.mp (inf_le_left : A ⊓ socleIdeal ≤ A) with h | h
  · exact absurd h hne
  · exact h ▸ inf_le_right
end

section
open Complex R_154 GaussApprox
/-- **`SUB_7`**: the right socle of `R_154`, the image of the left socle under the
anti-automorphism `(α, v) ↦ (ᾱ, v)`. -/
@[dart_ring_fact]
theorem R_154_socle_op_eq :
    Ring.socle R_154ᵐᵒᵖ = Ideal.span {opRingEquiv u_154} := by
  rw [← socle_map opRingEquiv, R_154_socle_eq, Ideal.map_span, Set.image_singleton]
  rfl
end

section SocleValues

open Complex R_154 GaussApprox

/-! # Socles and singular ideals of `RING_000154` (`SUB_5`–`SUB_8`)

`S = R·(0, 1/π)` (`R_154.socleIdeal`) is a minimal left ideal meeting every nonzero left ideal
(`R_154.socleIdeal_inf_ne_bot`), so it is the whole left socle, and the socle is essential.  The
left singular ideal is then the right annihilator of `(0, 1/π)`, i.e. the `(α, v)` with
`α/π ∈ V₁`.  The ring is anti-isomorphic to itself (`R_154.opRingEquiv`), which transports both
values to the right. -/

theorem R_154.u_mul_mk_eq_zero_iff (y : R_154Sub) :
    u_154 * mk y = 0 ↔ alpha y * invPi_154 ∈ V₁ := by
  have hαu : alpha u_154Sub = 0 := elem_apply_11 _ _
  have hvu : vee u_154Sub = invPi_154 := elem_apply_01 _ _
  rw [show u_154 = mk u_154Sub from rfl, ← map_mul, mk_eq_zero_iff, alpha_mul, vee_mul, hαu,
    hvu, zero_mul, map_zero, zero_mul, zero_add, mul_comm]
  simp

/-- **`SUB_6`**: the left singular ideal of `R_154` is `{(α, v) : α/π ∈ V₁}`, the right
annihilator of the (essential) socle. -/
theorem R_154_mem_singularIdeal_iff (x : R_154) :
    x ∈ singularIdeal R_154 ↔ ((alphaHom x : ↥Vcap) : ℂ) * invPi_154 ∈ V₁ := by
  rw [mem_singularIdeal_iff_of_isEssential_socle P_101_left_R_154, R_154_socle_eq]
  obtain ⟨y, rfl⟩ := mk_surjective x
  rw [alphaHom_mk, ← R_154.u_mul_mk_eq_zero_iff]
  constructor
  · exact fun h => h _ (Ideal.mem_span_singleton_self _)
  · intro h s hs
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hs
    rw [mul_assoc, h, mul_zero]

/-- `singularIdeal R_154` as a set (`R_154_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_154_singularIdeal_eq :
    (singularIdeal R_154 : Set R_154) = {x : R_154 | ((alphaHom x : ↥Vcap) : ℂ) * invPi_154 ∈ V₁} :=
  Set.ext fun y => R_154_mem_singularIdeal_iff (x := y)

/-- **`SUB_5`**: the right singular ideal of `R_154`, transported along `R_154.opRingEquiv`. -/
theorem R_154_mem_singularIdeal_op_iff (x : R_154ᵐᵒᵖ) :
    x ∈ singularIdeal R_154ᵐᵒᵖ ↔
      ((alphaHom (opRingEquiv.symm x) : ↥Vcap) : ℂ) * invPi_154 ∈ V₁ := by
  rw [mem_singularIdeal_congr opRingEquiv, R_154_mem_singularIdeal_iff]

/-- `singularIdeal R_154ᵐᵒᵖ` as a set (`R_154_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_154_singularIdeal_op_eq :
    (singularIdeal R_154ᵐᵒᵖ : Set R_154ᵐᵒᵖ) =
      {x : R_154ᵐᵒᵖ | ((alphaHom (opRingEquiv.symm x) : ↥Vcap) : ℂ) * invPi_154 ∈ V₁} :=
  Set.ext fun y => R_154_mem_singularIdeal_op_iff (x := y)

end SocleValues

end DartLean
