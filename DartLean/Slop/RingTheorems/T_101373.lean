module

public import DartLean.Slop.Matrix.CompressibleInjective
public import DartLean.Slop.Annihilators.Singular
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_11.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101373` — semiprime ∧ left self-injective ⟹ compressible

**Proof.**  Let `e` be an idempotent, `x ∈ Z(eRe)`, `I = R e R` and `A = r(I) = {y | e R y = 0}`,
a two-sided ideal.

1. *`I ∩ A = 0`*: for `w ∈ I ∩ A`, `w r ∈ I` and `I w = 0`, so `w R w = 0`.
2. *The map `φ : I → R`, `∑ cᵢ aᵢ e bᵢ ↦ ∑ cᵢ aᵢ x bᵢ` is well defined* (semiprimeness): if
   `∑ cᵢ aᵢ e bᵢ = 0`, the element `s = ∑ cᵢ aᵢ x bᵢ ∈ I` has `e p s q e = 0` for all `p, q`
   (`x` commutes with `eRe`), hence `s I = 0`, hence `s R s ⊆ s I = 0`.
3. *`φ ⊕ 0 : I ⊕ A → R` is a well-defined left-linear map* (by 1 and 2).  Left self-injectivity
   (Baer) makes it right multiplication by some `c`: `φ(w) = w c` on `I` and `A c = 0`.
4. *`c` is central*: `d = r c - c r` has `I d = 0` (`φ` is also right linear), so `d ∈ A`; then
   `(d r') d = (d r' r) c - (d r') c r = 0` since `A` is a right ideal with `A c = 0`.
5. `x = φ(e) = e c = e c e ∈ e Z(R) e`.

This is the classical fact that a semiprime left self-injective ring is its own central closure,
specialised to the bimodule maps `R e R → R` coming from `Z(eRe)`.

**Citation.**  No published source is known.  Compare Berberian, *Baer \*-Rings*, 3.26–3.27 (`LOG_000369`), which needs the
ring to be Baer/continuous; here neither nonsingularity nor CS is assumed. -/

variable {R : Type u} [Ring R]

/-- **Semiprime left self-injective rings are compressible.** -/
theorem p144_of_semiprime_of_injective (hsemi : P_11 R) (inj : Module.Injective R R) :
    P_144 R := by
  intro e he
  have hsemi' : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := hsemi
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter he)
  rintro x ⟨⟨s, hs⟩, hcomm⟩
  have hee : e * e = e := he.eq
  have hxf : x = e * x * e := by
    rw [← hs]
    change e * s * e = e * (e * s * e) * e
    exact (corner_eq_self he s).symm
  have hex : e * x = x := by rw [hxf, ← mul_assoc, ← mul_assoc, hee]
  have hcomm' : ∀ r : R, x * (e * r * e) = (e * r * e) * x := fun r => hcomm _ ⟨r, rfl⟩
  -- the generators of `I` and their `x`-twists
  set T : (R × R →₀ R) →ₗ[R] R :=
    Finsupp.linearCombination R (fun p : R × R => p.1 * e * p.2) with hT
  set S : (R × R →₀ R) →ₗ[R] R :=
    Finsupp.linearCombination R (fun p : R × R => p.1 * x * p.2) with hS
  have hTsingle : ∀ a b c : R, T (Finsupp.single (a, b) c) = c * (a * e * b) := by
    intro a b c; simp [hT, Finsupp.linearCombination_single, smul_eq_mul]
  have hSsingle : ∀ a b c : R, S (Finsupp.single (a, b) c) = c * (a * x * b) := by
    intro a b c; simp [hS, Finsupp.linearCombination_single, smul_eq_mul]
  -- right multiplication shifts generators
  have hshift : ∀ (t : R × R →₀ R) (r : R),
      ∃ t' : R × R →₀ R, T t' = T t * r ∧ S t' = S t * r := by
    intro t r
    refine Finsupp.induction_linear t ?_ ?_ ?_
    · exact ⟨0, by simp, by simp⟩
    · rintro t₁ t₂ ⟨t₁', h₁, h₁'⟩ ⟨t₂', h₂, h₂'⟩
      exact ⟨t₁' + t₂', by simp [map_add, h₁, h₂, add_mul], by simp [map_add, h₁', h₂', add_mul]⟩
    · rintro ⟨a, b⟩ c
      exact ⟨Finsupp.single (a, b * r) c, by rw [hTsingle, hTsingle]; noncomm_ring,
        by rw [hSsingle, hSsingle]; noncomm_ring⟩
  -- `S t ∈ I`
  have hSI : ∀ t : R × R →₀ R, ∃ t', T t' = S t := by
    intro t
    refine Finsupp.induction_linear t ?_ ?_ ?_
    · exact ⟨0, by simp⟩
    · rintro t₁ t₂ ⟨t₁', h₁⟩ ⟨t₂', h₂⟩
      exact ⟨t₁' + t₂', by simp [map_add, h₁, h₂]⟩
    · rintro ⟨a, b⟩ c
      refine ⟨Finsupp.single (a, x * b) c, ?_⟩
      rw [hTsingle, hSsingle]
      calc c * (a * e * (x * b)) = c * (a * (e * x) * b) := by noncomm_ring
        _ = c * (a * x * b) := by rw [hex]
  -- the two-sided ideal `A = r(I)`
  let A : Submodule R R :=
    { carrier := {y | ∀ b, e * b * y = 0}
      add_mem' := fun {y₁ y₂} h₁ h₂ b => by
        change e * b * (y₁ + y₂) = 0; rw [mul_add, h₁ b, h₂ b, add_zero]
      zero_mem' := fun b => mul_zero _
      smul_mem' := fun c y hy b => by
        change e * b * (c * y) = 0
        rw [show e * b * (c * y) = e * (b * c) * y by noncomm_ring]; exact hy _ }
  have hmemA : ∀ y, y ∈ A ↔ ∀ b, e * b * y = 0 := fun _ => Iff.rfl
  have hAright : ∀ y ∈ A, ∀ r, y * r ∈ A := by
    intro y hy r b
    rw [← mul_assoc, hy b, zero_mul]
  -- `I A = 0`
  have hTA : ∀ (t : R × R →₀ R), ∀ y ∈ A, T t * y = 0 := by
    intro t y hy
    refine Finsupp.induction_linear t ?_ ?_ ?_
    · simp
    · intro t₁ t₂ h₁ h₂; rw [map_add, add_mul, h₁, h₂, add_zero]
    · rintro ⟨a, b⟩ c
      rw [hTsingle, show c * (a * e * b) * y = c * a * (e * b * y) by noncomm_ring, hy b,
        mul_zero]
  -- (1) `I ∩ A = 0`
  have hIA : ∀ t : R × R →₀ R, T t ∈ A → T t = 0 := by
    intro t ht
    refine hsemi' _ fun r => ?_
    obtain ⟨t', h1, -⟩ := hshift t r
    rw [← h1]
    exact hTA t' _ ht
  -- the Peirce identity
  have hkey : ∀ (t : R × R →₀ R) (p q : R), e * p * S t * q * e = (e * p * T t * q * e) * x := by
    intro t
    refine Finsupp.induction_linear t ?_ ?_ ?_
    · intro p q; simp
    · intro t₁ t₂ h₁ h₂ p q
      simp only [map_add, mul_add, add_mul, h₁, h₂]
    · rintro ⟨a, b⟩ c p q
      rw [hSsingle, hTsingle]
      have e1 : e * p * (c * (a * x * b)) * q * e
          = e * p * c * a * (e * x * e) * (b * q * e) := by rw [← hxf]; noncomm_ring
      have e2 : e * p * c * a * (e * x * e) * (b * q * e)
          = (e * p * c * a * e) * (x * (e * (b * q) * e)) := by noncomm_ring
      rw [e1, e2, hcomm' (b * q)]
      calc (e * p * c * a * e) * ((e * (b * q) * e) * x)
          = e * p * c * a * (e * e) * (b * q) * e * x := by noncomm_ring
        _ = e * p * c * a * e * (b * q) * e * x := by rw [hee]
        _ = e * p * (c * (a * e * b)) * q * e * x := by noncomm_ring
  -- (2) well-definedness of `φ`
  have hwd : ∀ t : R × R →₀ R, T t = 0 → S t = 0 := by
    intro t ht
    have hz : ∀ p q : R, e * p * S t * q * e = 0 := by
      intro p q; rw [hkey t p q, ht]; simp
    have hann : ∀ a b : R, S t * (a * e * b) = 0 := by
      intro a b
      refine hsemi' _ fun r => ?_
      have hmid : S t * (a * e * b) * r * (S t * (a * e * b))
          = S t * a * (e * (b * r) * S t * a * e) * b := by noncomm_ring
      rw [hmid, hz (b * r) a]
      simp
    have hannT : ∀ t'' : R × R →₀ R, S t * T t'' = 0 := by
      intro t''
      refine Finsupp.induction_linear t'' ?_ ?_ ?_
      · simp
      · intro t₁ t₂ h₁ h₂; rw [map_add, mul_add, h₁, h₂, add_zero]
      · rintro ⟨a, b⟩ c
        rw [hTsingle, show S t * (c * (a * e * b)) = S t * (c * a * e * b) by noncomm_ring, hann]
    refine hsemi' _ fun r => ?_
    obtain ⟨t', ht'⟩ := hSI t
    calc S t * r * S t = S t * T (r • t') := by
          rw [map_smul, ht', smul_eq_mul, mul_assoc]
      _ = 0 := hannT _
  -- (3) the map `φ ⊕ 0` on `I ⊕ A`
  set L : ((R × R →₀ R) × A) →ₗ[R] R := T.coprod A.subtype with hL
  set M : ((R × R →₀ R) × A) →ₗ[R] R := S.coprod 0 with hM
  have hLapp : ∀ p : (R × R →₀ R) × A, L p = T p.1 + p.2 := fun p => by simp [hL]
  have hMapp : ∀ p : (R × R →₀ R) × A, M p = S p.1 := fun p => by simp [hM]
  have hker : LinearMap.ker L ≤ LinearMap.ker M := by
    intro p hp
    have hp0 : T p.1 + p.2 = 0 := by rw [← hLapp]; exact hp
    have hTp : T p.1 ∈ A := by
      rw [eq_neg_of_add_eq_zero_left hp0]; exact A.neg_mem p.2.property
    change M p = 0
    rw [hMapp]
    exact hwd _ (hIA _ hTp)
  set ψ : LinearMap.range L →ₗ[R] R :=
    ((LinearMap.ker L).liftQ M hker).comp (L.quotKerEquivRange.symm : LinearMap.range L →ₗ[R] _)
    with hψdef
  have hψ : ∀ (p : (R × R →₀ R) × A) (h : L p ∈ LinearMap.range L), ψ ⟨L p, h⟩ = M p := by
    intro p h
    have h2 : L.quotKerEquivRange.symm ⟨L p, h⟩ = (LinearMap.ker L).mkQ p :=
      LinearMap.quotKerEquivRange_symm_apply_image L p h
    simp only [hψdef, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [h2, Submodule.mkQ_apply, Submodule.liftQ_apply]
  obtain ⟨c, hc⟩ := exists_forall_eq_mul_of_injective inj (LinearMap.range L) ψ
  have hcL : ∀ p : (R × R →₀ R) × A, S p.1 = (T p.1 + p.2) * c := by
    intro p
    rw [← hMapp, ← hψ p (LinearMap.mem_range_self L p), hc, hLapp]
  have hST : ∀ t, S t = T t * c := fun t => by simpa using hcL (t, 0)
  have hAc : ∀ y ∈ A, y * c = 0 := fun y hy => by simpa using (hcL (0, ⟨y, hy⟩)).symm
  -- (4) `c` is central
  have hcentral : ∀ r : R, r * c = c * r := by
    intro r
    set d : R := r * c - c * r with hd
    have hdA : d ∈ A := by
      intro b
      obtain ⟨t', h1, h2⟩ := hshift (Finsupp.single (1, b) 1) r
      have hTb : T (Finsupp.single (1, b) 1) = e * b := by rw [hTsingle]; simp
      rw [hTb] at h1
      calc e * b * d = e * b * r * c - e * b * c * r := by rw [hd]; noncomm_ring
        _ = S t' - S (Finsupp.single (1, b) 1) * r := by rw [hST, hST, h1, hTb]
        _ = 0 := by rw [h2, sub_self]
    have hd0 : d = 0 := by
      refine hsemi' _ fun r' => ?_
      have hdr : d * r' ∈ A := hAright d hdA r'
      calc d * r' * d = d * r' * r * c - d * r' * c * r := by rw [hd]; noncomm_ring
        _ = 0 := by rw [hAc _ (hAright _ hdr r), hAc _ hdr, zero_mul, sub_self]
    rw [hd, sub_eq_zero] at hd0
    exact hd0
  -- (5) `x = e c e`
  refine ⟨c, Semigroup.mem_center_iff.mpr fun g => hcentral g, ?_⟩
  have h1 := hST (Finsupp.single (1, 1) 1)
  rw [hSsingle, hTsingle] at h1
  simp only [one_mul, mul_one] at h1
  change e * c * e = x
  rw [mul_assoc, ← hcentral e, ← mul_assoc, hee, ← h1]

/-- **T_101373**: semiprime ∧ self-injective (left) ⟹ compressible. -/
@[dart_ring_theorem]
theorem T_101373 : P_80.left R ∧ P_11 R → P_144 R :=
  fun ⟨h80, h11⟩ => p144_of_semiprime_of_injective h11 h80

/-- The opposite-ring form of `T_101373`. -/
theorem T_101373_right : P_80.right R ∧ P_11 R → P_144 R :=
  fun ⟨h80, h11⟩ => (SymmetricRingProperty.symmetric_iff R P_144).mpr
    (T_101373 (R := Rᵐᵒᵖ) ⟨h80, P_11.symmetric h11⟩)

end DartLean
