module

public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.Rings.R_154.Socle
public import DartLean.Slop.Triangular.TriangularSocle

@[expose] public section

namespace DartLean

open Complex R_154 GaussApprox

namespace R_154

/-- `2 + i` as a complex number. -/
noncomputable abbrev piBarC : ℂ := ((piGaussBar : GaussianInt) : ℂ)

theorem conj_piBarC : (starRingEnd ℂ) piBarC = piC := by
  rw [piBarC, ← GaussianInt.toComplex_star]; rfl

/-- The diagonal element `(2 + i, 0)`. -/
noncomputable def dBar : R_154 := diag ⟨piBarC, gaussInt_mem_Vcap _⟩

theorem mk_mul_mk_eq_zero_of_alpha {x y : R_154Sub} (hx : alpha x = 0) (hy : alpha y = 0) :
    mk x * mk y = 0 := by
  rw [← map_mul, mk_eq_zero_iff, alpha_mul, hx, zero_mul, vee_mul, hx, hy, map_zero, zero_mul,
    mul_zero, add_zero]
  exact ⟨rfl, V₁.zero_mem⟩

/-- `M · M = 0`. -/
theorem mul_eq_zero_of_mem_Mideal {m c : R_154} (hm : m ∈ Mideal) (hc : c ∈ Mideal) :
    m * c = 0 := by
  obtain ⟨μ, rfl⟩ := mk_surjective m
  obtain ⟨γ, rfl⟩ := mk_surjective c
  exact mk_mul_mk_eq_zero_of_alpha (mem_Mideal_mk.mp hm) (mem_Mideal_mk.mp hc)

/-- `(2 + i, 0)` kills the socle `S`. -/
theorem dBar_mul_eq_zero {z : R_154} (hz : z ∈ socleIdeal) : dBar * z = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨σ, rfl⟩ := mk_surjective s
  rw [dBar, diag, u_154, ← map_mul, ← map_mul, mk_eq_zero_iff]
  have hαu : alpha u_154Sub = 0 := elem_apply_11 _ _
  have hvu : vee u_154Sub = invPi_154 := elem_apply_01 _ _
  refine ⟨by rw [alpha_mul, alpha_mul, hαu, mul_zero, mul_zero], ?_⟩
  have h1 : alpha ⟨elem piBarC 0, elem_mem (gaussInt_mem_Vcap _) (Subring.zero_mem _)⟩ = piBarC :=
    elem_apply_11 _ _
  have h2 : vee ⟨elem piBarC 0, elem_mem (gaussInt_mem_Vcap _) (Subring.zero_mem _)⟩ = 0 :=
    elem_apply_01 _ _
  rw [vee_mul, vee_mul, h1, h2, hαu, hvu, mul_zero, add_zero, zero_mul, add_zero, conj_piBarC,
    invPi_154, mul_comm, mul_assoc, inv_mul_cancel₀ piGauss_ne_zero_C, mul_one]
  exact Vcap_le_V₁ (conj_mem_Vcap (alpha_mem σ))

/-- `M = (2 + i, 0) · M`. -/
theorem exists_dBar_mul {m : R_154} (hm : m ∈ Mideal) : ∃ m' ∈ Mideal, m = dBar * m' := by
  obtain ⟨μ, rfl⟩ := mk_surjective m
  have hμ : alpha μ = 0 := mem_Mideal_mk.mp hm
  have hv : vee μ * piC⁻¹ ∈ GaussRat :=
    GaussRat.mul_mem (vee_mem μ) (inv_mem_GaussRat
      (V₁_le_GaussRat (gaussInt_mem_gaussLoc _ _)) piGauss_ne_zero_C)
  set m' : R_154Sub := ⟨elem 0 (vee μ * piC⁻¹), elem_mem (Subring.zero_mem _) hv⟩
  have hαm' : alpha m' = 0 := elem_apply_11 _ _
  have hvm' : vee m' = vee μ * piC⁻¹ := elem_apply_01 _ _
  refine ⟨mk m', mem_Mideal_mk.mpr hαm', ?_⟩
  rw [dBar, diag, ← map_mul]
  congr 1
  have h1 : alpha ⟨elem piBarC 0, elem_mem (gaussInt_mem_Vcap _) (Subring.zero_mem _)⟩ = piBarC :=
    elem_apply_11 _ _
  have h2 : vee ⟨elem piBarC 0, elem_mem (gaussInt_mem_Vcap _) (Subring.zero_mem _)⟩ = 0 :=
    elem_apply_01 _ _
  refine ext_coords ?_ ?_
  · rw [alpha_mul, hμ, hαm', mul_zero]
  · rw [vee_mul, h1, h2, hvm', hαm', conj_piBarC, zero_mul, add_zero, mul_comm (vee μ),
      ← mul_assoc, mul_inv_cancel₀ piGauss_ne_zero_C, one_mul]

/-- Any atom of the left-ideal lattice is `S`. -/
theorem eq_socleIdeal_of_isAtom {A : Ideal R_154} (hA : IsAtom A) : A = socleIdeal := by
  have h := socleIdeal_inf_ne_bot hA.1
  have h1 : socleIdeal ⊓ A = socleIdeal :=
    (isAtom_socleIdeal.le_iff.mp inf_le_left).resolve_left h
  have h2 : socleIdeal ⊓ A = A := (hA.le_iff.mp inf_le_right).resolve_left h
  rw [← h2, h1]

/-- `S` lies in every nonzero left ideal. -/
theorem socleIdeal_le {K : Ideal R_154} (hK : K ≠ ⊥) : socleIdeal ≤ K := by
  have h1 : socleIdeal ⊓ K = socleIdeal :=
    (isAtom_socleIdeal.le_iff.mp inf_le_left).resolve_left (socleIdeal_inf_ne_bot hK)
  exact h1 ▸ inf_le_right

end R_154

open R_154 SimpleInjectiveRules in
/-- **`RING_000154` is left simple-injective** (`PROP_000107`).  The simple image of
`f : T → R` is the socle `S = R·(0, 1/(2−i))`.  If `T ⊆ M`, the chain of left ideals inside `M`
and the duo-type identity `r t = t · (r̄, 0)` (for `t ∈ M`) run the usual uniserial argument.  If
`T ⊇ M`, then `f` kills `M = (2+i, 0)·M` (as `(2+i, 0)` kills `S`), `T = R t + M` for a `t` whose
`α`-part generates the ideal `α(T)` of the PID `V`, and `f` is right multiplication by
`c = (0, κ/ᾱ_t) ∈ M` where `f(t) = (0, κ)`. -/
@[dart_ring_property]
theorem P_107_left_R_154 : P_107.left R_154 := by
  rw [P_107_left_iff]
  intro T f hs
  have hA := isAtom_range hs
  have hAS := eq_socleIdeal_of_isAtom hA
  have hfS : ∀ x : T, f x ∈ socleIdeal := fun x => hAS ▸ LinearMap.mem_range_self f x
  obtain ⟨_, ⟨⟨t, htT⟩, rfl⟩, hk0⟩ := (Submodule.ne_bot_iff _).mp hA.1
  set k := f ⟨t, htT⟩ with hkdef
  rcases le_Mideal_or_Mideal_le T with hTM | hMT
  · -- `T ⊆ M`
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hk0 (by rw [hkdef, show (⟨0, htT⟩ : T) = 0 from rfl, map_zero])
    have hspan_ne : Ideal.span {t} ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    have hkt : k ∈ Ideal.span {t} := socleIdeal_le hspan_ne (hfS _)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hkt
    have htM : t ∈ Mideal := hTM htT
    set cα : ℂ := (starRingEnd ℂ) ((alphaHom r : ↥Vcap) : ℂ)
    have hcα : cα ∈ Vcap := conj_mem_Vcap (alphaHom r).property
    set cSub : R_154Sub := ⟨elem cα 0, elem_mem hcα (Subring.zero_mem _)⟩
    set c : R_154 := mk cSub
    have hc1 : alpha cSub = cα := elem_apply_11 _ _
    have hc2 : vee cSub = 0 := elem_apply_01 _ _
    have htc : t * c = k := by
      rw [← hr]
      obtain ⟨τ, rfl⟩ := mk_surjective t
      obtain ⟨ρ, rfl⟩ := mk_surjective r
      have hτ : alpha τ = 0 := mem_Mideal_mk.mp htM
      have hcα' : cα = (starRingEnd ℂ) (alpha ρ) := by simp only [cα, alphaHom_mk]
      rw [← map_mul, ← map_mul]
      refine mk_eq_mk_iff.mpr ⟨?_, ?_⟩
      · rw [alpha_mul, alpha_mul, hτ, zero_mul, mul_zero]
      · rw [vee_mul, vee_mul, hτ, map_zero, zero_mul, zero_add, mul_zero, add_zero, hc1,
          hcα', mul_comm, sub_self]
        exact V₁.zero_mem
    refine ⟨c, fun x hx => ?_⟩
    have hfx : f ⟨x, hx⟩ ∈ Ideal.span {k} := by
      have hK := eq_span_of_isAtom hA (LinearMap.mem_range_self f ⟨t, htT⟩) hk0
      have := LinearMap.mem_range_self f ⟨x, hx⟩
      rw [← hK] at this
      exact this
    obtain ⟨s, hs'⟩ := Ideal.mem_span_singleton'.mp hfx
    have huT : x - s * t ∈ T := T.sub_mem hx (T.mul_mem_left s htT)
    have hfu : f ⟨x - s * t, huT⟩ = 0 := by
      have : (⟨x - s * t, huT⟩ : T) = ⟨x, hx⟩ - s • ⟨t, htT⟩ := rfl
      rw [this, map_sub, map_smul, smul_eq_mul, ← hs', ← hkdef, sub_self]
    rcases span_comparable_of_mem_Mideal (hTM huT) htM with h | h
    · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      have hfu' : f ⟨x - s * t, huT⟩ = a * k := by
        have : (⟨x - s * t, huT⟩ : T) = a • ⟨t, htT⟩ := Subtype.ext ha.symm
        rw [this, map_smul, smul_eq_mul]
      have hu0 : (x - s * t) * c = 0 := by
        rw [← ha, mul_assoc, htc, ← hfu', hfu]
      calc f ⟨x, hx⟩ = s * k := hs'.symm
        _ = s * t * c := by rw [mul_assoc, htc]
        _ = x * c := by
          conv_rhs => rw [show x = s * t + (x - s * t) by abel]
          rw [add_mul, hu0, add_zero]
    · exfalso
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      apply hk0
      have : (⟨t, htT⟩ : T) = a • ⟨x - s * t, huT⟩ := Subtype.ext ha.symm
      rw [hkdef, this, map_smul, hfu, smul_zero]
  · -- `M ⊆ T`: `f` kills `M`
    have hfM : ∀ (m : R_154) (hm : m ∈ Mideal), f ⟨m, hMT hm⟩ = 0 := by
      intro m hm
      obtain ⟨m', hm', rfl⟩ := exists_dBar_mul hm
      have : (⟨dBar * m', hMT hm⟩ : T) = dBar • ⟨m', hMT hm'⟩ := rfl
      rw [this, map_smul, smul_eq_mul]
      exact dBar_mul_eq_zero (hfS _)
    -- a generator of `α(T)` in the PID `V`
    obtain ⟨α₀, hα₀⟩ := (IsPrincipalIdealRing.principal (Ideal.map alphaHom T)).principal
    have hα₀I : α₀ ∈ Ideal.map alphaHom T := hα₀ ▸ Submodule.mem_span_singleton_self α₀
    obtain ⟨t₀, ht₀T, ht₀⟩ :=
      (Ideal.mem_map_iff_of_surjective alphaHom alphaHom_surjective).mp hα₀I
    have hfx : ∀ (x : R_154) (hx : x ∈ T), ∃ γ : ↥Vcap,
        f ⟨x, hx⟩ = diag γ * f ⟨t₀, ht₀T⟩ ∧ x - diag γ * t₀ ∈ Mideal := by
      intro x hx
      have hmem : alphaHom x ∈ Ideal.map alphaHom T := Ideal.mem_map_of_mem _ hx
      rw [hα₀, Submodule.mem_span_singleton] at hmem
      obtain ⟨γ, hγ⟩ := hmem
      have hm : x - diag γ * t₀ ∈ Mideal := by
        rw [Mideal, RingHom.mem_ker, map_sub, map_mul, alphaHom_diag, ht₀, ← smul_eq_mul, hγ,
          sub_self]
      refine ⟨γ, ?_, hm⟩
      have hsplit : (⟨x, hx⟩ : T) = diag γ • ⟨t₀, ht₀T⟩ + ⟨x - diag γ * t₀, hMT hm⟩ :=
        Subtype.ext (by simp)
      rw [hsplit, map_add, map_smul, hfM _ hm, add_zero, smul_eq_mul]
    set k₀ := f ⟨t₀, ht₀T⟩ with hk₀def
    have hk₀ : k₀ ≠ 0 := by
      intro h
      apply hk0
      obtain ⟨γ, hγ, -⟩ := hfx t htT
      rw [hkdef, hγ, h, mul_zero]
    have hk₀M : k₀ ∈ Mideal := socleIdeal_le_Mideal (hfS _)
    have ht₀M : t₀ ∉ Mideal := fun h => hk₀ (hfM t₀ h)
    obtain ⟨τ, hτ⟩ := mk_surjective t₀
    obtain ⟨κ, hκ⟩ := mk_surjective k₀
    have hατ : alpha τ ≠ 0 := fun h => ht₀M (hτ ▸ mem_Mideal_mk.mpr h)
    have hακ : alpha κ = 0 := mem_Mideal_mk.mp (hκ ▸ hk₀M)
    have hconj : (starRingEnd ℂ) (alpha τ) ≠ 0 := (map_ne_zero _).mpr hατ
    have hw : vee κ * ((starRingEnd ℂ) (alpha τ))⁻¹ ∈ GaussRat :=
      GaussRat.mul_mem (vee_mem κ)
        (inv_mem_GaussRat (Vcap_le_GaussRat (conj_mem_Vcap (alpha_mem τ))) hconj)
    set cSub : R_154Sub := ⟨elem 0 (vee κ * ((starRingEnd ℂ) (alpha τ))⁻¹),
      elem_mem (Subring.zero_mem _) hw⟩
    have hc1 : alpha cSub = 0 := elem_apply_11 _ _
    have hc2 : vee cSub = vee κ * ((starRingEnd ℂ) (alpha τ))⁻¹ := elem_apply_01 _ _
    have hcM : mk cSub ∈ Mideal := mem_Mideal_mk.mpr hc1
    have htc : t₀ * mk cSub = k₀ := by
      rw [← hτ, ← hκ, ← map_mul]
      congr 1
      refine ext_coords ?_ ?_
      · rw [alpha_mul, hc1, mul_zero, hακ]
      · rw [vee_mul, hc1, hc2, mul_zero, add_zero, mul_comm (vee κ), ← mul_assoc,
          mul_inv_cancel₀ hconj, one_mul]
    refine ⟨mk cSub, fun x hx => ?_⟩
    obtain ⟨γ, hγ, hm⟩ := hfx x hx
    rw [hγ, ← htc, ← mul_assoc]
    conv_rhs => rw [show x = diag γ * t₀ + (x - diag γ * t₀) by abel]
    rw [add_mul, mul_eq_zero_of_mem_Mideal hm hcM, add_zero]

/-- **`RING_000154` is right simple-injective**, by the anti-automorphism. -/
@[dart_ring_property]
theorem P_107_right_R_154 : P_107.right R_154 := R_154.left_iff_right.mp P_107_left_R_154

end DartLean
