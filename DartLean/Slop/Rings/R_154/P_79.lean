module

public import DartLean.Slop.FPF.FPFCharacterObstruction
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.Rings.R_154.Dimension
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

namespace DartLean

open Complex R_154 GaussApprox GaussDigits

namespace R_154

/-- `ℤ[i] → R_154`, `c ↦ (c, 0)`. -/
noncomputable def dg : GaussianInt →+* R_154 := diagHom.comp gaussIntToVcap

@[simp] theorem alphaHom_dg (c : GaussianInt) : ((alphaHom (dg c) : ↥Vcap) : ℂ) = (c : ℂ) := by
  simp [dg]

/-- For `z = (0, x)`: `z y = 0 ⟺ x · α(y) ∈ V₁`. -/
theorem mk_mul_eq_zero_iff {ζ : R_154Sub} (hζ : alpha ζ = 0) (y : R_154) :
    mk ζ * y = 0 ↔ vee ζ * ((alphaHom y : ↥Vcap) : ℂ) ∈ V₁ := by
  obtain ⟨η, rfl⟩ := mk_surjective y
  rw [← map_mul, mk_eq_zero_iff, alpha_mul, hζ, zero_mul, vee_mul, hζ, map_zero, zero_mul,
    zero_add, alphaHom_mk]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- `z` is killed by some power of `(π, 0)`. -/
def Tor (z : R_154) : Prop := ∃ n : ℕ, z * dg (piGauss ^ n) = 0

theorem tor_of_mem_Mideal {z : R_154} (hz : z ∈ Mideal) : Tor z := by
  obtain ⟨ζ, rfl⟩ := mk_surjective z
  have hζ : alpha ζ = 0 := mem_Mideal_mk.mp hz
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_V₁ (vee_mem ζ)
  refine ⟨n, (mk_mul_eq_zero_iff hζ _).mpr ?_⟩
  rw [alphaHom_dg, map_pow, mul_comm]
  exact hn

open scoped Classical in
/-- The least `n` with `z (πⁿ, 0) = 0` (junk `0` if none). -/
noncomputable def Nz (z : R_154) : ℕ := if h : Tor z then Nat.find h else 0

theorem mul_dg_Nz {z : R_154} (hz : Tor z) : z * dg (piGauss ^ Nz z) = 0 := by
  classical
  simp only [Nz, hz, ↓reduceDIte]
  exact Nat.find_spec hz

theorem Nz_le {z : R_154} {n : ℕ} (hn : z * dg (piGauss ^ n) = 0) : Nz z ≤ n := by
  classical
  have hz : Tor z := ⟨n, hn⟩
  simp only [Nz, hz, ↓reduceDIte]
  exact Nat.find_min' hz hn

/-- Stabilisation: `z (c_m, 0) = z (c_n, 0)` once `z (πⁿ, 0) = 0` and `n ≤ m`. -/
theorem mul_dg_cd_stable (d : Set ℕ) {z : R_154} {n m : ℕ} (hn : z * dg (piGauss ^ n) = 0)
    (hnm : n ≤ m) : z * dg (cd d m) = z * dg (cd d n) := by
  obtain ⟨w, hw⟩ := pow_dvd_cd_sub d hnm
  have : cd d m = cd d n + piGauss ^ n * w := by rw [← hw]; ring
  rw [this, map_add, map_mul, mul_add, ← mul_assoc, hn, zero_mul, add_zero]

/-- The left-linear endomorphism `φ_d` of `M`: "multiplication by the `π`-adic integer
`∑_{j ∈ d} πʲ`". -/
noncomputable def phiFun (d : Set ℕ) (z : R_154) : R_154 := z * dg (cd d (Nz z))

theorem phiFun_eq (d : Set ℕ) {z : R_154} {m : ℕ} (hm : z * dg (piGauss ^ m) = 0) :
    phiFun d z = z * dg (cd d m) :=
  (mul_dg_cd_stable d (mul_dg_Nz ⟨m, hm⟩) (Nz_le hm)).symm

theorem mul_dg_pow_add_left {z : R_154} {n : ℕ} (hn : z * dg (piGauss ^ n) = 0) (k : ℕ) :
    z * dg (piGauss ^ (n + k)) = 0 := by
  rw [pow_add, map_mul, ← mul_assoc, hn, zero_mul]

theorem mul_dg_pow_add_right {z : R_154} {n : ℕ} (hn : z * dg (piGauss ^ n) = 0) (k : ℕ) :
    z * dg (piGauss ^ (k + n)) = 0 := by
  rw [add_comm]; exact mul_dg_pow_add_left hn k

/-- `φ_d : M → R`, left `R`-linear. -/
noncomputable def phi (d : Set ℕ) : Mideal →ₗ[R_154] R_154 where
  toFun z := phiFun d z.val
  map_add' z w := by
    obtain ⟨n₁, h₁⟩ := tor_of_mem_Mideal z.property
    obtain ⟨n₂, h₂⟩ := tor_of_mem_Mideal w.property
    have h₁' := mul_dg_pow_add_left h₁ n₂
    have h₂' := mul_dg_pow_add_right h₂ n₁
    have hs : (z.val + w.val) * dg (piGauss ^ (n₁ + n₂)) = 0 := by rw [add_mul, h₁', h₂', add_zero]
    change phiFun d (z.val + w.val) = phiFun d z.val + phiFun d w.val
    rw [phiFun_eq d h₁', phiFun_eq d h₂', phiFun_eq d hs, add_mul]
  map_smul' r z := by
    obtain ⟨n, hn⟩ := tor_of_mem_Mideal z.property
    have hrz : r * z.val * dg (piGauss ^ n) = 0 := by rw [mul_assoc, hn, mul_zero]
    change phiFun d (r * z.val) = r * phiFun d z.val
    rw [phiFun_eq d hrz, phiFun_eq d hn, mul_assoc]

/-- The relations `{(l, −φ_d l) : l ∈ M}`. -/
noncomputable def Kd (d : Set ℕ) : Submodule R_154 (R_154 × R_154) :=
  LinearMap.range (Mideal.subtype.prod (-phi d))

/-- The pushout module `M_d = (R ⊕ R) / {(l, −φ_d l)}`. -/
abbrev Md (d : Set ℕ) : Type := (R_154 × R_154) ⧸ Kd d

theorem faithfulSMul_Md (d : Set ℕ) : FaithfulSMul R_154 (Md d) := by
  refine ⟨fun {r₁ r₂} h => ?_⟩
  have h1 := h (Submodule.Quotient.mk (0, 1))
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq] at h1
  obtain ⟨l, hl⟩ := h1
  have e1 := congrArg Prod.fst hl
  have e2 := congrArg Prod.snd hl
  simp only [LinearMap.prod_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_zero, mul_one, sub_zero] at e1 e2
  have hl0 : l = 0 := Subtype.ext e1
  rw [hl0] at e2
  simp only [Function.prod, map_zero] at e2
  exact (sub_eq_zero.mp e2.symm)

/-- `l_k = (0, π⁻ᵏ)`. -/
noncomputable def lkSub (k : ℕ) : R_154Sub :=
  ⟨elem 0 (piC⁻¹ ^ k), elem_mem (Subring.zero_mem _)
    (GaussRat.pow_mem (inv_mem_GaussRat (V₁_le_GaussRat (gaussInt_mem_gaussLoc _ _))
      piC_ne_zero) k)⟩

theorem alpha_lkSub (k : ℕ) : alpha (lkSub k) = 0 := elem_apply_11 _ _
theorem vee_lkSub (k : ℕ) : vee (lkSub k) = piC⁻¹ ^ k := elem_apply_01 _ _

theorem lk_mem_Mideal (k : ℕ) : mk (lkSub k) ∈ Mideal := mem_Mideal_mk.mpr (alpha_lkSub k)

theorem lk_mul_dg_pow (k : ℕ) : mk (lkSub k) * dg (piGauss ^ k) = 0 := by
  rw [mk_mul_eq_zero_iff (alpha_lkSub k), vee_lkSub, alphaHom_dg, map_pow, ← mul_pow,
    inv_mul_cancel₀ piC_ne_zero, one_pow]
  exact V₁.one_mem

/-- **The functional constraint.**  If `g : M_d → R` is linear, with `aᵢ = g(eᵢ)` and
`βᵢ = α(aᵢ)`, then `β₁ − c_k(d) β₂ ∈ πᵏ V₁` for every `k`. -/
theorem constraint (d : Set ℕ) (g : Md d →ₗ[R_154] R_154) (k : ℕ) :
    ∃ t ∈ V₁, ((alphaHom (g (Submodule.Quotient.mk (1, 0))) : ↥Vcap) : ℂ)
      - ((cd d k : GaussianInt) : ℂ) * ((alphaHom (g (Submodule.Quotient.mk (0, 1))) : ↥Vcap) : ℂ)
      = piC ^ k * t := by
  set a₁ := g (Submodule.Quotient.mk (1, 0))
  set a₂ := g (Submodule.Quotient.mk (0, 1))
  have hlin : ∀ r s : R_154, g (Submodule.Quotient.mk (r, s)) = r * a₁ + s * a₂ := by
    intro r s
    have : ((r, s) : R_154 × R_154) = r • ((1 : R_154), (0 : R_154)) + s • ((0 : R_154), (1 : R_154)) := by
      simp
    rw [this, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  set l : Mideal := ⟨mk (lkSub k), lk_mem_Mideal k⟩
  have hK : (l.val, -phi d l) ∈ Kd d := ⟨l, rfl⟩
  have h0 : g (Submodule.Quotient.mk (l.val, -phi d l)) = 0 := by
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hK, map_zero]
  rw [hlin] at h0
  have hphi : phi d l = mk (lkSub k) * dg (cd d k) := phiFun_eq d (lk_mul_dg_pow k)
  rw [hphi] at h0
  have h1 : mk (lkSub k) * (a₁ - dg (cd d k) * a₂) = 0 := by
    rw [← h0, mul_sub, ← mul_assoc, sub_eq_add_neg, ← neg_mul]
  rw [mk_mul_eq_zero_iff (alpha_lkSub k), vee_lkSub, map_sub, map_mul] at h1
  refine ⟨piC⁻¹ ^ k * (((alphaHom a₁ : ↥Vcap) : ℂ) - ((alphaHom (dg (cd d k)) * alphaHom a₂ :
    ↥Vcap) : ℂ)), h1, ?_⟩
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ piC_ne_zero, one_pow, one_mul]
  push_cast
  rw [alphaHom_dg]

/-- For every digit set `d`, some functional on `M_d` has `β₂ = α(g(e₂)) ≠ 0`, if `R_154` were
left FPF. -/
theorem exists_beta (h : P_79.left R_154) (d : Set ℕ) :
    ∃ β₁ β₂ : ℂ, β₁ ∈ Vcap ∧ β₂ ∈ Vcap ∧ β₂ ≠ 0 ∧
      ∀ k, ∃ t ∈ V₁, β₁ - ((cd d k : GaussianInt) : ℂ) * β₂ = piC ^ k * t := by
  by_contra hcon
  have hfin : Module.Finite R_154 (Md d) :=
    Module.Finite.of_surjective (Kd d).mkQ (Submodule.mkQ_surjective _)
  obtain ⟨n, f, hf⟩ := h (Md d) hfin (faithfulSMul_Md d)
  refine not_surjective_of_character_kills_dual alphaHom (fun g m => ?_) n f hf
  set a₁ := g (Submodule.Quotient.mk (1, 0))
  set a₂ := g (Submodule.Quotient.mk (0, 1))
  have hc := constraint d g
  have hβ₂ : ((alphaHom a₂ : ↥Vcap) : ℂ) = 0 := by
    by_contra hne
    exact hcon ⟨_, _, (alphaHom a₁).property, (alphaHom a₂).property, hne, hc⟩
  have hβ₁ : ((alphaHom a₁ : ↥Vcap) : ℂ) = 0 := by
    refine eq_zero_of_forall_mem_pow (Vcap_le_GaussRat (alphaHom a₁).property) fun k => ?_
    obtain ⟨t, ht, htk⟩ := hc k
    exact ⟨t, ht, by rw [← htk, hβ₂, mul_zero, sub_zero]⟩
  obtain ⟨⟨r, s⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hlin : g (Submodule.Quotient.mk (r, s)) = r * a₁ + s * a₂ := by
    have : ((r, s) : R_154 × R_154) =
        r • ((1 : R_154), (0 : R_154)) + s • ((0 : R_154), (1 : R_154)) := by simp
    rw [this, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin, map_add, map_mul, map_mul]
  apply Subtype.ext
  push_cast
  rw [hβ₁, hβ₂, mul_zero, mul_zero, add_zero]

end R_154

open R_154 in
/-- **`RING_000154` is not left FPF** (`PROP_000079`).  `End(M) ⊇ ℤ₅` (the completion of `V₁`)
acts on `M = {(0, v)} ≅ ℚ(i)/V₁`; for a digit set `d ⊆ ℕ` let `φ_d` be multiplication by the
`(2−i)`-adic integer `∑_{j ∈ d} πʲ` and `M_d = (R ⊕ R)/{(l, −φ_d l) : l ∈ M}`, a 2-generated
faithful module.  If `M_d` were a generator, some functional `g` would have
`α(g e₁) = β₁`, `α(g e₂) = β₂` not both `0`; the relations force `β₁ ≡ c_k(d) β₂ (mod πᵏ)` for all
`k`, so `β₂ ≠ 0` and `β₁/β₂ ∈ ℚ(i)` is the `π`-adic limit of the `c_k(d)`.  Distinct `d` give
distinct limits, but `Set ℕ` is uncountable and `ℚ(i)` is countable. -/
@[dart_ring_property]
theorem not_P_79_left_R_154 : ¬ P_79.left R_154 := by
  intro h
  choose β₁ β₂ hβ₁ hβ₂ hβ₂0 hc using exists_beta h
  refine not_injective_gaussRat (fun d => β₁ d * (β₂ d)⁻¹)
    (fun d => GaussRat.mul_mem (Vcap_le_GaussRat (hβ₁ d))
      (inv_mem_GaussRat (Vcap_le_GaussRat (hβ₂ d)) (hβ₂0 d))) ?_
  intro d d' hq
  simp only at hq
  by_contra hne
  obtain ⟨j, ε, hε, hdiff⟩ := exists_cd_sub hne
  obtain ⟨e, he⟩ := exists_pow_mul_mem_V₁ (inv_mem_GaussRat (Vcap_le_GaussRat (hβ₂ d)) (hβ₂0 d))
  obtain ⟨e', he'⟩ :=
    exists_pow_mul_mem_V₁ (inv_mem_GaussRat (Vcap_le_GaussRat (hβ₂ d')) (hβ₂0 d'))
  set k := j + 1 + (e + e')
  obtain ⟨t, ht, htk⟩ := hc d k
  obtain ⟨t', ht', htk'⟩ := hc d' k
  obtain ⟨w, hw⟩ := cd_sub_eq d (show j + 1 ≤ k by omega)
  obtain ⟨w', hw'⟩ := cd_sub_eq d' (show j + 1 ≤ k by omega)
  set u := (β₂ d)⁻¹
  set u' := (β₂ d')⁻¹
  have hu : β₂ d * u = 1 := mul_inv_cancel₀ (hβ₂0 d)
  have hu' : β₂ d' * u' = 1 := mul_inv_cancel₀ (hβ₂0 d')
  have hck : ((cd d k : GaussianInt) : ℂ) = β₁ d * u - piC ^ k * t * u := by
    linear_combination (-u) * htk - ((cd d k : GaussianInt) : ℂ) * hu
  have hck' : ((cd d' k : GaussianInt) : ℂ) = β₁ d' * u' - piC ^ k * t' * u' := by
    linear_combination (-u') * htk' - ((cd d' k : GaussianInt) : ℂ) * hu'
  have hT : -((w : ℂ) - (w' : ℂ)) - (piC ^ e' * (piC ^ e * u) * t - piC ^ e * (piC ^ e' * u') * t')
      ∈ V₁ := by
    refine V₁.sub_mem (V₁.neg_mem (V₁.sub_mem (gaussInt_mem_gaussLoc _ w)
      (gaussInt_mem_gaussLoc _ w'))) (V₁.sub_mem ?_ ?_)
    · exact V₁.mul_mem (V₁.mul_mem (V₁.pow_mem (gaussInt_mem_gaussLoc _ _) _) he) ht
    · exact V₁.mul_mem (V₁.mul_mem (V₁.pow_mem (gaussInt_mem_gaussLoc _ _) _) he') ht'
  refine not_eps_pow_mem (j := j + (e + e')) hε hT ?_
  linear_combination (-piC ^ (e + e')) * hdiff - piC ^ (e + e') * hw + piC ^ (e + e') * hw'
    + piC ^ (e + e') * hck - piC ^ (e + e') * hck' + piC ^ (e + e') * hq

/-- **`RING_000154` is not right FPF**, by the anti-automorphism. -/
@[dart_ring_property]
theorem not_P_79_right_R_154 : ¬ P_79.right R_154 := fun h =>
  not_P_79_left_R_154 (R_154.left_iff_right.mpr h)

end DartLean
