module

public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.Rings.R_154.P_104
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

open Complex R_154 GaussApprox

namespace R_154

/-- `y · a = 0` for `a = (0, w)`, in terms of the `α`-part of `y`: `ᾱ w ∈ V₁`. -/
theorem mul_mk_eq_zero_iff (y : R_154) {ρ : R_154Sub} (hρ : alpha ρ = 0) :
    y * mk ρ = 0 ↔ (starRingEnd ℂ) ((alphaHom y : ↥Vcap) : ℂ) * vee ρ ∈ V₁ := by
  obtain ⟨η, rfl⟩ := mk_surjective y
  rw [← map_mul, mk_eq_zero_iff, alphaHom_mk, alpha_mul, hρ, mul_zero, vee_mul, hρ, mul_zero,
    add_zero]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- An element killed on the left by all of `M` lies in `M` (`M` is divisible). -/
theorem mem_Mideal_of_forall_mul_eq_zero {a : R_154} (ha : ∀ m ∈ Mideal, m * a = 0) :
    a ∈ Mideal := by
  obtain ⟨ρ, rfl⟩ := mk_surjective a
  rw [mem_Mideal_mk]
  by_contra hβ
  set β := alpha ρ
  have hβg : β ∈ GaussRat := Vcap_le_GaussRat (alpha_mem ρ)
  have hv : (piC * β)⁻¹ ∈ GaussRat :=
    inv_mem_GaussRat (GaussRat.mul_mem (V₁_le_GaussRat (gaussInt_mem_gaussLoc _ _)) hβg)
      (mul_ne_zero piGauss_ne_zero_C hβ)
  set m : R_154Sub := ⟨elem 0 (piC * β)⁻¹, elem_mem (Subring.zero_mem _) hv⟩
  have hαm : alpha m = 0 := elem_apply_11 _ _
  have hvm : vee m = (piC * β)⁻¹ := elem_apply_01 _ _
  have h0 := ha (mk m) (mem_Mideal_mk.mpr hαm)
  rw [← map_mul, mk_eq_zero_iff, vee_mul, hαm, hvm, map_zero, zero_mul, zero_add] at h0
  apply invPi_154_notMem_V₁
  convert h0.2 using 1
  rw [invPi_154, mul_inv, mul_assoc, inv_mul_cancel₀ hβ, mul_one]

/-- `2 + i = conj(2 − i)` is a unit of `V₁`. -/
theorem inv_conj_piC_mem_V₁ : ((starRingEnd ℂ) piC)⁻¹ ∈ V₁ := by
  have h : (starRingEnd ℂ) piC = ((piGaussBar : GaussianInt) : ℂ) := by
    rw [piC, ← GaussianInt.toComplex_star]; rfl
  rw [h]
  refine inv_mem_gaussLoc prime_piGauss ?_
  rintro ⟨k, hk⟩
  have h1 := congrArg Zsqrtd.re hk
  have h2 := congrArg Zsqrtd.im hk
  simp [piGauss, piGaussBar] at h1 h2
  omega

/-- `2 − i` is a unit of `V₂`. -/
theorem inv_piC_mem_V₂ : piC⁻¹ ∈ V₂ := by
  refine inv_mem_gaussLoc prime_piGaussBar ?_
  rintro ⟨k, hk⟩
  have h1 := congrArg Zsqrtd.re hk
  have h2 := congrArg Zsqrtd.im hk
  simp [piGauss, piGaussBar] at h1 h2
  omega

/-- **The key step.**  For left ideals `B, C ⊇ M`, `w ∈ ℚ(i)` and `y₁ ∈ B`, `y₂ ∈ C` with
`ᾱᵢ w ∉ V₁` and `α₂/α₁ ∈ V₂`, the element `z = (πᴺ, 0) y₂` lies in `B ⊓ C` and still has
`ᾱ_z w ∉ V₁`. -/
theorem exists_mem_inf {B C : Ideal R_154} (hB : Mideal ≤ B) {w : ℂ} {y₁ y₂ : R_154}
    (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ C)
    (h₁ : (starRingEnd ℂ) ((alphaHom y₁ : ↥Vcap) : ℂ) * w ∉ V₁)
    (h₂ : (starRingEnd ℂ) ((alphaHom y₂ : ↥Vcap) : ℂ) * w ∉ V₁)
    (hdiv : ((alphaHom y₂ : ↥Vcap) : ℂ) * ((alphaHom y₁ : ↥Vcap) : ℂ)⁻¹ ∈ V₂) :
    ∃ z ∈ B ⊓ C, (starRingEnd ℂ) ((alphaHom z : ↥Vcap) : ℂ) * w ∉ V₁ := by
  set α₁ : ℂ := ((alphaHom y₁ : ↥Vcap) : ℂ)
  set α₂ : ℂ := ((alphaHom y₂ : ↥Vcap) : ℂ)
  have hα₁ : α₁ ≠ 0 := fun h => h₁ (by rw [h, map_zero, zero_mul]; exact V₁.zero_mem)
  have hα₁g : α₁⁻¹ ∈ GaussRat := inv_mem_GaussRat (Vcap_le_GaussRat (alphaHom y₁).property) hα₁
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_V₁ hα₁g
  have hπN : piC ^ N ∈ Vcap := by
    rw [piC, ← map_pow]; exact gaussInt_mem_Vcap _
  set δ : ℂ := piC ^ N * α₂ * α₁⁻¹
  have hδ : δ ∈ Vcap := by
    refine ⟨?_, ?_⟩
    · have : δ = (piC ^ N * α₁⁻¹) * α₂ := by ring
      rw [this]; exact V₁.mul_mem hN (Vcap_le_V₁ (alphaHom y₂).property)
    · have : δ = piC ^ N * (α₂ * α₁⁻¹) := by ring
      rw [this]; exact V₂.mul_mem (Vcap_le_V₂ hπN) hdiv
  refine ⟨diag ⟨piC ^ N, hπN⟩ * y₂, ⟨?_, Ideal.mul_mem_left _ _ hy₂⟩, ?_⟩
  · have hsplit : diag ⟨piC ^ N, hπN⟩ * y₂
        = diag ⟨δ, hδ⟩ * y₁ + (diag ⟨piC ^ N, hπN⟩ * y₂ - diag ⟨δ, hδ⟩ * y₁) := by abel
    rw [hsplit]
    refine B.add_mem (Ideal.mul_mem_left _ _ hy₁) (hB ?_)
    rw [Mideal, RingHom.mem_ker, map_sub, map_mul, map_mul, alphaHom_diag, alphaHom_diag,
      sub_eq_zero]
    apply Subtype.ext
    change piC ^ N * α₂ = δ * α₁
    simp only [δ]
    field_simp
  · rw [map_mul, alphaHom_diag]
    change (starRingEnd ℂ) (piC ^ N * α₂) * w ∉ V₁
    intro hmem
    apply h₂
    have : (starRingEnd ℂ) α₂ * w
        = ((starRingEnd ℂ) piC)⁻¹ ^ N * ((starRingEnd ℂ) (piC ^ N * α₂) * w) := by
      rw [map_mul, map_pow, inv_pow]
      have hc : (starRingEnd ℂ) piC ^ N ≠ 0 :=
        pow_ne_zero _ ((map_ne_zero _).mpr piGauss_ne_zero_C)
      field_simp
    rw [this]
    exact V₁.mul_mem (V₁.pow_mem inv_conj_piC_mem_V₁ N) hmem

/-- **`r(B ⊓ C) = r(B) ∪ r(C)`** for left ideals of `R_154`. -/
theorem rann_inf {B C : Ideal R_154} {a : R_154} (ha : ∀ y ∈ B ⊓ C, y * a = 0) :
    (∀ y ∈ B, y * a = 0) ∨ (∀ y ∈ C, y * a = 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨y₁, hy₁, hy₁a⟩, ⟨y₂, hy₂, hy₂a⟩⟩ := hcon
  have hBC : ¬ B ≤ C := fun h => hy₁a (ha y₁ ⟨hy₁, h hy₁⟩)
  have hCB : ¬ C ≤ B := fun h => hy₂a (ha y₂ ⟨h hy₂, hy₂⟩)
  have hMB : Mideal ≤ B := by
    rcases le_Mideal_or_Mideal_le B with h | h
    · rcases le_Mideal_or_Mideal_le C with h' | h'
      · rcases le_or_le_of_le_Mideal h h' with h'' | h''
        · exact absurd h'' hBC
        · exact absurd h'' hCB
      · exact absurd (h.trans h') hBC
    · exact h
  have hMC : Mideal ≤ C := by
    rcases le_Mideal_or_Mideal_le C with h | h
    · exact absurd (h.trans hMB) hCB
    · exact h
  have haM : a ∈ Mideal := mem_Mideal_of_forall_mul_eq_zero fun m hm => ha m ⟨hMB hm, hMC hm⟩
  obtain ⟨ρ, rfl⟩ := mk_surjective a
  have hρ : alpha ρ = 0 := mem_Mideal_mk.mp haM
  rw [Ne, mul_mk_eq_zero_iff _ hρ] at hy₁a hy₂a
  have hα₁ : ((alphaHom y₁ : ↥Vcap) : ℂ) ≠ 0 := fun h =>
    hy₁a (by rw [h, map_zero, zero_mul]; exact V₁.zero_mem)
  have hα₂ : ((alphaHom y₂ : ↥Vcap) : ℂ) ≠ 0 := fun h =>
    hy₂a (by rw [h, map_zero, zero_mul]; exact V₁.zero_mem)
  have hq : ((alphaHom y₂ : ↥Vcap) : ℂ) * ((alphaHom y₁ : ↥Vcap) : ℂ)⁻¹ ∈ GaussRat :=
    GaussRat.mul_mem (Vcap_le_GaussRat (alphaHom y₂).property)
      (inv_mem_GaussRat (Vcap_le_GaussRat (alphaHom y₁).property) hα₁)
  obtain ⟨z, hz, hza⟩ : ∃ z ∈ B ⊓ C, (starRingEnd ℂ) ((alphaHom z : ↥Vcap) : ℂ) * vee ρ ∉ V₁ := by
    rcases gaussLoc_total prime_piGaussBar hq (mul_ne_zero hα₂ (inv_ne_zero hα₁)) with h | h
    · exact exists_mem_inf hMB hy₁ hy₂ hy₁a hy₂a h
    · obtain ⟨z, hz, hza⟩ := exists_mem_inf hMC hy₂ hy₁ hy₂a hy₁a (by
        rw [mul_inv, inv_inv, mul_comm] at h; exact h)
      exact ⟨z, ⟨hz.2, hz.1⟩, hza⟩
  exact hza ((mul_mk_eq_zero_iff z hρ).mp (ha z hz))

end R_154

/-- **`RING_000154` is left Ikeda–Nakayama** (`PROP_000106`): for left ideals `B, C`,
`r(B ⊓ C) = r(B) ∪ r(C)`.  Comparable pairs are trivial; incomparable ones both contain `M`, and
then `a = (0, w)` with `r(I ⊇ M) = {(0, w) : ᾱ w ∈ V₁ ∀ α ∈ I}`, an `lcm` computation in the
semilocal PID `V`. -/
@[dart_ring_property]
theorem P_106_left_R_154 : P_106.left R_154 := by
  intro B C a
  constructor
  · intro ha
    rcases rann_inf ha with h | h
    · exact ⟨a, 0, h, fun y _ => mul_zero y, (add_zero a).symm⟩
    · exact ⟨0, a, fun y _ => mul_zero y, h, (zero_add a).symm⟩
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

/-- **`RING_000154` is right Ikeda–Nakayama**, by the anti-automorphism. -/
@[dart_ring_property]
theorem P_106_right_R_154 : P_106.right R_154 := R_154.left_iff_right.mp P_106_left_R_154

end DartLean
