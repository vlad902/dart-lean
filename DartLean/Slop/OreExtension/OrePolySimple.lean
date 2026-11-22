module

public import DartLean.Slop.OreExtension.OrePolyDegree
public import Mathlib.RingTheory.SimpleRing.Basic

@[expose] public section

namespace DartLean

/-! # Simplicity of the Ore extension `k[t; σ, δ]`

General Ore-extension theory.  Every declaration here is stated for an arbitrary Ore extension
`OrePoly δ`; the `RING_000118` corollaries are in `DartLean/Slop/Rings/R_118/Simplicity.lean`.
-/

namespace OrePoly

variable {K : Type u} [DivisionRing K] {σ : K →+* K} (δ : OreDerivation K σ)

/-- *An Ore extension `K[t; σ, δ]` of a division ring of characteristic `0`, with `σδ = δσ` and
with `δ` not inner on `im σᵐ` for any `m`, is a simple ring.*

`hni` is `R_118.Param.delta_not_inner` verbatim: for every `m` and every candidate
implementing element `a`, some `c` fails `δ(σᵐ c) = σ(σᵐ c)·a − a·σᵐ c`.  Neither surjectivity nor
non-surjectivity of `σ` plays any role.

The proof is the one laid out in the module docstring: a minimal-degree monic element `g` of a
nonzero two-sided ideal commutes with `K` up to `σ^{deg g}`, and the `t^{deg g − 1}`-coefficient of
that commutation identity says exactly that `δ` is inner on `im σ^{deg g − 1}` — unless
`deg g = 0`, in which case `g = 1` and the ideal is everything.  `char = 0` is what lets the
factor `deg g` be divided out. -/
theorem isSimpleRing_of_not_inner [CharZero K] (hcomm : ∀ a : K, σ (δ a) = δ (σ a))
    (hni : ∀ (m : ℕ) (a : K), ∃ c : K,
      δ ((⇑σ)^[m] c) ≠ σ ((⇑σ)^[m] c) * a - a * (⇑σ)^[m] c) :
    IsSimpleRing (OrePoly δ) := by
  classical
  have hinj : Function.Injective σ := σ.injective
  have _hnzd : NoZeroDivisors (OrePoly δ) := noZeroDivisors_of_injective δ hinj
  have hlcC : ∀ {c : K}, c ≠ 0 → leadingCoeff δ (C δ c) = c := fun hc => by
    rw [C_apply]; exact leadingCoeff_monomial δ hc
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  -- a nonzero element of `I`
  obtain ⟨x, hxI, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have hx0' : x ≠ 0 := fun hc => hx0 (hc ▸ TwoSidedIdeal.zero_mem _)
  -- one of least degree
  have hex : ∃ n : ℕ, ∃ h : OrePoly δ, h ∈ I ∧ h ≠ 0 ∧ natDegree δ h = n :=
    ⟨natDegree δ x, x, hxI, hx0', rfl⟩
  obtain ⟨f, hfI, hf0, hfn⟩ := Nat.find_spec hex
  have hmin : ∀ h : OrePoly δ, h ∈ I → h ≠ 0 → Nat.find hex ≤ natDegree δ h :=
    fun h hhI hh0 => Nat.find_min' hex ⟨h, hhI, hh0, rfl⟩
  -- normalized to be monic: `g = (lc f)⁻¹ · f`
  have hlcf : leadingCoeff δ f ≠ 0 := leadingCoeff_ne_zero δ hf0
  have hCne : C δ (leadingCoeff δ f)⁻¹ ≠ 0 := C_ne_zero δ (inv_ne_zero hlcf)
  set g : OrePoly δ := C δ (leadingCoeff δ f)⁻¹ * f with hgdef
  have hgI : g ∈ I := I.mul_mem_left _ _ hfI
  have hg0 : g ≠ 0 := mul_ne_zero_of_injective δ hinj hCne hf0
  have hgdeg : natDegree δ g = Nat.find hex := by
    rw [hgdef, natDegree_mul δ hinj hCne hf0, natDegree_C, zero_add, hfn]
  have hglc : leadingCoeff δ g = 1 := by
    rw [hgdef, leadingCoeff_mul δ hinj hCne hf0, hlcC (inv_ne_zero hlcf), natDegree_C,
      Function.iterate_zero_apply, inv_mul_cancel₀ hlcf]
  have hgmin : ∀ h : OrePoly δ, h ∈ I → h ≠ 0 → natDegree δ g ≤ natDegree δ h := by
    rw [hgdeg]; exact hmin
  -- degree `0`: `g` is monic of degree `0`, hence `g = 1`
  rcases Nat.eq_zero_or_pos (natDegree δ g) with hz | hpos
  · have hc0 : coeff δ g 0 = 1 := by rw [← hglc, leadingCoeff, hz]
    have : g = 1 := by
      rw [eq_C_of_natDegree_eq_zero δ hz, hc0, map_one]
    exact this ▸ hgI
  obtain ⟨m, hm⟩ : ∃ m, natDegree δ g = m + 1 := ⟨natDegree δ g - 1, by omega⟩
  -- step 3: the commutation identity `g · b = σⁿ(b) · g`
  have hgtop : coeff δ g (m + 1) = 1 := by rw [← hm, coeff_natDegree, hglc]
  have hcomm_g : ∀ b : K, g * C δ b = C δ ((⇑σ)^[m + 1] b) * g := by
    intro b
    rcases eq_or_ne b 0 with rfl | hb
    · rw [map_zero, mul_zero, Function.iterate_fixed (map_zero σ), map_zero, zero_mul]
    by_contra hne
    have hb' : (⇑σ)^[m + 1] b ≠ 0 := iterate_ne_zero hinj _ hb
    have hCb : C δ b ≠ 0 := C_ne_zero δ hb
    have hCb' : C δ ((⇑σ)^[m + 1] b) ≠ 0 := C_ne_zero δ hb'
    have hd0 : g * C δ b - C δ ((⇑σ)^[m + 1] b) * g ≠ 0 := sub_ne_zero.mpr hne
    have hdI : g * C δ b - C δ ((⇑σ)^[m + 1] b) * g ∈ I :=
      I.sub_mem (I.mul_mem_right _ _ hgI) (I.mul_mem_left _ _ hgI)
    have hdegL : natDegree δ (g * C δ b) = m + 1 := by
      rw [natDegree_mul δ hinj hg0 hCb, natDegree_C, add_zero, hm]
    have hdegR : natDegree δ (C δ ((⇑σ)^[m + 1] b) * g) = natDegree δ (g * C δ b) := by
      rw [hdegL, natDegree_mul δ hinj hCb' hg0, natDegree_C, zero_add, hm]
    have hlcR : leadingCoeff δ (C δ ((⇑σ)^[m + 1] b) * g) = leadingCoeff δ (g * C δ b) := by
      rw [leadingCoeff_mul δ hinj hCb' hg0, leadingCoeff_mul δ hinj hg0 hCb, hlcC hb, hlcC hb',
        natDegree_C, Function.iterate_zero_apply, hglc, mul_one, hm, one_mul]
    have hlt := natDegree_sub_lt_of_leadingCoeff_eq δ hdegR hlcR hd0
    rw [hdegL] at hlt
    exact absurd (hgmin _ hdI hd0) (by omega)
  -- step 4: the `tᵐ`-coefficients
  have key : ∀ b : K, coeff δ g m * (⇑σ)^[m] b + (m + 1) • δ ((⇑σ)^[m] b)
      = (⇑σ)^[m + 1] b * coeff δ g m := by
    intro b
    have h1 := coeff_mul_C_pred δ hcomm (f := g) (m := m) (le_of_eq hm) b
    rw [hgtop, one_mul] at h1
    rw [← h1, hcomm_g b, coeff_C_mul]
  -- step 5: `δ` is inner on `im σᵐ`, contradicting `hni`
  set N : K := ((m + 1 : ℕ) : K) with hN
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hNc : ∀ y : K, N⁻¹ * y = y * N⁻¹ := fun y => (Nat.cast_commute (m + 1) y).inv_left₀.eq
  exfalso
  obtain ⟨c, hc⟩ := hni m (N⁻¹ * coeff δ g m)
  refine hc ?_
  have hk := key c
  rw [nsmul_eq_mul, Function.iterate_succ_apply' (⇑σ) m c] at hk
  have hδ : δ ((⇑σ)^[m] c)
      = N⁻¹ * (σ ((⇑σ)^[m] c) * coeff δ g m - coeff δ g m * (⇑σ)^[m] c) := by
    have hsub : σ ((⇑σ)^[m] c) * coeff δ g m - coeff δ g m * (⇑σ)^[m] c
        = N * δ ((⇑σ)^[m] c) := by rw [← hk]; abel
    rw [hsub, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
  rw [hδ, mul_sub, mul_assoc N⁻¹ (coeff δ g m) ((⇑σ)^[m] c),
    ← mul_assoc (σ ((⇑σ)^[m] c)) N⁻¹ (coeff δ g m), ← hNc (σ ((⇑σ)^[m] c)),
    mul_assoc N⁻¹ (σ ((⇑σ)^[m] c)) (coeff δ g m)]

end OrePoly

end DartLean
