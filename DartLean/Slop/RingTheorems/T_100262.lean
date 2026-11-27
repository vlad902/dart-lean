module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.RingTheorems.T_420
public import DartLean.Slop.RingTheorems.T_421
public import DartLean.Slop.RingTheorems.T_42

@[expose] public section

universe u

namespace DartLean

/-! # `T_100262` — a semiprime right Goldie ring is right McCoy iff it is reduced

**Source** (extended here, so not the rule's citation): C. Huh, Y. Lee and A. Smoktunowicz, *Armendariz rings and
semicommutative rings*, Comm. Algebra 30 (2002), Corollary 13 (1)⟺(2): a semiprime right Goldie
ring is Armendariz iff it is reduced.

**Generalization.**  The entry has *Armendariz* where `T_100262` has *right McCoy*; since
Armendariz ⟹ right McCoy (`T_421`) and reduced ⟹ Armendariz (`T_420`), the McCoy form is
stronger (the entry is the corollary `T_100262_entry`).  The McCoy form goes beyond the source.

Proof (left-handed core `isReduced_of_semiprime_of_goldie_of_mcCoy`).  HLS pass to the classical
quotient ring `Q`, which is semisimple; we stay in `R` and clear denominators by hand.  Let
`a² = 0`, `a ≠ 0`, `L = l(a)`.  Pick a complement `K` (`L ∩ K = 0`, `L ⊕ K` essential) and a
regular `d = l + k ∈ L ⊕ K` (Goldie, Lam 11.14).  In `Q`, `f = d⁻¹ l` is an idempotent generating
`Q L`, and the T_100216 polynomials `-a + (1 - f) X`, `a + f X` would do; clearing denominators with
the left Ore condition (`u₁ a = α d`, `u₂ k = β d`, `t₁ u₁ = t₂ (u₂ d)`) gives in `R[X]`
`F = -(t₁ α) + (t₂ β) X` and `G = d a + l X` with `F G = 0`.  The three coefficient identities
come from `α k, β l ∈ L ∩ K = 0` and `k a = d a`.  Both are nonzero (`t₁ α d = t₁ u₁ a ≠ 0`,
`d a ≠ 0`), so left McCoy gives `r ≠ 0` with `r d a = 0 = r l`; then
`r d = r k ∈ L ∩ K = 0`, so `r = 0`.  No quotient ring is constructed. -/

variable {R : Type u} [Ring R]

open Polynomial Goldie

namespace T100262

/-- Product of two linear polynomials over a (noncommutative) ring. -/
theorem linear_mul_linear (A₀ A₁ B₀ B₁ : R) :
    (C A₀ + C A₁ * X) * (C B₀ + C B₁ * X) =
      C (A₀ * B₀) + C (A₀ * B₁ + A₁ * B₀) * X + C (A₁ * B₁) * X ^ 2 := by
  simp only [map_mul, map_add, pow_two]
  calc (C A₀ + C A₁ * X) * (C B₀ + C B₁ * X)
      = C A₀ * C B₀ + C A₀ * C B₁ * X + C A₁ * (X * C B₀) + C A₁ * (X * C B₁) * X := by
        noncomm_ring
    _ = _ := by rw [X_mul_C, X_mul_C]; noncomm_ring

end T100262

open T100262 in
/-- **Semiprime ∧ left Goldie ∧ left McCoy ⟹ reduced.** -/
theorem isReduced_of_semiprime_of_goldie_of_mcCoy (hsemi : P_11 R) (hgold : P_86.left R)
    (h156 : P_156.left R) : IsReduced R := by
  obtain ⟨hdim, hacc⟩ := hgold
  have hns : IsLeftNonsingular R := isLeftNonsingular_of_semiprime hsemi hacc
  refine DartLean.DuoDistributive.isReduced_of_sq fun a ha => ?_
  by_contra ha0
  set L : Ideal R := leftAnnihilator ({a} : Set R) with hL
  have hmemL : ∀ z : R, z ∈ L ↔ z * a = 0 := fun z => mem_leftAnnihilator_singleton
  obtain ⟨K, hdisj, hess⟩ := exists_disjoint_sup_essential L
  have hLK : ∀ z : R, z * a = 0 → z ∈ K → z = 0 := fun z hz hzK =>
    (Submodule.disjoint_def.mp hdisj) z ((hmemL z).mpr hz) hzK
  obtain ⟨d, hdmem, hdreg⟩ := exists_mem_nonZeroDivisors_of_isEssential hsemi hns hdim hess
  obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp hdmem
  have hla : l * a = 0 := (hmemL l).mp hl
  have hdreg' := mem_nonZeroDivisors_iff.mp hdreg
  -- left Ore steps
  obtain ⟨u₁, α, h₁⟩ := exists_ore hsemi hacc hdim a ⟨l + k, hdreg⟩
  obtain ⟨u₂, β, h₂⟩ := exists_ore hsemi hacc hdim k ⟨l + k, hdreg⟩
  obtain ⟨t₁, t₂, h₃⟩ := exists_ore hsemi hacc hdim (u₁ : R)
    ⟨(u₂ : R) * (l + k), mul_mem u₂.property hdreg⟩
  simp only at h₁ h₂ h₃
  -- `α k = 0`, so `α l = u₁ a`
  have hαk : α * k = 0 := by
    refine hLK _ ?_ (K.smul_mem α hk)
    have : α * k = α * (l + k) - α * l := by noncomm_ring
    rw [this, sub_mul, ← h₁, mul_assoc, mul_assoc, ha, hla, mul_zero, mul_zero, sub_zero]
  have hαl : α * l = u₁ * a := by
    rw [h₁, mul_add, hαk, add_zero]
  -- `β l = 0`
  have hβl : β * l = 0 := by
    refine hLK _ (by rw [mul_assoc, hla, mul_zero]) ?_
    have : β * l = (u₂ : R) * k - β * k := by rw [h₂]; noncomm_ring
    rw [this]
    exact K.sub_mem (K.smul_mem _ hk) (K.smul_mem _ hk)
  have hka : k * a = (l + k) * a := by rw [add_mul, hla, zero_add]
  have hu₁ := mem_nonZeroDivisors_iff.mp u₁.property
  have ht₁ := mem_nonZeroDivisors_iff.mp t₁.property
  -- the polynomials
  set F : R[X] := C (-((t₁ : R) * α)) + C (t₂ * β) * X with hF
  set G : R[X] := C ((l + k) * a) + C l * X with hG
  have hFG : F * G = 0 := by
    rw [hF, hG, linear_mul_linear]
    have z1 : -((t₁ : R) * α) * ((l + k) * a) = 0 := by
      rw [neg_mul, mul_assoc, ← mul_assoc α, ← h₁, mul_assoc, ha, mul_zero, mul_zero, neg_zero]
    have z2 : -((t₁ : R) * α) * l + t₂ * β * ((l + k) * a) = 0 := by
      calc -((t₁ : R) * α) * l + t₂ * β * ((l + k) * a)
          = -((t₁ : R) * (α * l)) + t₂ * (β * (l + k)) * a := by noncomm_ring
        _ = -((t₁ : R) * (u₁ * a)) + t₂ * (u₂ * k) * a := by rw [hαl, ← h₂]
        _ = -((t₁ : R) * u₁ * a) + t₂ * (u₂ * (k * a)) := by noncomm_ring
        _ = -((t₁ : R) * u₁ * a) + t₂ * (u₂ * (l + k)) * a := by rw [hka]; noncomm_ring
        _ = 0 := by rw [← h₃]; noncomm_ring
    have z3 : t₂ * β * l = 0 := by rw [mul_assoc, hβl, mul_zero]
    rw [z1, z2, z3]; simp
  have hF0 : F ≠ 0 := by
    intro h
    have h0 := congrArg (fun p => p.coeff 0) h
    simp only [hF, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero,
      coeff_zero, neg_eq_zero] at h0
    apply ha0
    refine hu₁.1 a (ht₁.1 _ ?_)
    rw [h₁, ← mul_assoc, h0, zero_mul]
  have hG0 : G ≠ 0 := by
    intro h
    have h0 := congrArg (fun p => p.coeff 0) h
    simp only [hG, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero,
      coeff_zero] at h0
    exact ha0 (hdreg'.1 a h0)
  obtain ⟨r, hr0, hrG⟩ := h156 F G hF0 hG0 hFG
  have hrda : r * ((l + k) * a) = 0 := by
    have := congrArg (fun p => p.coeff 0) hrG
    simpa [hG, coeff_C_mul] using this
  have hrl : r * l = 0 := by
    have := congrArg (fun p => p.coeff 1) hrG
    simpa [hG, coeff_C_mul] using this
  apply hr0
  refine hdreg'.2 r (hLK _ (by rw [mul_assoc, hrda]) ?_)
  rw [mul_add, hrl, zero_add]
  exact K.smul_mem r hk

/-- Mirror: semiprime ∧ right Goldie ∧ right McCoy ⟹ reduced. -/
theorem isReduced_of_semiprime_of_goldie_right_of_mcCoy_right (hsemi : P_11 R)
    (hgold : P_86.right R) (h156 : P_156.right R) : IsReduced R :=
  P_10.symmetric_iff R |>.mpr
    (isReduced_of_semiprime_of_goldie_of_mcCoy (R := Rᵐᵒᵖ) (P_11.symmetric hsemi) hgold h156)

/-- **T_100262, generalized**: "ring is McCoy on the right AND ring is semiprime AND ring is Goldie
on the right <==> ring is reduced AND ring is Goldie on the right" (a reduced ring is semiprime,
`T_42`). -/
@[dart_ring_theorem]
theorem T_100262 :
    P_11 R ∧ P_86.right R ∧ P_156.right R ↔ P_86.right R ∧ P_10 R :=
  ⟨fun ⟨hsemi, hgold, h156⟩ =>
    ⟨hgold, isReduced_of_semiprime_of_goldie_right_of_mcCoy_right hsemi hgold h156⟩,
    fun ⟨hgold, h10⟩ => ⟨(T_42.mp h10).2, hgold, (T_421 (T_420 h10)).2⟩⟩

/-- Mirror of `T_100262`: for a semiprime left Goldie ring, *left McCoy ⟺ reduced*. -/
theorem T_100262_left : P_11 R ∧ P_86.left R → (P_156.left R ↔ P_10 R) := fun ⟨hsemi, hgold⟩ =>
  ⟨isReduced_of_semiprime_of_goldie_of_mcCoy hsemi hgold, fun h => (T_421 (T_420 h)).1⟩

/-- **T_100262** as stated (Huh–Lee–Smoktunowicz, Cor. 13): *for a semiprime right Goldie ring,
Armendariz ⟺ reduced*. -/
theorem T_100262_entry : P_11 R ∧ P_86.right R → (P_155 R ↔ P_10 R) := fun h =>
  ⟨fun h155 => isReduced_of_semiprime_of_goldie_right_of_mcCoy_right h.1 h.2 (T_421 h155).2,
    T_420⟩

end DartLean
