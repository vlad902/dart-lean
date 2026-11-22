module

public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import Mathlib.RingTheory.Finiteness.Prod

import Mathlib.Tactic.NoncommRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_101198` — left FPF ∧ reversible ⟹ left simple-injective

**Proof.**  Elementary (graph-module test); no published source is known.

Let `T` be a left ideal and `f : T → R` left `R`-linear with `f(T)` simple.  Pick `0 ≠ k = f(l₀)`;
then `f(T) = Rk` and `m = {s : sk = 0}` is a left ideal which, by reversibility, is also a right
ideal; simplicity of `Rk` gives every `s ∉ m` a left inverse modulo `m`, hence (`m` two-sided) a
right inverse modulo `m` too.

Let `Γ = {(l, -f l) : l ∈ T} ⊆ R²` and `X = R² / Γ`.  `X` is finitely generated and faithful
(`a·[(0,1)] = 0` forces `(0, a) ∈ Γ`, so `a = 0`), so left FPF gives a surjection `Xⁿ → R`.  A map
`h : X → R` is `(a, b) ↦ a y₁ + b y₂` with `l y₁ = f(l) y₂` for `l ∈ T`.
* If some `h` has `y₂ ∉ m`, take `z` with `y₂ z - 1 ∈ m`; then `k y₂ z = k`, so
  `f(l) = f(l) y₂ z = l y₁ z` for all `l ∈ T`, and `f` extends (right multiplication by `y₁ z`).
* Otherwise every `y₂ ∈ m`, so `f(l) y₂ ∈ Rk·m = 0`, i.e. `T y₁ = 0`; reversibility gives
  `y₁ l₀ = 0`, so `y₁ k = f(y₁ l₀) = 0` and `y₁ ∈ m`.  Then every map `X → R` lands in `m`, so
  `1 ∈ m`, i.e. `k = 0`: impossible.

Nontriviality is not used.  Reversibility is self-dual, so the mirror (right FPF ∧ reversible ⟹
right simple-injective) is `T_101198_right`.  Semicommutative does not replace reversible
(a semicommutative left FPF ring that is not left simple-injective is in the ring table).
-/

namespace FPFReversible

variable {R : Type u} [Ring R]

open IdealHomExtension

/-- **Core of T_101198.** A reversible left FPF ring is left simple-injective. -/
theorem simpleInjective (hF : P_79.toPred R) (hrev : P_35.toPred R) : P_107.toPred R := by
  intro T f hs
  -- Any nonzero element of the simple module `f(T)` generates it.
  have hgen : ∀ x ∈ LinearMap.range f, x ≠ 0 → ∀ y ∈ LinearMap.range f, ∃ r : R, y = r * x := by
    intro x hx hx0 y hy
    have hxne : (⟨x, hx⟩ : LinearMap.range f) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    have hmem : (⟨y, hy⟩ : LinearMap.range f) ∈ Submodule.span R {⟨x, hx⟩} := by
      rw [IsSimpleModule.span_singleton_eq_top R hxne]; trivial
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨r, (congrArg Subtype.val hr).symm⟩
  have : Nontrivial (LinearMap.range f) := IsSimpleModule.nontrivial R _
  obtain ⟨⟨k, hkr⟩, hk0⟩ := exists_ne (0 : LinearMap.range f)
  have hk : k ≠ 0 := fun h => hk0 (Subtype.ext h)
  obtain ⟨l₀, hl₀⟩ := hkr
  have hkmem : k ∈ LinearMap.range f := ⟨l₀, hl₀⟩
  have hfk : ∀ x : T, ∃ r : R, f x = r * k := fun x => hgen k hkmem hk _ ⟨x, rfl⟩
  -- `m = {s : s k = 0}` is two-sided.
  have hright : ∀ s t : R, s * k = 0 → s * t * k = 0 := fun s t h =>
    hrev _ _ (by rw [← mul_assoc, hrev _ _ h, zero_mul])
  -- Elements outside `m` are left invertible modulo `m`.
  have hlinv : ∀ s : R, s * k ≠ 0 → ∃ u : R, (u * s - 1) * k = 0 := by
    intro s hs0
    have hsk : s * k ∈ LinearMap.range f := ⟨s • l₀, by rw [map_smul, hl₀, smul_eq_mul]⟩
    obtain ⟨u, hu⟩ := hgen _ hsk hs0 k hkmem
    exact ⟨u, by rw [sub_mul, one_mul, mul_assoc, ← hu, sub_self]⟩
  -- The graph module `X = R² / Γ`.
  let Γ : Submodule R (R × R) := LinearMap.range (LinearMap.prod T.subtype (-f))
  let q := Γ.mkQ
  have hΓ : ∀ l : T, q ((l : R), -f l) = 0 := fun l =>
    (Submodule.Quotient.mk_eq_zero Γ).mpr ⟨l, rfl⟩
  have hval : ∀ (h : ((R × R) ⧸ Γ) →ₗ[R] R) (a b : R),
      h (q (a, b)) = a * h (q (1, 0)) + b * h (q (0, 1)) := by
    intro h a b
    have : ((a, b) : R × R) = a • ((1 : R), (0 : R)) + b • ((0 : R), (1 : R)) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hgraph : ∀ (h : ((R × R) ⧸ Γ) →ₗ[R] R) (l : T),
      (l : R) * h (q (1, 0)) = f l * h (q (0, 1)) := by
    intro h l
    have := congrArg h (hΓ l)
    rw [hval, map_zero, neg_mul] at this
    exact add_neg_eq_zero.mp this
  have hfin : Module.Finite R ((R × R) ⧸ Γ) := inferInstance
  have hfaith : FaithfulSMul R ((R × R) ⧸ Γ) := by
    refine ⟨fun {a b} hab => ?_⟩
    have h1 : q (0, a - b) = 0 := by
      have : ((0 : R), a - b) = (a - b) • ((0 : R), (1 : R)) := by ext <;> simp
      rw [this, map_smul, sub_smul, hab, sub_self]
    obtain ⟨l, hl⟩ := (Submodule.Quotient.mk_eq_zero Γ).mp h1
    have hl1 : (l : R) = 0 := congrArg Prod.fst hl
    have hl0 : l = 0 := Subtype.ext hl1
    have hl2 : -f l = a - b := congrArg Prod.snd hl
    rw [hl0, map_zero, neg_zero] at hl2
    exact (sub_eq_zero.mp hl2.symm)
  obtain ⟨n, g, hg⟩ := hF _ hfin hfaith
  by_cases hA : ∃ h : ((R × R) ⧸ Γ) →ₗ[R] R, h (q (0, 1)) * k ≠ 0
  · -- Case A: `y₂ ∉ m`; extend `f` by right multiplication by `y₁ z`.
    obtain ⟨h, hy₂⟩ := hA
    set y₁ := h (q (1, 0))
    set y₂ := h (q (0, 1))
    obtain ⟨u, hu⟩ := hlinv y₂ hy₂
    have hu0 : u * k ≠ 0 := by
      intro h0
      apply hk
      have := hright u y₂ h0
      rw [sub_mul, this, one_mul, zero_sub, neg_eq_zero] at hu
      exact hu
    obtain ⟨w, hw⟩ := hlinv u hu0
    -- `y₂ u - 1 ∈ m`.
    have hz : (y₂ * u - 1) * k = 0 := by
      have e1 := hright _ y₂ hw
      have e2 : w * ((u * y₂ - 1) * k) = 0 := by rw [hu, mul_zero]
      have e3 : (w - y₂) * k = 0 := by
        have : (w - y₂) * k = (w * u - 1) * y₂ * k - w * ((u * y₂ - 1) * k) := by noncomm_ring
        rw [this, e2, e1, sub_zero]
      have e4 := hright _ u e3
      have : (y₂ * u - 1) * k = (w * u - 1) * k - (w - y₂) * u * k := by noncomm_ring
      rw [this, hw, e4, sub_zero]
    have hz' : k * (y₂ * u) = k := by
      have := hrev _ _ hz
      rw [mul_sub, mul_one, sub_eq_zero] at this
      exact this
    refine ⟨LinearMap.toSpanSingleton R R (y₁ * u), fun x hx => ?_⟩
    rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, ← mul_assoc]
    have hg' := hgraph h ⟨x, hx⟩
    simp only at hg'
    rw [hg']
    obtain ⟨r, hr⟩ := hfk ⟨x, hx⟩
    rw [hr, mul_assoc, mul_assoc r]
    exact congrArg (r * ·) hz'
  · -- Case B: every map `X → R` lands in `m`, contradicting surjectivity.
    push Not at hA
    exfalso
    have hy₁ : ∀ h : ((R × R) ⧸ Γ) →ₗ[R] R, h (q (1, 0)) * k = 0 := by
      intro h
      have hky : k * h (q (0, 1)) = 0 := hrev _ _ (hA h)
      have hT : ∀ l : T, (l : R) * h (q (1, 0)) = 0 := by
        intro l
        rw [hgraph h l]
        obtain ⟨r, hr⟩ := hfk l
        rw [hr, mul_assoc, hky, mul_zero]
      have h1 : h (q (1, 0)) * l₀ = 0 := hrev _ _ (hT l₀)
      have h2 : h (q (1, 0)) • l₀ = 0 := Subtype.ext h1
      have := congrArg f h2
      rwa [map_smul, hl₀, map_zero, smul_eq_mul] at this
    have hall : ∀ (h : ((R × R) ⧸ Γ) →ₗ[R] R) (x : (R × R) ⧸ Γ), h x * k = 0 := by
      intro h x
      obtain ⟨⟨a, b⟩, rfl⟩ := Γ.mkQ_surjective x
      rw [hval, add_mul, mul_assoc, mul_assoc, hy₁ h, hA h, mul_zero, mul_zero, add_zero]
    obtain ⟨v, hv⟩ := hg 1
    apply hk
    have : g v * k = 0 := by
      rw [← Finset.univ_sum_single v, map_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact hall (g ∘ₗ LinearMap.single R (fun _ : Fin n => (R × R) ⧸ Γ) i) (v i)
    rwa [hv, one_mul] at this

end FPFReversible

variable {R : Type u} [Ring R]

/-- **T_101198** (matching `T_101198/LOG.yaml`, side codes `2:79 ∧ 0:35 ⟹ 2:107`):
*left finitely pseudo-Frobenius ∧ reversible ⟹ left simple-injective.* -/
@[dart_ring_theorem]
theorem T_101198 : P_79.left R ∧ P_35 R → P_107.left R := fun ⟨hF, hrev⟩ =>
  FPFReversible.simpleInjective hF hrev

/-- Mirror of **T_101198**: *right FPF ∧ reversible ⟹ right simple-injective.* -/
theorem T_101198_right : P_79.right R ∧ P_35 R → P_107.right R := fun ⟨hF, hrev⟩ =>
  FPFReversible.simpleInjective hF ((SymmetricRingProperty.symmetric_iff R P_35).mp hrev)

end DartLean
