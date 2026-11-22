module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.FPF.CommFPFHensel
public import DartLean.Slop.RingTheorems.T_100654

@[expose] public section

universe u

open Polynomial IsLocalRing

namespace DartLean

/-! # `T_101154` — commutative ∧ directly irreducible ∧ self-injective ⟹ Henselian local

`Nontrivial` is assumed (DaRT's rings are nontrivial; the zero ring is self-injective and directly
irreducible but not local).

**Proof.**  Let `S` be commutative, self-injective and
connected.
1. *Every element is a unit or singular*: `CommFPFHensel.exists_decomp` splits any `q` along an
   idempotent `e` with `e q` singular and `(1 - e) q + e` a unit; `e ∈ {0, 1}`.  Singular elements
   lie in `J(S)` (`CommFPFHensel.mem_jacobson`), so `S` is local and `𝔪 = J(S)` consists of
   singular elements.
2. *Hensel*: for `f` monic with `f(a₀) ∈ 𝔪`, `f'(a₀)` a unit, write
   `f = (X - a₀) g + f(a₀)` with `g` monic and `g(a₀) = f'(a₀)` (`LinearCompactHensel.poly_data`).
   As `γ = f(a₀)` is singular, `CommFPFHensel.exists_root` (Hensel along singular elements; its
   proof uses that `S[T]/(f)` is a Frobenius extension, hence self-injective) gives a root
   `u` with `u - a₀ ∈ γ S ⊆ 𝔪`.

This uses the direct Hensel lemma in `CommFPFHensel` rather than idempotent lifting in `S[T]/(f)`
plus Stacks 04GG.

Citation: none.
-/

namespace SelfInjectiveHensel

variable {S : Type u} [CommRing S]

/-- In a connected commutative self-injective ring every element is a unit or singular. -/
theorem isUnit_or_singular (hS : Module.Injective S S)
    (h38 : ∀ e : S, e * e = e → e = 0 ∨ e = 1) (q : S) :
    IsUnit q ∨ IsEssential (CommFPFQuotientInjective.ann (A := S) q) := by
  obtain ⟨e, he, hsing, hunit⟩ := CommFPFHensel.exists_decomp hS q
  rcases h38 e he with rfl | rfl
  · left; simpa using hunit
  · right; simpa using hsing

/-- A connected commutative self-injective ring is local. -/
theorem isLocalRing [Nontrivial S] (hS : Module.Injective S S)
    (h38 : ∀ e : S, e * e = e → e = 0 ∨ e = 1) : IsLocalRing S := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases isUnit_or_singular hS h38 a with h | h
  · exact Or.inl h
  · right
    simpa [sub_eq_add_neg] using
      CommFPFHensel.isUnit_add hS isUnit_one (CommFPFHensel.isEssential_ann_neg h)

/-- A connected commutative self-injective ring is Henselian local. -/
theorem henselianLocalRing [Nontrivial S] (hS : Module.Injective S S)
    (h38 : ∀ e : S, e * e = e → e = 0 ∨ e = 1) :
    HenselianLocalRing S := by
  have : IsLocalRing S := isLocalRing hS h38
  refine { is_henselian := fun f hf a₀ h₁ h₂ => ?_ }
  obtain ⟨-, g, -, c, hfg, hgmon, -, hc, -⟩ := LinearCompactHensel.poly_data f hf a₀ h₁ h₂
  have hγ : IsEssential (CommFPFQuotientInjective.ann (A := S) (f.eval a₀)) :=
    (isUnit_or_singular hS h38 _).resolve_left fun hu => (mem_maximalIdeal _).mp h₁ hu
  have hgu : IsUnit (g.eval a₀) := IsUnit.of_mul_eq_one c (by rw [mul_comm]; exact hc)
  obtain ⟨u, d, hu, hud⟩ := CommFPFHensel.exists_root hS hγ hgmon hgu
  refine ⟨u, ?_, ?_⟩
  · rw [IsRoot, ← hfg]; exact hu
  · rw [hud]; exact Ideal.mul_mem_right _ _ h₁

end SelfInjectiveHensel

variable {R : Type u} [Ring R]

/-- **T_101154** (DaRT sides `2:80 ∧ 0:38 ∧ 0:1 ⟹ 0:150`): *a nontrivial commutative, directly
irreducible, left self-injective ring is Henselian local.* -/
@[dart_ring_theorem]
theorem T_101154 [Nontrivial R] : P_80.left R ∧ P_38 R ∧ P_1 R → P_150 R := by
  rintro ⟨h80, h38, h1⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hc, SelfInjectiveHensel.henselianLocalRing h80 fun e he => ?_⟩
  exact h38 e he fun x => mul_comm e x

/-- The mirror of **T_101154** (DaRT sides `3:80 ∧ 0:38 ∧ 0:1 ⟹ 0:150`). -/
theorem T_101154_mirror [Nontrivial R] : P_80.right R ∧ P_38 R ∧ P_1 R → P_150 R := by
  rintro ⟨h80, h38, h1⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_150).mpr
    (T_101154 (R := Rᵐᵒᵖ) ⟨h80, (SymmetricRingProperty.symmetric_iff' R P_38).mp h38,
      P_1.symmetric h1⟩)

end DartLean
