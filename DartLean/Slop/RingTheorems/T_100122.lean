module

public import DartLean.RingProperties.P_67.Def
public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.ChainConditions.Goldie
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.Algebra.Module.Projective.Complement

@[expose] public section

universe u

namespace DartLean

/-! # `T_100122` — a semiprime Bezout Goldie ring is semihereditary

**Citation** (`T_100122/CITE.yaml`): C. Faith, *Rings and Things and a Fine Array of Twentieth
Century Associative Algebra*, AMS (1999), Theorem 7.5B (Goldie, Robson), p. 140.  Faith's
statement omits the right Goldie hypothesis; it is Robson's (J. C. Robson, *Pri-rings and
ipri-rings*, Quart. J. Math. Oxford 18 (1967), 125–145), and it is needed (`C(βℝ₊ ∖ ℝ₊)` is a
reduced Bezout ring that is not Rickart).

No strengthening: the statement is the entry's.

Proof (left-handed, Robson-style, no quotient ring).  A finitely generated left ideal is `R a`
(Bezout).  Take a complement `C` of `R a`; `R a ⊕ C` is essential, so contains a regular
`c' = x + w` (`x ∈ R a`, `w ∈ C`, Goldie's theorem).  By Bezout `R a ⊕ R w = R d`, and
`c' = t d`.  Then `l(d) = 0` (`leftAnnihilator_eq_bot_of_mul_mem_nonZeroDivisors`, via the left
Ore condition), so `x ↦ x d` identifies `R` with `R d`, and `R a` is a direct summand of `R d`,
hence projective. -/

open Goldie

variable {R : Type u} [Ring R]

/-- In a semiprime left Goldie ring, if `t * d` is regular then `d` has zero left annihilator.
(In the classical quotient ring: `t` and `t d` are units, so `d` is.) -/
theorem eq_zero_of_mul_eq_zero_of_mul_mem_nonZeroDivisors
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hacc : WellFoundedGT {J : Ideal R // ∃ X : Set R, J = leftAnnihilator X})
    (hdim : HasFiniteUniformDimension R R) {t d : R} (htd : t * d ∈ nonZeroDivisors R)
    {y : R} (hy : y * d = 0) : y = 0 := by
  have hns : IsLeftNonsingular R := isLeftNonsingular_of_semiprime hsemi hacc
  have ht : t ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_of_leftAnnihilator_eq_bot hdim hns fun x hx =>
      htd.2 x (by rw [← mul_assoc, hx, zero_mul])
  obtain ⟨u, v, huv⟩ := exists_ore hsemi hacc hdim y ⟨t, ht⟩
  have hv : v = 0 := htd.2 v (by
    rw [← mul_assoc, ← huv]
    simp [mul_assoc, hy])
  rw [hv, zero_mul] at huv
  exact u.property.1 y huv

/-- Left-handed form of **T_100122**: *semiprime ∧ left Bezout ∧ left Goldie ⟹ left
semihereditary*. -/
theorem T_100122_left : P_11 R ∧ P_67.left R ∧ P_86.left R → P_71.left R := by
  rintro ⟨hsemi, hbez, hdim, hacc⟩
  have : IsBezout R := hbez
  have hns : IsLeftNonsingular R := isLeftNonsingular_of_semiprime hsemi hacc
  intro I hI
  obtain ⟨a, rfl⟩ := (IsBezout.isPrincipal_of_FG I hI).principal
  -- a complement of `R a` and a regular element of `R a ⊕ C`
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential (R ∙ a)
  obtain ⟨c', hc'mem, hc'reg⟩ := exists_mem_nonZeroDivisors_of_isEssential hsemi hns hdim hess
  obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.mp hc'mem
  -- `R a ⊕ R w = R d`
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {a, w})
    (Submodule.fg_span (Set.toFinite _))).principal
  have hsup : (R ∙ a) ⊔ (R ∙ w) = R ∙ d := by
    rw [← hd, Ideal.span_insert]
  have hinf : (R ∙ a) ⊓ (R ∙ w) = ⊥ :=
    disjoint_iff.mp (hdisj.mono_right ((Submodule.span_singleton_le_iff_mem _ _).mpr hw))
  have hc'd : x + w ∈ R ∙ d := by
    rw [← hsup]
    exact Submodule.add_mem_sup hx (Submodule.mem_span_singleton_self w)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hc'd
  rw [← ht] at hc'reg
  have hld : ∀ y : R, y * d = 0 → y = 0 := fun y hy =>
    eq_zero_of_mul_eq_zero_of_mul_mem_nonZeroDivisors hsemi hacc hdim hc'reg hy
  -- pull back along `ψ : y ↦ y d`
  set ψ := LinearMap.mulRight R d with hψ
  have hinj : Function.Injective ψ := injective_mulRight hld
  have hrange : LinearMap.range ψ = R ∙ d := by
    ext z
    rw [mem_range_mulRight, Submodule.mem_span_singleton]
    simp [smul_eq_mul]
  have hcompl : IsCompl ((R ∙ a).comap ψ) ((R ∙ w).comap ψ) := by
    constructor
    · rw [disjoint_iff, ← Submodule.comap_inf, hinf, Submodule.comap_bot, LinearMap.ker_eq_bot]
      exact hinj
    · rw [codisjoint_iff, eq_top_iff]
      intro y _
      have hyd : ψ y ∈ (R ∙ a) ⊔ (R ∙ w) := by
        rw [hsup, ← hrange]; exact LinearMap.mem_range_self ψ y
      obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hyd
      have hp' : p ∈ LinearMap.range ψ := hrange ▸ hsup ▸ Submodule.mem_sup_left hp
      have hq' : q ∈ LinearMap.range ψ := hrange ▸ hsup ▸ Submodule.mem_sup_right hq
      obtain ⟨y₁, rfl⟩ := hp'
      obtain ⟨y₂, rfl⟩ := hq'
      have : y = y₁ + y₂ := hinj (by rw [map_add, hpq])
      rw [this]
      exact Submodule.add_mem_sup hp hq
  have hP : Module.Projective R ((R ∙ a).comap ψ) := Module.Projective.of_isCompl hcompl
  have hmap : ((R ∙ a).comap ψ).map ψ = R ∙ a := by
    rw [Submodule.map_comap_eq, hrange, inf_eq_right, ← hsup]
    exact le_sup_left
  exact Module.Projective.of_equiv
    ((Submodule.equivMapOfInjective ψ hinj _).trans (LinearEquiv.ofEq _ _ hmap))

/-- **T_100122** (DaRT side codes `0 ∧ 3 ∧ 3 ⟹ 3`): *semiprime ∧ right Bezout ∧ right Goldie ⟹ right
semihereditary*. -/
@[dart_ring_theorem]
theorem T_100122 : P_11 R ∧ P_67.right R ∧ P_86.right R → P_71.right R := by
  rintro ⟨h11, h67, h86⟩
  exact T_100122_left (R := Rᵐᵒᵖ) ⟨P_11.symmetric h11, h67, h86⟩

end DartLean
