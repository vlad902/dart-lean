module

public import DartLean.Slop.Injectivity.RightSIHelpers
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.RingTheorems.T_102411
public import DartLean.Slop.Socle.IsotypicSocleHelpers
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Annihilators.Annihilator
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

universe u

namespace DartLean
namespace T102459

variable {A : Type u} [Ring A]

/-! # `T_102459` — right McCoy ∧ right simple-injective ∧ f.g. left socle ⟹ f.g. right socle

**Statement** (`T_102459/LOG.yaml`, side codes `3:156 ∧ 2:99 ∧ 3:107 ⟹ 3:99`): *a right
McCoy, right simple-injective ring with finitely generated left socle has finitely generated
right socle*.

**Proof.**  Work in `A = Rᵐᵒᵖ`, where the hypotheses are `P_156.left A` (left McCoy),
`P_107.left A` (left simple-injective) and `(Ring.socle Aᵐᵒᵖ).FG`, and the goal is
`(Ring.socle A).FG`.

* `RightSIFgSocle.finite_isotypicComponents` gives that `isotypicComponents A A` is
  finite.
* `false_of_independent_isomorphic_isSimpleModule` is the multiplicity-free step:
  if `S, T ≤ A` are independent isomorphic simple
  left ideals, take a left ideal `K ≥ T` maximal disjoint from `S`.  Simple-injectivity
  extends `K ⊕ S → S` to right multiplication by `a` (`K a = 0`, `S a = S`) and `K ⊕ S → T`
  (via the isomorphism `S ≅ T`) to right multiplication by `b` (`K b = 0`, `S b = T`).
  Maximality of `K` gives `K = l(b)`.  In `A[X]` put
  `G = u + v X` and `F = (1 - a) - b X`, where `0 ≠ u ∈ S` and `v = e(u)`.  Then `G F = 0`,
  left McCoy supplies `0 ≠ r` with `C r * F = 0`, so `r b = 0` and `r (1 - a) = 0`.  Thus
  `r ∈ l(b) = K`, whence `r a = 0` and `r = 0`, a contradiction.
* Hence every isotypic component of the left socle is simple
  (`IsotypicSocle.isotypicComponent_simple_of_false`), so each is finitely generated, and
  the finite supremum `Ring.socle A = sSup (isotypicComponents A A)` is finitely generated.

No published source is known; the proof is this project's own. -/

/-- Extend `K ⊕ S → A` given by `0` on `K` and an isomorphism `e : S ≃ T` on `S` to right
multiplication by one ring element. -/
theorem exists_mul_of_disjoint_equiv (hsi : P_107.left A)
    {K S T : Ideal A} (hKS : Disjoint K S) (hT : IsSimpleModule A T)
    (e : S ≃ₗ[A] T) :
    ∃ b : A, (∀ k ∈ K, k * b = 0) ∧
      ∀ s (hs : s ∈ S), s * b = (e ⟨s, hs⟩ : A) := by
  classical
  let f0 : A →ₗ.[A] A := ⟨K, 0⟩
  let f1 : A →ₗ.[A] A := ⟨S, T.subtype.comp e.toLinearMap⟩
  have H : ∀ (x : f0.domain) (y : f1.domain), (x : A) = y → f0 x = f1 y := by
    intro x y hxy
    have hx : (x : A) ∈ K := x.property
    have hy : (y : A) ∈ S := y.property
    rw [hxy] at hx
    have hy0 : (y : A) = 0 := Submodule.disjoint_def.mp hKS (y : A) hx hy
    have hyS0 : y = 0 := Subtype.ext hy0
    change (0 : A) = (T.subtype (e y) : A)
    rw [hyS0]
    simp
  let F := f0.sup f1 H
  have hval : ∀ (k s : A) (hk : k ∈ K) (hs : s ∈ S) (z : F.domain),
      k + s = z → F z = (e ⟨s, hs⟩ : A) := by
    intro k s hk hs z hz
    refine (LinearPMap.sup_apply H ⟨k, hk⟩ ⟨s, hs⟩ z hz).trans ?_
    change (0 : A) + ((e ⟨s, hs⟩ : T) : A) = (e ⟨s, hs⟩ : A)
    rw [zero_add]
  have hrange : LinearMap.range F.toFun = T := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨k, hk, s, hs, hz⟩ := Submodule.mem_sup.mp z.property
      rw [LinearPMap.toFun_eq_coe, hval k s hk hs z hz]
      exact (e ⟨s, hs⟩).property
    · intro t ht
      obtain ⟨s, hs⟩ := e.surjective ⟨t, ht⟩
      have hst : (e s : A) = t := congrArg Subtype.val hs
      refine ⟨⟨(s : A), Submodule.mem_sup_right s.property⟩, ?_⟩
      rw [LinearPMap.toFun_eq_coe]
      exact (hval 0 (s : A) K.zero_mem s.property _ (zero_add _)).trans hst
  have hsimple : IsSimpleModule A (LinearMap.range F.toFun) := by
    rw [hrange]
    exact hT
  obtain ⟨b, hb⟩ := (P_107_left_iff A).mp hsi F.domain F.toFun hsimple
  refine ⟨b, ?_, ?_⟩
  · intro k hk
    have hkdom : k ∈ F.domain := Submodule.mem_sup_left hk
    rw [← hb k hkdom]
    change F ⟨k, hkdom⟩ = 0
    rw [hval k 0 hk S.zero_mem ⟨k, hkdom⟩ (add_zero k)]
    simp
  · intro s hs
    have hsdom : s ∈ F.domain := Submodule.mem_sup_right hs
    rw [← hb s hsdom]
    exact hval 0 s K.zero_mem hs ⟨s, hsdom⟩ (zero_add s)

/-- **Multiplicity-free left socle for left McCoy left simple-injective rings** (mirrored): two
independent isomorphic simple left ideals are impossible. -/
theorem false_of_independent_isomorphic_isSimpleModule
    (hsi : P_107.left A) (hmc : P_156.left A)
    {S T : Ideal A} (hS : IsSimpleModule A S) (hT : IsSimpleModule A T)
    (hdis : Disjoint S T) (e : S ≃ₗ[A] T) : False := by
  classical
  obtain ⟨K, hTK, hKmax⟩ := exists_maximal_disjoint_of_le (a := T) (b := S) hdis
  have hSK : Disjoint K S := hKmax.1.symm
  obtain ⟨a, haK, haS⟩ := FIInjective.exists_mul_of_disjoint_of_extends hSK
    (fun I f hf => hsi I f (by rw [hf]; exact hS))
  obtain ⟨b, hbK, hbS⟩ := exists_mul_of_disjoint_equiv hsi hSK hT e
  have hSne : S ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial A S)
  obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
  let v : A := (e ⟨u, huS⟩ : T)
  have hvT : v ∈ T := (e ⟨u, huS⟩).property
  have hvK : v ∈ K := hTK hvT
  have hv0 : v ≠ 0 := by
    intro hv
    have he : e ⟨u, huS⟩ = 0 := Subtype.ext (by simpa [v] using hv)
    have hu_eq : (⟨u, huS⟩ : S) = 0 := by
      apply e.injective
      simpa using he
    exact hu0 (congrArg Subtype.val hu_eq)
  have hua : u * a = u := haS u huS
  have hub : u * b = v := hbS u huS
  have hva : v * a = 0 := haK v hvK
  have hvb : v * b = 0 := hbK v hvK
  let Lb : Ideal A := leftAnnihilator ({b} : Set A)
  have hKLb : K ≤ Lb := fun k hk => by
    rw [show Lb = leftAnnihilator ({b} : Set A) from rfl, mem_leftAnnihilator_singleton]
    exact hbK k hk
  have hLbdisj : Disjoint S Lb := by
    rw [disjoint_iff_inf_le]
    intro x hx
    obtain ⟨hxS, hxLb⟩ := Submodule.mem_inf.mp hx
    have hxb : x * b = 0 := by
      rw [show Lb = leftAnnihilator ({b} : Set A) from rfl,
        mem_leftAnnihilator_singleton] at hxLb
      exact hxLb
    have hxe : e ⟨x, hxS⟩ = 0 := Subtype.ext (by
      rw [← hbS x hxS]
      exact hxb)
    have hxeq : (⟨x, hxS⟩ : S) = 0 := by
      apply e.injective
      simpa using hxe
    have hx0 : x = 0 := congrArg Subtype.val hxeq
    simpa using hx0
  have hLb_le_K : Lb ≤ K := hKmax.2 hLbdisj hKLb
  have hb0 : b ≠ 0 := by
    intro hb
    apply hv0
    rw [← hub, hb, mul_zero]
  let G : Polynomial A :=
    Polynomial.monomial 0 u + Polynomial.monomial 1 v
  let F : Polynomial A :=
    Polynomial.monomial 0 (1 - a) + Polynomial.monomial 1 (-b)
  have hGc0 : G.coeff 0 = u := by
    change (Polynomial.monomial 0 u + Polynomial.monomial 1 v).coeff 0 = u
    rw [Polynomial.coeff_add, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    simp
  have hFc0 : F.coeff 0 = 1 - a := by
    change (Polynomial.monomial 0 (1 - a) + Polynomial.monomial 1 (-b)).coeff 0 = 1 - a
    rw [Polynomial.coeff_add, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    simp
  have hFc1 : F.coeff 1 = -b := by
    change (Polynomial.monomial 0 (1 - a) + Polynomial.monomial 1 (-b)).coeff 1 = -b
    rw [Polynomial.coeff_add, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    simp
  have hua' : u * (1 - a) = 0 := by rw [mul_sub, mul_one, hua, sub_self]
  have hva' : v * (1 - a) = v := by rw [mul_sub, mul_one, hva, sub_zero]
  have hub' : u * (-b) = -v := by rw [mul_neg, hub]
  have hvb' : v * (-b) = 0 := by rw [mul_neg, hvb, neg_zero]
  have hGF : G * F = 0 := by
    simp only [G, F, add_mul, mul_add, Polynomial.monomial_mul_monomial,
      Nat.zero_add, Nat.add_zero]
    simp [hua', hva', hub', hvb']
  have hG0 : G ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun p : Polynomial A => p.coeff 0) h
    rw [hGc0] at hcoeff
    exact hu0 hcoeff
  have hF0 : F ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun p : Polynomial A => p.coeff 1) h
    rw [hFc1] at hcoeff
    exact hb0 (neg_eq_zero.mp hcoeff)
  obtain ⟨r, hr0, hrF⟩ := hmc G F hG0 hF0 hGF
  have hr1a : r * (1 - a) = 0 := by
    have hcoeff := congrArg (fun p : Polynomial A => p.coeff 0) hrF
    rw [Polynomial.coeff_C_mul, hFc0, Polynomial.coeff_zero] at hcoeff
    exact hcoeff
  have hrb : r * b = 0 := by
    have hcoeff := congrArg (fun p : Polynomial A => p.coeff 1) hrF
    rw [Polynomial.coeff_C_mul, hFc1, Polynomial.coeff_zero] at hcoeff
    rw [mul_neg, neg_eq_zero] at hcoeff
    exact hcoeff
  have hrLb : r ∈ Lb := by
    rw [show Lb = leftAnnihilator ({b} : Set A) from rfl, mem_leftAnnihilator_singleton]
    exact hrb
  have hrK : r ∈ K := hLb_le_K hrLb
  have hra : r * a = 0 := haK r hrK
  have hr_zero : r = 0 := by
    have hsum : r * (1 - a) + r * a = r := by
      rw [← mul_add, sub_add_cancel, mul_one]
    rw [hr1a, hra, zero_add] at hsum
    exact hsum.symm
  exact hr0 hr_zero

theorem isotypicComponent_simple (hsi : P_107.left A) (hmc : P_156.left A)
    (c : isotypicComponents A A) : IsSimpleModule A c.val :=
  IsotypicSocle.isotypicComponent_simple_of_false
    (fun hS hT hdis e => false_of_independent_isomorphic_isSimpleModule hsi hmc hS hT hdis e) c

theorem fg_socle (hsi : P_107.left A) (hmc : P_156.left A)
    (hfg : (Ring.socle Aᵐᵒᵖ).FG) : (Ring.socle A).FG := by
  classical
  have hfin := RightSIFgSocle.finite_isotypicComponents hsi hfg
  exact IsotypicSocle.fg_socle_of_finite_isotypic hfin
    fun c => fg_of_isSimpleModule c.val (isotypicComponent_simple hsi hmc c)

end T102459
end DartLean

namespace DartLean

variable {R : Type u} [Ring R]

/-- **T_102459** (matching `T_102459/LOG.yaml`, side codes `3:156 ∧ 2:99 ∧ 3:107 ⟹ 3:99`):
*right McCoy ∧ finitely generated left socle ∧ right simple-injective ⟹ finitely generated
right socle.* -/
@[dart_ring_theorem]
theorem T_102459 : P_156.right R ∧ P_99.left R ∧ P_107.right R → P_99.right R := by
  rintro ⟨hmc, h99, h107⟩
  have h99' : (Ring.socle (Rᵐᵒᵖ)ᵐᵒᵖ).FG := P_99.well_defined (RingEquiv.opOp R) h99
  exact T102459.fg_socle (A := Rᵐᵒᵖ) h107 hmc h99'

end DartLean
