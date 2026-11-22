module

public import DartLean.Slop.ChainConditions.GoldieBezoutSymmetry
public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.Socle.MarkovMaxPICoreRing
public import DartLean.RingProperties.P_40.Def
public import Mathlib.RingTheory.Idempotents

@[expose] public section

/-! # Abelian principal left ideal rings are 2-primal

* `AbelianPIR.eq_zero_of_mul_self_eq_zero` — a semiprime, Abelian, principal left ideal ring is
  reduced.  For `x² = 0` let `L = l(x)`, `C` a complement with `L ⊕ C` essential, and
  `L ⊕ C = S c`.  By Goldie's theorem `S c` contains a regular element, so `c` is regular.  The
  left ideals `A = {r | r c ∈ L}` and `B = {r | r c ∈ C}` satisfy `A ∩ B = 0`, `A + B = S`, so
  `A = S e` for an idempotent `e`, central since `S` is Abelian.  Then `c e = e c ∈ L` gives
  `e x = 0`, while `x ∈ L ⊆ S c` gives `x = x e`; so `x = 0`.
* `AbelianPIR.P_34_of_P_40_of_isPrincipalIdealRing` — pass to `R ⧸ P(R)` (semiprime, a left PIR,
  and Abelian because idempotents lift modulo the nil ideal `P(R)`), which is then reduced, so every
  nilpotent of `R` lies in `P(R)`; `NITwoPrimal.P_34_of_P_33` finishes.

This replaces the structure theory of A. W. Goldie, *Non-commutative principal ideal rings*,
Arch. Math. 13 (1962) 213–221, Theorems A and B (a semiprime principal ideal ring is a finite
product of matrix rings over Noetherian domains) by Goldie's regular-element theorem.
-/

universe u

namespace DartLean

namespace AbelianPIR

variable {S : Type u} [Ring S]

/-- A semiprime, Abelian, principal left ideal ring has no nonzero square-zero elements. -/
theorem eq_zero_of_mul_self_eq_zero [IsPrincipalIdealRing S] (hsp : P_11 S) (hab : P_40 S)
    {x : S} (hx : x * x = 0) : x = 0 := by
  classical
  set L : Ideal S := leftAnnihilator ({x} : Set S) with hL
  have hxL : x ∈ L := mem_leftAnnihilator_singleton.mpr hx
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential L
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal (L ⊔ C)).principal
  have hcmem : c ∈ L ⊔ C := by rw [hc]; exact Submodule.mem_span_singleton_self c
  -- `c` is regular
  have hnoeth : IsNoetherianRing S := inferInstance
  have hwf : WellFoundedGT (Submodule S S) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing hnoeth
  have hacc : WellFoundedGT {J : Ideal S // ∃ X : Set S, J = leftAnnihilator X} := inferInstance
  have hdim : HasFiniteUniformDimension S S := hasFiniteUniformDimension_of_wellFoundedGT hwf
  obtain ⟨d, hdmem, hdreg⟩ :=
    Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsp hnoeth hess
  rw [hc] at hdmem
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hdmem
  have hcreg := (GoldieBezout.mem_nonZeroDivisors_of_mul hsp hacc hdim hdreg).2
  have hcl : ∀ y : S, y * c = 0 → y = 0 := hcreg.2
  have hcr : ∀ y : S, c * y = 0 → y = 0 := hcreg.1
  -- every element of `L ⊔ C` is a left multiple of `c`
  have hmul : ∀ y ∈ L ⊔ C, ∃ r : S, y = r * c := fun y hy => by
    rw [hc] at hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨r, rfl⟩
  obtain ⟨u, huL, w, hwC, huw⟩ := Submodule.mem_sup.mp hcmem
  obtain ⟨α, hα⟩ := hmul u (Submodule.mem_sup_left huL)
  obtain ⟨β, hβ⟩ := hmul w (Submodule.mem_sup_right hwC)
  have hαβ : α + β = 1 := by
    have : (α + β - 1) * c = 0 := by rw [sub_mul, add_mul, ← hα, ← hβ, huw, one_mul, sub_self]
    exact sub_eq_zero.mp (hcl _ this)
  -- `A ∩ B = 0`
  have hAB : ∀ r : S, r * c ∈ L → r * c ∈ C → r = 0 := fun r h1 h2 => by
    have : r * c ∈ L ⊓ C := ⟨h1, h2⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at this
    exact hcl r this
  have hαA : α * c ∈ L := hα ▸ huL
  have hβB : β * c ∈ C := hβ ▸ hwC
  -- elements of `A` are fixed by right multiplication by `α`
  have hfix : ∀ r : S, r * c ∈ L → r * α = r := fun r hr => by
    have h := hAB (r - r * α) (by
      rw [sub_mul, mul_assoc]
      exact L.sub_mem hr (L.smul_mem r hαA)) (by
      have hβ' : β = 1 - α := by rw [← hαβ]; abel
      rw [show r - r * α = r * β by rw [hβ', mul_sub, mul_one], mul_assoc]
      exact C.smul_mem r hβB)
    exact (sub_eq_zero.mp h).symm
  have hidem : IsIdempotentElem α := hfix α hαA
  have hcent := hab α hidem
  -- `c α = α c ∈ L`, so `α x = 0`
  have hαx : α * x = 0 := hcr _ (by
    rw [← mul_assoc, ← hcent c]
    exact mem_leftAnnihilator_singleton.mp hαA)
  -- `x = γ c` with `γ ∈ A`, so `x = x α`
  obtain ⟨γ, hγ⟩ := hmul x (Submodule.mem_sup_left hxL)
  have hγA : γ * c ∈ L := hγ ▸ hxL
  have hxα : x * α = x := by
    rw [hγ, mul_assoc, ← hcent c, ← mul_assoc, hfix γ hγA]
  rw [← hxα, ← hcent x, hαx]

/-- A semiprime, Abelian, principal left ideal ring is reduced. -/
theorem eq_zero_of_isNilpotent [IsPrincipalIdealRing S] (hsp : P_11 S) (hab : P_40 S) {x : S}
    (hx : IsNilpotent x) : x = 0 := by
  obtain ⟨n, hn⟩ := hx
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · rw [pow_zero] at hn
        rw [← mul_one x, hn, mul_zero]
      · simpa using hn
    · have hsq : x ^ (n - 1) * x ^ (n - 1) = 0 := by
        rw [← pow_add]
        exact pow_eq_zero_of_le (by omega) hn
      have h1 := eq_zero_of_mul_self_eq_zero hsp hab hsq
      exact ih (n - 1) (by omega) h1

end AbelianPIR

namespace AbelianPIR

variable {R : Type u} [Ring R]

/-- In an Abelian principal left ideal ring every nilpotent lies in the prime radical. -/
theorem mem_primeRadical_of_isNilpotent [IsPrincipalIdealRing R] (hab : P_40 R) {x : R}
    (hx : IsNilpotent x) : x ∈ primeRadical R := by
  set N := (primeRadical R).asIdeal
  let π := Ideal.Quotient.mk N
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : IsPrincipalIdealRing (R ⧸ N) := IsPrincipalIdealRing.of_surjective π hπ
  have hsp : P_11 (R ⧸ N) := MarkovMaxPICore.P_11_quotient_primeRadical
  have hker : ∀ y ∈ RingHom.ker π, IsNilpotent y := fun y hy => by
    rw [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at hy
    exact isNilpotent_of_mem_primeRadical hy
  have hab' : P_40 (R ⧸ N) := by
    intro e he y
    obtain ⟨e', he', rfl⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent π hker e (hπ e) he
    obtain ⟨y, rfl⟩ := hπ y
    rw [← map_mul, ← map_mul, hab e' he' y]
  have h0 := eq_zero_of_isNilpotent hsp hab' (hx.map π)
  rwa [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at h0

/-- **T_100694 core**: an Abelian principal left ideal ring is 2-primal. -/
theorem P_34_of_P_40_of_isPrincipalIdealRing [IsPrincipalIdealRing R] (hab : P_40 R) :
    P_34 R := by
  have hmem : ∀ x : R, IsNilpotent x ↔ x ∈ primeRadical R := fun x =>
    ⟨mem_primeRadical_of_isNilpotent hab, isNilpotent_of_mem_primeRadical⟩
  have hNI : P_33 R := by
    refine ⟨fun a b ha hb => ?_, fun a r ha => ?_, fun a r ha => ?_⟩
    · rw [hmem] at ha hb ⊢; exact (primeRadical R).add_mem ha hb
    · rw [hmem] at ha ⊢; exact (primeRadical R).mul_mem_left r a ha
    · rw [hmem] at ha ⊢; exact (primeRadical R).mul_mem_right a r ha
  exact NITwoPrimal.P_34_of_P_33 hNI fun P hP x hx => primeRadical_le hP ((hmem x).mp hx)

end AbelianPIR

end DartLean
