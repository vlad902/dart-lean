module

public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.Slop.PI.PIArmendarizReducedHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100851` — PI ∧ Armendariz ⟹ 2-primal

**Proof.**  Write `B` for the prime radical and `R̄ = R ⧸ B`.

1. `R̄` is Armendariz: if `f g ∈ B[X]` then every `aᵢ bⱼ r` is nilpotent
   (`ArmendarizPrimeRadical.isNilpotent_coeff_mul`, local nilpotence of `B`), so the right ideal
   `{āᵢ b̄ⱼ r̄}` of the semiprime PI ring `R̄` is nil, hence zero
   (`PISemiprimeNil.eq_zero_of_mul_right_closed`).
2. **A semiprime PI Armendariz ring is reduced**
   (`PIArmReduced.isReduced_of_semiprime_of_P_51_of_P_155`).  Pass to `S[X]` (semiprime, PI,
   Armendariz, semiprimitive).  If `a² = 0 ≠ a`, the relative Rowen–Razmyslov core gives a central
   `c ≠ 0` in `SaS` and central coordinates `c x = ∑ φⱼ(x) vⱼ` with `φⱼ(x) ∈ SxS`.  For a minimal
   prime `𝔭` of the (reduced) centre with `c ∉ 𝔭`, the central torsion ideal
   `N = {x | ∃ s ∈ Z ∖ 𝔭, s x = 0}` is prime and `S ⧸ N` is Armendariz; a prime PI ring is left
   Goldie (`T_100138`) and a semiprime left Goldie Armendariz ring is reduced
   (`isReduced_of_semiprime_of_goldie_of_mcCoy`), so `a ∈ N`, whence `c ∈ 𝔭`, a contradiction.
   No finiteness of minimal primes (Rowen's Theorem 4.5.7) is needed.
3. So every nilpotent of `R` lies in `B`, and `R` is 2-primal
   (`ArmendarizPrimeRadical.P_34_of_isNilpotent_mem`).

**Citation.**  None: the rule is not stated in R. Antoine, *Nilpotent elements and Armendariz
rings*, J. Algebra 319 (2008) 3128–3140, in C. Huh, Y. Lee, A. Smoktunowicz, *Armendariz rings and
semicommutative rings*, Comm. Algebra 30 (2002) 751–761, or in DaRT's publication list (all
searched); it combines those results with the Rowen–Razmyslov central-polynomial core for
semiprime PI rings (McConnell–Robson, *Noncommutative Noetherian Rings*, 13.6.4).
-/

namespace T100851

open ArmendarizPrimeRadical

/-- PI ∧ Armendariz ⟹ every nilpotent lies in the prime radical. -/
theorem isNilpotent_mem {R : Type u} [Ring R] (hpi : P_51 R) (h : P_155 R) (x : R)
    (hx : IsNilpotent x) : x ∈ primeRadical R := by
  set π := Ideal.Quotient.mk (primeRadical R).asIdeal with hπ
  have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hsemi := MarkovMaxPICore.P_11_quotient_primeRadical (R := R)
  have hpi' : P_51 (R ⧸ (primeRadical R).asIdeal) := P51.P_51_of_surjective π hπs hpi
  have h155 := P_155_quotient h fun T hT hnil =>
    PISemiprimeNil.eq_zero_of_mul_right_closed hsemi hpi' hT hnil
  have hred := PIArmReduced.isReduced_of_semiprime_of_P_51_of_P_155 hsemi hpi' h155
  have h0 : π x = 0 := (hx.map π).eq_zero
  rwa [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at h0

end T100851

/-- **T_100851**: PI ∧ Armendariz ⟹ 2-primal. -/
@[dart_ring_theorem]
theorem T_100851 {R : Type u} [Ring R] : P_51 R ∧ P_155 R → P_34 R :=
  fun ⟨hpi, h⟩ => ArmendarizPrimeRadical.P_34_of_isNilpotent_mem (T100851.isNilpotent_mem hpi h)

end DartLean
