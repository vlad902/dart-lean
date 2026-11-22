module

public import DartLean.Slop.RingProperties.P_154.Def
public import DartLean.Slop.Completion.IdempotentMaximalCompletion
public import DartLean.Slop.Completion.PrincipalMaximalCompletion

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-- **A valuation domain (commutative domain with linearly ordered ideals) is analytically
normal**, in the literal sense of `P_119`: its `𝔪`-adic completion is a normal ring.

If `𝔪 ≤ 𝔪²` the completion is the residue field (`P_119_of_maximalIdeal_le_sq`). Otherwise pick
`t ∈ 𝔪 \ 𝔪²`. For `x ∈ 𝔪`, either `x ∈ (t)`, or `t = x r`; then `r` is a unit (else `t ∈ 𝔪²`), so
again `x ∈ (t)`. So `𝔪 = (t)` with `t ≠ 0`, and `PrincipalMaximal.isNormalRing_adicCompletion`
applies. -/
theorem P_119_of_isDomain_of_chain {R : Type u} [CommRing R] [IsDomain R]
    (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) : P_119 R := by
  have : ValuationRing R := (ValuationRing.iff_ideal_total).mpr ⟨hchain⟩
  by_cases hsq : maximalIdeal R ≤ maximalIdeal R ^ 2
  · exact P_119_of_maximalIdeal_le_sq hsq
  obtain ⟨t, htm, htsq⟩ := Set.not_subset.mp hsq
  have ht0 : t ≠ 0 := fun h => htsq (h ▸ Ideal.zero_mem _)
  have hπ : maximalIdeal R = Ideal.span {t} := by
    refine le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr htm)
    rcases hchain (Ideal.span {x}) (Ideal.span {t}) with h | h
    · exact h (Ideal.mem_span_singleton_self x)
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self t))
      by_cases hru : IsUnit r
      · obtain ⟨u, rfl⟩ := hru
        refine Ideal.mem_span_singleton'.mpr ⟨(↑u⁻¹ : R), ?_⟩
        rw [← hr, ← mul_assoc, Units.inv_mul, one_mul]
      · exfalso
        apply htsq
        rw [← hr, sq]
        exact Ideal.mul_mem_mul ((mem_maximalIdeal r).mpr hru) hx
  have : IsMulCommutative R := ⟨⟨mul_comm⟩⟩
  exact ⟨this, inferInstance, PrincipalMaximal.isNormalRing_adicCompletion hπ ht0⟩

/-- **T_100487** (not a DaRT `LOG` id; the proposed row is `T_100487/LOG.yaml`): *"ring is
commutative AND ring is uniserial domain `===>` ring is analytically normal."*

**Source.** R. Gilmer, *Multiplicative Ideal Theory*, §17 (in a valuation domain, `𝔪 ≠ 𝔪²` iff
`𝔪` is principal, and the intersection of the powers of a principal prime-generated ideal is
prime), which reduces the completion to that of the DVR `R ⧸ ⋂ 𝔪ⁿ` (or to the residue field).

**Commutativity is added.** `P_154` is not `commutative_only` (there are noncommutative chain
domains), while `P_119` is; so `P_1` is a needed hypothesis. The original row omitted it.

**On the definition of `P_119`.** `P_119` follows DaRT literally and has no Noetherian clause
(see its docstring); a non-Noetherian valuation domain is analytically normal in that literal
sense. Classically "analytically normal" is defined only for Noetherian local rings, where this
rule says only that DVRs and fields are analytically normal. -/
@[dart_ring_theorem]
theorem T_100487 {R : Type u} [Ring R] (h : P_1 R ∧ P_154.left R) : P_119 R := by
  obtain ⟨hc, hdom, hchain⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact P_119.well_defined (RingEquiv.refl R) (P_119_of_isDomain_of_chain hchain)

end DartLean
