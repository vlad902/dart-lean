module

public import DartLean.Slop.Dimension.IntegralValuationUC
public import DartLean.Slop.RingTheorems.T_101197.QuasiPruferUC
public import DartLean.Slop.RingTheorems.T_100398
public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.RingProperties.P_137.Def
public import DartLean.Slop.RingProperties.P_145.Def
public import DartLean.Slop.RingProperties.P_171.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101197` — maximal ∧ N-1 ∧ Goldman ∧ catenary ⟹ universally catenary

**Proof.**  Let `R` be a maximal (linearly compact) domain whose integral closure `R'` is a finite
`R`-module and which has a Goldman element `v`.
1. *`R'` is local.*  `R'` is a finitely generated module over the linearly compact ring `R`, so it
   is linearly compact over `R`, hence over itself; a linearly compact domain is local
   (`isLocalRing_of_isLinearlyCompact`; D. Zelinsky, *Linearly compact modules and rings*, Amer. J.
   Math. 75 (1953) 79–90, Thm 2 / W. Brandal, *Almost maximal integral domains and finitely
   generated modules*, Trans. AMS 183 (1973) 203–222, Lemma 2.5).
2. *`R'` is a valuation ring.*  Every `R ⧸ I` is linearly compact, so `R` is almost maximal and
   `R'` has a distributive ideal lattice (`NormalGoldman.distrib_integralClosure`); a local
   arithmetical domain is a valuation ring (`locallyChain_of_distrib` at the maximal ideal).
3. *Finite heights.*  In a catenary domain every prime has finite height
   (`NormalGoldman.height_ne_top_of_isCatenaryOrder`).
4. *Universal catenarity.*  `R ⊆ R'` is integral and `R'` is a valuation ring, so
   `IntegralValuationUC.isUniversallyCatenaryRing_of_valuationRing` applies: for primes `P ⊆ Q`
   of a finite-type `R`-algebra the dimension inequality and going-between hold (embed `R'` in
   the algebraic closure of `Frac(A ⧸ P)`, normalize a relation by a coefficient of least value),
   and the transcendence-degree grading of `UCPrufer` makes `A` catenary.  This is the situation of
   A. Bouvier, D. E. Dobbs, M. Fontana, *Universally catenarian integral domains*, Adv. Math. 72
   (1988) 211–238, Thm 6.1, whose height condition holds trivially because exactly one prime of
   `R'` lies over each prime of `R`.

**Hypotheses.**  "Maximal" cannot be weakened to "almost maximal" (`P_169`): a residue-graph
pullback of a Gauss DVR and an almost maximal rank-2 valuation ring of `k((t))(s)` is almost
maximal, N-1, Goldman, local and catenary but not universally catenary (its integral closure has
two maximal ideals).  Whether N-1 or Goldman can be dropped is not known here.

**Citation.**  None: DaRT's publication list and the held literature (Zelinsky 1953, Brandal 1973,
Bouvier–Dobbs–Fontana 1988) were searched; no source states the rule.  BDF Thm 6.1 is not cited
because it does not give the rule without steps 1–3 and is not used by the Lean proof.
-/

/-- **T_101197** (`0:171 ∧ 0:137 ∧ 0:145 ∧ 0:131 ⟹ 0:132`): *a maximal N-1 Goldman catenary domain is
universally catenary.* -/
@[dart_ring_theorem]
theorem T_101197 {R : Type u} [Ring R] :
    P_171 R ∧ P_137 R ∧ P_145 R ∧ P_131 R → P_132 R := by
  rintro ⟨⟨hc, hlc⟩, ⟨_, hdom, hfin⟩, ⟨_, _, v, hv, hloc⟩, ⟨_, hcat⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hlc' : IsLinearlyCompact R R := (p170_left_iff_isLinearlyCompact R).mp hlc
  have hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I) :=
    fun I _ => hlc'.quotient I
  let R' := integralClosure R (FractionRing R)
  have hR'lc : IsLinearlyCompact R' R' :=
    (NormalGoldman.isLinearlyCompact_of_finite (M := R') hlc').of_restrictScalars
  have : IsLocalRing R' := isLocalRing_of_isLinearlyCompact hR'lc
  have hdist := NormalGoldman.distrib_integralClosure hq hv hloc
  have : ValuationRing R' := by
    refine ValuationRing.iff_dvd_total.mpr ⟨fun a b => ?_⟩
    obtain ⟨s, hs, d, h | h⟩ := locallyChain_of_distrib hdist (IsLocalRing.maximalIdeal R') a b
    · obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hs
      exact Or.inr ⟨↑u⁻¹ * d, by rw [← Units.inv_mul_cancel_left u a, h]; ring⟩
    · obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hs
      exact Or.inl ⟨↑u⁻¹ * d, by rw [← Units.inv_mul_cancel_left u b, h]; ring⟩
  have hinj : Function.Injective (algebraMap R R') := fun x y h =>
    IsFractionRing.injective R (FractionRing R) (congrArg Subtype.val h)
  exact ⟨hc, IntegralValuationUC.isUniversallyCatenaryRing_of_valuationRing R' hinj
    (NormalGoldman.height_ne_top_of_isCatenaryOrder hcat)⟩

end DartLean
