module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.Distributive.Arithmetical
public import DartLean.Slop.Dimension.GlobalDimNonReduced

@[expose] public section

universe u

namespace DartLean

/-! # `T_100456` — a non-reduced arithmetical ring has infinite (weak) global dimension

**Citation** (`T_100456/CITE.yaml`): S. Bazzoni and S. Glaz, *Gaussian properties of total rings
of quotients*, J. Algebra 310 (2007) 180–193, **§6, remark following Theorem 6.4**: for an
arithmetical ring `R`, either every `R_𝔪` is a domain (and `w.gl.dim R ≤ 1`), or some `R_𝔪` is a
chain ring with zero divisors, which has infinite weak global dimension by Osofsky
(B. L. Osofsky, *Global dimension of commutative rings with linearly ordered ideals*, J. London
Math. Soc. 44 (1969) 183–185, with Jensen's remark), and then so does `R`, since localization
does not raise weak global dimension.

**Statement vs entry:** as proposed (the weak global dimension `DIM_000005` is symmetric, so it
appears once).  Arithmetical
cannot be weakened to "Gaussian" here (not a DaRT property), and the converse
(`w.gl.dim = ∞ ⟹ ¬ reduced`, given arithmetical) is true by the same remark but needs
`w.gl.dim ≤ 1` for locally-valuation-domain rings, which is not formalized here.

**Proof.** A nonzero nilpotent `x` survives in some `R_𝔪` (`eq_zero_of_localization`); `R_𝔪` is a
chain ring (`distrib_iff_forall_localization_total`, Jensen) which is therefore not a domain, so
`w.gl.dim R_𝔪 = ∞` (`OsofskyChain.weakGlobalDim_eq_top`), hence `w.gl.dim R = ∞`
(`GlobalDimNonReduced.weakGlobalDim_eq_top_of_localization`), and `w.gl.dim ≤ gl.dim` on each
side.  The right-hand global dimension applies the same argument to `Rᵐᵒᵖ`. -/

/-- The commutative core of `T_100456`: a commutative ring with distributive ideal lattice that is
not reduced has infinite weak global dimension. -/
theorem T_100456_weakGlobalDim (R : Type u) [CommRing R]
    (h : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K) (hred : ¬ IsReduced R) :
    weakGlobalDim R = ⊤ := by
  obtain ⟨x, hxnil, hx0⟩ : ∃ x : R, IsNilpotent x ∧ x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hred ⟨fun x hx ↦ hc x hx⟩
  obtain ⟨m, hm, hxm⟩ : ∃ (m : Ideal R) (_ : m.IsMaximal),
      algebraMap R (Localization.AtPrime m) x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx0 (eq_zero_of_localization x hc)
  have htot := (distrib_iff_forall_localization_total R).mp h m
  have : PreValuationRing (Localization.AtPrime m) :=
    PreValuationRing.iff_ideal_total.mpr ⟨htot⟩
  have hdom : ¬ IsDomain (Localization.AtPrime m) := fun _ ↦
    hxm ((hxnil.map (algebraMap R (Localization.AtPrime m))).eq_zero)
  exact GlobalDimNonReduced.weakGlobalDim_eq_top_of_localization m.primeCompl
    (OsofskyChain.weakGlobalDim_eq_top _ hdom)

variable {R : Type u} [Ring R]

/-- **T_100456**: an arithmetical ring that is not reduced has infinite global dimension on both
sides and infinite weak global dimension. -/
@[dart_ring_theorem]
theorem T_100456 :
    P_159 R ∧ ¬ P_10 R →
      (globalDimension.{u} R = ⊤ ∧ globalDimension.{u} Rᵐᵒᵖ = ⊤) ∧ weakGlobalDim R = ⊤ := by
  rintro ⟨⟨hcomm, h⟩, hred⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have hred : ¬ IsReduced R := hred
  have hw := T_100456_weakGlobalDim R h hred
  let e := RingEquiv.toOpposite R
  have h' : ∀ I J K : Ideal Rᵐᵒᵖ, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K := fun I J K ↦ by
    have eI := e.idealComapOrderIso
    apply eI.injective
    simp only [map_inf, map_sup]
    exact h (eI I) (eI J) (eI K)
  have hred' : ¬ IsReduced Rᵐᵒᵖ := fun hr ↦
    hred (isReduced_of_injective e.toMonoidWithZeroHom e.injective)
  have hw' := T_100456_weakGlobalDim Rᵐᵒᵖ h' hred'
  exact ⟨⟨GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top hw,
    GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top hw'⟩, hw⟩

end DartLean
