module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Injectivity.FIInjective
public import DartLean.Slop.Regular.CuntzRegularHelpers
public import DartLean.Slop.Regular.OrthogonalLiftRegular
public import DartLean.Slop.RingTheorems.T_100105
public import DartLean.Slop.RingTheorems.T_101477.FiniteDetectors
public import DartLean.Slop.PI.PIVRing

@[expose] public section

universe u

namespace DartLean

/-! # Countable regular FI-injective rings are V rings on both sides

In a prime factor, lift an infinite sequence of nonzero orthogonal idempotents.
Use one of these idempotents to make the image of a prescribed ideal map cyclic.
Primeness supplies nonzero off-diagonal entries in the factor. The other idempotents
then let that map disagree with right multiplication by each member of an enumeration
of the ring, contradicting FI-injectivity. Thus every prime factor is semisimple, and
the semisimplicity of the primitive factors gives the V property on each side.

The last step is the implication in Goodearl, *Von Neumann Regular Rings* (1979),
Proposition 6.18. The countable FI-injective rule uses the diagonal argument above; no
published source for this exact implication is known. -/

namespace CountableRegularFI

variable {R S : Type u} [Ring R] [Ring S]

/-- Independently prescribed right multipliers can be realized by a single multiplier if their
sum has cyclic image. The zeroth component maps onto the entire image. -/
private theorem exists_mul_of_orthogonal (hFI : P_108.left R) {e : ℕ → R}
    (he : OrthogonalIdempotents e) (a : ℕ → R)
    (hzero : e 0 * a 0 = e 0) (himage : ∀ i, (e i * a i) * e 0 = e i * a i) :
    ∃ c : R, ∀ i, e i * c = e i * a i := by
  classical
  let L : ℕ → Ideal R := fun i => Ideal.span {e i}
  let Φ : (Π₀ i, L i) →ₗ[R] R := DFinsupp.lsum ℕ fun i => (L i).subtype
  let Ψ : (Π₀ i, L i) →ₗ[R] R :=
    DFinsupp.lsum ℕ fun i => (LinearMap.toSpanSingleton R R (a i)).comp (L i).subtype
  have hindep := CuntzRegular.iSupIndep_span_of_orthogonal he.idem (fun _ _ h => he.ortho h)
  let equiv := LinearEquiv.ofInjective Φ hindep.dfinsupp_lsum_injective
  let f := Ψ.comp equiv.symm.toLinearMap
  have hrange : LinearMap.range f = L 0 := by
    have hcomp : f.comp equiv.toLinearMap = Ψ := by ext x; simp [f]
    rw [← LinearMap.range_comp_of_range_eq_top f (LinearEquiv.range equiv), hcomp]
    apply le_antisymm
    · rw [LinearMap.range_le_iff_comap, eq_top_iff]
      intro x _
      change Ψ x ∈ L 0
      refine DFinsupp.induction (p := fun v => Ψ v ∈ L 0) x
        (by rw [map_zero]; exact (L 0).zero_mem) fun i y z _ _ hz => ?_
      rw [map_add]
      apply (L 0).add_mem _ hz
      have hy : (y : R) * e i = y :=
        (TauCeti.mem_span_singleton_iff_mul_eq_self (he.idem i)).mp y.property
      simp only [Ψ, DFinsupp.lsum_single, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.toSpanSingleton_apply, smul_eq_mul]
      apply (TauCeti.mem_span_singleton_iff_mul_eq_self (he.idem 0)).mpr
      calc (y : R) * a i * e 0 = y * (e i * a i * e 0) := by
             rw [← mul_assoc, ← mul_assoc, hy]
           _ = y * a i := by rw [himage, ← mul_assoc, hy]
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      let x : L 0 := ⟨e 0, Ideal.mem_span_singleton_self _⟩
      exact ⟨DFinsupp.single 0 x, by simp [Ψ, x, smul_eq_mul, hzero]⟩
  have hfg : (LinearMap.range f).FG := hrange ▸ ⟨{e 0}, by simp [L]⟩
  obtain ⟨c, hc⟩ := (FIInjective.extends_iff_exists_mul f).mp (hFI _ f hfg)
  refine ⟨c, fun i => ?_⟩
  let x : L i := ⟨e i, Ideal.mem_span_singleton_self _⟩
  have hx : Φ (DFinsupp.single i x) = e i := by simp [Φ, x]
  have hval := hc (e i) ⟨DFinsupp.single i x, hx⟩
  change Ψ (equiv.symm _) = _ at hval
  have hinv : equiv.symm ⟨e i, DFinsupp.single i x, hx⟩ = DFinsupp.single i x := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext hx.symm
  rw [hinv] at hval
  simpa [Ψ, x, smul_eq_mul] using hval.symm

/-- Prime homomorphic images are semisimple. The positive indices diagonalize against
the candidate multipliers from the enumeration of the ring. -/
theorem semisimple_of_surjective [Countable R] (hreg : P_14 R) (hFI : P_108.left R)
    (φ : R →+* S) (hφ : Function.Surjective φ) (hprime : P_9 S) : IsSemisimpleRing S := by
  classical
  have hregS : IsVonNeumannRegular S := by
    intro x
    obtain ⟨r, rfl⟩ := hφ x
    obtain ⟨s, hs⟩ := hreg r
    exact ⟨φ s, by simpa only [map_mul] using congrArg φ hs⟩
  apply OrthLift.isSemisimpleRing_of_orthogonallyFinite hregS
  rintro ⟨d, hd, hdne⟩
  obtain ⟨e, he, heφ⟩ := OrthLift.exists_orthogonal_lift hreg φ hφ hd
  obtain ⟨enum, henum⟩ := exists_surjective_nat R
  have hentry (n : ℕ) : ∃ a : R, φ (e (n + 1) * a * e 0) ≠ 0 := by
    by_contra! h
    apply hdne 0
    refine (hprime (d (n + 1)) (d 0) fun r => ?_).resolve_left (hdne (n + 1))
    obtain ⟨a, rfl⟩ := hφ r
    simpa only [map_mul, heφ] using h a
  choose b hb using hentry
  let a : ℕ → R
    | 0 => e 0
    | n + 1 => if φ (e (n + 1) * enum n) = 0 then b n * e 0 else 0
  have hzero : e 0 * a 0 = e 0 := (he.idem 0).eq
  have himage (i : ℕ) : (e i * a i) * e 0 = e i * a i := by
    cases i with
    | zero => rw [hzero]; exact hzero
    | succ n =>
      dsimp only [a]
      split
      · rw [mul_assoc, mul_assoc, (he.idem 0).eq]
      · simp
  obtain ⟨c, hc⟩ := exists_mul_of_orthogonal hFI he a hzero himage
  obtain ⟨n, rfl⟩ := henum c
  have hdiag := congrArg φ (hc (n + 1))
  dsimp only [a] at hdiag
  split at hdiag
  next hz =>
    rw [hz, ← mul_assoc] at hdiag
    exact hb n hdiag.symm
  next hn =>
    exact hn (by simpa using hdiag)

/-- Prime factors are semisimple in either orientation, since the opposite of a prime
factor of the opposite ring is a prime factor of the original ring. -/
theorem vRing_both [Countable R] (hreg : P_14 R) (hFI : P_108.left R) :
    P_75.left R ∧ P_75.right R := by
  constructor
  · apply PIVRing.P_75_left_of_semisimple_annihilator_quotients hreg
    intro J hJ
    have : IsSimpleModule R (R ⧸ J) := isSimpleModule_iff_isCoatom.mpr hJ.out
    exact semisimple_of_surjective hreg hFI _ Ideal.Quotient.mk_surjective
      (P_9_of_P_74_left FiniteSocleDetectors.quotient_annihilator_primitive)
  · apply PIVRing.P_75_left_of_semisimple_annihilator_quotients (P_14.symmetric hreg)
    intro J hJ
    have : IsSimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J) := isSimpleModule_iff_isCoatom.mpr hJ.out
    let P := Module.annihilator Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)
    have hprime : P_9 (Rᵐᵒᵖ ⧸ P) :=
      P_9_of_P_74_left FiniteSocleDetectors.quotient_annihilator_primitive
    let φ := (Ideal.Quotient.mk P).op.comp (RingEquiv.opOp R).toRingHom
    have : IsSemisimpleRing (Rᵐᵒᵖ ⧸ P)ᵐᵒᵖ :=
      semisimple_of_surjective hreg hFI φ
        (fun x => by
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.unop
          exact ⟨r.unop, MulOpposite.unop_injective hr⟩)
        (P_9.symmetric hprime)
    exact isSemisimpleRing_mulOpposite_iff.mp this

end CountableRegularFI

/-- Countable von Neumann regular rings that are FI-injective on either side are V rings on
both sides. -/
@[dart_ring_theorem]
theorem T_101572 {R : Type u} [Ring R] :
    P_149 R ∧ P_14 R ∧ (P_108.left R ∨ P_108.right R) → P_75.left R ∧ P_75.right R := by
  rintro ⟨hc, hreg, hFI | hFI⟩
  · let : Countable R := hc
    exact CountableRegularFI.vRing_both hreg hFI
  · let : Countable Rᵐᵒᵖ := P_149.symmetric hc
    obtain ⟨hr, hl⟩ := CountableRegularFI.vRing_both (P_14.symmetric hreg) hFI
    exact ⟨(RingProperty.left_iff_right_op R).mpr hl, hr⟩

end DartLean
