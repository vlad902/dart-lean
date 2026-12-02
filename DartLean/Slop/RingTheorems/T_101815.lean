module

public import DartLean.Slop.CSContinuous.CSRegularClosureChain
public import DartLean.Slop.Distributive.DualSemiperfect
public import DartLean.Slop.Distributive.Arithmetical
public import DartLean.Slop.Distributive.PIRDistributive
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.RingTheorems.T_101489
public import DartLean.Slop.RingTheorems.T_475
public import DartLean.Slop.Socle.Socle

@[expose] public section

/-! # Left dual and right distributive rings are right simple-injective

Right distributivity and left duality give left distributivity. A generator of a simple
right ideal also generates a minimal left ideal, by right principal injectivity. This
isolates the generator in a central local factor of the left distributive dual ring.
The factor is right distributive and therefore right uniserial. After projecting the
domain of a simple-image map into this factor, its kernel lies below the principal
ideal of any element with nonzero image. That principal ideal is the projected domain.
Right principal injectivity now extends the map. No published source for the implication
was found.
-/

namespace DartLean

open MulOpposite DistributiveDual IdealHomExtension

universe u

variable {R : Type u} [Ring R]

private theorem comparable_of_supported {B : Type u} [Ring B] [IsLocalRing B]
    (hd : P_104.right R) (π : R →+* B) (hπ : Function.Surjective π) {e : R}
    (hproj : ∀ x y, π x = π y → e * x = e * y) {I J : Ideal Rᵐᵒᵖ}
    (hI : ∀ x ∈ I, x * op e = x) (hJ : ∀ y ∈ J, y * op e = y) : I ≤ J ∨ J ≤ I := by
  let ψ := RingHom.op π
  have hψ : Function.Surjective ψ := by
    intro b
    obtain ⟨a, ha⟩ := hπ b.unop
    exact ⟨op a, unop_injective ha⟩
  have hle (I J : Ideal Rᵐᵒᵖ) (hI : ∀ x ∈ I, x * op e = x)
      (hJ : ∀ x ∈ J, x * op e = x) (hle : I.map ψ ≤ J.map ψ) : I ≤ J := by
    intro x hx
    obtain ⟨y, hy, h⟩ := (Ideal.mem_map_iff_of_surjective ψ hψ).mp
      (hle (Ideal.mem_map_of_mem ψ hx))
    have heq : y * op e = x * op e := unop_injective
      (hproj y.unop x.unop (congrArg unop h))
    rw [hI x hx, hJ y hy] at heq
    exact heq ▸ hy
  have hdB : P_104.right B := PIRDistributive.P_104_right_of_surjective π hπ hd
  exact (Arithmetical.total_of_isLocalRing hdB (I.map ψ) (J.map ψ)).imp
    (hle I J hI hJ) (hle J I hJ hI)

/-- A left dual right distributive ring is right simple-injective. -/
@[dart_ring_theorem]
theorem T_101815 : P_91.left R ∧ P_104.right R → P_107.right R := by
  rintro ⟨hdual, hd⟩ T f hs
  have hleft := ((T_101489 (R := R)).mp ⟨T_100403 (Or.inr hd), hdual⟩).1
  let S : Ideal Rᵐᵒᵖ := LinearMap.range f
  have hAtom : IsAtom S := isSimpleModule_iff_isAtom.mp hs
  obtain ⟨s, hsS, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAtom.ne_bot
  have hsSpan : Ideal.span {s} = S := CSRegSocle.span_eq_of_isAtom hAtom hsS hs0
  have hsAtom : IsAtom (Ideal.span {s} : Ideal Rᵐᵒᵖ) := hsSpan ▸ hAtom
  have hpinj := T_475 hdual
  have hsLeft : IsAtom (Ideal.span {s.unop} : Ideal R) := by
    refine MinInjKasch.isAtom_span_of_forall (fun h => hs0 (unop_injective h)) fun a ha => ?_
    have ha' : s * op a ≠ 0 := fun h => ha (congrArg unop h)
    obtain ⟨c, hc⟩ := MinInjKasch.eq_mul_mul_of_isAtom (MinInjKasch.minInjective_of_P_95 hpinj)
      hsAtom ha'
    refine ⟨c.unop, ?_⟩
    exact (by simpa [op_mul] using congrArg unop hc.symm)
  have hsSoc : op s.unop ∈ Ring.socle Rᵐᵒᵖ := by
    rw [op_unop]
    exact (TauCeti.le_socle hs) hsS
  obtain ⟨e, B, _, _, π, he, hc, hes, hπ, hproj⟩ := exists_local_projection hleft hdual hsLeft hsSoc
  let ε := op e
  have he' : IsIdempotentElem ε := congrArg op he.eq
  have hcentral (a : Rᵐᵒᵖ) : ε * a = a * ε :=
    unop_injective (Semigroup.mem_center_iff.mp hc a.unop)
  let A : Ideal Rᵐᵒᵖ := T ⊓ Ideal.span {ε}
  have hA (t : T) : (t : Rᵐᵒᵖ) * ε ∈ A :=
    ⟨hcentral t.val ▸ T.mul_mem_left ε t.property,
      Ideal.mem_span_singleton'.mpr ⟨t.val, rfl⟩⟩
  have hf (t : T) : f ⟨t.val * ε, (hA t).1⟩ = f t := by
    have hsε : s * ε = s := unop_injective hes
    have hmem : f t ∈ S := LinearMap.mem_range_self f t
    rw [← hsSpan] at hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    have hfixed : ε * f t = f t := by rw [hcentral, ← hr, mul_assoc, hsε]
    rw [show (⟨t.val * ε, (hA t).1⟩ : T) = ε • t from Subtype.ext (hcentral _).symm,
      map_smul, smul_eq_mul, hfixed]
  obtain ⟨t, ht⟩ := hsS
  let x : Rᵐᵒᵖ := t.val * ε
  have hx : x ∈ A := hA t
  have hfx : f ⟨x, hx.1⟩ = s := (hf t).trans ht
  let K : Ideal Rᵐᵒᵖ := f.ker.map T.subtype ⊓ Ideal.span {ε}
  have hKs : K ≤ Ideal.span {x} := by
    refine (comparable_of_supported hd π hπ hproj (I := K) (J := Ideal.span {x})
      (fun z hz => (TauCeti.mem_span_singleton_iff_mul_eq_self he').mp hz.2)
      (fun z hz => (TauCeti.mem_span_singleton_iff_mul_eq_self he').mp
        ((Ideal.span_singleton_le_iff_mem _).mpr hx.2 hz))).resolve_right fun h => ?_
    obtain ⟨u, hu, hueq⟩ := (h (Ideal.mem_span_singleton_self x)).1
    have heu : u = (⟨x, hx.1⟩ : T) := Subtype.ext hueq
    exact hs0 (hfx ▸ heu ▸ (show f u = 0 from hu))
  have hAx : A ≤ Ideal.span {x} := by
    intro a ha
    have hmem : f ⟨a, ha.1⟩ ∈ S := LinearMap.mem_range_self f _
    rw [← hsSpan] at hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    have hk : a - r * x ∈ K := by
      refine ⟨⟨(⟨a, ha.1⟩ : T) - r • (⟨x, hx.1⟩ : T), ?_, rfl⟩,
        (Ideal.span {ε}).sub_mem ha.2 ((Ideal.span {ε}).mul_mem_left r hx.2)⟩
      change f (⟨a, ha.1⟩ - r • (⟨x, hx.1⟩ : T)) = 0
      rw [map_sub, map_smul, hfx, smul_eq_mul, hr, sub_self]
    have hm := (Ideal.span {x} : Ideal Rᵐᵒᵖ).add_mem (hKs hk)
      (Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self x))
    rwa [sub_add_cancel] at hm
  let q := f.comp (Submodule.inclusion ((Ideal.span_singleton_le_iff_mem T).mpr hx.1))
  obtain ⟨g, hg⟩ := hpinj x q
  exact ⟨g.comp (LinearMap.mulRight Rᵐᵒᵖ ε), fun y hy => by
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, hg _ (hAx (hA ⟨y, hy⟩))]
    exact hf ⟨y, hy⟩⟩

/-- The opposite-ring version. -/
theorem T_101815_left : P_91.right R ∧ P_104.left R → P_107.left R := by
  rintro ⟨hdual, hd⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_101815 (R := Rᵐᵒᵖ) ⟨hdual, (RingProperty.left_iff_right_op R).mp hd⟩)

end DartLean
