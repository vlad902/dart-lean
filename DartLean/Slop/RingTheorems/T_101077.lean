module

public import DartLean.Slop.Distributive.DistributiveCrossNoetherian
public import DartLean.Slop.FPF.FPFNoetherianSemiprime
public import DartLean.Slop.RingProperties.P_84.Meta
public import DartLean.Slop.RingProperties.P_104.Meta
public import DartLean.RingProperties.P_8.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101077` — left Noetherian ∧ right distributive ⟹ right duo ∧ right Noetherian

The row asked for only `3:64`; right duo is a strengthening (with `2:64` it gives `3:64`).

**Proof.**  A. A. Tuganbaev, *Semidistributive Modules and Rings*, Kluwer 1998, Theorem 9.18(1):
a right distributive left Noetherian ring is a finite direct product of Artinian right uniserial
rings and right distributive left Noetherian domains.  Here:
1. Idempotents of a right distributive ring are central (Tuganbaev 5.14(1)), and a left Noetherian
   ring is a finite product of indecomposable rings (`FPFNoetherianSemiprime.exists_blocks_le`);
   each factor is right distributive and left Noetherian.
2. A domain factor is invariant (`DistributiveCrossNoeth.exists_mul_eq_mul_of_domain` on `Rᵐᵒᵖ`:
   localize at every maximal right ideal, show each localization is an
   invariant DVR, glue), so right duo and right Noetherian.
3. A non-domain factor is local with nilpotent Jacobson radical (the non-domain branch of the
   proof of Tuganbaev 9.18(1), `DistributiveCrossNoeth.local_of_not_isDomain`): the prime
   radical `N` is completely prime, `N = y N` for `y ∉ N`, and the left Noetherian condition on
   `N / N²` makes every `y ∉ N` a unit.  Hence right uniserial with every right ideal a power of
   `J`, so right duo and right principal.
4. Right duo and right Noetherian pass to finite products.

The domain case `T_101077_domain` also gives more: a right distributive left Noetherian domain is
invariant, Noetherian on both sides and distributive on both sides.  This answers Tuganbaev 1998,
Exercises 9.63(1) (yes, in the strong form "invariant").
-/

namespace T101077

open MulOpposite DistributiveCrossNoeth FPFNoetherianSemiprime

variable {R : Type u} [Ring R]

/-- The decomposition step, left-handed for the conclusion on `Rᵐᵒᵖ`. -/
theorem P_84_right_and_P_64_right (hd : P_104.right R) (hN : P_64.left R) :
    P_84.right R ∧ P_64.right R := by
  classical
  have : IsNoetherianRing R := hN
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton Rᵐᵒᵖ := unop_injective.subsingleton
    refine ⟨fun I => ⟨fun {a} b ha => by rwa [Subsingleton.elim (a * b) a]⟩, ?_⟩
    exact ⟨fun I => ⟨{0}, by
      apply Subsingleton.elim (α := Submodule Rᵐᵒᵖ Rᵐᵒᵖ)⟩⟩
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_blocks_le (1 : R) IsIdempotentElem.one Set.one_mem_center
  have hco : CompleteOrthogonalIdempotents (fun i : s => (i : R)) :=
    { idem := fun i => (hs1 i i.property).1.1
      ortho := fun i j hij => hs2 i i.property j j.property (fun h => hij (Subtype.ext h))
      complete := by rw [Finset.sum_coe_sort s (fun x => x)]; exact hs3 }
  have hne : Nonempty s := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => h.false ⟨x, hx⟩
    rw [hs, Finset.sum_empty] at hs3
    exact zero_ne_one hs3
  let Φ := hco.ringEquivOfIsMulCentral (fun i => (hs1 i i.property).1.2.1)
  let E : Rᵐᵒᵖ ≃+* ∀ i : s, ((hco.idem i).Corner)ᵐᵒᵖ :=
    (RingEquiv.op Φ).trans (RingEquiv.piMulOpposite _)
  have hfac : ∀ i : s, IsNoetherianRing ((hco.idem i).Corner)ᵐᵒᵖ ∧
      P_84.left ((hco.idem i).Corner)ᵐᵒᵖ := fun i => by
    have hb := (hs1 i i.property).1
    have he := hco.idem i
    have h38 : P_38 (hco.idem i).Corner := P_38_corner (hco.idem i) hb.2.1 hb.2.2.2
    have : Nontrivial (hco.idem i).Corner :=
      ⟨⟨1, 0, fun h => hb.2.2.1 (congrArg Subtype.val h)⟩⟩
    have hdT : P_104.right (hco.idem i).Corner :=
      P_104.well_defined (opCornerEquiv' he (DartLean.RingRelationMeta.idemOp he)).symm (MP_7_P_104 (DartLean.RingRelationMeta.idemOp he) hd)
    have hNT : IsNoetherianRing (hco.idem i).Corner := MP_7_P_64 (hco.idem i) hN
    have hNT' : IsNoetherianRing ((hco.idem i).Corner)ᵐᵒᵖᵐᵒᵖ :=
      isNoetherianRing_of_ringEquiv _ (RingEquiv.opOp _)
    exact isNoetherianRing_and_P_84_left hdT hNT' (P_38.symmetric h38)
  refine ⟨P_84.well_defined E.symm (MP_5_P_84 _ fun i => (hfac i).2),
    P_64.well_defined E.symm (MP_5_P_64 _ fun i => (hfac i).1)⟩

end T101077

open T101077 MulOpposite

variable {R : Type u} [Ring R]

/-- **T_101077**: *right distributive ∧ left Noetherian ⟹ right duo ∧ right Noetherian.* -/
@[dart_ring_theorem]
theorem T_101077 : P_104.right R ∧ P_64.left R → P_84.right R ∧ P_64.right R :=
  fun ⟨hd, hN⟩ => P_84_right_and_P_64_right hd hN

/-- The mirror of `T_101077` (DaRT applies it, since the LOG row has `symmetric: false`). -/
theorem T_101077_mirror : P_104.left R ∧ P_64.right R → P_84.left R ∧ P_64.left R :=
  fun ⟨hd, hN⟩ => by
    obtain ⟨h1, h2⟩ := T_101077 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op R).mp hd, hN⟩
    exact ⟨(RingProperty.left_iff_right_op R).mpr h1, (RingProperty.left_iff_right_op R).mpr h2⟩

/-- **Domain case of T_101077** (answers Tuganbaev 1998, Exercises 9.63(1)): a right
distributive left Noetherian domain is invariant (duo on both sides), Noetherian on both sides and
distributive on both sides. -/
theorem T_101077_domain :
    P_104.right R ∧ P_64.left R ∧ P_8 R →
      (P_84.left R ∧ P_84.right R) ∧ P_64.right R ∧ P_104.left R := by
  rintro ⟨hd, hN, h8⟩
  have : IsDomain R := h8
  have hNop : IsNoetherianRing Rᵐᵒᵖᵐᵒᵖ := by
    have : IsNoetherianRing R := hN
    exact isNoetherianRing_of_ringEquiv _ (RingEquiv.opOp R)
  -- `D = Rᵐᵒᵖ` is a left distributive right Noetherian domain
  have h84r : P_84.right R := fun I => ⟨fun {a} b ha => by
    obtain ⟨x, hx⟩ := DistributiveCrossNoeth.exists_mul_eq_mul_of_domain hd hNop a b
    rw [hx]; exact I.mul_mem_left x ha⟩
  have h84l : P_84.left R := fun I => ⟨fun {a} b ha => by
    obtain ⟨y, hy⟩ := DistributiveCrossNoeth.exists_mul_eq_mul_of_domain' hd hNop (op a) (op b)
    have : a * b = unop y * a := by simpa using congrArg unop hy
    rw [this]; exact I.mul_mem_left _ ha⟩
  exact ⟨⟨h84l, h84r⟩, DistributiveCrossNoeth.isNoetherianRing_of_domain hd hNop,
    DistributiveQuasiDuo.P_104_left_of_P_84_left_of_P_104_right h84l hd⟩

end DartLean
