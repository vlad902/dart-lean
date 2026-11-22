module

public import DartLean.Slop.NewMetaProperties.ProdHelpers
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Products.PiSpectrumOpenEmbedding
public import DartLean.Slop.Socle.SemiArtinianSquareZero
public import Mathlib.Algebra.Torsor.Defs

@[expose] public section

universe u

namespace DartLean

/-! # Product facts outside the `MP_100001`–`MP_100003` pattern

Companions to the `MP_10000k_P_n` facts:
- `P_142_prod_left`: `A` J-0 and `B` commutative give `A × B` J-0 (`MP_100002 P_142` itself fails,
  since J-0 forces commutativity);
- `prod_P_98_P_100`: `A` with simple socle and `B` with zero socle give `A × B` simple socle
  (`soc (A × B) = soc A × soc B`), on either side;
- `prod_P_100_not_P_98`: two nonzero socles give `A × B` a non-simple socle, on either side;
- `prod_op_P_163`: `A × Aᵐᵒᵖ` is involutive, `(a, b) ↦ (b.unop, op a)`.
-/

open ProdRing

/-- **J-0 with one commutative cofactor**: if `A` is J-0 and `B` is commutative, `A × B` is J-0.
`Spec A` is the clopen piece `D((1, 0))` of `Spec (A × B)` and the stalks agree there. -/
theorem P_142_prod_left {A B : Type u} [Ring A] [Ring B] (hA : P_142.left A)
    (hB : IsMulCommutative B) : P_142.left (A × B) := by
  obtain ⟨hcA, U, hUopen, hUne, hUsub⟩ := hA
  let _ : CommRing A := IsMulCommutative.instCommRing
  let _ : CommRing B := IsMulCommutative.instCommRing
  refine ⟨inferInstance, ?_⟩
  have hidem : IsIdempotentElem ((1, 0) : A × B) := by
    simp [IsIdempotentElem]
  have hker : RingHom.ker (RingHom.fst A B) = Ideal.span {1 - ((1, 0) : A × B)} := by
    ext ⟨x, y⟩
    simp only [RingHom.mem_ker, RingHom.coe_fst, Ideal.mem_span_singleton']
    constructor
    · rintro rfl
      exact ⟨(0, y), by simp [Prod.ext_iff]⟩
    · rintro ⟨c, hc⟩
      have := congrArg Prod.fst hc
      simpa using this.symm
  have hemb := IdemSplit.isOpenEmbedding_comap_of_idempotent_ker (φ := RingHom.fst A B)
    Prod.fst_surjective hidem hker
  have hpre : PrimeSpectrum.comap (RingHom.fst A B) ⁻¹' regularLocus (A × B) = regularLocus A :=
    IdemSplit.primeLocus_comap_preimage (Q := fun A _ => IsRegularLocalRing A)
      (fun e hA => haveI := hA; IsRegularLocalRing.of_ringEquiv e) (RingHom.fst A B) Prod.fst_surjective
      hidem hker
  refine ⟨PrimeSpectrum.comap (RingHom.fst A B) '' U, hemb.isOpenMap _ hUopen, hUne.image _, ?_⟩
  rw [← hpre] at hUsub
  exact (Set.image_mono hUsub).trans (Set.image_preimage_subset _ _)

/-- **Simple socle × zero socle has simple socle** (left socle; `.right` below). -/
theorem prod_P_98_P_100 {A B : Type u} [Ring A] [Ring B] (hA : P_98.left A)
    (hB : ¬ P_100.left B) : P_98.left (A × B) := by
  change IsSimpleModule A (Ring.socle A) at hA
  change ¬ Ring.socle B ≠ ⊥ at hB
  change IsSimpleModule (A × B) (Ring.socle (A × B))
  rw [not_not] at hB
  rw [isSimpleModule_iff_isAtom] at hA ⊢
  rw [ProdRing.socle_prod, hB, ← Ideal.idealProdEquiv_symm_apply,
    Ideal.idealProdEquiv.symm.isAtom_iff]
  refine ⟨fun h => hA.1 (congrArg Prod.fst h), fun q hq => ?_⟩
  have h2 : q.2 = ⊥ := le_bot_iff.mp hq.le.2
  have h1 : q.1 < Ring.socle A :=
    lt_of_le_of_ne hq.le.1 fun h => hq.ne (Prod.ext h h2)
  exact Prod.ext (hA.2 _ h1) h2

/-- The right-socle form of `prod_P_98_P_100`, via `(A × B)ᵐᵒᵖ ≃+* Aᵐᵒᵖ × Bᵐᵒᵖ`. -/
theorem prod_P_98_P_100.right {A B : Type u} [Ring A] [Ring B] (hA : P_98.right A)
    (hB : ¬ P_100.right B) : P_98.right (A × B) :=
  P_98.well_defined (SemiArtinianSqZero.prodOpEquiv A B).symm (prod_P_98_P_100 hA hB)

/-- **`A × Aᵐᵒᵖ` is involutive**: `(a, b) ↦ (b.unop, op a)` is an involutive anti-automorphism. -/
theorem prod_op_P_163 (A : Type u) [Ring A] : P_163 (A × Aᵐᵒᵖ) := by
  refine ⟨{ star := fun x => (MulOpposite.unop x.2, MulOpposite.op x.1)
            star_involutive := fun x => by simp
            star_mul := fun x y => by
              ext
              · simp
              · simp
            star_add := fun x y => by
              ext
              · simp
              · simp }⟩

/-- **Two nonzero socles give a non-simple socle** (left socle; `.right` below):
`soc (A × B) = soc A × soc B` strictly contains the nonzero left ideal `soc A × 0`. -/
theorem prod_P_100_not_P_98 {A B : Type u} [Ring A] [Ring B] (hA : P_100.left A)
    (hB : P_100.left B) : ¬ P_98.left (A × B) := by
  change Ring.socle A ≠ ⊥ at hA
  change Ring.socle B ≠ ⊥ at hB
  change ¬ IsSimpleModule (A × B) (Ring.socle (A × B))
  rw [isSimpleModule_iff_isAtom, ProdRing.socle_prod, ← Ideal.idealProdEquiv_symm_apply,
    Ideal.idealProdEquiv.symm.isAtom_iff]
  intro h
  have hlt : ((Ring.socle A, ⊥) : Ideal A × Ideal B) < (Ring.socle A, Ring.socle B) :=
    lt_of_le_of_ne ⟨le_rfl, bot_le⟩ fun e => hB (congrArg Prod.snd e).symm
  exact hA (congrArg Prod.fst (h.2 _ hlt))

/-- The right-socle form of `prod_P_100_not_P_98`. -/
theorem prod_P_100_not_P_98.right {A B : Type u} [Ring A] [Ring B] (hA : P_100.right A)
    (hB : P_100.right B) : ¬ P_98.right (A × B) := fun h =>
  prod_P_100_not_P_98 hA hB (P_98.well_defined (SemiArtinianSqZero.prodOpEquiv A B) h)

end DartLean
