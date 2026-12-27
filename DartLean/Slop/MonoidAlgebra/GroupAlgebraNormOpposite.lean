module

public import DartLean.Slop.MonoidAlgebra.GroupAlgebraNorm
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraOpposite

@[expose] public section

namespace DartLean

/-! # The norm element and the opposite of a group algebra

The antipode `g ↦ g⁻¹` fixes the norm element `N = ∑_{g ∈ G} g` (it merely reindexes the sum),
so the isomorphism `k[G] ≃+* k[G]ᵐᵒᵖ` of `GroupAlgebraOpposite.lean` carries `N` to `op N`.
Combined with `socle_map`, this transports any computation of the **left** socle of a finite
group algebra to its **right** socle, which is how DART's `SUBSET_000007` (right socle) rows for
group rings are settled without redoing the argument on the other side. -/

namespace GroupAlgebraNorm

variable (k G : Type*) [CommRing k] [Group G] [Fintype G]

/-- **The antipode fixes the norm element**: `star N = N`, since `g ↦ g⁻¹` permutes `G`. -/
theorem star_normElt :
    letI := GroupAlgebraStar.starRing k G
    star (normElt k G) = normElt k G := by
  let := GroupAlgebraStar.starRing k G
  change MonoidAlgebraStar.rev (θ := GroupAlgebraStar.invOp G) (normElt k G) = normElt k G
  rw [MonoidAlgebraStar.rev, normElt, map_sum, Finset.unop_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  have hof : (MonoidAlgebra.single g (1 : k)) = MonoidAlgebra.of k G g := rfl
  rw [hof, ← MonoidAlgebraStar.rev, MonoidAlgebraStar.rev_of]
  rfl

/-- The opposite-ring isomorphism sends `N` to `op N`. -/
theorem groupAlgebraOpRingEquiv_normElt :
    groupAlgebraOpRingEquiv k G (normElt k G) = MulOpposite.op (normElt k G) := by
  let := GroupAlgebraStar.starRing k G
  change MulOpposite.op (star (normElt k G)) = _
  rw [star_normElt]

/-- **Transport of a norm-element socle computation to the opposite ring.**  If the left socle of
`k[G]` is `k·N`, then the socle of `k[G]ᵐᵒᵖ` (DART's *right* socle) is `k·(op N)`. -/
theorem socle_op_eq_span_normElt
    (h : Ring.socle (MonoidAlgebra k G) = Ideal.span ({normElt k G} : Set (MonoidAlgebra k G))) :
    Ring.socle (MonoidAlgebra k G)ᵐᵒᵖ =
      Ideal.span ({MulOpposite.op (normElt k G)} : Set (MonoidAlgebra k G)ᵐᵒᵖ) := by
  rw [← socle_map (groupAlgebraOpRingEquiv k G), h, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun x => Ideal.span ({x} : Set (MonoidAlgebra k G)ᵐᵒᵖ))
    (show (groupAlgebraOpRingEquiv k G : MonoidAlgebra k G →+* (MonoidAlgebra k G)ᵐᵒᵖ)
      (normElt k G) = MulOpposite.op (normElt k G) from groupAlgebraOpRingEquiv_normElt k G)

end GroupAlgebraNorm

end DartLean
