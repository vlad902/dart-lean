module

public import DartLean.Slop.Regular.EndVonNeumannRegular
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.Rings.R_15.Def
public import DartLean.Slop.Socle.MarkovMaxPI
public import DartLean.Slop.Rings.R_58.P_148
public import DartLean.RingProperties.P_52.Def
public import DartLean.Slop.Regular.CleanContinuous
public import DartLean.Slop.Rings.R_15.SelfInjective

@[expose] public section

/-! # `R_15`: ring-property facts

Proofs of `P_m` facts about `R_15` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000014` (von Neumann regular) for `RING_000015`**, the full linear ring
`End_ℚ(ℚ^{(ℕ)})`.  DART records `has_on_left = true` for this symmetric property.

This is the classical example: for any `f`, factor `f = j ∘ q` through `V / ker f`, split both
halves (every vector space is projective and every injection of vector spaces splits) and
recombine — see `EndVNR.isVonNeumannRegular_moduleEnd`.  Nothing about `ℕ` or countability is
used. -/
@[dart_ring_property]
theorem P_14_R_15 : P_14 R_15 :=
  EndVNR.isVonNeumannRegular_moduleEnd (K := ℚ) (V := ℕ →₀ ℚ)

end

section

/-! ### `PROP_000052` (clean) for `RING_000015`

`R_15 = End_ℚ(ℚ^{(ℕ)})` is **clean**.  DART records no `RING_000015 × PROP_000052` relation, but
it does record the relation for `RING_000058 = R_15/S` with the reason "homomorphic image of a
clean ring", so this is the fact that reason rests on.

The route is *not* "unit regular ⟹ clean": `R_15` is **not** unit regular (it is not even
Dedekind finite).  Instead:

1. `R_15` is **right self-injective** — `EndSelfInjective.module_injective_op_moduleEnd`, proved
   by Baer's criterion in `R_15ᵐᵒᵖ` using the splitting `V ≅ V ⊕ V` of `DartLean.R15Split`.
   (`R_15` is *not* left self-injective; see that file's module docstring.)
2. Hence `R_15ᵐᵒᵖ` is left CS (`InjectiveHull.isCSRing_of_injective`).
3. `R_15ᵐᵒᵖ` is von Neumann regular (`P_14` is symmetric).
4. Camillo–Khurana–Lam–Nicholson–Zhou, *Continuous modules are clean*, J. Algebra **304** (2006)
   94–111, Theorem 3.7 at `M = _R R`: a von Neumann regular left CS ring is clean
   (`CleanContinuous.isClean_of_isVonNeumannRegular_of_isCSRing`).  So `R_15ᵐᵒᵖ` is clean.
5. Cleanness is left-right symmetric (`P_52` is a `SymmetricRingProperty`), so `R_15` is clean.

Step 4 contains the Nicholson–Varadarajan theorem (*Countable linear transformations are clean*,
Proc. Amer. Math. Soc. **126** (1998) 61–64) as the special case at hand. -/

/-- `R_15ᵐᵒᵖ` is left CS. -/
theorem R_15_isCSRing_op : IsCSRing R_15ᵐᵒᵖ :=
  isCSRing_of_injective R_15_module_injective_op

/-- **`PROP_000052` (clean) for `RING_000015`.** -/
@[dart_ring_property]
theorem P_52_R_15 : P_52 R_15 := by
  rw [SymmetricRingProperty.symmetric_iff' R_15 P_52]
  exact CleanContinuous.isClean_of_isVonNeumannRegular_of_isCSRing
    ((SymmetricRingProperty.symmetric_iff' R_15 P_14).mp P_14_R_15) R_15_isCSRing_op

end

section

/-! ### `R_15` is neither a left nor a right max ring (`PROP_000148`)

Max rings pass to surjective images (`MarkovMaxPI.P_148_left_of_surjective`), and `R_15 ↠ R_58`,
which is not max on either side (`not_P_148_left_R_58`). -/

/-- **`R_15` is not a left max ring.** -/
@[dart_ring_property]
theorem not_P_148_left_R_15 : ¬ P_148.left R_15 := fun h =>
  not_P_148_left_R_58 (MarkovMaxPI.P_148_left_of_surjective R_58.mk R_58.mk_surjective h)

/-- **`R_15` is not a right max ring.** -/
@[dart_ring_property]
theorem not_P_148_right_R_15 : ¬ P_148.right R_15 := fun h =>
  not_P_148_right_R_58 (MarkovMaxPI.P_148_right_of_surjective R_58.mk R_58.mk_surjective h)

end

end DartLean
