module

public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.Injectivity.IkedaDuality

@[expose] public section

universe u

namespace DartLean

/-! # `T_100981` — left principal ideal ring ∧ right P-injective ⟹ left dual

**Proof.**
1. (Nicholson–Yousif, *Principally injective rings*, J. Algebra 174 (1995), Lemma 1.1.)  Right
   P-injectivity gives `l(r(a)) = Ra` for every `a`: if `r(a) ⊆ r(b)` then `ar ↦ br` is a
   well-defined right `R`-linear map `aR → R`, hence left multiplication by some `c`, and
   `b = ca`.  (`exists_eq_mul_of_rightAnn_le`.)
2. Every left ideal is `L = Ra`, and `r(L) = r(a)`, so `l(r(L)) = l(r(a)) = Ra = L`.

The PIR hypothesis is only used to make every left ideal principal; conversely a left dual ring is
always right P-injective (step 1 read backwards), so under `P_66.left` the two are equivalent.
-/

variable {R : Type u} [Ring R]

/-- **T_100981** (matching `T_100981/LOG.yaml`, side codes `2:66 ∧ 3:95 ⟹ 2:91`): *a left principal
ideal ring that is right P-injective is left dual.* -/
@[dart_ring_theorem]
theorem T_100981 : P_66.left R ∧ P_95.right R → P_91.left R := by
  rintro ⟨h66, h95⟩ B
  change IsPrincipalIdealRing R at h66
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal B).principal
  have haB : a ∈ B := ha ▸ Submodule.mem_span_singleton_self a
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := exists_eq_mul_of_rightAnn_le h95 (a := a) (b := x) fun y hy =>
      hx y fun b hb => by
        rw [ha] at hb
        obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hb
        rw [mul_assoc, hy, mul_zero]
    exact B.mul_mem_left c haB
  · intro hx y hy
    exact hy x hx

/-- **T_100981, mirror** (`3:66 ∧ 2:95 ⟹ 3:91`). -/
theorem T_100981_mirror : P_66.right R ∧ P_95.left R → P_91.right R := fun ⟨h66, h95⟩ =>
  T_100981 (R := Rᵐᵒᵖ) ⟨h66, RingProperty.right_op_of_left R h95⟩

end DartLean
