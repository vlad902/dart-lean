module

public import DartLean.Slop.FPF.FPFSocleDefectHelpers
public import DartLean.Slop.RingProperties.P_79.Meta
public import DartLean.RingProperties.P_42.Def
public import DartLean.RingProperties.P_149.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100792` — countable ∧ right FPF ⟹ stably finite

**Proof** (own work; no published source found).  Left-handed, `x y = 1`, `e = 1 - y x`.

1. `FPFDefect.socle_mul_defect` (any cardinality): in a left FPF ring
   `soc(_R R) · e = 0`.  On the isotypic component `H` of a simple `U₀` with `U₀ e ≠ 0` and
   `N = H ∩ l(R e R)`, a layer `N < Ñ ≤ H` of minimal generation `μ` (infinite by `FPFDefect.mul_defect_mem`:
   Noetherian two-sided layers are killed by `e`) carries, by a Zorn/transfinite construction,
   a map `π : H → U₀` with `π (w R) ≠ 0` for `w ∈ Ñ ∖ N`; `K = C ∩ ker π` (`C` a complement of
   `N` in `Ñ`) is core-free, FPF makes `R ⧸ K` a generator, and `Ñ / N` becomes finitely
   generated, contradicting `FPFDefect.mul_defect_mem`.
2. `FPFDefect.mul_eq_one_comm_of_countable`: if `e ≠ 0`, by (1) every nonzero `z ∈ R e`
   avoids an essential left ideal `L_z`; for countable `R`, compressing along the isometries
   `z ↦ z xᵐ`, `r ↦ r yᵐ e` gives an essential `E'` with `core(E') · e = 0`, and the faithful
   cyclic test `R ⧸ E' ⊕ R ⧸ C` (`C` a complement of `l(R e R)`) makes `e` left singular —
   impossible for a nonzero idempotent.  So a countable left FPF ring is Dedekind finite.
3. `Mₙ(R)` is countable and left FPF (`MP_2_P_79`), hence Dedekind finite: `R` is stably finite.

Literature search (Faith–Page, *FPF Ring Theory*, LMS LN 88;
Page 1983; Herbera–Menal 1989) found no statement of this result.
-/

variable {R : Type u} [Ring R]

/-- Left-handed form: countable ∧ left FPF ⟹ stably finite. -/
theorem T_100792_left : P_79.left R ∧ P_149 R → P_42 R := by
  rintro ⟨hfpf, hc⟩
  have : Countable R := hc
  refine FPFDefect.isStablyFiniteRing_of_matrix fun n hn => ?_
  have : Countable (Matrix (Fin n) (Fin n) R) := inferInstanceAs (Countable (Fin n → Fin n → R))
  exact ⟨fun h => FPFDefect.mul_eq_one_comm_of_countable (MP_2_P_79 n hn hfpf) h⟩

/-- **T_100792** (matching `T_100792/LOG.yaml`, side codes `3:79 ∧ 0:149 ⟹ 0:42`): a countable
right FPF ring is stably finite. -/
@[dart_ring_theorem]
theorem T_100792 : P_79.right R ∧ P_149 R → P_42 R := fun ⟨h, hc⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_42).mpr
    (T_100792_left (R := Rᵐᵒᵖ) ⟨h, (SymmetricRingProperty.symmetric_iff R P_149).mp hc⟩)

end DartLean
