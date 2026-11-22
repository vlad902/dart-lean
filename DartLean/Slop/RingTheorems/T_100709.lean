module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

universe u

namespace DartLean

open MulOpposite

/-! # `T_100709` — local ∧ left P-injective ∧ nonzero left socle ⟹ right uniform

**Proof.**  This project's own argument.  Sides: left P-injective (`P_95.left`) is, elementwise, `r(l(a)) ⊆ aR` (`P_95_iff`);
nonzero left socle is `soc(_R R) ≠ 0`; right uniform (`P_105.right`) says any two nonzero right
ideals meet.

Pick `0 ≠ z ∈ soc(_R R)`.  Then `J z = 0` (`jacobson_mul_socle_eq_zero`).  For any `x ≠ 0`,
`l(x) ⊆ J` because `R` is local (a unit `u` with `u x = 0` forces `x = 0`), so
`z ∈ r(J) ⊆ r(l(x)) = xR`.  Hence `0 ≠ z` lies in **every** nonzero principal right ideal, and in
particular any two nonzero right ideals meet.

The one-ideal version above shows more than the two-ideal intersection argument
(`l(x) + l(y) ⊆ J`, `r(l(x) + l(y)) = xR ∩ yR`): the nonzero left socle lies in every nonzero
right ideal.

**Statement vs. entry (strengthened).**  The conclusion is strengthened to *right uniform ∧ right
finitely cogenerated* (`3:105 ∧ 3:103`): a family of right ideals with zero intersection must
contain the zero ideal, since `z` lies in every nonzero member. -/

variable {R : Type u} [Ring R]

/-- In a local left P-injective ring, every element of the left socle is a right multiple of
every nonzero element. -/
theorem exists_eq_mul_of_mem_socle [IsLocalRing R] (h95 : P_95.left R) {x z : R} (hx : x ≠ 0)
    (hz : z ∈ Ring.socle R) : ∃ c : R, z = x * c := by
  refine (P_95_iff R).mp h95 x z fun r hr => ?_
  have hrJ : r ∈ Ring.jacobson R := by
    by_contra hJ
    obtain ⟨u, rfl⟩ := isUnit_iff_notMem_jacobson_of_isLocalRing.mpr hJ
    exact hx (by simpa using congrArg (fun t => (↑u⁻¹ : R) * t) hr)
  exact jacobson_mul_socle_eq_zero hrJ hz

/-- In a local left P-injective ring, a nonzero left-socle element `z` gives `op z ∈ K` for every
nonzero left ideal `K` of `Rᵐᵒᵖ` (i.e. `z` lies in every nonzero right ideal of `R`). -/
theorem op_mem_of_mem_socle [IsLocalRing R] (h95 : P_95.left R) {z : R} (hzS : z ∈ Ring.socle R)
    (K : Ideal Rᵐᵒᵖ) (hK : K ≠ ⊥) : op z ∈ K := by
  obtain ⟨a, haK, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨c, hc⟩ := exists_eq_mul_of_mem_socle h95 (x := a.unop)
    (fun h => ha0 (by simpa using congrArg op h)) hzS
  have : op z = op c * a := by rw [hc, op_mul, op_unop]
  rw [this]
  exact K.smul_mem (op c) haK

/-- **T_100709** (matching `T_100709/LOG.yaml`, side codes `2:95 ∧ 0:23 ∧ 2:100 ⟹ 3:105 ∧ 3:103`):
*local ∧ left principally injective ∧ nonzero left socle ⟹ right uniform ∧ right finitely
cogenerated.* -/
@[dart_ring_theorem]
theorem T_100709 : P_95.left R ∧ P_23 R ∧ P_100.left R → P_105.right R ∧ P_103.right R := by
  rintro ⟨h95, hloc, h100⟩
  have : IsLocalRing R := hloc
  obtain ⟨z, hzS, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h100
  have hz0' : op z ≠ 0 := fun h => hz0 (op_injective h)
  refine ⟨⟨inferInstance, fun I J hI hJ hIJ => ?_⟩, fun ι N hN => ?_⟩
  · have hmem : op z ∈ I ⊓ J :=
      ⟨op_mem_of_mem_socle h95 hzS I hI, op_mem_of_mem_socle h95 hzS J hJ⟩
    rw [hIJ, Submodule.mem_bot] at hmem
    exact hz0' hmem
  · by_cases h : ∃ i, N i = ⊥
    · obtain ⟨i, hi⟩ := h
      exact ⟨{i}, by simp [hi]⟩
    · simp only [not_exists] at h
      have hmem : op z ∈ ⨅ i, N i :=
        Submodule.mem_iInf _ |>.mpr fun i => op_mem_of_mem_socle h95 hzS (N i) (h i)
      rw [hN, Submodule.mem_bot] at hmem
      exact absurd hmem hz0'

/-- **T_100709, mirror** (`3:95 ∧ 0:23 ∧ 3:100 ⟹ 2:105 ∧ 2:103`), the row the engine derives from
`symmetric: false`. -/
theorem T_100709_right : P_95.right R ∧ P_23 R ∧ P_100.right R → P_105.left R ∧ P_103.left R := by
  rintro ⟨h95, hloc, h100⟩
  obtain ⟨h105, h103⟩ := T_100709 (R := Rᵐᵒᵖ) ⟨h95, P_23.symmetric hloc, h100⟩
  exact ⟨(RingProperty.left_iff_right_op R).2 h105, (RingProperty.left_iff_right_op R).2 h103⟩

end DartLean
