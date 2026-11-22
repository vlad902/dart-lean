module

public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.Rings.R_148.P_22
public import DartLean.Slop.Rings.R_148.NilpotentKernels
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

namespace DartLean

namespace R_148

/-- The nilpotents of `R_148`, as a (left) ideal: the intersection of the two ring-hom kernels of
`R_148.isNilpotent_iff`. -/
noncomputable def nilKer : Ideal (SkewPolynomial R_158) :=
  RingHom.ker aug ⊓ RingHom.ker (DartLean.SkewPolynomial.constantCoeffHom (R := R_158))

theorem isNilpotent_of_mem_nilKer {x : SkewPolynomial R_158} (hx : x ∈ nilKer) :
    IsNilpotent x :=
  isNilpotent_iff.mpr ⟨hx.1, hx.2⟩

end R_148

/-- **`RING_000148` is left quasi-duo** (`PROP_000096`, `has:2`): the commutators `x r - r x` lie
in `ker aug ⊓ ker constantCoeffHom`, a nil ideal, hence inside every maximal left ideal. -/
@[dart_ring_property]
theorem P_96_left_R_148 : P_96.left R_148 := by
  change ∀ I : Ideal (SkewPolynomial R_158), I.IsMaximal → ∀ x ∈ I, ∀ r, x * r ∈ I
  intro I hI x hx r
  have hJ : Ring.jacobson (SkewPolynomial R_158) ≤ I := Ring.jacobson_le_of_isMaximal I
  have hle : R_148.nilKer ≤ Ring.jacobson (SkewPolynomial R_158) :=
    DartLean.CenterTopRegular.le_jacobson_of_forall_isNilpotent fun _ hz => R_148.isNilpotent_of_mem_nilKer hz
  have hc : x * r - r * x ∈ R_148.nilKer := by
    refine ⟨RingHom.mem_ker.mpr ?_, RingHom.mem_ker.mpr ?_⟩
    · rw [map_sub, map_mul, map_mul, R_148.skewPolynomial_rat_comm (R_148.aug x), sub_self]
    · rw [map_sub, map_mul, map_mul, mul_comm, sub_self]
  have : x * r = r * x + (x * r - r * x) := by abel
  rw [this]
  exact I.add_mem (I.mul_mem_left r hx) (hJ (hle hc))

end DartLean
