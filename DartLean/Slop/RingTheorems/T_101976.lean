module

public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.Injectivity.FIInjectiveDedekindFinite
public import DartLean.Slop.RingProperties.P_110.Def
import DartLean.Slop.RingProperties.P_7.Def
import DartLean.Slop.RingTheorems.T_460

@[expose] public section

namespace DartLean

/-! # Left FI-injective, right CS rings are Dedekind finite

The shift argument only requires that no nonzero principal
right ideal disjoint from a right ideal `I` be killed by all left
annihilators of `I`. Right CS gives a summand `eR` in which `I` is
essential. The principal ideal is disjoint from `eR`, so multiplication
by `1 - e`, which kills `I`, separates its generator from zero.
-/

variable {R : Type*} [Ring R]

private theorem eq_zero_of_cs_of_disjoint (hcs : IsCSRing R) (I : Ideal R) (x : R)
    (hdisj : Disjoint I (Ideal.span {x}))
    (hzero : ∀ c : R, (∀ z ∈ I, z * c = 0) → x * c = 0) : x = 0 := by
  obtain ⟨D, hD, hess⟩ := hcs I
  obtain ⟨e, he, rfl⟩ := (P7.isCompl_iff_eq_span D).mp hD
  have hxe : x * (1 - e) = 0 := hzero _ fun z hz => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hess.le hz)
    rw [mul_assoc, mul_sub, mul_one, he.eq, sub_self, mul_zero]
  rw [mul_sub, mul_one, sub_eq_zero] at hxe
  have hxD : x ∈ Ideal.span {e} := Ideal.mem_span_singleton'.mpr ⟨x, hxe.symm⟩
  have hdisj' : Disjoint (Ideal.span {e}) (Ideal.span {x}) :=
    disjoint_of_isEssentialIn hess
      ⟨le_rfl, fun _ hle hne => by rwa [inf_eq_right.mpr hle]⟩ hdisj
  simpa only [Submodule.mem_bot] using
    hdisj'.le_bot ⟨hxD, Ideal.mem_span_singleton_self x⟩

/-- **T_101976:** right CS and left FI-injectivity imply Dedekind finiteness. -/
@[dart_ring_theorem]
theorem T_101976 : P_110.right R ∧ P_108.left R → P_41 R :=
  fun ⟨hcs, hfi⟩ => FIInjDedekindFinite.isDedekindFiniteMonoid_of_separation hfi
    (eq_zero_of_cs_of_disjoint (isCSRing_of_P_110 hcs))

end DartLean
