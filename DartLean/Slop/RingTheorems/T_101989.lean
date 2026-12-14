module

public import DartLean.Slop.FPF.FPFHullFiniteType
public import DartLean.Slop.FPF.FPFHullMatrix

@[expose] public section

/-! # T_101989 — Finitely pseudo-Frobenius rings are stably finite

The endomorphism ring of an injective hull, modulo the essential-kernel ideal, has a full
abelian idempotent by the simultaneous-trace and column arguments. It is stably finite
by Morita equivalence with the corresponding strongly regular corner. Direct finiteness
then lifts to the endomorphism ring and gives direct finiteness of the hull, hence stable
finiteness of the original ring.
-/

namespace DartLean

open QuasiContIC

universe u

variable {R : Type u} [Ring R]

private theorem modDF_of_end {E : Type u} [AddCommGroup E] [Module R E]
    (hdf : IsDedekindFiniteMonoid (Module.End R E)) : ModDF R E := by
  rintro S ⟨C, hSC⟩ ⟨e⟩
  let f : Module.End R E := S.subtype ∘ₗ e.toLinearMap
  let g : Module.End R E := e.symm.toLinearMap ∘ₗ S.projectionOnto C hSC
  have hgf : g * f = 1 := by
    ext x
    change e.symm (S.projectionOnto C hSC (e x : E)) = x
    rw [Submodule.projectionOnto_apply_left, e.symm_apply_apply]
  have hfg := hdf.mul_eq_one_symm hgf
  rw [eq_top_iff]
  intro x _
  have hx : f (g x) = x := LinearMap.congr_fun hfg x
  rw [← hx]
  exact (e (g x)).property

/-- An injective hull of the left regular module of an FPF ring has directly finite
endomorphism ring. -/
theorem FPFHullInvariant.hull_dedekindFinite {E : Type u} [AddCommGroup E] [Module R E]
    {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι) (h79 : P_79.left R) :
    IsDedekindFiniteMonoid (Module.End R E) := by
  let A := Module.End R E
  let Δ := QCNonIBN.singularIdeal R E
  let Q := A ⧸ Δ
  let π : A →+* Q := Ideal.Quotient.mk Δ
  obtain ⟨e, he, hab, hfull⟩ := FPFHullTrace.exists_full_abelianIdem hι h79
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
    (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hι.injective_module)
  let : IsStablyFiniteRing Q := (P_42.symmetric_iff Q).mpr
    (FPFHullInvariant.isStablyFiniteRing_of_full_abelian hreg he hab hfull)
  refine ⟨fun {a b} hab => ?_⟩
  have hab' : π a * π b = 1 := by rw [← map_mul, hab, map_one]
  have hba' := mul_eq_one_comm.mp hab'
  apply eq_one_of_isIdempotentElem_of_sub_one_mem_jacobson
  · change (b * a) * (b * a) = b * a
    rw [mul_assoc, ← mul_assoc a, hab, one_mul]
  · rw [← InjectiveEndQuotient.singular_eq_jacobson hι.injective_module]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (b * a - 1) = 0
    rw [map_sub, map_mul, hba', map_one, sub_self]

/-- Left-handed formulation of stable finiteness of FPF rings. -/
theorem T_101989_left (h79 : P_79.left R) : P_42 R := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  exact InjectiveStablyFinite.isStablyFiniteRing_of_modDF hι
    (modDF_of_end (FPFHullInvariant.hull_dedekindFinite hι h79))

/-- A right FPF ring is stably finite. -/
@[dart_ring_theorem]
theorem T_101989 (h79 : P_79.right R) : P_42 R :=
  (P_42.symmetric_iff R).mpr (T_101989_left h79)

end DartLean
