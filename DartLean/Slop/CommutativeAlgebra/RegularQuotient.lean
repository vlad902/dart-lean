module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

open IsLocalRing

/-! # Embedding dimension of a quotient by a finitely generated ideal

`spanFinrank_maximalIdeal_le_quotient_add_ncard`: if `I = span s` with `s` finite and `R ⧸ I`
nontrivial, then the embedding dimension of `R` is at most that of `R ⧸ I` plus `s.ncard`.
-/

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- **Embedding dimension of a quotient.**  If `I = span s` with `s` finite and `R ⧸ I` is
nontrivial, then adjoining `s` to lifts of a minimal generating set of `maximalIdeal (R ⧸ I)`
generates `maximalIdeal R`, so `embdim R ≤ embdim (R ⧸ I) + #s`. -/
theorem spanFinrank_maximalIdeal_le_quotient_add_ncard {s : Set R} (hs : s.Finite)
    [Nontrivial (R ⧸ Ideal.span s)] [IsNoetherianRing (R ⧸ Ideal.span s)] :
    letI : IsLocalRing (R ⧸ Ideal.span s) :=
      IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    (maximalIdeal R).spanFinrank ≤
      (maximalIdeal (R ⧸ Ideal.span s)).spanFinrank + s.ncard := by
  classical
  have lochom : IsLocalHom (Ideal.Quotient.mk (Ideal.span s)) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  let _ : IsLocalRing (R ⧸ Ideal.span s) :=
    IsLocalRing.of_surjective _ Ideal.Quotient.mk_surjective
  have fin : (maximalIdeal (R ⧸ Ideal.span s)).generators.Finite :=
    (IsNoetherian.noetherian _).finite_generators
  set U : Set R := Quotient.out '' (maximalIdeal (R ⧸ Ideal.span s)).generators with hU
  have hUfin : U.Finite := fin.image _
  have span : Ideal.span (s ∪ U) = maximalIdeal R := by
    rw [Ideal.span_union, ← Ideal.mk_ker (I := Ideal.span s), sup_comm,
      ← Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.map_span]
    have himg : Ideal.span (⇑(Ideal.Quotient.mk (Ideal.span s)) '' U) =
        Submodule.span _ (maximalIdeal (R ⧸ Ideal.span s)).generators := by
      simp [hU, ← Set.image_comp]
    rw [himg, Submodule.span_generators, IsLocalRing.maximalIdeal_comap]
  calc (maximalIdeal R).spanFinrank
      ≤ (s ∪ U).ncard := by
        rw [← span]
        exact Submodule.spanFinrank_span_le_ncard_of_finite (hs.union hUfin)
    _ ≤ s.ncard + U.ncard := Set.ncard_union_le _ _
    _ ≤ (maximalIdeal (R ⧸ Ideal.span s)).spanFinrank + s.ncard := by
        rw [add_comm]
        gcongr
        exact (Set.ncard_image_le fin).trans
          (le_of_eq (IsNoetherian.noetherian _).generators_ncard)

omit [IsNoetherianRing R] in
/-- The version of `spanFinrank_maximalIdeal_le_quotient_add_ncard` for an ideal presented as
`Ideal.span s`; stated separately so that it can be used without a `rw` that would break the
`IsLocalRing (R ⧸ I)` instance in the statement. -/
theorem spanFinrank_maximalIdeal_le_quotient_add_ncard_of_span {I : Ideal R} {s : Set R}
    (hs : s.Finite) (hspan : Ideal.span s = I)
    [Nontrivial (R ⧸ I)] [IsNoetherianRing (R ⧸ I)] :
    letI : IsLocalRing (R ⧸ I) :=
      IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    (maximalIdeal R).spanFinrank ≤ (maximalIdeal (R ⧸ I)).spanFinrank + s.ncard := by
  subst hspan
  exact spanFinrank_maximalIdeal_le_quotient_add_ncard hs

open scoped Pointwise in
/-- `f • ⊤ = (f)` as submodules of `R`. -/
theorem smul_top_eq_span_singleton {S : Type u} [CommRing S] (f : S) :
    f • (⊤ : Submodule S S) = (Ideal.span {f} : Ideal S) := by
  ext x
  simp [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton, eq_comm, mul_comm,
    dvd_iff_exists_eq_mul_left]

end DartLean
