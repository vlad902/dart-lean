module

public import DartLean.Slop.Rings.R_151.Def
public import DartLean.Slop.Rings.R_151.Ultra
public import DartLean.Slop.Dimension.NoCoverQuotient
public import DartLean.RingProperties.P_10.Def
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

@[expose] public section

/-! # `R_151`: ring-property facts

Proofs of `P_m` facts about `R_151` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_151 : P_1 R_151 := by
  dsimp [P_1]
  infer_instance

end

section

/-! ### `RING_000151` (`𝔸_ℚ`) is not catenary (`PROP_000131`, **lacks**)

`𝔸_ℚ` surjects onto the ultraproduct `∏_𝒰 ℤ_p` (`R_151.ψ`; here `𝒪_v = v.adicCompletionIntegers ℚ`,
a DVR, with a uniformizer `ϖ_v`), in whose spectrum the primes `Q_e` of `PiValCat` give `p < q` with
no saturated chain between them (`PiValCat.exists_noCover_ultra`, as for `R_105`).  The
obstruction pulls back along the surjection (`noCover_comap`). -/

open R_151 in
@[dart_ring_property]
theorem not_P_131_R_151 : ¬ P_131 R_151 := by
  rintro ⟨_, hcat⟩
  obtain ⟨p, q, hpq, h⟩ := PiValCat.exists_noCover_ultra (A := O) ϖ U ϖ_prime
    ϖ_finiteMultiplicity dvd_total tail_mem
  obtain ⟨hpq', h'⟩ := noCover_comap ψ ψ_surjective hpq h
  exact not_isCatenaryOrder_of_noCover hpq' h' hcat

end

open NumberField _root_.IsDedekindDomain in
/-- **`PROP_000010` (reduced) for `RING_000151`**. -/
@[dart_ring_property]
theorem P_10_R_151 : P_10 R_151 := by
  change IsReduced (InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ)
  have : IsReduced (InfiniteAdeleRing ℚ) := by
    constructor
    intro x hx
    funext v
    obtain ⟨n, hn⟩ := hx
    have h : (x ^ n) v = (0 : InfiniteAdeleRing ℚ) v := congrFun hn v
    rw [Pi.pow_apply, Pi.zero_apply] at h
    exact isNilpotent_iff_eq_zero.mp ⟨n, h⟩
  have : IsReduced (FiniteAdeleRing ℤ ℚ) := by
    constructor
    intro x hx
    apply DFunLike.coe_injective
    funext v
    have hnil :=
      hx.map (RestrictedProduct.evalRingHom (fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ) v)
    change IsNilpotent (x v) at hnil
    rw [isNilpotent_iff_eq_zero.mp hnil]
    rfl
  infer_instance

end DartLean
