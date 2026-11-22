module

public import DartLean.Slop.Rings.R_144.Properties
public import DartLean.Slop.Rings.R_145.Localization

/-! # `R_145` is a torch ring

Part of the `R_145` Bézout / torch ring / FGC / negative-maximal cells (`P_167`, `P_168`, `P_170`).
-/

@[expose] public section

noncomputable section

namespace DartLean

variable {prm : R_145.Param}


/-- The square-zero ideal `P = 0 ⋉ (Q/S_ℳ)` of `R_145`. -/
def P145 (prm : R_144.Param) : Ideal (R_145 prm) := TrivSqZeroExt.kerIdeal (R_144 prm) (Mod145 prm)

instance : Nontrivial (Mod145 prm) := Mod145_nontrivial

/-- **Clause (2) of `IsTorch R_145`.**  `P = 0 ⋉ (Q/S_ℳ)` is the unique minimal prime; it is
nonzero because `Q ≠ S_ℳ`; the ideals below it are the `R_144`-submodules of `Q/S_ℳ`, which form
a chain by `Mod145_uniserial`; and `R_145 ⧸ P ≅ R_144` is an `h`-local domain. -/
theorem P_167_R_145_minimalPrime :
    ∃ P : Ideal (R_145 prm), P.IsPrime ∧ (∀ Q : Ideal (R_145 prm), Q.IsPrime → P ≤ Q) ∧ P ≠ ⊥ ∧
      (∀ I J : Ideal (R_145 prm), I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) ∧
      Torch.IsHLocalDomain (R_145 prm ⧸ P) := by
  refine ⟨P145 prm, TorchExt.kerIdeal_isPrime, TorchExt.kerIdeal_le_of_isPrime,
    TorchExt.kerIdeal_ne_bot, ?_, ?_⟩
  · exact fun I J hI hJ => TorchExt.ideal_le_total_of_le_kerIdeal Mod145_cyclic_comparable I J hI hJ
  · exact DartLean.Torch.IsHLocalDomain.of_ringEquiv' TorchExt.quotKerEquiv.symm
      ⟨inferInstance, isHLocal_R_144⟩

/-- **Clause (4) of `IsTorch R_145`: `R_145` is Bézout.**

Shores–Wiegand write "*since `S` is arithmetical and semilocal, it is Bezout*" (citing C. U.
Jensen, *Arithmetical rings*, Acta Math. Acad. Sci. Hungar. **17** (1966) 115–123), but no
arithmetical/semilocal detour is needed: `R_144` is Bézout (`R_144_isBezout`) and `Q/S_ℳ` is a
divisible uniserial `R_144`-module, which is exactly the hypothesis of
`TorchExt.isBezout_trivSqZeroExt`. -/
instance R_145_isBezout : IsBezout (R_145 prm) :=
  TorchExt.isBezout_trivSqZeroExt Mod145_divisible Mod145_cyclic_comparable

/-- `RING_000145 × PROP_000167`: **the trivial extension `S = T(R_144, Q/S_ℳ)` is a torch ring.**

T. S. Shores and R. Wiegand, *Rings whose finitely generated modules are direct sums of cyclics*,
J. Algebra **32** (1974), no. 1, 152–172, **Example 4.5**, p. 166, verbatim:

> "Let `R = R_n` be as in (4.3) and assume `n > 1`.  Choose a maximal ideal `ℳ` of `R` and set
> `P = F/R_ℳ`.  Now form the ring `S = P ⊕ R` as in (3.13).  Since `S` is arithmetical and
> semilocal, it is Bezout [10].  Also, every localization of `S` is a maximal valuation ring.
> For, if `𝒩` is a maximal ideal of `R` distinct from `ℳ`, then `S_{𝒩'} ≅ R_𝒩`.  To see that
> `S_{ℳ'}` is maximal, let `x ≡ s_α (mod A_α)`, `α ∈ I`, be a pairwise solvable system of
> congruences in `S_{ℳ'}`.  Since `S_{ℳ'} ≅ P ⊕ R_ℳ` (with the usual multiplication) the system
> is clearly solvable if each `A_α` contains `P`.  In the other case, we can assume that each
> `A_α` is contained in `P` and discard the remaining `A_α`.  Since `S_{ℳ'}` is a split extension
> of `P` by `R_ℳ`, we can assume the `x_α` belong to `P`.  The solvability of the system now
> follows from the maximality of `R_ℳ`."

The classical input `F144_isAlgClosed`, which is what `phi144` — hence `D144₂`
and `M144sec` — rests on, is proved in `DartLean/Slop/Valuation/HahnAlgClosed.lean`.
The three substantive clauses are `P_167_R_145_minimalPrime` (clause 2, via `Mod145_uniserial`),
`R_145_isBezout` (clause 4, via `TorchExt.isBezout_trivSqZeroExt`) and
`R_145_isAlmostMaximalValuationRing_localization` (clause 5, via the identifications
`(R_145)_{ℳ'} ≅ D₁ ⋉ (F/D₁)` and `(R_145)_{𝒩'} ≅ D₂` in `Rings/R_145/Localization.lean`, and the
general theorem `TorchExt.isMaximalValuationRing_trivSqZeroExt`). -/
@[dart_ring_property]
theorem P_167_R_145 (prm : R_145.Param) : P_167 (R_145 prm) :=
  ⟨CommMagma.to_isCommutative, R_145_not_isLocalRing, P_167_R_145_minimalPrime,
    R_145_isBezout, R_145_isAlmostMaximalValuationRing_localization⟩

end DartLean
