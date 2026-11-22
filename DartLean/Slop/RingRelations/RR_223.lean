module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_177.Def
public import DartLean.Slop.Rings.R_220.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000223`: `RING_000220` (the necklace ring of `ℤ`) `SUBRING_OF` `RING_000177`
(`∏_ℕ ℚ`). DaRT's note: the ghost map injects it into `∏ ℤ ⊆ ∏ ℚ`; coordinate `k` of the
embedding is `ψ (k + 1)`. -/
@[dart_ring_rel]
theorem RR_223 : SubringOf R_220 R_177 :=
  ⟨RingHom.pi fun k : ℕ ↦ (Int.castRingHom ℚ).comp (R_220.ψ k.succPNat), fun a b h ↦
    R_220.eq_of_ψ_eq fun n ↦ by
      have := congrFun h n.natPred
      change ((R_220.ψ n.natPred.succPNat a : ℤ) : ℚ) = ((R_220.ψ n.natPred.succPNat b : ℤ) : ℚ)
        at this
      rw [PNat.succPNat_natPred] at this
      exact_mod_cast this⟩

end DartLean
