module

public import DartLean.Slop.Rings.R_196.Basic
public import DartLean.Slop.RingProperties.P_33.Def

@[expose] public section

namespace DartLean

open R_196 TrivSqZeroExt

/-- `PROP_000033` for `RING_000196`: NI — the nilpotents are exactly the bimodule part `0 ⋉ D/W`
(`isNilpotent_iff`, since `F` is a domain), an ideal. -/
@[dart_ring_property]
theorem P_33_R_196 (prm : R_196.Param) : P_33 (R_196 prm) := by
  change (∀ a b : T prm, IsNilpotent a → IsNilpotent b → IsNilpotent (a + b)) ∧
    (∀ a r : T prm, IsNilpotent a → IsNilpotent (r * a)) ∧
    (∀ a r : T prm, IsNilpotent a → IsNilpotent (a * r))
  simp only [isNilpotent_iff]
  exact ⟨fun a b ha hb => by simp [ha, hb], fun a r ha => by simp [ha], fun a r ha => by simp [ha]⟩

end DartLean
