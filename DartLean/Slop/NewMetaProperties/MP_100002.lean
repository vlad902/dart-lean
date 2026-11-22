module

public import DartLean.Slop.NewMetaProperties.Def
public import DartLean.Slop.NewMetaProperties.ProdHelpers
public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Regular.OreIBN

@[expose] public section

universe u

namespace DartLean

/-! # `MP_100002`: properties a product has as soon as one factor does -/

open ProdRing

/-- **`MP_100002 P_44`**: IBN, one direct factor suffices (IBN pulls back along `A × B → A`). -/
theorem MP_100002_P_44 : MP_100002.{u} P_44 := by
  intro A B _ _ h
  have : InvariantBasisNumber A := h
  exact invariantBasisNumber_of_ringHom (RingHom.fst A B)

/-- **`MP_100002 P_100`**: a nonzero left socle in one factor gives one in the product
(`soc (A × B) = soc A × soc B`). -/
theorem MP_100002_P_100 : MP_100002.{u} P_100 := by
  intro A B _ _ h hc
  apply h
  change Ring.socle (A × B) = ⊥ at hc
  rw [socle_prod] at hc
  exact (Ideal.prod_eq_bot_iff.mp hc).1

end DartLean
