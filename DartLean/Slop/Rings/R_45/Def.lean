module

public import DartLean.Slop.OreExtension.SkewLaurentSimple
public import DartLean.Slop.Rings.R_109.Cardinality
public import DartLean.Slop.Rings.R_109.OuterTwist

@[expose] public section

open Multiplicative

namespace DartLean

universe u

/-! # DART `RING_000045`: the skew Laurent ring `k[x, x⁻¹; σ]`

DaRT: *Let `σ` be a field automorphism of infinite order of a countably infinite field `k`.  Let
`R` be the skew Laurent polynomial ring `k[x, x⁻¹; σ]`.*

`k` and `σ` are free parameters, so `R_45` is an explicit function of `R_45.Param`; every cell
about it is stated for an arbitrary `prm`.

`R_45.Param` records DaRT's wording verbatim — `Countable k` and `Infinite k` for "countably
infinite", `σ : RingAut k` for "field automorphism", `¬ IsOfFinOrder σ` for "of infinite order"
— and adds nothing.  The witness for `R_45.Param.nonempty` is `RING_000109`'s data, `𝔽̄₂` with
the Frobenius `a ↦ a²`: DaRT carries an instance of this family as a separate Individual ring.
-/

/-- DaRT's free parameter for `RING_000045`: a countably infinite field `k` together with a
field automorphism `σ` of infinite order. -/
structure R_45.Param where
  /-- The coefficient field. -/
  k : Type u
  [field : Field k]
  [countable : Countable k]
  [infinite : Infinite k]
  /-- The twisting automorphism. -/
  σ : RingAut k
  /-- `σ` has infinite order. -/
  σ_not_isOfFinOrder : ¬ IsOfFinOrder σ

attribute [instance] R_45.Param.field R_45.Param.countable R_45.Param.infinite

/-- **The Frobenius of `𝔽̄₂` has infinite order**, restated for `IsOfFinOrder` from
`outerTwist_cozzens` (`Rings/R_109/OuterTwist.lean`): `ρⁿ = 1` would fix every element, while
`X^(2ⁿ) − X` has at most `2ⁿ` roots in the infinite field `𝔽̄₂`. -/
theorem not_isOfFinOrder_frobeniusEquiv_cozzens :
    ¬ IsOfFinOrder (frobeniusEquiv CozzensField.{u} 2) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  obtain ⟨a, ha⟩ := outerTwist_cozzens.{u} n hn
  refine ha ?_
  change ((frobeniusEquiv CozzensField.{u} 2) ^ ((n : ℕ) : ℤ)) a = a
  rw [zpow_natCast, hpow]
  rfl

/-- Vacuity guard: an empty `Param` would make every cell about `R_45` vacuously true.  Witness:
`(𝔽̄₂, Frobenius)`: `𝔽̄₂` is countably infinite and `a ↦ a²` has infinite order. -/
instance R_45.Param.nonempty : Nonempty R_45.Param.{u} :=
  ⟨{ k := CozzensField.{u}
     countable := countable_CozzensField.{u}
     σ := frobeniusEquiv CozzensField.{u} 2
     σ_not_isOfFinOrder := not_isOfFinOrder_frobeniusEquiv_cozzens.{u} }⟩

/-- The action of `Multiplicative ℤ` on `k` by powers of `σ`, as `SkewLaurent` requires. -/
noncomputable instance r45Action (prm : R_45.Param.{u}) :
    MulSemiringAction (Multiplicative ℤ) prm.k :=
  MulSemiringAction.compHom _ (zpowersHom (RingAut prm.k) prm.σ)

theorem R_45.sg_eq (prm : R_45.Param.{u}) (n : ℤ) (a : prm.k) :
    SkewLaurent.sg n a = (prm.σ ^ n) a := rfl

/-- **DART `RING_000045`**: the skew Laurent polynomial ring `k[x, x⁻¹; σ]`, i.e. the twisted
group ring of `⟨σ⟩ ≅ ℤ` over `k`, with `x · a = σ(a) · x`. -/
@[implicit_reducible]
def R_45 (prm : R_45.Param.{u}) : Type u := SkewLaurent prm.k

noncomputable instance (prm : R_45.Param.{u}) : Ring (R_45 prm) :=
  inferInstanceAs (Ring (SkewLaurent prm.k))
instance (prm : R_45.Param.{u}) : IsDomain (R_45 prm) :=
  inferInstanceAs (IsDomain (SkewLaurent prm.k))
instance (prm : R_45.Param.{u}) : Nontrivial (R_45 prm) :=
  inferInstanceAs (Nontrivial (SkewLaurent prm.k))

/-- The twist of `R_45` is **outer**: no positive power of `σ` is the identity.  This is the
form in which `SkewLaurent`'s theory (e.g. `SkewLaurent.isSimpleRing_of_outerTwist`) consumes
DaRT's "of infinite order". -/
theorem R_45.outerTwist (prm : R_45.Param.{u}) : SkewLaurent.OuterTwist prm.k := by
  intro n hn
  by_contra hc
  push Not at hc
  refine prm.σ_not_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩)
  ext a
  have h := hc a
  rw [R_45.sg_eq, zpow_natCast] at h
  simpa using h

attribute [dart_ring] R_45

end DartLean
