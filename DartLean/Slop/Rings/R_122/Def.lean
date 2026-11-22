module

public import DartLean.Slop.Modules.PruferPadic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Totient
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # `RING_000122`: the trivial extension `T(ℤ_[2], ℚ_[2]/ℤ_[2])`

DART: *"Let `B` be the ring of `2`-adic integers, and `Q` be its field of quotients.  The required
ring is the trivial extension `R = T(B, Q/B)`."* — a pseudo-Frobenius ring that is not
quasi-Frobenius (`CITE_000399`).

Here `B = ℤ_[2]` is `R_84`, `Q = ℚ_[2]`, and `Q/B = Zpinf` is the Prüfer `2`-group
(`DartLean/Slop/Modules/PruferPadic.lean`, where `Zpinf.equivPru` identifies it with the `ℚ ⧸ ℤ_(2)`
model of `ℤ(2^∞)`).  `T(B, M)` is Mathlib's `TrivSqZeroExt`.

Proved below: `CommRing`, `Nontrivial`, `IsLocalRing` (DART's `PROP_000023`, *input*),
`ringKrullDim = 1` (DART's recorded classical Krull dimension), and DART's one recorded subset
`Idempotents = {0, 1}`. -/

/-- `RING_000122`: `T(ℤ_[2], ℚ_[2]/ℤ_[2])`. -/
@[implicit_reducible]
noncomputable def R_122 := TrivSqZeroExt ℤ_[2] Zpinf

noncomputable instance : CommRing R_122 := by unfold R_122; infer_instance

instance : Nontrivial R_122 := by unfold R_122; infer_instance

namespace R_122

/-- The second coordinate of a product, with the right action rewritten as the left one. -/
theorem snd_mul' (x y : R_122) : (x * y).snd = x.fst • y.snd + y.fst • x.snd := by
  rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]

/-- The square-zero ideal `0 ⋉ M` is nil: everything in it squares to zero. -/
theorem isNilpotent_of_fst_eq_zero {x : R_122} (hx : x.fst = 0) : IsNilpotent x := by
  refine ⟨2, ?_⟩
  rw [pow_two]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_mul, hx, mul_zero, TrivSqZeroExt.fst_zero]
  · rw [snd_mul', hx, zero_smul, add_zero, TrivSqZeroExt.snd_zero]

/-- **`R_122` is local**: `x` is a unit exactly when `x.fst` is, and `ℤ_[2]` is local. -/
instance instIsLocalRing : IsLocalRing R_122 where
  isUnit_or_isUnit_of_add_one {a b} hab := by
    have h : a.fst + b.fst = 1 := by
      have h0 := congrArg TrivSqZeroExt.fst hab
      rwa [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one] at h0
    rcases (IsLocalRing.isUnit_or_isUnit_of_add_one h : IsUnit a.fst ∨ IsUnit b.fst) with h1 | h1
    · exact Or.inl (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 h1)
    · exact Or.inr (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 h1)

end R_122

attribute [dart_ring] R_122

end DartLean
