module

public import DartLean.Slop.Rings.R_97.Def
public import DartLean.Slop.Rings.R_69.Subsets

@[expose] public section

open TrivSqZeroExt

namespace DartLean

/-! # DART `RING_000054`: Clark's uniserial ring `T(ℤ_(2), ℚ/ℤ_(2))`

DART's description: let `D = ℤ_(2)` (`R_69`), let `Q = ℚ` be its field of fractions, put
`V = Q/D` (a `D`-module), and take the **trivial extension** `T(D, V) = D ⊕ V` with
multiplication `(a, v)(a', v') = (a a', a·v' + a'·v)`.  Mathlib's `TrivSqZeroExt D V` is exactly
this ring.

`V = ℚ/ℤ_(2)` is the Prüfer `2`-group; we present it as `Zpinf = ℚ_[2] ⧸ ℤ_[2]`
(`DartLean/Slop/Modules/PruferPadic.lean`; `Zpinf.equivPru` identifies it with `ℚ ⧸ ℤ_(2)`), with the
`ℤ_(2)`-action restricted along `R_69ToPadic : ℤ_(2) → ℤ_[2]`.  The payoff of this presentation is
that `End_D(V) = ℤ_[2] ⊋ ℤ_(2)` is visible for free: every `β ∈ ℤ_[2]` acts on `V` and commutes
with `D`.  Since `D` is not complete, this is why `R_54` is *not* self-injective
(`R_54/NotBaer.lean`), although it is a commutative uniserial (chain) ring with simple essential
socle, hence dual, continuous, Kasch, … (Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003),
Example 6.6 pp. 133–134, DART `CITE_000086`).  DART `RING_000122` is the complete `2`-adic twin
`T(ℤ_[2], ℚ_[2]/ℤ_[2])`, which is self-injective. -/

/-- The right `ℤ_(2)`-action on `ℤ(2^∞)`, equal to the left one (`ℤ_(2)` is commutative). -/
noncomputable instance Zpinf.instModuleOpR69 : Module R_69ᵐᵒᵖ Zpinf :=
  Module.compHom Zpinf (RingHom.fromOpposite R_69ToPadic fun _ _ ↦ mul_comm _ _)

instance Zpinf.instIsCentralScalarR69 : IsCentralScalar R_69 Zpinf := ⟨fun _ _ ↦ rfl⟩

/-- DART `RING_000054`, the trivial extension `T(ℤ_(2), ℚ/ℤ_(2))`. -/
@[implicit_reducible]
noncomputable def R_54 := TrivSqZeroExt R_69 Zpinf

noncomputable instance : CommRing R_54 := by unfold R_54; infer_instance

instance : Nontrivial R_54 := by unfold R_54; infer_instance

namespace R_54

/-- `ℤ_(2)` acts on `[q] ∈ ℚ_[2]/ℤ_[2]` through its image in `ℚ_[2]`. -/
theorem smul_mk (a : R_69) (q : ℚ_[2]) :
    a • Zpinf.mk q = Zpinf.mk ((R_69ToPadic a : ℚ_[2]) * q) := rfl

theorem R_69ToPadic_two : R_69ToPadic (2 : R_69) = 2 := map_ofNat _ 2

/-- The second coordinate of a product, with the right action rewritten as the left one. -/
theorem snd_mul' (x y : TrivSqZeroExt R_69 Zpinf) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd := by
  rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]

theorem mul_inr' (z : TrivSqZeroExt R_69 Zpinf) (m : Zpinf) :
    z * (inr m : TrivSqZeroExt R_69 Zpinf) = inr (z.fst • m) := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp

theorem inr_mul' (m : Zpinf) (x : TrivSqZeroExt R_69 Zpinf) :
    (inr m : TrivSqZeroExt R_69 Zpinf) * x = inr (x.fst • m) := by
  rw [mul_comm, mul_inr']

/-- The square-zero ideal `0 ⋉ V` is nil: everything in it squares to zero. -/
theorem isNilpotent_of_fst_eq_zero {x : TrivSqZeroExt R_69 Zpinf} (hx : x.fst = 0) :
    IsNilpotent x := by
  refine ⟨2, ?_⟩
  rw [pow_two]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_mul, hx, mul_zero, TrivSqZeroExt.fst_zero]
  · rw [snd_mul', hx, zero_smul, add_zero, TrivSqZeroExt.snd_zero]

/-! ### The uniformizer `2` of `ℤ_(2)` -/

/-- A non-unit of `ℤ_(2)` is divisible by `2`. -/
theorem two_dvd_of_not_isUnit {c : R_69} (hc : ¬ IsUnit c) : (2 : R_69) ∣ c := by
  have hm : c ∈ IsLocalRing.maximalIdeal R_69 := (IsLocalRing.mem_maximalIdeal c).mpr hc
  rwa [DartLean.R_69_maximalIdeal_eq, Ideal.mem_span_singleton] at hm

theorem irreducible_two : Irreducible (2 : R_69) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr DartLean.R_69_maximalIdeal_eq

/-- Every nonzero element of `ℤ_(2)` is `unit · 2ⁿ`. -/
theorem exists_unit_mul_two_pow {a : R_69} (ha : a ≠ 0) :
    ∃ (n : ℕ) (u : R_69ˣ), a = u * 2 ^ n := by
  obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha irreducible_two
  exact ⟨n, u, h⟩

/-! ### `R_54` is a local ring

`(a, v)` is a unit exactly when `a` is a unit of `D` (`TrivSqZeroExt.isUnit_iff_isUnit_fst`), so
the nonunits are the preimage of the nonunits of the local ring `D`. -/

instance instIsLocalRing : IsLocalRing R_54 := by
  unfold R_54
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  rw [mem_nonunits_iff, isUnit_iff_isUnit_fst] at ha hb ⊢
  rw [fst_add]
  exact fun h ↦ IsLocalRing.nonunits_add (mem_nonunits_iff.mpr ha) (mem_nonunits_iff.mpr hb) h

end R_54

attribute [dart_ring] R_54

end DartLean
