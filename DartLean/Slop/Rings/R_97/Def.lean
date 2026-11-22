module

public import DartLean.Slop.Modules.PruferPadic
public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.Rings.R_69.Def

@[expose] public section

namespace DartLean

/-! # `RING_000097`: Puninski's triangular serial ring

DART: *"Let `ℤ_(2)` be the localization of the integers at `(2)` (`R_69`), and `ℤ_{2^∞}` be the
Prüfer `2` group, and `ℤ_2 = End(ℤ_{2^∞})` be the `2`-adic integers (`R_84`).  Then `R` is the
ring `[[ℤ_(2), ℤ_{2^∞}], [0, ℤ_2]]`."* (`CITE_000212`; Puninski's example, stated there for a
general prime `p`.)

The `(ℤ_(2), ℤ_2)`-bimodule `ℤ_{2^∞}` is `Zpinf = ℚ_[2] ⧸ ℤ_[2]` from
`DartLean/Slop/Modules/PruferPadic.lean` — the Prüfer `2`-group presented so that the action of
`ℤ_2 = End(ℤ_{2^∞})` is *literally* the quotient `ℤ_[2]`-module structure, with nothing about
`End` to compute (`Zpinf.equivPru` checks this is the same group as the `ℚ ⧸ ℤ_(2)` model in
`DartLean/Slop/Modules/PruferTwoGroup.lean`).  The left `ℤ_(2)`-action is restriction of scalars along
the canonical `R_69 →+* ℤ_[2]` (`R_69ToPadic`), which exists because every integer outside `(2)`
is odd and hence a unit of `ℤ_[2]`.

The ring itself is `Triangular` from `DartLean/Slop/Triangular/TriangularRing.lean`.

DART records `krull_dim = (unknown)` (its `notes` mention a *Rentschler–Michler* Krull dimension
of `1`, a different invariant from `ringKrullDim`, which in any case needs a commutative ring),
cardinality `𝔠` (`R_97_card_eq` below), and one subset — the right singular ideal
`[[2ℤ_(2), ℤ_{2^∞}], [0, 0]]` — which needs the singular-ideal API and is not attempted here. -/

/-- The canonical ring map `ℤ_(2) → ℤ_[2]`: `ℤ → ℤ_[2]` sends every integer outside `(2)` — i.e.
every odd integer — to a unit, so it factors through the localization. -/
noncomputable def R_69ToPadic : R_69 →+* ℤ_[2] :=
  IsLocalization.lift (M := m_69.primeCompl) (g := Int.castRingHom ℤ_[2]) (fun y => by
    have hy : ¬ ((2 : ℤ) ∣ (y : ℤ)) := by
      have hy2 : (y : ℤ) ∉ m_69 := y.property
      simpa [m_69, Ideal.mem_span_singleton] using hy2
    exact Zpinf.isUnit_intCast_of_odd (Int.not_even_iff_odd.1 fun h => hy (even_iff_two_dvd.1 h)))

/-- The left `ℤ_(2)`-action on `ℤ_{2^∞}`, by restriction of scalars along `ℤ_(2) → ℤ_[2]`. -/
noncomputable instance Zpinf.instModuleR69 : Module R_69 Zpinf :=
  Module.compHom Zpinf R_69ToPadic

theorem Zpinf.r69_smul_def (a : R_69) (x : Zpinf) : a • x = R_69ToPadic a • x := rfl

instance Zpinf.instSMulCommClassR69 : SMulCommClass R_69 ℤ_[2]ᵐᵒᵖ Zpinf where
  smul_comm a b x := by
    change R_69ToPadic a • (b.unop • x) = b.unop • (R_69ToPadic a • x)
    rw [smul_smul, smul_smul, mul_comm]

/-- `RING_000097`: `[[ℤ_(2), ℤ_{2^∞}], [0, ℤ_2]]`. -/
@[implicit_reducible]
noncomputable def R_97 := Triangular R_69 ℤ_[2] Zpinf

noncomputable instance : Ring R_97 := by unfold R_97; infer_instance

instance : Nontrivial R_97 := by unfold R_97; infer_instance

/-- `R_97` is **not** commutative (DART's `PROP_000001`, recorded `false`): the diagonal
idempotent `e = [[1,0],[0,0]]` does not commute with a nonzero off-diagonal entry. -/
theorem R_97_not_forall_mul_comm : ¬ ∀ p q : R_97, p * q = q * p :=
  Triangular.not_forall_mul_comm (A := R_69) (B := ℤ_[2]) (N := Zpinf)

attribute [dart_ring] R_97

end DartLean
