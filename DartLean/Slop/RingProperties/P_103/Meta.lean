module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.RingProperties.P_78.Meta

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_103` (finitely cogenerated)

DART records nothing for `METAPROP_000008`/`PROP_000103`. Free bonus finding from the `P_78`
(pseudo-Frobenius) `MP_8` work: `Corner.finitelyCogenerated_corner`
(`DartLean/Slop/RingProperties/P_78/Meta.lean`) *is* exactly `MP_8` for `P_103`, unfolded. -/

@[dart_metaproperty]
theorem MP_8_P_103 : MP_8 P_103 := by
  dsimp [MP_8, P_103, RingProperty.left]
  intro R _ e idem hfull hR
  exact Corner.finitelyCogenerated_corner idem hfull hR

/-! ## Products (`MP_5` / `MP_6`)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000103`).  This is the classic finiteness split, and both halves
were already available from the `P_78` (pseudo-Frobenius) work, where `P_103` is one of the
two definitional conjuncts and is precisely the conjunct that carries the split:

* **finite `ι`** — `P78.finitelyCogenerated_pi` (`DartLean/Slop/RingProperties/P_78/Meta.lean`),
  deliberately left unnamed there.  The ideal lattice of a *finite*
  product is the product of the ideal lattices (`PiIdeal.piIdealOrderIso`), so an infimum vanishes
  iff every coordinate infimum does; the union of the finitely many per-coordinate finite
  subfamilies works.
* **infinite `ι`** — `∏_ℕ 𝔽₂` fails outright (`not_P_103_booleanWitness`).

The ideal-lattice decomposition is exactly what fails for an infinite index type, so the split is
not an artifact of the proof. -/

/-- **`MP_5` is TRUE for `P_103`**: a finite product of finitely cogenerated rings is finitely
cogenerated.  Direct reuse of `P78.finitelyCogenerated_pi`. -/
@[dart_metaproperty]
theorem MP_5_P_103 : MP_5.{u} P_103 := by
  dsimp [MP_5, P_103, RingProperty.left]
  intro ι _ _ R _ hR
  exact P78.finitelyCogenerated_pi hR

/-! ## Matrix rings (`MP_2`) and Morita invariance (`MP_1`)

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000103`).  **Both are TRUE.**

Finite cogeneration is a condition on the *lattice* of submodules — equivalently, `M` is finitely
cogenerated iff `soc M` is finitely generated and essential in `M` (Anderson–Fuller, *Rings and
Categories of Modules*, GTM **13**, Prop. 10.7) — hence a Morita-invariant condition
(Anderson–Fuller §21–22).

The Lean proof is `P78.finitelyCogenerated_matrix`
(`DartLean/Slop/RingProperties/P_78/Meta.lean`, where `P_103` is one of the two definitional
conjuncts of pseudo-Frobenius and is again the conjunct carrying the real work, exactly as for
`MP_5`/`MP_6`): the corner order isomorphism `Corner.submoduleOrderIso` for the full idempotent
`E_{i₀i₀}` of `Mₙ(R)` identifies `Ideal (Mₙ(R))` with the `R`-submodule lattice of
`E_{i₀i₀} · Mₙ(R) ≅ Rⁿ`, and `Rⁿ` is finitely cogenerated whenever `R` is (`P78.fc_pi`, by
induction from the binary case `P78.fc_prod`).

Reusable infrastructure added there: `P78.fc_ofOrderIso`, `P78.fc_ofLinearEquiv`,
`P78.comap_subtype_eq_bot_iff`, `P78.fc_prod`, `P78.fc_pi`, `P78.finitelyCogenerated_matrix`. -/

/-- **`MP_2` is TRUE for `P_103`**: `Mₙ(R)` is finitely cogenerated whenever `R` is.  Direct reuse
of `P78.finitelyCogenerated_matrix`; Anderson–Fuller, GTM **13**, Prop. 10.7 and §21–22. -/
@[dart_metaproperty]
theorem MP_2_P_103 : MP_2.{u} P_103 := by
  dsimp [MP_2]
  intro R _ n hn hR
  exact P78.finitelyCogenerated_matrix hn hR

/-- **`MP_1` is TRUE for `P_103`**: finite cogeneration is Morita invariant.  Formal consequence
of `MP_2_P_103` and `MP_8_P_103` via `MP_1_of_MP_2_and_MP_8` (`DartLean/Slop/Matrix/Morita.lean`). -/
@[dart_metaproperty]
theorem MP_1_P_103 : MP_1 P_103 := MP_1_of_MP_2_and_MP_8 MP_2_P_103 MP_8_P_103

end DartLean
