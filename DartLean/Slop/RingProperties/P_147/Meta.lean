module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_147.Def
public import DartLean.Slop.Injectivity.PCI
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.RingProperties.P_5.Meta
public import DartLean.Slop.RingTheorems.T_382
public import DartLean.Slop.RingTheorems.T_233

@[expose] public section

namespace DartLean

/-- `PROP_000147` ("PCI ring") passes to quotient rings. `IsLeftPCIRing` (`DartLean/Slop/Injectivity/PCI.lean`)
is definitionally `P_147.left`, so this is proved directly in that vocabulary. Split on whether
the two-sided ideal `J` is `⊥`:

* `J = ⊥`: the quotient is just `R` again (`RingEquiv.quotientBot`), so `h` itself transports.
* `J ≠ ⊥`: `isSemisimpleRing_quotient_of_isLeftPCIRing` (no properness hypothesis on `J` needed
  there, only `J ≠ ⊥`) gives `R ⧸ J` semisimple, and semisimple rings are PCI
  (`isLeftPCIRing_of_isSemisimpleRing`).

Either way transport the resulting `IsLeftPCIRing (R ⧸ J)` fact along
`TwoSidedIdeal.ringConQuotientRingEquiv` to reach `J.ringCon.Quotient`. `J ≠ ⊤` (the `MP_4`
hypothesis) is not even needed. -/
@[dart_metaproperty]
theorem MP_4_P_147 : MP_4 P_147 := by
  dsimp [MP_4, P_147, RingProperty.left]
  intro R _ Jt hJt h
  have hpci : IsLeftPCIRing R := h
  set J : Ideal R := Jt.asIdeal with hJdef
  by_cases hJ0 : J = ⊥
  · have φ : R ≃+* Jt.ringCon.Quotient :=
      (RingEquiv.quotientBot R).symm.trans
        ((Ideal.quotEquivOfEq hJ0.symm).trans (TwoSidedIdeal.ringConQuotientRingEquiv Jt).symm)
    exact P_147.well_defined φ hpci
  · have hss : IsSemisimpleRing (R ⧸ J) := isSemisimpleRing_quotient_of_isLeftPCIRing hpci hJ0
    have hpciQ : IsLeftPCIRing (R ⧸ J) := isLeftPCIRing_of_isSemisimpleRing
    have φ : (R ⧸ J) ≃+* Jt.ringCon.Quotient := (TwoSidedIdeal.ringConQuotientRingEquiv Jt).symm
    exact P_147.well_defined φ hpciQ

/-! ## Corners (`MP_7`, `MP_8`)

**DART-unrecorded (`METAPROP_000007` / `METAPROP_000008` have no record for `PROP_000147`).**

Both hold, and — pleasantly — they are *not* a Morita-theoretic statement at all.  Being PCI is
manifestly not a categorical property (it names the module `R` itself, and "cyclic" is not Morita
invariant), so no engine applies.  What settles it is the **classification of PCI rings**, which
this repo already proves in full in `DartLean/Slop/Injectivity/PCI.lean` as `Damiano.thm1`:

> a left PCI ring is either **semisimple** or a **simple left Noetherian left hereditary domain**
> (Faith, *When are proper cyclics injective?*, Pacific J. Math. **45** (1973) 97–112, Thm. 14 +
> Prop. 13; Damiano, *A right PCI ring is right Noetherian*, Proc. Amer. Math. Soc. **77** (1979)
> 11–14, Thm. 1).

Each disjunct kills the corner question outright:

* **semisimple.** `Corner.isSemisimpleRing` (`DartLean/Slop/Matrix/Corner.lean`) makes every corner of a
  semisimple ring semisimple, and over a semisimple ring *every* module is injective
  (`Module.injective_of_isSemisimpleRing`), so `eRe` is PCI for the cheapest possible reason.
* **domain.** A domain has no idempotents but `0` and `1`.  So a nonzero idempotent is `1` and
  `eRe ≅ R`; and `e = 0` gives the zero ring, over which every module is a zero module, hence
  injective, so `P_147` holds vacuously there too.

Because the `e = 0` case is harmless, this is the *unrestricted* `MP_7`, with `MP_8` free. -/

/-- **`MP_7` for `PROP_000147` (PCI ring)** — DART-unrecorded.  Every corner of a
left PCI ring is left PCI, with no fullness hypothesis, by the Faith–Damiano classification
(`Damiano.thm1`). -/
@[dart_metaproperty]
theorem MP_7_P_147 : MP_7 P_147 := by
  dsimp [MP_7, P_147, RingProperty.left]
  intro R _ e he h
  rcases Damiano.thm1 h with hss | ⟨hdom, -, -, -⟩
  · -- `R` semisimple: so is `eRe`, and then every module is injective
    have _ : IsSemisimpleRing R := hss
    have _ : IsSemisimpleRing he.Corner := Corner.isSemisimpleRing he
    exact fun I _ => Module.injective_of_isSemisimpleRing _ _
  · -- `R` a domain: the only idempotents are `0` and `1`
    rcases subsingleton_or_nontrivial he.Corner with hsub | hnt
    · intro I _
      have _ : Subsingleton (he.Corner ⧸ I) :=
        Function.Surjective.subsingleton (Submodule.mkQ_surjective I)
      constructor
      intro X Y _ _ _ _ _ _ _
      exact ⟨0, fun _ => Subsingleton.elim _ _⟩
    · have _ : IsDomain R := hdom
      have he0 : e ≠ 0 := by
        rintro rfl
        obtain ⟨q, hq⟩ := exists_ne (0 : he.Corner)
        refine hq (Subtype.ext ?_)
        have hv := Corner.mul_val he q
        rw [zero_mul] at hv
        rw [← hv]
        rfl
      have h1 : e = 1 := by
        have hz : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
        rcases mul_eq_zero.1 hz with h0 | h0
        · exact absurd h0 he0
        · exact sub_eq_zero.1 h0
      exact P_147.well_defined (cornerRingEquivOfEqOne he h1) h

/-- **`MP_8` for `PROP_000147` (PCI ring)** — DART-unrecorded.  Free
specialization of the fullness-free `MP_7_P_147`. -/
@[dart_metaproperty]
theorem MP_8_P_147 : MP_8 P_147 := MP_8_of_MP_7 MP_7_P_147

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000147`).

Same engine as `MP_7_P_147`: the Faith–Damiano classification `Damiano.thm1`, which this repo
proves in full (`DartLean/Slop/Injectivity/PCI.lean`).  Over a **commutative** ring the second disjunct
collapses into the first — a commutative simple ring is a field
(`isSimpleRing_iff_isField`), hence semisimple — so *the commutative shadow of "PCI" is simply
"semisimple"*.  Then `MP_9_P_5` (a localization of a semisimple ring is semisimple; the
structure map is onto because `R` is Artinian) hands over semisimplicity of `Localization S`, and
over a semisimple ring every module is injective, so the PCI condition holds for the cheapest
possible reason.  Faith, Pacific J. Math. **45** (1973) 97–112; Damiano, Proc. AMS **77** (1979)
11–14. -/
@[dart_metaproperty]
theorem MP_9_P_147 : MP_9 P_147 := by
  dsimp [MP_9, P_147, RingProperty.left]
  intro R _ S _ h
  have hss : IsSemisimpleRing R := by
    rcases Damiano.thm1 h with hss | ⟨-, hsimple, -, -⟩
    · exact hss
    · have _ : IsSimpleRing R := hsimple
      have hfield : IsField R := (isSimpleRing_iff_isField R).mp hsimple
      let _ : Field R := hfield.toField
      infer_instance
  have hssT : IsSemisimpleRing (Localization S) := MP_9_P_5 S hss
  exact fun I _ => Module.injective_of_isSemisimpleRing _ _

/-! ### The centre (`MP_10`) -/

/-- **`MP_10` (centre) for `PROP_000147` (PCI ring)** — DART-unrecorded (`METAPROP_000010` has no
record for `PROP_000147`).

Same engine as `MP_7_P_147`/`MP_9_P_147`: the Faith-Damiano classification `Damiano.thm1`
(`DartLean/Slop/Injectivity/PCI.lean`), which says a left PCI ring is **either semisimple or a simple left
Noetherian left hereditary domain**.  Both disjuncts make `Z(R)` semisimple, and over a semisimple
ring every module is injective, so the PCI condition holds vacuously strongly:

* `R` semisimple: `MP_10_P_5` (already in the repo) gives `Z(R)` semisimple;
* `R` simple: the centre of a simple ring is a **field** (Mathlib's
  `IsSimpleRing.isField_center`), and a field is semisimple.

So the whole classification collapses, exactly as it does on the commutative side, and no
hereditary/Noetherian/domain information is used.  Faith, Pacific J. Math. **45** (1973) 97-112;
Damiano, Proc. AMS **77** (1979) 11-14.  Contrast the *hereditary* property `P_70` itself, whose
`MP_10` cell is still open. -/
@[dart_metaproperty]
theorem MP_10_P_147 : MP_10 P_147 := by
  dsimp [MP_10, P_147, RingProperty.left]
  intro R _ h
  have hss : IsSemisimpleRing (Subring.center R) := by
    rcases Damiano.thm1 h with hss | ⟨-, hsimple, -, -⟩
    · exact MP_10_P_5 hss
    · have _ : IsSimpleRing R := hsimple
      let _ : Field (Subring.center R) := (IsSimpleRing.isField_center R).toField
      infer_instance
  exact fun I _ => Module.injective_of_isSemisimpleRing _ _

/-! ## Morita equivalence and matrix rings (`MP_1` / `MP_2`) — **FALSE**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000147`).  The core reduction: `isSemisimpleRing_of_isLeftPCIRing_of_MP_2` below proves that

> `MP_2 P_147` ⟹ *every* left PCI ring is semisimple,

and the classical Cozzens examples say the right-hand side is false.  The witness ring is now
built (`RING_000109`), closing the cell — see "Now unconditional in Lean" below.

**Why `MP_2` collapses to "PCI ⟹ semisimple".**  By the Faith–Damiano classification
(`Damiano.thm1`, proved in full in `DartLean/Slop/Injectivity/PCI.lean`) a left PCI ring is **either
semisimple or a simple left hereditary left Noetherian domain**.  For `n ≥ 2` the ring `Mₙ(R)` is
never a domain — `E₀₁ E₀₁ = 0` while `E₀₁ ≠ 0` — so the second disjunct is unavailable and
`Mₙ(R)` PCI forces `Mₙ(R)` **semisimple**.  Semisimplicity descends to full corners
(`Corner.isSemisimpleRing`) and `E₀₀` is a full idempotent of `Mₙ(R)` with corner `R`
(`Corner.matrixUnit_full`, `Corner.matrixCornerEquiv`), so `R` is semisimple too.  Hence
`MP_2 P_147` says exactly that the first disjunct of `Damiano.thm1` is the only one that occurs.

**Why that is false: Cozzens' domains.**  A left PCI domain that is not a division ring is
non-semisimple and PCI, so it refutes `MP_2` (its `M₂` is not PCI).  Such rings exist and are the
historical motivation for the whole PCI question: Faith records them in the very introduction of
the PCI paper — "*interest in right PCI rings stems from Cozzens's examples (Rutgers Ph. D.
thesis, 1969) of right and left principal ideal PCI domains*" (C. Faith, *When are proper cyclics
injective?*, Pacific J. Math. **45** (1973) 97–112, p. 97).  The published construction is
J. H. Cozzens, *Homological properties of the ring of differential polynomials*, Bull. Amer. Math.
Soc. **76** (1970) 75–79: a ring of differential operators `K[x; δ]` over a universal differential
field, a simple principal left and right ideal domain, not a division ring, all of whose simple
modules are injective.  See also Cozzens–Faith, *Simple Noetherian Rings*,, CUP 1975.

**Now unconditional in Lean.**  The witness is `RING_000109` (Cozzens–Faith, *Simple Noetherian
Rings*, Example 5.22, a skew Laurent ring over `𝔽̄₂`), proved left PCI in
`DartLean/Slop/Rings/R_109/Properties.lean`; see `not_MP_2_P_147`/`not_MP_1_P_147` in
`DartLean/Slop/RingProperties/P_147/MetaRefutations.lean`.

**`MP_1` is false a fortiori**, by the contrapositive of `MP_2_of_MP_1`
(`DartLean/RingMetaProperty.lean`): a Morita invariant property is in particular matrix-stable.
Concretely, `R` and `M₂(R)` are Morita equivalent while only the former is PCI.

**The shape of this row.**  `MP_7`/`MP_8` (corners) are *true* for `P_147`
(`MP_7_P_147`, `MP_8_P_147`) while `MP_1`/`MP_2` are false — a corner-true / Morita-false split.
That is unusual: a true `MP_8` row is normally weak evidence for Morita invariance, and indeed
`MP_1 ↔ MP_2 ∧ MP_8` (`MP_1_of_MP_2_and_MP_8` + `MP_8_of_MP_1`), so all the failure sits in
`MP_2`.  The explanation is that `MP_7`/`MP_8` hold here for a *degenerate* reason rather than a
categorical one — a PCI ring is semisimple (all corners semisimple) or a domain (no idempotents
but `0` and `1`), so the corner is always `R` itself or semisimple — whereas "PCI" is genuinely
not a categorical property of `ModuleCat R`: it names the regular module `R`, and "cyclic" is not
Morita invariant. -/

/-- **Conditional refutation of `MP_2` for `PROP_000147` (PCI ring).**  If `PROP_000147` passed to
matrix rings, then every left PCI ring would be semisimple — which the Cozzens principal-ideal PCI
domains contradict (see the section docstring).

The proof is the Faith–Damiano classification `Damiano.thm1` applied to `M₂(R)`: that ring is not
a domain, so it must land in the semisimple disjunct, and semisimplicity then descends to its full
corner `E₀₀ M₂(R) E₀₀ ≅ R`. -/
theorem isSemisimpleRing_of_isLeftPCIRing_of_MP_2 (h : MP_2.{u} P_147) {R : Type u} [Ring R]
    (hR : IsLeftPCIRing R) : IsSemisimpleRing R := by
  rcases subsingleton_or_nontrivial R with _ | _
  · infer_instance
  have hM : IsLeftPCIRing (Matrix (Fin 2) (Fin 2) R) := h (R := R) 2 two_pos hR
  have hnd : ¬ IsDomain (Matrix (Fin 2) (Fin 2) R) := by
    intro hd
    have hx : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R)
        * Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R) = 0 := by simp
    have h0 := mul_self_eq_zero.mp hx
    have h1 : (1 : R) = 0 := by
      have := congrFun (congrFun h0 0) 1
      rwa [Matrix.single_apply_same] at this
    exact one_ne_zero h1
  have hss : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) R) := by
    rcases Damiano.thm1 hM with hss | ⟨hdom, -, -, -⟩
    · exact hss
    · exact absurd hdom hnd
  have _ : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) R) := hss
  have _ : IsSemisimpleRing (Corner.matrixUnit_idem (R := R) (0 : Fin 2)).Corner :=
    Corner.isSemisimpleRing _
  exact (Corner.matrixCornerEquiv (R := R) (0 : Fin 2)).isSemisimpleRing

/-- **`I`-adic completions** (noncommutative `MP_13`). A (left) PCI ring is a (left) V ring
(`T_382`), so it and its proper quotients have zero Jacobson radical; every proper two-sided ideal
is idempotent and `R̂ ≅ R ⧸ I` (`MP_13_of_MP_4_of_jacobson_eq_bot` with `MP_4_P_147`). -/
@[dart_metaproperty]
theorem MP_13_P_147 : MP_13 P_147 :=
  MP_13_of_MP_4_of_jacobson_eq_bot MP_4_P_147 fun hA ↦
    T_233Aux.T_233_jacobson_eq_bot_of_vRing (T_382 hA).2.1

end DartLean
