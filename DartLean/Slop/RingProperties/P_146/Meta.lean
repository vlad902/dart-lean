module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_146.Def
public import DartLean.Slop.RingProperties.P_26.Meta
public import DartLean.Slop.RingProperties.P_48.Meta

@[expose] public section

namespace DartLean

universe u

/-! # Metaproperties of `P_146` (potent ring)

DART records two facts for `PROP_000146`, both **false**: `METAPROP_000003` (subrings, relation 1)
and `METAPROP_000012` (polynomial rings, relation 167).

`PROP_000146` is *definitionally* a conjunction — `P_146 = P_48 ∧ lift/rad` = `PROP_000048 ∧
PROP_000026` — so every metaproperty of `P_146` splits into the corresponding metaproperties of
its two conjuncts.  The only bookkeeping needed is that `P146.LiftRad` (which quantifies over
`x : R` and the idempotency of `mk x`) and `P_26`'s predicate (which quantifies over idempotents
of `R ⧸ J(R)` directly) are the same statement, `Ideal.Quotient.mk` being surjective. -/

namespace P146

/-- `P146.LiftRad` and `P_26`'s predicate are the same condition: an idempotent of `R ⧸ J(R)` is
`mk x` for some `x : R`, and conversely. -/
theorem liftRad_iff_p26 (R : Type u) [Ring R] : LiftRad R ↔ P_26 R := by
  constructor
  · intro h ε hε
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective ε
    exact h x hε
  · intro h x hx
    exact h _ hx

end P146

/-! ## Corners (`MP_7`, `MP_8`)

**DART-unrecorded (`METAPROP_000007` / `METAPROP_000008` have no record for `PROP_000146`).**

Free from the two conjuncts, both of which are proved as the *fullness-free*
`MP_7`:

* `MP_7_P_48` (`DartLean/Slop/RingProperties/P_48/Meta.lean`) — semipotent (`I₀`) rings;
* `MP_7_P_26` (`DartLean/Slop/RingProperties/P_26/Meta.lean`) — lift/rad, whose proof is the unit
  `u = ef + 1 − f` and the truncation `b = u f u⁻¹ e`.

So potency passes to *every* corner, and `MP_8` is the free `MP_8_of_MP_7` specialization.  The
degenerate case `e = 0` is harmless: the zero ring is potent (its only element `0 = 1` is
idempotent and `J = ⊤`).

Classical background: Nicholson, *Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc.
**229** (1977) 269–278, §1 (potent = `I₀` + lift/rad, called "suitable" there); Nicholson–Zhou,
*Rings in which elements are uniquely the sum of an idempotent and a unit*, Glasgow Math. J. **46**
(2004) 227–236. -/

/-- **`MP_7` for `PROP_000146` (potent)** — DART-unrecorded.  Every corner of a
potent ring is potent; no fullness hypothesis, since neither conjunct needs one. -/
@[dart_metaproperty]
theorem MP_7_P_146 : MP_7 P_146 := by
  dsimp [MP_7, P_146, RingProperty.left]
  rintro R _ e he ⟨h48, hlr⟩
  refine ⟨MP_7_P_48 he h48, ?_⟩
  rw [P146.liftRad_iff_p26] at hlr ⊢
  exact MP_7_P_26 he hlr

/-- **`MP_8` for `PROP_000146` (potent)** — DART-unrecorded.  Free specialization
of the fullness-free `MP_7_P_146`. -/
@[dart_metaproperty]
theorem MP_8_P_146 : MP_8 P_146 := MP_8_of_MP_7 MP_7_P_146

/-! ## Products (`MP_5`/`MP_6`) — **TRUE, and true for arbitrary products**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000146`). -/

/-- **The `I₀` (semipotent) condition is stable under arbitrary products.**

This is the half that looks like it should need finiteness — it quantifies over an *arbitrary*
ideal `I` of the product, and general ideals of an infinite product do **not** decompose
coordinatewise (`PiIdeal.piIdealOrderIso` needs `[Finite ι]`).  The point is that no such
decomposition is required: only *one* coordinate of `I` is used.

`I ⊄ J(∏ᵢRᵢ) = ∏ᵢ J(Rᵢ)` (`PiIdeal.jacobson_pi`, no finiteness) gives some `x ∈ I` and some
index `i` with `xᵢ ∉ J(Rᵢ)`, hence the coordinate ideal `proj I i` is not contained in `J(Rᵢ)`.
Semipotence of `Rᵢ` yields a nonzero idempotent `eᵢ ∈ proj I i`, say `eᵢ = yᵢ` for some `y ∈ I`,
and then `Pi.single i 1 * y = Pi.single i eᵢ` is a nonzero idempotent **of the product** lying in
`I` — because `I` is closed under left multiplication.  No finiteness anywhere. -/
theorem P_48_pi {ι : Type u} [Nonempty ι] (R : ι → Type u) [∀ i, Ring (R i)]
    (h : ∀ i, P_48.left (R i)) : P_48.left (∀ i, R i) := by
  classical
  dsimp [P_48, RingProperty.left] at h ⊢
  intro I hI
  obtain ⟨x, hxI, hxJ⟩ : ∃ x ∈ I, x ∉ Ring.jacobson (∀ i, R i) := by
    by_contra hc
    push Not at hc
    exact hI hc
  rw [PiIdeal.jacobson_pi, Ideal.mem_pi] at hxJ
  push Not at hxJ
  obtain ⟨i, hi⟩ := hxJ
  have hproj : ¬ (PiIdeal.proj I i ≤ Ring.jacobson (R i)) := fun hle =>
    hi (hle (PiIdeal.mem_proj_iff.mpr ⟨x, hxI, rfl⟩))
  obtain ⟨ei, heiI, heidem, hei0⟩ := h i (PiIdeal.proj I i) hproj
  obtain ⟨y, hyI, hy⟩ := PiIdeal.mem_proj_iff.mp heiI
  have hsingle : (Pi.single i (1 : R i) : ∀ j, R j) * y = Pi.single i ei := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [hy]
    · simp [hj]
  refine ⟨Pi.single i ei, hsingle ▸ I.mul_mem_left _ hyI, ?_, ?_⟩
  · funext j
    by_cases hj : j = i
    · subst hj; simpa using heidem.eq
    · simp [hj]
  · intro h0
    exact hei0 (by simpa using congrFun h0 i)

/-- **An arbitrary product of potent rings is potent.**

Both conjuncts transfer with no finiteness: `P_48_pi` above for the `I₀` half, and the same
levelwise idempotent-lifting argument as `MP_6_P_50` for the lift/rad half (`x·x - x ∈ J(∏Rᵢ)`
reads coordinatewise through `PiIdeal.jacobson_pi`, each factor lifts, and the tuple of lifts is
an idempotent congruent to `x`). -/
@[dart_metaproperty]
theorem MP_6_P_146 : MP_6.{u} P_146 := by
  classical
  dsimp [MP_6, P_146, RingProperty.left]
  intro ι _ R _ h
  refine ⟨P_48_pi R fun i => (h i).1, ?_⟩
  rw [P146.liftRad_iff]
  intro x hx
  rw [PiIdeal.jacobson_pi, Ideal.mem_pi] at hx
  have hxi : ∀ i, x i * x i - x i ∈ Ring.jacobson (R i) := fun i => by simpa using hx i
  choose e he hem using fun i => ((P146.liftRad_iff (R i)).mp (h i).2) (x i) (hxi i)
  refine ⟨e, funext fun i => he i, ?_⟩
  rw [PiIdeal.jacobson_pi]
  exact (Ideal.mem_pi _ _).mpr fun i => by simpa using hem i

/-- **Finite products.**  The special case of `MP_6_P_146` via the generic bridge
`MP_5_of_MP_6`. -/
@[dart_metaproperty]
theorem MP_5_P_146 : MP_5.{u} P_146 := MP_5_of_MP_6 MP_6_P_146

/-! ## Power series rings (`MP_14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000146`).  Free from the conjunct split, exactly as `MP_7`/`MP_8` were:

* `MP_14_P_48` (`P_48/Meta.lean`) — `R⟦X⟧` is `I₀` whenever `R`
  is, because `f ∈ J(R⟦X⟧) ↔ constantCoeff f ∈ J(R)` and a constant idempotent can be conjugated
  into any left ideal not inside the radical;
* `MP_14_P_26` (`P_26/Meta.lean`) — idempotents lift modulo `J(R⟦X⟧)` because
  `ker (constantCoeff) ⊆ J(R⟦X⟧)` **and** `constantCoeff` has the ring-hom section `C`, so a lift
  upstairs is literally the constant series on a lift downstairs.

This is the `P_146` instance of the column's bulk rule "a condition on `R ⧸ J(R)` together with
idempotent lifting is `MP_14`-free" (Nicholson, *Lifting idempotents and exchange rings*, Trans.
Amer. Math. Soc. **229** (1977) 269–278, Prop. 1.5 plus the p. 271 remark that `J(R)` may be
replaced by any ideal `A ⊆ J(R)`), and it was flagged as a likely-free follow-up when that rule
was isolated.  Sharp contrast with `METAPROP_000012`, which DART records **false**: `X ∉ J(R[X])`,
so the polynomial ring has no such section-plus-radical structure. -/

/-- **Power series rings over a potent ring are potent.** -/
@[dart_metaproperty]
theorem MP_14_P_146 : MP_14 P_146 := by
  dsimp [MP_14, P_146, RingProperty.left]
  intro R _ h
  refine ⟨MP_14_P_48 h.1, ?_⟩
  rw [P146.liftRad_iff_p26] at h ⊢
  exact MP_14_P_26 h.2

end DartLean
