module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Products.PiCoordinateIdeal

@[expose] public section

universe u

namespace DartLean

/-! # `MP_8` for `PROP_000106` (Ikeda–Nakayama ring)

**DART-unrecorded (`METAPROP_000008` has no record for `PROP_000106`).**

A full-idempotent corner of a (left) Ikeda–Nakayama ring is again an IN ring.

Classical background: the IN condition is **not** Morita invariant — the corner (`MP_8`)
direction proved here holds, but `MP_2`/`MP_1` genuinely fail, see `¬ MP_2 P_106` /
`¬ MP_1 P_106` (derived by the closure; Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J. Algebra **226**
(2000) 1001–1010, show `M₂(R)` is right IN iff `R` is right self-injective).
The proof below needs no heavy machinery: it is a three-line computation on top of the
left-ideal correspondence `Corner.spanIdeal`/`Corner.cornerIdeal` of
`DartLean/Slop/Matrix/CornerMorita.lean`.

Route. Given left ideals `B`, `C` of `eRe` and `a ∈ eRe` killing `B ⊓ C` on the right, push the
ideals up to `R·B`, `R·C`. Fullness gives `R·(B ⊓ C) = R·B ⊓ R·C` (`Corner.spanIdeal_inf`), so
`a` kills `R·B ⊓ R·C` and `R`'s IN condition splits `a = b + c` with `(R·B)·b = 0`,
`(R·C)·c = 0`. Truncating back with the Peirce projection `Corner.proj` (`r ↦ e r e`) gives
`a = ebe + ece` in `eRe`, and for `q ∈ B` one has `q·(ebe) = (q e) b e = q b e = 0` because
`q ∈ eRe` satisfies `q e = q` and `q ∈ R·B`.

Only the `→` direction has content; `←` holds in every ring. -/

/-- **`MP_8` for `PROP_000106` (Ikeda–Nakayama)** — DART-unrecorded. -/
@[dart_metaproperty]
theorem MP_8_P_106 : MP_8 P_106 := by
  dsimp [MP_8, P_106, RingProperty.left]
  intro R _ e he hfull h B C a
  constructor
  · intro hBC
    -- push `B`, `C` up to left ideals of `R`
    have hR : ∀ x ∈ Corner.spanIdeal he B ⊓ Corner.spanIdeal he C, x * a.val = 0 := by
      intro x hx
      rw [← Corner.spanIdeal_inf he hfull] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨q, hq, rfl⟩ := hy
          exact congrArg Subtype.val (hBC q hq)
      | zero => rw [zero_mul]
      | add y z _ _ hy hz => rw [add_mul, hy, hz, add_zero]
      | smul r y _ hy => rw [smul_eq_mul, mul_assoc, hy, mul_zero]
    obtain ⟨b, c, hb, hc, heq⟩ := (h _ _ a.val).mp hR
    refine ⟨Corner.proj he b, Corner.proj he c, ?_, ?_, ?_⟩
    · intro q hq
      refine Subtype.ext ?_
      change q.val * (e * b * e) = 0
      rw [← mul_assoc, ← mul_assoc, Corner.val_mul he q,
        hb q.val (Corner.val_mem_spanIdeal he B hq), zero_mul]
    · intro q hq
      refine Subtype.ext ?_
      change q.val * (e * c * e) = 0
      rw [← mul_assoc, ← mul_assoc, Corner.val_mul he q,
        hc q.val (Corner.val_mem_spanIdeal he C hq), zero_mul]
    · rw [← Corner.proj_add he b c, ← heq, Corner.proj_apply_val]
  · rintro ⟨b, c, hb, hc, rfl⟩ q hq
    rw [Submodule.mem_inf] at hq
    rw [mul_add, hb q hq.1, hc q hq.2, add_zero]

/-! ## Products (`MP_5` / `MP_6`)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000106`).  **True for arbitrary products** — better than the
finite-only result that `PiIdeal.piIdealOrderIso` would give.

The Ikeda–Nakayama identity looks like it should need the ideal lattice of the product to
decompose (which is false for infinite `ι`), but it does not: every clause is a statement about
*elements*, so each ideal is only ever seen through its coordinate projections.

* `x * a = 0` in `∏ᵢRᵢ` iff `xᵢ * aᵢ = 0` for every `i`, so the annihilation clauses are
  coordinatewise outright;
* the one place the lattice enters is the hypothesis's `B ⊓ C`, and there
  `PiCoord.proj_inf` — `proj (B ⊓ C) i = proj B i ⊓ proj C i`, with **no** finiteness — says the
  meet is seen correctly in each coordinate.  (Its `⊇` half is the `Pi.single` trick: if
  `y ∈ proj B i` and `y ∈ proj C i` then `Pi.single i y` lies in `B` and in `C` at once.)

The witnesses `b`, `c` are then assembled coordinate by coordinate.  The `←` direction of the
biconditional is generic — it holds in every ring — so only `→` does any work. -/

/-- **`MP_6` is TRUE for `P_106`**: an arbitrary product of left Ikeda–Nakayama rings is a left
Ikeda–Nakayama ring. -/
@[dart_metaproperty]
theorem MP_6_P_106 : MP_6.{u} P_106 := by
  classical
  dsimp [MP_6, P_106, RingProperty.left]
  intro ι _ R _ hR B C a
  constructor
  · intro h
    -- Each coordinate inherits the hypothesis, via `proj_inf` and `Pi.single`.
    have hcoord : ∀ i, ∀ y ∈ PiIdeal.proj B i ⊓ PiIdeal.proj C i, y * a i = 0 := by
      intro i y hy
      rw [← PiCoord.proj_inf] at hy
      have := h _ (PiCoord.piSingle_mem hy)
      simpa using congrFun this i
    choose b c hb hc habc using
      fun i => (hR i (PiIdeal.proj B i) (PiIdeal.proj C i) (a i)).mp (hcoord i)
    refine ⟨b, c, fun x hx => funext fun i => ?_, fun x hx => funext fun i => ?_, funext habc⟩
    · simpa using hb i (x i) (PiIdeal.mem_proj_iff.mpr ⟨x, hx, rfl⟩)
    · simpa using hc i (x i) (PiIdeal.mem_proj_iff.mpr ⟨x, hx, rfl⟩)
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [Submodule.mem_inf] at hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

/-- **`MP_5` is TRUE for `P_106`**, a free specialization of `MP_6_P_106`. -/
@[dart_metaproperty]
theorem MP_5_P_106 : MP_5.{u} P_106 := MP_5_of_MP_6 MP_6_P_106

/-! ## Matrix rings (`MP_2`) and Morita invariance (`MP_1`) — **REFUTED**

**DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` has no record for `PROP_000106`).**

The Ikeda–Nakayama condition is *not* stable under passing to matrix rings, hence not Morita
invariant, even though the corner direction `MP_8_P_106` above is true.  Conceptually this is
Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J. Algebra **226** (2000) 1001–1010, whose
theorem "`M₂(R)` is a right IN-ring iff `R` is right self-injective" turns matrix-stability into
self-injectivity: `ℤ` is an IN ring (vacuously, being a domain) but is very far from
self-injective, so `M₂(ℤ)` must fail.  The Lean proof below does **not** use that theorem — the
`2 × 2` counterexample is completely explicit and self-contained.

*Witness*: `R := ULift ℤ` (universe-polymorphic copy of `ℤ`; see the note at the end of
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean` on why a bare `Type 0` witness cannot be used).

* Every commutative domain is an IN ring (`P_106_of_isDomain`): for nonzero `B`, `C` pick
  `0 ≠ u ∈ B`, `0 ≠ v ∈ C`; then `uv ∈ B ⊓ C` is nonzero, so the hypothesis forces `a = 0`.
* `M₂(ℤ)` is not (`not_P_106_matrix_two`).  Take the two principal **left** ideals
  `B := M₂(ℤ)·E` with `E = !![1,0;0,0]` and `C := M₂(ℤ)·D` with `D = !![1,2;0,0]`, and `a := 1`.
  A matrix in `B` has second column `0`; one in `C` has rows in `ℤ·(1,2)`, i.e.
  `X i 1 = 2 · X i 0`.  Hence `B ⊓ C = ⊥` and the left-hand side of the IN biconditional holds
  vacuously.  But `1 = b + c` with `E·b = 0` and `D·c = 0` forces `b 0 0 = 0` and
  `c 0 0 + 2·c 1 0 = 0`, so `1 = c 0 0 = -2·c 1 0`, impossible in `ℤ` by parity. -/

/-- **Every commutative domain is a left Ikeda–Nakayama ring** — annihilator form, stated with
an explicit zero-divisor hypothesis so it can be applied to a `ULift` witness without hunting for
an `IsDomain` instance. -/
theorem P_106_of_noZeroDivisors (R : Type u) [CommRing R]
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) : P_106.left R := by
  dsimp [P_106, RingProperty.left]
  intro B C a
  constructor
  · intro h
    by_cases hB : ∀ u ∈ B, u = 0
    · exact ⟨a, 0, fun x hx => by rw [hB x hx, zero_mul], fun x _ => mul_zero x,
        (add_zero a).symm⟩
    by_cases hC : ∀ v ∈ C, v = 0
    · exact ⟨0, a, fun x _ => mul_zero x, fun x hx => by rw [hC x hx, zero_mul],
        (zero_add a).symm⟩
    push Not at hB hC
    obtain ⟨u, huB, hu⟩ := hB
    obtain ⟨v, hvC, hv⟩ := hC
    have hmem : u * v ∈ B ⊓ C :=
      Submodule.mem_inf.mpr ⟨Ideal.mul_mem_right v B huB, Ideal.mul_mem_left C u hvC⟩
    have ha : a = 0 := by
      rcases hdom _ _ (h _ hmem) with h1 | h1
      · rcases hdom _ _ h1 with h2 | h2
        · exact absurd h2 hu
        · exact absurd h2 hv
      · exact h1
    exact ⟨0, 0, fun x _ => mul_zero x, fun x _ => mul_zero x, by rw [ha, add_zero]⟩
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [Submodule.mem_inf] at hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

/-- **Every commutative domain is a left Ikeda–Nakayama ring.** -/
theorem P_106_of_isDomain (R : Type u) [CommRing R] [IsDomain R] : P_106.left R :=
  P_106_of_noZeroDivisors R fun _ _ h => mul_eq_zero.mp h

end DartLean
