module

public import DartLean.Slop.RingProperties.P_49.Def
public import DartLean.Slop.Endomorphism.KaplanskyCenter
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Rings.R_100110.Koethe
public import DartLean.Slop.Products.PiNilpotencyIndex
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Hand-written refutations for `P_49` (Zorn) -/

namespace DartLean

/-- `PROP_000049` does not pass to the centre (`METAPROP_000010`). DART-unrecorded. Witness:
Kaplansky's ring `R = F + A·1 ⊆ End_K(K^(ℕ))` (Lam, GTM 131, (11.21)) with `Z(R) ≅ A`
(`KaplanskyCenter`), `A = ℤ_(2) ⊆ ℚ`: every nonzero left ideal of `R` contains a rank-one idempotent
and `J(R) = 0`, while `2 ∈ J(ℤ_(2))` is not nilpotent. -/
@[dart_metaproperty]
theorem not_MP_10_P_49.{u} : ¬ MP_10.{u} P_49 :=
  KaplanskyCenter.not_MP_10 KaplanskyCenter.Z2
    (P_49.ulift_iff.mpr (KaplanskyCenter.P_49_kap KaplanskyCenter.Z2))
    (fun h => KaplanskyCenter.not_P_49_Z2 (P_49.ulift_iff.mp h))

section

universe u

/-- **Every finite commutative ring is semipotent (`P_48`).**

Given a left ideal `I ⊄ J(R)`, pick `x ∈ I \ J(R)`.  Finiteness makes the powers of `x` repeat,
`xᵐ = x^{m+p}` with `m, p > 0` (`PiNilIndex.exists_pow_eq_pow_add`), and iterating gives
`xᵐ = x^{m + m·p}`; then `n := m·p` satisfies `xⁿ · xⁿ = xⁿ`, i.e. `xⁿ` is **idempotent**.  It lies
in `I` because `n ≥ 1` and `I` is a left ideal, and it is nonzero because `xⁿ = 0` would make `x`
nilpotent, hence a member of `J(R)` (commutativity is used only here, via
`PiNilIndex.mem_jacobson_of_isNilpotent`) — contradicting `x ∉ J(R)`. -/
theorem P_48_of_finite_comm (R : Type u) [CommRing R] [Finite R] : P_48.left R := by
  intro I hI
  obtain ⟨x, hxI, hxJ⟩ : ∃ x ∈ I, x ∉ Ring.jacobson R := by
    by_contra hc
    push Not at hc
    exact hI hc
  obtain ⟨m, p, hm, hp, hmp⟩ := PiNilIndex.exists_pow_eq_pow_add x
  have hkey : x ^ m = x ^ (m + m * p) := PiNilIndex.pow_eq_pow_add_mul hmp m
  have hnm : m ≤ m * p := Nat.le_mul_of_pos_right m hp
  obtain ⟨n, hn⟩ : ∃ n, n = m * p := ⟨_, rfl⟩
  rw [← hn] at hkey hnm
  have hidem : IsIdempotentElem (x ^ n) := by
    change x ^ n * x ^ n = x ^ n
    calc x ^ n * x ^ n = x ^ (n - m) * x ^ (m + n) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ = x ^ (n - m) * x ^ m := by rw [← hkey]
      _ = x ^ n := by rw [← pow_add]; congr 1; omega
  have hmem : x ^ n ∈ I := by
    have hsplit : x ^ n = x ^ (n - 1) * x := by rw [← pow_succ]; congr 1; omega
    rw [hsplit]
    exact I.mul_mem_left _ hxI
  refine ⟨x ^ n, hmem, hidem, fun h0 => hxJ ?_⟩
  exact PiNilIndex.mem_jacobson_of_isNilpotent ⟨n, h0⟩

/-- Each `ℤ/2^{i+1}` is a Zorn ring: it is finite and commutative, so `P_48_of_finite_comm`
applies, and its radical is nilpotent, a fortiori nil. -/
theorem P_49_nilFactor (i : PiNilIndex.NilIdx.{u}) : P_49.left (PiNilIndex.NilFactor.{u} i) :=
  ⟨P_48_of_finite_comm _, fun _ hx =>
    PiNilIndex.isNilpotent_of_mem (IsArtinianRing.isNilpotent_jacobson _) hx⟩

/-- **`∏_{i ∈ ℕ} ℤ/2^{i+1}` is not a Zorn ring**: `(2)ᵢ` lies in its radical
(`PiNilIndex.twoElt_mem_jacobson`) and is not nilpotent, its `n`-th power surviving in every
coordinate `i ≥ n`.  (The `I₀` conjunct is in fact *true* for this product, by `P_48_pi`.) -/
theorem not_P_49_nilProd : ¬ P_49.left PiNilIndex.NilProd.{u} := fun h =>
  PiNilIndex.not_isNilpotent_twoElt (h.2 _ PiNilIndex.twoElt_mem_jacobson)

/-- **Arbitrary products — REFUTED**, by the unbounded-nilpotency-degree family `PiNilpotencyIndex`. -/
@[dart_metaproperty]
theorem not_MP_6_P_49 : ¬ MP_6.{u} P_49 := fun h =>
  not_P_49_nilProd (h PiNilIndex.NilFactor.{u} P_49_nilFactor)

/-! ## Matrix rings and Morita invariance (`MP_2`/`MP_1`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000049`); **settled**.  **Each of `MP_1 P_49` and `MP_2 P_49` is *equivalent
to Köthe's conjecture***, exactly as for `P_22` (see `not_MP_2_P_22`) — and the conjecture is **false**, so both cells are **false**: `not_MP_2_P_49` /
`not_MP_1_P_49` below.

The disproof of Köthe's conjecture is vendored and rechecked in this repository
(`DartLean/Slop/Rings/R_100110/KoetheResolution.lean`, `DartLean/Slop/Rings/R_100110/KoetheLocal.lean`); the reduction to
these two cells is `DartLean.Koethe.exists_nilRadical_witness` (`DartLean/Slop/Rings/R_100110/Koethe.lean`).
The field-hull argument spelled out in the `(MP_2 P_49 ⟹ Köthe)` bullet below is what is actually
formalized, and no hull has to be built: the counterexample ring **is** the field hull
`k · 1 ⊕ N` of its nil ideal, `k = AlgebraicClosure (ULift (ZMod 2))`, hence local.  Its
end-to-end statement merely forgets this, so `DartLean/Slop/Rings/R_100110/KoetheLocal.lean` re-assembles the
counterexample once from the vendored internals keeping the conjunct `∀ x, x ∈ N ∨ IsUnit x`.

**The `I₀` conjunct is free; only the nil-radical conjunct is at issue.**  `P_49 R` is
`P_48 R ∧ (J(R) nil)`, and `MP_2 P_48` is already **true** and formalized (`MP_2_P_48`,
`P_48/Meta.lean`, resting on `MatrixSemipotent.isSemipotentRing_matrix`).  Since
`J(Mₙ R) = Mₙ(J R)` (`ring_jacobson_matrix`, `DartLean/Slop/Radicals/MatrixJacobson.lean`), `MP_2 P_49`
says precisely: *`N` nil ⟹ `Mₙ(N)` nil*, for every ideal `N` arising as a nil Jacobson radical.

* **(Köthe ⟹ `MP_2 P_49`).**  Krempa (independently Sands) proved that Köthe's conjecture is
  **equivalent** to "`Mₙ(N)` is nil for every nil ring `N`", already for `n = 2`.  [J. Krempa,
  *Logical connections between some open problems concerning nil rings*, Fund. Math. **76** (1972)
  121–130; A. D. Sands (1973).  Listed as items 2 and 3 of Thm. 2, p. 160, of A. Smoktunowicz,
  *On some results related to Köthe's conjecture*, Serdica Math. J. **27** (2001) 159–170; also Lam, *A First Course in Noncommutative
  Rings*, 2nd ed., GTM **131**, §10 (10.28).]  Given Köthe, take `N := J(R)` for a Zorn `R`: then
  `J(Mₙ R) = Mₙ(N)` is nil, and `P_48 (Mₙ R)` is `MP_2_P_48`.
* **(`MP_2 P_49` ⟹ Köthe).**  The `P_22` wall uses the Dorroh extension `R = ℤ ⊕ N` here; that
  hull is **not** available for `P_49`, because `ℤ ⊕ N` is *not* semipotent — its only idempotents
  are `0` and `1` (if `e = (m,x)` then `m² = m`; `m = 0` forces `x` idempotent and nil, `m = 1`
  forces `x = -x²` and `x` nil), so the left ideal `2R + N ⊄ J(R) = N` contains no nonzero
  idempotent.  **Use a field hull instead.**  Let `F` be `ℚ` or `𝔽_p` and let `N` be a nil
  `F`-algebra (without `1`).  In `R := F·1 ⊕ N`: `N` is a nil ideal so `N ⊆ J(R)`, and
  `R/N ≅ F` gives `J(R) ⊆ N`, hence `J(R) = N` is nil; and `R` is **local** with residue field `F`,
  so every left ideal `L ⊄ J(R)` contains a unit and equals `R ∋ 1 ≠ 0` — i.e. `R` is semipotent.
  So `R` is a Zorn ring.  Applying `MP_2 P_49` at `n = 2` gives `M₂(N) = M₂(J R) = J(M₂ R)` nil.
  That is Krempa's condition **for algebras over a field**, and Köthe's conjecture reduces to
  exactly that class: P. Kálnai & J. Žemlička, *Self-injective von Neumann regular rings and
  Köthe's Conjecture*, arXiv:1912.12159v2, **Cor. 1.9** (p. 4) — Köthe holds iff no countably
  generated `F`-algebra has two nil right ideals with non-nil sum, for `F = ℚ` or `F = 𝔽_p` —
  refining Krempa's own field reduction (ibid., citing [Krempa 1972, Thm. 6]).

**And `MP_1` is the same question.**  `MP_1 P_49 → MP_2 P_49` by the generic bridge `MP_2_of_MP_1`
(`DartLean/RingMetaProperty.lean`), and `MP_2 P_49 → MP_1 P_49` by `MP_1_of_MP_2_and_MP_8`
together with the already-proved `MP_8_P_49` above.  So
`MP_1 P_49 ↔ MP_2 P_49 ↔ Köthe's conjecture`.

**Contrast with the neighbours.**  `P_47`/`P_48` (`I₀`, semipotent) *are* matrix-stable, and so are
`P_21` (nilpotent radical) and `P_97` (T-nilpotent radical).  It is exactly the elementwise *nil*
condition on `J(R)` — the one extra clause that turns `P_48` into `P_49` — that carried the whole
open problem, just as for `P_22`. -/

/-- **Matrix rings — REFUTED.**

The witness `DartLean.Koethe.exists_nilRadical_witness` is the counterexample ring itself, the
field hull `S = k · 1 ⊕ N` of the nil ring `N` for which Krempa's matrix form fails.  `S` is
local, hence semipotent, and `J(S) = N` is nil, so `P_49 S` holds; but `J(M₂(S)) = M₂(N)` is not
nil, so `P_49 (M₂ S)` fails in its nil-radical conjunct (its `P_48` conjunct does hold, by
`MP_2_P_48`). -/
@[dart_metaproperty]
theorem not_MP_2_P_49 : ¬ MP_2.{u} P_49 := by
  dsimp [MP_2, P_49, RingProperty.left]
  intro h
  obtain ⟨S, _, hnil, hsemi, hfail⟩ := Koethe.exists_nilRadical_witness.{u}
  exact hfail (h 2 two_pos ⟨hsemi, hnil⟩).2

/-! ## Power series rings (`MP_14`) — REFUTED

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000049`).

`MP_14 P_49` is **false** for every nontrivial base ring, and the failure is in the *nil clause*,
not the `P_48` clause (which does survive — `MP_14_P_48`).  This is the column's standing dual
rule: `X ∈ J(R⟦X⟧)` always (`X_mem_jacobson_powerSeries`, since `1 + gX` has a unit constant
coefficient), while `X` is not nilpotent, so `J(R⟦X⟧)` is never nil.  Any property that demands a
small radical dies here, exactly as `P_6` (semiprimitive), `P_21` (nilpotent radical), `P_22` (nil
radical), `P_97` (T-nilpotent radical), `P_20`, `P_28`, `P_82` and `P_128` already do.

A field is the witness: `J = ⊥` is nil and every left ideal not inside `⊥` is the whole ring, so
`1` is the required nonzero idempotent.

Contrast `P_146` (potent = `P_48 ∧ lift/rad`), the *other* conjunctive strengthening of `P_48`,
whose second conjunct is a lifting condition rather than a smallness condition and which is
therefore `MP_14`-**true** (`MP_14_P_146`).  `METAPROP_000012` is DART-recorded false for both. -/

/-- A field is a Zorn ring: `J = ⊥` is nil, and a left ideal `I ⊄ ⊥` is all of the field, so it
contains the nonzero idempotent `1`. -/
theorem P_49_qWitness : P_49.left QWitness.{u} := by
  dsimp [P_49, RingProperty.left]
  rw [QWitness.jacobson_eq_bot]
  refine ⟨?_, fun x hx => ?_⟩
  · intro I hI
    rw [QWitness.jacobson_eq_bot] at hI
    have hne : I ≠ ⊥ := fun hb => hI (le_of_eq hb)
    have htop : I = ⊤ := (Ideal.eq_bot_or_top I).resolve_left hne
    exact ⟨1, htop ▸ Submodule.mem_top, IsIdempotentElem.one, one_ne_zero⟩
  · rw [show x = 0 from hx]
    exact IsNilpotent.zero

end

end DartLean
