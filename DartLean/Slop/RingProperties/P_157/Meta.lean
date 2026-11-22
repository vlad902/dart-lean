module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Products.PiPrincipalIdeal

@[expose] public section

namespace DartLean

universe u

/-! # Metaproperties of `P_157` (UGP ring, the unique generator property)

DART records only three facts for `PROP_000157`, all **false**: `METAPROP_000001` (Morita),
`METAPROP_000002` (matrix rings, relation 196) and `METAPROP_000003` (subrings, relation 18).

This file adds the two **corner** metaproperties, both DART-unrecorded and both **true**. -/

/-! ## Corners (`MP_7`, `MP_8`)

**DART-unrecorded (`METAPROP_000007` / `METAPROP_000008` have no record for `PROP_000157`).**

*Every* corner `eRe` of a left-UGP ring is left UGP — no fullness is needed, so this is `MP_7`
and `MP_8` comes free.

The proof is engine 6 (the **Peirce completion** `x ↦ x + (1 − e)`) run in both directions, and
the interesting half is the *return* trip.  Given `a, b ∈ eRe` with `(eRe)a = (eRe)b`, the
completions `ã = a + (1−e)`, `b̃ = b + (1−e)` satisfy `Rã = Rb̃` in `R`, because a corner witness
`a = σb` completes to `ã = (σ + (1−e)) b̃` on the nose.  So `P_157 R` hands us a unit `U` of `R`
with `ã = U b̃`, and `a = (eUe) b` follows by truncating.  What is *not* automatic is that the
truncation `eUe` is a unit of `eRe` — and here the completion pays off a second time:

* right-multiplying `ã = U b̃` by `1 − e` gives **`U(1 − e) = 1 − e`** (because
  `ã(1−e) = b̃(1−e) = 1−e`), i.e. the Peirce block `eU(1−e)` vanishes and `(1−e)U(1−e) = 1−e`.
  So `U = eUe + q + (1−e)` with `q := (1−e)Ue`, a **block lower-triangular** matrix whose
  lower-right block is the identity of `(1−e)R(1−e)`.
* `q² = 0` and `Uq = U(1−e)Ue = q`, so `U(1 − q) = U − q = eUe + (1−e)`.  Since `1 − q` is a unit
  (inverse `1 + q`), the completion `eUe + (1−e)` is a unit of `R`, and
  `Corner.isUnit_of_isUnit_addOneSub` truncates that to a unit of `eRe`.

That last step is the elementary form of "a block-triangular matrix with invertible diagonal
blocks is invertible", specialized to the Peirce decomposition `R = eRe ⊕ eR(1−e) ⊕ (1−e)Re ⊕
(1−e)R(1−e)`.

**Consistency with DART's own data.**  DART records `MP_1` and `MP_2` **false** for
`PROP_000157`; since `MP_1 ↔ MP_2 ∧ MP_8` and `MP_8` is true, the Morita failure is entirely on
the *matrix* leg — the same true-corner/false-matrix split as `P_7`, `P_92`, `P_98`, `P_104`,
`P_105`, `P_155`.  Note that the *other* matrix direction does hold and is a special case of the
theorem below: `Mₙ(A)` UGP `⟹` `A` UGP, via the full idempotent `E₁₁` (the classical
"complete `a` to `diag(a, 1, …, 1)`" argument, which is exactly the Peirce completion above).

Background on the property itself: it is DART's noncommutative form of "associates are unit
multiples" (D. D. Anderson, M. Axtell, S. J. Forman, J. Stickles, *When are associates unit
multiples?*, Rocky Mountain J. Math. **34** (2004) 811–828).  Not every ring is UGP — over the
commutative ring `A = k[x,y,z]/(x − xyz)` one has `Ax = A(xy)` while `x` is not a unit multiple of
`xy` (restrict to the components `x = 0` and `yz = 1` of `Spec A`: a unit `u` with `x = u·xy`
must be a constant on the first and `y⁻¹` on the second, which disagree on the overlap).  A useful sufficient condition: **stable range 1
implies UGP** (from `a = σb`, `b = τa` one gets `b(1 − στ) = 0` in the right-handed form, and
`σ + (1 − στ)y` is the required unit). -/

namespace P157

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- The Peirce completion `x ↦ x + (1 − e)` turns a witness `a = σ b` inside the corner into the
witness `ã = (σ + (1 − e)) b̃` upstairs: the three cross terms `σ(1−e)`, `(1−e)b` and
`(1−e)(1−e) − (1−e)` all vanish. -/
theorem addOneSub_mul (σ b : he.Corner) :
    Corner.addOneSub he σ * Corner.addOneSub he b = Corner.addOneSub he (σ * b) := by
  have h1 : σ.val * (1 - e) = 0 := by rw [mul_sub, mul_one, Corner.val_mul he σ, sub_self]
  have h2 : (1 - e) * b.val = 0 := by rw [sub_mul, one_mul, Corner.mul_val he b, sub_self]
  have h3 : (1 - e) * (1 - e) = 1 - e := by
    rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one, one_mul, he.eq]
    abel
  change (σ.val + (1 - e)) * (b.val + (1 - e)) = σ.val * b.val + (1 - e)
  rw [add_mul, mul_add, mul_add, h1, h2, h3]
  abel

end P157

/-- **`MP_7` for `PROP_000157` (UGP)** — DART-unrecorded.  Every corner of a
left-UGP ring is left UGP; no fullness hypothesis. -/
@[dart_metaproperty]
theorem MP_7_P_157 : MP_7 P_157 := by
  dsimp [MP_7, P_157, RingProperty.left]
  intro R _ e he hR a b hab
  have he1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  -- unpack `(eRe)a = (eRe)b` into the two witnesses
  obtain ⟨σ, hσ⟩ : ∃ σ : he.Corner, a = σ * b :=
    Set.ext_iff.mp hab a |>.mp ⟨1, (one_mul a).symm⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : he.Corner, b = τ * a :=
    Set.ext_iff.mp hab b |>.mpr ⟨1, (one_mul b).symm⟩
  -- push up to `R` via the Peirce completion
  have hsets : {x : R | ∃ r : R, x = r * Corner.addOneSub he a}
      = {x : R | ∃ r : R, x = r * Corner.addOneSub he b} := by
    have hAB : Corner.addOneSub he a = Corner.addOneSub he σ * Corner.addOneSub he b := by
      rw [P157.addOneSub_mul he σ b, ← hσ]
    have hBA : Corner.addOneSub he b = Corner.addOneSub he τ * Corner.addOneSub he a := by
      rw [P157.addOneSub_mul he τ a, ← hτ]
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * Corner.addOneSub he σ, by rw [mul_assoc, ← hAB]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * Corner.addOneSub he τ, by rw [mul_assoc, ← hBA]⟩
  obtain ⟨U, hU, hUA⟩ := hR _ _ hsets
  -- `U` fixes `1 - e` on the right, so its Peirce block `eU(1-e)` vanishes
  have hone : ∀ q : he.Corner, Corner.addOneSub he q * (1 - e) = 1 - e := by
    intro q
    have h1 : q.val * (1 - e) = 0 := by rw [mul_sub, mul_one, Corner.val_mul he q, sub_self]
    have h3 : (1 - e) * (1 - e) = 1 - e := by
      rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one, one_mul, he.eq]; abel
    change (q.val + (1 - e)) * (1 - e) = 1 - e
    rw [add_mul, h1, h3, zero_add]
  have hUe : U * (1 - e) = 1 - e := by
    have h : Corner.addOneSub he a * (1 - e) = U * Corner.addOneSub he b * (1 - e) := by
      rw [← hUA]
    rw [hone a, mul_assoc, hone b] at h
    exact h.symm
  -- the strictly-lower Peirce block `q = (1-e)Ue` is square-zero and is absorbed by `U`
  have hq2 : ((1 - e) * U * e) * ((1 - e) * U * e) = 0 := by
    calc (1 - e) * U * e * ((1 - e) * U * e)
        = (1 - e) * U * (e * (1 - e)) * U * e := by noncomm_ring
      _ = 0 := by rw [he1]; simp
  have hUq : U * ((1 - e) * U * e) = (1 - e) * U * e := by
    rw [← mul_assoc, ← mul_assoc, hUe]
  -- `U (1 - q) = U - q` is the Peirce completion of `eUe`
  have hsplit : U - (1 - e) * U * e = Corner.addOneSub he (Corner.proj he U) := by
    have h1 : e * U * (1 - e) = 0 := by rw [mul_assoc, hUe, he1]
    have h2 : (1 - e) * U * (1 - e) = 1 - e := by
      rw [mul_assoc, hUe, sub_mul, mul_sub, mul_sub, mul_one, mul_one, one_mul, he.eq]; abel
    have hdecomp : U = e * U * e + (1 - e) * U * e + (1 - e) := by
      have hd : U = e * U * e + e * U * (1 - e) + ((1 - e) * U * e + (1 - e) * U * (1 - e)) := by
        noncomm_ring
      rw [h1, h2] at hd
      exact hd.trans (by abel)
    rw [Corner.addOneSub, Corner.proj_val]
    calc U - (1 - e) * U * e
        = (e * U * e + (1 - e) * U * e + (1 - e)) - (1 - e) * U * e := by rw [← hdecomp]
      _ = e * U * e + (1 - e) := by abel
  have hunitq : IsUnit (1 - (1 - e) * U * e) := by
    refine ⟨⟨1 - (1 - e) * U * e, 1 + (1 - e) * U * e, ?_, ?_⟩, rfl⟩
    · rw [sub_mul, one_mul, mul_add, mul_one, hq2]; abel
    · rw [add_mul, one_mul, mul_sub, mul_one, hq2]; abel
  have hunit : IsUnit (Corner.addOneSub he (Corner.proj he U)) := by
    rw [← hsplit, show U - (1 - e) * U * e = U * (1 - (1 - e) * U * e) by
      rw [mul_sub, mul_one, hUq]]
    exact hU.mul hunitq
  refine ⟨Corner.proj he U, Corner.isUnit_of_isUnit_addOneSub he hunit, Subtype.ext ?_⟩
  -- and the truncation is the required left factor
  have hfin : e * Corner.addOneSub he a = e * (U * Corner.addOneSub he b) := by
    rw [← hUA]
  have hea : e * Corner.addOneSub he a = a.val := by
    rw [Corner.addOneSub, mul_add, Corner.mul_val he a, he1, add_zero]
  have heb : e * (U * Corner.addOneSub he b) = e * U * e * b.val := by
    rw [Corner.addOneSub, mul_add, mul_add, hUe, he1, add_zero, ← mul_assoc,
      mul_assoc (e * U) e b.val, Corner.mul_val he b]
  rw [hea, heb] at hfin
  exact hfin

/-- **`MP_8` for `PROP_000157` (UGP)** — DART-unrecorded.  Free specialization of
the fullness-free `MP_7_P_157`. -/
@[dart_metaproperty]
theorem MP_8_P_157 : MP_8 P_157 := MP_8_of_MP_7 MP_7_P_157

/-! ### Products (`MP_5`/`MP_6`) — **TRUE, and true for arbitrary products**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000157`). -/

/-- **An arbitrary product of left-UGP rings is left UGP.**

The one thing to check is that the hypothesis `(∏ᵢRᵢ)·a = (∏ᵢRᵢ)·b` can be read coordinatewise.
A *general* ideal of an infinite product does **not** decompose that way (that is the `[Finite ι]`
hypothesis on `PiIdeal.piIdealOrderIso`), but a **principal** one does: the single coefficient
tuple witnessing membership has completely independent coordinates, so `Pi.single i s * a` is a
legitimate member of `(∏ᵢRᵢ)·a` and its `i`-th coordinate exhibits `s·aᵢ` as a multiple of `bᵢ`
(`PiPrincipal.principal_apply_eq`).

Each factor then supplies a unit `uᵢ` with `aᵢ = uᵢ bᵢ`, and `(uᵢ)ᵢ` is a unit of the product
because **units of a product ring are exactly tuples of units** (`Pi.isUnit_iff`) — true for any
index cardinality.  Only `Classical.choice` is used, never `Finite ι`.

Engine: `PiPrincipal.ugp_pi` (`DartLean/Slop/Products/PiPrincipalIdeal.lean`). -/
@[dart_metaproperty]
theorem MP_6_P_157 : MP_6.{u} P_157 := by
  dsimp [MP_6, P_157, RingProperty.left]
  intro ι _ R _ h a b hab
  exact PiPrincipal.ugp_pi (fun i => h i) a b hab

/-- **Finite products.**  The special case of `MP_6_P_157` via the generic bridge
`MP_5_of_MP_6`. -/
@[dart_metaproperty]
theorem MP_5_P_157 : MP_5.{u} P_157 := MP_5_of_MP_6 MP_6_P_157

end DartLean
