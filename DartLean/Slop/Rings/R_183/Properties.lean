module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.Rings.R_183.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.RingProperties.P_3.Def
public import Mathlib.RingTheory.SimpleRing.Matrix
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.Regular.ArtinianStronglyPiRegular

@[expose] public section

/-! # `R_183`: ring-property facts

Proofs of `P_m` facts about `R_183` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open BlockDoubling

/-- DART records `PROP_000003` (simple) as **true** for `RING_000183`, directly.

A directed union of simple rings sharing the same `1` is simple.  Concretely: let `J` be a nonzero
two-sided ideal of the limit and pick `0 ≠ z ∈ J`.  Then `z = R_183.ι n A` for some `n` and some
`A ∈ M_{2^n}(ℚ)`, and `A ≠ 0` because `R_183.ι n` is injective.  The preimage
`TwoSidedIdeal.comap (R_183.ι n) J` is a two-sided ideal of `M_{2^n}(ℚ)` containing `A ≠ 0`, and
`M_{2^n}(ℚ)` is simple (`IsSimpleRing.matrix`, since `ℚ` is a division ring), so it contains `1`.
Hence `1 = R_183.ι n 1 ∈ J` and `J = ⊤`. -/
@[dart_ring_property]
theorem P_3_R_183 : P_3 R_183 := by
  dsimp [P_3]
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J ↦ ?_
  rw [or_iff_not_imp_left, ← J.one_mem_iff]
  intro hJ
  obtain ⟨z, hzJ, hz0 : z ≠ 0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hJ : ⊥ < J)
  obtain ⟨n, A, rfl⟩ := R_183.exists_ι z
  have hA : A ≠ 0 := fun h ↦ hz0 (by rw [h, map_zero])
  have hmem : A ∈ TwoSidedIdeal.comap (R_183.ι n) J := (TwoSidedIdeal.mem_comap (R_183.ι n)).mpr hzJ
  have h1 : (1 : Mat n) ∈ TwoSidedIdeal.comap (R_183.ι n) J :=
    IsSimpleRing.one_mem_of_ne_zero_mem _ hA hmem
  have := (TwoSidedIdeal.mem_comap (R_183.ι n)).mp h1
  rwa [map_one] at this

end

section

/-- DART records `PROP_000014` (von Neumann regular) as **true** for `RING_000183`, directly.

Every element comes from some `M_{2^n}(ℚ)`, which is semisimple (`IsSemisimpleRing (Matrix n n R)`)
hence von Neumann regular; the weak inverse transports along the ring hom `R_183.ι n`.  See
`R_183_isVonNeumannRegular`. -/
@[dart_ring_property]
theorem P_14_R_183 : P_14 R_183 := by
  dsimp [P_14]
  exact R_183_isVonNeumannRegular

end

section

open BlockDoubling

/-- DART records `PROP_000045` (strongly π-regular) as **true** for `RING_000183`, directly.

Strong π-regularity is a *finitary* condition on one element at a time, so it passes to a direct
limit: an element of the limit is `R_183.ι n A` for some matrix `A ∈ M_{2^n}(ℚ)`, and
`M_{2^n}(ℚ)` is a finite-dimensional `ℚ`-algebra, hence Artinian as a `ℚ`-module, hence strongly
π-regular (`isStronglyPiRegular_of_isArtinian`).  Applying the ring hom `R_183.ι n` to the witness
identity `Aⁿ = Aⁿ⁺¹ * Y` gives the identity in the limit.

(The limit itself is *not* Artinian — it is not even semisimple — so this really is the
"each element already lives at a finite stage" argument, not an ascent of Artinianness.) -/
@[dart_ring_property]
theorem P_45_R_183 : P_45 R_183 := by
  dsimp [P_45]
  intro z
  obtain ⟨n, A, rfl⟩ := R_183.exists_ι z
  obtain ⟨k, Y, hk, hY⟩ := isStronglyPiRegular_of_isArtinian ℚ A
  refine ⟨k, R_183.ι n Y, hk, ?_⟩
  rw [← map_pow, ← map_pow, ← map_mul, hY]

end

section

open BlockDoubling Matrix

namespace R_183

/-- Transposition on each level `M_{2^n}(ℚ)` commutes with the block-doubling structure maps
(`BlockDoubling.matHom_transpose`), so it descends to the direct limit. -/
noncomputable def starMap : R_183 → R_183 :=
  DirectLimit.map (fun i j h ↦ matHom i j h) (fun i j h ↦ matHom i j h)
    (fun _ A ↦ Aᵀ) (fun i j h A ↦ matHom_transpose i j h A)

@[simp] theorem starMap_ι (n : ℕ) (A : Mat n) : starMap (ι n A) = ι n Aᵀ := rfl

end R_183

/-- `R_183` carries an involution: the transpose. -/
@[instance_reducible]
noncomputable def R_183_starRing : StarRing R_183 where
  star := R_183.starMap
  star_involutive := by
    intro z
    obtain ⟨n, A, rfl⟩ := R_183.exists_ι z
    rw [R_183.starMap_ι, R_183.starMap_ι, Matrix.transpose_transpose]
  star_mul := by
    intro x y
    obtain ⟨n, A, B, rfl, rfl⟩ := R_183.exists_ι₂ x y
    change R_183.starMap (_ * _) = R_183.starMap _ * R_183.starMap _
    rw [← map_mul, R_183.starMap_ι, R_183.starMap_ι, R_183.starMap_ι, ← map_mul,
      Matrix.transpose_mul]
  star_add := by
    intro x y
    obtain ⟨n, A, B, rfl, rfl⟩ := R_183.exists_ι₂ x y
    change R_183.starMap (_ + _) = R_183.starMap _ + R_183.starMap _
    rw [← map_add, R_183.starMap_ι, R_183.starMap_ι, R_183.starMap_ι, ← map_add,
      Matrix.transpose_add]

/-- DART records `PROP_000163` (involutive) as **true** for `RING_000183`, directly.

The transpose is an anti-automorphism of each `M_{2^n}(ℚ)` and commutes with the block-doubling
embeddings `A ↦ [[A,0],[0,A]]` (`BlockDoubling.dbl_transpose`), so it descends to an involution of
the limit.  (Over `ℚ` the conjugate transpose is the transpose, the entrywise star being trivial.)
-/
@[dart_ring_property]
theorem P_163_R_183 : P_163 R_183 := by
  dsimp [P_163]
  exact ⟨R_183_starRing⟩

end

end DartLean
