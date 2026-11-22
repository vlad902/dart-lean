module

public import DartLean.Slop.Rings.R_145.Def
public import DartLean.Slop.Rings.R_145.Subsets

@[expose] public section

/-!
# `RING_000147` — the square of a torch ring

DART: *Let `S` be `R_145`.  The desired ring is `R = S × S`.*  DART records no citation; the
parent `R_145` is Shores–Wiegand, Example 4.5 (J. Algebra **32** (1974), p. 166).

DART records no dimensions and no subsets for this ring.

`R_147 prm = R_145 prm × R_145 prm` carries `R_145`'s family parameter `prm : R_144.Param`.

Proved here:

* `R_147_exists_central_isIdempotentElem` — `(1, 0)` is a central idempotent different from `0`
  and `1`, so `R_147` is not directly irreducible (`PROP_000038 = false`);
* `R_147_not_isReduced` — `PROP_000010 = false`;
* `R_147_jacobson_ne_bot` — the nonzero nilpotents of `R_145` sit in the Jacobson radical, so
  `R_147` is not semiprimitive (`PROP_000006 = false`).
-/

noncomputable section

namespace DartLean

variable {prm : R_144.Param}

/-- `R_147` is indexed by `R_144`'s parameters. -/
abbrev R_147.Param := R_144.Param

/-- **`RING_000147`** — `R_145 × R_145`. -/
@[implicit_reducible]
def R_147 (prm : R_147.Param) : Type := R_145 prm × (R_145 prm)

instance : CommRing (R_147 prm) := by unfold R_147; infer_instance

instance : Nontrivial (R_147 prm) := by unfold R_147; infer_instance

/-- `(1, 0)` is a central idempotent of `R_147` distinct from `0` and `1`. -/
theorem R_147_exists_central_isIdempotentElem :
    ∃ e : R_147 prm, IsIdempotentElem e ∧ (∀ x : R_147 prm, e * x = x * e) ∧ e ≠ 0 ∧ e ≠ 1 := by
  refine ⟨((1 : R_145 prm), (0 : R_145 prm)), ?_, fun x => mul_comm _ _, ?_, ?_⟩
  · change (((1 : R_145 prm), (0 : R_145 prm)) : R_145 prm × (R_145 prm)) * ((1, 0)) = (1, 0)
    simp
  · intro h
    exact one_ne_zero (congrArg Prod.fst h)
  · intro h
    exact zero_ne_one (congrArg Prod.snd h)

/-- A nonzero nilpotent of `R_147`, inherited from `R_145`. -/
theorem R_147_exists_nilpotent : ∃ z : R_147 prm, z ≠ 0 ∧ IsNilpotent z := by
  obtain ⟨z, hz0, n, hn⟩ := R_145_exists_nilpotent
  refine ⟨((z, 0) : R_145 prm × (R_145 prm)), ?_, n + 1, ?_⟩
  · intro h
    exact hz0 (congrArg Prod.fst h)
  · change ((z, (0 : R_145 prm)) : R_145 prm × (R_145 prm)) ^ (n + 1) = 0
    rw [Prod.pow_mk, pow_succ, hn, zero_mul, zero_pow (Nat.succ_ne_zero n)]
    rfl

theorem R_147_not_isReduced : ¬ IsReduced (R_147 prm) := by
  intro h
  obtain ⟨z, hz0, hz⟩ := R_147_exists_nilpotent
  exact hz0 (h.eq_zero z hz)

/-- **`R_147` is not Noetherian** (DART's `PROP_000064 = false`): `R_145` is a quotient of it. -/
theorem R_147_not_isNoetherianRing : ¬ IsNoetherianRing (R_147 prm) := by
  intro h
  refine R_145_not_isNoetherianRing (prm := prm) ?_
  have : IsNoetherianRing (R_145 prm × (R_145 prm)) := h
  exact isNoetherianRing_of_surjective (R_145 prm × (R_145 prm)) (R_145 prm) (RingHom.fst
      (R_145 prm) (R_145 prm))
    (fun r => ⟨(r, 0), rfl⟩)

/-- The idempotents of `R_147 = R_145 × R_145` are the four elements `(0,0)`, `(0,1)`, `(1,0)`,
`(1,1)`, since `R_145` has only the idempotents `0` and `1`. -/
theorem R_147_idempotents_subset :
    idempotents (R_147 prm) ⊆ ({((0 : R_145 prm), (0 : R_145 prm)), (0, 1), (1, 0), (1, 1)} : Set
        (R_147 prm)) := by
  intro z hz
  have hzz : (z : R_145 prm × (R_145 prm)) * z = z := hz
  have h1 : z.1 ∈ idempotents (R_145 prm) := by
    change z.1 * z.1 = z.1
    exact congrArg Prod.fst hzz
  have h2 : z.2 ∈ idempotents (R_145 prm) := by
    change z.2 * z.2 = z.2
    exact congrArg Prod.snd hzz
  rw [R_145_idempotents_eq] at h1 h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 ⊢
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Or.inl (Prod.ext h1 h2))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext h1 h2)))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext h1 h2)))

theorem R_147_idempotents_finite : (idempotents (R_147 prm)).Finite :=
  Set.Finite.subset (Set.toFinite _) R_147_idempotents_subset

/-- The canonical surjection `R_147 = R_145 × R_145 ↠ R_145 ↠ R_144`. -/
def proj147 (prm : R_144.Param) : R_147 prm →+* R_144 prm :=
  (TrivSqZeroExt.fstHom (R_144 prm) (R_144 prm) (Mod145 prm)).toRingHom.comp (RingHom.fst
      (R_145 prm) (R_145 prm))

theorem proj147_surjective : Function.Surjective (proj147 prm) :=
  fun r => ⟨((TrivSqZeroExt.inl r : R_145 prm), (0 : R_145 prm)), rfl⟩

/-- `R_147` is **not `π`-regular** (DART's `PROP_000046 = false`): it maps onto the domain
`R_144`, and a `π`-regular commutative domain is a field, whereas `x ∈ R_144` is a nonzero
nonunit. -/
theorem R_147_not_piRegular :
    ¬ ∀ a : R_147 prm, ∃ (x : R_147 prm) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n := by
  intro h
  obtain ⟨a, ha⟩ := proj147_surjective (x_R144 prm)
  obtain ⟨y, n, hn, hy⟩ := h a
  have key : x_R144 prm ^ n * proj147 prm y * x_R144 prm ^ n = x_R144 prm ^ n := by
    have hc := congrArg (proj147 prm) hy
    simpa [map_mul, map_pow, ha] using hc
  have hxn : x_R144 prm ^ n ≠ 0 := pow_ne_zero n x_R144_ne_zero
  have hfac : x_R144 prm ^ n * (proj147 prm y * x_R144 prm ^ n - 1) = 0 := by linear_combination key
  have h2 : proj147 prm y * x_R144 prm ^ n = 1 := by
    rcases mul_eq_zero.mp hfac with h3 | h3
    · exact absurd h3 hxn
    · linear_combination h3
  have hu : IsUnit (x_R144 prm ^ n) :=
    isUnit_iff_exists_inv'.mpr ⟨proj147 prm y, h2⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, mul_comm] at hu
  exact R_144_x_not_isUnit (isUnit_of_mul_isUnit_left hu)

/-- `R_147` is not semiprimitive: its nilradical is nonzero and sits inside the Jacobson
radical. -/
theorem R_147_jacobson_ne_bot : Ring.jacobson (R_147 prm) ≠ ⊥ := by
  obtain ⟨z, hz0, hz⟩ := R_147_exists_nilpotent
  intro h
  have hmem : z ∈ Ring.jacobson (R_147 prm) := nilradical_le_jacobson (R_147 prm) hz
  rw [h] at hmem
  exact hz0 (by simpa using hmem)

attribute [dart_ring] R_147

end DartLean
