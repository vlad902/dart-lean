module

public import DartLean.Ring
public import DartLean.Slop.RingProperties.P_29.Meta
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.Products.PiCentralIdempotent
public import DartLean.Slop.Triangular.TriangularRing


@[expose] public section

universe u v

namespace DartLean

namespace TopSimple

/-! # Refutation engines for `PROP_000023` (local), `PROP_000029` (top simple)
and `PROP_000038` (directly irreducible)

All three DART properties are read off the same object, `R ⧸ J(R)`, and for the concrete rings in
the database they are almost always settled by **one surjection** onto a small ring whose radical
quotient is visibly a product.  This file collects the property-free engines.

## Local (`P_23`)

* `isLocalRing_of_surjective` / `not_isLocalRing_of_surjective` — locality passes to nonzero
  surjective images (the `RingHom` form of `MP_4_P_23`, which is stated for `TwoSidedIdeal`
  quotients only).
* `not_isLocalRing_of_add_eq_one` — the definition, unfolded: `a + b = 1` with both non-units.
* `not_isUnit_of_map` — non-unitness is detected by *any* ring hom, so "these two elements are
  non-units" never needs the unit group of the ring itself, only a convenient quotient.  Combined
  with the previous lemma this is how most of the "not local" cells are closed: two homs to two
  different residue fields, and one pair `a`, `1 - a`.
* `isLocalRing_of_divisionRing_quotient` — the converse half of "`R` local ⟺ `R ⧸ J(R)` is a
  division ring": a surjection onto a division ring whose kernel sits inside `J(R)` makes `R`
  local.

## Top simple (`P_29`)

* `not_P_29_of_surjective` — the contrapositive of `isSimpleRing_quotJacobson_of_surjective`.
* `not_P_29_prod` — a product of two nonzero rings is never top simple (DART's uniform reason for
  this column: *"`R/J(R)` is a product of two nonzero rings"*).
* `not_P_29_of_jacobson_eq_bot` — for a semiprimitive target, top simple **is** simple;
  `not_P_29_int` packages `ℤ`.
* `not_P_29_of_divisionRing_quotient` — a surjection onto a **division ring** forces a top-simple
  ring to be local, because `R ⧸ J(R)` then has that division ring as a nonzero quotient, hence is
  isomorphic to it.  This is the tool for rings whose only convenient quotient is a field
  (`RING_000157 = 𝔽₂[S₄]`, via its augmentation): "not local" upgrades to "not top simple".

## Directly irreducible (`P_38`)

* `P_38_of_idempotents_eq` — if the *only* idempotents are `0` and `1` the property is immediate.
* `not_P_38_prod` — the coordinate idempotent of a product.
-/

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

/-! ## Local rings -/

/-- Non-unitness is detected by any ring hom. -/
theorem not_isUnit_of_map (f : R →+* S) {a : R} (h : ¬ IsUnit (f a)) : ¬ IsUnit a :=
  fun hu => h (hu.map f)

/-- The definition of `IsLocalRing`, contraposed: two non-units adding to `1`. -/
theorem not_isLocalRing_of_add_eq_one {a b : R} (hab : a + b = 1)
    (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) : ¬ IsLocalRing R := by
  intro h
  rcases h.isUnit_or_isUnit_of_add_one hab with hu | hu
  · exact ha hu
  · exact hb hu

/-- **Locality passes to nonzero surjective images.**  The `RingHom` form of `MP_4_P_23`: given
`ā + b̄ = 1` downstairs, lift `ā` to `a` and take the *exact* preimage `1 - a` of `b̄`. -/
theorem isLocalRing_of_surjective (f : R →+* S) (hf : Function.Surjective f) [Nontrivial S]
    [IsLocalRing R] : IsLocalRing S := by
  refine { __ := ‹Nontrivial S›, isUnit_or_isUnit_of_add_one := fun {x y} hxy => ?_ }
  obtain ⟨a, rfl⟩ := hf x
  have hbb : f (1 - a) = y := by
    rw [map_sub, map_one]
    exact (eq_sub_of_add_eq' hxy).symm
  rw [← hbb]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := a) (b := 1 - a) (by abel) with hu | hu
  · exact Or.inl (hu.map f)
  · exact Or.inr (hu.map f)

/-- **Refutation engine for `P_23`.**  A nonzero surjective image that is not local refutes
locality upstairs. -/
theorem not_isLocalRing_of_surjective (f : R →+* S) (hf : Function.Surjective f) [Nontrivial S]
    (hS : ¬ IsLocalRing S) : ¬ IsLocalRing R :=
  fun _ => hS (isLocalRing_of_surjective f hf)

/-- **`R ⧸ J(R)` a division ring ⟹ `R` local**, in the form in which it is used: a surjection
`f : R ↠ D` onto a division ring with `ker f ≤ J(R)`.

Given `a + b = 1`: if `f a ≠ 0` pick `u` with `f u = (f a)⁻¹`; then `1 - a * u` and `1 - u * a`
lie in `ker f ≤ J(R)`, so both `a * u` and `u * a` are units and `a` is a unit.  If `f a = 0` then
`a ∈ ker f ≤ J(R)` and `b = 1 - a` is a unit. -/
theorem isLocalRing_of_divisionRing_quotient {D : Type*} [DivisionRing D] (f : R →+* D)
    (hf : Function.Surjective f) (hker : RingHom.ker f ≤ Ring.jacobson R) : IsLocalRing R := by
  have hnt : Nontrivial R := by
    refine ⟨0, 1, fun h => ?_⟩
    exact zero_ne_one (α := D) (by rw [← map_zero f, h, map_one])
  have key : ∀ a : R, f a ≠ 0 → IsUnit a := by
    intro a ha
    obtain ⟨u, hu⟩ := hf (f a)⁻¹
    have h1 : (1 : R) - a * u ∈ Ring.jacobson R := by
      refine hker ?_
      simp [RingHom.mem_ker, hu, mul_inv_cancel₀ ha]
    have h2 : (1 : R) - u * a ∈ Ring.jacobson R := by
      refine hker ?_
      simp [RingHom.mem_ker, hu, inv_mul_cancel₀ ha]
    refine NCAdicCompletion.isUnit_of_isUnit_mul_of_isUnit_mul (v := u) ?_ ?_
    · simpa using TauCeti.Ring.isUnit_one_sub_of_mem_jacobson h1
    · simpa using TauCeti.Ring.isUnit_one_sub_of_mem_jacobson h2
  refine { __ := hnt, isUnit_or_isUnit_of_add_one := fun {a b} hab => ?_ }
  by_cases ha : f a = 0
  · refine Or.inr ?_
    have hb : b = 1 - a := by rw [← hab]; abel
    rw [hb]
    exact TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (hker (by simpa [RingHom.mem_ker] using ha))
  · exact Or.inl (key a ha)

/-! ## Top simple -/

/-- **Refutation engine for `P_29`.**  A nonzero surjective image that is not top simple refutes
top simplicity upstairs (`isSimpleRing_quotJacobson_of_surjective`, contraposed). -/
theorem not_P_29_of_surjective (f : R →+* S) (hf : Function.Surjective f) [Nontrivial S]
    (hS : ¬ P_29 S) : ¬ P_29 R := by
  intro h
  have : RingHomSurjective f := ⟨hf⟩
  exact hS (isSimpleRing_quotJacobson_of_surjective f h)

/-- **A product of two nonzero rings is never top simple**: the coordinate idempotent `(1, 0)` is
central, and no nonzero idempotent lies in the radical, so it survives in `R ⧸ J(R)`.  This is
DART's uniform reason for the whole `PROP_000029 = false` column. -/
theorem not_P_29_prod {A : Type*} {B : Type*} [Ring A] [Ring B] [Nontrivial A] [Nontrivial B] :
    ¬ P_29 (A × B) := by
  refine not_isSimpleRing_quotient_jacobson_of_central_idempotent (e := ((1 : A), (0 : B)))
    ?_ ?_ ?_ ?_
  · change ((1 : A), (0 : B)) * (1, 0) = (1, 0); simp
  · intro x
    change ((1 : A), (0 : B)) * x = x * (1, 0)
    exact Prod.ext (by simp) (by simp)
  · exact fun hc => one_ne_zero (congrArg Prod.fst hc)
  · exact fun hc => zero_ne_one (congrArg Prod.snd hc)

/-- For a **semiprimitive** ring, "top simple" is just "simple". -/
theorem not_P_29_of_jacobson_eq_bot (h : Ring.jacobson S = ⊥) (hS : ¬ IsSimpleRing S) :
    ¬ P_29 S := by
  intro hsimp
  exact hS (IsSimpleRing.of_ringEquiv
    ((Ideal.quotEquivOfEq h).trans (RingEquiv.quotientBot S)) hsimp)

/-- `ℤ` is semiprimitive and not a field, hence not top simple — the standard target for rings
with an integer quotient. -/
theorem not_P_29_int : ¬ P_29 ℤ := by
  refine not_P_29_of_jacobson_eq_bot jacobson_int_eq_bot ?_
  intro h
  have hf : IsField ℤ := (isSimpleRing_iff_isField ℤ).mp h
  obtain ⟨b, hb⟩ := hf.mul_inv_cancel (a := 2) (by norm_num)
  have h2 : (2 : ℤ) ∣ 1 := ⟨b, hb.symm⟩
  have := Int.le_of_dvd one_pos h2
  omega

/-- **A top-simple ring with a division-ring quotient is local.**  If `f : R ↠ D` with `D` a
division ring then `J(R) ≤ ker f`, so `R ⧸ J(R) ↠ D`; simplicity forces that surjection to be
injective, so `ker f = J(R)` and `isLocalRing_of_divisionRing_quotient` applies. -/
theorem isLocalRing_of_divisionRing_quotient_of_P_29 {D : Type*} [DivisionRing D] (f : R →+* D)
    (hf : Function.Surjective f) (h29 : P_29 R) : IsLocalRing R := by
  have hsurj : RingHomSurjective f := ⟨hf⟩
  have hsimp : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  have hJ : Ring.jacobson R ≤ RingHom.ker f := by
    intro x hx
    have := Ring.le_comap_jacobson (f := f) hx
    rw [Ideal.mem_comap] at this
    rwa [RingHom.mem_ker, ← Ideal.mem_bot, ← IsSemisimpleRing.jacobson_eq_bot (R := D)]
  -- the induced surjection `R ⧸ J(R) ↠ D`
  set g : R ⧸ Ring.jacobson R →+* D :=
    Ideal.Quotient.lift _ f (fun a ha => RingHom.mem_ker.mp (hJ ha)) with hg
  have hgs : Function.Surjective g := Ideal.Quotient.lift_surjective_of_surjective _ _ hf
  have hker : RingHom.ker f ≤ Ring.jacobson R := by
    intro x hx
    have hgx : g (Ideal.Quotient.mk _ x) = 0 := by
      rw [hg]; simpa using RingHom.mem_ker.mp hx
    rcases IsSimpleRing.simple.eq_bot_or_eq_top (TwoSidedIdeal.ker g) with hb | ht
    · have : Ideal.Quotient.mk (Ring.jacobson R) x = 0 := by
        have hmem : Ideal.Quotient.mk (Ring.jacobson R) x ∈ TwoSidedIdeal.ker g :=
          (TwoSidedIdeal.mem_ker _).mpr hgx
        rw [hb] at hmem
        exact (TwoSidedIdeal.mem_bot _).mp hmem
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    · exfalso
      have h1 : (1 : R ⧸ Ring.jacobson R) ∈ TwoSidedIdeal.ker g := ht ▸ TwoSidedIdeal.mem_top _
      rw [TwoSidedIdeal.mem_ker, map_one] at h1
      exact one_ne_zero h1
  exact isLocalRing_of_divisionRing_quotient f hf hker

/-- **Refutation engine: "not local" upgrades to "not top simple" in the presence of a division
ring quotient.** -/
theorem not_P_29_of_divisionRing_quotient {D : Type*} [DivisionRing D] (f : R →+* D)
    (hf : Function.Surjective f) (hR : ¬ IsLocalRing R) : ¬ P_29 R :=
  fun h29 => hR (isLocalRing_of_divisionRing_quotient_of_P_29 f hf h29)

/-! ## Directly irreducible -/

/-- If the only idempotents at all are `0` and `1`, `PROP_000038` holds. -/
theorem P_38_of_idempotents_eq (h : idempotents R = {0, 1}) : P_38 R := by
  intro e he _
  have : e ∈ ({0, 1} : Set R) := h ▸ he
  simpa using this

/-- The coordinate idempotent refutes `PROP_000038` for a product of two nonzero rings. -/
theorem not_P_38_prod {A : Type*} {B : Type*} [Ring A] [Ring B] [Nontrivial A] [Nontrivial B] :
    ¬ P_38 (A × B) := by
  intro h
  rcases h ((1 : A), (0 : B)) (by change ((1 : A), (0 : B)) * (1, 0) = (1, 0); simp)
      (fun x => Prod.ext (by simp) (by simp)) with hc | hc
  · exact one_ne_zero (congrArg Prod.fst hc)
  · exact zero_ne_one (congrArg Prod.snd hc)

end TopSimple

end DartLean
