module

public import DartLean.Slop.FreeAlgebra.FreeAlgebraOrder
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # `RING_000192` — the Magnus algebra on two generators over `ℚ`

DART: *take the free algebra on two generators `X, Y` over `ℚ`, and the required ring is the
`I`-adic completion of the free algebra by the ideal `I = (X, Y)`.*

Concretely this is the ring of formal (possibly infinite) noncommuting power series in `X, Y`
over `ℚ`.

**Why it is built by hand.** Mathlib's bundled `AdicCompletion I M`
(`Mathlib/RingTheory/AdicCompletion/Basic.lean`) is stated only for `[CommRing R]`, so it cannot
be applied to the free algebra `ℚ⟨X, Y⟩`.  The completion is therefore assembled from the
general noncommutative pieces Mathlib *does* have: two-sided ideal powers
(`Ideal.IsTwoSided`, `(I ^ n).IsTwoSided`), noncommutative quotient rings
(`Ideal.Quotient`), the transition maps `Ideal.Quotient.factor`, and the inverse limit realised
as the subalgebra of compatible sequences inside `∀ n, ℚ⟨X, Y⟩ ⧸ I ^ n`.

**The free algebra.** It is taken in its word presentation `FA ℚ (Fin 2)`
(`DartLean/Slop/FreeAlgebra/FreeAlgebraWords.lean`, i.e. `MonoidAlgebra ℚ (FreeMonoid (Fin 2))`), because
the domain proof needs the coefficients of a word; `FreeAlgebra.equivMonoidAlgebraFreeMonoid`
identifies it with `FreeAlgebra ℚ (Fin 2)`.

**The ideal.** `R_192I` is DART's `(X, Y)`, the augmentation ideal `FA.augIdeal ℚ (Fin 2)`
(`FA.augIdeal_eq_ker`: it is the kernel of `X, Y ↦ 0`, hence two-sided and proper).

**Subsets.**  DART records seven subsets for this ring.  Three of them — zero divisors `{0}`,
idempotents `{0, 1}` and nilpotents `{0}` — all follow from the single fact that the Magnus
algebra is a **domain** (`R_192_noZeroDivisors`), proved below from
`AdicTower.noZeroDivisors_of_tower` and `FA.strictPow_augIdeal`.  The other four
— the left/right singular ideals and the left/right socles, all `{0}` — have no counterpart among
this repo's `Ring.lean` helper `abbrev`s and are recorded by DART itself as *derived* from the
corresponding properties, so, as for `RING_000179` and `RING_000206`, they are not stated here.

DART records no `krull_dim` for this ring, and it is noncommutative, so `ringKrullDim` (which
needs `CommSemiring`) is not statable. -/

/-- The free `ℚ`-algebra `ℚ⟨X, Y⟩` in its word presentation; `X := FA.gen 0`, `Y := FA.gen 1`. -/
abbrev R_192Free : Type := FA ℚ (Fin 2)

namespace R_192

/-- The augmentation `ℚ⟨X, Y⟩ → ℚ`, `X, Y ↦ 0`. -/
noncomputable def aug : R_192Free →ₐ[ℚ] ℚ := FA.eps

@[simp] theorem aug_gen (i : Fin 2) : aug (FA.gen i) = 0 := FA.eps_gen i

end R_192

/-- DART's ideal `I = (X, Y)`. -/
noncomputable def R_192I : Ideal R_192Free := FA.augIdeal ℚ (Fin 2)

namespace R_192

/-- Every element of the free algebra differs from its augmentation (a scalar) by an element of
`(X, Y)`: a word of positive length ends in `X` or in `Y`. -/
theorem sub_algebraMap_aug_mem (a : R_192Free) :
    a - algebraMap ℚ R_192Free (aug a) ∈ R_192I := by
  rw [R_192I, FA.augIdeal_eq_ker, RingHom.mem_ker]
  change FA.eps (a - algebraMap ℚ R_192Free (aug a)) = 0
  rw [map_sub, AlgHom.commutes]
  simp [aug]

end R_192

/-- DART's `(X, Y)` is the augmentation ideal; in particular it is two-sided. -/
theorem R_192I_eq_ker : R_192I = RingHom.ker (R_192.aug : R_192Free →+* ℚ) :=
  FA.augIdeal_eq_ker

instance : R_192I.IsTwoSided := by rw [R_192I]; infer_instance

theorem R_192I_ne_top : R_192I ≠ ⊤ := by
  rw [R_192I_eq_ker, Ne, Ideal.eq_top_iff_one, RingHom.mem_ker]
  simp [R_192.aug]

/-! ### The tower `ℚ⟨X, Y⟩ ⧸ I ⁿ` -/

/-- The `n`-th stage `ℚ⟨X, Y⟩ ⧸ I ⁿ` of the tower: power series truncated below degree `n`. -/
abbrev R_192Quot (n : ℕ) : Type := R_192Free ⧸ R_192I ^ n

namespace R_192

/-- The truncation map `ℚ⟨X, Y⟩ → ℚ⟨X, Y⟩ ⧸ I ⁿ`. -/
noncomputable def mkQuot (n : ℕ) : R_192Free →ₐ[ℚ] R_192Quot n :=
  Ideal.Quotient.mkₐ ℚ (R_192I ^ n)

theorem mkQuot_apply (n : ℕ) (a : R_192Free) :
    mkQuot n a = Ideal.Quotient.mk (R_192I ^ n) a := rfl

/-- The transition map of the tower, `ℚ⟨X, Y⟩ ⧸ I ⁿ⁺¹ → ℚ⟨X, Y⟩ ⧸ I ⁿ`. -/
noncomputable def proj (n : ℕ) : R_192Quot (n + 1) →+* R_192Quot n :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))

@[simp] theorem proj_mkQuot (n : ℕ) (a : R_192Free) : proj n (mkQuot (n + 1) a) = mkQuot n a :=
  Ideal.Quotient.factor_mk _ _

theorem algebraMap_quot (n : ℕ) (r : ℚ) :
    algebraMap ℚ (R_192Quot n) r = mkQuot n (algebraMap ℚ R_192Free r) := rfl

end R_192

/-- The inverse limit of the tower, as a `ℚ`-subalgebra of `∀ n, ℚ⟨X, Y⟩ ⧸ I ⁿ`: the compatible
sequences of truncations. -/
noncomputable def R_192Sub : Subalgebra ℚ (∀ n : ℕ, R_192Quot n) where
  carrier := {f | ∀ n, R_192.proj n (f (n + 1)) = f n}
  zero_mem' := fun n => by simp only [Pi.zero_apply, map_zero]
  one_mem' := fun n => by simp only [Pi.one_apply, map_one]
  add_mem' := fun hf hg n => by simp only [Pi.add_apply, map_add, hf n, hg n]
  mul_mem' := fun hf hg n => by simp only [Pi.mul_apply, map_mul, hf n, hg n]
  algebraMap_mem' := fun r n => by
    simp only [Pi.algebraMap_apply, R_192.algebraMap_quot, R_192.proj_mkQuot]

/-- `RING_000192`: the Magnus algebra `ℚ⟪X, Y⟫`, i.e. the `(X, Y)`-adic completion of
`ℚ⟨X, Y⟩`. -/
@[implicit_reducible]
noncomputable def R_192 : Type := R_192Sub

noncomputable instance : Ring R_192 := inferInstanceAs (Ring R_192Sub)

noncomputable instance : Algebra ℚ R_192 := inferInstanceAs (Algebra ℚ R_192Sub)

namespace R_192

/-- The `n`-th truncation of a power series. -/
noncomputable def coeff (f : R_192) (n : ℕ) : R_192Quot n := Subtype.val (f : R_192Sub) n

@[simp] theorem coeff_zero (n : ℕ) : coeff 0 n = 0 := rfl

@[simp] theorem coeff_one (n : ℕ) : coeff 1 n = 1 := rfl

@[simp] theorem coeff_add (f g : R_192) (n : ℕ) : coeff (f + g) n = coeff f n + coeff g n := rfl

@[simp] theorem coeff_mul (f g : R_192) (n : ℕ) : coeff (f * g) n = coeff f n * coeff g n := rfl

theorem coeff_proj (f : R_192) (n : ℕ) : proj n (coeff f (n + 1)) = coeff f n :=
  (f : R_192Sub).property n

/-- Two power series with the same truncations are equal: the completion is separated. -/
theorem ext_coeff {f g : R_192} (h : ∀ n, coeff f n = coeff g n) : f = g :=
  Subtype.ext (funext h)

/-- The canonical map `ℚ⟨X, Y⟩ → ℚ⟪X, Y⟫` of the free algebra into its completion. -/
noncomputable def ofFree : R_192Free →ₐ[ℚ] R_192 :=
  AlgHom.codRestrict (AlgHom.pi fun n => mkQuot n) R_192Sub fun a n => proj_mkQuot n a

@[simp] theorem coeff_ofFree (a : R_192Free) (n : ℕ) : coeff (ofFree a) n = mkQuot n a := rfl

/-- The power series `X`. -/
noncomputable def X : R_192 := ofFree (FA.gen 0)

/-- The power series `Y`. -/
noncomputable def Y : R_192 := ofFree (FA.gen 1)

end R_192

theorem R_192I_pow_one_ne_top : R_192I ^ 1 ≠ ⊤ := by
  rw [Submodule.pow_one]; exact R_192I_ne_top

instance : Nontrivial (R_192Quot 1) := Ideal.Quotient.nontrivial_iff.mpr R_192I_pow_one_ne_top

instance : Nontrivial R_192 := by
  refine ⟨1, 0, fun h => ?_⟩
  have h₁ : R_192.coeff 1 1 = R_192.coeff 0 1 := by rw [h]
  rw [R_192.coeff_one, R_192.coeff_zero] at h₁
  exact one_ne_zero h₁

/-! ### The Magnus algebra is a domain

`R_192` maps onto the tower `ℚ⟨X, Y⟩ ⧸ Iⁿ` compatibly (`R_192.coeff_proj`) and separatedly
(`R_192.ext_coeff`), and `I = (X, Y)` is *strictly multiplicative*
(`FA.strictPow_augIdeal`: `Iⁿ` is exactly the span of the words of length `≥ n`, so the
associated graded ring is `ℚ⟨X, Y⟩` itself, a domain).  `AdicTower.noZeroDivisors_of_tower`
then gives the classical order argument `ω(f g) = ω(f) + ω(g)` (Magnus 1935; Cohn, *FIRs*
§2.9). -/

namespace R_192

/-- Level-`n` evaluation `ℚ⟪X, Y⟫ → ℚ⟨X, Y⟩ ⧸ Iⁿ`, as a ring hom. -/
noncomputable def evalHom (n : ℕ) : R_192 →+* R_192Free ⧸ R_192I ^ n where
  toFun f := coeff f n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem evalHom_apply (n : ℕ) (f : R_192) : evalHom n f = coeff f n := rfl

theorem evalHom_compat (n : ℕ) (f : R_192) (u : R_192Free)
    (h : evalHom (n + 1) f = Ideal.Quotient.mk (R_192I ^ (n + 1)) u) :
    evalHom n f = Ideal.Quotient.mk (R_192I ^ n) u := by
  have h1 : proj n (coeff f (n + 1)) = coeff f n := coeff_proj f n
  have h2 : proj n (Ideal.Quotient.mk (R_192I ^ (n + 1)) u)
      = Ideal.Quotient.mk (R_192I ^ n) u := Ideal.Quotient.factor_mk _ _
  rw [evalHom_apply, ← h1, show coeff f (n + 1) = Ideal.Quotient.mk (R_192I ^ (n + 1)) u from h,
    h2]

end R_192

/-- **The Magnus algebra has no zero divisors.** -/
theorem R_192_noZeroDivisors : ∀ f g : R_192, f * g = 0 → f = 0 ∨ g = 0 :=
  AdicTower.noZeroDivisors_of_tower R_192I R_192.evalHom
    (fun _f hf => R_192.ext_coeff fun n => hf n)
    R_192.evalHom_compat FA.strictPow_augIdeal

instance R_192_noZeroDivisors' : NoZeroDivisors R_192 :=
  ⟨fun {f g} h => R_192_noZeroDivisors f g h⟩

instance R_192_isDomain : IsDomain R_192 := IsDomain.mk

/-! ### DART's recorded subsets -/

attribute [dart_ring] R_192

end DartLean
