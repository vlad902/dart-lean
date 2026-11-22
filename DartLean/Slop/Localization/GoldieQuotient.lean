module

public import DartLean.Slop.ChainConditions.Goldie
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.FiniteLength

@[expose] public section

/-! # Goldie's second theorem: the classical left quotient ring is semisimple

`DartLean/Slop/ChainConditions/Goldie.lean` proves the left Ore condition for the regular elements of a
semiprime left Goldie ring, but stops short of the semisimplicity of the resulting quotient ring
(see its "What is missing" section).  This file supplies that half, for **left Noetherian** `B`
(the case needed by the `MP_13 P_66` chain), following Lam, *Lectures on Modules and Rings*
(GTM 189), (11.13) `(5) ⟹ (1)`, read in the mirror (this repo's left-handed convention).

Throughout, `B⁰ = nonZeroDivisors B` is the monoid of **regular** (two-sided non-zero-divisor)
elements and `Q = OreLocalization B⁰ B` is Mathlib's Ore localization, whose fractions `r /ₒ s`
stand for `s⁻¹ r` — exactly the left Ore condition `oreDenom r s * r = oreNum r s * s` that
`Goldie.exists_ore` supplies.  All results about `Q` are stated for an *arbitrary*
`[OreSet (nonZeroDivisors B)]` instance; `GoldieQuotient.oreSet` builds one from semiprimeness.

## The argument

Instead of comparing two fraction representations, everything runs through the description
"`x ∈ Q` lies in the extension `Q·C` of a left ideal `C` of `B` iff `s x ∈ C` for some regular
`s`" (`extend`, a left ideal of `Q` by the Ore condition).  Given a left ideal `L` of `Q`, let
`Λ = L ∩ B` and choose a complement `C` (`Λ ∩ C = 0`, `Λ ⊕ C` essential).  Goldie's theorem puts a
regular `c = λ + γ` in `Λ ⊕ C`; `c` is a unit of `Q`, so `L + Q·C = Q`.  If `x ∈ L ∩ Q·C` then
`s x = γ ∈ C` also lies in `L ∩ B = Λ`, so `γ = 0` and `x = 0`.  Thus every left ideal of `Q` is a
direct summand.

In the **prime** case, a nonzero two-sided ideal `A` of `Q` contracts to a nonzero two-sided ideal
of `B`, which is essential as a left ideal (prime ring), hence contains a regular element, a unit
of `Q`; so `A = Q` and `Q` is simple.

## Main results

* `GoldieQuotient.oreSet` — the Ore set structure on `nonZeroDivisors B` (semiprime, left
  Noetherian `B`).
* `GoldieQuotient.ι` (`= numeratorRingHom`), `GoldieQuotient.ι_injective`, `GoldieQuotient.isUnit_ι`,
  `GoldieQuotient.exists_mul_eq`, `GoldieQuotient.exists_eq_inv_mul` — the embedding `B → Q`,
  regular elements become units, every element is `s⁻¹ r`.
* `GoldieQuotient.isSemisimpleRing` — **Goldie's second theorem**: `Q` is semisimple.
* `GoldieQuotient.isArtinianRing` — hence `Q` is left Artinian.
* `GoldieQuotient.isSimpleRing` — if `B` is moreover prime (and nontrivial), `Q` is simple.
* `GoldieQuotient.lift` / `lift_ι` / `lift_unique` / `ringHom_ext` — the universal
  property of `B → Q`.
-/

namespace DartLean

namespace GoldieQuotient

open OreLocalization

variable {B : Type*} [Ring B]

/-! ### The Ore set -/

/-- The **left Ore condition** for the regular elements of a semiprime left Noetherian ring
(Goldie's theorem, `Goldie.exists_ore`, with the chain conditions discharged by Noetherianity). -/
theorem exists_ore_of_isNoetherianRing [IsNoetherianRing B]
    (hsemi : ∀ a : B, (∀ r : B, a * r * a = 0) → a = 0) (r : B) (s : nonZeroDivisors B) :
    ∃ (u : nonZeroDivisors B) (v : B), (u : B) * r = v * (s : B) := by
  have hwf : WellFoundedGT (Submodule B B) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  exact Goldie.exists_ore hsemi inferInstance (hasFiniteUniformDimension_of_wellFoundedGT hwf) r s

/-- The **Ore set** structure on the regular elements of a semiprime left Noetherian ring.

`ore_right_cancel` is free (`s` is a non-zero-divisor, take `s' = 1`); the Ore data come from
`exists_ore_of_isNoetherianRing`. -/
@[instance_reducible] noncomputable def oreSet [IsNoetherianRing B]
    (hsemi : ∀ a : B, (∀ r : B, a * r * a = 0) → a = 0) : OreSet (nonZeroDivisors B) where
  ore_right_cancel r₁ r₂ s hs := by
    refine ⟨1, ?_⟩
    have hzero : (r₁ - r₂) * (s : B) = 0 := by rw [sub_mul, hs, sub_self]
    have hr : r₁ = r₂ := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ hzero)
    rw [hr]
  oreNum r s := (exists_ore_of_isNoetherianRing hsemi r s).choose_spec.choose
  oreDenom r s := (exists_ore_of_isNoetherianRing hsemi r s).choose
  ore_eq r s := (exists_ore_of_isNoetherianRing hsemi r s).choose_spec.choose_spec

/-! ### Basic facts about `B → Q` -/

section Basic

variable [OreSet (nonZeroDivisors B)]

/-- The canonical ring hom `B → Q`, `r ↦ r /ₒ 1` (Mathlib's `numeratorRingHom`, with the Ore set
fixed to `nonZeroDivisors B`). -/
noncomputable abbrev ι : B →+* OreLocalization (nonZeroDivisors B) B := numeratorRingHom

/-- Every regular element of `B` becomes a unit in `Q`. -/
theorem isUnit_ι (s : nonZeroDivisors B) : IsUnit (ι (s : B)) :=
  numerator_isUnit s

/-- `B → Q` is injective (regular elements are in particular left non-zero-divisors). -/
theorem ι_injective : Function.Injective (ι : B → OreLocalization (nonZeroDivisors B) B) :=
  numeratorHom_inj inf_le_left

/-- Every element of `Q` is a **left fraction** `s⁻¹ r`, in the form `s * q = r`. -/
theorem exists_mul_eq (q : OreLocalization (nonZeroDivisors B) B) :
    ∃ (r : B) (s : nonZeroDivisors B), ι (s : B) * q = ι r := by
  induction q with
  | _ r s =>
    refine ⟨r, s, ?_⟩
    exact OreLocalization.mul_cancel

/-- Every element of `Q` is a **left fraction** `s⁻¹ r`. -/
theorem exists_eq_inv_mul (q : OreLocalization (nonZeroDivisors B) B) :
    ∃ (r : B) (s : nonZeroDivisors B),
      q = (((numeratorUnit s)⁻¹ : (OreLocalization (nonZeroDivisors B) B)ˣ) :
        OreLocalization (nonZeroDivisors B) B) * ι r := by
  obtain ⟨r, s, h⟩ := exists_mul_eq q
  refine ⟨r, s, ?_⟩
  have hinv : (((numeratorUnit s)⁻¹ : (OreLocalization (nonZeroDivisors B) B)ˣ) :
      OreLocalization (nonZeroDivisors B) B) * ι (s : B) = 1 := Units.inv_mul_of_eq rfl
  rw [← h, ← mul_assoc, hinv, one_mul]

/-! ### Extension of left ideals -/

/-- The **extension** `Q·C` of a left ideal `C` of `B`: the `x ∈ Q` with `s x ∈ C` for some
regular `s`.  That this is closed under addition and left multiplication is the Ore condition. -/
def extend (C : Ideal B) : Ideal (OreLocalization (nonZeroDivisors B) B) where
  carrier := {x | ∃ s : nonZeroDivisors B, ∃ c ∈ C, ι (s : B) * x = ι c}
  zero_mem' := ⟨1, 0, C.zero_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨s, a, ha, hx⟩ ⟨t, b, hb, hy⟩
    have hore : (oreDenom (s : B) t : B) * s = oreNum (s : B) t * t := ore_eq (s : B) t
    refine ⟨oreDenom (s : B) t * s, oreDenom (s : B) t * a + oreNum (s : B) t * b,
      C.add_mem (C.mul_mem_left _ ha) (C.mul_mem_left _ hb), ?_⟩
    calc ι ((oreDenom (s : B) t * s : nonZeroDivisors B) : B) * (x + y)
        = ι (oreDenom (s : B) t : B) * (ι (s : B) * x)
          + ι ((oreDenom (s : B) t : B) * s) * y := by
          rw [Submonoid.coe_mul, map_mul, mul_add, mul_assoc]
      _ = ι (oreDenom (s : B) t : B) * ι a + ι (oreNum (s : B) t * t) * y := by rw [hx, hore]
      _ = ι (oreDenom (s : B) t : B) * ι a + ι (oreNum (s : B) t) * (ι (t : B) * y) := by
          rw [map_mul, mul_assoc]
      _ = ι ((oreDenom (s : B) t : B) * a + oreNum (s : B) t * b) := by
          rw [hy, map_add, map_mul, map_mul]
  smul_mem' := by
    rintro q x ⟨t, b, hb, hx⟩
    obtain ⟨r, s, hq⟩ := exists_mul_eq q
    have hore : (oreDenom r t : B) * r = oreNum r t * t := ore_eq r t
    refine ⟨oreDenom r t * s, oreNum r t * b, C.mul_mem_left _ hb, ?_⟩
    rw [smul_eq_mul]
    calc ι ((oreDenom r t * s : nonZeroDivisors B) : B) * (q * x)
        = ι (oreDenom r t : B) * (ι (s : B) * q) * x := by
          rw [Submonoid.coe_mul, map_mul]; simp only [mul_assoc]
      _ = ι ((oreDenom r t : B) * r) * x := by rw [hq, map_mul]
      _ = ι (oreNum r t) * (ι (t : B) * x) := by rw [hore, map_mul, mul_assoc]
      _ = ι (oreNum r t * b) := by rw [hx, map_mul]

theorem mem_extend {C : Ideal B} {x : OreLocalization (nonZeroDivisors B) B} :
    x ∈ extend C ↔ ∃ s : nonZeroDivisors B, ∃ c ∈ C, ι (s : B) * x = ι c :=
  Iff.rfl

theorem ι_mem_extend {C : Ideal B} {c : B} (hc : c ∈ C) : ι c ∈ extend C :=
  ⟨1, c, hc, by simp⟩

end Basic

/-! ### Goldie's second theorem -/

section Goldie

variable [IsNoetherianRing B] [OreSet (nonZeroDivisors B)]

/-- **Goldie's second theorem** (left Noetherian case; Lam (11.13), `(5) ⟹ (1)`, left-handed):
the classical left quotient ring `Q = B⁰⁻¹ B` of a **semiprime left Noetherian** ring is
**semisimple**.

Given a left ideal `L` of `Q`, take a complement `C` of `Λ = L ∩ B` in `B` (`Λ ∩ C = 0`,
`Λ ⊕ C` essential); then `extend C` is a complement of `L`. -/
theorem isSemisimpleRing (hsemi : ∀ a : B, (∀ r : B, a * r * a = 0) → a = 0) :
    IsSemisimpleRing (OreLocalization (nonZeroDivisors B) B) := by
  refine (isSemisimpleModule_iff _ _).mpr ⟨fun L => ?_⟩
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential (Ideal.comap (ι (B := B)) L)
  obtain ⟨c, hcmem, hcreg⟩ :=
    Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsemi inferInstance hess
  refine ⟨extend C, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x hxL ⟨s, γ, hγ, hx⟩
    have hγL : γ ∈ Ideal.comap (ι (B := B)) L := by
      rw [Ideal.mem_comap, ← hx]
      exact Ideal.mul_mem_left L _ hxL
    have hγ0 : γ = 0 := (Submodule.disjoint_def.mp hdisj) γ hγL hγ
    rw [hγ0, map_zero] at hx
    exact (isUnit_ι s).mul_right_eq_zero.mp hx
  · rw [codisjoint_iff]
    obtain ⟨a, ha, g, hg, hag⟩ := Submodule.mem_sup.mp hcmem
    refine Ideal.eq_top_of_isUnit_mem _ (Submodule.mem_sup.mpr
      ⟨ι a, ha, ι g, ι_mem_extend hg, (map_add ι a g).symm⟩) ?_
    rw [hag]
    exact isUnit_ι ⟨c, hcreg⟩

/-- The classical left quotient ring of a semiprime left Noetherian ring is **left Artinian**. -/
theorem isArtinianRing (hsemi : ∀ a : B, (∀ r : B, a * r * a = 0) → a = 0) :
    IsArtinianRing (OreLocalization (nonZeroDivisors B) B) :=
  have := isSemisimpleRing hsemi
  inferInstance

/-- **Goldie's second theorem, prime case**: the classical left quotient ring of a (nontrivial)
**prime left Noetherian** ring is a **simple** ring (hence, being semisimple, `≅ Mₙ(D)`).

A nonzero two-sided ideal `A` of `Q` contracts to a nonzero two-sided ideal of `B`, essential as a
left ideal since `B` is prime; it contains a regular element, a unit of `Q`, so `A = ⊤`. -/
theorem isSimpleRing [Nontrivial B]
    (hprime : ∀ a b : B, (∀ r : B, a * r * b = 0) → a = 0 ∨ b = 0) :
    IsSimpleRing (OreLocalization (nonZeroDivisors B) B) := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun A => ?_
  by_cases hA : A = ⊥
  · exact Or.inl hA
  refine Or.inr ?_
  obtain ⟨x, hxA, hx0⟩ : ∃ x ∈ A, x ≠ 0 := by
    by_contra! h
    refine hA (TwoSidedIdeal.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩)
    · rw [h y hy]; exact (⊥ : TwoSidedIdeal _).zero_mem
    · rw [TwoSidedIdeal.mem_bot] at hy
      rw [hy]; exact A.zero_mem
  obtain ⟨r, s, hrs⟩ := exists_mul_eq x
  let I : Ideal B := Ideal.comap (ι (B := B)) A.asIdeal
  have hmemI : ∀ b : B, b ∈ I ↔ ι b ∈ A := fun b => by
    simp only [I, Ideal.mem_comap, TwoSidedIdeal.mem_asIdeal]
  have hIr : ∀ a ∈ I, ∀ r : B, a * r ∈ I := by
    intro a ha r
    rw [hmemI, map_mul]
    exact A.mul_mem_right _ _ ((hmemI a).mp ha)
  have hI : I ≠ ⊥ := by
    intro hbot
    have hr : r ∈ I := by
      rw [hmemI, ← hrs]
      exact A.mul_mem_left _ _ hxA
    rw [hbot, Submodule.mem_bot] at hr
    rw [hr, map_zero] at hrs
    exact hx0 ((isUnit_ι s).mul_right_eq_zero.mp hrs)
  have hess := Goldie.isEssential_of_prime hprime hIr hI
  obtain ⟨c, hcI, hcreg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
    (Goldie.semiprime_of_prime hprime) inferInstance hess
  obtain ⟨u, hu⟩ := isUnit_ι (B := B) ⟨c, hcreg⟩
  have huA : (u : OreLocalization (nonZeroDivisors B) B) ∈ A := by
    rw [hu]; exact (hmemI c).mp hcI
  refine TwoSidedIdeal.ext fun y => ⟨fun _ => ?_, fun _ => ?_⟩
  · simp
  · have : y = y * ↑u⁻¹ * u := by rw [mul_assoc, Units.inv_mul, mul_one]
    rw [this]
    exact A.mul_mem_left _ _ huA

end Goldie

/-! ### Universal property -/

section Universal

variable [OreSet (nonZeroDivisors B)] {T : Type*} [Semiring T]

/-- The **universal property** of `B → Q`: a ring hom `f : B →+* T` inverting every regular
element extends to `Q →+* T` (Mathlib's `OreLocalization.universalHom`, restated with an `IsUnit`
hypothesis). -/
noncomputable def lift (f : B →+* T) (hf : ∀ s ∈ nonZeroDivisors B, IsUnit (f s)) :
    OreLocalization (nonZeroDivisors B) B →+* T :=
  universalHom f
    (IsUnit.liftRight ((f : B →* T).comp (nonZeroDivisors B).subtype) fun s => hf s s.property)
    fun s => (IsUnit.coe_liftRight ((f : B →* T).comp (nonZeroDivisors B).subtype)
      (fun s => hf s s.property) s).symm

@[simp]
theorem lift_ι (f : B →+* T) (hf : ∀ s ∈ nonZeroDivisors B, IsUnit (f s)) (r : B) :
    lift f hf (ι r) = f r := by
  unfold lift
  exact universalHom_commutes _ _ _

theorem lift_comp_ι (f : B →+* T) (hf : ∀ s ∈ nonZeroDivisors B, IsUnit (f s)) :
    (lift f hf).comp ι = f :=
  RingHom.ext (lift_ι f hf)

/-- Uniqueness of the extension. -/
theorem lift_unique (f : B →+* T) (hf : ∀ s ∈ nonZeroDivisors B, IsUnit (f s))
    (φ : OreLocalization (nonZeroDivisors B) B →+* T) (h : φ.comp ι = f) :
    φ = lift f hf := by
  unfold lift
  exact universalHom_unique _ _ _ φ fun r => RingHom.congr_fun h r

/-- Ring homs out of `Q` are determined by their restriction to `B`. -/
theorem ringHom_ext {φ ψ : OreLocalization (nonZeroDivisors B) B →+* T}
    (h : φ.comp ι = ψ.comp ι) : φ = ψ := by
  have hf : ∀ s ∈ nonZeroDivisors B, IsUnit ((ψ.comp ι) s) := fun s hs =>
    (isUnit_ι ⟨s, hs⟩).map ψ
  exact (lift_unique _ hf φ h).trans (lift_unique _ hf ψ rfl).symm

end Universal

end GoldieQuotient

end DartLean
