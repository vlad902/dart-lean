module

public import DartLean.Slop.RingProperties.P_147.Def

/-! # Products of PCI rings

MP_5 refuter for P_147: product not PCI if a factor is not self-injective.
-/

@[expose] public section

namespace DartLean

universe u

variable {ι : Type u} {R : Type u} [Ring R]

/-- The left ideal `{x | x i₀ = 0}` of a product ring `ι → R`. -/
def piVanish (i₀ : ι) (R : Type u) [Ring R] : Ideal (ι → R) where
  carrier := {x | x i₀ = 0}
  add_mem' {a b} ha hb := by
    change a i₀ + b i₀ = 0
    rw [show a i₀ = 0 from ha, show b i₀ = 0 from hb, add_zero]
  zero_mem' := rfl
  smul_mem' c x hx := by
    change c i₀ * x i₀ = 0
    rw [show x i₀ = 0 from hx, mul_zero]

/-- The left ideal `{x | x i₀ ∈ J}` of `ι → R` attached to a left ideal `J` of `R`. -/
def piPreimage (i₀ : ι) (J : Ideal R) : Ideal (ι → R) where
  carrier := {x | x i₀ ∈ J}
  add_mem' {_a _b} ha hb := J.add_mem ha hb
  zero_mem' := J.zero_mem
  smul_mem' c _x hx := J.smul_mem (c i₀) hx

lemma pi_mul_single [DecidableEq ι] (i₀ : ι) (a : ι → R) (v : R) :
    a * Pi.single i₀ v = Pi.single i₀ (a i₀ * v) := by
  funext j
  by_cases h : j = i₀
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- **A finite (indeed any) product of copies of a ring `R` is not PCI unless `R` is left
self-injective.**

The proper cyclic module is `A ⧸ I` for `A = ι → R` and `I = {x | x i₀ = 0}`.  It is *proper*
because the idempotent `Pi.single i₁ 1` (with `i₁ ≠ i₀`) annihilates it while being nonzero in
`A`; and if it were injective then Baer's criterion over `A`, applied to the left ideal
`{x | x i₀ ∈ J}`, would extend every hom `J → R` to `R`, i.e. `R` would satisfy Baer's criterion
over itself. -/
theorem not_P_147_pi {i₀ i₁ : ι} (hne : i₀ ≠ i₁) [Nontrivial R]
    (hR : ¬ Module.Baer R R) : ¬ P_147.left (ι → R) := by
  classical
  intro hpci
  set A : Type u := ι → R with hA
  set I : Ideal A := piVanish i₀ R with hI
  -- the idempotent at `i₁` annihilates `A ⧸ I` but not `A`
  have he : (Pi.single i₁ (1 : R) : A) ≠ 0 := by
    intro h
    have h1 := congrFun h i₁
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hann : ∀ v : A ⧸ I, (Pi.single i₁ (1 : R) : A) • v = 0 := by
    intro v
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I v
    change Submodule.Quotient.mk ((Pi.single i₁ (1 : R) : A) * y) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change ((Pi.single i₁ (1 : R) : A) * y) i₀ = 0
    rw [Pi.mul_apply, Pi.single_eq_of_ne hne, zero_mul]
  have hproper : ¬ Nonempty ((A ⧸ I) ≃ₗ[A] A) := by
    rintro ⟨φ⟩
    refine he ?_
    have h3 := congrArg φ (hann (φ.symm 1))
    rw [map_smul, φ.apply_symm_apply, map_zero, smul_eq_mul, mul_one] at h3
    exact h3
  have hbaer : Module.Baer A (A ⧸ I) := Module.Baer.of_injective (hpci I hproper)
  -- transfer Baer's criterion down to `R`
  refine hR ?_
  intro J₀ ψ
  set J : Ideal A := piPreimage i₀ J₀ with hJ
  have hJmem : ∀ x : A, x ∈ J ↔ x i₀ ∈ J₀ := fun _ => Iff.rfl
  let L : J →ₗ[A] A :=
    { toFun := fun x => (Pi.single i₀ (ψ ⟨(x : A) i₀, (hJmem _).1 x.property⟩) : A)
      map_add' := fun x y => by
        have h1 : (⟨((x : A) + (y : A)) i₀, (hJmem _).1 (x + y).property⟩ : J₀)
            = ⟨(x : A) i₀, (hJmem _).1 x.property⟩ + ⟨(y : A) i₀, (hJmem _).1 y.property⟩ := rfl
        change (Pi.single i₀ (ψ ⟨((x : A) + (y : A)) i₀, (hJmem _).1 (x + y).property⟩) : A) = _
        rw [h1, map_add, Pi.single_add]
      map_smul' := fun a x => by
        have h1 : (⟨(a • (x : A)) i₀, (hJmem _).1 (a • x).property⟩ : J₀)
            = a i₀ • ⟨(x : A) i₀, (hJmem _).1 x.property⟩ := rfl
        change (Pi.single i₀ (ψ ⟨(a • (x : A)) i₀, (hJmem _).1 (a • x).property⟩) : A) = _
        rw [h1, map_smul]
        change (Pi.single i₀ (a i₀ * ψ ⟨(x : A) i₀, (hJmem _).1 x.property⟩) : A)
            = a * (Pi.single i₀ (ψ ⟨(x : A) i₀, (hJmem _).1 x.property⟩) : A)
        rw [pi_mul_single] }
  obtain ⟨Φ', hΦ'⟩ := hbaer J ((I.mkQ).comp L)
  obtain ⟨c₀, hc₀⟩ := Submodule.Quotient.mk_surjective I (Φ' 1)
  refine ⟨LinearMap.toSpanSingleton R R (c₀ i₀), fun r hr => ?_⟩
  set x : A := Pi.single i₀ r with hx
  have hxJ : x ∈ J := by
    rw [hJmem, hx, Pi.single_eq_same]; exact hr
  have hx0 : x i₀ = r := by rw [hx, Pi.single_eq_same]
  -- two computations of `Φ' x`
  have h1 : Φ' x = Submodule.Quotient.mk ((Pi.single i₀ (ψ ⟨r, hr⟩) : A)) := by
    rw [hΦ' x hxJ]
    have hsub : (⟨x i₀, (hJmem _).1 hxJ⟩ : J₀) = ⟨r, hr⟩ := Subtype.ext hx0
    change Submodule.Quotient.mk ((Pi.single i₀ (ψ ⟨x i₀, (hJmem _).1 hxJ⟩) : A)) = _
    rw [hsub]
  have h2 : Φ' x = Submodule.Quotient.mk (x * c₀) := by
    have h3 : Φ' x = x • Φ' 1 := by
      rw [← map_smul]; congr 1; rw [smul_eq_mul, mul_one]
    rw [h3, ← hc₀]
    rfl
  rw [h1] at h2
  rw [Submodule.Quotient.eq] at h2
  have h4 : ((Pi.single i₀ (ψ ⟨r, hr⟩) : A) - x * c₀) i₀ = 0 := h2
  rw [Pi.sub_apply, Pi.single_eq_same, Pi.mul_apply, hx0, sub_eq_zero] at h4
  change r • (c₀ i₀) = ψ ⟨r, hr⟩
  rw [smul_eq_mul, ← h4]

end DartLean
