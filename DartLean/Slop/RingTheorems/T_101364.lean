module

public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.Localization.OpNonZeroDivisors
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_148.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101364` — prime ∧ max ring (right) ∧ Goldie (left or right) ⟹ primitive (right)

This merges the two candidate rules "prime ∧ right max ∧ left Goldie ⟹ right primitive" and
"prime ∧ right max ∧ right Goldie ⟹ right primitive" into one statement with a "left or right"
Goldie hypothesis. It generalises `T_100847` (the domain case).

**Proof** (left-handed; the right version is the left one at `Rᵐᵒᵖ`). Let `A` be a nontrivial prime
left max ring, Goldie on one side.

1. *Every nonzero two-sided ideal `I` of `A` contains a regular element.* `I` is an essential left
   ideal and an essential right ideal (`Goldie.isEssential_of_prime`, on `A` or on `Aᵐᵒᵖ`), and an
   essential one-sided ideal of a semiprime Goldie ring on that side contains a regular element
   (Goldie's theorem, `Goldie.exists_mem_nonZeroDivisors_of_isEssential`).
2. *An injective left module `E` is divisible by every `c` with zero left annihilator.* The map
   `A → A`, `r ↦ r c` is injective, so `r ↦ r • e` extends along it to `h : A → E`, and
   `e = c • h 1`.
3. Embed `A` in an injective `E`. As `E ≠ 0` and `A` is left max, `E` has a maximal submodule `N`;
   `S = E ⧸ N` is simple. Its annihilator is a two-sided ideal; if it were nonzero it would contain a
   regular `c` by step 1, and then `S = c S = 0` by step 2. So `S` is faithful.

No classical quotient ring is needed: an injective module replaces it. Only the fact that every
nonzero ideal contains an element with zero left annihilator is used.

**Hypotheses.** `Nontrivial R` is added: the zero ring is prime, max and Goldie but not primitive.

**Citation.** No published source is known. -/

namespace PrimeGoldieMaxPrimitive

variable {A : Type u} [Ring A]

/-- An injective left module is divisible by every element with zero left annihilator. -/
theorem exists_smul_eq {E : Type u} [AddCommGroup E] [Module A E] [Module.Injective A E]
    {c : A} (hc : ∀ r : A, r * c = 0 → r = 0) (e : E) : ∃ e' : E, c • e' = e := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton A A c) := by
    intro r s hrs
    have : (r - s) * c = 0 := by
      simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hrs
      rw [sub_mul, hrs, sub_self]
    exact sub_eq_zero.mp (hc _ this)
  obtain ⟨h, hh⟩ := Module.Injective.extension_property (R := A) (M := E) (P := A) (P' := A) _ hinj
    (LinearMap.toSpanSingleton A E e)
  refine ⟨h 1, ?_⟩
  have := congrArg (fun φ => φ 1) hh
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
    one_smul] at this
  rw [← this, ← map_smul, smul_eq_mul, mul_one]

/-- **A left max ring in which every nonzero two-sided ideal contains an element with zero left
annihilator is left primitive.** -/
theorem P_74_left [Nontrivial A] (h148 : P_148.left A)
    (hreg : ∀ I : Ideal A, (∀ a ∈ I, ∀ r : A, a * r ∈ I) → I ≠ ⊥ →
      ∃ c ∈ I, ∀ r : A, r * c = 0 → r = 0) :
    P_74.left A := by
  obtain ⟨E, _, _, j, hj, hEinj⟩ := exists_injective_embedding (R := A) A
  have : Nontrivial E := hj.nontrivial
  obtain ⟨N, hN⟩ := h148 E inferInstance
  have hsimple : IsSimpleModule A (E ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  refine ⟨E ⧸ N, inferInstance, inferInstance, hsimple, ⟨fun {r s} hrs => ?_⟩⟩
  by_contra hne
  let I : Ideal A :=
    { carrier := {x | ∀ v : E ⧸ N, x • v = 0}
      add_mem' := fun {x y} hx hy v => by
        rw [add_smul, hx v, hy v, add_zero]
      zero_mem' := fun v => zero_smul A v
      smul_mem' := fun a x hx v => by
        rw [smul_eq_mul, mul_smul, hx, smul_zero] }
  have hIr : ∀ a ∈ I, ∀ t : A, a * t ∈ I := fun a ha t v => by
    rw [mul_smul]
    exact ha _
  have hd : r - s ∈ I := fun v => by rw [sub_smul, hrs v, sub_self]
  have hI : I ≠ ⊥ := fun hbot => by
    have : r - s ∈ (⊥ : Ideal A) := hbot ▸ hd
    exact hne (sub_eq_zero.mp ((Submodule.mem_bot A).mp this))
  obtain ⟨c, hcI, hc⟩ := hreg I hIr hI
  have : Nontrivial (E ⧸ N) := IsSimpleModule.nontrivial A _
  obtain ⟨v, hv⟩ := exists_ne (0 : E ⧸ N)
  obtain ⟨e, rfl⟩ := N.mkQ_surjective v
  obtain ⟨e', he'⟩ := exists_smul_eq hc e
  apply hv
  rw [← he', map_smul]
  exact hcI _

/-- In a prime left Goldie ring every nonzero two-sided ideal contains a regular element. -/
theorem exists_mem_nonZeroDivisors_of_left (h9 : P_9 A) (h86 : P_86.left A) (I : Ideal A)
    (hIr : ∀ a ∈ I, ∀ r : A, a * r ∈ I) (hI : I ≠ ⊥) : ∃ c ∈ I, c ∈ nonZeroDivisors A := by
  have hsemi := Goldie.semiprime_of_prime h9
  exact Goldie.exists_mem_nonZeroDivisors_of_isEssential hsemi
    (Goldie.isLeftNonsingular_of_semiprime hsemi h86.2) h86.1 (Goldie.isEssential_of_prime h9 hIr hI)

/-- In a prime right Goldie ring every nonzero two-sided ideal contains a regular element. -/
theorem exists_mem_nonZeroDivisors_of_right (h9 : P_9 A) (h86 : P_86.right A) (I : Ideal A)
    (hIr : ∀ a ∈ I, ∀ r : A, a * r ∈ I) (hI : I ≠ ⊥) : ∃ c ∈ I, c ∈ nonZeroDivisors A := by
  let I' : Ideal Aᵐᵒᵖ :=
    { carrier := {x | x.unop ∈ I}
      add_mem' := fun {x y} hx hy => I.add_mem hx hy
      zero_mem' := I.zero_mem
      smul_mem' := fun a x hx => hIr _ hx a.unop }
  have hI'r : ∀ a ∈ I', ∀ r : Aᵐᵒᵖ, a * r ∈ I' := fun a ha r => I.smul_mem r.unop ha
  have hI' : I' ≠ ⊥ := by
    obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
    refine (Submodule.ne_bot_iff I').mpr ⟨MulOpposite.op a, haI, ?_⟩
    exact fun h => ha0 (MulOpposite.op_injective h)
  obtain ⟨c, hcI, hc⟩ :=
    exists_mem_nonZeroDivisors_of_left (A := Aᵐᵒᵖ) (P_9.symmetric h9) h86 I' hI'r hI'
  exact ⟨c.unop, hcI, unop_mem_nonZeroDivisors_iff.mpr hc⟩

/-- **A nontrivial prime left max ring that is Goldie on either side is left primitive.** -/
theorem P_74_left_of_goldie [Nontrivial A] (h148 : P_148.left A) (h9 : P_9 A)
    (h86 : P_86.left A ∨ P_86.right A) : P_74.left A := by
  refine P_74_left h148 fun I hIr hI => ?_
  obtain ⟨c, hcI, hc⟩ := h86.elim
    (fun h => exists_mem_nonZeroDivisors_of_left h9 h I hIr hI)
    (fun h => exists_mem_nonZeroDivisors_of_right h9 h I hIr hI)
  exact ⟨c, hcI, fun r hr => hc.2 r hr⟩

end PrimeGoldieMaxPrimitive

variable {R : Type u} [Ring R] [Nontrivial R]

/-- **`T_101364_left`**: a nontrivial prime left max ring that is left or right Goldie is left
primitive. -/
theorem T_101364_left : P_148.left R ∧ P_9 R ∧ (P_86.left R ∨ P_86.right R) → P_74.left R :=
  fun ⟨h148, h9, h86⟩ => PrimeGoldieMaxPrimitive.P_74_left_of_goldie h148 h9 h86

/-- **`T_101364`**: a nontrivial prime right max ring that is left or right Goldie is right
primitive. -/
@[dart_ring_theorem]
theorem T_101364 : P_148.right R ∧ P_9 R ∧ (P_86.left R ∨ P_86.right R) → P_74.right R :=
  fun ⟨h148, h9, h86⟩ => PrimeGoldieMaxPrimitive.P_74_left_of_goldie (A := Rᵐᵒᵖ) h148
    (P_9.symmetric h9) (h86.symm.imp id (RingProperty.right_op_of_left R))

end DartLean
