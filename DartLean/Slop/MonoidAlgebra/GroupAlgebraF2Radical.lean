module

public import DartLean.Slop.MonoidAlgebra.GroupAlgebraF2CentralInvolution
public import Mathlib.Data.Finsupp.Fintype
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraNormOpposite
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.QuasiFrobenius.FrobeniusAlgebra
public import DartLean.Slop.QuasiFrobenius.FrobeniusLocal

@[expose] public section

/-! # Length, Loewy length and socle of a local group algebra `𝔽₂[G]`

Let `G` be a finite group such that `𝔽₂[G]` is local with Jacobson radical the augmentation
ideal `J = ker ε` (e.g. a `2`-group; `GroupAlgebraF2.jacobson_eq_augIdeal` proves it for the
groups of `GroupAlgebraF2CentralInvolution.lean`).

* **Length.**  `𝔽₂[G]/J = 𝔽₂`, so every simple module has two elements and the (left and right)
  length of `𝔽₂[G]` is `|G|` (`length_eq_card`, `length_op_eq_card`).
* **Loewy length.**  If `gen : ι → G` generates `G` (every element is a product
  `gprod gen l` of generators), then `J` is generated as a left ideal by the `1 + gen i`
  (`1 + gh = g(1 + h) + (1 + g)` in characteristic `2`), so `Jⁿ` is spanned by the words of
  length `n` in them (`pow_le_span_words`).  Right multiplication by `1 + g` acts on coefficient
  vectors by `c ↦ c + c(· g⁻¹)`, so a word's coefficient vector is the computable recursion
  `cw`, and `Jⁿ = 0 ≠ Jⁿ⁻¹` is a `decide`-able check (`loewyLengthLeft_eq_of_cw`).  Left and
  right Loewy length agree via the antipode `g ↦ g⁻¹` (`loewyLengthLeft_op_eq`).
* **Socle.**  A local group algebra is quasi-Frobenius, so its socle is simple; the norm element
  `N = ∑_g g` spans a minimal left ideal `{0, N}`, so the socle is `𝔽₂·N` on both sides
  (`socle_eq_span_normElt`, `socle_op_eq_span_normElt`). -/

universe u

namespace DartLean

namespace GroupAlgebraF2

open MonoidAlgebra

variable {G : Type u} [Group G]

/-! ### Length -/

/-- `r² - r` has augmentation `0`. -/
theorem mul_self_sub_mem_augIdeal (r : MonoidAlgebra (ZMod 2) G) : r * r - r ∈ augIdeal G := by
  rw [mem_augIdeal, map_sub, map_mul]
  exact (by decide : ∀ t : ZMod 2, t * t - t = 0) _

omit [Group G] in
theorem natCard_eq [Fintype G] : Nat.card (MonoidAlgebra (ZMod 2) G) = 2 ^ Fintype.card G := by
  rw [Nat.card_congr
      (⟨MonoidAlgebra.coeff, MonoidAlgebra.ofCoeff, fun _ => rfl, fun _ => rfl⟩ :
        MonoidAlgebra (ZMod 2) G ≃ (G →₀ ZMod 2)),
    Nat.card_congr Finsupp.equivFunOnFinite, Nat.card_fun]
  simp

omit [Group G] in
instance [Finite G] : Finite (MonoidAlgebra (ZMod 2) G) :=
  Finite.of_equiv (G → ZMod 2) (Finsupp.equivFunOnFinite.symm.trans
    ⟨MonoidAlgebra.ofCoeff, MonoidAlgebra.coeff, fun _ => rfl, fun _ => rfl⟩)

/-- **Left length of `𝔽₂[G]` is `|G|`** when its radical is the augmentation ideal. -/
theorem length_eq_card [Fintype G] (hJ : Ring.jacobson (MonoidAlgebra (ZMod 2) G) = augIdeal G) :
    Module.length (MonoidAlgebra (ZMod 2) G) (MonoidAlgebra (ZMod 2) G) = Fintype.card G :=
  length_self_eq_of_boolean (fun r => hJ ▸ mul_self_sub_mem_augIdeal r) natCard_eq

/-- **Right length of `𝔽₂[G]` is `|G|`** when its radical is the augmentation ideal. -/
theorem length_op_eq_card [Fintype G] (hJ : Ring.jacobson (MonoidAlgebra (ZMod 2) G) = augIdeal G) :
    Module.length (MonoidAlgebra (ZMod 2) G)ᵐᵒᵖ (MonoidAlgebra (ZMod 2) G)ᵐᵒᵖ =
      Fintype.card G :=
  length_op_eq_of_boolean (fun r => hJ ▸ mul_self_sub_mem_augIdeal r) natCard_eq

/-! ### Loewy length from words in the generators -/

section Words

variable {ι : Type*} (gen : ι → G)

/-- The radical generators `1 + gen i`. -/
noncomputable def ugen (i : ι) : MonoidAlgebra (ZMod 2) G := 1 + single (gen i) 1

theorem coeff_mul_ugen (x : MonoidAlgebra (ZMod 2) G) (i : ι) (g : G) :
    (x * ugen gen i).coeff g = x.coeff g + x.coeff (g * (gen i)⁻¹) := by
  rw [ugen, mul_add, mul_one, coeff_add, Finsupp.add_apply, coeff_mul_single_apply, mul_one]

/-- The coefficient vector of a word `genWord (ugen gen) l`, computed by the recursion of
`coeff_mul_ugen`. -/
def cw [DecidableEq G] : List ι → G → ZMod 2
  | [] => fun g => if g = 1 then 1 else 0
  | b :: l => fun g => cw l g + cw l (g * (gen b)⁻¹)

theorem coeff_genWord [DecidableEq G] (l : List ι) (g : G) :
    (genWord (ugen gen) l).coeff g = cw gen l g := by
  induction l generalizing g with
  | nil =>
    simp only [genWord, cw, one_def, coeff_single, Finsupp.single_apply]
    by_cases h : g = 1 <;> simp [h, eq_comm]
  | cons b l ih => rw [genWord, coeff_mul_ugen, ih, ih]; rfl

theorem ugen_mem_augIdeal (i : ι) : ugen gen i ∈ augIdeal G := by
  rw [mem_augIdeal, ugen, map_add, map_one, aug_single]; decide

/-- Right-to-left products of generators. -/
def gprod : List ι → G
  | [] => 1
  | b :: l => gen b * gprod l

theorem single_add_one_mem (l : List ι) :
    (single (gprod gen l) 1 + 1 : MonoidAlgebra (ZMod 2) G) ∈
      Ideal.span (Set.range (ugen gen)) := by
  induction l with
  | nil => rw [gprod, ← one_def, add_self]; exact zero_mem _
  | cons b l ih =>
    have hb : ugen gen b ∈ Ideal.span (Set.range (ugen gen)) := Ideal.subset_span ⟨b, rfl⟩
    have h : (single (gprod gen (b :: l)) 1 + 1 : MonoidAlgebra (ZMod 2) G)
        = single (gen b) 1 * (single (gprod gen l) 1 + 1) + ugen gen b := by
      rw [gprod, ugen, mul_add, mul_one, single_mul_single, one_mul,
        add_comm (1 : MonoidAlgebra (ZMod 2) G) (single (gen b) 1), ← add_assoc,
        add_assoc _ (single (gen b) 1) (single (gen b) 1), add_self, add_zero]
    rw [h]
    exact add_mem (Ideal.mul_mem_left _ _ ih) hb

/-- If the `gen i` generate `G`, the augmentation ideal is the left ideal generated by the
`1 + gen i`. -/
theorem augIdeal_le_span [Finite G] (hgen : ∀ g : G, ∃ l, gprod gen l = g) :
    augIdeal G ≤ Ideal.span (Set.range (ugen gen)) := by
  classical
  have := Fintype.ofFinite G
  intro x hx
  have hx0 : aug G x = 0 := mem_augIdeal.mp hx
  have hP : ∀ g, (single g 1 + 1 : MonoidAlgebra (ZMod 2) G) ∈
      Ideal.span (Set.range (ugen gen)) := fun g => by
    obtain ⟨l, rfl⟩ := hgen g
    exact single_add_one_mem gen l
  have hsum : x = ∑ g, x.coeff g • (single g 1 + 1 : MonoidAlgebra (ZMod 2) G) := by
    refine coeff_injective (Finsupp.ext fun h => ?_)
    rw [coeff_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ i, (x.coeff i • (single i 1 + 1 : MonoidAlgebra (ZMod 2) G)).coeff h
        = x.coeff i * (if i = h then 1 else 0) +
          x.coeff i * (1 : MonoidAlgebra (ZMod 2) G).coeff h := by
      intro i
      rw [coeff_smul, coeff_add, coeff_single, Finsupp.smul_apply, Finsupp.add_apply,
        Finsupp.single_apply, smul_eq_mul, mul_add]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ g, x.coeff g * (if g = h then 1 else 0) = x.coeff h := by simp
    have h2 : ∑ g, x.coeff g * (1 : MonoidAlgebra (ZMod 2) G).coeff h
        = aug G x * (1 : MonoidAlgebra (ZMod 2) G).coeff h := by
      rw [← Finset.sum_mul, aug_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rw [h1, h2, hx0, zero_mul, add_zero]
  rw [hsum]
  exact Submodule.sum_mem _ fun g _ => Submodule.smul_of_tower_mem _ _ (hP g)

/-- **Loewy length of `𝔽₂[G]` from the word recursion `cw`**: if the radical is the
augmentation ideal, the `gen i` generate `G`, every word of length `n + 1` in the `1 + gen i`
vanishes and some word of length `n` does not, then the Loewy length is `n + 1`. -/
theorem loewyLengthLeft_eq_of_cw [Finite G] [DecidableEq G]
    (hJ : Ring.jacobson (MonoidAlgebra (ZMod 2) G) = augIdeal G)
    (hgen : ∀ g : G, ∃ l, gprod gen l = g) (n : ℕ)
    (hvan : ∀ l : List ι, l.length = n + 1 → ∀ g, cw gen l g = 0)
    (l₀ : List ι) (hl₀ : l₀.length = n) (g₀ : G) (hne : cw gen l₀ g₀ ≠ 0) :
    loewyLengthLeft (MonoidAlgebra (ZMod 2) G) = ((n + 1 : ℕ) : WithTop Ordinal.{u}) := by
  have hle : Ring.jacobson (MonoidAlgebra (ZMod 2) G) ≤ Ideal.span (Set.range (ugen gen)) :=
    hJ ▸ augIdeal_le_span gen hgen
  refine loewyLengthLeft_eq_succ_of_finite ?_ ?_
  · refine pow_eq_bot_of_words (ugen gen) _ hle (n + 1) fun l hl => ?_
    refine coeff_injective (Finsupp.ext fun g => ?_)
    rw [coeff_genWord]
    exact hvan l hl g
  · intro h
    have hw := genWord_mem_pow (ugen gen) (Ring.jacobson (MonoidAlgebra (ZMod 2) G))
      (fun i => hJ ▸ ugen_mem_augIdeal gen i) l₀
    rw [hl₀, h, Ideal.mem_bot] at hw
    apply hne
    rw [← coeff_genWord, hw]
    rfl

end Words

/-! ### Socle -/

variable (G)

/-- **The socle of a local `𝔽₂[G]` is `𝔽₂·N`**, `N = ∑_g g`: the ring is quasi-Frobenius and
local, so its socle is simple, and `{0, N}` is a minimal left ideal. -/
theorem socle_eq_span_normElt [Fintype G] [IsLocalRing (MonoidAlgebra (ZMod 2) G)] :
    Ring.socle (MonoidAlgebra (ZMod 2) G) =
      Ideal.span ({GroupAlgebraNorm.normElt (ZMod 2) G} : Set (MonoidAlgebra (ZMod 2) G)) := by
  have hatom : IsAtom (Ideal.span
      ({GroupAlgebraNorm.normElt (ZMod 2) G} : Set (MonoidAlgebra (ZMod 2) G))) := by
    refine GroupAlgebraNorm.isAtom_span_normElt (k := ZMod 2) (G := G) fun c => ?_
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with h | h
    · exact Or.inl (by rw [h, zero_smul])
    · exact Or.inr (by rw [h, one_smul])
  have hsoc : IsAtom (Ring.socle (MonoidAlgebra (ZMod 2) G)) :=
    isSimpleModule_iff_isAtom.mp (P_98_of_isLocalRing_of_P_19 _
      (GroupAlgebraFrobenius.P_19_monoidAlgebra (ZMod 2) G))
  exact ((hsoc.le_iff.mp (le_socle_of_isAtom hatom)).resolve_left hatom.1).symm

/-- **The right socle of a local `𝔽₂[G]` is `𝔽₂·N`** (transport by the antipode). -/
theorem socle_op_eq_span_normElt [Fintype G] [IsLocalRing (MonoidAlgebra (ZMod 2) G)] :
    Ring.socle (MonoidAlgebra (ZMod 2) G)ᵐᵒᵖ =
      Ideal.span ({MulOpposite.op (GroupAlgebraNorm.normElt (ZMod 2) G)} :
        Set (MonoidAlgebra (ZMod 2) G)ᵐᵒᵖ) :=
  GroupAlgebraNorm.socle_op_eq_span_normElt (ZMod 2) G (socle_eq_span_normElt G)

end GroupAlgebraF2

/-- **Left and right Loewy length of a group algebra agree**, via the antipode `g ↦ g⁻¹`. -/
theorem loewyLengthLeft_groupAlgebra_op_eq (k G : Type u) [CommRing k] [Group G] :
    loewyLengthLeft (MonoidAlgebra k G)ᵐᵒᵖ = loewyLengthLeft (MonoidAlgebra k G) :=
  (loewyLengthLeft_ringEquiv (groupAlgebraOpRingEquiv k G)).symm

end DartLean
