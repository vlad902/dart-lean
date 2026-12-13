module

public import DartLean.Slop.Localization.GoldieQuotient
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.Distributive.UniserialNoetherian

@[expose] public section

/-! # The classical left quotient of a left chain ring

The classical left quotient of a left chain ring is again left chain. Its
nonunits are the Jacobson radical. The contraction of that radical consists
of the nonregular elements of the original ring, and its image is stable
under right multiplication by any left fraction.
-/

namespace DartLean.CompactChainOre

open OreLocalization MulOpposite

universe u

variable {L : Type u} [Ring L] [OreSet (nonZeroDivisors L)]

local notation "Q" => OreLocalization (nonZeroDivisors L) L
local notation "ι" => (GoldieQuotient.ι : L →+* Q)

/-- Left comparability passes to the left Ore localization by contracting left ideals. -/
theorem chain_quotient (hL : P_76.left L) : P_76.left Q := by
  intro I J
  have recover (I K : Ideal Q) (h : I.comap ι ≤ K.comap ι) : I ≤ K := by
    intro x hx
    obtain ⟨r, s, hsr⟩ := GoldieQuotient.exists_mul_eq x
    have hr : r ∈ I.comap ι := by
      change ι r ∈ I
      rw [← hsr]
      exact I.mul_mem_left _ hx
    have hsx : ι (s : L) * x ∈ K := hsr ▸ h hr
    let u := numeratorUnit s
    have heq : ((u⁻¹ : Qˣ) : Q) * (ι (s : L) * x) = x := by
      change ((u⁻¹ : Qˣ) : Q) * ((u : Q) * x) = x
      rw [← mul_assoc, Units.inv_mul, one_mul]
    exact heq ▸ K.mul_mem_left _ hsx
  rcases hL (I.comap ι) (J.comap ι) with h | h
  · exact Or.inl (recover I J h)
  · exact Or.inr (recover J I h)

/-- An element of the original ring becomes a unit precisely when it is regular. -/
theorem isUnit_ι_iff {a : L} : IsUnit (ι a) ↔ a ∈ nonZeroDivisors L := by
  constructor
  · intro hu
    refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · apply GoldieQuotient.ι_injective
      rw [map_zero]
      exact hu.mul_right_eq_zero.mp (by rw [← map_mul, hx, map_zero])
    · apply GoldieQuotient.ι_injective
      rw [map_zero]
      exact hu.mul_left_eq_zero.mp (by rw [← map_mul, hx, map_zero])
  · exact fun ha => GoldieQuotient.isUnit_ι ⟨a, ha⟩

/-- All two-sided non-zero-divisors of the classical left quotient are invertible. -/
theorem isUnit_of_regular_quotient {x : Q} (hx : x ∈ nonZeroDivisors Q) : IsUnit x := by
  obtain ⟨a, s, hsa⟩ := GoldieQuotient.exists_mul_eq x
  have hs := GoldieQuotient.isUnit_ι s
  have ha : ι a ∈ nonZeroDivisors Q :=
    hsa ▸ (nonZeroDivisors Q).mul_mem hs.mem_nonZeroDivisors hx
  have hreg : a ∈ nonZeroDivisors L := by
    refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
    · apply GoldieQuotient.ι_injective
      rw [map_zero]
      exact (mem_nonZeroDivisors_iff.mp ha).1 _ (by rw [← map_mul, hy, map_zero])
    · apply GoldieQuotient.ι_injective
      rw [map_zero]
      exact (mem_nonZeroDivisors_iff.mp ha).2 _ (by rw [← map_mul, hy, map_zero])
  have hu : IsUnit (ι (s : L) * x) := hsa.symm ▸ isUnit_ι_iff.mpr hreg
  obtain ⟨t, ht⟩ := hs
  have h' := t⁻¹.isUnit.mul hu
  rw [← ht, ← mul_assoc, Units.inv_mul, one_mul] at h'
  exact h'

/-- The nonregular elements form the contraction of the radical of the classical left quotient. -/
noncomputable def denominatorIdeal : Ideal L := (Ring.jacobson Q).comap ι

instance : (denominatorIdeal (L := L)).IsTwoSided := by
  unfold denominatorIdeal
  infer_instance

theorem mem_denominatorIdeal_iff [IsLocalRing Q] {a : L} :
    a ∈ denominatorIdeal ↔ a ∉ nonZeroDivisors L := by
  change ι a ∈ Ring.jacobson Q ↔ _
  rw [← isUnit_ι_iff]
  exact ⟨RadicalShape.not_isUnit_of_mem_jacobson, IsLocalRing.mem_jacobson_of_not_isUnit⟩

/-- Every element of the denominator ideal is right divisible by each regular element,
with quotient again in the denominator ideal. -/
theorem denominatorIdeal_right_division [IsLocalRing Q] (hL : P_76.left L)
    {p : L} (hp : p ∈ denominatorIdeal) (s : nonZeroDivisors L) :
    ∃ a ∈ denominatorIdeal, p = a * (s : L) := by
  rcases UniserialNoeth.lc_of_P76 hL p (s : L) with ⟨a, ha⟩ | ⟨a, ha⟩
  · refine ⟨a, ?_, ha⟩
    change ι a ∈ Ring.jacobson Q
    have he : ι p * (↑(numeratorUnit s)⁻¹ : Q) = ι a := by
      rw [ha, map_mul, mul_assoc]
      change ι a * ((↑(numeratorUnit s) : Q) * ↑(numeratorUnit s)⁻¹) = ι a
      rw [Units.mul_inv, mul_one]
    exact he ▸ (Ring.jacobson Q).mul_mem_right _ hp
  · exfalso
    have h : ι (s : L) ∈ Ring.jacobson Q := by
      rw [ha, map_mul]
      exact (Ring.jacobson Q).mul_mem_left _ hp
    exact RadicalShape.not_isUnit_of_mem_jacobson h (GoldieQuotient.isUnit_ι s)

/-- The image of the denominator ideal is closed under right multiplication by left fractions. -/
theorem exists_mul_ι_eq [IsLocalRing Q] (hL : P_76.left L)
    {p : L} (hp : p ∈ denominatorIdeal) (q : Q) :
    ∃ a ∈ denominatorIdeal, ι p * q = ι a := by
  obtain ⟨r, s, he⟩ := GoldieQuotient.exists_mul_eq q
  obtain ⟨b, hb, hpb⟩ := denominatorIdeal_right_division hL hp s
  refine ⟨b * r, (denominatorIdeal (L := L)).mul_mem_right _ hb, ?_⟩
  rw [hpb, map_mul, mul_assoc, he, map_mul]

end DartLean.CompactChainOre

