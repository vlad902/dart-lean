module

public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.Socle.Socle
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section

universe u

namespace DartLean

/-! # A commutative local chain ring with essential socle is a dual ring

This is the general form of DART's `PROP_000091` cell for the uniserial rings `RING_000051`
(Norton) and `RING_000054` (Clark), and it needs no classification of the ideal lattice.

Only `ann(ann B) ⊆ B` has content.  Suppose `z ∈ ann(ann B)` but `z ∉ B`.

* Comparability plus locality force `B ⊆ z·𝔪`: for `b ∈ B` the principal ideals `(b)` and `(z)`
  are comparable, and `(z) ≤ (b)` would put `z` in `B`, so `b = z r`; and `r` a unit would again
  put `z` in `B`, so `r ∈ 𝔪`.
* The socle is essential and `zR ≠ 0`, so `zR` meets the socle: there is `y` with `s = z y ≠ 0`
  and `s ∈ soc(R)`.
* Then `y ∈ ann(B)`: for `b = z r ∈ B` with `r ∈ 𝔪 = J(R)`, `b y = r · (z y) = r s = 0`, because
  the Jacobson radical annihilates the socle (`jacobson_mul_socle_eq_zero`).
* But `z y = s ≠ 0`, contradicting `z ∈ ann(ann B)`.

The hypotheses are exactly the two cells `PROP_000076` (uniserial) and `PROP_000101` (essential
socle), so on a commutative local chain ring the dual-ring cell comes for free once the socle has
been shown essential. -/

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- **A commutative local chain ring with essential socle is a dual ring** (`PROP_000091`). -/
theorem P_91_of_chain_of_isEssential_socle
    (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) (hess : IsEssential (Ring.socle R)) :
    P_91.left R := by
  intro B
  ext z
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hz ↦ ?_, fun hzB y hy ↦ hy z hzB⟩
  by_contra hzB
  have hz0 : z ≠ 0 := fun h ↦ hzB (h ▸ B.zero_mem)
  -- `B ⊆ z 𝔪`
  have hBz : ∀ b ∈ B, ∃ r ∈ IsLocalRing.maximalIdeal R, b = z * r := by
    intro b hb
    have hle : Ideal.span ({b} : Set R) ≤ Ideal.span ({z} : Set R) := by
      rcases hchain (Ideal.span ({b} : Set R)) (Ideal.span ({z} : Set R)) with h | h
      · exact h
      · exact absurd (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)
          (h (Ideal.subset_span rfl))) hzB
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.subset_span rfl))
    refine ⟨r, ?_, by rw [← hr]; ring⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨U, rfl⟩ := hu
    refine hzB ?_
    have hzb : z = b * (↑U⁻¹ : R) := by
      rw [← hr, mul_comm (↑U : R) z, mul_assoc]
      simp
    rw [hzb]
    exact Ideal.mul_mem_right _ _ hb
  -- the socle meets `zR`
  have hzne : Ideal.span ({z} : Set R) ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨s, hs, hs0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (hess (Ideal.span ({z} : Set R)) hzne)
  obtain ⟨hsoc, hspan⟩ := hs
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hspan
  -- `y` annihilates `B`
  have hyann : ∀ b ∈ B, b * y = 0 := by
    intro b hb
    obtain ⟨r, hr, rfl⟩ := hBz b hb
    have hrj : r ∈ Ring.jacobson R := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hr
    calc z * r * y = r * (y * z) := by ring
      _ = r * s := by rw [hy]
      _ = 0 := jacobson_mul_socle_eq_zero hrj hsoc
  -- but it does not annihilate `z`
  refine hs0 ?_
  rw [← hy, mul_comm]
  exact hz y hyann

omit [IsLocalRing R] in
/-- **In a chain ring a nonzero socle is automatically essential.**  The socle and any nonzero
ideal `I` are comparable, so `socle R ⊓ I` is whichever of the two is smaller, and neither is
`⊥`.  (Only the chain hypothesis is used; commutativity and locality are irrelevant here, and the
same one-line argument works over any ring whose left ideals form a chain.)

Consequently `PROP_000101` (essential socle) may be replaced by the weaker `PROP_000100`
(nonzero socle) in `P_91_of_chain_of_isEssential_socle` — see `P_91_of_chain_of_socle_ne_bot`
and the `T_100018` docstring. -/
theorem isEssential_socle_of_chain_of_ne_bot
    (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) (hne : Ring.socle R ≠ ⊥) :
    IsEssential (Ring.socle R) := by
  intro I hI
  rcases hchain (Ring.socle R) I with h | h
  · rwa [inf_eq_left.mpr h]
  · rwa [inf_eq_right.mpr h]

/-- The strengthened form of `P_91_of_chain_of_isEssential_socle`: for a commutative local chain
ring a *nonzero* socle already forces the dual-ring property, because in a chain ring a nonzero
socle is essential (`isEssential_socle_of_chain_of_ne_bot`). -/
theorem P_91_of_chain_of_socle_ne_bot
    (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) (hne : Ring.socle R ≠ ⊥) :
    P_91.left R :=
  P_91_of_chain_of_isEssential_socle hchain (isEssential_socle_of_chain_of_ne_bot hchain hne)

end DartLean
