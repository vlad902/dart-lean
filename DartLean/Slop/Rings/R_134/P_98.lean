module

public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.Rings.R_134.P_84
public import DartLean.Slop.Rings.R_134.Coords
import DartLean.Slop.Rings.R_134.GlobalDim

@[expose] public section

namespace DartLean

/-- For `0 ≠ n ∈ N`, the principal right ideal `n R = {0, n}` is a minimal right ideal. -/
theorem R_134.isAtom_span_op {n : R_134} (hn : n ∈ R_134.N) (hn0 : n ≠ 0) :
    IsAtom (Ideal.span {MulOpposite.op n} : Ideal R_134ᵐᵒᵖ) := by
  refine ⟨?_, fun q hq => ?_⟩
  · rw [Ne, Ideal.span_singleton_eq_bot]
    exact fun h => hn0 (MulOpposite.op_injective h)
  · by_contra hq0
    obtain ⟨x, hxq, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
    have hxs : x ∈ Ideal.span {MulOpposite.op n} := hq.le hxq
    rw [Ideal.mem_span_singleton'] at hxs
    obtain ⟨r, rfl⟩ := hxs
    obtain ⟨r, rfl⟩ := MulOpposite.op_surjective r
    rw [← MulOpposite.op_mul] at hxq hx0
    rcases R_134.N_mul_eq_zero_or_self hn r with h | h
    · exact hx0 (by rw [h, MulOpposite.op_zero])
    · rw [h] at hxq
      exact hq.not_ge ((Ideal.span_singleton_le_iff_mem q).mpr hxq)

/-- `RING_000134` does not have a simple right socle (`PROP_000098`): `𝔽₂ a` and `𝔽₂ b` are
distinct minimal right ideals. -/
@[dart_ring_property]
theorem not_P_98_right_R_134 : ¬ P_98.right R_134 := by
  intro h
  change IsSimpleModule R_134ᵐᵒᵖ (Ring.socle R_134ᵐᵒᵖ) at h
  rw [isSimpleModule_iff_isAtom] at h
  have key : ∀ n : R_134, n ∈ R_134.N → n ≠ 0 →
      (Ideal.span {MulOpposite.op n} : Ideal R_134ᵐᵒᵖ) = Ring.socle R_134ᵐᵒᵖ := fun n hn hn0 => by
    have ha := R_134.isAtom_span_op hn hn0
    exact (h.le_iff_eq ha.1).mp (TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr ha))
  have hab := (key _ R_134.a_mem_N R_134.a_ne_zero).trans (key _ R_134.b_mem_N R_134.b_ne_zero).symm
  have hmem : MulOpposite.op R_134.a ∈ (Ideal.span {MulOpposite.op R_134.b} : Ideal R_134ᵐᵒᵖ) := by
    rw [← hab]; exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_span_singleton'] at hmem
  obtain ⟨r, hr⟩ := hmem
  obtain ⟨r, rfl⟩ := MulOpposite.op_surjective r
  rw [← MulOpposite.op_mul, MulOpposite.op_inj] at hr
  rcases R_134.N_mul_eq_zero_or_self R_134.b_mem_N r with h2 | h2
  · exact R_134.a_ne_zero (hr ▸ h2)
  · exact R_134.a_ne_b (h2 ▸ hr).symm

namespace R_134

open Polynomial

theorem mem_span_z {y : R_134} (hy : y ∈ Ideal.span {z}) : y = 0 ∨ y = z := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  exact mul_z_eq_zero_or_self r

/-- `R z = {0, z}` is a minimal left ideal. -/
theorem isAtom_span_z : IsAtom (Ideal.span {z} : Ideal R_134) := by
  refine ⟨fun h => z_ne_zero (Ideal.span_singleton_eq_bot.mp h), fun q hq => ?_⟩
  by_contra hq0
  obtain ⟨y, hyq, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
  rcases mem_span_z (hq.le hyq) with h | h
  · exact hy0 h
  · rw [h] at hyq
    exact hq.not_ge ((Ideal.span_singleton_le_iff_mem q).mpr hyq)

/-- **Every minimal left ideal of `R_134` is `R z`.**  A minimal `L` contains no `x` with
`toPoly x ≠ 0` (else `L = R (c+1)² x ∌ x` by degrees), so `0 ≠ x ∈ L ∩ N` and `(c + 1) x = z`
or `x = z`. -/
theorem eq_span_z_of_isAtom {L : Ideal R_134} (hL : IsAtom L) : L = Ideal.span {z} := by
  have hz : z ∈ L := by
    obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL.1
    by_cases hp : toPoly x = 0
    · have hxN := N_subset (mem_N_of_toPoly_eq_zero hp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxN
      have hc := L.smul_mem (c + 1) hxL
      rw [smul_eq_mul, add_mul, one_mul] at hc
      rcases hxN with h | h | h | h
      · exact absurd h hx0
      · rwa [h, c_mul_a, add_comm] at hc
      · rwa [h, c_mul_b] at hc
      · rw [h] at hxL; exact hxL
    · exfalso
      have hyL : (c + 1) * ((c + 1) * x) ∈ L := L.smul_mem _ (L.smul_mem _ hxL)
      have hty : toPoly ((c + 1) * ((c + 1) * x)) = (X + 1) * ((X + 1) * toPoly x) := by
        rw [map_mul, map_mul, toPoly_c_add_one]
      have hy0 : (c + 1) * ((c + 1) * x) ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hty
        exact mul_ne_zero X_add_one_ne_zero (mul_ne_zero X_add_one_ne_zero hp) hty.symm
      have hspan : Ideal.span {(c + 1) * ((c + 1) * x)} = L :=
        (hL.le_iff.mp ((Ideal.span_singleton_le_iff_mem L).mpr hyL)).resolve_left
          (fun h => hy0 (Ideal.span_singleton_eq_bot.mp h))
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hspan ▸ hxL)
      have h1 := congrArg toPoly hr
      rw [map_mul, hty] at h1
      have h2 : (toPoly r * (X + 1) * (X + 1)) * toPoly x = 1 * toPoly x := by
        rw [one_mul]
        conv_rhs => rw [← h1]
        ring
      have h3 := mul_right_cancel₀ hp h2
      have hu : IsUnit (X + C 1 : Polynomial (ZMod 2)) :=
        IsUnit.of_mul_eq_one ((X + 1) * toPoly r) (by
          rw [map_one, show (X + 1) * ((X + 1) * toPoly r) = toPoly r * (X + 1) * (X + 1) by ring]
          exact h3)
      exact Polynomial.not_isUnit_X_add_C 1 hu
  exact ((hL.le_iff.mp ((Ideal.span_singleton_le_iff_mem L).mpr hz)).resolve_left
    isAtom_span_z.1).symm

end R_134

/-- The socle of `R_134`: `R z = 𝔽₂ z`. -/
@[dart_ring_fact]
theorem R_134_socle_eq : Ring.socle R_134 = Ideal.span {R_134.z} := by
  rw [socle_eq_sSup_atoms]
  exact le_antisymm (sSup_le fun L hL => (R_134.eq_span_z_of_isAtom hL).le)
    (le_sSup R_134.isAtom_span_z)

/-- **`RING_000134` has a simple left socle** (`PROP_000098`): every minimal left ideal lies in
`N` and equals `𝔽₂ z`, `z = a + b`. -/
@[dart_ring_property]
theorem P_98_left_R_134 : P_98.left R_134 := by
  change IsSimpleModule R_134 (Ring.socle R_134)
  rw [isSimpleModule_iff_isAtom, DartLean.R_134_socle_eq]
  exact R_134.isAtom_span_z

end DartLean
