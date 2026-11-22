module

public import DartLean.Slop.Rings.R_52.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Socle.LoewyEvConst
public import DartLean.Slop.Rings.R_52.Socle
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- An ideal containing every coordinate idempotent contains every eventually-zero element. -/
theorem R_52_mem_of_eventually_zero {N : Ideal R_52} (hN : ∀ n, R_52_e n ∈ N)
    {x : R_52} {K : ℕ} (hx : ∀ i, K ≤ i → x.val i = 0) : x ∈ N := by
  classical
  have hsum : x = ∑ i ∈ Finset.range K, x * R_52_e i := by
    refine Subtype.ext (funext fun j => ?_)
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    have hterm : ∀ i ∈ Finset.range K,
        (x * R_52_e i).val j = if j = i then x.val j else 0 := by
      intro i _
      change x.val j * (R_52_e i).val j = _
      rw [R_52_e_apply]
      by_cases hji : j = i <;> simp [hji]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_ite_eq (Finset.range K) j (fun _ => x.val j)]
    by_cases hj : j < K
    · simp [hj]
    · simp only [Finset.mem_range, hj, ite_false]
      exact hx j (Nat.not_lt.mp hj)
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hN i)

@[dart_ring_fact]
theorem R_52_card_eq : Cardinal.mk R_52 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 R_52

@[dart_ring_fact]
theorem R_52_krullDim_eq : ringClassicalKrullDim R_52 = 0 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp R_52_krullDimLE_zero)

/-- DART's `DIM_000002` (composition length) for `RING_000052` (the countably infinite Boolean
ring of eventually constant `𝔽₂`-sequences): `∞`.  The coordinate idempotents `evConstE n` give a
strictly increasing chain of ideals, so `R_52` is not Noetherian, hence not Artinian. -/
@[dart_ring_fact]
theorem R_52_length_eq : Module.length R_52 R_52 = ⊤ :=
  length_self_eq_top_of_piSingle (R := R_52) (D := ZMod 2)
    (Subring.subtype evConstSubring₂) evConstE (fun _ => rfl)

/-- DART's `DIM_000002` (composition length) for `RING_000052`, **right** value: `∞`.
`R_52` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_52_length_op_eq : Module.length R_52ᵐᵒᵖ R_52ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_52]; exact R_52_length_eq

/-- **DART's `DIM_000007` for `RING_000052`**, left: Loewy length `2`.  The socle (the finitely
supported sequences) is a maximal ideal with quotient `𝔽₂`, and `R_52` is not semisimple (its
composition length is infinite).  The ring is commutative, so this is also the right cell. -/
@[dart_ring_fact]
theorem R_52_loewyLength_eq : loewyLengthLeft R_52 = 2 := by
  apply loewyLengthLeft_eq_two_of_socle_isCoatom
  refine ⟨fun h => ?_, fun I hI => ?_⟩
  · have hss : IsSemisimpleRing R_52 := (socle_eq_top_iff_isSemisimpleRing R_52).mp h
    exact (length_self_eq_top_iff R_52).1 R_52_length_eq inferInstance
  · obtain ⟨x, hxI, hxS⟩ := Set.exists_of_ssubset hI
    obtain ⟨c, K, hc⟩ := x.property
    rcases DartLean.SemiArtinianCompletion.zmod2_cases c with rfl | rfl
    · exact absurd (R_52_mem_of_eventually_zero R_52_e_mem_socle (fun i hi => hc i hi)) hxS
    · have h1x : (1 - x) ∈ Ring.socle R_52 :=
        R_52_mem_of_eventually_zero R_52_e_mem_socle (K := K) fun i hi => by
          change (1 : R_52).val i - x.val i = 0
          rw [hc i hi]
          simp
      have hone : (1 : R_52) = (1 - x) + x := by ring
      exact (Ideal.eq_top_iff_one I).mpr (hone ▸ I.add_mem (hI.le h1x) hxI)

end DartLean
