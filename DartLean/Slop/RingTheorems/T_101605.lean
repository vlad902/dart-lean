module

public import DartLean.Slop.RingTheorems.T_100691
public import DartLean.Slop.RingTheorems.T_100855
public import DartLean.Slop.Regular.StableRange

@[expose] public section

universe u

namespace DartLean

/-! # Semipotent NI rings are stably finite

The nil ideal lies in the Jacobson radical. The quotient by the nil ideal is reduced
and remains semipotent, so it is stably finite by the Abelian semipotent case. Stable
finiteness lifts modulo the nil ideal. No published source for this rule is known.
-/

@[dart_ring_theorem]
theorem T_101605 {R : Type u} [Ring R] : P_48 R ∧ P_33 R → P_42 R := by
  rintro ⟨hsem, hNI⟩
  let N := NITwoPrimal.nilIdeal hNI
  let q := Ideal.Quotient.mk N
  have hN : N ≤ Ring.jacobson R := fun _ hx =>
    NITNilTwoPrimal.mem_jacobson_of_isNilpotent hNI hx
  have hJ : Ideal.comap q (Ring.jacobson (R ⧸ N)) = Ring.jacobson R := by
    rw [← Ideal.jacobson_bot, Ideal.comap_jacobson_of_surjective Ideal.Quotient.mk_surjective]
    change (RingHom.ker q).jacobson = Ring.jacobson R
    rw [Ideal.mk_ker]
    rw [← Ideal.jacobson_bot] at hN ⊢
    exact le_antisymm ((Ideal.jacobson_mono hN).trans_eq Ideal.jacobson_idem)
      (Ideal.jacobson_mono bot_le)
  let _ : IsReduced (R ⧸ N) := ⟨fun z ⟨k, hk⟩ => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
    obtain ⟨m, hm⟩ : IsNilpotent (x ^ k) := hk
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show IsNilpotent x from
      ⟨k * m, by rw [pow_mul, hm]⟩)⟩
  have hab : P_40 (R ⧸ N) := isAbelianRing_of_sq_eq_zero fun x hx =>
    IsReduced.eq_zero x ⟨2, by simpa only [pow_two] using hx⟩
  have hsemQ : P_48 (R ⧸ N) := by
    intro I hI
    have hpre : ¬ Ideal.comap q I ≤ Ring.jacobson R := by
      rwa [← hJ, Ideal.comap_le_comap_iff_of_surjective q Ideal.Quotient.mk_surjective]
    obtain ⟨e, he, heid, hne⟩ := hsem _ hpre
    refine ⟨q e, he, heid.map q, ?_⟩
    exact fun hz => hne (T100855.eq_zero_of_mem_jacobson heid
      (hN (Ideal.Quotient.eq_zero_iff_mem.mp hz)))
  exact isStablyFiniteRing_of_forall_isMaximal fun M hM =>
    ⟨N, inferInstance, hN.trans (Ring.jacobson_le_of_isMaximal M), T_100855 ⟨hab, hsemQ⟩⟩

end DartLean
