module

public import DartLean.Slop.Socle.LoewyLocal
public import DartLean.Slop.Triangular.TriangularJacobson
public import DartLean.Slop.Triangular.TriangularSerial

/-! # Loewy length of triangular rings over division rings

For `Triangular A B N` with `A`, `B` division rings and `N` nontrivial, `J^2 = 0 ≠ J`
(`Triangular.jacobson_sq_eq_bot_of_divisionRing`, `Triangular.jacobson_ne_bot_of_divisionRing`),
`R ⧸ J` is semisimple (`Triangular.isSemisimpleRing_quotient_jacobson_of_divisionRing`), and both
Loewy lengths are `2` (`Triangular.loewyLengthLeft_eq_two_of_divisionRing`,
`Triangular.loewyLengthRight_eq_two_of_divisionRing`).
-/

@[expose] public section

universe u

namespace DartLean

namespace Triangular

variable {A B N : Type u} [DivisionRing A] [DivisionRing B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- For a triangular ring over two division rings, `J² = 0`. -/
theorem jacobson_sq_eq_bot_of_divisionRing :
    Ring.jacobson (Triangular A B N) ^ 2 = ⊥ := by
  rw [jacobson_sq_eq_mul, eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  rw [mem_jacobson_iff_of_jacobson_eq_bot (jacobson_eq_bot_of_divisionRing A)
    (jacobson_eq_bot_of_divisionRing B)] at ha hb
  rw [Ideal.mem_bot]
  have ha' : a = TrivSqZeroExt.inr a.snd := by
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq a, ha]; simp
  have hb' : b = TrivSqZeroExt.inr b.snd := by
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq b, hb]; simp
  rw [ha', hb']
  exact TrivSqZeroExt.inr_mul_inr _ _ _

/-- For a triangular ring over two division rings with `N ≠ 0`, `J ≠ 0`. -/
theorem jacobson_ne_bot_of_divisionRing [Nontrivial N] :
    Ring.jacobson (Triangular A B N) ≠ ⊥ := by
  intro h
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  have hm : (mk (0 : A) (0 : B) n : Triangular A B N) ∈ Ring.jacobson (Triangular A B N) := by
    rw [mem_jacobson_iff_of_jacobson_eq_bot (jacobson_eq_bot_of_divisionRing A)
      (jacobson_eq_bot_of_divisionRing B)]
    simp
  rw [h, Ideal.mem_bot, mk_eq_zero_iff] at hm
  exact hn hm.2.2

/-- `T ⧸ J(T) ≅ A × B` is semisimple for a triangular ring over two division rings. -/
theorem isSemisimpleRing_quotient_jacobson_of_divisionRing :
    IsSemisimpleRing (Triangular A B N ⧸ Ring.jacobson (Triangular A B N)) := by
  have hker : RingHom.ker (TrivSqZeroExt.fstRingHom (A × B) (TriBimod A B N)) =
      Ring.jacobson (Triangular A B N) := by
    ext p
    rw [mem_jacobson_iff_of_jacobson_eq_bot (jacobson_eq_bot_of_divisionRing A)
      (jacobson_eq_bot_of_divisionRing B), RingHom.mem_ker]
    rfl
  have hsurj : Function.Surjective
      (TrivSqZeroExt.fstRingHom (A × B) (TriBimod A B N)) := fun x => ⟨TrivSqZeroExt.inl x, by simp⟩
  let e : (Triangular A B N ⧸ Ring.jacobson (Triangular A B N)) ≃+* A × B :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  exact e.symm.isSemisimpleRing

/-- **Loewy length of a triangular ring over two division rings** (left): `2`, as soon as the
bimodule is nonzero. -/
theorem loewyLengthLeft_eq_two_of_divisionRing [Nontrivial N] :
    loewyLengthLeft (Triangular A B N) = 2 := by
  have := isSemisimpleRing_quotient_jacobson_of_divisionRing (A := A) (B := B) (N := N)
  exact loewyLengthLeft_eq_two_of_semisimple_quotient jacobson_sq_eq_bot_of_divisionRing
    jacobson_ne_bot_of_divisionRing

/-- Right version (`P_24` is left-right symmetric). -/
theorem loewyLengthRight_eq_two_of_divisionRing [Nontrivial N] :
    loewyLengthRight (Triangular A B N) = 2 := by
  have := isSemisimpleRing_quotient_jacobson_of_divisionRing (A := A) (B := B) (N := N)
  exact loewyLengthRight_eq_two_of_P_24 (inferInstanceAs (IsArtinianRing _))
    jacobson_sq_eq_bot_of_divisionRing jacobson_ne_bot_of_divisionRing

end Triangular

end DartLean
