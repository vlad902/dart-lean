module

public import DartLean.Slop.Socle.LoewyLocal
public import DartLean.Slop.Triangular.UpperTriJacobson

/-! # Loewy length of upper triangular matrices over a field

`UpperTri.band_of_mem_jacobson_pow` shows `J(UT m K)^k` lies in the `k`-th band, giving
`UpperTri.jacobson_pow_self_eq_bot` and `UpperTri.jacobson_pow_pred_ne_bot`. With
`UpperTri.isSemisimpleRing_quotient_jacobson'` and `UpperTri.P_24_UT` this yields
`UpperTri.loewyLengthLeft_eq` and `UpperTri.loewyLengthRight_eq` (both `d + 1` for `UT (d + 1) K`).
-/

@[expose] public section

universe u

namespace DartLean

namespace UpperTri

variable {K : Type u} [Field K]

/-- `J(UT m K) ^ k` consists of matrices in `Band k`. -/
theorem band_of_mem_jacobson_pow {m : ℕ} :
    ∀ (k : ℕ) {x : UT m K}, x ∈ Ring.jacobson (UT m K) ^ k → Band k x.val := by
  intro k
  induction k with
  | zero =>
    intro x _
    exact x.property
  | succ k ih =>
    intro x hx
    rw [Submodule.pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha j hj => ?_) (fun a b ha hb => ?_)
    · have h1 : Band k a.val := ih ha
      have h2 : Band 1 j.val := diagHom_eq_zero_iff.mp ((jacobson_eq_ker_diagHom (m := m) (K := K) ▸ hj :
        j ∈ RingHom.ker (diagHom m K)))
      have := h1.mul h2
      exact this
    · intro i j hij
      change (a.val + b.val) i j = 0
      rw [Matrix.add_apply, ha i j hij, hb i j hij, add_zero]

theorem jacobson_pow_self_eq_bot {m : ℕ} :
    Ring.jacobson (UT m K) ^ m = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  exact Subtype.ext (eq_zero_of_band_self (band_of_mem_jacobson_pow m hx))

theorem jacobson_pow_pred_ne_bot (d : ℕ) :
    Ring.jacobson (UT (d + 1) K) ^ d ≠ ⊥ := by
  intro h
  have hs : shift d K ∈ UT (d + 1) K := sub_mem_UT (K := K) d (fun _ => some (0 : Fin 1)) (0 : Fin 1)
  have hJ : (⟨shift d K, hs⟩ : UT (d + 1) K) ∈ Ring.jacobson (UT (d + 1) K) := by
    rw [jacobson_eq_ker_diagHom, RingHom.mem_ker, diagHom_eq_zero_iff]
    exact band_one_sub (K := K) d (fun _ => some (0 : Fin 1)) (0 : Fin 1)
  have := Ideal.pow_mem_pow hJ d
  rw [h, Ideal.mem_bot] at this
  exact shift_pow_ne_zero d K (congrArg Subtype.val this)

theorem isSemisimpleRing_quotient_jacobson' (m : ℕ) :
    IsSemisimpleRing (UT m K ⧸ Ring.jacobson (UT m K)) := by
  have := isArtinianRing_UT m K
  exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson _)

/-- **Loewy length of `T_{d+1}(K)`** (left): `d + 1`. -/
theorem loewyLengthLeft_eq (d : ℕ) :
    loewyLengthLeft (UT (d + 1) K) = ((d + 1 : ℕ) : WithTop Ordinal.{u}) := by
  have := isSemisimpleRing_quotient_jacobson' (K := K) (d + 1)
  exact loewyLengthLeft_eq_succ_of_semisimple_quotient jacobson_pow_self_eq_bot
    (jacobson_pow_pred_ne_bot d)

theorem P_24_UT (m : ℕ) : P_24 (UT m K) := by
  have := isArtinianRing_UT m K
  exact (inferInstance : IsArtinianRing (UT m K ⧸ Ring.jacobson (UT m K)))

/-- **Loewy length of `T_{d+1}(K)`** (right): `d + 1`. -/
theorem loewyLengthRight_eq (d : ℕ) :
    loewyLengthRight (UT (d + 1) K) = ((d + 1 : ℕ) : WithTop Ordinal.{u}) :=
  loewyLengthRight_eq_succ_of_P_24 (P_24_UT _) jacobson_pow_self_eq_bot
    (jacobson_pow_pred_ne_bot d)

end UpperTri

end DartLean
