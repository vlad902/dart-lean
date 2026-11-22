module

public import DartLean.Slop.Rings.R_59.MonoidAlgebraPrefixCoherent
public import Mathlib.Data.Set.Finite.List
public import DartLean.Slop.Rings.R_59.P_74

@[expose] public section

namespace DartLean

/-! # `RING_000059` is coherent (`PROP_000087`)

Malcev's monoid `M_59` has a stable prefix: the first `n` letters of the normal form of `m * q`
are those of `m` as soon as `m` has length `> n`, because a product of normal words only rewrites
the junction pair (`R_59.mulN_cut`).  So `R_59.P_87_left_monoidAlgebra`
applies: `R_59 = ℚ[M_59]` is left coherent; the right side follows from the involution
`R_59.Inv.starRing`.  (This replaces the route via `M₃(R_59) ≅ M₃(ℚ) ∗_{ℚ×ℚ} Λ` and Åberg's
coherence of amalgamated free products.) -/

namespace R_59

open R_59

theorem ofW_append (l l' : List (Fin 8)) : DartLean.R_59.Prim.wd (l ++ l') = DartLean.R_59.Prim.wd l * DartLean.R_59.Prim.wd l' := by
  rw [DartLean.R_59.Prim.wd, FreeMonoid.ofList_append, map_mul]
  rfl

theorem nf59_ofW (l : List (Fin 8)) : nf59 (DartLean.R_59.Prim.wd l) = R_59.nf l := by
  rw [DartLean.R_59.Prim.wd, nf59_mk, FreeMonoid.toList_ofList]

theorem take_mulN {L Q : List (Fin 8)} (hL : R_59.Normal L) (hQ : R_59.Normal Q) {n : ℕ}
    (hn : n + 1 ≤ L.length) : (R_59.mulN L Q).take n = L.take n := by
  obtain ⟨p, i, rfl⟩ : ∃ p i, L = p ++ [i] := by
    rcases List.eq_nil_or_concat L with h | ⟨p, i, h⟩
    · subst h; simp at hn
    · exact ⟨p, i, by rw [h, List.concat_eq_append]⟩
  have hp : n ≤ p.length := by simp at hn; omega
  cases Q with
  | nil => rw [R_59.mulN_nil_right, R_59.nf_eq_self hL]
  | cons j Q =>
      rw [R_59.mulN_cut hL hQ, List.take_append_of_le_length hp,
        List.take_append_of_le_length hp]

theorem cancel {a b c : M_59} (h : a * b = a * c) : b = c := by
  have h1 : (MonoidAlgebra.single a (1 : ℚ) : R_59) * MonoidAlgebra.single b 1 =
      (MonoidAlgebra.single a 1 : R_59) * MonoidAlgebra.single c 1 := by
    simp only [MonoidAlgebra.single_mul_single, h]
  have h2 := mul_left_cancel₀ (by simp : (MonoidAlgebra.single a (1 : ℚ) : R_59) ≠ 0) h1
  exact MonoidAlgebra.single_left_injective one_ne_zero h2

instance : IsLeftCancelMul M_59 := ⟨fun _ _ _ h => cancel h⟩

/-- The normal-form prefix structure of `M_59`. -/
noncomputable def S59 : PrefixLength M_59 where
  len m := (nf59 m).length
  len_mul m q := by rw [nf59_mul, R_59.length_mulN]
  finite_le d := Set.Finite.preimage nf59_injective.injOn (List.finite_length_le (Fin 8) d)
  hd n m := DartLean.R_59.Prim.wd ((nf59 m).take n)
  tl n m := DartLean.R_59.Prim.wd ((nf59 m).drop n)
  hd_mul_tl n m := by rw [← ofW_append, List.take_append_drop, DartLean.R_59.Prim.wd_nf59]
  len_tl n m h := by
    rw [nf59_ofW, R_59.length_nf, List.length_drop, h]
    omega
  hd_mul n m q h := by
    rw [nf59_mul, take_mulN (normal_nf59 m) (normal_nf59 q) h]

end R_59

/-- **`RING_000059` is left coherent** (`PROP_000087`). -/
@[dart_ring_property]
theorem P_87_left_R_59 : P_87.left R_59 :=
  R_59.PrefixLength.P_87_left_monoidAlgebra (k := ℚ) R_59.S59

/-- **`RING_000059` is right coherent** (`PROP_000087`), via the involution. -/
@[dart_ring_property]
theorem P_87_right_R_59 : P_87.right R_59 :=
  RingProperty.right_of_starRing R_59.Inv.starRing P_87_left_R_59

end DartLean
