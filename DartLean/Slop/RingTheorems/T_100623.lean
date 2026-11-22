module

public import DartLean.Slop.FPF.FPFSimpleInjectiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100623` — FPF (both) ∧ quasi-duo (both) ⟹ simple-injective (both)

**Source.** This project's own proof; a search of DaRT's publications found no statement of it.

**Proof** (left-handed, `FPFSimpleInj.P_107_left_of_le`).  Fix a minimal left ideal `Rk`; put
`H = r(l(k))`.
1. *Pair lemma* (left FPF ∧ right quasi-duo, `exists_one_sub_of_disjoint`): `Rv ∩ Rw = 0` ⟹
   `v a = 0`, `w (1 - a) = 0` for some `a` (FPF test on `R/Rv ⊕ R/Rw`; a maximal right ideal over
   `r(v) + r(w)` is two-sided).
2. *Lines of `H` are right ideals* (`mul_mem_span_of_quasiDuo`): if `v r ∉ Rv`, the pair lemma
   at `(v, v r)` and a maximal (two-sided) right ideal `L ⊇ r(v)` give `r ∈ L`; and `r ∈ L` gives
   `1 - r ∉ L`.
3. *`H = Rk`* (`mem_span_of_quasiDuo`): for `w ∈ H` with `Rk ∩ Rw = 0`, step 2 at `k + w` and `w`
   forces `r(k) ⊆ r(w)`, and the pair lemma at `(k, w)` kills `w`.
4. *Left quasi-duo*: `l(k)` (maximal) is two-sided; *right FPF* then gives `Rk ⊆ kR`.
So `R` is mininjective at `k` and `r(k)` is two-sided, and
`FPFSimpleInj.extends_of_minInjective` extends every map onto `Rk`.  All four hypotheses are used.
-/

variable {R : Type u} [Ring R]

open FPFSimpleInj

/-- **T_100623, left half**: *FPF (both) ∧ quasi-duo (both) ⟹ left simple-injective.* -/
theorem T_100623_left :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ (P_96.left R ∧ P_96.right R) → P_107.left R :=
  fun ⟨⟨h79l, h79r⟩, h96l, h96r⟩ =>
    P_107_left_of_le h79l h79r (fun _ hk => twoSided_of_P_96_left h96l hk)
      (fun _ hk => mem_span_of_quasiDuo h79l h96r hk)

/-- **T_100623, right half** (the left half for `Rᵐᵒᵖ`). -/
theorem T_100623_right :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ (P_96.left R ∧ P_96.right R) → P_107.right R :=
  fun ⟨⟨h79l, h79r⟩, h96l, h96r⟩ =>
    T_100623_left (R := Rᵐᵒᵖ) ⟨⟨h79r, (RingProperty.left_iff_right_op R).mp h79l⟩, h96r,
      (RingProperty.left_iff_right_op R).mp h96l⟩

/-- **T_100623** (matching `T_100623/LOG.yaml`, side codes `1:79 ∧ 1:96 ⟹ 1:107`):
*FPF (both) ∧ quasi-duo (both) ⟹ simple-injective (both).* -/
@[dart_ring_theorem]
theorem T_100623 :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ (P_96.left R ∧ P_96.right R) →
      P_107.left R ∧ P_107.right R :=
  fun h => ⟨T_100623_left h, T_100623_right h⟩

end DartLean
