module

public import DartLean.Slop.QuasiFrobenius.INQuasiFrobenius
public import DartLean.Slop.Injectivity.NYTheorem422
public import DartLean.Slop.Injectivity.PInjectiveSingular

@[expose] public section

universe u

namespace DartLean

/-! # ACC on left annihilators with `J ⊆ Z_r`: left Kasch

Engines of `T_100954`, `T_101014` and `T_101208`.

* `ACCAnnKasch.exists_jacobson_mul_eq_zero` — **ACC on left annihilators ∧ `J ⊆ Z_r` ⟹ `r(J)` is
  essential as a right ideal**, elementwise: every `a ≠ 0` has a nonzero `c ∈ aR` with `J c = 0`.
  Pick `c = at ≠ 0` with `l(c)` maximal among the left annihilators of nonzero elements of `aR`.
  For `j ∈ J` the essential right ideal `r(j)` meets `cR`: `cs ≠ 0` with `j cs = 0`.  Then
  `l(c) ⊆ l(cs)`, so `l(c) = l(cs) ∋ j` by maximality.  (This is the elementwise form of the
  lemma "`J T = 0` for every minimal nonzero right annihilator `T`".)
* `ACCAnnKasch.P_81_left_of_isSemiperfectRing` — semiperfect ∧ ACC on left annihilators ∧
  `J ⊆ Z_r` ⟹ left Kasch, via Nicholson–Yousif Lemma 1.48
  (`IkedaNakayama.p81_left_of_isSemiperfectRing_of_essential`).
* `ACCAnnKasch.P_81_left_of_P_92_right` — ACC on left annihilators ∧ right continuous ⟹ left
  Kasch: `Rᵐᵒᵖ` is left continuous and I-finite, hence semiperfect with `J ⊆ Z_l(Rᵐᵒᵖ)`
  (N–Y Thm 4.27, `QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular`).
* `ACCAnnKasch.P_81_left_of_P_25_of_P_95_right` — semiperfect ∧ ACC on left annihilators ∧ right
  P-injective ⟹ left Kasch (`J ⊆ Z_r` from N–Y Thm 5.14 on `Rᵐᵒᵖ`).
-/

namespace ACCAnnKasch

open MulOpposite IkedaNakayama

variable {R : Type u} [Ring R]

/-- **ACC on left annihilators ∧ `J ⊆ Z_r` ⟹ `r(J)` essential as a right ideal**, elementwise:
every `a ≠ 0` has `c = at ≠ 0` with `J c = 0`. -/
theorem exists_jacobson_mul_eq_zero (h89 : P_89.left R)
    (hJZ : ∀ A ∈ Ring.jacobson Rᵐᵒᵖ, IsEssential (leftAnnihilator {A})) {a : R} (ha : a ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ (∃ t : R, c = a * t) ∧ ∀ j ∈ Ring.jacobson R, j * c = 0 := by
  have hwf : WellFoundedGT (LeftAnnihilatorPoset R) := wellFoundedGT_leftAnnihilatorPoset h89
  let mk : R → LeftAnnihilatorPoset R := fun c => ⟨leftAnnihilator {c}, {c}, rfl⟩
  let S : Set (LeftAnnihilatorPoset R) := {L | ∃ t : R, a * t ≠ 0 ∧ L = mk (a * t)}
  have hS : S.Nonempty := ⟨mk (a * 1), 1, by simpa using ha, rfl⟩
  obtain ⟨L, ⟨t, ht0, rfl⟩, hmax⟩ := hwf.has_min S hS
  refine ⟨a * t, ht0, ⟨t, rfl⟩, fun j hj => ?_⟩
  obtain ⟨s, hs0, hjs⟩ := exists_mul_ne_zero_mul_eq_zero_of_singular hJZ hj ht0
  have hmem : mk (a * t * s) ∈ S := ⟨t * s, by rwa [← mul_assoc], by rw [mul_assoc]⟩
  have hle : mk (a * t) ≤ mk (a * t * s) := by
    intro z hz
    have hz' : z * (a * t) = 0 := mem_leftAnnihilator_singleton.mp hz
    exact mem_leftAnnihilator_singleton.mpr (by rw [← mul_assoc, hz', zero_mul])
  have hge : mk (a * t * s) ≤ mk (a * t) := by
    by_contra hcon
    exact hmax _ hmem (lt_of_le_not_ge hle hcon)
  exact mem_leftAnnihilator_singleton.mp (hge (mem_leftAnnihilator_singleton.mpr hjs))

/-- **Semiperfect ∧ ACC on left annihilators ∧ `J ⊆ Z_r` ⟹ left Kasch.** -/
theorem P_81_left_of_isSemiperfectRing (hsp : IsSemiperfectRing R) (h89 : P_89.left R)
    (hJZ : ∀ A ∈ Ring.jacobson Rᵐᵒᵖ, IsEssential (leftAnnihilator {A})) : P_81.left R :=
  p81_left_of_isSemiperfectRing_of_essential hsp fun _ ha =>
    exists_jacobson_mul_eq_zero h89 hJZ ha

/-- **ACC on left annihilators ∧ right continuous ⟹ left Kasch.**  `Rᵐᵒᵖ` is left continuous
(hence left quasi-continuous and C2) and I-finite (`orthogonallyFinite_of_p89_left`), so N–Y
Theorem 4.27 makes it semiperfect with `J(Rᵐᵒᵖ) ⊆ Z_l(Rᵐᵒᵖ)`, i.e. `J ⊆ Z_r` (Utumi). -/
theorem P_81_left_of_P_92_right (h89 : P_89.left R) (h92 : P_92.right R) : P_81.left R := by
  have hl : P_92.left Rᵐᵒᵖ := h92
  have hfin : OrthogonallyFinite Rᵐᵒᵖ := DartLean.OrthogonallyFinite.op (NY422.orthogonallyFinite_of_p89_left h89)
  obtain ⟨hsp, -, hJZ⟩ := QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular
    (isAnnSplitRing_of_p109 (T_138 hl)) hfin (p83_left_of_isC2Ring hl.2 (T_151 hfin))
  exact P_81_left_of_isSemiperfectRing (isSemiperfectRing_of_op hsp) h89 hJZ

/-- **Semiperfect ∧ ACC on left annihilators ∧ right P-injective ⟹ left Kasch.**  Right
P-injectivity gives `J ⊆ Z_r` (N–Y Theorem 5.14, applied to `Rᵐᵒᵖ`). -/
theorem P_81_left_of_P_25_of_P_95_right (h25 : P_25 R) (h89 : P_89.left R) (h95 : P_95.right R) :
    P_81.left R :=
  P_81_left_of_isSemiperfectRing (ContKasch.isSemiperfectRing_of_P_25 h25) h89
    fun _ hA => isEssential_leftAnnihilator_of_mem_jacobson_of_pInjective (R := Rᵐᵒᵖ) h95 hA

end ACCAnnKasch

end DartLean
