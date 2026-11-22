module

public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Rings.R_171.NormalForm

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000171` is not a left Ore ring (`PROP_000094`)

Mathlib's `OreSet S` is the *left* Ore condition: for `r` and regular `s` there are a regular `s'`
and some `r'` with `s' r = r' s`.  Let `z₁ = e x₀ e`, `z₂ = e x₁ e` and `s = z₂ + (1 - e)`.

* `s` is regular.  `e s = z₂ = s e`.  If `s x = 0` then `z₂ x = e s x = 0`, hence `(1 - e) x = 0`
  and `x = e x`; in the normal form (`R_171/NormalForm.lean`) left multiplication by `z₂` sends a
  word `e w` to `e x₁ e w` injectively, so `e x = 0`.  Symmetrically `x s = 0` gives `x = x e` and
  `(x e) z₂ = 0`, and right multiplication by `z₂` sends a word `w e` to `w e x₁ e` injectively.
* For `r = z₁`: `s' z₁ = r' s` gives, after multiplying by `e` on the right, `s' z₁ = r' z₂`.
  The left side is spanned by normal words ending in `e x₀ e`, the right by words ending in
  `e x₁ e` (left multiplication only rewrites the front of a word), so both vanish, and
  `s' z₁ = 0` with `s'` regular forces `z₁ = 0`, which is false. -/

namespace R_171

open R_171

variable (prm : R_171.Param.{u})

/-- `z₁ = e x₀ e`. -/
def P1 : List Gen := [.e, .x 0, .e]
/-- `z₂ = e x₁ e`. -/
def P2 : List Gen := [.e, .x 1, .e]

theorem e_mul_word_P2 : e prm * word prm P2 = word prm P2 := by
  simp only [P2, word_cons, word_nil, gen_e, ← mul_assoc, e_mul_e]

theorem word_P2_mul_e : word prm P2 * e prm = word prm P2 := by
  simp only [P2, word_cons, word_nil, gen_e, mul_one, mul_assoc, e_mul_e]

theorem word_P1_mul_e : word prm P1 * e prm = word prm P1 := by
  simp only [P1, word_cons, word_nil, gen_e, mul_one, mul_assoc, e_mul_e]

/-- The regular element `s = z₂ + (1 - e)`. -/
noncomputable def sReg : R_171 prm := word prm P2 + (1 - e prm)

theorem e_mul_sReg : e prm * sReg prm = word prm P2 := by
  rw [sReg, mul_add, e_mul_word_P2, mul_sub, mul_one, e_mul_e, sub_self, add_zero]

theorem sReg_mul_e : sReg prm * e prm = word prm P2 := by
  rw [sReg, add_mul, word_P2_mul_e, sub_mul, one_mul, e_mul_e, sub_self, add_zero]

/-- `z₂` is left regular on `e R`. -/
theorem eq_zero_of_P2_mul {x : R_171 prm} (hx : e prm * x = x) (h : word prm P2 * x = 0) :
    x = 0 := by
  set V := coefVec prm x with hV
  have hhead : ∀ w ∈ V.support, w.val.head? = some .e := by
    intro w hw
    have hVe : V = act prm .e V := by
      rw [hV]
      conv_lhs => rw [← hx]
      rw [coefVec_mul, ← gen_e, nfRep_gen]
    have : V ∈ Finsupp.supported (K prm) (K prm) {w : NW | w.val.head? = some .e} := by
      rw [hVe, act, Finsupp.linearCombination_apply]
      refine Submodule.finsuppSum_mem _ _ _ _ fun w hw => Submodule.smul_mem _ _ ?_
      rw [actW, sgl_of_normal prm (eCons_normal w.property)]
      exact Finsupp.single_mem_supported (K prm) _ (eCons_head _)
    exact this hw
  have hc : coefVec prm (word prm P2 * x) = ∑ w ∈ V.support, V w • sgl prm (P2 ++ w.val.tail) := by
    rw [coefVec_mul, ← hV]
    conv_lhs => rw [vec_eq_sum prm V]
    rw [map_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [map_smul]
    have hw' : w.val = .e :: w.val.tail := List.eq_cons_of_mem_head? (hhead w hw)
    have hn : normalB (.e :: w.val.tail) = true := hw' ▸ w.property
    rw [hw', nfRep_word_merge prm (by rfl) (by rfl) hn]
    rfl
  rw [h, (coefVec_eq_zero prm).mpr rfl] at hc
  have hV0 : V = 0 := by
    refine eq_zero_of_sum_sgl prm (φ := fun l => P2 ++ l.tail) (fun w hw => ?_) (fun w hw w' hw' he => ?_) hc.symm
    · have hw' : w.val = .e :: w.val.tail := List.eq_cons_of_mem_head? (hhead w hw)
      exact normalB_merge (w := P2) (by rfl) (by rfl) (hw' ▸ w.property)
    · have h1 := List.append_cancel_left he
      exact Subtype.ext (by rw [List.eq_cons_of_mem_head? (hhead w hw),
        List.eq_cons_of_mem_head? (hhead w' hw'), h1])
  exact (coefVec_eq_zero prm).mp hV0

/-- `z₂` is right regular on `R e`. -/
theorem eq_zero_of_mul_P2 {x : R_171 prm} (hx : x * e prm = x) (h : x * word prm P2 = 0) :
    x = 0 := by
  set V := coefVec prm x with hV
  have hsuf : ∀ w ∈ V.support, [Gen.e] <:+ w.val := by
    have hVm : V ∈ SufW prm [.e] := by
      have : V = nfRep prm x (sgl prm [.e]) := by
        rw [hV]
        conv_lhs => rw [← hx]
        rw [coefVec_mul, ← gen_e, show gen prm .e = word prm [.e] by simp, coefVec_word prm rfl]
      rw [this]
      exact nfRep_mem_SufW prm ⟨_, rfl⟩ x (sgl_mem_SufW prm (List.suffix_refl _))
    exact fun w hw => (Finsupp.mem_supported _ _).mp hVm hw
  have hlast : ∀ w ∈ V.support, w.val.getLast? = some .e := by
    intro w hw
    obtain ⟨p, hp⟩ := hsuf w hw
    rw [← hp]; simp
  have hc : coefVec prm (x * word prm P2) = ∑ w ∈ V.support, V w • sgl prm (w.val ++ [.x 1, .e]) := by
    rw [coefVec_mul, coefVec_word prm (l := P2) rfl]
    conv_lhs => rw [← toS_coefVec prm x, ← hV]
    rw [nfRep_toS_apply]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [P2, nfRep_word_merge prm w.property (hlast w hw) (by rfl)]
  rw [h, (coefVec_eq_zero prm).mpr rfl] at hc
  have hV0 : V = 0 := by
    refine eq_zero_of_sum_sgl prm (φ := fun l => l ++ [.x 1, .e]) (fun w hw => ?_)
      (fun w hw w' hw' he => Subtype.ext (List.append_cancel_right he)) hc.symm
    exact normalB_merge w.property (hlast w hw) (by rfl)
  exact (coefVec_eq_zero prm).mp hV0

theorem sReg_mem : sReg prm ∈ nonZeroDivisors (R_171 prm) := by
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro y hy
    have h1 : word prm P2 * y = 0 := by rw [← e_mul_sReg, mul_assoc, hy, mul_zero]
    have h2 : e prm * y = y := by
      have : sReg prm * y = word prm P2 * y + (y - e prm * y) := by
        rw [sReg, add_mul, sub_mul, one_mul]
      rw [hy, h1, zero_add] at this
      exact (sub_eq_zero.mp this.symm).symm
    exact eq_zero_of_P2_mul prm h2 h1
  · intro y hy
    have h1 : y * word prm P2 = 0 := by rw [← sReg_mul_e, ← mul_assoc, hy, zero_mul]
    have h2 : y * e prm = y := by
      have : y * sReg prm = y * word prm P2 + (y - y * e prm) := by
        rw [sReg, mul_add, mul_sub, mul_one]
      rw [hy, h1, zero_add] at this
      exact (sub_eq_zero.mp this.symm).symm
    exact eq_zero_of_mul_P2 prm h2 h1

end R_171

/-- **`PROP_000094` (Ore ring) fails on the left for `RING_000171`.** -/
@[dart_ring_property]
theorem not_P_94_left_R_171 (prm : R_171.Param.{u}) : ¬ P_94.left (R_171 prm) := by
  rintro ⟨inst⟩
  have hore := inst.ore_eq (R_171.word prm R_171.P1) ⟨R_171.sReg prm, R_171.sReg_mem prm⟩
  set s' := (inst.oreDenom (R_171.word prm R_171.P1) ⟨R_171.sReg prm, R_171.sReg_mem prm⟩ :
    R_171 prm) with hs'
  have hs'm : s' ∈ nonZeroDivisors (R_171 prm) := Subtype.prop _
  set r' := inst.oreNum (R_171.word prm R_171.P1) ⟨R_171.sReg prm, R_171.sReg_mem prm⟩
  have heq : s' * R_171.word prm R_171.P1 = r' * R_171.word prm R_171.P2 := by
    have := congrArg (· * R_171.e prm) hore
    simp only [mul_assoc, R_171.word_P1_mul_e, R_171.sReg_mul_e] at this
    exact this
  set V := R_171.coefVec prm (s' * R_171.word prm R_171.P1) with hV
  have h1 : V ∈ R_171.SufW prm R_171.P1 := by
    rw [hV, R_171.coefVec_mul, R_171.coefVec_word prm rfl]
    exact R_171.nfRep_mem_SufW prm ⟨_, rfl⟩ _ (R_171.sgl_mem_SufW prm (List.suffix_refl _))
  have h2 : V ∈ R_171.SufW prm R_171.P2 := by
    rw [hV, heq, R_171.coefVec_mul, R_171.coefVec_word prm rfl]
    exact R_171.nfRep_mem_SufW prm ⟨_, rfl⟩ _ (R_171.sgl_mem_SufW prm (List.suffix_refl _))
  have hV0 : V = 0 := by
    by_contra hne
    obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hne
    have a1 := List.suffix_iff_eq_drop.mp ((Finsupp.mem_supported _ _).mp h1 hw)
    have a2 := List.suffix_iff_eq_drop.mp ((Finsupp.mem_supported _ _).mp h2 hw)
    have : R_171.P1 = R_171.P2 := by rw [a1, a2]; rfl
    exact absurd this (by decide)
  have hz : s' * R_171.word prm R_171.P1 = 0 := (R_171.coefVec_eq_zero prm).mp hV0
  exact R_171.word_ne_zero prm (l := R_171.P1) rfl ((mem_nonZeroDivisors_iff.mp hs'm).1 _ hz)

end DartLean
