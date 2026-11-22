module

public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.Rings.R_171.NormalForm
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000171` is not an `I₀` ring (`PROP_000048`)

Let `a = e x₁ e` and `I = R a`.

* `I ⊄ J(R)`: the endomorphism `ψ` of `R` with `e ↦ 1`, `xᵢ ↦ xᵢ`, `yᵢ ↦ yᵢ` sends
  `1 - y₁ a` to `1 - y₁x₁ = 0`, so `1 - y₁ a` is not a unit and `a ∉ J(R)`.
* `I` contains no nonzero idempotent.  If `g = s a` is idempotent then `g e = g`, so `f = e g`
  is idempotent too, and `f = 0` forces `g = g e g = g f = 0`.  In the normal form
  (`R_171/NormalForm.lean`) every word of `f` starts with `e` and ends with `e x₁ e`; for two such
  words `w · w' = w ++ tail w'` (the two `e`'s merge, nothing else reduces).  If `w₁` is a word of
  `f` of maximal length `m ≥ 3`, the coefficient of `f²` on `w₁ ++ tail w₁` (length `2m - 1 > m`)
  is the square of the coefficient of `f` on `w₁`, which is nonzero, while `f` has no word of
  that length.  So `f² ≠ f`. -/

namespace R_171

variable (prm : R_171.Param.{u})

/-- The images of the generators under `e ↦ 1`. -/
noncomputable def collGen : Gen → R_171 prm
  | .e => 1
  | .x i => R_171.x prm i
  | .y i => R_171.y prm i

/-- The map on the free algebra. -/
noncomputable def collFree : Free prm →ₐ[K prm] R_171 prm := FreeAlgebra.lift (K prm) (collGen prm)

@[simp] theorem collFree_g (t : Gen) : collFree prm (g prm t) = collGen prm t := by
  simp [collFree, g, FreeAlgebra.lift_ι_apply]

theorem collFree_rel : ∀ ⦃a b : Free prm⦄, Rel prm a b → collFree prm a = collFree prm b := by
  rintro _ _ h
  cases h with
  | e_sq => simp [collGen]
  | y_x_same i => simp [collGen, R_171.y_mul_x]
  | y_x_diff i j hij => simp [collGen, R_171.y_mul_x, hij]
  | x_y_sum => simp [collGen, R_171.x_mul_y_add]

/-- The pattern `e x₁ e`. -/
def Pa : List Gen := [.e, .x 1, .e]

theorem Pa_normal : normalB Pa = true := rfl

/-- The span of the normal words ending in `e x₁ e`. -/
noncomputable abbrev Suf : Submodule (K prm) (NV prm) := SufW prm Pa

/-- The normal words starting with `e` and ending with `e x₁ e`. -/
def Good : Set NW := {w | w.val.head? = some .e ∧ Pa <:+ w.val}

theorem act_e_mem_Good {v : NV prm} (hv : v ∈ Suf prm) :
    act prm .e v ∈ Finsupp.supported (K prm) (K prm) Good := by
  rw [act, Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun w hw => Submodule.smul_mem _ _ ?_
  have hs : Pa <:+ w.val := (Finsupp.mem_supported _ _).mp hv (Finsupp.mem_support_iff.mpr hw)
  rw [actW, sgl_of_normal prm (eCons_normal w.property)]
  exact Finsupp.single_mem_supported (K prm) _ ⟨eCons_head _, suffix_eCons ⟨_, rfl⟩ hs⟩

theorem Good_length {w : NW} (hw : w ∈ Good) : 3 ≤ w.val.length := hw.2.length_le

/-- For good words `w, w'`, the product is `w ++ tail w'`, again normal. -/
theorem good_glue_normal {w w' : NW} (hw : w ∈ Good) (hw' : w' ∈ Good) :
    normalB (w.val ++ w'.val.tail) = true := by
  obtain ⟨p, hp⟩ := hw.2
  obtain ⟨l', hl'⟩ : ∃ l', w'.val = .e :: l' := by
    match h : w'.val, hw'.1 with
    | .e :: l', _ => exact ⟨l', rfl⟩
  have hn' := w'.property
  rw [hl'] at hn' ⊢
  refine normalB_append w.property (normalB_tail hn') fun a ha b hb => ?_
  have hlast : w.val.getLast? = some .e := by rw [← hp]; simp [Pa]
  rw [hlast, Option.mem_some_iff] at ha
  subst ha
  match l', hb, hn' with
  | b :: l'', rfl, hn' =>
      rw [normalB_cons_cons] at hn'
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hn'
      exact hn'.1

end R_171

namespace R_171

open R_171

variable (prm : R_171.Param.{u})

/-- `ψ : R_171 → R_171`, `e ↦ 1`. -/
noncomputable def coll : R_171 prm →ₐ[R_171.K prm] R_171 prm :=
  RingQuot.liftAlgHom (R_171.K prm) ⟨collFree prm, collFree_rel prm⟩

theorem coll_gen (t : Gen) : coll prm (gen prm t) = collGen prm t := by
  rw [coll, gen, mk, RingQuot.liftAlgHom_mkAlgHom_apply, collFree_g]

theorem good_mul {w w' : NW} (hw : w ∈ Good) (hw' : w' ∈ Good) :
    nfRep prm (word prm w.val) (sgl prm w'.val) = sgl prm (w.val ++ w'.val.tail) := by
  obtain ⟨p, hp⟩ := hw.2
  obtain ⟨l', hl'⟩ : ∃ l', w'.val = .e :: l' := by
    match h : w'.val, hw'.1 with
    | .e :: l', _ => exact ⟨l', rfl⟩
  have hg := good_glue_normal hw hw'
  have hn' := w'.property
  rw [hl'] at hn' hg ⊢
  rw [← hp] at hg ⊢
  have e1 : p ++ Pa = (p ++ [.e, .x 1]) ++ [.e] := by simp [Pa]
  rw [e1, word_append, map_mul, mul_apply_eq_comp]
  have e2 : nfRep prm (word prm [.e]) (sgl prm (.e :: l')) = sgl prm (.e :: l') := by
    rw [word_cons, word_nil, mul_one, nfRep_gen, act_sgl prm _ hn']
    rfl
  rw [e2, nfRep_word_append prm (by simpa [Pa] using hg)]
  simp

/-- **The leading-word count**: a nonzero vector supported on good words is not fixed by the
left action of its own element. -/
theorem nfRep_toS_ne {V : NV prm} (hV : V ∈ Finsupp.supported (R_171.K prm) (R_171.K prm) Good)
    (h0 : V ≠ 0) : nfRep prm (toS prm V) V ≠ V := by
  intro hfix
  have hsupp : ∀ w ∈ V.support, w ∈ Good := fun w hw => hV hw
  obtain ⟨w₁, hw₁, hmax⟩ := Finset.exists_max_image V.support (fun w : NW => w.val.length)
    (Finsupp.support_nonempty_iff.mpr h0)
  have hG₁ := hsupp w₁ hw₁
  set T : NW := ⟨w₁.val ++ w₁.val.tail, good_glue_normal hG₁ hG₁⟩ with hT
  have h3 := Good_length hG₁
  -- `V` has no word of the length of `T`
  have hVT : V T = 0 := by
    by_contra hne
    have := hmax T (Finsupp.mem_support_iff.mpr hne)
    simp only [hT, List.length_append, List.length_tail] at this
    omega
  -- expand `f · V`
  have h1 : toS prm V = ∑ w ∈ V.support, V w • word prm w.val := by
    rw [toS, Finsupp.linearCombination_apply, Finsupp.sum]
  have h2 : V = ∑ w' ∈ V.support, V w' • sgl prm w'.val := by
    conv_lhs => rw [← Finsupp.sum_single V]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [sgl_val, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hexp : nfRep prm (toS prm V) V
      = ∑ w ∈ V.support, ∑ w' ∈ V.support, (V w * V w') • sgl prm (w.val ++ w'.val.tail) := by
    have : nfRep prm (toS prm V) V = nfRep prm (∑ w ∈ V.support, V w • word prm w.val)
        (∑ w' ∈ V.support, V w' • sgl prm w'.val) := by rw [← h1, ← h2]
    rw [this]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [good_mul prm (hsupp x hx) (hsupp w hw), smul_smul, mul_comm]
  have hcoef := congrArg (fun v : NV prm => v T) hfix
  rw [hVT, hexp] at hcoef
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, sgl_apply] at hcoef
  -- only `(w₁, w₁)` contributes
  have huniq : ∀ w ∈ V.support, ∀ w' ∈ V.support, w.val ++ w'.val.tail = T.val → w = w₁ ∧ w' = w₁ := by
    intro w hw w' hw' he
    have hl := congrArg List.length he
    have hm := hmax w hw
    have hm' := hmax w' hw'
    have g3 := Good_length (hsupp w' hw')
    simp only [hT, List.length_append, List.length_tail] at hl
    have hlw : w.val.length = w₁.val.length := by omega
    obtain ⟨ha, hb⟩ := List.append_inj he hlw
    refine ⟨Subtype.ext ha, Subtype.ext ?_⟩
    have hh : w'.val.head? = w₁.val.head? := by rw [(hsupp w' hw').1, hG₁.1]
    rw [List.eq_cons_of_mem_head? (hsupp w' hw').1, List.eq_cons_of_mem_head? hG₁.1, hb]
  rw [Finset.sum_eq_single w₁, Finset.sum_eq_single w₁] at hcoef
  · have h1 : (if w₁.val ++ w₁.val.tail = T.val then (1 : R_171.K prm) else 0) = 1 := by simp [hT]
    rw [h1, mul_one] at hcoef
    exact (Finsupp.mem_support_iff.mp hw₁) (mul_self_eq_zero.mp hcoef)
  · intro b hb hne
    split_ifs with he
    · exact absurd (huniq w₁ hw₁ b hb he).2 hne
    · rw [mul_zero]
  · intro h; exact absurd hw₁ h
  · intro b hb hne
    refine Finset.sum_eq_zero fun w' hw' => ?_
    split_ifs with he
    · exact absurd (huniq b hb w' hw' he).1 hne
    · rw [mul_zero]
  · intro h; exact absurd hw₁ h

end R_171

open R_171 in
/-- **`PROP_000048` (`I₀`) fails for `RING_000171`.** -/
@[dart_ring_property]
theorem not_P_48_R_171 (prm : R_171.Param.{u}) : ¬ P_48 (R_171 prm) := by
  intro h
  set a : R_171 prm := R_171.word prm Pa with ha
  have haJ : ¬ Ideal.span {a} ≤ Ring.jacobson (R_171 prm) := by
    intro hle
    have hJ := hle (Ideal.mem_span_singleton_self a)
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at hJ
    have hu := (hJ (-(R_171.y prm 1))).map (R_171.coll prm)
    have hca : R_171.coll prm a = R_171.x prm 1 := by
      simp only [ha, Pa, R_171.word_cons, R_171.word_nil, map_mul, R_171.coll_gen, collGen,
        one_mul, mul_one]
    rw [map_add, map_one, map_mul, map_neg, hca, ← R_171.gen_y, R_171.coll_gen] at hu
    simp only [collGen, neg_mul, R_171.y_mul_x, ↓reduceIte, add_neg_cancel] at hu
    exact not_isUnit_zero hu
  obtain ⟨g, hg, hidem, hg0⟩ := h _ haJ
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hg
  have hae : a * R_171.e prm = a := by
    simp only [ha, Pa, R_171.word_cons, R_171.word_nil, mul_one, R_171.gen_e, mul_assoc,
      R_171.e_mul_e]
  have hge : s * a * R_171.e prm = s * a := by rw [mul_assoc, hae]
  set f := R_171.e prm * (s * a) with hf
  have hff : f * f = f := by
    calc f * f = R_171.e prm * (s * a * R_171.e prm * (s * a)) := by simp only [hf, mul_assoc]
      _ = f := by rw [hge, hidem.eq]
  have hf0 : f ≠ 0 := by
    intro h0
    apply hg0
    calc s * a = s * a * (s * a) := hidem.eq.symm
      _ = s * a * R_171.e prm * (s * a) := by rw [hge]
      _ = s * a * f := by simp only [hf, mul_assoc]
      _ = 0 := by rw [h0, mul_zero]
  set V := R_171.coefVec prm f with hV
  have hVa : R_171.coefVec prm a = sgl prm Pa := R_171.coefVec_word prm Pa_normal
  have hVf : V = act prm .e (R_171.nfRep prm s (sgl prm Pa)) := by
    rw [hV, hf, R_171.coefVec_mul, R_171.coefVec_mul, hVa, ← R_171.gen_e, R_171.nfRep_gen]
  have hSuf : R_171.nfRep prm s (sgl prm Pa) ∈ Suf prm :=
    R_171.nfRep_mem_SufW prm ⟨_, rfl⟩ s (sgl_mem_SufW prm (List.suffix_refl _))
  have hGood : V ∈ Finsupp.supported (K prm) (K prm) Good := by
    rw [hVf]; exact act_e_mem_Good prm hSuf
  have hV0 : V ≠ 0 := fun h0 => hf0 ((R_171.coefVec_eq_zero prm).mp h0)
  refine R_171.nfRep_toS_ne prm hGood hV0 ?_
  rw [hV, R_171.toS_coefVec, ← R_171.coefVec_mul, hff]

end DartLean
