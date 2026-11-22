module

public import DartLean.Slop.FreeAlgebra.BergmanSubmodules

@[expose] public section

/-! # Submodules of a coproduct over a "unitized" factor

Setting: a Bergman coproduct `S : Bergman.StrO α k T Ω` over `R₀ = k^ι`, a factor `l` and an index
`i₁`, such that the span `J` of the other idempotents and of the `l`-letters is an ideal of the
factor `A = A_l` (`hJ`: products of two `l`-letters lie in `J`), so `A = k·E_{i₁} ⊕ J`.

Let `W₁` be the monomials that do not start with an `l`-letter and start at `i₁`, and `prW` the
projection onto their span; its kernel `K` is an `A`-submodule (it is `J·T`).  If

* (`hU`, local units) every element `t` of `K` is killed by an idempotent `f ∈ A` with
  `f ≡ E_{i₁} (mod J)` and `f E_{i₁} = f`, and
* (`hK`) every `A`-submodule of `T` inside `K` is semisimple and projective,

then **every `A`-submodule of `T` is projective** (`StrO.projective_of_unitized`).

Proof (echelon form): for each monomial `w ∈ W₁` that is the `code`-leading `W₁`-monomial of some
`p_w ∈ P` (normalized coefficient `1`), `q_w = f_w p_w = f_w · prW p_w` lies in `P`, the `A q_w`
are independent and each is a retract of `A` (via the `A`-linear coordinate `cw w` of the
`A`-module decomposition `T = ⊕_v A·v`), and `P = (⊕ A q_w) ⊕ P₀'` with `P₀'` a complement of
`(⊕ A q_w) ∩ K` in the semisimple `P ∩ K`.
-/

namespace DartLean

namespace Bergman

namespace StrO

open CoprodWords

variable {ι Λ X : Type*} [DecidableEq ι] [Fintype ι]
  {α : Alph ι Λ X} {k T : Type*} [Field k] [Ring T] [Algebra k T] {Ω : Type*} [LinearOrder Ω]
  (S : StrO α k T Ω) (l : Λ) (i₁ : ι)

/-- Monomials not starting with an `l`-letter, starting at `i₁`. -/
def W1 : Set α.Mono := {u | u.hd ≠ some l ∧ u.st = i₁}

/-- The projection onto the span of the `W₁`-monomials. -/
noncomputable def prW : T →ₗ[k] T := S.bas.constr k ((W1 l i₁).indicator S.bas)

/-- The span `J` of the idempotents other than `E i₁` and of the `l`-letters. -/
def Jsp : Submodule k T :=
  Submodule.span k (S.E '' {i | i ≠ i₁} ∪ S.lv '' {x | α.fac x = l})

theorem prW_bas (u : α.Mono) :
    S.prW l i₁ (S.bas u) = (W1 l i₁).indicator S.bas u := by
  simp [prW, Module.Basis.constr_basis]

theorem repr_prW (t : T) (v : α.Mono) :
    S.bas.repr (S.prW l i₁ t) v = (W1 l i₁).indicator (fun v => S.bas.repr t v) v := by
  classical
  have h : (S.bas.coord v).comp (S.prW l i₁) =
      if v ∈ W1 l i₁ then S.bas.coord v else 0 := by
    refine S.bas.ext fun u => ?_
    rw [LinearMap.comp_apply, prW_bas]
    by_cases hu : u ∈ W1 l i₁
    · rw [Set.indicator_of_mem hu]
      by_cases hv : v ∈ W1 l i₁
      · rw [ite_eq_left hv]
      · rw [ite_eq_right hv, LinearMap.zero_apply, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun h : u = v => hv (h ▸ hu))]
    · rw [Set.indicator_of_notMem hu, map_zero]
      by_cases hv : v ∈ W1 l i₁
      · rw [ite_eq_left hv, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, ite_eq_right (fun h : u = v => hu (h ▸ hv))]
      · rw [ite_eq_right hv, LinearMap.zero_apply]
  have := LinearMap.congr_fun h t
  simp only [LinearMap.comp_apply, Module.Basis.coord_apply] at this
  rw [this]
  by_cases hv : v ∈ W1 l i₁ <;> simp [hv]

theorem prW_prW (t : T) : S.prW l i₁ (S.prW l i₁ t) = S.prW l i₁ t := by
  refine S.bas.repr.injective (Finsupp.ext fun v => ?_)
  rw [repr_prW, repr_prW]
  by_cases hv : v ∈ W1 l i₁ <;> simp [hv, repr_prW]

theorem prW_sub_prW (t : T) : S.prW l i₁ (t - S.prW l i₁ t) = 0 := by
  rw [map_sub, prW_prW, sub_self]

theorem prW_eq_zero_iff (t : T) :
    S.prW l i₁ t = 0 ↔ ∀ v ∈ S.supp t, v ∉ W1 l i₁ := by
  constructor
  · intro h v hv hvW
    have := congrArg (fun z => S.bas.repr z v) h
    simp only [repr_prW, Set.indicator_of_mem hvW, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    exact (S.mem_supp.1 hv) this
  · intro h
    refine S.bas.repr.injective (Finsupp.ext fun v => ?_)
    rw [repr_prW, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hvW : v ∈ W1 l i₁
    · rw [Set.indicator_of_mem hvW]
      by_contra hne
      exact h v (S.mem_supp.2 hne) hvW
    · rw [Set.indicator_of_notMem hvW]

/-! ### `J · T ⊆ ker prW` -/

section J

variable (hJ : ∀ x y, α.fac x = l → α.fac y = l → S.lv x * S.lv y ∈ S.Jsp l i₁)

theorem prW_E_mul_bas {i : ι} (hi : i ≠ i₁) (u : α.Mono) :
    S.prW l i₁ (S.E i * S.bas u) = 0 := by
  rw [S.E_mul_bas]
  split_ifs with h
  · rw [prW_bas, Set.indicator_of_notMem]
    exact fun hu => hi (h.trans hu.2)
  · exact map_zero _

theorem prW_lv_mul_bas_of_hd_ne {x : X} (hx : α.fac x = l) {u : α.Mono} (hu : u.hd ≠ some l) :
    S.prW l i₁ (S.lv x * S.bas u) = 0 := by
  by_cases ht : α.tgt x = u.st
  · have h2 : α.hd u.val.1 ≠ some (α.fac x) := by rw [hx]; exact hu
    rw [← S.bas_cons x u ht h2, prW_bas, Set.indicator_of_notMem]
    rintro ⟨h, -⟩
    exact h (by simp [Alph.Mono.cons, Alph.Mono.hd, hx])
  · rw [S.lv_mul_bas_of_tgt_ne ht, map_zero]

theorem prW_J_mul_bas_of_hd_ne {j : T} (hj : j ∈ S.Jsp l i₁) {u : α.Mono}
    (hu : u.hd ≠ some l) : S.prW l i₁ (j * S.bas u) = 0 := by
  induction hj using Submodule.span_induction with
  | mem g hg =>
      rcases hg with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
      · exact S.prW_E_mul_bas l i₁ hi u
      · exact S.prW_lv_mul_bas_of_hd_ne l i₁ hx hu
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]

include hJ in
theorem prW_J_mul_bas {j : T} (hj : j ∈ S.Jsp l i₁) (u : α.Mono) :
    S.prW l i₁ (j * S.bas u) = 0 := by
  by_cases hu : u.hd = some l
  · obtain ⟨⟨w, i⟩, hv⟩ := u
    cases w with
    | nil => simp [Alph.Mono.hd] at hu
    | cons y w =>
        have hy : α.fac y = l := by simpa [Alph.Mono.hd] using hu
        have htail : Alph.Mono.hd (α := α) ⟨(w, i), α.valid_of_cons hv⟩ ≠ some l := by
          have := ((α.valid_cons).1 hv).2.2
          rw [hy] at this
          exact this
        rw [S.bas_of_cons hv, ← mul_assoc]
        refine S.prW_J_mul_bas_of_hd_ne l i₁ ?_ htail
        induction hj using Submodule.span_induction with
        | mem g hg =>
            rcases hg with ⟨i', hi', rfl⟩ | ⟨x, hx, rfl⟩
            · rw [S.E_mul_lv]
              split_ifs with h
              · exact Submodule.subset_span (Or.inr ⟨y, hy, rfl⟩)
              · exact zero_mem _
            · exact hJ x y hx hy
        | zero => simp
        | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
        | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  · exact S.prW_J_mul_bas_of_hd_ne l i₁ hj hu

theorem mem_span_bas (t : T) : t ∈ Submodule.span k (Set.range S.bas) := by
  rw [S.bas.span_eq]; trivial

include hJ in
theorem prW_J_mul {j : T} (hj : j ∈ S.Jsp l i₁) (t : T) : S.prW l i₁ (j * t) = 0 := by
  induction S.mem_span_bas t using Submodule.span_induction with
  | mem g hg => obtain ⟨u, rfl⟩ := hg; exact S.prW_J_mul_bas l i₁ hJ hj u
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [mul_smul_comm, map_smul, ha, smul_zero]

theorem prW_E_mul (t : T) : S.prW l i₁ (S.E i₁ * t) = S.prW l i₁ t := by
  induction S.mem_span_bas t using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨u, rfl⟩ := hg
      rw [S.E_mul_bas]
      split_ifs with h
      · rfl
      · rw [map_zero, prW_bas, Set.indicator_of_notMem]
        exact fun hu => h hu.2.symm
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, map_add, map_add, ha, hb]
  | smul c a _ ha => rw [mul_smul_comm, map_smul, map_smul, ha]

/-- Every element of the factor is `c E_{i₁} + j`. -/
theorem exists_eq_E_add_J {a : T} (ha : a ∈ S.AO (some l)) :
    ∃ c : k, a - c • S.E i₁ ∈ S.Jsp l i₁ := by
  induction ha using Submodule.span_induction with
  | mem g hg =>
      rcases hg with ⟨i, rfl⟩ | ⟨x, hx, rfl⟩
      · by_cases hi : i = i₁
        · exact ⟨1, by subst hi; simp⟩
        · have : S.E i ∈ S.Jsp l i₁ := Submodule.subset_span (Or.inl ⟨i, hi, rfl⟩)
          exact ⟨0, by simpa using this⟩
      · have : S.lv x ∈ S.Jsp l i₁ := Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩)
        exact ⟨0, by simpa using this⟩
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
      obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by
        have := add_mem hc hd
        rwa [show a - c • S.E i₁ + (b - d • S.E i₁) = a + b - (c + d) • S.E i₁ by
          rw [add_smul]; abel] at this⟩
  | smul c a _ ha =>
      obtain ⟨d, hd⟩ := ha
      exact ⟨c * d, by
        have := Submodule.smul_mem _ c hd
        rwa [smul_sub, smul_smul] at this⟩

include hJ in
theorem prW_A_mul_eq_zero {a : T} (ha : a ∈ S.AO (some l)) {t : T} (ht : S.prW l i₁ t = 0) :
    S.prW l i₁ (a * t) = 0 := by
  obtain ⟨c, hc⟩ := S.exists_eq_E_add_J l i₁ ha
  have : a * t = (a - c • S.E i₁) * t + c • (S.E i₁ * t) := by
    rw [sub_mul, smul_mul_assoc]; abel
  rw [this, map_add, S.prW_J_mul l i₁ hJ hc, map_smul, prW_E_mul, ht, smul_zero, add_zero]

include hJ in
theorem prW_f_mul {f : T} (hf : f - S.E i₁ ∈ S.Jsp l i₁) (t : T) :
    S.prW l i₁ (f * t) = S.prW l i₁ t := by
  have : f * t = (f - S.E i₁) * t + S.E i₁ * t := by rw [sub_mul]; abel
  rw [this, map_add, S.prW_J_mul l i₁ hJ hf, prW_E_mul, zero_add]

end J

/-! ### The coordinate maps -/

/-- The coordinate datum of a monomial at `w`: `E_{st w}` at `w` itself, the letter `x` at
`x :: w` for an `l`-letter `x`, and `0` elsewhere. -/
noncomputable def cf (w u : α.Mono) : T := by
  classical
  exact if u = w then S.E u.st
    else if u.hd = some l ∧ u.tail = w then Option.elim u.val.1.head? 0 S.lv else 0

/-- The `A_l`-linear coordinate at `w` of the decomposition `T = ⊕_v A_l·v`. -/
noncomputable def cw (w : α.Mono) : T →ₗ[k] T := S.bas.constr k (S.cf l w)

theorem cw_bas (w u : α.Mono) : S.cw l w (S.bas u) = S.cf l w u := by
  simp [cw, Module.Basis.constr_basis]

open scoped Classical in
/-- **The coordinate formula.** -/
theorem cw_A_mul_bas {g : T} (hg : g ∈ S.AO (some l)) {w : α.Mono} (hw : w.hd ≠ some l)
    {v : α.Mono} (hv : v.hd ≠ some l) :
    S.cw l w (g * S.bas v) = if v = w then g * S.E v.st else 0 := by
  classical
  have hcfv : S.cf l w v = if v = w then S.E v.st else 0 := by
    unfold cf
    by_cases h1 : v = w
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (fun h => hv h.1)]
  induction hg using Submodule.span_induction with
  | mem g' hg' =>
      rcases hg' with ⟨j, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [S.E_mul_bas]
        by_cases h1 : j = v.st
        · rw [ite_eq_left h1, cw_bas, hcfv, ← h1, S.E_mul_E, ite_eq_left rfl]
        · rw [ite_eq_right h1, map_zero, S.E_mul_E, ite_eq_right h1]
          split_ifs <;> rfl
      · by_cases ht : α.tgt x = v.st
        · have h2 : α.hd v.val.1 ≠ some (α.fac x) := by rw [hx]; exact hv
          rw [← S.bas_cons x v ht h2, cw_bas]
          have hcons : (Alph.Mono.cons x v ht h2).hd = some l := by
            simp only [Alph.Mono.cons, Alph.Mono.hd, Alph.hd_cons]; exact congrArg some hx
          have htail : (Alph.Mono.cons x v ht h2).tail = v := Subtype.ext rfl
          have hcw : Alph.Mono.cons x v ht h2 ≠ w ∨ v ≠ w := by
            by_cases hvw : v = w
            · left; rintro h; rw [h, ← hvw] at hcons; exact hv hcons
            · exact Or.inr hvw
          clear hcw
          unfold cf
          by_cases hvw : v = w
          · subst hvw
            have hne : Alph.Mono.cons x v ht h2 ≠ v := by
              rintro h; rw [h] at hcons; exact hv hcons
            rw [ite_eq_right hne, ite_eq_left ⟨hcons, htail⟩, ite_eq_left rfl, S.lv_mul_E,
              ite_eq_left ht.symm]
            rfl
          · have hne : Alph.Mono.cons x v ht h2 ≠ w := by
              rintro h; rw [h] at hcons; exact hw hcons
            rw [ite_eq_right hne, ite_eq_right (fun h => hvw (htail ▸ h.2)), ite_eq_right hvw]
        · rw [S.lv_mul_bas_of_tgt_ne ht, map_zero]
          split_ifs
          · rw [S.lv_mul_E, ite_eq_right (Ne.symm ht)]
          · rfl
  | zero => split_ifs <;> simp
  | add a b _ _ ha hb =>
      rw [add_mul, map_add, ha, hb]; split_ifs <;> simp [add_mul]
  | smul c a _ ha =>
      rw [smul_mul_assoc, map_smul, ha]; split_ifs <;> simp


theorem cw_A_mul_prW {g : T} (hg : g ∈ S.AO (some l)) {w : α.Mono} (hw : w ∈ W1 l i₁)
    (t : T) : S.cw l w (g * S.prW l i₁ t) = S.bas.repr t w • (g * S.E i₁) := by
  classical
  have h : (S.cw l w).comp ((LinearMap.mulLeft k g).comp (S.prW l i₁)) =
      (LinearMap.smulRight (S.bas.coord w) (g * S.E i₁)) := by
    refine S.bas.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smulRight_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, prW_bas]
    by_cases hv : v ∈ W1 l i₁
    · rw [Set.indicator_of_mem hv, S.cw_A_mul_bas l hg hw.1 hv.1, hv.2]
      by_cases hvw : v = w
      · subst hvw; simp
      · rw [ite_eq_right hvw, Finsupp.single_eq_of_ne (Ne.symm hvw), zero_smul]
    · rw [Set.indicator_of_notMem hv, mul_zero, map_zero]
      have hvw : v ≠ w := fun h => hv (h ▸ hw)
      rw [Finsupp.single_eq_of_ne (Ne.symm hvw), zero_smul]
  have := LinearMap.congr_fun h t
  simpa using this


/-! ### The echelon decomposition -/

/-- `w` is the `code`-leading `W₁`-monomial of `x`. -/
def IsLeadW (x : T) (w : α.Mono) : Prop :=
  w ∈ S.supp x ∧ w ∈ W1 l i₁ ∧ ∀ v ∈ S.supp x, v ∈ W1 l i₁ → S.code v ≤ S.code w

theorem exists_isLeadW {x : T} (h : ∃ v ∈ S.supp x, v ∈ W1 l i₁) :
    ∃ w, S.IsLeadW l i₁ x w := by
  classical
  obtain ⟨v, hv, hvW⟩ := h
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image ((S.supp x).filter (· ∈ W1 l i₁)) S.code
    ⟨v, Finset.mem_filter.2 ⟨hv, hvW⟩⟩
  exact ⟨w, (Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2,
    fun u hu huW => hmax u (Finset.mem_filter.2 ⟨hu, huW⟩)⟩

theorem repr_eq_repr_prW {t : T} {v : α.Mono} (hv : v ∈ W1 l i₁) :
    S.bas.repr t v = S.bas.repr (S.prW l i₁ t) v := by
  rw [repr_prW, Set.indicator_of_mem hv]

section Main

variable [WellFoundedLT Ω]
  (hJ : ∀ x y, α.fac x = l → α.fac y = l → S.lv x * S.lv y ∈ S.Jsp l i₁)
  (hU : ∀ t : T, S.prW l i₁ t = 0 → ∃ f ∈ S.AO (some l), f * f = f ∧
    f - S.E i₁ ∈ S.Jsp l i₁ ∧ f * S.E i₁ = f ∧ f * t = 0)
  (hK : ∀ P₀ : Submodule (S.alg (some l)) T, (∀ t ∈ P₀, S.prW l i₁ t = 0) →
    IsSemisimpleModule (S.alg (some l)) P₀ ∧ Module.Projective (S.alg (some l)) P₀)

include hJ hU hK in
/-- **Every `A_l`-submodule of `T` is projective**, for a unitized factor `A_l`. -/
theorem projective_of_unitized (P : Submodule (S.alg (some l)) T) :
    Module.Projective (S.alg (some l)) P := by
  classical
  let 𝒜 := S.alg (some l)
  -- the leading monomials of `P` and normalized representatives
  let Ld : Type _ := {w : α.Mono // ∃ p ∈ P, S.IsLeadW l i₁ p w}
  have hch : ∀ w : Ld, ∃ p ∈ P, S.bas.repr p w.val = 1 ∧ S.IsLeadW l i₁ p w.val := by
    rintro ⟨w, p, hp, hL⟩
    have hc : S.bas.repr p w ≠ 0 := S.mem_supp.1 hL.1
    refine ⟨(S.bas.repr p w)⁻¹ • p, P.smul_of_tower_mem _ hp, ?_, ?_⟩
    · simp [hc]
    · have hsupp : S.supp ((S.bas.repr p w)⁻¹ • p) = S.supp p := by
        ext u; simp [StrO.supp, inv_ne_zero hc]
      refine ⟨?_, hL.2.1, ?_⟩
      · rw [hsupp]; exact hL.1
      · rw [hsupp]; exact hL.2.2
  choose p hpP hp1 hpL using hch
  have hfu := fun w : Ld => hU _ (S.prW_sub_prW l i₁ (p w))
  choose f hfA hff hfJ hfE hf0 using hfu
  have hq : ∀ w, f w * p w = f w * S.prW l i₁ (p w) := fun w => by
    have := hf0 w; rw [mul_sub, sub_eq_zero] at this; exact this
  let fA : Ld → 𝒜 := fun w => ⟨f w, hfA w⟩
  let q : Ld → T := fun w => f w * p w
  have hqP : ∀ w, q w ∈ P := fun w => P.smul_mem (fA w) (hpP w)
  let N : Ld → Submodule 𝒜 T := fun w => 𝒜 ∙ q w
  -- the coordinate of `b q_{w'}` at `w`
  have hcoord : ∀ (w w' : Ld) (b : 𝒜), S.cw l w.val (b * q w') =
      S.bas.repr (p w') w.val • ((b : T) * f w') := by
    intro w w' b
    have hbf : (b : T) * f w' ∈ S.AO (some l) := S.AO_mul_mem _ b.property (hfA w')
    change S.cw l w.val ((b : T) * (f w' * p w')) = _
    rw [hq, ← mul_assoc, S.cw_A_mul_prW l i₁ hbf (hpL w).2.1, mul_assoc, hfE]
  have hdiag : ∀ (w : Ld) (b : 𝒜), S.cw l w.val (b * q w) = (b : T) * f w := by
    intro w b; rw [hcoord, hp1, one_smul]
  have hbq : ∀ (w : Ld) (b : 𝒜), (b : T) * q w = ((b : T) * f w) * f w * S.prW l i₁ (p w) := by
    intro w b
    change (b : T) * (f w * p w) = _
    rw [hq]; simp only [mul_assoc]; rw [← mul_assoc (f w) (f w), hff]
  have hmemN : ∀ w (t : T), t ∈ N w → ∃ b : 𝒜, (b : T) * q w = t := fun w t ht => by
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 ht; exact ⟨b, hb⟩
  -- each `N w` is a retract of `𝒜`
  have hNproj : ∀ w, Module.Projective 𝒜 (N w) := by
    intro w
    have hi : ∀ t : N w, S.cw l w.val t ∈ S.AO (some l) := by
      rintro ⟨t, ht⟩
      obtain ⟨b, rfl⟩ := hmemN w t ht
      rw [hdiag]; exact S.AO_mul_mem _ b.property (hfA w)
    let i : N w →ₗ[𝒜] 𝒜 :=
      { toFun := fun t => ⟨S.cw l w.val t, hi t⟩
        map_add' := fun s t => Subtype.ext (by simp)
        map_smul' := fun a t => by
          obtain ⟨t, ht⟩ := t
          obtain ⟨b, rfl⟩ := hmemN w t ht
          refine Subtype.ext ?_
          change S.cw l w.val ((a : T) * ((b : T) * q w)) = (a : T) * S.cw l w.val ((b : T) * q w)
          rw [← mul_assoc, show (a : T) * b = ((a * b : 𝒜) : T) from rfl, hdiag, hdiag]
          exact mul_assoc _ _ _ }
    let s : 𝒜 →ₗ[𝒜] N w := (LinearMap.toSpanSingleton 𝒜 T (q w)).codRestrict (N w)
      (fun a => Submodule.mem_span_singleton.2 ⟨a, rfl⟩)
    refine Module.Projective.of_split i s (LinearMap.ext fun t => ?_)
    obtain ⟨t, ht⟩ := t
    obtain ⟨b, rfl⟩ := hmemN w t ht
    refine Subtype.ext ?_
    change (S.cw l w.val ((b : T) * q w)) * q w = (b : T) * q w
    rw [hdiag, hbq]
    change (b : T) * f w * (f w * p w) = _
    rw [hq]; simp only [mul_assoc]
  -- independence
  let Φ : (Π₀ w, N w) →ₗ[𝒜] T := DFinsupp.lsum ℕ fun w => (N w).subtype
  have hΦ : Function.Injective Φ := by
    suffices key : ∀ v, Φ v = 0 → v = 0 by
      intro v₁ v₂ h
      have e1 : Φ v₁ = Φ (v₁ - v₂) + Φ v₂ := by
        rw [← Φ.map_add]; congr 1; exact (sub_add_cancel v₁ v₂).symm
      have h0 : Φ (v₁ - v₂) = 0 := by rw [h] at e1; exact add_eq_right.1 e1.symm
      have h3 := key _ h0
      exact sub_eq_zero.1 h3
    intro v hv
    by_contra hne
    have hsupp : v.support.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h; exact hne (DFinsupp.support_eq_empty.1 h)
    obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image v.support (fun w : Ld => S.code w.val) hsupp
    obtain ⟨b, hb⟩ := hmemN w _ (v w).property
    have hsum : Φ v = ∑ w' ∈ v.support, (v w' : T) := by
      simp [Φ, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum]
    have hcw := congrArg (S.cw l w.val) hsum
    rw [hv, map_zero, map_sum, Finset.sum_eq_single w] at hcw
    · rw [← hb, hdiag] at hcw
      apply DFinsupp.mem_support_iff.1 hw
      refine Subtype.ext ?_
      change (v w : T) = 0
      rw [← hb, hbq, hcw.symm, zero_mul, zero_mul]
    · intro w' hw' hne'
      obtain ⟨b', hb'⟩ := hmemN w' _ (v w').property
      rw [← hb', hcoord]
      have hlt : S.code w'.val < S.code w.val :=
        lt_of_le_of_ne (hmax w' hw') fun h => hne' (Subtype.ext (S.code_inj h))
      have h0 : S.bas.repr (p w') w.val = 0 := by
        by_contra h0
        exact absurd ((hpL w').2.2 w.val (S.mem_supp.2 h0) (hpL w).2.1) (not_le.2 hlt)
      rw [h0, zero_smul]
    · intro h; exact absurd hw h
  -- `Q = ⨆ N` is projective
  set Q : Submodule 𝒜 T := ⨆ w, N w
  have hQproj : Module.Projective 𝒜 Q := by
    have hQ : Q = LinearMap.range Φ := Submodule.iSup_eq_range_dfinsupp_lsum N
    have e := (LinearEquiv.ofInjective Φ hΦ).trans (LinearEquiv.ofEq _ _ hQ.symm)
    exact Module.Projective.of_equiv e
  have hQP : Q ≤ P := iSup_le fun w => (Submodule.span_singleton_le_iff_mem _ _).2 (hqP w)
  -- `P₀ = P ∩ ker prW`
  let P₀ : Submodule 𝒜 T :=
    { carrier := {t | t ∈ P ∧ S.prW l i₁ t = 0}
      add_mem' := fun ha hb => ⟨P.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨P.zero_mem, map_zero _⟩
      smul_mem' := fun a t ht => ⟨P.smul_mem a ht.1, S.prW_A_mul_eq_zero l i₁ hJ a.property ht.2⟩ }
  -- every element of `P` lies in `Q ⊔ P₀`
  have hspan : ∀ c : Ω, ∀ x ∈ P, (∀ v ∈ S.supp x, v ∈ W1 l i₁ → S.code v ≤ c) →
      x ∈ Q ⊔ P₀ := by
    intro c
    induction c using WellFoundedLT.induction with
    | _ c ih =>
    intro x hx hb
    by_cases hex : ∃ v ∈ S.supp x, v ∈ W1 l i₁
    · obtain ⟨w, hwL⟩ := S.exists_isLeadW l i₁ hex
      let wL : Ld := ⟨w, x, hx, hwL⟩
      set cc := S.bas.repr x w
      set y := x - cc • q wL with hy
      have hyP : y ∈ P := P.sub_mem hx (P.smul_of_tower_mem _ (hqP wL))
      have hqrepr : ∀ v ∈ W1 l i₁, S.bas.repr (q wL) v = S.bas.repr (p wL) v := by
        intro v hv
        rw [S.repr_eq_repr_prW l i₁ hv, S.repr_eq_repr_prW l i₁ (t := p wL) hv]
        change S.bas.repr (S.prW l i₁ (f wL * p wL)) v = _
        rw [S.prW_f_mul l i₁ hJ (hfJ wL)]
      have hylt : ∀ v ∈ S.supp y, v ∈ W1 l i₁ → S.code v < S.code w := by
        intro v hv hvW
        have hrep : S.bas.repr y v = S.bas.repr x v - cc * S.bas.repr (p wL) v := by
          rw [hy, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, hqrepr v hvW,
            smul_eq_mul]
        have hvw : v ≠ w := by
          rintro rfl
          apply S.mem_supp.1 hv
          rw [hrep, show S.bas.repr (p wL) wL.val = 1 from hp1 wL, mul_one, sub_self]
        have hle : S.code v ≤ S.code w := by
          by_cases hxv : S.bas.repr x v = 0
          · have : S.bas.repr (p wL) v ≠ 0 := by
              intro h; apply S.mem_supp.1 hv; rw [hrep, hxv, h, mul_zero, sub_zero]
            exact (hpL wL).2.2 v (S.mem_supp.2 this) hvW
          · exact hwL.2.2 v (S.mem_supp.2 hxv) hvW
        exact lt_of_le_of_ne hle fun h => hvw (S.code_inj h)
      have hyQP : y ∈ Q ⊔ P₀ := by
        by_cases hey : ∃ v ∈ S.supp y, v ∈ W1 l i₁
        · obtain ⟨w', hw'⟩ := S.exists_isLeadW l i₁ hey
          have hlt : S.code w' < c :=
            lt_of_lt_of_le (hylt w' hw'.1 hw'.2.1) (hb w hwL.1 hwL.2.1)
          exact ih _ hlt y hyP hw'.2.2
        · push Not at hey
          exact Submodule.mem_sup_right ⟨hyP, (S.prW_eq_zero_iff l i₁ y).2 hey⟩
      have hcq : cc • q wL ∈ Q ⊔ P₀ :=
        Submodule.mem_sup_left ((le_iSup N wL) ((N wL).smul_of_tower_mem cc
          (Submodule.mem_span_singleton_self _)))
      have : x = y + cc • q wL := by rw [hy, sub_add_cancel]
      rw [this]; exact add_mem hyQP hcq
    · push Not at hex
      exact Submodule.mem_sup_right ⟨hx, (S.prW_eq_zero_iff l i₁ x).2 hex⟩
  have hPQ : P ≤ Q ⊔ P₀ := by
    intro x hx
    by_cases hex : ∃ v ∈ S.supp x, v ∈ W1 l i₁
    · obtain ⟨w, hwL⟩ := S.exists_isLeadW l i₁ hex
      exact hspan _ x hx hwL.2.2
    · push Not at hex
      exact Submodule.mem_sup_right ⟨hx, (S.prW_eq_zero_iff l i₁ x).2 hex⟩
  -- a complement of `Q ∩ P₀` inside the semisimple `P₀`
  obtain ⟨hss, hP₀proj⟩ := hK P₀ fun t ht => ht.2
  obtain ⟨C', hC'⟩ := exists_isCompl ((Q ⊓ P₀).comap P₀.subtype)
  have hC'proj : Module.Projective 𝒜 C' :=
    Module.Projective.of_split C'.subtype (Submodule.projectionOnto C' _ hC'.symm)
      (LinearMap.ext fun c => Submodule.projectionOnto_apply_left hC'.symm c)
  set P₀' := C'.map P₀.subtype
  have hP₀'proj : Module.Projective 𝒜 P₀' :=
    Module.Projective.of_equiv (C'.equivMapOfInjective _ P₀.injective_subtype)
  have hP₀'P : P₀' ≤ P := by
    rintro _ ⟨c, -, rfl⟩; exact c.property.1
  have hdisj : ∀ y, y ∈ Q → y ∈ P₀' → y = 0 := by
    rintro _ hyQ ⟨c, hc, rfl⟩
    have hcB : c ∈ (Q ⊓ P₀).comap P₀.subtype := ⟨hyQ, c.property⟩
    have := hC'.disjoint.le_bot ⟨hcB, hc⟩
    rw [Submodule.mem_bot] at this
    rw [this]; rfl
  have hcover : P ≤ Q ⊔ P₀' := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hPQ hx)
    have hbtop : (⟨b, hb⟩ : P₀) ∈ (Q ⊓ P₀).comap P₀.subtype ⊔ C' := by
      rw [hC'.sup_eq_top]; trivial
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Submodule.mem_sup.1 hbtop
    have hb' : b = (b₁ : T) + b₂ := by rw [← Submodule.coe_add, hb12]
    rw [hb', ← add_assoc]
    exact Submodule.add_mem_sup (Q.add_mem ha hb₁.1) ⟨b₂, hb₂, rfl⟩
  -- `P ≅ Q × P₀'`
  let g : (Q × P₀') →ₗ[𝒜] P :=
    LinearMap.codRestrict P (Q.subtype.coprod P₀'.subtype) (fun z => by
      simp only [LinearMap.coprod_apply, Submodule.coe_subtype]
      exact P.add_mem (hQP z.1.property) (hP₀'P z.2.property))
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h' : (a : T) + b = a' + b' := congrArg Subtype.val h
      have hab : (a : T) - a' = b' - b := by rw [sub_eq_sub_iff_add_eq_add, h', add_comm]
      have h1 : (a : T) - a' = 0 :=
        hdisj _ (Q.sub_mem a.property a'.property) (hab ▸ P₀'.sub_mem b'.property b.property)
      have h2 : (b' : T) - b = 0 := hab ▸ h1
      exact Prod.ext (Subtype.ext (sub_eq_zero.1 h1)) (Subtype.ext (sub_eq_zero.1 h2).symm)
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hcover hx)
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have := Module.Projective.of_equiv (LinearEquiv.ofBijective g hg)
  exact this

end Main

end StrO

end Bergman

end DartLean
