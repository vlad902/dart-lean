module

public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.Injectivity.OsofskySmith

@[expose] public section

/-! # Extending modules of finite uniform dimension

If uniform submodules are essential in summands, closed submodules split by successively
extracting uniform summands. Transitivity of closure is the module-theoretic ingredient
(Chatters–Hajarnavis, Proposition 2.2).
-/

namespace DartLean.SerialUniformGraph

universe u

variable {S M : Type u} [Ring S] [AddCommGroup M] [Module S M]

private theorem closed_of_relatively_closed {U L : Submodule S M} (hUL : U ≤ L)
    (hL : IsClosedSubmodule L)
    (hrel : ∀ V : Submodule S M, V ≤ L → IsEssentialIn U V → V = U) :
    IsClosedSubmodule U := by
  intro V hUV
  have hdisj {X : Submodule S M} (hX : Disjoint L X) : Disjoint V X :=
    disjoint_of_isEssentialIn hUV (isEssentialIn_self X) (hX.mono_left hUL)
  have hess : IsEssentialIn L (L ⊔ V) := by
    refine ⟨le_sup_left, fun X hX hX₀ hLX => ?_⟩
    have hLX' : Disjoint L X := disjoint_iff.mpr hLX
    let K := L ⊓ (V ⊔ X)
    have hUK : U ≤ K := le_inf hUL (hUV.le.trans le_sup_left)
    have hK : K = U := hrel K inf_le_left ⟨hUK, fun Y hY hY₀ hy => by
      obtain ⟨y, hyY, hy₀⟩ := (Submodule.ne_bot_iff _).mp hY₀
      obtain ⟨v, hv, x, hx, rfl⟩ := Submodule.mem_sup.mp (hY hyY).2
      have hv₀ : v ≠ 0 := by
        intro hv₀
        subst v
        simp only [zero_add] at hyY hy₀
        exact hy₀ (by simpa using hLX'.le_bot ⟨(hY hyY).1, hx⟩)
      obtain ⟨r, hr₀, hr⟩ := exists_smul_mem_of_isEssentialIn hUV hv hv₀
      have hrx : r • x = 0 := by
        have hsub := L.sub_mem (L.smul_mem r (hY hyY).1) (hUL hr)
        rw [smul_add, add_sub_cancel_left] at hsub
        simpa using hLX'.le_bot ⟨hsub, X.smul_mem r hx⟩
      have hvY : r • v ∈ Y := by
        simpa [smul_add, hrx] using Y.smul_mem r hyY
      exact hr₀ (by simpa [hy] using (show r • v ∈ U ⊓ Y from ⟨hr, hvY⟩))⟩
    apply hX₀
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨l, hl, v, hv, rfl⟩ := Submodule.mem_sup.mp (hX hx)
    have hlK : l ∈ K := by
      refine ⟨hl, ?_⟩
      have := (V ⊔ X).sub_mem (Submodule.mem_sup_right hx) (Submodule.mem_sup_left hv)
      simpa using this
    rw [hK] at hlK
    exact (hdisj hLX').le_bot ⟨V.add_mem (hUV.le hlK) hv, hx⟩
  have hLV := hL _ hess
  exact hrel V (hLV ▸ le_sup_right) hUV

private theorem exists_uniform_relatively_closed (hdim : HasFiniteUniformDimension S M)
    {L : Submodule S M} (hL : L ≠ ⊥) :
    ∃ U : Submodule S M, U ≤ L ∧ IsUniformSubmodule U ∧
      ∀ V : Submodule S M, V ≤ L → IsEssentialIn U V → V = U := by
  obtain ⟨U₀, hU₀L, hU₀⟩ := exists_isUniformSubmodule hdim hL
  let W₀ := U₀.comap L.subtype
  obtain ⟨W, hW₀W, hW⟩ := exists_isEssentialIn_isClosedSubmodule W₀
  have hinj := Submodule.injective_subtype L
  have hW₀ : W₀.map L.subtype = U₀ := by
    simp [W₀, Submodule.map_comap_subtype, inf_eq_right.mpr hU₀L]
  have hU₀U := hW₀W.map hinj
  rw [hW₀] at hU₀U
  refine ⟨W.map L.subtype, LinearMap.map_le_range.trans_eq (Submodule.range_subtype _),
    hU₀.of_isEssentialIn hU₀U, fun V hVL hWV => ?_⟩
  have hV : (V.comap L.subtype).map L.subtype = V := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hVL]
  have hWV' : IsEssentialIn W (V.comap L.subtype) := by
    refine ⟨?_, fun X hX hX₀ hWX => ?_⟩
    · intro x hx
      exact hWV.le ⟨x, hx, rfl⟩
    · apply hWV.2 (X.map L.subtype) (hV ▸ Submodule.map_mono hX)
        ((map_ne_bot_iff hinj).mpr hX₀)
      rw [← Submodule.map_inf _ hinj, hWX, Submodule.map_bot]
  exact hV ▸ congrArg (Submodule.map L.subtype) (hW _ hWV')

/-- A finite-uniform-dimension module is extending if each uniform submodule is essential
in a direct summand. -/
theorem all_split_of_uniform_split (hdim : HasFiniteUniformDimension S M)
    (hgraphs : ∀ U : Submodule S M, IsUniformSubmodule U →
      ∃ D : Submodule S M, (∃ C : Submodule S M, IsCompl D C) ∧ IsEssentialIn U D)
    (I : Submodule S M) :
    ∃ D : Submodule S M, (∃ C : Submodule S M, IsCompl D C) ∧ IsEssentialIn I D := by
  obtain ⟨L, hIL, hL⟩ := exists_isEssentialIn_isClosedSubmodule I
  let P := {D : Submodule S M // IsClosedSubmodule D}
  let candidates : Set P := {D | D.val ≤ L ∧ ∃ C : Submodule S M, IsCompl D.val C}
  have hbot : IsCompl (⊥ : Submodule S M) ⊤ := isCompl_bot_top
  have hwf : WellFounded ((· > ·) : P → P → Prop) :=
    wellFoundedGT_isClosedSubmodule hdim
  obtain ⟨D, ⟨hDL, C, hDC⟩, hmax⟩ := hwf.has_min candidates
    ⟨⟨⊥, isClosedSubmodule_of_isCompl hbot⟩, bot_le, ⊤, hbot⟩
  have hsup : D.val ⊔ (L ⊓ C) = L := by
    rw [inf_comm L C, ← sup_inf_assoc_of_le _ hDL, hDC.sup_eq_top, top_inf_eq]
  by_cases heq : D.val = L
  · exact ⟨L, ⟨C, heq ▸ hDC⟩, hIL⟩
  have hne : L ⊓ C ≠ ⊥ := by
    intro h
    exact heq (by simpa [h] using hsup)
  have hLC : IsClosedSubmodule (L ⊓ C) := by
    intro V hV
    have hDV : Disjoint D.val V := disjoint_of_isEssentialIn (isEssentialIn_self _)
      hV (hDC.disjoint.mono_right inf_le_right)
    have he := hV.sup_right hDV.symm
    rw [sup_comm (L ⊓ C) D.val, hsup] at he
    have hVL : V ≤ L := (le_sup_left : V ≤ V ⊔ D.val).trans_eq (hL _ he)
    apply le_antisymm _ hV.le
    intro v hv
    obtain ⟨d, hd, w, hw, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ hVL hv)
    have hdV : d ∈ V := by simpa using V.sub_mem hv (hV.le hw)
    have hd0 : d = 0 := by simpa using hDV.le_bot ⟨hd, hdV⟩
    simpa [hd0] using hw
  obtain ⟨U, hUle, hU, hUmax⟩ := exists_uniform_relatively_closed hdim hne
  have hUclosed := closed_of_relatively_closed hUle hLC hUmax
  obtain ⟨V, ⟨C', hVC'⟩, hUV⟩ := hgraphs U hU
  have hVU : V = U := hUclosed V hUV
  subst V
  have hUC := hUle.trans inf_le_right
  have hsum : U ⊔ (C ⊓ C') = C := by
    rw [inf_comm C C', ← sup_inf_assoc_of_le _ hUC, hVC'.sup_eq_top, top_inf_eq]
  have hsplit : IsCompl (D.val ⊔ U) (C ⊓ C') :=
    Disjoint.isCompl_sup_left_of_isCompl_sup_right (hVC'.disjoint.mono_right inf_le_right)
      (show IsCompl D.val (U ⊔ (C ⊓ C')) by rwa [hsum])
  have hlt : D.val < D.val ⊔ U := by
    refine lt_of_le_of_ne le_sup_left (fun h => hU.ne_bot (le_bot_iff.mp ?_))
    have hUD : U ≤ D.val := h ▸ le_sup_right
    exact le_inf hUD hUC |>.trans hDC.inf_eq_bot.le
  exact (hmax ⟨D.val ⊔ U, isClosedSubmodule_of_isCompl hsplit⟩
    ⟨sup_le hDL (hUle.trans inf_le_left), _, hsplit⟩ hlt).elim

end DartLean.SerialUniformGraph
