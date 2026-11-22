module

public import DartLean.Slop.Distributive.DistributiveQuasiDuo
public import DartLean.Slop.Modules.NCColonCoherence
public import DartLean.Slop.RingTheorems.T_100656
public import DartLean.RingProperties.P_35.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100799` — duo ∧ reversible ∧ right coherent ⟹ left coherent

**Source.**  A. W. Chatters, W. Xue, *On right duo p.p. rings*, Glasgow Math. J. 32 (1990)
221–225, Theorem 6 / Corollary 7 ("z.c." = `l(a) = r(a)` = reversible).

**Proof** (a variant of Chatters–Xue's induction, via Chase's colon criterion).  In a duo ring
`R a = a R`, so the finitely generated left ideals, right ideals and two-sided ideals are the same
sets, and a two-sided ideal is finitely generated on the left iff on the right
(`FGTransfer.fg_of_fg_opIdeal`, `FGTransfer.fg_opIdeal_of_fg`).  By the colon criterion
(`NCColonCoherence.coherent_of_fg_lcolon`) `R` is left coherent once `(I : a) = {r | r a ∈ I}`
is finitely generated for every finitely generated left ideal `I`.  Right multiplication by `a`
maps `(I : a)` onto `I ∩ R a` with kernel `l(a)`.  Right coherence makes `r(a)` and `I ∩ a R`
finitely generated right ideals (`PrimaryCoherent.fg_leftAnnihilator`, `PrimaryCoherent.fg_inf`
over `Rᵐᵒᵖ`); reversibility gives `l(a) = r(a)`, and duo gives `I ∩ R a = I ∩ a R`.
-/

namespace FGTransfer

open MulOpposite DistributiveQuasiDuo

variable {R : Type u} [Ring R]

/-- In a left duo ring, a left ideal that is finitely generated as a right ideal is finitely
generated as a left ideal. -/
theorem fg_of_fg_opIdeal (hL : P_84.left R) {I : Ideal R} (h : (opIdeal hL I).FG) : I.FG := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨s.image unop, le_antisymm ?_ fun x hx => ?_⟩
  · rw [Ideal.span_le]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have : y ∈ opIdeal hL I := hs ▸ Ideal.subset_span hy
    exact (mem_opIdeal hL).mp this
  · have hx' : op x ∈ Ideal.span (s : Set Rᵐᵒᵖ) := hs ▸ (mem_opIdeal hL).mpr hx
    set S : Ideal R := Ideal.span ((s.image unop : Finset R) : Set R)
    have : S.IsTwoSided := hL S
    suffices ∀ z ∈ Ideal.span (s : Set Rᵐᵒᵖ), unop z ∈ S from this _ hx'
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy => exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
    | zero => simp
    | add u v _ _ hu hv => simpa using S.add_mem hu hv
    | smul c u _ hu =>
      rw [smul_eq_mul, unop_mul]
      exact S.mul_mem_right _ hu

/-- In a two-sided duo ring, a finitely generated left ideal is finitely generated as a right
ideal. -/
theorem fg_opIdeal_of_fg (hL : P_84.left R) (hR : P_84.right R) {I : Ideal R} (h : I.FG) :
    (opIdeal hL I).FG := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨s.image op, le_antisymm ?_ fun z hz => ?_⟩
  · rw [Ideal.span_le]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact (mem_opIdeal hL).mpr (hs ▸ Ideal.subset_span hy)
  · have hz' : unop z ∈ Ideal.span (s : Set R) := hs ▸ (mem_opIdeal hL).mp hz
    set T : Ideal Rᵐᵒᵖ := Ideal.span ((s.image op : Finset Rᵐᵒᵖ) : Set Rᵐᵒᵖ)
    have : T.IsTwoSided := hR T
    suffices ∀ x ∈ Ideal.span (s : Set R), op x ∈ T by simpa using this _ hz'
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
    | zero => simp
    | add u v _ _ hu hv => simpa using T.add_mem hu hv
    | smul c u _ hu =>
      rw [smul_eq_mul, op_mul]
      exact T.mul_mem_right _ hu

/-- **Duo ∧ reversible ∧ right coherent ⟹ left coherent** (Chatters–Xue 1990, Cor. 7). -/
theorem P_87_left_of_duo (hL : P_84.left R) (hR : P_84.right R) (hrev : P_35 R)
    (hcoh : P_87.right R) : P_87.left R := by
  apply NCColonCoherence.coherent_of_fg_lcolon
  intro I hI a
  set f : R →ₗ[R] R := LinearMap.mulRight R a with hf
  refine Submodule.fg_of_fg_map_of_fg_inf_ker f ?_ ?_
  · have hmap : Submodule.map f (NCColonCoherence.lcolon I a) = I ⊓ Ideal.span {a} := by
      ext x
      simp only [Submodule.mem_map, Submodule.mem_inf, NCColonCoherence.mem_lcolon, hf,
        LinearMap.mulRight_apply]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨hr, Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩⟩
      · rintro ⟨hxI, hxa⟩
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hxa
        exact ⟨r, hxI, rfl⟩
    rw [hmap]
    apply fg_of_fg_opIdeal hL
    rw [opIdeal_inf]
    exact PrimaryCoherent.fg_inf (R := Rᵐᵒᵖ) hcoh (fg_opIdeal_of_fg hL hR hI)
      (fg_opIdeal_of_fg hL hR ⟨{a}, by simp⟩)
  · have hker : NCColonCoherence.lcolon I a ⊓ LinearMap.ker f = LinearMap.ker f := by
      refine inf_eq_right.mpr fun r hr => ?_
      rw [NCColonCoherence.mem_lcolon]
      have : r * a = 0 := hr
      rw [this]; exact I.zero_mem
    rw [hker]
    apply fg_of_fg_opIdeal hL
    have hann : opIdeal hL (LinearMap.ker f) = leftAnnihilator ({op a} : Set Rᵐᵒᵖ) := by
      ext z
      rw [mem_opIdeal, LinearMap.mem_ker, hf, LinearMap.mulRight_apply, mem_leftAnnihilator]
      simp only [Set.mem_singleton_iff, forall_eq]
      rw [← unop_eq_zero_iff, unop_mul, unop_op]
      exact ⟨hrev _ _, hrev _ _⟩
    rw [hann]
    exact PrimaryCoherent.fg_leftAnnihilator (R := Rᵐᵒᵖ) hcoh (op a)

end FGTransfer

variable {R : Type u} [Ring R]

/-- **T_100799** (side codes `1:84 ∧ 0:35 ∧ 3:87 ⟹ 2:87`): *duo ∧ reversible ∧ right coherent ⟹
left coherent* (Chatters–Xue 1990, Cor. 7). -/
@[dart_ring_theorem]
theorem T_100799 : P_84.left R ∧ P_84.right R ∧ P_35 R ∧ P_87.right R → P_87.left R :=
  fun ⟨hL, hR, hrev, hcoh⟩ => FGTransfer.P_87_left_of_duo hL hR hrev hcoh

/-- Mirror of **T_100799** (side codes `1:84 ∧ 0:35 ∧ 2:87 ⟹ 3:87`): *duo ∧ reversible ∧ left
coherent ⟹ right coherent.* -/
theorem T_100799_mirror : P_84.left R ∧ P_84.right R ∧ P_35 R ∧ P_87.left R → P_87.right R :=
  fun ⟨hL, hR, hrev, hcoh⟩ => FGTransfer.P_87_left_of_duo (R := Rᵐᵒᵖ) hR
    (RingProperty.right_op_of_left R hL) ((P_35.symmetric_iff' R).mp hrev)
    (RingProperty.right_op_of_left R hcoh)

end DartLean
