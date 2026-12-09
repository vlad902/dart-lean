module

public import DartLean.Slop.FPF.SemicommutativeFPFINHelpers
public import DartLean.RingProperties.P_64.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101689`: a semicommutative left Noetherian left FPF ring is left Ikeda-Nakayama

**Proof.**  `⊇` always holds.  Let `I, L` be left ideals, `d` with `(I ∩ L) d = 0`, and
`A = r(I) + r(L)`, a two-sided ideal since `R` is semicommutative.  The left ideal
`K = ∑_s R d s` is finitely generated, so `K = ∑_{f ∈ F} R d f` for a finite `F ⊆ R`.  The set
`D = {p | ∀ s, d s p ∈ A}` is a left ideal.  The simultaneous trace lemma
(`SemicommFPFIN.eq_top_of_forall_annSum`, the graph module on the generators `1` and `F`)
shows that every left ideal containing `{p | ∀ f ∈ F, d f p ∈ A}` is `R`; this set is contained
in `D`, so `1 ∈ D` and `d ∈ A`.

No published source is known; the proof is this project's own. The semicommutativity is used
only to make `A` a two-sided ideal, and Noetherianity only to make `K` finitely generated.
-/

namespace SemicommFPFIN

variable {R : Type u} [Ring R]

/-- A left Noetherian semicommutative left FPF ring is left Ikeda-Nakayama. -/
theorem P_106_left_of_noetherian (hsc : P_32 R) (hfpf : P_79.left R) (hN : IsNoetherianRing R) :
    P_106.left R := by
  classical
  refine P_106_left_of_test hsc hfpf fun I L d hd hA => ?_
  -- finitely many multipliers `f` with `R d R = ∑ R d f`
  have hfg : (Submodule.span R (Set.range fun r : R => d * r)).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs'sub, hs'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  obtain ⟨F, -, hF⟩ := Finset.subset_set_image_iff.mp
    (show (↑s' : Set R) ⊆ (fun r : R => d * r) '' Set.univ by
      simpa [Set.image_univ] using hs'sub)
  -- the left ideal `D = {p | ∀ s, d s p ∈ A}`
  let J : Ideal R :=
    { carrier := {p | ∀ s, AnnSum I L (d * s * p)}
      add_mem' := fun {a b} ha hb s => by
        rw [mul_add]; exact (ha s).add (hb s)
      zero_mem' := fun s => by rw [mul_zero]; exact AnnSum.of_left fun x _ => mul_zero x
      smul_mem' := fun c p hp s => by
        simpa [mul_assoc] using hp (s * c) }
  refine ⟨F.card, fun j => (F.equivFin.symm j).val, J, ?_, ?_⟩
  · intro h1
    have h : (1 : R) ∈ J := by rw [h1]; trivial
    have h := h 1
    exact hA (by simpa using h)
  · intro p hp s
    -- `d s` lies in the span of the `d f`, `f ∈ F`
    have hmem : d * s ∈ Submodule.span R (↑(F.image fun r => d * r) : Set R) := by
      rw [hF, ← hs']
      exact Submodule.subset_span ⟨s, rfl⟩
    have hspan : ∀ y ∈ Submodule.span R (↑(F.image fun r => d * r) : Set R),
        AnnSum I L (y * p) := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro x hx
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        have := hp (F.equivFin ⟨f, hf⟩)
        simpa using this
      · simpa using AnnSum.of_left (I := I) (L := L) (a := 0) fun x _ => mul_zero x
      · intro x y _ _ hx hy
        rw [add_mul]; exact hx.add hy
      · intro c x _ hx
        rw [smul_eq_mul, mul_assoc]; exact hx.mul_left hsc c
    exact hspan _ hmem

end SemicommFPFIN

variable {R : Type u} [Ring R]

/-- **T_101689** (matching `T_101689/LOG.yaml`, side codes `0 ∧ 2 ∧ 2 ⟹ 2`): *semicommutative ∧
left FPF ∧ left Noetherian ⟹ left Ikeda-Nakayama*. -/
@[dart_ring_theorem]
theorem T_101689 : P_32 R ∧ P_79.left R ∧ P_64.left R → P_106.left R :=
  fun ⟨h32, h79, h64⟩ => SemicommFPFIN.P_106_left_of_noetherian h32 h79 h64

/-- **T_101689, mirror** (side codes `0 ∧ 3 ∧ 3 ⟹ 3`). -/
theorem T_101689_right : P_32 R ∧ P_79.right R ∧ P_64.right R → P_106.right R :=
  fun ⟨h32, h79, h64⟩ => SemicommFPFIN.P_106_left_of_noetherian (R := Rᵐᵒᵖ) (P_32.symmetric h32)
    h79 h64

end DartLean
