module

public import DartLean.Slop.Socle.TopSimpleSocleFG
public import DartLean.Slop.RingProperties.P_110.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101164` — top simple ∧ left CS ⟹ finitely generated left socle

**Proof.**  Let `S = Soc(_R R)`; if `S = 0` there is nothing to prove.  Otherwise split
`S = W ⊕ N` with `W` a minimal left ideal (`TopSimpleSocleFG.exists_simple_compl`).  If `N = 0`
then `S = W` is cyclic.  Otherwise left CS gives a direct summand `D ⊕ D' = R` with `N` essential
in `D`; write `1 = e + e'` (`e ∈ D`, `e' ∈ D'`).  Then `x e' = 0` for `x ∈ D` and `x e = 0` for
`x ∈ D'`, so `e'` is idempotent.  If `w ∈ W` has `w e' = 0` then `w = w e ∈ W ∩ D`, and a
nonzero such `w` would make `Rw ≤ D` meet `N` inside `W ∩ N = 0`; so `w e' = 0 ⟹ w = 0`.  Hence
`e' ≠ 0`, so the idempotent `e'` is not in `J(R)`, and `S e' = W e'` (as `N e' = 0`) is finitely
generated.  The top simple socle dichotomy
(`TopSimpleSocleFG.socle_fg_of_map_mulRight_fg`) gives `S` finitely generated.

No source is known for "top simple" / CS socle results; the argument is this project's own (the semilocal analogue is already derivable in
DaRT, but top simple rings need not be semilocal).  Both hypotheses and the conclusion are
left-handed; the mirror holds by the same proof, so `symmetric: false`. -/

open TopSimpleSocleFG

variable {R : Type u} [Ring R]

/-- **Top simple ∧ left CS ⟹ finitely generated left socle.** -/
theorem T_101164_left (h29 : P_29 R) (h110 : P_110.left R) : P_99.left R := by
  change (Ring.socle R).FG
  by_cases hS : Ring.socle R = ⊥
  · rw [hS]; exact Submodule.fg_bot
  obtain ⟨W, N, hW, hWS, hNS, hWN, hsup⟩ := exists_simple_compl hS
  by_cases hN : N = ⊥
  · rw [← hsup, hN, sup_bot_eq]
    exact fg_of_isSimpleModule _ hW
  obtain ⟨D, ⟨D', hc⟩, hess⟩ := h110 N hN
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.mp
    (hc.sup_eq_top.symm ▸ Submodule.mem_top : (1 : R) ∈ D ⊔ D')
  have hdisj := Submodule.disjoint_def.mp hc.disjoint
  have hD : ∀ x ∈ D, x * e' = 0 := fun x hx => by
    have h1 : x * e' = x - x * e :=
      eq_sub_of_add_eq' (by rw [← mul_add, hee, mul_one])
    refine hdisj _ ?_ (D'.smul_mem x he')
    rw [h1]; exact D.sub_mem hx (D.smul_mem x he)
  have hD' : ∀ x ∈ D', x * e = 0 := fun x hx => by
    have h1 : x * e = x - x * e' :=
      eq_sub_of_add_eq (by rw [← mul_add, hee, mul_one])
    refine hdisj _ (D.smul_mem x he) ?_
    rw [h1]; exact D'.sub_mem hx (D'.smul_mem x he')
  have hidem : e' * e' = e' := by
    have : e' * e + e' * e' = e' := by rw [← mul_add, hee, mul_one]
    rwa [hD' e' he', zero_add] at this
  have hWz : ∀ w ∈ W, w * e' = 0 → w = 0 := fun w hw hwz => by
    by_contra hw0
    have hwD : w ∈ D := by
      have : w * e + w * e' = w := by rw [← mul_add, hee, mul_one]
      rw [hwz, add_zero] at this
      rw [← this]; exact D.smul_mem w he
    have hK : Submodule.span R {w} ≠ ⊥ := by rwa [Ne, Submodule.span_singleton_eq_bot]
    apply hess.2 _ ((Submodule.span_singleton_le_iff_mem _ _).mpr hwD) hK
    rw [eq_bot_iff, ← hWN, inf_comm]
    exact inf_le_inf_right _ ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)
  have hmap : Submodule.map (LinearMap.mulRight R e') (Ring.socle R) =
      Submodule.map (LinearMap.mulRight R e') W := by
    refine le_antisymm ?_ (Submodule.map_mono hWS)
    rintro _ ⟨s, hs, rfl⟩
    rw [← hsup] at hs
    obtain ⟨w, hw, n, hn, rfl⟩ := Submodule.mem_sup.mp hs
    refine ⟨w, hw, ?_⟩
    simp only [LinearMap.mulRight_apply, add_mul, hD n (hess.le hn), add_zero]
  have he'0 : e' ≠ 0 := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (isSimpleModule_iff_isAtom.mp hW).1
    intro h
    exact hw0 (hWz w hw (by rw [h, mul_zero]))
  refine socle_fg_of_map_mulRight_fg h29 (notMem_jacobson_of_mul_eq_self he'0 hidem) ?_
  rw [hmap]
  exact (fg_of_isSimpleModule _ hW).map _

/-- The mirror: top simple ∧ right CS ⟹ finitely generated right socle. -/
theorem T_101164_right (h29 : P_29 R) (h110 : P_110.right R) : P_99.right R :=
  T_101164_left (R := Rᵐᵒᵖ) (P_29.symmetric h29) h110

/-- **T_101164** (`T_101164/LOG.yaml`): `T_101164_left` as a tagged row. -/
@[dart_ring_theorem]
theorem T_101164 : P_29 R ∧ P_110.left R → P_99.left R := fun ⟨h29, h⟩ => T_101164_left h29 h

end DartLean
