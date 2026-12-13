module

public import DartLean.Slop.Injectivity.ReversibleMininjective
public import DartLean.RingProperties.P_67.Def
public import DartLean.RingProperties.P_35.Def

@[expose] public section

universe u

namespace DartLean

open RevMin

variable {R : Type u} [Ring R]

/-! # `T_101890`: a reversible left Bezout ring is right mininjective

*"ring is reversible AND ring is Bezout on the left ===> ring is mininjective on the right"*
(`T_101890/LOG.yaml`, side codes `0:35 ∧ 2:67 ⟹ 3:179`).

**Proof.**  No published source is known.  If `R` is not right mininjective,
`RevMin.exists_setup` gives `k, y` with `Rk`, `Ry` simple.  By left Bezout `Rk + Ry = Ra`; `a` is
killed by `𝔪 = r(k)`, so `Ra` is simple and contains both `Rk` and `Ry`, which is impossible
(`RevMin.false_of_atom_ge`). -/

@[dart_ring_theorem]
theorem T_101890 : P_35 R ∧ P_67.left R → P_179.right R := by
  rintro ⟨h35, h67⟩
  by_contra hn
  obtain ⟨k, y, h⟩ := exists_setup h35 hn
  have hBez : IsBezout R := h67
  have hfg : (Ideal.span ({k} : Set R) ⊔ Ideal.span ({y} : Set R)).FG :=
    Submodule.FG.sup (Submodule.fg_span (Set.finite_singleton _))
      (Submodule.fg_span (Set.finite_singleton _))
  obtain ⟨a, ha⟩ := (IsBezout.isPrincipal_of_FG _ hfg).principal
  replace ha : Ideal.span ({k} : Set R) ⊔ Ideal.span ({y} : Set R) = Ideal.span {a} := ha
  have hmem : a ∈ Ideal.span ({k} : Set R) ⊔ Ideal.span ({y} : Set R) :=
    ha ▸ Ideal.mem_span_singleton_self a
  have ha0 : a ≠ 0 := by
    intro h0
    have : k ∈ Ideal.span ({k} : Set R) ⊔ Ideal.span ({y} : Set R) :=
      Submodule.mem_sup_left (Ideal.mem_span_singleton_self k)
    rw [ha, h0, Ideal.span_singleton_eq_bot.mpr rfl] at this
    exact h.k_ne (by simpa using this)
  have hA := atom_span h ha0 (ann_of_mem_sup h hmem)
  exact false_of_atom_ge h hA (ha ▸ le_sup_left) (ha ▸ le_sup_right)

end DartLean
