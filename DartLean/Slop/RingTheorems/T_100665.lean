module

public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_104.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100665` — left distributive ∧ left Kasch ⟹ left essential socle

**Strengthened.**  The commutative form `0:1 ∧ 2:104 ∧ 2:81 ⟹ 2:101` (commutative, proved through
the chain-ring localizations of an arithmetical ring).  The argument below needs no commutativity
and no localization, so the hypothesis `commutative` is dropped.

**Proof.**  Uncited.
Let `0 ≠ y ∈ R`.  The left annihilator `l(y)` is proper; pick a maximal left ideal `𝔪 ⊇ l(y)`.
Kasch embeds `R/𝔪` in `R` as a simple left ideal `I = R x` with `l(x) = 𝔪`, and `I ⊆ Soc R`.
Since `x = y + (x - y)`, distributivity gives
`x ∈ R x ∩ (R y + R (x - y)) = (R x ∩ R y) + (R x ∩ R (x - y))`.
If `R x ∩ R y = 0`, then `x = r (x - y)`, so `(1 - r) x = -r y ∈ R x ∩ R y = 0`; hence
`1 - r ∈ l(x) = 𝔪` and `r ∈ l(y) ⊆ 𝔪`, so `1 ∈ 𝔪`, a contradiction.  So `R x ∩ R y` is a nonzero
left ideal inside `Soc R ∩ R y`: the socle is essential.
-/

variable {R : Type u} [Ring R]

/-- **T_100665** (matching `T_100665/LOG.yaml`, side codes `2:104 ∧ 2:81 ⟹ 2:101`):
*left distributive ∧ left Kasch ⟹ left essential socle.* -/
@[dart_ring_theorem]
theorem T_100665 : P_104.left R ∧ P_81.left R → P_101.left R := by
  rintro ⟨hdist, hkasch⟩ K hK
  obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  -- A maximal left ideal containing the left annihilator of `y`.
  have hann : LinearMap.ker (LinearMap.mulRight R y) ≠ ⊤ := by
    intro h
    have : (1 : R) ∈ LinearMap.ker (LinearMap.mulRight R y) := h ▸ Submodule.mem_top
    exact hy0 (by simpa using this)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hann
  have hsimple : IsSimpleModule R (R ⧸ m) :=
    (isSimpleModule_iff_isCoatom).mpr (Ideal.isMaximal_def.mp hm)
  obtain ⟨I, hI, ⟨φ⟩⟩ := hkasch (R ⧸ m) hsimple
  set x : R := (φ (Submodule.Quotient.mk 1) : R) with hx
  have hxI : x ∈ I := (φ (Submodule.Quotient.mk 1)).property
  have hsmul : ∀ r : R, r * x = 0 → r ∈ m := by
    intro r hr
    have h1 : φ (r • Submodule.Quotient.mk 1) = 0 := by
      rw [map_smul]; exact Subtype.ext (by simpa [hx] using hr)
    rw [map_eq_zero_iff φ φ.injective, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero] at h1
    exact h1
  have hIsoc : I ≤ Ring.socle R := by
    rw [Ring.socle_def]; exact le_sSup hI
  by_contra hbot
  have hxy : Ideal.span {x} ⊓ Ideal.span {y} = ⊥ := by
    rw [eq_bot_iff]
    refine le_trans (inf_le_inf ?_ ?_) (le_of_eq hbot)
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hIsoc hxI
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hyK
  have hmem : x ∈ Ideal.span {x} ⊓ (Ideal.span {y} ⊔ Ideal.span {x - y}) := by
    refine ⟨Ideal.mem_span_singleton_self x, ?_⟩
    have := Submodule.add_mem_sup (Ideal.mem_span_singleton_self y)
      (Ideal.mem_span_singleton_self (x - y))
    rwa [add_sub_cancel] at this
  rw [hdist, hxy, bot_sup_eq] at hmem
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem.2
  have hz : (1 - r) * x = -(r * y) := by
    calc (1 - r) * x = x - r * x := by rw [sub_mul, one_mul]
      _ = r * (x - y) - r * x := by rw [hr]
      _ = -(r * y) := by rw [mul_sub]; abel
  have hz0 : (1 - r) * x ∈ Ideal.span {x} ⊓ Ideal.span {y} := by
    refine ⟨Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x), ?_⟩
    rw [hz]
    exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self y))
  rw [hxy, Submodule.mem_bot] at hz0
  have hry : r * y = 0 := by rw [hz] at hz0; exact neg_eq_zero.mp hz0
  have h1 : 1 - r ∈ m := hsmul _ hz0
  have h2 : r ∈ m := hle (by simpa using hry)
  exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using m.add_mem h1 h2))

/-- **T_100665, mirror** (side codes `3:104 ∧ 3:81 ⟹ 3:101`). -/
theorem T_100665_right : P_104.right R ∧ P_81.right R → P_101.right R :=
  T_100665 (R := Rᵐᵒᵖ)

end DartLean
