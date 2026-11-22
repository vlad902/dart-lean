module

public import DartLean.Slop.RingProperties.P_16.Def
public import DartLean.Slop.Rings.R_83.Corner
public import DartLean.Slop.Rings.R_83.TopRow
public import DartLean.Slop.EventuallyToeplitz.SterSZeroDivisors

@[expose] public section

namespace DartLean

namespace R_83.SterSMU

open R_83 SterS Module LinearMap

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

theorem cEnd_sum_apply {ι : Type*} (s : Finset ι) (f : ι → C F F') (v : V F') :
    cEnd (∑ k ∈ s, f k) v = ∑ k ∈ s, cEnd (f k) v := by
  rw [map_sum, LinearMap.sum_apply]

/-- `x` has finitely many nonzero rows and all its entries map into one finitely generated
`F`-subspace of `V`. -/
def IsSmall (x : E (C F F')) : Prop :=
  ∃ n, RowsVanish n x ∧ ∃ W : Submodule F (V F'), W.FG ∧ ∀ i j v, cEnd (entry x i j) v ∈ W

/-- The ideal `K` of small matrices (Q9 plan, finding 2). -/
noncomputable def smallIdeal (F F' : Type u) [Field F] [Field F'] [Algebra F F']
    [FiniteDimensional F F'] : TwoSidedIdeal (SC F F') :=
  TwoSidedIdeal.mk' {x | IsSmall x.val}
    ⟨0, fun _ _ _ => rfl, ⊥, Submodule.fg_bot, fun i j v => by
      change cEnd (entry (0 : E (C F F')) i j) v ∈ _
      rw [entry_zero, cEnd_zero]
      exact Submodule.zero_mem _⟩
    (by
      rintro x y ⟨n, hn, W, hW, hx⟩ ⟨m, hm, W', hW', hy⟩
      refine ⟨max n m, hn.add hm, W ⊔ W', hW.sup hW', fun i j v => ?_⟩
      change cEnd (entry (x.val + y.val) i j) v ∈ _
      rw [entry_add, map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hx i j v))
        (Submodule.mem_sup_right (hy i j v)))
    (by
      rintro x ⟨n, hn, W, hW, hx⟩
      refine ⟨n, hn.neg, W, hW, fun i j v => ?_⟩
      change cEnd (entry (-x.val) i j) v ∈ _
      rw [entry_neg, map_neg, LinearMap.neg_apply]
      exact Submodule.neg_mem _ (hx i j v))
    (by
      rintro s x ⟨n, hn, W, hW, hx⟩
      obtain ⟨m, hm⟩ := exists_rowsVanish_mul s.val hn
      refine ⟨m, hm, ((Finset.range m) ×ˢ (Finset.range n)).sup
        (fun p => W.map (cEnd (entry s.val p.1 p.2))),
        Submodule.fg_finset_sup _ _ fun p _ => hW.map _, fun i j v => ?_⟩
      change cEnd (entry (s.val * x.val) i j) v ∈ _
      by_cases hi : m ≤ i
      · rw [hm.entry hi j, cEnd_zero]
        exact Submodule.zero_mem _
      rw [entry_mul, cEnd_sum_apply]
      refine Submodule.sum_mem _ fun k hk => ?_
      have hkn : k < n := by
        by_contra hkn
        exact (Finsupp.mem_support_iff.mp hk) (hn.entry (Nat.not_lt.mp hkn) j)
      rw [cEnd_mul, mul_apply_eq_comp]
      have hik : (i, k) ∈ (Finset.range m) ×ˢ (Finset.range n) :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.not_le.mp hi), Finset.mem_range.mpr hkn⟩
      exact Finset.le_sup (f := fun p : ℕ × ℕ => W.map (cEnd (entry s.val p.1 p.2))) hik
        (Submodule.mem_map_of_mem (hx k j v)))
    (by
      rintro x s ⟨n, hn, W, hW, hx⟩
      refine ⟨n, hn.mul_right s.val, W, hW, fun i j v => ?_⟩
      change cEnd (entry (x.val * s.val) i j) v ∈ _
      rw [entry_mul, cEnd_sum_apply]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [cEnd_mul, mul_apply_eq_comp]
      exact hx i k _)

theorem mem_smallIdeal {x : SC F F'} : x ∈ smallIdeal F F' ↔ IsSmall x.val :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-! ### The witness `x = (g₁, g₂, …)` in row `0` -/

/-- `w_k = e_{k+1} ∈ V`, independent and fixed by `f₁`. -/
noncomputable def wv (k : ℕ) : V F' := Finsupp.single (k + 1) 1

theorem f1S_wv (k : ℕ) : DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (wv k) = wv k := by
  have he : eS F F' (wv k) = 0 := by
    rw [eS_apply, wv, Finsupp.single_eq_of_ne (by omega), Finsupp.single_zero]
  have hl : eLast F F' (wv k) = 0 := by
    rw [← eLast_mul_eS, mul_apply_eq_comp, he, map_zero]
  change (f1 F F').val (wv k) = wv k
  rw [f1]
  change (eLast F F' + 1 - eS F F') (wv k) = wv k
  rw [LinearMap.sub_apply, LinearMap.add_apply, hl, he, one_apply_eq_self, zero_add, sub_zero]

omit [FiniteDimensional F F'] in
theorem wv_ne_zero (k : ℕ) : wv (F' := F') k ≠ 0 := by
  rw [wv, Ne, Finsupp.single_eq_zero]
  exact one_ne_zero

omit [FiniteDimensional F F'] in
theorem linearIndependent_wv : LinearIndependent F (fun k => wv (F' := F') k) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (fun v : V F' => v (i + 1)) hg
  simp only [wv, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, add_left_inj, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finsupp.coe_zero, Pi.zero_apply] at h
  rw [ite_eq_left hi] at h
  rcases smul_eq_zero.mp h with h' | h'
  · exact h'
  · exact absurd h' one_ne_zero

/-- `g_k ∈ C`: rank one, `g_k w_k = w_k`, range inside `F w_k`. -/
noncomputable def gk (F : Type u) {F' : Type u} [Field F] [Field F'] [Algebra F F']
    [FiniteDimensional F F'] (k : ℕ) : C F F' :=
  (exists_cEnd_apply_eq (F := F) (f1S_wv k) (wv_ne_zero k) (f1S_wv k)).choose

theorem cEnd_gk_wv (k : ℕ) : cEnd (gk F (F' := F') k) (wv k) = wv k :=
  (exists_cEnd_apply_eq (F := F) (f1S_wv k) (wv_ne_zero k) (f1S_wv k)).choose_spec.1

theorem cEnd_gk_mem (k : ℕ) (v : V F') : cEnd (gk F (F' := F') k) v ∈ Submodule.span F {wv k} :=
  (exists_cEnd_apply_eq (F := F) (f1S_wv k) (wv_ne_zero k) (f1S_wv k)).choose_spec.2 v

/-- The row `(g₀, g₁, …)` as an element of `S(C, F)`. -/
noncomputable def xRow (F F' : Type u) [Field F] [Field F'] [Algebra F F']
    [FiniteDimensional F F'] : SC F F' :=
  ⟨DartLean.SterS.rowMat' (gk F (F' := F')), R_83.topRow'_mem_sub F _⟩

theorem xRow_not_mem : xRow F F' ∉ smallIdeal F F' := by
  rintro hx
  obtain ⟨-, -, W, hW, hmem⟩ := mem_smallIdeal.mp hx
  have hw : ∀ k, wv (F' := F') k ∈ W := fun k => by
    have := hmem 0 k (wv k)
    change cEnd (entry (DartLean.SterS.rowMat' (gk F (F' := F'))) 0 k) (wv k) ∈ W at this
    rwa [DartLean.SterS.entry_rowMat', ite_eq_left rfl, cEnd_gk_wv] at this
  have : Module.Finite F W := Module.Finite.iff_fg.mpr hW
  have hli : LinearIndependent F (fun k => (⟨wv k, hw k⟩ : W)) :=
    LinearIndependent.of_comp W.subtype linearIndependent_wv
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

theorem xRow_mul_mul_xRow_mem (r : SC F F') : xRow F F' * r * xRow F F' ∈ smallIdeal F F' := by
  classical
  rw [mem_smallIdeal]
  set X := DartLean.SterS.rowMat' (gk F (F' := F')) with hX
  refine ⟨1, ((DartLean.SterS.rowsVanish_rowMat' _).mul_right r.val).mul_right X,
    (r.val (SterS.e 0)).support.sup (fun m => Submodule.span F {wv m}),
    Submodule.fg_finset_sup _ _ fun m _ => Submodule.fg_span_singleton _, fun i j v => ?_⟩
  change cEnd (entry (X * r.val * X) i j) v ∈ _
  rcases Nat.eq_zero_or_pos i with rfl | hi
  swap
  · rw [(((DartLean.SterS.rowsVanish_rowMat' _).mul_right r.val).mul_right X).entry hi j, cEnd_zero]
    exact Submodule.zero_mem _
  have hXe : X (SterS.e j) = Finsupp.single 0 (gk F j) := ofCols_e _ j
  rw [entry_def, mul_apply_eq_comp, mul_apply_eq_comp, hXe, apply_eq_sum, cEnd_sum_apply]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [hX, DartLean.SterS.entry_rowMat', ite_eq_left rfl, cEnd_mul, mul_apply_eq_comp]
  have hmS : m ∈ (r.val (SterS.e 0)).support := by
    rw [Finsupp.mem_support_iff] at hm ⊢
    intro h0
    apply hm
    rw [SterS.apply_single, entry_def, h0, zero_mul]
  exact Finset.le_sup (f := fun m => Submodule.span F {wv (F' := F') m}) hmS (cEnd_gk_mem m _)

end R_83.SterSMU

/-- **`RING_000083` is not fully semiprime** (`PROP_000016`).  The matrices with finitely many
nonzero rows whose entries all map into one finite-dimensional `W ⊆ V` form a proper ideal `K`;
the row `x = (g₀, g₁, …)` of rank-one `g_k` with independent ranges `F e_{k+1}` is not in `K`,
but `x r x` has row `0` equal to `c·(g₀, g₁, …)` with `c` a finite combination of the `g_m`, so
`x r x ∈ K` and `S/K` is not semiprime (Q9 plan, finding 2). -/
@[dart_ring_property]
theorem not_P_16_R_83 (prm : R_83.Param.{u}) : ¬ P_16 (R_83 prm) := by
  intro h
  have hK : R_83.SterSMU.smallIdeal (F_83 prm) (F'_83 prm) ≠ ⊤ := by
    intro htop
    refine R_83.SterSMU.xRow_not_mem (F := F_83 prm) (F' := F'_83 prm) ?_
    rw [htop]
    exact TwoSidedIdeal.mem_top _
  exact R_83.SterSMU.xRow_not_mem (F := F_83 prm) (F' := F'_83 prm)
    ((semiprime_quotient_iff _).1 (h _ hK) (R_83.SterSMU.xRow (F_83 prm) (F'_83 prm))
      fun r => R_83.SterSMU.xRow_mul_mul_xRow_mem r)

end DartLean
