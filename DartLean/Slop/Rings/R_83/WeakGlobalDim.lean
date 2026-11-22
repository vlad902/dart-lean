module

public import DartLean.Slop.Rings.R_83.P_87
public import DartLean.Slop.RingTheorems.T_58
public import DartLean.Slop.RingTheorems.T_60
public import DartLean.Slop.Dimension.GlobalDimensionBounds

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000083`: weak global dimension `1`; global dimension `≥ 2` on both sides

**Weak global dimension** (`R_83_weakGlobalDim_eq`).  `S = S(C, F)` is left Bezout
(`P_67_left_R_83`), so by `WeakGlobalDimPrincipalFlat.weakGlobalDim_le_one_of_isBezout_of_pf` it
suffices that every principal left ideal `Sx` is flat, which holds as soon as

  **(PF)** `a x = 0 ⟹ ∃ c, a c = 0 ∧ c x = x`.

* If the symbol `ψ(x) ≠ 0`, FRED gives `x g x = x`; take `c = x g`.
* If `ψ(x) = 0`, the rows of `x` vanish from some `H` on.  Column-finiteness bounds the nonzero
  entries of the first `H` columns of `a` to rows `< M`, so `a` acts as an `F`-linear map
  `A : V^H → V^M` that is `F'`-linear up to finite rank (`C ⊆ T = S' + I`).  The **kernel lemma**
  `R_83.exists_kernel_idempotent` produces `c : V^H → V^H`, again `F'`-linear up to finite rank,
  with `A c = 0` and `c = id` on `ker A`.  Every column of `x` (as a map `V → V^H`) lands in
  `ker A`, because `a x = 0`.  The `H × H` matrix `(f₁ cₖᵢ f₁)` over `C` is the required `c`.

  Kernel lemma: with `A = s + i` (`s` `F'`-linear, `i` finite rank), `Y₀ = ker s ∩ G` (`G` the
  largest `F'`-subspace of `ker i`, of finite codimension since `[F' : F] < ∞`) is an
  `F'`-subspace inside `ker A`; for an `F'`-complement `Z₀` of `Y₀`, `W = ker A ∩ Z₀` is
  finite-dimensional (on `W`, `s = -i` has finite-dimensional image, and `W ∩ ker s ∩ G = 0`), and
  `c = p + r(1 - p)` works (`p` the projection onto `Y₀` along `Z₀`, `r` any projection onto `W`).

Weak dimension `≠ 0` because `S` is not von Neumann regular (not fully semiprime, `T_100058`).

**Global dimension.**  `S` is coherent on neither side (`P_87.lean`), so neither left nor right
semihereditary, hence `2 ≤ gl.dim` on both sides (`two_le_globalDimension_R_83`,
`two_le_globalDimension_R_83_op`).  The exact value is not decided in ZFC: `S` contains the
product `F × ∏_{k ≥ 1} F' × F` of countably many fields as a unital subring, so by Osofsky (1970)
both global dimensions are `≥ n + 1` when `2^ℵ₀ = ℵₙ`, while under CH (and `|F| ≤ ℵ₁`) the ring has
cardinality `ℵ₁` and its flat left/right ideals are `ℵ₁`-presented, so both are `≤ 3`.
-/

namespace R_83

open LinearMap

/-! ### The kernel lemma -/

section Kernel

variable {F F' U U' : Type*} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']
  [AddCommGroup U] [Module F' U] [Module F U] [IsScalarTower F F' U]
  [AddCommGroup U'] [Module F' U'] [Module F U'] [IsScalarTower F F' U']

/-- **Kernel lemma.**  An `F`-linear map `a` which is `F'`-linear up to finite rank admits an
idempotent-like `c`, again `F'`-linear up to finite rank, with `a c = 0` and `c = id` on `ker a`. -/
theorem exists_kernel_idempotent (a : U →ₗ[F] U') (s : U →ₗ[F'] U')
    (ha : (a - s.restrictScalars F).HasFiniteRange) :
    ∃ (c : U →ₗ[F] U) (p : U →ₗ[F'] U), (c - p.restrictScalars F).HasFiniteRange ∧
      a ∘ₗ c = 0 ∧ ∀ v, a v = 0 → c v = v := by
  classical
  set i := a - s.restrictScalars F with hi
  have hai : ∀ v, a v = s v + i v := fun v => by simp [hi]
  let b := Module.finBasis F F'
  let d := Module.finrank F F'
  let φ : Fin d → U →ₗ[F] U' := fun k => i ∘ₗ (LinearMap.lsmul F' U (b k)).restrictScalars F
  let Ψ : U →ₗ[F] (Fin d → U') := LinearMap.pi φ
  have hΨsum : Ψ = ∑ k, (LinearMap.single F (fun _ : Fin d => U') k) ∘ₗ φ k := by
    refine LinearMap.ext fun v => funext fun k => ?_
    simp [Ψ, LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
  have hΨ : Ψ.HasFiniteRange := by
    rw [hΨsum, ← mem_finiteRange_iff_hasFiniteRange]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [mem_finiteRange_iff_hasFiniteRange]
    exact (ha.comp_right _).comp_left _
  -- `ker Ψ` is the largest `F'`-subspace of `ker i`
  have hker : ∀ v, Ψ v = 0 → ∀ θ : F', i (θ • v) = 0 := by
    intro v hv θ
    have hk : ∀ k, i (b k • v) = 0 := fun k => congrFun hv k
    rw [← b.sum_repr θ, Finset.sum_smul]
    simp only [smul_assoc, map_sum, map_smul, hk, smul_zero, Finset.sum_const_zero]
  let Y0 : Submodule F' U :=
    { carrier := {v | s v = 0 ∧ ∀ θ : F', i (θ • v) = 0}
      add_mem' := fun {v w} hv hw => ⟨by rw [map_add, hv.1, hw.1, add_zero],
        fun θ => by rw [smul_add, map_add, hv.2, hw.2, add_zero]⟩
      zero_mem' := ⟨map_zero s, fun θ => by rw [smul_zero, map_zero]⟩
      smul_mem' := fun θ' v hv => ⟨by rw [map_smul, hv.1, smul_zero],
        fun θ => by rw [smul_smul, hv.2]⟩ }
  have hY0a : ∀ v ∈ Y0, a v = 0 := fun v hv => by
    rw [hai, hv.1, zero_add, ← one_smul F' v, hv.2 1]
  obtain ⟨Z0, hZ⟩ := Submodule.exists_isCompl Y0
  let p : U →ₗ[F'] U := Y0.projection Z0 hZ
  have hpY : ∀ v, p v ∈ Y0 := fun v => Submodule.projection_apply_mem hZ v
  have hpZ : ∀ v, v - p v ∈ Z0 := fun v => by
    rw [← Submodule.projection_eq_self_sub_projection hZ]
    exact Submodule.projection_apply_mem _ v
  let W : Submodule F U := LinearMap.ker a ⊓ Z0.restrictScalars F
  let μ : U →ₗ[F] U' × (Fin d → U') := (s.restrictScalars F).prod Ψ
  have hWfg : W.FG := by
    refine Submodule.fg_of_fg_map_of_fg_inf_ker μ ?_ ?_
    · refine Submodule.FG.of_le ((ha.fg_range).prod hΨ.fg_range) ?_
      rintro _ ⟨w, ⟨hwa, -⟩, rfl⟩
      refine ⟨?_, LinearMap.mem_range_self _ _⟩
      refine ⟨-w, ?_⟩
      have hwa' : a w = 0 := hwa
      change i (-w) = s w
      rw [map_neg, neg_eq_iff_eq_neg, ← sub_eq_zero]
      rw [hai] at hwa'
      rw [sub_neg_eq_add, add_comm]
      exact hwa'
    · have : W ⊓ LinearMap.ker μ = ⊥ := by
        refine eq_bot_iff.mpr fun w ⟨⟨_, hwZ⟩, hwμ⟩ => ?_
        have hμ : μ w = 0 := hwμ
        have hs : s w = 0 := congrArg Prod.fst hμ
        have hΨw : Ψ w = 0 := congrArg Prod.snd hμ
        have hwY : w ∈ Y0 := ⟨hs, hker w hΨw⟩
        have : w ∈ Y0 ⊓ Z0 := ⟨hwY, hwZ⟩
        rw [hZ.inf_eq_bot] at this
        exact this
      rw [this]
      exact Submodule.fg_bot
  have hWfin : FiniteDimensional F W := Module.Finite.iff_fg.mpr hWfg
  obtain ⟨Wc, hW⟩ := Submodule.exists_isCompl W
  let r : U →ₗ[F] U := W.projection Wc hW
  let c : U →ₗ[F] U := p.restrictScalars F + r ∘ₗ (LinearMap.id - p.restrictScalars F)
  refine ⟨c, p, ?_, ?_, ?_⟩
  · have hc : c - p.restrictScalars F = r ∘ₗ (LinearMap.id - p.restrictScalars F) := by
      simp [c]
    rw [hc, LinearMap.HasFiniteRange]
    refine Submodule.FG.of_le hWfg ?_
    rintro _ ⟨v, rfl⟩
    exact Submodule.projection_apply_mem hW _
  · refine LinearMap.ext fun v => ?_
    have h1 : a (p v) = 0 := hY0a _ (hpY v)
    have h2 : a (r (v - p v)) = 0 := (Submodule.projection_apply_mem hW _).1
    simp only [c, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.restrictScalars_apply, map_add, LinearMap.zero_apply]
    rw [h1, h2, add_zero]
  · intro v hv
    have hq : v - p v ∈ W := ⟨by
      change a (v - p v) = 0
      rw [map_sub, hv, show a (p v) = 0 from hY0a _ (hpY v), sub_zero], hpZ v⟩
    have hr : r (v - p v) = v - p v := Submodule.projection_apply_of_mem_left hW hq
    simp only [c, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.restrictScalars_apply]
    rw [hr, add_sub_cancel]

end Kernel

/-! ### Matrix bookkeeping -/

section Generic

open SterS R_83.SterSMU

variable {A : Type*} [Ring A]

theorem entry_muAt_mul (c : A) (k i : ℕ) (y : E A) (p q : ℕ) :
    entry (muAt c k i * y) p q = if p = k then c * entry y i q else 0 := by
  rw [entry_def, mul_apply_eq_comp, muAt_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem entry_mul_of_rowsVanish {H : ℕ} (a x : E A) (hx : RowsVanish H x) (m q : ℕ) :
    entry (a * x) m q = ∑ i : Fin H, entry a m i * entry x i q := by
  classical
  rw [entry_mul, Fin.sum_univ_eq_sum_range (fun i => entry a m i * entry x i q)]
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · rw [Finset.mem_range]
    by_contra h
    exact (Finsupp.mem_support_iff.mp hk) (hx _ k (not_lt.mp h))
  · have : entry x k q = 0 := Finsupp.notMem_support_iff.mp hk
    rw [this, mul_zero]

end Generic

/-! ### (PF) for `S(C, F)` -/

section PF

open SterS R_83.SterSMU R_83 R_83

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

theorem hasFiniteRange_endMatOp_sub {a b : ℕ} (Ta : Fin b → Fin a → C F F') :
    (endMatOp (fun m i => cEnd (Ta m i)) -
      (endMatOp (fun m i => gOf (Ta m i))).restrictScalars F).HasFiniteRange := by
  have h : endMatOp (fun m i => cEnd (Ta m i)) -
      (endMatOp (fun m i => gOf (Ta m i))).restrictScalars F =
      endMatOp (fun m i => cEnd (Ta m i) - incl (gOf (Ta m i))) := by
    refine LinearMap.ext fun v => funext fun m => ?_
    rw [LinearMap.sub_apply, Pi.sub_apply, LinearMap.restrictScalars_apply, endMatOp_apply,
      endMatOp_apply, endMatOp_apply, ← Finset.sum_sub_distrib]
    rfl
  rw [h]
  exact hasFiniteRange_endMatOp fun i j =>
    hasFiniteRange_iff_range.2 (Module.Finite.iff_fg.1 (isFinRank_cEnd_sub_gOf _))

/-- **(PF) when the rows of `x` vanish from `H` on.** -/
theorem pf_of_rowsVanish (x a : SC F F') {H : ℕ} (hx : RowsVanish H (x : E (C F F')))
    (hax : a * x = 0) : ∃ c : SC F F', a * c = 0 ∧ c * x = x := by
  classical
  obtain ⟨M, hM⟩ := DartLean.SterS.exists_entry_eq_zero_of_lt (a : E (C F F')) H
  let Ta : Fin M → Fin H → C F F' := fun m i => entry (a : E (C F F')) m i
  let Aop : (Fin H → V F') →ₗ[F] (Fin M → V F') := endMatOp fun m i => cEnd (Ta m i)
  let sOp : (Fin H → V F') →ₗ[F'] (Fin M → V F') := endMatOp fun m i => gOf (Ta m i)
  obtain ⟨c, p, hcp, hAc, hfix⟩ :=
    exists_kernel_idempotent Aop sOp (hasFiniteRange_endMatOp_sub Ta)
  let t : Fin H → Fin H → S F F' := fun k i =>
    LinearMap.proj k ∘ₗ c ∘ₗ LinearMap.single F (fun _ : Fin H => V F') i
  have ht : ∀ k i, t k i ∈ R_83.T F F' := fun k i => by
    refine ⟨LinearMap.proj k ∘ₗ p ∘ₗ LinearMap.single F' (fun _ : Fin H => V F') i,
      LinearMap.proj k ∘ₗ (c - p.restrictScalars F) ∘ₗ LinearMap.single F (fun _ : Fin H => V F') i,
      Module.Finite.iff_fg.mpr ((hcp.comp_right _).comp_left _), ?_⟩
    refine LinearMap.ext fun v => ?_
    simp [t, incl_apply]
  let cE : Fin H → Fin H → C F F' := fun k i => cornerOf ⟨t k i, ht k i⟩
  have hcE : ∀ k i v, cEnd (cE k i) v = DartLean.Ster2014.CornerRingClean.fS (F := F) (c (Pi.single i (DartLean.Ster2014.CornerRingClean.fS (F := F) v)) k) :=
    fun k i v => cEnd_cornerOf_apply _ v
  let cR : E (C F F') := ∑ k : Fin H, ∑ i : Fin H, muAt (cE k i) k i
  have hcR : cR ∈ sub (C F F') F :=
    Subring.sum_mem _ fun k _ => Subring.sum_mem _ fun i _ => R_83.SterSMU.muAt_mem_sub F _ _ _
  have hax' : (a : E (C F F')) * x = 0 := congrArg Subtype.val hax
  refine ⟨⟨cR, hcR⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · change (a : E (C F F')) * cR = 0
    refine ext_entry fun m q => ?_
    simp_rw [cR, Finset.mul_sum, entry_sum, entry_mul_muAt, entry_zero]
    by_cases hm : M ≤ m
    · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
      rw [hM m k hm k.isLt, zero_mul, ite_self]
    by_cases hq : q < H
    · let m0 : Fin M := ⟨m, by omega⟩
      let q0 : Fin H := ⟨q, hq⟩
      have hsum : ∀ k : Fin H, (∑ i : Fin H,
          if q = (i : ℕ) then entry (a : E (C F F')) m k * cE k i else 0) =
          Ta m0 k * cE k q0 := fun k => by
        rw [Finset.sum_eq_single q0]
        · rw [ite_eq_left rfl]
        · intro i _ hi
          rw [ite_eq_right fun h => hi (Fin.ext h.symm)]
        · intro h
          exact absurd (Finset.mem_univ q0) h
      rw [Finset.sum_congr rfl fun k _ => hsum k]
      apply R_83.cEnd_injective
      refine LinearMap.ext fun v => ?_
      have h0 := congrFun (LinearMap.congr_fun hAc (Pi.single q0 (DartLean.Ster2014.CornerRingClean.fS (F := F) v))) m0
      rw [LinearMap.comp_apply, endMatOp_apply, LinearMap.zero_apply, Pi.zero_apply] at h0
      rw [map_sum, cEnd_zero, LinearMap.zero_apply, LinearMap.sum_apply]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h0
      rw [cEnd_mul, mul_apply_eq_comp, hcE, cEnd_f1S_apply]
    · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
      exact ite_eq_right fun h => hq (by rw [h]; exact i.isLt)
  · change cR * (x : E (C F F')) = x
    refine ext_entry fun p' q => ?_
    simp_rw [cR, Finset.sum_mul, entry_sum, entry_muAt_mul]
    by_cases hp : p' < H
    · let k0 : Fin H := ⟨p', hp⟩
      have hsum : (∑ k : Fin H, ∑ i : Fin H,
          if p' = (k : ℕ) then cE k i * entry (x : E (C F F')) i q else 0) =
          ∑ i : Fin H, cE k0 i * entry (x : E (C F F')) i q := by
        rw [Finset.sum_eq_single k0]
        · exact Finset.sum_congr rfl fun i _ => ite_eq_left rfl
        · intro k _ hk
          exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hk (Fin.ext h.symm)
        · intro h
          exact absurd (Finset.mem_univ k0) h
      rw [hsum]
      apply R_83.cEnd_injective
      refine LinearMap.ext fun v => ?_
      let w : Fin H → V F' := fun i => cEnd (entry (x : E (C F F')) i q) v
      have hw : Aop w = 0 := funext fun m => by
        rw [endMatOp_apply, Pi.zero_apply]
        have h1 := entry_mul_of_rowsVanish (a : E (C F F')) x hx m q
        rw [hax', entry_zero] at h1
        have h2 := congrArg (fun z => cEnd z v) h1
        simp only [cEnd_zero, LinearMap.zero_apply, map_sum, LinearMap.sum_apply, cEnd_mul, mul_apply_eq_comp] at h2
        exact h2.symm
      have hcw := hfix w hw
      rw [map_sum, LinearMap.sum_apply]
      have hterm : ∀ i : Fin H, cEnd (cE k0 i * entry (x : E (C F F')) i q) v =
          DartLean.Ster2014.CornerRingClean.fS (F := F) (c (Pi.single i (w i)) k0) := fun i => by
        rw [cEnd_mul, mul_apply_eq_comp, hcE, f1S_cEnd_apply]
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← map_sum, ← Finset.sum_apply, ← map_sum,
        Finset.univ_sum_single, hcw]
      exact f1S_cEnd_apply _ _
    · refine Eq.trans (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ =>
        ite_eq_right fun h => hp (by rw [h]; exact k.isLt)) ?_
      exact (hx.entry (not_lt.mp hp) q).symm

/-- **(PF) for `S(C, F)`**: `a x = 0 ⟹ ∃ c, a c = 0 ∧ c x = x`. -/
theorem pf (x a : SC F F') (h : a * x = 0) : ∃ c : SC F F', a * c = 0 ∧ c * x = x := by
  by_cases hs : symbol (C F F') F x = 0
  · obtain ⟨H, hH⟩ := (symbol_eq_zero_iff x).mp hs
    exact pf_of_rowsVanish x a hH h
  · obtain ⟨g, hg⟩ :=
      R_83.exists_quasiInverse_of_symbol_ne_zero R_83.isVonNeumannRegular_C x hs
    exact ⟨x * g, by rw [← mul_assoc, h, zero_mul], hg⟩

end PF

end R_83

/-- **`2 ≤ l.gl.dim R_83`**: a left hereditary ring is left semihereditary, hence left coherent
(`T_58`, `T_60`), and `R_83` is not left coherent.  The exact value is not decided in ZFC. -/
theorem two_le_globalDimension_R_83 (prm : R_83.Param.{u}) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} (R_83 prm) :=
  two_le_of_not_le_one fun h =>
    not_P_87_left_R_83 prm (T_60 (T_58 ((globalDimension_le_one_iff _).mp h)))

/-- **`2 ≤ r.gl.dim R_83`**, as on the left, from `R_83` not being right coherent. -/
theorem two_le_globalDimension_R_83_op (prm : R_83.Param.{u}) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} (R_83 prm)ᵐᵒᵖ :=
  two_le_of_not_le_one fun h =>
    not_P_87_right_R_83 prm (T_60 (T_58 ((globalDimension_le_one_iff _).mp h)))

end DartLean
