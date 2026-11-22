module

public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Rings.R_80.Properties

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000080` is not right Ore (`PROP_000094`)

`s = [[u, m], [0, v]]` with `(u x)_{2i} = x_i`, `(u x)_{2i+1} = 0`, `m` copying the odd
coordinates of `y ∈ Y` into `X`, and `(v y)_j = y_{2j}`; and `a = w ⊗ x₀`, `w = ∑ⱼ e_{2j+1}`.

* `s` is a non-zero-divisor: it is injective, and its image contains every `(eⱼ, 0)` and every
  `(0, y)`, which by row-finiteness / finiteness of the `N`-block determine an element of `B`.
* For a non-zero-divisor `t`, `a t ≠ 0`, so some value of `a t` is `c • (w, 0)` with `c ≠ 0`; but
  the odd coordinates of the first component of anything in the image of `s` form a finitely
  supported vector.  So `a t ≠ s b` for all `b`: the right Ore condition fails for `(a, s)`.
-/

namespace R_80

variable {prm : R_80.Param.{u}}

/-- `m`: copy the odd coordinates of `y` into `X`. -/
noncomputable def mOdd (prm : R_80.Param.{u}) : Y_80 prm →ₗ[F_80 prm] X_80 prm where
  toFun y k := if k % 2 = 1 then y k else 0
  map_add' x y := by
    funext k
    by_cases h : k % 2 = 1 <;> simp [h]
  map_smul' c x := by
    funext k
    by_cases h : k % 2 = 1 <;> simp [h]

/-- The operator `s`. -/
noncomputable def sOreE (prm : R_80.Param.{u}) : E_80 prm :=
  (sX prm 0).prodMap (tY prm 0) +
    (LinearMap.inl (F_80 prm) (X_80 prm) (Y_80 prm)).comp
      ((mOdd prm).comp (LinearMap.snd (F_80 prm) (X_80 prm) (Y_80 prm)))

theorem sOreE_apply (x : X_80 prm) (y : Y_80 prm) :
    sOreE prm (x, y) = (sX prm 0 x + mOdd prm y, tY prm 0 y) := by
  simp [sOreE]

theorem sOreE_mem : sOreE prm ∈ sub prm := by
  refine Subring.add_mem _ ?_ ?_
  · refine prodMap_mem _ _ fun i => ⟨{i / 2}, fun u hu => ?_⟩
    have := hu (i / 2) (Finset.mem_singleton_self _)
    simp [sX, this]
  · exact ⟨fun _ => ⟨∅, fun u _ => by simp⟩, ∅, ∅, fun u _ => by simp, fun u i _ => by simp⟩

/-- `s` as an element of `R_80`. -/
noncomputable def sOre (prm : R_80.Param.{u}) : R_80 prm := ⟨sOreE prm, sOreE_mem⟩

/-- `w = ∑ⱼ e_{2j+1}`. -/
def wOdd (prm : R_80.Param.{u}) : X_80 prm := fun k => if k % 2 = 1 then 1 else 0

/-- The operator `a = w ⊗ x₀`. -/
noncomputable def aOreE (prm : R_80.Param.{u}) : E_80 prm :=
  (LinearMap.inl (F_80 prm) (X_80 prm) (Y_80 prm)).comp
    (((LinearMap.proj 0 : X_80 prm →ₗ[F_80 prm] F_80 prm).smulRight (wOdd prm)).comp
      (LinearMap.fst (F_80 prm) (X_80 prm) (Y_80 prm)))

theorem aOreE_apply (x : X_80 prm) (y : Y_80 prm) :
    aOreE prm (x, y) = (x 0 • wOdd prm, 0) := by
  simp [aOreE]

theorem aOreE_mem : aOreE prm ∈ sub prm := by
  classical
  refine ⟨fun i => ⟨{0}, fun u hu => ?_⟩, ∅, ∅, fun u _ => ?_, fun u i _ => ?_⟩
  · rw [aOreE_apply, hu 0 (Finset.mem_singleton_self 0)]
    simp
  · rw [aOreE_apply]
  · rw [aOreE_apply]; rfl

/-- `a` as an element of `R_80`. -/
noncomputable def aOre (prm : R_80.Param.{u}) : R_80 prm := ⟨aOreE prm, aOreE_mem⟩

theorem aOre_ne_zero : aOre prm ≠ 0 := by
  intro h
  have := congrArg (fun g : R_80 prm => (g.val ((Pi.single 0 1 : X_80 prm), 0)).1 1) h
  simp [aOre, aOreE_apply, wOdd] at this

/-! ### `s` is a non-zero-divisor -/

theorem sOreE_injective (x : X_80 prm) (y : Y_80 prm) (h : sOreE prm (x, y) = 0) :
    ((x, y) : Z_80 prm) = 0 := by
  rw [sOreE_apply] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  refine Prod.ext (funext fun i => ?_) (Finsupp.ext fun k => ?_)
  · have := congrFun h1 (2 * i)
    simpa [sX, mOdd, Nat.mul_mod_right, Nat.mul_div_cancel_left] using this
  · rcases Nat.even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have := congrArg (fun z : Y_80 prm => z i) h2
      simpa [tY, ← two_mul] using this
    · have := congrFun h1 (2 * i + 1)
      have hm : (2 * i + 1) % 2 = 1 := by omega
      have hm' : ¬ (2 * i + 1) % 2 = 0 := by omega
      simpa [sX, mOdd, hm, hm'] using this

theorem sOreE_inl_single (i : ℕ) :
    sOreE prm ((Pi.single i 1 : X_80 prm), 0) = ((Pi.single (2 * i) 1 : X_80 prm), 0) := by
  rw [sOreE_apply]
  refine Prod.ext (funext fun k => ?_) ?_
  · simp only [map_zero, Pi.add_apply, Pi.zero_apply, add_zero, sX, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.single_apply]
    by_cases hk : k % 2 = 0
    · have : (k / 2 = i) ↔ (k = 2 * i) := by omega
      simp [hk, this]
    · have : k ≠ 2 * i := by omega
      simp [hk, this]
  · simp

theorem sOreE_inr_single_odd (i : ℕ) :
    sOreE prm (0, (Finsupp.single (2 * i + 1) 1 : Y_80 prm))
      = ((Pi.single (2 * i + 1) 1 : X_80 prm), 0) := by
  rw [sOreE_apply]
  refine Prod.ext (funext fun k => ?_) (Finsupp.ext fun j => ?_)
  · simp only [map_zero, zero_add, mOdd, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_apply, Finsupp.single_apply]
    by_cases hk : k % 2 = 1
    · simp [hk, eq_comm]
    · have : k ≠ 2 * i + 1 := by omega
      simp [hk, this]
  · simp [tY]

theorem sOreE_inr_even (y : Y_80 prm) :
    sOreE prm (0, Finsupp.mapDomain (fun i => 2 * i + 0) y) = (0, y) := by
  rw [sOreE_apply]
  refine Prod.ext (funext fun k => ?_) ?_
  · simp only [map_zero, Pi.zero_apply, zero_add, mOdd, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hk
    · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
      rintro ⟨a, ha⟩
      simp only at ha
      omega
    · rfl
  · ext i
    simp only [tY, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]
    exact Finsupp.mapDomain_apply_of_injective (inj_two_mul_add 0) y i

/-- An element of `B` killing the image of `s` is `0`. -/
theorem eq_zero_of_mul_sOre {b : R_80 prm} (h : b * sOre prm = 0) : b = 0 := by
  have hb : ∀ z, b.val (sOreE prm z) = 0 := fun z =>
    congrArg (fun g : R_80 prm => g.val z) h
  have hX : ∀ j, b.val ((Pi.single j 1 : X_80 prm), 0) = 0 := by
    intro j
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [← two_mul, ← sOreE_inl_single]; exact hb _
    · rw [← sOreE_inr_single_odd]; exact hb _
  have hY : ∀ y : Y_80 prm, b.val (0, y) = 0 := fun y => by
    rw [← sOreE_inr_even]; exact hb _
  obtain ⟨hR, S, T, hS, -⟩ := b.property
  refine Subtype.ext (LinearMap.ext fun ⟨x, y⟩ => ?_)
  rw [apply_add_split prm, hY, add_zero]
  refine Prod.ext (funext fun i => ?_) (Finsupp.ext fun i => ?_)
  · obtain ⟨Si, hSi⟩ := hR i
    rw [apply_fst_eq_sum_of_rowFinite prm hSi]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [entryU, hX j]
  · rw [apply_snd_eq_sum_of_finEntries prm hS]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [entryN, hX j]

theorem sOre_mem_nonZeroDivisors : sOre prm ∈ nonZeroDivisors (R_80 prm) := by
  refine mem_nonZeroDivisors_iff.mpr ⟨fun b hb => ?_, fun b hb => eq_zero_of_mul_sOre hb⟩
  refine Subtype.ext (LinearMap.ext fun z => ?_)
  have h0 : sOreE prm (b.val z) = 0 := congrArg (fun g : R_80 prm => g.val z) hb
  exact sOreE_injective (b.val z).1 (b.val z).2 h0

end R_80

open MulOpposite in
/-- **`RING_000080` is not right Ore** (`PROP_000094`). -/
@[dart_ring_property]
theorem not_P_94_right_R_80 (prm : R_80.Param.{u}) : ¬ P_94.right (R_80 prm) := by
  intro h
  obtain ⟨-, hore⟩ := OreLocalization.nonempty_oreSet_iff.mp h
  have hs : op (R_80.sOre prm) ∈ nonZeroDivisors (R_80 prm)ᵐᵒᵖ := by
    have hs := R_80.sOre_mem_nonZeroDivisors (prm := prm)
    refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := congrArg unop hx
      simp only [unop_mul, unop_op, unop_zero] at this
      exact unop_injective ((mem_nonZeroDivisors_iff.mp hs).2 _ this)
    · have := congrArg unop hx
      simp only [unop_mul, unop_op, unop_zero] at this
      exact unop_injective ((mem_nonZeroDivisors_iff.mp hs).1 _ this)
  obtain ⟨r', s', heq⟩ := hore (op (R_80.aOre prm)) ⟨_, hs⟩
  have heq' := congrArg unop heq
  simp only [unop_mul, unop_op] at heq'
  obtain ⟨t, ht⟩ : ∃ t, unop (s' : (R_80 prm)ᵐᵒᵖ) = t := ⟨_, rfl⟩
  have hs't : (s' : (R_80 prm)ᵐᵒᵖ) = op t := by rw [← ht, op_unop]
  rw [ht] at heq'
  have htr : ∀ x : R_80 prm, x * t = 0 → x = 0 := fun x hx => by
    have := (mem_nonZeroDivisors_iff.mp s'.property).1 (op x) (by rw [hs't, ← op_mul, hx, op_zero])
    exact op_injective this
  have hat : R_80.aOre prm * t ≠ 0 := fun h0 => R_80.aOre_ne_zero (htr _ h0)
  obtain ⟨z, hz⟩ : ∃ z, (R_80.aOre prm * t).val z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hat (Subtype.ext (LinearMap.ext hcon))
  have hval : (R_80.aOre prm * t).val z = ((t.val z).1 0 • R_80.wOdd prm, 0) := by
    change R_80.aOreE prm (t.val z) = _
    obtain ⟨x, y⟩ := t.val z
    exact R_80.aOreE_apply x y
  have hc : (t.val z).1 0 ≠ 0 := fun hc0 => hz (by rw [hval, hc0, zero_smul]; rfl)
  have heqz := congrArg (fun g : R_80 prm => g.val z) heq'
  rw [hval] at heqz
  change _ = R_80.sOreE prm ((unop r').val z) at heqz
  rw [R_80.sOreE_apply] at heqz
  have hfst := congrArg Prod.fst heqz
  have hy : ∀ j : ℕ, 2 * j + 1 ∈ ((((unop r').val z).2).support : Set ℕ) := by
    intro j
    have := congrFun hfst (2 * j + 1)
    have hm : (2 * j + 1) % 2 = 1 := by omega
    simp [R_80.wOdd, R_80.sX, R_80.mOdd, hm] at this
    simpa [Finsupp.mem_support_iff, ← this] using hc
  exact Set.infinite_of_injective_forall_mem (fun a b hab => by simpa using hab) hy
    (((unop r').val z).2).support.finite_toSet

end DartLean
