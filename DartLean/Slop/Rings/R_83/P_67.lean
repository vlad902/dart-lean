module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Rings.R_83.Fred
public import DartLean.Slop.Rings.R_83.TopRow

@[expose] public section

namespace DartLean

universe u v

/-! # `RING_000083` is left Bezout but not right Bezout

* **Left Bezout.**  For `a, b ∈ S = S(C, F)`: if `ψ(a) = 0` the rows of `a` vanish from some `k`
  on; otherwise, with `g = toepS ψ(a)⁻¹`, `y = b - b g a` has `ψ(y) = 0` and `Sa + Sb = Sa + Sy`.
  In both cases the pair is `x, y` with the rows of `y` vanishing from `k` on, and
  `Sx + Sy = S(σᵏ x + y)`: `P_k (σᵏ x + y) = y` and `τᵏ (1 - P_k)(σᵏ x + y) = x`.  (No FRED.)
* **Not right Bezout.**  `e = 1 - E₀₀`, `x = row₀(g₀, g₁, …)` with orthogonal nonzero idempotents
  `gₖ = πC k` of `C`.  If `eS + xS = dS` then `ψ(d) ≠ 0` (as `ψ(e) = 1`), so by FRED `d g d = d`
  and `p = d g` is an idempotent generator.  `e` kills row `0`, so `q = p₀₀` lies in
  `g₀C + ⋯ + g_mC`; `x = p x` gives `g_K = q g_K`, and for `K > m`, `g_K q = 0` forces `g_K = 0`.
-/

namespace R_83

open SterS

section Generic

variable {A : Type u} [Ring A] {F : Type v} [Field F] [Algebra F A]

theorem pair_ring {R : Type*} [Ring R] {P s t x y : R} (h1 : P * s = 0) (h2 : (1 - P) * y = 0)
    (h3 : t * s = 1) : P * (s * x + y) = y ∧ t * (1 - P) * (s * x + y) = x := by
  constructor
  · linear_combination (norm := noncomm_ring) h1 * x - h2
  · linear_combination (norm := noncomm_ring) h3 * x - t * h1 * x + t * h2

theorem block_mul_shiftUp_pow (k : ℕ) :
    (SterS.block k (1 : Matrix (Fin k) (Fin k) A)) * (shiftUp : E A) ^ k = 0 := by
  refine ext_of_single fun j c => ?_
  rw [mul_apply_eq_comp, R_83.shiftUp_pow_single, R_83.block_one_single,
    ite_eq_right (by omega), LinearMap.zero_apply]

/-- **The stacking lemma**: if the rows of `y` vanish from `k` on, `Sx + Sy = S(σᵏ x + y)`. -/
theorem span_pair_eq {x y : ↥(sub A F)} {k : ℕ} (hy : RowsVanish k (y : E A)) :
    Ideal.span {x, y} = Ideal.span {uShift F ^ k * x + y} := by
  let P : ↥(sub A F) := ⟨block k 1, R_83.mem_sub_of_finEntries F (finEntries_block 1)⟩
  have hcoe : ((uShift F ^ k : ↥(sub A F)) : E A) = (shiftUp : E A) ^ k := by
    rw [SubmonoidClass.coe_pow]; rfl
  have h1 : P * uShift F ^ k = 0 := Subtype.ext (by
    change (block k 1 : E A) * ((uShift F ^ k : ↥(sub A F)) : E A) = 0
    rw [hcoe]; exact block_mul_shiftUp_pow k)
  have h2 : (1 - P) * y = 0 := Subtype.ext (R_83.one_sub_block_mul_of_rowsVanish hy)
  have h3 : vShift F ^ k * uShift F ^ k = (1 : ↥(sub A F)) :=
    pow_mul_pow_eq_one k (vShift_mul_uShift F)
  obtain ⟨hP, hQ⟩ := pair_ring (x := x) h1 h2 h3
  set d := uShift F ^ k * x + y with hd
  have hdm : d ∈ (Ideal.span {d} : Ideal ↥(sub A F)) := Ideal.subset_span rfl
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro z (rfl | rfl)
    · have := Ideal.mul_mem_left _ (vShift F ^ k * (1 - P)) hdm
      rwa [hQ] at this
    · have := Ideal.mul_mem_left _ P hdm
      rwa [hP] at this
  · rintro z rfl
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.subset_span (by simp))

/-- **Every two-generated left ideal of `S(A, F)` is principal.** -/
theorem span_pair_isPrincipal [Nontrivial A] (a b : ↥(sub A F)) :
    (Ideal.span {a, b} : Ideal ↥(sub A F)).IsPrincipal := by
  by_cases ha : symbol A F a = 0
  · obtain ⟨k, hk⟩ := (symbol_eq_zero_iff a).1 ha
    rw [Set.pair_comm, span_pair_eq hk]
    exact ⟨⟨_, rfl⟩⟩
  · set g : ↥(sub A F) := toepS (symbol A F a)⁻¹ with hg
    set y := b - b * g * a with hy
    have hsy : symbol A F y = 0 := by
      rw [hy, map_sub, map_mul, map_mul, hg, symbol_toepS, mul_assoc, inv_mul_cancel₀ ha,
        mul_one, sub_self]
    obtain ⟨k, hk⟩ := (symbol_eq_zero_iff y).1 hsy
    have heq : (Ideal.span {a, b} : Ideal ↥(sub A F)) = Ideal.span {a, y} := by
      refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro z (rfl | rfl)
        · exact Ideal.subset_span (by simp)
        · have : z = y + (z * g) * a := by rw [hy]; abel
          rw [this]
          exact Ideal.add_mem _ (Ideal.subset_span (by simp))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · rintro z (rfl | rfl)
        · exact Ideal.subset_span (by simp)
        · exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    rw [heq, span_pair_eq hk]
    exact ⟨⟨_, rfl⟩⟩

theorem isBezout [Nontrivial A] : IsBezout ↥(sub A F) := by
  constructor
  apply Submodule.fg_induction
  · exact fun _ => ⟨⟨_, rfl⟩⟩
  · rintro _ _ _ _ ⟨⟨x, rfl⟩⟩ ⟨⟨y, rfl⟩⟩
    rw [← Submodule.span_insert]
    exact span_pair_isPrincipal x y

end Generic

end R_83

/-- **`RING_000083` is left Bezout** (`PROP_000067`, left side). -/
@[dart_ring_property]
theorem P_67_left_R_83 (prm : R_83.Param.{u}) : P_67.left (R_83 prm) :=
  R_83.isBezout (A := R_83.C (F_83 prm) (F'_83 prm)) (F := F_83 prm)

open SterS R_83 in
/-- **`RING_000083` is not right Bezout** (`PROP_000067`, right side). -/
@[dart_ring_property]
theorem not_P_67_right_R_83 (prm : R_83.Param.{u}) : ¬ P_67.right (R_83 prm) := by
  intro h
  let g : ℕ → R_83.C (F_83 prm) (F'_83 prm) := fun k => πC (F_83 prm) (F'_83 prm) k
  let x : R_83 prm := ⟨DartLean.SterS.rowMat' g, R_83.topRow'_mem_sub (F_83 prm) g⟩
  let E00 : R_83 prm := ⟨muAt 1 0 0, muAt_mem_sub (F_83 prm) 1 0 0⟩
  let e : R_83 prm := 1 - E00
  have : IsBezout (R_83 prm)ᵐᵒᵖ := h
  obtain ⟨d', hd'⟩ := IsBezout.isPrincipal_of_FG
    (Ideal.span {MulOpposite.op e, MulOpposite.op x} : Ideal (R_83 prm)ᵐᵒᵖ)
    (Submodule.fg_span (Set.toFinite _))
  have hmem : ∀ z : (R_83 prm)ᵐᵒᵖ, z ∈ (Ideal.span {MulOpposite.op e, MulOpposite.op x} :
      Ideal (R_83 prm)ᵐᵒᵖ) → ∃ r : R_83 prm, z.unop = d'.unop * r := by
    intro z hz
    rw [hd'] at hz
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨r.unop, by rw [← hr]; rfl⟩
  obtain ⟨r1, hr1⟩ := hmem (MulOpposite.op e) (Ideal.subset_span (Set.mem_insert _ _))
  obtain ⟨r2, hr2⟩ := hmem (MulOpposite.op x) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hd : d' ∈ (Ideal.span {MulOpposite.op e, MulOpposite.op x} : Ideal (R_83 prm)ᵐᵒᵖ) := by
    rw [hd']; exact Submodule.mem_span_singleton_self _
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp hd
  set d := d'.unop with hddef
  have hdeq : d = e * α.unop + x * β.unop := by
    rw [hddef, ← hαβ]; rfl
  change e = d * r1 at hr1
  change x = d * r2 at hr2
  -- `ψ(e) = 1`, hence `ψ(d) ≠ 0`
  have hE00 : SterS.symbol _ _ E00 = 0 :=
    (symbol_eq_zero_iff E00).2 ⟨1, R_83.SterSMU.rowsVanish_muAt 1 0 0⟩
  have hsd : SterS.symbol _ _ d ≠ 0 := by
    intro h0
    have := congrArg (SterS.symbol _ _) hr1
    rw [map_mul, h0, zero_mul, map_sub, map_one, hE00, sub_zero] at this
    exact one_ne_zero this
  obtain ⟨g0, hg0⟩ := R_83.exists_quasiInverse prm d hsd
  set p := d * g0 with hp
  have hpx : x = p * x := by
    nth_rewrite 1 [hr2]
    rw [hr2, ← mul_assoc, hg0]
  -- row `0` of `e w` vanishes
  have he0 : ∀ w : R_83 prm, entry (e * w).val 0 0 = 0 := by
    intro w
    change entry ((1 - muAt 1 0 0) * w.val) 0 0 = 0
    rw [R_83.one_sub_mul_eq (R := E (R_83.C (F_83 prm) (F'_83 prm))), entry_sub]
    change entry w.val 0 0 - (muAt 1 0 0 : E _) (w.val (SterS.e 0)) 0 = 0
    rw [muAt_apply, Finsupp.single_eq_same, one_mul]
    exact sub_self _
  have hq : entry p.val 0 0 = entry (x * (β.unop * g0)).val 0 0 := by
    rw [hp, hdeq, add_mul, mul_assoc, mul_assoc]
    change entry ((e * (α.unop * g0)).val + (x * (β.unop * g0)).val) 0 0 = _
    rw [entry_add, he0, zero_add]
  set w := (β.unop * g0).val with hw
  set T := (w (SterS.e 0)).support with hT
  set K := T.sup id + 1 with hK
  have hKT : K ∉ T := fun hm => by
    have : K ≤ T.sup id := Finset.le_sup (f := id) hm
    omega
  have hq' : entry p.val 0 0 = ∑ k ∈ T, g k * entry w k 0 := by
    rw [hq]; exact entry_topRow'_mul_zero g w 0
  have hKq : g K * entry p.val 0 0 = 0 := by
    rw [hq', Finset.mul_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hne : K ≠ k := fun h => hKT (h ▸ hk)
    rw [← mul_assoc]
    change πC _ _ K * πC _ _ k * _ = 0
    rw [πC_orth hne, zero_mul]
  have hgK : g K = entry p.val 0 0 * g K := by
    have := congrArg (fun z : R_83 prm => entry z.val 0 K) hpx
    change entry (DartLean.SterS.rowMat' g) 0 K = entry (p.val * DartLean.SterS.rowMat' g) 0 K at this
    rwa [entry_mul_topRow', DartLean.SterS.entry_rowMat', ite_eq_left rfl] at this
  have hz : g K = 0 := by
    calc g K = g K * g K := (πC_idem K).symm
      _ = g K * entry p.val 0 0 * g K := by rw [mul_assoc, ← hgK]
      _ = 0 := by rw [hKq, zero_mul]
  exact πC_ne_zero K hz

end DartLean
