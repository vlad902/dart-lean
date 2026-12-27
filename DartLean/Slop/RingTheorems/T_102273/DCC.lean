module

public import DartLean.Slop.RingTheorems.T_102273.Duals
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! # Descending chains above a nonzero element in a hereditary Ore domain

Part of the formalization of `T_102273`, in the A-form of `Duals.lean`: `A` is a **right
hereditary left Ore domain** (`P_70.right A`, i.e. `A = Rᵐᵒᵖ` for a left hereditary right Ore
domain `R`).

* `stabilizes_of_antitone`: a descending chain `P₀ ⊇ P₁ ⊇ ⋯` of finitely generated left ideals all
  containing a fixed `a ≠ 0` stabilizes. The duals `D_i = dual P_i` ascend, and the right ideals
  `L_i = ι⁻¹(a · D_i)` ascend to a right ideal `L`, which is projective. Every functional on `L`
  restricts on each `L_i` to `a q ↦ p q` for a fixed `p ∈ A` (computed from a dual basis of
  `P_i`), so it vanishes as soon as it vanishes at `a ∈ L`. Hence the finitely many coordinates
  of `a` in a dual basis of `L` generate `L`, the `L_i` and so the `D_i` stabilize, and
  reflexivity (`mem_of_forall_dual`) recovers the `P_i`.
* `wellFoundedLT_principal_quotient`: for a nonzero two-sided ideal `H`, the quotient `A ⧸ H` has
  DCC on principal left ideals (lift the chain and adjoin a fixed `0 ≠ a ∈ H`). This is the Bass
  criterion input for perfectness: H. Bass, *Finitistic dimension and a homological generalization
  of semi-primary rings*, Trans. AMS 95 (1960), 466–488, Theorem P, condition (6) (DCC on
  principal one-sided ideals).

The duality argument uses Small's theorem (`P_71_left_of`; L. W. Small, *Semihereditary rings*,
Bull. AMS 73 (1967), 656–658, Theorem 3) to make the `P_i` projective.
-/

@[expose] public section

universe u

namespace DartLean.HeredOre

open MulOpposite

variable {A : Type u} [Ring A] [IsDomain A] [OreLocalization.OreSet (nonZeroDivisors A)]

/-- The ascending union `L = ⋃ᵢ ι⁻¹(a · dual (P i))`, a right ideal of `A`. -/
private def unionIdeal {a : A} (P : ℕ → Ideal A) (hP : Antitone P) : Ideal Aᵐᵒᵖ where
  carrier := {x | ∃ i, ∃ q ∈ dual (P i), ι x.unop = ι a * q}
  zero_mem' := ⟨0, 0, zero_mem_dual _, by simp⟩
  add_mem' := by
    rintro x y ⟨i, q, hq, hx⟩ ⟨j, q', hq', hy⟩
    refine ⟨max i j, q + q', add_mem_dual (dual_anti (hP (le_max_left i j)) hq)
      (dual_anti (hP (le_max_right i j)) hq'), ?_⟩
    rw [unop_add, map_add, hx, hy, mul_add]
  smul_mem' := by
    rintro c x ⟨i, q, hq, hx⟩
    refine ⟨i, q * ι c.unop, mul_mem_dual hq _, ?_⟩
    rw [smul_eq_mul, unop_mul, map_mul, hx, mul_assoc]

/-- On each level, a functional on `L` is `a q ↦ p q` for a fixed `p ∈ A`. -/
private theorem exists_functional_eq (h71 : P_71.left A) {a : A} (ha : a ≠ 0) (P : ℕ → Ideal A)
    (hP : Antitone P) (hfg : ∀ i, (P i).FG) (haP : ∀ i, a ∈ P i) (i : ℕ)
    (f : unionIdeal (a := a) P hP →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) :
    ∃ p' : A, ∀ z : unionIdeal (a := a) P hP, ∀ q ∈ dual (P i),
      ι (z : Aᵐᵒᵖ).unop = ι a * q → ι (f z).unop = ι p' * q := by
  have hPi : P i ≠ ⊥ := fun h => ha (by simpa [h] using haP i)
  obtain ⟨n, p, qk, hp, hqk, hpq⟩ := exists_dualBasis h71 (hfg i) hPi
  choose c hc using fun k => hqk k a (haP i)
  let C : Fin n → unionIdeal (a := a) P hP := fun k => ⟨op (c k), i, qk k, hqk k, hc k⟩
  refine ⟨∑ k, (f (C k)).unop * p k, fun z q hq hz => ?_⟩
  choose d hd using fun k => hq (p k) (hp k)
  have hzsum : z = ∑ k, op (d k) • C k := by
    refine Subtype.ext (unop_injective (ι_injective ?_))
    rw [hz, Submodule.coe_sum, Finset.unop_sum, map_sum, ← mul_one (ι a), ← hpq,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ι a * (qk k * ι (p k)) * q = ι (c k * d k)
    rw [map_mul, hc, hd]
    simp only [mul_assoc]
  rw [hzsum, map_sum, Finset.unop_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [f.map_smul, smul_eq_mul, unop_mul, unop_op, map_mul, map_mul, hd, mul_assoc]

/-- **DCC above a fixed nonzero element.** -/
theorem stabilizes_of_antitone (h70 : P_70.right A) {a : A} (ha : a ≠ 0) (P : ℕ → Ideal A)
    (hP : Antitone P) (hfg : ∀ i, (P i).FG) (haP : ∀ i, a ∈ P i) :
    ∃ n, ∀ m, n ≤ m → P m = P n := by
  classical
  have h71 : P_71.left A := P_71_left_of h70 ⟨inferInstance, ⟨inferInstance⟩⟩
  set L := unionIdeal (a := a) P hP
  have : Module.Projective Aᵐᵒᵖ L := h70 L
  obtain ⟨s, hs⟩ := Module.projective_def.mp this
  have hmemL : ∀ i, ∀ q ∈ dual (P i), ∀ z : A, ι z = ι a * q → op z ∈ L :=
    fun i q hq z hz => ⟨i, q, hq, hz⟩
  let x₀ : L := ⟨op a, hmemL 0 1 (one_mem_dual _) a (by simp)⟩
  -- a coordinate functional vanishing at `a` vanishes everywhere
  have hkey : ∀ j y : L, s x₀ j = 0 → s y j = 0 := by
    intro j y hj
    obtain ⟨i, q, hq, hy⟩ := y.property
    obtain ⟨p', hp'⟩ := exists_functional_eq h71 ha P hP hfg haP i (FunLike.evalLinearMap Aᵐᵒᵖ (L →₀ Aᵐᵒᵖ) j ∘ₗ s)
    have h0 := hp' x₀ 1 (one_mem_dual _) (by simp [x₀])
    simp only [LinearMap.coe_comp, Function.comp_apply, FunLike.evalLinearMap_apply, hj, unop_zero,
      map_zero, mul_one] at h0
    have h1 := hp' y q hq hy
    simp only [LinearMap.coe_comp, Function.comp_apply, FunLike.evalLinearMap_apply, ← h0,
      zero_mul, ι_eq_zero, unop_eq_zero_iff] at h1
    exact h1
  set F := (s x₀).support
  have hlev : ∀ j : L, ∃ i, ∃ q ∈ dual (P i), ι (j : Aᵐᵒᵖ).unop = ι a * q := fun j => j.property
  choose lev qj hqj hj using hlev
  refine ⟨F.sup lev, fun m hm => ?_⟩
  set n := F.sup lev
  -- the levels `L_n` and `L_m` agree
  have hD : dual (P m) ⊆ dual (P n) := by
    intro q hq
    obtain ⟨z, hz⟩ := hq a (haP m)
    let y : L := ⟨op z, hmemL m q hq z hz⟩
    have hy : y = ∑ j ∈ F, s y j • j := by
      conv_lhs => rw [← hs y]
      rw [Finsupp.linearCombination_apply]
      refine Finsupp.sum_of_support_subset _ (fun j hj => ?_) _ (fun _ _ => zero_smul _ _)
      by_contra hjF
      exact (Finsupp.mem_support_iff.mp hj) (hkey j y (Finsupp.notMem_support_iff.mp hjF))
    -- every element of `span F` lies in level `n`
    have hn : ∀ j ∈ F, qj j ∈ dual (P n) := fun j hj =>
      dual_anti (hP (Finset.le_sup (f := lev) hj)) (hqj j)
    let w : Q A := ∑ j ∈ F, qj j * ι (s y j).unop
    have hw : w ∈ dual (P n) := by
      refine Finset.sum_induction _ (· ∈ dual (P n)) (fun _ _ => add_mem_dual)
        (zero_mem_dual _) fun j hj => mul_mem_dual (hn j hj) _
    have hzw : ι z = ι a * w := by
      have := congrArg (fun t : L => ι (t : Aᵐᵒᵖ).unop) hy
      simp only [y, unop_op] at this
      rw [this, Submodule.coe_sum, Finset.unop_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul, smul_eq_mul, unop_mul, map_mul, hj, mul_assoc]
    have : q = w := mul_left_cancel₀ (ι_ne_zero ha) (hz.symm.trans hzw)
    exact this ▸ hw
  have hPn : P n ≠ ⊥ := fun h => ha (by simpa [h] using haP n)
  have hPm : P m ≠ ⊥ := fun h => ha (by simpa [h] using haP m)
  refine le_antisymm (hP hm) fun x hx => mem_of_forall_dual h71 (hfg m) hPm fun q hq => ?_
  exact hD hq x hx

/-- **DCC on principal left ideals** of a quotient by a nonzero two-sided ideal (the input to
Bass's Theorem P). -/
theorem wellFoundedLT_principal_quotient (h70 : P_70.right A) (H : Ideal A) [H.IsTwoSided]
    (hH : H ≠ ⊥) : WellFoundedLT {I : Ideal (A ⧸ H) // I.IsPrincipal} := by
  obtain ⟨a, haH, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH
  suffices h : WellFounded ((· < ·) : {I : Ideal (A ⧸ H) // I.IsPrincipal} → _ → Prop) from h
  refine RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun f => ?_⟩
  have hlt : ∀ n, f (n + 1) < f n := fun n => f.map_rel_iff.mpr n.lt_succ_self
  choose b hb using fun n => (f n).property.principal
  -- `b (n+1) = c n * b n`
  have hc : ∀ n, ∃ c, c * b n = b (n + 1) := fun n => by
    have : b (n + 1) ∈ (f n : Ideal (A ⧸ H)) := (hlt n).le (by
      rw [hb (n + 1)]; exact Submodule.mem_span_singleton_self _)
    rw [hb n] at this
    exact Ideal.mem_span_singleton'.mp this
  choose c hc using hc
  choose lift hlift using Ideal.Quotient.mk_surjective (I := H)
  obtain ⟨x, hx0, hxs⟩ : ∃ x : ℕ → A, x 0 = lift (b 0) ∧ ∀ n, x (n + 1) = lift (c n) * x n :=
    ⟨fun n => Nat.rec (lift (b 0)) (fun n xn => lift (c n) * xn) n, rfl, fun _ => rfl⟩
  have hx : ∀ n, Ideal.Quotient.mk H (x n) = b n := by
    intro n
    induction n with
    | zero => rw [hx0, hlift]
    | succ n ih => rw [hxs, map_mul, ih, hlift, hc]
  let P : ℕ → Ideal A := fun n => Ideal.span {x n, a}
  have hP : Antitone P := antitone_nat_of_succ_le fun n => Ideal.span_le.mpr (by
    rintro y (rfl | rfl)
    · rw [hxs]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  obtain ⟨N, hN⟩ := stabilizes_of_antitone h70 ha P hP
    (fun n => Submodule.fg_span ((Set.finite_singleton a).insert (x n)))
    (fun n => Ideal.subset_span (by simp))
  have hmem : x N ∈ P (N + 1) := by
    rw [hN (N + 1) N.le_succ]; exact Ideal.subset_span (by simp)
  obtain ⟨r, t, hrt⟩ := Ideal.mem_span_pair.mp hmem
  have hbN : b N = Ideal.Quotient.mk H r * b (N + 1) := by
    rw [← hx N, ← hx (N + 1), ← hrt, map_add, map_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr haH, mul_zero, add_zero]
  refine (hlt N).not_ge fun y hy => ?_
  rw [hb N] at hy
  rw [hb (N + 1)]
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  rw [hbN, ← mul_assoc]
  exact Ideal.mul_mem_left _ _ (Submodule.mem_span_singleton_self _)

end DartLean.HeredOre
