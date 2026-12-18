module

public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.Completion.LinearCompact
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

universe u

namespace DartLean

open MulOpposite

/-! # `T_101971` — right linearly compact ∧ left dual ⟹ left finite uniform dimension

**Statement.**  *"ring is linearly compact on the right AND ring is dual on the left ===> ring
has finite uniform dimension on the left"* (`T_101971/LOG.yaml`, side codes `3:170, 2:91 ⟹ 2:85`).

**Proof.**  The key point is the closure statement (`eventually_mul_rightAnnihilator_eq_zero`):
in a right linearly compact ring, for every sequence `(aᵢ)` one has
`aᵢ · r({aⱼ : j ≠ i}) = 0` for all but finitely many `i`.  Suppose otherwise; choose for each bad
index `i` an `xᵢ ∈ r({aⱼ : j ≠ i})` with `aᵢ xᵢ ≠ 0`.  In the opposite ring (where right ideals of
`R` are left ideals) impose the congruences

* `z ∈ span {op xᵢ}` (i.e. `x ∈ Σ xᵢ R`), and
* `z - op xᵢ ∈ l({op aᵢ})` (i.e. `aᵢ (x - xᵢ) = 0`).

Any finite subsystem is solved by `z = ∑ op xᵢ` over a finite set of indices `F`, because
`aₖ xᵢ = 0` for `i ≠ k`.  Right linear compactness gives a solution `z = op(∑ xᵢ rᵢ)` with finite
support `F₀`; for `k` outside `F₀` we get `aₖ x = 0`, contradicting the congruence at `k`.

Now suppose `R` has infinite left uniform dimension, so there is an independent family of nonzero
left ideals `f : ℕ → Submodule R R`.  Pick `0 ≠ aᵢ ∈ fᵢ`.  By
`eventually_mul_rightAnnihilator_eq_zero`, for some `i` we have
`aᵢ ∈ l(r({aⱼ : j ≠ i}))`.  Let `L = Σ_{j ≠ i} Raⱼ`; then `r(L) = r({aⱼ : j ≠ i})`, so left
duality (`P_91.left`) gives `aᵢ ∈ l(r(L)) = L`.  But `aᵢ ∈ fᵢ` and `L ≤ Σ_{j ≠ i} fⱼ`, while the
family `f` is independent, so `aᵢ = 0`, a contradiction.

**Citation.**  This project's own argument; no published source is known.
-/

namespace T101971

/-- Closure form of the coset lemma: in a right linearly compact ring, a sequence
`a : ℕ → R` satisfies `aᵢ · r({aⱼ : j ≠ i}) = 0` for all but finitely many `i`. -/
theorem eventually_mul_rightAnnihilator_eq_zero {R : Type u} [Ring R]
    (hLC : IsLinearlyCompact Rᵐᵒᵖ Rᵐᵒᵖ) (a : ℕ → R) :
    ∃ F : Finset ℕ, ∀ i ∉ F, ∀ x : R,
      (∀ j, j ≠ i → a j * x = 0) → a i * x = 0 := by
  classical
  by_contra h
  push Not at h
  let bad : Set ℕ :=
    {i | ∃ x : R, (∀ j, j ≠ i → a j * x = 0) ∧ a i * x ≠ 0}
  have hbad_inf : bad.Infinite := by
    intro hfin
    obtain ⟨i, hi, x, hx, hne⟩ := h hfin.toFinset
    exact hi (hfin.mem_toFinset.mpr ⟨x, hx, hne⟩)
  let xs : bad → R := fun i => Classical.choose i.property
  have hxs : ∀ i : bad, (∀ j, j ≠ i.val → a j * xs i = 0) ∧ a i.val * xs i ≠ 0 :=
    fun i => Classical.choose_spec i.property
  let N : Option bad → Ideal Rᵐᵒᵖ
    | none => Submodule.span Rᵐᵒᵖ (Set.range fun i : bad => op (xs i))
    | some i => leftAnnihilator ({op (a i.val)} : Set Rᵐᵒᵖ)
  let c : Option bad → Rᵐᵒᵖ
    | none => 0
    | some i => op (xs i)
  have hfin : ∀ s : Finset (Option bad), ∃ z : Rᵐᵒᵖ, ∀ o ∈ s, z - c o ∈ N o := by
    intro s
    refine ⟨∑ o ∈ s, c o, fun o ho => ?_⟩
    rcases o with _ | k
    · change (∑ o ∈ s, c o) - 0 ∈
        Submodule.span Rᵐᵒᵖ (Set.range fun i : bad => op (xs i))
      rw [sub_zero]
      refine Submodule.sum_mem _ fun o ho => ?_
      rcases o with _ | i
      · simp [c]
      · exact Submodule.subset_span ⟨i, rfl⟩
    · change (∑ o ∈ s, c o) - op (xs k) ∈
        leftAnnihilator ({op (a k.val)} : Set Rᵐᵒᵖ)
      rw [mem_leftAnnihilator_singleton, ← unop_eq_zero_iff]
      have hsum : unop ((∑ o ∈ s, c o) - op (xs k)) =
          (∑ o ∈ s, Option.elim o 0 fun i : bad => xs i) - xs k := by
        rw [unop_sub, Finset.unop_sum]
        congr 1
        refine Finset.sum_congr rfl fun o ho => ?_
        rcases o with _ | i <;> simp [c]
      rw [unop_mul, hsum, unop_op, mul_sub]
      have hprod : a k.val * (∑ o ∈ s, Option.elim o 0 (fun i : bad => xs i)) =
          a k.val * xs k := by
        rw [Finset.mul_sum]
        calc ∑ o ∈ s, a k.val * Option.elim o 0 (fun i : bad => xs i)
            = a k.val * Option.elim (some k) 0 (fun i : bad => xs i) := by
              refine Finset.sum_eq_single (some k) ?_ ?_
              · intro o ho hne
                rcases o with _ | i
                · simp
                · simp only [Option.elim_some]
                  have hik : k.val ≠ i.val := by
                    intro hki
                    exact hne (congrArg some (Subtype.ext hki.symm))
                  exact (hxs i).1 k.val hik
              · intro hnot
                exact absurd ho hnot
          _ = a k.val * xs k := by simp
      rw [hprod, sub_self]
  obtain ⟨z, hz⟩ := hLC.system N c hfin
  have hzN : z ∈ Submodule.span Rᵐᵒᵖ (Set.range fun i : bad => op (xs i)) := by
    simpa [N, c] using hz none
  obtain ⟨coeff, hcoeff⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hzN
  obtain ⟨kval, hkbad, hknot⟩ :=
    hbad_inf.exists_notMem_finset (coeff.support.image Subtype.val)
  have hz_unop : unop z = coeff.sum (fun i (r : Rᵐᵒᵖ) => xs i * unop r) := by
    rw [← hcoeff, MulOpposite.unop_finsuppSum]
    refine Finsupp.sum_congr fun i r => ?_
    rw [smul_eq_mul, unop_mul, unop_op]
  have hak_z : a kval * unop z = 0 := by
    rw [hz_unop, Finsupp.mul_sum, Finsupp.sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hki : kval ≠ i.val := fun h => hknot (Finset.mem_image.mpr ⟨i, hi, h.symm⟩)
    calc a kval * (xs i * unop (coeff i))
        = (a kval * xs i) * unop (coeff i) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [(hxs i).1 kval hki, zero_mul]
  let k : bad := ⟨kval, hkbad⟩
  have hxs_k : a kval * xs k ≠ 0 := (hxs k).2
  have hcong := hz (some k)
  have hcongval : (z - op (xs k)) * op (a kval) = 0 := by
    simpa [N, c, mem_leftAnnihilator_singleton] using hcong
  have hconv : a kval * (unop z - xs k) = 0 := by
    have := congrArg unop hcongval
    simpa [unop_mul, unop_sub, unop_op] using this
  rw [mul_sub, sub_eq_zero] at hconv
  rw [hak_z] at hconv
  exact hxs_k hconv.symm

end T101971

variable {R : Type u} [Ring R]

/-- **T_101971**: right linearly compact ∧ left dual ⟹ left finite uniform dimension. -/
@[dart_ring_theorem]
theorem T_101971 : P_170.right R ∧ P_91.left R → P_85.left R := by
  rintro ⟨h170, h91⟩
  dsimp [P_85]
  rintro ⟨f, hne, hind⟩
  choose a ha hane using fun n : ℕ => (Submodule.ne_bot_iff (f n)).mp (hne n)
  have hcompact : IsLinearlyCompact Rᵐᵒᵖ Rᵐᵒᵖ := h170
  obtain ⟨F, hF⟩ := T101971.eventually_mul_rightAnnihilator_eq_zero hcompact a
  obtain ⟨i, hiF⟩ := Infinite.exists_notMem_finset F
  set L : Ideal R := ⨆ j : ℕ, ⨆ (_ : j ≠ i), Ideal.span {a j} with hL
  have hai_mem : a i ∈ L := by
    have hcl : a i ∈
        {x : R | ∀ y : R, (∀ b ∈ L, b * y = 0) → x * y = 0} := by
      intro y hy
      refine hF i hiF y fun j hji => ?_
      have hLaj : a j ∈ L := by
        have hle : Ideal.span {a j} ≤ L :=
          le_iSup₂ (f := fun j (_ : j ≠ i) => Ideal.span {a j}) j hji
        exact hle (Ideal.mem_span_singleton_self (a j))
      exact hy (a j) hLaj
    exact (Set.ext_iff.mp (h91 L) (a i)).mp hcl
  have hLle : L ≤ ⨆ j : ℕ, ⨆ (_ : j ≠ i), f j := by
    refine iSup_le fun j => iSup_le fun hji => ?_
    refine le_trans ?_ (le_iSup₂ (f := fun j (_ : j ≠ i) => f j) j hji)
    exact (Ideal.span_singleton_le_iff_mem (I := f j)).mpr (ha j)
  exact hane i ((Submodule.disjoint_def.mp (hind i)) (a i) (ha i) (hLle hai_mem))

/-- Mirror form of `T_101971`: left linearly compact ∧ right dual ⟹ right finite uniform
dimension. -/
theorem T_101971_right : P_170.left R ∧ P_91.right R → P_85.right R :=
  fun ⟨h170, h91⟩ =>
    T_101971 (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R h170, h91⟩

end DartLean
