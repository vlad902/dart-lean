module

public import DartLean.Slop.Duo.DuoINPerfect
public import DartLean.Slop.Duo.YuQuasiDuo
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingTheorems.T_111
public import DartLean.Slop.Radicals.TNilpotent

@[expose] public section

/-! # Right ideals of left duo rings with left T-nilpotent radical

Write `J = J(R)`. In a left duo ring (`P_84.left`: every left ideal is two-sided) every product
`x b` can be rewritten as `c x`. This file shows that `c` can be taken in `J` when `b ∈ J` and
`R ⧸ J` is strongly regular, and deduces that a left duo left max ring is right semi-Noetherian.

* `DuoRC.transport`: the rewriting when `J` is nil and `R ⧸ J` is reduced and von Neumann
  regular. Then `c̄ = w̄ c̄ᵏ⁺¹` for some `w` (`DuoRC.exists_eq_mul_pow`), and `c - w cᵏ⁺¹ ∈ J`
  acts on `x` as `c` does, because `cᵏ⁺¹ x = x bᵏ⁺¹ = 0`.
* `DuoRC.smul_top_ne_top`: in a left duo left max ring every nonzero right ideal `I` has
  `I J ≠ I`. Otherwise `I ⊆ J I` by `DuoRC.transport`, so the left ideal `M = R I` satisfies
  `J M = M`, which T-nilpotence forbids.
* `DuoRC.P_176_right_of_P_84_left_of_P_148_left`: a left duo left max ring is right
  semi-Noetherian. `I ⧸ I J` is a nonzero module over the strongly regular ring `R ⧸ J`, which is
  a right max ring (`T_386`), so it has a maximal submodule, and its preimage is maximal in `I`.
-/

universe u

namespace DartLean

namespace DuoRC

open MulOpposite

variable {R : Type u} [Ring R]

/-- In a left duo ring, `x b = c x` gives `x bʲ = cʲ x`. -/
theorem mul_pow_eq {x b c : R} (hc : x * b = c * x) (j : ℕ) : x * b ^ j = c ^ j * x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hc, ← mul_assoc, ← pow_succ]

/-- In a reduced von Neumann regular ring, `a = w aᵏ⁺¹` for some `w`. -/
theorem exists_eq_mul_pow {A : Type*} [Ring A] (hred : IsReduced A)
    (hreg : ∀ x : A, ∃ y : A, x = x * y * x) (a : A) (k : ℕ) : ∃ w, a = w * a ^ (k + 1) := by
  obtain ⟨y, hy⟩ := hreg a
  have h1 : a * (1 - y * a) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← hy, sub_self]
  have h2 : a = y * a * a := by
    have := IsReduced.mul_eq_zero_comm hred h1
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w * y, ?_⟩
    calc a = w * (a * a ^ k) := by rw [← pow_succ']; exact hw
      _ = w * (y * a * a * a ^ k) := by rw [← h2]
      _ = w * y * a ^ (k + 1 + 1) := by rw [pow_succ', pow_succ']; simp only [mul_assoc]

/-- **Transport.** In a left duo ring with left T-nilpotent `J` and `R ⧸ J` reduced and
von Neumann regular (`P_31`), `x b ∈ J x` for every `x` and every `b ∈ J`. -/
theorem transport (h84 : P_84.left R) (hT : IsLeftTNilpotent (Ring.jacobson R))
    (hred : IsReduced (R ⧸ Ring.jacobson R)) (hreg : P_31 R) :
    ∀ x : R, ∀ b ∈ Ring.jacobson R, ∃ c ∈ Ring.jacobson R, x * b = c * x := by
  intro x b hb
  obtain ⟨c, hc⟩ := DuoIN.duoL h84 x b
  obtain ⟨k, hk⟩ := hT.isNilpotent hb
  have hck : c ^ (k + 1) * x = 0 := by rw [← mul_pow_eq hc, pow_succ, hk, zero_mul, mul_zero]
  obtain ⟨w, hw⟩ := exists_eq_mul_pow hred hreg (Ideal.Quotient.mk _ c) k
  obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨c - w' * c ^ (k + 1), ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, ← hw, sub_self]
  · rw [sub_mul, mul_assoc, hck, mul_zero, sub_zero, hc]

/-- A coatom of the submodule lattice of `↥I` gives a maximal proper subideal of `I`
(the spelled-out form in `P_176`). -/
theorem exists_maximal_of_isCoatom {A : Type*} [Ring A] (I : Ideal A) {N' : Submodule A I}
    (hcoatom : IsCoatom N') :
    ∃ M : Ideal A, M ≤ I ∧ M ≠ I ∧ ∀ M' : Ideal A, M ≤ M' → M' ≤ I → M' = M ∨ M' = I := by
  refine ⟨N'.map I.subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
  · intro hEq
    refine hcoatom.1 (Submodule.map_injective_of_injective I.injective_subtype ?_)
    rw [hEq, Submodule.map_subtype_top]
  · intro M' h1 h2
    set N'' := Submodule.comap I.subtype M' with hN''
    have hmap : N''.map I.subtype = M' := by
      rw [hN'', Submodule.map_comap_subtype, inf_eq_right.mpr h2]
    have hle : N' ≤ N'' := by
      rw [hN'', ← Submodule.comap_map_eq_of_injective I.injective_subtype N']
      exact Submodule.comap_mono h1
    rcases eq_or_lt_of_le hle with he | hlt
    · exact Or.inl (by rw [← hmap, he])
    · exact Or.inr (by rw [← hmap, hcoatom.2 _ hlt, Submodule.map_subtype_top])

/-- **`I J ≠ I`.** If `x b ∈ J x` for all `x` and all `b ∈ J`, and `J` is left T-nilpotent, then
every nonzero right ideal `I` (an ideal of `Rᵐᵒᵖ`) satisfies `I J ≠ I`, written in `Rᵐᵒᵖ` as
`J(Rᵐᵒᵖ) • ⊤ ≠ ⊤` in the submodules of `↥I`. -/
theorem smul_top_ne_top (hT : IsLeftTNilpotent (Ring.jacobson R))
    (htr : ∀ x : R, ∀ b ∈ Ring.jacobson R, ∃ c ∈ Ring.jacobson R, x * b = c * x)
    (I : Ideal Rᵐᵒᵖ) (hI : I ≠ ⊥) :
    Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ I) ≠ ⊤ := by
  intro hNtop
  set M : Submodule R R := Submodule.span R (unop '' (I : Set Rᵐᵒᵖ)) with hMdef
  have hX : ∀ y : I, unop (y : Rᵐᵒᵖ) ∈ Ring.jacobson R • M := by
    intro y
    have hy : y ∈ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ I) := by
      rw [hNtop]; exact Submodule.mem_top
    refine Submodule.smul_induction_on (p := fun y : I => unop (y : Rᵐᵒᵖ) ∈ Ring.jacobson R • M)
      hy ?_ ?_
    · intro s hs z _
      obtain ⟨c, hc, hcz⟩ := htr (unop (z : Rᵐᵒᵖ)) (unop s)
        (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp hs)
      change unop (s * (z : Rᵐᵒᵖ)) ∈ _
      rw [unop_mul, hcz]
      exact Submodule.smul_mem_smul hc (Submodule.subset_span ⟨z, z.property, rfl⟩)
    · intro a b ha hb
      simp only [Submodule.coe_add, unop_add]
      exact add_mem ha hb
  have hMle : M ≤ Ring.jacobson R • M :=
    Submodule.span_le.mpr (by rintro _ ⟨y, hy, rfl⟩; exact hX ⟨y, hy⟩)
  have hMeq : Ring.jacobson R • M = M := le_antisymm Submodule.smul_le_right hMle
  have hMne : M ≠ ⊥ := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    intro h
    apply hy0
    have : unop y ∈ M := Submodule.subset_span ⟨y, hy, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact unop_injective (by rw [this, unop_zero])
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
  apply smul_top_ne_top_of_isLeftTNilpotent hT (M := M)
  apply Submodule.map_injective_of_injective M.injective_subtype
  rw [Submodule.map_smul'', Submodule.map_subtype_top, hMeq]

/-- **A left duo left max ring is right semi-Noetherian.** -/
theorem P_176_right_of_P_84_left_of_P_148_left (h84 : P_84.left R) (h148 : P_148.left R) :
    P_176.right R := by
  have hqd := T_111 h84
  obtain ⟨h31, h97⟩ := (YuQD.P_31_and_P_97_left_iff_P_148_left hqd).mpr h148
  have hred := YuQD.isReduced_quotient_jacobson_of_P_96_left hqd
  have htr := transport h84 (isLeftTNilpotent_iff_old.mpr h97) hred h31
  have h12 : P_12 (R ⧸ Ring.jacobson R) := ⟨h31, hred⟩
  have hmax : P_148.left (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    P_148.well_defined (P50.opQuotJacobsonEquiv R) (T_386 h12).2
  intro I hI
  have hnt : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hI
  set N : Submodule Rᵐᵒᵖ I := Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ I) with hN
  have hNtop : N ≠ ⊤ := smul_top_ne_top (isLeftTNilpotent_iff_old.mpr h97) htr I hI
  have hnt' : Nontrivial (I ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hNtop
  have htors : Module.IsTorsionBySet Rᵐᵒᵖ (I ⧸ N) (Ring.jacobson Rᵐᵒᵖ : Set Rᵐᵒᵖ) := by
    rw [Module.isTorsionBySet_quotient_iff]
    intro y r hr
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  let _ := htors.module
  obtain ⟨P, hP⟩ := hmax (I ⧸ N) hnt'
  let e := Submodule.orderIsoMapComapOfBijective htors.semilinearMap Function.bijective_id
  have hQ : IsCoatom (e.symm P) := (e.symm.isCoatom_iff P).mpr hP
  have : IsSimpleModule Rᵐᵒᵖ ((I ⧸ N) ⧸ e.symm P) := isSimpleModule_iff_isCoatom.mpr hQ
  exact exists_maximal_of_isCoatom I
    (LinearMap.isCoatom_ker_of_surjective (f := (e.symm P).mkQ ∘ₗ N.mkQ)
      ((e.symm P).mkQ_surjective.comp N.mkQ_surjective))

end DuoRC

end DartLean
