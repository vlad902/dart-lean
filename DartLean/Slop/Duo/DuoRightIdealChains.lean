module

public import DartLean.Slop.Duo.DuoINPerfect
public import DartLean.Slop.Duo.YuQuasiDuo
public import DartLean.Slop.RingProperties.P_50.Def
public import DartLean.Slop.RingProperties.P_88.Meta
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingTheorems.T_111
public import DartLean.Slop.RingTheorems.T_386
public import DartLean.Slop.Radicals.TNilpotent
public import DartLean.Slop.ChainConditions.Semiperfect
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

/-! # Right ideals of left duo rings with left T-nilpotent radical

Write `J = J(R)`. In a left duo ring (`P_84.left`: every left ideal is two-sided) every product
`x b` can be rewritten as `c x`. This file shows that `c` can be taken in `J` when `b ∈ J`, under
two sets of hypotheses, and derives two chain conditions on right ideals.

* `DuoRC.false_of_chain`: if `x b ∈ J x` for every `x` and every `b ∈ J`, and `J` is left
  T-nilpotent, there is no sequence `x₀ ≠ 0`, `xₙ = xₙ₊₁ rₙ` with every `rₙ ∈ J`. Rewriting
  `xₙ₊₁ rₙ = cₙ xₙ₊₁` gives `x₀ = c₀ c₁ ⋯ cₙ xₙ₊₁`, a forward product that never vanishes.
* `DuoRC.transport_of_isLocalRing`: the rewriting in a local ring with nil `J`. If `x ≠ 0` and
  `x b = c x` with `c` a unit, then `cᵏ x = x bᵏ = 0` forces `x = 0`.
* `DuoRC.transport`: the rewriting when `J` is nil and `R ⧸ J` is reduced and von Neumann
  regular. Then `c̄ = w̄ c̄ᵏ⁺¹` for some `w` (`DuoRC.exists_eq_mul_pow`), and `c - w cᵏ⁺¹ ∈ J`
  acts on `x` as `c` does, because `cᵏ⁺¹ x = x bᵏ⁺¹ = 0`.
* `DuoRC.P_88_right_of_isLocalRing`: a local left duo ring with left T-nilpotent `J` has ACC on
  principal right ideals. In a strictly ascending chain `xₙ R ⊊ xₙ₊₁ R` with `xₙ = xₙ₊₁ rₙ`, no
  `rₙ` is a unit, so all lie in `J`.
* `DuoRC.P_88_right_of_P_84_left_of_P_82_left`: the same for a left duo left perfect ring. Such a
  ring is semiperfect with central idempotents, so it is a finite product of local corners
  (as in `DuoIN.P_19_of_perfect`), and ACC on principal right ideals passes to finite products.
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

/-- If `x b ∈ J x` for all `x` and all `b ∈ J`, and `J` is left T-nilpotent, then there is no
sequence with `x₀ ≠ 0` and `xₙ = xₙ₊₁ rₙ`, `rₙ ∈ J`. -/
theorem false_of_chain {J : Ideal R} (hT : IsLeftTNilpotent J)
    (htr : ∀ x : R, ∀ b ∈ J, ∃ c ∈ J, x * b = c * x)
    (x r : ℕ → R) (hr : ∀ n, r n ∈ J) (hx : ∀ n, x n = x (n + 1) * r n) (h0 : x 0 ≠ 0) :
    False := by
  choose c hcJ hc using fun n => htr (x (n + 1)) (r n) (hr n)
  have key : ∀ n, x 0 = (List.ofFn (fun i : Fin (n + 1) => c i)).prod * x (n + 1) := by
    intro n
    induction n with
    | zero =>
      conv_lhs => rw [hx 0, hc 0]
      simp
    | succ n ih =>
      have hlast : (List.ofFn (fun i : Fin (n + 1 + 1) => c i)).prod
          = (List.ofFn (fun i : Fin (n + 1) => c i)).prod * c (n + 1) := by
        rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
        simp
      rw [ih, hlast, hx (n + 1), hc (n + 1), mul_assoc]
  obtain ⟨n, hn⟩ := (isLeftTNilpotent_iff_old.mp hT) c hcJ
  exact h0 (by rw [key n, hn, zero_mul])

/-- In a left duo ring, `x b = c x` gives `x bʲ = cʲ x`. -/
theorem mul_pow_eq {x b c : R} (hc : x * b = c * x) (j : ℕ) : x * b ^ j = c ^ j * x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hc, ← mul_assoc, ← pow_succ]

/-- **Transport in a local ring.** A local left duo ring with nil `J`: `x b ∈ J x` for `b ∈ J`. -/
theorem transport_of_isLocalRing [IsLocalRing R] (h84 : P_84.left R)
    (hnil : ∀ b ∈ Ring.jacobson R, IsNilpotent b) :
    ∀ x : R, ∀ b ∈ Ring.jacobson R, ∃ c ∈ Ring.jacobson R, x * b = c * x := by
  intro x b hb
  obtain ⟨c, hc⟩ := DuoIN.duoL h84 x b
  by_cases hx : x = 0
  · exact ⟨0, zero_mem _, by simp [hx]⟩
  refine ⟨c, TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr fun hu => hx ?_, hc⟩
  obtain ⟨k, hk⟩ := hnil b hb
  have : c ^ k * x = 0 := by rw [← mul_pow_eq hc, hk, mul_zero]
  exact (hu.pow k).mul_right_eq_zero.mp this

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

/-- A local left duo ring with left T-nilpotent radical has ACC on principal right ideals. -/
theorem P_88_right_of_isLocalRing [IsLocalRing R] (h84 : P_84.left R)
    (hT : IsLeftTNilpotent (Ring.jacobson R)) : P_88.right R := by
  have htr := transport_of_isLocalRing h84 fun b hb => hT.isNilpotent hb
  change WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}
  refine wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ => ?_⟩
  -- `f n < f (n + 1)`; generators `g n`
  choose g hg using fun n => (f n).property.principal
  have hspan : ∀ n, Ideal.span {g n} = (f n).val := fun n => (hg n).symm
  have hlt : ∀ n, (f n).val < (f (n + 1)).val := fun n => hf n
  have hmem : ∀ n, ∃ a, a * g (n + 1) = g n := fun n => by
    have : g n ∈ (f (n + 1)).val := (hlt n).le (by rw [← hspan n]; exact Ideal.mem_span_singleton_self _)
    rw [← hspan (n + 1)] at this
    exact Ideal.mem_span_singleton'.mp this
  choose a ha using hmem
  have hnot : ∀ n, g (n + 1) ∉ (f n).val := fun n h => by
    apply (hlt n).not_ge
    rw [← hspan (n + 1)]
    exact (Ideal.span_singleton_le_iff_mem _).mpr h
  have hr : ∀ n, unop (a n) ∈ Ring.jacobson R := fun n => by
    refine TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr fun hu => hnot n ?_
    obtain ⟨u, hu'⟩ : IsUnit (a n) := by simpa using hu.op
    have : g (n + 1) = ↑u⁻¹ * g n := by
      rw [← ha n, ← mul_assoc, ← hu', Units.inv_mul, one_mul]
    rw [this, ← hspan n]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  refine false_of_chain hT htr (fun n => unop (g (n + 1))) (fun n => unop (a (n + 1)))
    (fun n => hr (n + 1)) (fun n => ?_) ?_
  · rw [← unop_mul, ha]
  · intro h0
    apply hnot 0
    rw [show g (0 + 1) = 0 from unop_injective h0]
    exact zero_mem _

/-- **A left duo left perfect ring has ACC on principal right ideals.** -/
theorem P_88_right_of_P_84_left_of_P_82_left (h84 : P_84.left R) (h82 : P_82.left R) :
    P_88.right R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · change WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}
    refine wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ => ?_⟩
    exact (hf 0).ne (Subtype.ext (Subsingleton.elim _ _))
  obtain ⟨n, ε, hco, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25
    (T_106 (Or.inl h82))
  have hcen : ∀ i, IsMulCentral (ε i) := fun i =>
    Semigroup.mem_center_iff.mpr fun z => (DuoIN.comm_of_duo h84 (hco.idem i) z).symm
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hco.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  let eop : Rᵐᵒᵖ ≃+* ∀ i, ((hco.idem i).Corner)ᵐᵒᵖ :=
    (RingEquiv.op (hco.ringEquivOfIsMulCentral hcen)).trans (RingEquiv.piMulOpposite _)
  refine PIRNIDecomposition.left_of_ringEquiv_pi (R := Rᵐᵒᵖ) MP_5_P_88
    (fun i => ((hco.idem i).Corner)ᵐᵒᵖ) eop fun i => ?_
  obtain ⟨_, hlocal⟩ := isLocalIdempotent_iff.mp (hloc i)
  have h82c : P_82.left (hco.idem i).Corner := MP_7_P_82 (hco.idem i) h82
  exact P_88_right_of_isLocalRing (MP_7_P_84 (hco.idem i) h84)
    (isLeftTNilpotent_iff_old.mpr h82c.2)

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
