module

public import DartLean.Slop.RingProperties.P_30.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.QuasiFrobenius.DualHeartHelpers
public import TauCeti.RingTheory.Semisimple.SimpleArtinian

@[expose] public section

universe u

namespace DartLean

/-! # `T_101356` — top simple Artinian ∧ left dual ⟹ subdirectly irreducible

**Proof.**  Let `J = J(R)` with `R ⧸ J` simple Artinian, `R` left dual (`l r(L) = L` for every
left ideal `L`), and fix a maximal left ideal `M`.

1. *Every nonzero `c` has a right multiple `c y ≠ 0` with `J c y = 0`.*  `c ∉ J c` (if `c = j c`
   then `(1 - j) c = 0` and `1 - j` is a unit), so left duality applied to the left ideal `J c`
   gives `y ∈ r(J c)` with `c y ≠ 0`.
2. *A nonzero `x` with `J x = 0` has a left multiple `r x ≠ 0` with `M r x = 0`.*  `R x` is a
   nonzero module over the simple Artinian ring `R ⧸ J`, so it contains a simple submodule, which
   is isomorphic to `R ⧸ M` (all simple `R ⧸ J`-modules are isomorphic); the image of `1 + M` is
   the required `r x`.
3. `DualHeart.exists_heart` (the heart lemma): for a maximal left ideal
   `M` of a left dual ring with `r(M) ≠ 0` there is a nonzero two-sided ideal `U₀` lying in every
   two-sided ideal that contains a nonzero element of `R · r(M)`.  By 1–2 (with `c = 1`),
   `r(M) ≠ 0`.
4. A nonzero two-sided ideal `I` contains, by 1–2, a nonzero element of `r(M)`, so `U₀ ⊆ I`:
   `U₀` is the monolith.

Only left duality (side 2) is used; no socle hypothesis is needed.
Replacing "top simple Artinian" by "top simple" is not proved
(step 2 needs one isotypic class of simple `R ⧸ J`-modules occurring in every nonzero
`R ⧸ J`-module).

No published source is known (see Hajarnavis–Norton 1985, Nicholson–Yousif 1999, Shen 2013,
Shuker–Younis 2004 for related results on dual rings).
-/

open DualHeart

variable {R : Type u} [Ring R]

/-- **T_101356** (matching `T_101356/LOG.yaml`, side codes `0:30 ∧ 2:91 ⟹ 0:178`):
*a top simple Artinian, left dual ring is subdirectly irreducible.* -/
@[dart_ring_theorem]
theorem T_101356 : P_30 R ∧ P_91.left R → P_178 R := by
  classical
  rintro ⟨⟨hsimple, hart⟩, h91⟩
  have := hsimple
  have := hart
  have : Nontrivial R := (Ideal.Quotient.mk (Ring.jacobson R)).domain_nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  have hMc : IsCoatom M := hM.out
  -- Step 1: every nonzero element `c` has a right multiple `c * y ≠ 0` killed by `J`.
  have step1 : ∀ c : R, c ≠ 0 → ∃ y, c * y ≠ 0 ∧ ∀ j ∈ Ring.jacobson R, j * (c * y) = 0 := by
    intro c hc
    set L : Ideal R := Submodule.map (LinearMap.toSpanSingleton R R c) (Ring.jacobson R) with hL
    have hjL : ∀ j ∈ Ring.jacobson R, j * c ∈ L := fun j hj =>
      Submodule.mem_map_of_mem (f := LinearMap.toSpanSingleton R R c) hj
    have hcL : c ∉ L := by
      intro h
      obtain ⟨j, hj, hjc⟩ := Submodule.mem_map.mp h
      rw [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hjc
      rw [← Ideal.jacobson_bot] at hj
      obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.mp hj (-1)
      rw [Submodule.mem_bot] at hz
      apply hc
      have hz' : z * (1 - j) = 1 := by
        rw [← sub_eq_zero, ← hz]; noncomm_ring
      have h0 : (1 - j) * c = 0 := by rw [sub_mul, one_mul, hjc, sub_self]
      rw [← one_mul c, ← hz', mul_assoc, h0, mul_zero]
    have h := h91 L
    have hc' : c ∉ {x : R | ∀ y : R, (∀ b ∈ L, b * y = 0) → x * y = 0} := by
      rw [h]; exact hcL
    simp only [Set.mem_ofPred_eq, not_forall] at hc'
    obtain ⟨y, hy, hcy⟩ := hc'
    exact ⟨y, hcy, fun j hj => by rw [← mul_assoc]; exact hy _ (hjL j hj)⟩
  -- Step 2: a nonzero `x` killed by `J` has a nonzero left multiple `r * x` killed by `M`.
  have step2 : ∀ x : R, x ≠ 0 → (∀ j ∈ Ring.jacobson R, j * x = 0) →
      ∃ r, r * x ≠ 0 ∧ r * x ∈ V M := by
    intro x hx hJx
    set N : Submodule R R := R ∙ x with hN
    have hNt : Module.IsTorsionBySet R N (Ring.jacobson R : Ideal R) := by
      rintro ⟨n, hn⟩ ⟨a, ha⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hn
      apply Subtype.ext
      change a * (r • x) = 0
      rw [smul_eq_mul, ← mul_assoc]
      exact hJx _ ((Ring.jacobson R).mul_mem_right r ha)
    have hSimpM : IsSimpleModule R (R ⧸ M) := (isSimpleModule_iff_isCoatom).mpr hMc
    have hMt : Module.IsTorsionBySet R (R ⧸ M) (Ring.jacobson R : Ideal R) := fun y a =>
      Module.mem_annihilator.mp
        (IsSemisimpleModule.jacobson_le_annihilator R (R ⧸ M) (SetLike.mem_coe.mp a.property)) y
    have : RingHomSurjective (Ideal.Quotient.mk (Ring.jacobson R)) :=
      ⟨Ideal.Quotient.mk_surjective⟩
    let := hNt.module
    let := hMt.module
    have : IsSimpleModule (R ⧸ Ring.jacobson R) (R ⧸ M) :=
      (hMt.semilinearMap.isSimpleModule_iff_of_bijective Function.bijective_id).mp hSimpM
    have : Nontrivial N := (Submodule.nontrivial_iff_ne_bot).mpr (by
      rw [hN, Ne, Submodule.span_singleton_eq_bot]; exact hx)
    obtain ⟨A, hA⟩ := IsSemisimpleModule.exists_simple_submodule (R ⧸ Ring.jacobson R) N
    obtain ⟨e⟩ := IsIsotypicOfType.of_isSimpleRing (R ⧸ Ring.jacobson R) (R ⧸ M) N A
    set s : N := ((e.symm (Submodule.Quotient.mk 1) : A) : N) with hs
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp s.property
    rw [smul_eq_mul] at hr
    refine ⟨r, ?_, fun m hm => ?_⟩
    · rw [hr]
      intro h0
      have h1 : (Submodule.Quotient.mk 1 : R ⧸ M) ≠ 0 := by
        rw [Ne, Submodule.Quotient.mk_eq_zero]
        exact fun h => hMc.1 (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
      apply h1
      have : e.symm (Submodule.Quotient.mk 1) = 0 := Subtype.ext (Subtype.ext h0)
      simpa using this
    · rw [hr]
      have hq : (Ideal.Quotient.mk (Ring.jacobson R) m) • (Submodule.Quotient.mk 1 : R ⧸ M) = 0 := by
        change (Submodule.Quotient.mk (m • 1) : R ⧸ M) = 0
        rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]; exact hm
      have := congrArg (fun a : A => ((a : N) : R)) (e.symm.map_smul (Ideal.Quotient.mk (Ring.jacobson R) m) (Submodule.Quotient.mk 1))
      simp only [hq, map_zero] at this
      exact this.symm
  -- Every two-sided ideal containing a nonzero `c` contains a nonzero element of `r(M)`.
  have key : ∀ I : Ideal R, DartLean.FPFSocle.RightClosed I → ∀ c ∈ I, c ≠ 0 →
      ∃ s ∈ I, s ≠ 0 ∧ s ∈ V M := by
    intro I hI c hcI hc
    obtain ⟨y, hcy, hJ⟩ := step1 c hc
    obtain ⟨r, hr0, hrV⟩ := step2 _ hcy hJ
    exact ⟨r * (c * y), I.mul_mem_left r (hI c hcI y), hr0, hrV⟩
  have hH : H M ≠ ⊥ := by
    obtain ⟨s, -, hs0, hsV⟩ := key ⊤ (fun _ _ _ => Submodule.mem_top) 1 Submodule.mem_top one_ne_zero
    intro h
    exact hs0 ((Submodule.mem_bot R).mp (h ▸ mem_H_of_mem_V hsV))
  obtain ⟨U₀, hU0, -, hUr, hUmin⟩ := exists_heart h91 hMc hH
  let I₀ : TwoSidedIdeal R := TwoSidedIdeal.mk' U₀ U₀.zero_mem (fun hx hy => U₀.add_mem hx hy)
    (fun hx => U₀.neg_mem hx) (fun hy => U₀.mul_mem_left _ hy) (fun hx => hUr _ hx _)
  have hmem : ∀ z, z ∈ I₀ ↔ z ∈ U₀ := fun z => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  refine ⟨I₀, fun h => hU0 (eq_bot_iff.mpr fun z hz => ?_), fun I hI z hz => ?_⟩
  · have : z ∈ I₀ := (hmem z).mpr hz
    rw [h, TwoSidedIdeal.mem_bot] at this
    exact (Submodule.mem_bot R).mpr this
  · have hIne : I.asIdeal ≠ ⊥ := fun h => hI (by
      ext y
      rw [TwoSidedIdeal.mem_bot, ← TwoSidedIdeal.mem_asIdeal, h, Submodule.mem_bot])
    have hIr : DartLean.FPFSocle.RightClosed I.asIdeal := fun y hy r =>
      TwoSidedIdeal.mem_asIdeal.mpr (I.mul_mem_right _ _ (TwoSidedIdeal.mem_asIdeal.mp hy))
    obtain ⟨c, hcI, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne
    obtain ⟨s, hsI, hs0, hsV⟩ := key _ hIr c hcI hc0
    have hle := hUmin s (mem_H_of_mem_V hsV) hs0 I.asIdeal hIr hsI
    exact TwoSidedIdeal.mem_asIdeal.mp (hle ((hmem z).mp hz))

/-- The right-handed mirror (`0:30 ∧ 3:91 ⟹ 0:178`). -/
theorem T_101356_right : P_30 R ∧ P_91.right R → P_178 R := by
  rintro ⟨h30, h91⟩
  have h := T_101356 (R := Rᵐᵒᵖ) ⟨P_30.symmetric h30, h91⟩
  exact P_178.well_defined (RingEquiv.opOp R).symm (P_178.symmetric h)

end DartLean
