module

public import DartLean.Slop.Divisibility.LeftPIRCoherent

@[expose] public section

/-! # Lattices in divisible modules over a prime left Noetherian ring

Let `D` be a prime left Noetherian ring and `V` an abelian group with a right `D`-action
`ρ : D →+* (End V)ᵐᵒᵖ` on which every regular element of `D` acts bijectively.  Then `V` is a right
module over the classical left quotient ring `Q` of `D` (simple Artinian, Goldie), so a direct sum
`⨁ U` of simple `Q`-modules.

**Main result** (`DivisibleLattice.exists_lattice`): if some regular element of `D` is **not** a
unit, `V` contains an additive subgroup `L`, stable under the `D`-action, such that

* `L` contains no nonzero `Q`-submodule (no nonzero subgroup stable under `ρ(d)` and `ρ(c)⁻¹`);
* `L` spans `V` over `Q`: an additive endomorphism of `V` commuting with the `D`-action that
  vanishes on `L` vanishes on `V`.

Construction: in each simple summand `U` pick `u_U` whose `D`-orbit `u_U D` is not all of `U`; if
there were none, `U` would be a nonzero cyclic `D`-module on which regular elements act bijectively,
and every regular element would be a unit (`LeftPIRCoherent.forall_isUnit_of_divisible`).  Put
`L = ∑ u_U D`.  A `Q`-submodule `X ≤ L` projects into the orbit `u_U D` in each summand; the
projection is a `Q`-submodule of the simple `U`, so it is `0` (it cannot be `U`).

This is the module-theoretic core of the opposite-side FPF argument for `T_101385`.
-/

namespace DartLean

namespace DivisibleLattice

open MulOpposite OreLocalization

variable {D : Type*} [Ring D] [IsNoetherianRing D] {S : Type*} [Ring S] {V : Type*}
  [AddCommGroup V] [Module S V]

/-- **Lattices in divisible modules.** See the module docstring. -/
theorem exists_lattice
    (hprime : ∀ a b : D, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (ρ : D →+* (Module.End S V)ᵐᵒᵖ)
    (hbij : ∀ c ∈ nonZeroDivisors D, Function.Bijective (ρ c).unop)
    (hnu : ∃ c ∈ nonZeroDivisors D, ¬ IsUnit c) :
    ∃ L : AddSubgroup V, (∀ d, ∀ x ∈ L, (ρ d).unop x ∈ L) ∧
      (∀ X : AddSubgroup V, X ≤ L → (∀ d, ∀ x ∈ X, (ρ d).unop x ∈ X) →
        (∀ c ∈ nonZeroDivisors D, ∀ x ∈ X, ∃ y ∈ X, (ρ c).unop y = x) → X = ⊥) ∧
      (∀ f : V →+ V, (∀ d v, f ((ρ d).unop v) = (ρ d).unop (f v)) → (∀ x ∈ L, f x = 0) →
        ∀ v, f v = 0) := by
  classical
  have : Nontrivial D := by
    obtain ⟨c, -, hc⟩ := hnu
    refine ⟨⟨0, 1, fun h => hc ?_⟩⟩
    have : Subsingleton D := subsingleton_of_zero_eq_one h
    exact ⟨⟨c, c, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
  have hsemi := Goldie.semiprime_of_prime hprime
  let _ : OreSet (nonZeroDivisors D) := GoldieQuotient.oreSet hsemi
  have hQss : IsSemisimpleRing (OreLocalization (nonZeroDivisors D) D) :=
    GoldieQuotient.isSemisimpleRing hsemi
  set Q := OreLocalization (nonZeroDivisors D) D
  have hunit : ∀ s ∈ nonZeroDivisors D, IsUnit (ρ s) := fun s hs =>
    ((Module.End.isUnit_iff _).mpr (hbij s hs)).op
  set φ : Q →+* (Module.End S V)ᵐᵒᵖ := GoldieQuotient.lift ρ hunit with hφ
  have hφι : ∀ d, φ (GoldieQuotient.ι d) = ρ d := GoldieQuotient.lift_ι ρ hunit
  let ψ : Qᵐᵒᵖ →+* Module.End S V :=
    { toFun := fun a => (φ a.unop).unop
      map_one' := by simp
      map_mul' := fun a b => by simp
      map_zero' := by simp
      map_add' := fun a b => by simp }
  let _ : Module Qᵐᵒᵖ V := Module.compHom V ψ
  have hsmul : ∀ (a : Qᵐᵒᵖ) (v : V), a • v = (φ a.unop).unop v := fun _ _ => rfl
  have hsmulι : ∀ (d : D) (v : V), op (GoldieQuotient.ι d) • v = (ρ d).unop v := by
    intro d v
    rw [hsmul, unop_op, hφι]
  -- every `q` acts as `ρ r ∘ ρ s⁻¹`
  have hq : ∀ q : Q, ∃ (r : D) (s : nonZeroDivisors D), ∀ w : V,
      op q • (ρ (s : D)).unop w = (ρ r).unop w := by
    intro q
    obtain ⟨r, s, hrs⟩ := GoldieQuotient.exists_mul_eq q
    refine ⟨r, s, fun w => ?_⟩
    rw [← hsmulι, ← hsmulι, ← mul_smul, ← op_mul, hrs]
  -- additive maps commuting with `ρ` are `Q`-linear
  have hcomm : ∀ f : V →+ V, (∀ d v, f ((ρ d).unop v) = (ρ d).unop (f v)) →
      ∀ (q : Qᵐᵒᵖ) (v : V), f (q • v) = q • f v := by
    intro f hf q v
    obtain ⟨r, s, hrs⟩ := hq q.unop
    obtain ⟨w, rfl⟩ := (hbij s s.property).2 v
    rw [op_unop] at hrs
    rw [hrs, hf, hf, hrs]
  -- subgroups stable under `ρ` and `ρ⁻¹` are `Q`-submodules
  let toSub : ∀ X : AddSubgroup V, (∀ d, ∀ x ∈ X, (ρ d).unop x ∈ X) →
      (∀ c ∈ nonZeroDivisors D, ∀ x ∈ X, ∃ y ∈ X, (ρ c).unop y = x) → Submodule Qᵐᵒᵖ V :=
    fun X hX hX' =>
      { carrier := X
        add_mem' := X.add_mem
        zero_mem' := X.zero_mem
        smul_mem' := fun q x hx => by
          obtain ⟨r, s, hrs⟩ := hq q.unop
          obtain ⟨y, hy, rfl⟩ := hX' s s.property x hx
          rw [op_unop] at hrs
          change q • _ ∈ X
          rw [hrs]
          exact hX r y hy }
  -- the simple decomposition
  have : IsSemisimpleRing Qᵐᵒᵖ := inferInstance
  obtain ⟨s, hind, htop, hsimple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (R := Qᵐᵒᵖ) (M := V)
  -- in each simple summand, an element whose `D`-orbit is not everything
  have hchoice : ∀ U ∈ s, ∃ u ∈ U, u ≠ 0 ∧ ∃ v ∈ U, ∀ d, (ρ d).unop u ≠ v := by
    intro U hU
    have := hsimple U hU
    have := IsSimpleModule.nontrivial Qᵐᵒᵖ U
    obtain ⟨⟨u, huU⟩, hu0⟩ := exists_ne (0 : U)
    have hu0' : u ≠ 0 := fun h => hu0 (Subtype.ext h)
    refine ⟨u, huU, hu0', ?_⟩
    by_contra! hall
    -- `U` as a right `D`-module by `ℤ`-linear maps
    let act : D → Module.End ℤ U := fun d =>
      { toFun := fun x => ⟨op (GoldieQuotient.ι d) • (x : V), U.smul_mem _ x.property⟩
        map_add' := fun x y => Subtype.ext (smul_add _ _ _)
        map_smul' := fun n x => Subtype.ext (by
          simpa using map_zsmul (DistribSMul.toAddMonoidHom V (op (GoldieQuotient.ι d))) n
            (x : V)) }
    have hact : ∀ d (x : U), ((act d x : U) : V) = (ρ d).unop x := fun d x => hsmulι d x
    let ρU : D →+* (Module.End ℤ U)ᵐᵒᵖ :=
      { toFun := fun d => op (act d)
        map_one' := by
          apply unop_injective; ext x; simp [hact]
        map_mul' := fun a b => by
          apply unop_injective; ext x; simp [hact]
        map_zero' := by
          apply unop_injective; ext x; simp [hact]
        map_add' := fun a b => by
          apply unop_injective; ext x; simp [hact] }
    have hρU : ∀ d (x : U), (((ρU d).unop x : U) : V) = (ρ d).unop x := hact
    have hbijU : ∀ c ∈ nonZeroDivisors D, Function.Bijective (ρU c).unop := by
      intro c hc
      refine ⟨fun x y hxy => Subtype.ext ((hbij c hc).1 ?_), fun y => ?_⟩
      · rw [← hρU, ← hρU, hxy]
      · obtain ⟨uc, huc⟩ := GoldieQuotient.isUnit_ι (B := D) ⟨c, hc⟩
        refine ⟨⟨op (↑uc⁻¹ : Q) • (y : V), U.smul_mem _ y.property⟩, Subtype.ext ?_⟩
        rw [hρU, ← hsmulι]
        change op (GoldieQuotient.ι c) • op (↑uc⁻¹ : Q) • (y : V) = y
        rw [← mul_smul, ← op_mul, ← huc, Units.inv_mul, op_one, one_smul]
    have hgen : ∀ v : U, ∃ d : Fin 1 → D, v = ∑ i, (ρU (d i)).unop ((fun _ => ⟨u, huU⟩) i) := by
      intro v
      obtain ⟨d, hd⟩ := hall v v.property
      refine ⟨fun _ => d, ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact Subtype.ext (by rw [hρU, hd])
    have hunits := LeftPIRCoherent.forall_isUnit_of_divisible hprime ρU
      ⟨⟨u, huU⟩, hu0⟩ _ hgen hbijU
    obtain ⟨c, hc, hcu⟩ := hnu
    exact hcu (hunits c hc)
  choose! u huU hu0 v hvU hv using hchoice
  -- the lattice
  let O : s → AddSubgroup V := fun U =>
    AddMonoidHom.range
      { toFun := fun d : D => (ρ d).unop (u U)
        map_zero' := by simp
        map_add' := fun a b => by simp }
  have hmemO : ∀ (U : s) x, x ∈ O U ↔ ∃ d, (ρ d).unop (u U) = x := fun _ _ => Iff.rfl
  let L : AddSubgroup V := ⨆ U, O U
  have huL : ∀ U : s, u U ∈ L := fun U =>
    AddSubgroup.mem_iSup_of_mem U ((hmemO U _).mpr ⟨1, by simp⟩)
  refine ⟨L, fun d x hx => ?_, fun X hXL hX hX' => ?_, fun f hf hfL w => ?_⟩
  · -- `L` is `ρ`-stable
    refine AddSubgroup.iSup_induction O (C := fun x => (ρ d).unop x ∈ L) hx
      (fun U x hx => ?_) (by simp) (fun x y hx hy => ?_)
    · obtain ⟨d', rfl⟩ := (hmemO U x).mp hx
      refine AddSubgroup.mem_iSup_of_mem U ((hmemO U _).mpr ⟨d' * d, ?_⟩)
      simp
    · rw [map_add]
      exact L.add_mem hx hy
  · -- `L` contains no nonzero `Q`-submodule
    let X' := toSub X hX hX'
    have hX'mem : ∀ x, x ∈ X' ↔ x ∈ X := fun _ => Iff.rfl
    -- the direct sum decomposition
    let A : s → Submodule Qᵐᵒᵖ V := fun U => U
    have hiA : iSupIndep A := (sSupIndep_iff s).mp hind
    have hsA : iSup A = ⊤ := by rw [← htop, sSup_eq_iSup']
    have hint : DirectSum.IsInternal A :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hiA hsA
    let e : (DirectSum s fun U => A U) ≃ₗ[Qᵐᵒᵖ] V := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hint
    let π : ∀ U : s, V →ₗ[Qᵐᵒᵖ] A U := fun U =>
      (DirectSum.component Qᵐᵒᵖ s (fun U => A U) U).comp e.symm.toLinearMap
    have hπof : ∀ (U U' : s) (y : A U'), π U (y : V) =
        DirectSum.component Qᵐᵒᵖ s (fun U => A U) U (DirectSum.of (fun U => A U) U' y) := by
      intro U U' y
      simp only [π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      congr 1
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (DirectSum.coeLinearMap_of A U' y).symm
    have hπself : ∀ (U : s) (y : A U), π U (y : V) = y := fun U y => by
      rw [hπof, ← DirectSum.lof_eq_of Qᵐᵒᵖ]
      exact DirectSum.component.lof_self (R := Qᵐᵒᵖ) (ι := s) (M := fun U => A U) U y
    have hπne : ∀ (U U' : s) (y : A U'), U' ≠ U → π U (y : V) = 0 := fun U U' y h => by
      rw [hπof, ← DirectSum.lof_eq_of Qᵐᵒᵖ, DirectSum.component.of, dite_eq_right_iff.mpr fun h' => absurd h' h]
    -- `π U` maps `L` into the orbit of `u U`
    have hπL : ∀ (U : s) x, x ∈ L → ∃ d, ((π U x : A U) : V) = (ρ d).unop (u U) := by
      intro U x hx
      refine AddSubgroup.iSup_induction O
        (C := fun x => ∃ d, ((π U x : A U) : V) = (ρ d).unop (u U)) hx
        (fun U' x hx => ?_) ⟨0, by simp⟩ (fun x y hx hy => ?_)
      · obtain ⟨d, rfl⟩ := (hmemO U' x).mp hx
        have hρlin : ∀ y : V, π U ((ρ d).unop y) = op (GoldieQuotient.ι d) • π U y := by
          intro y
          rw [← hsmulι, map_smul]
        by_cases hU : U' = U
        · subst hU
          refine ⟨d, ?_⟩
          rw [hρlin, show u U' = ((⟨u U', huU U' U'.property⟩ : A U') : V) from rfl, hπself]
          exact hsmulι d (u U')
        · refine ⟨0, ?_⟩
          rw [hρlin, show u U' = ((⟨u U', huU U' U'.property⟩ : A U') : V) from rfl,
            hπne U U' _ hU]
          simp
      · obtain ⟨d₁, h₁⟩ := hx
        obtain ⟨d₂, h₂⟩ := hy
        exact ⟨d₁ + d₂, by rw [map_add, Submodule.coe_add, h₁, h₂, map_add, unop_add,
          LinearMap.add_apply]⟩
    by_contra hXne
    obtain ⟨x, hxX, hx0⟩ : ∃ x ∈ X, x ≠ 0 := by
      by_contra! h
      exact hXne ((AddSubgroup.eq_bot_iff_forall X).mpr h)
    obtain ⟨U, hU⟩ : ∃ U : s, π U x ≠ 0 := by
      by_contra! hall
      apply hx0
      have : e.symm x = 0 := by
        ext U
        have h := hall U
        simp only [π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
        exact congrArg Subtype.val h
      simpa using congrArg e this
    have := hsimple U U.property
    have hmap : X'.map (π U) = ⊤ := by
      rcases IsSimpleOrder.eq_bot_or_eq_top (X'.map (π U)) with h | h
      · exact absurd (h ▸ Submodule.mem_map_of_mem ((hX'mem x).mpr hxX) : π U x ∈ (⊥ : Submodule _ _))
          (by rw [Submodule.mem_bot]; exact hU)
      · exact h
    obtain ⟨y, hyX, hy⟩ := (Submodule.mem_map).mp
      (hmap ▸ Submodule.mem_top : (⟨v U, hvU U U.property⟩ : A U) ∈ X'.map (π U))
    obtain ⟨d, hd⟩ := hπL U y (hXL ((hX'mem y).mp hyX))
    rw [hy] at hd
    exact hv U U.property d hd.symm
  · -- `L` spans `V` over `Q`
    let K : Submodule Qᵐᵒᵖ V :=
      { carrier := {x | f x = 0}
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          rw [map_add, hx, hy, add_zero]
        zero_mem' := by simp
        smul_mem' := fun q x hx => by
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rw [hcomm f hf, hx, smul_zero] }
    have hle : ∀ U ∈ s, U ≤ K := by
      intro U hU
      have := hsimple U hU
      have hat : IsAtom U := (isSimpleModule_iff_isAtom).mp this
      have hne : U ⊓ K ≠ ⊥ := by
        intro h
        have : u U ∈ U ⊓ K := ⟨huU U hU, hfL _ (huL ⟨U, hU⟩)⟩
        rw [h, Submodule.mem_bot] at this
        exact hu0 U hU this
      exact (hat.le_iff.mp inf_le_left).resolve_left hne ▸ inf_le_right
    have : (⊤ : Submodule Qᵐᵒᵖ V) ≤ K := htop ▸ sSup_le hle
    exact this Submodule.mem_top

end DivisibleLattice

end DartLean
