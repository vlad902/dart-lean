module

public import DartLean.Slop.RingTheorems.T_75
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.Distributive.UniserialSemiprimary


@[expose] public section

universe u

namespace DartLean

/-! # `T_101050` — left serial ∧ right T-nilpotent radical ⟹ left Artinian

**Proof.**  No published source is known for this exact statement; the argument is this project's own.  It is a direct chain argument, avoiding
Bass's Theorem P (right perfect ⟹ DCC on principal left ideals), of which it is a special case.

1. Left serial ⟹ semiperfect (`T_75_of_left`), so `R ⧸ J` is semisimple.
2. *Uniserial cyclic lemma* (`T101050.exists_mem_jacobson_smul`).  Let `M` be a uniserial left
   module and `y ∈ R x` with `x ∉ R y`.  Then `y = j x` for some `j ∈ J`.  Indeed `R x ⧸ J (R x)` is
   semisimple and uniserial, hence its submodules are `⊥, ⊤`; the image of `R y` is not `⊤`
   (otherwise, comparing `R y` with `J (R x)` in the chain, `R y = R x`), so `y ∈ J (R x) = J x`.
3. If a uniserial left module `M` is not Artinian, take `X₀ ⊋ X₁ ⊋ ⋯` and `xₖ ∈ Xₖ ∖ Xₖ₊₁`.
   By uniseriality `xₖ₊₁ ∈ R xₖ` and `xₖ ∉ R xₖ₊₁`, so `xₖ₊₁ = jₖ xₖ` with `jₖ ∈ J`, and
   `xₙ₊₁ = jₙ ⋯ j₀ x₀ ≠ 0`: the sequence `(jₖ)` violates right T-nilpotency (DaRT's wording,
   `P_97.right`).  So every uniserial left `R`-module is Artinian (`T101050.isArtinian_of_chain`).
4. `R` is a finite sum of uniserial left ideals, hence left Artinian (as in
   `P_63_left_of_P_77_left_of_P_20`).

This generalizes `P_63_left_of_P_77_left_of_P_20`
(semiprimary ⟹ nilpotent radical ⟹ right T-nilpotent radical). -/

namespace T101050

open MulOpposite

variable {R : Type u} [Ring R]

/-- In a uniserial module over a ring with semisimple `R ⧸ J`, a proper cyclic submodule `R y` of
`R x` lies in `J x`. -/
theorem exists_mem_jacobson_smul [IsSemisimpleRing (R ⧸ Ring.jacobson R)] {M : Type*}
    [AddCommGroup M] [Module R M] (h : ∀ A B : Submodule R M, A ≤ B ∨ B ≤ A) {x y : M}
    (hy : y ∈ Submodule.span R {x}) (hx : x ∉ Submodule.span R {y}) :
    ∃ j ∈ Ring.jacobson R, j • x = y := by
  set N := Submodule.span R {x}
  set J := Ring.jacobson R
  set P : Submodule R N := J • (⊤ : Submodule R N)
  have htors : Module.IsTorsionBySet R (N ⧸ P) (J : Set R) := by
    rw [Module.isTorsionBySet_quotient_iff]
    exact fun m i hi => Submodule.smul_mem_smul hi trivial
  have hss : IsSemisimpleModule R (N ⧸ P) := by
    let _ := htors.module
    exact (htors.semilinearMap.isSemisimpleModule_iff_of_bijective Function.bijective_id).2
      inferInstance
  have hchQ := chain_quotient (chain_submodule h N) P
  have key : ∀ A : Submodule R (N ⧸ P), A = ⊥ ∨ A = ⊤ := by
    intro A
    obtain ⟨C, hC⟩ := exists_isCompl A
    rcases hchQ A C with hle | hle
    · exact Or.inl (eq_bot_iff.mpr (hC.inf_eq_bot ▸ le_inf le_rfl hle))
    · right
      have hCb : C = ⊥ := eq_bot_iff.mpr (hC.inf_eq_bot ▸ le_inf hle le_rfl)
      simpa [hCb] using hC.sup_eq_top
  set y' : N := ⟨y, hy⟩
  set Y : Submodule R N := Submodule.span R {y'}
  -- it suffices to show `y' ∈ P`
  suffices hyP : y' ∈ P by
    have hmap : y ∈ P.map N.subtype := ⟨y', hyP, rfl⟩
    rw [Submodule.map_smul'', Submodule.map_subtype_top] at hmap
    exact Submodule.mem_smul_span_singleton.mp hmap
  have hYP : Y ≤ P := by
    rcases chain_submodule h N Y P with hle | hle
    · exact hle
    rcases key (Y.map P.mkQ) with hb | ht
    · have := congrArg (Submodule.comap P.mkQ) hb
      rw [Submodule.comap_map_mkQ, Submodule.comap_bot, Submodule.ker_mkQ] at this
      exact sup_eq_left.mp this
    · exfalso
      have hYtop : Y = ⊤ := by
        have := congrArg (Submodule.comap P.mkQ) ht
        rw [Submodule.comap_map_mkQ, Submodule.comap_top, sup_eq_right.mpr hle] at this
        exact this
      apply hx
      have hxN : (⟨x, Submodule.mem_span_singleton_self x⟩ : N) ∈ Y := hYtop ▸ trivial
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hxN
      have := congrArg Subtype.val hr
      simp only [SetLike.val_smul, y'] at this
      exact Submodule.mem_span_singleton.mpr ⟨r, this⟩
  exact hYP (Submodule.mem_span_singleton_self y')

/-- A uniserial left module over a ring with semisimple `R ⧸ J` and right T-nilpotent radical is
Artinian. -/
theorem isArtinian_of_chain [IsSemisimpleRing (R ⧸ Ring.jacobson R)] (h97 : P_97.right R)
    {M : Type*} [AddCommGroup M] [Module R M] (h : ∀ A B : Submodule R M, A ≤ B ∨ B ≤ A) :
    IsArtinian R M := by
  classical
  by_contra hA
  have hwf : ¬ WellFounded ((· < ·) : Submodule R M → Submodule R M → Prop) := hA
  rw [RelEmbedding.wellFounded_iff_isEmpty, not_isEmpty_iff] at hwf
  obtain ⟨X⟩ := hwf
  have hlt : ∀ n, X (n + 1) < X n := fun n => X.map_rel_iff.mpr (Nat.lt_succ_self n)
  have hex : ∀ n, ∃ z ∈ X n, z ∉ X (n + 1) := fun n => IsConcreteLE.exists_of_lt (hlt n)
  choose x hxX hxn using hex
  -- `x (n+1) ∈ R x n` and `x n ∉ R x (n+1)`
  have hin : ∀ n, x (n + 1) ∈ Submodule.span R {x n} := by
    intro n
    rcases h (Submodule.span R {x n}) (X (n + 1)) with hle | hle
    · exact absurd (hle (Submodule.mem_span_singleton_self _)) (hxn n)
    · exact hle (hxX (n + 1))
  have hnin : ∀ n, x n ∉ Submodule.span R {x (n + 1)} := fun n hmem =>
    hxn n ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hxX (n + 1)))) hmem)
  have hj : ∀ n, ∃ j ∈ Ring.jacobson R, j • x n = x (n + 1) := fun n =>
    exists_mem_jacobson_smul h (hin n) (hnin n)
  choose j hjJ hjx using hj
  have hne : ∀ n, x n ≠ 0 := fun n h0 => hxn n (h0 ▸ (X (n + 1)).zero_mem)
  -- `x (n+1) = (j n ⋯ j 0) x 0`
  have hprod : ∀ n, x (n + 1) =
      (List.ofFn (fun i : Fin (n + 1) => op (j i))).prod.unop • x 0 := by
    intro n
    induction n with
    | zero => simp [hjx 0]
    | succ n ih =>
      rw [List.ofFn_succ', List.prod_concat, unop_mul, mul_smul]
      simp only [Fin.val_castSucc, Fin.val_last, unop_op]
      rw [← ih, hjx (n + 1)]
  obtain ⟨n, hn⟩ := h97 (fun i => op (j i)) fun i =>
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hjJ i)
  apply hne (n + 1)
  rw [hprod n, hn, unop_zero, zero_smul]

end T101050

open T101050

variable {R : Type u} [Ring R]

/-- **T_101050** (DaRT side codes `2 ∧ 3 ⟹ 2`): *left serial ∧ right T-nilpotent radical ⟹ left
Artinian*. -/
@[dart_ring_theorem]
theorem T_101050 : P_77.left R ∧ P_97.right R → P_63.left R := by
  rintro ⟨h77, h97⟩
  have h25 := T_75_of_left h77
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h25.1
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  obtain ⟨ι, f, -, hsup, hchain⟩ := h77
  have hf : ∀ i, IsArtinian R (f i) := fun i =>
    isArtinian_of_chain h97 fun A B => by
      rcases hchain i (A.map (f i).subtype) (B.map (f i).subtype)
        (Submodule.map_subtype_le _ _) (Submodule.map_subtype_le _ _) with hle | hle
      · exact Or.inl ((Submodule.map_le_map_iff_of_injective (f i).injective_subtype _ _).mp hle)
      · exact Or.inr ((Submodule.map_le_map_iff_of_injective (f i).injective_subtype _ _).mp hle)
  have h1 : (1 : R) ∈ ⨆ i, f i := hsup ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp h1
  have htop : (⨆ i ∈ s, f i) = ⊤ := (Ideal.eq_top_iff_one _).mpr hs
  have hA := isArtinian_biSup f hf s
  rw [htop] at hA
  exact isArtinian_of_linearEquiv Submodule.topEquiv

end DartLean
