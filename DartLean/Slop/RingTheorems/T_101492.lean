module

public import DartLean.Slop.ChainConditions.BezoutACCPSemiNoetherian
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingTheorems.T_100191

@[expose] public section

/-! # Socle cuts in left dual rings

In an `I₀` ring, an element annihilating the essential left socle belongs to the Jacobson
radical by the singular ideal criterion. Left duality lets us cut the image of a nonzero
map to the regular module by right multiplication by such a radical element. If the source
has no maximal submodule, each cut can be chosen nonzero, contradicting forward
T-nilpotence. No published source for this implication was found.
-/

namespace DartLean

variable {R : Type*} [Ring R]

private theorem exists_annihilator_of_not_mem (hdual : P_91.left R) {I : Ideal R}
    {x : R} (hx : x ∉ I) : ∃ y : R, (∀ b ∈ I, b * y = 0) ∧ x * y ≠ 0 := by
  by_contra! hy
  have hmem : x ∈ {x : R | ∀ y : R, (∀ b ∈ I, b * y = 0) → x * y = 0} := hy
  rw [hdual I] at hmem
  exact hx hmem

/-- If the right annihilator of the left socle lies in the forward T-nilpotent radical, a
nonzero map into the left regular module detects a maximal submodule of its source. -/
theorem exists_coatom_of_nonzero_map_of_dual_of_annihilator_socle_le_jacobson
    (hdual : P_91.left R) (hT : P_97.left R)
    (hann : ∀ y : R, (∀ s ∈ Ring.socle R, s * y = 0) → y ∈ Ring.jacobson R)
    {M : Type*} [AddCommGroup M] [Module R M] {f : M →ₗ[R] R} (hf : f ≠ 0) :
    ∃ K : Submodule R M, IsCoatom K := by
  classical
  by_contra! hnone
  have hcut (g : {g : M →ₗ[R] R // g ≠ 0}) :
      ∃ y ∈ Ring.jacobson R, LinearMap.toSpanSingleton R R y ∘ₗ g.val ≠ 0 := by
    have hout : ¬ g.val.range ≤ Ring.socle R := by
      intro hle
      let : IsSemisimpleModule R g.val.range :=
        IsSemisimpleModule.of_injective (Submodule.inclusion hle)
          (Submodule.inclusion_injective hle)
      let : Nontrivial g.val.range :=
        Submodule.nontrivial_iff_ne_bot.mpr (fun h => g.property (LinearMap.range_eq_bot.mp h))
      obtain ⟨K, hK, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R g.val.range)).resolve_left
        bot_ne_top
      exact hnone _ ((Submodule.isCoatom_comap_iff g.val.surjective_rangeRestrict).2 hK)
    change ¬ (∀ x ∈ g.val.range, x ∈ Ring.socle R) at hout
    push Not at hout
    obtain ⟨x, ⟨m, rfl⟩, hx⟩ := hout
    obtain ⟨y, hy, hxy⟩ := exists_annihilator_of_not_mem hdual hx
    exact ⟨y, hann y hy, fun h => hxy (LinearMap.congr_fun h m)⟩
  let next (g : {g : M →ₗ[R] R // g ≠ 0}) := (hcut g).choose
  have hnext (g : {g : M →ₗ[R] R // g ≠ 0}) := (hcut g).choose_spec
  let chain : ℕ → {g : M →ₗ[R] R // g ≠ 0} := Nat.rec ⟨f, hf⟩
    (fun _ g => ⟨LinearMap.toSpanSingleton R R (next g) ∘ₗ g.val, (hnext g).2⟩)
  let j (n : ℕ) := next (chain n)
  obtain ⟨n, hn⟩ := hT j (fun k => (hnext (chain k)).1)
  let prodPrefix (k : ℕ) := (List.ofFn (fun i : Fin k => j i)).prod
  have hprefix (k : ℕ) (m : M) : (chain k).val m = f m * prodPrefix k := by
    induction k with
    | zero => simp [chain, prodPrefix]
    | succ k ih =>
      change (chain k).val m * j k = f m * _
      have hs : prodPrefix (k + 1) = prodPrefix k * j k := by
        unfold prodPrefix
        rw [List.ofFn_succ']
        simp
      rw [ih, mul_assoc, hs]
  apply (chain (n + 1)).property
  apply LinearMap.ext
  intro m
  exact (hprefix (n + 1) m).trans (by
    rw [show prodPrefix (n + 1) = 0 from hn, mul_zero, LinearMap.zero_apply])

/-- In a left dual `I₀` ring with essential left socle and forward T-nilpotent radical,
each nonzero subquotient of the left regular module has a maximal submodule. -/
theorem exists_coatom_leftIdeal_quotient_of_dual_of_socle (hdual : P_91.left R)
    (hI0 : P_48 R) (hsoc : P_101.left R) (hT : P_97.left R)
    (I : Ideal R) (K : Submodule R I) [Nontrivial (I ⧸ K)] :
    ∃ L : Submodule R (I ⧸ K), IsCoatom L := by
  have hann (y : R) (hy : ∀ s ∈ Ring.socle R, s * y = 0) : y ∈ Ring.jacobson R := by
    apply singular_le_jacobson_of_P_48 hI0
    have hle : Ring.socle R ≤ leftAnnihilator {y} :=
      fun s hs => mem_leftAnnihilator_singleton.2 (hy s hs)
    intro L hL hzero
    exact hsoc L hL (le_bot_iff.mp (hzero ▸ inf_le_inf_right L hle))
  obtain ⟨q, hq⟩ := exists_ne (0 : I ⧸ K)
  obtain ⟨a, rfl⟩ := K.mkQ_surjective q
  have ha : (a : R) ∉ K.map I.subtype := by
    rintro ⟨b, hb, hba⟩
    have h : b = a := I.subtype_injective hba
    exact hq ((Submodule.Quotient.mk_eq_zero K).2 (h ▸ hb))
  obtain ⟨y, hy, hay⟩ := exists_annihilator_of_not_mem hdual ha
  let g := LinearMap.toSpanSingleton R R y ∘ₗ I.subtype
  have hker : K ≤ g.ker := fun x hx => hy x (Submodule.mem_map_of_mem hx)
  let f := K.liftQ g hker
  have hf : f ≠ 0 := fun h => hay (LinearMap.congr_fun h (K.mkQ a))
  exact exists_coatom_of_nonzero_map_of_dual_of_annihilator_socle_le_jacobson hdual hT hann hf

/-- Left duality, `I₀`, essential left socle and left T-nilpotence imply left semi-Noetherianity. -/
@[dart_ring_theorem]
theorem T_101492 : P_91.left R ∧ P_48 R ∧ P_101.left R ∧ P_97.left R → P_176.left R := by
  rintro ⟨hdual, hI0, hsoc, hT⟩
  apply BezoutACCP.P_176_left_of_forall_covBy
  intro I hI
  let : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hI
  let : Nontrivial (I ⧸ (⊥ : Submodule R I)) := Submodule.Quotient.nontrivial_iff.2 bot_ne_top
  obtain ⟨L, hL⟩ := exists_coatom_leftIdeal_quotient_of_dual_of_socle
    hdual hI0 hsoc hT I ⊥
  have hL' := (Submodule.isCoatom_comap_iff (⊥ : Submodule R I).mkQ_surjective).2 hL
  exact ⟨_, Set.Iic.isCoatom_iff.mp ((I.mapIic).isCoatom_iff _ |>.2 hL')⟩

/-- The opposite-ring form of the semi-Noetherian criterion. -/
theorem T_101492_right : P_91.right R ∧ P_48 R ∧ P_101.right R ∧ P_97.right R → P_176.right R := by
  rintro ⟨hdual, hI0, hsoc, hT⟩
  exact T_101492 (R := Rᵐᵒᵖ) ⟨hdual, P_48.symmetric hI0, hsoc, hT⟩

end DartLean
