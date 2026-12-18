module

public import DartLean.Slop.QuasiFrobenius.DualHeartHelpers
public import DartLean.Slop.RingProperties.P_97.Def

@[expose] public section

/-! # Socle cuts in left dual rings

When the right annihilator of the left socle lies in the Jacobson radical, left duality
lets us cut the image of a nonzero map to the regular module by right multiplication by
a radical element. If the source has no maximal submodule, each cut can be chosen nonzero,
contradicting forward T-nilpotence. Left duality supplies the initial nonzero map for
every nonzero subquotient of the regular module.
-/

namespace DartLean

variable {R : Type*} [Ring R]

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
    obtain ⟨y, hy, hxy⟩ := DualHeart.exists_mul_ne_zero hdual hx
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

/-- In a left dual ring whose socle has right annihilator contained in the forward
T-nilpotent radical, every nonzero subquotient of the regular module has a maximal submodule. -/
theorem exists_coatom_leftIdeal_quotient_of_dual_of_annihilator_socle_le_jacobson
    (hdual : P_91.left R) (hT : P_97.left R)
    (hann : ∀ y : R, (∀ s ∈ Ring.socle R, s * y = 0) → y ∈ Ring.jacobson R)
    (I : Ideal R) (K : Submodule R I) [Nontrivial (I ⧸ K)] :
    ∃ L : Submodule R (I ⧸ K), IsCoatom L := by
  obtain ⟨q, hq⟩ := exists_ne (0 : I ⧸ K)
  obtain ⟨a, rfl⟩ := K.mkQ_surjective q
  have ha : (a : R) ∉ K.map I.subtype := by
    rintro ⟨b, hb, hba⟩
    have h : b = a := I.subtype_injective hba
    exact hq ((Submodule.Quotient.mk_eq_zero K).2 (h ▸ hb))
  obtain ⟨y, hy, hay⟩ := DualHeart.exists_mul_ne_zero hdual ha
  let g := LinearMap.toSpanSingleton R R y ∘ₗ I.subtype
  have hker : K ≤ g.ker := fun x hx => hy x (Submodule.mem_map_of_mem hx)
  let f := K.liftQ g hker
  have hf : f ≠ 0 := fun h => hay (LinearMap.congr_fun h (K.mkQ a))
  exact exists_coatom_of_nonzero_map_of_dual_of_annihilator_socle_le_jacobson hdual hT hann hf

end DartLean
