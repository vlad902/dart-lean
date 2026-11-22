module

public import DartLean.Slop.Rings.R_212.P_23
public import DartLean.Slop.Rings.R_212.Separation
public import DartLean.Slop.Divisibility.ACCPOrder

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `RING_000212` is semilocal: its two maximal ideals are `M·R` and `Q·R`

`R = R₀[S⁻¹]` with `S = R₀ ∖ (M ∪ Q)`, so an element `f/s` is a unit exactly when `f` avoids
both `M` and `Q`, i.e. exactly when the two residue maps `evM_212'`, `evQ_212' : R → K` (defined
in `P_23.lean`) are both nonzero on it (`R_212.isUnit_iff`).  Everything about the *shape* of `R`
follows:

* the kernels of the two residue maps are `M·R` and `Q·R` (`R_212.ker_evM'_eq_map`,
  `R_212.ker_evQ'_eq_map`), and every proper ideal is contained in one of them
  (`R_212.le_or_le_of_ne_top`, by `Ideal.subset_union`) — so those are the only maximal ideals;
* the two adic filtrations of `R₀` studied in `Separation.lean` descend: `⋂ₙ (Q·R)ⁿ = 0`
  (`R_212.sepQ_loc`), while `⋂ₙ (M·R)ⁿ` consists of elements killed by a unit at `M`
  (`R_212.sepM_loc`).

The descent is `mem_pow_ker_of_algebraMap_mem_map` (`DartLean/Slop/Divisibility/ACCPOrder.lean`): the powers of
`ker ev` are saturated with respect to any multiplicative set on which `ev` does not vanish. -/

namespace R_212

variable (prm : R_212.Param.{u})

/-- The constants of `R_212`. -/
noncomputable def cst : prm.K →+* R_212 prm :=
  (algebraMap (R_212Base prm) (R_212 prm)).comp (secBase prm)

@[simp] theorem evM_cst (c : prm.K) : evM_212' prm (cst prm c) = c := by
  simp [cst]

@[simp] theorem evQ_cst (c : prm.K) : evQ_212' prm (cst prm c) = c := by
  simp [cst]

theorem evM_212'_surjective : Function.Surjective (evM_212' prm) :=
  fun c => ⟨cst prm c, evM_cst prm c⟩

theorem evQ_212'_surjective : Function.Surjective (evQ_212' prm) :=
  fun c => ⟨cst prm c, evQ_cst prm c⟩

/-- **Unit criterion.**  `f/s` is a unit of `R` exactly when it survives both residue maps. -/
theorem isUnit_iff (r : R_212 prm) :
    IsUnit r ↔ evM_212' prm r ≠ 0 ∧ evQ_212' prm r ≠ 0 := by
  constructor
  · intro hu
    exact ⟨(hu.map (evM_212' prm)).ne_zero, (hu.map (evQ_212' prm)).ne_zero⟩
  · rintro ⟨hM, hQ⟩
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S_212 prm) r
    have hspec := IsLocalization.mk'_spec (R_212 prm) f s
    have hfM : evM_212 prm f ≠ 0 := by
      intro h0
      have hc := congrArg (evM_212' prm) hspec
      rw [map_mul, evM_212'_algebraMap, evM_212'_algebraMap, h0] at hc
      rcases mul_eq_zero.mp hc with h | h
      · exact hM h
      · exact evM_212_ne_zero_of_mem_S prm s.property h
    have hfQ : evQ_212 prm f ≠ 0 := by
      intro h0
      have hc := congrArg (evQ_212' prm) hspec
      rw [map_mul, evQ_212'_algebraMap, evQ_212'_algebraMap, h0] at hc
      rcases mul_eq_zero.mp hc with h | h
      · exact hQ h
      · exact evQ_212_ne_zero_of_mem_S prm s.property h
    have hfS : f ∈ S_212 prm := by
      refine mem_pairPrimeCompl.mpr ⟨fun h => hfM ?_, fun h => hfQ ?_⟩
      · rw [M_212_eq_ker] at h; exact RingHom.mem_ker.mp h
      · rw [Q_212_eq_ker] at h; exact RingHom.mem_ker.mp h
    have h1 : IsUnit (algebraMap (R_212Base prm) (R_212 prm) f) :=
      IsLocalization.map_units (R_212 prm) (⟨f, hfS⟩ : S_212 prm)
    rw [← hspec] at h1
    exact isUnit_of_mul_isUnit_left h1

theorem ker_evM'_eq_map :
    RingHom.ker (evM_212' prm)
      = Ideal.map (algebraMap (R_212Base prm) (R_212 prm)) (M_212 prm) := by
  refine le_antisymm ?_ ?_
  · intro r hr
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S_212 prm) r
    dsimp only
    have hspec := IsLocalization.mk'_spec (R_212 prm) f s
    have hfM : f ∈ M_212 prm := by
      have hc := congrArg (evM_212' prm) hspec
      rw [map_mul, evM_212'_algebraMap, evM_212'_algebraMap,
        RingHom.mem_ker.mp hr, zero_mul] at hc
      rw [M_212_eq_ker]
      exact RingHom.mem_ker.mpr hc.symm
    obtain ⟨u, hu⟩ := IsLocalization.map_units (R_212 prm) s
    have hrw : IsLocalization.mk' (R_212 prm) f s
        = algebraMap (R_212Base prm) (R_212 prm) f * (↑u⁻¹ : R_212 prm) :=
      (Units.eq_mul_inv_iff_mul_eq u).mpr (by rw [hu]; exact hspec)
    rw [hrw]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hfM)
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, RingHom.mem_ker, evM_212'_algebraMap]
    rw [M_212_eq_ker] at hf
    exact RingHom.mem_ker.mp hf

theorem ker_evQ'_eq_map :
    RingHom.ker (evQ_212' prm)
      = Ideal.map (algebraMap (R_212Base prm) (R_212 prm)) (Q_212 prm) := by
  refine le_antisymm ?_ ?_
  · intro r hr
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S_212 prm) r
    dsimp only
    have hspec := IsLocalization.mk'_spec (R_212 prm) f s
    have hfQ : f ∈ Q_212 prm := by
      have hc := congrArg (evQ_212' prm) hspec
      rw [map_mul, evQ_212'_algebraMap, evQ_212'_algebraMap,
        RingHom.mem_ker.mp hr, zero_mul] at hc
      rw [Q_212_eq_ker]
      exact RingHom.mem_ker.mpr hc.symm
    obtain ⟨u, hu⟩ := IsLocalization.map_units (R_212 prm) s
    have hrw : IsLocalization.mk' (R_212 prm) f s
        = algebraMap (R_212Base prm) (R_212 prm) f * (↑u⁻¹ : R_212 prm) :=
      (Units.eq_mul_inv_iff_mul_eq u).mpr (by rw [hu]; exact hspec)
    rw [hrw]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hfQ)
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, RingHom.mem_ker, evQ_212'_algebraMap]
    rw [Q_212_eq_ker] at hf
    exact RingHom.mem_ker.mp hf

/-- Every proper ideal of `R` is contained in one of the two maximal ideals. -/
theorem le_or_le_of_ne_top (I : Ideal (R_212 prm)) (h : I ≠ ⊤) :
    I ≤ RingHom.ker (evM_212' prm) ∨ I ≤ RingHom.ker (evQ_212' prm) := by
  rw [← Ideal.subset_union]
  intro x hx
  have hnu : ¬ IsUnit x := fun hu => h (Ideal.eq_top_of_isUnit_mem I hx hu)
  rw [isUnit_iff] at hnu
  rcases not_and_or.mp hnu with hc | hc
  · exact Or.inl (RingHom.mem_ker.mpr (not_not.mp hc))
  · exact Or.inr (RingHom.mem_ker.mpr (not_not.mp hc))

theorem ker_evM'_ne_top : RingHom.ker (evM_212' prm) ≠ ⊤ := by
  intro h
  have h1 : (1 : R_212 prm) ∈ RingHom.ker (evM_212' prm) := h ▸ Submodule.mem_top
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

theorem ker_evQ'_ne_top : RingHom.ker (evQ_212' prm) ≠ ⊤ := by
  intro h
  have h1 : (1 : R_212 prm) ∈ RingHom.ker (evQ_212' prm) := h ▸ Submodule.mem_top
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-! ### Descending the two filtrations to `R` -/

/-- `⋂ₙ (Q·R)ⁿ = 0`. -/
theorem sepQ_loc (x : R_212 prm)
    (h : ∀ n : ℕ, x ∈ (RingHom.ker (evQ_212' prm)) ^ n) : x = 0 := by
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S_212 prm) x
  dsimp only at h ⊢
  have hspec := IsLocalization.mk'_spec (R_212 prm) f s
  have hf : f = 0 := by
    refine sepQ_base prm f fun n => ?_
    rw [Q_212_eq_ker]
    refine mem_pow_ker_of_algebraMap_mem_map (B := R_212 prm) (S_212 prm) (evQ_212 prm)
      (secBase prm) (evQ_secBase prm) (fun t ht => evQ_212_ne_zero_of_mem_S prm ht) n f ?_
    rw [Ideal.map_pow, ← Q_212_eq_ker, ← ker_evQ'_eq_map, ← hspec]
    exact Ideal.mul_mem_right _ _ (h n)
  rw [hf]
  simp

/-- `⋂ₙ (M·R)ⁿ` consists of elements annihilated by a unit at `M`.  (It is *not* zero:
`a₀ = a₀b₀ⁿ` lies in every `(M·R)ⁿ`.) -/
theorem sepM_loc (x : R_212 prm)
    (h : ∀ n : ℕ, x ∈ (RingHom.ker (evM_212' prm)) ^ n) :
    ∃ t : R_212 prm, evM_212' prm t ≠ 0 ∧ t * x = 0 := by
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S_212 prm) x
  dsimp only at h ⊢
  have hspec := IsLocalization.mk'_spec (R_212 prm) f s
  have hfA : f ∈ Ideal.map (π_212 prm) (APoly prm) := by
    refine sepM_base prm f fun n => ?_
    rw [M_212_eq_ker]
    refine mem_pow_ker_of_algebraMap_mem_map (B := R_212 prm) (S_212 prm) (evM_212 prm)
      (secBase prm) (evM_secBase prm) (fun t ht => evM_212_ne_zero_of_mem_S prm ht) n f ?_
    rw [Ideal.map_pow, ← M_212_eq_ker, ← ker_evM'_eq_map, ← hspec]
    exact Ideal.mul_mem_right _ _ (h n)
  obtain ⟨m, hm⟩ := exists_annihilator prm f hfA
  refine ⟨algebraMap (R_212Base prm) (R_212 prm) (y_212 prm m - 1), ?_, ?_⟩
  · rw [evM_212'_algebraMap]
    have hy : evM_212 prm (y_212 prm m) = 0 := by simp [y_212]
    rw [map_sub, map_one, hy, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  · obtain ⟨u, hu⟩ := IsLocalization.map_units (R_212 prm) s
    have hkey : algebraMap (R_212Base prm) (R_212 prm) (y_212 prm m - 1)
        * IsLocalization.mk' (R_212 prm) f s * (↑u : R_212 prm) = 0 := by
      rw [hu, mul_assoc, hspec, ← map_mul, hm, map_zero]
    have := congrArg (fun z => z * (↑u⁻¹ : R_212 prm)) hkey
    simpa [mul_assoc] using this

end R_212

end DartLean
