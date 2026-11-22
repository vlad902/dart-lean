module

public import DartLean.Slop.ChainConditions.GoldieDimension

@[expose] public section

namespace DartLean

universe v

/-! # Uniform dimension: finite products, finite independent families, partial injections

Complements to `DartLean/Slop/ChainConditions/GoldieDimension.lean`:

* `IsUniformSubmodule.of_map` — uniformity reflects along an injective map;
* `hasFiniteUniformDimension_and_udim_of_uniform` — a uniform module has `udim = 1`;
* `hasFiniteUniformDimension_pi_and_udim` — `udim (Π i, Uᵢ) = ∑ i, udim Uᵢ` over a finite index
  type, for an arbitrary (dependent) family; `udim_pi_of_uniform` — `= card ι` for uniform `Uᵢ`;
* `hasIndepChain_finset` — a finite independent family of nonzero submodules is a chain;
* `HasIndepChain.map_of_disjoint_ker` — chains push forward along maps injective on them.
-/

section

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- Uniformity reflects along an injective linear map. -/
theorem IsUniformSubmodule.of_map {f : M →ₗ[R] N} (hf : Function.Injective f)
    {A : Submodule R M} (h : IsUniformSubmodule (A.map f)) : IsUniformSubmodule A := by
  refine ⟨(map_ne_bot_iff hf).mp h.1, fun K L hK hL hK0 hL0 hcon => ?_⟩
  refine h.2 (K.map f) (L.map f) (Submodule.map_mono hK) (Submodule.map_mono hL)
    ((map_ne_bot_iff hf).mpr hK0) ((map_ne_bot_iff hf).mpr hL0) ?_
  rw [← Submodule.map_inf _ hf, hcon, Submodule.map_bot]

/-- A uniform module has finite uniform dimension `1`. -/
theorem hasFiniteUniformDimension_and_udim_of_uniform
    (h : IsUniformSubmodule (⊤ : Submodule R M)) :
    HasFiniteUniformDimension R M ∧ udim R M = 1 := by
  have hs : IsUniformSum 1 (⊤ : Submodule R M) :=
    ⟨⊤, ⊥, h, rfl, disjoint_bot_right, (sup_bot_eq _).symm⟩
  exact ⟨hasFiniteUniformDimension_of_isUniformSum hs isEssential_top,
    (udim_eq_of_isUniformSum hs isEssential_top).trans Nat.cast_one⟩

/-- Chains push forward along a linear map whose kernel meets the chain's ambient submodule
trivially. -/
theorem HasIndepChain.map_of_disjoint_ker {f : M →ₗ[R] N} :
    ∀ {m : ℕ} {A : Submodule R M}, Disjoint (LinearMap.ker f) A → HasIndepChain m A →
      HasIndepChain m (A.map f) := by
  intro m
  induction m with
  | zero => intros; trivial
  | succ m ih =>
      rintro A hA ⟨V, W, hV0, hVA, hWA, hd, hW⟩
      refine ⟨V.map f, W.map f, ?_, Submodule.map_mono hVA, Submodule.map_mono hWA, ?_,
        ih (hA.mono_right hWA) hW⟩
      · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff V).mp hV0
        refine (Submodule.ne_bot_iff _).mpr ⟨f v, ⟨v, hv, rfl⟩, fun h => hv0 ?_⟩
        exact (Submodule.disjoint_def.mp hA) v h (hVA hv)
      · rw [Submodule.disjoint_def]
        rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
        have hk : v - w ∈ LinearMap.ker f := by
          rw [LinearMap.mem_ker, map_sub, hwv, sub_self]
        have hvw : v - w = 0 :=
          (Submodule.disjoint_def.mp hA) _ hk (sub_mem (hVA hv) (hWA hw))
        have hvW : v ∈ W := by rw [sub_eq_zero.mp hvw]; exact hw
        rw [(Submodule.disjoint_def.mp hd) v hv hvW, map_zero]

/-- Chains in `⊤` push forward along injective maps. -/
theorem HasIndepChain.top_of_injective {f : M →ₗ[R] N} (hf : Function.Injective f) {k : ℕ}
    (h : HasIndepChain k (⊤ : Submodule R M)) : HasIndepChain k (⊤ : Submodule R N) :=
  (h.map hf).mono le_top

/-- **A finite independent family of nonzero submodules is an independent chain.** -/
theorem hasIndepChain_finset {ι : Type*} {f : ι → Submodule R M} (hi : iSupIndep f)
    (s : Finset ι) (h0 : ∀ i ∈ s, f i ≠ ⊥) : HasIndepChain s.card (⨆ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => trivial
  | insert a s has ih =>
      rw [Finset.card_insert_of_notMem has]
      refine ⟨f a, ⨆ i ∈ s, f i, h0 a (Finset.mem_insert_self a s), ?_, ?_, ?_,
        ih fun i hi => h0 i (Finset.mem_insert_of_mem hi)⟩
      · exact le_biSup f (Finset.mem_insert_self a s)
      · exact iSup₂_mono' fun i hi => ⟨i, Finset.mem_insert_of_mem hi, le_rfl⟩
      · refine (hi a).mono_right (iSup₂_le fun i hi => ?_)
        exact le_iSup₂ (f := fun j (_ : j ≠ a) => f j) i (fun h => has (h ▸ hi))

end

section Pi

variable {R : Type*} [Ring R]

/-- `udim` of a `Fin k`-indexed product is the sum of the `udim`s. -/
theorem hasFiniteUniformDimension_pi_fin_and_udim_sum : ∀ {k : ℕ} (U : Fin k → Type v)
    [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)], (∀ i, HasFiniteUniformDimension R (U i)) →
    HasFiniteUniformDimension R (∀ i, U i) ∧ udim R (∀ i, U i) = ∑ i, udim R (U i)
  | 0, U, _, _, _ => ⟨hasFiniteUniformDimension_of_subsingleton, by
      rw [udim_eq_zero_of_subsingleton]; simp⟩
  | k + 1, U, _, _, h => by
      obtain ⟨ihfin, ihdim⟩ :=
        hasFiniteUniformDimension_pi_fin_and_udim_sum (fun i : Fin k => U i.succ)
          (fun i => h i.succ)
      let e := Fin.consLinearEquiv R U
      have hprod := hasFiniteUniformDimension_prod (h 0) ihfin
      refine ⟨hasFiniteUniformDimension_congr e hprod, ?_⟩
      rw [← udim_congr e, udim_prod (h 0) ihfin, ihdim, Fin.sum_univ_succ]

/-- **`udim` is additive over finite products**: `udim (Π i, Uᵢ) = ∑ i, udim Uᵢ`. -/
theorem hasFiniteUniformDimension_pi_and_udim {ι : Type*} [Fintype ι] (U : ι → Type v)
    [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
    (h : ∀ i, HasFiniteUniformDimension R (U i)) :
    HasFiniteUniformDimension R (∀ i, U i) ∧ udim R (∀ i, U i) = ∑ i, udim R (U i) := by
  let eι := (Fintype.equivFin ι).symm
  obtain ⟨hfin, hdim⟩ :=
    hasFiniteUniformDimension_pi_fin_and_udim_sum (fun j => U (eι j)) (fun j => h _)
  let e := LinearEquiv.piCongrLeft R U eι
  refine ⟨hasFiniteUniformDimension_congr e hfin, ?_⟩
  rw [← udim_congr e, hdim]
  exact Equiv.sum_comp eι (fun i => udim R (U i))

/-- A finite product of uniform modules has uniform dimension the number of factors. -/
theorem hasFiniteUniformDimension_pi_and_udim_of_uniform {ι : Type*} [Fintype ι]
    (U : ι → Type v) [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
    (h : ∀ i, IsUniformSubmodule (⊤ : Submodule R (U i))) :
    HasFiniteUniformDimension R (∀ i, U i) ∧ udim R (∀ i, U i) = Fintype.card ι := by
  obtain ⟨hfin, hdim⟩ := hasFiniteUniformDimension_pi_and_udim U
    (fun i => (hasFiniteUniformDimension_and_udim_of_uniform (h i)).1)
  refine ⟨hfin, ?_⟩
  rw [hdim, Finset.card_univ.symm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact Finset.sum_congr rfl fun i _ => (hasFiniteUniformDimension_and_udim_of_uniform (h i)).2

end Pi

end DartLean
