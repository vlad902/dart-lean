module

public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.Slop.CSContinuous.QuasiContinuousIC
public import DartLean.Slop.RingProperties.P_168.Meta
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-! # Separating finite families of module endomorphisms

In a module of infinite uniform dimension, every finite family of
endomorphisms admits arbitrarily many nonzero submodules whose combined images
are independent. Maximize the number of independent operators on a common
submodule of infinite uniform dimension. Split this submodule into finitely
many independent parts of infinite uniform dimension. Each part can be
shrunk into the preimages of its maximal expansion:
any submodule disjoint from one of these preimages has finite uniform dimension,
since otherwise the corresponding operator could be added to the maximal family.
-/

namespace DartLean.SemilocalFPF

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

private theorem finite_map_iff {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) (hf : Function.Injective f)
    (V : Submodule R A) :
    HasFiniteUniformDimension R (V.map f) ↔ HasFiniteUniformDimension R V :=
  ⟨hasFiniteUniformDimension_congr (Submodule.equivMapOfInjective f hf V).symm,
    hasFiniteUniformDimension_congr (Submodule.equivMapOfInjective f hf V)⟩

private theorem finite_sup_of_disjoint {A B : Submodule R E} (hd : Disjoint A B)
    (hA : HasFiniteUniformDimension R A) (hB : HasFiniteUniformDimension R B) :
    HasFiniteUniformDimension R (A ⊔ B : Submodule R E) := by
  obtain ⟨e⟩ := InternalCancellation.nonempty_linearEquiv_prod_sup hd
  exact hasFiniteUniformDimension_congr e (hasFiniteUniformDimension_prod hA hB)

private theorem inf_infinite_of_finite_disjoint {V K : Submodule R E}
    (hV : ¬ HasFiniteUniformDimension R V)
    (hK : ∀ C : Submodule R E, C ≤ V → Disjoint C K → HasFiniteUniformDimension R C) :
    ¬ HasFiniteUniformDimension R (V ⊓ K : Submodule R E) := by
  let A := K.comap V.subtype
  obtain ⟨B, hAB, hess⟩ := exists_disjoint_sup_essential A
  have hmap : A.map V.subtype = V ⊓ K := Submodule.map_comap_subtype _ _
  have hB : HasFiniteUniformDimension R B := by
    apply (finite_map_iff V.subtype V.injective_subtype B).mp
    refine hK _ (by simpa using (LinearMap.map_le_range (f := V.subtype) (p := B))) ?_
    rw [Submodule.disjoint_def]
    rintro x ⟨y, hy, rfl⟩ hyK
    exact congrArg Subtype.val (Submodule.disjoint_def.mp hAB y (show y ∈ A from hyK) hy)
  intro hI
  have hA : HasFiniteUniformDimension R A :=
    (finite_map_iff V.subtype V.injective_subtype A).mp (hmap.symm ▸ hI)
  exact hV (FPFDeltaStar.hasFiniteUniformDimension_of_isEssential
    (finite_sup_of_disjoint hAB hA hB) (A ⊔ B).injective_subtype (by simpa using hess))

private theorem exists_indep_infinite (U : Submodule R E)
    (hU : ¬ HasFiniteUniformDimension R U) (n : ℕ) :
    ∃ V : Fin n → Submodule R E, (∀ i, V i ≤ U ∧ ¬ HasFiniteUniformDimension R (V i)) ∧
      iSupIndep V := by
  classical
  unfold HasFiniteUniformDimension at hU
  push Not at hU
  obtain ⟨Y, hY, hind⟩ := hU
  let B : Fin n → Submodule R U := fun i => ⨆ k : ℕ, Y (Nat.pair i k)
  have hB : iSupIndep B := by
    intro i
    let S : Fin n → Set ℕ := fun j => Set.range (fun k => Nat.pair j k)
    have hd : Disjoint (S i) {p | ∃ j : Fin n, j ≠ i ∧ p ∈ S j} := by
      rw [Set.disjoint_left]
      rintro p ⟨k, rfl⟩ ⟨j, hj, l, hl⟩
      exact hj (Fin.ext (Nat.pair_eq_pair.mp hl).1)
    apply (hind.disjoint_biSup_biSup hd).mono
    · exact iSup_le fun k => le_iSup₂ (f := fun p (_ : p ∈ S i) => Y p) _
        (Set.mem_range_self k)
    · refine iSup₂_le fun j hj => iSup_le fun k => ?_
      exact le_iSup₂ (f := fun p (_ : ∃ j : Fin n, j ≠ i ∧ p ∈ S j) => Y p) _
        ⟨j, hj, Set.mem_range_self k⟩
  refine ⟨fun i => (B i).map U.subtype, fun i => ⟨?_, ?_⟩,
    LinearMap.iSupIndep_map U.subtype U.injective_subtype hB⟩
  · simpa using (LinearMap.map_le_range (f := U.subtype) (p := B i))
  · intro hfin
    have hb := (finite_map_iff U.subtype U.injective_subtype (B i)).mp hfin
    let Z : ℕ → Submodule R (B i) := fun k => (Y (Nat.pair i k)).comap (B i).subtype
    have zmap (k : ℕ) : (Z k).map (B i).subtype = Y (Nat.pair i k) := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr (le_iSup (fun k => Y (Nat.pair i k)) k)]
    refine hb ⟨Z, fun k hz => hY _ (by rw [← zmap k, hz, Submodule.map_bot]), ?_⟩
    exact QuasiContIC.iSupIndep_comap (B i).subtype (B i).injective_subtype
      (hind.comp (f := fun k => Nat.pair i k) (fun _ _ e => (Nat.pair_eq_pair.mp e).2))

private theorem iSupIndep_expansion {I : Type*} (L : Finset (E →ₗ[R] E))
    {U : Submodule R E} {V : I → Submodule R E}
    (hV : ∀ i, V i ≤ U) (hind : iSupIndep V)
    (hL : L.SupIndep (fun t => U.map t))
    (hinj : ∀ t ∈ L, Function.Injective (t ∘ₗ U.subtype)) :
    iSupIndep (fun i => L.sup (fun t => (V i).map t)) := by
  classical
  let X : L → I → Submodule R E := fun t i => (V i).map t.val
  have hX (t : L) : iSupIndep (X t) := by
    have hm (i : I) : ((V i).comap U.subtype).map (t.val ∘ₗ U.subtype) = X t i := by
      rw [Submodule.map_comp, Submodule.map_comap_subtype, inf_eq_right.mpr (hV i)]
    rw [show X t = _ from funext fun i => (hm i).symm]
    exact LinearMap.iSupIndep_map _ (hinj t t.prop)
      (QuasiContIC.iSupIndep_comap U.subtype U.injective_subtype hind)
  have hflat : iSupIndep (fun p : Σ _ : L, I => X p.1 p.2) :=
    iSupIndep_sigma_of_le (iSupIndep_comp_coe_iff_supIndep.mpr hL) hX
      (fun _ i => Submodule.map_mono (hV i))
  intro i
  let S : Set (Σ _ : L, I) := {p | p.2 = i}
  have hd : Disjoint S Sᶜ := disjoint_compl_right
  refine (hflat.disjoint_biSup_biSup hd).mono ?_ ?_
  · exact Finset.sup_le fun t ht =>
      le_iSup₂ (f := fun p (_ : p ∈ S) => X p.1 p.2) ⟨⟨t, ht⟩, i⟩ rfl
  · refine iSup₂_le fun j hj => Finset.sup_le fun t ht => ?_
    exact le_iSup₂ (f := fun p (_ : p ∈ Sᶜ) => X p.1 p.2) ⟨⟨t, ht⟩, j⟩ hj

open scoped Classical in
/-- Finitely many endomorphisms of a module of infinite uniform dimension
admit arbitrarily many independent expansions of nonzero submodules. -/
theorem exists_indep_expansion (hInf : ¬ HasFiniteUniformDimension R E) (T : Finset (E →ₗ[R] E)) (n : ℕ) :
    ∃ V : Fin n → Submodule R E, (∀ i, V i ≠ ⊥) ∧
      iSupIndep (fun i => ⨆ t ∈ insert (LinearMap.id : E →ₗ[R] E) T, (V i).map t) := by
  classical
  let T₁ := insert (LinearMap.id : E →ₗ[R] E) T
  let Good : Finset (E →ₗ[R] E) → Prop := fun L =>
    ∃ U : Submodule R E, ¬ HasFiniteUniformDimension R U ∧
       L.SupIndep (fun t => U.map t) ∧ ∀ t ∈ L, Function.Injective (t ∘ₗ U.subtype)
  obtain ⟨L, hL, hmax⟩ := Finset.exists_max_image (T₁.powerset.filter Good) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      ⟨⊤, fun h => hInf (hasFiniteUniformDimension_congr Submodule.topEquiv h), by simp, by simp⟩⟩⟩
  obtain ⟨hLT, U, hU, hLind, hLinj⟩ := Finset.mem_filter.mp hL
  have hLT : L ⊆ T₁ := Finset.mem_powerset.mp hLT
  obtain ⟨V, hV, hVind⟩ := exists_indep_infinite U hU n
  let W : Fin n → Submodule R E := fun i => L.sup (fun t => (V i).map t)
  have hWind : iSupIndep W := iSupIndep_expansion L (fun i => (hV i).1) hVind hLind hLinj
  have hkeep (i : Fin n) (t : E →ₗ[R] E) (ht : t ∈ T₁) {C : Submodule R E}
      (hCV : C ≤ V i) (hC : Disjoint C ((W i).comap t)) :
      HasFiniteUniformDimension R C := by
    have hmap_le (t' : E →ₗ[R] E) (ht' : t' ∈ L) : C.map t' ≤ W i :=
      (Submodule.map_mono hCV).trans (Finset.le_sup (f := fun t' => (V i).map t') ht')
    by_contra hCInf
    have hnot : t ∉ L := by
      intro htL
      have hcbot := hC.eq_bot_of_le (Submodule.map_le_iff_le_comap.mp (hmap_le t htL))
      exact hCInf (hcbot.symm ▸ hasFiniteUniformDimension_of_subsingleton (R := R)
        (M := (⊥ : Submodule R E)))
    have hzero : ∀ x ∈ C, t x ∈ W i → x = 0 :=
      fun x hx hw => Submodule.disjoint_def.mp hC x hx hw
    have hd : Disjoint (C.map t) (L.sup (fun t' => C.map t')) := by
      rw [Submodule.disjoint_def]
      rintro _ ⟨x, hx, rfl⟩ hxW
      rw [hzero x hx (Finset.sup_le hmap_le hxW), map_zero]
    have hinj : Function.Injective (t ∘ₗ C.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      apply Subtype.ext
      apply hzero x x.prop
      change t (x : E) = 0 at hx
      rw [hx]
      exact (W i).zero_mem
    have hindC : L.SupIndep (fun t' => C.map t') :=
      hLind.mono (fun t' _ => Submodule.map_mono (hCV.trans (hV i).1))
    have hgood : Good (insert t L) := by
      refine ⟨C, hCInf, hindC.insert hd, fun t' ht' => ?_⟩
      rcases Finset.mem_insert.mp ht' with rfl | ht'
      · exact hinj
      · exact (hLinj t' ht').comp (Submodule.inclusion_injective (hCV.trans (hV i).1))
    have hn := hmax _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨ht, hLT⟩), hgood⟩)
    rw [Finset.card_insert_of_notMem hnot] at hn
    omega
  have hex (i : Fin n) (s : Finset (E →ₗ[R] E)) (hs : s ⊆ T₁) :
      ∃ C : Submodule R E, (C ≤ V i) ∧ ¬ HasFiniteUniformDimension R C ∧
        ∀ t ∈ s, C.map t ≤ W i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨V i, le_rfl, (hV i).2, by simp⟩
    | @insert t s ht ih =>
      obtain ⟨C, hCV, hC, hc⟩ := ih ((Finset.subset_insert _ _).trans hs)
      refine ⟨C ⊓ (W i).comap t, inf_le_left.trans hCV,
        inf_infinite_of_finite_disjoint hC fun D hDC => hkeep i t (hs (Finset.mem_insert_self ..))
          (hDC.trans hCV), fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Submodule.map_le_iff_le_comap.mpr inf_le_right
      · exact (Submodule.map_mono inf_le_left).trans (hc _ hv)
  choose C hCV hC hCW using fun i => hex i T₁ (Finset.Subset.rfl)
  refine ⟨C, fun i h0 => hC i (h0.symm ▸ hasFiniteUniformDimension_of_subsingleton (R := R)
    (M := (⊥ : Submodule R E))), hWind.mono fun i => ?_⟩
  exact iSup₂_le (hCW i)

end DartLean.SemilocalFPF
