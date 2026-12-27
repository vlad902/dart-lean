module

public import DartLean.Slop.Endomorphism.EndSmulRightAtom
public import DartLean.Slop.Endomorphism.EndFiniteRank

@[expose] public section

namespace DartLean

/-! # Computing socles of rings of operators

Two reusable routes to an explicit value of `Ring.socle`:

* **Division quotient** (`mem_socle_iff_of_exists_mul_sub_one`): if every element of a set `P`
  lies in the socle, and every element outside `P` is left invertible modulo `P`, then the socle is
  exactly `P` — unless the ring is semisimple.  (A non-`P` element of the socle would put `1` in the
  socle.)  This serves rings of the shape "scalars + an ideal of finite-rank operators".

* **Subrings of `End_K(ι →₀ K)` containing the rank-one maps** (`socle_le_of_rowRankOne` and its
  right-hand twin `socle_op_le_of_rowRankOne`): a minimal one-sided ideal contains a nonzero
  rank-one map, hence consists of rank-one maps `ψ ⊗ u` in which `ψ` is a row of an element of the
  ring (left ideals) or `u` a column of one (right ideals).  Together with the decompositions
  `mem_of_finite_columns` (a matrix with finitely many nonzero columns is a sum of single-column
  maps) and `mem_of_fg_range` (a finite-rank operator is a sum of rank-one maps) this computes the
  socle on both sides; `End_mem_socle_iff` / `End_op_mem_socle_iff` do it for `End_K(ι →₀ K)`
  itself: the socle is the ideal of finite-rank operators.
-/

section QuasiInverse

variable {A : Type*} [Ring A]

/-- **The socle of a ring with a "division quotient".**  If `P x → x ∈ soc(A)`, and each `x` with
`¬ P x` has some `y` with `P (y x - 1)`, then `soc(A) = P` as soon as `A` is not semisimple. -/
theorem mem_socle_iff_of_exists_mul_sub_one {P : A → Prop}
    (hsoc : ∀ x, P x → x ∈ Ring.socle A) (hinv : ∀ x, ¬ P x → ∃ y, P (y * x - 1))
    (hns : ¬ IsSemisimpleRing A) (x : A) : x ∈ Ring.socle A ↔ P x := by
  refine ⟨fun hx => ?_, hsoc x⟩
  by_contra hPx
  obtain ⟨y, hy⟩ := hinv x hPx
  have h1 : (1 : A) ∈ Ring.socle A := by
    have := Submodule.sub_mem _ (Ideal.mul_mem_left _ y hx) (hsoc _ hy)
    rwa [sub_sub_cancel] at this
  exact hns ((socle_eq_top_iff_isSemisimpleRing A).mp ((Ideal.eq_top_iff_one _).mpr h1))

/-- The right-hand (`Aᵐᵒᵖ`) version of `mem_socle_iff_of_exists_mul_sub_one`: right inverses
modulo `P`. -/
theorem op_mem_socle_iff_of_exists_mul_sub_one {P : A → Prop}
    (hsoc : ∀ x, P x → MulOpposite.op x ∈ Ring.socle Aᵐᵒᵖ)
    (hinv : ∀ x, ¬ P x → ∃ y, P (x * y - 1))
    (hns : ¬ IsSemisimpleRing A) (x : A) : MulOpposite.op x ∈ Ring.socle Aᵐᵒᵖ ↔ P x :=
  mem_socle_iff_of_exists_mul_sub_one (P := fun z : Aᵐᵒᵖ => P z.unop)
    (fun z hz => hsoc z.unop hz)
    (fun z hz => by
      obtain ⟨y, hy⟩ := hinv z.unop hz
      exact ⟨MulOpposite.op y, by simpa using hy⟩)
    (fun h => hns (isSemisimpleRing_mulOpposite_iff.mp h)) (MulOpposite.op x)

end QuasiInverse

namespace EndFinsupp

section SubringSocle

variable {K ι : Type*} [Field K] {S : Type*} [Ring S] (φ : S →+* Module.End K (ι →₀ K))

theorem exists_apply_apply_ne_zero {f : Module.End K (ι →₀ K)} (hf : f ≠ 0) :
    ∃ v j, f v j ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hf (LinearMap.ext fun v => Finsupp.ext (hc v))

theorem exists_apply_single_ne_zero {f : Module.End K (ι →₀ K)} (hf : f ≠ 0) :
    ∃ k, f (Finsupp.single k 1) ≠ 0 := by
  by_contra hc
  push Not at hc
  refine hf (Finsupp.lhom_ext fun k b => ?_)
  rw [show Finsupp.single k b = b • Finsupp.single k (1 : K) by simp, map_smul, hc k]
  simp

/-- **Left socle of a subring of `End_K(ι →₀ K)` containing the rank-one maps.**  Every minimal left
ideal consists of maps `ψ ⊗ u` whose row `ψ` is a row of an element of the ring, so the socle lies
in any left ideal containing all of those. -/
theorem socle_le_of_rowRankOne (hinj : Function.Injective φ)
    (hrange : ∀ (i : ι) (w : ι →₀ K), rankOne i w ∈ Set.range φ) (I : Ideal S)
    (hI : ∀ (r f : S) (j : ι) (u : ι →₀ K),
      φ r = ((FunLike.evalLinearMap K (ι →₀ K) j).comp (φ f)).smulRight u → r ∈ I) :
    Ring.socle S ≤ I := by
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun L hL => ?_
  obtain ⟨f, hfL, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL.1
  have hφf : φ f ≠ 0 := fun h => hf0 (hinj (by rw [h, map_zero]))
  obtain ⟨v, j, hvj⟩ := exists_apply_apply_ne_zero hφf
  obtain ⟨c, hc⟩ := hrange j (Finsupp.single j 1)
  set ψ : (ι →₀ K) →ₗ[K] K := (FunLike.evalLinearMap K (ι →₀ K) j).comp (φ f) with hψ
  have hψ0 : ψ ≠ 0 := fun h => hvj (by
    have hv := LinearMap.congr_fun h v
    rw [hψ] at hv
    change (FunLike.evalLinearMap K (ι →₀ K) j) ((φ f) v) = 0 at hv
    rwa [FunLike.evalLinearMap_apply] at hv)
  have hcf : φ (c * f) = ψ.smulRight (Finsupp.single j 1) := by
    rw [map_mul, hc]
    exact LinearMap.ext fun w => by simp [hψ, rankOne_apply, FunLike.evalLinearMap_apply]
  have hcf0 : c * f ≠ 0 := fun h => smulRight_ne_zero hψ0
    (Finsupp.single_ne_zero.mpr one_ne_zero) (by rw [← hcf, h, map_zero])
  rw [← eq_span_of_isAtom hL (Ideal.mul_mem_left _ c hfL) hcf0]
  intro x hx
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine hI _ f j (φ d (Finsupp.single j 1)) ?_
  rw [smul_eq_mul, map_mul, hcf, mul_smulRight]

/-- **Right socle of a subring of `End_K(ι →₀ K)` containing the rank-one maps**, stated in
`Sᵐᵒᵖ`: every minimal right ideal consists of maps `ψ ⊗ u` with `ψ` a row of an element of the
ring and `u` a column of one. -/
theorem socle_op_le_of_rowRankOne (hinj : Function.Injective φ)
    (hrange : ∀ (i : ι) (w : ι →₀ K), rankOne i w ∈ Set.range φ) (I : Ideal Sᵐᵒᵖ)
    (hI : ∀ (r f : S) (j : ι) (u : ι →₀ K),
      φ r = ((FunLike.evalLinearMap K (ι →₀ K) j).comp (φ f)).smulRight u → MulOpposite.op r ∈ I) :
    Ring.socle Sᵐᵒᵖ ≤ I := by
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun L hL => ?_
  obtain ⟨F, hFL, hF0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL.1
  have hφf : φ F.unop ≠ 0 := fun h => hF0 (MulOpposite.unop_injective (hinj (by
    rw [h, MulOpposite.unop_zero, map_zero])))
  obtain ⟨k, hk⟩ := exists_apply_single_ne_zero hφf
  obtain ⟨c, hc⟩ := hrange k (Finsupp.single k 1)
  set u := φ F.unop (Finsupp.single k 1) with hu
  have hfc : φ (F.unop * c) = rankOne k u := by rw [map_mul, hc, mul_rankOne]
  have hg : MulOpposite.op (F.unop * c) ∈ L := by
    have : MulOpposite.op (F.unop * c) = MulOpposite.op c * F := by simp
    rw [this]
    exact Ideal.mul_mem_left _ _ hFL
  have hg0 : MulOpposite.op (F.unop * c) ≠ 0 := fun h => hk (by
    have h' : F.unop * c = 0 := by simpa using congrArg MulOpposite.unop h
    rw [← rankOne_eq_zero_iff (i := k), ← hfc, h', map_zero])
  rw [← eq_span_of_isAtom hL hg hg0]
  intro x hx
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have hx' : d • MulOpposite.op (F.unop * c) = MulOpposite.op (F.unop * c * d.unop) := by
    simp [smul_eq_mul]
  rw [hx']
  refine hI _ d.unop k u ?_
  rw [map_mul, hfc]
  exact LinearMap.ext fun w => by simp [rankOne_apply, FunLike.evalLinearMap_apply]

/-- **A rank-one map generates a minimal right ideal**, needing only the maps `ψ ⊗ w` with the
same row `ψ` (cf. `isAtom_span_smulRight_sub_op`, which asks for every rank-one map). -/
theorem isAtom_span_smulRight_sub_op_of_row (hinj : Function.Injective φ)
    {ρ : S} {ψ : (ι →₀ K) →ₗ[K] K} {u : ι →₀ K} (hψ : ψ ≠ 0) (hu : u ≠ 0)
    (hrangeψ : ∀ w : ι →₀ K, ψ.smulRight w ∈ Set.range φ)
    (hρ : φ ρ = ψ.smulRight u) :
    IsAtom (Ideal.span ({MulOpposite.op ρ} : Set Sᵐᵒᵖ)) := by
  refine isAtom_span_singleton (fun hc => ?_) (fun y hy hy0 => ?_)
  · have hρ0 : ρ = 0 := MulOpposite.op_injective (by rw [hc, MulOpposite.op_zero])
    rw [hρ0, map_zero] at hρ
    exact smulRight_ne_zero hψ hu hρ.symm
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy
    have hyunop : y.unop = ρ * c.unop := by
      have := congrArg MulOpposite.unop hc
      simpa [smul_eq_mul] using this.symm
    have hφy : φ y.unop = (ψ.comp (φ c.unop)).smulRight u := by
      rw [hyunop, map_mul, hρ, smulRight_mul]
    have hne : ψ.comp (φ c.unop) ≠ 0 := by
      intro h
      refine hy0 (MulOpposite.unop_injective (hinj ?_))
      rw [hφy, h, MulOpposite.unop_zero, map_zero]
      exact LinearMap.ext fun v => by simp
    obtain ⟨w, hw⟩ := exists_apply_eq_one_of_ne_zero hne
    obtain ⟨d, hd⟩ := hrangeψ w
    refine Submodule.mem_span_singleton.2 ⟨MulOpposite.op d, MulOpposite.unop_injective (hinj ?_)⟩
    have huno : (MulOpposite.op d • y).unop = y.unop * d := by
      simp [smul_eq_mul]
    rw [huno, map_mul, hd, hφy, smulRight_mul, MulOpposite.unop_op, hρ]
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.smulRight_apply, LinearMap.comp_apply]
    congr 1
    rw [map_smul, map_smul, smul_eq_mul, show ψ (φ (MulOpposite.unop c) w) = 1 from hw, mul_one]

/-- **A matrix with finitely many nonzero columns is a sum of single-column maps**: it lies in
every additive submonoid containing all `r` with `φ r = rankOne j w`. -/
theorem mem_of_finite_columns (hinj : Function.Injective φ)
    (hrange : ∀ (i : ι) (w : ι →₀ K), rankOne i w ∈ Set.range φ) (T : AddSubmonoid S)
    (hT : ∀ (r : S) (j : ι) (w : ι →₀ K), φ r = rankOne j w → r ∈ T) {x : S}
    (hx : {j | φ x (Finsupp.single j 1) ≠ 0}.Finite) : x ∈ T := by
  classical
  choose r hr using fun j => hrange j (φ x (Finsupp.single j 1))
  have hsum : x = ∑ j ∈ hx.toFinset, r j := by
    refine hinj ?_
    rw [map_sum]
    refine Finsupp.lhom_ext fun a b => ?_
    rw [show Finsupp.single a b = b • Finsupp.single a (1 : K) by simp, map_smul, map_smul]
    congr 1
    rw [LinearMap.sum_apply]
    simp only [hr, rankOne_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hja
      simp [Ne.symm hja]
    · intro ha
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at ha
      simp [ha]
  rw [hsum]
  exact T.sum_mem fun j _ => hT _ j _ (hr j)

/-- **A finite-rank operator is a sum of rank-one maps**: it lies in every additive submonoid
containing all `r` with `φ r = ψ ⊗ u`, provided the ring contains all rank-one maps. -/
theorem mem_of_fg_range (hinj : Function.Injective φ)
    (hrange : ∀ (θ : (ι →₀ K) →ₗ[K] K) (w : ι →₀ K), θ.smulRight w ∈ Set.range φ)
    (T : AddSubmonoid S)
    (hT : ∀ (r : S) (ψ : (ι →₀ K) →ₗ[K] K) (u : ι →₀ K), φ r = ψ.smulRight u → r ∈ T)
    {x : S} (hx : (LinearMap.range (φ x)).FG) : x ∈ T := by
  classical
  have : Module.Finite K (LinearMap.range (φ x)) := Module.Finite.iff_fg.mpr hx
  have : Module.Free K (LinearMap.range (φ x)) := Module.Free.of_basis (Module.Basis.ofVectorSpace K (LinearMap.range (φ x)))
  set b := Module.finBasis K (LinearMap.range (φ x))
  choose r hr using fun i =>
    hrange ((b.coord i).comp (φ x).rangeRestrict) (b i : ι →₀ K)
  have hsum : x = ∑ i, r i := by
    refine hinj ?_
    rw [map_sum]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    simp only [hr, LinearMap.smulRight_apply, LinearMap.comp_apply, Module.Basis.coord_apply]
    have h := b.sum_repr ((φ x).rangeRestrict v)
    have h2 := congrArg (Submodule.subtype _) h
    rw [map_sum] at h2
    simpa using h2.symm
  rw [hsum]
  exact T.sum_mem fun i _ => hT _ _ _ (hr i)

end SubringSocle

section FullEnd

variable {K ι : Type*} [Field K]

theorem range_smulRight_fg (ψ : (ι →₀ K) →ₗ[K] K) (u : ι →₀ K) :
    (LinearMap.range (ψ.smulRight u)).FG := by
  refine (Submodule.fg_span_singleton u).of_le ?_
  rintro _ ⟨v, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)

/-- **The left socle of `End_K(ι →₀ K)` is the ideal of finite-rank operators.** -/
theorem End_mem_socle_iff (f : Module.End K (ι →₀ K)) :
    f ∈ Ring.socle (Module.End K (ι →₀ K)) ↔ (LinearMap.range f).FG := by
  constructor
  · intro hf
    have := socle_le_of_rowRankOne (RingHom.id _) Function.injective_id
      (fun i w => ⟨rankOne i w, rfl⟩) (finiteRankIdeal K (ι →₀ K)).asIdeal
      (fun r _ _ u hr => by
        rw [TwoSidedIdeal.mem_asIdeal, mem_finiteRankIdeal]
        rw [RingHom.id_apply] at hr
        rw [hr]
        exact range_smulRight_fg _ u) hf
    rwa [TwoSidedIdeal.mem_asIdeal, mem_finiteRankIdeal] at this
  · intro hf
    refine mem_of_fg_range (RingHom.id _) Function.injective_id (fun θ w => ⟨θ.smulRight w, rfl⟩)
      (Ring.socle (Module.End K (ι →₀ K))).toAddSubmonoid (fun r ψ u hr => ?_) hf
    rw [RingHom.id_apply] at hr
    by_cases hψ : ψ = 0
    · rw [hr, hψ, show (0 : (ι →₀ K) →ₗ[K] K).smulRight u = 0 by ext; simp]
      exact zero_mem _
    by_cases hu : u = 0
    · rw [hr, hu, show ψ.smulRight (0 : ι →₀ K) = 0 by ext; simp]
      exact zero_mem _
    rw [hr]
    exact le_socle_of_isAtom (isAtom_span_smulRight hψ hu) (Ideal.mem_span_singleton_self _)

/-- **The right socle of `End_K(ι →₀ K)` is the ideal of finite-rank operators**, stated in
`End_K(ι →₀ K)ᵐᵒᵖ`. -/
theorem End_op_mem_socle_iff (f : Module.End K (ι →₀ K)) :
    MulOpposite.op f ∈ Ring.socle (Module.End K (ι →₀ K))ᵐᵒᵖ ↔ (LinearMap.range f).FG := by
  constructor
  · intro hf
    have := socle_op_le_of_rowRankOne (RingHom.id _) Function.injective_id
      (fun i w => ⟨rankOne i w, rfl⟩)
      (TwoSidedIdeal.asIdealOpposite (finiteRankIdeal K (ι →₀ K)))
      (fun r _ _ u hr => by
        rw [TwoSidedIdeal.mem_asIdealOpposite, MulOpposite.unop_op, mem_finiteRankIdeal]
        rw [RingHom.id_apply] at hr
        rw [hr]
        exact range_smulRight_fg _ u) hf
    rwa [TwoSidedIdeal.mem_asIdealOpposite, MulOpposite.unop_op, mem_finiteRankIdeal] at this
  · intro hf
    have hT : ∀ (r : Module.End K (ι →₀ K)) (ψ : (ι →₀ K) →ₗ[K] K) (u : ι →₀ K),
        r = ψ.smulRight u → MulOpposite.op r ∈ Ring.socle (Module.End K (ι →₀ K))ᵐᵒᵖ := by
      intro r ψ u hr
      by_cases hψ : ψ = 0
      · rw [hr, hψ, show (0 : (ι →₀ K) →ₗ[K] K).smulRight u = 0 by ext; simp,
          MulOpposite.op_zero]
        exact zero_mem _
      by_cases hu : u = 0
      · rw [hr, hu, show ψ.smulRight (0 : ι →₀ K) = 0 by ext; simp, MulOpposite.op_zero]
        exact zero_mem _
      rw [hr]
      exact le_socle_of_isAtom (isAtom_span_smulRight_op hψ hu) (Ideal.mem_span_singleton_self _)
    let T : AddSubmonoid (Module.End K (ι →₀ K)) :=
      { carrier := {r | MulOpposite.op r ∈ Ring.socle (Module.End K (ι →₀ K))ᵐᵒᵖ}
        add_mem' := fun ha hb => by
          simpa only [Set.mem_ofPred_eq, MulOpposite.op_add] using add_mem ha hb
        zero_mem' := by simp }
    exact mem_of_fg_range (S := Module.End K (ι →₀ K))
      (RingHom.id (Module.End K (ι →₀ K))) Function.injective_id
      (fun θ w => ⟨θ.smulRight w, rfl⟩) T (fun r ψ u hr => hT r ψ u hr) hf

end FullEnd

end EndFinsupp

/-- The elements whose image in `Sᵐᵒᵖ` lies in the right socle, as an additive submonoid of `S`. -/
def socleOpAddSubmonoid (S : Type*) [Ring S] : AddSubmonoid S where
  carrier := {r | MulOpposite.op r ∈ Ring.socle Sᵐᵒᵖ}
  add_mem' ha hb := by
    simpa only [Set.mem_ofPred_eq, MulOpposite.op_add] using add_mem ha hb
  zero_mem' := by simp

theorem mem_socleOpAddSubmonoid {S : Type*} [Ring S] {r : S} :
    r ∈ socleOpAddSubmonoid S ↔ MulOpposite.op r ∈ Ring.socle Sᵐᵒᵖ := Iff.rfl

namespace EndFinsupp

section SubringSocleMem

variable {K ι : Type*} [Field K] {S : Type*} [Ring S] (φ : S →+* Module.End K (ι →₀ K))

theorem lapply_ne_zero (j : ι) : (FunLike.evalLinearMap K (ι →₀ K) j : (ι →₀ K) →ₗ[K] K) ≠ 0 := fun h => by
  have h1 := LinearMap.congr_fun h (Finsupp.single j 1)
  change (FunLike.evalLinearMap K (ι →₀ K) j) (Finsupp.single j 1) = 0 at h1
  rw [FunLike.evalLinearMap_apply, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

/-- In a subring containing every rank-one map, a finite-rank element lies in the left socle. -/
theorem mem_socle_of_fg_range (hinj : Function.Injective φ)
    (hrange : ∀ (θ : (ι →₀ K) →ₗ[K] K) (w : ι →₀ K), θ.smulRight w ∈ Set.range φ)
    {x : S} (hx : (LinearMap.range (φ x)).FG) : x ∈ Ring.socle S := by
  refine mem_of_fg_range φ hinj hrange (Ring.socle S).toAddSubmonoid (fun r ψ u hr => ?_) hx
  by_cases h0 : ψ = 0 ∨ u = 0
  · have : r = 0 := hinj (by
      rw [hr, map_zero]
      rcases h0 with h | h <;> subst h <;> ext <;> simp)
    rw [this]
    exact zero_mem _
  push Not at h0
  exact le_socle_of_isAtom (isAtom_span_smulRight_sub φ hinj hrange h0.1 h0.2 hr)
    (Ideal.mem_span_singleton_self _)

/-- In a subring containing every rank-one map, a finite-rank element lies in the right socle. -/
theorem op_mem_socle_of_fg_range (hinj : Function.Injective φ)
    (hrange : ∀ (θ : (ι →₀ K) →ₗ[K] K) (w : ι →₀ K), θ.smulRight w ∈ Set.range φ)
    {x : S} (hx : (LinearMap.range (φ x)).FG) : MulOpposite.op x ∈ Ring.socle Sᵐᵒᵖ := by
  refine mem_of_fg_range φ hinj hrange (socleOpAddSubmonoid S) (fun r ψ u hr => ?_) hx
  rw [mem_socleOpAddSubmonoid]
  by_cases h0 : ψ = 0 ∨ u = 0
  · have : r = 0 := hinj (by
      rw [hr, map_zero]
      rcases h0 with h | h <;> subst h <;> ext <;> simp)
    rw [this, MulOpposite.op_zero]
    exact zero_mem _
  push Not at h0
  exact le_socle_of_isAtom (isAtom_span_smulRight_sub_op φ hinj hrange h0.1 h0.2 hr)
    (Ideal.mem_span_singleton_self _)

/-- In a subring containing the single-column maps, a matrix with finitely many nonzero columns
lies in the left socle. -/
theorem mem_socle_of_finite_columns (hinj : Function.Injective φ)
    (hrange : ∀ (i : ι) (w : ι →₀ K), rankOne i w ∈ Set.range φ)
    {x : S} (hx : {j | φ x (Finsupp.single j 1) ≠ 0}.Finite) : x ∈ Ring.socle S := by
  refine mem_of_finite_columns φ hinj hrange (Ring.socle S).toAddSubmonoid
    (fun r j w hr => ?_) hx
  by_cases hw : w = 0
  · have : r = 0 := hinj (by rw [hr, map_zero, hw]; exact rankOne_eq_zero_iff.mpr rfl)
    rw [this]
    exact zero_mem _
  exact le_socle_of_isAtom (isAtom_span_of_rankOne φ hinj hrange hw hr)
    (Ideal.mem_span_singleton_self _)

/-- In a subring containing the single-column maps, a matrix with finitely many nonzero columns
lies in the right socle. -/
theorem op_mem_socle_of_finite_columns (hinj : Function.Injective φ)
    (hrange : ∀ (i : ι) (w : ι →₀ K), rankOne i w ∈ Set.range φ)
    {x : S} (hx : {j | φ x (Finsupp.single j 1) ≠ 0}.Finite) :
    MulOpposite.op x ∈ Ring.socle Sᵐᵒᵖ := by
  refine mem_of_finite_columns φ hinj hrange (socleOpAddSubmonoid S) (fun r j w hr => ?_) hx
  rw [mem_socleOpAddSubmonoid]
  by_cases hw : w = 0
  · have : r = 0 := hinj (by rw [hr, map_zero, hw]; exact rankOne_eq_zero_iff.mpr rfl)
    rw [this, MulOpposite.op_zero]
    exact zero_mem _
  exact le_socle_of_isAtom (isAtom_span_smulRight_sub_op_of_row φ hinj (lapply_ne_zero j) hw
    (fun w' => hrange j w') hr) (Ideal.mem_span_singleton_self _)

end SubringSocleMem

end EndFinsupp

section SingularSocle

variable {R : Type*} [Ring R]

/-- An essential left ideal contains the whole left socle: it meets, hence contains, every minimal
left ideal. -/
theorem socle_le_of_isEssential {L : Ideal R} (hL : IsEssential L) : Ring.socle R ≤ L := by
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun A hA => ?_
  have hne : A ⊓ L ≠ ⊥ := by
    rw [inf_comm]
    exact hL A hA.1
  have h := hA.le_iff.mp (inf_le_left : A ⊓ L ≤ A)
  rcases h with h | h
  · exact absurd h hne
  · exact h ▸ inf_le_right

/-- **The left singular ideal of a ring with essential left socle** is the right annihilator of the
socle: `l(x)` is essential iff it contains the socle. -/
theorem mem_singularIdeal_iff_of_isEssential_socle (h : IsEssential (Ring.socle R)) (x : R) :
    x ∈ singularIdeal R ↔ ∀ s ∈ Ring.socle R, s * x = 0 := by
  rw [mem_singularIdeal]
  refine ⟨fun hx s hs => mem_leftAnnihilator_singleton.mp (socle_le_of_isEssential hx hs),
    fun hx => IsEssential.mono (fun s hs => mem_leftAnnihilator_singleton.mpr (hx s hs)) h⟩

end SingularSocle

/-! ### Triangular rings `[[A, N], [0, B]]` -/

namespace Triangular

section LeftDivision

variable {A B N : Type*} [DivisionRing A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

theorem mk_ne_zero_of_left {a : A} (ha : a ≠ 0) (b : B) (n : N) :
    (mk a b n : Triangular A B N) ≠ 0 := fun h =>
  ha (mk_eq_mk_iff.mp (h.trans (mk_zero_zero_zero (A := A) (B := B) (N := N)).symm)).1

/-- **Over a division ring `A`, the top row `[[A, N], [0, 0]]` lies in the left socle**: `R·[[a, 0],
[0, 0]] = [[A a, 0], [0, 0]]` and `R·[[0, n], [0, 0]] = [[0, A n], [0, 0]]` are minimal. -/
theorem mk_zero_mem_socle (a : A) (n : N) :
    (mk a 0 n : Triangular A B N) ∈ Ring.socle (Triangular A B N) := by
  have h1 : ∀ a : A, (mk a 0 0 : Triangular A B N) ∈ Ring.socle (Triangular A B N) := by
    intro a
    by_cases ha : a = 0
    · rw [ha, mk_zero_zero_zero]
      exact zero_mem _
    refine le_socle_of_isAtom (isAtom_span_singleton (mk_ne_zero_of_left ha 0 0)
      fun y hy hy0 => ?_) (Ideal.mem_span_singleton_self _)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [smul_eq_mul, mul_mk_zero, smul_zero] at hy0 ⊢
    have hra : r.fst.1 * a ≠ 0 := fun h => hy0 (by rw [h, mk_zero_zero_zero])
    refine Submodule.mem_span_singleton.2 ⟨mk (a * (r.fst.1 * a)⁻¹) 0 0, ?_⟩
    rw [smul_eq_mul, mul_mk_zero, fst_mk, smul_zero, inv_mul_cancel_right₀ hra]
  have h2 : ∀ n : N, (off n : Triangular A B N) ∈ Ring.socle (Triangular A B N) := by
    intro n
    by_cases hn : n = 0
    · rw [hn, off_zero]
      exact zero_mem _
    refine le_socle_of_isAtom (isAtom_span_singleton (fun h => hn (off_eq_zero_iff.mp h))
      fun y hy hy0 => ?_) (Ideal.mem_span_singleton_self _)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [smul_eq_mul, mul_off] at hy0 ⊢
    have hr : r.fst.1 ≠ 0 := fun h => hy0 (by rw [h, zero_smul, off_zero])
    refine Submodule.mem_span_singleton.2 ⟨mk (r.fst.1)⁻¹ 0 0, ?_⟩
    rw [smul_eq_mul, mul_off, fst_mk, smul_smul, inv_mul_cancel₀ hr, one_smul]
  have : (mk a 0 n : Triangular A B N) = mk a 0 0 + off n := by
    rw [off, mk_add_mk, add_zero, add_zero, zero_add]
  rw [this]
  exact add_mem (h1 a) (h2 n)

end LeftDivision

section RightDivision

variable {A B N : Type*} [Ring A] [DivisionRing B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

theorem mk_zero_left_mul (b : B) (p : Triangular A B N) :
    (mk 0 b 0 : Triangular A B N) * p = mk 0 (b * p.fst.2) 0 := by
  conv_lhs => rw [← mk_fst_snd p]
  rw [mk_mul_mk, zero_mul, zero_smul, smul_zero, add_zero]

/-- **Over a division ring `B`, the right column `[[0, N], [0, B]]` lies in the right socle**
(stated in the opposite ring): `[[0, 0], [0, b]]·R = [[0, 0], [0, b B]]` and
`[[0, n], [0, 0]]·R = [[0, n B], [0, 0]]` are minimal right ideals. -/
theorem op_mk_zero_mem_socle (b : B) (n : N) :
    MulOpposite.op (mk 0 b n : Triangular A B N) ∈ Ring.socle (Triangular A B N)ᵐᵒᵖ := by
  have h1 : ∀ b : B, MulOpposite.op (mk 0 b 0 : Triangular A B N) ∈
      Ring.socle (Triangular A B N)ᵐᵒᵖ := by
    intro b
    by_cases hb : b = 0
    · rw [hb, mk_zero_zero_zero, MulOpposite.op_zero]
      exact zero_mem _
    have hne : (mk 0 b 0 : Triangular A B N) ≠ 0 := fun h =>
      hb (mk_eq_mk_iff.mp (h.trans (mk_zero_zero_zero (A := A) (B := B) (N := N)).symm)).2.1
    refine le_socle_of_isAtom (isAtom_span_singleton (fun h => hne (by simpa using h))
      fun y hy hy0 => ?_) (Ideal.mem_span_singleton_self _)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hy' : r • MulOpposite.op (mk 0 b 0 : Triangular A B N) =
        MulOpposite.op (mk 0 (b * r.unop.fst.2) 0) := by
      rw [smul_eq_mul, ← mk_zero_left_mul]
      rfl
    rw [hy'] at hy0 ⊢
    have hc : b * r.unop.fst.2 ≠ 0 := fun h => hy0 (by rw [h, mk_zero_zero_zero,
      MulOpposite.op_zero])
    refine Submodule.mem_span_singleton.2
      ⟨MulOpposite.op (mk 0 ((b * r.unop.fst.2)⁻¹ * b) 0), ?_⟩
    rw [smul_eq_mul, ← MulOpposite.op_mul, mk_zero_left_mul, fst_mk, mul_inv_cancel_left₀ hc]
  have h2 : ∀ n : N, MulOpposite.op (off n : Triangular A B N) ∈
      Ring.socle (Triangular A B N)ᵐᵒᵖ := by
    intro n
    by_cases hn : n = 0
    · rw [hn, off_zero, MulOpposite.op_zero]
      exact zero_mem _
    refine le_socle_of_isAtom (isAtom_span_singleton
      (fun h => hn (off_eq_zero_iff.mp (by simpa using h))) fun y hy hy0 => ?_)
      (Ideal.mem_span_singleton_self _)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hy' : r • MulOpposite.op (off n : Triangular A B N) =
        MulOpposite.op (off ((MulOpposite.op r.unop.fst.2 : Bᵐᵒᵖ) • n)) := by
      rw [smul_eq_mul, ← off_mul]
      rfl
    rw [hy'] at hy0 ⊢
    have hr : r.unop.fst.2 ≠ 0 := fun h => hy0 (by
      rw [h, MulOpposite.op_zero, zero_smul, off_zero, MulOpposite.op_zero])
    refine Submodule.mem_span_singleton.2 ⟨MulOpposite.op (mk 0 (r.unop.fst.2)⁻¹ 0), ?_⟩
    rw [smul_eq_mul, ← MulOpposite.op_mul, off_mul, fst_mk, smul_smul, ← MulOpposite.op_mul,
      mul_inv_cancel₀ hr, MulOpposite.op_one, one_smul]
  have : (mk 0 b n : Triangular A B N) = mk 0 b 0 + off n := by
    rw [off, mk_add_mk, add_zero, add_zero, zero_add]
  rw [this, MulOpposite.op_add]
  exact add_mem (h1 b) (h2 n)

end RightDivision

end Triangular

/-! ### Socles along surjections, and the diagonal blocks of a triangular ring -/

/-- **A surjective ring homomorphism maps the left socle into the left socle**: the image of a
minimal left ideal `R l` is `0` or the minimal left ideal `S (f l)`. -/
theorem map_mem_socle_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) {x : R} (hx : x ∈ Ring.socle R) : f x ∈ Ring.socle S := by
  have key : Ring.socle R ≤ (Ring.socle S).comap f := by
    rw [socle_eq_sSup_atoms]
    refine sSup_le fun L hL l hl => ?_
    change f l ∈ Ring.socle S
    by_cases hfl : f l = 0
    · rw [hfl]
      exact zero_mem _
    refine le_socle_of_isAtom (isAtom_span_singleton hfl fun y hy hy0 => ?_)
      (Ideal.mem_span_singleton_self _)
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨r, rfl⟩ := hf s
    have hrl0 : r * l ≠ 0 := fun h => hy0 (by rw [smul_eq_mul, ← map_mul, h, map_zero])
    have hl' : l ∈ Ideal.span {r * l} :=
      (eq_span_of_isAtom hL (Ideal.mul_mem_left _ _ hl) hrl0).symm ▸ hl
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hl'
    refine Submodule.mem_span_singleton.2 ⟨f t, ?_⟩
    rw [smul_eq_mul, smul_eq_mul, ← map_mul, ← map_mul, ← smul_eq_mul, ht]
  exact key hx

namespace Triangular

variable {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- The projection `[[a, n], [0, b]] ↦ a`, a surjective ring homomorphism. -/
def fstFstRingHom : Triangular A B N →+* A :=
  (RingHom.fst A B).comp (TrivSqZeroExt.fstRingHom (A × B) (TriBimod A B N))

/-- The projection `[[a, n], [0, b]] ↦ b`, a surjective ring homomorphism. -/
def fstSndRingHom : Triangular A B N →+* B :=
  (RingHom.snd A B).comp (TrivSqZeroExt.fstRingHom (A × B) (TriBimod A B N))

theorem fstFstRingHom_apply (x : Triangular A B N) : fstFstRingHom x = x.fst.1 := rfl

theorem fstSndRingHom_apply (x : Triangular A B N) : fstSndRingHom x = x.fst.2 := rfl

theorem fstFstRingHom_surjective : Function.Surjective (fstFstRingHom (A := A) (B := B) (N := N)) :=
  fun a => ⟨mk a 0 0, by rw [fstFstRingHom_apply, fst_mk]⟩

theorem fstSndRingHom_surjective : Function.Surjective (fstSndRingHom (A := A) (B := B) (N := N)) :=
  fun b => ⟨mk 0 b 0, by rw [fstSndRingHom_apply, fst_mk]⟩

/-- The `A`-entry of an element of the left socle lies in the left socle of `A`. -/
theorem fst_fst_mem_socle {x : Triangular A B N} (hx : x ∈ Ring.socle (Triangular A B N)) :
    x.fst.1 ∈ Ring.socle A :=
  map_mem_socle_of_surjective fstFstRingHom fstFstRingHom_surjective hx

/-- The `B`-entry of an element of the left socle lies in the left socle of `B`. -/
theorem fst_snd_mem_socle {x : Triangular A B N} (hx : x ∈ Ring.socle (Triangular A B N)) :
    x.fst.2 ∈ Ring.socle B :=
  map_mem_socle_of_surjective fstSndRingHom fstSndRingHom_surjective hx

/-- The `A`-entry of an element of the right socle lies in the right socle of `A`. -/
theorem op_fst_fst_mem_socle {x : Triangular A B N}
    (hx : MulOpposite.op x ∈ Ring.socle (Triangular A B N)ᵐᵒᵖ) :
    MulOpposite.op x.fst.1 ∈ Ring.socle Aᵐᵒᵖ :=
  map_mem_socle_of_surjective (RingHom.op fstFstRingHom)
    (fun a => ⟨MulOpposite.op (mk a.unop 0 0), by simp [fstFstRingHom_apply]⟩) hx

/-- The `B`-entry of an element of the right socle lies in the right socle of `B`. -/
theorem op_fst_snd_mem_socle {x : Triangular A B N}
    (hx : MulOpposite.op x ∈ Ring.socle (Triangular A B N)ᵐᵒᵖ) :
    MulOpposite.op x.fst.2 ∈ Ring.socle Bᵐᵒᵖ :=
  map_mem_socle_of_surjective (RingHom.op fstSndRingHom)
    (fun b => ⟨MulOpposite.op (mk 0 b.unop 0), by simp [fstSndRingHom_apply]⟩) hx

theorem mk_zero_zero_mul_mk_zero_zero (a a' : A) :
    (mk a 0 0 : Triangular A B N) * mk a' 0 0 = mk (a * a') 0 0 := by
  rw [mk_mul_mk, mul_zero, smul_zero, smul_zero, add_zero]

/-- **The left socle of `A` sits in the top-left corner of the left socle**:
`R·[[a, 0], [0, 0]] = [[A a, 0], [0, 0]]` is a copy of the left ideal `A a`. -/
theorem mk_mem_socle_of_mem_socle {a : A} (ha : a ∈ Ring.socle A) :
    (mk a 0 0 : Triangular A B N) ∈ Ring.socle (Triangular A B N) := by
  let P : Ideal A :=
    { carrier := {a | (mk a 0 0 : Triangular A B N) ∈ Ring.socle (Triangular A B N)}
      add_mem' := fun {a a'} h h' => by
        simp only [Set.mem_ofPred_eq] at h h' ⊢
        simpa only [mk_add_mk, add_zero] using add_mem h h'
      zero_mem' := by simp
      smul_mem' := fun c a h => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at h ⊢
        rw [← mk_zero_zero_mul_mk_zero_zero]
        exact Ideal.mul_mem_left _ _ h }
  have key : Ring.socle A ≤ P := by
    rw [socle_eq_sSup_atoms]
    refine sSup_le fun L hL l hl => ?_
    simp only [P, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq]
    by_cases hl0 : l = 0
    · rw [hl0, mk_zero_zero_zero]
      exact zero_mem _
    have hne : (mk l 0 0 : Triangular A B N) ≠ 0 := fun h =>
      hl0 (mk_eq_mk_iff.mp (h.trans (mk_zero_zero_zero (A := A) (B := B) (N := N)).symm)).1
    refine le_socle_of_isAtom (isAtom_span_singleton hne fun y hy hy0 => ?_)
      (Ideal.mem_span_singleton_self _)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [smul_eq_mul, mul_mk_zero, smul_zero] at hy0 ⊢
    have hrl0 : r.fst.1 * l ≠ 0 := fun h => hy0 (by rw [h, mk_zero_zero_zero])
    have hl' : l ∈ Ideal.span {r.fst.1 * l} :=
      (eq_span_of_isAtom hL (Ideal.mul_mem_left _ _ hl) hrl0).symm ▸ hl
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hl'
    refine Submodule.mem_span_singleton.2 ⟨mk t 0 0, ?_⟩
    rw [smul_eq_mul, mk_zero_zero_mul_mk_zero_zero, ← smul_eq_mul, ht]
  exact key ha

/-- **The right socle of `A` sits in the top-left corner of the right socle**, provided the right
socle of `A` annihilates `N`: then `[[a, 0], [0, 0]]·R = [[a A, 0], [0, 0]]` is a copy of the
right ideal `a A`. -/
theorem op_mk_mem_socle_of_mem_socle
    (hN : ∀ a : A, MulOpposite.op a ∈ Ring.socle Aᵐᵒᵖ → ∀ m : N, a • m = 0) {a : A}
    (ha : MulOpposite.op a ∈ Ring.socle Aᵐᵒᵖ) :
    MulOpposite.op (mk a 0 0 : Triangular A B N) ∈ Ring.socle (Triangular A B N)ᵐᵒᵖ := by
  let P : Ideal Aᵐᵒᵖ :=
    { carrier := {α | MulOpposite.op (mk α.unop 0 0 : Triangular A B N) ∈
        Ring.socle (Triangular A B N)ᵐᵒᵖ}
      add_mem' := fun {α α'} h h' => by
        simp only [Set.mem_ofPred_eq] at h h' ⊢
        simpa only [MulOpposite.unop_add, ← MulOpposite.op_add, mk_add_mk,
          add_zero] using add_mem h h'
      zero_mem' := by simp
      smul_mem' := fun β α h => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, MulOpposite.unop_mul] at h ⊢
        rw [← mk_zero_zero_mul_mk_zero_zero, MulOpposite.op_mul]
        exact Ideal.mul_mem_left _ _ h }
  have key : Ring.socle Aᵐᵒᵖ ≤ P := by
    have hsoc := socle_eq_sSup_atoms Aᵐᵒᵖ
    intro α hα
    rw [hsoc] at hα
    revert α
    change sSup {p : Ideal Aᵐᵒᵖ | IsAtom p} ≤ P
    refine sSup_le fun L hL α hα => ?_
    simp only [P, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq]
    have hαsoc : MulOpposite.op α.unop ∈ Ring.socle Aᵐᵒᵖ := by
      rw [MulOpposite.op_unop]
      exact le_socle_of_isAtom hL hα
    by_cases hα0 : α = 0
    · rw [hα0, MulOpposite.unop_zero, mk_zero_zero_zero, MulOpposite.op_zero]
      exact zero_mem _
    have hne : MulOpposite.op (mk α.unop 0 0 : Triangular A B N) ≠ 0 := fun h => hα0 (by
      have h' := (mk_eq_mk_iff (A := A) (B := B) (N := N)).mp
        ((MulOpposite.op_eq_zero_iff _).mp h |>.trans mk_zero_zero_zero.symm)
      rw [← MulOpposite.op_unop α, h'.1, MulOpposite.op_zero])
    refine le_socle_of_isAtom (isAtom_span_singleton hne fun y hy hy0 => ?_)
      (Ideal.mem_span_singleton_self _)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hy' : r • MulOpposite.op (mk α.unop 0 0 : Triangular A B N) =
        MulOpposite.op (mk (α.unop * r.unop.fst.1) 0 0) := by
      rw [smul_eq_mul, ← MulOpposite.op_unop r, ← MulOpposite.op_mul, MulOpposite.unop_op]
      congr 1
      conv_lhs => rw [← mk_fst_snd r.unop]
      rw [mk_mul_mk, hN _ hαsoc, zero_mul, smul_zero, add_zero]
    rw [hy'] at hy0 ⊢
    have hr0 : α.unop * r.unop.fst.1 ≠ 0 := fun h => hy0 (by
      rw [h, mk_zero_zero_zero, MulOpposite.op_zero])
    have hmem : MulOpposite.op (α.unop * r.unop.fst.1) ∈ L := by
      rw [MulOpposite.op_mul, MulOpposite.op_unop]
      exact Ideal.mul_mem_left _ _ hα
    have hα' : α ∈ Ideal.span {MulOpposite.op (α.unop * r.unop.fst.1)} :=
      (eq_span_of_isAtom hL hmem (fun h => hr0
        (MulOpposite.op_injective (h.trans MulOpposite.op_zero.symm)))).symm ▸ hα
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hα'
    refine Submodule.mem_span_singleton.2 ⟨MulOpposite.op (mk t.unop 0 0), ?_⟩
    rw [smul_eq_mul, ← MulOpposite.op_mul, mk_zero_zero_mul_mk_zero_zero]
    congr 2
    have := congrArg MulOpposite.unop ht
    simpa [smul_eq_mul] using this
  exact key ha

end Triangular

/-! ### Singular ideals of a product -/

section ProdSingular

variable {R S : Type*} [Ring R] [Ring S]

theorem isEssential_leftAnnihilator_fst {a : R} {b : S}
    (h : IsEssential (leftAnnihilator {((a, b) : R × S)})) :
    IsEssential (leftAnnihilator {a}) := by
  intro K hK hbot
  have hK' : Ideal.prod K (⊥ : Ideal S) ≠ ⊥ := by
    obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    intro h0
    have hmem : ((k, 0) : R × S) ∈ Ideal.prod K (⊥ : Ideal S) :=
      (Ideal.mem_prod K ⊥).mpr ⟨hkK, Submodule.zero_mem _⟩
    rw [h0, Submodule.mem_bot, Prod.mk_eq_zero] at hmem
    exact hk0 hmem.1
  obtain ⟨y, ⟨hyl, hyK⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h _ hK')
  obtain ⟨hy1, hy2⟩ := (Ideal.mem_prod K ⊥).mp hyK
  rw [Submodule.mem_bot] at hy2
  have hy1ne : y.1 ≠ 0 := fun h1 => hy0 (Prod.ext h1 hy2)
  have hmem : y.1 ∈ leftAnnihilator {a} ⊓ K := ⟨mem_leftAnnihilator_singleton.mpr
    (congrArg Prod.fst (mem_leftAnnihilator_singleton.mp hyl)), hy1⟩
  rw [hbot] at hmem
  exact hy1ne ((Submodule.mem_bot _).mp hmem)

/-- **The left singular ideal of a product** is the product of the left singular ideals. -/
theorem mem_singularIdeal_prod (a : R) (b : S) :
    ((a, b) : R × S) ∈ singularIdeal (R × S) ↔ a ∈ singularIdeal R ∧ b ∈ singularIdeal S := by
  rw [mem_singularIdeal, mem_singularIdeal, mem_singularIdeal]
  constructor
  · intro h
    refine ⟨isEssential_leftAnnihilator_fst h, ?_⟩
    have h' : IsEssential (leftAnnihilator {((b, a) : S × R)}) := by
      have := h.orderIso (RingEquiv.prodComm (R := R) (S := S)).symm.idealComapOrderIso
      rwa [comap_leftAnnihilator, Set.image_singleton] at this
    exact isEssential_leftAnnihilator_fst h'
  · rintro ⟨ha, hb⟩
    refine isEssential_of_forall_exists_smul fun y hy => ?_
    by_cases hy1 : y.1 = 0
    · have hy2 : y.2 ≠ 0 := fun h2 => hy (Prod.ext hy1 h2)
      obtain ⟨z, ⟨hzl, hzK⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (hb (Ideal.span {y.2}) (by rwa [Ne, Ideal.span_singleton_eq_bot]))
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hzK
      refine ⟨((0 : R), r), ?_, ?_⟩
      · intro h0
        exact hz0 (by simpa [hy1] using congrArg Prod.snd h0)
      · rw [mem_leftAnnihilator_singleton]
        refine Prod.ext ?_ ?_
        · simp
        · simpa using mem_leftAnnihilator_singleton.mp hzl
    · obtain ⟨z, ⟨hzl, hzK⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (ha (Ideal.span {y.1}) (by rwa [Ne, Ideal.span_singleton_eq_bot]))
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hzK
      refine ⟨(r, (0 : S)), ?_, ?_⟩
      · intro h0
        exact hz0 (by simpa using congrArg Prod.fst h0)
      · rw [mem_leftAnnihilator_singleton]
        refine Prod.ext ?_ ?_
        · simpa using mem_leftAnnihilator_singleton.mp hzl
        · simp

end ProdSingular

/-! ### Socles of subrings of `End_K(V)` for an arbitrary vector space `V`

A subring `S ⊆ End_K(V)` (via an injective `φ`) whose socle is its ideal of finite-rank elements.
The hypotheses are phrased with a class `P` of *admissible* functionals: rank-one maps `ψ ⊗ u`
with `ψ` admissible lie in `S`, the coordinate functionals of the range of a finite-rank element
are admissible after composing with it, and `S` acts transitively on `V ∖ {0}`. -/

namespace EndSocle

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {S : Type*} [Ring S] (φ : S →+* Module.End K V)

theorem fg_range_mul_left (a b : Module.End K V) (hb : (LinearMap.range b).FG) :
    (LinearMap.range (a * b)).FG := by
  refine (hb.map a).of_le ?_
  rw [show a * b = a ∘ₗ b from rfl, LinearMap.range_comp]

theorem fg_range_mul_right (a b : Module.End K V) (ha : (LinearMap.range a).FG) :
    (LinearMap.range (a * b)).FG :=
  ha.of_le (by rw [show a * b = a ∘ₗ b from rfl]; exact LinearMap.range_comp_le_range b a)

/-- The finite-rank elements of `S`, as a left ideal. -/
def frIdeal : Ideal S where
  carrier := {x | (LinearMap.range (φ x)).FG}
  zero_mem' := by simpa using Submodule.fg_bot
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    exact (ha.sup hb).of_le (LinearMap.range_add_le _ _)
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hx ⊢
    exact fg_range_mul_left _ _ hx

/-- The finite-rank elements of `S`, as a right ideal (a left ideal of `Sᵐᵒᵖ`). -/
def frIdealOp : Ideal Sᵐᵒᵖ where
  carrier := {x | (LinearMap.range (φ x.unop)).FG}
  zero_mem' := by simpa using Submodule.fg_bot
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, MulOpposite.unop_add, map_add] at ha hb ⊢
    exact (ha.sup hb).of_le (LinearMap.range_add_le _ _)
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, MulOpposite.unop_mul, map_mul] at hx ⊢
    exact fg_range_mul_right _ _ hx

/-- **The left socle consists of finite-rank elements** as soon as every nonzero vector is moved
off zero by some finite-rank element of `S`. -/
theorem fg_range_of_mem_socle (hinj : Function.Injective φ)
    (h1 : ∀ w : V, w ≠ 0 → ∃ c : S, φ c w ≠ 0 ∧ (LinearMap.range (φ c)).FG)
    {x : S} (hx : x ∈ Ring.socle S) : (LinearMap.range (φ x)).FG := by
  suffices Ring.socle S ≤ frIdeal φ from this hx
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun L hL => ?_
  obtain ⟨f, hfL, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL.1
  obtain ⟨v, hv⟩ : ∃ v, φ f v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf0 (hinj (by rw [map_zero]; exact LinearMap.ext hc))
  obtain ⟨c, hc, hcfg⟩ := h1 _ hv
  have hcf0 : c * f ≠ 0 := fun h => hc (by
    have := LinearMap.congr_fun (congrArg φ h) v
    simpa using this)
  rw [← eq_span_of_isAtom hL (Ideal.mul_mem_left _ c hfL) hcf0]
  intro y hy
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hy
  change (LinearMap.range (φ (d * (c * f)))).FG
  rw [← mul_assoc, map_mul]
  exact fg_range_mul_right _ _ (by rw [map_mul]; exact fg_range_mul_left _ _ hcfg)

/-- **The right socle consists of finite-rank elements** as soon as every vector lies in the range
of some finite-rank element of `S`. -/
theorem fg_range_of_op_mem_socle (hinj : Function.Injective φ)
    (h2 : ∀ w : V, ∃ c : S, w ∈ LinearMap.range (φ c) ∧ (LinearMap.range (φ c)).FG)
    {x : S} (hx : MulOpposite.op x ∈ Ring.socle Sᵐᵒᵖ) : (LinearMap.range (φ x)).FG := by
  suffices Ring.socle Sᵐᵒᵖ ≤ frIdealOp φ from this hx
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun L hL => ?_
  obtain ⟨F, hFL, hF0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL.1
  obtain ⟨w, hw⟩ : ∃ w, φ F.unop w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hF0 (MulOpposite.unop_injective (hinj (by
      rw [MulOpposite.unop_zero, map_zero]; exact LinearMap.ext hc)))
  obtain ⟨c, ⟨v, hv⟩, hcfg⟩ := h2 w
  have hg : MulOpposite.op (F.unop * c) ∈ L := by
    rw [show MulOpposite.op (F.unop * c) = MulOpposite.op c * F by simp]
    exact Ideal.mul_mem_left _ _ hFL
  have hg0 : MulOpposite.op (F.unop * c) ≠ 0 := fun h => hw (by
    have h' : F.unop * c = 0 := by simpa using congrArg MulOpposite.unop h
    have := LinearMap.congr_fun (congrArg φ h') v
    rw [map_mul, mul_apply_eq_comp, hv] at this
    simpa using this)
  rw [← eq_span_of_isAtom hL hg hg0]
  intro y hy
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hy
  change (LinearMap.range (φ (d • MulOpposite.op (F.unop * c)).unop)).FG
  rw [smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op, map_mul, map_mul]
  exact fg_range_mul_right _ _ (fg_range_mul_left _ _ hcfg)

theorem exists_apply_eq_one {ψ : V →ₗ[K] K} (hψ : ψ ≠ 0) : ∃ w : V, ψ w = 1 := by
  obtain ⟨w, hw⟩ : ∃ w, ψ w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hψ (LinearMap.ext hc)
  exact ⟨(ψ w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩

variable (P : (V →ₗ[K] K) → Prop)

/-- A rank-one element `ψ ⊗ u` (`ψ` admissible) generates a minimal left ideal when `S` acts
transitively on the nonzero vectors. -/
theorem isAtom_span_smulRight (hinj : Function.Injective φ)
    (htrans : ∀ w : V, w ≠ 0 → ∀ t : V, ∃ d : S, φ d w = t)
    {r : S} {ψ : V →ₗ[K] K} {u : V} (hψ : ψ ≠ 0) (hu : u ≠ 0) (hr : φ r = ψ.smulRight u) :
    IsAtom (Ideal.span ({r} : Set S)) := by
  refine isAtom_span_singleton (fun h => DartLean.EndFinsupp.smulRight_ne_zero hψ hu (by rw [← hr, h, map_zero]))
    (fun y hy hy0 => ?_)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hφy : φ (c • r) = ψ.smulRight (φ c u) := by
    rw [smul_eq_mul, map_mul, hr]
    ext v
    simp
  have hcu : φ c u ≠ 0 := fun h => hy0 (hinj (by
    rw [hφy, h, map_zero]
    ext v
    simp))
  obtain ⟨d, hd⟩ := htrans _ hcu u
  refine Submodule.mem_span_singleton.2 ⟨d, hinj ?_⟩
  rw [smul_eq_mul, map_mul, hφy, hr]
  ext v
  simp [hd]

/-- A rank-one element `ψ ⊗ u` (`ψ` admissible) generates a minimal right ideal. -/
theorem isAtom_span_smulRight_op (hinj : Function.Injective φ)
    (hP : ∀ ψ, P ψ → ∀ u : V, ψ.smulRight u ∈ Set.range φ)
    {r : S} {ψ : V →ₗ[K] K} {u : V} (hψP : P ψ) (hψ : ψ ≠ 0) (hu : u ≠ 0)
    (hr : φ r = ψ.smulRight u) :
    IsAtom (Ideal.span ({MulOpposite.op r} : Set Sᵐᵒᵖ)) := by
  refine isAtom_span_singleton (fun h => DartLean.EndFinsupp.smulRight_ne_zero hψ hu (by
      rw [← hr, show r = 0 by simpa using congrArg MulOpposite.unop h, map_zero]))
    (fun y hy hy0 => ?_)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hφy : φ (c • MulOpposite.op r).unop = (ψ.comp (φ c.unop)).smulRight u := by
    rw [smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op, map_mul, hr]
    ext v
    simp
  have hne : ψ.comp (φ c.unop) ≠ 0 := fun h => hy0 (MulOpposite.unop_injective (hinj (by
    rw [hφy, h, MulOpposite.unop_zero, map_zero]
    ext v
    simp)))
  obtain ⟨w, hw⟩ := exists_apply_eq_one hne
  obtain ⟨d, hd⟩ := hP ψ hψP w
  refine Submodule.mem_span_singleton.2 ⟨MulOpposite.op d, MulOpposite.unop_injective (hinj ?_)⟩
  rw [smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op, map_mul, hφy, hd, MulOpposite.unop_op,
    hr]
  ext v
  simp only [mul_apply_eq_comp, LinearMap.smulRight_apply, LinearMap.comp_apply, map_smul]
  rw [show ψ (φ c.unop w) = 1 from hw, one_smul]

/-- **Finite-rank elements are sums of admissible rank-one elements**: a finite-rank element lies
in every additive submonoid containing the rank-one elements `ψ ⊗ u` with `ψ` admissible. -/
theorem mem_of_fg_range' (hinj : Function.Injective φ)
    (hP : ∀ ψ, P ψ → ∀ u : V, ψ.smulRight u ∈ Set.range φ)
    (hPx : ∀ x : S, (LinearMap.range (φ x)).FG →
      ∀ χ : LinearMap.range (φ x) →ₗ[K] K, P (χ.comp (φ x).rangeRestrict))
    (T : AddSubmonoid S)
    (hT : ∀ (r : S) (ψ : V →ₗ[K] K) (u : V), P ψ → φ r = ψ.smulRight u → r ∈ T)
    {x : S} (hx : (LinearMap.range (φ x)).FG) : x ∈ T := by
  classical
  have : Module.Finite K (LinearMap.range (φ x)) := Module.Finite.iff_fg.mpr hx
  have : Module.Free K (LinearMap.range (φ x)) :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace K (LinearMap.range (φ x)))
  set b := Module.finBasis K (LinearMap.range (φ x))
  choose r hr using fun i =>
    hP _ (hPx x hx (b.coord i)) (b i : V)
  have hsum : x = ∑ i, r i := by
    refine hinj ?_
    rw [map_sum]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    simp only [hr, LinearMap.smulRight_apply, LinearMap.comp_apply, Module.Basis.coord_apply]
    have h := b.sum_repr ((φ x).rangeRestrict v)
    have h2 := congrArg (Submodule.subtype _) h
    rw [map_sum] at h2
    simpa using h2.symm
  rw [hsum]
  exact T.sum_mem fun i _ => hT _ _ _ (hPx x hx (b.coord i)) (hr i)

/-- **Finite-rank elements lie in the left socle.** -/
theorem mem_socle_of_fg_range' (hinj : Function.Injective φ)
    (hP : ∀ ψ, P ψ → ∀ u : V, ψ.smulRight u ∈ Set.range φ)
    (hPx : ∀ x : S, (LinearMap.range (φ x)).FG →
      ∀ χ : LinearMap.range (φ x) →ₗ[K] K, P (χ.comp (φ x).rangeRestrict))
    (htrans : ∀ w : V, w ≠ 0 → ∀ t : V, ∃ d : S, φ d w = t)
    {x : S} (hx : (LinearMap.range (φ x)).FG) : x ∈ Ring.socle S := by
  refine mem_of_fg_range' φ P hinj hP hPx (Ring.socle S).toAddSubmonoid
    (fun r ψ u _ hr => ?_) hx
  by_cases h0 : ψ = 0 ∨ u = 0
  · have : r = 0 := hinj (by
      rw [hr, map_zero]
      rcases h0 with h | h <;> subst h <;> ext <;> simp)
    rw [this]
    exact zero_mem _
  push Not at h0
  exact le_socle_of_isAtom (isAtom_span_smulRight φ hinj htrans h0.1 h0.2 hr)
    (Ideal.mem_span_singleton_self _)

/-- **Finite-rank elements lie in the right socle.** -/
theorem op_mem_socle_of_fg_range' (hinj : Function.Injective φ)
    (hP : ∀ ψ, P ψ → ∀ u : V, ψ.smulRight u ∈ Set.range φ)
    (hPx : ∀ x : S, (LinearMap.range (φ x)).FG →
      ∀ χ : LinearMap.range (φ x) →ₗ[K] K, P (χ.comp (φ x).rangeRestrict))
    {x : S} (hx : (LinearMap.range (φ x)).FG) : MulOpposite.op x ∈ Ring.socle Sᵐᵒᵖ := by
  refine mem_of_fg_range' φ P hinj hP hPx (socleOpAddSubmonoid S)
    (fun r ψ u hψ hr => ?_) hx
  rw [mem_socleOpAddSubmonoid]
  by_cases h0 : ψ = 0 ∨ u = 0
  · have : r = 0 := hinj (by
      rw [hr, map_zero]
      rcases h0 with h | h <;> subst h <;> ext <;> simp)
    rw [this, MulOpposite.op_zero]
    exact zero_mem _
  push Not at h0
  exact le_socle_of_isAtom (isAtom_span_smulRight_op φ P hinj hP hψ h0.1 h0.2 hr)
    (Ideal.mem_span_singleton_self _)

end EndSocle

end DartLean
