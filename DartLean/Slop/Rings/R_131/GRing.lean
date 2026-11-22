module

public import DartLean.Slop.Excellence.FieldExcellent
public import DartLean.Slop.Rings.R_131.Spec

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_131

/-! # `RING_000131` is a G-ring: the local rings are essentially of finite type over a field -/

/-- `T'ᵢ ⊆ T`: the elements of `T` no monomial of which involves `xᵢ`. -/
def Tp (i : ℕ) : Subalgebra ℚ T131sub where
  carrier := {f : T131sub | ∀ m ∈ (f : MvPolynomial ℕ ℚ).support, m i = 0}
  mul_mem' := by
    intro f g hf hg m hm
    have hm' : m ∈ ((f : MvPolynomial ℕ ℚ) * (g : MvPolynomial ℕ ℚ)).support := by
      simpa using hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
    have h1 := hf a ha
    have h2 := hg b hb
    simp only [Finsupp.add_apply, h1, h2]
  add_mem' := by
    intro f g hf hg m hm
    have hm' : m ∈ ((f : MvPolynomial ℕ ℚ) + (g : MvPolynomial ℕ ℚ)).support := by
      simpa using hm
    rcases Finset.mem_union.mp (Finsupp.support_add hm') with h | h
    · exact hf m h
    · exact hg m h
  algebraMap_mem' := by
    intro r m hm
    have hm' : m ∈ (MvPolynomial.C r : MvPolynomial ℕ ℚ).support := by
      simpa [MvPolynomial.algebraMap_eq] using hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm'
    have hm0 : m = 0 := by by_contra h; simp [Ne.symm h] at hm'
    simp [hm0]

theorem mem_Tp {i : ℕ} {f : T131sub} :
    f ∈ Tp i ↔ ∀ m ∈ (f : MvPolynomial ℕ ℚ).support, m i = 0 := Iff.rfl

instance (i : ℕ) : IsDomain (Tp i) := inferInstance

/-- `Wᵢ`: the nonzero elements of `T'ᵢ`, viewed inside `T`. -/
noncomputable def W (i : ℕ) : Submonoid T131sub :=
  Submonoid.map (algebraMap (Tp i) T131sub) (nonZeroDivisors (Tp i))

/-- `Bᵢ = T[(T'ᵢ ∖ 0)⁻¹]`.

Deliberately a plain `def` rather than an `abbrev`: `Localization.AtPrime P` is *also* a
`Localization`, so a reducible `B` would make instance search unfold `W i =?= P.primeCompl`
on every `Algebra _ (Localization.AtPrime _)` goal downstream, which blows the synthesis budget.
Keeping `B` opaque and supplying its instances by hand keeps those searches fast. -/
def B (i : ℕ) : Type := Localization (W i)

noncomputable instance (i : ℕ) : CommRing (B i) :=
  inferInstanceAs (CommRing (Localization (W i)))

noncomputable instance (i : ℕ) : Algebra T131sub (B i) :=
  OreLocalization.instAlgebra

instance (i : ℕ) : IsLocalization (W i) (B i) :=
  inferInstanceAs (IsLocalization (W i) (Localization (W i)))

/-- `Fᵢ = Frac T'ᵢ`. -/
noncomputable abbrev F (i : ℕ) : Type := FractionRing (Tp i)

theorem mem_W {i : ℕ} {w : T131sub} (hw : w ∈ W i) : w ∈ Tp i ∧ w ≠ 0 := by
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  refine ⟨w₀.property, ?_⟩
  intro h
  exact (mem_nonZeroDivisors_iff_ne_zero.mp hw₀) (Subtype.ext h)


/-! ### `T` is generated over `ℚ` by the `xⱼ², xⱼ³`, viewed inside `T` itself -/

/-- The generators of `T`, as elements of `T`. -/
noncomputable def gensT : Set T131sub := ⋃ j : ℕ, ({Xsq j, Xcu j} : Set T131sub)

theorem image_gensT : T131sub.val '' gensT = ⋃ j : ℕ, ({(X j : MvPolynomial ℕ ℚ) ^ 2,
    (X j : MvPolynomial ℕ ℚ) ^ 3} : Set (MvPolynomial ℕ ℚ)) := by
  rw [gensT, Set.image_iUnion]
  exact Set.iUnion_congr fun j => by
    rw [Set.image_insert_eq, Set.image_singleton]
    rfl

/-- **`T = ℚ[{xⱼ², xⱼ³}]`, stated inside `T`.** -/
theorem adjoin_gensT : Algebra.adjoin ℚ gensT = (⊤ : Subalgebra ℚ T131sub) := by
  refine Subalgebra.map_injective (f := T131sub.val) Subtype.val_injective ?_
  rw [AlgHom.map_adjoin, image_gensT, Algebra.map_top, Subalgebra.range_val]
  rfl



/-! ### `Bᵢ` is an `Fᵢ`-algebra of finite type -/

/-! Instance-search hygiene: once `algebraFB` below is in scope, unguided search for the scalar
actions between `T'ᵢ`, `Fᵢ` and `Bᵢ` wanders into `Algebra.Generators.algebra` and unfolds
`T131sub` (an `Algebra.adjoin`) thousands of times, blowing the synthesis budget.  Pinning the
algebra structures — each *definitionally what search would have found* — keeps everything fast. -/

noncomputable instance (priority := 10000) algebraTpF (i : ℕ) : Algebra (Tp i) (F i) :=
  OreLocalization.instAlgebra

noncomputable instance (priority := 10000) smulTpF (i : ℕ) : SMul (Tp i) (F i) := Algebra.toSMul

noncomputable instance (priority := 10000) algebraTpB (i : ℕ) : Algebra (Tp i) (B i) :=
  OreLocalization.instAlgebra

noncomputable instance (priority := 10000) smulTpB (i : ℕ) : SMul (Tp i) (B i) := Algebra.toSMul

theorem isUnit_algebraMap_Tp {i : ℕ} (y : nonZeroDivisors (Tp i)) :
    IsUnit (algebraMap (Tp i) (B i) (y : Tp i)) := by
  have hmem : (algebraMap (Tp i) T131sub (y : Tp i)) ∈ W i :=
    Submonoid.mem_map.mpr ⟨(y : Tp i), y.property, rfl⟩
  exact IsLocalization.map_units (B i) ⟨_, hmem⟩

/-- Every nonzero element of `T'ᵢ` is invertible in `Bᵢ`, so `Bᵢ` is an `Fᵢ = Frac T'ᵢ`-algebra. -/
noncomputable instance algebraFB (i : ℕ) : Algebra (F i) (B i) :=
  (IsLocalization.lift (S := F i) (g := algebraMap (Tp i) (B i)) isUnit_algebraMap_Tp).toAlgebra

noncomputable instance (priority := 10000) smulFB (i : ℕ) : SMul (F i) (B i) := Algebra.toSMul

theorem algebraMap_F_B (i : ℕ) (x : Tp i) :
    algebraMap (F i) (B i) (algebraMap (Tp i) (F i) x) = algebraMap (Tp i) (B i) x :=
  IsLocalization.lift_eq (S := F i) isUnit_algebraMap_Tp x

instance isScalarTowerTpFB (i : ℕ) : IsScalarTower (Tp i) (F i) (B i) :=
  IsScalarTower.of_algebraMap_eq fun x => (algebraMap_F_B i x).symm

/-- The two generators `xᵢ², xᵢ³` of `Bᵢ` over `Fᵢ`. -/
noncomputable def gensB (i : ℕ) : Set (B i) :=
  {algebraMap T131sub (B i) (Xsq i), algebraMap T131sub (B i) (Xcu i)}

/-- `Fᵢ[xᵢ², xᵢ³] ⊆ Bᵢ`. -/
noncomputable def Adj (i : ℕ) : Subalgebra (F i) (B i) := Algebra.adjoin (F i) (gensB i)

theorem mem_Adj_of_mem_Tp {i : ℕ} {t : T131sub} (h : t ∈ Tp i) :
    algebraMap T131sub (B i) t ∈ Adj i := by
  have ht : algebraMap T131sub (B i) t
      = algebraMap (F i) (B i) (algebraMap (Tp i) (F i) ⟨t, h⟩) := by
    rw [algebraMap_F_B]
    rfl
  rw [ht]
  exact Subalgebra.algebraMap_mem _ _

theorem Xsq_mem_Tp {i j : ℕ} (h : j ≠ i) : Xsq j ∈ Tp i := by
  intro m hm
  rw [coe_Xsq, MvPolynomial.X_pow_eq_monomial] at hm
  have hm' : m = Finsupp.single j 2 := by
    simpa using MvPolynomial.support_monomial_subset hm
  subst hm'
  simp [h]

theorem Xcu_mem_Tp {i j : ℕ} (h : j ≠ i) : Xcu j ∈ Tp i := by
  intro m hm
  rw [coe_Xcu, MvPolynomial.X_pow_eq_monomial] at hm
  have hm' : m = Finsupp.single j 3 := by
    simpa using MvPolynomial.support_monomial_subset hm
  subst hm'
  simp [h]

/-- The `ℚ`-subalgebra of `T` of elements whose image in `Bᵢ` lies in `Fᵢ[xᵢ², xᵢ³]`. -/
noncomputable def preAdj (i : ℕ) : Subalgebra ℚ T131sub where
  carrier := {t : T131sub | algebraMap T131sub (B i) t ∈ Adj i}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact Subalgebra.mul_mem _ ha hb
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact Subalgebra.add_mem _ ha hb
  algebraMap_mem' := fun r => mem_Adj_of_mem_Tp ((Tp i).algebraMap_mem r)

/-- **Every element of `T` lands in `Fᵢ[xᵢ², xᵢ³]`**: the generators `xⱼ², xⱼ³` for `j ≠ i` lie in
`T'ᵢ`, hence in the image of `Fᵢ`, and for `j = i` they are the adjoined elements. -/
theorem algebraMap_mem_Adj (i : ℕ) (t : T131sub) : algebraMap T131sub (B i) t ∈ Adj i := by
  have hle : (⊤ : Subalgebra ℚ T131sub) ≤ preAdj i := by
    rw [← adjoin_gensT, Algebra.adjoin_le_iff]
    rintro g hg
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
    by_cases hji : j = i
    · subst hji
      rcases hj with rfl | hj
      · exact Algebra.subset_adjoin (by left; rfl)
      · rw [Set.mem_singleton_iff] at hj
        subst hj
        exact Algebra.subset_adjoin (by right; rfl)
    · rcases hj with rfl | hj
      · exact mem_Adj_of_mem_Tp (Xsq_mem_Tp hji)
      · rw [Set.mem_singleton_iff] at hj
        subst hj
        exact mem_Adj_of_mem_Tp (Xcu_mem_Tp hji)
  exact hle Algebra.mem_top

theorem algebraMap_Tp_B (i : ℕ) (x : Tp i) :
    algebraMap T131sub (B i) (algebraMap (Tp i) T131sub x) = algebraMap (Tp i) (B i) x := rfl

/-- **`Bᵢ = Fᵢ[xᵢ², xᵢ³]`.**  Numerators land in `Fᵢ[xᵢ², xᵢ³]` by `algebraMap_mem_Adj`, and every
denominator is already invertible inside `Fᵢ`. -/
theorem Adj_eq_top (i : ℕ) : Adj i = ⊤ := by
  refine eq_top_iff.mpr fun b _ => ?_
  obtain ⟨⟨t, w⟩, hb⟩ := IsLocalization.surj (M := W i) b
  dsimp only at hb
  obtain ⟨w₀, hw₀, hweq⟩ := Submonoid.mem_map.mp w.property
  obtain ⟨v, hv⟩ := (IsLocalization.map_units (F i) (⟨w₀, hw₀⟩ : nonZeroDivisors (Tp i))
    ).exists_right_inv
  have hprod : algebraMap T131sub (B i) (w : T131sub) * algebraMap (F i) (B i) v = 1 := by
    rw [← hweq, algebraMap_Tp_B, ← algebraMap_F_B, ← map_mul, hv, map_one]
  have hb' : b = algebraMap T131sub (B i) t * algebraMap (F i) (B i) v := by
    calc b = b * (algebraMap T131sub (B i) (w : T131sub) * algebraMap (F i) (B i) v) := by
            rw [hprod, mul_one]
      _ = (b * algebraMap T131sub (B i) (w : T131sub)) * algebraMap (F i) (B i) v := by ring
      _ = algebraMap T131sub (B i) t * algebraMap (F i) (B i) v := by rw [hb]
  rw [hb']
  exact Subalgebra.mul_mem _ (algebraMap_mem_Adj i t) (Subalgebra.algebraMap_mem _ v)

/-- **`Bᵢ` is of finite type over the field `Fᵢ = Frac T'ᵢ`**, generated by `xᵢ²` and `xᵢ³`. -/
theorem finiteType_B (i : ℕ) : Algebra.FiniteType (F i) (B i) := by
  classical
  refine ⟨⟨{algebraMap T131sub (B i) (Xsq i), algebraMap T131sub (B i) (Xcu i)}, ?_⟩⟩
  rw [← Adj_eq_top i, Adj, gensB]
  congr 1
  simp

/-- **`Bᵢ` is a G-ring** (Stacks 07PV: a finite-type algebra over a field is a G-ring). -/
theorem isGrothendieckRing_B (i : ℕ) : IsGrothendieckRing (B i) :=
  isGrothendieckRing_of_finiteType_field (K := F i) (B i) (finiteType_B i)

/-! ### Descent to the local rings of `R_131`

Every prime `P` of `R_131 = T_S` contracts to `⊥` or to some `pᵢ` (`prime_eq_p131`), and in either
case `Wᵢ` — the nonzero elements of `T'ᵢ` — avoids the contraction: an element of `T'ᵢ` involves no
`xᵢ` at all, so it is not divisible by `xᵢ`.  Hence `(R_131)_P` is a localization of `Bᵢ`. -/

/-- For every prime `P` of `R_131` there is an `i` with `Wᵢ ⊆ T ∖ (P ∩ T)`. -/
theorem exists_W_le_primeCompl (P : Ideal (Localization S_131)) [hP : P.IsPrime] :
    ∃ i : ℕ, W i ≤ (Ideal.comap (algebraMap T131sub (Localization S_131)) P).primeCompl := by
  have hq : (Ideal.comap (algebraMap T131sub (Localization S_131)) P).IsPrime :=
    Ideal.IsPrime.comap _
  by_cases hq0 : Ideal.comap (algebraMap T131sub (Localization S_131)) P = ⊥
  · refine ⟨0, fun w hw => ?_⟩
    change w ∉ Ideal.comap (algebraMap T131sub (Localization S_131)) P
    rw [hq0]
    simpa using (mem_W hw).2
  · have hqS : ∀ s ∈ S_131,
        s ∉ Ideal.comap (algebraMap T131sub (Localization S_131)) P := by
      intro s hs hmem
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hmem
        (IsLocalization.map_units (Localization S_131) (⟨s, hs⟩ : S_131)))
    obtain ⟨i, hi⟩ := prime_eq_p131 hq hqS hq0
    refine ⟨i, fun w hw => ?_⟩
    change w ∉ Ideal.comap (algebraMap T131sub (Localization S_131)) P
    rw [hi]
    intro hmem
    obtain ⟨hwT, hw0⟩ := mem_W hw
    rw [mem_p131, X_dvd_iff_support] at hmem
    have hne : (w : MvPolynomial ℕ ℚ) ≠ 0 := fun h => hw0 (Subtype.ext h)
    obtain ⟨m, hm⟩ := Finset.ne_empty_iff_nonempty.mp
      (fun hc => hne (MvPolynomial.support_eq_empty.mp hc))
    have h1 := hmem m hm
    have h2 := hwT m hm
    omega

/-- Pinned: `SMul ↥T131sub (Localization.AtPrime P)` is `Algebra.toSMul` on Mathlib's
`Algebra R (Localization.AtPrime p)` instance, but `SMul` has far too many candidate instances
for the search to get there within the default `synthInstance` budget, and it is needed on every
line of the descent below. -/
noncomputable instance (priority := 10000) smulT131AtPrime (P : Ideal (Localization S_131))
    [P.IsPrime] : SMul T131sub (Localization.AtPrime P) := Algebra.toSMul

/-- A local localization `L = T[M⁻¹]` of `T` that factors through a G-ring `B = T[W⁻¹]`
(`W ≤ M`) has geometrically regular formal fibres; stated abstractly to keep instance search
cheap. -/
private theorem hasGeometricallyRegularFormalFibers_of_submonoid_le {T : Type} [CommRing T]
    (W M : Submonoid T) (hle : W ≤ M) (B L : Type) [CommRing B] [Algebra T B]
    [IsLocalization W B] [CommRing L] [Algebra T L] [IsLocalization M L] [IsLocalRing L]
    (hB : IsGrothendieckRing B) : HasGeometricallyRegularFormalFibers L := by
  let : Algebra B L := IsLocalization.localizationAlgebraOfSubmonoidLe B L W M hle
  have : IsScalarTower T B L :=
    IsLocalization.localization_isScalarTower_of_submonoid_le B L W M hle
  have : IsLocalization (M.map (algebraMap T B)) L :=
    IsLocalization.isLocalization_of_submonoid_le B L W M hle
  exact (hB.of_isLocalization (M.map (algebraMap T B)) L).hasGeometricallyRegularFormalFibers

/-- **Every local ring of `R_131` has geometrically regular formal fibres.**

`(R_131)_P` is the localization of `T` at `T ∖ (P ∩ T)`
(`IsLocalization.isLocalization_atPrime_localization_atPrime`), and `Wᵢ ⊆ T ∖ (P ∩ T)`, so it is
also a localization of `Bᵢ = T[Wᵢ⁻¹]` (`IsLocalization.isLocalization_of_submonoid_le`).  `Bᵢ` is
a G-ring by `isGrothendieckRing_B`, hence so is `(R_131)_P`
(`IsGrothendieckRing.of_isLocalization`); being local, its formal fibres are then geometrically
regular. -/
theorem hasGeometricallyRegularFormalFibers_atPrime (P : Ideal (Localization S_131))
    [P.IsPrime] : HasGeometricallyRegularFormalFibers (Localization.AtPrime P) := by
  obtain ⟨i, hle⟩ := exists_W_le_primeCompl P
  have : IsLocalization.AtPrime (Localization.AtPrime P)
      (Ideal.comap (algebraMap T131sub (Localization S_131)) P) :=
    IsLocalization.isLocalization_atPrime_localization_atPrime S_131 P
  exact hasGeometricallyRegularFormalFibers_of_submonoid_le (W i) _ hle (B i)
    (Localization.AtPrime P) (isGrothendieckRing_B i)

end R_131

end DartLean
