module

public import DartLean.Slop.Rings.R_196.UnitsV
public import DartLean.Slop.Rings.R_196.EmbeddingReduction

@[expose] public section

/-! # `R_196`, stream C: the unit lemma `A ∩ Wˣ = ℚˣ`

For `A = ℚ⟨x_ij, x'_ij⟩` and `W = A_Σ = V ⊔ V` (`EmbeddingReduction.lean`): if `f ∈ A` becomes a
unit in `W`, then `f` is a nonzero scalar (`eq_algebraMap_of_isUnit_toW_of_isDomain`).  This is
the following argument:

1. **Grading.** `Θ_W : W → W[T;T⁻¹]`, `x ↦ xT` (by the universal property of `A_Σ`; `X T` is
   invertible with inverse `X⁻¹ T⁻¹`).  Units of `D[T;T⁻¹]` over a domain `D` are monomials
   (`exists_eq_single_of_isUnit`, a two-unique-sums argument).  So all but one homogeneous
   component of `f` vanish in `W`, hence in `A` (`A ↪ W`): `f` is homogeneous of some degree `N`.
2. `N = 0`: `f` is a scalar.
3. `N ≠ 0`: fold `W → V^ℚ = V_{2,2} ⊗ ℚ` (`X, X' ↦ A`).  The image of `f` is a unit, hence a
   scalar (`VQ.eq_algebraMap_of_isUnit`, Cohn's valuation), but also homogeneous of degree `N` for
   the grading `Θ_V` of `V^ℚ` (`a ↦ aT`, `b ↦ bT⁻¹`); a nonzero scalar has degree `0`.

Hypotheses on `W`: `IsDomain W` (for step 1) **and `Function.Injective toW`** (for "hence in
`A`").  The latter is not a consequence of `IsDomain W` alone, but it is cheap: it needs only
that `X`, `X'` are full, so that `ι : W → 𝔉` exists, since `ι ∘ toW` is the embedding `A ↪ 𝔉`
(`toW_injective_of_isFull`).
-/

namespace DartLean.FreeField.R196.Units

open DartLean DartLean.FreeField DartLean.FreeField.R196 AddMonoidAlgebra

/-! ## Units of `D[T;T⁻¹]` over a domain are monomials -/

theorem exists_eq_single_of_isUnit {D : Type*} [Ring D] [IsDomain D]
    {p : AddMonoidAlgebra D ℤ} (hp : IsUnit p) : ∃ (N : ℤ) (w : D), p = single N w := by
  classical
  obtain ⟨q, hpq⟩ : ∃ q, p * q = 1 := ⟨↑hp.unit⁻¹, hp.mul_val_inv⟩
  have hp0 : p ≠ 0 := by rintro rfl; simp at hpq
  have hq0 : q ≠ 0 := by rintro rfl; simp at hpq
  have hA : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 (by simpa using hp0)
  have hB : q.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 (by simpa using hq0)
  have key : ∀ a b, a ∈ p.coeff.support → b ∈ q.coeff.support →
      UniqueAdd p.coeff.support q.coeff.support a b → a + b = 0 := by
    intro a b ha hb hu
    have h := coeff_mul_add_of_uniqueAdd hu
    rw [hpq] at h
    by_contra hne
    rw [one_def, coeff_single, Finsupp.single_eq_of_ne hne] at h
    exact mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb) h.symm
  have hcard : p.coeff.support.card = 1 := by
    by_contra hne
    have h1 : 1 < p.coeff.support.card * q.coeff.support.card := by
      have := hA.card_pos; have := hB.card_pos
      calc 1 < p.coeff.support.card := by omega
        _ ≤ _ := Nat.le_mul_of_pos_right _ this
    obtain ⟨p1, hp1, p2, hp2, hne12, hu1, hu2⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card h1
    rw [Finset.mem_product] at hp1 hp2
    have e1 := key _ _ hp1.1 hp1.2 hu1
    have e2 := key _ _ hp2.1 hp2.2 hu2
    have := hu1 hp2.1 hp2.2 (by rw [e1, e2])
    exact hne12 (Prod.ext this.1 this.2).symm
  obtain ⟨N, hN⟩ := Finset.card_eq_one.1 hcard
  refine ⟨N, p.coeff N, ?_⟩
  rw [← coeff_inj, coeff_single]
  exact (Finsupp.support_eq_singleton.1 hN).2

/-! ## The grading of `A = ℚ⟨x_1, …, x_8⟩` -/

/-- The free monoid on the eight generators. -/
abbrev FM : Type := FreeMonoid (Fin 8)

/-- `A ≅ ℚ[FM]`. -/
noncomputable abbrev e8 : A8 ≃ₐ[ℚ] MonoidAlgebra ℚ FM := FreeAlgebra.equivMonoidAlgebraFreeMonoid

theorem e8_ι (k : Fin 8) : e8 (FreeAlgebra.ι ℚ k) = MonoidAlgebra.of ℚ FM (FreeMonoid.of k) := by
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]

/-- `w ↦ w · T^{|w|}`. -/
noncomputable def gradeHom : FM →* AddMonoidAlgebra A8 ℤ where
  toFun w := single (w.toList.length : ℤ) (e8.symm (MonoidAlgebra.of ℚ FM w))
  map_one' := by rw [FreeMonoid.toList_one, List.length_nil, Nat.cast_zero, map_one, map_one, one_def]
  map_mul' v w := by
    rw [single_mul_single, FreeMonoid.toList_mul, List.length_append, Nat.cast_add, ← map_mul, ← map_mul]

/-- The grading `Θ_A : A → A[T;T⁻¹]`, `x_k ↦ x_k T`. -/
noncomputable def ΘA : A8 →ₐ[ℚ] AddMonoidAlgebra A8 ℤ :=
  (MonoidAlgebra.lift ℚ (AddMonoidAlgebra A8 ℤ) FM gradeHom).comp e8.toAlgHom

theorem ΘA_apply (f : A8) :
    ΘA f = MonoidAlgebra.lift ℚ (AddMonoidAlgebra A8 ℤ) FM gradeHom (e8 f) := rfl

theorem ΘA_ι (k : Fin 8) : ΘA (FreeAlgebra.ι ℚ k) = single 1 (FreeAlgebra.ι ℚ k) := by
  rw [ΘA_apply, e8_ι, MonoidAlgebra.lift_of]
  change single ((FreeMonoid.of k).toList.length : ℤ) (e8.symm (MonoidAlgebra.of ℚ FM (FreeMonoid.of k))) = _
  rw [← e8_ι, AlgEquiv.symm_apply_apply, FreeMonoid.toList_of, List.length_singleton, Nat.cast_one]

/-- The words of length `n`. -/
noncomputable def proj (n : ℤ) (m : MonoidAlgebra ℚ FM) : MonoidAlgebra ℚ FM :=
  MonoidAlgebra.ofCoeff (m.coeff.filter fun w => (w.toList.length : ℤ) = n)

theorem coeff_ΘA_symm (n : ℤ) (m : MonoidAlgebra ℚ FM) :
    (ΘA (e8.symm m)).coeff n = e8.symm (proj n m) := by
  classical
  rw [ΘA_apply, AlgEquiv.apply_symm_apply]
  induction m using MonoidAlgebra.induction_on with
  | of w =>
    rw [MonoidAlgebra.lift_of]
    change (single (w.toList.length : ℤ) _).coeff n = _
    have hof : (MonoidAlgebra.of ℚ FM w).coeff = Finsupp.single w 1 := rfl
    by_cases h : (w.toList.length : ℤ) = n
    · rw [proj, hof, Finsupp.filter_single_of_pos (p := fun w : FM => (w.toList.length : ℤ) = n) h,
        coeff_single, h, Finsupp.single_eq_same]
      rfl
    · rw [proj, hof, Finsupp.filter_single_of_neg (p := fun w : FM => (w.toList.length : ℤ) = n) h,
        coeff_single, Finsupp.single_eq_of_ne (Ne.symm h)]
      simp
  | add x y hx hy =>
    rw [map_add, coeff_add, Finsupp.add_apply, hx, hy, ← map_add]
    congr 1
    simp [proj, Finsupp.filter_add]
  | smul r x hx =>
    rw [map_smul, coeff_smul, Finsupp.smul_apply, hx, ← map_smul]
    congr 1
    simp [proj, Finsupp.filter_smul]

/-- If all homogeneous components of `f` but the one of degree `N` vanish, then `f` is
homogeneous of degree `N`, and a scalar when `N = 0`. -/
theorem homog_of_coeff_eq_zero {f : A8} {N : ℤ} (h : ∀ n, n ≠ N → (ΘA f).coeff n = 0) :
    ΘA f = single N f ∧ (N = 0 → ∃ c : ℚ, f = algebraMap ℚ A8 c) := by
  classical
  set m := e8 f with hm
  have hf : f = e8.symm m := by simp [hm]
  have hproj : ∀ n, n ≠ N → proj n m = 0 := by
    intro n hn
    have := h n hn
    rw [hf, coeff_ΘA_symm] at this
    exact (map_eq_zero_iff _ e8.symm.injective).1 this
  have hsupp : ∀ w, m.coeff w ≠ 0 → (w.toList.length : ℤ) = N := by
    intro w hw
    by_contra hne
    have := congrArg (fun x => x.coeff w) (hproj _ hne)
    simp only [proj, Nat.cast_inj, Finsupp.filter_apply_pos, MonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at this
    exact hw this
  have hPN : proj N m = m := by
    rw [proj, (Finsupp.filter_eq_self_iff _ _).2 hsupp]
  refine ⟨?_, ?_⟩
  · rw [← coeff_inj]
    ext n
    rw [coeff_single]
    by_cases hn : n = N
    · subst hn
      rw [Finsupp.single_eq_same, hf, coeff_ΘA_symm, hPN]
    · rw [Finsupp.single_eq_of_ne hn, h n hn]
  · rintro rfl
    refine ⟨m.coeff 1, ?_⟩
    have hm1 : m = MonoidAlgebra.single 1 (m.coeff 1) := by
      rw [← MonoidAlgebra.coeff_inj]
      ext w
      rw [MonoidAlgebra.coeff_single]
      by_cases hw : w = 1
      · subst hw; rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hw]
        by_contra hne
        exact hw (FreeMonoid.ext (List.length_eq_zero_iff.mp (by exact_mod_cast hsupp w hne)))
    have halg : MonoidAlgebra.single (1 : FM) (m.coeff 1) = algebraMap ℚ _ (m.coeff 1) := by
      rw [MonoidAlgebra.coe_algebraMap]; rfl
    rw [hf]
    conv_lhs => rw [hm1, halg]
    exact e8.symm.commutes _

/-! ## Generic: matrices of generators times `T` stay invertible -/

/-- `T` is a unit of `S[T;T⁻¹]`. -/
theorem isUnit_T {S : Type*} [Ring S] : IsUnit (single (1 : ℤ) (1 : S)) :=
  ⟨⟨single 1 1, single (-1) 1, by rw [single_mul_single, add_neg_cancel, mul_one, ← one_def],
    by rw [single_mul_single, neg_add_cancel, mul_one, ← one_def]⟩, rfl⟩

/-- If `h (x_k) = h₀ (x_k) · T` on the generators, and a matrix `M` of generators is invertible
under `h₀`, then it is invertible under `h`. -/
theorem isUnit_map_of_gen {S : Type*} [Ring S] (h : A8 →+* AddMonoidAlgebra S ℤ) (h0 : A8 →+* S)
    (hgen : ∀ k, h (FreeAlgebra.ι ℚ k) = single 1 (h0 (FreeAlgebra.ι ℚ k)))
    (M : Matrix (Fin 2) (Fin 2) A8) (hM : ∀ i j, ∃ k, M i j = FreeAlgebra.ι ℚ k)
    (hM0 : IsUnit (M.map h0)) : IsUnit (M.map h) := by
  have : M.map h = (M.map h0).map singleZeroRingHom * Matrix.scalar (Fin 2) (single 1 1) := by
    refine Matrix.ext fun i j => ?_
    obtain ⟨k, hk⟩ := hM i j
    rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.map_apply, Matrix.map_apply,
      Matrix.map_apply, hk, hgen]
    change _ = single 0 _ * single 1 1
    rw [single_mul_single, zero_add, mul_one]
  rw [this]
  have h1 : IsUnit ((M.map h0).map (singleZeroRingHom (R := S) (M := ℤ))) :=
    hM0.map (singleZeroRingHom (R := S) (M := ℤ)).mapMatrix
  have h2 : IsUnit (Matrix.scalar (Fin 2) (single (1 : ℤ) (1 : S))) :=
    isUnit_T.map (Matrix.scalar (Fin 2))
  exact h1.mul h2

theorem Xmat_gen : ∀ i j, ∃ k, Xmat i j = FreeAlgebra.ι ℚ k := fun _ _ => ⟨_, rfl⟩

theorem Xmat'_gen : ∀ i j, ∃ k, Xmat' i j = FreeAlgebra.ι ℚ k := fun _ _ => ⟨_, rfl⟩

/-- A ring map out of `A` is `Σ`-inverting as soon as it inverts `X` and `X'`. -/
theorem sigW_inverting {S : Type*} [Ring S] (h : A8 →+* S) (hX : IsUnit (Xmat.map h))
    (hX' : IsUnit (Xmat'.map h)) : ∀ n M, SigW n M → IsUnit (M.map h) := by
  rintro n M ⟨rfl, hM⟩
  rw [finCongr_refl, Matrix.reindex_refl_refl] at hM
  rcases hM with rfl | rfl
  · exact hX
  · exact hX'

theorem sigW_X : SigW 2 Xmat := ⟨rfl, Or.inl (by simp)⟩

theorem sigW_X' : SigW 2 Xmat' := ⟨rfl, Or.inr (by simp)⟩

/-! ## The grading of `W` -/

/-- `A → W[T;T⁻¹]`, `x_k ↦ x_k T`. -/
noncomputable def gW : A8 →+* AddMonoidAlgebra W ℤ := (mapRingHom ℤ toW).comp ΘA.toRingHom

theorem gW_apply (f : A8) : gW f = map toW (ΘA f) := rfl

theorem gW_ι (k : Fin 8) : gW (FreeAlgebra.ι ℚ k) = single 1 (toW (FreeAlgebra.ι ℚ k)) := by
  rw [gW_apply, ΘA_ι]; exact map_single _ _ _

/-- The grading `Θ_W : W → W[T;T⁻¹]`. -/
noncomputable def ΘW : W →+* AddMonoidAlgebra W ℤ :=
  UnivLoc.lift gW (sigW_inverting gW
    (isUnit_map_of_gen gW toW gW_ι _ Xmat_gen (UnivLoc.isUnit_map_toLoc sigW_X))
    (isUnit_map_of_gen gW toW gW_ι _ Xmat'_gen (UnivLoc.isUnit_map_toLoc sigW_X')))

theorem ΘW_toW (f : A8) : ΘW (toW f) = gW f := UnivLoc.lift_toLoc _ _ f

/-! ## The fold `W → V^ℚ` -/

theorem presV_φ : presV.φ = πV := rfl

/-- `A = (a_ij)` over `V^ℚ`. -/
noncomputable def aQ : Matrix (Fin 2) (Fin 2) VQ := Matrix.of fun i j => ιV (πV (cohnA i j))

/-- `B = (b_ij)` over `V^ℚ`. -/
noncomputable def bQ : Matrix (Fin 2) (Fin 2) VQ := Matrix.of fun i j => ιV (πV (cohnB i j))

theorem aQ_mul_bQ_apply (i k : Fin 2) : ∑ v, aQ i v * bQ v k = if i = k then 1 else 0 := by
  have h := congrArg ιV (presV.rel_AB i k)
  rw [map_sum] at h; simp only [map_mul, presV_φ] at h
  simp only [aQ, bQ, Matrix.of_apply]; rw [h]; split_ifs <;> simp [Algebra.TensorProduct.one_def]

theorem bQ_mul_aQ_apply (v w : Fin 2) : ∑ i, bQ v i * aQ i w = if v = w then 1 else 0 := by
  have h := congrArg ιV (presV.rel_BA v w)
  rw [map_sum] at h; simp only [map_mul, presV_φ] at h
  simp only [aQ, bQ, Matrix.of_apply]; rw [h]; split_ifs <;> simp [Algebra.TensorProduct.one_def]

theorem isUnit_aQ : IsUnit aQ := by
  refine ⟨⟨aQ, bQ, ?_, ?_⟩, rfl⟩ <;> refine Matrix.ext fun i k => ?_ <;>
    rw [Matrix.mul_apply, Matrix.one_apply]
  · exact aQ_mul_bQ_apply i k
  · exact bQ_mul_aQ_apply i k

/-- The fold on `A`: `x_ij, x'_ij ↦ a_ij`. -/
noncomputable def ψ₀ : A8 →ₐ[ℚ] VQ :=
  FreeAlgebra.lift ℚ fun k => aQ ⟨k.val % 4 / 2, by omega⟩ ⟨k.val % 2, by omega⟩

theorem Xmat_map_ψ₀ : Xmat.map ψ₀ = aQ := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Xmat, ψ₀]

theorem Xmat'_map_ψ₀ : Xmat'.map ψ₀ = aQ := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Xmat', ψ₀]

/-- The fold `φ : W → V^ℚ`, `X, X' ↦ A`. -/
noncomputable def fold : W →+* VQ :=
  UnivLoc.lift (ψ₀ : A8 →+* VQ) (sigW_inverting _
    (by rw [RingHom.coe_coe, Xmat_map_ψ₀]; exact isUnit_aQ)
    (by rw [RingHom.coe_coe, Xmat'_map_ψ₀]; exact isUnit_aQ))

theorem fold_toW (f : A8) : fold (toW f) = ψ₀ f := UnivLoc.lift_toLoc _ _ f

/-! ## The grading of `V^ℚ` -/

/-- `a ↦ aT`, `b ↦ bT⁻¹` on the generators. -/
noncomputable def genV : CohnGen 2 2 → AddMonoidAlgebra VQ ℤ
  | Sum.inl (i, v) => single 1 (aQ i v)
  | Sum.inr (v, k) => single (-1) (bQ v k)

/-- The grading on the free algebra `ℤ⟨a, b⟩`. -/
noncomputable def gZfree : CohnFree 2 2 →ₐ[ℤ] AddMonoidAlgebra VQ ℤ := FreeAlgebra.lift ℤ genV

theorem gZfree_respects : ∀ ⦃x y : CohnFree 2 2⦄, RelV x y →
    gZfree.toRingHom x = gZfree.toRingHom y := by
  rintro _ _ (⟨i, k⟩ | ⟨v, w⟩)
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_sum]; simp_rw [map_mul]
    have e : ∀ v, gZfree (cohnA i v) * gZfree (cohnB v k) =
        singleZeroRingHom (aQ i v * bQ v k) := fun v => by
      simp only [gZfree, cohnA, cohnB, FreeAlgebra.lift_ι_apply, genV]
      rw [single_mul_single, add_neg_cancel]; rfl
    simp_rw [e]
    rw [← map_sum, aQ_mul_bQ_apply]; split_ifs <;> simp
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_sum]; simp_rw [map_mul]
    have e : ∀ i, gZfree (cohnB v i) * gZfree (cohnA i w) =
        singleZeroRingHom (bQ v i * aQ i w) := fun i => by
      simp only [gZfree, cohnA, cohnB, FreeAlgebra.lift_ι_apply, genV]
      rw [single_mul_single, neg_add_cancel]; rfl
    simp_rw [e]
    rw [← map_sum, bQ_mul_aQ_apply]; split_ifs <;> simp

/-- The grading on `V^ℤ`. -/
noncomputable def gZ : VZ →+* AddMonoidAlgebra VQ ℤ :=
  RingQuot.lift ⟨gZfree.toRingHom, gZfree_respects⟩

theorem gZ_πV (x : CohnFree 2 2) : gZ (πV x) = gZfree x :=
  RingQuot.lift_mkRingHom_apply _ gZfree_respects x

/-- `gZ` as a `ℤ`-algebra map. -/
noncomputable def gZalg : VZ →ₐ[ℤ] AddMonoidAlgebra VQ ℤ :=
  { gZ with commutes' := fun r => by simp }

/-- The grading `Θ_V : V^ℚ → V^ℚ[T;T⁻¹]`. -/
noncomputable def ΘV : VQ →ₐ[ℚ] AddMonoidAlgebra VQ ℤ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ _) gZalg fun x y => by
    rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left x (gZalg y)

theorem ΘV_ιV (v : VZ) : ΘV (ιV v) = gZ v := by
  rw [Algebra.TensorProduct.includeRight_apply, ΘV, Algebra.TensorProduct.lift_tmul, map_one,
    one_mul]; rfl

theorem ΘV_comp_ψ₀ : ΘV.comp ψ₀ = (mapAlgHom ℤ ψ₀).comp ΘA := by
  refine FreeAlgebra.hom_ext (funext fun k => ?_)
  simp only [Function.comp_apply, AlgHom.comp_apply, ΘA_ι]
  change _ = map (ψ₀ : A8 →+ VQ) (single 1 _)
  rw [map_single, AddMonoidHom.coe_ofClass]
  simp only [ψ₀, FreeAlgebra.lift_ι_apply, aQ, Matrix.of_apply, ΘV_ιV, gZ_πV, gZfree, cohnA,
    genV]

/-! ## The unit lemma -/

/-- **`A ∩ Wˣ = ℚˣ`** (Cohn *SFC* Prop 5.3.4 for `V ⊔ V`), given that `W` is a domain and
`A → W` is injective (both consequences of the embedding `W ↪ 𝔉`). -/
theorem eq_algebraMap_of_isUnit_toW_of_isDomain (hW : IsDomain W) (hinj : Function.Injective toW)
    {f : A8} (hf : IsUnit (toW f)) : ∃ c : ℚ, c ≠ 0 ∧ f = algebraMap ℚ A8 c := by
  -- the image of `f` under the grading of `W` is a unit, hence a monomial `w T^N`
  obtain ⟨N, w, hN⟩ := exists_eq_single_of_isUnit (hf.map ΘW)
  rw [ΘW_toW, gW_apply] at hN
  -- so every other homogeneous component of `f` vanishes in `W`, hence in `A`
  have hcoeff : ∀ n, n ≠ N → (ΘA f).coeff n = 0 := by
    intro n hn
    apply hinj
    have := congrArg (fun p => p.coeff n) hN
    simp only [coeff_map] at this
    rw [Finsupp.mapRange_apply, coeff_single, Finsupp.single_eq_of_ne hn] at this
    rw [map_zero]; exact this
  obtain ⟨hhom, hscal⟩ := homog_of_coeff_eq_zero hcoeff
  by_cases hN0 : N = 0
  · -- degree `0`: a scalar
    obtain ⟨c, rfl⟩ := hscal hN0
    refine ⟨c, ?_, rfl⟩
    rintro rfl
    rw [map_zero, map_zero] at hf
    exact not_isUnit_zero hf
  · -- degree `N ≠ 0`: fold to `V^ℚ`, where units are scalars, of degree `0`
    exfalso
    have hu : IsUnit (ψ₀ f) := by rw [← fold_toW]; exact hf.map fold
    obtain ⟨q, hq⟩ := eq_algebraMap_of_isUnit hu
    have h1 := congrArg (fun g => g f) ΘV_comp_ψ₀
    simp only [AlgHom.comp_apply, hhom] at h1
    change _ = map (ψ₀ : A8 →+ VQ) (single N f) at h1
    rw [map_single, AddMonoidHom.coe_ofClass, hq, AlgHom.commutes, coe_algebraMap] at h1
    have h2 := congrArg (fun p => p.coeff N) h1
    simp only [Function.comp_apply, coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hN0] at h2
    rw [← hq] at h2
    exact not_isUnit_zero (h2 ▸ hu)

/-- `A → W` is injective as soon as `X`, `X'` are full: then `ι : W → 𝔉` exists and
`ι ∘ toW = toFullLoc` is injective (`A ↪ 𝔉`).  Injectivity of `ι` itself is *not* needed.  This
is how the extra hypothesis of `eq_algebraMap_of_isUnit_toW_of_isDomain` is discharged at
assembly, from stream A's `isFull_Xmat`, `isFull_Xmat'`. -/
theorem toW_injective_of_isFull (hX : IsFull Xmat) (hX' : IsFull Xmat') :
    Function.Injective toW := by
  have := toFullLoc_injective
  rw [← ιW_comp_toW hX hX', RingHom.coe_comp] at this
  exact this.of_comp

end DartLean.FreeField.R196.Units
