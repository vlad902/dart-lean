module

public import DartLean.Slop.Rings.R_163.UGPPaths
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Finsupp.Supported

@[expose] public section

/-! A basis of the positive rows over the word algebra. -/

namespace DartLean.R163UGP

variable {E I : Type*} [DecidableEq I]

/-- The degree-one row with letter `a` at coordinate `i`. -/
noncomputable def letterRow (a : E) (i : I) : I → WordAlgebra E :=
  Pi.single i (MonoidAlgebra.single (FreeMonoid.of a) 1)

lemma word_mul_letter_inj {u v : FreeMonoid E} {a b : E}
    (h : u * FreeMonoid.of a = v * FreeMonoid.of b) : u = v ∧ a = b := by
  have h' : u.toList ++ [a] = v.toList ++ [b] := congrArg FreeMonoid.toList h
  have hr : a :: u.toList.reverse = b :: v.toList.reverse := by
    simpa using congrArg List.reverse h'
  obtain ⟨hab, huv⟩ := List.cons.inj hr
  exact ⟨congrArg FreeMonoid.ofList (List.reverse_injective huv), hab⟩

/-- Multiplying by a letter shifts the coefficient to exactly the word ending
in that letter. -/
lemma coeff_mul_letter (f : WordAlgebra E) (w : FreeMonoid E) (a b : E) :
    (f * MonoidAlgebra.single (FreeMonoid.of b) 1).coeff (w * FreeMonoid.of a) =
      open Classical in if b = a then f.coeff w else 0 := by
  classical
  split_ifs with h
  · subst b
    rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul w]
    · simp
    · intro v _
      exact ⟨fun hv => (word_mul_letter_inj hv).1, fun hv => hv ▸ rfl⟩
  · apply MonoidAlgebra.coeff_mul_single_of_forall_mul_ne
    intro v hv
    exact h (word_mul_letter_inj hv).2

/-- Extend the family of degree-one rows by left coefficients. -/
noncomputable def joinRows :
    (I × E →₀ WordAlgebra E) →ₗ[WordAlgebra E] (I → WordAlgebra E) :=
  Finsupp.linearCombination _ (fun p => letterRow p.2 p.1)

lemma joinRows_coeff (l : I × E →₀ WordAlgebra E) (i : I)
    (w : FreeMonoid E) (a : E) :
    ((joinRows l i).coeff (w * FreeMonoid.of a)) = (l (i, a)).coeff w := by
  classical
  simp only [joinRows, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, MonoidAlgebra.coeff_sum]
  rw [show (∑ p ∈ l.support, ((l p • letterRow p.2 p.1) i).coeff)
        (w * FreeMonoid.of a) =
      ∑ p ∈ l.support, ((l p • letterRow p.2 p.1) i).coeff (w * FreeMonoid.of a) from
    map_sum ((Finsupp.lapply (R := ZMod 2) (M := ZMod 2)) (w * FreeMonoid.of a)) _ _]
  calc
    _ = ((l (i, a) • letterRow a i) i).coeff (w * FreeMonoid.of a) := by
      apply Finset.sum_eq_single (i, a)
      · intro p _ hp
        rcases p with ⟨j, b⟩
        simp only [letterRow, Pi.smul_apply]
        by_cases hj : j = i
        · subst j
          have hb : b ≠ a := fun he => hp (by subst b; rfl)
          simp [coeff_mul_letter, hb]
        · simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · intro h
        simp [Finsupp.notMem_support_iff.mp h]
    _ = _ := by
      simp [letterRow, Pi.smul_apply]

lemma joinRows_injective :
    Function.Injective (joinRows (I := I) (E := E)) := by
  intro x y h
  ext p w
  rcases p with ⟨i, a⟩
  simpa only [joinRows_coeff] using
    congrArg (fun z : I → WordAlgebra E => (z i).coeff (w * FreeMonoid.of a)) h

lemma joinRows_constant_coeff (l : I × E →₀ WordAlgebra E) (i : I) :
    (joinRows l i).coeff 1 = 0 := by
  classical
  simp only [joinRows, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    MonoidAlgebra.coeff_sum]
  rw [show (∑ p ∈ l.support, ((l p • letterRow p.2 p.1) i).coeff) 1 =
      ∑ p ∈ l.support, ((l p • letterRow p.2 p.1) i).coeff 1 from
    map_sum (Finsupp.lapply (R := ZMod 2) (M := ZMod 2) 1) _ _]
  apply Finset.sum_eq_zero
  rintro ⟨j, a⟩ _
  simp only [letterRow, Pi.smul_apply]
  by_cases h : i = j
  · subst j
    rw [Pi.single_eq_same]
    apply MonoidAlgebra.coeff_mul_single_of_forall_mul_ne
    intro v hv
    have hh : v.toList ++ [a] = [] := congrArg FreeMonoid.toList hv
    simp at hh
  · simp [Pi.single_eq_of_ne h]

lemma singleRow_mem_range_joinRows (i : I) (w : FreeMonoid E) (c : ZMod 2)
    (hw : w ≠ 1) : Pi.single i (MonoidAlgebra.single w c) ∈
      LinearMap.range (joinRows (I := I) (E := E)) := by
  classical
  rcases w.toList.eq_nil_or_concat' with h | ⟨l, a, h⟩
  · exact False.elim (hw (congrArg FreeMonoid.ofList h))
  · have hw' : w = FreeMonoid.ofList l * FreeMonoid.of a := congrArg FreeMonoid.ofList h
    refine ⟨Finsupp.single (i, a) (MonoidAlgebra.single (FreeMonoid.ofList l) c), ?_⟩
    rw [joinRows, Finsupp.linearCombination_single, hw']
    ext j v
    by_cases hj : j = i
    · subst j
      simp [letterRow, Pi.smul_apply, MonoidAlgebra.single_mul_single]
    · simp [letterRow, Pi.smul_apply, Pi.single_eq_of_ne hj]

/-- A row is in the free span of the degree-one rows precisely when it has
zero constant coefficient. -/
lemma mem_range_joinRows_iff [Finite I] (x : I → WordAlgebra E) :
    x ∈ LinearMap.range joinRows ↔ ∀ i, (x i).coeff 1 = 0 := by
  classical
  let _ := Fintype.ofFinite I
  constructor
  · rintro ⟨l, rfl⟩
    exact joinRows_constant_coeff l
  · intro hx
    have hrow (i : I) : Pi.single i (x i) ∈ LinearMap.range joinRows := by
      rw [← MonoidAlgebra.sum_coeff_single (x i), Finsupp.sum]
      let f := LinearMap.single (WordAlgebra E) (fun _ : I => WordAlgebra E) i
      change f _ ∈ LinearMap.range joinRows
      rw [map_sum]
      apply Submodule.sum_mem
      intro w hw
      apply singleRow_mem_range_joinRows
      intro h
      subst w
      exact (Finsupp.mem_support_iff.mp hw) (hx i)
    have heq : (∑ i : I, Pi.single i (x i)) = x := by
      ext i v
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
    rw [← heq]
    exact Submodule.sum_mem _ fun i _ => hrow i

/-- Embed a row of scalar coordinates into the corresponding free row. -/
noncomputable def scalarCoordinates (x : I × E →₀ ZMod 2) :
    I × E →₀ WordAlgebra E :=
  Finsupp.mapRange (MonoidAlgebra.single 1) (MonoidAlgebra.single_zero 1) x

/-- The free coordinates of a homogeneous degree-one row are scalars. -/
lemma exists_scalarCoordinates [Finite I] (x : I → WordAlgebra E)
    (hx : ∀ i w, w ∈ (x i).coeff.support → w.toList.length = 1) :
    ∃ l : I × E →₀ ZMod 2, joinRows (scalarCoordinates l) = x := by
  classical
  have hx' : x ∈ LinearMap.range joinRows := by
    apply (mem_range_joinRows_iff x).mpr
    intro i
    by_contra h
    exact Nat.zero_ne_one (hx i 1 (Finsupp.mem_support_iff.mpr h))
  obtain ⟨f, hf⟩ := hx'
  let l := Finsupp.mapRange (fun z : WordAlgebra E => z.coeff 1) rfl f
  refine ⟨l, ?_⟩
  suffices scalarCoordinates l = f by rw [this, hf]
  ext p w
  rcases p with ⟨i, a⟩
  change (MonoidAlgebra.single 1 ((f (i, a)).coeff 1)).coeff w = (f (i, a)).coeff w
  by_cases hw : w = 1
  · subst w
    simp
  · change (Finsupp.single (1 : FreeMonoid E) ((f (i, a)).coeff 1)) w = (f (i, a)).coeff w
    rw [Finsupp.single_apply, ite_eq_right (Ne.symm hw)]
    symm
    rw [← joinRows_coeff, hf]
    by_contra h
    have hwl := hx i (w * FreeMonoid.of a) (Finsupp.mem_support_iff.mpr h)
    have hlen : w.toList.length + 1 = 1 := by
      simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
        List.length_singleton] using hwl
    exact hw (congrArg FreeMonoid.ofList (List.length_eq_zero_iff.mp (Nat.succ_inj.mp hlen)))

section ScalarExtension

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The scalar coordinates as a semilinear map along the inclusion of the
constant coefficients. -/
noncomputable def constantFinsupp :
    (X →₀ ZMod 2) →ₛₗ[algebraMap (ZMod 2) (WordAlgebra E)] (X →₀ WordAlgebra E) :=
  Finsupp.mapRange.linearMap (algebraMap (ZMod 2) (WordAlgebra E)).toSemilinearMap

/-- Extend a scalar linear map between coordinate spaces to a map between the
corresponding free left modules over the word algebra. -/
noncomputable def extendWordScalars (f : (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)) :
    (X →₀ WordAlgebra E) →ₗ[WordAlgebra E] (Y →₀ WordAlgebra E) :=
  Finsupp.linearCombination _ fun x => constantFinsupp (f (Finsupp.single x 1))

lemma extendWordScalars_constant (f : (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2))
    (x : X →₀ ZMod 2) :
    extendWordScalars (E := E) f (constantFinsupp x) = constantFinsupp (f x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single x c =>
    rw [show constantFinsupp (Finsupp.single x c) =
      Finsupp.single x (algebraMap (ZMod 2) (WordAlgebra E) c) by
        simp [constantFinsupp],
      extendWordScalars, Finsupp.linearCombination_single]
    conv_rhs => rw [show Finsupp.single x c = c • Finsupp.single x (1 : ZMod 2) by
      simp [Finsupp.smul_single], map_smul, map_smulₛₗ]

lemma extendWordScalars_comp (f : (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2))
    (g : (Y →₀ ZMod 2) →ₗ[ZMod 2] (Z →₀ ZMod 2)) :
    extendWordScalars (E := E) (g.comp f) =
      (extendWordScalars g).comp (extendWordScalars f) := by
  classical
  apply Finsupp.lhom_ext
  intro x c
  rw [LinearMap.comp_apply]
  rw [show extendWordScalars (E := E) (g.comp f) (Finsupp.single x c) =
      c • constantFinsupp (g (f (Finsupp.single x 1))) from Finsupp.linearCombination_single _ _ _]
  rw [show extendWordScalars (E := E) f (Finsupp.single x c) =
      c • constantFinsupp (f (Finsupp.single x 1)) from Finsupp.linearCombination_single _ _ _,
    map_smul, extendWordScalars_constant]

lemma extendWordScalars_id :
    extendWordScalars (E := E) (LinearMap.id : (X →₀ ZMod 2) →ₗ[ZMod 2] _) = LinearMap.id := by
  classical
  apply Finsupp.lhom_ext
  intro x c
  rw [extendWordScalars, Finsupp.linearCombination_single]
  have h : MonoidAlgebra.single (1 : FreeMonoid E) (1 : ZMod 2) = 1 := rfl
  simp [constantFinsupp, h]

/-- Changing a scalar basis induces an invertible change of word coordinates. -/
noncomputable def extendWordEquiv (f : (X →₀ ZMod 2) ≃ₗ[ZMod 2] (Y →₀ ZMod 2)) :
    (X →₀ WordAlgebra E) ≃ₗ[WordAlgebra E] (Y →₀ WordAlgebra E) :=
  LinearEquiv.ofLinearMap (extendWordScalars f) (extendWordScalars f.symm)
    (by rw [← extendWordScalars_comp, LinearEquiv.comp_symm, extendWordScalars_id])
    (by rw [← extendWordScalars_comp, LinearEquiv.symm_comp, extendWordScalars_id])

omit [DecidableEq I] in
/-- The original coordinate embedding is the specialization of the scalar
semilinear map to the coordinates of positive rows. -/
lemma scalarCoordinates_eq_constantFinsupp (x : I × E →₀ ZMod 2) :
    scalarCoordinates x = constantFinsupp x := by
  ext p
  rfl

/-- Read the scalar vector of coefficients at a fixed word. -/
noncomputable def wordSlice (w : FreeMonoid E) : (X →₀ WordAlgebra E) →ₗ[ZMod 2] (X →₀ ZMod 2) :=
  Finsupp.mapRange.linearMap ((Finsupp.lapply w).comp
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap)

@[simp] lemma wordSlice_apply (w : FreeMonoid E) (v : X →₀ WordAlgebra E) (i : X) :
    wordSlice w v i = (v i).coeff w := rfl

lemma wordSlice_extendWordScalars (w : FreeMonoid E)
    (f : (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)) (v : X →₀ WordAlgebra E) :
    wordSlice w (extendWordScalars f v) = f (wordSlice w v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i c =>
    rw [extendWordScalars, Finsupp.linearCombination_single]
    have hv : wordSlice w (Finsupp.single i c) = Finsupp.single i (c.coeff w) := by
      simp [wordSlice]
    rw [hv]
    have hh : Finsupp.single i (c.coeff w) = (c.coeff w) • Finsupp.single i (1 : ZMod 2) := by
      simp [Finsupp.smul_single]
    rw [hh, f.map_smul]
    ext j
    change (c * MonoidAlgebra.single 1 (f (Finsupp.single i 1) j)).coeff w =
      c.coeff w * f (Finsupp.single i 1) j
    exact MonoidAlgebra.coeff_mul_single_one _ _ _

lemma wordSlice_constantFinsupp_one (v : X →₀ ZMod 2) :
    wordSlice (1 : FreeMonoid E) (constantFinsupp v) = v := by
  classical
  ext i
  change (MonoidAlgebra.single (1 : FreeMonoid E) (v i)).coeff 1 = v i
  simp

lemma wordSlice_constantFinsupp_of_ne_one (v : X →₀ ZMod 2) {w : FreeMonoid E} (h : w ≠ 1) :
    wordSlice w (constantFinsupp v) = 0 := by
  classical
  ext i
  change (Finsupp.single (1 : FreeMonoid E) (v i)) w = 0
  simp [Ne.symm h]


lemma wordSlice_smul_constant (w : FreeMonoid E) (f : WordAlgebra E) (v : X →₀ ZMod 2) :
    wordSlice w (f • constantFinsupp v) = (f.coeff w) • v := by
  ext i
  exact MonoidAlgebra.coeff_mul_single_one _ _ _

/-- The finite set of words occurring in a finitely supported free row. -/
noncomputable def rowWords (v : X →₀ WordAlgebra E) : Finset (FreeMonoid E) :=
  open Classical in v.support.biUnion fun i => (v i).coeff.support

lemma wordSlice_eq_zero_of_notMem_rowWords (v : X →₀ WordAlgebra E)
    {w : FreeMonoid E} (hw : w ∉ rowWords v) : wordSlice w v = 0 := by
  classical
  ext i
  rw [wordSlice_apply, Finsupp.zero_apply]
  by_contra h
  have hvi : v i ≠ 0 := fun h0 => h (by simp [h0])
  exact hw (Finset.mem_biUnion.mpr ⟨i, Finsupp.mem_support_iff.mpr hvi, Finsupp.mem_support_iff.mpr h⟩)

lemma sum_wordSlice (v : X →₀ WordAlgebra E) :
    ∑ w ∈ rowWords v, MonoidAlgebra.single w (1 : ZMod 2) • constantFinsupp (wordSlice w v) = v := by
  classical
  ext i p
  have h (w : FreeMonoid E) :
      (MonoidAlgebra.single w (1 : ZMod 2) • constantFinsupp (wordSlice w v) i).coeff p =
        (MonoidAlgebra.single w ((v i).coeff w)).coeff p := by
    change (MonoidAlgebra.single w 1 * MonoidAlgebra.single 1 ((v i).coeff w)).coeff p = _
    rw [MonoidAlgebra.single_mul_single, mul_one, one_mul]
  rw [show (∑ w ∈ rowWords v, MonoidAlgebra.single w (1 : ZMod 2) • constantFinsupp (wordSlice w v)) i =
      ∑ w ∈ rowWords v, MonoidAlgebra.single w (1 : ZMod 2) • constantFinsupp (wordSlice w v) i from
    map_sum (Finsupp.lapply (R := WordAlgebra E) (M := WordAlgebra E) i) _ _, MonoidAlgebra.coeff_sum]
  change (∑ w ∈ rowWords v, ((MonoidAlgebra.single w (1 : ZMod 2) •
    constantFinsupp (wordSlice w v) i).coeff)) p = _
  rw [show (∑ w ∈ rowWords v, (MonoidAlgebra.single w (1 : ZMod 2) •
        constantFinsupp (wordSlice w v) i).coeff) p =
      ∑ w ∈ rowWords v, (MonoidAlgebra.single w (1 : ZMod 2) •
        constantFinsupp (wordSlice w v) i).coeff p from
    map_sum (Finsupp.lapply (R := ZMod 2) p) _ _]
  simp only [h]
  by_cases hp : p ∈ rowWords v
  · rw [Finset.sum_eq_single_of_mem p hp]
    · simp
    · intro q _ hq
      change (Finsupp.single q ((v i).coeff q)) p = 0
      simp [hq]
  · rw [Finset.sum_eq_zero]
    · exact (congrArg (fun a : X →₀ ZMod 2 => a i)
        (wordSlice_eq_zero_of_notMem_rowWords v hp)).symm
    · intro q hq
      change (Finsupp.single q ((v i).coeff q)) p = 0
      have hn : q ≠ p := fun hqp => hp (hqp ▸ hq)
      simp [hn]

/-- A row belongs to the scalar extension of a subspace exactly when every
word slice belongs to that subspace. -/
lemma mem_span_constantFinsupp_iff (S : Submodule (ZMod 2) (X →₀ ZMod 2))
    (v : X →₀ WordAlgebra E) :
    v ∈ Submodule.span (WordAlgebra E) (constantFinsupp '' (S : Set (X →₀ ZMod 2))) ↔
      ∀ w, wordSlice w v ∈ S := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      intro w
      obtain ⟨z, hz, rfl⟩ := hy
      by_cases h : w = 1
      · subst w
        rw [wordSlice_constantFinsupp_one]
        exact hz
      · rw [wordSlice_constantFinsupp_of_ne_one _ h]
        exact S.zero_mem
    | zero => intro w; simp
    | add x y _ _ hx hy => intro w; simpa only [map_add] using S.add_mem (hx w) (hy w)
    | smul c x _ hx =>
      intro w
      rw [← sum_wordSlice x, Finset.smul_sum, map_sum]
      apply Submodule.sum_mem
      intro q hq
      rw [smul_smul, wordSlice_smul_constant]
      exact S.smul_mem _ (hx q)
  · intro hv
    rw [← sum_wordSlice v]
    apply Submodule.sum_mem
    intro w _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨wordSlice w v, hv w, rfl⟩)


lemma ker_extendWordScalars (f : (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)) :
    LinearMap.ker (extendWordScalars (E := E) f) =
      Submodule.span (WordAlgebra E)
        (constantFinsupp '' (LinearMap.ker f : Set (X →₀ ZMod 2))) := by
  ext v
  rw [mem_span_constantFinsupp_iff]
  simp only [LinearMap.mem_ker]
  constructor
  · intro hv w
    rw [← wordSlice_extendWordScalars, hv, map_zero]
  · intro hv
    ext i w
    exact congrArg (fun a : Y →₀ ZMod 2 => a i)
      ((wordSlice_extendWordScalars w f v).trans (hv w))

/-- A linear map to scalar coordinates whose kernel is the given subspace. -/
lemma exists_scalar_quotient_coords (S : Submodule (ZMod 2) (X →₀ ZMod 2)) :
    ∃ (Y : Type u) (f : (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)),
      LinearMap.ker f = S := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (K := ZMod 2) S
  let b := Module.Basis.ofVectorSpace (ZMod 2) T
  let f := b.repr.toLinearMap.comp (T.projectionOnto S hT.symm)
  refine ⟨_, f, ?_⟩
  rw [← Submodule.ker_projectionOnto hT.symm]
  ext x
  simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact b.repr.map_eq_zero_iff

end ScalarExtension

end DartLean.R163UGP

end

@[expose] public section

/-! Homogeneous components and prefix extraction in the word algebra. -/

namespace DartLean.R163UGP

variable {E : Type*}

/-- Every monomial with nonzero coefficient has the given length. -/
def Homogeneous (n : ℕ) (f : WordAlgebra E) : Prop :=
  ∀ w ∈ f.coeff.support, w.toList.length = n

/-- Select the monomials of the specified length. -/
noncomputable def homogeneousPart (n : ℕ) : WordAlgebra E →ₗ[ZMod 2] WordAlgebra E :=
  (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).symm.toLinearMap.comp
    ((Finsupp.supported (ZMod 2) (ZMod 2) {w : FreeMonoid E | w.toList.length = n}).subtype.comp
      ((Finsupp.restrictDom (ZMod 2) (ZMod 2) {w : FreeMonoid E | w.toList.length = n}).comp
        (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap))

lemma homogeneousPart_coeff (n : ℕ) (f : WordAlgebra E) (w : FreeMonoid E) :
    (homogeneousPart n f).coeff w = if w.toList.length = n then f.coeff w else 0 := rfl

lemma homogeneous_homogeneousPart (n : ℕ) (f : WordAlgebra E) :
    Homogeneous n (homogeneousPart n f) := by
  intro w hw
  by_contra h
  exact (Finsupp.mem_support_iff.mp hw) (by simp [homogeneousPart_coeff, h])

lemma Homogeneous.part_eq {n : ℕ} {f : WordAlgebra E} (hf : Homogeneous n f) :
    homogeneousPart n f = f := by
  ext w
  rw [homogeneousPart_coeff]
  split_ifs with h
  · rfl
  · symm
    by_contra h0
    exact h (hf w (Finsupp.mem_support_iff.mpr h0))

/-- Select the terms starting with a given word and remove that prefix. -/
noncomputable def stripPrefix (p : FreeMonoid E) : WordAlgebra E →ₗ[ZMod 2] WordAlgebra E :=
  (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).symm.toLinearMap.comp
    ((Finsupp.lcomapDomain (fun w => p * w) (fun _ _ h => mul_left_cancel h)).comp
      (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap)

lemma stripPrefix_coeff (p : FreeMonoid E) (f : WordAlgebra E) (w : FreeMonoid E) :
    (stripPrefix p f).coeff w = f.coeff (p * w) := rfl

lemma prefix_of_mul_of_le {p u v w : FreeMonoid E} (h : u * v = p * w)
    (hp : p.toList.length ≤ u.toList.length) : ∃ q, u = p * q := by
  have h' := congrArg (fun x : FreeMonoid E => x.toList.take p.toList.length) h
  simp only [FreeMonoid.toList_mul, List.take_append_of_le_length hp,
    List.take_left] at h'
  have hu := List.take_append_drop p.toList.length u.toList
  rw [h'] at hu
  exact ⟨FreeMonoid.ofList (u.toList.drop p.toList.length), (congrArg FreeMonoid.ofList hu).symm⟩

lemma stripPrefix_single_mul (p u : FreeMonoid E) (c : ZMod 2) (f : WordAlgebra E)
    (hp : p.toList.length ≤ u.toList.length) :
    stripPrefix p (MonoidAlgebra.single u c * f) =
      stripPrefix p (MonoidAlgebra.single u c) * f := by
  classical
  by_cases h : ∃ q, u = p * q
  · obtain ⟨q, rfl⟩ := h
    have hs : stripPrefix p (MonoidAlgebra.single (p * q) c) =
        MonoidAlgebra.single q c := by
      ext w
      rw [stripPrefix_coeff]
      change (Finsupp.single (p * q) c) (p * w) = (Finsupp.single q c) w
      simp only [Finsupp.single_apply, mul_right_inj]
    rw [hs]
    have hprod : MonoidAlgebra.single (p * q) c =
        MonoidAlgebra.single p 1 * MonoidAlgebra.single q c := by
      simp [MonoidAlgebra.single_mul_single]
    rw [hprod, mul_assoc]
    ext w
    rw [stripPrefix_coeff, MonoidAlgebra.coeff_single_mul_mul, one_mul]
  · have hz : stripPrefix p (MonoidAlgebra.single u c) = 0 := by
      ext w
      rw [stripPrefix_coeff]
      change (Finsupp.single u c) (p * w) = 0
      simp [show u ≠ p * w from fun hw => h ⟨w, hw⟩]
    rw [hz, zero_mul]
    ext w
    rw [stripPrefix_coeff]
    exact MonoidAlgebra.coeff_single_mul_of_forall_mul_ne c f
      (fun v hv => h (prefix_of_mul_of_le hv hp))

/-- If the terms of the left factor are long enough, extraction acts on that
factor before multiplication. -/
lemma stripPrefix_mul (p : FreeMonoid E) (x y : WordAlgebra E)
    (h : ∀ u ∈ x.coeff.support, p.toList.length ≤ u.toList.length) :
    stripPrefix p (x * y) = stripPrefix p x * y := by
  rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum, Finset.sum_mul, map_sum, map_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun u hu => stripPrefix_single_mul p u _ y (h u hu)

/-- All supported words have length bounded by the given degree. -/
def BoundedDegree (n : ℕ) (f : WordAlgebra E) : Prop :=
  ∀ w ∈ f.coeff.support, w.toList.length ≤ n

lemma homogeneousPart_single (n : ℕ) (w : FreeMonoid E) (c : ZMod 2) :
    homogeneousPart n (MonoidAlgebra.single w c) =
      if w.toList.length = n then MonoidAlgebra.single w c else 0 := by
  classical
  ext v
  rw [homogeneousPart_coeff]
  by_cases hv : w = v
  · subst v
    split_ifs <;> rfl
  · by_cases hw : w.toList.length = n <;> simp [hv, hw]

lemma BoundedDegree.part_mul {a b : ℕ} {x y : WordAlgebra E}
    (hx : BoundedDegree a x) (hy : BoundedDegree b y) :
    homogeneousPart (a + b) (x * y) = homogeneousPart a x * homogeneousPart b y := by
  classical
  rw [← MonoidAlgebra.sum_coeff_single x, ← MonoidAlgebra.sum_coeff_single y,
    Finsupp.sum, Finsupp.sum, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [MonoidAlgebra.single_mul_single, homogeneousPart_single,
    FreeMonoid.toList_mul, List.length_append]
  have h : u.toList.length + v.toList.length = a + b ↔
      u.toList.length = a ∧ v.toList.length = b := by
    have h1 := hx u hu
    have h2 := hy v hv
    omega
  simp only [h]
  by_cases hu' : u.toList.length = a <;> by_cases hv' : v.toList.length = b <;>
    simp [hu', hv', MonoidAlgebra.single_mul_single]

lemma BoundedDegree.part_zero {a b : ℕ} {x : WordAlgebra E}
    (hx : BoundedDegree a x) (h : a < b) : homogeneousPart b x = 0 := by
  ext w
  rw [homogeneousPart_coeff]
  by_cases hw : w.toList.length = b
  · have hn : w ∉ x.coeff.support := fun hm => by
      have hb := hx w hm
      omega
    simp [hw, Finsupp.notMem_support_iff.mp hn]
  · simp [hw]

lemma Homogeneous.stripPrefix_constant {n : ℕ} {x : WordAlgebra E}
    (hx : Homogeneous n x) (p : FreeMonoid E) (hp : p.toList.length = n) :
    stripPrefix p x = MonoidAlgebra.single 1 (x.coeff p) := by
  classical
  ext w
  rw [stripPrefix_coeff]
  by_cases hw : w = 1
  · subst w
    simp
  · have hz : x.coeff (p * w) = 0 := by
      by_contra hn
      have hl := hx _ (Finsupp.mem_support_iff.mpr hn)
      rw [FreeMonoid.toList_mul, List.length_append, hp] at hl
      have h : w.toList.length = 0 := by omega
      exact hw (congrArg FreeMonoid.ofList (List.length_eq_zero_iff.mp h))
    exact hz.trans (by
      change 0 = (Finsupp.single (1 : FreeMonoid E) (x.coeff p)) w
      simp [Ne.symm hw])


/-- A homogeneous relation in free word coordinates expresses an entry of
maximal degree as a combination of the other entries. -/
lemma homogeneous_relation_pivot {I X : Type*} [Fintype I]
    (v : I → X → WordAlgebra E) (c : I → WordAlgebra E) (d : I → ℕ) (D : ℕ)
    (hc : ∀ j, Homogeneous (D - d j) (c j))
    (hd : ∀ j, c j ≠ 0 → d j ≤ D)
    (h : ∀ x, ∑ j, c j * v j x = 0)
    (i : I) (hi : c i ≠ 0) (hmax : ∀ j, c j ≠ 0 → d j ≤ d i) :
    ∃ l : I → WordAlgebra E, l i = 0 ∧
      (∀ j, l j ≠ 0 → c j ≠ 0 ∧ d j ≤ d i ∧ Homogeneous (d i - d j) (l j)) ∧
      ∀ x, v i x = ∑ j, l j * v j x := by
  classical
  have hne : (c i).coeff.support.Nonempty := by
    exact Finset.ne_empty_iff_nonempty.mp fun hz => hi
      (MonoidAlgebra.coeff_injective (Finsupp.support_eq_empty.mp hz))
  obtain ⟨p, hp⟩ := hne
  have hp' := hc i p hp
  have hcoeff : (c i).coeff p = 1 := by
    generalize he : (c i).coeff p = z
    fin_cases z
    · exact False.elim ((Finsupp.mem_support_iff.mp hp) he)
    · rfl
  have hpi : stripPrefix p (c i) = 1 := by
    rw [(hc i).stripPrefix_constant p hp', hcoeff]
    rfl
  let l : I → WordAlgebra E := fun j => if j = i then 0 else -stripPrefix p (c j)
  refine ⟨l, by simp [l], ?_, ?_⟩
  · intro j hj
    have hnj : j ≠ i := fun he => hj (by subst j; simp [l])
    have hcj : c j ≠ 0 := fun he => hj (by simp [l, he])
    refine ⟨hcj, hmax j hcj, ?_⟩
    intro w hw
    have hcz : (c j).coeff (p * w) ≠ 0 := by
      simpa [l, hnj, stripPrefix_coeff] using (Finsupp.mem_support_iff.mp hw)
    have hl := hc j (p * w) (Finsupp.mem_support_iff.mpr hcz)
    rw [FreeMonoid.toList_mul, List.length_append, hp'] at hl
    have := hd i hi
    have := hd j hcj
    have := hmax j hcj
    omega
  · intro x
    have hs := congrArg (stripPrefix p) (h x)
    rw [map_sum, map_zero] at hs
    have hs' : (∑ j, stripPrefix p (c j) * v j x) = 0 := by
      rw [← hs]
      apply Finset.sum_congr rfl
      intro j _
      symm
      apply stripPrefix_mul
      intro u hu
      rw [hp', hc j u hu]
      have hcj : c j ≠ 0 := fun h0 => by simp [h0] at hu
      exact Nat.sub_le_sub_left (hmax j hcj) D
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hpi, one_mul] at hs'
    have hs'' : v i x = -(∑ j ∈ Finset.univ.erase i, stripPrefix p (c j) * v j x) :=
      eq_neg_of_add_eq_zero_right hs'
    rw [hs'', ← Finset.sum_neg_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [l, ite_eq_left rfl, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]


/-- A nonzero polynomial of degree `d` has weight `d+1`; zero has weight zero. -/
noncomputable def wordWeight (x : WordAlgebra E) : ℕ :=
  x.coeff.support.sup (fun w => w.toList.length + 1)

lemma wordWeight_le_iff (x : WordAlgebra E) (n : ℕ) :
    wordWeight x ≤ n ↔ ∀ w ∈ x.coeff.support, w.toList.length + 1 ≤ n :=
  Finset.sup_le_iff

lemma wordWeight_eq_zero {x : WordAlgebra E} : wordWeight x = 0 ↔ x = 0 := by
  rw [← Nat.le_zero, wordWeight_le_iff]
  constructor
  · intro h
    ext w
    by_contra hn
    exact Nat.not_succ_le_zero _ (h w (Finsupp.mem_support_iff.mpr hn))
  · rintro rfl w hw
    simp at hw

lemma wordWeight_succ_bound (x : WordAlgebra E) :
    BoundedDegree (wordWeight x - 1) x := by
  intro w hw
  have h := (wordWeight_le_iff x (wordWeight x)).mp le_rfl w hw
  omega

lemma wordWeight_homogeneousPart_ne_zero {x : WordAlgebra E} (hx : x ≠ 0) :
    homogeneousPart (wordWeight x - 1) x ≠ 0 := by
  classical
  have hs : x.coeff.support.Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    exact fun h => hx (MonoidAlgebra.coeff_injective (Finsupp.support_eq_empty.mp h))
  obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_sup _ hs (fun w => w.toList.length + 1)
  intro h
  have hz : (homogeneousPart (wordWeight x - 1) x).coeff w = 0 := by rw [h]; rfl
  have hlen : w.toList.length = wordWeight x - 1 := by
    change wordWeight x = w.toList.length + 1 at he
    omega
  rw [homogeneousPart_coeff, ite_eq_left hlen] at hz
  exact Finsupp.mem_support_iff.mp hw hz

lemma BoundedDegree.mul {a b : ℕ} {x y : WordAlgebra E}
    (hx : BoundedDegree a x) (hy : BoundedDegree b y) :
    BoundedDegree (a + b) (x * y) := by
  classical
  intro w hw
  by_contra hn
  apply (Finsupp.mem_support_iff.mp hw)
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro v hv
  have huv : u * v ≠ w := by
    intro h
    have hw' : w.toList.length = u.toList.length + v.toList.length := by
      rw [← h, FreeMonoid.toList_mul, List.length_append]
    have h1 := hx u hu
    have h2 := hy v hv
    omega
  simp [huv]

lemma BoundedDegree.mono {a b : ℕ} {x : WordAlgebra E}
    (hx : BoundedDegree a x) (h : a ≤ b) : BoundedDegree b x :=
  fun w hw => le_trans (hx w hw) h

lemma BoundedDegree.add {a : ℕ} {x y : WordAlgebra E}
    (hx : BoundedDegree a x) (hy : BoundedDegree a y) :
    BoundedDegree a (x + y) := by
  intro w hw
  by_contra hn
  apply (Finsupp.mem_support_iff.mp hw)
  have hx0 : x.coeff w = 0 := by
    by_contra h
    exact hn (hx w (Finsupp.mem_support_iff.mpr h))
  have hy0 : y.coeff w = 0 := by
    by_contra h
    exact hn (hy w (Finsupp.mem_support_iff.mpr h))
  simp [hx0, hy0]

lemma BoundedDegree.neg {a : ℕ} {x : WordAlgebra E} (hx : BoundedDegree a x) :
    BoundedDegree a (-x) := by
  intro w hw
  apply hx w
  simpa using hw


lemma Homogeneous.part_mul_right {b : ℕ} {y : WordAlgebra E} (hy : Homogeneous b y)
    (a : ℕ) (x : WordAlgebra E) :
    homogeneousPart (a + b) (x * y) = homogeneousPart a x * y := by
  classical
  rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [homogeneousPart_single]
  rw [← MonoidAlgebra.sum_coeff_single y, Finsupp.sum]
  split_ifs with he
  · simp only [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [MonoidAlgebra.single_mul_single, homogeneousPart_single]
    simp [FreeMonoid.toList_mul, List.length_append, he, hy v hv]
  · simp only [zero_mul, Finset.mul_sum, map_sum, Finset.sum_const_zero]
    apply Finset.sum_eq_zero
    intro v hv
    rw [MonoidAlgebra.single_mul_single, homogeneousPart_single]
    simp [FreeMonoid.toList_mul, List.length_append, hy v hv, he]

lemma Homogeneous.boundedDegree {n : ℕ} {x : WordAlgebra E} (h : Homogeneous n x) :
    BoundedDegree n x :=
  fun w hw => (h w hw).le

lemma BoundedDegree.homogeneous_of_zero {x : WordAlgebra E} (h : BoundedDegree 0 x) :
    Homogeneous 0 x :=
  fun w hw => Nat.eq_zero_of_le_zero (h w hw)

lemma BoundedDegree.lt_weight_of_part_zero {n : ℕ} {x : WordAlgebra E}
    (hx : BoundedDegree n x) (ht : homogeneousPart n x = 0) :
    wordWeight x ≤ n := by
  refine (wordWeight_le_iff _ _).mpr fun w hw => ?_
  have h := hx w hw
  by_contra hn
  have he : w.toList.length = n := by omega
  have hz : (homogeneousPart n x).coeff w = 0 := by rw [ht]; rfl
  rw [homogeneousPart_coeff, ite_eq_left he] at hz
  exact (Finsupp.mem_support_iff.mp hw) hz

lemma BoundedDegree.sum {I : Type*} {n : ℕ} (s : Finset I)
    (x : I → WordAlgebra E) (h : ∀ i ∈ s, BoundedDegree n (x i)) :
    BoundedDegree n (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    intro w hw
    simp at hw
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))


lemma homogeneousPart_zero (x : WordAlgebra E) :
    homogeneousPart 0 x = MonoidAlgebra.single 1 (x.coeff 1) := by
  classical
  ext w
  rw [homogeneousPart_coeff]
  by_cases hw : w = 1
  · subst w
    simp
  · have hl : w.toList.length ≠ 0 := fun h =>
      hw (congrArg FreeMonoid.ofList (List.length_eq_zero_iff.mp h))
    change (if w.toList.length = 0 then x.coeff w else 0) =
      (Finsupp.single (1 : FreeMonoid E) (x.coeff 1)) w
    simp [hl, Ne.symm hw]

/-- The augmentation that evaluates each free variable at zero. -/
def wordAugmentation : WordAlgebra E →+* ZMod 2 where
  toFun x := x.coeff 1
  map_zero' := rfl
  map_one' := by simp [MonoidAlgebra.one_def]
  map_add' x y := by simp
  map_mul' x y := by
    classical
    rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
    let f := fun u : FreeMonoid E => y.coeff.sum fun v a =>
      if u * v = 1 then x.coeff u * a else 0
    have hf (u : FreeMonoid E) (hu : u ≠ 1) : f u = 0 := by
      dsimp [f, Finsupp.sum]
      apply Finset.sum_eq_zero
      intro v hv
      have hne : u * v ≠ 1 := by
        intro h
        have hl := congrArg (fun w : FreeMonoid E => w.toList.length) h
        simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one, List.length_nil] at hl
        exact hu (congrArg FreeMonoid.ofList (List.length_eq_zero_iff.mp (by omega : u.toList.length = 0)))
      simp [hne]
    change ∑ u ∈ x.coeff.support, f u = _
    rw [Finset.sum_eq_single 1 (fun u _ hu => hf u hu)]
    · simp [f]; tauto
    · intro hx
      simp [f, Finsupp.notMem_support_iff.mp hx]

@[simp] lemma wordAugmentation_apply (x : WordAlgebra E) : wordAugmentation x = x.coeff 1 := rfl

lemma wordAugmentation_single_one (c : ZMod 2) :
    wordAugmentation (MonoidAlgebra.single (1 : FreeMonoid E) c) = c := by simp


end DartLean.R163UGP

end

@[expose] public section

/-! Degree operations on finite rows of polynomials in noncommuting words. -/

namespace DartLean.R163UGP

variable {E X : Type*} [Finite X] [DecidableEq X]

/-- The part of a row homogeneous of degree `n`. -/
noncomputable def rowPart (n : ℕ) : (X → WordAlgebra E) →ₗ[ZMod 2] (X → WordAlgebra E) :=
  LinearMap.pi fun i => (homogeneousPart n).comp (LinearMap.proj i)

omit [Finite X] [DecidableEq X] in
@[simp] lemma rowPart_apply (n : ℕ) (x : X → WordAlgebra E) (i : X) :
    rowPart n x i = homogeneousPart n (x i) := rfl

lemma rowPart_mem_positive (n : ℕ) (hn : 0 < n) (x : X → WordAlgebra E) :
    rowPart n x ∈ LinearMap.range joinRows := by
  refine (mem_range_joinRows_iff _).mpr fun i => ?_
  simp [homogeneousPart_coeff, show ¬(0 : ℕ) = n by omega]

omit [Finite X] [DecidableEq X] in
lemma rowPart_part (n : ℕ) (x : X → WordAlgebra E) :
    rowPart n (rowPart n x) = rowPart n x := by
  funext i
  exact (homogeneous_homogeneousPart n (x i)).part_eq

/-- The final-letter coordinates of a positive homogeneous component. -/
noncomputable def rowPartCoords (n : ℕ) (hn : 0 < n) :
    (X → WordAlgebra E) →ₗ[ZMod 2] (X × E →₀ WordAlgebra E) :=
  ((LinearEquiv.ofInjective joinRows joinRows_injective).symm.toLinearMap.restrictScalars (ZMod 2)).comp
    ((rowPart n).codRestrict ((LinearMap.range (joinRows (I := X) (E := E))).restrictScalars (ZMod 2))
      (rowPart_mem_positive n hn))

lemma joinRows_rowPartCoords (n : ℕ) (hn : 0 < n) (x : X → WordAlgebra E) :
    joinRows (rowPartCoords n hn x) = rowPart n x := by
  change (↑((LinearEquiv.ofInjective joinRows joinRows_injective)
    ((LinearEquiv.ofInjective joinRows joinRows_injective).symm ⟨rowPart n x, rowPart_mem_positive n hn x⟩)) :
      X → WordAlgebra E) = rowPart n x
  rw [LinearEquiv.apply_symm_apply]

omit [Finite X] [DecidableEq X] in
lemma rowPart_smul_of_bounds (a b : ℕ) (c : WordAlgebra E) (x : X → WordAlgebra E)
    (hc : BoundedDegree a c) (hx : ∀ i, BoundedDegree b (x i)) :
    rowPart (a + b) (c • x) = homogeneousPart a c • rowPart b x := by
  funext i
  exact hc.part_mul (hx i)

lemma rowPartCoords_smul_of_bounds (a b : ℕ) (hb : 0 < b)
    (c : WordAlgebra E) (x : X → WordAlgebra E)
    (hc : BoundedDegree a c) (hx : ∀ i, BoundedDegree b (x i)) :
    rowPartCoords (a + b) (by omega) (c • x) = homogeneousPart a c • rowPartCoords b hb x := by
  apply joinRows_injective
  rw [joinRows.map_smul, joinRows_rowPartCoords, joinRows_rowPartCoords, rowPart_smul_of_bounds a b c x hc hx]

lemma rowPartCoords_smul_of_homogeneous (a b : ℕ) (hb : 0 < b)
    (c : WordAlgebra E) (x : X → WordAlgebra E)
    (hx : ∀ i, Homogeneous b (x i)) :
    rowPartCoords (a + b) (by omega) (c • x) = homogeneousPart a c • rowPartCoords b hb x := by
  apply joinRows_injective
  rw [joinRows.map_smul, joinRows_rowPartCoords, joinRows_rowPartCoords]
  funext i
  change homogeneousPart (a + b) (c * x i) = homogeneousPart a c * homogeneousPart b (x i)
  rw [(hx i).part_eq, (hx i).part_mul_right]

lemma rowPartCoords_eq_zero_of_bounds (a b : ℕ) (hb : 0 < b) (h : a < b)
    (x : X → WordAlgebra E) (hx : ∀ i, BoundedDegree a (x i)) :
    rowPartCoords b hb x = 0 := by
  apply joinRows_injective
  rw [joinRows_rowPartCoords, map_zero]
  funext i
  exact (hx i).part_zero h

omit [Finite X] [DecidableEq X] in
lemma rowPart_smul_const (n : ℕ) (c : WordAlgebra E) (x : X → WordAlgebra E)
    (hx : ∀ i, Homogeneous 0 (x i)) :
    rowPart n (c • x) = homogeneousPart n c • x := by
  funext i
  change homogeneousPart n (c * x i) = homogeneousPart n c * x i
  exact (hx i).part_mul_right n c

omit [Finite X] [DecidableEq X] in
/-- Multiplication of a constant row by a letter produces a homogeneous
degree-one row. -/
lemma single_letter_smul_const (a : E) (x : X → WordAlgebra E)
    (hx : ∀ i, Homogeneous 0 (x i)) (i : X) :
    Homogeneous 1 ((MonoidAlgebra.single (FreeMonoid.of a) (1 : ZMod 2) • x) i) := by
  have h := (hx i).part_mul_right 1 (MonoidAlgebra.single (FreeMonoid.of a) 1)
  have h' : homogeneousPart 1
      ((MonoidAlgebra.single (FreeMonoid.of a) (1 : ZMod 2) • x) i) =
      (MonoidAlgebra.single (FreeMonoid.of a) (1 : ZMod 2) • x) i := by
    simpa [homogeneousPart_single] using h
  rw [← h']
  exact homogeneous_homogeneousPart _ _


end DartLean.R163UGP

end

@[expose] public section

/-! Positive components modulo linear relations and constant rows. -/

namespace DartLean.R163UGP

variable {E X Y : Type*} [Finite X] [DecidableEq X]

/-- A positive homogeneous component in scalar quotient coordinates. -/
noncomputable def quotientPart (n : ℕ) (hn : 0 < n)
    (q : (X × E →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)) :
    (X → WordAlgebra E) →ₗ[ZMod 2] (Y →₀ WordAlgebra E) :=
  ((extendWordScalars (E := E) q).restrictScalars (ZMod 2)).comp (rowPartCoords n hn)

@[simp] lemma quotientPart_apply (n : ℕ) (hn : 0 < n)
    (q : (X × E →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)) (x : X → WordAlgebra E) :
    quotientPart n hn q x = extendWordScalars q (rowPartCoords n hn x) := rfl

lemma quotientPart_rowPart (n : ℕ) (hn : 0 < n)
    (q : (X × E →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)) (x : X → WordAlgebra E) :
    quotientPart n hn q (rowPart n x) = quotientPart n hn q x := by
  simp only [quotientPart_apply]
  congr 1
  apply joinRows_injective
  rw [joinRows_rowPartCoords, joinRows_rowPartCoords, rowPart_part]

/-- The induced scalar span in the ambient row space. -/
noncomputable def liftRelations (S : Submodule (ZMod 2) (X × E →₀ ZMod 2)) :
    Submodule (WordAlgebra E) (X → WordAlgebra E) :=
  (Submodule.span (WordAlgebra E)
    (constantFinsupp '' (S : Set (X × E →₀ ZMod 2)))).map joinRows

lemma quotientPart_eq_zero_iff (n : ℕ) (hn : 0 < n)
    (q : (X × E →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)) (x : X → WordAlgebra E) :
    quotientPart n hn q x = 0 ↔ rowPart n x ∈ liftRelations (LinearMap.ker q) := by
  rw [quotientPart_apply, ← LinearMap.mem_ker, ker_extendWordScalars,
    ← joinRows_rowPartCoords n hn x]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨y, hy, hxy⟩ => joinRows_injective hxy ▸ hy⟩

lemma quotientPart_smul_of_bounds (a b : ℕ) (hb : 0 < b)
    (q : (X × E →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2))
    (c : WordAlgebra E) (x : X → WordAlgebra E)
    (hc : BoundedDegree a c) (hx : ∀ i, BoundedDegree b (x i)) :
    quotientPart (a + b) (by omega) q (c • x) =
      homogeneousPart a c • quotientPart b hb q x := by
  simp only [quotientPart_apply, rowPartCoords_smul_of_bounds a b hb c x hc hx, map_smul]

lemma quotientPart_smul_of_linear (n : ℕ) (hn : 0 < n)
    (q : (X × E →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)) (c : WordAlgebra E)
    (x : X → WordAlgebra E) (hx : ∀ i, Homogeneous 1 (x i))
    (hz : q (wordSlice 1 (rowPartCoords 1 (by decide) x)) = 0) :
    quotientPart n hn q (c • x) = 0 := by
  obtain ⟨l, hl⟩ := exists_scalarCoordinates x hx
  have he : rowPartCoords 1 (by decide) x = constantFinsupp l := by
    apply joinRows_injective
    rw [joinRows_rowPartCoords, ← scalarCoordinates_eq_constantFinsupp, hl]
    funext i
    exact (hx i).part_eq
  rw [he, wordSlice_constantFinsupp_one] at hz
  have haux : rowPartCoords ((n - 1) + 1) (by omega) (c • x) =
      homogeneousPart (n - 1) c • rowPartCoords 1 (by decide) x :=
    rowPartCoords_smul_of_homogeneous _ _ (by decide) c x hx
  have hlen : (n - 1) + 1 = n := by omega
  simp only [hlen] at haux
  simp only [quotientPart_apply, haux, he, map_smul, extendWordScalars_constant, hz, map_zero, smul_zero]

lemma quotientPart_smul_of_const (n : ℕ) (hn : 0 < n)
    (q : (X × E →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)) (c : WordAlgebra E)
    (x : X → WordAlgebra E) (hx : ∀ i, Homogeneous 0 (x i))
    (hz : ∀ a : E, q (wordSlice 1 (rowPartCoords 1 (by decide)
      (MonoidAlgebra.single (FreeMonoid.of a) (1 : ZMod 2) • x))) = 0) :
    quotientPart n hn q (c • x) = 0 := by
  have hp : quotientPart n hn q (c • x) =
      quotientPart n hn q (homogeneousPart n c • x) := by
    rw [← quotientPart_rowPart, rowPart_smul_const n c x hx]
  rw [hp, ← MonoidAlgebra.sum_coeff_single (homogeneousPart n c), Finsupp.sum,
    Finset.sum_smul, map_sum]
  apply Finset.sum_eq_zero
  intro w hw
  have hlen := homogeneous_homogeneousPart n c w hw
  rcases w.toList.eq_nil_or_concat' with h | ⟨l, a, h⟩
  · rw [h] at hlen
    simp at hlen
    omega
  · have hw' : w = FreeMonoid.ofList l * FreeMonoid.of a := congrArg FreeMonoid.ofList h
    have he : MonoidAlgebra.single w ((homogeneousPart n c).coeff w) =
        MonoidAlgebra.single (FreeMonoid.ofList l) ((homogeneousPart n c).coeff w) *
          MonoidAlgebra.single (FreeMonoid.of a) 1 := by
      rw [MonoidAlgebra.single_mul_single, mul_one, ← hw']
    rw [he, mul_smul]
    exact quotientPart_smul_of_linear n hn q _ _ (single_letter_smul_const a x hx) (hz a)

/-- Extend vanishing on scalar multiples of generators to their left span. -/
lemma quotientPart_zero_of_mem_span (n : ℕ) (hn : 0 < n)
    (q : (X × E →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2))
    (S : Set (X → WordAlgebra E))
    (hz : ∀ x ∈ S, ∀ c : WordAlgebra E, quotientPart n hn q (c • x) = 0)
    {x : X → WordAlgebra E} (hx : x ∈ Submodule.span (WordAlgebra E) S) :
    quotientPart n hn q x = 0 := by
  suffices ∀ c : WordAlgebra E, quotientPart n hn q (c • x) = 0 by
    simpa only [one_smul] using this (1 : WordAlgebra E)
  induction hx using Submodule.span_induction with
  | mem y hy => exact hz y hy
  | zero => simp
  | add y z _ _ hy hz => intro c; rw [smul_add, map_add, hy, hz, add_zero]
  | smul a y _ hy => intro c; rw [smul_smul]; exact hy _

/-- Scalar coordinates of a degree-one row. -/
noncomputable def linearRowCoords : (X → WordAlgebra E) →ₗ[ZMod 2] (X × E →₀ ZMod 2) :=
  (wordSlice 1).comp (rowPartCoords 1 (by decide))

lemma joinRows_linearRowCoords (x : X → WordAlgebra E) (hx : ∀ i, Homogeneous 1 (x i)) :
    joinRows (constantFinsupp (linearRowCoords x)) = x := by
  obtain ⟨l, hl⟩ := exists_scalarCoordinates x hx
  rw [scalarCoordinates_eq_constantFinsupp] at hl
  have he : rowPartCoords 1 (by decide) x = constantFinsupp l := by
    apply joinRows_injective
    rw [joinRows_rowPartCoords, hl]
    funext i
    exact (hx i).part_eq
  change joinRows (constantFinsupp (wordSlice 1 (rowPartCoords 1 (by decide) x))) = x
  rw [he, wordSlice_constantFinsupp_one, hl]

lemma liftRelations_span_le (W : Set (X → WordAlgebra E))
    (hW : ∀ x ∈ W, ∀ i, Homogeneous 1 (x i)) :
    liftRelations (Submodule.span (ZMod 2) (linearRowCoords (E := E) '' W)) ≤
      Submodule.span (WordAlgebra E) W := by
  rw [liftRelations, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rw [joinRows_linearRowCoords u (hW u hu)]
    exact Submodule.subset_span hu
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smulₛₗ, joinRows.map_smul]
    exact Submodule.smul_mem _ _ hx


end DartLean.R163UGP

end
