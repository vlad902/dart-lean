module

public import DartLean.Slop.Rings.R_133.Basis
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.RingTheory.Algebraic.Defs

@[expose] public section

/-! # Finite data from the faithful word representation -/

namespace DartLean.R_133

open CohnPath

noncomputable section


variable (prm : R_133.Param)

open scoped Classical in
def entry (A : End_ prm) (i j : Unit × List prm.X) : prm.K :=
  A (Finsupp.single i 1) j

private theorem finite_range_diagonal (a : R_133 prm) :
    (Set.range fun i => entry prm (rep prm a) i i).Finite := by
  classical
  have ha : a ∈ Submodule.span prm.K (Set.range (S prm).basisFam) := by
    rw [(S prm).span_basisFam_eq_top (adjoin_S_eq_top prm)]
    trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ha
  have hc' : Finsupp.linearCombination prm.K (S prm).basisFam c = a := by
    rw [Finsupp.linearCombination_apply]
    exact hc
  let std : CKSys (End_ prm) (sr prm) (sr prm) := stdCK
  have hrep : rep prm a = Finsupp.linearCombination prm.K std.basisFam c := by
    rw [← rep_comp_basisFam prm, ← Finsupp.apply_linearCombination, hc']
    rfl
  rw [hrep, Finsupp.linearCombination_apply, Finsupp.sum]
  have hsum : ∀ s : Finset (Option (PairIdx (sr prm) (sr prm))),
      (Set.range fun i =>
        entry prm (∑ j ∈ s, c j • std.basisFam j) i i).Finite := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp [entry]
    | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        have hterm : (Set.range fun i => entry prm (c j • std.basisFam j) i i).Finite := by
          refine (Set.Finite.insert (c j) (Set.finite_singleton 0)).subset ?_
          rintro _ ⟨⟨v, w⟩, rfl⟩
          dsimp only [entry]
          change c j * (std.basisFam j (Finsupp.single (v, w) 1)) (v, w) ∈ _
          cases j with
          | none => simp [std]
          | some q =>
              dsimp only [std]
              rw [stdCK_basisFam_some_single]
              split_ifs with h
              · rw [Finsupp.single_apply]
                split <;> simp
              · simp
        refine (Set.Finite.image2 (· + ·) hterm ih).subset ?_
        rintro _ ⟨i, rfl⟩
        exact ⟨_, ⟨i, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
  exact hsum c.support

/-- A nonalgebraic element has a two-step path in the off-diagonal support
of its faithful word representation. -/
theorem exists_offDiagonal_path (a : R_133 prm) (ha : ¬ IsAlgebraic prm.K a) :
    ∃ i j k : Unit × List prm.X,
      i ≠ j ∧ j ≠ k ∧ entry prm (rep prm a) i j ≠ 0 ∧
      entry prm (rep prm a) j k ≠ 0 := by
  classical
  by_contra hpath
  let A := rep prm a
  let d (i : Unit × List prm.X) := entry prm A i i
  let D := (finite_range_diagonal prm a).toFinset
  let p := ∏ c ∈ D, (Polynomial.X - Polynomial.C c)
  have hd (i : Unit × List prm.X) : d i ∈ D :=
    (Set.Finite.mem_toFinset _).mpr ⟨i, rfl⟩
  have hp (i : Unit × List prm.X) : p.eval (d i) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (hd i) (by simp)
  have hpne : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => Polynomial.X_sub_C_ne_zero c
  have ht (i j : Unit × List prm.X) (hij : i ≠ j)
      (hval : entry prm A i j ≠ 0) :
      A (Finsupp.single j 1) = d j • Finsupp.single j 1 := by
    ext k
    by_cases hjk : j = k
    · subst k
      simp [d, entry]
    · have hz : entry prm A j k = 0 := by
        by_contra h
        exact hpath ⟨i, j, k, hij, hjk, hval, h⟩
      simpa [entry, Finsupp.single_eq_of_ne (Ne.symm hjk)] using hz
  have hkill (i : Unit × List prm.X) :
      Polynomial.aeval A p (A (Finsupp.single i 1) - d i • Finsupp.single i 1) = 0 := by
    let v := A (Finsupp.single i 1) - d i • Finsupp.single i 1
    change Polynomial.aeval A p v = 0
    conv_lhs => rw [← Finsupp.sum_single v]
    rw [map_finsuppSum]
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hij : i ≠ j := by
      rintro rfl
      exact Finsupp.notMem_support_iff.mpr (by simp [v, d, entry]) hj
    have hval : entry prm A i j ≠ 0 := by
      simpa [v, entry, Finsupp.single_eq_of_ne (Ne.symm hij)] using
        Finsupp.mem_support_iff.mp hj
    rw [← Finsupp.smul_single_one, map_smul,
      Module.End.aeval_apply_of_mem_apply_eq_smul (ht i j hij hval), hp, zero_smul, smul_zero]
  have hfac (i : Unit × List prm.X) :
      ∃ q : Polynomial prm.K, p = (Polynomial.X - Polynomial.C (d i)) * q :=
    Polynomial.dvd_iff_isRoot.mpr (hp i)
  have hzero : Polynomial.aeval A (p * p) = 0 := by
    refine end_ext fun i c => ?_
    obtain ⟨q, hq⟩ := hfac i
    have hprod : p * p = q * (p * (Polynomial.X - Polynomial.C (d i))) := by
      conv_lhs => arg 2; rw [hq]
      ac_rfl
    have hone : Polynomial.aeval A (p * p) (Finsupp.single i 1) = 0 := by
      rw [hprod, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      change Polynomial.aeval A q
        (Polynomial.aeval A p (A (Finsupp.single i 1) - d i • Finsupp.single i 1)) = 0
      rw [hkill, map_zero]
    rw [← Finsupp.smul_single_one, map_smul, hone, smul_zero]
    rfl
  apply ha
  refine ⟨p * p, mul_ne_zero hpne hpne, rep_injective prm ?_⟩
  rw [← Polynomial.aeval_algHom_apply, map_zero]
  exact hzero


/-- A finite weighted collection of word entries prescribing the first four
moments of a nonalgebraic element. -/
theorem exists_finite_moments (a : R_133 prm) (ha : ¬ IsAlgebraic prm.K a)
    (moments : Fin 4 → prm.K) :
    ∃ c : ((Unit × List prm.X) × (Unit × List prm.X)) →₀ prm.K,
      ∀ n : Fin 4,
        c.sum (fun ij k => k * entry prm ((rep prm a) ^ (n : ℕ)) ij.1 ij.2) =
          moments n := by
  classical
  let A := rep prm a
  let col (i : Fin 4) : (Fin 4 → prm.K) →ₗ[prm.K] prm.K := LinearMap.proj i
  let ev (ij : (Unit × List prm.X) × (Unit × List prm.X)) :
      End_ prm →ₗ[prm.K] prm.K :=
    (FunLike.evalLinearMap prm.K (PMod prm.K Unit prm.X) ij.2).comp (LinearMap.applyₗ (Finsupp.single ij.1 1))
  let E : (Fin 4 → prm.K) →ₗ[prm.K] End_ prm :=
    ∑ i : Fin 4, (col i).smulRight (A ^ (i : ℕ))
  have hE (x : Fin 4 → prm.K) : E x = ∑ i : Fin 4, x i • A ^ (i : ℕ) := by
    simp [E, col]
  let L ij := (ev ij).comp E
  let target : (Fin 4 → prm.K) →ₗ[prm.K] prm.K := ∑ i : Fin 4, moments i • col i
  have hspan : target ∈ Submodule.span prm.K (Set.range L) := by
    refine FiniteDimensional.mem_span_of_iInf_ker_le_ker ?_
    intro x hx
    rw [Submodule.mem_iInf] at hx
    have hzero : E x = 0 := by
      refine end_ext fun i k => ?_
      rw [← Finsupp.smul_single_one, map_smul, LinearMap.zero_apply]
      have hi : E x (Finsupp.single i 1) = 0 := by
        ext j
        exact (LinearMap.mem_ker.mp (hx (i, j)) : L (i, j) x = 0)
      rw [hi, smul_zero]
    have hx0 : x = 0 := by
      let p := ∑ i : Fin 4, Polynomial.monomial (i : ℕ) (x i)
      have hp : Polynomial.aeval A p = E x := by
        rw [hE]
        simp [p, Polynomial.aeval_monomial, Algebra.smul_def]
      have hp0 : p = 0 := by
        by_contra hpne
        exact ha ⟨p, hpne, rep_injective prm (by
          rw [← Polynomial.aeval_algHom_apply, map_zero, hp, hzero])⟩
      funext n
      have hn := congrArg (fun q : Polynomial prm.K => q.coeff n.val) hp0
      simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, Fin.val_inj] using hn
    rw [hx0]
    exact LinearMap.mem_ker.mpr (map_zero target)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  refine ⟨c, fun n => ?_⟩
  let xn : Fin 4 → prm.K := Pi.single n 1
  have hEn : E xn = A ^ (n : ℕ) := by
    rw [hE, Finset.sum_eq_single n]
    · simp [xn]
    · intro i _ hi
      simp [xn, Pi.single_eq_of_ne hi]
    · simp
  have hn := congrArg (fun f : (Fin 4 → prm.K) →ₗ[prm.K] prm.K => f xn) hc
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply] at hn
  change ∑ ij ∈ c.support, c ij * ev ij (E xn) = _ at hn
  rw [hEn] at hn
  have ht : target xn = moments n := by
    simp only [target, LinearMap.sum_apply, LinearMap.smul_apply, col,
      LinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single n]
    · simp [xn]
    · intro i _ hi
      simp [xn, Pi.single_eq_of_ne hi]
    · simp
  rw [ht] at hn
  exact hn

end

end DartLean.R_133

/-! # Finite coordinate compressions and the omitted intermediate word -/

namespace DartLean.R_133

section Compression

variable {K I : Type*} [Field K]

/-- Forget coordinates outside a finite set. -/
noncomputable def restrictWords (T : Finset I) : (I →₀ K) →ₗ[K] ({i // i ∈ T} →₀ K) :=
  Finsupp.lsubtypeDomain (R := K) (M := K) (T : Set I)

/-- Extend the compressed coordinates by zero. -/
noncomputable def extendWords (T : Finset I) : ({i // i ∈ T} →₀ K) →ₗ[K] (I →₀ K) :=
  Finsupp.lmapDomain K K Subtype.val

private theorem extendWords_restrictWords [DecidableEq I] (T : Finset I) (x : I →₀ K) (i : I) :
    extendWords T (restrictWords T x) i = if i ∈ T then x i else 0 := by
  classical
  by_cases hi : i ∈ T
  · rw [ite_eq_left hi]
    change (restrictWords T x).mapDomain Subtype.val (⟨i, hi⟩ : {i // i ∈ T}).val = _
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    rfl
  · rw [ite_eq_right hi]
    apply Finsupp.notMem_support_iff.mp
    intro hm
    obtain ⟨j, _, hji⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
    exact hi (hji ▸ j.property)

private theorem extendWords_restrictWords_of_support (T : Finset I)
    (x : I →₀ K) (hx : x.support ⊆ T) : extendWords T (restrictWords T x) = x := by
  classical
  ext i
  rw [extendWords_restrictWords]
  by_cases hi : i ∈ T
  · simp [hi]
  · have hxi : x i = 0 := Finsupp.notMem_support_iff.mp fun h => hi (hx h)
    simp [hi, hxi]

/-- Compress a word operator to a finite set of coordinates. -/
noncomputable def compressWords (T : Finset I) (A : Module.End K (I →₀ K)) :
    Module.End K ({i // i ∈ T} →₀ K) :=
  (restrictWords T).comp (A.comp (extendWords T))

theorem compressWords_pow_apply (T : Finset I) (A : Module.End K (I →₀ K))
    (v : I →₀ K) (n : ℕ) (h : ∀ k < n, ((A ^ k) v).support ⊆ T) :
    (compressWords T A ^ n) (restrictWords T v) = restrictWords T ((A ^ n) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    change restrictWords T (A (extendWords T (restrictWords T ((A ^ n) v)))) = _
    rw [extendWords_restrictWords_of_support T _ (h n (Nat.lt_succ_self n))]


private theorem compressWords_square_agrees (T : Finset I) (A : Module.End K (I →₀ K))
    (v : I →₀ K) (hv : v.support ⊆ T) (hAv : (A v).support ⊆ T) :
    compressWords T (A ^ 2) (restrictWords T v) =
      (compressWords T A ^ 2) (restrictWords T v) := by
  have hp : (compressWords T A ^ 2) (restrictWords T v) =
      restrictWords T ((A ^ 2) v) := by
    apply compressWords_pow_apply
    intro n hn
    have h : n = 0 ∨ n = 1 := by omega
    obtain rfl | rfl := h
    · simpa using hv
    · simpa using hAv
  rw [hp]
  simp only [compressWords, LinearMap.comp_apply, extendWords_restrictWords_of_support T v hv]

/-- Omitting just one active intermediate word produces a single outer
product in the difference between the compressed square and the square
of the compression. -/
theorem compressWords_square_defect [DecidableEq I] (T : Finset I) (A : Module.End K (I →₀ K))
    (v : I →₀ K) (j : I) (hj : j ∉ T) (hv : v.support ⊆ T)
    (hAv : (A v).support ⊆ insert j T) :
    (compressWords T (A ^ 2) - compressWords T A ^ 2 : Module.End K ({i // i ∈ T} →₀ K)) (restrictWords T v) =
      A v j • restrictWords T (A (Finsupp.single j 1)) := by
  classical
  have hgap : A v - extendWords T (restrictWords T (A v)) = Finsupp.single j (A v j) := by
    ext i
    rw [sub_apply, extendWords_restrictWords]
    by_cases hi : i = j
    · subst i
      simp [hj]
    · by_cases hti : i ∈ T
      · simp [hti, Finsupp.single_eq_of_ne hi]
      · have hzi : A v i = 0 := Finsupp.notMem_support_iff.mp fun hs => by
          have := hAv hs
          exact (Finset.mem_insert.mp this).elim hi hti
        simp [hti, Finsupp.single_eq_of_ne hi, hzi]
  have hi : extendWords T (restrictWords T v) = v :=
    extendWords_restrictWords_of_support T v hv
  rw [LinearMap.sub_apply, sq (compressWords T A), mul_apply_eq_comp, sq A]
  simp only [compressWords, LinearMap.comp_apply, hi, mul_apply_eq_comp]
  rw [← map_sub, ← map_sub, hgap, ← Finsupp.smul_single_one, map_smul, map_smul]


/-- Compression in finitely many independent tagged copies of the word space. -/
noncomputable def taggedCompression {J : Type*} (T : J → Finset I)
    (A : Module.End K (I →₀ K)) : Module.End K (∀ j, {i // i ∈ T j} →₀ K) :=
  LinearMap.pi fun j => (compressWords (T j) A).comp (LinearMap.proj j)

theorem taggedCompression_pow_apply {J : Type*} (T : J → Finset I)
    (A : Module.End K (I →₀ K)) (u : ∀ j, {i // i ∈ T j} →₀ K) (n : ℕ) (j : J) :
    ((taggedCompression T A ^ n) u) j = (compressWords (T j) A ^ n) (u j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change (compressWords (T j) A) (((taggedCompression T A ^ n) u) j) = _
    rw [ih]

end Compression


section WordData

universe u

variable (prm : R_133.Param.{u})

/-- Finitely many tags and word coordinates that realize the four moments
and a nonzero pairing across the omitted coordinate. -/
structure MomentWordData (a : R_133 prm) where
  Tags : Type u
  tagFinite : Fintype Tags
  words : Tags → Finset (Unit × List prm.X)
  vector : ∀ j, {i // i ∈ words j} →₀ prm.K
  row : (∀ j, {i // i ∈ words j} →₀ prm.K) →ₗ[prm.K] prm.K
  moments : ∀ n : Fin 4, row ((taggedCompression words (rep prm a) ^ (n : ℕ)) vector) =
    if n = 1 ∨ n = 2 then 1 else 0
  nonzero_pairing :
    row ((taggedCompression words (rep prm a ^ 2) -
      taggedCompression words (rep prm a) ^ 2 :
      Module.End prm.K (∀ j, {i // i ∈ words j} →₀ prm.K)) vector) = 1

/-- Build the word data by appending a separately tagged omitted
intermediate word to finitely many moment-testing copies. -/
theorem nonempty_momentWordData (a : R_133 prm) (ha : ¬ IsAlgebraic prm.K a) :
    Nonempty (MomentWordData prm a) := by
  classical
  let A := rep prm a
  obtain ⟨i, j, k, hij, hjk, haij, hajk⟩ := exists_offDiagonal_path prm a ha
  let e (p : Unit × List prm.X) := Finsupp.single p (1 : prm.K)
  let T₀ := insert i (insert k ((A (e i)).support.erase j))
  have hjT : j ∉ T₀ := by simp [T₀, Ne.symm hij, hjk]
  have hiT : i ∈ T₀ := by simp [T₀]
  have hkT : k ∈ T₀ := by simp [T₀]
  have hAT : (A (e i)).support ⊆ insert j T₀ := by
    intro s hs
    by_cases he : s = j
    · simp [he]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨he, hs⟩)))
  have heT : (e i).support ⊆ T₀ := by simp [e, hiT]
  let b₀ := (entry prm A i j * entry prm A j k)⁻¹
  let v₀ := restrictWords T₀ (e i)
  let H₀ := compressWords T₀ A
  let μ (n : Fin 4) := b₀ * (H₀ ^ (n : ℕ)) v₀ ⟨k, hkT⟩
  let target (n : Fin 4) : prm.K := (if n = 1 ∨ n = 2 then 1 else 0) - μ n
  obtain ⟨c, hc⟩ := exists_finite_moments prm a ha target
  let J := Option {ij // ij ∈ c.support}
  let inWord (m : {ij // ij ∈ c.support}) := m.val.1
  let outWord (m : {ij // ij ∈ c.support}) := m.val.2
  let T₁ (m : {ij // ij ∈ c.support}) :=
    insert (outWord m) ((Finset.range 4).biUnion fun n => ((A ^ n) (e (inWord m))).support)
  let T : J → Finset (Unit × List prm.X) := fun m => m.elim T₀ T₁
  let u : ∀ m : J, {p // p ∈ T m} →₀ prm.K :=
    fun m => match m with
    | none => v₀
    | some t => restrictWords (T₁ t) (e (inWord t))
  have hout (m : {ij // ij ∈ c.support}) : outWord m ∈ T₁ m := by simp [T₁]
  let g (m : J) : ({p // p ∈ T m} →₀ prm.K) →ₗ[prm.K] prm.K :=
    match m with
    | none => b₀ • FunLike.evalLinearMap prm.K ({p // p ∈ T none} →₀ prm.K) ⟨k, hkT⟩
    | some t => c t.val • FunLike.evalLinearMap prm.K ({p // p ∈ T (some t)} →₀ prm.K) ⟨outWord t, hout t⟩
  let w : (∀ m : J, {p // p ∈ T m} →₀ prm.K) →ₗ[prm.K] prm.K :=
    ∑ m, (g m).comp (LinearMap.proj m)
  have hTm (m : {ij // ij ∈ c.support}) (n : ℕ) (hn : n < 4) :
      ((A ^ n) (e (inWord m))).support ⊆ T₁ m := by
    intro p hp
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn, hp⟩)
  have hw (v : ∀ m : J, {p // p ∈ T m} →₀ prm.K) :
      w v = g none (v none) + ∑ m : {ij // ij ∈ c.support}, g (some m) (v (some m)) := by
    simp only [w, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    exact Fintype.sum_option (fun m : Option {ij // ij ∈ c.support} => g m (v m))
  have hpow (n : Fin 4) :
      w ((taggedCompression T A ^ (n : ℕ)) u) =
      if n = 1 ∨ n = 2 then 1 else 0 := by
    rw [hw, taggedCompression_pow_apply]
    change μ n + _ = _
    have hsum :
        (∑ m : {ij // ij ∈ c.support},
          g (some m) (((taggedCompression T A ^ (n : ℕ)) u) (some m))) = target n := by
      rw [← hc n, Finsupp.sum]
      conv_rhs => rw [← Finset.sum_attach c.support]
      apply Finset.sum_congr rfl
      intro m _
      rw [taggedCompression_pow_apply]
      change c m.val *
        ((compressWords (T₁ m) A ^ (n : ℕ)) (restrictWords (T₁ m) (e (inWord m))))
          ⟨outWord m, hout m⟩ = _
      rw [compressWords_pow_apply _ _ _ _ (fun l hl => hTm m l (lt_trans hl n.isLt))]
      rfl
    rw [hsum]
    dsimp [target]
    abel
  have hpair :
      w ((taggedCompression T (A ^ 2) - taggedCompression T A ^ 2 :
        Module.End prm.K (∀ m : J, {p // p ∈ T m} →₀ prm.K)) u) = 1 := by
    rw [hw]
    have hmain :
        g none (((taggedCompression T (A ^ 2) - taggedCompression T A ^ 2 :
          Module.End prm.K (∀ m : J, {p // p ∈ T m} →₀ prm.K)) u) none) = 1 := by
      rw [LinearMap.sub_apply, Pi.sub_apply, taggedCompression_pow_apply]
      change g none ((compressWords T₀ (A ^ 2) - compressWords T₀ A ^ 2 :
        Module.End prm.K ({p // p ∈ T₀} →₀ prm.K)) v₀) = _
      rw [compressWords_square_defect _ _ _ _ hjT heT hAT]
      change b₀ * (A (e i) j * (A (e j) k)) = _
      exact inv_mul_cancel₀ (mul_ne_zero haij hajk)
    have hrest (m : {ij // ij ∈ c.support}) :
        g (some m) (((taggedCompression T (A ^ 2) - taggedCompression T A ^ 2 :
          Module.End prm.K (∀ m : J, {p // p ∈ T m} →₀ prm.K)) u) (some m)) = 0 := by
      rw [LinearMap.sub_apply, Pi.sub_apply, taggedCompression_pow_apply]
      have hu_eq : u (some m) =
          restrictWords (T (some m)) (e (inWord m)) := rfl
      have hsup : (e (inWord m)).support ⊆ T (some m) := by
        simpa only [T, Option.elim_some, pow_zero, one_apply_eq_self] using hTm m 0 (by decide)
      have hAsup : (A (e (inWord m))).support ⊆ T (some m) := by
        simpa only [T, Option.elim_some, pow_one] using hTm m 1 (by decide)
      change g (some m)
        (compressWords (T (some m)) (A ^ 2) (u (some m)) -
          (compressWords (T (some m)) A ^ 2) (u (some m))) = _
      rw [hu_eq, compressWords_square_agrees _ _ _ hsup hAsup, sub_self, map_zero]
    rw [hmain, Finset.sum_eq_zero (fun m _ => hrest m), add_zero]
  exact ⟨⟨J, inferInstance, T, u, w, hpow, hpair⟩⟩

end WordData

end DartLean.R_133
