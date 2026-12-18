module

public import DartLean.Slop.Regular.VonNeumannRegular
public import DartLean.Slop.Regular.CleanContinuous
public import DartLean.Slop.Injectivity.OrthogonalShift
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

/-! # The summation obstruction to injectivity of simple modules

Injectivity would extend the finite sum on a direct sum of simple modules to their
product. Evaluating that extension on a sequence of mutually dual ring multipliers
makes all of its coordinates detect one cyclic generator. A second multiplier
makes those coordinates incompatible with finite support on an essential right ideal.
-/

namespace DartLean.VRingSummation

variable {Q T : Type*} [Ring Q] [AddCommGroup T] [Module Q T]

/-- An injective module admits a linear extension of finite summation to the product. -/
theorem exists_summation (hT : Module.Injective Q T) :
    ∃ σ : (ℕ → T) →ₗ[Q] T, ∀ (i : ℕ) (t : T), σ (Pi.single i t) = t := by
  classical
  let inclusion : (ℕ →₀ T) →ₗ[Q] (ℕ → T) :=
    { toFun := fun f => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective inclusion := fun _ _ h => Finsupp.ext (congrFun h)
  obtain ⟨σ, hσ⟩ := hT.out inclusion hinj
    (Finsupp.lsum ℕ fun _ => (LinearMap.id : T →ₗ[Q] T))
  refine ⟨σ, fun i t => ?_⟩
  have heq : inclusion (Finsupp.single i t) = Pi.single i t := by
    funext j
    change Finsupp.single i t j = (Pi.single (M := fun _ : ℕ => T) i t) j
    by_cases h : j = i
    · subst j
      simp
    · simp [Finsupp.single_eq_of_ne h, Pi.single_eq_of_ne h]
  rw [← heq]
  simpa only [LinearMap.comp_apply, Finsupp.lsum_single, LinearMap.id_apply] using
    hσ (Finsupp.single i t)

/-- Two elements annihilating the same nonzero vector have a nonzero common right annihilator
in a regular ring. -/
theorem exists_common_right_annihilator (hQ : IsVonNeumannRegular Q)
    {t : T} (ht : t ≠ 0) {a b : Q} (ha : a • t = 0) (hb : b • t = 0) :
    ∃ z : Q, z ≠ 0 ∧ a * z = 0 ∧ b * z = 0 := by
  let I : Ideal Q := Ideal.span {a} ⊔ Ideal.span {b}
  have hI : I.FG := (Submodule.fg_span_singleton a).sup (Submodule.fg_span_singleton b)
  obtain ⟨e, heI, he⟩ := exists_idempotent_gen_of_vonNeumannRegular hQ I hI
  have hmem {x : Q} (hx : x ∈ I) : x • t = 0 := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    rw [add_smul, mul_smul, mul_smul, ha, hb, smul_zero, smul_zero, add_zero]
  have he1 : e ≠ 1 := fun h => ht (by simpa [h] using hmem heI)
  have haa := he a (Submodule.mem_sup_left (Ideal.mem_span_singleton_self a))
  have hbb := he b (Submodule.mem_sup_right (Ideal.mem_span_singleton_self b))
  exact ⟨1 - e, sub_ne_zero.mpr he1.symm, by rw [mul_sub, mul_one, haa, sub_self],
    by rw [mul_sub, mul_one, hbb, sub_self]⟩

/-- Summation and multiplier interpolation in an injective simple module give a nonzero
common fixed point for the source idempotents in the regular module. -/
theorem exists_common_fixed_of_injective [IsSimpleModule Q T] (hQ : IsVonNeumannRegular Q)
    {g x y : ℕ → Q} {t : T} (ht : t ≠ 0) (hgt : ∀ i, g i • t = t)
    (hgg : ∀ i, g i * g (i + 1) = g (i + 1))
    (hxy : ∀ i j, y i * x j = if i = j then g i else 0)
    (hyg : ∀ i, g i * y i = y i)
    (hinterp : ∀ b : ℕ → Q, ∃ c : Q,
      (∀ i, c * x i = x i * (1 - b (i + 1)) * g i) ∧
      (∀ i, y i * c = g i * (1 - b (i + 1)) * y i))
    (hi : Module.Injective Q T) :
    ∃ q z : Q, z ≠ 0 ∧ (∀ i, y i * q * z = z) ∧ (∀ i, g i * z = z) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_summation hi
  obtain ⟨q, hq⟩ := IsSimpleModule.toSpanSingleton_surjective Q ht (σ (fun i => x i • t))
  change q • t = σ (fun i => x i • t) at hq
  let b (i : ℕ) := y i * q
  have hbt (i : ℕ) : b i • t = t := by
    change (y i * q) • t = t
    have hv : y i • (fun j => x j • t) = Pi.single i t := by
      funext j
      rw [Pi.smul_apply, ← mul_smul, hxy]
      by_cases h : i = j
      · subst j
        simp [hgt]
      · simp [h]
    rw [mul_smul, hq, ← map_smul, hv, hσ]
  obtain ⟨c, hcx, hyc⟩ := hinterp b
  have hcq : (c * q) • t = 0 := by
    rw [mul_smul, hq, ← map_smul]
    have hz : c • (fun i => x i • t) = 0 := by
      funext i
      rw [Pi.smul_apply, ← mul_smul, hcx, mul_smul, mul_smul, hgt, sub_smul,
        one_smul, hbt, sub_self, smul_zero]
      rfl
    rw [hz, map_zero]
  obtain ⟨z, hz, hcz, hbz⟩ := exists_common_right_annihilator hQ ht hcq
    (show (1 - b 0) • t = 0 by rw [sub_smul, one_smul, hbt, sub_self])
  have hb₀ : b 0 * z = z := by
    rw [sub_mul, one_mul, sub_eq_zero] at hbz
    exact hbz.symm
  have hbz_all (i : ℕ) : b i * z = z := by
    induction i with
    | zero => exact hb₀
    | succ i ih =>
      have hnext : g i * b (i + 1) = b (i + 1) := by
        dsimp only [b]
        rw [← mul_assoc, ← hyg (i + 1), ← mul_assoc, hgg]
      have hgz : g i * z = z := by
        conv_lhs => rw [← ih]
        change g i * ((y i * q) * z) = z
        rw [← mul_assoc, ← mul_assoc, hyg]
        exact ih
      have hh := congrArg (fun w : Q => y i * w) hcz
      change y i * ((c * q) * z) = y i * 0 at hh
      rw [mul_zero, ← mul_assoc, ← mul_assoc, hyc, mul_assoc (g i * _),
        mul_assoc (g i * _), show y i * q = b i from rfl, ih, mul_sub, mul_one,
        sub_mul, hgz, hnext, sub_eq_zero] at hh
      exact hh.symm
  refine ⟨q, z, hz, hbz_all, fun i => ?_⟩
  calc g i * z = g i * (y i * q * z) := by rw [hbz_all]
    _ = z := by rw [← mul_assoc, ← mul_assoc, hyg, hbz_all]

/-- Dual multipliers with decreasing source idempotents obstruct injectivity of a simple module
whose nonzero vector is fixed by all the sources. The interpolation and support assumptions are
the two properties of the coordinate multipliers supplied by the essential right ideal. -/
theorem not_injective_of_dual_sequence [IsSimpleModule Q T] (hQ : IsVonNeumannRegular Q)
    {g x y : ℕ → Q} {t : T} (ht : t ≠ 0) (hgt : ∀ i, g i • t = t)
    (hgg : ∀ i, g i * g (i + 1) = g (i + 1))
    (hxy : ∀ i j, y i * x j = if i = j then g i else 0)
    (hyg : ∀ i, g i * y i = y i)
    (hinterp : ∀ b : ℕ → Q, ∃ c : Q,
      (∀ i, c * x i = x i * (1 - b (i + 1)) * g i) ∧
      (∀ i, y i * c = g i * (1 - b (i + 1)) * y i))
    (hsupport : ∀ a : Q, a ≠ 0 → ∃ r : Q, a * r ≠ 0 ∧ ∃ i, y i * (a * r) = 0) :
    ¬ Module.Injective Q T := by
  intro hi
  obtain ⟨q, z, hz, hbz_all, _⟩ :=
    exists_common_fixed_of_injective hQ ht hgt hgg hxy hyg hinterp hi
  have hqz : q * z ≠ 0 := fun he => hz (by
    simpa only [mul_assoc, he, mul_zero] using (hbz_all 0).symm)
  obtain ⟨r, hr, i, hir⟩ := hsupport (q * z) hqz
  apply hr
  have hzr : z * r = 0 := by
    rw [← mul_assoc, ← mul_assoc, hbz_all] at hir
    exact hir
  rw [mul_assoc, hzr, mul_zero]

open MulOpposite

/-- Coordinate extensions for orthogonal copies of decreasing source idempotents. -/
theorem not_injective_of_orthogonal_copies [IsSimpleModule Q T]
    (hQ : IsVonNeumannRegular Q) (hI : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ)
    {g p x v : ℕ → Q} {t : T} (ht : t ≠ 0) (hgt : ∀ i, g i • t = t)
    (hgg : ∀ i, g i * g (i + 1) = g (i + 1))
    (horth : ∀ i j, i ≠ j → p i * p j = 0)
    (hpx : ∀ i, p i * x i = x i)
    (hgv : ∀ i, g i * v i = v i) (hvp : ∀ i, v i * p i = v i)
    (hvx : ∀ i, v i * x i = g i) :
    ¬ Module.Injective Q T := by
  classical
  let B := Qᵐᵒᵖ
  let P (i : ℕ) : B := op (p i)
  let H : Ideal B := Ideal.span (Set.range P)
  obtain ⟨d, hd, he⟩ := exists_idem_isEssentialIn (isCSRing_of_injective hI) H
  let D : B := 1 - d
  let K : Ideal B := Ideal.span {D}
  have hHK : IsEssential (H ⊔ K) := by
    have hc := IsIdempotentElem.isCompl_span_singleton_one_sub hd
    exact isEssentialIn_top_iff.mp
      (hc.sup_eq_top ▸ he.sup_disjoint (isEssentialIn_self K) hc.disjoint)
  have hPd (i : ℕ) : P i * d = P i :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hd).mp (he.le (Ideal.subset_span ⟨i, rfl⟩))
  have hDd : D * d = 0 := by
    change (1 - d) * d = 0
    rw [sub_mul, one_mul, hd.eq, sub_self]
  have hregB : IsVonNeumannRegular B := by
    intro a
    obtain ⟨b, hb⟩ := hQ a.unop
    exact ⟨op b, by simpa only [op_mul, op_unop, mul_assoc] using congrArg op hb⟩
  have hB := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hregB
  have hzero (a : B) (ha : ∀ i, P i * a = 0) (hDa : D * a = 0) : a = 0 := by
    refine hB a (hHK.mono (sup_le ?_ ?_))
    · rw [show H = Ideal.span (Set.range P) from rfl, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact mem_leftAnnihilator_singleton.mpr (ha i)
    · rw [show K = Ideal.span {D} from rfl, Ideal.span_le, Set.singleton_subset_iff]
      exact mem_leftAnnihilator_singleton.mpr hDa
  have horth' (i j : ℕ) (hij : i ≠ j) : P i * P j = 0 :=
    congrArg op (horth j i (Ne.symm hij))
  have hsupply (w : ℕ → B) (hw : ∀ i, P i * w i = w i) :
      ∃ m : B, (∀ i, P i * m = w i) ∧ D * m = 0 := by
    obtain ⟨m, hm⟩ := exists_mul_eq_of_orthogonal (Module.Baer.of_injective hI) horth' hw
    exact ⟨d * m, fun i => by rw [← mul_assoc, hPd, hm], by rw [← mul_assoc, hDd, zero_mul]⟩
  have hyraw (i : ℕ) :
      ∃ m : B, (∀ j, P j * m = if j = i then op (v i) else 0) ∧ D * m = 0 := by
    apply hsupply
    intro j
    by_cases h : j = i
    · subst j
      simpa using congrArg op (hvp i)
    · simp [h]
  choose Y hY hDY using hyraw
  let y (i : ℕ) : Q := (Y i * op (g i)).unop
  have hyp (i j : ℕ) : y i * p j = if j = i then v i else 0 := by
    change (P j * (Y i * op (g i))).unop = _
    rw [← mul_assoc, hY]
    by_cases h : j = i
    · simp only [h, ite_true]
      exact hgv i
    · simp [h]
  have hyD (i : ℕ) : D * op (y i) = 0 := by
    change D * (Y i * op (g i)) = 0
    rw [← mul_assoc, hDY, zero_mul]
  have hyg (i : ℕ) : g i * y i = y i := by
    have hg : g i * g i = g i := by
      calc
        _ = g i * (v i * x i) := by rw [hvx]
        _ = g i := by rw [← mul_assoc, hgv, hvx]
    change g i * (g i * (Y i).unop) = g i * (Y i).unop
    rw [← mul_assoc, hg]
  have hxy (i j : ℕ) : y i * x j = if i = j then g i else 0 := by
    calc
      _ = (y i * p j) * x j := by rw [mul_assoc, hpx]
      _ = _ := by
        rw [hyp]
        by_cases h : i = j
        · subst j
          simp [hvx]
        · simp [h, Ne.symm h]
  refine not_injective_of_dual_sequence hQ ht hgt hgg hxy hyg ?_ ?_
  · intro b
    let w (i : ℕ) := x i * (1 - b (i + 1)) * v i
    obtain ⟨C, hC, hDC⟩ := hsupply (fun i => op (w i)) (fun i => by
      change op (w i * p i) = op (w i)
      dsimp only [w]
      rw [mul_assoc, hvp])
    let c : Q := C.unop
    have hcp (i : ℕ) : c * p i = w i := congrArg unop (hC i)
    refine ⟨c, fun i => ?_, fun i => ?_⟩
    · calc
        _ = (c * p i) * x i := by rw [mul_assoc, hpx]
        _ = _ := by
          rw [hcp]
          dsimp only [w]
          rw [mul_assoc, hvx]
    · apply op_injective
      apply sub_eq_zero.mp
      refine hzero _ (fun j => ?_) ?_
      · rw [mul_sub]
        apply sub_eq_zero.mpr
        have hleft : y i * c * p j = (y i * x j) * (1 - b (j + 1)) * v j := by
          rw [mul_assoc, hcp]
          dsimp only [w]
          noncomm_ring
        have hh : y i * c * p j = g i * (1 - b (i + 1)) * y i * p j := by
          rw [hleft, mul_assoc (g i * _), hxy, hyp]
          by_cases h : i = j
          · subst j
            simp
          · simp [h, Ne.symm h]
        exact congrArg op hh
      · rw [mul_sub]
        change D * (C * op (y i)) - D * (op (y i) * op (g i * (1 - b (i + 1)))) = 0
        rw [← mul_assoc D C, hDC, zero_mul, ← mul_assoc D (op (y i)), hyD, zero_mul, sub_self]
  · intro a ha
    have hoa : op a ≠ (0 : B) := fun h => ha (op_injective h)
    obtain ⟨s, hs0, hs⟩ := exists_smul_mem_of_isEssentialIn
      (isEssentialIn_top_iff.mpr hHK) (Submodule.mem_top : op a ∈ (⊤ : Submodule B B)) hoa
    obtain ⟨z, hz, k, hk, hzk⟩ := Submodule.mem_sup.mp hs
    have hz_support : ∃ N : ℕ, ∀ i ≥ N, z * op (y i) = 0 := by
      refine Submodule.span_induction (p := fun z _ => ∃ N : ℕ, ∀ i ≥ N, z * op (y i) = 0)
        ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩
        refine ⟨j + 1, fun i hi => ?_⟩
        change op (y i * p j) = op 0
        have hji : j ≠ i := by omega
        simp [hyp, hji]
      · exact ⟨0, fun _ _ => zero_mul _⟩
      · rintro u w _ _ ⟨N, hN⟩ ⟨M, hM⟩
        exact ⟨max N M, fun i hi => by
          rw [add_mul, hN i (le_trans (le_max_left ..) hi), hM i (le_trans (le_max_right ..) hi),
            add_zero]⟩
      · rintro r u _ ⟨N, hN⟩
        exact ⟨N, fun i hi => by rw [smul_eq_mul, mul_assoc, hN i hi, mul_zero]⟩
    have hk_zero (i : ℕ) : k * op (y i) = 0 := by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hk
      rw [mul_assoc, hyD, mul_zero]
    obtain ⟨i, hi⟩ := hz_support
    refine ⟨s.unop, fun h => hs0 (congrArg op h), i, ?_⟩
    apply op_injective
    change (s * op a) * op (y i) = 0
    change z + k = s * op a at hzk
    rw [← hzk, add_mul, hi i le_rfl, hk_zero, add_zero]

end DartLean.VRingSummation
