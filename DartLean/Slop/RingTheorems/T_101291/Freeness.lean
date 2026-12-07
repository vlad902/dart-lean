module

public import DartLean.Slop.RingTheorems.T_101291.Growth
public import DartLean.Slop.FreeAlgebra.FreeAlgebraFir

@[expose] public section

namespace DartLean.FIPolynomialIdentity

/-! # Free associative algebras in failures of semipotence

A nonzero relation removes its leading word from every aligned block. The resulting bound
on the dimension of the word spans contradicts independent words of every fixed length.
-/

open scoped Deglex
open OreGrowth

private def encode {n : ℕ} (l : Fin n → Bool) : FreeMonoid Bool := FreeMonoid.ofList (List.ofFn l)

private theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro f g h
  exact List.ofFn_inj.mp (congrArg FreeMonoid.toList h)

private theorem mem_encoded {n : ℕ} {w : FreeMonoid Bool} (h : w.toList.length = n) :
    w ∈ (Finset.univ : Finset (Fin n → Bool)).map ⟨encode, encode_injective⟩ := by
  subst n
  refine Finset.mem_map.mpr ⟨w.toList.get, Finset.mem_univ _, ?_⟩
  apply FreeMonoid.ext
  simp [encode]

private theorem encode_length {n : ℕ} (l : Fin n → Bool) : (encode l).toList.length = n := by
  simp [encode]

private def allWords (n : ℕ) : Finset (FreeMonoid Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).map ⟨encode, encode_injective⟩

private theorem allWords_card (n : ℕ) : (allWords n).card = 2 ^ n := by simp [allWords]

private noncomputable def shortWords (d : ℕ) : Finset (FreeMonoid Bool) :=
  (Finset.range d).biUnion allWords

private theorem mem_shortWords {d : ℕ} {w : FreeMonoid Bool} (h : w.toList.length < d) :
    w ∈ shortWords d :=
  Finset.mem_biUnion.mpr ⟨w.toList.length, Finset.mem_range.mpr h, mem_encoded rfl⟩

private theorem shortWords_card (d : ℕ) : (shortWords d).card ≤ 2 ^ d - 1 := by
  calc (shortWords d).card ≤ ∑ n ∈ Finset.range d, (allWords n).card := Finset.card_biUnion_le
    _ = 2 ^ d - 1 := by
      simp only [allWords_card]
      induction d with
      | zero => simp
      | succ d ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          have := pow_pos (a := 2) (by decide : (0 : ℕ) < 2) d
          omega

private noncomputable def normalWords (w : FreeMonoid Bool) : ℕ → Finset (FreeMonoid Bool)
  | 0 => shortWords w.toList.length
  | m + 1 => shortWords w.toList.length ∪
      (((allWords w.toList.length).erase w).product (normalWords w m)).image
        (fun p => p.1 * p.2)

private theorem mem_normalWords {w u : FreeMonoid Bool}
    (h : ∀ p q : FreeMonoid Bool, u ≠ p * w * q)
    {m : ℕ} (hl : u.toList.length < w.toList.length * (m + 1)) : u ∈ normalWords w m := by
  induction m generalizing u with
  | zero => exact mem_shortWords (by simpa using hl)
  | succ m ih =>
      by_cases hshort : u.toList.length < w.toList.length
      · exact Finset.mem_union_left _ (mem_shortWords hshort)
      let p := FreeMonoid.ofList (u.toList.take w.toList.length)
      let q := FreeMonoid.ofList (u.toList.drop w.toList.length)
      have hpq : p * q = u := by
        apply FreeMonoid.ext
        simp [p, q, List.take_append_drop]
      have hp : p.toList.length = w.toList.length := by
        simp [p, min_eq_left (Nat.le_of_not_gt hshort)]
      have hpw : p ≠ w := fun he => h 1 q (by simpa [← he] using hpq.symm)
      have hq : q.toList.length < w.toList.length * (m + 1) := by
        rw [show q.toList.length = u.toList.length - w.toList.length by simp [q]]
        rw [Nat.mul_succ] at hl
        omega
      have hq' : ∀ a b : FreeMonoid Bool, q ≠ a * w * b := fun a b he =>
        h (p * a) b (by rw [← hpq, he]; simp [mul_assoc])
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(p, q),
        Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hpw, mem_encoded hp⟩, ih hq' hq⟩, hpq⟩

private theorem normalWords_step (w : FreeMonoid Bool) (m : ℕ) :
    (normalWords w (m + 1)).card ≤
      (2 ^ w.toList.length - 1) * (1 + (normalWords w m).card) := by
  have hw : w ∈ allWords w.toList.length := mem_encoded rfl
  have hc := Finset.card_erase_of_mem hw
  rw [allWords_card] at hc
  conv_lhs => rw [normalWords]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (shortWords_card _) ?_)
    |>.trans (by rw [mul_add, mul_one])
  exact Finset.card_image_le.trans (by rw [Finset.product_eq_sprod, Finset.card_product, hc])

private theorem normalWords_card_lt (w : FreeMonoid Bool) (hw : 0 < w.toList.length) :
    ∃ m, (normalWords w m).card < 2 ^ (w.toList.length * (m + 1) - 1) := by
  let d := w.toList.length
  let r := 2 ^ d - 1
  have hr : r + 1 = 2 ^ d := by
    dsimp [r]
    have := pow_pos (a := 2) (by decide : (0 : ℕ) < 2) d
    omega
  have hstep (m : ℕ) : (normalWords w (m + 1)).card ≤ r * (1 + (normalWords w m).card) :=
    normalWords_step w m
  by_cases h : d = 1
  · refine ⟨2, ?_⟩
    have hr1 : r = 1 := by simp [r, h]
    have h0 : (normalWords w 0).card ≤ r := shortWords_card d
    have h1 := hstep 0
    have h2 := hstep 1
    change (normalWords w 2).card < 2 ^ (d * (2 + 1) - 1)
    rw [h]
    norm_num [hr1] at h0 h1 h2 ⊢
    omega
  · have hr2 : 2 ≤ r := by
      have he : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at he
      omega
    have hbound (m : ℕ) : (normalWords w m).card + 2 ≤ 3 * r ^ (m + 1) := by
      induction m with
      | zero =>
          have h0 : (normalWords w 0).card ≤ r := shortWords_card d
          simp only [zero_add, pow_one]
          omega
      | succ m ih =>
          rw [pow_succ, ← mul_assoc]
          have hm := Nat.mul_le_mul_right r ih
          have hs := hstep m
          rw [mul_add, mul_one] at hs
          nlinarith
    -- Bernoulli's estimate, in an integral form suitable for the cardinal comparison.
    have hbern (m : ℕ) : (r + m) * r ^ m ≤ r * (r + 1) ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
          simp only [pow_succ]
          have hk := Nat.mul_le_mul_right (r + 1) ih
          calc (r + (m + 1)) * (r ^ m * r) ≤ (r + m) * r ^ m * (r + 1) := by
                have hbase : (r + (m + 1)) * r ≤ (r + m) * (r + 1) := by nlinarith
                calc (r + (m + 1)) * (r ^ m * r) = ((r + (m + 1)) * r) * r ^ m := by ac_rfl
                  _ ≤ ((r + m) * (r + 1)) * r ^ m := Nat.mul_le_mul_right _ hbase
                  _ = (r + m) * r ^ m * (r + 1) := by ac_rfl
            _ ≤ r * (r + 1) ^ m * (r + 1) := hk
            _ = r * ((r + 1) ^ m * (r + 1)) := mul_assoc _ _ _
    let m := 6 * r
    refine ⟨m, ?_⟩
    have hg := hbern (m + 1)
    have ht : 6 * r ^ (m + 1) ≤ (r + 1) ^ (m + 1) := by
      apply Nat.le_of_mul_le_mul_left (c := r) ?_ (by omega)
      calc r * (6 * r ^ (m + 1)) ≤ (r + (m + 1)) * r ^ (m + 1) := by
            rw [← mul_assoc]; apply Nat.mul_le_mul_right; dsimp [m]; omega
        _ ≤ _ := hg
    have hpow : (r + 1) ^ (m + 1) = 2 * 2 ^ (d * (m + 1) - 1) := by
      rw [hr, ← pow_mul, ← pow_succ', Nat.sub_add_cancel]
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    change (normalWords w m).card < 2 ^ (d * (m + 1) - 1)
    rw [hpow] at ht
    have := hbound m
    omega

section Evaluation

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

private def evalWord (a b : R) : FreeMonoid Bool →* R :=
  FreeMonoid.lift (fun bit => if bit then b else a)

private theorem evalWord_encode (a b : R) (n : ℕ) (l : Fin n → Bool) :
    evalWord a b (encode l) = wordProd a b l := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have he : encode l = encode (Fin.init l) * FreeMonoid.of (l (Fin.last n)) := by
        apply FreeMonoid.ext
        simp only [encode, FreeMonoid.toList_ofList, FreeMonoid.toList_mul, FreeMonoid.toList_of]
        rw [List.ofFn_succ_last]
        rfl
      rw [he, map_mul, ih, wordProd_succ]
      rfl

private theorem eval_relation {a b : R} {f : FA k Bool} (hf : f ≠ 0)
    (hz : MonoidAlgebra.lift k R _ (evalWord a b) f = 0) :
    evalWord a b (FA.lw f) =
      -(FA.lc f)⁻¹ • ∑ u ∈ f.coeff.support.erase (FA.lw f), f.coeff u • evalWord a b u := by
  let E := evalWord a b
  let w := FA.lw f
  have hsum : (∑ u ∈ f.coeff.support, f.coeff u • E u) = 0 := by
    have h := congrArg (MonoidAlgebra.lift k R _ E) (MonoidAlgebra.sum_coeff_single f)
    change MonoidAlgebra.lift k R _ E (∑ u ∈ f.coeff.support, MonoidAlgebra.single u (f.coeff u))
      = MonoidAlgebra.lift k R _ E f at h
    simpa only [map_sum, MonoidAlgebra.lift_single, hz, E] using h
  rw [← Finset.sum_erase_add _ _ (FA.lw_mem_support hf)] at hsum
  have hlead : FA.lc f • E w =
      -(∑ u ∈ f.coeff.support.erase w, f.coeff u • E u) :=
    eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  calc E w = (FA.lc f)⁻¹ • (FA.lc f • E w) := by
          rw [smul_smul, inv_mul_cancel₀ (FA.lc_ne_zero hf), one_smul]
    _ = _ := by rw [hlead, smul_neg, neg_smul]

private theorem span_normal_words {a b : R} {f : FA k Bool} (hf : f ≠ 0)
    (hz : MonoidAlgebra.lift k R _ (evalWord a b) f = 0) (m : ℕ)
    (u : FreeMonoid Bool) (hu : u.toList.length < (FA.lw f).toList.length * (m + 1)) :
    evalWord a b u ∈ Submodule.span k (evalWord a b '' (normalWords (FA.lw f) m : Set (FreeMonoid Bool))) := by
  classical
  let E := evalWord a b
  let w := FA.lw f
  let S := Submodule.span k (E '' (normalWords w m : Set (FreeMonoid Bool)))
  change E u ∈ S
  induction u using (measure (Deglex.val (σ := Bool))).wf.induction with
  | h u ih =>
      by_cases hirr : ∀ p q : FreeMonoid Bool, u ≠ p * w * q
      · apply Submodule.subset_span
        exact Set.mem_image_of_mem _ (mem_normalWords hirr hu)
      · push Not at hirr
        obtain ⟨p, q, rfl⟩ := hirr
        have he : E (p * w * q) =
            -(FA.lc f)⁻¹ • ∑ v ∈ f.coeff.support.erase w, f.coeff v • E (p * v * q) := by
          rw [map_mul, map_mul, eval_relation hf hz, mul_smul_comm, smul_mul_assoc,
            Finset.mul_sum, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro v _
          simp only [map_mul, mul_smul_comm, smul_mul_assoc]
          rfl
        rw [he]
        apply S.smul_mem
        apply Submodule.sum_mem
        intro v hv
        have hlt : v < w := lt_of_le_of_ne
          (FA.le_lw hf (Finset.mem_erase.mp hv).2) (Finset.mem_erase.mp hv).1
        have hlt' := Deglex.mul_lt_mul_right' (Deglex.mul_lt_mul_left' hlt p) q
        exact S.smul_mem _ (ih _ hlt' (lt_of_le_of_lt (Deglex.length_le_of_le hlt'.le) hu))

/-- Independent binary words in each fixed degree rule out every polynomial relation between the
two elements, including relations with terms of different degrees. -/
private theorem injective_eval_of_independent_words (a b : R)
    (h : ∀ n, LinearIndependent k (fun l : Fin n → Bool => wordProd a b l)) :
    Function.Injective (MonoidAlgebra.lift k R _ (evalWord a b)) := by
  classical
  apply (LinearMap.ker_eq_bot (f := (MonoidAlgebra.lift k R _ (evalWord a b)).toLinearMap)).mp
  rw [Submodule.eq_bot_iff]
  intro f hz
  change MonoidAlgebra.lift k R _ (evalWord a b) f = 0 at hz
  by_contra hf
  let d := (FA.lw f).toList.length
  have hd : 0 < d := by
    by_contra! hd
    have hd0 : d = 0 := by omega
    have hw : FA.lw f = 1 := by
      apply FreeMonoid.ext
      exact List.length_eq_zero_iff.mp hd0
    have hnil : f.coeff.support.erase (FA.lw f) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hu
      apply hne
      apply FreeMonoid.ext
      rw [hw]
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hd0 ▸ FA.length_le_length_lw hf hmem))
    have h1 : (1 : R) = 0 := by
      have he := eval_relation (a := a) (b := b) hf hz
      rw [hnil, hw] at he
      simpa using he
    have hind := (Fintype.linearIndependent_iff.mp (h 0)) (fun _ => 1) (by simp [h1])
    exact one_ne_zero (hind default)
  obtain ⟨m, hm⟩ := normalWords_card_lt (FA.lw f) hd
  let n := d * (m + 1) - 1
  let F := (normalWords (FA.lw f) m).image (evalWord a b)
  let S := Submodule.span k (F : Set R)
  have hmem (l : Fin n → Bool) : wordProd a b l ∈ S := by
    rw [← evalWord_encode a b n l]
    change evalWord a b (encode l) ∈ Submodule.span k (F : Set R)
    rw [show (F : Set R) = (evalWord a b) '' (normalWords (FA.lw f) m : Set (FreeMonoid Bool)) from Finset.coe_image]
    apply span_normal_words hf hz
    rw [encode_length]
    exact Nat.sub_lt (Nat.mul_pos hd (Nat.succ_pos m)) Nat.one_pos
  let _ : Module.Finite k S := Module.Finite.span_of_finite k F.finite_toSet
  have hli : LinearIndependent k (fun l : Fin n → Bool => (⟨wordProd a b l, hmem l⟩ : S)) :=
    LinearIndependent.of_comp S.subtype (h n)
  have hdim : 2 ^ n ≤ Module.finrank k S := by simpa using hli.fintype_card_le_finrank
  have hcard : Module.finrank k S ≤ F.card := finrank_span_finset_le_card _
  exact (not_le.mpr hm) (hdim.trans (hcard.trans Finset.card_image_le))

/-- A nonsemipotent left FI-injective algebra over a field contains a free associative algebra
on two generators. -/
theorem exists_freeAlgebra_embedding_left (hFI : P_108.left R) (hbad : ¬ P_48 R) :
    ∃ f : FreeAlgebra k Bool →ₐ[k] R, Function.Injective f := by
  obtain ⟨a, b, h⟩ := exists_independent_words_of_not_p48 (k := k) hFI hbad
  refine ⟨(MonoidAlgebra.lift k R _ (evalWord a b)).comp
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom, fun x y hxy => ?_⟩
  exact FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
    ((injective_eval_of_independent_words a b h) hxy)

/-- The corresponding obstruction for right FI-injectivity. -/
theorem exists_freeAlgebra_embedding_right (hFI : P_108.right R) (hbad : ¬ P_48 R) :
    ∃ f : FreeAlgebra k Bool →ₐ[k] R, Function.Injective f := by
  obtain ⟨f, hf⟩ := exists_freeAlgebra_embedding_left (k := k) hFI
    (fun h => hbad ((P_48.symmetric_iff R).mpr h))
  let g := (AlgEquiv.opOp k R).symm
  exact ⟨g.toAlgHom.comp ((AlgHom.op f).comp (freeAlgebraOpAlgEquiv k Bool).toAlgHom),
    g.injective.comp ((MulOpposite.op_injective.comp (hf.comp MulOpposite.unop_injective)).comp
      (freeAlgebraOpAlgEquiv k Bool).injective)⟩

/-- A left FI-injective algebra with no free associative subalgebra on two generators is
semipotent. -/
theorem p48_of_no_freeAlgebra_left (hFI : P_108.left R)
    (h : ¬ ∃ f : FreeAlgebra k Bool →ₐ[k] R, Function.Injective f) : P_48 R := by
  by_contra hbad
  exact h (exists_freeAlgebra_embedding_left hFI hbad)

/-- A right FI-injective algebra with no free associative subalgebra on two generators is
semipotent. -/
theorem p48_of_no_freeAlgebra_right (hFI : P_108.right R)
    (h : ¬ ∃ f : FreeAlgebra k Bool →ₐ[k] R, Function.Injective f) : P_48 R := by
  by_contra hbad
  exact h (exists_freeAlgebra_embedding_right hFI hbad)

end Evaluation

end DartLean.FIPolynomialIdentity
