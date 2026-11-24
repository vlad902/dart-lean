module

public import DartLean.Slop.OreExtension.DiffPolyLift
public import DartLean.Slop.OreExtension.DifferentialPolynomialDegree
public import DartLean.Slop.ChainConditions.UniformDimPi
public import DartLean.Slop.ChainConditions.UdimRingEquiv
public import DartLean.Slop.Annihilators.Singular
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public section

/-! # Opposite differential polynomial rings -/

namespace DartLean

open MulOpposite

variable {k : Type*} [Ring k]

/-- A derivation induces a derivation on the opposite ring. -/
def RingDerivation.op (d : RingDerivation k) : RingDerivation kᵐᵒᵖ where
  toFun a := MulOpposite.op (d a.unop)
  map_add' a b := by rw [unop_add, d.map_add, op_add]
  leibniz' a b := by
    apply unop_injective
    simp only [unop_mul, unop_op, unop_add, d.leibniz]
    exact add_comm _ _

namespace DiffPoly

variable (d : RingDerivation k)

theorem op_relation (a : kᵐᵒᵖ) :
    (-op (X d)) * (RingHom.op (C d)) a =
      (RingHom.op (C d)) a * (-op (X d)) + (RingHom.op (C d)) (d.op a) := by
  apply unop_injective
  change C d a.unop * (-X d) = (-X d) * C d a.unop + C d (d a.unop)
  rw [mul_neg, neg_mul, X_mul_C, neg_add]
  abel

/-- Reversing multiplication sends the variable to its negative and coefficients to their
opposites. -/
noncomputable def oppositeHom : DiffPoly d.op →+* (DiffPoly d)ᵐᵒᵖ :=
  lift (RingHom.op (C d)) (-op (X d)) (op_relation d)

@[simp] theorem oppositeHom_C (a : kᵐᵒᵖ) :
    oppositeHom d (C d.op a) = op (C d a.unop) := lift_C _ a

@[simp] theorem oppositeHom_X :
    oppositeHom d (X d.op) = -op (X d) := lift_X _

theorem doubleOp_relation (a : k) :
    let f := (RingHom.op (C d.op)).comp (RingEquiv.opOp k).toRingHom
    (-op (X d.op)) * f a = f a * (-op (X d.op)) + f (d a) := by
  exact op_relation d.op (op (op a))

noncomputable def oppositeInv' : DiffPoly d →+* (DiffPoly d.op)ᵐᵒᵖ :=
  lift ((RingHom.op (C d.op)).comp (RingEquiv.opOp k).toRingHom)
    (-op (X d.op)) (doubleOp_relation d)

noncomputable def oppositeInv : (DiffPoly d)ᵐᵒᵖ →+* DiffPoly d.op :=
  (RingEquiv.opOp (DiffPoly d.op)).symm.toRingHom.comp (RingHom.op (oppositeInv' d))

@[simp] theorem oppositeInv_op_C (a : k) :
    oppositeInv d (op (C d a)) = C d.op (op a) := by
  change (oppositeInv' d (C d a)).unop = _
  exact congrArg unop (lift_C (doubleOp_relation d) a)

@[simp] theorem oppositeInv_op_X :
    oppositeInv d (op (X d)) = -X d.op := by
  change (oppositeInv' d (X d)).unop = _
  simp [oppositeInv']

noncomputable def oppositeEquiv : DiffPoly d.op ≃+* (DiffPoly d)ᵐᵒᵖ where
  toFun := oppositeHom d
  invFun := oppositeInv d
  left_inv := by
    have h : (oppositeInv d).comp (oppositeHom d) = RingHom.id (DiffPoly d.op) := by
      apply ringHom_ext
      · intro a
        change oppositeInv d (oppositeHom d (C d.op a)) = C d.op a
        rw [oppositeHom_C, oppositeInv_op_C, op_unop]
      · change oppositeInv d (oppositeHom d (X d.op)) = X d.op
        rw [oppositeHom_X, map_neg, oppositeInv_op_X, neg_neg]
    intro p
    exact DFunLike.congr_fun h p
  right_inv := by
    have h : (RingHom.op ((oppositeHom d).comp (oppositeInv d))).comp
        (RingEquiv.opOp (DiffPoly d)).toRingHom =
        (RingEquiv.opOp (DiffPoly d)).toRingHom := by
      apply ringHom_ext
      · intro a
        change op (oppositeHom d (oppositeInv d (op (C d a)))) = op (op (C d a))
        rw [oppositeInv_op_C, oppositeHom_C, unop_op]
      · change op (oppositeHom d (oppositeInv d (op (X d)))) = op (op (X d))
        rw [oppositeInv_op_X, map_neg, oppositeHom_X, neg_neg]
    intro p
    exact op_injective (DFunLike.congr_fun h p.unop)
  map_mul' := map_mul _
  map_add' := map_add _

@[simp] theorem oppositeEquiv_C (a : kᵐᵒᵖ) :
    oppositeEquiv d (C d.op a) = op (C d a.unop) := by
  exact oppositeHom_C d a

end DiffPoly

end DartLean

end

@[expose] public section

/-! # Uniform dimension of differential polynomial rings

Extension of coefficient ideals preserves independent sums. For the opposite inequality, compare
the uniform dimension of truncated coefficient spaces with the translates of polynomials in a
finite independent family of ideals.
-/

namespace DartLean.DiffPoly

open MulOpposite

variable {k : Type*} [Ring k] (d : RingDerivation k)

private theorem coeff_mul_mem_right (I : Ideal kᵐᵒᵖ) (f g : DiffPoly d)
    (hf : ∀ n, op (coeff d f n) ∈ I) : ∀ n, op (coeff d (f * g) n) ∈ I := by
  let q : ℕ →₀ k := g
  have aux (p : ℕ →₀ k) (hp : ∀ n, op (p n) ∈ I) :
      ∀ n, op (act d p q n) ∈ I := by
    induction p using Finsupp.induction with
    | zero => simp [Finsupp.zero_apply]
    | single_add m a p hm ha ih =>
      have hma : op a ∈ I := by
        simpa [Finsupp.notMem_support_iff.mp hm] using hp m
      have hrest : ∀ n, op (p n) ∈ I := by
        intro n
        by_cases h : m = n
        · subst n
          rw [Finsupp.notMem_support_iff.mp hm]
          exact I.zero_mem
        · simpa [Finsupp.single_eq_of_ne (Ne.symm h)] using hp n
      intro n
      rw [act_right_distrib, Finsupp.add_apply, op_add]
      apply I.add_mem _ (ih hrest n)
      rw [act_single, end_mul_apply, lmul_apply, Finsupp.smul_apply, smul_eq_mul, op_mul]
      exact I.mul_mem_left _ hma
  exact aux f hf

/-- The left ideal of polynomials whose right-normal-form coefficients lie in `I`. -/
noncomputable def extendLeft (I : Ideal k) : Ideal (DiffPoly d) where
  carrier := {p | ∀ n, (coeff d.op ((oppositeEquiv d).symm (op p)) n).unop ∈ I}
  zero_mem' := by
    intro n
    change (coeff d.op ((oppositeEquiv d).symm (op (0 : DiffPoly d))) n).unop ∈ I
    rw [op_zero, map_zero]
    exact I.zero_mem
  add_mem' {p q} hp hq := by
    intro n
    change ∀ n, _ at hp hq
    rw [op_add, map_add]
    exact I.add_mem (hp n) (hq n)
  smul_mem' a p hp := by
    let e := oppositeEquiv d
    let J : Ideal kᵐᵒᵖᵐᵒᵖ := I.comap (RingEquiv.opOp k).symm.toRingHom
    intro n
    change (coeff d.op (e.symm (op (a * p))) n).unop ∈ I
    rw [op_mul, map_mul]
    exact coeff_mul_mem_right d.op J (e.symm (op p)) (e.symm (op a)) hp n

private theorem extendLeft_mono {I J : Ideal k} (h : I ≤ J) :
    extendLeft d I ≤ extendLeft d J := fun _ hx n => h (hx n)

private theorem extendLeft_disjoint {I J : Ideal k} (h : Disjoint I J) :
    Disjoint (extendLeft d I) (extendLeft d J) := by
  rw [Submodule.disjoint_def] at h ⊢
  intro x hx hy
  have hz : (oppositeEquiv d).symm (op x) = 0 := by
    apply Finsupp.ext
    intro n
    exact unop_injective (h _ (hx n) (hy n))
  exact op_injective ((oppositeEquiv d).symm.injective (hz.trans (map_zero _).symm))

private theorem extendLeft_ne_bot {I : Ideal k} (h : I ≠ ⊥) : extendLeft d I ≠ ⊥ := by
  obtain ⟨a, ha, hne⟩ := Submodule.ne_bot_iff I |>.mp h
  refine (Submodule.ne_bot_iff _).mpr ⟨C d a, ?_, fun h0 => hne (C_injective d ?_)⟩
  · intro n
    have he : (oppositeEquiv d).symm (op (C d a)) = C d.op (op a) := by
      apply (oppositeEquiv d).injective
      rw [RingEquiv.apply_symm_apply, oppositeEquiv_C, unop_op]
    rw [he, coeff_C]
    split <;> simp_all
  · exact h0.trans (map_zero _).symm

private theorem extendLeft_chain {n : ℕ} {I : Ideal k} (h : HasIndepChain n I) :
    HasIndepChain n (extendLeft d I) := by
  induction n generalizing I with
  | zero => trivial
  | succ n ih =>
    obtain ⟨A, B, hA, hAI, hBI, hAB, hB⟩ := h
    exact ⟨_, _, extendLeft_ne_bot d hA, extendLeft_mono d hAI, extendLeft_mono d hBI,
      extendLeft_disjoint d hAB, ih hB⟩

/-- Extending independent coefficient ideals gives a lower bound, including in infinite rank. -/
theorem coeff_udim_le : udim k k ≤ udim (DiffPoly d) (DiffPoly d) := by
  rw [udim_def, udimIn]
  exact iSup_le fun n => iSup_le fun h =>
    hasIndepChain_le_udim ((extendLeft_chain d h).mono le_top)

section Upper

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private theorem HasIndepChain.exists_fin_family {n : ℕ} {A : Submodule R M}
    (h : HasIndepChain n A) :
    ∃ I : Fin n → Submodule R M, (∀ i, I i ≤ A) ∧ (∀ i, I i ≠ ⊥) ∧ iSupIndep I := by
  classical
  induction n generalizing A with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨V, W, hV, hVA, hWA, hVW, hW⟩ := h
    obtain ⟨I, hIW, hI0, hI⟩ := ih hW
    refine ⟨Fin.cons V I, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hVA (fun j => (hIW j).trans hWA) i
    · intro i
      exact Fin.cases hV hI0 i
    · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
      intro s v hv hz
      let w : Fin (n + 1) → M := fun i => if i ∈ s then v i else 0
      have hw (i) : w i ∈ Fin.cons (α := fun _ => Submodule R M) V I i := by
        dsimp [w]
        split_ifs with hi
        · exact hv i hi
        · exact Submodule.zero_mem _
      have hw0 : (∑ i, w i) = 0 := by
        simpa [w, ← Finset.sum_filter] using hz
      rw [Fin.sum_univ_succ] at hw0
      have hsW : (∑ j : Fin n, w j.succ) ∈ W :=
        W.sum_mem fun j _ => hIW j (hw j.succ)
      have h0W : w 0 ∈ W := by
        rw [eq_neg_of_add_eq_zero_left hw0]
        exact W.neg_mem hsW
      have h0 : w 0 = 0 := Submodule.disjoint_def.mp hVW _ (hw 0) h0W
      have hsum : (∑ j : Fin n, w j.succ) = 0 := by simpa [h0] using hw0
      have hall (j : Fin n) : w j.succ = 0 :=
        (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero I).mp hI Finset.univ
          (fun j => w j.succ) (fun j _ => hw j.succ) hsum j (Finset.mem_univ _)
      intro i hi
      have hzero : w i = 0 := Fin.cases h0 hall i
      simpa [w, hi] using hzero

end Upper

private noncomputable def mulTranslate (p : DiffPoly d) (j : ℕ) : k →ₗ[k] (ℕ →₀ k) where
  toFun a := (monomial d j a * p : DiffPoly d)
  map_add' a b := by
    change (monomial d j (a + b) * p : DiffPoly d) =
      monomial d j a * p + monomial d j b * p
    rw [show monomial d j (a + b) = monomial d j a + monomial d j b from
      (Finsupp.singleAddHom j : k →+ ℕ →₀ k).map_add a b, add_mul]
  map_smul' a b := by
    let q : ℕ →₀ k := p
    change act d (Finsupp.single j (a * b)) q = a • act d (Finsupp.single j b) q
    rw [act_single, act_single, end_mul_apply, end_mul_apply, lmul_apply, lmul_apply, mul_smul]

private theorem translate_degLe (p : DiffPoly d) {m : ℕ} (hp : DegLe d p m) (j : ℕ) (a : k) :
    DegLe d (mulTranslate d p j a) (j + m) :=
  degLe_mul (suppLe_single a) hp

private theorem translate_coeff_top (p : DiffPoly d) {m : ℕ} (hp : DegLe d p m)
    (j : ℕ) (a : k) : coeff d (mulTranslate d p j a) (j + m) = a * coeff d p m := by
  change coeff d (monomial d j a * p) (j + m) = _
  rw [coeff_mul_top (show DegLe d (monomial d j a) j from suppLe_single a) hp, coeff_monomial]
  simp

private theorem sum_translate_injective {p : DiffPoly d} {m : ℕ} (hp : DegLe d p m) (L : Ideal k)
    (hL : Disjoint L (leftAnnihilator {coeff d p m})) {N : ℕ} (v : Fin N → L)
    (hz : ∑ j : Fin N, mulTranslate d p j (v j) = 0) : ∀ j : Fin N, v j = 0 := by
  classical
  by_contra! hn
  let s := Finset.univ.filter fun j => v j ≠ 0
  have hne : s.Nonempty := by
    obtain ⟨j, hj⟩ := hn
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j := s.max' hne
  have hj : j ∈ s := Finset.max'_mem _ _
  have hcoeff := congrArg (fun f : ℕ →₀ k => f (j.val + m)) hz
  have hsum : ∑ i : Fin N, (mulTranslate d p i (v i)) (j.val + m) =
      (mulTranslate d p j (v j)) (j.val + m) := by
    apply Finset.sum_eq_single j
    · intro i _ hi
      by_cases hvi : v i = 0
      · rw [hvi]
        simp
      · have hlt : i < j :=
          lt_of_le_of_ne (Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)) hi
        exact (degLe_iff.mp (translate_degLe d p hp i (v i))) _ (by omega)
    · simp
  simp only [Finsupp.finsetSum_apply, Finsupp.zero_apply] at hcoeff
  rw [hsum, show (mulTranslate d p j (v j)) (j.val + m) =
      (v j : k) * coeff d p m from translate_coeff_top d p hp j (v j)] at hcoeff
  apply (Finset.mem_filter.mp hj).2
  apply Subtype.ext
  exact Submodule.disjoint_def.mp hL _ (v j).property (by simpa using hcoeff)


private theorem uniform_choose (hn : IsLeftNonsingular k) (hf : HasFiniteUniformDimension k k)
    {a : k} (ha : a ≠ 0) :
    ∃ L : Ideal k, IsUniformSubmodule L ∧ Disjoint L (leftAnnihilator {a}) := by
  have h : ¬ IsEssential (leftAnnihilator {a}) := fun he => ha (hn a he)
  unfold IsEssential at h
  push Not at h
  obtain ⟨J, hJ, hAJ⟩ := h
  obtain ⟨L, hLJ, hL⟩ := exists_isUniformSubmodule hf hJ
  exact ⟨L, hL, (disjoint_iff.mpr hAJ).symm.mono_left hLJ⟩

private theorem translate_mem {I : Ideal (DiffPoly d)} {p : DiffPoly d} (hp : p ∈ I)
    (j : ℕ) (a : k) : (mulTranslate d p j a : DiffPoly d) ∈ I :=
  I.mul_mem_left _ hp

private theorem sum_translate_degree {n N D : ℕ} {p : Fin n → DiffPoly d} {m : Fin n → ℕ}
    (hp : ∀ i, DegLe d (p i) (m i)) (hm : ∀ i, m i ≤ D)
    (a : Fin n → Fin N → k) :
    ∀ r ≥ N + D, (∑ i : Fin n, ∑ j : Fin N, mulTranslate d (p i) j (a i j)) r = 0 := by
  intro r hr
  simp only [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  exact degLe_iff.mp (translate_degLe d (p i) (hp i) j (a i j)) r
    (by have hj := j.isLt; have hi := hm i; omega)

private theorem sum_translate_zero {n N : ℕ} {p : Fin n → DiffPoly d} {m : Fin n → ℕ}
    {I : Fin n → Ideal (DiffPoly d)} (hI : iSupIndep I) (hmem : ∀ i, p i ∈ I i)
    (hp : ∀ i, DegLe d (p i) (m i))
    (L : Fin n → Ideal k) (hL : ∀ i, Disjoint (L i) (leftAnnihilator {coeff d (p i) (m i)}))
    (a : ∀ i : Fin n, Fin N → L i)
    (hz : (∑ i : Fin n, ∑ j : Fin N, mulTranslate d (p i) j (a i j)) = 0) :
    a = 0 := by
  classical
  let s : Fin n → DiffPoly d := fun i => ∑ j : Fin N, mulTranslate d (p i) j (a i j)
  have hs (i : Fin n) : s i ∈ I i := by
    apply (I i).sum_mem
    exact fun j _ => translate_mem d (hmem i) j (a i j)
  have hsz : (∑ i, s i) = 0 := hz
  have hsi (i : Fin n) : s i = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero I).mp hI Finset.univ s
      (fun i _ => hs i) hsz i (Finset.mem_univ _)
  funext i j
  exact sum_translate_injective d (hp i) (L i) (hL i) (a i) (hsi i) j

private theorem n_mul_le_translate {n : ℕ} (I : Fin n → Ideal (DiffPoly d))
    (hI : iSupIndep I) (h0 : ∀ i, I i ≠ ⊥) (hn : IsLeftNonsingular k)
    (hf : HasFiniteUniformDimension k k) : (n : ℕ∞) ≤ udim k k := by
  classical
  choose p hmem hp0 using fun i => (Submodule.ne_bot_iff (I i)).mp (h0 i)
  choose m hm hc0 using fun i => exists_degLe_coeff_ne_zero (d := d) (hp0 i)
  choose L hLun hL using fun i => uniform_choose hn hf (hc0 i)
  let D := Finset.univ.sup m
  have hD (i : Fin n) : m i ≤ D := Finset.le_sup (f := m) (Finset.mem_univ i)
  let r := (udim k k).toNat
  have hr : udim k k = (r : ℕ∞) := udim_eq_toNat hf
  by_contra hnot
  have hn' : r + 1 ≤ n := by
    rw [hr] at hnot
    have ht : ¬ n ≤ r := by exact fun h => hnot (Nat.cast_le.mpr h)
    omega
  let N := r * D + 1
  let f : (∀ i : Fin n, Fin N → L i) →ₗ[k] (Fin (N + D) → k) := {
    toFun a t := (∑ i : Fin n, ∑ j : Fin N, mulTranslate d (p i) j (a i j)) t
    map_add' a b := by
      funext t
      simp [Finset.sum_add_distrib]
    map_smul' c a := by
      funext t
      change (∑ i : Fin n, ∑ j : Fin N, mulTranslate d (p i) j (c • (a i j : k))) t =
        c • (∑ i : Fin n, ∑ j : Fin N, mulTranslate d (p i) j (a i j)) t
      simp only [map_smul, ← Finset.smul_sum, Finsupp.smul_apply] }
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    rw [LinearMap.mem_ker] at ha
    apply sum_translate_zero d hI hmem hm L hL
    ext t
    change (∑ i : Fin n, ∑ j : Fin N, mulTranslate d (p i) j (a i j)) t = 0
    by_cases ht : t < N + D
    · exact congrFun ha ⟨t, ht⟩
    · exact sum_translate_degree d hm hD (fun i j => (a i j).val) t (by omega)
  have hLun' (i : Fin n) : IsUniformSubmodule (⊤ : Submodule k (L i)) := by
    apply IsUniformSubmodule.of_map (f := (L i).subtype) Subtype.val_injective
    simpa using hLun i
  have hLudim (i : Fin n) : udim k (L i) = 1 :=
    (hasFiniteUniformDimension_and_udim_of_uniform (hLun' i)).2
  have hLfin (i : Fin n) : HasFiniteUniformDimension k (L i) :=
    (hasFiniteUniformDimension_and_udim_of_uniform (hLun' i)).1
  have hs : udim k (∀ i : Fin n, Fin N → L i) = ((n * N : ℕ) : ℕ∞) := by
    rw [(hasFiniteUniformDimension_pi_and_udim (fun i : Fin n => Fin N → L i)
      (fun i => hasFiniteUniformDimension_pi_fin (hLfin i) N)).2]
    simp [udim_pi_fin (hLfin _), hLudim, Nat.cast_mul]
  have hb := udim_le_of_injective hfinj
  rw [hs, udim_pi_fin hf, hr, ← Nat.cast_mul] at hb
  have hb' : n * N ≤ (N + D) * r := Nat.cast_le.mp hb
  have hk := Nat.mul_le_mul_right N hn'
  rw [Nat.add_mul, Nat.one_mul] at hk
  rw [Nat.add_mul] at hb'
  have hineq : r * N + N ≤ N * r + D * r := hk.trans hb'
  rw [mul_comm r N, Nat.add_le_add_iff_left, mul_comm D r] at hineq
  omega

/-- For a left nonsingular coefficient ring, the differential polynomial ring has the same
left uniform dimension, including the infinite case. -/
theorem udim_eq_coeff (hn : IsLeftNonsingular k) :
    udim (DiffPoly d) (DiffPoly d) = udim k k := by
  refine le_antisymm ?_ (coeff_udim_le d)
  by_cases hf : HasFiniteUniformDimension k k
  · rw [udim_def, udimIn]
    refine iSup_le fun n => iSup_le fun h => ?_
    obtain ⟨I, _, hI0, hI⟩ := HasIndepChain.exists_fin_family h
    exact n_mul_le_translate d I hI hI0 hn hf
  · rw [udim_eq_top_iff.mpr hf]
    exact le_top

end DartLean.DiffPoly

end
