module

public import DartLean.Slop.Regular.RankFunction
public import DartLean.Slop.Matrix.Corner
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Diagonal

@[expose] public section

/-! # Rank calculations for rectangular maps in an ambient regular ring

An element supported between two idempotents models a rectangular map between their
principal right ideals. Rank and finite kernel calculations can then use the ambient
rank directly. -/

namespace DartLean.PseudoRankFunction

variable {R : Type*} [Ring R] (N : PseudoRankFunction R)

/-- An inner inverse of a map between idempotent corners can be chosen in the reverse corner. -/
theorem exists_innerInverse_supported (hreg : IsVonNeumannRegular R) {p q x : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hqx : q * x = x) (hxp : x * p = x) :
    ∃ z : R, p * z = z ∧ z * q = z ∧ x * z * x = x := by
  obtain ⟨z, hz⟩ := hreg x
  refine ⟨p * z * q, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, hp.eq]
  · rw [mul_assoc, hq.eq]
  · rw [show x * (p * z * q) * x = (x * p) * z * (q * x) by noncomm_ring, hxp, hqx, hz.symm]

/-- Elements factoring through each other by left multiplication have the same rank. -/
theorem rank_eq_of_left_factors {x y a b : R} (ha : a * x = y) (hb : b * y = x) : N x = N y :=
  le_antisymm (hb ▸ N.mul_le_right b y) (ha ▸ N.mul_le_right a x)

/-- A split idempotent for the kernel of a rectangular map, and its rank deficiency formula. -/
theorem rank_kernel_idempotent {e x z : R} (he : IsIdempotentElem e)
    (hxe : x * e = x) (hez : e * z = z) (hinner : x * z * x = x) :
    IsIdempotentElem (e - z * x) ∧ e * (e - z * x) = e - z * x ∧ (e - z * x) * e = e - z * x ∧
      x * (e - z * x) = 0 ∧ N (e - z * x) = N e - N x := by
  have hzx : IsIdempotentElem (z * x) := by
    change z * x * (z * x) = z * x
    rw [show z * x * (z * x) = z * (x * z * x) by noncomm_ring, hinner]
  have hze : z * x * e = z * x := by rw [mul_assoc, hxe]
  have hezx : e * (z * x) = z * x := by rw [← mul_assoc, hez]
  have hk : IsIdempotentElem (e - z * x) := by
    change (e - z * x) * (e - z * x) = e - z * x
    rw [mul_sub, sub_mul, sub_mul, he.eq, hze, hezx, hzx.eq]
    abel
  have hr : N (z * x) = N x := N.rank_eq_of_left_factors (by rwa [← mul_assoc]) rfl
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · rw [mul_sub, he.eq, hezx]
  · rw [sub_mul, he.eq, hze]
  · rw [mul_sub, hxe, ← mul_assoc, hinner, sub_self]
  · rw [N.sub_of_le hzx he hze hezx, hr]

/-- Splitting off the kernel of a postcomposition separates the rank of the image that the
postcomposition detects from the rank of the remaining restriction. -/
theorem rank_postcomp_add_kernel (hreg : IsVonNeumannRegular R) {e x q z : R}
    (he : IsIdempotentElem e) (hxe : x * e = x) (hez : e * z = z)
    (hinner : (q * x) * z * (q * x) = q * x) :
    N x = N (q * x) + N (x * (e - z * (q * x))) := by
  let f := z * (q * x)
  let p := e - f
  obtain ⟨hp, hep, hpe, -, _⟩ := N.rank_kernel_idempotent he
    (by rw [mul_assoc, hxe] : (q * x) * e = q * x) hez hinner
  have hf : IsIdempotentElem f := by
    change z * (q * x) * (z * (q * x)) = z * (q * x)
    rw [show z * (q * x) * (z * (q * x)) = z * ((q * x) * z * (q * x)) by noncomm_ring, hinner]
  obtain ⟨v, hpv, -, hv⟩ := exists_innerInverse_supported hreg hp (IsIdempotentElem.one)
    (one_mul (x * p)) (by rw [mul_assoc, hp.eq] : (x * p) * p = x * p)
  let g := v * (x * p)
  have hg : IsIdempotentElem g := by
    change v * (x * p) * (v * (x * p)) = v * (x * p)
    rw [show v * (x * p) * (v * (x * p)) = v * ((x * p) * v * (x * p)) by noncomm_ring, hv]
  have hpg : p * g = g := by
    change p * (v * (x * p)) = v * (x * p)
    rw [← mul_assoc, hpv]
  have hgp : g * p = g := by
    change v * (x * p) * p = v * (x * p)
    rw [mul_assoc, mul_assoc x, hp.eq]
  have hfp : f * p = 0 := by
    have hfe : f * e = f := by dsimp [f]; rw [mul_assoc, mul_assoc q, hxe]
    change f * (e - f) = 0
    rw [mul_sub, hfe, hf.eq, sub_self]
  have hpf : p * f = 0 := by
    have hef : e * f = f := by dsimp [f]; rw [← mul_assoc, hez]
    change (e - f) * f = 0
    rw [sub_mul, hef, hf.eq, sub_self]
  have hfg : f * g = 0 := by rw [← hpg, ← mul_assoc, hfp, zero_mul]
  have hgf : g * f = 0 := by rw [← hgp, mul_assoc, hpf, mul_zero]
  have hxg : x * g = x * p := by
    calc
      x * g = (x * p) * g := by rw [mul_assoc, hpg]
      _ = x * p := by dsimp [g]; rw [← mul_assoc, hv]
  have hrfg : N x = N (f + g) := by
    apply N.rank_eq_of_left_factors (a := z * q + (v - v * x * z * q)) (b := x)
    · change (z * q + (v - v * x * z * q)) * x = z * (q * x) + v * (x * (e - z * (q * x)))
      rw [mul_sub, hxe]
      noncomm_ring
    · rw [mul_add, hxg]
      change x * f + x * (e - f) = x
      rw [mul_sub, hxe]
      abel
  rw [hrfg, N.add_of_orthogonal hf hg hfg hgf]
  exact congrArg₂ (· + ·) (N.rank_eq_of_left_factors (by rwa [← mul_assoc]) rfl)
    (N.rank_eq_of_left_factors (by change (x * p) * (v * (x * p)) = x * p; rwa [← mul_assoc]) rfl)

/-- The extra rank from adjoining new rows is the rank of the new rows on the old kernel. -/
theorem rank_add_rows (hreg : IsVonNeumannRegular R) {p q x y z : R}
    (hp : IsIdempotentElem p) (hxp : x * p = x) (hyp : y * p = y)
    (hqx : q * x = x) (hqy : q * y = 0)
    (hpz : p * z = z) (hz : x * z * x = x) :
    N (x + y) = N x + N (y * (p - z * x)) := by
  have hq : q * (x + y) = x := by rw [mul_add, hqx, hqy, add_zero]
  have hx : x * (p - z * x) = 0 := by rw [mul_sub, hxp, ← mul_assoc, hz, sub_self]
  rw [N.rank_postcomp_add_kernel hreg hp (by rw [add_mul, hxp, hyp] : (x + y) * p = x + y)
    hpz (by rwa [hq]), hq, add_mul, hx, zero_add]

/-- An idempotent describing the part of a kernel that vanishes on a given coordinate mask.
The resulting rank is the kernel rank less the rank of its projection. -/
theorem rank_kernel_projection {p q z : R}
    (hp : IsIdempotentElem p) (hpz : p * z = z) (hz : (q * p) * z * (q * p) = q * p) :
    let k := p - z * (q * p)
    IsIdempotentElem k ∧ q * k = 0 ∧ p * k = k ∧
      (∀ a, p * a = a → q * a = 0 → k * a = a) ∧ N p = N (q * p) + N k := by
  obtain ⟨hk, hpk, _, hqpk, hnk⟩ :=
    N.rank_kernel_idempotent hp (by rw [mul_assoc, hp.eq] : (q * p) * p = q * p) hpz hz
  refine ⟨hk, ?_, hpk, ?_, ?_⟩
  · rw [← hpk, ← mul_assoc, hqpk]
  · intro a hpa hqa
    rw [sub_mul, hpa, mul_assoc, mul_assoc, hpa, hqa, mul_zero, sub_zero]
  · linarith

/-- The extra rank from adjoining two principal right ideals is independent of the order
in which the ideals are adjoined. -/
theorem rank_mask_swap (hreg : IsVonNeumannRegular R) {p q : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    N p + N ((1 - p) * q) = N q + N ((1 - q) * p) := by
  let x := (1 - p) * q
  obtain ⟨y, _, hy, hxy⟩ := exists_innerInverse_supported hreg IsIdempotentElem.one hp.one_sub
    (by change (1 - p) * ((1 - p) * q) = (1 - p) * q; rw [← mul_assoc, hp.one_sub.eq])
    (mul_one x)
  let e := x * y
  have he : IsIdempotentElem e := by
    change x * y * (x * y) = x * y
    rw [← mul_assoc, hxy]
  have hpx : p * x = 0 := by
    dsimp [x]
    rw [← mul_assoc, hp.mul_one_sub_self, zero_mul]
  have hpe : p * e = 0 := by dsimp [e]; rw [← mul_assoc, hpx, zero_mul]
  have hep : e * p = 0 := by
    have hyp : y * p = 0 := by rw [← hy, mul_assoc, hp.one_sub_mul_self, mul_zero]
    dsimp [e]
    rw [mul_assoc, hyp, mul_zero]
  let j := p + e
  have hj : IsIdempotentElem j := by
    change (p + e) * (p + e) = p + e
    rw [mul_add, add_mul, add_mul, hp.eq, he.eq, hep, hpe, add_zero, zero_add]
  have hjp : j * p = p := by dsimp [j]; rw [add_mul, hp.eq, hep, add_zero]
  have hxe : e * x = x := hxy
  have hjq : j * q = q := by
    have heq : e * q = x := by
      calc
        e * q = e * ((1 - p) * q) := by rw [← mul_assoc, mul_sub, mul_one, hep, sub_zero]
        _ = x := hxe
    dsimp [j]
    rw [add_mul, heq]
    dsimp [x]
    rw [sub_mul, one_mul]
    abel
  have hrj : N j = N p + N x := by
    change N (p + e) = N p + N x
    rw [N.add_of_orthogonal hp he hpe hep]
    exact congrArg (N p + ·) (le_antisymm (N.mul_le_left x y) (hxy ▸ N.mul_le_left (x * y) x))
  let m := (1 - q) * j
  obtain ⟨z, hz, _, hm⟩ := exists_innerInverse_supported hreg hj IsIdempotentElem.one
    (one_mul m) (by change (1 - q) * j * j = _; rw [mul_assoc, hj.eq])
  have hk := N.rank_kernel_projection hj hz hm
  let k := j - z * m
  have hqk : q * k = k := by
    have h : (1 - q) * k = 0 := hk.2.1
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h
  have hkq : k * q = q := hk.2.2.2.1 q hjq hq.one_sub_mul_self
  have hrk : N k = N q :=
    le_antisymm (hqk ▸ N.mul_le_left q k) (hkq ▸ N.mul_le_left k q)
  have hmr : N m = N ((1 - q) * p) := by
    have hm₁ : m * p = (1 - q) * p := by dsimp [m]; rw [mul_assoc, hjp]
    have hm₂ : ((1 - q) * p) * (1 - q * y) = m := by
      dsimp [m, j, e, x]
      have h := hq.one_sub_mul_self
      calc
        ((1 - q) * p) * (1 - q * y) =
            (1 - q) * p + ((1 - q) * q) * y - ((1 - q) * p) * q * y := by
          rw [h, zero_mul, add_zero]
          noncomm_ring
        _ = (1 - q) * (p + (1 - p) * q * y) := by noncomm_ring
    exact le_antisymm (hm₂ ▸ N.mul_le_left _ _) (hm₁ ▸ N.mul_le_left m p)
  calc
    N p + N ((1 - p) * q) = N j := hrj.symm
    _ = N m + N k := hk.2.2.2.2
    _ = _ := by rw [hmr, hrk, add_comm]

/-- The portion of the larger kernel visible at the new coordinate has rank equal to
the difference of the two kernel ranks. -/
theorem rank_kernel_new_coordinate (hreg : IsVonNeumannRegular R) {p q x z : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hpq : p * q = 0)
    (hqp : q * p = 0) (hx : x * (p + q) = x) (hz : (p + q) * z = z)
    (hzx : x * z * x = x) :
    N (q * (p + q - z * x)) = N q + N (x * p) - N x := by
  let d := p + q
  have hd : IsIdempotentElem d := by
    change (p + q) * (p + q) = p + q
    rw [add_mul, mul_add, mul_add, hp.eq, hq.eq, hpq, hqp, add_zero, zero_add]
  let E := d - z * x
  obtain ⟨hE, hdE, _, hxE, hErank⟩ := N.rank_kernel_idempotent hd hx hz hzx
  change d * E = E at hdE
  change x * E = 0 at hxE
  change N E = N d - N x at hErank
  have hEfix (a : R) (ha : d * a = a) (hxa : x * a = 0) : E * a = a := by
    dsimp [E]
    rw [sub_mul, ha, mul_assoc, hxa, mul_zero, sub_zero]
  obtain ⟨v, hv, _, hinner⟩ := exists_innerInverse_supported hreg hE hq
    (by rw [← mul_assoc, hq.eq] : q * (q * E) = q * E)
    (by rw [mul_assoc, hE.eq] : (q * E) * E = q * E)
  let K := E - v * (q * E)
  obtain ⟨hK, hqK, hEK, hKfix, hsum⟩ := N.rank_kernel_projection hE hv hinner
  change E * K = K at hEK
  change q * K = 0 at hqK
  change N E = N (q * E) + N K at hsum
  obtain ⟨t, ht, _, hxp⟩ := exists_innerInverse_supported hreg hp IsIdempotentElem.one
    (one_mul (x * p)) (by rw [mul_assoc, hp.eq] : (x * p) * p = x * p)
  let J := p - t * (x * p)
  obtain ⟨_, hpJ, _, hxpJ, hJrank⟩ := N.rank_kernel_idempotent hp
    (by rw [mul_assoc, hp.eq] : (x * p) * p = x * p) ht hxp
  change p * J = J at hpJ
  change x * p * J = 0 at hxpJ
  change N J = N p - N (x * p) at hJrank
  have hdp : d * p = p := by dsimp [d]; rw [add_mul, hp.eq, hqp, add_zero]
  have hqJ : q * J = 0 := by rw [← hpJ, ← mul_assoc, hqp, zero_mul]
  have hdJ : d * J = J := by rw [← hpJ, ← mul_assoc, hdp, hpJ]
  have hxJ : x * J = 0 := by rw [← hpJ, ← mul_assoc, hxpJ]
  have hKJ : K * J = J := hKfix _ (hEfix _ hdJ hxJ) hqJ
  have hdK : d * K = K := by rw [← hEK, ← mul_assoc, hdE, hEK]
  have hpK : p * K = K := by
    rw [show p = d - q by dsimp [d]; abel, sub_mul, hdK, hqK, sub_zero]
  have hxK : x * K = 0 := by rw [← hEK, ← mul_assoc, hxE, zero_mul]
  have hJK : J * K = K := by
    change (p - t * (x * p)) * K = K
    rw [sub_mul, hpK, mul_assoc, mul_assoc, hpK, hxK, mul_zero, sub_zero]
  have hrKJ' : N K = N J :=
    le_antisymm (hJK ▸ N.mul_le_left J K) (hKJ ▸ N.mul_le_left K J)
  change N (q * E) = N q + N (x * p) - N x
  rw [hrKJ', hJrank] at hsum
  rw [N.add_of_orthogonal hp hq hpq hqp] at hErank
  linarith

end DartLean.PseudoRankFunction

namespace DartLean

/-- Biorthogonal legs from copies of one coefficient corner into an ambient ring. -/
structure MatrixBlockLegs {R : Type*} [Ring R] {h : R} (hh : IsIdempotentElem h)
    (ι : Type*) [DecidableEq ι] where
  left : ι → R
  right : ι → R
  left_support : ∀ i, left i * h = left i
  right_support : ∀ i, h * right i = right i
  right_mul_left : ∀ i j, right i * left j = if i = j then h else 0

namespace MatrixBlockLegs

variable {R : Type*} [Ring R] {h : R} {hh : IsIdempotentElem h}
  {ι : Type*} [DecidableEq ι] [Fintype ι] (L : MatrixBlockLegs hh ι)

omit [Fintype ι] in
private theorem mul_entry (i j k l : ι) (x y : hh.Corner) :
    (L.left i * x.val * L.right j) * (L.left k * y.val * L.right l) =
      if j = k then L.left i * (x * y).val * L.right l else 0 := by
  rw [show (L.left i * x.val * L.right j) * (L.left k * y.val * L.right l) =
    L.left i * x.val * (L.right j * L.left k) * y.val * L.right l by noncomm_ring,
    L.right_mul_left]
  split_ifs
  · rw [mul_assoc (L.left i) x.val h, Corner.val_mul]
    change L.left i * x.val * y.val * L.right l = L.left i * (x.val * y.val) * L.right l
    rw [mul_assoc (L.left i)]
  · rw [mul_zero, zero_mul, zero_mul]

/-- The nonunital ring embedding into the ambient ring defined by the block legs. -/
noncomputable def embed : Matrix ι ι hh.Corner →ₙ+* R where
  toFun X := ∑ i, ∑ j, L.left i * (X i j).val * L.right j
  map_zero' := by simp [show (0 : hh.Corner).val = (0 : R) from rfl]
  map_add' X Y := by
    simp only [Matrix.add_apply, show ∀ a b : hh.Corner, (a + b).val = a.val + b.val from
      fun _ _ => rfl, mul_add, add_mul, Finset.sum_add_distrib]
  map_mul' X Y := by
    let val : hh.Corner →+ R := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
    change (∑ i, ∑ j, L.left i * val ((X * Y) i j) * L.right j) =
      (∑ i, ∑ j, L.left i * (X i j).val * L.right j) *
        (∑ k, ∑ l, L.left k * (Y k l).val * L.right l)
    simp only [Matrix.mul_apply, map_sum, Finset.mul_sum, Finset.sum_mul, mul_entry]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    rfl

theorem embed_apply (X : Matrix ι ι hh.Corner) :
    L.embed X = ∑ i, ∑ j, L.left i * (X i j).val * L.right j := rfl

/-- Recover a coefficient from its ambient representative. -/
theorem entry_embed (X : Matrix ι ι hh.Corner) (i j : ι) :
    L.right i * L.embed X * L.left j = (X i j).val := by
  rw [embed_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [show L.right i * (L.left i * (X i j).val * L.right j) * L.left j =
        (L.right i * L.left i) * (X i j).val * (L.right j * L.left j) by noncomm_ring,
        L.right_mul_left, L.right_mul_left, ite_eq_left rfl, ite_eq_left rfl, Corner.mul_val,
        Corner.val_mul]
    · intro k _ hkj
      rw [show L.right i * (L.left i * (X i k).val * L.right k) * L.left j =
        L.right i * L.left i * (X i k).val * (L.right k * L.left j) by noncomm_ring,
        L.right_mul_left i i, L.right_mul_left k j, ite_eq_right hkj, mul_zero]
    · simp
  · intro l _ hli
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro k _
    rw [show L.right i * (L.left l * (X l k).val * L.right k) * L.left j =
      (L.right i * L.left l) * (X l k).val * L.right k * L.left j by noncomm_ring,
      L.right_mul_left, ite_eq_right hli.symm, zero_mul, zero_mul, zero_mul]
  · simp

theorem embed_injective : Function.Injective L.embed := by
  intro X Y hXY
  ext i j
  apply Subtype.ext
  rw [← L.entry_embed X, hXY, L.entry_embed]

/-- Each coefficient rank is bounded by the ambient matrix rank. -/
theorem rank_entry_le (N : PseudoRankFunction R) (X : Matrix ι ι hh.Corner) (i j : ι) :
    N (X i j).val ≤ N (L.embed X) := by
  rw [← L.entry_embed X i j]
  exact (N.mul_le_left _ _).trans (N.mul_le_right _ _)

theorem embed_single (i j : ι) (x : hh.Corner) :
    L.embed (Matrix.single i j x) = L.left i * x.val * L.right j := by
  rw [embed_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j, Matrix.single_apply_same]
    · intro k _ hkj
      rw [Matrix.single_apply_of_col_ne i i hkj.symm, show (0 : hh.Corner).val = (0 : R) from rfl,
        mul_zero, zero_mul]
    · simp
  · intro l _ hli
    exact Finset.sum_eq_zero fun k _ => by
      rw [Matrix.single_apply_of_row_ne hli.symm, show (0 : hh.Corner).val = (0 : R) from rfl,
        mul_zero, zero_mul]
  · simp

theorem rank_single (N : PseudoRankFunction R) (i j : ι) (x : hh.Corner) :
    N (L.embed (Matrix.single i j x)) = N x.val := by
  refine le_antisymm ?_ ?_
  · rw [L.embed_single]
    exact (N.mul_le_left _ _).trans (N.mul_le_right _ _)
  · simpa only [Matrix.single_apply_same] using L.rank_entry_le N (Matrix.single i j x) i j

end MatrixBlockLegs

section AppendBundle

variable {R : Type*} [Ring R] {h : R} {hh : IsIdempotentElem h} {m s : ℕ}
  (L : MatrixBlockLegs hh (Fin m)) (N : PseudoRankFunction R)

private theorem eq_single_of_single_support {B : Type*} [Ring B] (j : Fin m)
    (F : Matrix (Fin m) (Fin m) B)
    (hl : Matrix.single j j 1 * F = F) (hr : F * Matrix.single j j 1 = F) :
    F = Matrix.single j j (F j j) := by
  ext i k
  by_cases hi : j = i
  · subst i
    by_cases hk : j = k
    · subst k
      exact (Matrix.single_apply_same ..).symm
    · have h := congrArg (fun M : Matrix (Fin m) (Fin m) B => M j k) hr
      change (F * Matrix.single j j (1 : B)) j k = F j k at h
      rw [Matrix.mul_single_apply_of_ne 1 j j j k (Ne.symm hk) F] at h
      rw [Matrix.single_apply_of_col_ne j j hk]
      exact h.symm
  · have h := congrArg (fun M : Matrix (Fin m) (Fin m) B => M i k) hl
    change (Matrix.single j j (1 : B) * F) i k = F i k at h
    rw [Matrix.single_mul_apply_of_ne 1 j j i k (Ne.symm hi) F] at h
    rw [Matrix.single_apply_of_row_ne hi]
    exact h.symm

/-- Adjoining a separated bundle lowers the rank deficiency by at least a fixed proportion
of the part of the old kernel visible at the new column coordinate. -/
theorem rank_append_bundle (hreg : IsVonNeumannRegular R) (A : Subring hh.Corner)
    (hmat : ∀ X : Matrix (Fin m) (Fin m) hh.Corner, (∀ i j, X i j ∈ A) →
      ∃ V : Matrix (Fin m) (Fin m) hh.Corner, (∀ i j, V i j ∈ A) ∧ X * V * X = X)
    (X Y P Q : Matrix (Fin m) (Fin m) hh.Corner) (j : Fin m)
    (hp : IsIdempotentElem P) (hpA : ∀ i k, P i k ∈ A)
    (hpq : P * Matrix.single j j 1 = 0) (hqp : Matrix.single j j 1 * P = 0)
    (hx : X * (P + Matrix.single j j 1) = X) (hy : Y * (P + Matrix.single j j 1) = Y)
    (hqx : Q * X = X) (hqy : Q * Y = 0)
    (hxA : ∀ i k, X i k ∈ A) (hyA : ∀ i k, k ≠ j → Y i k ∈ A)
    (row : Fin s → Fin m) (γ ε : ℝ)
    (hsep : ∀ f ∈ A, ∀ b : Fin s → hh.Corner, (∀ i, b i ∈ A) →
      ∃ i, γ * (N f.val - ε * N h) ≤ N (((Y (row i) j - b i) * f).val)) :
    N (L.embed X) + γ * (N h + N (L.embed (X * P)) - N (L.embed X) - ε * N h) ≤
      N (L.embed (X + Y)) := by
  classical
  let C : Matrix (Fin m) (Fin m) hh.Corner := Matrix.single j j 1
  let D := P + C
  have hc : IsIdempotentElem C := by
    change Matrix.single j j 1 * Matrix.single j j 1 = Matrix.single j j 1
    rw [Matrix.single_mul_single_same, mul_one]
  have hC (i k : Fin m) : C i k ∈ A := by
    by_cases h : j = i ∧ j = k
    · obtain ⟨rfl, rfl⟩ := h
      simpa only [C, Matrix.single_apply_same] using A.one_mem
    · simpa only [C, Matrix.single_apply_of_ne _ _ _ _ _ h] using A.zero_mem
  have hmul {M K : Matrix (Fin m) (Fin m) hh.Corner} (hM : ∀ i k, M i k ∈ A)
      (hK : ∀ i k, K i k ∈ A) (i k : Fin m) : (M * K) i k ∈ A := by
    rw [Matrix.mul_apply]
    exact A.sum_mem (fun l _ => A.mul_mem (hM i l) (hK l k))
  obtain ⟨Z₀, hZ₀, hXZ⟩ := hmat X hxA
  let Z := D * Z₀
  have hD : IsIdempotentElem D := by
    change (P + C) * (P + C) = P + C
    rw [add_mul, mul_add, mul_add, hp.eq, hc.eq, hpq, hqp, add_zero, zero_add]
  have hZ : D * Z = Z := by change D * (D * Z₀) = D * Z₀; rw [← mul_assoc, hD.eq]
  have hZX : X * Z * X = X := by
    change X * (D * Z₀) * X = X
    rw [← mul_assoc, hx, hXZ]
  let E := D - Z * X
  have hDA (i k : Fin m) : D i k ∈ A := A.add_mem (hpA i k) (hC i k)
  have hZA : ∀ i k, Z i k ∈ A := hmul hDA hZ₀
  have hEA (i k : Fin m) : E i k ∈ A := A.sub_mem (hDA i k) (hmul hZA hxA i k)
  obtain ⟨V, hVA, hV⟩ := hmat (C * E) (hmul hC hEA)
  let H := E * V
  let F := C * H * C
  have hHA : ∀ i k, H i k ∈ A := hmul hEA hVA
  have hFA : ∀ i k, F i k ∈ A := hmul (hmul hC hHA) hC
  have hCF : C * F = F := by
    change C * (C * H * C) = C * H * C
    rw [← mul_assoc, ← mul_assoc, hc.eq]
  have hFC : F * C = F := by change C * H * C * C = _; rw [mul_assoc, hc.eq]
  have hHF : C * (H * F) = F := by
    have h' : (C * H) * (C * H) = C * H := by
      change C * (E * V) * (C * (E * V)) = C * (E * V)
      calc
        _ = ((C * E) * V * (C * E)) * V := by noncomm_ring
        _ = _ := by rw [hV, mul_assoc]
    calc
      C * (H * F) = ((C * H) * (C * H)) * C := by dsimp only [F]; noncomm_ring
      _ = F := by rw [h']
  let f := F j j
  have hFsingle : F = Matrix.single j j f := eq_single_of_single_support j F hCF hFC
  have hrF : N f.val = N (L.embed (C * E)) := by
    have hFmul : F * (C * E) = C * E := by
      calc
        _ = ((C * E) * V * C) * (C * E) := by dsimp only [F, H]; noncomm_ring
        _ = _ := by rw [mul_assoc _ C, ← mul_assoc C, hc.eq, hV]
    have hFbound : N (L.embed F) ≤ N (L.embed (C * E)) := by
      have heq : F = (C * E) * (V * C) := by dsimp only [F, H]; noncomm_ring
      rw [heq, map_mul]
      exact N.mul_le_left _ _
    have hFbound' : N (L.embed (C * E)) ≤ N (L.embed F) := by
      rw [← hFmul, map_mul]
      exact N.mul_le_left _ _
    rw [← L.rank_single N j j f, ← hFsingle]
    exact hFbound.antisymm hFbound'
  let b (i : Fin s) := -∑ k ∈ Finset.univ.erase j, Y (row i) k * H k j
  have hb (i : Fin s) : b i ∈ A :=
    A.neg_mem (A.sum_mem fun k hk => A.mul_mem (hyA _ _ (Finset.ne_of_mem_erase hk)) (hHA _ _))
  obtain ⟨i, hi⟩ := hsep f (hFA j j) b hb
  have hHj : H j j * f = f := by
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) hh.Corner => M j j) hHF
    change (Matrix.single j j (1 : hh.Corner) * (H * F)) j j = F j j at h
    rw [Matrix.single_mul_apply_same, hFsingle, Matrix.mul_single_apply_same, one_mul,
      Matrix.single_apply_same] at h
    exact h
  have hentry : (Y * H * F) (row i) j = (Y (row i) j - b i) * f := by
    rw [hFsingle, Matrix.mul_single_apply_same, Matrix.mul_apply,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_mul, mul_assoc,
      hHj]
    dsimp only [b]
    rw [sub_neg_eq_add, add_mul, add_comm]
  have hdrop : γ * (N f.val - ε * N h) ≤ N (L.embed (Y * E)) := hi.trans (by
    rw [← hentry]
    refine (L.rank_entry_le N _ _ _).trans ?_
    have heq : Y * H * F = (Y * E) * (V * F) := by dsimp only [H]; noncomm_ring
    rw [heq, map_mul]
    exact N.mul_le_left _ _)
  have hrK := N.rank_kernel_new_coordinate hreg (hp.map L.embed) (hc.map L.embed)
    (by rw [← map_mul, hpq, map_zero]) (by rw [← map_mul, hqp, map_zero])
    (by rw [← map_add, ← map_mul, hx]) (by rw [← map_add, ← map_mul, hZ])
    (by rw [← map_mul, ← map_mul, hZX])
  have hrC : N (L.embed C) = N h := L.rank_single N j j 1
  rw [hrC, ← map_mul, ← map_mul, ← map_add, ← map_sub, ← map_mul] at hrK
  change N (L.embed (C * E)) = N h + N (L.embed (X * P)) - N (L.embed X) at hrK
  rw [hrF, hrK] at hdrop
  have hr := N.rank_add_rows hreg (hD.map L.embed)
    (by rw [← map_mul, hx]) (by rw [← map_mul, hy])
    (by rw [← map_mul, hqx]) (by rw [← map_mul, hqy, map_zero])
    (by rw [← map_mul, hZ]) (by rw [← map_mul, ← map_mul, hZX])
  rw [← map_add, ← map_mul, ← map_sub, ← map_mul] at hr
  change N (L.embed (X + Y)) = N (L.embed X) + N (L.embed (Y * E)) at hr
  rw [hr]
  exact add_le_add_right hdrop _

end AppendBundle

namespace MatrixBlockLegs

variable {R : Type*} [Ring R] {h : R} {hh : IsIdempotentElem h}
  {ι : Type*} [DecidableEq ι] [Fintype ι] (L : MatrixBlockLegs hh ι)

def mask {B : Type*} [Ring B] (I : Finset ι) : Matrix ι ι B :=
  Matrix.diagonal fun i => if i ∈ I then 1 else 0

/-- Select rows and columns while leaving the other matrix entries zero. -/
def masked {B : Type*} [Ring B] (I J : Finset ι) (M : Matrix ι ι B) : Matrix ι ι B :=
  fun i j => if i ∈ I ∧ j ∈ J then M i j else 0

private theorem mask_mul_masked {B : Type*} [Ring B] (I I' J : Finset ι)
    (M : Matrix ι ι B) : mask I * masked I' J M = masked (I ∩ I') J M := by
  ext i j
  simp only [mask, Matrix.diagonal_mul, masked, Finset.mem_inter]
  by_cases hi : i ∈ I <;> simp [hi]

private theorem masked_mul_mask {B : Type*} [Ring B] (I J J' : Finset ι)
    (M : Matrix ι ι B) : masked I J M * mask J' = masked I (J ∩ J') M := by
  ext i j
  simp only [mask, Matrix.mul_diagonal, masked, Finset.mem_inter]
  by_cases hj : j ∈ J' <;> simp [hj]

private theorem mask_mul_mask {B : Type*} [Ring B] (I J : Finset ι) :
    mask I * mask J = (mask (I ∩ J) : Matrix ι ι B) := by
  rw [mask, mask, mask, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [Finset.mem_inter]
  by_cases hi : i ∈ I <;> simp [hi]

omit [Fintype ι] in
private theorem mask_single {B : Type*} [Ring B] (j : ι) :
    mask {j} = (Matrix.single j j 1 : Matrix ι ι B) := by
  ext a b
  simp only [mask, Matrix.diagonal_apply, Matrix.single, Matrix.of_apply, Finset.mem_singleton]
  split_ifs <;> aesop

omit [Fintype ι] in
private theorem mask_union {B : Type*} [Ring B] {I J : Finset ι} (hIJ : Disjoint I J) :
    mask (I ∪ J) = (mask I + mask J : Matrix ι ι B) := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [mask, Matrix.add_apply, Matrix.diagonal_apply_eq, Finset.mem_union]
    by_cases hI : i ∈ I
    · have hJ : i ∉ J := fun hJ => Finset.disjoint_left.mp hIJ hI hJ
      simp [hI, hJ]
    · simp [hI]
  · simp [mask, Matrix.diagonal_apply_ne _ hij]

omit [Fintype ι] in
private theorem masked_union_rows {B : Type*} [Ring B] {I I' : Finset ι}
    (J : Finset ι) (M : Matrix ι ι B) (hII' : Disjoint I I') :
    masked I J M + masked I' J M = masked (I ∪ I') J M := by
  classical
  ext i j
  simp only [Matrix.add_apply, masked, Finset.mem_union]
  by_cases hI : i ∈ I
  · have hI' : i ∉ I' := fun h => Finset.disjoint_left.mp hII' hI h
    simp [hI, hI']
  · simp [hI]

/-- Ambient rank of a coordinate projection on a chosen set of indices. -/
theorem rank_mask (N : PseudoRankFunction R) (I : Finset ι) :
    N (L.embed (mask I)) = (I.card : ℝ) * N h := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [mask]
  | insert j I hj ih =>
    have hd : Disjoint {j} I := Finset.disjoint_singleton_left.mpr hj
    have hu : insert j I = {j} ∪ I := by simp
    have he : ({j} ∩ I : Finset ι) = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd
    have he' : (I ∩ {j} : Finset ι) = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd.symm
    have hm (J : Finset ι) : IsIdempotentElem (L.embed (mask J)) := by
      change L.embed (mask J) * L.embed (mask J) = L.embed (mask J)
      rw [← map_mul, mask_mul_mask, Finset.inter_self]
    have hz : L.embed (mask {j}) * L.embed (mask I) = 0 := by
      rw [← map_mul, mask_mul_mask, he]
      simp [mask]
    have hz' : L.embed (mask I) * L.embed (mask {j}) = 0 := by
      rw [← map_mul, mask_mul_mask, he']
      simp [mask]
    rw [hu, mask_union hd, map_add, N.add_of_orthogonal (hm _) (hm _) hz hz', ih,
      mask_single, L.rank_single, ← hu, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    change N h + ↑I.card * N h = (↑I.card + 1) * N h
    rw [add_mul, one_mul, add_comm]

/-- The selected matrix has rank at most that of its coordinate domain. -/
theorem rank_masked_le (N : PseudoRankFunction R) (I J : Finset ι)
    (M : Matrix ι ι hh.Corner) :
    N (L.embed (masked I J M)) ≤ (J.card : ℝ) * N h := by
  rw [← L.rank_mask N J]
  have h := N.mul_le_right (L.embed (masked I J M)) (L.embed (mask J))
  rwa [← map_mul, masked_mul_mask, Finset.inter_self] at h

/-- Enlarging the allowed rows cannot decrease the rank. -/
theorem rank_masked_mono_rows (N : PseudoRankFunction R) {I I' : Finset ι}
    (hI : I ⊆ I') (J : Finset ι) (M : Matrix ι ι hh.Corner) :
    N (L.embed (masked I J M)) ≤ N (L.embed (masked I' J M)) := by
  have h := N.mul_le_right (L.embed (mask I)) (L.embed (masked I' J M))
  rwa [← map_mul, mask_mul_masked, Finset.inter_eq_left.mpr hI] at h

/-- The append inequality for selected finite sets of rows and columns. -/
theorem rank_masked_append {m s : ℕ} (L : MatrixBlockLegs hh (Fin m))
    (N : PseudoRankFunction R) (hreg : IsVonNeumannRegular R) (A : Subring hh.Corner)
    (hmat : ∀ X : Matrix (Fin m) (Fin m) hh.Corner, (∀ i j, X i j ∈ A) →
      ∃ V : Matrix (Fin m) (Fin m) hh.Corner, (∀ i j, V i j ∈ A) ∧ X * V * X = X)
    (M : Matrix (Fin m) (Fin m) hh.Corner) (I I' J : Finset (Fin m))
    (j : Fin m) (hj : j ∉ J) (hII' : Disjoint I I')
    (hX : ∀ i ∈ I, ∀ k ∈ insert j J, M i k ∈ A)
    (hY : ∀ i ∈ I', ∀ k ∈ J, M i k ∈ A)
    (row : Fin s → Fin m) (hrow : ∀ i, row i ∈ I') (γ ε : ℝ)
    (hsep : ∀ f ∈ A, ∀ b : Fin s → hh.Corner, (∀ i, b i ∈ A) →
      ∃ i, γ * (N f.val - ε * N h) ≤ N (((M (row i) j - b i) * f).val)) :
    N (L.embed (masked I (insert j J) M)) +
      γ * (N h + N (L.embed (masked I J M)) -
        N (L.embed (masked I (insert j J) M)) - ε * N h) ≤
      N (L.embed (masked (I ∪ I') (insert j J) M)) := by
  classical
  let X := masked I (insert j J) M
  let Y := masked I' (insert j J) M
  let P := mask J (B := hh.Corner)
  let Q := mask I (B := hh.Corner)
  have hJ : Disjoint J {j} := Finset.disjoint_singleton_right.mpr hj
  have hD : P + Matrix.single j j 1 = mask (insert j J) := by
    rw [← mask_single, ← mask_union hJ]
    congr 1
    ext x
    simp
  have hp : IsIdempotentElem P := by
    change mask J * mask J = (mask J : Matrix (Fin m) (Fin m) hh.Corner)
    rw [mask_mul_mask, Finset.inter_self]
  have hpA (i k : Fin m) : P i k ∈ A := by
    by_cases h : i = k
    · subst k
      simp only [P, mask, Matrix.diagonal_apply_eq]
      split_ifs
      · exact A.one_mem
      · exact A.zero_mem
    · simpa only [P, mask, Matrix.diagonal_apply_ne _ h] using A.zero_mem
  have hpq : P * Matrix.single j j 1 = 0 := by
    dsimp only [P]
    rw [← mask_single, mask_mul_mask, Finset.disjoint_iff_inter_eq_empty.mp hJ]
    simp [mask]
  have hqp : Matrix.single j j 1 * P = 0 := by
    dsimp only [P]
    rw [← mask_single, mask_mul_mask, Finset.disjoint_iff_inter_eq_empty.mp hJ.symm]
    simp [mask]
  have hx : X * (P + Matrix.single j j 1) = X := by
    dsimp only [X]
    rw [hD, masked_mul_mask, Finset.inter_self]
  have hy : Y * (P + Matrix.single j j 1) = Y := by
    dsimp only [Y]
    rw [hD, masked_mul_mask, Finset.inter_self]
  have hqx : Q * X = X := by
    dsimp only [Q, X]
    rw [mask_mul_masked, Finset.inter_self]
  have hqy : Q * Y = 0 := by
    dsimp only [Q, Y]
    rw [mask_mul_masked, Finset.disjoint_iff_inter_eq_empty.mp hII']
    ext i k
    simp [masked]
  have hxA (i k : Fin m) : X i k ∈ A := by
    change (if i ∈ I ∧ k ∈ insert j J then M i k else 0) ∈ A
    split_ifs with h
    · exact hX i h.1 k h.2
    · exact A.zero_mem
  have hyA (i k : Fin m) (hk : k ≠ j) : Y i k ∈ A := by
    change (if i ∈ I' ∧ k ∈ insert j J then M i k else 0) ∈ A
    split_ifs with h
    · exact hY i h.1 k ((Finset.mem_insert.mp h.2).resolve_left hk)
    · exact A.zero_mem
  have hsep' (f : hh.Corner) (hf : f ∈ A) (b : Fin s → hh.Corner) (hb : ∀ i, b i ∈ A) :
      ∃ i, γ * (N f.val - ε * N h) ≤ N (((Y (row i) j - b i) * f).val) := by
    obtain ⟨i, hi⟩ := hsep f hf b hb
    exact ⟨i, by simpa [Y, masked, hrow] using hi⟩
  have hr := rank_append_bundle L N hreg A hmat X Y P Q j hp hpA hpq hqp
    hx hy hqx hqy hxA hyA row γ ε hsep'
  have hxp : X * P = masked I J M := by
    dsimp only [X, P]
    rw [masked_mul_mask, Finset.inter_eq_right.mpr (Finset.subset_insert _ _)]
  rw [hxp, show X + Y = _ from masked_union_rows _ _ hII'] at hr
  exact hr

end MatrixBlockLegs

end DartLean
