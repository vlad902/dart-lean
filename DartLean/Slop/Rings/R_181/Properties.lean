module

public import DartLean.Slop.Rings.R_181.Jacobson
public import DartLean.Slop.Rings.R_16.P_144
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_181.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.Regular.ArtinianStronglyPiRegular
public import DartLean.Slop.RingProperties.P_9.Def

@[expose] public section

/-! # `R_181`: ring-property facts

Proofs of `P_m` facts about `R_181` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open BlockDoubling

/-! ### `RING_000181` is a prime ring

DART records `PROP_000009` for `⟶lim T_{2^n}(ℚ)` as `has_on_left = true`.

Two nonzero elements `a`, `b` live at a common level `n`, say `a = A`, `b = B` with `A_{pq} ≠ 0`
and `B_{st} ≠ 0`.  A single upper triangular ring like `T_{2^n}(ℚ)` is *not* prime — one cannot
always connect column `q` to row `s` inside it — but the doubling embedding fixes exactly that:
at level `n + 1` both `A` and `B` appear in **both** diagonal blocks, so the matrix unit
`E_{(q,0),(s,1)}` (which is strictly upper triangular, the first block being entirely below the
second) connects them, and

`([[A,0],[0,A]] · E_{(q,0),(s,1)} · [[B,0],[0,B]])_{(p,0),(t,1)} = A_{pq} B_{st} ≠ 0.` -/

namespace R_181

theorem ι_dblUT (n : ℕ) (A : Tri n) : ι (n + 1) (dblUT n A) = ι n A := by
  have h : triHom n (n + 1) (Nat.le_succ n) A = dblUT n A := by
    change (tower dblUT n (n + 1) (Nat.le_succ n)) A = dblUT n A
    rw [tower_succ dblUT n n le_rfl, RingHom.comp_apply, tower_self]
    rfl
  change (⟦⟨n + 1, dblUT n A⟩⟧ : R_181) = ⟦⟨n, A⟩⟧
  rw [← h]
  exact DirectLimit.mk_apply n (n + 1) A (Nat.le_succ n)

theorem exists_entry_ne_zero {n : ℕ} {A : Tri n} (hA : ι n A ≠ 0) :
    ∃ p q : I n, (A : Mat n) p q ≠ 0 := by
  by_contra hc
  push Not at hc
  refine hA ?_
  have : A = 0 := Subtype.ext (by funext p q; exact hc p q)
  rw [this, map_zero]

end R_181

@[dart_ring_property]
theorem P_9_R_181 : P_9 R_181 := by
  dsimp [P_9]
  intro a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  obtain ⟨n, A, B, rfl, rfl⟩ := R_181.exists_common a b
  obtain ⟨p, q, hpq⟩ := R_181.exists_entry_ne_zero ha
  obtain ⟨s, t, hst⟩ := R_181.exists_entry_ne_zero hb
  -- the connecting matrix unit at level `n + 1`
  have hlt : rk (n + 1) ((q, 0) : I (n + 1)) < rk (n + 1) ((s, 1) : I (n + 1)) := by
    have h1 : rk n q < 2 ^ n := rk_lt n q
    change (0 : ℕ) * 2 ^ n + rk n q < 1 * 2 ^ n + rk n s
    omega
  have hEUT : (Matrix.single ((q, 0) : I (n + 1)) ((s, 1) : I (n + 1)) (1 : ℚ)) ∈ UT (n + 1) := by
    intro i j hij
    by_cases hc : ((q, 0) : I (n + 1)) = i ∧ ((s, 1) : I (n + 1)) = j
    · exfalso
      rw [← hc.1, ← hc.2] at hij
      omega
    · exact Matrix.single_apply_of_ne ((q, 0) : I (n + 1)) ((s, 1) : I (n + 1)) (1 : ℚ) i j hc
  have hzero := hab (R_181.ι (n + 1) ⟨_, hEUT⟩)
  rw [← R_181.ι_dblUT n A, ← R_181.ι_dblUT n B, ← map_mul, ← map_mul] at hzero
  have hval : (dbl n (A : Mat n) * Matrix.single ((q, 0) : I (n + 1)) ((s, 1) : I (n + 1)) (1 : ℚ)
      * dbl n (B : Mat n)) = 0 := by
    have h0 : (dblUT n A * ⟨_, hEUT⟩ * dblUT n B : Tri (n + 1)) = 0 := by
      refine R_181.ι_injective (n + 1) ?_
      rw [hzero, map_zero]
    exact congrArg Subtype.val h0
  -- read off the `((p,0), (t,1))` entry
  have hentry := congrFun (congrFun hval ((p, 0) : I (n + 1))) ((t, 1) : I (n + 1))
  rw [Matrix.mul_apply, Finset.sum_eq_single ((s, 1) : I (n + 1))] at hentry
  · rw [Matrix.mul_single_apply_same, mul_one, dbl_apply, dbl_apply, ite_eq_left rfl,
      ite_eq_left rfl] at hentry
    exact (mul_ne_zero hpq hst) hentry
  · intro c _ hc
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hc, zero_mul]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

end

section

open BlockDoubling

/-- DART records `PROP_000045` (strongly π-regular) as **true** for `RING_000181`, directly.

Same argument as for `RING_000183`: an element of the limit already lives in some
`T_{2^n}(ℚ)`, a finite-dimensional `ℚ`-algebra and therefore Artinian as a `ℚ`-module, hence
strongly π-regular (`isStronglyPiRegular_of_isArtinian`); the witness identity
`Aᵏ = Aᵏ⁺¹ * Y` transports along the ring hom `R_181.ι n`. -/
@[dart_ring_property]
theorem P_45_R_181 : P_45 R_181 := by
  dsimp [P_45]
  intro z
  obtain ⟨n, A, rfl⟩ := R_181.exists_ι z
  obtain ⟨k, Y, hk, hY⟩ := isStronglyPiRegular_of_isArtinian ℚ A
  refine ⟨k, R_181.ι n Y, hk, ?_⟩
  rw [← map_pow, ← map_pow, ← map_mul, hY]

end

section

open BlockDoubling

/-! ### `RING_000181` is compressible (`PROP_000144`)

`PROP_000144` asks `Z(eRe) = e Z(R) e` for every idempotent `e`.  The inclusion `⊇` is generic
(`centerCorner_subset_cornerCenter`), and since `ℚ·1 ⊆ Z(R_181)` it suffices to show
`Z(eRe) ⊆ ℚ·e`.

**The limit collapses to a single level.**  Write `e = ι_n E`.  An element `z ∈ eRe` is
`z = ι_m (E' A E')` for some level `m ≥ n` (`E' = triHom E`), and for *every* `A' : Tri m` the
element `e ι_m(A') e = ι_m (E' A' E')` lies in `eRe`; since `ι_m` is injective, `z` central in
`eRe` forces `E'AE'` to be central in the corner `E' T_{2^m}(ℚ) E'`.  So everything reduces to
`Z(E T E) = ℚ·E` for every idempotent `E` of `T = T_{2^m}(ℚ)`, which is
`R_16.exists_smul_of_corner_center` (proved for `UpperTri.UT N K` over any field), transported
along the reindexing `triEquiv : Tri m ≃+* UpperTri.UT (2^m) ℚ` given by `rkEquiv`. -/

namespace R_181

/-- `T_{2^m}(ℚ)` on the index set `I m` is `UpperTri.UT (2^m) ℚ`, reindexed along `rkEquiv`. -/
noncomputable def triEquiv (m : ℕ) : Tri m ≃+* UpperTri.UT (2 ^ m) ℚ where
  toFun A := ⟨A.val.submatrix (rkEquiv m).symm (rkEquiv m).symm, fun i j h =>
    mem_UT.mp A.property _ _ (by simp only [← rkEquiv_val, Equiv.apply_symm_apply]; omega)⟩
  invFun B := ⟨B.val.submatrix (rkEquiv m) (rkEquiv m), mem_UT.mpr fun i j h =>
    B.property _ _ (by simp only [rkEquiv_val]; omega)⟩
  left_inv A := Subtype.ext (by simp)
  right_inv B := Subtype.ext (by simp)
  map_mul' A B := Subtype.ext (Matrix.submatrix_mul_equiv A.val B.val _ _ _).symm
  map_add' _ _ := Subtype.ext rfl

/-! ### ℚ-linearity of the tower maps -/

theorem dbl_smul (n : ℕ) (c : ℚ) (A : Mat n) : dbl n (c • A) = c • dbl n A := by
  funext x y
  rw [Matrix.smul_apply, dbl_apply, dbl_apply]
  split <;> simp

theorem dblUT_smul (n : ℕ) (c : ℚ) (A : Tri n) : dblUT n (c • A) = c • dblUT n A :=
  Subtype.ext (dbl_smul n c (A : Mat n))

theorem triHom_smul (n m : ℕ) (h : n ≤ m) (c : ℚ) (A : Tri n) :
    triHom n m h (c • A) = c • triHom n m h A := by
  induction m, h using Nat.le_induction with
  | base => simp only [triHom, tower_self, RingHom.id_apply]
  | succ m hm ih =>
      have hs : ∀ B : Tri n,
          triHom n (m + 1) (hm.trans (Nat.le_succ m)) B = dblUT m (triHom n m hm B) := by
        intro B; simp only [triHom]; rw [tower_succ dblUT n m hm]; rfl
      rw [hs, hs, ih, dblUT_smul]

theorem triHom_algebraMap (n m : ℕ) (h : n ≤ m) (q : ℚ) :
    triHom n m h (algebraMap ℚ (Tri n) q) = algebraMap ℚ (Tri m) q := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, triHom_smul, map_one]

/-- `ι_m (q · 1)` is central in `R_181`. -/
theorem ι_algebraMap_mem_center (m : ℕ) (q : ℚ) :
    R_181.ι m (algebraMap ℚ (Tri m) q) ∈ Set.center R_181 := by
  rw [Semigroup.mem_center_iff]
  intro y
  obtain ⟨m', hm', B, rfl⟩ := R_181.exists_level_ge y m
  have hc : R_181.ι m (algebraMap ℚ (Tri m) q) = R_181.ι m' (algebraMap ℚ (Tri m') q) := by
    rw [← triHom_algebraMap m m' hm', R_181.ι_triHom]
  rw [hc, ← map_mul, ← map_mul, Algebra.commutes]

end R_181

open R_181 in
/-- **`RING_000181` (`⟶lim T_{2ⁿ}(ℚ)`) is compressible** (`PROP_000144`, `true`). -/
@[dart_ring_property]
theorem P_144_R_181 : P_144 R_181 := by
  intro e he
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter he)
  rintro z ⟨⟨r, rfl⟩, hcomm⟩
  obtain ⟨m, E, A, hEe, hAr⟩ := R_181.exists_common e r
  subst hEe
  subst hAr
  have hEidem : IsIdempotentElem E := by
    refine R_181.ι_injective m ?_
    rw [map_mul]
    exact he
  have hcomm' : ∀ B : Tri m, (E * A * E) * (E * B * E) = (E * B * E) * (E * A * E) := by
    intro B
    refine R_181.ι_injective m ?_
    have := hcomm (R_181.ι m E * R_181.ι m B * R_181.ι m E) ⟨R_181.ι m B, rfl⟩
    simpa [map_mul] using this
  have hZ : E * (E * A * E) * E = E * A * E := by
    have h : E * (E * A * E) * E = (E * E) * A * (E * E) := by noncomm_ring
    rw [h, hEidem.eq]
  obtain ⟨q, hq⟩ := R_16.exists_smul_of_corner_center (E := triEquiv m E)
    (Z := triEquiv m (E * A * E)) (hEidem.map (triEquiv m)) (by rw [← map_mul, ← map_mul, hZ])
    (fun B => by
      obtain ⟨B, rfl⟩ := (triEquiv m).surjective B
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hcomm' B])
  replace hq : E * A * E = q • E := (triEquiv m).injective (Subtype.ext (hq.trans rfl))
  refine ⟨R_181.ι m (algebraMap ℚ (Tri m) q), ι_algebraMap_mem_center m q, ?_⟩
  change R_181.ι m E * R_181.ι m (algebraMap ℚ (Tri m) q) * R_181.ι m E
      = R_181.ι m E * R_181.ι m A * R_181.ι m E
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
  congr 1
  have hqe : E * algebraMap ℚ (Tri m) q * E = q • E := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, hEidem.eq]
  rw [hqe, ← hq]

end

section

/-- DART records `PROP_000149` (countable) as **true** for `RING_000181`, directly.

The limit is a quotient of `Σ n, T_{2^n}(ℚ)`, a countable sigma type. -/
@[dart_ring_property]
theorem P_149_R_181 : P_149 R_181 := by
  dsimp [P_149]
  exact R_181_countable

end

section

open BlockDoubling Matrix

/-! ### `RING_000181 = lim T_{2^n}(ℚ)` is involutive (`PROP_000163`)

On each level, `A ↦ J Aᵀ J` (`J` the reversal permutation matrix) is an anti-automorphism of
`T_{2^n}(ℚ)` (reflection in the anti-diagonal).  The reversal of `I (n+1) = I n × Fin 2` is
`(a, b) ↦ (rev a, 1 - b)`, so `J_{2m} diag(B, B) J_{2m} = diag(JBJ, JBJ)`: the reflection commutes
with the doubling maps and descends to an involution of the limit. -/

namespace R_181

/-- Index reversal: `rk (rev x) = 2ⁿ - 1 - rk x`. -/
def rev : ∀ n : ℕ, I n → I n
  | 0 => id
  | n + 1 => fun x => (rev n x.1, Fin.rev x.2)

theorem rev_succ (n : ℕ) (x : I (n + 1)) : rev (n + 1) x = (rev n x.1, Fin.rev x.2) := rfl

theorem rev_rev : ∀ (n : ℕ) (x : I n), rev n (rev n x) = x
  | 0, _ => rfl
  | n + 1, x => by
    rw [rev_succ, rev_succ, rev_rev n x.1, Fin.rev_rev]

theorem rk_rev : ∀ (n : ℕ) (x : I n), rk n (rev n x) + rk n x + 1 = 2 ^ n
  | 0, _ => by simp [rk]
  | n + 1, x => by
    rw [rev_succ, rk_succ, rk_succ, Fin.val_rev, pow_succ]
    have h := rk_rev n x.1
    have h2 : (x.2 : ℕ) ≤ 1 := Nat.lt_succ_iff.mp x.2.isLt
    simp only at h ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h3 | h3 <;> rw [h3] <;> omega

/-- `rev` as a permutation. -/
def revPerm (n : ℕ) : Equiv.Perm (I n) := Function.Involutive.toPerm (rev n) (rev_rev n)

/-- The anti-diagonal reflection `A ↦ J Aᵀ J`. -/
def refl (n : ℕ) (A : Mat n) : Mat n := Aᵀ.submatrix (revPerm n) (revPerm n)

theorem refl_apply (n : ℕ) (A : Mat n) (x y : I n) : refl n A x y = A (rev n y) (rev n x) := rfl

theorem refl_refl (n : ℕ) (A : Mat n) : refl n (refl n A) = A := by
  funext x y; simp [refl_apply, rev_rev]

theorem refl_mul (n : ℕ) (A B : Mat n) : refl n (A * B) = refl n B * refl n A := by
  rw [refl, refl, refl, Matrix.submatrix_mul_equiv, Matrix.transpose_mul]

theorem refl_add (n : ℕ) (A B : Mat n) : refl n (A + B) = refl n A + refl n B := by
  funext x y; simp [refl_apply]

theorem refl_mem_UT (n : ℕ) (A : Mat n) (hA : A ∈ UT n) : refl n A ∈ UT n := by
  intro x y hxy
  rw [refl_apply]
  apply hA
  have h1 := rk_rev n x
  have h2 := rk_rev n y
  omega

theorem refl_dbl (n : ℕ) (A : Mat n) : refl (n + 1) (dbl n A) = dbl n (refl n A) := by
  funext x y
  rw [refl_apply, dbl_apply, dbl_apply, rev_succ, rev_succ, refl_apply]
  simp only [Fin.rev_inj]
  by_cases h : x.2 = y.2
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- The reflection on `T_{2^n}(ℚ)`. -/
def tRefl (n : ℕ) (A : Tri n) : Tri n := ⟨refl n A.val, refl_mem_UT n A.val A.property⟩

theorem triHom_tRefl (n m : ℕ) (h : n ≤ m) (A : Tri n) :
    triHom n m h (tRefl n A) = tRefl m (triHom n m h A) := by
  induction m, h using Nat.le_induction with
  | base => simp only [triHom, tower_self, RingHom.id_apply]
  | succ m hm ih =>
      simp only [triHom] at ih ⊢
      rw [tower_succ dblUT n m hm, RingHom.comp_apply, RingHom.comp_apply, ih]
      exact Subtype.ext (refl_dbl m _).symm

/-- The involution on the limit. -/
noncomputable def starMap : R_181 → R_181 :=
  DirectLimit.map (fun i j h ↦ triHom i j h) (fun i j h ↦ triHom i j h)
    (fun n A ↦ tRefl n A) (fun i j h A ↦ triHom_tRefl i j h A)

@[simp] theorem starMap_ι (n : ℕ) (A : Tri n) : starMap (R_181.ι n A) = R_181.ι n (tRefl n A) :=
  rfl

end R_181

open R_181 in
/-- `R_181` carries an involution: the anti-diagonal reflection. -/
@[instance_reducible]
noncomputable def R_181_starRing : StarRing R_181 where
  star := starMap
  star_involutive := by
    intro z
    obtain ⟨n, A, rfl⟩ := R_181.exists_ι z
    rw [starMap_ι, starMap_ι]
    exact congrArg (R_181.ι n) (Subtype.ext (refl_refl n A.val))
  star_mul := by
    intro x y
    obtain ⟨n, A, B, rfl, rfl⟩ := DartLean.R_181.exists_common x y
    change starMap (_ * _) = starMap _ * starMap _
    rw [← map_mul, starMap_ι, starMap_ι, starMap_ι, ← map_mul]
    exact congrArg (R_181.ι n) (Subtype.ext (refl_mul n A.val B.val))
  star_add := by
    intro x y
    obtain ⟨n, A, B, rfl, rfl⟩ := DartLean.R_181.exists_common x y
    change starMap (_ + _) = starMap _ + starMap _
    rw [← map_add, starMap_ι, starMap_ι, starMap_ι, ← map_add]
    exact congrArg (R_181.ι n) (Subtype.ext (refl_add n A.val B.val))

/-- **`RING_000181` is involutive** (`PROP_000163`). -/
@[dart_ring_property]
theorem P_163_R_181 : P_163 R_181 := ⟨R_181_starRing⟩

/-- Every left-handed property of `R_181` holds on the right (via the involution). -/
theorem R_181.right_of_left {P : RingProperty} (h : P.left R_181) : P.right R_181 :=
  letI := R_181_starRing
  P.well_defined starRingEquiv h

/-- Every right-handed property of `R_181` holds on the left (via the involution). -/
theorem R_181.left_of_right {P : RingProperty} (h : P.right R_181) : P.left R_181 :=
  letI := R_181_starRing
  P.well_defined starRingEquiv.symm h

end

end DartLean
