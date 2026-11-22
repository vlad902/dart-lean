module

public import DartLean.Slop.Rings.R_181.Properties
public import DartLean.Slop.Rings.R_181.BlockDoublingColumn
public import DartLean.Slop.RingProperties.P_34.Def
public import Mathlib.CategoryTheory.Category.Init

@[expose] public section

/-! # The prime ideals of `RING_000181 = ⟶lim T_{2^n}(ℚ)`

Every nonzero prime `P` contains the Jacobson radical `J` (the nilpotent = strictly upper
triangular part), and every prime containing `J` is maximal among primes (`R/J` is commutative and
von Neumann regular).  Since `0` is prime (`P_9_R_181`), `dim R_181 = 1`.

*`J ⊆ P` for `P ≠ 0` prime.*  `P` contains a matrix unit `E_ab` (some level `n`, `a ≤ b`).  At a
level `m ≥ n`, write `D = 2ⁿ`; an index `y` of level `m` is a "block" `⌊rk y / D⌋` and a level-`n`
index `lo y`, and the image of a level-`n` matrix `A` is `A(lo y, lo y')` on equal blocks and `0`
off them.  For `p < q` and `E = E_pq` (level `n`), every entry `(y, y')` of `E w₁ E w₂ E`
(`wᵢ ∈ R` at level `m`) has `lo y = p`, `lo y' = q` and `block y' ≥ block y + 2`: each `E` keeps the
block while `wᵢ` must strictly increase it (it is upper triangular, and `q` lies after `p`).  Such
a matrix unit `E_{y y'}` factors through the copy of `E_ab` in the block `block y + 1`, so lies in
`P`; hence `E R E R E ⊆ P`, and primeness (twice) gives `E ∈ P`.
-/

namespace DartLean

namespace R_181

open BlockDoubling

/-- Every commutator of `R_181` is nilpotent: at a common level it has zero diagonal, since the
diagonal `utDiag` is a ring hom to the commutative ring `∏ ℚ`. -/
theorem isNilpotent_commutator (x y : R_181) : IsNilpotent (x * y - y * x) := by
  obtain ⟨n, A, B, rfl, rfl⟩ := exists_common x y
  rw [← map_mul, ← map_mul, ← map_sub, isNilpotent_ι_iff]
  refine isNilpotent_of_utDiag_eq_zero ?_
  rw [map_sub, map_mul, map_mul, mul_comm, sub_self]

theorem commutator_mem_jacobson (x y : R_181) : x * y - y * x ∈ Ring.jacobson R_181 :=
  mem_jacobson_of_isNilpotent (isNilpotent_commutator x y)

end R_181

namespace R_181

open BlockDoubling R_181 Matrix

/-! ### Indices across levels -/

/-- The level-`n` part of an index of level `m ≥ n`. -/
def lo (n m : ℕ) (h : n ≤ m) : I m → I n :=
  Nat.leRecOn (motive := fun k ↦ I k → I n) h (fun {_} φ x ↦ φ x.1) id

theorem lo_self (n : ℕ) (h : n ≤ n) : lo n n h = id := Nat.leRecOn_self _

theorem lo_succ (n m : ℕ) (h1 : n ≤ m) (h2 : n ≤ m + 1) (x : I (m + 1)) :
    lo n (m + 1) h2 x = lo n m h1 x.1 := by
  rw [lo, Nat.leRecOn_succ h1]
  rfl

theorem rk_lo (n : ℕ) : ∀ (m : ℕ) (h : n ≤ m) (y : I m), rk n (lo n m h y) = rk m y % 2 ^ n := by
  intro m h
  induction m, h using Nat.le_induction with
  | base => intro y; rw [lo_self]; exact (Nat.mod_eq_of_lt (rk_lt n y)).symm
  | succ m hm ih =>
    intro y
    rw [lo_succ n m hm, ih, rk_succ]
    have : (y.2 : ℕ) * 2 ^ m = 2 ^ n * ((y.2 : ℕ) * 2 ^ (m - n)) := by
      rw [← pow_mul_pow_sub 2 hm]; ring
    rw [this, Nat.add_comm, Nat.add_mul_mod_self_left]

theorem div_succ_iff (n m : ℕ) (hm : n ≤ m) (b b' : Fin 2) (r r' : ℕ) (hr : r < 2 ^ m)
    (hr' : r' < 2 ^ m) :
    ((b : ℕ) * 2 ^ m + r) / 2 ^ n = ((b' : ℕ) * 2 ^ m + r') / 2 ^ n ↔
      b = b' ∧ r / 2 ^ n = r' / 2 ^ n := by
  have hD : 0 < 2 ^ n := by positivity
  have hm' : 2 ^ m = 2 ^ n * 2 ^ (m - n) := by rw [← pow_add]; congr 1; omega
  have e1 : ((b : ℕ) * 2 ^ m + r) / 2 ^ n = r / 2 ^ n + (b : ℕ) * 2 ^ (m - n) := by
    rw [hm', show (b : ℕ) * (2 ^ n * 2 ^ (m - n)) = 2 ^ n * ((b : ℕ) * 2 ^ (m - n)) by ring,
      Nat.add_comm, Nat.add_mul_div_left _ _ hD]
  have e2 : ((b' : ℕ) * 2 ^ m + r') / 2 ^ n = r' / 2 ^ n + (b' : ℕ) * 2 ^ (m - n) := by
    rw [hm', show (b' : ℕ) * (2 ^ n * 2 ^ (m - n)) = 2 ^ n * ((b' : ℕ) * 2 ^ (m - n)) by ring,
      Nat.add_comm, Nat.add_mul_div_left _ _ hD]
  have h1 : r / 2 ^ n < 2 ^ (m - n) := by
    rw [Nat.div_lt_iff_lt_mul hD, mul_comm, ← hm']; exact hr
  have h2 : r' / 2 ^ n < 2 ^ (m - n) := by
    rw [Nat.div_lt_iff_lt_mul hD, mul_comm, ← hm']; exact hr'
  rw [e1, e2, ← Fin.val_inj]
  generalize r / 2 ^ n = u at h1 ⊢
  generalize r' / 2 ^ n = u' at h2 ⊢
  generalize 2 ^ (m - n) = E at h1 h2 ⊢
  have hb : (b : ℕ) = 0 ∨ (b : ℕ) = 1 := by omega
  have hb' : (b' : ℕ) = 0 ∨ (b' : ℕ) = 1 := by omega
  rcases hb with hb | hb <;> rcases hb' with hb' | hb' <;> rw [hb, hb'] <;>
    simp only [zero_mul, one_mul, add_zero] <;>
    exact ⟨fun h => ⟨by first | trivial | omega, by omega⟩, fun ⟨h', h''⟩ => by omega⟩

/-- **The tower maps, entrywise**: equal blocks read the original entry, different blocks `0`. -/
theorem matHom_apply (n : ℕ) (A : Mat n) : ∀ (m : ℕ) (h : n ≤ m) (y y' : I m),
    matHom n m h A y y' =
      if rk m y / 2 ^ n = rk m y' / 2 ^ n then A (lo n m h y) (lo n m h y') else 0 := by
  intro m h
  induction m, h using Nat.le_induction with
  | base =>
    intro y y'
    rw [Nat.div_eq_of_lt (rk_lt n y), Nat.div_eq_of_lt (rk_lt n y'), ite_eq_left rfl, lo_self]
    simp
  | succ m hm ih =>
    intro y y'
    rw [matHom_succ n m hm _ A, dbl_apply, ih, lo_succ n m hm, lo_succ n m hm, rk_succ, rk_succ]
    by_cases hb : y.2 = y'.2
    · by_cases hq : rk m y.1 / 2 ^ n = rk m y'.1 / 2 ^ n
      · rw [ite_eq_left hb, ite_eq_left hq, ite_eq_left ((div_succ_iff n m hm _ _ _ _ (rk_lt m _)
          (rk_lt m _)).mpr ⟨hb, hq⟩)]
      · rw [ite_eq_left hb, ite_eq_right hq, ite_eq_right fun h => hq ((div_succ_iff n m hm _ _ _ _ (rk_lt m _)
          (rk_lt m _)).mp h).2]
    · rw [ite_eq_right hb, ite_eq_right fun h => hb ((div_succ_iff n m hm _ _ _ _ (rk_lt m _)
          (rk_lt m _)).mp h).1]

/-- The index of level `m` with rank `r`. -/
noncomputable def pos (m r : ℕ) (hr : r < 2 ^ m) : I m := (rkEquiv m).symm ⟨r, hr⟩

theorem rk_pos (m r : ℕ) (hr : r < 2 ^ m) : rk m (pos m r hr) = r := by
  have := congrArg Fin.val ((rkEquiv m).apply_symm_apply ⟨r, hr⟩)
  rwa [rkEquiv_val] at this

theorem lo_pos (n m : ℕ) (h : n ≤ m) (Q : ℕ) (a : I n) (hr : Q * 2 ^ n + rk n a < 2 ^ m) :
    lo n m h (pos m (Q * 2 ^ n + rk n a) hr) = a := by
  apply rk_injective n
  rw [rk_lo, rk_pos, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (rk_lt n a)]

theorem div_pos (n m : ℕ) (Q : ℕ) (a : I n) (hr : Q * 2 ^ n + rk n a < 2 ^ m) :
    rk m (pos m (Q * 2 ^ n + rk n a) hr) / 2 ^ n = Q := by
  rw [rk_pos, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (rk_lt n a), zero_add]

/-! ### Matrix units -/

theorem single_mem_UT {m : ℕ} {y y' : I m} (h : rk m y ≤ rk m y') :
    single y y' (1 : ℚ) ∈ UT m := by
  intro i j hij
  rw [single_apply, ite_eq_right]
  rintro ⟨rfl, rfl⟩
  omega

/-- The matrix unit `E_{y y'}` of `T_{2^m}(ℚ)`. -/
def Eu {m : ℕ} (y y' : I m) (h : rk m y ≤ rk m y') : Tri m := ⟨single y y' 1, single_mem_UT h⟩

theorem Eu_mul_Eu {m : ℕ} {y y' y'' : I m} (h1 : rk m y ≤ rk m y') (h2 : rk m y' ≤ rk m y'') :
    Eu y y' h1 * Eu y' y'' h2 = Eu y y'' (h1.trans h2) := by
  apply Subtype.ext
  change single y y' (1 : ℚ) * single y' y'' 1 = single y y'' 1
  rw [single_mul_single_same, mul_one]

theorem mul_apply_ne_zero {m : ℕ} {A B : Mat m} {i k : I m} (h : (A * B) i k ≠ 0) :
    ∃ j, A i j ≠ 0 ∧ B j k ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨j, left_ne_zero_of_mul hj, right_ne_zero_of_mul hj⟩

theorem ι_triHom_val (n m : ℕ) (h : n ≤ m) (X : Tri n) (Y : Tri m)
    (hY : (Y : Mat m) = matHom n m h (X : Mat n)) : ι m Y = ι n X := by
  rw [← ι_triHom n m h X]
  congr 1
  exact Subtype.ext (hY.trans (triHom_val n X m h).symm)

variable {P : TwoSidedIdeal R_181}

/-- **Copies of a matrix unit.**  If `E_ab ∈ P` (level `n`), so is its copy in block `Q` at any
level `m ≥ n`. -/
theorem copy_mem (n m : ℕ) (h : n ≤ m) {a b : I n} (hab : rk n a ≤ rk n b)
    (hP : ι n (Eu a b hab) ∈ P) (Q : ℕ) (hQ : (Q + 1) * 2 ^ n ≤ 2 ^ m) :
    ι m (Eu (pos m (Q * 2 ^ n + rk n a) (by have := rk_lt n a; rw [add_mul, one_mul] at hQ; linarith))
      (pos m (Q * 2 ^ n + rk n b) (by have := rk_lt n b; rw [add_mul, one_mul] at hQ; linarith))
      (by rw [rk_pos, rk_pos]; omega)) ∈ P := by
  set c := pos m (Q * 2 ^ n + rk n a) (by have := rk_lt n a; rw [add_mul, one_mul] at hQ; linarith)
  set d := pos m (Q * 2 ^ n + rk n b) (by have := rk_lt n b; rw [add_mul, one_mul] at hQ; linarith)
  have hcd : rk m c ≤ rk m d := by rw [rk_pos, rk_pos]; omega
  have key : Eu c d hcd = Eu c c le_rfl * triHom n m h (Eu a b hab) * Eu d d le_rfl := by
    apply Subtype.ext
    change single c d (1 : ℚ) = single c c 1 * ((triHom n m h (Eu a b hab) : Tri m) : Mat m) *
      single d d 1
    rw [triHom_val, single_mul_mul_single, matHom_apply, div_pos, div_pos, ite_eq_left rfl, lo_pos,
      lo_pos]
    simp [Eu]
  rw [key, map_mul, map_mul, ι_triHom]
  exact P.mul_mem_right _ _ (P.mul_mem_left _ _ hP)

/-! ### Nonzero primes contain the radical -/

/-- A nonzero two-sided ideal contains a matrix unit. -/
theorem exists_Eu_mem (hP : P ≠ ⊥) :
    ∃ (n : ℕ) (a b : I n) (hab : rk n a ≤ rk n b), ι n (Eu a b hab) ∈ P := by
  obtain ⟨z, hzP, hz0⟩ : ∃ z ∈ P, z ≠ 0 := by
    by_contra! h
    exact hP (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot _).mpr (h x hx))
  obtain ⟨n, Z, rfl⟩ := exists_ι z
  obtain ⟨a, b, hab0⟩ := exists_entry_ne_zero hz0
  have hab : rk n a ≤ rk n b := by
    by_contra hc
    exact hab0 (Z.property a b (by omega))
  refine ⟨n, a, b, hab, ?_⟩
  have key : Eu a b hab =
      algebraMap ℚ (Tri n) ((Z : Mat n) a b)⁻¹ * (Eu a a le_rfl * Z * Eu b b le_rfl) := by
    apply Subtype.ext
    change single a b (1 : ℚ) = algebraMap ℚ (Mat n) ((Z : Mat n) a b)⁻¹ *
      (single a a 1 * (Z : Mat n) * single b b 1)
    rw [single_mul_mul_single, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_single, one_mul, mul_one, smul_eq_mul, inv_mul_cancel₀ hab0]
  rw [key, map_mul, map_mul, map_mul]
  exact P.mul_mem_left _ _ (P.mul_mem_right _ _ (P.mul_mem_left _ _ hzP))

/-- A matrix all of whose nonzero entries are at matrix units lying in `P` maps into `P`. -/
theorem mem_of_entries {m : ℕ} (M : Tri m)
    (hM : ∀ y y' (h : rk m y ≤ rk m y'), (M : Mat m) y y' ≠ 0 → ι m (Eu y y' h) ∈ P) :
    ι m M ∈ P := by
  classical
  have hterm : ∀ y y', ((M : Mat m) y y' • single y y' (1 : ℚ)) ∈ UT m := fun y y' => by
    by_cases h0 : (M : Mat m) y y' = 0
    · rw [h0, zero_smul]; exact (UT m).zero_mem
    · have hle : rk m y ≤ rk m y' := by
        by_contra hc; exact h0 (M.property y y' (by omega))
      exact (UT m).smul_mem (single_mem_UT hle) _
  have hsum : M = ∑ y, ∑ y', (⟨_, hterm y y'⟩ : Tri m) := by
    apply Subtype.ext
    simp_rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [matrix_eq_sum_single (M : Mat m)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [smul_single, smul_eq_mul, mul_one]
  rw [hsum, map_sum]
  refine sum_mem fun y _ => ?_
  rw [map_sum]
  refine sum_mem fun y' _ => ?_
  by_cases h0 : (M : Mat m) y y' = 0
  · have : (⟨_, hterm y y'⟩ : Tri m) = 0 := Subtype.ext (by simp [h0])
    rw [this, map_zero]; exact P.zero_mem
  · have hle : rk m y ≤ rk m y' := by
      by_contra hc; exact h0 (M.property y y' (by omega))
    have : (⟨_, hterm y y'⟩ : Tri m) = algebraMap ℚ (Tri m) ((M : Mat m) y y') * Eu y y' hle :=
      Subtype.ext (by
        change (M : Mat m) y y' • single y y' (1 : ℚ) =
          algebraMap ℚ (Mat m) ((M : Mat m) y y') * single y y' 1
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul])
    rw [this, map_mul]
    exact P.mul_mem_left _ _ (hM y y' hle h0)

theorem entry_G {n m : ℕ} (h : n ≤ m) {p q : I n} {y z : I m}
    (hne : matHom n m h (single p q (1 : ℚ)) y z ≠ 0) :
    rk m y / 2 ^ n = rk m z / 2 ^ n ∧ lo n m h y = p ∧ lo n m h z = q := by
  rw [matHom_apply] at hne
  split_ifs at hne with hc
  · rw [single_apply] at hne
    split_ifs at hne with h2
    · exact ⟨hc, h2.1.symm, h2.2.symm⟩
    · exact absurd rfl hne
  · exact absurd rfl hne

theorem block_lt {n m : ℕ} (h : n ≤ m) {p q : I n} (hpq : rk n p < rk n q) {z z' : I m}
    (hz : lo n m h z = q) (hz' : lo n m h z' = p) (hle : rk m z ≤ rk m z') :
    rk m z / 2 ^ n < rk m z' / 2 ^ n := by
  have e1 := Nat.div_add_mod (rk m z) (2 ^ n)
  have e2 := Nat.div_add_mod (rk m z') (2 ^ n)
  rw [← rk_lo n m h z, hz] at e1
  rw [← rk_lo n m h z', hz'] at e2
  by_contra hc
  have : 2 ^ n * (rk m z' / 2 ^ n) ≤ 2 ^ n * (rk m z / 2 ^ n) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem ut_le {m : ℕ} (W : Tri m) {z z' : I m} (h : (W : Mat m) z z' ≠ 0) : rk m z ≤ rk m z' := by
  by_contra hc
  exact h (W.property z z' (by omega))

/-- **The key step**: with `E_ab ∈ P`, `E_pq R E_pq R E_pq ⊆ P` for `p < q` (same level). -/
theorem triple_mem {n : ℕ} {a b p q : I n} (hab : rk n a ≤ rk n b) (hP : ι n (Eu a b hab) ∈ P)
    (hpq : rk n p < rk n q) (r₁ r₂ : R_181) :
    ι n (Eu p q hpq.le) * r₁ * ι n (Eu p q hpq.le) * r₂ * ι n (Eu p q hpq.le) ∈ P := by
  obtain ⟨k, W₁, W₂, rfl, rfl⟩ := exists_common r₁ r₂
  set m := max n k
  have hn : n ≤ m := le_max_left _ _
  have hk : k ≤ m := le_max_right _ _
  rw [← ι_triHom n m hn, ← ι_triHom k m hk W₁, ← ι_triHom k m hk W₂, ← map_mul, ← map_mul,
    ← map_mul, ← map_mul]
  refine mem_of_entries _ fun y y' hyy' hne => ?_
  set G := matHom n m hn (single p q (1 : ℚ))
  have hG : ((triHom n m hn (Eu p q hpq.le) : Tri m) : Mat m) = G := triHom_val n _ m hn
  have hM : ((triHom n m hn (Eu p q hpq.le) * triHom k m hk W₁ * triHom n m hn (Eu p q hpq.le) *
      triHom k m hk W₂ * triHom n m hn (Eu p q hpq.le) : Tri m) : Mat m) =
      G * (triHom k m hk W₁ : Mat m) * G * (triHom k m hk W₂ : Mat m) * G := by
    simp only [Subalgebra.coe_mul, hG]
  rw [hM] at hne
  obtain ⟨z₄, hA, hG₄⟩ := mul_apply_ne_zero hne
  obtain ⟨z₃, hB, hW₂⟩ := mul_apply_ne_zero hA
  obtain ⟨z₂, hC, hG₂⟩ := mul_apply_ne_zero hB
  obtain ⟨z₁, hG₁, hW₁⟩ := mul_apply_ne_zero hC
  obtain ⟨e1, ly, lz1⟩ := entry_G hn hG₁
  obtain ⟨e2, lz2, lz3⟩ := entry_G hn hG₂
  obtain ⟨e3, lz4, ly'⟩ := entry_G hn hG₄
  have s1 := block_lt hn hpq lz1 lz2 (ut_le _ hW₁)
  have s2 := block_lt hn hpq lz3 lz4 (ut_le _ hW₂)
  -- factor through the copy of `E_ab` in block `B + 1`
  set B := rk m y / 2 ^ n
  have hB2 : B + 2 ≤ rk m y' / 2 ^ n := by omega
  have hy' : (rk m y' / 2 ^ n) * 2 ^ n ≤ rk m y' := Nat.div_mul_le_self _ _
  have hylt : rk m y' < 2 ^ m := rk_lt m y'
  have hQ : (B + 1 + 1) * 2 ^ n ≤ 2 ^ m :=
    calc (B + 1 + 1) * 2 ^ n ≤ (rk m y' / 2 ^ n) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
      _ ≤ rk m y' := hy'
      _ ≤ 2 ^ m := hylt.le
  have hcp := copy_mem n m hn hab hP (B + 1) hQ
  set c := pos m ((B + 1) * 2 ^ n + rk n a) (by have := rk_lt n a; rw [add_mul, one_mul] at hQ; linarith)
  set d := pos m ((B + 1) * 2 ^ n + rk n b) (by have := rk_lt n b; rw [add_mul, one_mul] at hQ; linarith)
  have hyc : rk m y ≤ rk m c := by
    rw [rk_pos]
    have e := Nat.div_add_mod (rk m y) (2 ^ n)
    have := Nat.mod_lt (rk m y) (show 0 < 2 ^ n by positivity)
    have eB : B = rk m y / 2 ^ n := rfl
    rw [← eB] at e
    linarith
  have hdy : rk m d ≤ rk m y' := by
    rw [rk_pos]
    have := rk_lt n b
    have := Nat.mul_le_mul_right (2 ^ n) hB2
    linarith
  have hcd : rk m c ≤ rk m d := by rw [rk_pos, rk_pos]; omega
  have hfac : Eu y y' hyy' = Eu y c hyc * Eu c d hcd * Eu d y' hdy := by
    rw [Eu_mul_Eu, Eu_mul_Eu]
  rw [hfac, map_mul, map_mul]
  exact P.mul_mem_right _ _ (P.mul_mem_left _ _ hcp)

theorem Eu_mem_of_lt (hprime : IsPrimeIdeal P) {n : ℕ} {a b p q : I n} (hab : rk n a ≤ rk n b)
    (hP : ι n (Eu a b hab) ∈ P) (hpq : rk n p < rk n q) : ι n (Eu p q hpq.le) ∈ P := by
  set e := ι n (Eu p q hpq.le)
  by_contra he
  have h1 : ∀ r₁ : R_181, e * r₁ * e ∈ P := fun r₁ => by
    rcases hprime.2 e (e * r₁ * e) (fun r₂ => by
      have := triple_mem hab hP hpq r₂ r₁
      simpa only [mul_assoc] using this) with h | h
    · exact absurd h he
    · exact h
  rcases hprime.2 e e h1 with h | h <;> exact he h

/-- **Every nonzero prime contains every nilpotent element.** -/
theorem nilpotent_mem (hprime : IsPrimeIdeal P) (hP : P ≠ ⊥) {x : R_181} (hx : IsNilpotent x) :
    x ∈ P := by
  obtain ⟨n₀, a₀, b₀, hab₀, hP₀⟩ := exists_Eu_mem hP
  obtain ⟨k, X, rfl⟩ := exists_ι x
  set n := max n₀ k
  have h0 : n₀ ≤ n := le_max_left _ _
  have hk : k ≤ n := le_max_right _ _
  have hQ : (0 + 1) * 2 ^ n₀ ≤ 2 ^ n := by rw [zero_add, one_mul]; exact Nat.pow_le_pow_right two_pos h0
  have hcp := copy_mem n₀ n h0 hab₀ hP₀ 0 hQ
  rw [← ι_triHom k n hk X]
  have hXn : IsNilpotent (triHom k n hk X) :=
    (isNilpotent_ι_iff n _).mp (by rw [ι_triHom]; exact hx)
  refine mem_of_entries _ fun y y' hyy' hne => ?_
  have hlt : rk n y < rk n y' := by
    rcases lt_or_eq_of_le hyy' with h | h
    · exact h
    · have hyy : y = y' := rk_injective n h
      subst hyy
      exact absurd (congrFun (utDiag_eq_zero_of_isNilpotent hXn) y) hne
  exact Eu_mem_of_lt hprime _ hcp hlt

/-! ### Primes containing the radical are maximal among primes -/

theorem eq_of_le (hP : IsPrimeIdeal P) (hb : P ≠ ⊥) {Q : TwoSidedIdeal R_181} (hQ : Q ≠ ⊤)
    (hPQ : P ≤ Q) : Q ≤ P := by
  have hJ : ∀ x ∈ Ring.jacobson R_181, x ∈ P := fun x hx =>
    nilpotent_mem hP hb ((mem_jacobson_iff_isNilpotent x).mp hx)
  intro a haQ
  by_contra haP
  obtain ⟨n, A, rfl⟩ := exists_ι a
  -- `b` = the diagonal "inverse" of `A`
  let bd : Mat n := Matrix.diagonal fun i => ((A : Mat n) i i)⁻¹
  have hbd : bd ∈ UT n := by
    intro i j hij
    exact Matrix.diagonal_apply_ne _ fun h => by rw [h] at hij; exact lt_irrefl _ hij
  set b : R_181 := ι n ⟨bd, hbd⟩
  have hreg : ι n A - ι n A * b * ι n A ∈ P := by
    refine hJ _ ((mem_jacobson_iff_isNilpotent _).mpr ?_)
    rw [← map_mul, ← map_mul, ← map_sub, isNilpotent_ι_iff, isNilpotent_tri_iff, map_sub,
      map_mul, map_mul]
    funext i
    rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, utDiag_apply, utDiag_apply, Pi.zero_apply]
    change (A : Mat n) i i - (A : Mat n) i i * bd i i * (A : Mat n) i i = 0
    simp only [bd, Matrix.diagonal_apply_eq]
    by_cases h0 : (A : Mat n) i i = 0
    · simp [h0]
    · field_simp; ring
  have hkey : ∀ r : R_181, (1 - ι n A * b) * r * ι n A ∈ P := fun r => by
    have e : (1 - ι n A * b) * r * ι n A =
        r * (ι n A - ι n A * b * ι n A) + (r * (ι n A * b) - ι n A * b * r) * ι n A := by
      noncomm_ring
    rw [e]
    refine P.add_mem (P.mul_mem_left _ _ hreg) (hJ _ ?_)
    exact (Ring.jacobson R_181).mul_mem_right _ (commutator_mem_jacobson r (ι n A * b))
  rcases hP.2 _ _ hkey with h | h
  · apply hQ
    refine TwoSidedIdeal.eq_top _ ?_
    have h1 : (1 - ι n A * b) ∈ Q := hPQ h
    have h2 : ι n A * b ∈ Q := Q.mul_mem_right _ _ haQ
    simpa using Q.add_mem h1 h2
  · exact haP h

end R_181

end DartLean
