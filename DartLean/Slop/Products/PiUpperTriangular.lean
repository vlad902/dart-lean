module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Length
public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.RingProperties.P_72.Meta
public import DartLean.Slop.RingProperties.P_81.Meta
public import DartLean.Slop.RingTheorems.T_158
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Injectivity.PInjective

@[expose] public section

universe u

namespace DartLean

/-! # Upper triangular matrices of unbounded size: the `∏ UT_n` witness family

Shared infrastructure for the `MP_5`/`MP_6` (finite / arbitrary products) column
(equational-identity family).  Used by `P_33` (NI), `P_34` (2-primal) and `P_51`
(polynomial identity).

The three refutations here all need the *same* phenomenon: a family of rings each of which
is "nilpotent-controlled" — nilpotents form a nilpotent ideal, so the ring is NI, 2-primal, and PI
— but whose **nilpotency index / PI degree grows with the index**, so that nothing survives in the
product.  `UT n = ` upper triangular `n × n` matrices over `𝔽₂` is the cheapest such family, and
the reason the `PiNilpotencyIndex` family `ℤ/2^{i+1}` cannot be reused: those factors are
*commutative*, and a product of commutative NI rings is NI (`(a+b)^(p+q) = 0` by the binomial
theorem), so a commutative family can never refute `MP_6` for any of `P_33`, `P_34`, `P_51`.

Everything here is organized around one predicate and one computation.

* **`Band k M`** — every entry of `M` on or below the `k`-th superdiagonal vanishes.  `Band 0` is
  "upper triangular" (the carrier of the subring `UT`), `Band 1` is "strictly upper triangular".
  The one structural fact is `Band.mul : Band a M → Band b N → Band (a + b) (M * N)`, whence
  `Band 1 M → M ^ n = 0` in size `n` (`pow_eq_zero_of_band_one`): *strictly upper triangular
  matrices are nilpotent, with index at most the size*.  This is what makes each factor tame.
* **`sub d w j`** — the substitution matrices attached to a "path word" `w : ℕ → Fin N` of length
  `d`: `sub d w j` is the sum of the matrix units `e_{t,t+1}` over the positions `t < d` carrying
  the letter `j`.  The single computation `prod_map_sub_apply` evaluates an arbitrary *product*
  `∏ (sub d w) u_t` along a word `u`, and says it is the matrix unit `e_{i, i+|u|}` summed over the
  starting positions `i` at which `u` occurs in `w` as a factor.  This one lemma delivers
  everything needed:
  - taking `w` constant recovers the shift matrix and its powers, so `shift d ^ d ≠ 0`
    (`shift_pow_ne_zero`) — the unbounded nilpotency index;
  - taking `w` *alternating* splits the shift as `a + b` with `a ^ 2 = b ^ 2 = 0`
    (`altEven`, `altOdd`) — square-zero elements whose sum has index `d`, which is exactly the
    failure of `NI` in the product;
  - taking `w` to be an arbitrary word makes the `(0, d)` entry of the evaluation read off the
    coefficient of `w`, which is how a candidate polynomial identity is defeated in `P_51`.

The `diagHom` (extract the diagonal) is the second ingredient: it is a ring homomorphism onto the
*commutative* ring `Fin n → K` whose kernel is `Band 1`, so nilpotency in `UT n` is exactly
"diagonal `0`" (`isNilpotent_iff_diagHom_eq_zero`), and `UT n` modulo a nilpotent ideal is
commutative.
-/

namespace UpperTri

variable {K : Type*} [CommRing K] {m : ℕ}

/-! ## The band filtration -/

/-- `Band k M`: every entry of `M` strictly below the `k`-th superdiagonal vanishes, i.e.
`M i j = 0` whenever `j < i + k`.  `Band 0` is upper triangularity and `Band 1` is strict upper
triangularity. -/
def Band (k : ℕ) (M : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ i j : Fin m, (j : ℕ) < (i : ℕ) + k → M i j = 0

theorem Band.mono {k l : ℕ} {M : Matrix (Fin m) (Fin m) K} (h : Band l M) (hkl : k ≤ l) :
    Band k M := fun i j hij => h i j (by omega)

theorem band_zero (k : ℕ) : Band k (0 : Matrix (Fin m) (Fin m) K) := fun _ _ _ => rfl

theorem band_one : Band 0 (1 : Matrix (Fin m) (Fin m) K) := by
  intro i j hij
  exact Matrix.one_apply_ne fun h => by
    have : (i : ℕ) = (j : ℕ) := congrArg Fin.val h
    omega

theorem Band.add {k : ℕ} {M N : Matrix (Fin m) (Fin m) K} (hM : Band k M) (hN : Band k N) :
    Band k (M + N) := fun i j hij => by simp [hM i j hij, hN i j hij]

theorem Band.neg {k : ℕ} {M : Matrix (Fin m) (Fin m) K} (hM : Band k M) : Band k (-M) :=
  fun i j hij => by simp [hM i j hij]

theorem Band.sub {k : ℕ} {M N : Matrix (Fin m) (Fin m) K} (hM : Band k M) (hN : Band k N) :
    Band k (M - N) := fun i j hij => by simp [hM i j hij, hN i j hij]

/-- **Bands multiply.**  In the product `(M * N) i j = ∑ l, M i l * N l j`, a summand can only
survive if `l ≥ i + a` (else `M i l = 0`) and `j ≥ l + b` (else `N l j = 0`), which forces
`j ≥ i + a + b`. -/
theorem Band.mul {a b : ℕ} {M N : Matrix (Fin m) (Fin m) K} (hM : Band a M) (hN : Band b N) :
    Band (a + b) (M * N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h : (l : ℕ) < (i : ℕ) + a
  · rw [hM i l h, zero_mul]
  · rw [hN l j (by omega), mul_zero]

/-- A matrix in `Band m` of size `m` is zero: the constraint `j < i + m` is vacuous. -/
theorem eq_zero_of_band_self {M : Matrix (Fin m) (Fin m) K} (h : Band m M) : M = 0 := by
  ext i j
  exact h i j (by omega)

theorem Band.pow {M : Matrix (Fin m) (Fin m) K} (h : Band 1 M) : ∀ k : ℕ, Band k (M ^ k)
  | 0 => by simpa using band_one
  | k + 1 => by
      rw [pow_succ]
      simpa [Nat.add_comm] using (Band.pow h k).mul h

/-- **Strictly upper triangular matrices are nilpotent**, with index at most the size. -/
theorem pow_eq_zero_of_band_one {M : Matrix (Fin m) (Fin m) K} (h : Band 1 M) : M ^ m = 0 :=
  eq_zero_of_band_self (h.pow m)

/-! ## The ring `UT m K` of upper triangular matrices -/

/-- The subring of upper triangular `m × m` matrices over `K`. -/
def UT (m : ℕ) (K : Type*) [CommRing K] : Subring (Matrix (Fin m) (Fin m) K) where
  carrier := {M | Band 0 M}
  zero_mem' := band_zero 0
  one_mem' := band_one
  add_mem' hM hN := Band.add hM hN
  neg_mem' hM := Band.neg hM
  mul_mem' hM hN := by simpa using Band.mul hM hN

theorem mem_UT_iff {M : Matrix (Fin m) (Fin m) K} : M ∈ UT m K ↔ Band 0 M := Iff.rfl

/-- The diagonal of an upper triangular matrix, as a ring homomorphism to the **commutative**
ring `Fin m → K`.  Multiplicativity is the observation that in `(M * N) i i = ∑ l, M i l * N l i`
only `l = i` can survive: `l < i` kills `M i l` and `l > i` kills `N l i`. -/
def diagHom (m : ℕ) (K : Type*) [CommRing K] : UT m K →+* (Fin m → K) where
  toFun M i := M.val i i
  map_one' := funext fun i => Matrix.one_apply_eq i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' M N := by
    funext i
    change (M.val * N.val) i i = M.val i i * N.val i i
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single i (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ i) h)
    rcases lt_or_gt_of_ne (fun h : (l : ℕ) = (i : ℕ) => hl (Fin.ext h)) with h | h
    · rw [M.property i l (by omega), zero_mul]
    · rw [N.property l i (by omega), mul_zero]

theorem diagHom_apply (M : UT m K) (i : Fin m) : diagHom m K M i = M.val i i := rfl

/-- The kernel of `diagHom` is exactly the strictly upper triangular part. -/
theorem diagHom_eq_zero_iff {M : UT m K} : diagHom m K M = 0 ↔ Band 1 M.val := by
  constructor
  · intro h i j hij
    rcases Nat.lt_or_ge (j : ℕ) (i : ℕ) with hlt | hge
    · exact M.property i j hlt
    · have hij' : i = j := Fin.ext (by omega)
      subst hij'
      exact congrFun h i
  · intro h
    funext i
    exact h i i (by omega)

/-- **Nilpotency in `UT m K` is exactly vanishing of the diagonal** (for reduced `K`): one
direction is that `diagHom` lands in a reduced ring, the other is that strictly upper triangular
matrices are nilpotent. -/
theorem isNilpotent_iff_diagHom_eq_zero [IsReduced K] {M : UT m K} :
    IsNilpotent M ↔ diagHom m K M = 0 := by
  constructor
  · intro h
    exact IsReduced.eq_zero _ (h.map (diagHom m K))
  · intro h
    refine ⟨m, Subtype.ext ?_⟩
    change M.val ^ m = 0
    exact pow_eq_zero_of_band_one (diagHom_eq_zero_iff.mp h)

/-- Consequence of `isNilpotent_iff_diagHom_eq_zero`: **`UT m K` is an NI ring** — its nilpotent
elements are the kernel of a ring homomorphism, hence a two-sided ideal.  Stated as the three
closure conditions, matching `P_33`'s predicate. -/
theorem isNilpotent_add_UT [IsReduced K] {M N : UT m K} (hM : IsNilpotent M)
    (hN : IsNilpotent N) : IsNilpotent (M + N) := by
  rw [isNilpotent_iff_diagHom_eq_zero] at hM hN ⊢
  rw [map_add, hM, hN, add_zero]

theorem isNilpotent_mul_left_UT [IsReduced K] {M : UT m K} (R : UT m K)
    (hM : IsNilpotent M) : IsNilpotent (R * M) := by
  rw [isNilpotent_iff_diagHom_eq_zero] at hM ⊢
  rw [map_mul, hM, mul_zero]

theorem isNilpotent_mul_right_UT [IsReduced K] {M : UT m K} (R : UT m K)
    (hM : IsNilpotent M) : IsNilpotent (M * R) := by
  rw [isNilpotent_iff_diagHom_eq_zero] at hM ⊢
  rw [map_mul, hM, zero_mul]

/-- Any "commutator-like" difference `a * r * b - r * a * b` is strictly upper triangular, because
`UT m K` becomes commutative after applying `diagHom`. -/
theorem band_one_sub_comm (a r b : UT m K) :
    Band 1 (a * r * b - r * a * b : UT m K).val := by
  rw [← diagHom_eq_zero_iff]
  rw [map_sub, map_mul, map_mul, map_mul, map_mul]
  ring

/-- The commutator of two upper triangular matrices is strictly upper triangular. -/
theorem band_one_commutator (a b : UT m K) : Band 1 (a * b - b * a : UT m K).val := by
  rw [← diagHom_eq_zero_iff, map_sub, map_mul, map_mul]
  ring

/-! ## Path words and their substitution matrices -/

variable {N : ℕ}

/-- The substitution matrix attached to the letter `j` of the "path word" `w` of length `d`:
the sum of the matrix units `e_{t, t+1}` over the positions `t < d` where `w` carries `j`.
All of these are strictly upper triangular. -/
def sub (d : ℕ) (w : ℕ → Option (Fin N)) (j : Fin N) (K : Type*) [CommRing K] :
    Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun i i' =>
    if (i' : ℕ) = (i : ℕ) + 1 ∧ (i : ℕ) < d ∧ w (i : ℕ) = some j then 1 else 0

theorem sub_apply (d : ℕ) (w : ℕ → Option (Fin N)) (j : Fin N) (i i' : Fin (d + 1)) :
    sub d w j K i i'
      = if (i' : ℕ) = (i : ℕ) + 1 ∧ (i : ℕ) < d ∧ w (i : ℕ) = some j then 1 else 0 :=
  rfl

theorem band_one_sub (d : ℕ) (w : ℕ → Option (Fin N)) (j : Fin N) : Band 1 (sub d w j K) := by
  intro i i' hii'
  rw [sub_apply]
  exact ite_eq_right fun h => by omega

theorem sub_mem_UT (d : ℕ) (w : ℕ → Option (Fin N)) (j : Fin N) : sub d w j K ∈ UT (d + 1) K :=
  (band_one_sub d w j).mono (Nat.zero_le 1)


/-- `Matches w i u`: the word `u` occurs in `w` as the factor starting at position `i`.  Phrased as
an equality of lists (rather than a `∀`) so that it is decidable, which is what lets it appear
inside the `if` of `prod_map_sub_apply`. -/
def Matches (w : ℕ → Option (Fin N)) (i : ℕ) (u : List (Fin N)) : Prop :=
  (List.range u.length).map (fun t => w (i + t)) = u.map some

instance (w : ℕ → Option (Fin N)) (i : ℕ) (u : List (Fin N)) : Decidable (Matches w i u) :=
  inferInstanceAs (Decidable (_ = _))

theorem matches_nil (w : ℕ → Option (Fin N)) (i : ℕ) : Matches w i [] := rfl

theorem matches_cons_iff {w : ℕ → Option (Fin N)} {i : ℕ} {a : Fin N} {u : List (Fin N)} :
    Matches w i (a :: u) ↔ w i = some a ∧ Matches w (i + 1) u := by
  unfold Matches
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons,
    List.cons.injEq]
  refine and_congr (by simp) (Iff.of_eq (congrArg (· = u.map some) ?_))
  refine List.map_congr_left fun t _ => ?_
  simp [Nat.add_comm, Nat.add_left_comm]

/-- **The path computation.**  A product of substitution matrices along a word `u` is the sum of
the matrix units `e_{i, i + |u|}` over the starting positions `i` at which `u` occurs in `w` as a
factor.  Everything needed here is a specialization of this one lemma. -/
theorem prod_map_sub_apply (d : ℕ) (w : ℕ → Option (Fin N)) :
    ∀ (u : List (Fin N)) (i i' : Fin (d + 1)),
      ((u.map fun j => sub d w j K).prod) i i'
        = if (i' : ℕ) = (i : ℕ) + u.length ∧ (i : ℕ) + u.length ≤ d ∧ Matches w (i : ℕ) u then 1
          else 0 := by
  intro u
  induction u with
  | nil =>
      intro i i'
      simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.add_zero]
      by_cases h : i = i'
      · subst h
        rw [Matrix.one_apply_eq, ite_eq_left ⟨rfl, by omega, matches_nil w _⟩]
      · rw [Matrix.one_apply_ne h, ite_eq_right ?_]
        rintro ⟨h1, -, -⟩
        exact h (Fin.ext h1.symm)
  | cons a u ih =>
      intro i i'
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
      by_cases hid : (i : ℕ) < d
      · -- the only intermediate index that can survive is `i + 1`
        have hlt : (i : ℕ) + 1 < d + 1 := by omega
        rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hlt⟩ : Fin (d + 1)) ?_ ?_]
        · rw [ih ⟨(i : ℕ) + 1, hlt⟩ i', sub_apply]
          by_cases hw : w (i : ℕ) = a
          · rw [ite_eq_left ⟨rfl, hid, hw⟩, one_mul]
            have hiff : ((i' : ℕ) = ((i : ℕ) + 1) + u.length ∧
                  ((i : ℕ) + 1) + u.length ≤ d ∧ Matches w ((i : ℕ) + 1) u) ↔
                ((i' : ℕ) = (i : ℕ) + (a :: u).length ∧
                  (i : ℕ) + (a :: u).length ≤ d ∧ Matches w (i : ℕ) (a :: u)) := by
              simp only [List.length_cons, matches_cons_iff]
              constructor
              · rintro ⟨h1, h2, h3⟩
                exact ⟨by omega, by omega, hw, h3⟩
              · rintro ⟨h1, h2, -, h4⟩
                exact ⟨by omega, by omega, h4⟩
            simp only [hiff]
          · rw [ite_eq_right (by tauto), zero_mul, ite_eq_right ?_]
            rintro ⟨-, -, h3⟩
            exact hw (matches_cons_iff.mp h3).1
        · intro l _ hl
          rw [sub_apply, ite_eq_right ?_, zero_mul]
          rintro ⟨h1, -, -⟩
          exact hl (Fin.ext h1)
        · intro h
          exact absurd (Finset.mem_univ _) h
      · -- `i` is the final index, so every substitution matrix already kills it
        rw [Finset.sum_eq_zero ?_, ite_eq_right ?_]
        · rintro ⟨-, h2, -⟩
          rw [List.length_cons] at h2
          omega
        · intro l _
          rw [sub_apply, ite_eq_right ?_, zero_mul]
          rintro ⟨-, h, -⟩
          omega

/-! ## The witness family -/

/-- The shift matrix `∑ e_{t,t+1}` of size `d + 1`, realized as the substitution matrix of the
constant word over a one-letter alphabet. -/
abbrev shift (d : ℕ) (K : Type*) [CommRing K] : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  sub d (fun _ => some (0 : Fin 1)) 0 K

theorem shift_pow_apply (d k : ℕ) (i i' : Fin (d + 1)) :
    ((shift d K) ^ k) i i'
      = if (i' : ℕ) = (i : ℕ) + k ∧ (i : ℕ) + k ≤ d then 1 else 0 := by
  have hrep : ((List.replicate k (0 : Fin 1)).map
      fun j => sub d (fun _ => some (0 : Fin 1)) j K).prod = (shift d K) ^ k := by
    rw [List.map_replicate, List.prod_replicate]
  have hmatch : ∀ i : ℕ,
      Matches (fun _ => some (0 : Fin 1)) i (List.replicate k (0 : Fin 1)) := by
    intro i
    unfold Matches
    refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp
  rw [← hrep, prod_map_sub_apply d (fun _ => some (0 : Fin 1))]
  simp only [List.length_replicate, hmatch, and_true]

/-- **The shift matrix of size `d + 1` has nilpotency index exactly `d + 1`.**  This is the
unbounded quantity that no infinite product can keep under control. -/
theorem shift_pow_ne_zero (d : ℕ) (K : Type*) [CommRing K] [Nontrivial K] :
    (shift d K) ^ d ≠ 0 := by
  intro h
  have h0 : ((shift d K) ^ d) (0 : Fin (d + 1)) ⟨d, by omega⟩ = 0 := by rw [h]; rfl
  rw [shift_pow_apply, ite_eq_left ⟨by simp, by simp⟩] at h0
  exact one_ne_zero h0

/-- The alternating word `0, 1, 0, 1, …` over the two-letter alphabet. -/
def altWord : ℕ → Option (Fin 2) := fun t => some (if t % 2 = 0 then 0 else 1)

theorem altWord_ne_succ (t : ℕ) : altWord t ≠ altWord (t + 1) := by
  unfold altWord
  rcases Nat.even_or_odd t with h | h
  · have h1 : t % 2 = 0 := Nat.even_iff.mp h
    have h2 : (t + 1) % 2 = 1 := by omega
    simp [h1, h2]
  · have h1 : t % 2 = 1 := Nat.odd_iff.mp h
    have h2 : (t + 1) % 2 = 0 := by omega
    simp only [h1, h2]
    decide

theorem altWord_eq_zero_or_one (t : ℕ) : altWord t = some 0 ∨ altWord t = some 1 := by
  unfold altWord
  by_cases h : t % 2 = 0 <;> simp [h]

/-- The even and odd halves of the shift matrix. -/
abbrev altEven (d : ℕ) (K : Type*) [CommRing K] : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  sub d altWord 0 K

abbrev altOdd (d : ℕ) (K : Type*) [CommRing K] : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  sub d altWord 1 K

/-- **The two halves add up to the shift**: every position of the alternating word carries exactly
one of the two letters. -/
theorem altEven_add_altOdd (d : ℕ) (K : Type*) [CommRing K] :
    altEven d K + altOdd d K = shift d K := by
  ext i i'
  simp only [Matrix.add_apply, sub_apply]
  by_cases h : (i' : ℕ) = (i : ℕ) + 1 ∧ (i : ℕ) < d
  · rcases altWord_eq_zero_or_one (i : ℕ) with h0 | h1
    · rw [ite_eq_left ⟨h.1, h.2, h0⟩, ite_eq_right (fun hc => by simp [h0] at hc),
        ite_eq_left ⟨h.1, h.2, trivial⟩, add_zero]
    · rw [ite_eq_right (fun hc => by simp [h1] at hc), ite_eq_left ⟨h.1, h.2, h1⟩,
        ite_eq_left ⟨h.1, h.2, trivial⟩, zero_add]
  · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto), add_zero]

/-- **Each half squares to zero**: a length-two factor of the alternating word would need two
equal consecutive letters. -/
theorem sq_eq_zero_of_alt (d : ℕ) (K : Type*) [CommRing K] (j : Fin 2) :
    (sub d altWord j K) ^ 2 = 0 := by
  have hrep : ((List.replicate 2 j).map fun j => sub d altWord j K).prod
      = (sub d altWord j K) ^ 2 := by
    rw [List.map_replicate, List.prod_replicate]
  ext i i'
  rw [← hrep, prod_map_sub_apply d altWord, ite_eq_right ?_]
  · rfl
  rintro ⟨-, -, h3⟩
  have h0 : altWord (i : ℕ) = some j ∧ altWord ((i : ℕ) + 1) = some j := by
    have hm := matches_cons_iff.mp h3
    exact ⟨hm.1, (matches_cons_iff.mp hm.2).1⟩
  exact altWord_ne_succ (i : ℕ) (by rw [h0.1, h0.2])

/-! ## Products of strictly upper triangular matrices, and words read off `Matches` -/

/-- A product of `k` strictly upper triangular matrices lies in `Band k`. -/
theorem band_listProd : ∀ (l : List (Matrix (Fin m) (Fin m) K)), (∀ x ∈ l, Band 1 x) →
    Band l.length l.prod
  | [], _ => by simpa using band_one
  | x :: t, h => by
      rw [List.prod_cons, List.length_cons]
      simpa [Nat.add_comm] using
        (h x (by simp)).mul (band_listProd t fun y hy => h y (by simp [hy]))

/-- **A product of at least `m` strictly upper triangular `m × m` matrices vanishes.**  This is
what makes `UT m K` satisfy a polynomial identity: a product of `m` commutators is a product of `m`
strictly upper triangular matrices. -/
theorem listProd_eq_zero_of_band_one (l : List (UT m K)) (hlen : m ≤ l.length)
    (h : ∀ x ∈ l, Band 1 x.val) : l.prod = 0 := by
  refine Subtype.ext ?_
  have hval : (l.prod : Matrix (Fin m) (Fin m) K) = (l.map Subtype.val).prod :=
    map_list_prod (UT m K).subtype l
  rw [hval]
  refine eq_zero_of_band_self (Band.mono (band_listProd _ fun x hx => ?_) ?_)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h y hy
  · simpa using hlen

/-- The positions of a list, read as a partial word. -/
theorem range_map_getElem? (W : List (Fin N)) :
    (List.range W.length).map (fun t => W[t]?) = W.map some := by
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.getElem?_eq_getElem (by simpa using h2)

/-- **A word of the right length matches `W` at position `0` exactly when it *is* `W`.**  This is
how the `(0, d)` entry of an evaluation isolates a single coefficient. -/
theorem matches_iff_eq {W L : List (Fin N)} (hlen : L.length = W.length) :
    Matches (fun k => W[k]?) 0 L ↔ L = W := by
  unfold Matches
  simp only [Nat.zero_add, hlen, range_map_getElem?]
  constructor
  · intro h
    exact (List.map_injective_iff.mpr (Option.some_injective _) h).symm
  · rintro rfl
    rfl

/-! ## The universe-polymorphic witness family `∏_{d ∈ ℕ} UT_{d+1}(𝔽₂)`

The coefficient ring is `ULift 𝔽₂`, which puts the whole family in an arbitrary universe `Type u`
(as `MP_5`/`MP_6` require) without having to `ULift` — and then transport ring properties across —
the matrix rings themselves.  The factors are upper triangular matrix rings of *growing* size; the
two square-zero elements `evenElt`, `oddElt` of the `d`-th factor add up to the shift matrix, whose
nilpotency index there is `d + 1`.  In the product there is therefore no uniform exponent, so the
sum of the two (uniformly square-zero, hence nilpotent) tuples is **not** nilpotent. -/

/-- `𝔽₂`, moved into `Type u`. -/
abbrev F2 : Type u := ULift.{u} (ZMod 2)

instance uliftIsReduced {R : Type*} [CommRing R] [IsReduced R] : IsReduced (ULift.{u} R) where
  eq_zero _ hx := by
    obtain ⟨n, hn⟩ := hx
    refine ULift.ringEquiv.injective ?_
    rw [map_zero]
    refine IsReduced.eq_zero _ ⟨n, ?_⟩
    rw [← map_pow, hn, map_zero]

/-- Index type of the witness family. -/
abbrev UTIdx : Type u := ULift.{u} ℕ

/-- `UTFactor d` is the ring of upper triangular `(d+1) × (d+1)` matrices over `𝔽₂`. -/
abbrev UTFactor (i : UTIdx.{u}) : Type u := UT (i.down + 1) F2.{u}

/-- The product of the whole family. -/
abbrev UTProd : Type u := ∀ i : UTIdx.{u}, UTFactor.{u} i

/-- The even half of the shift, in the `i`-th factor. -/
def evenElt (i : UTIdx.{u}) : UTFactor.{u} i :=
  ⟨altEven i.down F2.{u}, sub_mem_UT _ _ _⟩

/-- The odd half of the shift, in the `i`-th factor. -/
def oddElt (i : UTIdx.{u}) : UTFactor.{u} i :=
  ⟨altOdd i.down F2.{u}, sub_mem_UT _ _ _⟩

theorem evenElt_sq (i : UTIdx.{u}) : (evenElt.{u} i) ^ 2 = 0 :=
  Subtype.ext (sq_eq_zero_of_alt i.down F2.{u} 0)

theorem oddElt_sq (i : UTIdx.{u}) : (oddElt.{u} i) ^ 2 = 0 :=
  Subtype.ext (sq_eq_zero_of_alt i.down F2.{u} 1)

/-- The sum of the two halves is the shift, whose `d`-th power is nonzero in the `d`-th factor:
the nilpotency index of the factors is unbounded. -/
theorem evenElt_add_oddElt_pow_ne_zero (k : ℕ) :
    (evenElt.{u} (ULift.up k) + oddElt.{u} (ULift.up k)) ^ k ≠ 0 := by
  intro h
  have hsum : (evenElt.{u} (ULift.up k) + oddElt.{u} (ULift.up k))
      = ⟨shift k F2.{u}, sub_mem_UT _ _ _⟩ :=
    Subtype.ext (altEven_add_altOdd k F2.{u})
  rw [hsum] at h
  exact shift_pow_ne_zero k F2.{u} (congrArg Subtype.val h)

/-- **The witness**: two uniformly square-zero tuples whose sum is not nilpotent. -/
theorem not_isNilpotent_evenElt_add_oddElt :
    ¬ IsNilpotent (fun i => evenElt.{u} i + oddElt.{u} i : UTProd.{u}) := by
  rintro ⟨k, hk⟩
  exact evenElt_add_oddElt_pow_ne_zero.{u} k (congrFun hk (ULift.up k))

theorem isNilpotent_evenElt : IsNilpotent (fun i => evenElt.{u} i : UTProd.{u}) :=
  ⟨2, funext fun i => evenElt_sq.{u} i⟩

theorem isNilpotent_oddElt : IsNilpotent (fun i => oddElt.{u} i : UTProd.{u}) :=
  ⟨2, funext fun i => oddElt_sq.{u} i⟩

/-! ## `UT m K` is not Abelian for `1 < m`: a noncentral idempotent matrix unit

Shared infrastructure for `P_40` ("Abelian") on `R_13`/`R_14`/`R_16`, all of which are `UT n _`
for various coefficient rings.  DART's stated reason on all three is literally "`E_11` is not
central" (`RING_000013`, `RING_000014`) / "The idempotent `E_11` is not central" (`RING_000016`),
i.e. the (1-indexed) matrix unit `E_11` — `e_{00}` below, 0-indexed — is idempotent but fails to
commute with the off-diagonal unit `E_12` (`e_{01}`). -/

/-- The matrix unit `Matrix.single i j c` lies in `UT m K` whenever `i ≤ j`: its only possibly
nonzero entry is on or above the diagonal. -/
theorem single_mem_UT {i j : Fin m} (hij : i ≤ j) (c : K) :
    Matrix.single i j c ∈ UT m K := by
  intro a b hab
  by_cases hai : a = i
  · by_cases hbj : b = j
    · exfalso
      subst hai; subst hbj
      have hval : (a : ℕ) ≤ (b : ℕ) := hij
      omega
    · exact Matrix.single_apply_of_col_ne i a (Ne.symm hbj) c
  · exact Matrix.single_apply_of_row_ne (Ne.symm hai) j b c

/-- **`UT m K` is not Abelian when `1 < m`.**  The idempotent matrix unit `e_{00}` (DART's
`E_11`) does not commute with the off-diagonal unit `e_{01}` (DART's `E_12`). -/
theorem not_forall_idempotent_commute [Nontrivial K] (hm : 1 < m) :
    ¬ ∀ e : UT m K, IsIdempotentElem e → ∀ x : UT m K, e * x = x * e := by
  intro h
  set i0 : Fin m := ⟨0, by omega⟩ with hi0
  set i1 : Fin m := ⟨1, by omega⟩ with hi1
  have hle : i0 ≤ i1 := by
    change (i0 : ℕ) ≤ (i1 : ℕ)
    simp [hi0, hi1]
  set e0 : UT m K := ⟨Matrix.single i0 i0 1, single_mem_UT (le_refl i0) 1⟩ with he0
  set e1 : UT m K := ⟨Matrix.single i0 i1 1, single_mem_UT hle 1⟩ with he1
  have hidem : IsIdempotentElem e0 := by
    refine Subtype.ext ?_
    change (Matrix.single i0 i0 (1 : K)) * Matrix.single i0 i0 1 = Matrix.single i0 i0 1
    rw [Matrix.single_mul_single_same, one_mul]
  have hcomm := h e0 hidem e1
  have hlhs : ((e0 * e1 : UT m K) : Matrix (Fin m) (Fin m) K) = Matrix.single i0 i1 1 := by
    change (Matrix.single i0 i0 (1 : K)) * Matrix.single i0 i1 1 = Matrix.single i0 i1 1
    rw [Matrix.single_mul_single_same, one_mul]
  have hne : i1 ≠ i0 := by
    intro heq
    have hval : (i1 : ℕ) = (i0 : ℕ) := congrArg Fin.val heq
    simp [hi0, hi1] at hval
  have hrhs : ((e1 * e0 : UT m K) : Matrix (Fin m) (Fin m) K) = 0 := by
    change Matrix.single i0 i1 (1 : K) * Matrix.single i0 i0 1 = 0
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne _
  have hval : (Matrix.single i0 i1 (1 : K)) = (0 : Matrix (Fin m) (Fin m) K) := by
    rw [← hlhs, ← hrhs, hcomm]
  have h1 : (1 : K) = 0 := by
    have := congrFun (congrFun hval i0) i1
    simp at this
  exact one_ne_zero h1

/-- **`UT m K` is not commutative when `1 < m`.**  Immediate from
`not_forall_idempotent_commute`: commutativity would in particular give the idempotent-commuting
statement that lemma refutes.  Shared witness for `PROP_000001` ("commutative") on
`R_13`/`R_14`/`R_16`. -/
theorem not_isMulCommutative_UT [Nontrivial K] (hm : 1 < m) : ¬ IsMulCommutative (UT m K) :=
  fun h => not_forall_idempotent_commute hm fun e _ x => h.is_comm.comm e x

/-- **`Matrix (Fin m) (Fin m) K` is not commutative when `1 < m`.**  The same matrix-unit
witness as `not_forall_idempotent_commute`, but for the full (not just upper-triangular) matrix
ring: `e_{00} e_{01} = e_{01} ≠ 0 = e_{01} e_{00}`.  Shared witness for `PROP_000001`
("commutative") on `R_11`/`R_12`. -/
theorem not_isMulCommutative_matrix {K : Type*} [Semiring K] [Nontrivial K]
    {m : ℕ} (hm : 1 < m) : ¬ IsMulCommutative (Matrix (Fin m) (Fin m) K) := by
  intro h
  set i0 : Fin m := ⟨0, by omega⟩ with hi0
  set i1 : Fin m := ⟨1, by omega⟩ with hi1
  have hne : i1 ≠ i0 := by
    intro heq
    have hval : (i1 : ℕ) = (i0 : ℕ) := congrArg Fin.val heq
    simp [hi0, hi1] at hval
  have hsame : Matrix.single i0 i0 (1 : K) * Matrix.single i0 i1 1 = Matrix.single i0 i1 1 := by
    rw [Matrix.single_mul_single_same, one_mul]
  have hzero : Matrix.single i0 i1 (1 : K) * Matrix.single i0 i0 1 = 0 :=
    Matrix.single_mul_single_of_ne (1 : K) i0 i1 i0 hne 1
  have hcomm := h.is_comm.comm (Matrix.single i0 i0 (1 : K)) (Matrix.single i0 i1 1)
  rw [hsame, hzero] at hcomm
  have h1 : (1 : K) = 0 := by
    have := congrFun (congrFun hcomm i0) i1
    simp at this
  exact one_ne_zero h1

/-! ## `UT m K` is directly irreducible: the only central idempotents are `0` and `1`

DART's `PROP_000038` ("directly irreducible"): commuting with every diagonal matrix unit `e_{jj}`
collapses a central element to a diagonal matrix (`eq_zero_of_off_diag_of_central`), and commuting
with the off-diagonal unit `e_{j,j+1}` forces consecutive diagonal entries to agree
(`diag_eq_succ_of_central`), hence all of them agree.  An idempotent of a field is `0` or `1`
(`IsIdempotentElem.iff_eq_zero_or_one`), so the common diagonal value pins the whole matrix down
to the zero or the identity matrix. -/

/-- **A central element of `T_m(K)` is diagonal.**  Commuting with `e_{ii}` forces row `i` to
vanish off the diagonal. -/
theorem eq_zero_of_off_diag_of_central {e : UT m K} (hc : ∀ x : UT m K, e * x = x * e)
    {i j : Fin m} (hij : i ≠ j) : e.val i j = 0 := by
  have h : (e.val * Matrix.single i i (1 : K)) i j = (Matrix.single i i (1 : K) * e.val) i j :=
    congrFun (congrFun (congrArg Subtype.val
      (hc ⟨Matrix.single i i (1 : K), single_mem_UT le_rfl 1⟩)) i) j
  have hL : (e.val * Matrix.single i i (1 : K)) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · rw [hk, Matrix.single_apply_of_col_ne i i hij (1 : K), mul_zero]
    · rw [Matrix.single_apply_of_row_ne (Ne.symm hk) i j (1 : K), mul_zero]
  have hR : (Matrix.single i i (1 : K) * e.val) i j = e.val i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [Matrix.single_apply_same, one_mul]
    · intro k _ hk
      rw [Matrix.single_apply_of_col_ne i i hk.symm (1 : K), zero_mul]
    · intro hcon
      exact absurd (Finset.mem_univ i) hcon
  rw [hL, hR] at h
  exact h.symm

/-- **Consecutive diagonal entries of a central element of `T_m(K)` agree.**  Commuting with the
off-diagonal unit `e_{j,j+1}` identifies `e_{jj}` with `e_{j+1,j+1}`. -/
theorem diag_eq_succ_of_central {e : UT m K} (hc : ∀ x : UT m K, e * x = x * e)
    (j : Fin m) (hj : (j : ℕ) + 1 < m) :
    e.val j j = e.val (⟨(j : ℕ) + 1, hj⟩ : Fin m) ⟨(j : ℕ) + 1, hj⟩ := by
  set j' : Fin m := ⟨(j : ℕ) + 1, hj⟩ with hj'def
  have hjj' : j ≤ j' := by rw [hj'def]; exact Nat.le_succ _
  have h : (e.val * Matrix.single j j' (1 : K)) j j' = (Matrix.single j j' (1 : K) * e.val) j j' :=
    congrFun (congrFun (congrArg Subtype.val
      (hc ⟨Matrix.single j j' (1 : K), single_mem_UT hjj' 1⟩)) j) j'
  have hL : (e.val * Matrix.single j j' (1 : K)) j j' = e.val j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.single_apply_same, mul_one]
    · intro k _ hk
      rw [Matrix.single_apply_of_row_ne hk.symm j' j' (1 : K), mul_zero]
    · intro hcon
      exact absurd (Finset.mem_univ j) hcon
  have hR : (Matrix.single j j' (1 : K) * e.val) j j' = e.val j' j' := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j']
    · rw [Matrix.single_apply_same, one_mul]
    · intro k _ hk
      rw [Matrix.single_apply_of_col_ne j j hk.symm (1 : K), zero_mul]
    · intro hcon
      exact absurd (Finset.mem_univ j') hcon
  rw [hL, hR] at h
  exact h

section DirectlyIrreducible

variable {K : Type*} [Field K] {m : ℕ}

/-- **`T_m(K)` is directly irreducible for every field `K`**: its only central idempotents are
`0` and `1` (DART's `PROP_000038`). -/
theorem eq_zero_or_one_of_isIdempotentElem_of_central (hm : 0 < m) {e : UT m K}
    (he : IsIdempotentElem e) (hc : ∀ x : UT m K, e * x = x * e) : e = 0 ∨ e = 1 := by
  set i0 : Fin m := ⟨0, hm⟩ with hi0
  have hdiag : ∀ i : Fin m, e.val i i = e.val i0 i0 := by
    have step : ∀ (k : ℕ) (hk : k < m), e.val (⟨k, hk⟩ : Fin m) ⟨k, hk⟩ = e.val i0 i0 := by
      intro k
      induction k with
      | zero => intro hk; rfl
      | succ k ih =>
        intro hk
        exact (diag_eq_succ_of_central hc ⟨k, by omega⟩ hk).symm.trans (ih (by omega))
    exact fun i => step i.val i.isLt
  have hidem : e.val i0 i0 * e.val i0 i0 = e.val i0 i0 := by
    have h : (e.val * e.val) i0 i0 = e.val i0 i0 :=
      congrFun (congrFun (congrArg Subtype.val he) i0) i0
    rw [Matrix.mul_apply, Finset.sum_eq_single i0] at h
    · exact h
    · intro k _ hk
      rw [eq_zero_of_off_diag_of_central hc hk.symm, zero_mul]
    · intro hcon
      exact absurd (Finset.mem_univ i0) hcon
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hidem with h0 | h1
  · refine Or.inl (Subtype.ext ?_)
    change e.val = (0 : Matrix (Fin m) (Fin m) K)
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.zero_apply, hdiag i, h0]
    · rw [Matrix.zero_apply]; exact eq_zero_of_off_diag_of_central hc hij
  · refine Or.inr (Subtype.ext ?_)
    change e.val = (1 : Matrix (Fin m) (Fin m) K)
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.one_apply_eq, hdiag i, h1]
    · rw [Matrix.one_apply_ne hij]; exact eq_zero_of_off_diag_of_central hc hij

end DirectlyIrreducible

/-! ## Left ideals of `UT m K` over a field, and the CS property

Everything below is about the ring `UT m K` for `K` a **field**, and culminates in
`UpperTri.isCSRing_UT`: *`UT m K` is a left CS ring for every size `m`*, i.e. every left ideal is
essential in a direct summand.  (Together with `antiEquivOp` this gives the right-handed statement
as well.)

The proof rests on the following description of the left ideals of `T_m(K)`.  Left multiplication
by the matrix unit `e_{kl}` copies row `l` into row `k`, and `x = ∑ e_{ii} x` splits any matrix
into its rows, so a left ideal `I` is determined by the family of subspaces
`V_i := {row i of x | x ∈ I} ⊆ Kᵐ`, which satisfies `V_i ⊆ tail i` (upper triangularity) and
`V_l ⊆ V_k` for `k ≤ l`.  In particular **all** rows of **all** elements of `I` lie in the single
subspace `V := V_0`, and `V_i = V ⊓ tail i`.

Given `V`, the ideal it cuts out, `D := {y | every row of y lies in V}`, is a direct summand:
choosing a complement `C` of `V` that is *compatible with the standard flag*
(`(V ⊓ tail i) ⊕ (C ⊓ tail i) = tail i` for every `i` — `flagCompl`, which is what the pivot
positions of `V` are for), the projection `π` onto `V` along `C` preserves every `tail i`, so its
matrix `u` (acting on row vectors from the right) is **upper triangular** and idempotent, and
`D = (UT m K) · u`.  Then `I ≤ D`, and `I` is essential in `D` because a nonzero `y ∈ D` has some
nonzero row, which `e_{0i} · y` moves into row `0`, landing inside `I`.
-/

section Flag

variable {K : Type*} [Field K] {m : ℕ}

/-- The `i`-th step of the standard complete flag of `Fin m → K`: the vectors whose coordinates
below `i` vanish.  `flagTail m K 0 = ⊤` and `flagTail m K m = ⊥`. -/
def flagTail (m : ℕ) (K : Type*) [Field K] (i : ℕ) : Submodule K (Fin m → K) where
  carrier := {v | ∀ j : Fin m, (j : ℕ) < i → v j = 0}
  add_mem' hv hw j hj := by simp [hv j hj, hw j hj]
  zero_mem' j _ := rfl
  smul_mem' c v hv j hj := by simp [hv j hj]

theorem mem_flagTail {i : ℕ} {v : Fin m → K} :
    v ∈ flagTail m K i ↔ ∀ j : Fin m, (j : ℕ) < i → v j = 0 := Iff.rfl

theorem flagTail_zero : flagTail m K 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)

theorem flagTail_antitone {i i' : ℕ} (h : i ≤ i') : flagTail m K i' ≤ flagTail m K i :=
  fun _ hv j hj => hv j (lt_of_lt_of_le hj h)

theorem flagTail_eq_bot {i : ℕ} (h : m ≤ i) : flagTail m K i = ⊥ :=
  eq_bot_iff.mpr fun _ hv =>
    (Submodule.mem_bot K).mpr (funext fun j => hv j (lt_of_lt_of_le j.isLt h))

theorem single_mem_flagTail (i : Fin m) :
    (Pi.single i 1 : Fin m → K) ∈ flagTail m K (i : ℕ) := by
  intro j hj
  have hne : j ≠ i := fun h => by rw [h] at hj; omega
  simp [hne]

theorem mem_flagTail_succ {i : ℕ} (hi : i < m) {v : Fin m → K} (hv : v ∈ flagTail m K i)
    (h0 : v ⟨i, hi⟩ = 0) : v ∈ flagTail m K (i + 1) := by
  intro j hj
  rcases Nat.lt_or_ge (j : ℕ) i with h | h
  · exact hv j h
  · have hji : j = (⟨i, hi⟩ : Fin m) := Fin.ext (show (j : ℕ) = i by omega)
    rw [hji]; exact h0

/-- The pivot positions of `V` relative to the standard flag: `i` is a pivot when some vector of
`V` supported in the coordinates `≥ i` is nonzero at `i`. -/
def pivotSet (V : Submodule K (Fin m → K)) : Set (Fin m) :=
  {i | ∃ v ∈ V ⊓ flagTail m K (i : ℕ), v i ≠ 0}

/-- The **flag-compatible complement** of `V`: the coordinate subspace spanned by the standard
basis vectors at the *non*-pivot positions.  `flagCompl_isCompl_inf_flagTail` is its defining
property. -/
def flagCompl (V : Submodule K (Fin m → K)) : Submodule K (Fin m → K) :=
  Submodule.span K ((fun j : Fin m => (Pi.single j 1 : Fin m → K)) '' (pivotSet V)ᶜ)

theorem single_mem_flagCompl {V : Submodule K (Fin m → K)} {j : Fin m} (hj : j ∉ pivotSet V) :
    (Pi.single j 1 : Fin m → K) ∈ flagCompl V :=
  Submodule.subset_span ⟨j, hj, rfl⟩

/-- A pivot coordinate is killed on the complement: no non-pivot basis vector contributes to it. -/
theorem apply_eq_zero_of_mem_flagCompl {V : Submodule K (Fin m → K)} {i : Fin m}
    (hi : i ∈ pivotSet V) {x : Fin m → K} (hx : x ∈ flagCompl V) : x i = 0 := by
  have hle : flagCompl V ≤ LinearMap.ker (LinearMap.proj i : (Fin m → K) →ₗ[K] K) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp [LinearMap.mem_ker, hne]
  exact hle hx

/-- **The flag-compatibility induction.**  Downward induction on `i`: at a pivot the new dimension
goes to `V`, at a non-pivot it goes to the coordinate complement. -/
private theorem flagCompl_aux (V : Submodule K (Fin m → K)) : ∀ k i : ℕ, m ≤ i + k →
    (V ⊓ flagTail m K i) ⊔ (flagCompl V ⊓ flagTail m K i) = flagTail m K i ∧
      Disjoint (V ⊓ flagTail m K i) (flagCompl V ⊓ flagTail m K i) := by
  intro k
  induction k with
  | zero => intro i hi; rw [flagTail_eq_bot (by omega)]; simp
  | succ k ih =>
    intro i hi
    by_cases hm : m ≤ i
    · rw [flagTail_eq_bot hm]; simp
    rw [Nat.not_le] at hm
    obtain ⟨hsup, hdisj⟩ := ih (i + 1) (by omega)
    set a : Fin m := ⟨i, hm⟩ with ha
    have hmono : (V ⊓ flagTail m K (i + 1)) ⊔ (flagCompl V ⊓ flagTail m K (i + 1)) ≤
        (V ⊓ flagTail m K i) ⊔ (flagCompl V ⊓ flagTail m K i) :=
      sup_le_sup (inf_le_inf_left _ (flagTail_antitone (by omega)))
        (inf_le_inf_left _ (flagTail_antitone (by omega)))
    by_cases hpiv : a ∈ pivotSet V
    · -- pivot: the new direction is supplied by a vector of `V`
      obtain ⟨v₀, hv₀, hv₀a⟩ := id hpiv
      constructor
      · refine le_antisymm (sup_le inf_le_right inf_le_right) fun v hv => ?_
        have hw : v - (v a / v₀ a) • v₀ ∈ flagTail m K (i + 1) := by
          refine mem_flagTail_succ hm (Submodule.sub_mem _ hv
            (Submodule.smul_mem _ _ hv₀.2)) ?_
          rw [← ha]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [div_mul_cancel₀ _ hv₀a, sub_self]
        have h1 : v - (v a / v₀ a) • v₀ ∈
            (V ⊓ flagTail m K i) ⊔ (flagCompl V ⊓ flagTail m K i) := hmono (hsup.ge hw)
        have h2 : (v a / v₀ a) • v₀ ∈ (V ⊓ flagTail m K i) ⊔ (flagCompl V ⊓ flagTail m K i) :=
          Submodule.mem_sup_left (Submodule.smul_mem _ _ ⟨hv₀.1, hv₀.2⟩)
        simpa using Submodule.add_mem _ h1 h2
      · rw [disjoint_iff] at hdisj ⊢
        refine le_antisymm (fun z hz => ?_) bot_le
        obtain ⟨⟨hzV, hzT⟩, hzC, -⟩ := hz
        have hz1 : z ∈ flagTail m K (i + 1) :=
          mem_flagTail_succ hm hzT (apply_eq_zero_of_mem_flagCompl hpiv hzC)
        exact hdisj.le ⟨⟨hzV, hz1⟩, hzC, hz1⟩
    · -- non-pivot: the new direction is the basis vector `e_i` itself
      have hVle : V ⊓ flagTail m K i ≤ flagTail m K (i + 1) := by
        intro z hz
        refine mem_flagTail_succ hm hz.2 ?_
        by_contra hc
        exact hpiv ⟨z, ⟨hz.1, hz.2⟩, hc⟩
      have hsingle : (Pi.single a 1 : Fin m → K) ∈ flagCompl V ⊓ flagTail m K i :=
        ⟨single_mem_flagCompl hpiv, single_mem_flagTail a⟩
      constructor
      · refine le_antisymm (sup_le inf_le_right inf_le_right) fun v hv => ?_
        have hw : v - (v a) • (Pi.single a 1 : Fin m → K) ∈ flagTail m K (i + 1) := by
          refine mem_flagTail_succ hm (Submodule.sub_mem _ hv
            (Submodule.smul_mem _ _ (single_mem_flagTail a))) ?_
          rw [← ha]
          simp
        have h1 : v - (v a) • (Pi.single a 1 : Fin m → K) ∈
            (V ⊓ flagTail m K i) ⊔ (flagCompl V ⊓ flagTail m K i) := hmono (hsup.ge hw)
        have h2 : (v a) • (Pi.single a 1 : Fin m → K) ∈
            (V ⊓ flagTail m K i) ⊔ (flagCompl V ⊓ flagTail m K i) :=
          Submodule.mem_sup_right (Submodule.smul_mem _ _ hsingle)
        simpa using Submodule.add_mem _ h1 h2
      · rw [disjoint_iff] at hdisj ⊢
        refine le_antisymm (fun z hz => ?_) bot_le
        obtain ⟨hzV, hzC, hzT⟩ := hz
        have hz1 : z ∈ flagTail m K (i + 1) := hVle hzV
        exact hdisj.le ⟨⟨hzV.1, hz1⟩, hzC, hz1⟩

/-- `flagCompl V` is a complement of `V` **inside every step of the flag** at once. -/
theorem sup_inf_flagTail (V : Submodule K (Fin m → K)) (i : ℕ) :
    (V ⊓ flagTail m K i) ⊔ (flagCompl V ⊓ flagTail m K i) = flagTail m K i :=
  (flagCompl_aux V m i (by omega)).1

theorem isCompl_flagCompl (V : Submodule K (Fin m → K)) : IsCompl V (flagCompl V) := by
  obtain ⟨hsup, hdisj⟩ := flagCompl_aux V m 0 (by omega)
  rw [flagTail_zero, inf_top_eq, inf_top_eq] at hsup hdisj
  exact ⟨hdisj, codisjoint_iff.mpr hsup⟩

/-- The projection onto `V` along its flag-compatible complement. -/
noncomputable def flagProj (V : Submodule K (Fin m → K)) : (Fin m → K) →ₗ[K] (Fin m → K) :=
  V.projection (flagCompl V) (isCompl_flagCompl V)

theorem flagProj_mem (V : Submodule K (Fin m → K)) (v : Fin m → K) : flagProj V v ∈ V :=
  Submodule.projection_apply_mem _ _

theorem flagProj_eq_self {V : Submodule K (Fin m → K)} {v : Fin m → K} (hv : v ∈ V) :
    flagProj V v = v :=
  Submodule.projection_apply_of_mem_left _ hv

theorem flagProj_eq_zero {V : Submodule K (Fin m → K)} {v : Fin m → K} (hv : v ∈ flagCompl V) :
    flagProj V v = 0 :=
  Submodule.projection_apply_of_mem_right _ hv

/-- **The projection preserves the flag** — this is the whole point of `flagCompl`. -/
theorem flagProj_mem_flagTail (V : Submodule K (Fin m → K)) {i : ℕ} {v : Fin m → K}
    (hv : v ∈ flagTail m K i) : flagProj V v ∈ flagTail m K i := by
  rw [← sup_inf_flagTail V i] at hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add, flagProj_eq_self hx.1, flagProj_eq_zero hy.1, add_zero]
  exact hx.2

end Flag

section CS

variable {K : Type*} [Field K] {m : ℕ}

/-! ### The idempotent matrix of a flag-compatible projection -/

/-- The matrix of `flagProj V`, acting on **row** vectors from the right: its `i`-th row is
`π(e_i)`.  It is upper triangular because `π` preserves the flag, and idempotent because `π` is. -/
noncomputable def flagMat (V : Submodule K (Fin m → K)) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => flagProj V (Pi.single i 1) j

theorem flagMat_row (V : Submodule K (Fin m → K)) (i : Fin m) :
    flagMat V i = flagProj V (Pi.single i 1) := rfl

/-- Right multiplication by `flagMat V` on row vectors **is** the projection. -/
theorem vecMul_flagMat (V : Submodule K (Fin m → K)) (v : Fin m → K) :
    Matrix.vecMul v (flagMat V) = flagProj V v := by
  funext j
  have hkey : ∀ i : Fin m, v i * flagMat V i j = flagProj V (Pi.single i (v i)) j := by
    intro i
    have hsm : (Pi.single i (v i) : Fin m → K) = v i • (Pi.single i 1 : Fin m → K) := by
      funext l; by_cases h : l = i <;> simp [h]
    rw [hsm, map_smul]
    simp [flagMat_row]
  calc Matrix.vecMul v (flagMat V) j = ∑ i, v i * flagMat V i j := rfl
    _ = ∑ i, flagProj V (Pi.single i (v i)) j := by simp_rw [hkey]
    _ = (flagProj V (∑ i, Pi.single i (v i))) j := by rw [map_sum, Finset.sum_apply]
    _ = flagProj V v j := by rw [Finset.univ_sum_single]

theorem flagMat_mem_UT (V : Submodule K (Fin m → K)) : flagMat V ∈ UT m K := by
  intro i j hij
  exact flagProj_mem_flagTail V (single_mem_flagTail i) j (by omega)

theorem flagMat_mul_self (V : Submodule K (Fin m → K)) : flagMat V * flagMat V = flagMat V := by
  ext i j
  have h : (flagMat V * flagMat V) i j = Matrix.vecMul (flagMat V i) (flagMat V) j := rfl
  rw [h, vecMul_flagMat, flagMat_row, flagProj_eq_self (flagProj_mem V _)]

/-- Multiplying on the right by `flagMat V` applies the projection to each row. -/
theorem mul_flagMat_row (V : Submodule K (Fin m → K)) (x : Matrix (Fin m) (Fin m) K) (i : Fin m) :
    (x * flagMat V) i = flagProj V (x i) := by
  rw [← vecMul_flagMat]
  rfl

/-! ### The row space of a left ideal -/

/-- The rows of the elements of a left ideal `I`, read off at the row `i0`.  When `i0` is the
first row this is the subspace `V` of the discussion above: **every** row of **every** element of
`I` lands in it (`row_mem_rowSpace`). -/
def rowSpace (I : Ideal (UT m K)) (i0 : Fin m) : Submodule K (Fin m → K) where
  carrier := {v | ∃ x : UT m K, x ∈ I ∧ x.val i0 = v}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, I.add_mem hx hy, rfl⟩
  zero_mem' := ⟨0, I.zero_mem, rfl⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    have hmem : (c • (1 : Matrix (Fin m) (Fin m) K)) ∈ UT m K := by
      intro a b hab
      have hne : a ≠ b := fun h => by rw [h] at hab; omega
      simp [Matrix.one_apply_ne hne]
    refine ⟨⟨c • (1 : Matrix (Fin m) (Fin m) K), hmem⟩ * x, Ideal.mul_mem_left I _ hx, ?_⟩
    change (c • (1 : Matrix (Fin m) (Fin m) K) * x.val) i0 = c • x.val i0
    rw [Matrix.smul_mul, one_mul]
    rfl

theorem mem_rowSpace {I : Ideal (UT m K)} {i0 : Fin m} {v : Fin m → K} :
    v ∈ rowSpace I i0 ↔ ∃ x : UT m K, x ∈ I ∧ x.val i0 = v := Iff.rfl

/-- `e_{i0 i} · x` is the matrix whose `i0`-th row is the `i`-th row of `x`, all other rows zero. -/
theorem single_mul_row (i0 i : Fin m) (x : Matrix (Fin m) (Fin m) K) (a : Fin m) :
    (Matrix.single i0 i (1 : K) * x) a = if a = i0 then x i else 0 := by
  funext b
  by_cases h : a = i0
  · subst h; simp
  · simp [h, Matrix.mul_apply, Ne.symm h]

/-- **Every row of every element of a left ideal lies in `rowSpace I i0`**, provided `i0` is the
first row (so that `e_{i0 i}` is upper triangular for every `i`). -/
theorem row_mem_rowSpace {I : Ideal (UT m K)} {i0 : Fin m} (hi0 : ∀ i : Fin m, i0 ≤ i)
    {x : UT m K} (hx : x ∈ I) (i : Fin m) : x.val i ∈ rowSpace I i0 := by
  refine ⟨⟨Matrix.single i0 i 1, single_mem_UT (hi0 i) 1⟩ * x, Ideal.mul_mem_left I _ hx, ?_⟩
  change (Matrix.single i0 i (1 : K) * x.val) i0 = x.val i
  rw [single_mul_row]
  simp

/-! ### `UT m K` is a left CS ring -/

/-- The idempotent of `UT m K` cutting out the summand in which a left ideal `I` is essential. -/
noncomputable def csIdem (I : Ideal (UT m K)) (i0 : Fin m) : UT m K :=
  ⟨flagMat (rowSpace I i0), flagMat_mem_UT _⟩

theorem csIdem_isIdempotentElem (I : Ideal (UT m K)) (i0 : Fin m) :
    IsIdempotentElem (csIdem I i0) :=
  Subtype.ext (flagMat_mul_self _)

theorem le_span_csIdem {I : Ideal (UT m K)} {i0 : Fin m} (hi0 : ∀ i : Fin m, i0 ≤ i) :
    I ≤ Ideal.span {csIdem I i0} := by
  intro x hx
  refine Submodule.mem_span_singleton.mpr ⟨x, Subtype.ext ?_⟩
  change x.val * flagMat (rowSpace I i0) = x.val
  funext i
  rw [mul_flagMat_row, flagProj_eq_self (row_mem_rowSpace hi0 hx i)]

/-- **`UT m K` is a left CS ring for every size `m` and every field `K`** (`PROP_000110`).

Every left ideal `I` is essential in `(UT m K) · u`, where `u = csIdem I` is the matrix of the
projection onto the row space of `I` along its flag-compatible complement.  In particular DART's
`RING_000016` cell is correct for *every* `n`, not only for the `n = 2` its reason is written
for. -/
theorem isCSRing_UT (hm : 0 < m) : IsCSRing (UT m K) := by
  intro I
  set i0 : Fin m := ⟨0, hm⟩ with hi0def
  have hi0 : ∀ i : Fin m, i0 ≤ i := fun i => Nat.zero_le _
  refine ⟨Ideal.span {csIdem I i0},
    ⟨Ideal.span {1 - csIdem I i0},
      IsIdempotentElem.isCompl_span_singleton_one_sub (csIdem_isIdempotentElem I i0)⟩,
    le_span_csIdem hi0, ?_⟩
  intro J hJ hJ0 hcon
  -- a nonzero `y ∈ J` has a nonzero row, which `e_{i0 i}` moves into row `i0`, inside `I`
  obtain ⟨y, hyJ, hy0⟩ := (Submodule.ne_bot_iff J).mp hJ0
  obtain ⟨i, j, hij⟩ : ∃ i j, y.val i j ≠ 0 := by
    by_contra hc
    refine hy0 (Subtype.ext (funext fun i => funext fun j => ?_))
    by_contra hc2
    exact hc ⟨i, j, hc2⟩
  set z : UT m K := ⟨Matrix.single i0 i 1, single_mem_UT (hi0 i) 1⟩ * y with hzdef
  have hzval : z.val = Matrix.single i0 i (1 : K) * y.val := rfl
  have hzJ : z ∈ J := Ideal.mul_mem_left J _ hyJ
  have hz0 : z ≠ 0 := by
    intro hc
    have h1 : z.val i0 = 0 := by rw [hc]; rfl
    rw [hzval, single_mul_row] at h1
    exact hij (congrFun h1 j)
  have hrow : y.val i ∈ rowSpace I i0 := by
    obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp (hJ hyJ)
    have hy : y.val = w.val * flagMat (rowSpace I i0) := congrArg Subtype.val hw.symm
    rw [hy, mul_flagMat_row]
    exact flagProj_mem _ _
  obtain ⟨x, hxI, hxrow⟩ := hrow
  have hzI : z ∈ I := by
    have hx' : (⟨Matrix.single i0 i0 1, single_mem_UT (le_refl i0) 1⟩ : UT m K) * x ∈ I :=
      Ideal.mul_mem_left I _ hxI
    have heq : (⟨Matrix.single i0 i0 1, single_mem_UT (le_refl i0) 1⟩ : UT m K) * x = z := by
      refine Subtype.ext ?_
      change Matrix.single i0 i0 (1 : K) * x.val = Matrix.single i0 i (1 : K) * y.val
      funext a
      rw [single_mul_row, single_mul_row, hxrow]
    exact heq ▸ hx'
  exact hz0 ((Submodule.mem_bot _).mp (hcon.le ⟨hzI, hzJ⟩))

/-! ### `UT m K` is Baer

For a set `X`, `V := ⨅ x ∈ X, ker (x.1.vecMulLinear)` is the subspace every row of a left
annihilator of `X` must lie in (`vecMulLinear` is right multiplication by a fixed matrix, viewed
as a `K`-linear map on row vectors), and `leftAnnihilator X = Ideal.span {u}` for the idempotent
`u = flagMat V`, by the same "`x·u = x` iff every row of `x` lies in `V`" fact
(`mul_flagMat_row`/`flagProj_eq_self`/`flagProj_mem`) that drives `isCSRing_UT`. -/

/-- **`UT m K` is Baer, for any field `K`** (`PROP_000007`): the left annihilator of any subset
`X` is `Ideal.span {flagMat V}`, `V` the common kernel of right multiplication by `X`, hence a
direct summand by `isCompl_span_singleton_idempotent`. -/
theorem baer_UT (X : Set (UT m K)) : ∃ N : Ideal (UT m K), IsCompl (leftAnnihilator X) N := by
  set V : Submodule K (Fin m → K) := ⨅ x ∈ X, LinearMap.ker (x.val).vecMulLinear with hVdef
  have hmemV : ∀ {v : Fin m → K}, v ∈ V ↔ ∀ x ∈ X, x.val.vecMulLinear v = 0 := by
    intro v
    simp only [hVdef, Submodule.mem_iInf, LinearMap.mem_ker]
  have heq : leftAnnihilator X = Ideal.span ({⟨flagMat V, flagMat_mem_UT V⟩} : Set (UT m K)) := by
    refine le_antisymm (fun y hy => ?_) (fun y hy => ?_)
    · refine Ideal.mem_span_singleton'.mpr ⟨y, Subtype.ext ?_⟩
      change y.val * flagMat V = y.val
      funext i
      rw [mul_flagMat_row]
      refine flagProj_eq_self (hmemV.mpr fun x hx => ?_)
      have hyx0 : y * x = 0 := mem_leftAnnihilator.mp hy x hx
      exact congrFun (congrArg Subtype.val hyx0) i
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hy
      have hyval : y.val = c.val * flagMat V := (congrArg Subtype.val hc).symm
      refine mem_leftAnnihilator.mpr fun x hx => ?_
      refine Subtype.ext (funext fun i => ?_)
      have hrow : y.val i = flagProj V (c.val i) := by rw [hyval, mul_flagMat_row]
      change x.val.vecMulLinear (y.val i) = 0
      rw [hrow]
      exact hmemV.mp (flagProj_mem V (c.val i)) x hx
  rw [heq]
  exact ⟨_, IsIdempotentElem.isCompl_span_singleton_one_sub (Subtype.ext (flagMat_mul_self V))⟩

end CS

/-! ## The anti-transpose: `UT m K ≃+* (UT m K)ᵐᵒᵖ`

Reflection in the **antidiagonal**, `(i, j) ↦ (rev j, rev i)`, is an anti-automorphism of the
matrix ring over a commutative ring, and it preserves upper triangularity (it reverses the order
of the indices twice).  So `UT m K` is isomorphic to its own opposite, and every one-sided
statement about `UT m K` transports to the other side.  This is the precise content of DART's
recurring reason *"symmetry (isomorphic to opposite ring)"* for `T_n(F_2)`. -/

section AntiTranspose

variable {K : Type*} [CommRing K] {m : ℕ}

/-- Reflection of a matrix in the antidiagonal: `antiT M i j = M (rev j) (rev i)`. -/
def antiT (M : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => M j.rev i.rev

omit [CommRing K] in
@[simp] theorem antiT_apply (M : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    antiT M i j = M j.rev i.rev := rfl

omit [CommRing K] in
@[simp] theorem antiT_antiT (M : Matrix (Fin m) (Fin m) K) : antiT (antiT M) = M := by
  ext i j; simp

theorem antiT_mem_UT {M : Matrix (Fin m) (Fin m) K} (hM : M ∈ UT m K) : antiT M ∈ UT m K := by
  intro i j hij
  refine hM j.rev i.rev ?_
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.val_rev]
  omega

theorem antiT_add (M N : Matrix (Fin m) (Fin m) K) : antiT (M + N) = antiT M + antiT N := by
  ext i j; simp

/-- The anti-transpose **reverses** products. -/
theorem antiT_mul (M N : Matrix (Fin m) (Fin m) K) : antiT (M * N) = antiT N * antiT M := by
  ext i j
  simp only [antiT_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin m)) _ _ fun k => ?_
  simp [mul_comm]

theorem antiT_one : antiT (1 : Matrix (Fin m) (Fin m) K) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · have h' : j.rev ≠ i.rev := fun hc => h (Fin.rev_injective hc).symm
    simp [Matrix.one_apply_ne h', Matrix.one_apply_ne h]

/-- **`UT m K` is isomorphic to its opposite ring**, by reflection in the antidiagonal. -/
def antiEquivOp (m : ℕ) (K : Type*) [CommRing K] : UT m K ≃+* (UT m K)ᵐᵒᵖ where
  toFun M := MulOpposite.op ⟨antiT M.val, antiT_mem_UT M.property⟩
  invFun N := ⟨antiT N.unop.val, antiT_mem_UT N.unop.property⟩
  left_inv M := Subtype.ext (antiT_antiT M.val)
  right_inv N := MulOpposite.unop_injective (Subtype.ext (antiT_antiT N.unop.val))
  map_mul' M N := MulOpposite.unop_injective (Subtype.ext (antiT_mul M.val N.val))
  map_add' M N := MulOpposite.unop_injective (Subtype.ext (antiT_add M.val N.val))

end AntiTranspose

/-! ## The non-summand `Re + Rf` of `UT m K`

DART's reason for `RING_000016` **lacking** `PROP_000109` (quasi-continuity) is written for
`n = 2`, as a pair of `2 × 2` matrices; the phenomenon is the same for every `n > 1` and is
isolated here. -/

section NotQuasiContinuous

variable {K : Type*} [CommRing K] {m : ℕ}

/-- For `x` upper triangular and `i0` the first index, `x · e_{i0 j} = x_{i0 i0} · e_{i0 j}`:
column `i0` of an upper triangular matrix is concentrated in row `i0`. -/
theorem mul_single_first {x : UT m K} {i0 j : Fin m} (hi0 : ∀ i : Fin m, i0 ≤ i) :
    x.val * Matrix.single i0 j (1 : K) = Matrix.single i0 j (x.val i0 i0) := by
  ext a b
  by_cases hb : b = j
  · subst hb
    rw [Matrix.mul_single_apply_same]
    by_cases ha : a = i0
    · subst ha; simp
    · have hlt : (i0 : ℕ) < (a : ℕ) := lt_of_le_of_ne (hi0 a) fun hc => ha (Fin.ext hc.symm)
      rw [x.property a i0 (by omega), zero_mul]
      simp [Ne.symm ha]
  · simp [Matrix.mul_apply, Ne.symm hb]

/-- **The obstruction to quasi-continuity of `UT m K`, `1 < m`.**  With `e = e₀₀` and
`f = e₀₀ + e₀₁` — both idempotent, with `Re ⊓ Rf = 0` — the left ideal `Re + Rf` contains the
nonzero element `e₀₁ = f - e`, which annihilates all of `Re + Rf` on the right.  So `Re + Rf` has
no idempotent generator, and therefore is not a direct summand of `UT m K`. -/
theorem exists_idempotent_pair_span_sup [Nontrivial K] (hm : 1 < m) :
    ∃ e f z : UT m K, IsIdempotentElem e ∧ IsIdempotentElem f ∧
      Ideal.span {e} ⊓ Ideal.span {f} = (⊥ : Ideal (UT m K)) ∧
      z ≠ 0 ∧ z ∈ Ideal.span {e} ⊔ Ideal.span {f} ∧
      ∀ u ∈ Ideal.span {e} ⊔ Ideal.span {f}, z * u = 0 := by
  have hm0 : 0 < m := by omega
  set i0 : Fin m := ⟨0, hm0⟩ with hi0def
  set i1 : Fin m := ⟨1, hm⟩ with hi1def
  have hi0 : ∀ i : Fin m, i0 ≤ i := fun _ => Nat.zero_le _
  have hne : i1 ≠ i0 := fun hc => absurd (congrArg Fin.val hc) (by simp [hi0def, hi1def])
  set A : Matrix (Fin m) (Fin m) K := Matrix.single i0 i0 1 with hA
  set B : Matrix (Fin m) (Fin m) K := Matrix.single i0 i1 1 with hB
  have hAmem : A ∈ UT m K := single_mem_UT (le_refl i0) 1
  have hBmem : B ∈ UT m K := single_mem_UT (hi0 i1) 1
  set e : UT m K := ⟨A, hAmem⟩ with he
  set f : UT m K := ⟨A + B, (UT m K).add_mem hAmem hBmem⟩ with hf
  set z : UT m K := ⟨B, hBmem⟩ with hz
  -- the two products that vanish
  have hBA : B * A = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hne _
  have hBB : B * B = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hne _
  have hAA : A * A = A := by rw [hA, Matrix.single_mul_single_same, one_mul]
  have hAB : A * B = B := by rw [hA, hB, Matrix.single_mul_single_same, one_mul]
  -- `B` kills every matrix supported in row `i0`
  have hBsingle : ∀ (j : Fin m) (c : K), B * Matrix.single i0 j c = 0 :=
    fun j c => Matrix.single_mul_single_of_ne _ _ _ _ hne _
  -- membership descriptions
  have hspan_e : ∀ x : UT m K, x ∈ Ideal.span {e} → ∃ c : K, x.val = Matrix.single i0 i0 c := by
    intro x hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨a.val i0 i0, by rw [← ha]; exact mul_single_first hi0⟩
  have hspan_f : ∀ x : UT m K, x ∈ Ideal.span {f} →
      ∃ c : K, x.val = Matrix.single i0 i0 c + Matrix.single i0 i1 c := by
    intro x hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨a.val i0 i0, ?_⟩
    have : x.val = a.val * (A + B) := congrArg Subtype.val ha.symm
    rw [this, mul_add, hA, hB, mul_single_first hi0, mul_single_first hi0]
  refine ⟨e, f, z, Subtype.ext hAA, Subtype.ext ?_, ?_, ?_, ?_, ?_⟩
  · change (A + B) * (A + B) = A + B
    rw [add_mul, mul_add, mul_add, hAA, hAB, hBA, hBB]
    abel
  · -- `Re ⊓ Rf = 0`
    refine le_antisymm (fun x hx => ?_) bot_le
    obtain ⟨c, hc⟩ := hspan_e x hx.1
    obtain ⟨d, hd⟩ := hspan_f x hx.2
    have hval : (0 : K) = d := by
      have h1 := congrFun (congrFun (hc.symm.trans hd) i0) i1
      simpa [Matrix.single_apply, hne, Ne.symm hne] using h1
    refine (Submodule.mem_bot _).mpr (Subtype.ext ?_)
    rw [hd, ← hval]
    simp
  · -- `z ≠ 0`
    intro hc
    have h3 : B i0 i1 = 0 := congrFun (congrFun (congrArg Subtype.val hc) i0) i1
    rw [hB] at h3
    simp at h3
  · -- `z = f - e ∈ Re + Rf`
    have : z = f - e := by
      refine Subtype.ext ?_
      change B = A + B - A
      abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  · -- `z` annihilates `Re + Rf`
    intro u hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c, hc⟩ := hspan_e u₁ hu₁
    obtain ⟨d, hd⟩ := hspan_f u₂ hu₂
    refine Subtype.ext ?_
    change B * (u₁.val + u₂.val) = 0
    rw [hc, hd, mul_add, mul_add, hBsingle, hBsingle, hBsingle]
    simp

end NotQuasiContinuous

/-! ## `UT m K` is not Ikeda–Nakayama, `1 < m`

DART's `PROP_000106` (Ikeda–Nakayama, `IsAnnSplitRing` elementwise).  `T_158` (Nicholson–Yousif,
*Quasi-Frobenius Rings*, Theorem 6.32) proves IN ⟹ quasi-continuous for **any** ring, so the very
same witness that refutes quasi-continuity (`exists_idempotent_pair_span_sup`,
`not_P_109_left_R_16`'s argument) already refutes Ikeda–Nakayama, without needing DART's own
`E_{22}`/`E_{22}+E_{12}` witnesses (which, on inspection, generate the *same* left ideal of
`T_m(K)` for every `m`, so cannot be the intended counterexample as literally read). -/

section NotIkedaNakayama

variable {K : Type*} [CommRing K] {m : ℕ}

/-- **`UT m K` is not an ann-split ring for `1 < m`**, hence (by `T_158`, contrapositive) not
Ikeda–Nakayama: the pair `e = E₁₁`, `f = E₁₁ + E₁₂` witnessing the failure of quasi-continuity
(`exists_idempotent_pair_span_sup`) already witnesses this, one step upstream. -/
theorem not_isAnnSplitRing_UT [Nontrivial K] (hm : 1 < m) : ¬ IsAnnSplitRing (UT m K) := by
  intro h
  obtain ⟨e, f, z, he, hf, hef, hz0, hzmem, hzann⟩ := exists_idempotent_pair_span_sup (K := K) hm
  obtain ⟨p, hp⟩ := isC3Ring_of_annSplit h e f he hf hef
  obtain ⟨u, huS, hgen⟩ := exists_idempotentGenerator_of_isCompl hp
  exact hz0 (by rw [← hgen z hzmem, hzann u huS])

/-- **`UT m K` is not (left) Ikeda–Nakayama for `1 < m`** (DART's `PROP_000106`). -/
theorem not_P_106_left_UT [Nontrivial K] (hm : 1 < m) : ¬ P_106.left (UT m K) :=
  fun h => not_isAnnSplitRing_UT hm (isAnnSplitRing_of_p106 h)

end NotIkedaNakayama

/-! ## `UT m K` is not (left) McCoy, `1 < m`

DART's `PROP_000156`.  A degree-`1` pair with matrix-unit coefficients works over *any* field (no
characteristic restriction, unlike DART's own char-`2`-specific `RING_000016` witness):
`f = C(e_{00}) + monomial 1 e_{01}`, `g = C(1 - e_{00}) + monomial 1 (-e_{01})` multiply to `0`,
and the two coefficients of `g` already have trivial common left annihilator: `1 - e_{00}` forces
every column but the `0`-th to vanish, and `e_{01}` forces the `0`-th column to vanish too. -/

section NotMcCoy

variable {K : Type*} [CommRing K] {m : ℕ}

/-- **`UT m K` is not (left) McCoy for `1 < m`** (DART's `PROP_000156`). -/
theorem not_P_156_left_UT [Nontrivial K] (hm : 1 < m) : ¬ P_156.left (UT m K) := by
  set i0 : Fin m := ⟨0, by omega⟩ with hi0
  set i1 : Fin m := ⟨1, hm⟩ with hi1
  have hne : i1 ≠ i0 := by
    intro heq
    have hval : (i1 : ℕ) = (i0 : ℕ) := congrArg Fin.val heq
    simp [hi0, hi1] at hval
  have hle : i0 ≤ i1 := by change (i0 : ℕ) ≤ (i1 : ℕ); simp [hi0, hi1]
  set e00 : UT m K := ⟨Matrix.single i0 i0 1, single_mem_UT le_rfl 1⟩ with he00
  set e01 : UT m K := ⟨Matrix.single i0 i1 1, single_mem_UT hle 1⟩ with he01
  have h1e : e00 * e00 = e00 := Subtype.ext (by
    change Matrix.single i0 i0 (1 : K) * Matrix.single i0 i0 1 = Matrix.single i0 i0 1
    rw [Matrix.single_mul_single_same, one_mul])
  have h2e : e00 * e01 = e01 := Subtype.ext (by
    change Matrix.single i0 i0 (1 : K) * Matrix.single i0 i1 1 = Matrix.single i0 i1 1
    rw [Matrix.single_mul_single_same, one_mul])
  have h3e : e01 * e00 = (0 : UT m K) := Subtype.ext (by
    change Matrix.single i0 i1 (1 : K) * Matrix.single i0 i0 1 = 0
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne _)
  have h4e : e01 * e01 = (0 : UT m K) := Subtype.ext (by
    change Matrix.single i0 i1 (1 : K) * Matrix.single i0 i1 1 = 0
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne _)
  have hoffdiagzero : e01.val i1 i1 = 0 :=
    Matrix.single_apply_of_col_ne i0 i1 hne 1
  have hdiagzero : e00.val i1 i1 = 0 :=
    Matrix.single_apply_of_row_ne (Ne.symm hne) i0 i1 1
  set f : Polynomial (UT m K) := Polynomial.C e00 + Polynomial.monomial 1 e01 with hfdef
  set g : Polynomial (UT m K) := Polynomial.C (1 - e00) + Polynomial.monomial 1 (-e01) with hgdef
  have he00ne : e00 ≠ (0 : UT m K) := by
    intro hc
    have h0 : e00.val i0 i0 = (0 : Matrix (Fin m) (Fin m) K) i0 i0 :=
      congrFun (congrFun (congrArg Subtype.val hc) i0) i0
    change Matrix.single i0 i0 (1 : K) i0 i0 = 0 at h0
    rw [Matrix.single_apply_same] at h0
    exact one_ne_zero h0
  have hfne : f ≠ 0 := by
    intro hc
    apply he00ne
    have h0 : f.coeff 0 = (0 : Polynomial (UT m K)).coeff 0 := by rw [hc]
    rwa [hfdef, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_monomial,
      Finsupp.single_apply, ite_eq_right (by norm_num), add_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h0
  have hgne : g ≠ 0 := by
    intro hc
    have h0 : g.coeff 0 = (0 : Polynomial (UT m K)).coeff 0 := by rw [hc]
    rw [hgdef, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_monomial,
      Finsupp.single_apply, ite_eq_right (by norm_num), add_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h0
    have h1 : (1 : Matrix (Fin m) (Fin m) K) i1 i1 - e00.val i1 i1
        = (0 : Matrix (Fin m) (Fin m) K) i1 i1 :=
      congrFun (congrFun (congrArg Subtype.val h0) i1) i1
    rw [Matrix.one_apply_eq, hdiagzero, Matrix.zero_apply, sub_zero] at h1
    exact one_ne_zero h1
  have hfg : f * g = 0 := by
    have ha : e00 * (1 - e00) = 0 := by rw [mul_sub, mul_one, h1e, sub_self]
    have hb : e00 * (-e01) = -e01 := by rw [mul_neg, h2e]
    have hc : e01 * (1 - e00) = e01 := by rw [mul_sub, mul_one, h3e, sub_zero]
    have hd : e01 * (-e01) = (0 : UT m K) := by rw [mul_neg, h4e, neg_zero]
    rw [hfdef, hgdef, add_mul, mul_add, mul_add, ← Polynomial.C_mul, Polynomial.C_mul_monomial,
      Polynomial.monomial_mul_C, Polynomial.monomial_mul_monomial, ha, hb, hc, hd, Polynomial.C_0,
      map_zero, zero_add, add_zero, ← map_add, neg_add_cancel, map_zero]
  intro h
  obtain ⟨r, hr0, hreq⟩ := h f g hfne hgne hfg
  apply hr0
  have hc0 : (Polynomial.C r * g).coeff 0 = r * (1 - e00) := by
    rw [hgdef, mul_add, ← Polynomial.C_mul, Polynomial.C_mul_monomial, Polynomial.coeff_add,
      Polynomial.coeff_C_zero, Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (by norm_num), add_zero]
  have hc1 : (Polynomial.C r * g).coeff 1 = r * (-e01) := by
    rw [hgdef, mul_add, ← Polynomial.C_mul, Polynomial.C_mul_monomial, Polynomial.coeff_add,
      Polynomial.coeff_C, Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_right (by norm_num), ite_eq_left rfl, zero_add]
  have hr1 : r * (1 - e00) = 0 := by rw [← hc0, hreq]; rfl
  have hr2 : r * e01 = 0 := by
    have hrneg : r * (-e01) = 0 := by rw [← hc1, hreq]; rfl
    rwa [mul_neg, neg_eq_zero] at hrneg
  refine Subtype.ext (funext fun p => funext fun q => ?_)
  change r.val p q = (0 : Matrix (Fin m) (Fin m) K) p q
  rw [Matrix.zero_apply]
  by_cases hq : q = i0
  · subst hq
    have h2 : (r.val * Matrix.single i0 i1 (1 : K)) p i1 = 0 :=
      congrFun (congrFun (congrArg Subtype.val hr2) p) i1
    rw [Matrix.mul_apply, Finset.sum_eq_single i0] at h2
    · rwa [Matrix.single_apply_same, mul_one] at h2
    · intro k _ hk
      rw [Matrix.single_apply_of_row_ne (Ne.symm hk) i1 i1 (1 : K), mul_zero]
    · intro hcon
      exact absurd (Finset.mem_univ i0) hcon
  · have h1 : (r.val * (1 - Matrix.single i0 i0 (1 : K))) p q = 0 :=
      congrFun (congrFun (congrArg Subtype.val hr1) p) q
    rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_zero
        (fun k _ => by
          by_cases hkq : k = i0
          · rw [hkq, Matrix.single_apply_of_col_ne i0 i0 (Ne.symm hq) (1 : K), mul_zero]
          · rw [Matrix.single_apply_of_row_ne (Ne.symm hkq) i0 q (1 : K), mul_zero])] at h1
    simpa using h1

end NotMcCoy

/-! ## `UT m K` is not right principally injective, `1 < m`

DART's `PROP_000095`.  `e_{01}` and `e_{11}` have the same right annihilator in `UT m K`
(`x ↦ e_{01} * x = 0` and `x ↦ e_{11} * x = 0` are both exactly "row `1` of `x` vanishes"), but
`e_{11}` is not a left multiple of `e_{01}`: a left multiple `C * e_{01}` is forced to vanish at
`(1, 1)` by upper-triangularity (`C`'s `(1, 0)` entry is below the diagonal), while `e_{11}`
itself is `1` there.  Via `P_95_iff` (mirrored to `(UT m K)ᵐᵒᵖ`), this refutes `PROP_000095` on
the right for any field. -/

section NotPInjective

variable {K : Type*} [CommRing K] {m : ℕ}

/-- **`UT m K` is not right principally injective for `1 < m`** (DART's `PROP_000095`, right
side). -/
theorem not_P_95_right_UT [Nontrivial K] (hm : 1 < m) : ¬ P_95.right (UT m K) := by
  set i0 : Fin m := ⟨0, by omega⟩ with hi0
  set i1 : Fin m := ⟨1, hm⟩ with hi1
  have hle : i0 ≤ i1 := by change (i0 : ℕ) ≤ (i1 : ℕ); simp [hi0, hi1]
  set e01 : UT m K := ⟨Matrix.single i0 i1 1, single_mem_UT hle 1⟩ with he01def
  set e11 : UT m K := ⟨Matrix.single i1 i1 1, single_mem_UT le_rfl 1⟩ with he11def
  have hkey : ∀ (j : Fin m) (hj : j ≤ i1) (y : UT m K),
      (⟨Matrix.single j i1 1, single_mem_UT hj 1⟩ : UT m K) * y = 0 ↔ y.val i1 = 0 := by
    intro j hj y
    constructor
    · intro h
      funext q
      have hq : (Matrix.single j i1 (1 : K) * y.val) j q = 0 :=
        congrFun (congrFun (congrArg Subtype.val h) j) q
      rw [Matrix.mul_apply, Finset.sum_eq_single i1] at hq
      · rwa [Matrix.single_apply_same, one_mul] at hq
      · intro k _ hk
        rw [Matrix.single_apply_of_col_ne j j (Ne.symm hk) (1 : K), zero_mul]
      · intro hcon
        exact absurd (Finset.mem_univ i1) hcon
    · intro h
      refine Subtype.ext (funext fun p => funext fun q => ?_)
      change (Matrix.single j i1 (1 : K) * y.val) p q = 0
      by_cases hp : p = j
      · rw [hp, Matrix.mul_apply, Finset.sum_eq_single i1]
        · rw [Matrix.single_apply_same, one_mul]; exact congrFun h q
        · intro k _ hk
          rw [Matrix.single_apply_of_col_ne j j (Ne.symm hk) (1 : K), zero_mul]
        · intro hcon
          exact absurd (Finset.mem_univ i1) hcon
      · rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by
          rw [Matrix.single_apply_of_row_ne (Ne.symm hp) i1 k (1 : K), zero_mul]
  have hann : ∀ y : UT m K, e01 * y = 0 ↔ e11 * y = 0 := fun y =>
    (hkey i0 hle y).trans (hkey i1 le_rfl y).symm
  have hnotmul : ¬ ∃ C : UT m K, e11 = C * e01 := by
    rintro ⟨C, hC⟩
    have h11 : (1 : K) = (C.val * Matrix.single i0 i1 (1 : K)) i1 i1 :=
      congrFun (congrFun (congrArg Subtype.val hC) i1) i1
    rw [Matrix.mul_apply, Finset.sum_eq_single i0] at h11
    · rw [Matrix.single_apply_same, mul_one] at h11
      exact one_ne_zero (h11.trans (C.property i1 i0 (by simp [hi0, hi1])))
    · intro k _ hk
      rw [Matrix.single_apply_of_row_ne (Ne.symm hk) i1 i1 (1 : K), mul_zero]
    · intro hcon
      exact absurd (Finset.mem_univ i0) hcon
  intro h
  have h' : P_95.left (UT m K)ᵐᵒᵖ := h
  rw [P_95_iff] at h'
  obtain ⟨c, hc⟩ := h' (MulOpposite.op e01) (MulOpposite.op e11) (fun x hx => by
    have hx' : e01 * x.unop = 0 := by
      have hu : (x * MulOpposite.op e01).unop = e01 * x.unop := by
        rw [MulOpposite.unop_mul, MulOpposite.unop_op]
      rw [← hu, hx, MulOpposite.unop_zero]
    have hy' : e11 * x.unop = 0 := (hann x.unop).mp hx'
    have hu2 : (x * MulOpposite.op e11).unop = 0 := by
      rw [MulOpposite.unop_mul, MulOpposite.unop_op]; exact hy'
    exact (MulOpposite.unop_eq_zero_iff _).mp hu2)
  apply hnotmul
  refine ⟨c.unop, ?_⟩
  have h1 := congrArg MulOpposite.unop hc
  rwa [MulOpposite.unop_op, MulOpposite.unop_mul, MulOpposite.unop_op] at h1

end NotPInjective

/-! ## Counting the entries: `UT m K ≃ₗ[K] (UTIndex m → K)`

Shared infrastructure for `R_13`/`R_14`/`R_16`'s cardinality and finite-dimensionality cells.
`UTIndex m` is the set of upper-triangular grid positions `(i, j)` with `i ≤ j`, of which there
are exactly `m * (m + 1) / 2` (`card_UTIndex`). Reading off the entries of `M ∈ UT m K` at these
positions is a `K`-linear equivalence `entryEquiv` onto `UTIndex m → K`, which gives at once:
`Module.Finite K (UT m K)` (`instModuleFiniteUT`), the cardinality `natCard_UT_eq` when `K` is
finite, and (via `Module.Finite` + `IsArtinianRing.of_finite`) that `UT m K` is Artinian for any
field `K` (`isArtinianRing_UT`), which in turn gives classical Krull dimension `0`
(`DartLean.RadicalShape`/`ClassicalKrullDimension`'s `ringClassicalKrullDim_eq_zero_of_isArtinianRing`). -/

section Count

variable {K : Type*} [CommRing K] {m : ℕ}

/-- The upper-triangular index set: pairs `(i, j) : Fin m × Fin m` with `i ≤ j`. -/
abbrev UTIndex (m : ℕ) := {p : Fin m × Fin m // p.1 ≤ p.2}

/-- Scalar multiplication on `UT m K`, inherited pointwise from `Matrix`. -/
instance instSMulUT : SMul K (UT m K) :=
  ⟨fun c M => ⟨c • M.val, fun i j hij => by simp [M.property i j hij]⟩⟩

@[simp] theorem smul_val (c : K) (M : UT m K) : (c • M).val = c • M.val := rfl

/-- `UT m K` is a `K`-module, pulled back along the (injective) inclusion into `Matrix`. -/
instance instModuleUT : Module K (UT m K) :=
  Function.Injective.module K
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    Subtype.val_injective (fun _ _ => rfl)

instance instIsScalarTowerUT : IsScalarTower K (UT m K) (UT m K) := by
  refine ⟨fun c x y => Subtype.ext ?_⟩
  change c • x.val * y.val = c • (x.val * y.val)
  rw [Matrix.smul_mul]

/-- Reading off the entries of an upper triangular matrix at the upper-triangular positions. -/
def toEntries (M : UT m K) : UTIndex m → K := fun p => M.val p.val.1 p.val.2

/-- Assembling an upper-triangular matrix from a function on the upper-triangular positions. -/
def ofEntries (v : UTIndex m → K) : UT m K :=
  ⟨Matrix.of fun i j => if h : i ≤ j then v ⟨(i, j), h⟩ else 0, fun i j hij => by
    have hnle : ¬ i ≤ j := by
      simp only [Fin.le_iff_val_le_val]
      omega
    simp only [Matrix.of_apply, dite_eq_right hnle]⟩

theorem ofEntries_toEntries (M : UT m K) : ofEntries (toEntries M) = M := by
  refine Subtype.ext (funext fun i => funext fun j => ?_)
  by_cases h : i ≤ j
  · simp [ofEntries, toEntries, h]
  · have hM := M.property i j (by omega)
    simp [ofEntries, toEntries, h, hM]

theorem toEntries_ofEntries (v : UTIndex m → K) : toEntries (ofEntries v) = v := by
  funext p
  simp [ofEntries, toEntries, p.property]

/-- **The counting equivalence**: `UT m K` is `K`-linearly equivalent to the space of functions
on the `m * (m + 1) / 2` upper-triangular positions. -/
def entryEquiv (m : ℕ) (K : Type*) [CommRing K] : UT m K ≃ₗ[K] (UTIndex m → K) where
  toFun := toEntries
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ofEntries
  left_inv := ofEntries_toEntries
  right_inv := toEntries_ofEntries

instance instModuleFiniteUT : Module.Finite K (UT m K) :=
  Module.Finite.equiv (entryEquiv m K).symm

/-- **There are exactly `m * (m + 1) / 2` upper-triangular positions.** -/
theorem card_UTIndex (m : ℕ) : Nat.card (UTIndex m) = m * (m + 1) / 2 := by
  classical
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (α := Fin m) (β := Fin m) (· ≤ ·)),
    Fintype.card_sigma]
  have hj : ∀ i : Fin m, Fintype.card {j : Fin m // i ≤ j} = m - (i : ℕ) := by
    intro i
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun j : Fin m => i ≤ j) = Finset.Ici i := by
      ext j
      simp [Finset.mem_Ici]
    rw [hset, Fin.card_Ici]
  rw [Finset.sum_congr rfl fun i _ => hj i]
  rw [Fin.sum_univ_eq_sum_range (fun i => m - i)]
  have hreflect : ∑ i ∈ Finset.range m, (m - i) = ∑ i ∈ Finset.range m, (i + 1) := by
    conv_lhs => rw [← Finset.sum_range_reflect (fun i => m - i) m]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    omega
  rw [hreflect]
  have hdouble : ∀ n : ℕ, (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  have hd := hdouble m
  generalize hN : m * (m + 1) = N at hd ⊢
  omega

/-- **DART's cardinality for `UT m K`**: `q ^ (m * (m + 1) / 2)` where `q = Nat.card K`. -/
theorem natCard_UT_eq [Finite K] (m : ℕ) :
    Nat.card (UT m K) = Nat.card K ^ (m * (m + 1) / 2) := by
  rw [Nat.card_congr (entryEquiv m K).toEquiv, Nat.card_fun, card_UTIndex]

/-- **DART's cardinality for `UT m K`, as a `Cardinal`**: `#K ^ (m * (m + 1) / 2)`. -/
theorem card_UT_eq [Finite K] (m : ℕ) :
    Cardinal.mk (UT m K) = Cardinal.mk K ^ (m * (m + 1) / 2) := by
  rw [← Nat.cast_card, natCard_UT_eq, Nat.cast_pow, Nat.cast_card]

end Count

/-- **`UT m K` is Artinian, for any field `K`.** -/
theorem isArtinianRing_UT (m : ℕ) (K : Type*) [Field K] : IsArtinianRing (UT m K) :=
  IsArtinianRing.of_finite K (UT m K)

/-! ## `PROP_000006`/`PROP_000096`: nilpotent ideals of `UT m K` lie in the Jacobson radical

Shared infrastructure for `R_13`/`R_14`/`R_16`'s `PROP_000006` (semiprimitive, which fails) and
`PROP_000096` (quasi-duo, which holds): the strictly upper triangular part `Band 1` is a nilpotent
ideal, hence lies in `Ring.jacobson (UT m K)` — witnessed elementwise via
`TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left` and `IsNilpotent.isUnit_one_add`. -/

section Jacobson

variable {K : Type*} [CommRing K] {m : ℕ}

/-- A strictly upper triangular element of `UT m K` is nilpotent (unconditionally, no
reducedness needed — contrast `isNilpotent_iff_diagHom_eq_zero`, which needs `IsReduced K` for
the converse direction). -/
theorem isNilpotent_of_band_one {M : UT m K} (h : Band 1 M.val) : IsNilpotent M :=
  ⟨m, Subtype.ext (pow_eq_zero_of_band_one h)⟩

/-- **Every strictly upper triangular element of `UT m K` lies in the Jacobson radical.** -/
theorem mem_jacobson_of_band_one {x : UT m K} (hx : Band 1 x.val) :
    x ∈ Ring.jacobson (UT m K) := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  refine IsNilpotent.isUnit_one_add ?_
  exact isNilpotent_of_band_one ((y.property : Band 0 y.val).mul hx)

/-- **`Ring.jacobson (UT m K) ≠ ⊥` for `1 < m`.**  Witness: the off-diagonal matrix unit
`e_{00,01}`, strictly upper triangular hence in the radical, and nonzero since `K` is
nontrivial. Shared witness for `PROP_000006` ("semiprimitive"), which fails. -/
theorem jacobson_ne_bot_UT [Nontrivial K] (hm : 1 < m) : Ring.jacobson (UT m K) ≠ ⊥ := by
  set i0 : Fin m := ⟨0, by omega⟩ with hi0
  set i1 : Fin m := ⟨1, hm⟩ with hi1
  have hlt : (i0 : ℕ) < (i1 : ℕ) := by simp [hi0, hi1]
  set x : UT m K := ⟨Matrix.single i0 i1 1, single_mem_UT hlt.le 1⟩ with hxdef
  have hband : Band 1 x.val := by
    intro a b hab
    by_cases hai : a = i0
    · by_cases hbi : b = i1
      · exfalso; subst hai; subst hbi; omega
      · exact Matrix.single_apply_of_col_ne i0 a (Ne.symm hbi) 1
    · exact Matrix.single_apply_of_row_ne (Ne.symm hai) i1 b 1
  have hxne : x ≠ 0 := by
    intro hc
    have h3 : x.val i0 i1 = 0 := congrFun (congrFun (congrArg Subtype.val hc) i0) i1
    have hx01 : x.val i0 i1 = 1 := show Matrix.single i0 i1 (1 : K) i0 i1 = 1 from Matrix.single_apply_same i0 i1 1
    rw [hx01] at h3
    exact one_ne_zero h3
  exact (Submodule.ne_bot_iff _).mpr ⟨x, mem_jacobson_of_band_one hband, hxne⟩

end Jacobson

/-! ## `PROP_000032`: `UT m K` is not semicommutative, for `1 < m`

Shared witness: `a = e_{00}`, `b = e_{11}` (both idempotent), with `a * b = 0`, but
`a * e_{01} * b = e_{01} ≠ 0`. -/

section Semicommutative

variable {K : Type*} [CommRing K] {m : ℕ}

/-- **`UT m K` is not semicommutative for `1 < m`.**  Shared witness for `PROP_000032`. -/
theorem not_forall_semicommutative [Nontrivial K] (hm : 1 < m) :
    ¬ ∀ a b : UT m K, a * b = 0 → ∀ x : UT m K, a * x * b = 0 := by
  intro h
  set i0 : Fin m := ⟨0, by omega⟩ with hi0
  set i1 : Fin m := ⟨1, hm⟩ with hi1
  have hle : i0 ≤ i1 := by change (i0 : ℕ) ≤ (i1 : ℕ); simp [hi0, hi1]
  have hne : i1 ≠ i0 := fun hc => absurd (congrArg Fin.val hc) (by simp [hi0, hi1])
  set a : UT m K := ⟨Matrix.single i0 i0 1, single_mem_UT (le_refl i0) 1⟩ with hadef
  set b : UT m K := ⟨Matrix.single i1 i1 1, single_mem_UT (le_refl i1) 1⟩ with hbdef
  set x : UT m K := ⟨Matrix.single i0 i1 1, single_mem_UT hle 1⟩ with hxdef
  have hab : a * b = 0 := Subtype.ext (Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hne) _)
  have hax : a * x = x := by
    refine Subtype.ext ?_
    change Matrix.single i0 i0 (1 : K) * Matrix.single i0 i1 1 = Matrix.single i0 i1 1
    rw [Matrix.single_mul_single_same, one_mul]
  have hxb : x * b = x := by
    refine Subtype.ext ?_
    change Matrix.single i0 i1 (1 : K) * Matrix.single i1 i1 1 = Matrix.single i0 i1 1
    rw [Matrix.single_mul_single_same, one_mul]
  have hcontra := h a b hab x
  rw [hax, hxb] at hcontra
  have h1 : x.val = (0 : Matrix (Fin m) (Fin m) K) := congrArg Subtype.val hcontra
  have h2 : x.val i0 i1 = 0 := by rw [h1]; rfl
  have hx01 : x.val i0 i1 = 1 := show Matrix.single i0 i1 (1 : K) i0 i1 = 1 from Matrix.single_apply_same i0 i1 1
  rw [hx01] at h2
  exact one_ne_zero h2

end Semicommutative

/-! ## `PROP_000163`: `UT m K` is involutive, via the antidiagonal reflection

`antiT` (`## The anti-transpose` above) is already an anti-automorphism of `UT m K` onto
*itself* — not just onto the opposite ring, since `Matrix (Fin m) (Fin m) K`'s antidiagonal
reflection lands back in the same matrix type. Packaging it as a `Star` gives a `StarRing`
structure directly. -/

section Involutive

variable {K : Type*} [CommRing K] {m : ℕ}

instance instStarUT : Star (UT m K) := ⟨fun M => ⟨antiT M.val, antiT_mem_UT M.property⟩⟩

@[simp] theorem star_val (M : UT m K) : (star M).val = antiT M.val := rfl

instance instStarRingUT : StarRing (UT m K) where
  star_involutive M := Subtype.ext (antiT_antiT M.val)
  star_mul M N := Subtype.ext (antiT_mul M.val N.val)
  star_add M N := Subtype.ext (antiT_add M.val N.val)

end Involutive

/-! ## `PROP_000076`: `UT m K` is not uniserial, for `1 < m`

Shared witness (`R_14`'s only cell in this family): the two left ideals `Ideal.span {e_{00}}` and
`Ideal.span {e_{01}}` are incomparable. -/

section NotUniserial

variable {K : Type*} [CommRing K] {m : ℕ}

/-- **`UT m K` is not uniserial for `1 < m`**: `span {e_{00}}` and `span {e_{01}}` are
incomparable left ideals. -/
theorem not_forall_le_UT [Nontrivial K] (hm : 1 < m) :
    ¬ ∀ I J : Ideal (UT m K), I ≤ J ∨ J ≤ I := by
  intro h
  set i0 : Fin m := ⟨0, by omega⟩ with hi0
  set i1 : Fin m := ⟨1, hm⟩ with hi1
  have hi0first : ∀ i : Fin m, i0 ≤ i := fun _ => Nat.zero_le _
  have hle : i0 ≤ i1 := hi0first i1
  have hi0i1 : i0 ≠ i1 := fun hc => absurd (congrArg Fin.val hc) (by simp [hi0, hi1])
  set a : UT m K := ⟨Matrix.single i0 i0 1, single_mem_UT (le_refl i0) 1⟩ with hadef
  set x : UT m K := ⟨Matrix.single i0 i1 1, single_mem_UT hle 1⟩ with hxdef
  -- every element of `R * a` (resp. `R * x`) is `single i0 i0 c` (resp. `single i0 i1 c`)
  have hspan_a : ∀ y : UT m K, y ∈ Ideal.span {a} → ∃ c : K, y.val = Matrix.single i0 i0 c := by
    intro y hy
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨r.val i0 i0, by rw [← hr]; exact mul_single_first hi0first⟩
  have hspan_x : ∀ y : UT m K, y ∈ Ideal.span {x} → ∃ c : K, y.val = Matrix.single i0 i1 c := by
    intro y hy
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨r.val i0 i0, by rw [← hr]; exact mul_single_first hi0first⟩
  rcases h (Ideal.span {a}) (Ideal.span {x}) with hle' | hle'
  · obtain ⟨c, hc⟩ := hspan_x a (hle' (Ideal.mem_span_singleton_self a))
    have h1 : a.val i0 i0 = Matrix.single i0 i1 c i0 i0 := congrFun (congrFun hc i0) i0
    have ha00 : a.val i0 i0 = 1 := show Matrix.single i0 i0 (1 : K) i0 i0 = 1 from Matrix.single_apply_same i0 i0 1
    rw [ha00, Matrix.single_apply_of_col_ne i0 i0 hi0i1.symm c] at h1
    exact one_ne_zero h1
  · obtain ⟨c, hc⟩ := hspan_a x (hle' (Ideal.mem_span_singleton_self x))
    have h1 : x.val i0 i1 = Matrix.single i0 i0 c i0 i1 := congrFun (congrFun hc i0) i1
    have hx01 : x.val i0 i1 = 1 := show Matrix.single i0 i1 (1 : K) i0 i1 = 1 from Matrix.single_apply_same i0 i1 1
    rw [hx01, Matrix.single_apply_of_col_ne i0 i0 hi0i1 c] at h1
    exact one_ne_zero h1

end NotUniserial

/-! ## The ideal lattice of `UT m K`, and DART's `DIM_000002` (composition length)

The composition length of `T_m(K)` over itself is `m(m+1)/2`, DART's recorded value for
`RING_000013`, `RING_000014` and `RING_000016`.  It is obtained here **without** exhibiting a
composition series, by squeezing `Order.krullDim (Ideal (UT m K))` between two bounds:

* **Upper bound.**  `K` acts on `UT m K` through the scalar matrices, so every *left ideal* is in
  particular a `K`-subspace (`IsScalarTower K (UT m K) (UT m K)`), i.e. the ideal lattice embeds
  in the subspace lattice.  Hence `ℓ_{UT m K}(UT m K) ≤ ℓ_K(UT m K) = dim_K (UT m K) = m(m+1)/2`,
  the last step being the counting equivalence `entryEquiv`.

* **Lower bound.**  An explicit chain of `m(m+1)/2 + 1` left ideals.  Enumerate the
  upper-triangular slots column by column and, inside a column, from the top down: the slot
  `(a, b)` gets the index `slotPos a b = tri b + a`.  Then `headIdeal t`, the matrices supported
  on the slots of index `< t`, is a **left** ideal for every `t` — left multiplication by an
  upper triangular matrix rewrites row `a` as a combination of the rows `c ≥ a`, so it only ever
  moves an entry *up* inside its own column, and `slotPos` is increasing in the row index at a
  fixed column.  The chain `headIdeal 0 = ⊥ < headIdeal 1 < ⋯ < headIdeal (tri m) = ⊤` is strict
  because `slotPos` is a bijection onto `Fin (tri m)`, so each step gains exactly one matrix unit.
-/

section Length

/-! ### The triangular numbers and the slot enumeration -/

/-- `tri n = 0 + 1 + ⋯ + n`, spelled as a binomial coefficient so that `tri_succ` and `tri_mono`
come straight from `Nat.choose`. -/
def tri (n : ℕ) : ℕ := (n + 1).choose 2

theorem tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  rw [tri, tri, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, Nat.add_comm]

theorem tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b :=
  Nat.choose_le_choose 2 (by omega)

theorem tri_eq (n : ℕ) : tri n = n * (n + 1) / 2 := by
  rw [tri, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

variable {m : ℕ}

/-- The index of the upper-triangular slot `(a, b)` in the enumeration that runs through the
columns from left to right and, inside a column, from the top down. -/
def slotPos (a b : Fin m) : ℕ := tri (b : ℕ) + (a : ℕ)

theorem slotPos_le_slotPos {a a' b : Fin m} (h : (a : ℕ) ≤ (a' : ℕ)) :
    slotPos a b ≤ slotPos a' b := Nat.add_le_add_left h _

theorem tri_le_slotPos (a b : Fin m) : tri (b : ℕ) ≤ slotPos a b := Nat.le_add_right _ _

theorem slotPos_lt_tri_succ {a b : Fin m} (hab : a ≤ b) : slotPos a b < tri ((b : ℕ) + 1) := by
  have h : (a : ℕ) ≤ (b : ℕ) := hab
  rw [tri_succ]
  simp only [slotPos]
  omega

/-- Every slot index is `< tri m`: the last slot is `(m - 1, m - 1)`, of index `tri m - 1`. -/
theorem slotPos_lt (a b : Fin m) : slotPos a b < tri m := by
  have ha := a.isLt
  have hb := b.isLt
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : tri (b : ℕ) ≤ tri k := tri_mono (by omega)
  have h2 : tri (k + 1) = tri k + (k + 1) := tri_succ k
  simp only [slotPos]
  omega

/-- The slot enumeration is injective on the upper-triangular slots: `tri b ≤ slotPos a b <
tri (b + 1)` pins down the column, and then the row. -/
theorem slotPos_inj {a b a' b' : Fin m} (hab : a ≤ b) (hab' : a' ≤ b')
    (h : slotPos a b = slotPos a' b') : a = a' ∧ b = b' := by
  have hb : (b : ℕ) = (b' : ℕ) := by
    by_contra hne
    rcases Nat.lt_or_ge (b : ℕ) (b' : ℕ) with hlt | hge
    · have h1 := slotPos_lt_tri_succ hab
      have h2 : tri ((b : ℕ) + 1) ≤ tri (b' : ℕ) := tri_mono (by omega)
      have h3 := tri_le_slotPos a' b'
      omega
    · have hlt : (b' : ℕ) < (b : ℕ) := by omega
      have h1 := slotPos_lt_tri_succ hab'
      have h2 : tri ((b' : ℕ) + 1) ≤ tri (b : ℕ) := tri_mono (by omega)
      have h3 := tri_le_slotPos a b
      omega
  refine ⟨Fin.ext ?_, Fin.ext hb⟩
  simp only [slotPos, hb] at h
  omega

/-- The slot enumeration hits every index `< tri m`: it is an injection between two finite types
of the same cardinality (`card_UTIndex`). -/
theorem exists_slotPos_eq {t : ℕ} (ht : t < tri m) :
    ∃ a b : Fin m, a ≤ b ∧ slotPos a b = t := by
  classical
  have hcard : Fintype.card (UTIndex m) = Fintype.card (Fin (tri m)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_UTIndex, tri_eq]
  have hinj : Function.Injective
      (fun p : UTIndex m => (⟨slotPos p.val.1 p.val.2, slotPos_lt _ _⟩ : Fin (tri m))) := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ hh
    obtain ⟨h1, h2⟩ := slotPos_inj hab hab' (congrArg Fin.val hh)
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    exact ⟨h1, h2⟩
  obtain ⟨p, hp⟩ :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2 ⟨t, ht⟩
  exact ⟨p.val.1, p.val.2, p.property, congrArg Fin.val hp⟩

/-! ### The staircase chain of left ideals -/

variable {K : Type*} [Field K]

/-- `headIdeal t`: the upper triangular matrices supported on the slots of index `< t`.  This is
a **left** ideal: `(A * M) a b = ∑_c A a c * M c b` only involves the entries of `M` in rows
`c ≥ a` of the same column `b`, and `slotPos c b ≥ slotPos a b`. -/
def headIdeal (t : ℕ) : Ideal (UT m K) where
  carrier := {M | ∀ a b : Fin m, t ≤ slotPos a b → M.val a b = 0}
  add_mem' := fun {M N} hM hN a b hab => by
    have h : (M + N).val a b = M.val a b + N.val a b := rfl
    rw [h, hM a b hab, hN a b hab, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun A M hM a b hab => by
    have h : (A • M).val a b = (A.val * M.val) a b := rfl
    rw [h, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : (c : ℕ) < (a : ℕ)
    · rw [A.property a c (by omega), zero_mul]
    · rw [hM c b (hab.trans (slotPos_le_slotPos (by omega))), mul_zero]

theorem mem_headIdeal {t : ℕ} {M : UT m K} :
    M ∈ (headIdeal t : Ideal (UT m K)) ↔ ∀ a b : Fin m, t ≤ slotPos a b → M.val a b = 0 :=
  Iff.rfl

theorem headIdeal_mono {t t' : ℕ} (h : t ≤ t') :
    (headIdeal t : Ideal (UT m K)) ≤ headIdeal t' :=
  fun _ hM a b hab => hM a b (h.trans hab)

theorem headIdeal_zero : (headIdeal 0 : Ideal (UT m K)) = ⊥ := by
  refine le_antisymm (fun M hM => ?_) bot_le
  rw [Submodule.mem_bot]
  refine Subtype.ext ?_
  ext a b
  exact hM a b (Nat.zero_le _)

theorem headIdeal_tri : (headIdeal (tri m) : Ideal (UT m K)) = ⊤ :=
  eq_top_iff.mpr fun _ _ a b hab => absurd hab (Nat.not_le.mpr (slotPos_lt a b))

/-- **Each step of the staircase is strict**: the matrix unit sitting at the slot of index `t`
lies in `headIdeal (t + 1)` but not in `headIdeal t`. -/
theorem headIdeal_lt_succ {t : ℕ} (ht : t < tri m) :
    (headIdeal t : Ideal (UT m K)) < headIdeal (t + 1) := by
  obtain ⟨a, b, hab, hpos⟩ := exists_slotPos_eq ht
  refine lt_of_le_of_ne (headIdeal_mono (Nat.le_succ t)) fun heq => ?_
  have hE : (⟨Matrix.single a b (1 : K), single_mem_UT hab 1⟩ : UT m K)
      ∈ (headIdeal (t + 1) : Ideal (UT m K)) := by
    intro a' b' h
    by_cases h1 : a' = a
    · by_cases h2 : b' = b
      · exfalso
        rw [h1, h2] at h
        omega
      · exact Matrix.single_apply_of_col_ne a a' (Ne.symm h2) 1
    · exact Matrix.single_apply_of_row_ne (Ne.symm h1) b b' 1
  rw [← heq] at hE
  have h0 := hE a b (le_of_eq hpos.symm)
  rw [show (⟨Matrix.single a b (1 : K), single_mem_UT hab 1⟩ : UT m K).val a b
      = Matrix.single a b (1 : K) a b from rfl, Matrix.single_apply_same] at h0
  exact one_ne_zero h0

/-- The strict chain `headIdeal 0 < headIdeal 1 < ⋯ < headIdeal (tri m)` of left ideals. -/
def headSeries (m : ℕ) (K : Type*) [Field K] : LTSeries (Ideal (UT m K)) where
  length := tri m
  toFun i := headIdeal (i : ℕ)
  step i := headIdeal_lt_succ i.isLt

/-! ### The composition length -/

/-- **`ℓ(UT m K) = m(m+1)/2` over itself** — DART's `DIM_000002` for the whole upper triangular
family, on the left. -/
theorem length_UT_eq (m : ℕ) (K : Type*) [Field K] :
    Module.length (UT m K) (UT m K) = ((m * (m + 1) / 2 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have h := Submodule.length_le_length_restrictScalars (R := UT m K) (M := UT m K) K ⊤
    rw [Module.length_top, Submodule.restrictScalars_top, Module.length_top] at h
    refine h.trans (le_of_eq ?_)
    classical
    rw [Module.length_eq_finrank K (UT m K), (entryEquiv m K).finrank_eq,
      Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, card_UTIndex]
  · rw [← WithBot.coe_le_coe, Module.coe_length]
    have h := Order.LTSeries.length_le_krullDim (headSeries m K)
    simpa [headSeries, tri_eq] using h

/-- **`ℓ((UT m K)ᵐᵒᵖ) = m(m+1)/2`** — the same cell on the right, transported along the
antidiagonal reflection `antiEquivOp`, which is a ring isomorphism `UT m K ≃+* (UT m K)ᵐᵒᵖ` and
hence an order isomorphism of the two ideal lattices. -/
theorem length_op_UT_eq (m : ℕ) (K : Type*) [Field K] :
    Module.length (UT m K)ᵐᵒᵖ (UT m K)ᵐᵒᵖ = ((m * (m + 1) / 2 : ℕ) : ℕ∞) := by
  have hiso : Module.length (UT m K)ᵐᵒᵖ (UT m K)ᵐᵒᵖ = Module.length (UT m K) (UT m K) := by
    apply WithBot.coe_injective
    rw [Module.coe_length, Module.coe_length]
    exact Order.krullDim_eq_of_orderIso (antiEquivOp m K).idealComapOrderIso
  rw [hiso, length_UT_eq]

end Length

/-! ## The ideal lattice of `UT m K` inside a single column

`UT m K` decomposes as a direct sum of its **columns** `colIdeal j = R e_{jj}`, and each column is
a *uniserial* left module: the left ideals contained in `colIdeal j` are exactly the "flags"
`colFlag j i` (column `j`, rows `< i`), linearly ordered by `i`.  This is the whole structural
input for DART's `PROP_000077` (serial) and `PROP_000070` (hereditary) on the family:

* `exists_colFlag_of_le_colIdeal` — the classification, hence `le_total_of_le_colIdeal`;
* `iSupIndep_colIdeal` / `iSup_colIdeal_eq_top` — the column decomposition of `R`;
* `projective_colFlag` — every column flag is a *retract of `R`*, via right multiplication by the
  (not necessarily upper triangular!) matrix units `e_{j l}`, `e_{l j}` that shuttle column `j`
  to column `l` and back;
* `projective_ideal_UT` — **every** left ideal is projective, by filtering an arbitrary left ideal
  `I` by the column-tail ideals `I ⊓ tailIdeal k` and splitting off one column at a time.
-/

section Columns

variable {K : Type*} [Field K] {m : ℕ}

/-- `colFlag j i`: the upper triangular matrices supported in column `j`, in the rows `< i`.
A left ideal for the same reason `headIdeal` is: `(A * M) a b` only involves entries of `M` in
rows `c ≥ a` of the column `b`. -/
def colFlag (j : Fin m) (i : ℕ) : Ideal (UT m K) where
  carrier := {M | ∀ a b : Fin m, ¬ (b = j ∧ (a : ℕ) < i) → M.val a b = 0}
  add_mem' := fun {M N} hM hN a b hab => by
    have h : (M + N).val a b = M.val a b + N.val a b := rfl
    rw [h, hM a b hab, hN a b hab, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun A M hM a b hab => by
    have h : (A • M).val a b = (A.val * M.val) a b := rfl
    rw [h, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : (c : ℕ) < (a : ℕ)
    · rw [A.property a c (by omega), zero_mul]
    · rw [hM c b (fun hcon => hab ⟨hcon.1, by omega⟩), mul_zero]

theorem mem_colFlag {j : Fin m} {i : ℕ} {M : UT m K} :
    M ∈ (colFlag j i : Ideal (UT m K)) ↔
      ∀ a b : Fin m, ¬ (b = j ∧ (a : ℕ) < i) → M.val a b = 0 := Iff.rfl

theorem colFlag_mono {j : Fin m} {i i' : ℕ} (h : i ≤ i') :
    (colFlag j i : Ideal (UT m K)) ≤ colFlag j i' :=
  fun _ hM a b hab => hM a b (fun hcon => hab ⟨hcon.1, lt_of_lt_of_le hcon.2 h⟩)

theorem colFlag_zero {j : Fin m} : (colFlag j 0 : Ideal (UT m K)) = ⊥ := by
  refine le_antisymm (fun M hM => ?_) bot_le
  rw [Submodule.mem_bot]
  refine Subtype.ext ?_
  ext a b
  exact hM a b (fun hcon => absurd hcon.2 (Nat.not_lt_zero _))

/-- Column `j` in full: `colIdeal j = R e_{jj}`. -/
def colIdeal (j : Fin m) : Ideal (UT m K) := colFlag j m

/-- Past the diagonal there is nothing left to gain: `colFlag j i ≤ colFlag j (j + 1)` for every
`i`, because an upper triangular matrix has no entries below the diagonal to begin with. -/
theorem colFlag_le_colFlag_diag {j : Fin m} {i : ℕ} :
    (colFlag j i : Ideal (UT m K)) ≤ colFlag j ((j : ℕ) + 1) := by
  intro M hM a b hab
  by_cases hbj : b = j
  · have hlt : ¬ ((a : ℕ) < (j : ℕ) + 1) := fun h => hab ⟨hbj, h⟩
    rw [hbj]
    exact M.property a j (by omega)
  · exact hM a b (fun hcon => hbj hcon.1)

theorem colFlag_eq_colIdeal {j : Fin m} {i : ℕ} (h : m ≤ i) :
    (colFlag j i : Ideal (UT m K)) = colIdeal j :=
  le_antisymm (fun _ hM a b hab => hM a b fun hcon => hab ⟨hcon.1, a.isLt⟩) (colFlag_mono h)

/-- **Classification of the left ideals inside one column**: every left ideal contained in
`colFlag j i` is `colFlag j i'` for some `i' ≤ i`.  Downward induction on `i`: either the ideal
already fits inside `colFlag j (i - 1)`, or it contains an element whose column `j` has a nonzero
entry in row `i - 1`, and then row operations generate all of `colFlag j i`. -/
theorem exists_colFlag_eq {j : Fin m} :
    ∀ (i : ℕ) (J : Ideal (UT m K)), J ≤ colFlag j i → ∃ i', J = colFlag j i' := by
  intro i
  induction i with
  | zero =>
    intro J hJ
    exact ⟨0, le_antisymm hJ (by rw [colFlag_zero]; exact bot_le)⟩
  | succ i ih =>
    intro J hJ
    by_cases hle : J ≤ colFlag j i
    · exact ih J hle
    refine ⟨i + 1, le_antisymm hJ ?_⟩
    obtain ⟨M, hMJ, hM⟩ : ∃ M ∈ J, M ∉ (colFlag j i : Ideal (UT m K)) := by
      by_contra hcon
      push Not at hcon
      exact hle hcon
    rw [mem_colFlag] at hM
    push Not at hM
    obtain ⟨a, b, hab, hne⟩ := hM
    have hMflag : M ∈ (colFlag j (i + 1) : Ideal (UT m K)) := hJ hMJ
    have hbj : b = j ∧ (a : ℕ) < i + 1 := by
      by_contra hcon
      exact hne (hMflag a b hcon)
    obtain ⟨hbeq, halt⟩ := hbj
    have hai : (a : ℕ) = i := le_antisymm (by omega) (hab hbeq)
    have hc0 : M.val a j ≠ 0 := by rw [← hbeq]; exact hne
    intro N hN
    have hNC : ∀ p q : Fin m, ¬ (q = j ∧ (p : ℕ) < i + 1) → N.val p q = 0 := hN
    have hMC : ∀ p q : Fin m, ¬ (q = j ∧ (p : ℕ) < i + 1) → M.val p q = 0 := hMflag
    have hCut : Matrix.of (fun p q : Fin m => if q = a then N.val p j / M.val a j else 0)
        ∈ UT m K := by
      intro p q hpq
      simp only [Matrix.of_apply]
      by_cases hqa : q = a
      · have hpb : N.val p j = 0 := by
          refine hNC p j (fun _ => ?_)
          have hlt : (q : ℕ) < (p : ℕ) := hpq
          rw [hqa] at hlt
          omega
        simp [hqa, hpb]
      · simp [hqa]
    have hprod : (⟨_, hCut⟩ : UT m K) * M = N := by
      refine Subtype.ext ?_
      change Matrix.of (fun p q : Fin m => if q = a then N.val p j / M.val a j else 0) * M.val = N.val
      ext p q
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · have hev : Matrix.of (fun p q : Fin m => if q = a then N.val p j / M.val a j else 0) p a
            = N.val p j / M.val a j := by simp
        rw [hev]
        by_cases hqj : q = j
        · rw [hqj, div_mul_cancel₀ _ hc0]
        · rw [hMC a q (fun hcon => hqj hcon.1), hNC p q (fun hcon => hqj hcon.1), mul_zero]
      · intro d _ hd
        simp [hd]
      · intro h
        exact absurd (Finset.mem_univ a) h
    rw [← hprod]
    exact J.smul_mem _ hMJ

theorem exists_colFlag_of_le_colIdeal {j : Fin m} {J : Ideal (UT m K)} (hJ : J ≤ colIdeal j) :
    ∃ i, J = colFlag j i :=
  exists_colFlag_eq m J hJ

/-- **Each column of `UT m K` is uniserial**: any two left ideals inside `colIdeal j` are
comparable.  This is DART's "whose submodules are linearly ordered" for `PROP_000077`. -/
theorem le_total_of_le_colIdeal {j : Fin m} {J L : Ideal (UT m K)}
    (hJ : J ≤ colIdeal j) (hL : L ≤ colIdeal j) : J ≤ L ∨ L ≤ J := by
  obtain ⟨i, rfl⟩ := exists_colFlag_of_le_colIdeal hJ
  obtain ⟨i', rfl⟩ := exists_colFlag_of_le_colIdeal hL
  rcases le_total i i' with h | h
  · exact Or.inl (colFlag_mono h)
  · exact Or.inr (colFlag_mono h)

/-! ### The column decomposition -/

/-- The matrices whose `j`-th column vanishes. -/
def offColIdeal (j : Fin m) : Ideal (UT m K) where
  carrier := {M | ∀ a : Fin m, M.val a j = 0}
  add_mem' := fun {M N} hM hN a => by
    have h : (M + N).val a j = M.val a j + N.val a j := rfl
    rw [h, hM a, hN a, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := fun A M hM a => by
    have h : (A • M).val a j = (A.val * M.val) a j := rfl
    rw [h, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [hM c, mul_zero]

theorem colIdeal_le_offColIdeal {j j' : Fin m} (h : j' ≠ j) :
    (colIdeal j' : Ideal (UT m K)) ≤ offColIdeal j :=
  fun _ hM a => hM a j (fun hcon => h hcon.1.symm)

theorem colIdeal_inf_offColIdeal {j : Fin m} :
    (colIdeal j ⊓ offColIdeal j : Ideal (UT m K)) = ⊥ := by
  refine le_antisymm (fun M hM => ?_) bot_le
  rw [Submodule.mem_bot]
  refine Subtype.ext ?_
  ext a b
  by_cases hb : b = j
  · rw [hb]; exact hM.2 a
  · exact hM.1 a b (fun hcon => hb hcon.1)

/-- **The columns are independent.** -/
theorem iSupIndep_colIdeal : iSupIndep (fun j : Fin m => (colIdeal j : Ideal (UT m K))) := by
  intro j
  rw [disjoint_iff]
  refine le_antisymm ?_ bot_le
  refine le_trans (inf_le_inf_left _ (iSup₂_le fun j' h => colIdeal_le_offColIdeal h)) ?_
  exact le_of_eq colIdeal_inf_offColIdeal

/-- **The columns span.** -/
theorem iSup_colIdeal_eq_top : (⨆ j : Fin m, (colIdeal j : Ideal (UT m K))) = ⊤ := by
  refine top_le_iff.mp fun M _ => ?_
  have hsum : M = ∑ j : Fin m, M * (⟨Matrix.single j j (1 : K), single_mem_UT le_rfl 1⟩ : UT m K) := by
    refine Subtype.ext ?_
    have hcoe : ((∑ j : Fin m,
        M * (⟨Matrix.single j j (1 : K), single_mem_UT le_rfl 1⟩ : UT m K)) : UT m K).val
        = ∑ j : Fin m, M.val * Matrix.single j j (1 : K) :=
      map_sum (UT m K).subtype
        (fun j => M * (⟨Matrix.single j j (1 : K), single_mem_UT le_rfl 1⟩ : UT m K)) Finset.univ
    rw [hcoe]
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro d _ hd
      simp [Ne.symm hd]
    · intro h
      exact absurd (Finset.mem_univ b) h
  rw [hsum]
  refine Submodule.sum_mem _ fun j _ => ?_
  refine Submodule.mem_iSup_of_mem j ?_
  intro a b hab
  have hbj : b ≠ j := fun h => hab ⟨h, a.isLt⟩
  simp [hbj]

/-- **The seriality data of `UT m K`** in the form `PROP_000077` asks for, transported to an
arbitrary index type in an arbitrary universe. -/
theorem serial_data_UT (m : ℕ) (K : Type*) [Field K] {ι : Type*} (e : ι ≃ Fin m) :
    ∃ f : ι → Ideal (UT m K), iSupIndep f ∧ (⨆ i, f i) = ⊤ ∧
      ∀ (i : ι) (J L : Ideal (UT m K)), J ≤ f i → L ≤ f i → J ≤ L ∨ L ≤ J := by
  refine ⟨fun i => colIdeal (e i), iSupIndep_colIdeal.comp e.injective, ?_, ?_⟩
  · rw [← iSup_colIdeal_eq_top]
    exact e.iSup_comp (g := fun j => (colIdeal j : Ideal (UT m K)))
  · exact fun i J L hJ hL => le_total_of_le_colIdeal hJ hL

/-! ### Every left ideal is projective -/

/-- Right multiplication by a fixed element, as a map of **left** modules. -/
def mulRightHom (X : UT m K) : UT m K →ₗ[UT m K] UT m K where
  toFun M := M * X
  map_add' _ _ := add_mul _ _ _
  map_smul' A M := by simp [smul_eq_mul, mul_assoc]

/-- **Every column flag is projective**: right multiplication by `e_{j l}` retracts it onto
`R e_{ll}`, and right multiplication by `e_{l j}` puts it back — both operations keep matrices
upper triangular on the relevant subspaces even though `e_{j l}` itself is *not* upper
triangular. -/
theorem projective_colFlag (j : Fin m) (i : ℕ) :
    Module.Projective (UT m K) ↥(colFlag j i : Ideal (UT m K)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [colFlag_zero]
    exact Module.Projective.of_split
      (0 : ↥(⊥ : Ideal (UT m K)) →ₗ[UT m K] UT m K) 0 (by ext x)
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hlj : min i' (j : ℕ) ≤ (j : ℕ) := min_le_right _ _
  set l : ℕ := min i' (j : ℕ) with hl
  set l' : Fin m := ⟨l, lt_of_le_of_lt hlj j.isLt⟩ with hl'
  have hEq : (colFlag j (i' + 1) : Ideal (UT m K)) = colFlag j (l + 1) := by
    rcases le_or_gt i' (j : ℕ) with h | h
    · rw [hl, min_eq_left h]
    · rw [hl, min_eq_right h.le]
      exact le_antisymm colFlag_le_colFlag_diag (colFlag_mono (by omega))
  rw [hEq]
  have hlval : (l' : ℕ) = l := rfl
  -- the two shuttling matrices
  have hFmem : ∀ N : UT m K, N ∈ (colFlag j (l + 1) : Ideal (UT m K)) →
      N.val * Matrix.single j l' (1 : K) ∈ UT m K := by
    intro N hN x y hxy
    by_cases hy : y = l'
    · rw [hy, Matrix.mul_single_apply_same, mul_one]
      refine hN x j (fun hcon => ?_)
      have : (y : ℕ) < (x : ℕ) := hxy
      rw [hy] at this
      omega
    · simp [hy]
  have hGmem : ∀ A : UT m K, A.val * Matrix.single l' j (1 : K) ∈ UT m K := by
    intro A x y hxy
    by_cases hy : y = j
    · rw [hy, Matrix.mul_single_apply_same, mul_one]
      refine A.property x l' ?_
      have : (y : ℕ) < (x : ℕ) := hxy
      rw [hy] at this
      omega
    · simp [hy]
  have hGflag : ∀ A : UT m K,
      (⟨A.val * Matrix.single l' j (1 : K), hGmem A⟩ : UT m K)
        ∈ (colFlag j (l + 1) : Ideal (UT m K)) := by
    intro A x y hxy
    change (A.val * Matrix.single l' j (1 : K)) x y = 0
    by_cases hy : y = j
    · rw [hy, Matrix.mul_single_apply_same, mul_one]
      refine A.property x l' ?_
      have hnot : ¬ ((x : ℕ) < l + 1) := fun h => hxy ⟨hy, h⟩
      omega
    · simp [hy]
  refine Module.Projective.of_split
    (M := UT m K)
    { toFun := fun N => ⟨N.val.val * Matrix.single j l' (1 : K), hFmem N.val N.property⟩
      map_add' := fun N N' => Subtype.ext (by
        change (N.val.val + N'.val.val) * _ = N.val.val * _ + N'.val.val * _
        rw [Matrix.add_mul])
      map_smul' := fun A N => Subtype.ext (by
        change (A.val * N.val.val) * _ = A.val * (N.val.val * _)
        rw [Matrix.mul_assoc]) }
    { toFun := fun A => ⟨⟨A.val * Matrix.single l' j (1 : K), hGmem A⟩, hGflag A⟩
      map_add' := fun A A' => Subtype.ext (Subtype.ext (by
        change (A.val + A'.val) * _ = A.val * _ + A'.val * _
        rw [Matrix.add_mul]))
      map_smul' := fun A B => Subtype.ext (Subtype.ext (by
        change (A.val * B.val) * _ = A.val * (B.val * _)
        rw [Matrix.mul_assoc])) } ?_
  refine LinearMap.ext fun N => Subtype.ext (Subtype.ext ?_)
  change N.val.val * Matrix.single j l' (1 : K) * Matrix.single l' j (1 : K) = N.val.val
  rw [Matrix.mul_assoc, Matrix.single_mul_single_same, mul_one]
  ext x y
  by_cases hy : y = j
  · rw [hy, Matrix.mul_single_apply_same, mul_one]
  · rw [Matrix.mul_single_apply_of_ne (hbj := hy)]
    exact (N.property x y (fun hcon => hy hcon.1)).symm

/-- The matrices supported in the columns `≥ k`. -/
def tailIdeal (k : ℕ) : Ideal (UT m K) where
  carrier := {M | ∀ a b : Fin m, (b : ℕ) < k → M.val a b = 0}
  add_mem' := fun {M N} hM hN a b hb => by
    have h : (M + N).val a b = M.val a b + N.val a b := rfl
    rw [h, hM a b hb, hN a b hb, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun A M hM a b hb => by
    have h : (A • M).val a b = (A.val * M.val) a b := rfl
    rw [h, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [hM c b hb, mul_zero]

theorem tailIdeal_zero : (tailIdeal 0 : Ideal (UT m K)) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ hb => absurd hb (Nat.not_lt_zero _)

theorem tailIdeal_eq_bot {k : ℕ} (h : m ≤ k) : (tailIdeal k : Ideal (UT m K)) = ⊥ := by
  refine le_antisymm (fun M hM => ?_) bot_le
  rw [Submodule.mem_bot]
  refine Subtype.ext ?_
  ext a b
  exact hM a b (lt_of_lt_of_le b.isLt h)

/-- **`UT m K` is left hereditary** (DART `PROP_000070`): every left ideal is projective.

Filter an arbitrary left ideal `I` by the column tails: `I = I ⊓ tailIdeal 0 ⊇ I ⊓ tailIdeal 1
⊇ ⋯ ⊇ I ⊓ tailIdeal m = 0`.  Right multiplication by `e_{kk}` maps `I ⊓ tailIdeal k` onto a left
ideal of column `k` — projective by `projective_colFlag` — with kernel exactly
`I ⊓ tailIdeal (k + 1)`, so the extension splits and one column peels off at a time. -/
theorem projective_ideal_UT (I : Ideal (UT m K)) : Module.Projective (UT m K) I := by
  have hbotproj : ∀ J : Ideal (UT m K), J = ⊥ → Module.Projective (UT m K) ↥J := by
    rintro J rfl
    exact Module.Projective.of_split
      (0 : ↥(⊥ : Ideal (UT m K)) →ₗ[UT m K] UT m K) 0 (by ext x)
  have key : ∀ d k : ℕ, m ≤ k + d → Module.Projective (UT m K) ↥(I ⊓ tailIdeal k) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      exact hbotproj _ (by rw [tailIdeal_eq_bot (by omega), inf_bot_eq])
    | succ d ih =>
      intro k hk
      rcases Nat.lt_or_ge k m with hkm | hkm
      · set j : Fin m := ⟨k, hkm⟩ with hj
        have hjval : (j : ℕ) = k := by rw [hj]
        set Ejj : UT m K := ⟨Matrix.single j j (1 : K), single_mem_UT le_rfl 1⟩ with hEjj
        set E : Ideal (UT m K) := I ⊓ tailIdeal k with hE
        set f : ↥E →ₗ[UT m K] UT m K := (mulRightHom Ejj).comp E.subtype with hf
        have hfapp : ∀ x : ↥E, (f x).val = x.val.val * Matrix.single j j (1 : K) := fun _ => rfl
        -- the image sits inside column `j`
        have hrange : LinearMap.range f ≤ colIdeal j := by
          rintro y ⟨x, rfl⟩ a b hab
          have hbj : b ≠ j := fun h => hab ⟨h, a.isLt⟩
          rw [hfapp x]
          simp [hbj]
        obtain ⟨i0, hi0⟩ := exists_colFlag_of_le_colIdeal hrange
        have hQ : Module.Projective (UT m K) ↥(LinearMap.range f) := by
          rw [hi0]; exact projective_colFlag _ _
        -- the kernel is the next stage of the filtration
        have hkereq : LinearMap.ker f = Submodule.comap E.subtype (I ⊓ tailIdeal (k + 1)) := by
          ext x
          constructor
          · intro hx
            have hx' : x.val.val * Matrix.single j j (1 : K) = 0 := by
              have := congrArg Subtype.val hx
              rw [hfapp x] at this
              exact this
            refine ⟨x.property.1, fun a b hb => ?_⟩
            rcases Nat.lt_or_ge (b : ℕ) k with h | h
            · exact x.property.2 a b h
            · have hbj : b = j := Fin.ext (by omega)
              have := congrFun (congrFun hx' a) b
              rw [hbj, Matrix.mul_single_apply_same, mul_one] at this
              rw [hbj]
              exact this
          · intro hx
            refine Subtype.ext ?_
            rw [hfapp x]
            ext a b
            by_cases hbj : b = j
            · rw [hbj, Matrix.mul_single_apply_same, mul_one]
              exact hx.2 a j (by omega)
            · rw [Matrix.mul_single_apply_of_ne (hbj := hbj)]
              rfl
        have hle : (I ⊓ tailIdeal (k + 1) : Ideal (UT m K)) ≤ E :=
          inf_le_inf_left _ (fun M hM a b hb => hM a b (by omega))
        have hker : Module.Projective (UT m K) ↥(LinearMap.ker f) := by
          rw [hkereq]
          have hih := ih (k + 1) (by omega)
          exact Module.Projective.of_equiv' (Submodule.comapSubtypeEquivOfLe hle).symm
        -- split the surjection onto the image
        obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict
          (LinearMap.id : ↥(LinearMap.range f) →ₗ[UT m K] ↥(LinearMap.range f))
          f.surjective_rangeRestrict
        have hsec : ∀ y : ↥(LinearMap.range f), f.rangeRestrict (s y) = y :=
          fun y => congrFun (congrArg DFunLike.coe hs) y
        have hmem : ∀ x : ↥E,
            (LinearMap.id - s.comp f.rangeRestrict : ↥E →ₗ[UT m K] ↥E) x
              ∈ LinearMap.ker f := by
          intro x
          have h1 : f (s (f.rangeRestrict x)) = f x := congrArg Subtype.val (hsec _)
          change f (x - s (f.rangeRestrict x)) = 0
          rw [map_sub, h1, sub_self]
        refine Module.Projective.of_split
          (M := ↥(LinearMap.ker f) × ↥(LinearMap.range f))
          (((LinearMap.id - s.comp f.rangeRestrict : ↥E →ₗ[UT m K] ↥E).codRestrict
            (LinearMap.ker f) hmem).prod f.rangeRestrict)
          ((LinearMap.ker f).subtype.coprod s) ?_
        refine LinearMap.ext fun x => ?_
        change ((x - s (f.rangeRestrict x)) : ↥E) + s (f.rangeRestrict x) = x
        abel
      · exact hbotproj _ (by rw [tailIdeal_eq_bot hkm, inf_bot_eq])
  have h := key m 0 (by omega)
  rwa [tailIdeal_zero, inf_top_eq] at h

end Columns

/-! ## `PROP_000081` (Kasch): `UT m K` is never Kasch, on either side

DART's own reason for `RING_000013`/`RING_000014`/`RING_000016` lacking Kasch (both sides) is
literal: *"Maximal left ideal consisting of matrices with zero bottom row has right annihilator
zero."*  The left ideal in question is exactly the kernel of "evaluate the last diagonal entry" —
upper triangularity forces the rest of the bottom row to vanish once the diagonal entry does, so
"bottom row zero" and "`(m-1,m-1)` entry zero" cut out the same set: no room for a nonzero right
annihilator, since a matrix unit `e_{0p}` picking out any nonzero entry `a_{pq}` of `a` already
lies in the ideal (its own `(m-1,m-1)` entry vanishes, `0 ≠ m-1`) and `e_{0p} * a` is nonzero at
`(0,q)`. -/

section Kasch

universe v

variable {K : Type v} [Field K] {m : ℕ}

/-- The ring homomorphism reading off the `i`-th diagonal entry of an upper triangular matrix. -/
def diagEvalHom (m : ℕ) (K : Type*) [Field K] (i : Fin m) : UT m K →+* K :=
  (Pi.evalRingHom (fun _ : Fin m => K) i).comp (diagHom m K)

theorem diagEvalHom_apply (i : Fin m) (A : UT m K) : diagEvalHom m K i A = A.val i i := rfl

/-- **`diagEvalHom` is surjective**: the diagonal matrix unit `e_{ii}·c` witnesses every value. -/
theorem diagEvalHom_surjective (i : Fin m) : Function.Surjective (diagEvalHom m K i) :=
  fun c => ⟨⟨Matrix.single i i c, single_mem_UT le_rfl c⟩, Matrix.single_apply_same i i c⟩

/-- **The kernel of `diagEvalHom i` is a maximal left ideal** — the comap of the maximal ideal
`⊥` of the field `K` along the surjection `diagEvalHom i`. -/
theorem isMaximal_comap_diagEvalHom (i : Fin m) :
    (Ideal.comap (diagEvalHom m K i) (⊥ : Ideal K)).IsMaximal := by
  have := Ideal.bot_isMaximal (K := K)
  exact Ideal.comap_isMaximal_of_surjective _ (diagEvalHom_surjective i)

/-- **`UT m K` is never left Kasch**, for any field `K` and `1 < m`.  DART's own witness for
`RING_000013`/`RING_000014`/`RING_000016`: the maximal left ideal of matrices with zero bottom row
has zero right annihilator. -/
theorem not_P_81_left_UT (hm : 1 < m) : ¬ P_81.left (UT m K) := by
  intro h
  set i0 : Fin m := ⟨m - 1, by omega⟩ with hi0
  obtain ⟨a, ha0, hann⟩ :=
    P81.forall_isMaximal_ann_of_p81 h _ (isMaximal_comap_diagEvalHom (K := K) i0)
  have ha1 : a.val ≠ 0 := fun hc => ha0 (Subtype.ext hc)
  have hex : ∃ p q, a.val p q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ha1 (Matrix.ext hcon)
  obtain ⟨p, q, hpq⟩ := hex
  set i1 : Fin m := ⟨0, by omega⟩ with hi1
  have hi1p : i1 ≤ p := by
    change (0 : ℕ) ≤ (p : ℕ)
    exact Nat.zero_le _
  set x : UT m K := ⟨Matrix.single i1 p 1, single_mem_UT hi1p 1⟩ with hxdef
  have hne : i1 ≠ i0 := by
    simp only [hi1, hi0, ne_eq, Fin.mk.injEq]
    omega
  have hxmem : x ∈ Ideal.comap (diagEvalHom m K i0) (⊥ : Ideal K) := by
    change diagEvalHom m K i0 x ∈ (⊥ : Ideal K)
    rw [Submodule.mem_bot, diagEvalHom_apply]
    exact Matrix.single_apply_of_row_ne hne p i0 1
  have hxa : (x * a).val i1 q = a.val p q := by
    change (x.val * a.val) i1 q = a.val p q
    rw [hxdef]
    rw [Matrix.single_mul_apply_same, one_mul]
  have hxane : x * a ≠ 0 := by
    intro hc
    apply hpq
    have h0 : (x * a).val i1 q = 0 := by
      have hval := congrArg Subtype.val hc
      exact congrFun (congrFun hval i1) q
    rw [hxa] at h0
    exact h0
  exact hxane (hann x hxmem)

/-- **`UT m K` is never right Kasch**, for any field `K` and `1 < m`: transported from
`not_P_81_left_UT` along the anti-automorphism `UT m K ≃+* (UT m K)ᵐᵒᵖ`. -/
theorem not_P_81_right_UT (hm : 1 < m) : ¬ P_81.right (UT m K) := fun h =>
  not_P_81_left_UT hm (P_81.well_defined (antiEquivOp m K).symm h)

end Kasch

end UpperTri

end DartLean
