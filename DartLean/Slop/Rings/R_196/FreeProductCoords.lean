module

public import DartLean.Slop.Rings.R_196.Specialize
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

/-! # `R_196`: free-product coordinates for `W = V ⊔ V`

`B = ℚ[𝓜]` with `𝓜 = ⟨a, c⟩⁺ ∗ ℤ_{d₂} ∗ F(d₁, a', c', d₁', d₂')` (a free product of a free monoid,
an infinite cyclic group and a free group). The map `h : A8 → B`,
`X ↦ [[d₁, a], [c, c d₁⁻¹ a + d₂]]` (and the same with the primed letters), inverts `X` and `X'`,
so it extends to `Φ : W → B`, with `Φ(y₁₁) = d₁⁻¹(1 + g)`, `g = a d₂⁻¹ c d₁⁻¹`.

* `h` is injective: in any member `D`, the substitution `ρ : B → D`
  (`a ↦ x₁₂`, `c ↦ x₂₁`, `d₁ ↦ x₁₁`, `d₂ ↦ x₂₂ − x₂₁x₁₁⁻¹x₁₂`, …) has `ρ ∘ h = φ`.
* `ν(m)` = number of negative `d₂`-syllables of the reduced word of `m`. Then `ν(g m) = ν m + 1`
  for every `m`, while `h(A8)` is supported on `ν = 0`. Hence `(1 + g) v ∈ h(A8)·…` forces
  `v = 0`, giving **`y₁₁ W ∩ F = 0`** (`eq_zero_of_Y00_mul_eq_toW`). Transpose and the row swap
  give `W y₁₁ ∩ F = 0` and `y₁₂ W ∩ F = 0`.
-/

open Matrix Monoid MulOpposite

namespace DartLean

universe u

open FreeField R196

namespace R_196

namespace FPC

/-! ### The monoid -/

/-- Indices of the three free factors. -/
inductive Idx
  | A
  | D
  | G
  deriving DecidableEq

/-- The factors: `⟨a, c⟩⁺`, `ℤ_{d₂}`, `F(d₁, a', c', d₁', d₂')`. -/
abbrev Fac : Idx → Type
  | .A => FreeMonoid (Fin 2)
  | .D => Multiplicative ℤ
  | .G => FreeGroup (Fin 5)

instance instMonoidFac : (i : Idx) → Monoid (Fac i)
  | .A => inferInstanceAs (Monoid (FreeMonoid (Fin 2)))
  | .D => inferInstanceAs (Monoid (Multiplicative ℤ))
  | .G => inferInstanceAs (Monoid (FreeGroup (Fin 5)))

instance instDecEqFac : (i : Idx) → DecidableEq (Fac i)
  | .A => fun a b => decidable_of_iff (a.toList = b.toList) FreeMonoid.ext_iff.symm
  | .D => inferInstanceAs (DecidableEq (Multiplicative ℤ))
  | .G => inferInstanceAs (DecidableEq (FreeGroup (Fin 5)))

/-- The free product `𝓜`. -/
abbrev Mon : Type := CoprodI Fac

/-- A letter of `⟨a, c⟩⁺`. -/
def letA (k : Fin 2) : Fac .A := FreeMonoid.of k

/-- `d₂ ^ n`. -/
def letD (n : ℤ) : Fac .D := Multiplicative.ofAdd n

/-- A letter of the free group factor. -/
def letG (k : Fin 5) : Fac .G := FreeGroup.of k

/-- The inverse of a letter of the free group factor. -/
def letGi (k : Fin 5) : Fac .G := (FreeGroup.of k)⁻¹

/-! ### The syllable count `ν` -/

/-- Is a syllable a negative power of `d₂`? -/
def negD : (i : Idx) → Fac i → Bool
  | .A, _ => false
  | .D, x => decide (Multiplicative.toAdd (x : Multiplicative ℤ) < 0)
  | .G, _ => false

theorem negD_one : ∀ i : Idx, negD i 1 = false
  | .A => rfl
  | .D => by simp [negD]
  | .G => rfl

open CoprodI

/-- Number of negative `d₂`-syllables of a reduced word. -/
def νw (w : Word Fac) : ℕ := w.toList.countP fun l => negD l.1 l.2

theorem νw_empty : νw (Word.empty : Word Fac) = 0 := rfl

theorem νw_rcons {i : Idx} (p : Word.Pair Fac i) :
    νw (Word.rcons p) = (if negD i p.head then 1 else 0) + νw p.tail := by
  unfold Word.rcons
  split_ifs with h1 h2 h2
  · rw [h1, negD_one] at h2; exact absurd h2 (by simp)
  · simp
  · simp [νw, Word.cons, h2, add_comm]
  · simp [νw, Word.cons, h2]

theorem νw_eq_pair (i : Idx) (w : Word Fac) :
    νw w = (if negD i (Word.equivPair i w).head then 1 else 0) +
      νw (Word.equivPair i w).tail := by
  conv_lhs => rw [← (Word.equivPair i).symm_apply_apply w]
  rw [Word.equivPair_symm, νw_rcons]

theorem νw_smul {i : Idx} (m : Fac i) (w : Word Fac) :
    νw (CoprodI.of m • w) = (if negD i (m * (Word.equivPair i w).head) then 1 else 0) +
      νw (Word.equivPair i w).tail := by
  rw [Word.of_smul_def, νw_rcons]

theorem νw_smul_A (m : Fac .A) (w : Word Fac) : νw (CoprodI.of m • w) = νw w := by
  rw [νw_smul, νw_eq_pair .A w]; simp [negD]

theorem νw_smul_G (m : Fac .G) (w : Word Fac) : νw (CoprodI.of m • w) = νw w := by
  rw [νw_smul, νw_eq_pair .G w]; simp [negD]

/-- Prepending a positive power of `d₂` to a word without negative `d₂`-syllables. -/
theorem νw_smul_D_pos {n : ℤ} (hn : 0 ≤ n) {w : Word Fac} (hw : νw w = 0) :
    νw (CoprodI.of (letD n) • w) = 0 := by
  rw [νw_eq_pair .D w] at hw
  rw [νw_smul]
  have ht : νw (Word.equivPair Idx.D w).tail = 0 := by omega
  have hh : negD .D (Word.equivPair Idx.D w).head = false := by
    by_contra hc; simp [hc] at hw
  rw [ht, add_zero]
  generalize (Word.equivPair Idx.D w).head = x at hh ⊢
  have key : negD .D (letD n * x) = false := by
    have h1 : ¬ (Multiplicative.toAdd (x : Multiplicative ℤ) < 0) := by
      simpa [negD] using hh
    change decide (Multiplicative.toAdd (letD n * x : Multiplicative ℤ) < 0) = false
    have : Multiplicative.toAdd (letD n * x : Multiplicative ℤ) =
        n + Multiplicative.toAdd (x : Multiplicative ℤ) := rfl
    rw [this, decide_eq_false_iff_not]; omega
  rw [key]; rfl

theorem fstIdx_smul_A (k : Fin 2) (w : Word Fac) :
    (CoprodI.of (letA k) • w).fstIdx = some .A := by
  rw [Word.of_smul_def, Word.rcons]
  split_ifs with h
  · have := congrArg (fun w => (FreeMonoid.toList w).length) h
    simp [letA] at this
  · exact Word.fstIdx_cons _ _ _ _

theorem νw_smul_D_neg {w : Word Fac} (hw : w.fstIdx ≠ some .D) :
    νw (CoprodI.of (letD (-1)) • w) = νw w + 1 := by
  rw [νw_smul, Word.equivPair_eq_of_fstIdx_ne hw]
  simp [negD, letD, add_comm]

/-! ### Letters of `𝓜` and `ν` on `𝓜` -/

theorem smul_injective_of_mul_eq_one {i : Idx} {x y : Fac i} (h : y * x = 1) :
    Function.Injective (fun w : Word Fac => CoprodI.of x • w) := fun w w' e => by
  have := congrArg (fun z => CoprodI.of y • z) e
  simpa only [← mul_smul, ← map_mul, h, map_one, one_smul] using this

theorem smul_injective_A (k : Fin 2) :
    Function.Injective (fun w : Word Fac => CoprodI.of (letA k) • w) := fun w w' e => by
  simp only [Word.of_smul_def] at e
  have e' := Word.rcons_inj e
  have hh : letA k * (Word.equivPair Idx.A w).head = letA k * (Word.equivPair Idx.A w').head :=
    congrArg (fun p : Word.Pair Fac Idx.A => p.head) e'
  have ht := congrArg (fun p : Word.Pair Fac Idx.A => p.tail) e'
  simp only at ht
  have hh' : (Word.equivPair Idx.A w).head = (Word.equivPair Idx.A w').head :=
    mul_left_cancel (a := (letA k : FreeMonoid (Fin 2))) hh
  exact (Word.equivPair Idx.A).injective (Word.Pair.ext hh' ht)

/-- `ν` on `𝓜`: via the reduced word. -/
def ν (m : Mon) : ℕ := νw (Word.equiv (M := Fac) m)

theorem equiv_mul (x m : Mon) :
    Word.equiv (M := Fac) (x * m) = x • Word.equiv (M := Fac) m := by
  change (x * m) • (Word.empty : Word Fac) = x • (m • (Word.empty : Word Fac))
  rw [mul_smul]

theorem ν_one : ν 1 = 0 := by
  simp [ν, Word.equiv, νw_empty]

/-- `a`, `c`. -/
abbrev ma (k : Fin 2) : Mon := CoprodI.of (letA k)
/-- `d₂ ^ n`. -/
abbrev md (n : ℤ) : Mon := CoprodI.of (letD n)
/-- Free group letters. -/
abbrev mg (k : Fin 5) : Mon := CoprodI.of (letG k)
/-- Inverse free group letters. -/
abbrev mgi (k : Fin 5) : Mon := CoprodI.of (letGi k)

/-- `g = a d₂⁻¹ c d₁⁻¹`. -/
abbrev gg : Mon := ma 0 * md (-1) * ma 1 * mgi 0

theorem ν_ma_mul (k : Fin 2) (m : Mon) : ν (ma k * m) = ν m := by
  rw [ν, equiv_mul, νw_smul_A]; rfl

theorem ν_ofG_mul (x : Fac .G) (m : Mon) : ν (CoprodI.of x * m) = ν m := by
  rw [ν, equiv_mul, νw_smul_G]; rfl

theorem ν_md_mul {n : ℤ} (hn : 0 ≤ n) {m : Mon} (hm : ν m = 0) : ν (md n * m) = 0 := by
  rw [ν, equiv_mul]; exact νw_smul_D_pos hn hm

theorem ν_gg_mul (m : Mon) : ν (gg * m) = ν m + 1 := by
  rw [ν, equiv_mul, mul_smul, mul_smul, mul_smul, νw_smul_A,
    νw_smul_D_neg (by rw [fstIdx_smul_A]; simp), νw_smul_A, νw_smul_G]
  rfl

theorem gg_mul_injective : Function.Injective (fun m : Mon => gg * m) := by
  intro m m' e
  apply Word.equiv.injective
  have e' := congrArg (Word.equiv (M := Fac)) e
  simp only [equiv_mul, mul_smul] at e'
  have h1 := smul_injective_A 0 e'
  have h2 := smul_injective_of_mul_eq_one (x := letD (-1)) (y := letD 1) rfl h1
  have h3 := smul_injective_A 1 h2
  exact smul_injective_of_mul_eq_one (x := letGi 0) (y := letG 0) (by simp [letG, letGi]) h3

/-! ### The algebra `B = ℚ[𝓜]` and the `ν = 0` part -/

/-- `B = ℚ[𝓜]`. -/
abbrev B : Type := MonoidAlgebra ℚ Mon

/-- The monomial `x`. -/
noncomputable abbrev sg (x : Mon) : B := MonoidAlgebra.single x 1

/-- Elements of `B` supported on `ν = 0`. -/
def Psub : Submodule ℚ B where
  carrier := {b | ∀ n, b.coeff n ≠ 0 → ν n = 0}
  zero_mem' n h := absurd rfl h
  add_mem' {x y} hx hy n h := by
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    by_cases hx0 : x.coeff n = 0
    · exact hy n (by rw [hx0, zero_add] at h; exact h)
    · exact hx n hx0
  smul_mem' c x hx n h := by
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply] at h
    exact hx n fun h0 => h (by rw [h0, smul_zero])

theorem single_mem_Psub {n : Mon} (hn : ν n = 0) (r : ℚ) : MonoidAlgebra.single n r ∈ Psub := by
  intro k hk
  classical
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hk
  split_ifs at hk with h
  · exact h ▸ hn
  · exact absurd rfl hk

theorem single_mul_mem_Psub {x : Mon} (hx : ∀ m, ν m = 0 → ν (x * m) = 0) (r : ℚ) {b : B}
    (hb : b ∈ Psub) : MonoidAlgebra.single x r * b ∈ Psub := by
  rw [← MonoidAlgebra.sum_coeff_single b, Finsupp.sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MonoidAlgebra.single_mul_single]
  exact single_mem_Psub (hx m (hb m (Finsupp.mem_support_iff.mp hm))) _

/-- **The `ν`-count**: if `(1 + g) v` is supported on `ν = 0`, then `v = 0`. -/
theorem eq_zero_of_one_add_gg_mul_mem {v : B} (hv : (1 + sg gg) * v ∈ Psub) : v = 0 := by
  classical
  by_contra hne
  have hsupp : v.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h; exact hne (MonoidAlgebra.coeff_injective (by rw [h]; rfl))
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image _ ν hsupp
  have hc : ((1 + sg gg) * v).coeff (gg * m₀) = v.coeff m₀ := by
    rw [add_mul, one_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      MonoidAlgebra.coeff_single_mul_eq_mul_coeff m₀
        (fun m' _ => ⟨fun h => gg_mul_injective h, fun h => h ▸ rfl⟩), one_mul]
    have : v.coeff (gg * m₀) = 0 := by
      by_contra h0
      have := hmax _ (Finsupp.mem_support_iff.mpr h0)
      rw [ν_gg_mul] at this; omega
    rw [this, zero_add]
  have := hv (gg * m₀) (by rw [hc]; exact Finsupp.mem_support_iff.mp hm₀)
  rw [ν_gg_mul] at this; omega

/-! ### The coordinate map `h : A8 → B` and `Φ : W → B` -/

theorem sg_mul_sg (x y : Mon) : sg x * sg y = sg (x * y) := by
  rw [MonoidAlgebra.single_mul_single, one_mul]

theorem sg_one : sg 1 = 1 := rfl

theorem sg_mul_sg_eq_one {i : Idx} {x y : Fac i} (h : x * y = 1) :
    sg (CoprodI.of x) * sg (CoprodI.of y) = 1 := by
  rw [sg_mul_sg, ← map_mul, h, map_one, sg_one]

/-- The inverse of `[[D₁, A], [C, C D₁⁻¹ A + D₂]]`, in any ring. -/
theorem inv_two {S : Type*} [Ring S] {D1 D1i A C D2 D2i : S} (h1 : D1 * D1i = 1)
    (h1' : D1i * D1 = 1) (h2 : D2 * D2i = 1) (h2' : D2i * D2 = 1) :
    !![D1i + D1i * A * D2i * C * D1i, -(D1i * A * D2i); -(D2i * C * D1i), D2i] *
        !![D1, A; C, C * D1i * A + D2] = 1 ∧
      !![D1, A; C, C * D1i * A + D2] *
        !![D1i + D1i * A * D2i * C * D1i, -(D1i * A * D2i); -(D2i * C * D1i), D2i] = 1 := by
  constructor
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp only [mul_add, add_mul, neg_mul, mul_assoc, h1', h2', mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp only [mul_add, add_mul, mul_neg, ← mul_assoc, h1, h2, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_assoc]

/-- Generator images: `X ↦ [[d₁, a], [c, c d₁⁻¹ a + d₂]]`, `X' ↦ [[d₁', a'], [c', c' d₁'⁻¹ a' + d₂']]`. -/
noncomputable def gB : Fin 8 → B :=
  ![sg (mg 0), sg (ma 0), sg (ma 1), sg (ma 1) * sg (mgi 0) * sg (ma 0) + sg (md 1),
    sg (mg 3), sg (mg 1), sg (mg 2), sg (mg 2) * sg (mgi 3) * sg (mg 1) + sg (mg 4)]

/-- `h : A8 → B`. -/
noncomputable def hB : A8 →+* B := (FreeAlgebra.lift ℚ gB : A8 →+* B)

theorem letG_mul_letGi (k : Fin 5) : letG k * letGi k = 1 := by simp [letG, letGi]
theorem letGi_mul_letG (k : Fin 5) : letGi k * letG k = 1 := by simp [letG, letGi]
theorem letD_mul_letD_neg : letD 1 * letD (-1) = 1 := rfl
theorem letD_neg_mul_letD : letD (-1) * letD 1 = 1 := rfl

theorem hB_X : (!![sg (mgi 0) + sg (mgi 0) * sg (ma 0) * sg (md (-1)) * sg (ma 1) * sg (mgi 0),
      -(sg (mgi 0) * sg (ma 0) * sg (md (-1))); -(sg (md (-1)) * sg (ma 1) * sg (mgi 0)),
      sg (md (-1))] : Matrix (Fin 2) (Fin 2) B) * Xmat.map hB = 1 ∧
    Xmat.map hB * !![sg (mgi 0) + sg (mgi 0) * sg (ma 0) * sg (md (-1)) * sg (ma 1) * sg (mgi 0),
      -(sg (mgi 0) * sg (ma 0) * sg (md (-1))); -(sg (md (-1)) * sg (ma 1) * sg (mgi 0)),
      sg (md (-1))] = 1 := by
  rw [hB, RingHom.coe_coe, Xmat_map_lift]
  exact inv_two (sg_mul_sg_eq_one (letG_mul_letGi 0)) (sg_mul_sg_eq_one (letGi_mul_letG 0))
    (sg_mul_sg_eq_one letD_mul_letD_neg) (sg_mul_sg_eq_one letD_neg_mul_letD)

theorem hB_X' : IsUnit (Xmat'.map hB) := by
  rw [hB, RingHom.coe_coe, Xmat'_map_lift]
  have := inv_two (A := sg (mg 1)) (C := sg (mg 2))
    (sg_mul_sg_eq_one (letG_mul_letGi 3)) (sg_mul_sg_eq_one (letGi_mul_letG 3))
    (sg_mul_sg_eq_one (letG_mul_letGi 4)) (sg_mul_sg_eq_one (letGi_mul_letG 4))
  exact ⟨⟨_, _, this.2, this.1⟩, rfl⟩

theorem hB_isUnit_X : IsUnit (Xmat.map hB) := ⟨⟨_, _, hB_X.2, hB_X.1⟩, rfl⟩

/-- `Φ : W → B`. -/
noncomputable def Φ : W →+* B := spec hB hB_isUnit_X hB_X'

theorem Φ_toW (f : A8) : Φ (toW f) = hB f := spec_toW _ _ _ f

/-- `Φ(y₁₁) = d₁⁻¹ (1 + g)`. -/
theorem Φ_Y00 : Φ (Ymat 0 0) = sg (mgi 0) * (1 + sg gg) := by
  have := congrFun (congrFun (Ymat_map_spec hB hB_isUnit_X hB_X' hB_X.1) 0) 0
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one] at this
  rw [Φ, this, mul_add, mul_one]
  simp only [sg_mul_sg, gg, mul_assoc]

/-- `h(A8)` is supported on `ν = 0`. -/
theorem hB_mul_mem (f : A8) {b : B} (hb : b ∈ Psub) : hB f * b ∈ Psub := by
  have hA : ∀ k (b : B), b ∈ Psub → sg (ma k) * b ∈ Psub := fun k b hb =>
    single_mul_mem_Psub (fun m hm => by rw [ν_ma_mul]; exact hm) 1 hb
  have hG : ∀ (x : Fac .G) (b : B), b ∈ Psub → sg (CoprodI.of x) * b ∈ Psub := fun x b hb =>
    single_mul_mem_Psub (fun m hm => by rw [ν_ofG_mul]; exact hm) 1 hb
  have hD : ∀ (b : B), b ∈ Psub → sg (md 1) * b ∈ Psub := fun b hb =>
    single_mul_mem_Psub (fun m hm => ν_md_mul zero_le_one hm) 1 hb
  induction f using FreeAlgebra.induction generalizing b with
  | grade0 r =>
    rw [hB, RingHom.coe_coe, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
    exact Psub.smul_mem r hb
  | grade1 k =>
    rw [hB, RingHom.coe_coe, FreeAlgebra.lift_ι_apply]
    fin_cases k <;> simp only [gB, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue]
    · exact hG _ _ hb
    · exact hA _ _ hb
    · exact hA _ _ hb
    · rw [add_mul, mul_assoc, mul_assoc]
      exact Psub.add_mem (hA _ _ (hG _ _ (hA _ _ hb))) (hD _ hb)
    · exact hG _ _ hb
    · exact hG _ _ hb
    · exact hG _ _ hb
    · rw [add_mul, mul_assoc, mul_assoc]
      exact Psub.add_mem (hG _ _ (hG _ _ (hG _ _ hb))) (hG _ _ hb)
  | mul a c ha hc =>
    rw [map_mul, mul_assoc]; exact ha (hc hb)
  | add a c ha hc =>
    rw [map_add, add_mul]; exact Psub.add_mem (ha hb) (hc hb)

theorem one_mem_Psub : (1 : B) ∈ Psub := single_mem_Psub ν_one 1

theorem hB_mem (f : A8) : hB f ∈ Psub := by
  simpa using hB_mul_mem f one_mem_Psub

/-! ### Injectivity of `h`: the substitution `ρ : B → D` -/

/-- In a division ring, the Schur complement of a matrix with a right inverse is nonzero. -/
theorem schur_ne_zero {K : Type*} [DivisionRing K] {a b c d p q : K} (ha : a ≠ 0)
    (h0 : a * p + b * q = 0) (h1 : c * p + d * q = 1) : d - c * a⁻¹ * b ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [h] at h1
  have : c * p + c * a⁻¹ * b * q = c * a⁻¹ * (a * p + b * q) := by
    simp only [mul_add, ← mul_assoc]
    rw [mul_assoc c a⁻¹ a, inv_mul_cancel₀ ha, mul_one]
  rw [this, h0, mul_zero] at h1
  exact zero_ne_one h1

section Rho

variable (prm : R_196.Param.{u})

/-- `x_k ∈ D`. -/
noncomputable abbrev xD (k : Fin 8) : prm.D := φ prm (gen k)

theorem xD_ne_zero (k : Fin 8) : xD prm k ≠ 0 :=
  (map_ne_zero_iff _ φ_injective).mpr (gen_ne_zero k)

theorem schur_ne_zero_X : xD prm 3 - xD prm 2 * (xD prm 0)⁻¹ * xD prm 1 ≠ 0 := by
  have e := congrArg (Matrix.map · prm.j) (UnivLoc.map_toLoc_mul_invMat Units.sigW_X)
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at e
  have e0 := congrFun (congrFun e 0) 1
  have e1 := congrFun (congrFun e 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.one_apply] at e0 e1
  simp only [Xmat, Matrix.of_apply] at e0 e1
  exact schur_ne_zero (xD_ne_zero prm 0) e0 e1

theorem schur_ne_zero_X' : xD prm 7 - xD prm 6 * (xD prm 4)⁻¹ * xD prm 5 ≠ 0 := by
  have e := congrArg (Matrix.map · prm.j) (UnivLoc.map_toLoc_mul_invMat Units.sigW_X')
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at e
  have e0 := congrFun (congrFun e 0) 1
  have e1 := congrFun (congrFun e 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.one_apply] at e0 e1
  simp only [Xmat', Matrix.of_apply] at e0 e1
  exact schur_ne_zero (xD_ne_zero prm 4) e0 e1

/-- The unit `x_k`. -/
noncomputable abbrev uD (k : Fin 8) : prm.Dˣ := Units.mk0 _ (xD_ne_zero prm k)

/-- The unit `x₂₂ − x₂₁x₁₁⁻¹x₁₂`. -/
noncomputable abbrev uσ : prm.Dˣ := Units.mk0 _ (schur_ne_zero_X prm)

/-- The unit `x'₂₂ − x'₂₁x'₁₁⁻¹x'₁₂`. -/
noncomputable abbrev uσ' : prm.Dˣ := Units.mk0 _ (schur_ne_zero_X' prm)

/-- `ρ` on each factor. -/
noncomputable def ρfac : (i : Idx) → Fac i →* prm.D
  | .A => FreeMonoid.lift ![xD prm 1, xD prm 2]
  | .D => (Units.coeHom prm.D).comp (zpowersHom prm.Dˣ (uσ prm))
  | .G => (Units.coeHom prm.D).comp
      (FreeGroup.lift ![uD prm 0, uD prm 5, uD prm 6, uD prm 4, uσ' prm])

/-- `ρ : B → D`. -/
noncomputable def ρ : B →+* prm.D :=
  MonoidAlgebra.liftNCRingHom ((φ prm).comp (algebraMap ℚ A8)) (CoprodI.lift (ρfac prm))
    fun r _ => by rw [eq_ratCast]; exact Rat.cast_commute _ _

theorem ρ_sg (x : Mon) : ρ prm (sg x) = CoprodI.lift (ρfac prm) x := by
  simp [ρ]

theorem ρ_hB (f : A8) : ρ prm (hB f) = φ prm f := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    rw [hB, RingHom.coe_coe, AlgHom.commutes]
    simp only [ρ, MonoidAlgebra.coe_algebraMap, Algebra.algebraMap_self, RingHom.coe_id,
      Function.comp_apply, id_eq, MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]
    rfl
  | grade1 k =>
    rw [hB, RingHom.coe_coe, FreeAlgebra.lift_ι_apply]
    fin_cases k <;> simp [gB, ρ_sg, ρfac, letA, letG, letGi, letD, map_add, map_mul]
  | mul a c ha hc => rw [map_mul, map_mul, ha, hc, map_mul]
  | add a c ha hc => rw [map_add, map_add, ha, hc, map_add]

end Rho

theorem hB_injective : Function.Injective hB := fun a b e => by
  obtain ⟨prm⟩ := R_196.Param.nonempty.{0}
  exact φ_injective (prm := prm) (by rw [← ρ_hB, ← ρ_hB, e])

/-! ### `y₁₁ W ∩ F = 0`, `W y₁₁ ∩ F = 0`, `y₁₂ W ∩ F = 0` -/

/-- **`y₁₁ W ∩ F = 0`** (the `ν`-count). -/
theorem eq_zero_of_Y00_mul_eq_toW {w : W} {f : A8} (h : Ymat 0 0 * w = toW f) : f = 0 := by
  have e := congrArg Φ h
  rw [map_mul, Φ_Y00, Φ_toW] at e
  have e' : (1 + sg gg) * Φ w = sg (mg 0) * hB f := by
    rw [← e, ← mul_assoc, ← mul_assoc, sg_mul_sg_eq_one (letG_mul_letGi 0), one_mul]
  have hv := eq_zero_of_one_add_gg_mul_mem (e' ▸ single_mul_mem_Psub
    (fun m hm => by rw [ν_ofG_mul]; exact hm) 1 (hB_mem f))
  rw [hv, mul_zero] at e
  exact hB_injective (by rw [← e, map_zero])

/-- `τ` transposes `Y`. -/
theorem Ymat_map_τ : Ymat.map τ = of fun i j => op (Ymat j i) := by
  have e := (UnivLoc.map_invMat τ Units.sigW_X).1
  have hc : τ.comp toW = σW := UnivLoc.lift_comp_toLoc _ _
  rw [hc, Xmat_map_σW] at e
  have key : (of fun i j => op (Ymat j i)) * (of fun i j => op ((Xmat.map toW) j i)) = 1 := by
    have hQP : Xmat.map toW * Ymat = 1 := UnivLoc.map_toLoc_mul_invMat Units.sigW_X
    ext i j
    rw [Matrix.mul_apply]
    simp only [of_apply, ← op_mul]
    rw [← Finset.op_sum]
    have := congrFun (congrFun hQP j) i
    rw [Matrix.mul_apply] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  calc Ymat.map τ = ((of fun i j => op (Ymat j i)) * (of fun i j => op ((Xmat.map toW) j i))) *
        Ymat.map τ := by rw [key, one_mul]
    _ = of fun i j => op (Ymat j i) := by rw [mul_assoc]; exact (congrArg (_ * ·) e).trans (mul_one _)

theorem τu_Y00 : τu (Ymat 0 0) = Ymat 0 0 := by
  have := congrFun (congrFun Ymat_map_τ 0) 0
  simp only [Matrix.map_apply, of_apply] at this
  rw [τu, this, unop_op]

theorem τu_mul (a b : W) : τu (a * b) = τu b * τu a := by
  simp only [τu, map_mul, unop_mul]

/-- **`W y₁₁ ∩ F = 0`**, by the transpose. -/
theorem eq_zero_of_mul_Y00_eq_toW {w : W} {f : A8} (h : w * Ymat 0 0 = toW f) : f = 0 := by
  have e := congrArg τu h
  rw [τu_mul, τu_Y00, τu_toW] at e
  have := eq_zero_of_Y00_mul_eq_toW e
  rw [← σu_σu f, this]
  simp [σu]

/-- The row swap on generator indices. -/
def swF : Fin 8 → Fin 8 := ![2, 3, 0, 1, 4, 5, 6, 7]

/-- The row swap `X ↦ [[0,1],[1,0]] X` of `A8`. -/
noncomputable def βA : A8 →+* A8 := (FreeAlgebra.lift ℚ fun k => gen (swF k) : A8 →ₐ[ℚ] A8)

theorem βA_βA (f : A8) : βA (βA f) = f := by
  have : (FreeAlgebra.lift ℚ fun k => gen (swF k) : A8 →ₐ[ℚ] A8).comp
      (FreeAlgebra.lift ℚ fun k => gen (swF k)) = AlgHom.id ℚ A8 := by
    ext k; fin_cases k <;> simp [swF, gen]
  exact AlgHom.congr_fun this f

/-- The swap matrix. -/
def Pm : Matrix (Fin 2) (Fin 2) W := !![0, 1; 1, 0]

theorem Xmat_map_βA : Xmat.map (toW.comp βA) = Pm * Xmat.map toW := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Xmat, βA, swF, Pm, Matrix.mul_apply, Fin.sum_univ_two, gen]

theorem Xmat'_map_βA : Xmat'.map (toW.comp βA) = Xmat'.map toW := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Xmat', βA, swF, gen]

theorem Pm_mul_Pm : Pm * Pm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pm, Matrix.mul_apply, Fin.sum_univ_two]

theorem βA_hX : IsUnit (Xmat.map (toW.comp βA)) := by
  rw [Xmat_map_βA]
  exact IsUnit.mul ⟨⟨Pm, Pm, Pm_mul_Pm, Pm_mul_Pm⟩, rfl⟩ (UnivLoc.isUnit_map_toLoc Units.sigW_X)

theorem βA_hX' : IsUnit (Xmat'.map (toW.comp βA)) := by
  rw [Xmat'_map_βA]; exact UnivLoc.isUnit_map_toLoc Units.sigW_X'

/-- The row swap of `W`. -/
noncomputable def βW : W →+* W := spec (toW.comp βA) βA_hX βA_hX'

theorem βW_Y01 : βW (Ymat 0 1) = Ymat 0 0 := by
  have hYX : Ymat * Xmat.map toW = 1 := UnivLoc.invMat_mul_map_toLoc Units.sigW_X
  have := congrFun (congrFun (Ymat_map_spec (toW.comp βA) βA_hX βA_hX'
    (B := Ymat * Pm) (by rw [Xmat_map_βA, mul_assoc, ← mul_assoc Pm, Pm_mul_Pm, one_mul, hYX])) 0) 1
  simpa [βW, Pm, Matrix.mul_apply, Fin.sum_univ_two] using this

/-- **`y₁₂ W ∩ F = 0`** by the row swap. -/
theorem eq_zero_of_Y01_mul_eq_toW {w : W} {f : A8} (h : Ymat 0 1 * w = toW f) : f = 0 := by
  have e := congrArg βW h
  rw [map_mul, βW_Y01, βW, spec_toW, RingHom.comp_apply] at e
  have := eq_zero_of_Y00_mul_eq_toW e
  rw [← βA_βA f, this, map_zero]

theorem Y00_ne_zero : Ymat 0 0 ≠ 0 := by
  intro h
  have := ψ2_y11
  rw [h, map_zero] at this
  have h2 := congrArg (fun p => p * LaurentPolynomial.T 1) this
  simp only [zero_mul, neg_mul, T_neg_one_mul_T_one] at h2
  exact one_ne_zero (neg_eq_zero.mp h2.symm)

theorem Y01_ne_zero : Ymat 0 1 ≠ 0 := fun h => Y00_ne_zero (by rw [← βW_Y01, h, map_zero])

/-- Row 1 of `Y X = I`: `y₁₁ x₁₁ + y₁₂ x₂₁ = 1`. -/
theorem Y00_x00_add_Y01_x10 : Ymat 0 0 * toW (gen 0) + Ymat 0 1 * toW (gen 2) = 1 := by
  have := congrFun (congrFun (UnivLoc.invMat_mul_map_toLoc Units.sigW_X) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.one_apply_eq] at this
  exact this

end FPC

end R_196

end DartLean
