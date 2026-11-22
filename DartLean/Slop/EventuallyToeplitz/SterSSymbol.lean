module

public import DartLean.Slop.EventuallyToeplitz.SterSBlock
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

namespace DartLean

namespace SterS

universe u v

/-! # The symbol map `ψ : S(A, F) ↠ F((X))`

J. Šter, *The clean property is not a Morita invariant*, J. Algebra **420** (2014) 15–38, §4,
p. 23: for `A = (aᵢⱼ) ∈ S(A, F)`,

> `ψ(A) = ∑_{j ≥ 1} a_{hj} X^{j−h}`, where `h ≥ h(A) + 1` and `a_{i1} = 0` for all `i ≥ h + 1`.
> It can be easily verified that `ψ` is indeed a well-defined surjective ring homomorphism …
> `I = {A ∈ S | aᵢⱼ = 0 for all i ≥ h(A)+1}` is precisely the kernel of `ψ`, so `S/I ≅ F((X))`.

Rather than verify well-definedness of Šter's formula directly, this file goes through the
**full Toeplitz matrix** of a Laurent series,

`toepL φ`, with `(i, j)` entry `φ_{j−i}` (`0`-indexed; column `j` is finite because `φ` has only
finitely many negative coefficients).

* every `x ∈ S(A, F)` agrees with `toepL φ` from some row on, for some `φ`
  (`exists_rowsVanish_sub_toepL`), and that `φ` is unique (`eq_zero_of_rowsVanish_toepL`);
  this `φ` **is** `ψ(x)` (`symbol`);
* `toepL φ * toepL χ − toepL (φ χ)` vanishes from row `-(order φ)` on
  (`exists_rowsVanish_toepL_mul_sub`), and it vanishes **identically** when `φ` is a power series
  (`toepL_mul_of_isPS`: upper-triangular Toeplitz matrices multiply exactly);
* hence `symbol` is a ring homomorphism, onto (`symbol (toepL φ) = φ`), whose kernel is the ideal
  of matrices whose rows vanish from some point on (`symbol_eq_zero_iff`).

Everything is stated for a general coefficient ring `A` that is an algebra over the field `F`
(Šter's `S(R, F)`); `RING_000070`/`RING_000067` use `A = F` and `RING_000083` uses `A = C`.  The
only place `A` must be nontrivial is where `ψ` itself enters (a trivial `A` has `S(A, F) = 0`).
-/

variable {A : Type u} [Ring A] {F : Type v} [Field F] [Algebra F A]

/-! ### Power series inside Laurent series -/

/-- `φ ∈ F⟦X⟧ ⊆ F((X))`: no negative coefficients. -/
def IsPS (φ : LaurentSeries F) : Prop := ∀ n : ℤ, n < 0 → φ.coeff n = 0

/-! ### Building an element of `M_ℕ(A)` from its columns -/

/-- The column-finite matrix whose `j`-th column is `col j`. -/
noncomputable def ofCols (col : ℕ → W A) : E A where
  toFun v := v.sum fun j c => MulOpposite.op c • col j
  map_add' v w := by
    refine Finsupp.sum_add_index' (fun j => by simp) fun j c c' => ?_
    rw [MulOpposite.op_add, add_smul]
  map_smul' r v := by
    rw [Finsupp.sum_smul_index' (fun j => by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun j _ => ?_
    rw [RingHom.id_apply, ← mul_smul]
    congr 1

theorem ofCols_e (col : ℕ → W A) (j : ℕ) : ofCols col (e j) = col j := by
  change (Finsupp.single j (1 : A)).sum (fun j c => MulOpposite.op c • col j) = col j
  rw [Finsupp.sum_single_index (by simp)]
  simp

theorem entry_ofCols (col : ℕ → W A) (i j : ℕ) : entry (ofCols col) i j = col j i := by
  rw [entry_def, ofCols_e]

/-! ### The full Toeplitz matrix of a Laurent series -/

/-- Below row `j + (-order φ)` the column `j` of `toepL φ` is zero. -/
theorem coeff_sub_eq_zero_of_lt (φ : LaurentSeries F) {i j : ℕ}
    (h : j + (-φ.order).toNat < i) : φ.coeff ((j : ℤ) - i) = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order (by omega)

/-- Column `j` of `toepL φ`: `(φ_j, φ_{j−1}, φ_{j−2}, …)`. -/
noncomputable def toepLCol (φ : LaurentSeries F) (j : ℕ) : W A :=
  Finsupp.onFinset (Finset.range (j + (-φ.order).toNat + 1))
    (fun i => algebraMap F A (φ.coeff ((j : ℤ) - i)))
    (by
      intro i hi
      rw [Finset.mem_range]
      by_contra hc
      exact hi (by rw [coeff_sub_eq_zero_of_lt φ (by omega), map_zero]))

/-- **The Toeplitz matrix of `φ ∈ F((X))`**: `(i, j)` entry `φ_{j−i}`. -/
noncomputable def toepL (A : Type u) [Ring A] [Algebra F A] (φ : LaurentSeries F) : E A :=
  ofCols (toepLCol φ)

theorem entry_toepL (φ : LaurentSeries F) (i j : ℕ) :
    entry (toepL A φ) i j = algebraMap F A (φ.coeff ((j : ℤ) - i)) := by
  rw [toepL, entry_ofCols]
  rfl

theorem toepL_add (φ χ : LaurentSeries F) : toepL A (φ + χ) = toepL A φ + toepL A χ :=
  ext_entry fun i j => by simp [entry_toepL]

theorem toepL_zero : toepL A (0 : LaurentSeries F) = 0 :=
  ext_entry fun i j => by simp [entry_toepL]

theorem toepL_neg (φ : LaurentSeries F) : toepL A (-φ) = -toepL A φ :=
  ext_entry fun i j => by simp [entry_toepL]

theorem toepL_sub (φ χ : LaurentSeries F) : toepL A (φ - χ) = toepL A φ - toepL A χ :=
  ext_entry fun i j => by simp [entry_toepL]

theorem toepL_one : toepL A (1 : LaurentSeries F) = 1 :=
  ext_entry fun i j => by
    rw [entry_toepL, entry_one, HahnSeries.coeff_one]
    by_cases h : j = i
    · subst h; simp
    · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]

theorem toepL_mem_sub (φ : LaurentSeries F) : toepL A φ ∈ sub A F := by
  refine ⟨⟨0, fun i j _ => ?_⟩, ⟨0, fun i j _ => ?_⟩⟩
  · rw [entry_toepL, entry_toepL]
    congr 2
    push_cast
    ring
  · rw [entry_toepL]
    exact ⟨_, rfl⟩

/-! ### Products of Toeplitz matrices -/

/-- **The product formula.**  In a row `i` past the negative part of `φ`
(`φ_a = 0` for `a < −i`), `toepL φ * toepL χ` has the entries of `toepL (φ χ)`: the missing terms
of the Cauchy product are `φ_{l−i} χ_{j−l}` with `l < 0`, i.e. `l − i < −i`. -/
theorem entry_toepL_mul_toepL (φ χ : LaurentSeries F) {i : ℕ}
    (hi : ∀ a : ℤ, a < -(i : ℤ) → φ.coeff a = 0) (j : ℕ) :
    entry (toepL A φ * toepL A χ) i j = algebraMap F A ((φ * χ).coeff ((j : ℤ) - i)) := by
  classical
  set S : Finset ℕ := Finset.range (j + (-χ.order).toNat + 1) with hS
  have hsupp : (toepL A χ (e j)).support ⊆ S := by
    intro l hl
    rw [Finsupp.mem_support_iff, ← entry_def, entry_toepL] at hl
    rw [hS, Finset.mem_range]
    by_contra hc
    exact hl (by rw [coeff_sub_eq_zero_of_lt χ (by omega), map_zero])
  rw [entry_mul, Finset.sum_subset hsupp (fun l _ hl => by
    rw [Finsupp.notMem_support_iff, ← entry_def] at hl
    rw [hl, mul_zero])]
  simp_rw [entry_toepL, ← map_mul, ← map_sum]
  congr 1
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun l _ _ => (((l : ℤ) - i), ((j : ℤ) - l))) ?_ ?_ ?_ ?_
  · intro l _ hl
    rw [Finset.mem_antidiagonal]
    refine ⟨?_, ?_, by ring⟩
    · rw [HahnSeries.mem_support]; exact left_ne_zero_of_mul hl
    · rw [HahnSeries.mem_support]; exact right_ne_zero_of_mul hl
  · intro l₁ _ _ l₂ _ _ h
    have := congrArg Prod.fst h
    simp only at this
    omega
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    obtain ⟨ha, hb, hsum⟩ := hab
    rw [HahnSeries.mem_support] at ha hb
    have ha' : -(i : ℤ) ≤ a := by
      by_contra hc
      exact ha (hi a (by omega))
    have hb' : χ.order ≤ b := HahnSeries.order_le_of_coeff_ne_zero hb
    refine ⟨(a + i).toNat, ?_, ?_, ?_⟩
    · rw [hS, Finset.mem_range]; omega
    · rw [show (((a + i).toNat : ℕ) : ℤ) - i = a by omega,
        show (j : ℤ) - (((a + i).toNat : ℕ) : ℤ) = b by omega]
      exact hne
    · simp only [Prod.mk.injEq]
      constructor <;> omega
  · intro l _ _
    rfl

/-- Upper-triangular Toeplitz matrices multiply exactly. -/
theorem toepL_mul_of_isPS {φ : LaurentSeries F} (hφ : IsPS φ) (χ : LaurentSeries F) :
    toepL A (φ * χ) = toepL A φ * toepL A χ :=
  ext_entry fun i j => by
    rw [entry_toepL_mul_toepL φ χ (fun a ha => hφ a (by omega)), entry_toepL]

/-- In general they multiply exactly from row `−(order φ)` on. -/
theorem exists_rowsVanish_toepL_mul_sub (φ χ : LaurentSeries F) :
    ∃ n, RowsVanish n (toepL A φ * toepL A χ - toepL A (φ * χ)) :=
  ⟨(-φ.order).toNat, rowsVanish_of_entry fun i j hi => by
    rw [entry_sub, entry_toepL_mul_toepL φ χ (fun a ha =>
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)), entry_toepL, sub_self]⟩

/-! ### Every element of `S(A, F)` is a Toeplitz matrix modulo finitely many rows -/

/-- Walking down the Toeplitz tail. -/
theorem entry_add_add_of_toeplitz {x : E A} {h : ℕ}
    (hx : ∀ i j : ℕ, h ≤ i → entry x (i + 1) (j + 1) = entry x i j) {i : ℕ} (hi : h ≤ i)
    (j p : ℕ) : entry x (i + p) (j + p) = entry x i j := by
  induction p with
  | zero => rfl
  | succ p ih =>
      rw [show i + (p + 1) = i + p + 1 by omega, show j + (p + 1) = j + p + 1 by omega,
        hx _ _ (by omega), ih]

theorem exists_rowsVanish_sub_toepL [Nontrivial A] {x : E A} (hx : x ∈ sub A F) :
    ∃ (φ : LaurentSeries F) (n : ℕ), RowsVanish n (x - toepL A φ) := by
  classical
  obtain ⟨⟨h1, hT⟩, ⟨h2, hF⟩⟩ := hx
  obtain ⟨N, hN⟩ := exists_entry_eq_zero_of_lt x 1
  set H := max h1 (max h2 N) with hH
  set pre : A → F := Function.invFun (algebraMap F A) with hpre
  set g : ℤ → F := fun m => if 0 ≤ m + H then pre (entry x H (m + H).toNat) else 0 with hg
  have hgb : BddBelow (Function.support g) := ⟨-(H : ℤ), fun m hm => by
    by_contra hc
    exact hm (by rw [hg]; simp only; rw [ite_eq_right (by omega)])⟩
  refine ⟨HahnSeries.ofSuppBddBelow g hgb, H, rowsVanish_of_entry fun i j hi => ?_⟩
  rw [entry_sub, entry_toepL, HahnSeries.coeff_ofSuppBddBelow, sub_eq_zero]
  by_cases hji : 0 ≤ ((j : ℤ) - i) + H
  · rw [hg]
    simp only
    rw [ite_eq_left hji, Function.invFun_eq (hF H _ (le_max_of_le_right (le_max_left _ _)))]
    have hwalk := entry_add_add_of_toeplitz hT (i := H) (le_max_left _ _)
      (((j : ℤ) - i + H).toNat) (i - H)
    rw [show H + (i - H) = i by omega,
      show ((j : ℤ) - i + H).toNat + (i - H) = j by omega] at hwalk
    exact hwalk
  · rw [hg]
    simp only
    rw [ite_eq_right hji, map_zero]
    have hwalk := entry_add_add_of_toeplitz hT (i := i - j) (by omega) 0 j
    rw [show i - j + j = i by omega, zero_add] at hwalk
    rw [hwalk]
    exact hN _ 0 (by omega) (by omega)

/-- A Toeplitz matrix with finitely many nonzero rows is zero. -/
theorem eq_zero_of_rowsVanish_toepL [Nontrivial A] {φ : LaurentSeries F} {n : ℕ}
    (h : RowsVanish n (toepL A φ)) : φ = 0 := by
  ext m
  have key : ∀ m : ℤ, φ.coeff m = 0 := fun m => by
    have h1 := h.entry (i := n + m.natAbs) (by omega) (n + m.natAbs + m).toNat
    rw [entry_toepL] at h1
    have h2 : ((((n + m.natAbs : ℕ) : ℤ) + m).toNat : ℤ) - ((n + m.natAbs : ℕ) : ℤ) = m := by
      omega
    rw [show ((n + m.natAbs + m).toNat : ℤ) - ((n + m.natAbs : ℕ) : ℤ) = m by omega] at h1
    exact (algebraMap F A).injective (by rw [h1, map_zero])
  rw [key m]
  rfl

/-! ### The symbol map -/

/-- **Šter's `ψ : S(A, F) → F((X))`**: the unique `φ` with `x ≡ toepL φ` modulo finitely many
rows. -/
noncomputable def symbolFun (A : Type u) [Ring A] (F : Type v) [Field F] [Algebra F A]
    [Nontrivial A] (x : ↥(sub A F)) : LaurentSeries F :=
  (exists_rowsVanish_sub_toepL x.property).choose

theorem symbolFun_spec [Nontrivial A] (x : ↥(sub A F)) :
    ∃ n, RowsVanish n ((x : E A) - toepL A (symbolFun A F x)) :=
  (exists_rowsVanish_sub_toepL x.property).choose_spec

theorem symbolFun_eq [Nontrivial A] {x : ↥(sub A F)} {φ : LaurentSeries F} {n : ℕ}
    (h : RowsVanish n ((x : E A) - toepL A φ)) : symbolFun A F x = φ := by
  obtain ⟨m, hm⟩ := symbolFun_spec x
  have := (h.add hm.neg)
  rw [show (x : E A) - toepL A φ + -((x : E A) - toepL A (symbolFun A F x))
    = toepL A (symbolFun A F x - φ) by rw [toepL_sub]; abel] at this
  exact (sub_eq_zero.1 (eq_zero_of_rowsVanish_toepL this))

theorem mul_sub_aux {R : Type*} [Ring R] (a b c d e : R) :
    a * b - e = (a - c) * b + c * (b - d) + (c * d - e) := by noncomm_ring

theorem rowsVanish_zero (n : ℕ) : RowsVanish n (0 : E A) := fun _ _ _ => rfl

/-- **The symbol map `ψ : S(A, F) →+* F((X))`** (Šter 2014, §4, p. 23). -/
noncomputable def symbol (A : Type u) [Ring A] (F : Type v) [Field F] [Algebra F A]
    [Nontrivial A] : ↥(sub A F) →+* LaurentSeries F where
  toFun := symbolFun A F
  map_one' := symbolFun_eq (n := 0) (by
    rw [toepL_one]
    have : ((1 : ↥(sub A F)) : E A) - 1 = 0 := sub_self (G := E A) _
    rw [this]
    exact rowsVanish_zero 0)
  map_mul' x y := by
    obtain ⟨n, hn⟩ := symbolFun_spec x
    obtain ⟨m, hm⟩ := symbolFun_spec y
    obtain ⟨p, hp⟩ := exists_rowsVanish_mul (toepL A (symbolFun A F x)) hm
    obtain ⟨q, hq⟩ := exists_rowsVanish_toepL_mul_sub (A := A) (symbolFun A F x) (symbolFun A F y)
    refine symbolFun_eq (n := max (max n p) q) ?_
    have key := ((hn.mul_right (y : E A)).add hp).add hq
    have e : ((x * y : ↥(sub A F)) : E A) = (x : E A) * y := rfl
    rw [e]
    convert key using 1
    exact mul_sub_aux (R := E A) _ _ _ _ _
  map_zero' := symbolFun_eq (n := 0) (by
    rw [toepL_zero]
    have : ((0 : ↥(sub A F)) : E A) - 0 = 0 := sub_self (G := E A) _
    rw [this]
    exact rowsVanish_zero 0)
  map_add' x y := by
    obtain ⟨n, hn⟩ := symbolFun_spec x
    obtain ⟨m, hm⟩ := symbolFun_spec y
    refine symbolFun_eq (n := max n m) ?_
    have e : ((x + y : ↥(sub A F)) : E A) = (x : E A) + y := rfl
    rw [e, toepL_add]
    convert hn.add hm using 1
    abel

theorem symbol_apply [Nontrivial A] (x : ↥(sub A F)) : symbol A F x = symbolFun A F x := rfl

/-- `x ≡ toepL (ψ x)` modulo finitely many rows. -/
theorem symbol_spec [Nontrivial A] (x : ↥(sub A F)) :
    ∃ n, RowsVanish n ((x : E A) - toepL A (symbol A F x)) :=
  symbolFun_spec x

theorem symbol_eq_of_rowsVanish [Nontrivial A] {x : ↥(sub A F)} {φ : LaurentSeries F} {n : ℕ}
    (h : RowsVanish n ((x : E A) - toepL A φ)) : symbol A F x = φ :=
  symbolFun_eq h

/-- The Toeplitz lift, as an element of `S(A, F)`. -/
noncomputable def toepS (φ : LaurentSeries F) : ↥(sub A F) := ⟨toepL A φ, toepL_mem_sub φ⟩

@[simp] theorem coe_toepS (φ : LaurentSeries F) : ((toepS φ : ↥(sub A F)) : E A) = toepL A φ :=
  rfl

theorem toepS_zero : toepS (A := A) (0 : LaurentSeries F) = 0 := Subtype.ext toepL_zero

theorem toepS_one : toepS (A := A) (1 : LaurentSeries F) = 1 := Subtype.ext toepL_one

theorem toepS_add (φ χ : LaurentSeries F) : toepS (A := A) (φ + χ) = toepS φ + toepS χ :=
  Subtype.ext (toepL_add φ χ)

theorem toepS_sub (φ χ : LaurentSeries F) : toepS (A := A) (φ - χ) = toepS φ - toepS χ :=
  Subtype.ext (toepL_sub φ χ)

theorem toepS_mul_of_isPS {φ : LaurentSeries F} (hφ : IsPS φ) (χ : LaurentSeries F) :
    toepS (A := A) (φ * χ) = toepS φ * toepS χ :=
  Subtype.ext (toepL_mul_of_isPS hφ χ)

theorem symbol_toepS [Nontrivial A] (φ : LaurentSeries F) : symbol A F (toepS φ) = φ :=
  symbol_eq_of_rowsVanish (n := 0) (by
    have : ((toepS φ : ↥(sub A F)) : E A) - toepL A φ = 0 := sub_self (G := E A) _
    rw [this]
    exact rowsVanish_zero 0)

theorem symbol_surjective [Nontrivial A] : Function.Surjective (symbol A F) :=
  fun φ => ⟨toepS φ, symbol_toepS φ⟩

/-- **The kernel of `ψ`** is Šter's ideal `I`: the matrices whose rows vanish from some point on. -/
theorem symbol_eq_zero_iff [Nontrivial A] (x : ↥(sub A F)) :
    symbol A F x = 0 ↔ ∃ n, RowsVanish n (x : E A) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := symbol_spec x
    rw [h, toepL_zero] at hn
    have : (x : E A) - 0 = x := sub_zero (G := E A) _
    rw [this] at hn
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    refine symbol_eq_of_rowsVanish (n := n) ?_
    rw [toepL_zero]
    have : (x : E A) - 0 = x := sub_zero (G := E A) _
    rwa [this]

end SterS

end DartLean
