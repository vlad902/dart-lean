module

public import DartLean.Slop.Triangular.TriangularRing

@[expose] public section

universe u

namespace DartLean

/-! # The one-sided ideal calculus of a triangular ring `[[A, N], [0, B]]`

This
file gives the essential-left-ideal calculus for triangular rings, in the form DART's cells actually need.  Everything is elementary and there is no
hypothesis on `A`, `B`, `N` except where stated.

**Coordinates.**  `entA x = x.fst.1`, `entB x = x.fst.2`, `entN x = x.snd.val` are the three
matrix entries of `x = [[a, n], [0, b]]`, and the `@[simp]` lemmas below compute them on sums,
products and `mk`, which reduces every ideal-membership computation to `simp`.

**The two columns** (left ideals) and **the two rows** (right ideals = left ideals of `Rᵐᵒᵖ`):

```
    colOne = R·e₁₁ = [[A, 0], [0, 0]]      colTwo = R·e₂₂ = [[0, N], [0, B]]
    rowOne = e₁₁·R = [[A, N], [0, 0]]      rowTwo = e₂₂·R = [[0, 0], [0, B]]
```

`colOne ⊕ colTwo = R` as left ideals and `rowOne ⊕ rowTwo = R` as right ideals — the Peirce
decomposition of `1 = e₁₁ + e₂₂`.

**The submodule lattice of a column/row.**  `colOne ≅ A` and `rowTwo ≅ B` as one-sided modules,
so their submodule lattices are the ideal lattices of `A` resp. `Bᵐᵒᵖ`.  The interesting halves
are `colTwo` and `rowOne`, and the structure theorem for both is the same dichotomy: a left ideal
`J ≤ colTwo` either has zero `B`-part — and is then an `A`-submodule of `N` — or has a nonzero
`B`-part, in which case *divisibility of `N`* forces `J ⊇ [[0, N], [0, 0]]`, so `J` is determined
by its `B`-part.  Hence `colTwo`'s submodule lattice is the ordinal sum of the `A`-submodule
lattice of `N` and the ideal lattice of `B`, and is a chain as soon as both of those are
(`le_total_of_le_colTwo`, `le_total_of_le_rowOne`).

This is what makes Puninski's ring `[[ℤ_(2), ℤ_{2^∞}], [0, ℤ₂]]` serial on both sides.

The elementwise criterion `isEssential_of_forall_exists_smul` used by the singular-ideal
computations lives in `DartLean.Slop.Injectivity.Essential`. -/

namespace Triangular

variable {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-! ### Matrix entries -/

/-- The `(1,1)` entry of `[[a, n], [0, b]]`. -/
def entA (x : Triangular A B N) : A := x.fst.1

/-- The `(2,2)` entry of `[[a, n], [0, b]]`. -/
def entB (x : Triangular A B N) : B := x.fst.2

/-- The `(1,2)` entry of `[[a, n], [0, b]]`. -/
def entN (x : Triangular A B N) : N := x.snd.val

@[simp] theorem entA_mk (a : A) (b : B) (n : N) : entA (mk a b n) = a := by rw [entA, fst_mk]
@[simp] theorem entB_mk (a : A) (b : B) (n : N) : entB (mk a b n) = b := by rw [entB, fst_mk]
@[simp] theorem entN_mk (a : A) (b : B) (n : N) : entN (mk a b n) = n := by rw [entN, snd_mk]; rfl

theorem eq_mk (x : Triangular A B N) : x = mk (entA x) (entB x) (entN x) := (mk_fst_snd x).symm

theorem ext' {x y : Triangular A B N} (h1 : entA x = entA y) (h2 : entB x = entB y)
    (h3 : entN x = entN y) : x = y := by
  rw [eq_mk x, eq_mk y, h1, h2, h3]

@[simp] theorem entA_mul (p q : Triangular A B N) : entA (p * q) = entA p * entA q := by
  rw [entA, entA, entA, fst_mul]; rfl

@[simp] theorem entB_mul (p q : Triangular A B N) : entB (p * q) = entB p * entB q := by
  rw [entB, entB, entB, fst_mul]; rfl

@[simp] theorem entN_mul (p q : Triangular A B N) :
    entN (p * q) = entA p • entN q + (MulOpposite.op (entB q) : Bᵐᵒᵖ) • entN p := by
  rw [entN, entN, entN, entA, entB, snd_mul]; rfl

@[simp] theorem entA_add (p q : Triangular A B N) : entA (p + q) = entA p + entA q := by
  rw [entA, entA, entA, TrivSqZeroExt.fst_add]; rfl

@[simp] theorem entB_add (p q : Triangular A B N) : entB (p + q) = entB p + entB q := by
  rw [entB, entB, entB, TrivSqZeroExt.fst_add]; rfl

@[simp] theorem entN_add (p q : Triangular A B N) : entN (p + q) = entN p + entN q := by
  rw [entN, entN, entN, TrivSqZeroExt.snd_add]; rfl

@[simp] theorem entA_zero : entA (0 : Triangular A B N) = 0 := by
  rw [entA, TrivSqZeroExt.fst_zero]; rfl

@[simp] theorem entB_zero : entB (0 : Triangular A B N) = 0 := by
  rw [entB, TrivSqZeroExt.fst_zero]; rfl

@[simp] theorem entN_zero : entN (0 : Triangular A B N) = 0 := by
  rw [entN, TrivSqZeroExt.snd_zero]; rfl

theorem mk_eq_zero_iff {a : A} {b : B} {n : N} :
    mk a b n = (0 : Triangular A B N) ↔ a = 0 ∧ b = 0 ∧ n = 0 := by
  rw [show (0 : Triangular A B N) = mk (0 : A) (0 : B) (0 : N) from mk_zero_zero_zero.symm,
    mk_eq_mk_iff]

theorem eq_zero_iff {x : Triangular A B N} : x = 0 ↔ entA x = 0 ∧ entB x = 0 ∧ entN x = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2, h3⟩
    rw [eq_mk x, h1, h2, h3, mk_zero_zero_zero]

/-! ### The two columns (left ideals) -/

/-- `colOne = R·e₁₁ = [[A, 0], [0, 0]]`. -/
def colOne : Ideal (Triangular A B N) where
  carrier := {x | entB x = 0 ∧ entN x = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp [Set.mem_ofPred_eq, hx.1, hx.2, hy.1, hy.2]
  smul_mem' c x hx := by
    simp [Set.mem_ofPred_eq, smul_eq_mul, hx.1, hx.2]

/-- `colTwo = R·e₂₂ = [[0, N], [0, B]]`. -/
def colTwo : Ideal (Triangular A B N) where
  carrier := {x | entA x = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, entA_add] at *
    rw [hx, hy, add_zero]
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, entA_mul] at *
    rw [hx, mul_zero]

theorem mem_colOne {x : Triangular A B N} :
    x ∈ (colOne : Ideal (Triangular A B N)) ↔ entB x = 0 ∧ entN x = 0 := Iff.rfl

theorem mem_colTwo {x : Triangular A B N} :
    x ∈ (colTwo : Ideal (Triangular A B N)) ↔ entA x = 0 := Iff.rfl

theorem colOne_inf_colTwo : (colOne ⊓ colTwo : Ideal (Triangular A B N)) = ⊥ := by
  refine le_bot_iff.mp fun x hx => ?_
  obtain ⟨⟨h2, hn⟩, h1⟩ := hx
  rw [Submodule.mem_bot, eq_zero_iff]
  exact ⟨h1, h2, hn⟩

theorem colOne_sup_colTwo : (colOne ⊔ colTwo : Ideal (Triangular A B N)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have h1 : mk (entA x) (0 : B) (0 : N) ∈ (colOne : Ideal (Triangular A B N)) := by
    rw [mem_colOne]; simp
  have h2 : mk (0 : A) (entB x) (entN x) ∈ (colTwo : Ideal (Triangular A B N)) := by
    rw [mem_colTwo]; simp
  have hx : x = mk (entA x) (0 : B) (0 : N) + mk (0 : A) (entB x) (entN x) := by
    rw [mk_add_mk]
    exact ext' (by simp) (by simp) (by simp)
  rw [hx]
  exact Submodule.add_mem_sup h1 h2

/-! ### Left ideals inside `colOne`: the ideal lattice of `A` -/

/-- The ideal of `A` cut out by a left ideal contained in the first column. -/
def idealOfColOne (J : Ideal (Triangular A B N)) : Ideal A where
  carrier := {a | mk a (0 : B) (0 : N) ∈ J}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, mk_zero_zero_zero]
    exact J.zero_mem
  add_mem' {a a'} ha ha' := by
    simp only [Set.mem_ofPred_eq] at *
    have h : mk (a + a') (0 : B) (0 : N) = mk a 0 0 + mk a' 0 0 := by simp [mk_add_mk]
    rw [h]
    exact J.add_mem ha ha'
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq] at *
    have h : mk (c • a) (0 : B) (0 : N) = mk c (0 : B) (0 : N) * mk a 0 0 := by
      rw [mk_mul_mk, smul_eq_mul]; simp
    rw [h]
    exact J.smul_mem _ ha

theorem mem_idealOfColOne {J : Ideal (Triangular A B N)} {a : A} :
    a ∈ idealOfColOne J ↔ mk a (0 : B) (0 : N) ∈ J := Iff.rfl

theorem le_of_idealOfColOne_le {J K : Ideal (Triangular A B N)} (hJ : J ≤ colOne)
    (h : idealOfColOne J ≤ idealOfColOne K) : J ≤ K := by
  intro x hx
  obtain ⟨h2, hn⟩ := hJ hx
  have hx' : x = mk (entA x) (0 : B) (0 : N) := ext' (by simp) (by simp [h2]) (by simp [hn])
  have hmem : entA x ∈ idealOfColOne J := by rw [mem_idealOfColOne, ← hx']; exact hx
  have hK := h hmem
  rw [mem_idealOfColOne, ← hx'] at hK
  exact hK

theorem le_total_of_le_colOne (hA : ∀ I J : Ideal A, I ≤ J ∨ J ≤ I)
    {J K : Ideal (Triangular A B N)} (hJ : J ≤ colOne) (hK : K ≤ colOne) : J ≤ K ∨ K ≤ J := by
  rcases hA (idealOfColOne J) (idealOfColOne K) with h | h
  · exact Or.inl (le_of_idealOfColOne_le hJ h)
  · exact Or.inr (le_of_idealOfColOne_le hK h)

/-! ### Left ideals inside `colTwo` -/

/-- The `B`-part of a left ideal contained in the second column. -/
def idealOfColTwo (J : Ideal (Triangular A B N)) : Ideal B where
  carrier := {b | ∃ n : N, mk (0 : A) b n ∈ J}
  zero_mem' := ⟨0, by rw [mk_zero_zero_zero]; exact J.zero_mem⟩
  add_mem' {b b'} := by
    rintro ⟨n, hn⟩ ⟨n', hn'⟩
    refine ⟨n + n', ?_⟩
    have h : mk (0 : A) (b + b') (n + n') = mk 0 b n + mk 0 b' n' := by simp [mk_add_mk]
    rw [h]
    exact J.add_mem hn hn'
  smul_mem' d b := by
    rintro ⟨n, hn⟩
    refine ⟨0, ?_⟩
    have h : mk (0 : A) (d • b) (0 : N) = mk (0 : A) d (0 : N) * mk 0 b n := by
      rw [mk_mul_mk, smul_eq_mul]; simp
    rw [h]
    exact J.smul_mem _ hn

theorem mem_idealOfColTwo {J : Ideal (Triangular A B N)} {b : B} :
    b ∈ idealOfColTwo J ↔ ∃ n : N, mk (0 : A) b n ∈ J := Iff.rfl

/-- The `N`-part of a left ideal contained in the second column. -/
def submoduleOfColTwo (J : Ideal (Triangular A B N)) : Submodule A N where
  carrier := {n | mk (0 : A) (0 : B) n ∈ J}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, mk_zero_zero_zero]
    exact J.zero_mem
  add_mem' {n n'} hn hn' := by
    simp only [Set.mem_ofPred_eq] at *
    have h : mk (0 : A) (0 : B) (n + n') = mk 0 0 n + mk 0 0 n' := by simp [mk_add_mk]
    rw [h]
    exact J.add_mem hn hn'
  smul_mem' c n hn := by
    simp only [Set.mem_ofPred_eq] at *
    have h : mk (0 : A) (0 : B) (c • n) = mk c (0 : B) (0 : N) * mk 0 0 n := by
      rw [mk_mul_mk]; simp
    rw [h]
    exact J.smul_mem _ hn

theorem mem_submoduleOfColTwo {J : Ideal (Triangular A B N)} {n : N} :
    n ∈ submoduleOfColTwo J ↔ mk (0 : A) (0 : B) n ∈ J := Iff.rfl

/-- **The dichotomy for the second column.**  If the `B`-part of `J` is nonzero and `N` is
divisible by the nonzero elements of `B` acting on the right, then `J` contains the whole
off-diagonal `[[0, N], [0, 0]]`. -/
theorem off_le_of_idealOfColTwo_ne_bot
    (hdiv : ∀ b : B, b ≠ 0 → ∀ n : N, ∃ n' : N, (MulOpposite.op b : Bᵐᵒᵖ) • n' = n)
    {J : Ideal (Triangular A B N)} (hb : idealOfColTwo J ≠ ⊥) (n : N) :
    mk (0 : A) (0 : B) n ∈ J := by
  obtain ⟨b, hbJ, hb0⟩ := (Submodule.ne_bot_iff _).mp hb
  obtain ⟨n₀, hn₀⟩ := mem_idealOfColTwo.mp hbJ
  obtain ⟨n', hn'⟩ := hdiv b hb0 n
  have h : mk (0 : A) (0 : B) n = mk (0 : A) (0 : B) n' * mk (0 : A) b n₀ := by
    rw [mk_mul_mk, ← hn']; simp
  rw [h]
  exact J.smul_mem _ hn₀

theorem eq_off_of_idealOfColTwo_eq_bot {J : Ideal (Triangular A B N)} (hJ : J ≤ colTwo)
    (hb : idealOfColTwo J = ⊥) {x : Triangular A B N} (hx : x ∈ J) :
    x = mk (0 : A) (0 : B) (entN x) := by
  have h1 : entA x = 0 := hJ hx
  have h2 : entB x = 0 := by
    have hmem : entB x ∈ idealOfColTwo J := ⟨entN x, by rw [← h1, ← eq_mk]; exact hx⟩
    rw [hb] at hmem
    simpa using hmem
  exact ext' (by simp [h1]) (by simp [h2]) (by simp)

theorem le_total_of_le_colTwo
    (hdiv : ∀ b : B, b ≠ 0 → ∀ n : N, ∃ n' : N, (MulOpposite.op b : Bᵐᵒᵖ) • n' = n)
    (hB : ∀ I J : Ideal B, I ≤ J ∨ J ≤ I)
    (hN : ∀ X Y : Submodule A N, X ≤ Y ∨ Y ≤ X)
    {J K : Ideal (Triangular A B N)} (hJ : J ≤ colTwo) (hK : K ≤ colTwo) : J ≤ K ∨ K ≤ J := by
  have big : ∀ {J K : Ideal (Triangular A B N)}, J ≤ colTwo → idealOfColTwo K ≠ ⊥ →
      idealOfColTwo J ≤ idealOfColTwo K → J ≤ K := by
    intro J K hJ hKb hle x hx
    have h1 : entA x = 0 := hJ hx
    obtain ⟨n₁, hn₁⟩ : entB x ∈ idealOfColTwo K :=
      hle ⟨entN x, by rw [← h1, ← eq_mk]; exact hx⟩
    have hoff : mk (0 : A) (0 : B) (entN x - n₁) ∈ K := off_le_of_idealOfColTwo_ne_bot hdiv hKb _
    have hsplit : x = mk (0 : A) (entB x) n₁ + mk (0 : A) (0 : B) (entN x - n₁) := by
      rw [mk_add_mk]
      exact ext' (by simp [h1]) (by simp) (by simp)
    rw [hsplit]
    exact K.add_mem hn₁ hoff
  have small : ∀ {J K : Ideal (Triangular A B N)}, J ≤ colTwo → idealOfColTwo J = ⊥ →
      submoduleOfColTwo J ≤ submoduleOfColTwo K → J ≤ K := by
    intro J K hJ hJb hle x hx
    have hx' := eq_off_of_idealOfColTwo_eq_bot hJ hJb hx
    have hmem : entN x ∈ submoduleOfColTwo J := by
      rw [mem_submoduleOfColTwo, ← hx']; exact hx
    rw [hx']
    exact hle hmem
  by_cases hJb : idealOfColTwo J = ⊥ <;> by_cases hKb : idealOfColTwo K = ⊥
  · rcases hN (submoduleOfColTwo J) (submoduleOfColTwo K) with h | h
    · exact Or.inl (small hJ hJb h)
    · exact Or.inr (small hK hKb h)
  · exact Or.inl (big hJ hKb (hJb ▸ bot_le))
  · exact Or.inr (big hK hJb (hKb ▸ bot_le))
  · rcases hB (idealOfColTwo J) (idealOfColTwo K) with h | h
    · exact Or.inl (big hJ hKb h)
    · exact Or.inr (big hK hJb h)

/-! ### The two rows (right ideals, i.e. left ideals of `Rᵐᵒᵖ`) -/

open MulOpposite

@[simp] theorem unop_smul_op (c z : (Triangular A B N)ᵐᵒᵖ) : (c • z).unop = z.unop * c.unop := rfl

/-- `rowOne = e₁₁·R = [[A, N], [0, 0]]`, as a left ideal of `Rᵐᵒᵖ`. -/
def rowOne : Ideal (Triangular A B N)ᵐᵒᵖ where
  carrier := {z | entB z.unop = 0}
  zero_mem' := by simp
  add_mem' {z w} hz hw := by
    simp only [Set.mem_ofPred_eq, unop_add, entB_add] at *
    rw [hz, hw, add_zero]
  smul_mem' c z hz := by
    simp only [Set.mem_ofPred_eq, unop_smul_op, entB_mul] at *
    rw [hz, zero_mul]

/-- `rowTwo = e₂₂·R = [[0, 0], [0, B]]`, as a left ideal of `Rᵐᵒᵖ`. -/
def rowTwo : Ideal (Triangular A B N)ᵐᵒᵖ where
  carrier := {z | entA z.unop = 0 ∧ entN z.unop = 0}
  zero_mem' := by simp
  add_mem' {z w} hz hw := by
    simp [Set.mem_ofPred_eq, hz.1, hz.2, hw.1, hw.2]
  smul_mem' c z hz := by
    simp [Set.mem_ofPred_eq, smul_eq_mul, hz.1, hz.2]

theorem mem_rowOne {z : (Triangular A B N)ᵐᵒᵖ} :
    z ∈ (rowOne : Ideal (Triangular A B N)ᵐᵒᵖ) ↔ entB z.unop = 0 := Iff.rfl

theorem mem_rowTwo {z : (Triangular A B N)ᵐᵒᵖ} :
    z ∈ (rowTwo : Ideal (Triangular A B N)ᵐᵒᵖ) ↔ entA z.unop = 0 ∧ entN z.unop = 0 := Iff.rfl

theorem rowOne_inf_rowTwo : (rowOne ⊓ rowTwo : Ideal (Triangular A B N)ᵐᵒᵖ) = ⊥ := by
  refine le_bot_iff.mp fun z hz => ?_
  obtain ⟨h2, h1, hn⟩ := hz
  rw [Submodule.mem_bot, ← unop_eq_zero_iff, eq_zero_iff]
  exact ⟨h1, h2, hn⟩

theorem rowOne_sup_rowTwo : (rowOne ⊔ rowTwo : Ideal (Triangular A B N)ᵐᵒᵖ) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  have h1 : op (mk (entA z.unop) (0 : B) (entN z.unop)) ∈
      (rowOne : Ideal (Triangular A B N)ᵐᵒᵖ) := by
    rw [mem_rowOne, unop_op, entB_mk]
  have h2 : op (mk (0 : A) (entB z.unop) (0 : N)) ∈
      (rowTwo : Ideal (Triangular A B N)ᵐᵒᵖ) := by
    rw [mem_rowTwo, unop_op, entA_mk, entN_mk]
    exact ⟨rfl, rfl⟩
  have hz : z = op (mk (entA z.unop) (0 : B) (entN z.unop))
      + op (mk (0 : A) (entB z.unop) (0 : N)) := by
    rw [← op_add, mk_add_mk, ← op_unop z]
    refine congrArg op (ext' ?_ ?_ ?_) <;> simp
  rw [hz]
  exact Submodule.add_mem_sup h1 h2

/-- `rowOff = [[0, N], [0, 0]]`, the purely off-diagonal right ideal. -/
def rowOff : Ideal (Triangular A B N)ᵐᵒᵖ where
  carrier := {z | entA z.unop = 0 ∧ entB z.unop = 0}
  zero_mem' := by simp
  add_mem' {z w} hz hw := by
    simp [Set.mem_ofPred_eq, hz.1, hz.2, hw.1, hw.2]
  smul_mem' c z hz := by
    simp [Set.mem_ofPred_eq, smul_eq_mul, hz.1, hz.2]

theorem mem_rowOff {z : (Triangular A B N)ᵐᵒᵖ} :
    z ∈ (rowOff : Ideal (Triangular A B N)ᵐᵒᵖ) ↔ entA z.unop = 0 ∧ entB z.unop = 0 := Iff.rfl

/-! ### Right ideals inside `rowTwo`: the ideal lattice of `Bᵐᵒᵖ` -/

/-- The ideal of `Bᵐᵒᵖ` cut out by a right ideal contained in the second row. -/
def idealOfRowTwo (K : Ideal (Triangular A B N)ᵐᵒᵖ) : Ideal Bᵐᵒᵖ where
  carrier := {b | op (mk (0 : A) b.unop (0 : N)) ∈ K}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, unop_zero, mk_zero_zero_zero, op_zero]
    exact K.zero_mem
  add_mem' {b b'} hb hb' := by
    simp only [Set.mem_ofPred_eq] at *
    have h : op (mk (0 : A) (b + b').unop (0 : N))
        = op (mk (0 : A) b.unop (0 : N)) + op (mk (0 : A) b'.unop (0 : N)) := by
      rw [← op_add, mk_add_mk]
      simp
    rw [h]
    exact K.add_mem hb hb'
  smul_mem' c b hb := by
    simp only [Set.mem_ofPred_eq] at *
    have h : op (mk (0 : A) (c * b).unop (0 : N))
        = op (mk (0 : A) c.unop (0 : N)) * op (mk (0 : A) b.unop (0 : N)) := by
      rw [← op_mul, mk_mul_mk]
      simp
    rw [smul_eq_mul, h]
    exact K.mul_mem_left _ hb

theorem mem_idealOfRowTwo {K : Ideal (Triangular A B N)ᵐᵒᵖ} {b : Bᵐᵒᵖ} :
    b ∈ idealOfRowTwo K ↔ op (mk (0 : A) b.unop (0 : N)) ∈ K := Iff.rfl

theorem le_of_idealOfRowTwo_le {J K : Ideal (Triangular A B N)ᵐᵒᵖ} (hJ : J ≤ rowTwo)
    (h : idealOfRowTwo J ≤ idealOfRowTwo K) : J ≤ K := by
  intro z hz
  obtain ⟨h1, hn⟩ := hJ hz
  have hz' : z = op (mk (0 : A) (entB z.unop) (0 : N)) := by
    rw [← op_unop z]
    exact congrArg op (ext' (by simp [h1]) (by simp) (by simp [hn]))
  have hmem : (op (entB z.unop) : Bᵐᵒᵖ) ∈ idealOfRowTwo J := by
    rw [mem_idealOfRowTwo, unop_op, ← hz']; exact hz
  have hK := h hmem
  rw [mem_idealOfRowTwo, unop_op, ← hz'] at hK
  exact hK

theorem le_total_of_le_rowTwo (hB : ∀ I J : Ideal Bᵐᵒᵖ, I ≤ J ∨ J ≤ I)
    {J K : Ideal (Triangular A B N)ᵐᵒᵖ} (hJ : J ≤ rowTwo) (hK : K ≤ rowTwo) :
    J ≤ K ∨ K ≤ J := by
  rcases hB (idealOfRowTwo J) (idealOfRowTwo K) with h | h
  · exact Or.inl (le_of_idealOfRowTwo_le hJ h)
  · exact Or.inr (le_of_idealOfRowTwo_le hK h)

/-! ### Right ideals inside `rowOne` -/

/-- The `A`-part of a right ideal contained in the first row. -/
def idealOfRowOne (K : Ideal (Triangular A B N)ᵐᵒᵖ) : Ideal Aᵐᵒᵖ where
  carrier := {a | ∃ n : N, op (mk a.unop (0 : B) n) ∈ K}
  zero_mem' := ⟨0, by rw [unop_zero, mk_zero_zero_zero, op_zero]; exact K.zero_mem⟩
  add_mem' {a a'} := by
    rintro ⟨n, hn⟩ ⟨n', hn'⟩
    refine ⟨n + n', ?_⟩
    have h : op (mk (a + a').unop (0 : B) (n + n'))
        = op (mk a.unop (0 : B) n) + op (mk a'.unop (0 : B) n') := by
      rw [← op_add, mk_add_mk]
      simp
    rw [h]
    exact K.add_mem hn hn'
  smul_mem' c a := by
    rintro ⟨n, hn⟩
    refine ⟨0, ?_⟩
    have h : op (mk (c * a).unop (0 : B) (0 : N))
        = op (mk c.unop (0 : B) (0 : N)) * op (mk a.unop (0 : B) n) := by
      rw [← op_mul, mk_mul_mk]
      simp
    rw [smul_eq_mul, h]
    exact K.mul_mem_left _ hn

theorem mem_idealOfRowOne {K : Ideal (Triangular A B N)ᵐᵒᵖ} {a : Aᵐᵒᵖ} :
    a ∈ idealOfRowOne K ↔ ∃ n : N, op (mk a.unop (0 : B) n) ∈ K := Iff.rfl

/-- The `N`-part of a right ideal contained in the first row. -/
def submoduleOfRowOne (K : Ideal (Triangular A B N)ᵐᵒᵖ) : Submodule Bᵐᵒᵖ N where
  carrier := {n | op (mk (0 : A) (0 : B) n) ∈ K}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, mk_zero_zero_zero, op_zero]
    exact K.zero_mem
  add_mem' {n n'} hn hn' := by
    simp only [Set.mem_ofPred_eq] at *
    have h : op (mk (0 : A) (0 : B) (n + n'))
        = op (mk (0 : A) (0 : B) n) + op (mk (0 : A) (0 : B) n') := by
      rw [← op_add, mk_add_mk]
      simp
    rw [h]
    exact K.add_mem hn hn'
  smul_mem' c n hn := by
    simp only [Set.mem_ofPred_eq] at *
    have h : op (mk (0 : A) (0 : B) (c • n))
        = op (mk (0 : A) c.unop (0 : N)) * op (mk (0 : A) (0 : B) n) := by
      rw [← op_mul, mk_mul_mk]
      simp
    rw [h]
    exact K.mul_mem_left _ hn

theorem mem_submoduleOfRowOne {K : Ideal (Triangular A B N)ᵐᵒᵖ} {n : N} :
    n ∈ submoduleOfRowOne K ↔ op (mk (0 : A) (0 : B) n) ∈ K := Iff.rfl

/-- **The dichotomy for the first row**, mirroring `off_le_of_idealOfColTwo_ne_bot`. -/
theorem off_le_of_idealOfRowOne_ne_bot
    (hdiv : ∀ a : A, a ≠ 0 → ∀ n : N, ∃ n' : N, a • n' = n)
    {K : Ideal (Triangular A B N)ᵐᵒᵖ} (ha : idealOfRowOne K ≠ ⊥) (n : N) :
    op (mk (0 : A) (0 : B) n) ∈ K := by
  obtain ⟨a, haK, ha0⟩ := (Submodule.ne_bot_iff _).mp ha
  obtain ⟨n₀, hn₀⟩ := mem_idealOfRowOne.mp haK
  obtain ⟨n', hn'⟩ := hdiv a.unop (fun h => ha0 (unop_injective h)) n
  have h : op (mk (0 : A) (0 : B) n)
      = op (mk (0 : A) (0 : B) n') • op (mk a.unop (0 : B) n₀) := by
    rw [smul_eq_mul, ← op_mul, mk_mul_mk, ← hn']
    simp
  rw [h]
  exact K.smul_mem _ hn₀

theorem eq_off_of_idealOfRowOne_eq_bot {K : Ideal (Triangular A B N)ᵐᵒᵖ} (hK : K ≤ rowOne)
    (ha : idealOfRowOne K = ⊥) {z : (Triangular A B N)ᵐᵒᵖ} (hz : z ∈ K) :
    z = op (mk (0 : A) (0 : B) (entN z.unop)) := by
  have h2 : entB z.unop = 0 := hK hz
  have h1 : entA z.unop = 0 := by
    have hmem : (op (entA z.unop) : Aᵐᵒᵖ) ∈ idealOfRowOne K :=
      ⟨entN z.unop, by rw [unop_op, ← h2, ← eq_mk, op_unop]; exact hz⟩
    rw [ha] at hmem
    have h0 : (op (entA z.unop) : Aᵐᵒᵖ) = 0 := by simpa using hmem
    simpa using congrArg MulOpposite.unop h0
  rw [← op_unop z]
  exact congrArg op (ext' (by simp [h1]) (by simp [h2]) (by simp))

theorem le_total_of_le_rowOne
    (hdiv : ∀ a : A, a ≠ 0 → ∀ n : N, ∃ n' : N, a • n' = n)
    (hA : ∀ I J : Ideal Aᵐᵒᵖ, I ≤ J ∨ J ≤ I)
    (hN : ∀ X Y : Submodule Bᵐᵒᵖ N, X ≤ Y ∨ Y ≤ X)
    {J K : Ideal (Triangular A B N)ᵐᵒᵖ} (hJ : J ≤ rowOne) (hK : K ≤ rowOne) :
    J ≤ K ∨ K ≤ J := by
  have big : ∀ {J K : Ideal (Triangular A B N)ᵐᵒᵖ}, J ≤ rowOne → idealOfRowOne K ≠ ⊥ →
      idealOfRowOne J ≤ idealOfRowOne K → J ≤ K := by
    intro J K hJ hKa hle z hz
    have h2 : entB z.unop = 0 := hJ hz
    obtain ⟨n₁, hn₁⟩ : (op (entA z.unop) : Aᵐᵒᵖ) ∈ idealOfRowOne K :=
      hle ⟨entN z.unop, by rw [unop_op, ← h2, ← eq_mk, op_unop]; exact hz⟩
    rw [unop_op] at hn₁
    have hoff : op (mk (0 : A) (0 : B) (entN z.unop - n₁)) ∈ K :=
      off_le_of_idealOfRowOne_ne_bot hdiv hKa _
    have hsplit : z = op (mk (entA z.unop) (0 : B) n₁)
        + op (mk (0 : A) (0 : B) (entN z.unop - n₁)) := by
      rw [← op_add, mk_add_mk, ← op_unop z]
      refine congrArg op (ext' ?_ ?_ ?_) <;> simp [h2]
    rw [hsplit]
    exact K.add_mem hn₁ hoff
  have small : ∀ {J K : Ideal (Triangular A B N)ᵐᵒᵖ}, J ≤ rowOne → idealOfRowOne J = ⊥ →
      submoduleOfRowOne J ≤ submoduleOfRowOne K → J ≤ K := by
    intro J K hJ hJa hle z hz
    have hz' := eq_off_of_idealOfRowOne_eq_bot hJ hJa hz
    have hmem : entN z.unop ∈ submoduleOfRowOne J := by
      rw [mem_submoduleOfRowOne, ← hz']; exact hz
    rw [hz']
    exact hle hmem
  by_cases hJa : idealOfRowOne J = ⊥ <;> by_cases hKa : idealOfRowOne K = ⊥
  · rcases hN (submoduleOfRowOne J) (submoduleOfRowOne K) with h | h
    · exact Or.inl (small hJ hJa h)
    · exact Or.inr (small hK hKa h)
  · exact Or.inl (big hJ hKa (hJa ▸ bot_le))
  · exact Or.inr (big hK hJa (hKa ▸ bot_le))
  · rcases hA (idealOfRowOne J) (idealOfRowOne K) with h | h
    · exact Or.inl (big hJ hKa h)
    · exact Or.inr (big hK hJa h)

end Triangular

/-- The ideal lattice of `Rᵐᵒᵖ` for a commutative `R` is a chain as soon as `R`'s is. -/
theorem ideal_le_total_op {R : Type u} [CommRing R] (h : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I)
    (I J : Ideal Rᵐᵒᵖ) : I ≤ J ∨ J ≤ I := by
  set e := (RingEquiv.toOpposite R).idealComapOrderIso with he
  rcases h (e I) (e J) with hh | hh
  · exact Or.inl (e.le_iff_le.mp hh)
  · exact Or.inr (e.le_iff_le.mp hh)

end DartLean
