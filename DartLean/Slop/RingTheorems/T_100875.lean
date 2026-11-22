module

public import DartLean.RingProperties.P_36.Def
public import DartLean.Slop.RingProperties.P_97.Def

import TauCeti.RingTheory.Jacobson.MulOpposite

@[expose] public section

universe u

namespace DartLean

/-! # `T_100875` — symmetric ∧ T-nilpotent radical (left) ⟹ T-nilpotent radical (right)

**Lambek's permutation lemma** (J. Lambek, *On the representation of modules by sheaves of factor
modules*, Canad. Math. Bull. 14 (1971) 359–368, Proposition 1; also Anderson–Camillo 1999,
Theorem I.1): in a symmetric ring (`abc = 0 ⟹ acb = 0`), a vanishing product of finitely many
elements stays zero under every permutation of the factors.  Here this is
`SymmetricProd.prod_eq_zero_of_perm`, by induction on `List.Perm`: the `swap` step is
`a y x c = 0 ⟹ a x y c = 0`, obtained from reversibility (`uv = 0 ⟹ vu = 0`, the hypothesis at
`(1, u, v)`) by rotating `a` to the back, applying symmetry to `y x (c a)` (after a rotation), and
rotating back.

**The rule.**  Left T-nilpotence of `J(R)` gives `r₀ r₁ ⋯ rₙ = 0`; by the lemma the reversed
product `rₙ ⋯ r₀` vanishes too, which is right T-nilpotence (`P_97.right = P_97.left Rᵐᵒᵖ`, using
`J(Rᵐᵒᵖ) = J(R)ᵒᵖ`).  The same argument gives the converse, so under `symmetric` the two sides
of `PROP_000097` coincide.
-/

namespace SymmetricProd

open MulOpposite

variable {R : Type u} [Ring R]

/-- A symmetric ring is reversible. -/
theorem mul_eq_zero_comm (h : P_36 R) {u v : R} (huv : u * v = 0) : v * u = 0 := by
  simpa using h 1 u v (by simpa using huv)

/-- The key transposition: in a symmetric ring, `a y x c = 0 ⟹ a x y c = 0`. -/
theorem swap_mid (h : P_36 R) {a x y c : R} (hh : a * y * x * c = 0) : a * x * y * c = 0 := by
  have h1 : y * x * (c * a) = 0 := by
    have := mul_eq_zero_comm h (u := a) (v := y * x * c) (by simpa [mul_assoc] using hh)
    simpa [mul_assoc] using this
  have h2 : x * (c * a) * y = 0 := by
    have := mul_eq_zero_comm h (u := y) (v := x * (c * a)) (by simpa [mul_assoc] using h1)
    simpa [mul_assoc] using this
  have h3 : x * y * (c * a) = 0 := h _ _ _ h2
  have := mul_eq_zero_comm h (u := x * y * c) (v := a) (by simpa [mul_assoc] using h3)
  simpa [mul_assoc] using this

/-- **Lambek's lemma, two-sided-context form**: in a symmetric ring, `a · (∏ l) · b = 0` is
invariant under permuting `l`. -/
theorem mul_prod_mul_eq_zero_of_perm (h : P_36 R) {l l' : List R} (hp : l.Perm l') :
    ∀ a b : R, a * l.prod * b = 0 → a * l'.prod * b = 0 := by
  induction hp with
  | nil => exact fun _ _ h => h
  | cons x _ ih =>
    intro a b hab
    have := ih (a * x) b (by simpa [mul_assoc] using hab)
    simpa [mul_assoc] using this
  | swap x y l =>
    intro a b hab
    have := swap_mid h (a := a) (x := x) (y := y) (c := l.prod * b)
      (by simpa [mul_assoc] using hab)
    simpa [mul_assoc] using this
  | trans _ _ ih₁ ih₂ => exact fun a b hab => ih₂ a b (ih₁ a b hab)

/-- **Lambek's permutation lemma** (Canad. Math. Bull. 14 (1971), Prop. 1). -/
theorem prod_eq_zero_of_perm (h : P_36 R) {l l' : List R} (hp : l.Perm l') (hl : l.prod = 0) :
    l'.prod = 0 := by
  simpa using mul_prod_mul_eq_zero_of_perm h hp 1 1 (by simp [hl])

/-- In a symmetric ring a product vanishes iff its reversal does. -/
theorem reverse_prod_eq_zero_iff (h : P_36 R) (l : List R) : l.reverse.prod = 0 ↔ l.prod = 0 :=
  ⟨fun h' => prod_eq_zero_of_perm h (List.reverse_perm l) h',
    fun h' => prod_eq_zero_of_perm h (List.reverse_perm l).symm h'⟩

/-- In a symmetric ring, left and right T-nilpotence of the Jacobson radical coincide. -/
theorem P_97_left_iff_right (h : P_36 R) : P_97.left R ↔ P_97.right R := by
  have key : ∀ (g : ℕ → Rᵐᵒᵖ) (n : ℕ),
      (List.ofFn (fun i : Fin (n + 1) => g i)).prod = 0 ↔
        (List.ofFn (fun i : Fin (n + 1) => unop (g i))).prod = 0 := by
    intro g n
    rw [← unop_eq_zero_iff, unop_list_prod, List.map_ofFn, reverse_prod_eq_zero_iff h]
    rfl
  constructor
  · intro hl g hg
    obtain ⟨n, hn⟩ := hl (fun i => unop (g i))
      (fun i => TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp (hg i))
    exact ⟨n, (key g n).mpr hn⟩
  · intro hr f hf
    obtain ⟨n, hn⟩ := hr (fun i => op (f i))
      (fun i => TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hf i))
    exact ⟨n, (key (fun i => op (f i)) n).mp hn⟩

end SymmetricProd

variable {R : Type u} [Ring R]

/-- **T_100875** (side codes `0:36 ∧ 2:97 ⟹ 3:97`): *symmetric ∧ left T-nilpotent radical ⟹ right
T-nilpotent radical.* -/
@[dart_ring_theorem]
theorem T_100875 : P_36 R ∧ P_97.left R → P_97.right R := fun ⟨h, h97⟩ =>
  (SymmetricProd.P_97_left_iff_right h).mp h97

/-- Mirror of **T_100875** (`0:36 ∧ 3:97 ⟹ 2:97`). -/
theorem T_100875_mirror : P_36 R ∧ P_97.right R → P_97.left R := fun ⟨h, h97⟩ =>
  (SymmetricProd.P_97_left_iff_right h).mpr h97

end DartLean
