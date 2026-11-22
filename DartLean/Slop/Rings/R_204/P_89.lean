module

public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.Rings.R_169.Gamma
public import DartLean.Slop.Rings.R_204.Def

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_204

/-! # `RING_000204 = M₂(R_169)` fails ACC on annihilators on both sides (`PROP_000089`)

This is J. W. Kerr, *An example of a Goldie ring whose matrix ring is not Goldie*, J. Algebra
**61** (1979) 590–592 (`CITE_000587`, Kerr 1979), and it is the entire point of the pair
`(RING_000169, RING_000204)`: `R = R_169` is a commutative Goldie ring (`P_86_R_169`) while
`M₂(R)` fails ACC on annihilators on *both* sides, so it is not Goldie and "Goldie" is not a
Morita invariant.  DART records `PROP_000089` with `has_on_left = has_on_right = false`, both
directly input.

## The chain

Write `aᵢ, bᵢ, cᵢ, dᵢ` for the images in `R = R_169` of the corresponding variables of
`T = ℚ[A]`.  All the content of the construction of `R_169` is in the two facts

* `π(γᵢⱼ) = 0` for `i ≠ j` (`π_169_γ_offdiag`), the off-diagonal `γ`'s being generators of `I`;
* `π(γᵢᵢ) = γ` for a **single** element `γ ≠ 0` (`π_169_γ_diag_eq`, `R_169.γ_R169_ne_zero`), the
  diagonal `γᵢᵢ` having been identified by the generators `γᵢᵢ − γⱼⱼ` of `I` but *not* killed.

In `M₂(R)` put

```
rᵢ = ⎡ aᵢ  −bᵢ ⎤          sⱼ = ⎡ cⱼ  0 ⎤
     ⎣  0    0 ⎦               ⎣ dⱼ  0 ⎦
```

so that (`r_mul_s`)

```
rᵢ · sⱼ = ⎡ aᵢcⱼ − bᵢdⱼ  0 ⎤ = ⎡ π(γᵢⱼ)  0 ⎤ ,
          ⎣      0       0 ⎦   ⎣    0    0 ⎦
```

which vanishes exactly when `i ≠ j`, and equals `!![γ, 0; 0, 0] ≠ 0` when `i = j`.

Now let `Xset n = {sⱼ : j > n}` and let `chain n` be its **left** annihilator.  Each `chain n` is
an annihilator set by construction, and `chain n ⊆ chain (n+1)` because `Xset (n+1) ⊆ Xset n`.
The chain never stabilises: `r (n+1) ∈ chain (n+1)`, since every `j > n + 1` satisfies
`j ≠ n + 1`; but `r (n+1) ∉ chain n`, since `s (n+1) ∈ Xset n` and `r (n+1) · s (n+1) ≠ 0`.  So
no `n` has `chain (n+1) ⊆ chain n`, which is precisely the negation of `P_89.left R_204`.

## The right-hand side

`R_169` is commutative, so transposition is a ring isomorphism `M₂(R) ≃+* M₂(R)ᵐᵒᵖ`
(`Matrix.transposeRingEquiv`).  Since `P_89.right R_204` is by definition `P_89.left R_204ᵐᵒᵖ`,
the right-handed statement transports from the left-handed one along that isomorphism; concretely
it is the same chain read with `rᵢ` and `sⱼ` transposed, i.e. the ascending chain of *right*
annihilators of the sets `{rᵢ : i > n}`. -/

/-- The matrices `rᵢ = !![aᵢ, −bᵢ; 0, 0]` of Kerr's chain. -/
noncomputable def r (i : ℕ) : R_204 :=
  !![π_169 (X (.a i)), -π_169 (X (.b i)); 0, 0]

/-- The matrices `sⱼ = !![cⱼ, 0; dⱼ, 0]` of Kerr's chain. -/
noncomputable def s (j : ℕ) : R_204 :=
  !![π_169 (X (.c j)), 0; π_169 (X (.d j)), 0]

/-- `rᵢ · sⱼ = !![π(γᵢⱼ), 0; 0, 0]`: the products of Kerr's two families read off the images of
the degree-`2` elements `γᵢⱼ = aᵢcⱼ − bᵢdⱼ`. -/
theorem r_mul_s (i j : ℕ) :
    r i * s j = (!![π_169 (γ_169 i j), 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_169) := by
  change (!![π_169 (X (.a i)), -π_169 (X (.b i)); 0, 0] : Matrix (Fin 2) (Fin 2) R_169) *
      !![π_169 (X (.c j)), 0; π_169 (X (.d j)), 0] = _
  rw [Matrix.mul_fin_two]
  ext p q
  fin_cases p <;> fin_cases q <;> simp [γ_169, map_sub, map_mul]
  ring

/-- Off the diagonal the products vanish: `π(γᵢⱼ) = 0` for `i ≠ j`. -/
theorem r_mul_s_of_ne {i j : ℕ} (h : i ≠ j) : r i * s j = 0 := by
  have hz : (!![(0 : R_169), 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_169) = 0 := by
    ext p q
    fin_cases p <;> fin_cases q <;> simp
  rw [r_mul_s, π_169_γ_offdiag h]
  exact hz

/-- On the diagonal the product is `!![γ, 0; 0, 0]`, with `γ` the distinguished element of
`R_169` (independent of `i`, by `π_169_γ_diag_eq`). -/
theorem r_mul_s_self (i : ℕ) :
    r i * s i = (!![γ_R169, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_169) := by
  rw [r_mul_s, π_169_γ_diag_eq i 0]
  rfl

/-- **The separating fact**: `rᵢ · sᵢ ≠ 0`, because `γ ≠ 0` in `R_169`
(`R_169.γ_R169_ne_zero`, Kerr's basis lemma). -/
theorem r_mul_s_self_ne_zero (i : ℕ) : r i * s i ≠ 0 := by
  rw [r_mul_s_self]
  intro h
  have h' : (!![γ_R169, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_169) = 0 := h
  exact R_169.γ_R169_ne_zero (congrFun (congrFun h' 0) 0)

/-- `Xset n = {sⱼ : j > n}`, a descending chain of subsets of `M₂(R_169)`. -/
def Xset (n : ℕ) : Set R_204 := {y | ∃ j, n < j ∧ y = s j}

/-- `chain n` is the left annihilator of `Xset n`; these are the annihilator sets forming Kerr's
strictly ascending chain. -/
def chain (n : ℕ) : Set R_204 := {a : R_204 | ∀ y ∈ Xset n, a * y = 0}

theorem chain_mono (n : ℕ) : chain n ⊆ chain (n + 1) := by
  rintro a ha y ⟨j, hj, rfl⟩
  exact ha _ ⟨j, by omega, rfl⟩

theorem r_mem_chain (n : ℕ) : r (n + 1) ∈ chain (n + 1) := by
  rintro y ⟨j, hj, rfl⟩
  exact r_mul_s_of_ne (by omega)

theorem r_notMem_chain (n : ℕ) : r (n + 1) ∉ chain n := fun h ↦
  r_mul_s_self_ne_zero (n + 1) (h _ ⟨n + 1, by omega, rfl⟩)

end R_204

/-- **`RING_000204` fails ACC on left annihilators** (`PROP_000089`, `has_on_left = false`).
Kerr's chain: the left annihilators of the sets `{sⱼ : j > n}` ascend strictly forever, being
separated by the matrices `r (n+1)`. -/
@[dart_ring_property]
theorem not_P_89_left_R_204 : ¬ P_89.left R_204 := by
  intro h
  obtain ⟨n, hn⟩ := h R_204.chain (fun n ↦ ⟨R_204.Xset n, rfl⟩) R_204.chain_mono
  exact R_204.r_notMem_chain n (hn (R_204.r_mem_chain n))

/-- **`RING_000204` fails ACC on right annihilators** (`PROP_000089`, `has_on_right = false`).
`R_169` is commutative, so transposition is a ring isomorphism `M₂(R_169) ≃+* M₂(R_169)ᵐᵒᵖ`, and
`P_89.right R_204` is `P_89.left R_204ᵐᵒᵖ`; transporting Kerr's chain along it gives the
ascending chain of right annihilators of the sets `{rᵢ : i > n}`. -/
@[dart_ring_property]
theorem not_P_89_right_R_204 : ¬ P_89.right R_204 := fun h ↦
  not_P_89_left_R_204 (P_89.well_defined (Matrix.transposeRingEquiv (Fin 2) R_169).symm h)

end DartLean
