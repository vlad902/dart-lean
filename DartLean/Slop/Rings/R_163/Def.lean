module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # DART `RING_000163`: Camillo and Nielsen's McCoy ring

Source: V. Camillo, P. P. Nielsen, *McCoy rings and zero-divisors*, J. Pure Appl. Algebra **212**
(2008) 599–615, §3; DART's `CITE_000579`.
Built to be a ring that is right McCoy while `R⟦t⟧` is not (Propositions 3.2 and 3.3).

### The construction

`K = 𝔽₂`.  Start from `Σ₀ = {aᵢ, bᵢ, cᵢ, dᵢ : i ∈ ℕ}` and `A₀ = K⟨Σ₀⟩`.  In `A₀⟦t⟧[x]` put
`f(x) = ∑ᵢ aᵢtⁱ + (∑ᵢ bᵢtⁱ)x` and `g(x) = ∑ᵢ cᵢtⁱ + (∑ᵢ dᵢtⁱ)x`; `C₀` is the set of coefficients
of `f(x)g(x)`, i.e. for every `n ∈ ℕ`

```
∑_{i+j=n} aᵢcⱼ,   ∑_{i+j=n} (aᵢdⱼ + bᵢcⱼ),   ∑_{i+j=n} bᵢdⱼ.
```

Then inductively `Σᵢ₊₁ = Σᵢ ⊔ {x_S, y_S : S ⊆ Σᵢ finite}`, `Aᵢ₊₁ = K⟨Σᵢ₊₁⟩`, and

```
Cᵢ₊₁ = Cᵢ ∪ {x_S aⱼ, x_S bⱼ, cⱼ y_S, dⱼ y_S : j ∈ ℕ, S ⊆ Σᵢ finite}
          ∪ {x_S s, s y_S : S ⊆ Σᵢ finite, s ∈ S},
```

with `Bᵢ = Aᵢ/(Cᵢ)`, and `R = ⋃ᵢ Bᵢ`.

Note that DART's expanded-details page mis-transcribes the last display in two ways (it writes
`S ∈ Σᵢ₊₁ ∖ Σᵢ`, conflating the new *variables* with the *subsets* indexing them, and it reuses
`i` for both the tower level and the variable index, so the `x_S aᵢ` family gets quantified over
the stage rather than over all `j ∈ ℕ`).  The version above is the paper's, and is what is
formalized here.

### Why this is a single `RingQuot`, with no colimit

Free algebras and quotients both commute with filtered colimits, so with `Σ_∞ = colim Σᵢ` and
`C_∞ = ⋃ᵢ Cᵢ` the tower collapses: `R = K⟨Σ_∞⟩/(C_∞)`.  (The paper's remark that `B₀` sits inside
`B₁`, proved by specializing the new variables to `0`, is what makes `⋃ᵢ Bᵢ` a genuine increasing
union; it is not needed to *define* the colimit presentation.)

`Σ_∞` itself is the obstruction Lean puts in the way: writing it as an `inductive Var` with a
constructor `x (S : Finset Var)` is a nested inductive through `Finset`, which Lean 4 rejects
(`Finset` is a quotient of `List`, not a polynomial functor).  The fix used here avoids building
a colimit type at all:

* `Sig163 : ℕ → Type` is defined by ordinary recursion on `ℕ` — `Sig163 0 = Gen163`,
  `Sig163 (n+1) = Sig163 n ⊕ Finset (Sig163 n) ⊕ Finset (Sig163 n)`.  This is not an inductive
  declaration, so no nesting check applies; `DecidableEq (Sig163 n)` follows by induction on `n`.
* The index type is the *plain sigma type* `Var163 = Σ n, Sig163 n`, so each `Σₙ` contributes its
  own copy of every variable.
* The `Rel163.tower` constructor identifies `ι ⟨n, v⟩` with `ι ⟨n+1, Sum.inl v⟩` inside the free
  algebra.  Since `FreeAlgebra K (-)` is a left adjoint it preserves the coequalizer defining
  `Σ_∞ = Var163/∼`, so quotienting `K⟨Var163⟩` by these *generator-level* identifications together
  with `C_∞` gives exactly `K⟨Σ_∞⟩/(C_∞)`.  One relation family replaces the whole colimit
  construction.

The disjointness in DART's `⊔` (and the paper's "adjoin two new variables for each such subset")
is taken literally: a finite `S ⊆ Σᵢ` is also a finite subset of `Σᵢ₊₁`, and the stage-`i+1` step
adjoins a *fresh* `x_S` for it.  This is exactly what `Finset (Sig163 n)` at each level produces.
Nothing depends on the choice — the duplicate generators satisfy identical relations — but it is
the reading the sources state.

### What is and is not proved here

`Nontrivial R_163` and `PROP_000001` (**not** commutative, `R_163_not_commutative` below) both
follow from the `𝔽₂`-algebra specialization `ev163 : R₁₆₃ → M₂(𝔽₂)`, `a₀ ↦ E₁₂`, `c₀ ↦ E₁₁`,
everything else `↦ 0`.

DART's other directly-recorded fact, `PROP_000156` (McCoy, on both sides), is proved in
`P_156.lean`.  The paper's Proposition 3.2 runs through the normal form of Lemma 3.1, an
application of Bergman's Diamond Lemma for free associative algebras — but the normal forms are
not actually needed: `y_S ≠ 0` follows from the square-zero specialization "every variable `↦ E₁₂`"
(all relations are quadratic), and the grading argument of Lemma 3.5 is available through the
coaction `ψ : R →ₐ R[u]`, `v ↦ v·u`, whose well-definedness is exactly homogeneity of the
relations.  See the `P_156.lean` docstring.
-/

/-- The four `ℕ`-indexed families of variables `aᵢ, bᵢ, cᵢ, dᵢ` of the base free algebra. -/
inductive Gen163 where
  | a (i : ℕ)
  | b (i : ℕ)
  | c (i : ℕ)
  | d (i : ℕ)
deriving DecidableEq

/-- `Sig163 n` is DART's variable set `Σₙ`. -/
def Sig163 : ℕ → Type
  | 0 => Gen163
  | n + 1 => Sig163 n ⊕ Finset (Sig163 n) ⊕ Finset (Sig163 n)

instance : ∀ n, DecidableEq (Sig163 n)
  | 0 => inferInstanceAs (DecidableEq Gen163)
  | n + 1 => by
      have := instDecidableEqSig163 n
      exact inferInstanceAs (DecidableEq (Sig163 n ⊕ Finset (Sig163 n) ⊕ Finset (Sig163 n)))

namespace Sig163

/-- The tower inclusion `Σₙ ↪ Σₙ₊₁`. -/
def up {n : ℕ} (v : Sig163 n) : Sig163 (n + 1) := Sum.inl v

/-- The variable `x_S ∈ Σₙ₊₁` attached to a finite `S ⊆ Σₙ`. -/
def xv {n : ℕ} (S : Finset (Sig163 n)) : Sig163 (n + 1) := Sum.inr (Sum.inl S)

/-- The variable `y_S ∈ Σₙ₊₁` attached to a finite `S ⊆ Σₙ`. -/
def yv {n : ℕ} (S : Finset (Sig163 n)) : Sig163 (n + 1) := Sum.inr (Sum.inr S)

end Sig163

/-- `Σ_∞` before the tower identifications: the plain sigma type `Σ n, Σₙ`. -/
abbrev Var163 : Type := Σ n, Sig163 n

/-- The free `𝔽₂`-algebra on `Σ n, Σₙ`. -/
abbrev A163 : Type := FreeAlgebra (ZMod 2) Var163

/-- A variable, as an element of the free algebra. -/
noncomputable abbrev g163 (v : Var163) : A163 := FreeAlgebra.ι (ZMod 2) v

/-- The variable `aᵢ`. -/
def va (i : ℕ) : Var163 := ⟨0, Gen163.a i⟩
/-- The variable `bᵢ`. -/
def vb (i : ℕ) : Var163 := ⟨0, Gen163.b i⟩
/-- The variable `cᵢ`. -/
def vc (i : ℕ) : Var163 := ⟨0, Gen163.c i⟩
/-- The variable `dᵢ`. -/
def vd (i : ℕ) : Var163 := ⟨0, Gen163.d i⟩

/-- The variable `x_S` for a finite `S ⊆ Σₙ`. -/
def vx {n : ℕ} (S : Finset (Sig163 n)) : Var163 := ⟨n + 1, Sig163.xv S⟩
/-- The variable `y_S` for a finite `S ⊆ Σₙ`. -/
def vy {n : ℕ} (S : Finset (Sig163 n)) : Var163 := ⟨n + 1, Sig163.yv S⟩

/-- The defining relations. -/
inductive Rel163 : A163 → A163 → Prop
  /-- Tower identification. -/
  | tower (n : ℕ) (v : Sig163 n) : Rel163 (g163 ⟨n, v⟩) (g163 ⟨n + 1, Sig163.up v⟩)
  /-- `∑_{i+j=n} aᵢcⱼ = 0`. -/
  | ac (n : ℕ) :
      Rel163 (∑ p ∈ Finset.antidiagonal n, g163 (va p.1) * g163 (vc p.2)) 0
  /-- `∑_{i+j=n} (aᵢdⱼ + bᵢcⱼ) = 0`. -/
  | adbc (n : ℕ) :
      Rel163 (∑ p ∈ Finset.antidiagonal n,
        (g163 (va p.1) * g163 (vd p.2) + g163 (vb p.1) * g163 (vc p.2))) 0
  /-- `∑_{i+j=n} bᵢdⱼ = 0`. -/
  | bd (n : ℕ) :
      Rel163 (∑ p ∈ Finset.antidiagonal n, g163 (vb p.1) * g163 (vd p.2)) 0
  /-- `x_S aⱼ = 0`. -/
  | xa {n : ℕ} (S : Finset (Sig163 n)) (j : ℕ) : Rel163 (g163 (vx S) * g163 (va j)) 0
  /-- `x_S bⱼ = 0`. -/
  | xb {n : ℕ} (S : Finset (Sig163 n)) (j : ℕ) : Rel163 (g163 (vx S) * g163 (vb j)) 0
  /-- `cⱼ y_S = 0`. -/
  | cy {n : ℕ} (S : Finset (Sig163 n)) (j : ℕ) : Rel163 (g163 (vc j) * g163 (vy S)) 0
  /-- `dⱼ y_S = 0`. -/
  | dy {n : ℕ} (S : Finset (Sig163 n)) (j : ℕ) : Rel163 (g163 (vd j) * g163 (vy S)) 0
  /-- `x_S s = 0` for `s ∈ S`. -/
  | xs {n : ℕ} (S : Finset (Sig163 n)) (s : Sig163 n) (hs : s ∈ S) :
      Rel163 (g163 (vx S) * g163 ⟨n, s⟩) 0
  /-- `s y_S = 0` for `s ∈ S`. -/
  | sy {n : ℕ} (S : Finset (Sig163 n)) (s : Sig163 n) (hs : s ∈ S) :
      Rel163 (g163 ⟨n, s⟩ * g163 (vy S)) 0

/-- DART `RING_000163`. -/
@[implicit_reducible]
noncomputable def R_163 := RingQuot Rel163

noncomputable instance : Ring R_163 := inferInstanceAs (Ring (RingQuot Rel163))

noncomputable instance : Algebra (ZMod 2) R_163 :=
  inferInstanceAs (Algebra (ZMod 2) (RingQuot Rel163))

/-- The quotient map from the free algebra. -/
noncomputable def mk163 : A163 →ₐ[ZMod 2] R_163 := RingQuot.mkAlgHom (ZMod 2) Rel163

/-! ### A `2 × 2` matrix specialization -/

/-- Value of a base variable: `a₀ ↦ E₁₂`, `c₀ ↦ E₁₁`, everything else `↦ 0`. -/
def val0163 : Gen163 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | .a 0 => !![0, 1; 0, 0]
  | .c 0 => !![1, 0; 0, 0]
  | _ => 0

/-- Value of a level-`n` variable: base variables as above, every `x_S`/`y_S` to `0`. -/
def valSig163 : ∀ n, Sig163 n → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | 0 => val0163
  | n + 1 => Sum.elim (valSig163 n) (fun _ => 0)

/-- Value of a variable of `Σ n, Σₙ`. -/
def valVar163 : Var163 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | ⟨n, v⟩ => valSig163 n v

@[simp] lemma valVar163_va_zero : valVar163 (va 0) = !![0, 1; 0, 0] := rfl

@[simp] lemma valVar163_va_succ (i : ℕ) : valVar163 (va (i + 1)) = 0 := rfl

@[simp] lemma valVar163_vb (i : ℕ) : valVar163 (vb i) = 0 := by
  cases i <;> rfl

@[simp] lemma valVar163_vc_zero : valVar163 (vc 0) = !![1, 0; 0, 0] := rfl

@[simp] lemma valVar163_vc_succ (i : ℕ) : valVar163 (vc (i + 1)) = 0 := rfl

@[simp] lemma valVar163_vd (i : ℕ) : valVar163 (vd i) = 0 := by
  cases i <;> rfl

@[simp] lemma valVar163_vx {n : ℕ} (S : Finset (Sig163 n)) : valVar163 (vx S) = 0 := rfl

@[simp] lemma valVar163_vy {n : ℕ} (S : Finset (Sig163 n)) : valVar163 (vy S) = 0 := rfl

@[simp] lemma valVar163_up {n : ℕ} (v : Sig163 n) :
    valVar163 ⟨n + 1, Sig163.up v⟩ = valVar163 ⟨n, v⟩ := rfl

/-- `E₁₂ E₁₁ = 0`: the only coefficient of `f(x)g(x)` that is not visibly zero under the
specialization below. -/
lemma e12_mul_e11_163 :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![1, 0; 0, 0] = 0 := by
  decide

/-- The specialization `R₁₆₃ → M₂(𝔽₂)` sending `a₀ ↦ E₁₂`, `c₀ ↦ E₁₁` and every other variable
to `0`.  All the defining relations are satisfied: the `x_S`, `y_S` relations because those
variables die, and the three coefficient families because `E₁₂E₁₁ = 0` is the only possibly
nonzero term. -/
noncomputable def ev163 : R_163 →ₐ[ZMod 2] Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) valVar163, by
    intro p q h
    induction h with
    | tower n v => simp only [g163, FreeAlgebra.lift_ι_apply]; rfl
    | ac n =>
        simp only [map_sum, map_mul, FreeAlgebra.lift_ι_apply, map_zero]
        refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
        cases i <;> cases j <;>
          simp only [valVar163_va_zero, valVar163_va_succ, valVar163_vc_zero,
            valVar163_vc_succ, mul_zero, zero_mul]
        exact e12_mul_e11_163
    | adbc n => simp
    | bd n => simp
    | xa S j => simp
    | xb S j => simp
    | cy S j => simp
    | dy S j => simp
    | xs S s hs => simp
    | sy S s hs => simp⟩

@[simp] lemma ev163_mk163 (z : A163) :
    ev163 (mk163 z) = FreeAlgebra.lift (ZMod 2) valVar163 z :=
  RingQuot.liftAlgHom_mkAlgHom_apply (ZMod 2) _ _ z

instance : Nontrivial R_163 := by
  refine ⟨0, 1, fun h => ?_⟩
  have h2 := congrArg ev163 h
  rw [map_zero, map_one] at h2
  exact zero_ne_one h2

/-! ### `R₁₆₃` is not commutative (`PROP_000001`)

The specialization `ev163` sends `a₀ ↦ E₁₂` and `c₀ ↦ E₁₁`, and `E₁₁E₁₂ = E₁₂ ≠ 0 = E₁₂E₁₁`. -/

/-- `RING_000163` is not commutative: the images of `a₀` and `c₀` in `M₂(𝔽₂)` do not commute. -/
theorem R_163_not_commutative : ¬ ∀ x y : R_163, x * y = y * x := by
  intro h
  have key := congrArg ev163 (h (mk163 (g163 (va 0))) (mk163 (g163 (vc 0))))
  simp only [map_mul, ev163_mk163, g163, FreeAlgebra.lift_ι_apply,
    valVar163_va_zero, valVar163_vc_zero] at key
  revert key
  decide

attribute [dart_ring] R_163

end DartLean
