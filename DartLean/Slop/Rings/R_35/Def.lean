module

public import Mathlib.Algebra.FreeAlgebra.Cardinality
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Matrix.Notation
public import DartLean.Attributes
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Data.Rat.Encodable

@[expose] public section

namespace DartLean

open Cardinal

/-! # `RING_000035` — Shepherdson's domain that is not stably finite

DART: *let `X = {s,t,u,v,w,x,y,z}` be indeterminates.  Let `R` be the free algebra over `ℚ` and
`X` modulo relations which make the matrix equation `AB = I₂` hold, where
`A = [[s,t],[u,v]]` and `B = [[w,x],[y,z]]`.*

Spelling out `AB = I₂` gives the four relations

```
s w + t y = 1,   s x + t z = 0,
u w + v y = 0,   u x + v z = 1.
```

Here the eight indeterminates are `FreeAlgebra ℚ (Fin 8)`'s generators in the order
`s, t, u, v, w, x, y, z` (`R_35.s`, …, `R_35.z` below), and the quotient is Mathlib's `RingQuot`
of the inductive relation `R_35Rel`.

`R_35.eval` is the universal property in the form that gets used: any eight elements of a
`ℚ`-algebra satisfying the same four equations induce a `ℚ`-algebra map out of `R_35`.  Two
instances of it carry the rest of this file:

* evaluating at `s = v = w = z = 1`, `t = u = x = y = 0` (i.e. `A = B = I₂` scalar) gives a
  surjection `R_35 → ℚ`, hence `Nontrivial R_35`, `Infinite R_35` and DART's cardinality `ℵ₀`;
* evaluating in `M₂(ℚ)` at the *block-diagonal* `A = diag(M, N)`, `B = diag(M⁻¹, N⁻¹)` with two
  non-commuting unipotent matrices `M`, `N` shows `s` and `v` do not commute in `R_35`, which is
  DART's `is_commutative = false` (`R_35_not_forall_mul_comm`).

**`R_35` is a domain** (Shepherdson; DART's `PROP_000008`, `CITE_000105`) is `DartLean.R_35.Norm.isDomain`,
proved at the end of this file by Cohn's elementary normal-form argument for his ring `U_{2,2}`;
see the section header there.  DART's three directly-recorded subsets (nilpotents `{0}`,
idempotents `{0,1}`, zero divisors `{0}`) are exactly what that gives, and are recorded as
consequences of it in `Subsets.lean`.
-/

/-- The free `ℚ`-algebra on the eight indeterminates `s, t, u, v, w, x, y, z`. -/
abbrev R_35Free := FreeAlgebra ℚ (Fin 8)

namespace R_35Free

/-- The `i`-th indeterminate. -/
noncomputable abbrev g (i : Fin 8) : R_35Free := FreeAlgebra.ι ℚ i

noncomputable abbrev s : R_35Free := g 0
noncomputable abbrev t : R_35Free := g 1
noncomputable abbrev u : R_35Free := g 2
noncomputable abbrev v : R_35Free := g 3
noncomputable abbrev w : R_35Free := g 4
noncomputable abbrev x : R_35Free := g 5
noncomputable abbrev y : R_35Free := g 6
noncomputable abbrev z : R_35Free := g 7

end R_35Free

open R_35Free in
/-- The four relations of `AB = I₂`. -/
inductive R_35Rel : R_35Free → R_35Free → Prop
  | r11 : R_35Rel (s * w + t * y) 1
  | r12 : R_35Rel (s * x + t * z) 0
  | r21 : R_35Rel (u * w + v * y) 0
  | r22 : R_35Rel (u * x + v * z) 1

/-- **DART's `RING_000035`**: Shepherdson's ring, the free `ℚ`-algebra on eight generators modulo
`AB = I₂`. -/
@[implicit_reducible]
def R_35 := RingQuot R_35Rel

noncomputable instance : Ring R_35 := inferInstanceAs (Ring (RingQuot R_35Rel))
noncomputable instance : Algebra ℚ R_35 := inferInstanceAs (Algebra ℚ (RingQuot R_35Rel))

namespace R_35

/-- The quotient map `R_35Free → R_35`. -/
noncomputable def mk : R_35Free →ₐ[ℚ] R_35 := RingQuot.mkAlgHom ℚ R_35Rel

theorem mk_surjective : Function.Surjective mk := RingQuot.mkAlgHom_surjective ℚ R_35Rel

noncomputable abbrev s : R_35 := mk R_35Free.s
noncomputable abbrev t : R_35 := mk R_35Free.t
noncomputable abbrev u : R_35 := mk R_35Free.u
noncomputable abbrev v : R_35 := mk R_35Free.v
noncomputable abbrev w : R_35 := mk R_35Free.w
noncomputable abbrev x : R_35 := mk R_35Free.x
noncomputable abbrev y : R_35 := mk R_35Free.y
noncomputable abbrev z : R_35 := mk R_35Free.z

/-- `AB = I₂` in `R_35`, entry `(1,1)`. -/
theorem rel11 : s * w + t * y = 1 := by
  rw [← map_one mk, ← map_mul, ← map_mul, ← map_add]
  exact RingQuot.mkAlgHom_rel ℚ R_35Rel.r11

theorem rel12 : s * x + t * z = 0 := by
  rw [← map_zero mk, ← map_mul, ← map_mul, ← map_add]
  exact RingQuot.mkAlgHom_rel ℚ R_35Rel.r12

theorem rel21 : u * w + v * y = 0 := by
  rw [← map_zero mk, ← map_mul, ← map_mul, ← map_add]
  exact RingQuot.mkAlgHom_rel ℚ R_35Rel.r21

theorem rel22 : u * x + v * z = 1 := by
  rw [← map_one mk, ← map_mul, ← map_mul, ← map_add]
  exact RingQuot.mkAlgHom_rel ℚ R_35Rel.r22

/-- **The universal property of `R_35`**: eight elements of a `ℚ`-algebra satisfying `AB = I₂`
induce a `ℚ`-algebra map out of `R_35`. -/
noncomputable def eval {A : Type*} [Ring A] [Algebra ℚ A] (f : Fin 8 → A)
    (h11 : f 0 * f 4 + f 1 * f 6 = 1) (h12 : f 0 * f 5 + f 1 * f 7 = 0)
    (h21 : f 2 * f 4 + f 3 * f 6 = 0) (h22 : f 2 * f 5 + f 3 * f 7 = 1) :
    R_35 →ₐ[ℚ] A :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ f, by
    rintro _ _ (_ | _ | _ | _) <;>
      simp only [map_add, map_mul, map_one, map_zero, FreeAlgebra.lift_ι_apply] <;>
      assumption⟩

@[simp] theorem eval_g {A : Type*} [Ring A] [Algebra ℚ A] (f : Fin 8 → A)
    (h11 : f 0 * f 4 + f 1 * f 6 = 1) (h12 : f 0 * f 5 + f 1 * f 7 = 0)
    (h21 : f 2 * f 4 + f 3 * f 6 = 0) (h22 : f 2 * f 5 + f 3 * f 7 = 1) (i : Fin 8) :
    eval f h11 h12 h21 h22 (mk (R_35Free.g i)) = f i := by
  rw [eval, mk, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

end R_35

/-! ### The scalar evaluation `R_35 → ℚ` -/

/-- `A = B = I₂` (scalar entries): `s = v = w = z = 1`, `t = u = x = y = 0`. -/
noncomputable def R_35_toRat : R_35 →ₐ[ℚ] ℚ :=
  R_35.eval ![1, 0, 0, 1, 1, 0, 0, 1] (by simp) (by simp) (by simp) (by simp)

theorem R_35_toRat_surjective : Function.Surjective R_35_toRat := fun q =>
  ⟨algebraMap ℚ R_35 q, by rw [AlgHom.commutes]; rfl⟩

instance : Nontrivial R_35 := R_35_toRat_surjective.nontrivial

instance : Infinite R_35 := Infinite.of_surjective _ R_35_toRat_surjective

instance : Countable R_35 := by
  have hfree : Countable R_35Free := by
    rw [← Cardinal.mk_le_aleph0_iff]
    rw [FreeAlgebra.cardinalMk_eq_max ℚ (Fin 8)]
    simp
  exact R_35.mk_surjective.countable

/-! ### `R_35` is not commutative -/

/-- The block-scalar evaluation in `M₂(ℚ)`: `A = diag(M, N)`, `B = diag(M⁻¹, N⁻¹)` for the two
non-commuting unipotent matrices `M = [[1,1],[0,1]]` and `N = [[1,0],[1,1]]`. -/
noncomputable def R_35_toMat : R_35 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  R_35.eval ![!![1, 1; 0, 1], 0, 0, !![1, 0; 1, 1], !![1, -1; 0, 1], 0, 0, !![1, 0; -1, 1]]
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp)

/-- **`R_35` is not commutative** — DART's `is_commutative = false`: `s` and `v` map to two
non-commuting unipotent matrices in `M₂(ℚ)`. -/
theorem R_35_not_forall_mul_comm : ¬ ∀ p q : R_35, p * q = q * p := by
  intro h
  have hsv := congrArg R_35_toMat (h R_35.s R_35.v)
  rw [map_mul, map_mul] at hsv
  rw [show (R_35.s : R_35) = R_35.mk (R_35Free.g 0) from rfl,
    show (R_35.v : R_35) = R_35.mk (R_35Free.g 3) from rfl, R_35_toMat, R_35.eval_g,
    R_35.eval_g] at hsv
  have h00 := congrFun (congrFun hsv 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-! ### Shepherdson's theorem: `R_35` is a domain

`R_35` is Cohn's ring `U_{2,2}` (after renaming `A ↔ B`), and the proof below is Cohn's own
elementary one: P. M. Cohn, *Some remarks on the invariant basis property*, Topology **5** (1966)
215–228, §5 — Theorem 5.2 computes the dependence number `λ(U_{m,n}) = m`, and the Corollary on
p. 224 concludes that `U_{m,n}` is a domain for `m > 1`.  Unwound for `m = n = 2`, and with
`FreeAlgebra ℚ (Fin 8)`'s words spelled out as `List (Fin 8)`, the argument is:

* **A normal form.**  Order the generators `s > t > u > v > w > x > y > z` and orient the four
  relations as `s w → 1 − t y`, `s x → −t z`, `u w → −v y`, `u x → 1 − v z`.  Every leading word
  starts in `{s,u}` (`isL`) and ends in `{w,x}` (`isR`); those sets are disjoint, so no two
  leading words overlap and the rewriting system is ambiguity-free.  The *reduced* words (`Red`:
  no factor `sw, sx, uw, ux`) therefore form a `ℚ`-basis of `R_35`.
* **The basis, without a diamond lemma.**  Rather than a confluence argument, the eight
  left-multiplication operators are *defined* directly on the free module `NM` on all words
  (`act`, `rho`): prepend the letter, unless that would create a forbidden pair, in which case
  apply the rewrite rule.  The four relations then hold on the nose (`rho_rel11`–`rho_rel22`),
  so `NM` is an `R_35`-module (`T`), and `psi r = r • δ_[]` is inverse to
  `phi : δ_W ↦ mk W` on reduced words (`psi_fw`, `psi_phi`).  Surjectivity of `phi` comes from
  the fact that its range is closed under left multiplication by a generator (`gen_mul_mem_Q`),
  so `psi` is injective (`eq_zero_of_psi_eq_zero`): `Red` is a basis.
* **Products of basis words.**  For reduced `W`, `V`, the product `mk W * mk V` has a *single*
  top-degree term `epsW W V • joinW W V` (`MUL`), where `joinW W V` is `W ++ V`, or
  `sigmaW W ++ tauW V` with a minus sign when the last letter of `W` and the first letter of `V`
  form a forbidden pair (`sigmaW` moves the last letter by `s↔t`, `u↔v`; `tauW` moves the first
  letter by `w↔y`, `x↔z`).
* **The top-degree part is a domain.**  This is Cohn's `λ ≥ 2`.  A word `P₁ ++ P₂` receives at
  most two contributions in the graded product (`barmul_coeff_one`, `barmul_coeff_two`).  If the
  top parts `a`, `b` of two nonzero elements had a vanishing graded product, then for
  `W₀ ∈ supp a`, `V₀ ∈ supp b` one gets both `sigmaW W₀ ∈ supp a` and a "mismatched" split whose
  only contribution is `a (sigmaW W₀) * b V₀ = 0` — a contradiction (`barmul_ne_zero`).
* Hence the degree is a valuation and `R_35` has no zero divisors
  (`mul_ne_zero_of_ne_zero`).
-/

namespace R_35.Norm

open Finsupp

/-! ## Letters -/

/-- The letters `s`, `u` (the left-hand sides of a rewrite rule start with one of these). -/
def isL (a : Fin 8) : Bool := a = 0 || a = 2

/-- The letters `w`, `x` (the left-hand sides of a rewrite rule end with one of these). -/
def isR (a : Fin 8) : Bool := a = 4 || a = 5

/-- `a b` is the left-hand side of one of the four rewrite rules. -/
def badPair (a b : Fin 8) : Bool := isL a && isR b

/-- `s ↔ t`, `u ↔ v`; fixes `w, x, y, z`. -/
def sgm : Fin 8 → Fin 8 := ![1, 0, 3, 2, 4, 5, 6, 7]

/-- `w ↔ y`, `x ↔ z`; fixes `s, t, u, v`. -/
def tau : Fin 8 → Fin 8 := ![0, 1, 2, 3, 6, 7, 4, 5]

/-- The Kronecker delta of the rewrite rule `ℓ r → del ℓ r - (sgm ℓ) (tau r)`. -/
def del (l r : Fin 8) : ℚ := if (l = 0 ∧ r = 4) ∨ (l = 2 ∧ r = 5) then 1 else 0

theorem sgm_sgm (a : Fin 8) : sgm (sgm a) = a := by fin_cases a <;> rfl

theorem tau_tau (a : Fin 8) : tau (tau a) = a := by fin_cases a <;> rfl

theorem isL_sgm_of_isL (a : Fin 8) (h : isL a = true) : isL (sgm a) = false := by
  fin_cases a <;> simp_all [isL, sgm]

theorem isR_tau_of_isR (a : Fin 8) (h : isR a = true) : isR (tau a) = false := by
  fin_cases a <;> simp_all [isR, tau]

theorem badPair_sgm (a b : Fin 8) (h : isL a = true) : badPair (sgm a) b = false := by
  simp [badPair, isL_sgm_of_isL a h]

theorem badPair_tau (a b : Fin 8) (h : isR b = true) : badPair a (tau b) = false := by
  simp [badPair, isR_tau_of_isR b h]

/-! ## Words -/

/-- First letter of a word; `0` (which is not in `isR`) for the empty word. -/
def headLtr : List (Fin 8) → Fin 8
  | [] => 0
  | a :: _ => a

/-- Last letter of a word; `4` (which is not in `isL`) for the empty word. -/
def lastLtr : List (Fin 8) → Fin 8
  | [] => 4
  | [a] => a
  | _ :: b :: t => lastLtr (b :: t)

/-- A word is *reduced* if it contains no factor from `{sw, sx, uw, ux}`. -/
def Red : List (Fin 8) → Prop
  | [] => True
  | a :: l => badPair a (headLtr l) = false ∧ Red l

/-- `W` with its last letter moved by `sgm`. -/
def sigmaW : List (Fin 8) → List (Fin 8)
  | [] => []
  | [a] => [sgm a]
  | a :: b :: t => a :: sigmaW (b :: t)

/-- `V` with its first letter moved by `tau`. -/
def tauW : List (Fin 8) → List (Fin 8)
  | [] => []
  | a :: t => tau a :: t

@[simp] theorem headLtr_cons (a : Fin 8) (l : List (Fin 8)) : headLtr (a :: l) = a := rfl

@[simp] theorem lastLtr_cons_cons (a b : Fin 8) (t : List (Fin 8)) :
    lastLtr (a :: b :: t) = lastLtr (b :: t) := rfl

@[simp] theorem lastLtr_singleton (a : Fin 8) : lastLtr [a] = a := rfl

@[simp] theorem Red_nil : Red [] := trivial

theorem Red_cons {a : Fin 8} {l : List (Fin 8)} :
    Red (a :: l) ↔ badPair a (headLtr l) = false ∧ Red l := Iff.rfl

theorem Red.tail {a : Fin 8} {l : List (Fin 8)} (h : Red (a :: l)) : Red l := h.2

@[simp] theorem sigmaW_nil : sigmaW [] = [] := rfl

@[simp] theorem sigmaW_singleton (a : Fin 8) : sigmaW [a] = [sgm a] := rfl

@[simp] theorem sigmaW_cons_cons (a b : Fin 8) (t : List (Fin 8)) :
    sigmaW (a :: b :: t) = a :: sigmaW (b :: t) := rfl

@[simp] theorem tauW_nil : tauW [] = [] := rfl

@[simp] theorem tauW_cons (a : Fin 8) (t : List (Fin 8)) : tauW (a :: t) = tau a :: t := rfl

@[simp] theorem isR_sgm (a : Fin 8) : isR (sgm a) = isR a := by fin_cases a <;> rfl

@[simp] theorem isL_tau (a : Fin 8) : isL (tau a) = isL a := by fin_cases a <;> rfl

@[simp] theorem badPair_right_nil (a : Fin 8) : badPair a (headLtr []) = false := by
  simp [badPair, isR, headLtr]

@[simp] theorem badPair_nil_left (b : Fin 8) : badPair (lastLtr []) b = false := by
  simp [badPair, isL, lastLtr]

@[simp] theorem badPair_sgm_right (a b : Fin 8) : badPair a (sgm b) = badPair a b := by
  simp [badPair]

@[simp] theorem badPair_tau_left (a b : Fin 8) : badPair (tau a) b = badPair a b := by
  simp [badPair]

@[simp] theorem length_sigmaW (W : List (Fin 8)) : (sigmaW W).length = W.length := by
  induction W with
  | nil => rfl
  | cons a t ih => cases t with
    | nil => rfl
    | cons b t' => simpa using ih

@[simp] theorem length_tauW (V : List (Fin 8)) : (tauW V).length = V.length := by
  cases V <;> rfl

theorem sigmaW_ne_nil {W : List (Fin 8)} (h : W ≠ []) : sigmaW W ≠ [] := by
  intro hc
  apply h
  have := length_sigmaW W
  rw [hc] at this
  simp only [List.length_nil] at this
  exact List.eq_nil_of_length_eq_zero this.symm

theorem sigmaW_cons {a : Fin 8} {t : List (Fin 8)} (h : t ≠ []) :
    sigmaW (a :: t) = a :: sigmaW t := by
  cases t with
  | nil => exact absurd rfl h
  | cons b t' => rfl

theorem lastLtr_cons {a : Fin 8} {L : List (Fin 8)} (h : L ≠ []) :
    lastLtr (a :: L) = lastLtr L := by
  cases L with
  | nil => exact absurd rfl h
  | cons b t => rfl

@[simp] theorem sigmaW_sigmaW (W : List (Fin 8)) : sigmaW (sigmaW W) = W := by
  induction W with
  | nil => rfl
  | cons a t ih => cases t with
    | nil => simp [sgm_sgm]
    | cons b t' =>
      rw [sigmaW_cons_cons, sigmaW_cons (sigmaW_ne_nil (by simp)), ih]

@[simp] theorem tauW_tauW (V : List (Fin 8)) : tauW (tauW V) = V := by
  cases V with
  | nil => rfl
  | cons a t => simp [tau_tau]

@[simp] theorem lastLtr_sigmaW (W : List (Fin 8)) : lastLtr (sigmaW W) = sgm (lastLtr W) := by
  induction W with
  | nil => rfl
  | cons a t ih => cases t with
    | nil => rfl
    | cons b t' =>
      rw [sigmaW_cons_cons, lastLtr_cons (sigmaW_ne_nil (by simp)), ih, lastLtr_cons_cons]

@[simp] theorem headLtr_tauW (V : List (Fin 8)) : headLtr (tauW V) = tau (headLtr V) := by
  cases V <;> rfl

theorem Red_sigmaW : ∀ {W : List (Fin 8)}, Red W → Red (sigmaW W)
  | [], _ => trivial
  | [a], _ => ⟨by simp, trivial⟩
  | a :: b :: t, h => by
    refine ⟨?_, Red_sigmaW h.2⟩
    cases t with
    | nil => simpa using h.1
    | cons c t' => simpa using h.1

theorem Red_tauW {V : List (Fin 8)} (h : Red V) : Red (tauW V) := by
  cases V with
  | nil => exact trivial
  | cons a t => exact ⟨by simpa using h.1, h.2⟩

theorem Red_append (A B : List (Fin 8)) :
    Red (A ++ B) ↔ Red A ∧ Red B ∧ badPair (lastLtr A) (headLtr B) = false := by
  induction A with
  | nil => simp [Red]
  | cons a A' ih =>
    cases A' with
    | nil =>
      simp only [List.cons_append, List.nil_append, Red_cons, lastLtr_singleton]
      constructor
      · exact fun h => ⟨⟨by simp, trivial⟩, h.2, h.1⟩
      · exact fun h => ⟨h.2.2, h.2.1⟩
    | cons b t =>
      rw [List.cons_append, Red_cons, ih]
      simp only [List.cons_append, headLtr_cons, Red_cons, lastLtr_cons_cons]
      tauto

/-! ## The free module on all words, and the eight operators -/

/-- The free `ℚ`-module on *all* words in the eight letters. -/
abbrev NM := List (Fin 8) →₀ ℚ

/-- Left multiplication by the letter `l`, on basis words.  The four rewrite rules
`l r → del l r - (sgm l) (tau r)` are built in. -/
noncomputable def act (l : Fin 8) : List (Fin 8) → NM
  | [] => single [l] 1
  | r :: W =>
      if badPair l r then del l r • single W 1 - single (sgm l :: tau r :: W) 1
      else single (l :: r :: W) 1

/-- Left multiplication by the letter `l` as a `ℚ`-linear endomorphism of `NM`. -/
noncomputable def rho (l : Fin 8) : Module.End ℚ NM := Finsupp.linearCombination ℚ (act l)

@[simp] theorem rho_single (l : Fin 8) (W : List (Fin 8)) : rho l (single W 1) = act l W := by
  simp [rho]

theorem act_of_not_isL {l : Fin 8} (h : isL l = false) (W : List (Fin 8)) :
    act l W = single (l :: W) 1 := by
  cases W with
  | nil => rfl
  | cons r W' => simp [act, badPair, h]

theorem rho_of_not_isL {l : Fin 8} (h : isL l = false) (W : List (Fin 8)) :
    rho l (single W 1) = single (l :: W) 1 := by
  rw [rho_single, act_of_not_isL h]

theorem act_of_not_bad {l : Fin 8} {W : List (Fin 8)} (h : badPair l (headLtr W) = false) :
    act l W = single (l :: W) 1 := by
  cases W with
  | nil => rfl
  | cons r W' => simp only [headLtr_cons] at h; simp [act, h]

theorem act_of_bad {l r : Fin 8} (W : List (Fin 8)) (h : badPair l r = true) :
    act l (r :: W) = del l r • single W 1 - single (sgm l :: tau r :: W) 1 := by
  simp [act, h]

/-- Two linear maps out of `NM` agree as soon as they agree on the basis words. -/
theorem NM_ext {N : Type*} [AddCommGroup N] [Module ℚ N] {f g : NM →ₗ[ℚ] N}
    (h : ∀ W, f (single W 1) = g (single W 1)) : f = g :=
  Finsupp.lhom_ext' fun W => LinearMap.ext_ring (by simpa using h W)

@[simp] theorem sgm_zero : sgm 0 = 1 := by decide
@[simp] theorem sgm_two : sgm 2 = 3 := by decide
@[simp] theorem tau_four : tau 4 = 6 := by decide
@[simp] theorem tau_five : tau 5 = 7 := by decide
@[simp] theorem del_zero_four : del 0 4 = 1 := by simp [del]
@[simp] theorem del_zero_five : del 0 5 = 0 := by simp [del]
@[simp] theorem del_two_four : del 2 4 = 0 := by simp [del]
@[simp] theorem del_two_five : del 2 5 = 1 := by simp [del]

theorem rho_rel11 : rho 0 * rho 4 + rho 1 * rho 6 = 1 := by
  refine NM_ext fun W => ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self,
    rho_of_not_isL (show isL 4 = false by decide),
    rho_of_not_isL (show isL 6 = false by decide),
    rho_of_not_isL (show isL 1 = false by decide), rho_single,
    act_of_bad W (show badPair 0 4 = true by decide)]
  simp

theorem rho_rel12 : rho 0 * rho 5 + rho 1 * rho 7 = 0 := by
  refine NM_ext fun W => ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply,
    rho_of_not_isL (show isL 5 = false by decide),
    rho_of_not_isL (show isL 7 = false by decide),
    rho_of_not_isL (show isL 1 = false by decide), rho_single,
    act_of_bad W (show badPair 0 5 = true by decide)]
  simp

theorem rho_rel21 : rho 2 * rho 4 + rho 3 * rho 6 = 0 := by
  refine NM_ext fun W => ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply,
    rho_of_not_isL (show isL 4 = false by decide),
    rho_of_not_isL (show isL 6 = false by decide),
    rho_of_not_isL (show isL 3 = false by decide), rho_single,
    act_of_bad W (show badPair 2 4 = true by decide)]
  simp

theorem rho_rel22 : rho 2 * rho 5 + rho 3 * rho 7 = 1 := by
  refine NM_ext fun W => ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self,
    rho_of_not_isL (show isL 5 = false by decide),
    rho_of_not_isL (show isL 7 = false by decide),
    rho_of_not_isL (show isL 3 = false by decide), rho_single,
    act_of_bad W (show badPair 2 5 = true by decide)]
  simp

/-! ## `NM` is an `R_35`-module, and the reduced words are a basis -/

/-- The action of `R_35` on `NM`, from the universal property. -/
noncomputable def T : R_35 →ₐ[ℚ] Module.End ℚ NM :=
  R_35.eval (fun i => rho i) rho_rel11 rho_rel12 rho_rel21 rho_rel22

@[simp] theorem T_gen (i : Fin 8) : T (R_35.mk (FreeAlgebra.ι ℚ i)) = rho i := by
  rw [T, R_35.eval_g]

/-- The monomial of a word in the free algebra. -/
noncomputable def fw (W : List (Fin 8)) : R_35Free := (W.map (FreeAlgebra.ι ℚ)).prod

@[simp] theorem fw_nil : fw [] = 1 := rfl

@[simp] theorem fw_cons (l : Fin 8) (W : List (Fin 8)) :
    fw (l :: W) = FreeAlgebra.ι ℚ l * fw W := rfl

/-- The action of the monomial of `W`. -/
noncomputable def actW (W : List (Fin 8)) : Module.End ℚ NM := T (R_35.mk (fw W))

@[simp] theorem actW_nil : actW [] = 1 := by simp [actW]

theorem actW_cons (l : Fin 8) (W : List (Fin 8)) : actW (l :: W) = rho l * actW W := by
  simp [actW, map_mul]

/-- The `ℚ`-linear map `R_35 → NM`, `r ↦ r • δ_[]`. -/
noncomputable def psi : R_35 →ₗ[ℚ] NM where
  toFun r := T r (single [] 1)
  map_add' a b := by simp
  map_smul' c a := by simp

theorem psi_apply (r : R_35) : psi r = T r (single [] 1) := rfl

/-- The `ℚ`-linear map `NM → R_35` sending a word to its image in `R_35`. -/
noncomputable def phi : NM →ₗ[ℚ] R_35 := Finsupp.linearCombination ℚ fun W => R_35.mk (fw W)

@[simp] theorem phi_single (W : List (Fin 8)) : phi (single W 1) = R_35.mk (fw W) := by
  simp [phi]

theorem psi_actW (W : List (Fin 8)) : psi (R_35.mk (fw W)) = actW W (single [] 1) := rfl

theorem psi_fw : ∀ {W : List (Fin 8)}, Red W → psi (R_35.mk (fw W)) = single W 1
  | [], _ => by rw [psi_actW, actW_nil, one_apply_eq_self]
  | l :: W', h => by
    rw [psi_actW, actW_cons, mul_apply_eq_comp, ← psi_actW, psi_fw h.2, rho_single,
      act_of_not_bad h.1]

/-! ### The four rewrite rules, in `R_35` -/

theorem mk_mul_gen {l r : Fin 8} (h : badPair l r = true) :
    R_35.mk (FreeAlgebra.ι ℚ l) * R_35.mk (FreeAlgebra.ι ℚ r) =
      del l r • 1 - R_35.mk (FreeAlgebra.ι ℚ (sgm l)) * R_35.mk (FreeAlgebra.ι ℚ (tau r)) := by
  simp only [badPair, Bool.and_eq_true, isL, isR, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hr⟩ := h
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;>
    simp only [sgm_zero, sgm_two, tau_four, tau_five, del_zero_four, del_zero_five,
      del_two_four, del_two_five, one_smul, zero_smul]
  · exact eq_sub_of_add_eq R_35.rel11
  · exact eq_sub_of_add_eq (by simpa using R_35.rel12)
  · exact eq_sub_of_add_eq (by simpa using R_35.rel21)
  · exact eq_sub_of_add_eq R_35.rel22

theorem phi_act (l : Fin 8) (W : List (Fin 8)) :
    phi (act l W) = R_35.mk (FreeAlgebra.ι ℚ l) * phi (single W 1) := by
  cases W with
  | nil => simp [act]
  | cons r W' =>
    by_cases h : badPair l r = true
    · rw [act_of_bad W' h]
      simp only [map_sub, map_smul, phi_single, fw_cons, map_mul]
      conv_rhs => rw [← mul_assoc, mk_mul_gen h]
      rw [sub_mul, smul_mul_assoc, one_mul, mul_assoc]
    · simp only [Bool.not_eq_true] at h
      rw [show act l (r :: W') = single (l :: r :: W') 1 by simp [act, h]]
      simp

theorem phi_rho (l : Fin 8) (m : NM) :
    phi (rho l m) = R_35.mk (FreeAlgebra.ι ℚ l) * phi m := by
  have : phi ∘ₗ (rho l : NM →ₗ[ℚ] NM) =
      (LinearMap.mulLeft ℚ (R_35.mk (FreeAlgebra.ι ℚ l))).comp phi := by
    refine NM_ext fun W => ?_
    simpa using phi_act l W
  exact congrArg (fun f : NM →ₗ[ℚ] R_35 => f m) this

/-! ### The span of the reduced words -/

/-- The `ℚ`-submodule of `NM` spanned by the reduced words. -/
noncomputable def Vred : Submodule ℚ NM := Finsupp.supported ℚ ℚ {W | Red W}

theorem single_mem_Vred {W : List (Fin 8)} (h : Red W) : single W 1 ∈ Vred :=
  Finsupp.single_mem_supported ℚ 1 h

theorem supported_le {N : Type*} [AddCommGroup N] [Module ℚ N] (s : Set (List (Fin 8)))
    (f : NM →ₗ[ℚ] N) (P : Submodule ℚ N) (h : ∀ W ∈ s, f (single W 1) ∈ P) :
    ∀ m ∈ Finsupp.supported ℚ ℚ s, f m ∈ P := by
  intro m hm
  have hle : Finsupp.supported ℚ ℚ s ≤ P.comap f := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨W, hW, rfl⟩
    exact h W hW
  exact hle hm

theorem act_mem_Vred (l : Fin 8) {W : List (Fin 8)} (h : Red W) : act l W ∈ Vred := by
  by_cases hb : badPair l (headLtr W) = true
  · cases W with
    | nil => simp [badPair, isR, headLtr] at hb
    | cons r W' =>
      rw [headLtr_cons] at hb
      rw [act_of_bad W' hb]
      have hlr : isL l = true ∧ isR r = true := by
        simpa [badPair] using hb
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (single_mem_Vred h.2))
        (single_mem_Vred ⟨?_, ?_, h.2⟩)
      · rw [headLtr_cons]
        exact badPair_sgm l (tau r) hlr.1
      · rw [badPair_tau_left]
        exact h.1
  · simp only [Bool.not_eq_true] at hb
    exact act_of_not_bad hb ▸ single_mem_Vred ⟨hb, h⟩

theorem rho_mem_Vred (l : Fin 8) {m : NM} (hm : m ∈ Vred) : rho l m ∈ Vred :=
  supported_le _ (rho l) Vred (fun W hW => by rw [rho_single]; exact act_mem_Vred l hW) m hm

theorem psi_phi {m : NM} (hm : m ∈ Vred) : psi (phi m) = m := by
  have := supported_le {W | Red W} (psi ∘ₗ phi - LinearMap.id) ⊥ ?_ m hm
  · rw [Submodule.mem_bot] at this
    simpa [sub_eq_zero] using this
  · intro W hW
    simp only [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      phi_single, psi_fw hW, sub_self]

/-- The `ℚ`-span, inside `R_35`, of the images of the reduced words. -/
noncomputable def Q : Submodule ℚ R_35 := Submodule.map phi Vred

theorem one_mem_Q : (1 : R_35) ∈ Q :=
  ⟨single [] 1, single_mem_Vred Red_nil, by simp⟩

theorem gen_mul_mem_Q (l : Fin 8) {q : R_35} (hq : q ∈ Q) :
    R_35.mk (FreeAlgebra.ι ℚ l) * q ∈ Q := by
  obtain ⟨m, hm, rfl⟩ := hq
  exact ⟨rho l m, rho_mem_Vred l hm, phi_rho l m⟩

theorem fw_mul_mem_Q : ∀ {W : List (Fin 8)}, Red W → ∀ {q : R_35}, q ∈ Q →
    R_35.mk (fw W) * q ∈ Q
  | [], _, _, hq => by simpa using hq
  | l :: W', h, q, hq => by
    rw [fw_cons, map_mul, mul_assoc]
    exact gen_mul_mem_Q l (fw_mul_mem_Q h.2 hq)

theorem mul_mem_Q {q q' : R_35} (hq : q ∈ Q) (hq' : q' ∈ Q) : q * q' ∈ Q := by
  obtain ⟨m, hm, rfl⟩ := hq
  exact supported_le _ ((LinearMap.mulRight ℚ q').comp phi) Q
    (fun W hW => by simpa using fw_mul_mem_Q hW hq') m hm

theorem mk_mem_Q (a : R_35Free) : R_35.mk a ∈ Q := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ one_mem_Q
  | grade1 x => simpa using gen_mul_mem_Q x one_mem_Q
  | mul a b ha hb => rw [map_mul]; exact mul_mem_Q ha hb
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

theorem exists_rep (r : R_35) : ∃ m ∈ Vred, phi m = r := by
  obtain ⟨a, rfl⟩ := R_35.mk_surjective r
  exact mk_mem_Q a

theorem psi_mem_Vred (r : R_35) : psi r ∈ Vred := by
  obtain ⟨m, hm, rfl⟩ := exists_rep r
  rw [psi_phi hm]
  exact hm

theorem eq_zero_of_psi_eq_zero {r : R_35} (h : psi r = 0) : r = 0 := by
  obtain ⟨m, hm, rfl⟩ := exists_rep r
  rw [psi_phi hm] at h
  rw [h, map_zero]

theorem psi_ne_zero {r : R_35} (h : r ≠ 0) : psi r ≠ 0 := fun hc => h (eq_zero_of_psi_eq_zero hc)

/-- `psi` turns multiplication in `R_35` into the bilinear map `Tact`. -/
noncomputable def Tact : NM →ₗ[ℚ] Module.End ℚ NM := Finsupp.linearCombination ℚ actW

@[simp] theorem Tact_single (W : List (Fin 8)) : Tact (single W 1) = actW W := by simp [Tact]

theorem Tact_eq (m : NM) : Tact m = T (phi m) := by
  have : Tact = (T : R_35 →ₐ[ℚ] Module.End ℚ NM).toLinearMap ∘ₗ phi :=
    NM_ext fun W => by simp [actW]
  exact congrArg (fun f : NM →ₗ[ℚ] Module.End ℚ NM => f m) this

theorem psi_mul (r r' : R_35) : psi (r * r') = Tact (psi r) (psi r') := by
  obtain ⟨m, hm, rfl⟩ := exists_rep r
  rw [psi_phi hm, Tact_eq, psi_apply, psi_apply, map_mul, mul_apply_eq_comp]

/-! ## The degree filtration -/

/-- The span of the words of length `< d`. -/
noncomputable def Flt (d : ℕ) : Submodule ℚ NM := Finsupp.supported ℚ ℚ {W | W.length < d}

theorem Flt_mono {d e : ℕ} (h : d ≤ e) : Flt d ≤ Flt e :=
  Finsupp.supported_mono fun _ hW => lt_of_lt_of_le hW h

theorem single_mem_Flt {W : List (Fin 8)} {d : ℕ} (h : W.length < d) : single W 1 ∈ Flt d :=
  Finsupp.single_mem_supported ℚ 1 h

theorem apply_eq_zero_of_mem_Flt {z : NM} {d : ℕ} (hz : z ∈ Flt d) {P : List (Fin 8)}
    (hP : d ≤ P.length) : z P = 0 := by
  rw [Flt, Finsupp.mem_supported'] at hz
  exact hz P (by simpa using Nat.not_lt.2 hP)

theorem act_mem_Flt (l : Fin 8) {W : List (Fin 8)} {d : ℕ} (h : W.length < d) :
    act l W ∈ Flt (d + 1) := by
  by_cases hb : badPair l (headLtr W) = true
  · cases W with
    | nil => simp [badPair, isR, headLtr] at hb
    | cons r W' =>
      rw [headLtr_cons] at hb
      rw [act_of_bad W' hb]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (single_mem_Flt ?_))
        (single_mem_Flt ?_)
      · simp only [List.length_cons] at h; omega
      · simp only [List.length_cons] at h ⊢; omega
  · simp only [Bool.not_eq_true] at hb
    rw [act_of_not_bad hb]
    exact single_mem_Flt (by simp only [List.length_cons]; omega)

theorem rho_mem_Flt (l : Fin 8) {d : ℕ} {m : NM} (hm : m ∈ Flt d) : rho l m ∈ Flt (d + 1) :=
  supported_le _ (rho l) (Flt (d + 1))
    (fun W hW => by rw [rho_single]; exact act_mem_Flt l hW) m hm

theorem actW_mem_Flt : ∀ (W : List (Fin 8)) {d : ℕ} {m : NM}, m ∈ Flt d →
    actW W m ∈ Flt (W.length + d)
  | [], _, _, hm => by simpa using hm
  | l :: W', d, m, hm => by
    rw [actW_cons, mul_apply_eq_comp]
    exact (Flt_mono (by simp only [List.length_cons]; omega))
      (rho_mem_Flt l (actW_mem_Flt W' hm))

theorem supported_le₂ {N : Type*} [AddCommGroup N] [Module ℚ N] {s t : Set (List (Fin 8))}
    (F : NM →ₗ[ℚ] NM →ₗ[ℚ] N)
    (P : Submodule ℚ N) (h : ∀ W ∈ s, ∀ V ∈ t, F (single W 1) (single V 1) ∈ P) :
    ∀ a ∈ Finsupp.supported ℚ ℚ s, ∀ b ∈ Finsupp.supported ℚ ℚ t, F a b ∈ P := by
  intro a ha b hb
  refine supported_le s ((LinearMap.applyₗ b).comp F) P (fun W hW => ?_) a ha
  exact supported_le t (F (single W 1)) P (fun V hV => h W hW V hV) b hb

theorem Tact_mem_Flt {da db : ℕ} {a b : NM} (ha : a ∈ Flt (da + 1)) (hb : b ∈ Flt db) :
    Tact a b ∈ Flt (da + db) := by
  refine supported_le _ ((LinearMap.applyₗ b).comp Tact) (Flt (da + db)) (fun W hW => ?_) a ha
  have : W.length ≤ da := by simpa using Nat.lt_succ_iff.1 hW
  simpa using (Flt_mono (by omega)) (actW_mem_Flt W hb)

/-! ## The top-degree term of a product of two reduced words -/

/-- Do the last letter of `W` and the first letter of `V` form a rewrite-rule pair? -/
def bad2 (W V : List (Fin 8)) : Bool := badPair (lastLtr W) (headLtr V)

/-- The single top-degree word of the product of two reduced words. -/
def joinW (W V : List (Fin 8)) : List (Fin 8) :=
  if bad2 W V = true then sigmaW W ++ tauW V else W ++ V

/-- The sign of the top-degree term of the product of two reduced words. -/
def epsW (W V : List (Fin 8)) : ℚ := if bad2 W V = true then -1 else 1

theorem joinW_of_bad2 {W V : List (Fin 8)} (h : bad2 W V = true) :
    joinW W V = sigmaW W ++ tauW V := by simp [joinW, h]

theorem joinW_of_not_bad2 {W V : List (Fin 8)} (h : bad2 W V = false) : joinW W V = W ++ V := by
  simp [joinW, h]

theorem epsW_of_bad2 {W V : List (Fin 8)} (h : bad2 W V = true) : epsW W V = -1 := by
  simp [epsW, h]

theorem epsW_of_not_bad2 {W V : List (Fin 8)} (h : bad2 W V = false) : epsW W V = 1 := by
  simp [epsW, h]

@[simp] theorem bad2_nil_left (V : List (Fin 8)) : bad2 [] V = false := by
  simp [bad2, badPair, isL, lastLtr]

@[simp] theorem joinW_nil_left (V : List (Fin 8)) : joinW [] V = V := by
  rw [joinW_of_not_bad2 (bad2_nil_left V), List.nil_append]

@[simp] theorem epsW_nil_left (V : List (Fin 8)) : epsW [] V = 1 :=
  epsW_of_not_bad2 (bad2_nil_left V)

theorem bad2_cons {l : Fin 8} {W' V : List (Fin 8)} (h : W' ≠ []) :
    bad2 (l :: W') V = bad2 W' V := by rw [bad2, bad2, lastLtr_cons h]

theorem joinW_cons {l : Fin 8} {W' V : List (Fin 8)} (h : W' ≠ []) :
    joinW (l :: W') V = l :: joinW W' V := by
  by_cases hb : bad2 W' V = true
  · rw [joinW_of_bad2 (by rwa [bad2_cons h]), joinW_of_bad2 hb, sigmaW_cons h, List.cons_append]
  · simp only [Bool.not_eq_true] at hb
    rw [joinW_of_not_bad2 (by rwa [bad2_cons h]), joinW_of_not_bad2 hb, List.cons_append]

theorem epsW_cons {l : Fin 8} {W' V : List (Fin 8)} (h : W' ≠ []) :
    epsW (l :: W') V = epsW W' V := by rw [epsW, epsW, bad2_cons h]

@[simp] theorem length_joinW (W V : List (Fin 8)) :
    (joinW W V).length = W.length + V.length := by
  by_cases hb : bad2 W V = true
  · rw [joinW_of_bad2 hb]; simp
  · simp only [Bool.not_eq_true] at hb; rw [joinW_of_not_bad2 hb]; simp

theorem headLtr_append {A B : List (Fin 8)} (h : A ≠ []) : headLtr (A ++ B) = headLtr A := by
  cases A with
  | nil => exact absurd rfl h
  | cons a t => rfl

theorem badPair_headLtr_sigmaW (l : Fin 8) (W : List (Fin 8))
    (h : badPair l (headLtr W) = false) : badPair l (headLtr (sigmaW W)) = false := by
  cases W with
  | nil => simp
  | cons a t => cases t with
    | nil => simpa using h
    | cons b t' => simpa using h

theorem badPair_headLtr_joinW {l : Fin 8} {W' : List (Fin 8)} (hW : Red (l :: W'))
    (hne : W' ≠ []) (V : List (Fin 8)) : badPair l (headLtr (joinW W' V)) = false := by
  by_cases hb : bad2 W' V = true
  · rw [joinW_of_bad2 hb, headLtr_append (sigmaW_ne_nil hne)]
    exact badPair_headLtr_sigmaW l W' hW.1
  · simp only [Bool.not_eq_true] at hb
    rw [joinW_of_not_bad2 hb, headLtr_append hne]
    exact hW.1

theorem Red_joinW {W V : List (Fin 8)} (hW : Red W) (hV : Red V) : Red (joinW W V) := by
  by_cases hb : bad2 W V = true
  · rw [joinW_of_bad2 hb, Red_append]
    refine ⟨Red_sigmaW hW, Red_tauW hV, ?_⟩
    have hl : isL (lastLtr W) = true := (by simpa [bad2, badPair] using hb : _ ∧ _).1
    rw [lastLtr_sigmaW, headLtr_tauW]
    exact badPair_sgm _ _ hl
  · simp only [Bool.not_eq_true] at hb
    rw [joinW_of_not_bad2 hb, Red_append]
    exact ⟨hW, hV, hb⟩

/-- **The multiplication formula.**  The product of the images of two reduced words has a single
top-degree term, `epsW W V • joinW W V`. -/
theorem MUL : ∀ {W V : List (Fin 8)}, Red W → Red V →
    actW W (single V 1) - epsW W V • single (joinW W V) 1 ∈ Flt (W.length + V.length)
  | [], V, _, _ => by simp
  | [l], V, hW, hV => by
    have hact : actW [l] (single V 1) = act l V := by
      rw [actW_cons, actW_nil, mul_one, rho_single]
    by_cases hb : bad2 [l] V = true
    · have hbl : badPair l (headLtr V) = true := hb
      cases V with
      | nil => simp [badPair, isR, headLtr] at hbl
      | cons r V' =>
        rw [headLtr_cons] at hbl
        have key : actW [l] (single (r :: V') 1)
            - epsW [l] (r :: V') • single (joinW [l] (r :: V')) 1 = del l r • single V' 1 := by
          rw [hact, act_of_bad V' hbl, epsW_of_bad2 hb, joinW_of_bad2 hb, sigmaW_singleton,
            tauW_cons, List.singleton_append, neg_one_smul, sub_neg_eq_add, sub_add_cancel]
        rw [key]
        exact Submodule.smul_mem _ _
          (single_mem_Flt (by simp only [List.length_cons, List.length_nil]; omega))
    · simp only [Bool.not_eq_true] at hb
      have hbl : badPair l (headLtr V) = false := hb
      rw [hact, act_of_not_bad hbl, epsW_of_not_bad2 hb, joinW_of_not_bad2 hb]
      simp
  | l :: c :: W'', V, hW, hV => by
    have hne : (c :: W'') ≠ [] := by simp
    have hih := MUL (W := c :: W'') hW.2 hV
    have key : actW (l :: c :: W'') (single V 1)
        - epsW (l :: c :: W'') V • single (joinW (l :: c :: W'') V) 1
        = rho l (actW (c :: W'') (single V 1)
            - epsW (c :: W'') V • single (joinW (c :: W'') V) 1) := by
      rw [map_sub, map_smul, rho_single, act_of_not_bad (badPair_headLtr_joinW hW hne V),
        actW_cons, mul_apply_eq_comp, epsW_cons hne, joinW_cons hne]
    rw [key]
    exact (Flt_mono (by simp only [List.length_cons]; omega)) (rho_mem_Flt l hih)

/-! ## The top-degree ("graded") multiplication -/

/-- The letters `t`, `v`. -/
def isLm (a : Fin 8) : Bool := a = 1 || a = 3

/-- The letters `y`, `z`. -/
def isRm (a : Fin 8) : Bool := a = 6 || a = 7

theorem isLm_sgm_of_isL {a : Fin 8} (h : isL a = true) : isLm (sgm a) = true := by
  fin_cases a <;> simp_all [isL, isLm, sgm]

theorem isL_sgm_of_isLm {a : Fin 8} (h : isLm a = true) : isL (sgm a) = true := by
  fin_cases a <;> simp_all [isL, isLm, sgm]

theorem isRm_tau_of_isR {a : Fin 8} (h : isR a = true) : isRm (tau a) = true := by
  fin_cases a <;> simp_all [isR, isRm, tau]

theorem isR_tau_of_isRm {a : Fin 8} (h : isRm a = true) : isR (tau a) = true := by
  fin_cases a <;> simp_all [isR, isRm, tau]

theorem sgm_ne_of_isL {a : Fin 8} (h : isL a = true) : sgm a ≠ a := by
  fin_cases a <;> simp_all [isL, sgm]

theorem sgm_ne_of_isLm {a : Fin 8} (h : isLm a = true) : sgm a ≠ a := by
  fin_cases a <;> simp_all [isLm, sgm]

theorem sigmaW_ne_self {W : List (Fin 8)} (h : sgm (lastLtr W) ≠ lastLtr W) : sigmaW W ≠ W :=
  fun hc => h (by rw [← lastLtr_sigmaW, hc])

theorem bad2_iff {W V : List (Fin 8)} :
    bad2 W V = true ↔ isL (lastLtr W) = true ∧ isR (headLtr V) = true := by
  simp [bad2, badPair]

/-- The graded multiplication: on basis words it is `W ⊗ V ↦ epsW W V • joinW W V`. -/
noncomputable def barmul : NM →ₗ[ℚ] NM →ₗ[ℚ] NM :=
  Finsupp.linearCombination ℚ fun W =>
    (Finsupp.linearCombination ℚ fun V => epsW W V • single (joinW W V) 1 : NM →ₗ[ℚ] NM)

@[simp] theorem barmul_single (W V : List (Fin 8)) :
    barmul (single W 1) (single V 1) = epsW W V • single (joinW W V) 1 := by
  simp [barmul]

theorem Tact_sub_barmul {d e : ℕ} {a b : NM}
    (ha : a ∈ Finsupp.supported ℚ ℚ {W | Red W ∧ W.length = d})
    (hb : b ∈ Finsupp.supported ℚ ℚ {V | Red V ∧ V.length = e}) :
    Tact a b - barmul a b ∈ Flt (d + e) := by
  have h := supported_le₂ (Tact - barmul) (Flt (d + e)) ?_ a ha b hb
  · simpa using h
  · rintro W ⟨hWr, hWl⟩ V ⟨hVr, hVl⟩
    simp only [LinearMap.sub_apply, Tact_single, barmul_single]
    rw [← hWl, ← hVl]
    exact MUL hWr hVr

/-! ### Coefficients of the graded product -/

/-- `(a, b) ↦ a P₁ * b P₂`, as a bilinear map. -/
noncomputable def prodAt (P₁ P₂ : List (Fin 8)) : NM →ₗ[ℚ] NM →ₗ[ℚ] ℚ :=
  (LinearMap.mul ℚ ℚ).compl₁₂ (FunLike.evalLinearMap ℚ NM P₁) (FunLike.evalLinearMap ℚ NM P₂)

@[simp] theorem prodAt_apply (P₁ P₂ : List (Fin 8)) (a b : NM) :
    prodAt P₁ P₂ a b = a P₁ * b P₂ := rfl

/-- `(a, b) ↦ (barmul a b) P`, as a bilinear map. -/
noncomputable def barAt (P : List (Fin 8)) : NM →ₗ[ℚ] NM →ₗ[ℚ] ℚ :=
  barmul.compr₂ (FunLike.evalLinearMap ℚ NM P)

@[simp] theorem barAt_apply (P : List (Fin 8)) (a b : NM) : barAt P a b = barmul a b P := rfl

theorem coeff_of_pairwise {d e : ℕ} {a b : NM}
    (ha : a ∈ Finsupp.supported ℚ ℚ {W | Red W ∧ W.length = d})
    (hb : b ∈ Finsupp.supported ℚ ℚ {V | Red V ∧ V.length = e})
    (F : NM →ₗ[ℚ] NM →ₗ[ℚ] ℚ)
    (h : ∀ W, Red W → W.length = d → ∀ V, Red V → V.length = e →
      F (single W 1) (single V 1) = 0) : F a b = 0 := by
  have := supported_le₂ F ⊥
    (fun W hW V hV => by rw [Submodule.mem_bot]; exact h W hW.1 hW.2 V hV.1 hV.2) a ha b hb
  simpa using this

theorem ite_eq_zero_of_not {A : Prop} [Decidable A] (h : ¬A) :
    (if A then (1 : ℚ) else 0) = 0 := by simp [h]

theorem ite_eq_one_of {A : Prop} [Decidable A] (h : A) :
    (if A then (1 : ℚ) else 0) = 1 := by simp [h]

theorem ite_mul_ite_eq_zero {A B : Prop} [Decidable A] [Decidable B] (h : ¬(A ∧ B)) :
    (if A then (1 : ℚ) else 0) * (if B then (1 : ℚ) else 0) = 0 := by
  by_cases hA : A
  · have hB : ¬B := fun hB => h ⟨hA, hB⟩
    simp [hA, hB]
  · simp [hA]

theorem ite_mul_ite_eq_one {A B : Prop} [Decidable A] [Decidable B] (hA : A) (hB : B) :
    (if A then (1 : ℚ) else 0) * (if B then (1 : ℚ) else 0) = 1 := by simp [hA, hB]

theorem append_eq_append_iff {A B P₁ P₂ : List (Fin 8)} (h : A.length = P₁.length) :
    A ++ B = P₁ ++ P₂ ↔ A = P₁ ∧ B = P₂ :=
  ⟨fun he => List.append_inj he h, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- Coefficient of the graded product at a word whose split point is "mismatched": only one
pair of basis words contributes. -/
theorem barmul_coeff_one {d e : ℕ} {a b : NM}
    (ha : a ∈ Finsupp.supported ℚ ℚ {W | Red W ∧ W.length = d})
    (hb : b ∈ Finsupp.supported ℚ ℚ {V | Red V ∧ V.length = e})
    {P₁ P₂ : List (Fin 8)} (h₁ : P₁.length = d)
    (hc1 : badPair (lastLtr P₁) (headLtr P₂) = false)
    (hc2 : ¬(isLm (lastLtr P₁) = true ∧ isRm (headLtr P₂) = true)) :
    barmul a b (P₁ ++ P₂) = a P₁ * b P₂ := by
  have key := coeff_of_pairwise ha hb (barAt (P₁ ++ P₂) - prodAt P₁ P₂) ?_
  · simp only [LinearMap.sub_apply, barAt_apply, prodAt_apply, sub_eq_zero] at key
    exact key
  · intro W hWr hWl V hVr hVl
    have hlen : W.length = P₁.length := by rw [hWl, h₁]
    simp only [LinearMap.sub_apply, barAt_apply, prodAt_apply, barmul_single,
      smul_apply, Finsupp.single_apply, smul_eq_mul, sub_eq_zero]
    by_cases hb2 : bad2 W V = true
    · obtain ⟨hlW, hrV⟩ := bad2_iff.1 hb2
      have e1 : joinW W V ≠ P₁ ++ P₂ := by
        rw [joinW_of_bad2 hb2]
        intro he
        obtain ⟨g1, g2⟩ := List.append_inj he (by simpa using hlen)
        refine hc2 ⟨?_, ?_⟩
        · rw [← g1, lastLtr_sigmaW]; exact isLm_sgm_of_isL hlW
        · rw [← g2, headLtr_tauW]; exact isRm_tau_of_isR hrV
      have e2 : ¬(W = P₁ ∧ V = P₂) := by
        rintro ⟨rfl, rfl⟩
        simp [badPair, hlW, hrV] at hc1
      rw [ite_eq_zero_of_not e1.symm, mul_zero,
        ite_mul_ite_eq_zero (by rintro ⟨h1, h2⟩; exact e2 ⟨h1.symm, h2.symm⟩)]
    · simp only [Bool.not_eq_true] at hb2
      rw [epsW_of_not_bad2 hb2, one_mul, joinW_of_not_bad2 hb2]
      by_cases hWP : W = P₁
      · by_cases hVP : V = P₂
        · rw [ite_eq_one_of (by rw [hWP, hVP]), ite_mul_ite_eq_one hWP.symm hVP.symm]
        · rw [ite_eq_zero_of_not (fun he => hVP (List.append_inj he hlen.symm).2.symm),
            ite_mul_ite_eq_zero (by rintro ⟨_, h2⟩; exact hVP h2.symm)]
      · rw [ite_eq_zero_of_not (fun he => hWP (List.append_inj he hlen.symm).1.symm),
          ite_mul_ite_eq_zero (by rintro ⟨h1, _⟩; exact hWP h1.symm)]

/-- Coefficient of the graded product at a word whose split point is "matched": two pairs of
basis words contribute, with opposite signs. -/
theorem barmul_coeff_two {d e : ℕ} {a b : NM}
    (ha : a ∈ Finsupp.supported ℚ ℚ {W | Red W ∧ W.length = d})
    (hb : b ∈ Finsupp.supported ℚ ℚ {V | Red V ∧ V.length = e})
    {P₁ P₂ : List (Fin 8)} (h₁ : P₁.length = d)
    (hc1 : badPair (lastLtr P₁) (headLtr P₂) = false)
    (hc2 : isLm (lastLtr P₁) = true) (hc3 : isRm (headLtr P₂) = true) :
    barmul a b (P₁ ++ P₂) = a P₁ * b P₂ - a (sigmaW P₁) * b (tauW P₂) := by
  have key := coeff_of_pairwise ha hb
    (barAt (P₁ ++ P₂) - prodAt P₁ P₂ + prodAt (sigmaW P₁) (tauW P₂)) ?_
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, barAt_apply, prodAt_apply] at key
    linarith [key]
  · intro W hWr hWl V hVr hVl
    have hlen : W.length = P₁.length := by rw [hWl, h₁]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, barAt_apply, prodAt_apply, barmul_single,
      smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hb2 : bad2 W V = true
    · obtain ⟨hlW, hrV⟩ := bad2_iff.1 hb2
      have e2 : ¬(P₁ = W ∧ P₂ = V) := by
        rintro ⟨rfl, rfl⟩
        simp [badPair, hlW, hrV] at hc1
      rw [epsW_of_bad2 hb2, ite_mul_ite_eq_zero e2]
      by_cases hA : sigmaW P₁ = W ∧ tauW P₂ = V
      · obtain ⟨hA1, hA2⟩ := hA
        have hj : P₁ ++ P₂ = joinW W V := by
          rw [joinW_of_bad2 hb2, ← hA1, ← hA2, sigmaW_sigmaW, tauW_tauW]
        rw [ite_eq_one_of hj, ite_mul_ite_eq_one hA1 hA2]
        ring
      · have hj : P₁ ++ P₂ ≠ joinW W V := by
          rw [joinW_of_bad2 hb2]
          intro he
          obtain ⟨g1, g2⟩ := List.append_inj he (by simpa using hlen.symm)
          exact hA ⟨by rw [g1, sigmaW_sigmaW], by rw [g2, tauW_tauW]⟩
        rw [ite_eq_zero_of_not hj, ite_mul_ite_eq_zero hA]
        ring
    · simp only [Bool.not_eq_true] at hb2
      have e3 : ¬(sigmaW P₁ = W ∧ tauW P₂ = V) := by
        rintro ⟨h1, h2⟩
        have hcon : bad2 W V = true := by
          refine bad2_iff.2 ⟨?_, ?_⟩
          · rw [← h1, lastLtr_sigmaW]; exact isL_sgm_of_isLm hc2
          · rw [← h2, headLtr_tauW]; exact isR_tau_of_isRm hc3
        rw [hb2] at hcon
        exact absurd hcon (by simp)
      rw [epsW_of_not_bad2 hb2, one_mul, joinW_of_not_bad2 hb2, ite_mul_ite_eq_zero e3]
      by_cases hWP : W = P₁
      · by_cases hVP : V = P₂
        · rw [ite_eq_one_of (by rw [hWP, hVP]), ite_mul_ite_eq_one hWP.symm hVP.symm]
          ring
        · rw [ite_eq_zero_of_not (fun he => hVP (List.append_inj he hlen.symm).2.symm),
            ite_mul_ite_eq_zero (by rintro ⟨_, h2⟩; exact hVP h2.symm)]
          ring
      · rw [ite_eq_zero_of_not (fun he => hWP (List.append_inj he hlen.symm).1.symm),
          ite_mul_ite_eq_zero (by rintro ⟨h1, _⟩; exact hWP h1.symm)]
        ring

/-! ## Cohn's argument: the top-degree part has no zero divisors -/

theorem isRm_eq_false_of_isR {a : Fin 8} (h : isR a = true) : isRm a = false := by
  fin_cases a <;> simp_all [isR, isRm]

theorem isR_eq_false_of_isRm {a : Fin 8} (h : isRm a = true) : isR a = false := by
  fin_cases a <;> simp_all [isR, isRm]

theorem isLm_eq_false_of_isL {a : Fin 8} (h : isL a = true) : isLm a = false := by
  fin_cases a <;> simp_all [isL, isLm]

theorem badPair_of_isR_false {a b : Fin 8} (h : isR b = false) : badPair a b = false := by
  simp [badPair, h]

theorem badPair_of_isL_false {a b : Fin 8} (h : isL a = false) : badPair a b = false := by
  simp [badPair, h]

/-- **Step 3.**  The graded product of two nonzero homogeneous elements is nonzero: some word of
length `d + e` has a nonzero coefficient. -/
theorem barmul_ne_zero {d e : ℕ} {a b : NM}
    (ha : a ∈ Finsupp.supported ℚ ℚ {W | Red W ∧ W.length = d})
    (hb : b ∈ Finsupp.supported ℚ ℚ {V | Red V ∧ V.length = e})
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ P : List (Fin 8), P.length = d + e ∧ barmul a b P ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨W₀, hW₀⟩ := Finsupp.support_nonempty_iff.2 ha0
  obtain ⟨V₀, hV₀⟩ := Finsupp.support_nonempty_iff.2 hb0
  have hA : a W₀ ≠ 0 := Finsupp.mem_support_iff.1 hW₀
  have hB : b V₀ ≠ 0 := Finsupp.mem_support_iff.1 hV₀
  have hW₀len : W₀.length = d := (ha (Finset.mem_coe.2 hW₀)).2
  have hV₀len : V₀.length = e := (hb (Finset.mem_coe.2 hV₀)).2
  have hslen : (sigmaW W₀).length = d := by rw [length_sigmaW, hW₀len]
  -- Either the coefficient at `W₀ ++ V₀` is already nonzero, or `sigmaW W₀` is in the support
  -- of `a` too, and then the coefficient at `sigmaW W₀ ++ V₀` is nonzero.
  have hkey : a (sigmaW W₀) ≠ 0 ∧ badPair (lastLtr (sigmaW W₀)) (headLtr V₀) = false ∧
      ¬(isLm (lastLtr (sigmaW W₀)) = true ∧ isRm (headLtr V₀) = true) := by
    by_cases hbad : badPair (lastLtr W₀) (headLtr V₀) = true
    · obtain ⟨hlL, hrR⟩ : isL (lastLtr W₀) = true ∧ isR (headLtr V₀) = true := by
        simpa [badPair] using hbad
      have hc := barmul_coeff_two ha hb (P₁ := sigmaW W₀) (P₂ := tauW V₀) hslen
        (by rw [lastLtr_sigmaW, headLtr_tauW]; exact badPair_sgm _ _ hlL)
        (by rw [lastLtr_sigmaW]; exact isLm_sgm_of_isL hlL)
        (by rw [headLtr_tauW]; exact isRm_tau_of_isR hrR)
      rw [hcon (sigmaW W₀ ++ tauW V₀) (by simp [hslen, hV₀len]), sigmaW_sigmaW,
        tauW_tauW] at hc
      have hne : a (sigmaW W₀) * b (tauW V₀) ≠ 0 := fun h0 =>
        (mul_ne_zero hA hB) (by linarith)
      refine ⟨fun h0 => hne (by rw [h0, zero_mul]), ?_, ?_⟩
      · rw [lastLtr_sigmaW]
        exact badPair_of_isL_false (isL_sgm_of_isL _ hlL)
      · rw [lastLtr_sigmaW]
        exact fun hc2 => absurd hc2.2 (by rw [isRm_eq_false_of_isR hrR]; simp)
    · simp only [Bool.not_eq_true] at hbad
      by_cases hm : isLm (lastLtr W₀) = true ∧ isRm (headLtr V₀) = true
      · have hc := barmul_coeff_two ha hb (P₁ := W₀) (P₂ := V₀) hW₀len hbad hm.1 hm.2
        rw [hcon (W₀ ++ V₀) (by simp [hW₀len, hV₀len])] at hc
        have hne : a (sigmaW W₀) * b (tauW V₀) ≠ 0 := fun h0 =>
          (mul_ne_zero hA hB) (by linarith)
        refine ⟨fun h0 => hne (by rw [h0, zero_mul]), ?_, ?_⟩
        · rw [lastLtr_sigmaW]
          exact badPair_of_isR_false (isR_eq_false_of_isRm hm.2)
        · rw [lastLtr_sigmaW]
          exact fun hc2 =>
            absurd hc2.1 (by rw [isLm_eq_false_of_isL (isL_sgm_of_isLm hm.1)]; simp)
      · exact absurd (by
          have hc := barmul_coeff_one ha hb hW₀len hbad hm
          rw [hcon (W₀ ++ V₀) (by simp [hW₀len, hV₀len])] at hc
          exact hc.symm) (mul_ne_zero hA hB)
  have hc := barmul_coeff_one ha hb hslen hkey.2.1 hkey.2.2
  rw [hcon (sigmaW W₀ ++ V₀) (by simp [hslen, hV₀len])] at hc
  exact (mul_ne_zero hkey.1 hB) hc.symm

/-! ## Assembling: the degree is a valuation, so `R_35` has no zero divisors -/

/-- The top degree of an element of `NM`. -/
noncomputable def degM (a : NM) : ℕ := a.support.sup List.length

theorem le_degM {a : NM} {W : List (Fin 8)} (h : W ∈ a.support) : W.length ≤ degM a :=
  Finset.le_sup h

theorem Tact_mem_Flt' {da db : ℕ} {a b : NM} (ha : a ∈ Flt da) (hb : b ∈ Flt (db + 1)) :
    Tact a b ∈ Flt (da + db) := by
  refine supported_le _ ((LinearMap.applyₗ b).comp Tact) (Flt (da + db)) (fun W hW => ?_) a ha
  have hlt : W.length < da := hW
  simpa using (Flt_mono (by omega)) (actW_mem_Flt W hb)

/-- Split an element of `NM` into its top-degree part and the rest. -/
theorem split (a : NM) (haV : a ∈ Vred) (ha0 : a ≠ 0) :
    ∃ a' a'' : NM, a = a' + a'' ∧
      a' ∈ Finsupp.supported ℚ ℚ {W | Red W ∧ W.length = degM a} ∧
      a'' ∈ Flt (degM a) ∧ a' ≠ 0 := by
  have haV' : ∀ W, ¬ Red W → a W = 0 := by
    rw [Vred, Finsupp.mem_supported'] at haV
    exact fun W h => haV W h
  refine ⟨a.filter (fun W => W.length = degM a), a.filter (fun W => ¬(W.length = degM a)),
    (Finsupp.filter_add_filter_not a _).symm, ?_, ?_, ?_⟩
  · rw [Finsupp.mem_supported']
    intro W hW
    by_cases hlen : W.length = degM a
    · have heq : (a.filter (fun V => V.length = degM a)) W = a W := by
        simp [hlen]
      rw [heq]
      exact haV' W fun hr => hW ⟨hr, hlen⟩
    · simp [hlen]
  · rw [Flt, Finsupp.mem_supported']
    intro W hW
    have hge : degM a ≤ W.length := Nat.not_lt.1 hW
    by_cases hlen : W.length = degM a
    · simp [hlen]
    · have heq : (a.filter (fun V => ¬(V.length = degM a))) W = a W := by
        simp [hlen]
      rw [heq]
      by_contra hc
      exact hlen (Nat.le_antisymm (le_degM (Finsupp.mem_support_iff.2 hc)) hge)
  · obtain ⟨W, hWmem, hWsup⟩ :=
      Finset.exists_mem_eq_sup a.support (Finsupp.support_nonempty_iff.2 ha0) List.length
    have hW1 : W.length = degM a := hWsup.symm
    intro hc
    have h2 : (a.filter (fun V => V.length = degM a)) W = a W := by
      simp [hW1]
    rw [hc, zero_apply] at h2
    exact (Finsupp.mem_support_iff.1 hWmem) h2.symm

theorem mul_ne_zero_of_ne_zero {f g : R_35} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := by
  obtain ⟨a', a'', hae, ha', ha'', ha'0⟩ := split (psi f) (psi_mem_Vred f) (psi_ne_zero hf)
  obtain ⟨b', b'', hbe, hb', hb'', hb'0⟩ := split (psi g) (psi_mem_Vred g) (psi_ne_zero hg)
  obtain ⟨P, hPlen, hPne⟩ := barmul_ne_zero ha' hb' ha'0 hb'0
  have hA' : a' ∈ Flt (degM (psi f) + 1) :=
    (Finsupp.supported_mono fun W hW => by simp [hW.2]) ha'
  have hB' : b' ∈ Flt (degM (psi g) + 1) :=
    (Finsupp.supported_mono fun W hW => by simp [hW.2]) hb'
  set zz : NM := (Tact a' b' - barmul a' b') + Tact a' b'' + Tact a'' b' + Tact a'' b'' with hzz
  have hdecomp : Tact (psi f) (psi g) = barmul a' b' + zz := by
    rw [hzz, hae, hbe]
    simp only [map_add, LinearMap.add_apply]
    abel
  have hz : zz ∈ Flt (degM (psi f) + degM (psi g)) := by
    rw [hzz]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Tact_sub_barmul ha' hb'
    · exact Tact_mem_Flt hA' hb''
    · exact Tact_mem_Flt' ha'' hB'
    · exact Tact_mem_Flt' ha'' ((Flt_mono (Nat.le_succ _)) hb'')
  intro hfg
  have hz0 : Tact (psi f) (psi g) = 0 := by rw [← psi_mul, hfg, map_zero]
  rw [hdecomp] at hz0
  have hP : barmul a' b' P + zz P = 0 := by
    have := congrArg (fun m : NM => m P) hz0
    simpa using this
  rw [apply_eq_zero_of_mem_Flt hz (by omega), add_zero] at hP
  exact hPne hP

theorem noZeroDivisors : NoZeroDivisors R_35 where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y h
    by_contra hc
    push Not at hc
    exact mul_ne_zero_of_ne_zero hc.1 hc.2 h

theorem isDomain : IsDomain R_35 :=
  haveI := noZeroDivisors
  NoZeroDivisors.to_isDomain R_35

end R_35.Norm

attribute [dart_ring] R_35

end DartLean
