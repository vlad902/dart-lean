module

public import DartLean.Slop.Rings.R_163.P_156
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

namespace DartLean

/-! # `R₁₆₃⟦t⟧` is not right McCoy (Camillo–Nielsen, Proposition 3.3)

V. Camillo, P. P. Nielsen, *McCoy rings and zero-divisors*, J. Pure Appl. Algebra **212** (2008)
599–615, Proposition 3.3 (DaRT `CITE_000579`).

### The regular representation on normal words

The paper argues with the normal forms of its Lemma 3.1 (Bergman's Diamond Lemma).  Instead of the
Diamond Lemma we build the representation that the normal forms would give, directly
("van der Waerden's trick"):

* `Let163` is the colimit alphabet `Σ_∞` (a base letter, or `x_S`/`y_S` at its level of birth);
  `canonSig` sends every `Σₙ`-variable to its letter, so the tower identifications hold by `rfl`.
* `V163` is the free `𝔽₂`-module on words.  A letter `u` acts on a word `h :: t` by the reduction
  rules: `0` if `u h` is one of the annihilating pairs (`kill163`), else `u :: h :: t`, plus a
  correction for the three rewrite rules `a₀cₘ`, `a₀dₘ`, `b₀dₘ` (`corr163`; over `𝔽₂`,
  `a₀cₘ ↦ a₀cₘ + ∑_{i+j=m} aᵢcⱼ` and so on).  The defining relations hold for these operators on
  *all* words (`rho163`), since every rule only inspects the first letter of the word.
* A word `w` is sent back to the product of its letters in `R₁₆₃` (`sec163`); every reduction is a
  relation, so `sec163 (ρ(r) v) = r · sec163 v`, whence `Φ r := ρ(r)[]` is injective
  (`Phi163_injective`).

### The argument (sharper than the paper's)

Let `ζ = ∑ zᵢtⁱ ≠ 0` with `αζ = βζ = 0`, where `α = ∑ aᵢtⁱ`, `β = ∑ bᵢtⁱ`, and let `z_k` be its
first nonzero coefficient.

1. The coefficient of `b₀ cₘ t` in `Φ(∑ aᵢ z_{N-i}) = 0` is the coefficient of `dₘ t` in `Φ z_N`
   (only the `a₀dₘ` rewrite produces words starting with `b₀`).  So no `Φ z_N` involves a word
   starting with a `d`.
2. Pick `n ≥ 1` with `bₙ ∉ S` for every `y_S` heading a word of `Φ z_k`.  For such a word `w`,
   the coefficient of `bₙ w` in `Φ(∑ bᵢ z_{n+k-i}) = 0` is the coefficient of `w` in `Φ z_k`: the
   only other source of words starting with `bₙ` is the `b₀dₘ` rewrite applied to `d`-words of
   `Φ z_{n+k}`, of which there are none.  So `Φ z_k = 0`, a contradiction.
-/

/-! ### The alphabet -/

/-- The letters of `Σ_∞`: a base letter, or `x_S`/`y_S` for a finite `S ⊆ Σₘ`. -/
inductive Let163 where
  | g (v : Gen163)
  | x (m : ℕ) (S : Finset (Sig163 m))
  | y (m : ℕ) (S : Finset (Sig163 m))

/-- The letter of a `Σₙ`-variable. -/
def canonSig163 : ∀ n, Sig163 n → Let163
  | 0 => Let163.g
  | n + 1 => Sum.elim (canonSig163 n) (Sum.elim (Let163.x n) (Let163.y n))

/-- The letter of a variable. -/
def canon163 (v : Var163) : Let163 := canonSig163 v.1 v.2

/-- `u` is (the letter of) a member of `S ⊆ Σₘ`. -/
def inS163 (m : ℕ) (S : Finset (Sig163 m)) (u : Let163) : Prop := ∃ s ∈ S, canonSig163 m s = u

/-- `u h = 0` is one of the annihilation relations (`x_S aⱼ`, `x_S bⱼ`, `x_S s`, `cⱼ y_S`,
`dⱼ y_S`, `s y_S`). -/
def kill163 (u h : Let163) : Prop :=
  (match u with
    | .x m S => (∃ j, h = .g (.a j)) ∨ (∃ j, h = .g (.b j)) ∨ inS163 m S h
    | _ => False) ∨
  (match h with
    | .y m S => (∃ j, u = .g (.c j)) ∨ (∃ j, u = .g (.d j)) ∨ inS163 m S u
    | _ => False)

/-- Words. -/
abbrev V163 : Type := List Let163 →₀ ZMod 2

/-- The basis vector of a word. -/
noncomputable abbrev e163 (w : List Let163) : V163 := Finsupp.single w 1

/-- The correction terms of the three rewrite rules (over `𝔽₂`). -/
noncomputable def corr163 (u h : Let163) (t : List Let163) : V163 :=
  match u, h with
  | .g (.a 0), .g (.c m) =>
      ∑ p ∈ Finset.antidiagonal m, e163 (.g (.a p.1) :: .g (.c p.2) :: t)
  | .g (.a 0), .g (.d m) =>
      ∑ p ∈ Finset.antidiagonal m, e163 (.g (.a p.1) :: .g (.d p.2) :: t) +
        ∑ p ∈ Finset.antidiagonal m, e163 (.g (.b p.1) :: .g (.c p.2) :: t)
  | .g (.b 0), .g (.d m) =>
      ∑ p ∈ Finset.antidiagonal m, e163 (.g (.b p.1) :: .g (.d p.2) :: t)
  | _, _ => 0

open Classical in
/-- A letter acting on a word. -/
noncomputable def act163 (u : Let163) : List Let163 → V163
  | [] => e163 [u]
  | h :: t => if kill163 u h then 0 else e163 (u :: h :: t) + corr163 u h t

/-- A letter acting on `V163`. -/
noncomputable def actL163 (u : Let163) : V163 →ₗ[ZMod 2] V163 :=
  Finsupp.linearCombination (ZMod 2) (act163 u)

@[simp] lemma actL163_e163 (u : Let163) (w : List Let163) : actL163 u (e163 w) = act163 u w := by
  simp [actL163]

lemma add_self163 (v : V163) : v + v = 0 := by
  rw [← two_smul (ZMod 2) v, show (2 : ZMod 2) = 0 from rfl, zero_smul]

lemma endo_ext163 {φ ψ : Module.End (ZMod 2) V163} (h : ∀ w, φ (e163 w) = ψ (e163 w)) :
    φ = ψ :=
  Finsupp.lhom_ext' fun w => LinearMap.ext_ring (h w)

/-! #### Evaluating the action on specific words -/

@[simp] lemma act163_nil (u : Let163) : act163 u [] = e163 [u] := rfl

lemma act163_cons_of_kill {u h : Let163} (t : List Let163) (hk : kill163 u h) :
    act163 u (h :: t) = 0 := by
  simp [act163, hk]

lemma act163_cons_of_not_kill {u h : Let163} (t : List Let163) (hk : ¬ kill163 u h) :
    act163 u (h :: t) = e163 (u :: h :: t) + corr163 u h t := by
  simp [act163, hk]

/-- Abbreviations for the base letters. -/
abbrev LA163 (i : ℕ) : Let163 := .g (.a i)
/-- `bᵢ`. -/
abbrev LB163 (i : ℕ) : Let163 := .g (.b i)
/-- `cᵢ`. -/
abbrev LC163 (i : ℕ) : Let163 := .g (.c i)
/-- `dᵢ`. -/
abbrev LD163 (i : ℕ) : Let163 := .g (.d i)

@[simp] lemma not_kill163_g_g (u v : Gen163) : ¬ kill163 (.g u) (.g v) := by
  simp [kill163]

lemma kill163_x_a {m : ℕ} (S : Finset (Sig163 m)) (j : ℕ) : kill163 (.x m S) (LA163 j) :=
  Or.inl (Or.inl ⟨j, rfl⟩)

lemma kill163_x_b {m : ℕ} (S : Finset (Sig163 m)) (j : ℕ) : kill163 (.x m S) (LB163 j) :=
  Or.inl (Or.inr (Or.inl ⟨j, rfl⟩))

lemma kill163_x_s {m : ℕ} (S : Finset (Sig163 m)) (s : Sig163 m) (hs : s ∈ S) :
    kill163 (.x m S) (canonSig163 m s) :=
  Or.inl (Or.inr (Or.inr ⟨s, hs, rfl⟩))

lemma kill163_c_y {m : ℕ} (S : Finset (Sig163 m)) (j : ℕ) : kill163 (LC163 j) (.y m S) :=
  Or.inr (Or.inl ⟨j, rfl⟩)

lemma kill163_d_y {m : ℕ} (S : Finset (Sig163 m)) (j : ℕ) : kill163 (LD163 j) (.y m S) :=
  Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))

lemma kill163_s_y {m : ℕ} (S : Finset (Sig163 m)) (s : Sig163 m) (hs : s ∈ S) :
    kill163 (canonSig163 m s) (.y m S) :=
  Or.inr (Or.inr (Or.inr ⟨s, hs, rfl⟩))

lemma corr163_y (m : ℕ) (S : Finset (Sig163 m)) (h : Let163) (t : List Let163) :
    corr163 (.y m S) h t = 0 := by
  cases h <;> rfl

lemma corr163_c (j : ℕ) (h : Let163) (t : List Let163) : corr163 (LC163 j) h t = 0 := by
  cases h <;> rfl

lemma corr163_d (j : ℕ) (h : Let163) (t : List Let163) : corr163 (LD163 j) h t = 0 := by
  cases h <;> rfl

lemma corr163_a_succ (i : ℕ) (h : Let163) (t : List Let163) :
    corr163 (LA163 (i + 1)) h t = 0 := by
  cases h <;> rfl

lemma corr163_b_succ (i : ℕ) (h : Let163) (t : List Let163) :
    corr163 (LB163 (i + 1)) h t = 0 := by
  cases h <;> rfl

lemma corr163_b_c (i j : ℕ) (t : List Let163) : corr163 (LB163 i) (LC163 j) t = 0 := by
  cases i <;> rfl

/-- A word not starting with a `y`. -/
def noY163 (w : List Let163) : Prop := ∀ m S t, w ≠ .y m S :: t

lemma act163_c_of_noY (j : ℕ) {w : List Let163} (hw : noY163 w) :
    act163 (LC163 j) w = e163 (LC163 j :: w) := by
  cases w with
  | nil => rfl
  | cons h t =>
      rw [act163_cons_of_not_kill, corr163_c, add_zero]
      cases h with
      | y m S => exact absurd rfl (hw m S t)
      | _ => simp [kill163]

lemma act163_d_of_noY (j : ℕ) {w : List Let163} (hw : noY163 w) :
    act163 (LD163 j) w = e163 (LD163 j :: w) := by
  cases w with
  | nil => rfl
  | cons h t =>
      rw [act163_cons_of_not_kill, corr163_d, add_zero]
      cases h with
      | y m S => exact absurd rfl (hw m S t)
      | _ => simp [kill163]

lemma act163_g_g (u v : Gen163) (t : List Let163) :
    act163 (.g u) (.g v :: t) = e163 (.g u :: .g v :: t) + corr163 (.g u) (.g v) t :=
  act163_cons_of_not_kill t (not_kill163_g_g u v)

/-- The correction terms of `∑_{i+j=n} aᵢcⱼ` collapse to the one of `a₀cₙ`. -/
lemma sum_corr163_a_c (n : ℕ) (w : List Let163) :
    ∑ p ∈ Finset.antidiagonal n, corr163 (LA163 p.1) (LC163 p.2) w =
      ∑ p ∈ Finset.antidiagonal n, e163 (LA163 p.1 :: LC163 p.2 :: w) := by
  rw [Finset.sum_eq_single (0, n)]
  · rfl
  · rintro ⟨i, j⟩ _ hne
    cases i with
    | zero => exact absurd (by simp_all) hne
    | succ i => exact corr163_a_succ i _ _
  · simp

lemma sum_corr163_a_d (n : ℕ) (w : List Let163) :
    ∑ p ∈ Finset.antidiagonal n, corr163 (LA163 p.1) (LD163 p.2) w =
      ∑ p ∈ Finset.antidiagonal n, e163 (LA163 p.1 :: LD163 p.2 :: w) +
        ∑ p ∈ Finset.antidiagonal n, e163 (LB163 p.1 :: LC163 p.2 :: w) := by
  rw [Finset.sum_eq_single (0, n)]
  · rfl
  · rintro ⟨i, j⟩ _ hne
    cases i with
    | zero => exact absurd (by simp_all) hne
    | succ i => exact corr163_a_succ i _ _
  · simp

lemma sum_corr163_b_d (n : ℕ) (w : List Let163) :
    ∑ p ∈ Finset.antidiagonal n, corr163 (LB163 p.1) (LD163 p.2) w =
      ∑ p ∈ Finset.antidiagonal n, e163 (LB163 p.1 :: LD163 p.2 :: w) := by
  rw [Finset.sum_eq_single (0, n)]
  · rfl
  · rintro ⟨i, j⟩ _ hne
    cases i with
    | zero => exact absurd (by simp_all) hne
    | succ i => exact corr163_b_succ i _ _
  · simp


/-! #### The defining relations hold on every word -/

lemma noY163_or (w : List Let163) : noY163 w ∨ ∃ m S t, w = .y m S :: t := by
  by_cases h : noY163 w
  · exact Or.inl h
  · right; simpa [noY163] using h

lemma rel163_ac (n : ℕ) (w : List Let163) :
    ∑ p ∈ Finset.antidiagonal n, actL163 (LA163 p.1) (act163 (LC163 p.2) w) = 0 := by
  rcases noY163_or w with hw | ⟨m, S, t, rfl⟩
  · simp only [act163_c_of_noY _ hw, actL163_e163, act163_g_g, Finset.sum_add_distrib]
    rw [sum_corr163_a_c, add_self163]
  · simp [act163_cons_of_kill _ (kill163_c_y S _)]

lemma rel163_adbc (n : ℕ) (w : List Let163) :
    ∑ p ∈ Finset.antidiagonal n, (actL163 (LA163 p.1) (act163 (LD163 p.2) w) +
      actL163 (LB163 p.1) (act163 (LC163 p.2) w)) = 0 := by
  rcases noY163_or w with hw | ⟨m, S, t, rfl⟩
  · simp only [act163_c_of_noY _ hw, act163_d_of_noY _ hw, actL163_e163, act163_g_g,
      corr163_b_c, add_zero, Finset.sum_add_distrib]
    rw [sum_corr163_a_d]
    calc _ = (∑ p ∈ Finset.antidiagonal n, e163 (LA163 p.1 :: LD163 p.2 :: w) +
          ∑ p ∈ Finset.antidiagonal n, e163 (LA163 p.1 :: LD163 p.2 :: w)) +
        (∑ p ∈ Finset.antidiagonal n, e163 (LB163 p.1 :: LC163 p.2 :: w) +
          ∑ p ∈ Finset.antidiagonal n, e163 (LB163 p.1 :: LC163 p.2 :: w)) := by abel
      _ = 0 := by rw [add_self163, add_self163, add_zero]
  · simp [act163_cons_of_kill _ (kill163_c_y S _), act163_cons_of_kill _ (kill163_d_y S _)]

lemma rel163_bd (n : ℕ) (w : List Let163) :
    ∑ p ∈ Finset.antidiagonal n, actL163 (LB163 p.1) (act163 (LD163 p.2) w) = 0 := by
  rcases noY163_or w with hw | ⟨m, S, t, rfl⟩
  · simp only [act163_d_of_noY _ hw, actL163_e163, act163_g_g, Finset.sum_add_distrib]
    rw [sum_corr163_b_d, add_self163]
  · simp [act163_cons_of_kill _ (kill163_d_y S _)]

/-- A letter `X` killing all `aⱼ`, `bⱼ` and `u` kills everything `u` produces. -/
lemma rel163_x {X u : Let163} (ha : ∀ j, kill163 X (LA163 j)) (hb : ∀ j, kill163 X (LB163 j))
    (hu : kill163 X u) (w : List Let163) : actL163 X (act163 u w) = 0 := by
  cases w with
  | nil => simp [act163_cons_of_kill _ hu]
  | cons h t =>
      by_cases hk : kill163 u h
      · simp [act163_cons_of_kill _ hk]
      · rw [act163_cons_of_not_kill _ hk, map_add, actL163_e163, act163_cons_of_kill _ hu,
          zero_add]
        unfold corr163
        split <;>
          simp [map_sum, act163_cons_of_kill _ (ha _), act163_cons_of_kill _ (hb _)]

/-- A letter `U` killed by `y_S` kills everything `y_S` produces. -/
lemma rel163_y {U : Let163} {m : ℕ} {S : Finset (Sig163 m)} (hU : kill163 U (.y m S))
    (w : List Let163) : actL163 U (act163 (.y m S) w) = 0 := by
  cases w with
  | nil => simp [act163_cons_of_kill _ hU]
  | cons h t =>
      by_cases hk : kill163 (.y m S) h
      · simp [act163_cons_of_kill _ hk]
      · rw [act163_cons_of_not_kill _ hk, corr163_y, add_zero, actL163_e163,
          act163_cons_of_kill _ hU]

@[simp] lemma canon163_va (i : ℕ) : canon163 (va i) = LA163 i := rfl
@[simp] lemma canon163_vb (i : ℕ) : canon163 (vb i) = LB163 i := rfl
@[simp] lemma canon163_vc (i : ℕ) : canon163 (vc i) = LC163 i := rfl
@[simp] lemma canon163_vd (i : ℕ) : canon163 (vd i) = LD163 i := rfl
@[simp] lemma canon163_vx {n : ℕ} (S : Finset (Sig163 n)) : canon163 (vx S) = .x n S := rfl
@[simp] lemma canon163_vy {n : ℕ} (S : Finset (Sig163 n)) : canon163 (vy S) = .y n S := rfl

/-- The representation of `R₁₆₃` on words. -/
noncomputable def rho163 : R_163 →ₐ[ZMod 2] Module.End (ZMod 2) V163 :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) (fun v => actL163 (canon163 v)), by
    intro p q h
    induction h with
    | tower n v => simp only [g163, FreeAlgebra.lift_ι_apply]; rfl
    | ac n =>
        simp only [map_sum, map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_va,
          canon163_vc]
        refine endo_ext163 fun w => ?_
        simpa [LinearMap.sum_apply] using rel163_ac n w
    | adbc n =>
        simp only [map_sum, map_mul, map_add, g163, FreeAlgebra.lift_ι_apply, map_zero,
          canon163_va, canon163_vb, canon163_vc, canon163_vd]
        refine endo_ext163 fun w => ?_
        simpa [LinearMap.sum_apply] using rel163_adbc n w
    | bd n =>
        simp only [map_sum, map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vb,
          canon163_vd]
        refine endo_ext163 fun w => ?_
        simpa [LinearMap.sum_apply] using rel163_bd n w
    | xa S j =>
        simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vx, canon163_va]
        refine endo_ext163 fun w => ?_
        simpa using rel163_x (kill163_x_a S) (kill163_x_b S) (kill163_x_a S j) w
    | xb S j =>
        simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vx, canon163_vb]
        refine endo_ext163 fun w => ?_
        simpa using rel163_x (kill163_x_a S) (kill163_x_b S) (kill163_x_b S j) w
    | cy S j =>
        simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vc, canon163_vy]
        refine endo_ext163 fun w => ?_
        simpa using rel163_y (kill163_c_y S j) w
    | dy S j =>
        simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vd, canon163_vy]
        refine endo_ext163 fun w => ?_
        simpa using rel163_y (kill163_d_y S j) w
    | xs S s hs =>
        simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vx]
        refine endo_ext163 fun w => ?_
        simp only [LinearMap.zero_apply, mul_apply_eq_comp, actL163_e163]
        exact rel163_x (kill163_x_a S) (kill163_x_b S) (kill163_x_s S s hs) w
    | sy S s hs =>
        simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vy]
        refine endo_ext163 fun w => ?_
        simp only [LinearMap.zero_apply, mul_apply_eq_comp, actL163_e163]
        exact rel163_y (kill163_s_y S s hs) w⟩

@[simp] lemma rho163_v163 (v : Var163) : rho163 (v163 v) = actL163 (canon163 v) := by
  rw [v163_def, rho163, mk163, RingQuot.liftAlgHom_mkAlgHom_apply, g163,
    FreeAlgebra.lift_ι_apply]


/-! ### The section: words back to `R₁₆₃` -/

/-- The element of `R₁₆₃` named by a letter. -/
noncomputable def rep163 : Let163 → R_163
  | .g v => v163 ⟨0, v⟩
  | .x _ S => v163 (vx S)
  | .y _ S => v163 (vy S)

lemma rep163_canonSig : ∀ (n : ℕ) (s : Sig163 n), rep163 (canonSig163 n s) = v163 ⟨n, s⟩
  | 0, _ => rfl
  | n + 1, Sum.inl v => (rep163_canonSig n v).trans (v163_up n v)
  | _ + 1, Sum.inr (Sum.inl _) => rfl
  | _ + 1, Sum.inr (Sum.inr _) => rfl

lemma rep163_canon (v : Var163) : rep163 (canon163 v) = v163 v :=
  rep163_canonSig v.1 v.2

lemma rep163_mul_of_kill {u h : Let163} (hk : kill163 u h) : rep163 u * rep163 h = 0 := by
  rcases hk with h1 | h2
  · cases u with
    | x m S =>
        rcases h1 with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨s, hs, rfl⟩
        · exact (by simpa only [map_mul, map_zero] using mk163_rel (Rel163.xa S j) :)
        · exact (by simpa only [map_mul, map_zero] using mk163_rel (Rel163.xb S j) :)
        · rw [rep163_canonSig]
          exact (by simpa only [map_mul, map_zero] using mk163_rel (Rel163.xs S s hs) :)
    | _ => exact h1.elim
  · cases h with
    | y m S =>
        rcases h2 with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨s, hs, rfl⟩
        · exact (by simpa only [map_mul, map_zero] using mk163_rel (Rel163.cy S j) :)
        · exact (by simpa only [map_mul, map_zero] using mk163_rel (Rel163.dy S j) :)
        · rw [rep163_canonSig]
          exact (by simpa only [map_mul, map_zero] using mk163_rel (Rel163.sy S s hs) :)
    | _ => exact h2.elim

/-- The product of the letters of a word. -/
noncomputable def word163 (w : List Let163) : R_163 := (w.map rep163).prod

@[simp] lemma word163_nil : word163 [] = 1 := rfl

@[simp] lemma word163_cons (u : Let163) (w : List Let163) :
    word163 (u :: w) = rep163 u * word163 w := rfl

/-- Words back to `R₁₆₃`. -/
noncomputable def sec163 : V163 →ₗ[ZMod 2] R_163 :=
  Finsupp.linearCombination (ZMod 2) word163

@[simp] lemma sec163_e163 (w : List Let163) : sec163 (e163 w) = word163 w := by
  simp [sec163]

lemma sec163_corr (u h : Let163) (t : List Let163) : sec163 (corr163 u h t) = 0 := by
  unfold corr163
  split
  · rename_i m
    have key := mk163_rel (Rel163.ac m)
    simp only [map_sum, map_mul, map_zero] at key
    simp only [map_sum, sec163_e163, word163_cons, ← mul_assoc, ← Finset.sum_mul]
    exact (congrArg (· * word163 t) key).trans (zero_mul _)
  · rename_i m
    have key := mk163_rel (Rel163.adbc m)
    simp only [map_sum, map_add, map_mul, map_zero] at key
    simp only [map_add, map_sum, sec163_e163, word163_cons, ← mul_assoc, ← Finset.sum_mul,
      ← add_mul, ← Finset.sum_add_distrib]
    exact (congrArg (· * word163 t) key).trans (zero_mul _)
  · rename_i m
    have key := mk163_rel (Rel163.bd m)
    simp only [map_sum, map_mul, map_zero] at key
    simp only [map_sum, sec163_e163, word163_cons, ← mul_assoc, ← Finset.sum_mul]
    exact (congrArg (· * word163 t) key).trans (zero_mul _)
  · exact map_zero _

lemma sec163_act (u : Let163) (w : List Let163) :
    sec163 (act163 u w) = rep163 u * word163 w := by
  cases w with
  | nil => simp
  | cons h t =>
      by_cases hk : kill163 u h
      · rw [act163_cons_of_kill _ hk, map_zero, word163_cons, ← mul_assoc,
          rep163_mul_of_kill hk, zero_mul]
      · rw [act163_cons_of_not_kill _ hk, map_add, sec163_corr, add_zero, sec163_e163,
          word163_cons]

lemma sec163_actL (u : Let163) (v : V163) : sec163 (actL163 u v) = rep163 u * sec163 v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, mul_add]
  | single w c =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, actL163_e163, sec163_act, map_smul,
        sec163_e163, mul_smul_comm]

lemma sec163_rho (r : R_163) (v : V163) : sec163 (rho163 r v) = r * sec163 v := by
  obtain ⟨z, rfl⟩ := mk163_surjective r
  induction z using FreeAlgebra.induction generalizing v with
  | grade0 c =>
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, map_smul,
        Algebra.smul_def]
  | grade1 v' =>
      have := rho163_v163 v'
      rw [v163_def] at this
      rw [this, sec163_actL, rep163_canon]
  | mul p q hp hq => rw [map_mul, map_mul, mul_apply_eq_comp, hp, hq, mul_assoc]
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, map_add, hp, hq, add_mul]

/-- `r ↦ ρ(r)·[]`. -/
noncomputable def Phi163 (r : R_163) : V163 := rho163 r (e163 [])

lemma sec163_Phi163 (r : R_163) : sec163 (Phi163 r) = r := by
  rw [Phi163, sec163_rho, sec163_e163, word163_nil, mul_one]

lemma Phi163_eq_zero {r : R_163} (h : Phi163 r = 0) : r = 0 := by
  rw [← sec163_Phi163 r, h, map_zero]

lemma Phi163_mul_v163 (v : Var163) (r : R_163) :
    Phi163 (v163 v * r) = actL163 (canon163 v) (Phi163 r) := by
  rw [Phi163, map_mul, mul_apply_eq_comp, rho163_v163, Phi163]


/-! ### Coefficients of the action -/

lemma actL163_apply (u : Let163) (v : V163) (T : List Let163) :
    actL163 u v T = ∑ w ∈ v.support, v w * act163 u w T := by
  simp [actL163, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]

lemma actL163_apply_eq_zero {u : Let163} {v : V163} {T : List Let163}
    (h : ∀ w, act163 u w T ≠ 0 → v w = 0) : actL163 u v T = 0 := by
  rw [actL163_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases hw : act163 u w T = 0
  · rw [hw, mul_zero]
  · rw [h w hw, zero_mul]

open Classical in
lemma actL163_apply_eq {u : Let163} {v : V163} {T : List Let163} (w₀ : List Let163)
    (h : ∀ w, act163 u w T = if w = w₀ then 1 else 0) : actL163 u v T = v w₀ := by
  rw [actL163_apply]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with h0
  · rfl
  · exact (not_not.mp h0).symm

open Classical in
/-- Only the `a₀dₘ` rewrite produces words starting with `b₀`. -/
lemma act163_a0_b0c (m : ℕ) (t w : List Let163) :
    act163 (LA163 0) w (LB163 0 :: LC163 m :: t) = if w = LD163 m :: t then 1 else 0 := by
  cases w with
  | nil => simp
  | cons h t' =>
      by_cases hk : kill163 (LA163 0) h
      · rw [act163_cons_of_kill _ hk, Finsupp.coe_zero, Pi.zero_apply, eq_comm, ite_eq_right_iff]
        rintro ⟨⟩
        exact absurd hk (not_kill163_g_g _ _)
      · rw [act163_cons_of_not_kill _ hk]
        rcases h with (j|j|j|j) | ⟨m', S⟩ | ⟨m', S⟩
        case g.d =>
          simp only [corr163, Finsupp.coe_add, Finsupp.coe_finsetSum, Pi.add_apply, ne_eq,
            List.cons.injEq, Let163.g.injEq, reduceCtorEq, false_and, and_self,
            not_false_eq_true, Finsupp.single_eq_of_ne, Finset.sum_apply, Finset.sum_const_zero,
            Finsupp.single_apply, Gen163.b.injEq, Gen163.c.injEq, Finset.sum_boole, zero_add,
            Gen163.d.injEq]
          split_ifs with hj
          · obtain ⟨rfl, rfl⟩ := hj
            have : {x ∈ Finset.antidiagonal j | x.1 = 0 ∧ x.2 = j ∧ t' = t'} = {(0, j)} := by
              ext ⟨a, b⟩
              simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton,
                Prod.mk.injEq, and_true]
              omega
            rw [this, Finset.card_singleton, Nat.cast_one]
          · rw [Finset.card_eq_zero.mpr, Nat.cast_zero]
            refine Finset.filter_eq_empty_iff.mpr fun ⟨a, b⟩ hab ⟨ha, hb, ht⟩ => hj ⟨?_, ht⟩
            rw [Finset.mem_antidiagonal] at hab
            simp only at ha hb
            omega
        all_goals simp [corr163]

lemma act163_asucc_b0 (i : ℕ) (t w : List Let163) :
    act163 (LA163 (i + 1)) w (LB163 0 :: t) = 0 := by
  cases w with
  | nil => simp
  | cons h t' =>
      by_cases hk : kill163 (LA163 (i + 1)) h
      · simp [act163_cons_of_kill _ hk]
      · simp [act163_cons_of_not_kill _ hk, corr163_a_succ]

open Classical in
lemma act163_bn_bn {n : ℕ} (w : List Let163) (hw : ∀ h t, w = h :: t → ¬ kill163 (LB163 n) h)
    (hn : n ≠ 0) (w' : List Let163) :
    act163 (LB163 n) w' (LB163 n :: w) = if w' = w then 1 else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  cases w' with
  | nil => simp [Finsupp.single_apply]
  | cons h t' =>
      by_cases hk : kill163 (LB163 (n + 1)) h
      · rw [act163_cons_of_kill _ hk, Finsupp.coe_zero, Pi.zero_apply, eq_comm, ite_eq_right_iff]
        rintro rfl; exact absurd hk (hw h t' rfl)
      · simp [act163_cons_of_not_kill _ hk, corr163_b_succ, Finsupp.single_apply, eq_comm]

lemma act163_bi_bn {i n : ℕ} (hi : i ≠ 0) (hin : i ≠ n) (w w' : List Let163) :
    act163 (LB163 i) w' (LB163 n :: w) = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  cases w' with
  | nil => simp [hin]
  | cons h t' =>
      by_cases hk : kill163 (LB163 (i + 1)) h
      · simp [act163_cons_of_kill _ hk]
      · simp [act163_cons_of_not_kill _ hk, corr163_b_succ, hin]

lemma act163_b0_bn {n : ℕ} (hn : n ≠ 0) (w w' : List Let163)
    (h : act163 (LB163 0) w' (LB163 n :: w) ≠ 0) : ∃ m t, w' = LD163 m :: t := by
  by_contra hne
  push Not at hne
  apply h
  have hn' : (0 : ℕ) ≠ n := Ne.symm hn
  cases w' with
  | nil => simp [hn']
  | cons h' t' =>
      by_cases hk : kill163 (LB163 0) h'
      · simp [act163_cons_of_kill _ hk]
      · rw [act163_cons_of_not_kill _ hk]
        rcases h' with (j|j|j|j) | ⟨m', S⟩ | ⟨m', S⟩ <;>
          first | exact absurd rfl (hne _ t') | simp [corr163, hn']


lemma Phi163_zero : Phi163 0 = 0 := by simp [Phi163]

lemma Phi163_sum {ι : Type*} (s : Finset ι) (f : ι → R_163) :
    Phi163 (∑ i ∈ s, f i) = ∑ i ∈ s, Phi163 (f i) := by
  rw [Phi163, map_sum, LinearMap.sum_apply]; rfl

/-! ### Finitely many `bₙ` are killed by the head of a word -/

lemma finite_kill163_b (h : Let163) : {n | kill163 (LB163 n) h}.Finite := by
  cases h with
  | y m S =>
      refine (S.finite_toSet.biUnion fun s _ =>
        Set.Subsingleton.finite (s := {n | canonSig163 m s = LB163 n}) ?_).subset ?_
      · intro a ha b hb
        have := (show canonSig163 m s = LB163 a from ha).symm.trans hb
        simpa using this
      · intro n hn
        simp only [kill163, Set.mem_ofPred_eq, false_or, inS163] at hn
        rcases hn with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨s, hs, e⟩
        · cases hj
        · cases hj
        · exact Set.mem_biUnion (Finset.mem_coe.mpr hs) e
  | _ => simp [kill163]

/-- The `bₙ` killed by the first letter of `w`. -/
def badB163 (w : List Let163) : Set ℕ := {n | ∃ h t, w = h :: t ∧ kill163 (LB163 n) h}

lemma finite_badB163 (w : List Let163) : (badB163 w).Finite := by
  cases w with
  | nil => simp [badB163]
  | cons h t =>
      refine (finite_kill163_b h).subset fun n ⟨h', t', e, hk⟩ => ?_
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact hk

/-! ### The main argument -/

/-- `α = ∑ aᵢtⁱ`. -/
noncomputable def alpha163 : PowerSeries R_163 := PowerSeries.mk fun i => v163 (va i)
/-- `β = ∑ bᵢtⁱ`. -/
noncomputable def beta163 : PowerSeries R_163 := PowerSeries.mk fun i => v163 (vb i)
/-- `γ = ∑ cᵢtⁱ`. -/
noncomputable def gamma163 : PowerSeries R_163 := PowerSeries.mk fun i => v163 (vc i)
/-- `δ = ∑ dᵢtⁱ`. -/
noncomputable def delta163 : PowerSeries R_163 := PowerSeries.mk fun i => v163 (vd i)

lemma alpha163_mul_gamma163 : alpha163 * gamma163 = 0 := by
  ext n
  have key := mk163_rel (Rel163.ac n)
  simp only [map_sum, map_mul, map_zero] at key
  simpa [alpha163, gamma163, PowerSeries.coeff_mul] using key

lemma beta163_mul_delta163 : beta163 * delta163 = 0 := by
  ext n
  have key := mk163_rel (Rel163.bd n)
  simp only [map_sum, map_mul, map_zero] at key
  simpa [beta163, delta163, PowerSeries.coeff_mul] using key

lemma alpha163_delta163_add : alpha163 * delta163 + beta163 * gamma163 = 0 := by
  ext n
  have key := mk163_rel (Rel163.adbc n)
  simp only [map_sum, map_add, map_mul, map_zero] at key
  simpa [alpha163, beta163, gamma163, delta163, PowerSeries.coeff_mul,
    Finset.sum_add_distrib] using key

/-- **No nonzero power series is annihilated on the left by both `α` and `β`.** -/
theorem eq_zero_of_alpha163_beta163 {ζ : PowerSeries R_163} (ha : alpha163 * ζ = 0)
    (hb : beta163 * ζ = 0) : ζ = 0 := by
  classical
  by_contra hζ
  have hex : ∃ k, PowerSeries.coeff k ζ ≠ 0 := by
    by_contra h
    push Not at h
    exact hζ (PowerSeries.ext fun n => by simpa using h n)
  set k := Nat.find hex with hkdef
  have hk : PowerSeries.coeff k ζ ≠ 0 := Nat.find_spec hex
  have hlt : ∀ j < k, PowerSeries.coeff j ζ = 0 := fun j hj => not_not.mp (Nat.find_min hex hj)
  -- The two families of equations, transported to words.
  have hE : ∀ N, ∑ p ∈ Finset.antidiagonal N,
      actL163 (LA163 p.1) (Phi163 (PowerSeries.coeff p.2 ζ)) = 0 := by
    intro N
    have h1 := congrArg Phi163 (congrArg (PowerSeries.coeff N) ha)
    rw [PowerSeries.coeff_mul, Phi163_sum, map_zero, Phi163_zero] at h1
    simpa [alpha163, Phi163_mul_v163] using h1
  have hF : ∀ N, ∑ p ∈ Finset.antidiagonal N,
      actL163 (LB163 p.1) (Phi163 (PowerSeries.coeff p.2 ζ)) = 0 := by
    intro N
    have h1 := congrArg Phi163 (congrArg (PowerSeries.coeff N) hb)
    rw [PowerSeries.coeff_mul, Phi163_sum, map_zero, Phi163_zero] at h1
    simpa [beta163, Phi163_mul_v163] using h1
  -- Step 1: no `d`-words.
  have hD : ∀ N m t, Phi163 (PowerSeries.coeff N ζ) (LD163 m :: t) = 0 := by
    intro N m t
    have h1 := congrArg (· (LB163 0 :: LC163 m :: t)) (hE N)
    simp only [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single (0, N)] at h1
    · rwa [actL163_apply_eq _ (act163_a0_b0c m t)] at h1
    · rintro ⟨i, j⟩ hij hne
      cases i with
      | zero =>
          rw [Finset.mem_antidiagonal, zero_add] at hij
          exact absurd (by simp only at hij; rw [hij]) hne
      | succ i =>
          exact actL163_apply_eq_zero fun w hw => absurd (act163_asucc_b0 i _ w) hw
    · simp
  -- Step 2: choose `n`.
  set v := Phi163 (PowerSeries.coeff k ζ) with hv
  have hB : (⋃ w ∈ (v.support : Set (List Let163)), badB163 w).Finite :=
    v.support.finite_toSet.biUnion fun w _ => finite_badB163 w
  obtain ⟨n, hn⟩ := (hB.union (Set.finite_singleton 0)).exists_notMem
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, not_or, not_exists] at hn
  obtain ⟨hnB, hn0⟩ := hn
  have hv0 : v ≠ 0 := fun h => hk (Phi163_eq_zero h)
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hv0
  have hwk : ∀ h t, w = h :: t → ¬ kill163 (LB163 n) h :=
    fun h t e hkill => hnB w hw ⟨h, t, e, hkill⟩
  have h1 := congrArg (· (LB163 n :: w)) (hF (n + k))
  simp only [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single (n, k)] at h1
  · rw [actL163_apply_eq w (act163_bn_bn w hwk hn0)] at h1
    exact Finsupp.mem_support_iff.mp hw h1
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hj : j < k
    · simp [hlt j hj, Phi163_zero]
    · have hin : i ≠ n := by
        rintro rfl
        exact hne (by rw [show j = k by omega])
      by_cases hi : i = 0
      · subst hi
        refine actL163_apply_eq_zero fun w' hw' => ?_
        obtain ⟨m, t, rfl⟩ := act163_b0_bn hn0 w w' hw'
        exact hD _ m t
      · exact actL163_apply_eq_zero fun w' hw' => absurd (act163_bi_bn hi hin w w') hw'
  · simp


/-! ### `R₁₆₃⟦t⟧` is not right McCoy -/

open Polynomial in
/-- `f(x) g(x) = 0` for `f(x) = α + βx`, `g(x) = γ + δx` over `R₁₆₃⟦t⟧`. -/
lemma fg163_eq_zero :
    (C alpha163 + C beta163 * X) * (C gamma163 + C delta163 * X) = 0 := by
  set T := PowerSeries R_163
  have hX : ∀ p : Polynomial T, X * p = p * X := fun p => (commute_X p).eq
  calc (C alpha163 + C beta163 * X) * (C gamma163 + C delta163 * X)
      = C (alpha163 * gamma163) + C (alpha163 * delta163 + beta163 * gamma163) * X +
          C (beta163 * delta163) * X ^ 2 := by
        have hX' : (X : Polynomial T) * (C delta163 * X) = C delta163 * (X * X) := by
          rw [← mul_assoc, hX, mul_assoc]
        simp only [add_mul, mul_add, C_mul, C_add, mul_assoc, hX (C gamma163), hX', pow_two]
        abel
    _ = 0 := by
        rw [alpha163_mul_gamma163, alpha163_delta163_add, beta163_mul_delta163]
        simp

open Polynomial in
/-- **Camillo–Nielsen, Proposition 3.3**: `R₁₆₃⟦t⟧` is not right McCoy. -/
theorem not_P_156_right_powerSeries_R_163_aux : ¬ P_156.right (PowerSeries R_163) := by
  intro hP
  set T := PowerSeries R_163
  set F : T[X] := C alpha163 + C beta163 * X with hF
  set G : T[X] := C gamma163 + C delta163 * X with hG
  have hF0 : F.coeff 0 = alpha163 := by simp [hF]
  have hF1 : F.coeff 1 = beta163 := by simp [hF]
  have hG0 : G.coeff 0 = gamma163 := by simp [hG]
  have hα : alpha163 ≠ 0 := fun h => v163_ne_zero (va 0) (by
    simpa [alpha163] using congrArg (PowerSeries.coeff 0) h)
  have hγ : gamma163 ≠ 0 := fun h => v163_ne_zero (vc 0) (by
    simpa [gamma163] using congrArg (PowerSeries.coeff 0) h)
  have hFne : F ≠ 0 := fun h => hα (by rw [← hF0, h, coeff_zero])
  have hGne : G ≠ 0 := fun h => hγ (by rw [← hG0, h, coeff_zero])
  obtain ⟨r, hr, hrg⟩ := hP (opRingEquiv T (MulOpposite.op G)) (opRingEquiv T (MulOpposite.op F))
    (by simpa using hGne) (by simpa using hFne)
    (by rw [← map_mul, ← MulOpposite.op_mul, fg163_eq_zero, MulOpposite.op_zero, map_zero])
  have key : ∀ i, F.coeff i * r.unop = 0 := fun i => by
    have := congrArg (·.coeff i) hrg
    simp only [coeff_C_mul, coeff_zero, coeff_opRingEquiv, MulOpposite.unop_op] at this
    apply MulOpposite.op_injective
    rw [MulOpposite.op_mul, MulOpposite.op_unop, this, MulOpposite.op_zero]
  refine hr (MulOpposite.unop_injective ?_)
  rw [MulOpposite.unop_zero]
  exact eq_zero_of_alpha163_beta163 (hF0 ▸ key 0) (hF1 ▸ key 1)

end DartLean
