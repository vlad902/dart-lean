module

public import DartLean.Slop.Radicals.PrimitiveFixedVector
public import DartLean.Slop.Rings.R_35.Words
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # `RING_000035` is left and right primitive (`PROP_000074`)

A twisted regular module.

Enumerate `R = R_35` as `r₀, r₁, …`; let `u_k` be a reduced word of maximal length `d_k` in the
normal form of `r_k`, `T_k = d_k + 1`, and `X_k = v y^k v` (a code word for `k`, free of `t`).  Put
`e_k = t v^{T_k} r_k X_k ∈ R r_k R`, `L₀ = Σ_k R e_k`, `target_k = v^{T_k} u_k X_k`, and let
`φ : R → ℚ` read off `coef(target_k) / coef(u_k, r_k)` for every `k`.  On `V = R/L₀` every letter
acts by left multiplication except `t`, which acts by `p ↦ tp + φ(p) v₀`, `v₀ = 1 + L₀`.

* The relations hold because `φ` kills `yR + zR` (every target starts with `v`).
* `φ(L₀) = 0` and `1 ∉ L₀`: a word of `q e_k` is `P t v^{T_k} W X_k`; it contains `t`, and it is not
  a target (the `X`-suffix forces the index `k`, and then the `t` would sit inside `u_k`, which is
  shorter than `T_k`).
* `e_k v₀ = v₀`: `X_k` and `r_k` act regularly on `v₀` (no intermediate word `W' X_k` is a target,
  by length), and the final `t` produces `φ(v^{T_k} r_k X_k) v₀ = v₀`, its regular part `e_k` lying
  in `L₀`.

So every nonzero `r` has `e ∈ RrR` fixing `v₀ ≠ 0`, and `R` is left primitive
(`PrimitiveFixedVector.P_74_left_of_fixed`).  The right side follows from the transpose involution.
-/

namespace R_35.Prim

open R_35.Norm Finsupp

/-! ### Word combinatorics -/

/-- The code word `X_k = v y^k v`. -/
def X (k : ℕ) : List (Fin 8) := 3 :: (List.replicate k 6 ++ [3])

theorem rep_cons_inj : ∀ {k k' : ℕ} {A B : List (Fin 8)},
    List.replicate k 6 ++ 3 :: A = List.replicate k' 6 ++ 3 :: B → k = k' ∧ A = B
  | 0, 0, A, B, h => ⟨rfl, by simpa using h⟩
  | 0, k' + 1, A, B, h => by simp [List.replicate_succ] at h
  | k + 1, 0, A, B, h => by simp [List.replicate_succ] at h
  | k + 1, k' + 1, A, B, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := rep_cons_inj h
      exact ⟨by rw [h1], h2⟩

theorem reverse_append_X (A : List (Fin 8)) (k : ℕ) :
    (A ++ X k).reverse = 3 :: (List.replicate k 6 ++ 3 :: A.reverse) := by
  simp [X, List.reverse_append, List.reverse_replicate]

theorem append_X_inj {A B : List (Fin 8)} {k k' : ℕ} (h : A ++ X k = B ++ X k') :
    k = k' ∧ A = B := by
  have h' := congrArg List.reverse h
  rw [reverse_append_X, reverse_append_X, List.cons.injEq] at h'
  obtain ⟨h1, h2⟩ := rep_cons_inj h'.2
  exact ⟨h1, List.reverse_injective h2⟩

/-- A `t` cannot sit inside a word `v^n U` with `U` short. -/
theorem not_append_cons_one {P Y U : List (Fin 8)} {n : ℕ}
    (h : P ++ 1 :: Y = List.replicate n 3 ++ U) (hU : U.length < n) (hY : n ≤ Y.length) :
    False := by
  by_cases hP : P.length < n
  · have h' := congrArg (fun l : List (Fin 8) => l[P.length]?) h
    rw [List.getElem?_append_right (le_refl _), List.getElem?_append_left (by simpa using hP),
      Nat.sub_self, List.getElem?_cons_zero, List.getElem?_replicate] at h'
    simp [hP] at h'
  · have h' := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_replicate] at h'
    omega

theorem red_of_not_isL : ∀ {W : List (Fin 8)}, (∀ l ∈ W, isL l = false) → Red W
  | [], _ => trivial
  | a :: W, h => ⟨by simp [badPair, h a (by simp)],
      red_of_not_isL fun l hl => h l (List.mem_cons_of_mem a hl)⟩

theorem isL_lastLtr_of_not_isL : ∀ {W : List (Fin 8)}, (∀ l ∈ W, isL l = false) →
    isL (lastLtr W) = false
  | [], _ => rfl
  | [a], h => h a (by simp)
  | a :: b :: W, h => by
      rw [lastLtr_cons_cons]
      exact isL_lastLtr_of_not_isL fun l hl => h l (List.mem_cons_of_mem a hl)

theorem mem_X {k : ℕ} {l : Fin 8} (hl : l ∈ X k) : l = 3 ∨ l = 6 := by
  simp only [X, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil] at hl
  tauto

theorem not_isL_X (k : ℕ) : ∀ l ∈ X k, isL l = false := by
  intro l hl
  rcases mem_X hl with rfl | rfl <;> rfl

theorem one_not_mem_X (k : ℕ) : (1 : Fin 8) ∉ X k := by
  intro hl
  rcases mem_X hl with h | h <;> exact absurd h (by decide)

theorem red_X (k : ℕ) : Red (X k) := red_of_not_isL (not_isL_X k)

theorem not_isL_rep (n : ℕ) : ∀ l ∈ List.replicate n (3 : Fin 8), isL l = false := by
  intro l hl
  rw [List.eq_of_mem_replicate hl]
  rfl

/-! ### The enumeration, the targets and the functional `φ` -/

/-- An enumeration of `R_35`. -/
noncomputable def enum : ℕ → R_35 := (exists_surjective_nat R_35).choose

theorem enum_surjective : Function.Surjective enum := (exists_surjective_nat R_35).choose_spec

/-- `T_k = deg r_k + 1`. -/
noncomputable def T (k : ℕ) : ℕ := deg (enum k) + 1

theorem exists_top_word (k : ℕ) : ∃ W : List (Fin 8), W.length ≤ deg (enum k) ∧
    (enum k ≠ 0 → W ∈ (psi (enum k)).support) := by
  by_cases h : enum k = 0
  · exact ⟨[], by simp, fun h' => absurd h h'⟩
  · obtain ⟨W, hW, -⟩ := Finset.exists_mem_eq_sup (psi (enum k)).support
      (Finsupp.support_nonempty_iff.2 (psi_ne_zero h)) List.length
    exact ⟨W, length_le_deg hW, fun _ => hW⟩

/-- A word of maximal length in the normal form of `r_k`. -/
noncomputable def u (k : ℕ) : List (Fin 8) := (exists_top_word k).choose

theorem u_length (k : ℕ) : (u k).length ≤ deg (enum k) := (exists_top_word k).choose_spec.1

theorem u_mem (k : ℕ) (h : enum k ≠ 0) : u k ∈ (psi (enum k)).support :=
  (exists_top_word k).choose_spec.2 h

/-- The coefficient of `u_k` in `r_k`. -/
noncomputable def a (k : ℕ) : ℚ := psi (enum k) (u k)

/-- `target_k = v^{T_k} u_k X_k`. -/
noncomputable def target (k : ℕ) : List (Fin 8) := List.replicate (T k) 3 ++ u k ++ X k

theorem target_inj {k k' : ℕ} (h : target k = target k') : k = k' := (append_X_inj h).1

open Classical in
/-- The weights of `φ`: `1 / a_k` on `target_k`, `0` elsewhere. -/
noncomputable def c (Z : List (Fin 8)) : ℚ :=
  if h : ∃ k, target k = Z then (a h.choose)⁻¹ else 0

theorem c_target (k : ℕ) : c (target k) = (a k)⁻¹ := by
  unfold c
  split_ifs with h
  · rw [target_inj h.choose_spec]
  · exact absurd ⟨k, rfl⟩ h

theorem c_eq_zero {Z : List (Fin 8)} (h : ∀ k, Z ≠ target k) : c Z = 0 := by
  unfold c
  split_ifs with h'
  · obtain ⟨k, hk⟩ := h'
    exact absurd hk.symm (h k)
  · rfl

/-- The functional `φ`. -/
noncomputable def φ : R_35 →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ c ∘ₗ psi

theorem φ_apply (p : R_35) : φ p = ∑ Z ∈ (psi p).support, psi p Z * c Z := by
  simp [φ, Finsupp.linearCombination_apply, Finsupp.sum]

theorem φ_eq_zero {p : R_35} (h : ∀ Z ∈ (psi p).support, ∀ k, Z ≠ target k) : φ p = 0 := by
  rw [φ_apply]
  exact Finset.sum_eq_zero fun Z hZ => by rw [c_eq_zero (h Z hZ), mul_zero]

/-- `φ` kills `l R` for a letter `l ∉ {s, u, v}`: every target starts with `v`. -/
theorem φ_letter_mul {l : Fin 8} (hl : l ≠ 3) (hL : isL l = false) (p : R_35) :
    φ (R_35.mk (R_35Free.g l) * p) = 0 := by
  have hw : R_35.mk (R_35Free.g l) = wd [l] := by simp [wd]
  rw [hw]
  refine φ_eq_zero fun Z hZ k hZk => ?_
  rw [psi_wd_mul (red_of_not_isL (by simpa using hL)) (by simpa using hL)] at hZ
  obtain ⟨W, -, rfl⟩ := support_mapDomain_subset hZ
  have hT : T k = (T k - 1) + 1 := by unfold T; omega
  rw [target, hT, List.replicate_succ] at hZk
  simp only [List.cons_append, List.cons.injEq] at hZk
  exact hl hZk.1

/-! ### The left ideal `L₀` -/

/-- The prefix `t v^{T_k}`. -/
noncomputable def M (k : ℕ) : List (Fin 8) := 1 :: List.replicate (T k) 3

/-- `e_k = t v^{T_k} r_k X_k`. -/
noncomputable def e (k : ℕ) : R_35 := wd (M k) * enum k * wd (X k)

theorem red_M (k : ℕ) : Red (M k) :=
  red_of_not_isL fun l hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    · rfl
    · exact not_isL_rep _ l hl

theorem psi_mul_wd_X (p : R_35) (k : ℕ) : psi (p * wd (X k)) = mapDomain (· ++ X k) (psi p) :=
  psi_mul_wd (red_X k) rfl p

theorem key_support (q : R_35) (k : ℕ) {Z : List (Fin 8)} (hZ : Z ∈ (psi (q * e k)).support) :
    (1 : Fin 8) ∈ Z ∧ ∀ k', Z ≠ target k' := by
  rw [e, mul_assoc (wd (M k)), ← mul_assoc q] at hZ
  have hMl : isL (lastLtr (M k)) = false :=
    isL_lastLtr_of_not_isL fun l hl => by
      rcases List.mem_cons.1 hl with rfl | hl
      · rfl
      · exact not_isL_rep _ l hl
  obtain ⟨P, -, W', hW', rfl⟩ := support_mul_wd_mul (by simp [M]) (red_M k) rfl hMl q _ hZ
  rw [psi_mul_wd_X] at hW'
  obtain ⟨W, hW, rfl⟩ := support_mapDomain_subset hW'
  refine ⟨by simp [M], fun k' hk' => ?_⟩
  rw [target, show P ++ M k ++ (W ++ X k) = (P ++ M k ++ W) ++ X k by simp] at hk'
  obtain ⟨rfl, h2⟩ := append_X_inj hk'
  rw [M, List.append_assoc, List.cons_append] at h2
  refine not_append_cons_one h2 ?_ (by simp)
  have := u_length k
  unfold T
  omega

/-- `L₀ = Σ_k R e_k`. -/
noncomputable def L0 : Submodule R_35 R_35 := Submodule.span R_35 (Set.range e)

theorem mem_L0 {x : R_35} (hx : x ∈ L0) :
    ∀ q : R_35, ∀ Z ∈ (psi (q * x)).support, (1 : Fin 8) ∈ Z ∧ ∀ k, Z ≠ target k := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact fun q Z hZ => key_support q k hZ
  | zero => intro q Z hZ; simp at hZ
  | add x y _ _ hx hy =>
      intro q Z hZ
      rw [mul_add, map_add] at hZ
      rcases Finset.mem_union.1 (Finsupp.support_add hZ) with h | h
      exacts [hx q Z h, hy q Z h]
  | smul r x _ hx =>
      intro q Z hZ
      rw [smul_eq_mul, ← mul_assoc] at hZ
      exact hx _ Z hZ

theorem φ_L0 {x : R_35} (hx : x ∈ L0) : φ x = 0 :=
  φ_eq_zero fun Z hZ => (mem_L0 hx 1 Z (by rwa [one_mul])).2

theorem one_not_mem_L0 : (1 : R_35) ∉ L0 := by
  intro h
  have hsupp : [] ∈ (psi ((1 : R_35) * 1)).support := by
    rw [mul_one, ← wd_nil, psi_wd Red_nil]
    simp
  exact List.not_mem_nil (mem_L0 h 1 [] hsupp).1

/-! ### The twisted module `V = R / L₀` -/

/-- `L₀` as a `ℚ`-subspace. -/
noncomputable abbrev Q : Submodule ℚ R_35 := L0.restrictScalars ℚ

/-- The space `V = R/L₀`. -/
abbrev V : Type := R_35 ⧸ Q

/-- Left multiplication by `g` on `V`. -/
noncomputable def lmul (g : R_35) : V →ₗ[ℚ] V :=
  Q.mapQ Q (LinearMap.mulLeft ℚ g) fun x hx => by
    change g * x ∈ L0
    exact L0.smul_mem g hx

theorem lmul_mk (g p : R_35) : lmul g (Q.mkQ p) = Q.mkQ (g * p) := rfl

/-- `φ` descends to `V`. -/
noncomputable def φbar : V →ₗ[ℚ] ℚ := Q.liftQ φ fun _ hx => LinearMap.mem_ker.2 (φ_L0 hx)

/-- `v₀ = 1 + L₀`. -/
noncomputable def v0 : V := Q.mkQ 1

theorem v0_ne_zero : v0 ≠ 0 := by
  rw [v0, Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact one_not_mem_L0

/-- The action of the letters: `t` is twisted by `p ↦ φ(p) v₀`. -/
noncomputable def gen (i : Fin 8) : Module.End ℚ V :=
  if i = 1 then lmul (R_35.mk (R_35Free.g 1)) + LinearMap.smulRight φbar v0
  else lmul (R_35.mk (R_35Free.g i))

theorem gen_mk (i : Fin 8) (p : R_35) :
    gen i (Q.mkQ p) = Q.mkQ (R_35.mk (R_35Free.g i) * p) + (if i = 1 then φ p else 0) • v0 := by
  unfold gen
  split_ifs with h
  · subst h
    rfl
  · rw [zero_smul, add_zero]
    rfl

theorem V_ext {f g : Module.End ℚ V} (h : ∀ p, f (Q.mkQ p) = g (Q.mkQ p)) : f = g :=
  Submodule.linearMap_qext Q (LinearMap.ext h)

theorem gen_ne (i : Fin 8) (hi : i ≠ 1) (p : R_35) :
    gen i (Q.mkQ p) = Q.mkQ (R_35.mk (R_35Free.g i) * p) := by
  rw [gen_mk]
  simp only [hi, ↓reduceIte, zero_smul, add_zero]

theorem gen_one (p : R_35) :
    gen 1 (Q.mkQ p) = Q.mkQ (R_35.mk (R_35Free.g 1) * p) + φ p • v0 := by
  rw [gen_mk]
  simp only [↓reduceIte]

theorem h11 : gen 0 * gen 4 + gen 1 * gen 6 = 1 := V_ext fun p => by
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, one_apply_eq_self,
    gen_ne 4 (by decide), gen_ne 6 (by decide), gen_ne 0 (by decide), gen_one,
    φ_letter_mul (by decide) rfl, zero_smul, add_zero, ← map_add, ← mul_assoc, ← mul_assoc,
    ← add_mul]
  rw [show R_35.mk (R_35Free.g 0) * R_35.mk (R_35Free.g 4) +
    R_35.mk (R_35Free.g 1) * R_35.mk (R_35Free.g 6) = 1 from R_35.rel11, one_mul]

theorem h12 : gen 0 * gen 5 + gen 1 * gen 7 = 0 := V_ext fun p => by
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.zero_apply,
    gen_ne 5 (by decide), gen_ne 7 (by decide), gen_ne 0 (by decide), gen_one,
    φ_letter_mul (by decide) rfl, zero_smul, add_zero, ← map_add, ← mul_assoc, ← mul_assoc,
    ← add_mul]
  rw [show R_35.mk (R_35Free.g 0) * R_35.mk (R_35Free.g 5) +
    R_35.mk (R_35Free.g 1) * R_35.mk (R_35Free.g 7) = 0 from R_35.rel12, zero_mul, map_zero]

theorem h21 : gen 2 * gen 4 + gen 3 * gen 6 = 0 := V_ext fun p => by
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.zero_apply,
    gen_ne 4 (by decide), gen_ne 6 (by decide), gen_ne 2 (by decide), gen_ne 3 (by decide),
    ← map_add, ← mul_assoc, ← mul_assoc, ← add_mul]
  rw [show R_35.mk (R_35Free.g 2) * R_35.mk (R_35Free.g 4) +
    R_35.mk (R_35Free.g 3) * R_35.mk (R_35Free.g 6) = 0 from R_35.rel21, zero_mul, map_zero]

theorem h22 : gen 2 * gen 5 + gen 3 * gen 7 = 1 := V_ext fun p => by
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, one_apply_eq_self,
    gen_ne 5 (by decide), gen_ne 7 (by decide), gen_ne 2 (by decide), gen_ne 3 (by decide),
    ← map_add, ← mul_assoc, ← mul_assoc, ← add_mul]
  rw [show R_35.mk (R_35Free.g 2) * R_35.mk (R_35Free.g 5) +
    R_35.mk (R_35Free.g 3) * R_35.mk (R_35Free.g 7) = 1 from R_35.rel22, one_mul]

/-- The twisted representation. -/
noncomputable def ρ : R_35 →ₐ[ℚ] Module.End ℚ V := R_35.eval gen h11 h12 h21 h22

theorem ρ_letter (l : Fin 8) : ρ (R_35.mk (R_35Free.g l)) = gen l := by
  rw [ρ, R_35.eval_g]

/-- A word acts regularly as long as every `t` in it sees a vector outside the targets. -/
theorem ρ_wd (q : R_35) : ∀ (W : List (Fin 8)),
    (∀ A W', W = A ++ 1 :: W' → φ (wd W' * q) = 0) → ρ (wd W) (Q.mkQ q) = Q.mkQ (wd W * q)
  | [], _ => by rw [wd_nil, map_one, one_apply_eq_self, one_mul]
  | l :: W, h => by
    rw [wd_cons, map_mul, mul_apply_eq_comp,
      ρ_wd q W (fun A W' hW => h (l :: A) W' (by rw [hW]; rfl)), ρ_letter, gen_mk, mul_assoc]
    by_cases hl : l = 1
    · subst hl
      simp only [↓reduceIte]
      rw [h [] W rfl, zero_smul, add_zero]
    · simp only [hl, ↓reduceIte, zero_smul, add_zero]

theorem ρ_wd_of_one_not_mem (q : R_35) {W : List (Fin 8)} (hW : (1 : Fin 8) ∉ W) :
    ρ (wd W) (Q.mkQ q) = Q.mkQ (wd W * q) :=
  ρ_wd q W fun A _ h => absurd (h ▸ List.mem_append_right A List.mem_cons_self) hW

/-- `r_k` acts regularly on `X_k + L₀`. -/
theorem ρ_enum (k : ℕ) :
    ρ (enum k) (Q.mkQ (wd (X k))) = Q.mkQ (enum k * wd (X k)) := by
  conv_lhs => rw [eq_sum (enum k)]
  conv_rhs => rw [eq_sum (enum k)]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [map_smul, LinearMap.smul_apply, smul_mul_assoc, map_smul]
  congr 1
  refine ρ_wd _ W fun A W' hAW => ?_
  have hred : Red (A ++ 1 :: W') := hAW ▸ red_of_mem_support hW
  have hW' : Red W' := ((Red_append A (1 :: W')).1 hred).2.1.2
  rw [← wd_append, φ_apply, psi_wd ((Red_append W' (X k)).2 ⟨hW', red_X k, by simp [badPair, X,
    headLtr, isR]⟩)]
  simp only [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, one_mul]
  refine c_eq_zero fun k' hk' => ?_
  rw [target] at hk'
  obtain ⟨rfl, h2⟩ := append_X_inj hk'
  have h1 := congrArg List.length h2
  have h3 := length_le_deg hW
  rw [hAW] at h3
  simp only [List.length_append, List.length_replicate, List.length_cons] at h1 h3
  unfold T at h1
  omega

/-- `φ(v^{T_k} r_k X_k) = 1`. -/
theorem φ_main (k : ℕ) (hk : enum k ≠ 0) :
    φ (wd (List.replicate (T k) 3) * (enum k * wd (X k))) = 1 := by
  have hpsi : psi (wd (List.replicate (T k) 3) * (enum k * wd (X k))) =
      mapDomain (fun W => List.replicate (T k) 3 ++ W ++ X k) (psi (enum k)) := by
    rw [psi_wd_mul (red_of_not_isL (not_isL_rep _)) (isL_lastLtr_of_not_isL (not_isL_rep _)),
      psi_mul_wd_X, ← Finsupp.mapDomain_comp]
    congr 1
    funext W
    simp
  rw [φ, LinearMap.comp_apply, hpsi, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single (u k)]
  · rw [Function.comp_apply, show List.replicate (T k) 3 ++ u k ++ X k = target k from rfl,
      c_target, smul_eq_mul]
    exact mul_inv_cancel₀ (Finsupp.mem_support_iff.1 (u_mem k hk))
  · intro W _ hWu
    rw [Function.comp_apply, c_eq_zero, smul_zero]
    intro k' hk'
    rw [target] at hk'
    obtain ⟨rfl, h2⟩ := append_X_inj hk'
    exact hWu (List.append_cancel_left h2)
  · intro h
    exact absurd (u_mem k hk) h

theorem ρ_e (k : ℕ) (hk : enum k ≠ 0) : ρ (e k) v0 = v0 := by
  rw [e, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, v0,
    ρ_wd_of_one_not_mem _ (one_not_mem_X k), mul_one, ρ_enum, M, wd_cons, map_mul,
    mul_apply_eq_comp, ρ_wd_of_one_not_mem _ (by simp [List.mem_replicate]), ρ_letter, gen_one,
    φ_main k hk, one_smul]
  have he : R_35.mk (R_35Free.g 1) * (wd (List.replicate (T k) 3) * (enum k * wd (X k))) = e k := by
    rw [e, M, wd_cons]
    simp only [mul_assoc]
  have h0 : (Submodule.Quotient.mk (e k) : V) = 0 :=
    (Submodule.Quotient.mk_eq_zero Q).2 (Submodule.subset_span ⟨k, rfl⟩ : e k ∈ L0)
  rw [he, Submodule.mkQ_apply, h0, zero_add]
  rfl

end R_35.Prim

/-- **`RING_000035` is left primitive** (`PROP_000074`), via a twisted regular module. -/
@[dart_ring_property]
theorem P_74_left_R_35 : P_74.left R_35 :=
  PrimitiveFixedVector.P_74_left_of_fixed (R_35.Prim.ρ : R_35 →+* Module.End ℚ R_35.Prim.V)
    R_35.Prim.v0 R_35.Prim.v0_ne_zero fun r hr => by
      obtain ⟨k, rfl⟩ := R_35.Prim.enum_surjective r
      exact ⟨R_35.Norm.wd (R_35.Prim.M k), R_35.Norm.wd (R_35.Prim.X k), R_35.Prim.ρ_e k hr⟩

end DartLean
