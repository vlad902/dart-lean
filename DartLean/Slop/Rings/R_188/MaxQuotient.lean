module

public import DartLean.Slop.Rings.R_188.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable

@[expose] public section

namespace DartLean

/-! # A countable quotient of `ℚG` with infinitely many orthogonal full idempotents

This is the algebraic core of the "minimal subshift" argument that
`RING_000188` is not a max ring, with the topology removed.

Fix a label `λ₀` and the point `x₀ : ℕ → Prop`, `x₀ N` = "the lowest set bit of `N` is even".
`ℚG` acts on `V = ℕ →₀ ℚ` by
`(a, h) · δₙ = ± δ_{h n}`, the sign being `∏ᵢ s(x₀(i ⊕ h n))^{a(i, λ₀)}` with `s(true) = 1`,
`s(false) = -1` (`R_188.M.psi`, `R_188.M.rho`).  So `a_{iλ₀}` acts diagonally with the sign of
`x₀(i ⊕ n)`, the other generators of `A` act trivially, and `H` permutes the basis by `⊕`.

* The image `T` of `ℚG` is countable: `ρ` factors through finitely supported functions on the
  countable set `(ℕ →₀ ℤ/2) × H` (`R_188.M.countable_range_rho`).
* `E_k = ∏_{j<k} ½(1 + a_{4^j λ₀}) · ½(1 - a_{4^k λ₀})` acts diagonally with symbol
  `[P_k n]`, `P_k n := (∀ j < k, x₀(4^j ⊕ n)) ∧ ¬ x₀(4^k ⊕ n)`; these are orthogonal.
* Every `n` has some `m < 2^(2k+2)` with `P_k (n ⊕ m)` (make bits `2k`, `2k+1` of `n ⊕ m` the
  only low bits).  Hence `∏_{m < 2^(2k+2)} (1 - τ_m E_k τ_m)` acts as `0` (`τ_m = xorPerm m`).

So `T` is a countable ring with infinitely many orthogonal idempotents that are full in the
sense of `MaxRingIND.not_P_148_left_of_orthogonalIdempotents_of_listFull`.
-/

namespace R_188.M

open R_188 R_188

universe u

/-! ## The point `x₀` -/

/-- `x0 N`: the lowest set bit of `N` exists and is in an even position. -/
def x0 (N : ℕ) : Prop := ∃ i, N.testBit i = true ∧ Even i ∧ ∀ j < i, N.testBit j = false

theorem x0_iff {N i : ℕ} (hi : N.testBit i = true) (hlow : ∀ j < i, N.testBit j = false) :
    x0 N ↔ Even i := by
  constructor
  · rintro ⟨i', hi', he, hlow'⟩
    have : i' = i := by
      rcases lt_trichotomy i' i with h | h | h
      · rw [hlow i' h] at hi'; cases hi'
      · exact h
      · rw [hlow' i h] at hi; cases hi
    rwa [← this]
  · intro he; exact ⟨i, hi, he, hlow⟩

/-- The pattern `P k`. -/
def P (k n : ℕ) : Prop := (∀ j < k, x0 (4 ^ j ^^^ n)) ∧ ¬ x0 (4 ^ k ^^^ n)

theorem P_of_testBit {k N : ℕ} (hN : ∀ i < 2 * k + 2, N.testBit i = decide (i = 2 * k ∨ i = 2 * k + 1)) :
    P k N := by
  have h4 : ∀ j, (4 : ℕ) ^ j = 2 ^ (2 * j) := fun j => by rw [pow_mul]; norm_num
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [x0_iff (i := 2 * j)]
    · exact even_two_mul j
    · rw [Nat.testBit_xor, h4, Nat.testBit_two_pow, hN _ (by omega), decide_eq_true rfl,
        decide_eq_false (by omega)]
      rfl
    · intro j' hj'
      rw [Nat.testBit_xor, h4, Nat.testBit_two_pow, hN _ (by omega), decide_eq_false (by omega),
        decide_eq_false (by omega)]
      rfl
  · rw [x0_iff (i := 2 * k + 1)]
    · rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k
    · rw [Nat.testBit_xor, h4, Nat.testBit_two_pow, hN _ (by omega), decide_eq_false (by omega),
        decide_eq_true (Or.inr rfl)]
      rfl
    · intro j' hj'
      rw [Nat.testBit_xor, h4, Nat.testBit_two_pow, hN _ (by omega)]
      by_cases h : j' = 2 * k
      · subst h
        rw [decide_eq_true rfl, decide_eq_true (Or.inl rfl)]
        rfl
      · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
        rfl

/-- **Uniform recurrence of the pattern `P k`.** -/
theorem exists_P (k n : ℕ) : ∃ m < 2 ^ (2 * k + 2), P k (n ^^^ m) := by
  refine ⟨(n % 2 ^ (2 * k + 2)) ^^^ 2 ^ (2 * k) ^^^ 2 ^ (2 * k + 1), ?_, P_of_testBit ?_⟩
  · refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) ?_) ?_
    · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · intro i hi
    simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow, hi,
      decide_true, Bool.true_and]
    cases n.testBit i <;> by_cases h1 : 2 * k = i <;> by_cases h2 : 2 * k + 1 = i <;>
      simp [h1, h2] <;> omega

/-! ## The representation -/

/-- The sign `ℤ/2 → ℚ`. -/
noncomputable def sg (z : ZMod 2) : ℚ := if z = 0 then 1 else -1

theorem sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  fin_cases a <;> fin_cases b <;> norm_num [sg] <;> rfl

@[simp] theorem sg_zero : sg 0 = 1 := by simp [sg]

open Classical in
/-- `χ_N : ℕ →₀ ℤ/2 → ℤ/2`, `b ↦ ∑_{¬ x₀(i ⊕ N)} b i`. -/
noncomputable def chi0 (N : ℕ) : (ℕ →₀ ZMod 2) →+ ZMod 2 :=
  Finsupp.liftAddHom fun i => if x0 (i ^^^ N) then 0 else AddMonoidHom.id _

open Classical in
theorem chi0_single (N i : ℕ) (c : ZMod 2) :
    chi0 N (Finsupp.single i c) = if x0 (i ^^^ N) then 0 else c := by
  rw [chi0, Finsupp.liftAddHom_apply_single]
  split_ifs <;> rfl

theorem chi0_mapDomain (h : R_188.H) (N : ℕ) (b : ℕ →₀ ZMod 2) :
    chi0 N (Finsupp.mapDomain (h : Equiv.Perm ℕ) b) = chi0 ((h : Equiv.Perm ℕ) N) b := by
  classical
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single i c =>
    rw [Finsupp.mapDomain_single, chi0_single, chi0_single, H_apply h i, H_apply h N,
      Nat.xor_assoc, Nat.xor_comm (((h : Equiv.Perm ℕ)) 0) N]

variable (prm : R_188.Param.{u})

/-- The fixed label `λ₀`. -/
noncomputable def l0 : R_188.Lam prm := Classical.arbitrary _

/-- Restriction of `a ∈ A` to the `λ₀`-coordinates. -/
noncomputable def restr : R_188.A prm →+ (ℕ →₀ ZMod 2) :=
  Finsupp.comapDomain.addMonoidHom (f := fun i : ℕ => (i, l0 prm))
    (fun _ _ h => (Prod.mk.inj h).1)

theorem restr_apply (a : R_188.A prm) (i : ℕ) : restr prm a i = a (i, l0 prm) := rfl

theorem restr_phi (h : R_188.H) (a : Multiplicative (R_188.A prm)) :
    restr prm (R_188.phi prm h a).toAdd =
      Finsupp.mapDomain (h : Equiv.Perm ℕ) (restr prm a.toAdd) := by
  ext i
  rw [restr_apply, phi_toAdd_apply]
  conv_rhs => rw [← H_apply_apply h i]
  rw [Finsupp.mapDomain_apply_of_injective (h : Equiv.Perm ℕ).injective, restr_apply]

/-- The space `V = ℕ →₀ ℚ`. -/
abbrev V : Type := ℕ →₀ ℚ

/-- `Ψ (b, h) : δₙ ↦ s(χ_{h n} b) δ_{h n}`. -/
noncomputable def Psi (b : ℕ →₀ ZMod 2) (h : R_188.H) : Module.End ℚ V :=
  Finsupp.linearCombination ℚ fun n =>
    Finsupp.single ((h : Equiv.Perm ℕ) n) (sg (chi0 ((h : Equiv.Perm ℕ) n) b))

theorem Psi_single (b : ℕ →₀ ZMod 2) (h : R_188.H) (n : ℕ) (c : ℚ) :
    Psi b h (Finsupp.single n c) =
      Finsupp.single ((h : Equiv.Perm ℕ) n) (c * sg (chi0 ((h : Equiv.Perm ℕ) n) b)) := by
  rw [Psi, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- The representation of `G`. -/
noncomputable def psi : R_188.G prm →* Module.End ℚ V where
  toFun g := Psi (restr prm g.left.toAdd) g.right
  map_one' := by
    refine Finsupp.lhom_ext fun n c => ?_
    rw [Psi_single]
    simp
  map_mul' g₁ g₂ := by
    refine Finsupp.lhom_ext fun n c => ?_
    rw [mul_apply_eq_comp, Psi_single, Psi_single, Psi_single, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, toAdd_mul, map_add, restr_phi, map_add, chi0_mapDomain,
      H_mul_apply, H_apply_apply, sg_add]
    congr 1
    ring

theorem psi_apply (g : R_188.G prm) : psi prm g = Psi (restr prm g.left.toAdd) g.right := rfl

/-- The representation `ρ : ℚG → End_ℚ V`. -/
noncomputable def rho : MonoidAlgebra ℚ (R_188.G prm) →+* Module.End ℚ V :=
  (MonoidAlgebra.lift ℚ (Module.End ℚ V) (R_188.G prm) (psi prm)).toRingHom

theorem rho_single (g : R_188.G prm) (c : ℚ) :
    rho prm (MonoidAlgebra.single g c) = c • psi prm g :=
  MonoidAlgebra.lift_single _ _ _

/-- **The image of `ρ` is countable.** -/
theorem countable_range_rho : (Set.range (rho prm)).Countable := by
  classical
  let key : R_188.G prm → (ℕ →₀ ZMod 2) × R_188.H := fun g => (restr prm g.left.toAdd, g.right)
  let F : ((ℕ →₀ ZMod 2) × R_188.H →₀ ℚ) → Module.End ℚ V :=
    fun f => f.sum fun k c => c • Psi k.1 k.2
  have hsub : Set.range (rho prm) ⊆ Set.range F := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Finsupp.mapDomain key x.coeff, ?_⟩
    simp only [F]
    rw [Finsupp.sum_mapDomain_index (h := fun (k : (ℕ →₀ ZMod 2) × R_188.H) (c : ℚ) => c • Psi k.1 k.2) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]
    change _ = MonoidAlgebra.lift ℚ (Module.End ℚ V) (R_188.G prm) (psi prm) x
    rw [MonoidAlgebra.lift_apply]
    rfl
  exact (Set.countable_range F).mono hsub

/-! ## Diagonal operators -/

/-- `X` acts diagonally with symbol `d`. -/
def IsDiag (X : Module.End ℚ V) (d : ℕ → ℚ) : Prop :=
  ∀ n, X (Finsupp.single n 1) = Finsupp.single n (d n)

theorem IsDiag.apply {X : Module.End ℚ V} {d : ℕ → ℚ} (hX : IsDiag X d) (n : ℕ) (c : ℚ) :
    X (Finsupp.single n c) = Finsupp.single n (c * d n) := by
  rw [show Finsupp.single n c = c • Finsupp.single n (1 : ℚ) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one],
    map_smul, hX n, Finsupp.smul_single, smul_eq_mul]

theorem IsDiag.ext {X Y : Module.End ℚ V} {d : ℕ → ℚ} (hX : IsDiag X d) (hY : IsDiag Y d) :
    X = Y :=
  Finsupp.lhom_ext fun n c => by rw [hX.apply, hY.apply]

theorem isDiag_one : IsDiag 1 1 := fun n => by simp

theorem isDiag_zero : IsDiag 0 0 := fun n => by simp

theorem IsDiag.mul {X Y : Module.End ℚ V} {d d' : ℕ → ℚ} (hX : IsDiag X d) (hY : IsDiag Y d') :
    IsDiag (X * Y) (d * d') := fun n => by
  rw [mul_apply_eq_comp, hY n, hX.apply, Pi.mul_apply, mul_comm]

theorem IsDiag.add {X Y : Module.End ℚ V} {d d' : ℕ → ℚ} (hX : IsDiag X d) (hY : IsDiag Y d') :
    IsDiag (X + Y) (d + d') := fun n => by
  rw [LinearMap.add_apply, hX n, hY n, Pi.add_apply, Finsupp.single_add]

theorem IsDiag.sub {X Y : Module.End ℚ V} {d d' : ℕ → ℚ} (hX : IsDiag X d) (hY : IsDiag Y d') :
    IsDiag (X - Y) (d - d') := fun n => by
  rw [LinearMap.sub_apply, hX n, hY n, Pi.sub_apply, Finsupp.single_sub]

theorem IsDiag.smul {X : Module.End ℚ V} {d : ℕ → ℚ} (hX : IsDiag X d) (c : ℚ) :
    IsDiag (c • X) (c • d) := fun n => by
  rw [LinearMap.smul_apply, hX n, Finsupp.smul_single, Pi.smul_apply]

theorem isDiag_list_prod {α : Type*} (l : List α) (X : α → Module.End ℚ V) (d : α → ℕ → ℚ)
    (h : ∀ a ∈ l, IsDiag (X a) (d a)) :
    IsDiag (l.map X).prod (fun n => (l.map fun a => d a n).prod) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact isDiag_one
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h a (by simp)).mul (ih fun b hb => h b (by simp [hb]))

/-- `τ_m = xorPerm m ∈ G`. -/
noncomputable def tau (m : ℕ) : R_188.G prm := SemidirectProduct.inr (hx m)

theorem psi_tau_single (m n : ℕ) (c : ℚ) :
    psi prm (tau prm m) (Finsupp.single n c) = Finsupp.single (n ^^^ m) c := by
  rw [psi_apply, tau, Psi_single]
  simp

/-- Conjugating a diagonal operator by `τ_m` translates its symbol. -/
theorem IsDiag.conj {X : Module.End ℚ V} {d : ℕ → ℚ} (hX : IsDiag X d) (m : ℕ) :
    IsDiag (psi prm (tau prm m) * X * psi prm (tau prm m)) (fun n => d (n ^^^ m)) := fun n => by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, psi_tau_single, hX.apply, psi_tau_single,
    one_mul, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

open Classical in
/-- `a_{iλ₀}` acts by the sign of `x₀(i ⊕ n)`. -/
theorem isDiag_a (i : ℕ) :
    IsDiag (psi prm (R_188.aG prm i (l0 prm))) (fun n => if x0 (i ^^^ n) then 1 else -1) :=
  fun n => by
    have hr : restr prm (R_188.aG prm i (l0 prm)).left.toAdd = Finsupp.single i 1 := by
      ext j
      rw [restr_apply]
      change Finsupp.single (i, l0 prm) (1 : ZMod 2) (j, l0 prm) = _
      simp only [Finsupp.single_apply, Prod.mk.injEq, and_true]
    rw [psi_apply, hr, Psi_single]
    simp only [R_188.aG, SemidirectProduct.right_inl, OneMemClass.coe_one, Equiv.Perm.one_apply]
    rw [one_mul, chi0_single]
    by_cases hx : x0 (i ^^^ n) <;> simp [hx, sg]

/-! ## The idempotents -/

/-- Indicator symbol. -/
noncomputable def ind (Q : ℕ → Prop) (n : ℕ) : ℚ := by
  classical exact if Q n then 1 else 0

theorem ind_mul (Q Q' : ℕ → Prop) : ind Q * ind Q' = ind fun n => Q n ∧ Q' n := by
  classical
  funext n
  simp only [ind, Pi.mul_apply]
  split_ifs <;> simp_all

/-- `η_i = ½(1 + a_{iλ₀})`. -/
noncomputable def eta (i : ℕ) : MonoidAlgebra ℚ (R_188.G prm) :=
  MonoidAlgebra.single 1 (1 / 2) + MonoidAlgebra.single (R_188.aG prm i (l0 prm)) (1 / 2)

/-- `ε_i = ½(1 - a_{iλ₀})`. -/
noncomputable def eps (i : ℕ) : MonoidAlgebra ℚ (R_188.G prm) :=
  MonoidAlgebra.single 1 (1 / 2) - MonoidAlgebra.single (R_188.aG prm i (l0 prm)) (1 / 2)

theorem isDiag_eta (i : ℕ) : IsDiag (rho prm (eta prm i)) (ind fun n => x0 (i ^^^ n)) := by
  classical
  intro n
  rw [eta, map_add, rho_single, rho_single, map_one, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, (isDiag_a prm i) n, one_apply_eq_self, Finsupp.smul_single,
    Finsupp.smul_single, ← Finsupp.single_add, ind]
  congr 1
  by_cases hx : x0 (i ^^^ n) <;> simp only [hx, ↓reduceIte] <;> norm_num

theorem isDiag_eps (i : ℕ) : IsDiag (rho prm (eps prm i)) (ind fun n => ¬ x0 (i ^^^ n)) := by
  classical
  intro n
  rw [eps, map_sub, rho_single, rho_single, map_one, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, (isDiag_a prm i) n, one_apply_eq_self, Finsupp.smul_single,
    Finsupp.smul_single, ← Finsupp.single_sub, ind]
  congr 1
  by_cases hx : x0 (i ^^^ n) <;> simp only [hx, ↓reduceIte] <;> norm_num

/-- `E_k = ∏_{j<k} η_{4^j} · ε_{4^k}`. -/
noncomputable def E (k : ℕ) : MonoidAlgebra ℚ (R_188.G prm) :=
  ((List.range k).map fun j => eta prm (4 ^ j)).prod * eps prm (4 ^ k)

theorem isDiag_E (k : ℕ) : IsDiag (rho prm (E prm k)) (ind (P k)) := by
  have h1 : IsDiag (rho prm ((List.range k).map fun j => eta prm (4 ^ j)).prod)
      (ind fun n => ∀ j < k, x0 (4 ^ j ^^^ n)) := by
    induction k with
    | zero =>
      rw [List.range_zero, List.map_nil, List.prod_nil, map_one]
      convert isDiag_one using 1
      funext n
      simp [ind]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.prod_append, map_mul, List.map_singleton,
        List.prod_singleton]
      convert ih.mul (isDiag_eta prm (4 ^ k)) using 1
      rw [ind_mul]
      congr 1
      funext n
      apply propext
      constructor
      · intro h; exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
      · rintro ⟨h, h'⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact h j hj
        · exact h'
  rw [E, map_mul]
  convert h1.mul (isDiag_eps prm (4 ^ k)) using 1
  rw [ind_mul]
  rfl

theorem rho_E_mul_E (k : ℕ) : rho prm (E prm k * E prm k) = rho prm (E prm k) := by
  rw [map_mul]
  refine IsDiag.ext ((isDiag_E prm k).mul (isDiag_E prm k)) ?_
  rw [ind_mul]
  convert isDiag_E prm k using 2
  funext n
  simp

theorem rho_E_mul_E_of_ne {k l : ℕ} (hkl : k ≠ l) : rho prm (E prm k * E prm l) = 0 := by
  rw [map_mul]
  refine IsDiag.ext ((isDiag_E prm k).mul (isDiag_E prm l)) ?_
  rw [ind_mul]
  convert isDiag_zero using 1
  funext n
  simp only [ind, Pi.zero_apply]
  split_ifs with hn
  · exfalso
    obtain ⟨⟨hk1, hk2⟩, ⟨hl1, hl2⟩⟩ := hn
    rcases lt_or_gt_of_ne hkl with h | h
    · exact hk2 (hl1 k h)
    · exact hl2 (hk1 l h)
  · rfl

/-- `τ_m` is an involution in `ℚG`. -/
noncomputable def tauA (m : ℕ) : MonoidAlgebra ℚ (R_188.G prm) := MonoidAlgebra.single (tau prm m) 1

theorem rho_tauA (m : ℕ) : rho prm (tauA prm m) = psi prm (tau prm m) := by
  rw [tauA, rho_single, one_smul]

/-- **Fullness of `E_k`**: `∏_{m < 2^(2k+2)} (1 - τ_m E_k τ_m)` acts as `0`. -/
theorem rho_prod_eq_zero (k : ℕ) :
    rho prm (((List.range (2 ^ (2 * k + 2))).map fun m =>
      1 - tauA prm m * E prm k * tauA prm m).prod) = 0 := by
  rw [map_list_prod, List.map_map]
  have hd : ∀ m ∈ List.range (2 ^ (2 * k + 2)),
      IsDiag (((rho prm) ∘ fun m => 1 - tauA prm m * E prm k * tauA prm m) m)
        (fun n => 1 - ind (P k) (n ^^^ m)) := by
    intro m _
    simp only [Function.comp_apply, map_sub, map_one, map_mul, rho_tauA]
    exact isDiag_one.sub ((isDiag_E prm k).conj prm m)
  refine (isDiag_list_prod _ _ _ hd).ext ?_
  convert isDiag_zero using 1
  funext n
  obtain ⟨m, hm, hP⟩ := exists_P k n
  refine List.prod_eq_zero (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, ?_⟩)
  classical
  simp [ind, hP]

end R_188.M

end DartLean
