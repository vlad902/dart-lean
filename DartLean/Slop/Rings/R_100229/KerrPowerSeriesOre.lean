module

public import DartLean.Slop.Rings.R_100229.KerrOreConstruction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

namespace DartLean.R_100229

open DartLean.FreeField DartLean.R_118.Witness

/-! # Kerr's power-series Ore counterexample, part 3: the argument

J. W. Kerr, *The power series ring over an Ore domain need not be Ore*, J. Algebra **75** (1982)
175–177, mirrored to the left.  `R := ⋃ₖ R_k` (`Rinf`) is a left Ore domain
(`z_k = (z_k r⁻¹) r = (z_k s⁻¹) s`), and in `R⟦t⟧` the series `x = Σ x_{i0} tⁱ`,
`y = Σ x_{i1} tⁱ` have no common left multiple `u x = v y` with `u ≠ 0`.

Proof of the latter (Kerr's, with the free-product step replaced by a derivation of the free
field): let `a` be the least index with `u_a ≠ 0 ∨ v_a ≠ 0`, pick `n` with `u_a, v_a ∈ R_n`, and
read off the coefficient of `t^{a+n}`.  Project it into `R_{n+1}` with `Qd` (Kerr's `π`), then
apply the derivation `δ` with `δ(x_{n0}) = Φ` (`derivK`), where `Φ` is a `ℚ`-linear functional
with `Φ(1) = 1` vanishing on `R_{n+1} x_{q j}` (`q < n`): it exists because
`Qd 0 (n+1) : R_{n+1} → ℚ` kills those products and fixes `1` (Kerr's `π₀ ⊗ 1` step).
Evaluating at `1` gives `u_a = 0` (`core`); symmetrically `v_a = 0`.
-/

variable {K : Type} [DivisionRing K] [CharZero K] {ι : FA ℚ →+* K}
variable (hK : IsUniversalFieldOfFractions K ι)

/-! ### The functional `Φ` -/

include hK in
theorem Qd_sum {k j : ℕ} (s : Finset ℕ) (f : ℕ → K) (hf : ∀ i ∈ s, f i ∈ Rk ι (k + j)) :
    Qd ι k j (∑ i ∈ s, f i) = ∑ i ∈ s, Qd ι k j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Qd_of_mem hK (j := j) (Rk ι k).zero_mem
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Qd_add hK (hf i (Finset.mem_insert_self i s))
        (Subalgebra.sum_mem _ fun l hl => hf l (Finset.mem_insert_of_mem hl)),
      ih fun l hl => hf l (Finset.mem_insert_of_mem hl)]

include hK in
theorem exists_Phi (n : ℕ) : ∃ Φ : Module.End ℚ K, Φ 1 = 1 ∧
    ∀ b ∈ Rk ι (n + 1), ∀ q < n, ∀ jj, (jj = 0 ∨ jj = 1) → Φ (b * gen ι q jj) = 0 := by
  let W : Submodule ℚ K := Submodule.span ℚ
    {w | ∃ b ∈ Rk ι (n + 1), ∃ q < n, ∃ jj, (jj = 0 ∨ jj = 1) ∧ w = b * gen ι q jj}
  have hRk : ∀ {a : K}, a ∈ Rk ι (n + 1) → a ∈ Rk ι (0 + (n + 1)) := by
    intro a ha; rwa [zero_add]
  have hW : ∀ w ∈ W, w ∈ Rk ι (n + 1) ∧ Qd ι 0 (n + 1) w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, hb, q, hq, jj, hjj, rfl⟩ := hw
      exact ⟨(Rk ι (n + 1)).mul_mem hb (gen_mem_of_lt ι (by omega) hjj),
        Qd_kill hK (Nat.zero_le q) (by omega) hjj (hRk hb)⟩
    | zero => exact ⟨(Rk ι _).zero_mem, Qd_of_mem hK (Rk ι 0).zero_mem⟩
    | add a b _ _ ha hb =>
      exact ⟨(Rk ι _).add_mem ha.1 hb.1, by
        rw [Qd_add hK (hRk ha.1) (hRk hb.1), ha.2, hb.2, add_zero]⟩
    | smul c a _ ha =>
      have hc : c • a = a * algebraMap ℚ K c := by
        rw [Algebra.smul_def, Algebra.commutes]
      refine ⟨(Rk ι _).smul_mem ha.1 c, ?_⟩
      rw [hc, Qd_mul_right hK (hRk ha.1) (algebraMap_mem_Rk ι 0 c), ha.2, zero_mul]
  have h1 : (1 : K) ∉ W := by
    intro h
    have := (hW 1 h).2
    rw [Qd_of_mem hK (Rk ι 0).one_mem] at this
    exact one_ne_zero this
  obtain ⟨f, hf1, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  refine ⟨(f 1)⁻¹ • f.smulRight (1 : K), ?_, ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smulRight_apply, smul_smul, inv_mul_cancel₀ hf1, one_smul]
  · intro b hb q hq jj hjj
    have hmem : b * gen ι q jj ∈ W := Submodule.subset_span ⟨b, hb, q, hq, jj, hjj, rfl⟩
    have : f (b * gen ι q jj) = 0 := by
      have := Submodule.mem_map_of_mem (f := f) hmem
      rw [hfW] at this
      exact (Submodule.mem_bot ℚ).1 this
    simp [this]

/-! ### The derivation kills `R_n` and maps `R_{n+1}` into the `R_{n+1}`-span of `Φ` -/

section Deriv

variable (n j : ℕ) (Φ : Module.End ℚ K)

/-- Where `δ` vanishes: a subalgebra (not needed to be a division subring). -/
def derivKer : Subalgebra ℚ K where
  carrier := {a | derivK hK (n, j) Φ a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [derivK_mul, ha, hb, mul_zero, zero_mul, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [derivK_add, ha, hb, add_zero]
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq]
    rw [eq_ratCast]
    exact derivK_ratCast hK (n, j) Φ c

theorem derivK_x_ne {p : ℕ × ℕ} (hp : p ≠ (n, j)) : derivK hK (n, j) Φ (ι (x ℚ p)) = 0 :=
  derivK_x_of_ne hK Φ hp

theorem derivK_kill : ∀ {m : ℕ}, m ≤ n → ∀ {a : K}, a ∈ Rk ι m → derivK hK (n, j) Φ a = 0
  | 0, _, a, ha => by
    obtain ⟨c, rfl⟩ := ha
    exact (derivKer hK n j Φ).algebraMap_mem c
  | m + 1, hm, a, ha => by
    have hle : Rk ι (m + 1) ≤ derivKer hK n j Φ := by
      rw [Rk_succ, Algebra.adjoin_le_iff]
      rintro b (hb | (hb | ⟨r, hr, hr0, rfl⟩))
      · exact derivK_kill (m := m) (by omega) hb
      · rcases hb with rfl | rfl
        · exact derivK_x_ne hK n j Φ (p := (m, 0)) (by intro h; simp at h; omega)
        · exact derivK_x_ne hK n j Φ (p := (m, 1)) (by intro h; simp at h; omega)
      · change derivK hK (n, j) Φ (gen ι m 2 * r⁻¹) = 0
        rw [derivK_mul, derivK_inv hK _ Φ hr0, derivK_kill (m := m) (by omega) hr, gen,
          derivK_x_ne hK n j Φ (p := (m, 2)) (by intro h; simp at h; omega)]
        simp
    exact hle ha

/-- The additive span of `{L_a Φ L_b : a, b ∈ R_{n+1}}`. -/
def NSpan : AddSubgroup (Module.End ℚ K) :=
  AddSubgroup.closure {F | ∃ a ∈ Rk ι (n + 1), ∃ b ∈ Rk ι (n + 1), F = lmulK a * Φ * lmulK b}

theorem NSpan_mul_left {a : K} (ha : a ∈ Rk ι (n + 1)) {F : Module.End ℚ K}
    (hF : F ∈ NSpan (ι := ι) n Φ) : lmulK a * F ∈ NSpan (ι := ι) n Φ := by
  induction hF using AddSubgroup.closure_induction with
  | mem F hF =>
    obtain ⟨a', ha', b, hb, rfl⟩ := hF
    refine AddSubgroup.subset_closure ⟨a * a', (Rk ι _).mul_mem ha ha', b, hb, ?_⟩
    rw [map_mul, mul_assoc, mul_assoc, mul_assoc]
  | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
  | add F G _ _ hF hG => rw [mul_add]; exact AddSubgroup.add_mem _ hF hG
  | neg F _ hF => rw [mul_neg (α := Module.End ℚ K)]; exact AddSubgroup.neg_mem _ hF

theorem NSpan_mul_right {b : K} (hb : b ∈ Rk ι (n + 1)) {F : Module.End ℚ K}
    (hF : F ∈ NSpan (ι := ι) n Φ) : F * lmulK b ∈ NSpan (ι := ι) n Φ := by
  induction hF using AddSubgroup.closure_induction with
  | mem F hF =>
    obtain ⟨a, ha, b', hb', rfl⟩ := hF
    refine AddSubgroup.subset_closure ⟨a, ha, b' * b, (Rk ι _).mul_mem hb' hb, ?_⟩
    rw [map_mul, mul_assoc]
  | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
  | add F G _ _ hF hG => rw [add_mul]; exact AddSubgroup.add_mem _ hF hG
  | neg F _ hF => rw [neg_mul (α := Module.End ℚ K)]; exact AddSubgroup.neg_mem _ hF

/-- `δ(R_{n+1}) ⊆ NSpan`. -/
def derivGood : Subalgebra ℚ K where
  carrier := {a | a ∈ Rk ι (n + 1) ∧ derivK hK (n, j) Φ a ∈ NSpan (ι := ι) n Φ}
  mul_mem' {a b} ha hb := by
    refine ⟨(Rk ι _).mul_mem ha.1 hb.1, ?_⟩
    rw [derivK_mul]
    exact AddSubgroup.add_mem _ (NSpan_mul_left n Φ ha.1 hb.2) (NSpan_mul_right n Φ hb.1 ha.2)
  add_mem' {a b} ha hb := by
    refine ⟨(Rk ι _).add_mem ha.1 hb.1, ?_⟩
    rw [derivK_add]
    exact AddSubgroup.add_mem _ ha.2 hb.2
  algebraMap_mem' c := by
    refine ⟨(Rk ι _).algebraMap_mem c, ?_⟩
    rw [(derivKer hK n j Φ).algebraMap_mem c]
    exact AddSubgroup.zero_mem _

theorem derivK_mem_NSpan (hj : j = 0 ∨ j = 1) {a : K} (ha : a ∈ Rk ι (n + 1)) :
    derivK hK (n, j) Φ a ∈ NSpan (ι := ι) n Φ := by
  have hle : Rk ι (n + 1) ≤ derivGood hK n j Φ := by
    rw [Rk_succ, Algebra.adjoin_le_iff]
    rintro b (hb | hb)
    · refine ⟨Rk_le_succ ι n hb, ?_⟩
      rw [derivK_kill hK n j Φ le_rfl hb]
      exact AddSubgroup.zero_mem _
    · refine ⟨Gens_subset ι n hb, ?_⟩
      rcases hb with (rfl | rfl) | ⟨r, hr, hr0, rfl⟩
      · by_cases h0 : j = 0
        · subst h0
          rw [gen, derivK_x_self]
          exact AddSubgroup.subset_closure
            ⟨1, (Rk ι _).one_mem, 1, (Rk ι _).one_mem, by rw [map_one, mul_one, one_mul]⟩
        · rw [gen, derivK_x_ne hK n j Φ (by intro h; simp at h; omega)]
          exact AddSubgroup.zero_mem _
      · by_cases h1 : j = 1
        · subst h1
          rw [gen, derivK_x_self]
          exact AddSubgroup.subset_closure
            ⟨1, (Rk ι _).one_mem, 1, (Rk ι _).one_mem, by rw [map_one, mul_one, one_mul]⟩
        · rw [gen, derivK_x_ne hK n j Φ (by intro h; simp at h; omega)]
          exact AddSubgroup.zero_mem _
      · rw [derivK_mul, derivK_inv hK _ Φ hr0, derivK_kill hK n j Φ le_rfl hr, gen,
          derivK_x_ne hK n j Φ (p := (n, 2)) (by intro h; simp at h; omega)]
        simp only [mul_zero, zero_mul, neg_zero, add_zero]
        exact AddSubgroup.zero_mem _
  exact (hle ha).2

theorem NSpan_apply_gen (hΦ : ∀ b ∈ Rk ι (n + 1), ∀ q < n, ∀ jj, (jj = 0 ∨ jj = 1) →
    Φ (b * gen ι q jj) = 0) {F : Module.End ℚ K} (hF : F ∈ NSpan (ι := ι) n Φ) {q jj : ℕ}
    (hq : q < n) (hjj : jj = 0 ∨ jj = 1) : F (gen ι q jj) = 0 := by
  induction hF using AddSubgroup.closure_induction with
  | mem F hF =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hF
    simp [hΦ b hb q hq jj hjj]
  | zero => rfl
  | add F G _ _ hF hG => rw [LinearMap.add_apply, hF, hG, add_zero]
  | neg F _ hF => rw [LinearMap.neg_apply, hF, neg_zero]

end Deriv

/-! ### Kerr's core computation -/

include hK in
/-- If `c x_{nj} + Σ_{q<n} U_q x_{qj} = c' x_{nj'} + Σ_{q<n} V_q x_{qj'}` with `c, c' ∈ R_n`,
`U_q, V_q ∈ R_{n+1}` and `{j, j'} = {0, 1}`, then `c = 0`. -/
theorem core {n j j' : ℕ} (hj : j = 0 ∨ j = 1) (hj' : j' = 0 ∨ j' = 1) (hjj : j ≠ j')
    {c c' : K} (hc : c ∈ Rk ι n) (hc' : c' ∈ Rk ι n) (U V : ℕ → K)
    (hU : ∀ q < n, U q ∈ Rk ι (n + 1)) (hV : ∀ q < n, V q ∈ Rk ι (n + 1))
    (heq : c * gen ι n j + ∑ q ∈ Finset.range n, U q * gen ι q j =
      c' * gen ι n j' + ∑ q ∈ Finset.range n, V q * gen ι q j') : c = 0 := by
  obtain ⟨Φ, hΦ1, hΦ⟩ := exists_Phi hK n
  let δ : K →+ Module.End ℚ K :=
    AddMonoidHom.mk' (derivK hK (n, j) Φ) (derivK_add hK (n, j) Φ)
  have hδ : ∀ a, δ a = derivK hK (n, j) Φ a := fun _ => rfl
  have hgen : ∀ q < n, ∀ jj, derivK hK (n, j) Φ (gen ι q jj) = 0 := by
    intro q hq jj
    exact derivK_x_ne hK n j Φ (p := (q, jj)) (by intro h; simp at h; omega)
  have hterm : ∀ (W : ℕ → K) (jj : ℕ), (jj = 0 ∨ jj = 1) → (∀ q < n, W q ∈ Rk ι (n + 1)) →
      (δ (∑ q ∈ Finset.range n, W q * gen ι q jj)) 1 = 0 := by
    intro W jj hjj hW
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq : q < n := Finset.mem_range.1 hq
    rw [hδ, derivK_mul, hgen q hq, mul_zero, zero_add, mul_apply_eq_comp]
    rw [show (lmulK (gen ι q jj) : Module.End ℚ K) 1 = gen ι q jj by simp]
    exact NSpan_apply_gen n Φ hΦ (derivK_mem_NSpan hK n j Φ hj (hW q hq)) hq hjj
  have h := congrArg (fun a => (δ a) 1) heq
  simp only [map_add, LinearMap.add_apply] at h
  have e1 : derivK hK (n, j) Φ (gen ι n j) = Φ := by rw [gen, derivK_x_self]
  have e2 : derivK hK (n, j) Φ (gen ι n j') = 0 :=
    derivK_x_ne hK n j Φ (p := (n, j')) (by intro h; simp at h; omega)
  rw [hterm U j hj hU, hterm V j' hj' hV, add_zero, add_zero, hδ, hδ, derivK_mul, derivK_mul,
    derivK_kill hK n j Φ le_rfl hc, derivK_kill hK n j Φ le_rfl hc', e1, e2] at h
  simpa [hΦ1] using h

end DartLean.R_100229
