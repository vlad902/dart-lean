module

public import DartLean.Slop.FreeAlgebra.FreeAlgebraSamuelPrimitive
public import DartLean.Slop.Rings.R_120.Def

@[expose] public section

namespace DartLean

/-! # `RING_000120` (Cohn's right fir `ℚ[M]`) is left and right primitive

`M = ⟨y, xᵢ (i ∈ ℤ) | y xᵢ = x_{i-1}⟩` has the normal words `x_{i₁} ⋯ x_{i_k} yᵐ`.  Both modules
live on `V = ℚ^{(ℕ)}` with basis `e₀, e₁, …`.

**Left module** (`P_74_left_R_120`).  `y` acts as Samuel's backward shift `f` (`e₀ ↦ 0`,
`eₙ₊₁ ↦ eₙ`) and `xᵢ` as `eₐ ↦ e_{(a+1)² + i}` (`0` if the index is negative), so `f xᵢ = x_{i-1}`
and `x₀` is Samuel's `g`.
* *Simple*: `f^M` sends a vector with top index `M` to a multiple of `e₀`, `x₀ᵏ e₀` climbs above
  any `n`, and `f` walks back down to `eₙ`.
* *Faithful*: once `n` is large compared with the indices and `y`-exponents of a finite set of
  normal words, the word `⟨[i₁, …, i_k], m⟩` sends `eₙ` to `e_{G}` with
  `G = Φ_{i₁}(⋯Φ_{i_k}(n - m))`, `Φᵢ(a) = (a+1)² + i` (`Gl`), and distinct words give distinct
  `G` (`Gl_inj`): two values `(A+1)² + i = (A'+1)² + i'` with `A, A'` large force `A = A'`, since
  consecutive squares of large numbers are further apart than the bounded indices.

**Right module** (`P_74_right_R_120`), as an anti-representation.  `y` acts as the forward shift
`z` (`eₙ ↦ eₙ₊₁`) and `xᵢ` as `eₙ ↦ t(n - i)`, where `t(k) = e_{(k-1)²}` for `k ≥ 1` and `0`
otherwise, so `xᵢ z = x_{i-1}` (the relation read in the opposite ring).
* *Simple*: `x_{M-1}` sends a vector with top index `M` to a multiple of `e₀` and `zⁿ e₀ = eₙ`.
* *Faithful*: the word `⟨l, m⟩` acts as `zᵐ x_{l_k} ⋯ x_{l_1}` and sends a far `eₙ` to
  `e_{P + m}`, `P = (⋯((n - l₁ - 1)² - l₂ - 1)² ⋯ - l_k - 1)²` (`Pr` on the reversed list), and
  distinct words give distinct values (`Pr_inj`, the same gap argument with additive offsets). -/

namespace R_120

open MonoidAlgebra SamuelPrimitive

/-! ### Combinatorics of the left module -/

/-- The index map of the left module: `Gl [i₁, …, i_k] a = Φ_{i₁}(⋯ Φ_{i_k}(a))`. -/
def Gl : List ℤ → ℤ → ℤ
  | [], a => a
  | i :: l, a => (Gl l a + 1) ^ 2 + i

theorem le_Gl (C : ℤ) (hC : 0 ≤ C) :
    ∀ (l : List ℤ) (a : ℤ), C ≤ a → (∀ i ∈ l, |i| ≤ C) → a ≤ Gl l a
  | [], _, _, _ => le_rfl
  | i :: l, a, ha, hl => by
    have ih := le_Gl C hC l a ha (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    have hi := hl i List.mem_cons_self
    rw [abs_le] at hi
    simp only [Gl]
    nlinarith

theorem Gl_inj (C : ℤ) (hC : 0 ≤ C) (n : ℤ) (hn : 3 * C + 3 ≤ n) :
    ∀ (l l' : List ℤ) (m m' : ℤ), 0 ≤ m → m ≤ C → 0 ≤ m' → m' ≤ C →
      (∀ i ∈ l, |i| ≤ C) → (∀ i ∈ l', |i| ≤ C) →
      Gl l (n - m) = Gl l' (n - m') → l = l' ∧ m = m'
  | [], [], m, m', _, _, _, _, _, _, h => ⟨rfl, by simp only [Gl] at h; omega⟩
  | [], i' :: l', m, m', h0, hm, h0', hm', _, hl', h => by
      exfalso
      have hA := le_Gl C hC l' (n - m') (by omega)
        (fun j hj => hl' j (List.mem_cons_of_mem _ hj))
      have hi := hl' i' List.mem_cons_self
      rw [abs_le] at hi
      simp only [Gl] at h
      nlinarith
  | i :: l, [], m, m', h0, hm, h0', hm', hl, _, h => by
      exfalso
      have hA := le_Gl C hC l (n - m) (by omega)
        (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      have hi := hl i List.mem_cons_self
      rw [abs_le] at hi
      simp only [Gl] at h
      nlinarith
  | i :: l, i' :: l', m, m', h0, hm, h0', hm', hl, hl', h => by
      have hl₀ : ∀ j ∈ l, |j| ≤ C := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hl₀' : ∀ j ∈ l', |j| ≤ C := fun j hj => hl' j (List.mem_cons_of_mem _ hj)
      have hA := le_Gl C hC l (n - m) (by omega) hl₀
      have hA' := le_Gl C hC l' (n - m') (by omega) hl₀'
      have hi := hl i List.mem_cons_self
      have hi' := hl' i' List.mem_cons_self
      rw [abs_le] at hi hi'
      simp only [Gl] at h
      set A := Gl l (n - m) with hAdef
      set A' := Gl l' (n - m') with hA'def
      have hAA : A = A' := by
        rcases lt_trichotomy A A' with hlt | heq | hgt
        · exfalso
          have : 0 ≤ (A' - A - 1) * (A' + A + 3) := mul_nonneg (by omega) (by omega)
          nlinarith
        · exact heq
        · exfalso
          have : 0 ≤ (A - A' - 1) * (A + A' + 3) := mul_nonneg (by omega) (by omega)
          nlinarith
      have hii : i = i' := by rw [hAA] at h; omega
      obtain ⟨rfl, rfl⟩ := Gl_inj C hC n hn l l' m m' h0 hm h0' hm' hl₀ hl₀' hAA
      exact ⟨by rw [hii], rfl⟩

/-! ### The left module -/

/-- `e_a ↦ e_{(a+1)² + i}`, or `0` if that index is negative. -/
noncomputable def xv (i : ℤ) (a : ℕ) : V ℚ :=
  if 0 ≤ ((a : ℤ) + 1) ^ 2 + i then Finsupp.single (((a : ℤ) + 1) ^ 2 + i).toNat 1 else 0

/-- The operator of `xᵢ` on the left module. -/
noncomputable def Xop (i : ℤ) : Module.End ℚ (V ℚ) := Finsupp.linearCombination ℚ (xv i)

theorem Xop_single (i : ℤ) (a : ℕ) (c : ℚ) : Xop i (Finsupp.single a c) = c • xv i a :=
  Finsupp.linearCombination_single ℚ c a

theorem fOp_single_zero (c : ℚ) : fOp ℚ (Finsupp.single 0 c) = 0 := by
  ext j
  rw [fOp_apply, Finsupp.single_apply, ite_eq_right (by omega)]
  rfl

theorem fOp_xv (i : ℤ) (a : ℕ) : fOp ℚ (xv i a) = xv (i - 1) a := by
  unfold xv
  have hk' : ((a : ℤ) + 1) ^ 2 + (i - 1) = (((a : ℤ) + 1) ^ 2 + i) - 1 := by ring
  rw [hk']
  generalize ((a : ℤ) + 1) ^ 2 + i = k
  by_cases h1 : 1 ≤ k
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), fOp_single ℚ (by omega)]
    congr 1
    omega
  · by_cases h0 : 0 ≤ k
    · have hk0 : k.toNat = 0 := by omega
      rw [ite_eq_left h0, ite_eq_right (by omega), hk0, fOp_single_zero]
    · rw [ite_eq_right h0, ite_eq_right (by omega), map_zero]

theorem fOp_mul_Xop (i : ℤ) : fOp ℚ * Xop i = Xop (i - 1) := by
  apply Finsupp.lhom_ext
  intro a c
  rw [mul_apply_eq_comp, Xop_single, Xop_single, map_smul, fOp_xv]

theorem fOp_pow_mul_Xop (n : ℕ) (i : ℤ) : fOp ℚ ^ n * Xop i = Xop (i - n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, fOp_mul_Xop]
    congr 1
    push_cast
    ring

/-- The operator of a normal word `x_{l₁} ⋯ x_{l_k} yᵐ`. -/
noncomputable def ρw (p : M_120) : Module.End ℚ (V ℚ) := (p.xs.map Xop).prod * fOp ℚ ^ p.ys

/-- The representation of `M` on the left module. -/
noncomputable def ρ : M_120 →* Module.End ℚ (V ℚ) where
  toFun := ρw
  map_one' := by simp [ρw, M_120.one_def]
  map_mul' := by
    rintro ⟨l, n⟩ ⟨l', m⟩
    cases l' with
    | nil => simp [ρw, pow_add, mul_assoc]
    | cons j t =>
      simp only [M_120.mul_cons, ρw, List.map_append, List.map_cons, List.prod_append,
        List.prod_cons]
      rw [← fOp_pow_mul_Xop]
      simp only [mul_assoc]

/-- The left representation of `R_120`. -/
noncomputable def rep : MonoidAlgebra ℚ M_120 →ₐ[ℚ] Module.End ℚ (V ℚ) :=
  MonoidAlgebra.lift ℚ (Module.End ℚ (V ℚ)) M_120 ρ

theorem prod_Xop_single (C : ℤ) (hC : 0 ≤ C) :
    ∀ (l : List ℤ) (a : ℤ), C ≤ a → (∀ i ∈ l, |i| ≤ C) → ∀ c : ℚ,
      (l.map Xop).prod (Finsupp.single a.toNat c) = Finsupp.single (Gl l a).toNat c
  | [], a, _, _, c => by simp [Gl]
  | i :: l, a, ha, hl, c => by
      have hl₀ : ∀ j ∈ l, |j| ≤ C := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hA := le_Gl C hC l a ha hl₀
      have hi := hl i List.mem_cons_self
      rw [abs_le] at hi
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
        prod_Xop_single C hC l a ha hl₀ c, Xop_single, xv]
      have hcast : (((Gl l a).toNat : ℕ) : ℤ) = Gl l a := Int.toNat_of_nonneg (by omega)
      rw [hcast, ite_eq_left (by nlinarith), Finsupp.smul_single, smul_eq_mul, mul_one]
      rfl

theorem ρ_single (C : ℤ) (hC : 0 ≤ C) (p : M_120) (n : ℕ) (hm : (p.ys : ℤ) ≤ C)
    (hl : ∀ i ∈ p.xs, |i| ≤ C) (hn : 3 * C + 3 ≤ n) (c : ℚ) :
    ρ p (Finsupp.single n c) = Finsupp.single (Gl p.xs (n - p.ys)).toNat c := by
  change ρw p _ = _
  rw [ρw, mul_apply_eq_comp, fOp_pow_single ℚ (by omega)]
  have : n - p.ys = ((n : ℤ) - p.ys).toNat := by omega
  rw [this]
  exact prod_Xop_single C hC p.xs _ (by omega) hl c

/-- Bounds for a finite set of normal words. -/
theorem exists_bound (S : Finset M_120) :
    ∃ C : ℕ, ∀ p ∈ S, (p.ys : ℤ) ≤ C ∧ ∀ i ∈ p.xs, |i| ≤ C := by
  refine ⟨S.sup fun p => p.ys + (p.xs.map Int.natAbs).sum, fun p hp => ?_⟩
  have hle : p.ys + (p.xs.map Int.natAbs).sum ≤ S.sup fun p => p.ys + (p.xs.map Int.natAbs).sum :=
    Finset.le_sup (f := fun p : M_120 => p.ys + (p.xs.map Int.natAbs).sum) hp
  refine ⟨by omega, fun i hi => ?_⟩
  have h1 : i.natAbs ≤ (p.xs.map Int.natAbs).sum := List.le_sum_of_mem (List.mem_map_of_mem hi)
  rw [Int.abs_eq_natAbs]
  omega

/-- A finite combination of basis vectors with pairwise distinct indices is nonzero as soon as
one coefficient is. -/
theorem sum_single_ne_zero {ι : Type*} (S : Finset ι) (c : ι → ℚ) (idx : ι → ℕ)
    (hinj : ∀ w ∈ S, ∀ w' ∈ S, idx w = idx w' → w = w') {w₀ : ι} (hw₀ : w₀ ∈ S)
    (hc : c w₀ ≠ 0) : ∑ w ∈ S, c w • Finsupp.single (idx w) (1 : ℚ) ≠ 0 := by
  classical
  intro h
  have h0 := congrArg (fun v : ℕ →₀ ℚ => v (idx w₀)) h
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h0
  rw [Finset.sum_eq_single w₀] at h0
  · simp only [↓reduceIte] at h0
    exact hc h0
  · intro b hb hb0
    rw [ite_eq_right fun h => hb0 (hinj b hb w₀ hw₀ h)]
  · intro h; exact absurd hw₀ h

theorem rep_injective : Function.Injective rep := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hS : a.coeff.support.Nonempty := by
    refine Finsupp.support_nonempty_iff.mpr fun h => hne ?_
    exact MonoidAlgebra.coeff_injective (by rw [h]; rfl)
  obtain ⟨C, hC⟩ := exists_bound a.coeff.support
  obtain ⟨w₀, hw₀⟩ := hS
  set n : ℕ := 3 * C + 3
  have key : rep a (Finsupp.single n 1) = ∑ w ∈ a.coeff.support,
      a.coeff w • Finsupp.single (Gl w.xs (n - w.ys)).toNat (1 : ℚ) := by
    rw [rep, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [LinearMap.smul_apply,
      ρ_single C (by positivity) w n (hC w hw).1 (hC w hw).2 (by push_cast [n]; omega)]
  refine sum_single_ne_zero _ _ _ (fun w hw w' hw' h => ?_) hw₀
    (Finsupp.mem_support_iff.mp hw₀) (by rw [← key, ha, LinearMap.zero_apply])
  have hb := hC w hw
  have hb' := hC w' hw'
  have hg := le_Gl C (by positivity) w.xs (n - w.ys) (by push_cast [n]; omega) hb.2
  have hg' := le_Gl C (by positivity) w'.xs (n - w'.ys) (by push_cast [n]; omega) hb'.2
  have h' : Gl w.xs (n - w.ys) = Gl w'.xs (n - w'.ys) := by
    have := congrArg (fun k : ℕ => (k : ℤ)) h
    rwa [Int.toNat_of_nonneg (by push_cast [n] at hg ⊢; omega),
      Int.toNat_of_nonneg (by push_cast [n] at hg' ⊢; omega)] at this
  obtain ⟨h1, h2⟩ := Gl_inj C (by positivity) n (by push_cast [n]; omega) w.xs w'.xs w.ys w'.ys
    (by positivity) hb.1 (by positivity) hb'.1 hb.2 hb'.2 h'
  obtain ⟨l, m⟩ := w
  obtain ⟨l', m'⟩ := w'
  simp only at h1 h2
  subst h1
  rw [Nat.cast_inj.mp h2]

theorem rep_y : rep (single M_120.y 1) = fOp ℚ := by
  rw [rep, MonoidAlgebra.lift_single, one_smul]
  change ρw _ = _
  simp [ρw, M_120.y]

theorem rep_x (i : ℤ) : rep (single (M_120.x i) 1) = Xop i := by
  rw [rep, MonoidAlgebra.lift_single, one_smul]
  change ρw _ = _
  simp [ρw, M_120.x]

theorem Xop_zero_single (a : ℕ) (c : ℚ) :
    Xop 0 (Finsupp.single a c) = Finsupp.single (phi a) c := by
  rw [Xop_single, xv, ite_eq_left (by positivity), Finsupp.smul_single, smul_eq_mul, mul_one]
  congr 1

/-- Every nonzero vector reaches `e₀`. -/
theorem exists_rep_eq_single_zero {v : V ℚ} (hv : v ≠ 0) :
    ∃ a, rep a v = Finsupp.single 0 1 := by
  have hS : v.support.Nonempty := Finsupp.support_nonempty_iff.mpr hv
  set M := v.support.max' hS
  have hM : v M ≠ 0 := Finsupp.mem_support_iff.mp (v.support.max'_mem hS)
  have hfv : (fOp ℚ ^ M) v = Finsupp.single 0 (v M) := by
    ext j
    rw [fOp_pow_apply, Finsupp.single_apply]
    rcases j with _ | j
    · simp
    · simp only [show ¬ (0 = j + 1) by omega, ↓reduceIte]
      by_contra hne
      have := v.support.le_max' _ (Finsupp.mem_support_iff.mpr hne)
      omega
  refine ⟨(v M)⁻¹ • single M_120.y 1 ^ M, ?_⟩
  rw [map_smul, map_pow, rep_y, LinearMap.smul_apply, hfv, Finsupp.smul_single, smul_eq_mul,
    inv_mul_cancel₀ hM]

theorem le_iterate_phi_zero (k : ℕ) : k ≤ phi^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := lt_phi (phi^[k] 0)
    omega

/-- `e₀` reaches every `eₙ`. -/
theorem exists_rep_single_zero_eq (n : ℕ) :
    ∃ a, rep a (Finsupp.single 0 1) = Finsupp.single n 1 := by
  have hk : ∀ k, rep (single (M_120.x 0) 1 ^ k) (Finsupp.single 0 1) =
      Finsupp.single (phi^[k] 0) 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, rep_x, Xop_zero_single,
        Function.iterate_succ_apply']
  refine ⟨single M_120.y 1 ^ (phi^[n] 0 - n) * single (M_120.x 0) 1 ^ n, ?_⟩
  rw [map_mul, mul_apply_eq_comp, hk, map_pow, rep_y,
    fOp_pow_single ℚ (by omega)]
  have := le_iterate_phi_zero n
  congr 1
  omega

/-- **Transitivity**: every nonzero vector generates everything. -/
theorem exists_rep_eq {v : V ℚ} (hv : v ≠ 0) (z : V ℚ) : ∃ a, rep a v = z := by
  obtain ⟨a₀, ha₀⟩ := exists_rep_eq_single_zero hv
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add z w hz hw =>
      obtain ⟨a, ha⟩ := hz
      obtain ⟨b, hb⟩ := hw
      exact ⟨a + b, by rw [map_add, LinearMap.add_apply, ha, hb]⟩
  | single n c =>
      obtain ⟨a, ha⟩ := exists_rep_single_zero_eq n
      refine ⟨c • (a * a₀), ?_⟩
      rw [map_smul, map_mul, LinearMap.smul_apply, mul_apply_eq_comp, ha₀, ha,
        Finsupp.smul_single, smul_eq_mul, mul_one]

end R_120

open R_120 SamuelPrimitive in
/-- **`RING_000120` is left primitive** (`PROP_000074`): `ℚ^{(ℕ)}` with `y` acting as Samuel's
backward shift and `xᵢ` as `eₐ ↦ e_{(a+1)²+i}` is a faithful simple left module. -/
@[dart_ring_property]
theorem P_74_left_R_120 : P_74.left R_120 := by
  let inst : Module R_120 (V ℚ) := Module.compHom (V ℚ) rep.toRingHom
  have hsmul : ∀ (a : R_120) (v : V ℚ), a • v = rep a v := fun _ _ => rfl
  refine ⟨V ℚ, inferInstance, inst, ?_, ⟨fun {a b} h => rep_injective ?_⟩⟩
  · rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨inferInstance, fun x hx z => ?_⟩
    obtain ⟨a, ha⟩ := exists_rep_eq hx z
    exact ⟨a, by rw [LinearMap.toSpanSingleton_apply, hsmul, ha]⟩
  · exact LinearMap.ext fun v => by simpa only [hsmul] using h v

namespace R_120

open MonoidAlgebra SamuelPrimitive

/-! ### Combinatorics of the right module -/

/-- The index map of the right module, outermost letter first:
`Pr [i_k, …, i₁] a = (⋯((a - i₁ - 1)² - i₂ - 1)² ⋯ - i_k - 1)²`. -/
def Pr : List ℤ → ℤ → ℤ
  | [], a => a
  | i :: r, a => (Pr r a - i - 1) ^ 2

theorem le_Pr (C : ℤ) (hC : 0 ≤ C) :
    ∀ (r : List ℤ) (a : ℤ), 2 * C + 3 ≤ a → (∀ i ∈ r, |i| ≤ C) → a ≤ Pr r a
  | [], _, _, _ => le_rfl
  | i :: r, a, ha, hr => by
    have ih := le_Pr C hC r a ha (fun j hj => hr j (List.mem_cons_of_mem _ hj))
    have hi := hr i List.mem_cons_self
    rw [abs_le] at hi
    simp only [Pr]
    have ht : C + 2 ≤ Pr r a - i - 1 := by omega
    have : 0 ≤ (Pr r a - i - 1 - C - 2) * (Pr r a - i - 1) := mul_nonneg (by omega) (by omega)
    nlinarith

theorem Pr_inj (C : ℤ) (hC : 0 ≤ C) (n : ℤ) (hn : 4 * C + 8 ≤ n) :
    ∀ (r r' : List ℤ) (d d' : ℤ), |d| ≤ C + 1 → |d'| ≤ C + 1 →
      (∀ i ∈ r, |i| ≤ C) → (∀ i ∈ r', |i| ≤ C) →
      Pr r n + d = Pr r' n + d' → r = r' ∧ d = d'
  | [], [], d, d', _, _, _, _, h => ⟨rfl, by simp only [Pr] at h; omega⟩
  | [], i' :: r', d, d', hd, hd', _, hr', h => by
      exfalso
      have hP := le_Pr C hC r' n (by omega) (fun j hj => hr' j (List.mem_cons_of_mem _ hj))
      have hi := hr' i' List.mem_cons_self
      rw [abs_le] at hi hd hd'
      simp only [Pr] at h
      have : 0 ≤ (Pr r' n - i' - 1 - 2) * (Pr r' n - i' - 1) := mul_nonneg (by omega) (by omega)
      nlinarith
  | i :: r, [], d, d', hd, hd', hr, _, h => by
      exfalso
      have hP := le_Pr C hC r n (by omega) (fun j hj => hr j (List.mem_cons_of_mem _ hj))
      have hi := hr i List.mem_cons_self
      rw [abs_le] at hi hd hd'
      simp only [Pr] at h
      have : 0 ≤ (Pr r n - i - 1 - 2) * (Pr r n - i - 1) := mul_nonneg (by omega) (by omega)
      nlinarith
  | i :: r, i' :: r', d, d', hd, hd', hr, hr', h => by
      have hr₀ : ∀ j ∈ r, |j| ≤ C := fun j hj => hr j (List.mem_cons_of_mem _ hj)
      have hr₀' : ∀ j ∈ r', |j| ≤ C := fun j hj => hr' j (List.mem_cons_of_mem _ hj)
      have hP := le_Pr C hC r n (by omega) hr₀
      have hP' := le_Pr C hC r' n (by omega) hr₀'
      have hi := hr i List.mem_cons_self
      have hi' := hr' i' List.mem_cons_self
      rw [abs_le] at hi hi' hd hd'
      simp only [Pr] at h
      set t := Pr r n - i - 1 with ht
      set t' := Pr r' n - i' - 1 with ht'
      have htt : t = t' := by
        rcases lt_trichotomy t t' with hlt | heq | hgt
        · exfalso
          have : 0 ≤ (t' - t - 1) * (t' + t + 1) := mul_nonneg (by omega) (by omega)
          nlinarith
        · exact heq
        · exfalso
          have : 0 ≤ (t - t' - 1) * (t + t' + 1) := mul_nonneg (by omega) (by omega)
          nlinarith
      have hdd : d = d' := by rw [htt] at h; omega
      obtain ⟨rfl, hii⟩ := Pr_inj C hC n hn r r' (-i - 1) (-i' - 1)
        (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; constructor <;> omega)
        hr₀ hr₀' (by omega)
      exact ⟨by rw [show i = i' by omega], hdd⟩

/-! ### The right module (an anti-representation) -/

/-- `t(k) = e_{(k-1)²}` for `k ≥ 1`, and `0` otherwise. -/
noncomputable def tv (k : ℤ) : V ℚ :=
  if 1 ≤ k then Finsupp.single ((k - 1) ^ 2).toNat 1 else 0

/-- The operator of `xᵢ` on the right module: `eₙ ↦ t(n - i)`. -/
noncomputable def XR (i : ℤ) : Module.End ℚ (V ℚ) :=
  Finsupp.linearCombination ℚ fun n : ℕ => tv (n - i)

/-- The operator of `y` on the right module: the forward shift. -/
noncomputable def Zop : Module.End ℚ (V ℚ) := Finsupp.lmapDomain ℚ ℚ (· + 1)

theorem XR_single (i : ℤ) (a : ℕ) (c : ℚ) : XR i (Finsupp.single a c) = c • tv (a - i) :=
  Finsupp.linearCombination_single ℚ c a

theorem Zop_single (a : ℕ) (c : ℚ) : Zop (Finsupp.single a c) = Finsupp.single (a + 1) c := by
  simp [Zop, Finsupp.mapDomain_single]

theorem Zop_pow_single (m a : ℕ) (c : ℚ) :
    (Zop ^ m) (Finsupp.single a c) = Finsupp.single (a + m) c := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, Zop_single, add_assoc]

theorem XR_mul_Zop (i : ℤ) : XR i * Zop = XR (i - 1) := by
  apply Finsupp.lhom_ext
  intro a c
  rw [mul_apply_eq_comp, Zop_single, XR_single, XR_single]
  congr 2
  push_cast
  ring

theorem XR_mul_Zop_pow (n : ℕ) (i : ℤ) : XR i * Zop ^ n = XR (i - n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, XR_mul_Zop]
    congr 1
    push_cast
    ring

/-- The (anti-)operator of a normal word `x_{l₁} ⋯ x_{l_k} yᵐ`: `zᵐ x_{l_k} ⋯ x_{l₁}`. -/
noncomputable def σw (p : M_120) : Module.End ℚ (V ℚ) := Zop ^ p.ys * (p.xs.reverse.map XR).prod

theorem σw_mul (p q : M_120) : σw (p * q) = σw q * σw p := by
  obtain ⟨l, n⟩ := p
  obtain ⟨l', m⟩ := q
  cases l' with
  | nil =>
    simp only [M_120.mul_nil, σw, List.reverse_nil, List.map_nil, List.prod_nil, mul_one]
    rw [← mul_assoc, ← pow_add, add_comm m n]
  | cons j t =>
    simp only [M_120.mul_cons, σw, List.reverse_append, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      List.append_assoc, List.singleton_append]
    rw [← XR_mul_Zop_pow]
    simp only [mul_assoc]

/-- `M` acting on the right module, as a monoid hom into the opposite endomorphism ring. -/
noncomputable def σ : M_120 →* (Module.End ℚ (V ℚ))ᵐᵒᵖ where
  toFun p := MulOpposite.op (σw p)
  map_one' := by simp [σw, M_120.one_def]
  map_mul' p q := by rw [σw_mul, MulOpposite.op_mul]

/-- `R_120 → End(V)ᵐᵒᵖ`. -/
noncomputable def ψ : MonoidAlgebra ℚ M_120 →ₐ[ℚ] (Module.End ℚ (V ℚ))ᵐᵒᵖ :=
  MonoidAlgebra.lift ℚ (Module.End ℚ (V ℚ))ᵐᵒᵖ M_120 σ

/-- The right representation of `R_120`, as a ring hom from the opposite ring. -/
noncomputable def repR : R_120ᵐᵒᵖ →+* Module.End ℚ (V ℚ) where
  toFun a := (ψ a.unop).unop
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp

/-- `single p c`, in the opposite ring. -/
noncomputable def opS (p : M_120) (c : ℚ) : R_120ᵐᵒᵖ :=
  MulOpposite.op (single p c : MonoidAlgebra ℚ M_120)

theorem repR_op_single (p : M_120) (c : ℚ) : repR (opS p c) = c • σw p := by
  change (ψ (single p c)).unop = _
  rw [ψ, MonoidAlgebra.lift_single, MulOpposite.unop_smul]
  rfl

theorem prod_XR_single (C : ℤ) (hC : 0 ≤ C) :
    ∀ (r : List ℤ) (a : ℤ), 2 * C + 3 ≤ a → (∀ i ∈ r, |i| ≤ C) → ∀ c : ℚ,
      (r.map XR).prod (Finsupp.single a.toNat c) = Finsupp.single (Pr r a).toNat c
  | [], a, _, _, c => by simp [Pr]
  | i :: r, a, ha, hr, c => by
      have hr₀ : ∀ j ∈ r, |j| ≤ C := fun j hj => hr j (List.mem_cons_of_mem _ hj)
      have hP := le_Pr C hC r a ha hr₀
      have hi := hr i List.mem_cons_self
      rw [abs_le] at hi
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
        prod_XR_single C hC r a ha hr₀ c, XR_single, tv]
      have hcast : (((Pr r a).toNat : ℕ) : ℤ) = Pr r a := Int.toNat_of_nonneg (by omega)
      rw [hcast, ite_eq_left (by omega), Finsupp.smul_single, smul_eq_mul, mul_one]
      rfl

theorem σw_single (C : ℤ) (hC : 0 ≤ C) (p : M_120) (n : ℕ) (hl : ∀ i ∈ p.xs, |i| ≤ C)
    (hn : 2 * C + 3 ≤ n) (c : ℚ) :
    σw p (Finsupp.single n c) = Finsupp.single (Pr p.xs.reverse n + p.ys).toNat c := by
  rw [σw, mul_apply_eq_comp]
  have h := prod_XR_single C hC p.xs.reverse n hn (fun i hi => hl i (List.mem_reverse.mp hi)) c
  rw [Int.toNat_natCast] at h
  rw [h, Zop_pow_single]
  have hP := le_Pr C hC p.xs.reverse n hn (fun i hi => hl i (List.mem_reverse.mp hi))
  congr 1
  omega

theorem repR_injective : Function.Injective repR := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a' ha
  set a : MonoidAlgebra ℚ M_120 := a'.unop with ha'
  suffices a = 0 by rw [← MulOpposite.op_unop a', ← ha', this, MulOpposite.op_zero]
  by_contra hne
  have hS : a.coeff.support.Nonempty := by
    refine Finsupp.support_nonempty_iff.mpr fun h => hne ?_
    exact MonoidAlgebra.coeff_injective (by rw [h]; rfl)
  obtain ⟨C, hC⟩ := exists_bound a.coeff.support
  obtain ⟨w₀, hw₀⟩ := hS
  set n : ℕ := 4 * C + 8
  have key : repR a' (Finsupp.single n 1) = ∑ w ∈ a.coeff.support,
      a.coeff w • Finsupp.single (Pr w.xs.reverse n + w.ys).toNat (1 : ℚ) := by
    change (ψ a).unop _ = _
    rw [ψ, MonoidAlgebra.lift_apply, Finsupp.sum, Finset.unop_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [MulOpposite.unop_smul, LinearMap.smul_apply]
    change a.coeff w • σw w _ = _
    rw [σw_single C (by positivity) w n (hC w hw).2 (by push_cast [n]; omega)]
  refine sum_single_ne_zero _ _ _ (fun w hw w' hw' h => ?_) hw₀
    (Finsupp.mem_support_iff.mp hw₀) (by rw [← key, ha, LinearMap.zero_apply])
  have hb := hC w hw
  have hb' := hC w' hw'
  have hr : ∀ i ∈ w.xs.reverse, |i| ≤ C := fun i hi => hb.2 i (List.mem_reverse.mp hi)
  have hr' : ∀ i ∈ w'.xs.reverse, |i| ≤ C := fun i hi => hb'.2 i (List.mem_reverse.mp hi)
  have hg := le_Pr C (by positivity) w.xs.reverse n (by push_cast [n]; omega) hr
  have hg' := le_Pr C (by positivity) w'.xs.reverse n (by push_cast [n]; omega) hr'
  have h' : Pr w.xs.reverse n + w.ys = Pr w'.xs.reverse n + w'.ys := by
    have := congrArg (fun k : ℕ => (k : ℤ)) h
    rwa [Int.toNat_of_nonneg (by push_cast [n] at hg ⊢; omega),
      Int.toNat_of_nonneg (by push_cast [n] at hg' ⊢; omega)] at this
  obtain ⟨h1, h2⟩ := Pr_inj C (by positivity) n (by push_cast [n]; omega) _ _ _ _
    (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; constructor <;> omega) hr hr' h'
  obtain ⟨l, m⟩ := w
  obtain ⟨l', m'⟩ := w'
  simp only [List.reverse_inj] at h1 h2
  subst h1
  rw [Nat.cast_inj.mp h2]

theorem XR_top {v : V ℚ} (hv : v ≠ 0) :
    XR ((v.support.max' (Finsupp.support_nonempty_iff.mpr hv) : ℤ) - 1) v =
      Finsupp.single 0 (v (v.support.max' (Finsupp.support_nonempty_iff.mpr hv))) := by
  classical
  set M := v.support.max' (Finsupp.support_nonempty_iff.mpr hv) with hMdef
  rw [XR, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single M]
  · rw [tv, ite_eq_left (by omega), Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 1
    have : ((M : ℤ) - ((M : ℤ) - 1) - 1) = 0 := by ring
    rw [this]
    rfl
  · intro b hb hbM
    have hle := v.support.le_max' b hb
    rw [tv, ite_eq_right (by omega), smul_zero]
  · intro h
    exact absurd (v.support.max'_mem _) h

theorem repR_y_pow (n : ℕ) : repR (opS ⟨[], n⟩ 1) = Zop ^ n := by
  rw [repR_op_single, one_smul]
  simp [σw]

theorem exists_repR_eq {v : V ℚ} (hv : v ≠ 0) (z : V ℚ) : ∃ a, repR a v = z := by
  set M := v.support.max' (Finsupp.support_nonempty_iff.mpr hv) with hMdef
  have hM : v M ≠ 0 := Finsupp.mem_support_iff.mp (v.support.max'_mem _)
  set a₀ : R_120ᵐᵒᵖ := opS (M_120.x ((M : ℤ) - 1)) (v M)⁻¹
  have ha₀ : repR a₀ v = Finsupp.single 0 1 := by
    rw [repR_op_single, LinearMap.smul_apply]
    have : σw (M_120.x ((M : ℤ) - 1)) = XR ((M : ℤ) - 1) := by simp [σw, M_120.x]
    rw [this, XR_top hv, Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hM]
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add z w hz hw =>
      obtain ⟨a, ha⟩ := hz
      obtain ⟨b, hb⟩ := hw
      exact ⟨a + b, by rw [map_add, LinearMap.add_apply, ha, hb]⟩
  | single n c =>
      refine ⟨opS 1 c * opS ⟨[], n⟩ 1 * a₀, ?_⟩
      rw [map_mul, map_mul, repR_y_pow, repR_op_single, mul_apply_eq_comp,
        mul_apply_eq_comp, ha₀, Zop_pow_single, LinearMap.smul_apply]
      simp [σw, M_120.one_def, Finsupp.smul_single]

end R_120

open R_120 SamuelPrimitive in
/-- **`RING_000120` is right primitive** (`PROP_000074`): `ℚ^{(ℕ)}` with `y` acting as the forward
shift and `xᵢ` as `eₙ ↦ e_{(n-i-1)²}` (`0` if `n - i < 1`), read as an anti-representation, is a
faithful simple right module. -/
@[dart_ring_property]
theorem P_74_right_R_120 : P_74.right R_120 := by
  let inst : Module R_120ᵐᵒᵖ (V ℚ) := Module.compHom (V ℚ) repR
  have hsmul : ∀ (a : R_120ᵐᵒᵖ) (v : V ℚ), a • v = repR a v := fun _ _ => rfl
  refine ⟨V ℚ, inferInstance, inst, ?_, ⟨fun {a b} h => repR_injective ?_⟩⟩
  · rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨inferInstance, fun x hx z => ?_⟩
    obtain ⟨a, ha⟩ := exists_repR_eq hx z
    exact ⟨a, by rw [LinearMap.toSpanSingleton_apply, hsmul, ha]⟩
  · exact LinearMap.ext fun v => by simpa only [hsmul] using h v

end DartLean
