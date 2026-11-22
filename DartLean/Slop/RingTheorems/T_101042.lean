module

public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.Slop.RingTheorems.T_521

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_101042` — linearly compact (R) ∧ finitely cogenerated (R) ∧ ACCP (L) ⟹ perfect (L)

**Proof.**  Semilocality comes from `T_521` (right linearly compact ⟹ semiperfect).  For left
T-nilpotence of `J = J(R)` (products `a₀ a₁ ⋯ aₙ`, as in `P_82`), suppose `a₀, a₁, … ∈ J` have
all `c_{k,n} := a_k ⋯ a_{k+n-1}` nonzero (`seg a k n`; nonzero for all `k` since
`c_{0,k+n} = c_{0,k} c_{k,n}`).  Put `V_k = ⋂_n c_{k,n} R` (an intersection of right ideals).

1. `V_k ≠ 0`: the right ideals `c_{k,n} R` descend and are nonzero; if they met in `0`, finite
   cogeneration of `R_R` would give finitely many meeting in `0`, i.e. one `c_{k,M} R = 0`.
2. `a_k V_{k+1} ⊇ V_k`: for `y = c_{k,n+1} z_n ∈ V_k` put `u_n = c_{k+1,n} z_n`, so `a_k u_n = y`.
   The congruences `x ≡ u_n (mod r(a_k) ∩ c_{k+1,n} R)` say `x ∈ c_{k+1,n} R ∧ a_k x = y`; their
   solution sets decrease in `n`, so every finite subsystem is solved by `u_M`.  Linear
   compactness of `R_R` gives a common solution `x ∈ V_{k+1}` with `a_k x = y`.
3. Choose `y₀ ∈ V₀ ∖ 0` and `y_{k+1} ∈ V_{k+1}` with `a_k y_{k+1} = y_k`; all `y_k ≠ 0`.  Then
   `R y_k ⊆ R y_{k+1}`, strictly: `y_{k+1} = t y_k = t a_k y_{k+1}` gives `(1 - t a_k) y_{k+1} = 0`
   with `1 - t a_k` a unit.  This contradicts ACCP (L).

**Citation.**  None: only the converse-type
statement is known (Xue, *Rings with Morita duality*, LNM 1523, Cor. 18.4: linearly compact ∧ perfect
⟹ Artinian), not this one.  This project's own proof (a Mittag-Leffler argument for Bass
sequences).  Through the base (`LC (R) ∧ perfect (L) ⟹ Artinian (R)`) it gives
*right Artinian ⟺ right linearly compact ∧ right finitely cogenerated ∧ ACCP (L)*.
-/

namespace LCFinCogACCP

variable {R : Type u} [Ring R]

/-- `seg a k n = a k * a (k + 1) * ⋯ * a (k + n - 1)` (`n` factors). -/
def seg (a : ℕ → R) (k n : ℕ) : R := (List.ofFn fun i : Fin n => a (k + i)).prod

theorem seg_zero (a : ℕ → R) (k : ℕ) : seg a k 0 = 1 := by simp [seg]

theorem seg_succ (a : ℕ → R) (k n : ℕ) : seg a k (n + 1) = a k * seg a (k + 1) n := by
  simp only [seg, List.ofFn_succ, List.prod_cons, Fin.val_zero, add_zero, Fin.val_succ]
  congr 3
  funext i
  congr 1
  omega

theorem seg_succ' (a : ℕ → R) (k n : ℕ) : seg a k (n + 1) = seg a k n * a (k + n) := by
  simp only [seg, List.ofFn_succ', List.prod_concat, Fin.val_castSucc, Fin.val_last]

theorem seg_add (a : ℕ → R) (k n m : ℕ) : seg a k (n + m) = seg a k n * seg a (k + n) m := by
  induction m with
  | zero => simp [seg_zero]
  | succ m ih => rw [← add_assoc, seg_succ', ih, seg_succ', mul_assoc, add_assoc]

theorem op_mem_span_op_iff {c x : R} :
    op x ∈ (Ideal.span {op c} : Ideal Rᵐᵒᵖ) ↔ ∃ r, x = c * r := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b.unop, by simpa using (congrArg unop hb).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨op r, by simp⟩

/-- The right ideal `r(a) ∩ c R`, as an ideal of `Rᵐᵒᵖ`. -/
def solIdeal (a c : R) : Ideal Rᵐᵒᵖ where
  carrier := {z | a * z.unop = 0 ∧ ∃ r, z.unop = c * r}
  add_mem' := by
    rintro x y ⟨hx, r, hr⟩ ⟨hy, s, hs⟩
    exact ⟨by simp [mul_add, hx, hy], r + s, by simp [hr, hs, mul_add]⟩
  zero_mem' := ⟨by simp, 0, by simp⟩
  smul_mem' := by
    rintro b x ⟨hx, r, hr⟩
    refine ⟨?_, r * b.unop, ?_⟩
    · simp [smul_eq_mul, ← mul_assoc, hx]
    · simp [smul_eq_mul, hr, mul_assoc]

/-- **Core of T_101042.**  If `R_R` is linearly compact and finitely cogenerated and `R` has ACC on
principal left ideals, then every sequence in `J(R)` has a vanishing initial product. -/
theorem exists_seg_eq_zero (hLC : P_170.toPred Rᵐᵒᵖ) (hFC : P_103.toPred Rᵐᵒᵖ)
    (hACCP : WellFoundedGT {I : Ideal R // I.IsPrincipal}) (a : ℕ → R)
    (ha : ∀ i, a i ∈ Ring.jacobson R) : ∃ n, seg a 0 n = 0 := by
  by_contra hcon
  push Not at hcon
  have hne : ∀ k n, seg a k n ≠ 0 := fun k n h =>
    hcon (k + n) (by rw [seg_add, zero_add, h, mul_zero])
  let V : ℕ → Set R := fun k => {y | ∀ n, ∃ r, y = seg a k n * r}
  -- Step 1: `V k ≠ 0`.
  have step1 : ∀ k, ∃ y ∈ V k, y ≠ 0 := by
    intro k
    by_contra h
    push Not at h
    let N : ULift.{u} ℕ → Ideal Rᵐᵒᵖ := fun n => Ideal.span {op (seg a k n.down)}
    have hN : ⨅ n, N n = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Submodule.mem_iInf] at hz
      have h0 : z.unop = 0 := h _ fun n => op_mem_span_op_iff.mp (by simpa using hz ⟨n⟩)
      rw [Submodule.mem_bot, ← op_unop z, h0, op_zero]
    obtain ⟨s, hs⟩ := hFC _ N hN
    obtain ⟨M, hM⟩ : ∃ M, ∀ i ∈ s, i.down ≤ M :=
      ⟨s.sup fun i => i.down, fun i hi => Finset.le_sup (f := fun i : ULift ℕ => i.down) hi⟩
    have hmem : op (seg a k M) ∈ ⨅ i ∈ s, N i := by
      simp only [Submodule.mem_iInf]
      intro i hi
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hM i hi)
      exact op_mem_span_op_iff.mpr ⟨seg a (k + i.down) d, by rw [hd, seg_add]⟩
    rw [hs, Submodule.mem_bot, op_eq_zero_iff] at hmem
    exact hne k M hmem
  -- Step 2: `a k • V (k + 1) ⊇ V k`.
  have step2 : ∀ k y, y ∈ V k → ∃ x ∈ V (k + 1), a k * x = y := by
    intro k y hy
    choose z hz using fun n => hy (n + 1)
    have hu : ∀ n, a k * (seg a (k + 1) n * z n) = y := by
      intro n
      rw [hz n, seg_succ, mul_assoc]
    obtain ⟨x, hx⟩ := hLC (ULift.{u} ℕ) (fun n => solIdeal (a k) (seg a (k + 1) n.down))
      (fun n => op (seg a (k + 1) n.down * z n.down)) (by
        intro s
        obtain ⟨M, hM⟩ : ∃ M, ∀ i ∈ s, i.down ≤ M :=
          ⟨s.sup fun i => i.down, fun i hi => Finset.le_sup (f := fun i : ULift ℕ => i.down) hi⟩
        refine ⟨op (seg a (k + 1) M * z M), fun i hi => ?_⟩
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hM i hi)
        refine ⟨?_, seg a (k + 1 + i.down) d * z M - z i.down, ?_⟩
        · simp only [unop_sub, unop_op, mul_sub, hu, sub_self]
        · simp only [unop_sub, unop_op]
          rw [hd, seg_add, mul_sub, mul_assoc])
    refine ⟨x.unop, fun n => ?_, ?_⟩
    · obtain ⟨-, r, hr⟩ := hx ⟨n⟩
      simp only [unop_sub, unop_op] at hr
      exact ⟨r + z n, by rw [mul_add, ← hr]; abel⟩
    · obtain ⟨h0, -⟩ := hx ⟨0⟩
      simp only [unop_sub, unop_op, mul_sub, hu] at h0
      exact sub_eq_zero.mp h0
  -- Step 3: the strictly ascending chain `R y₀ ⊊ R y₁ ⊊ ⋯`.
  obtain ⟨y0, hy0, hy0ne⟩ := step1 0
  choose! g hg using step2
  let y : ℕ → R := fun n => Nat.rec y0 (fun k yk => g k yk) n
  have hyV : ∀ n, y n ∈ V n := by
    intro n
    induction n with
    | zero => exact hy0
    | succ n ih => exact (hg n _ ih).1
  have hrel : ∀ n, a n * y (n + 1) = y n := fun n => (hg n _ (hyV n)).2
  have hyne : ∀ n, y n ≠ 0 := by
    intro n
    induction n with
    | zero => exact hy0ne
    | succ n ih =>
      intro h
      apply ih
      rw [← hrel, h, mul_zero]
  let I : ℕ → {I : Ideal R // I.IsPrincipal} := fun n => ⟨Ideal.span {y n}, ⟨⟨y n, rfl⟩⟩⟩
  have hle : ∀ n, I n ≤ I (n + 1) := fun n =>
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨a n, hrel n⟩)
  have hne' : ∀ n, I n ≠ I (n + 1) := by
    intro n h
    have hmem : y (n + 1) ∈ Ideal.span {y n} := by
      have := congrArg Subtype.val h
      simp only [I] at this
      rw [this]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
    have hunit : IsUnit (1 - t * a n) := by
      simpa [sub_eq_add_neg] using
        TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (ha n) (-t)
    have h0 : (1 - t * a n) * y (n + 1) = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hrel, ht, sub_self]
    exact hyne (n + 1) (hunit.mul_right_eq_zero.mp h0)
  obtain ⟨n, hn⟩ := wellFoundedGT_iff_monotone_chain_condition.1 hACCP
    ⟨I, monotone_nat_of_le_succ hle⟩
  exact hne' n (hn (n + 1) (Nat.le_succ n))

end LCFinCogACCP

variable {R : Type u} [Ring R]

/-- **T_101042** (matching `T_101042/LOG.yaml`, side codes `3:170 ∧ 3:103 ∧ 2:88 ⟹ 2:82`):
*right linearly compact ∧ right finitely cogenerated ∧ ACCP on principal left ideals ⟹
left perfect.* -/
@[dart_ring_theorem]
theorem T_101042 : P_170.right R ∧ P_103.right R ∧ P_88.left R → P_82.left R := by
  rintro ⟨h170, h103, h88⟩
  refine ⟨(T_521 h170).1, fun f hf => ?_⟩
  obtain ⟨n, hn⟩ := LCFinCogACCP.exists_seg_eq_zero h170 h103 h88 f hf
  refine ⟨n, ?_⟩
  have h := LCFinCogACCP.seg_succ' f 0 n
  rw [hn, zero_mul] at h
  simpa [LCFinCogACCP.seg] using h

end DartLean
