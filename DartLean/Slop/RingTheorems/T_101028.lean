module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingProperties.P_108.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101028` — FI-injective (L) ∧ Kasch (L) ∧ ACCP (L) ⟹ T-nilpotent radical (L)

**Proof.**  Elementary; this project's own argument (no published statement is known).  Suppose `a₀, a₁, … ∈ J(R)` have `a₀ ⋯ aₙ ≠ 0` for every `n`.  Write
`Q k n = a_k a_{k+1} ⋯ a_{k+n-1}` and let `L_k = {r | r Q k n = 0 for some n}`, a left ideal not
containing `1`, with `r a_k ∈ L_{k+1} ⟹ r ∈ L_k`.

* *Start.*  A maximal left ideal `m ⊇ L₀` is `l(y₀)` for a Kasch element `y₀ ≠ 0`, so `L₀ y₀ = 0`.
* *Step.*  Given `y ≠ 0` with `L_k y = 0`, the map `R a_k + L_{k+1} → R`, `r a_k + l ↦ r y`, is
  well defined (if `r a_k + l = 0` then `r a_k ∈ L_{k+1}`, so `r ∈ L_k`) and has cyclic image
  `R y`.  FI-injectivity makes it right multiplication by some `y'`, so `a_k y' = y`,
  `L_{k+1} y' = 0` and `y' ≠ 0`.
* *End.*  Then `R y ⊆ R y'`, strictly: `y' = c y = c a_k y'` gives `(1 - c a_k) y' = 0` with
  `1 - c a_k` a unit.  ACCP (L) gives a maximal `R y` among the principal left ideals produced this
  way, and one more step contradicts its maximality.

Only left-sided hypotheses are used, so the mirror `T_101028_right` follows on `Rᵐᵒᵖ`. -/

namespace FIKaschACCP

open IdealHomExtension

variable {R : Type u} [Ring R]

/-- `Q a k n = a k * a (k+1) * ⋯ * a (k+n-1)`. -/
def Q (a : ℕ → R) (k : ℕ) : ℕ → R
  | 0 => 1
  | n + 1 => Q a k n * a (k + n)

theorem Q_add (a : ℕ → R) (k n m : ℕ) : Q a k (n + m) = Q a k n * Q a (k + n) m := by
  induction m with
  | zero => simp [Q]
  | succ m ih =>
    rw [← add_assoc, Q, ih, Q, mul_assoc, add_assoc]

theorem Q_succ' (a : ℕ → R) (k n : ℕ) : Q a k (n + 1) = a k * Q a (k + 1) n := by
  rw [add_comm n 1, Q_add]
  simp [Q]

theorem ofFn_prod_eq_Q (a : ℕ → R) (n : ℕ) :
    (List.ofFn (fun i : Fin n => a i)).prod = Q a 0 n := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    rw [List.ofFn_succ', List.prod_concat, Q, zero_add]
    simpa using congrArg (· * a n) ih

/-- `L a k = {r | r * Q a k n = 0 for some n}`. -/
def L (a : ℕ → R) (k : ℕ) : Ideal R where
  carrier := {r | ∃ n, r * Q a k n = 0}
  zero_mem' := ⟨0, zero_mul _⟩
  add_mem' := by
    rintro r s ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [add_mul]
    have h1 : r * Q a k (n + m) = 0 := by rw [Q_add, ← mul_assoc, hn, zero_mul]
    have h2 : s * Q a k (m + n) = 0 := by rw [Q_add, ← mul_assoc, hm, zero_mul]
    rw [h1, add_comm n m, h2, add_zero]
  smul_mem' := by
    rintro c r ⟨n, hn⟩
    exact ⟨n, by rw [smul_eq_mul, mul_assoc, hn, mul_zero]⟩

theorem mem_L_of_mul_mem {a : ℕ → R} {k : ℕ} {r : R} (h : r * a k ∈ L a (k + 1)) :
    r ∈ L a k := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by rw [Q_succ', ← mul_assoc, hn]⟩

theorem one_notMem_L {a : ℕ → R} (hQ : ∀ n, Q a 0 n ≠ 0) (k : ℕ) : (1 : R) ∉ L a k := by
  rintro ⟨n, hn⟩
  apply hQ (k + n)
  rw [Q_add, zero_add, ← one_mul (Q a k n), hn, mul_zero]

/-- **Start of `R_56.exists_lemmaY`**: left Kasch gives `y ≠ 0` killed by the proper left ideal
`L a 0`. -/
theorem exists_start (hK : P_81.{u}.left R) {a : ℕ → R} (hQ : ∀ n, Q a 0 n ≠ 0) :
    ∃ y : R, y ≠ 0 ∧ ∀ r ∈ L a 0, r * y = 0 := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (L a 0)
    (fun h => one_notMem_L hQ 0 (h ▸ Submodule.mem_top))
  obtain ⟨k, hk, hkm⟩ := MinInjKasch.exists_kasch_elem hK hm
  refine ⟨k, fun h0 => hk.1 (by rw [h0]; simp), fun r hr => (hkm r).2 (hle hr)⟩

/-- **Step of `R_56.exists_lemmaY`**: FI-injectivity extends `r a_k + l ↦ r y` to a right
multiplication. -/
theorem exists_step (hFI : P_108.left R) (a : ℕ → R) (k : ℕ) {y : R} (hy : y ≠ 0)
    (hLy : ∀ r ∈ L a k, r * y = 0) :
    ∃ y' : R, y' ≠ 0 ∧ (∀ r ∈ L a (k + 1), r * y' = 0) ∧ a k * y' = y := by
  set σ : (R × L a (k + 1)) →ₗ[R] R :=
    (LinearMap.toSpanSingleton R R (a k)).coprod (L a (k + 1)).subtype with hσ
  set g : (R × L a (k + 1)) →ₗ[R] R :=
    (LinearMap.toSpanSingleton R R y).comp (LinearMap.fst R R (L a (k + 1))) with hg
  have hker : LinearMap.ker σ ≤ LinearMap.ker g := by
    rintro ⟨r, l⟩ hx
    have hx' : r * a k + (l : R) = 0 := by simpa [σ, smul_eq_mul] using hx
    have hr : r ∈ L a k := mem_L_of_mul_mem (by
      rw [eq_neg_of_add_eq_zero_left hx']
      exact (L a (k + 1)).neg_mem l.property)
    simpa [g, smul_eq_mul] using hLy r hr
  set h : LinearMap.range σ →ₗ[R] R :=
    (LinearMap.ker σ).liftQ g hker ∘ₗ (σ.quotKerEquivRange.symm : _ →ₗ[R] _) with hh
  have hval : ∀ p, h ⟨σ p, ⟨p, rfl⟩⟩ = g p := by
    intro p
    change (LinearMap.ker σ).liftQ g hker
      (σ.quotKerEquivRange.symm ⟨σ p, LinearMap.mem_range_self σ p⟩) = g p
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hrange : LinearMap.range h = LinearMap.range g := by
    rw [hh, LinearMap.range_comp_of_range_eq_top, Submodule.range_liftQ]
    exact LinearMap.range_eq_top_of_surjective _ σ.quotKerEquivRange.symm.surjective
  have hfg : (LinearMap.range h).FG := by
    rw [hrange, hg, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun x => ⟨(x, 0), rfl⟩),
      ← LinearMap.span_singleton_eq_range]
    exact Submodule.fg_span_singleton y
  obtain ⟨G, hG⟩ := hFI (LinearMap.range σ) h hfg
  have hGx : ∀ x : R, G x = x * G 1 := fun x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hak : a k * G 1 = y := by
    rw [← hGx, hG (a k) ⟨(1, 0), by simp [σ]⟩]
    have := hval (1, 0)
    simp only [σ, g] at this ⊢
    convert this using 2 <;> simp
  refine ⟨G 1, fun h0 => hy (by rw [← hak, h0, mul_zero]), fun r hr => ?_, hak⟩
  rw [← hGx, hG r ⟨(0, ⟨r, hr⟩), by simp [σ]⟩]
  have := hval (0, ⟨r, hr⟩)
  simp only [σ, g] at this ⊢
  convert this using 2 <;> simp

/-- **T_101028 (left-handed)**. -/
theorem P_97_left (hFI : P_108.left R) (hK : P_81.{u}.left R) (hacc : P_88.left R) :
    P_97.left R := by
  by_contra hnot
  simp only [RingProperty.left, P_97, not_forall, not_exists] at hnot
  obtain ⟨a, haJ, hne⟩ := hnot
  have hQ : ∀ n, Q a 0 n ≠ 0 := by
    intro n hn
    apply hne n
    rw [ofFn_prod_eq_Q, Q_add a 0 n 1, hn, zero_mul]
  set S : Set {I : Ideal R // I.IsPrincipal} :=
    {I | ∃ k y, y ≠ 0 ∧ (∀ r ∈ L a k, r * y = 0) ∧ I.val = Ideal.span {y}} with hS
  obtain ⟨y₀, hy₀, hL₀⟩ := exists_start hK hQ
  have hSne : S.Nonempty :=
    ⟨⟨Ideal.span {y₀}, ⟨y₀, rfl⟩⟩, 0, y₀, hy₀, hL₀, rfl⟩
  have hwf : WellFounded (fun x y : {I : Ideal R // I.IsPrincipal} => x > y) := by
    have : WellFoundedGT {I : Ideal R // I.IsPrincipal} := hacc
    exact wellFounded_gt
  obtain ⟨I, ⟨k, y, hy, hLy, hI⟩, hmax⟩ := hwf.has_min S hSne
  obtain ⟨y', hy', hLy', hay⟩ := exists_step hFI a k hy hLy
  apply hmax ⟨Ideal.span {y'}, ⟨y', rfl⟩⟩ ⟨k + 1, y', hy', hLy', rfl⟩
  change I.val < Ideal.span {y'}
  rw [hI]
  refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).2
    (Ideal.mem_span_singleton'.2 ⟨a k, hay⟩)) fun heq => hy' ?_
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (heq ▸ Ideal.mem_span_singleton_self y')
  obtain ⟨u, hu⟩ := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.1 (haJ k)) (-c)
  have h0 : (1 + -c * a k) * y' = 0 := by
    rw [add_mul, one_mul, mul_assoc, hay, neg_mul, hc, add_neg_cancel]
  rw [← hu] at h0
  simpa using congrArg (fun t => (↑u⁻¹ : R) * t) h0

end FIKaschACCP

variable {R : Type u} [Ring R]

/-- **T_101028**: a left FI-injective, left Kasch ring with ACC on principal left ideals has left
T-nilpotent Jacobson radical. -/
@[dart_ring_theorem]
theorem T_101028 : P_108.left R ∧ P_81.{u}.left R ∧ P_88.left R → P_97.left R :=
  fun ⟨h1, h2, h3⟩ => FIKaschACCP.P_97_left h1 h2 h3

/-- The mirror of `T_101028` (same proof on `Rᵐᵒᵖ`). -/
theorem T_101028_right : P_108.right R ∧ P_81.{u}.right R ∧ P_88.right R → P_97.right R :=
  fun ⟨h1, h2, h3⟩ => FIKaschACCP.P_97_left (R := Rᵐᵒᵖ) h1 h2 h3

end DartLean
