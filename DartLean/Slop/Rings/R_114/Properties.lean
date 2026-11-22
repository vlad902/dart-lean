module

public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Annihilators.McCoyTools
public import DartLean.Slop.Rings.R_114.Truncation
public import DartLean.Slop.FreeAlgebra.FreeAlgebraStar
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Rings.R_114.WordRep
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_35.Def
public import DartLean.RingProperties.P_43.Def
public import Mathlib.Data.Set.Finite.List
public import Mathlib.RingTheory.Finiteness.Cardinality
public import DartLean.RingProperties.P_84.Def

@[expose] public section

/-! # `R_114`: ring-property facts

Proofs of `P_m` facts about `R_114` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000114` is local (`PROP_000023`)

The augmentation `ε : R_114 ↠ 𝔽₂` has kernel the image of DaRT's `A`, and `A⁴ = 0`
(`R_114.quartic`), so every `u` with `ε u = 1` is `1 + n` with `n` nilpotent, hence a unit
(`R_114.isUnit_of_eps_eq_one`).  For any `a`, one of `ε a`, `ε (1 - a) = 1 - ε a` is `1` in `𝔽₂`,
so `a` or `1 - a` is a unit, i.e. `R_114` is local.
-/

theorem R_114.eps_eq_zero_or_one (x : R_114) : eps x = 0 ∨ eps x = 1 := by
  generalize eps x = z
  revert z
  decide

/-- **`PROP_000023` ("local") holds for `RING_000114`.** -/
@[dart_ring_property]
theorem P_23_R_114 : P_23 R_114 := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases R_114.eps_eq_zero_or_one a with h | h
  · exact Or.inr (R_114.isUnit_of_eps_eq_one (by rw [map_sub, map_one, h, sub_zero]))
  · exact Or.inl (R_114.isUnit_of_eps_eq_one h)

end

section

/-! ### `RING_000114` is not reversible (`PROP_000035`)

`a₀b₀ = 0` is a relator, while `b₀a₀` is a good word (no `aᵢ` precedes a `bⱼ`), so by linear
independence of good words modulo `I` (`R_114.W.coef`) its coefficient on itself is `1`: `b₀a₀ ≠ 0`.
-/

namespace R_114.W

theorem coef_b0_a0 : coef [3, 0] (R_114.b 0 * R_114.a 0) = 1 := by
  simp [coef, gen_a, gen_b, map_mul, mul_apply_eq_comp, act_apply, δ, good, bad, isA, isB]

end R_114.W

/-- **`PROP_000035` (reversible) fails for `RING_000114`**: `a₀b₀ = 0 ≠ b₀a₀`. -/
@[dart_ring_property]
theorem not_P_35_R_114 : ¬ P_35 R_114 := by
  intro h
  have h0 := h _ _ R_114.a_mul_b_zero
  have := R_114.W.coef_b0_a0
  rw [h0, R_114.W.coef_zero] at this
  exact zero_ne_one this

end

section

/-! ### `RING_000114` is finite (`PROP_000043`)

`A⁴ = 0` (the relators `r₁r₂r₃r₄`), so a product of `≥ 4` generators vanishes and `R_114` is
spanned over `𝔽₂` by the images of the finitely many words of length `≤ 3` in the seven
generators: `|R_114| ≤ 2^(1+7+49+343)`. -/

namespace R_114

/-- The image of a word in the generators. -/
noncomputable def word (w : List (Fin 7)) : R_114 :=
  (w.map fun i => R_114.mk (FreeAlgebra.ι (ZMod 2) i)).prod

theorem word_append (u v : List (Fin 7)) : word (u ++ v) = word u * word v := by
  simp [word]

theorem eps_word_cons (i : Fin 7) (w : List (Fin 7)) : R_114.eps (word (i :: w)) = 0 := by
  simp [word, R_114.eps_mk]

theorem word_long (w : List (Fin 7)) (h : 4 ≤ w.length) : word w = 0 := by
  match w, h with
  | g₁ :: g₂ :: g₃ :: g₄ :: rest, _ =>
      have e : word (g₁ :: g₂ :: g₃ :: g₄ :: rest)
          = word [g₁] * word [g₂] * word [g₃] * word (g₄ :: rest) := by
        simp [word, mul_assoc]
      rw [e]
      exact R_114.quartic _ _ _ _ (eps_word_cons _ _) (eps_word_cons _ _) (eps_word_cons _ _)
        (eps_word_cons _ _)

/-- The span of the short words. -/
noncomputable def T : Submodule (ZMod 2) R_114 :=
  Submodule.span (ZMod 2) (word '' {w | w.length ≤ 3})

theorem word_mem (w : List (Fin 7)) : word w ∈ T := by
  by_cases h : w.length ≤ 3
  · exact Submodule.subset_span ⟨w, h, rfl⟩
  · rw [word_long w (by omega)]; exact T.zero_mem

theorem mul_mem {x y : R_114} (hx : x ∈ T) (hy : y ∈ T) : x * y ∈ T := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨u, -, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨v, -, rfl⟩ := hy
          rw [← word_append]; exact word_mem _
      | zero => rw [mul_zero]; exact T.zero_mem
      | add a b _ _ ha hb => rw [mul_add]; exact T.add_mem ha hb
      | smul r a _ ha => rw [mul_smul_comm]; exact T.smul_mem r ha
  | zero => rw [zero_mul]; exact T.zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact T.add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact T.smul_mem r ha

theorem mem_T (x : R_114) : x ∈ T := by
  obtain ⟨X, rfl⟩ := R_114.mk_surjective x
  induction X using FreeAlgebra.induction with
  | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact T.smul_mem r (by simpa [word] using word_mem [])
  | grade1 i => simpa [word] using word_mem [i]
  | add X Y hX hY => rw [map_add]; exact T.add_mem hX hY
  | mul X Y hX hY => rw [map_mul]; exact mul_mem hX hY

theorem moduleFinite : Module.Finite (ZMod 2) R_114 :=
  ⟨(Submodule.fg_def).mpr ⟨_, (List.finite_length_le (Fin 7) 3).image word,
    eq_top_iff.mpr fun x _ => mem_T x⟩⟩

end R_114

/-- **`PROP_000043` (finite) holds for `RING_000114`.** -/
@[dart_ring_property]
theorem P_43_R_114 : P_43 R_114 :=
  haveI := R_114.moduleFinite
  Module.finite_of_finite (ZMod 2)

end

section

/-! ### `RING_000114` is not left duo (`PROP_000084`)

The left ideal `R c` is not a right ideal: `c a₀ ∉ R c`.  Every element `y c` of `R c` acts on the
coefficient functions through `ρ c δ`, which is supported on the word `c`; since `c` is not a
suffix of the good word `c a₀`, the coefficient of `y c` on `c a₀` is `0` (good-word independence,
`R_114.W.coef_mul_eq_zero`), while that of `c a₀` is `1`. -/

namespace R_114.W

theorem coef_c_a0 : coef [6, 0] (R_114.c * R_114.a 0) = 1 := by
  simp [coef, gen_a, gen_c, map_mul, mul_apply_eq_comp, act_apply, δ, good, bad, isA, isB]

theorem coef_mul_c (y : R_114) : coef [6, 0] (y * R_114.c) = 0 := by
  refine coef_mul_eq_zero y _ _ fun t ht => ?_
  by_contra h
  rw [gen_c] at h
  rw [rho_gen_support 6 t h] at ht
  exact absurd ht (by decide)

end R_114.W

/-- **`PROP_000084` (duo) fails on the left for `RING_000114`**: `R c` is not two-sided. -/
@[dart_ring_property]
theorem not_P_84_left_R_114 : ¬ P_84.left R_114 := by
  intro h
  have hI := h (Ideal.span {R_114.c})
  have hmem := hI.mul_mem_of_left (R_114.a 0) (Ideal.mem_span_singleton_self R_114.c)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hmem
  have := R_114.W.coef_c_a0
  rw [← hy, R_114.W.coef_mul_c] at this
  exact zero_ne_one this

end

section

namespace R_114T

open Polynomial

/-- `a₀b₂ ≠ 0` in `R_114`: its image in the truncation `BB` is `E₁₄ + E₂₃ ≠ 0`. -/
theorem a0_mul_b2_ne_zero : R_114.a 0 * R_114.b 2 ≠ 0 := by
  intro h
  have h' := congrArg theta h
  rw [map_mul, theta_a, theta_b, map_zero] at h'
  have h2 := congrArg (fun u : BB => u.qd 1 4) h'
  simp only [genB_mul_qd, BB.zero_qd, Pi.zero_apply] at h2
  revert h2
  simp [genB, nut]

/-- Huh–Lee–Smoktunowicz's `α = a₀ + a₁x + a₂x²`. -/
noncomputable def alph : Polynomial R_114 :=
  C (R_114.a 0) * X ^ 0 + C (R_114.a 1) * X ^ 1 + C (R_114.a 2) * X ^ 2

/-- Huh–Lee–Smoktunowicz's `β = b₀ + b₁x + b₂x²`. -/
noncomputable def bet : Polynomial R_114 :=
  C (R_114.b 0) * X ^ 0 + C (R_114.b 1) * X ^ 1 + C (R_114.b 2) * X ^ 2

theorem alph_mul_bet : alph * bet = 0 := by
  have expand : alph * bet =
      C (R_114.a 0 * R_114.b 0) * X ^ 0
      + (C (R_114.a 0 * R_114.b 1) * X ^ 1 + C (R_114.a 1 * R_114.b 0) * X ^ 1)
      + (C (R_114.a 0 * R_114.b 2) * X ^ 2 + C (R_114.a 1 * R_114.b 1) * X ^ 2
          + C (R_114.a 2 * R_114.b 0) * X ^ 2)
      + (C (R_114.a 1 * R_114.b 2) * X ^ 3 + C (R_114.a 2 * R_114.b 1) * X ^ 3)
      + C (R_114.a 2 * R_114.b 2) * X ^ 4 := by
    simp only [alph, bet, add_mul, mul_add, McCoy.cmul]
    abel
  rw [expand]
  simp only [← add_mul, ← C_add]
  rw [R_114.a_mul_b_zero, R_114.rel_a0b1_a1b0, R_114.rel_a0b2_a1b1_a2b0, R_114.rel_a1b2_a2b1,
    R_114.rel_a2b2]
  simp

theorem alph_coeff_zero : alph.coeff 0 = R_114.a 0 := by
  simp [alph, Polynomial.coeff_X_pow]

theorem bet_coeff_two : bet.coeff 2 = R_114.b 2 := by
  simp [bet, Polynomial.coeff_X_pow]

end R_114T

/-- **`PROP_000155` (Armendariz) is `false` for `RING_000114`.**

Huh, Lee and Smoktunowicz, *Armendariz rings and semicommutative rings*, Comm. Algebra **30**
(2002) 751–761: with `α = a₀ + a₁x + a₂x²` and `β = b₀ + b₁x + b₂x²` the five quadratic relators
say exactly `α β = 0`, while `α₀ β₂ = a₀ b₂ ≠ 0` (`R_114T.a0_mul_b2_ne_zero`, read off the
degree-`≤2` truncation `R_114T.BB`). -/
@[dart_ring_property]
theorem not_P_155_R_114 : ¬ P_155 R_114 := by
  intro h
  refine R_114T.a0_mul_b2_ne_zero ?_
  have := h R_114T.alph R_114T.bet R_114T.alph_mul_bet 0 2
  rwa [R_114T.alph_coeff_zero, R_114T.bet_coeff_two] at this

end

section

/-! ### `RING_000114` is involutive (`PROP_000163`)

Word reversal composed with the relabelling `aᵢ ↔ bᵢ`, `c ↦ c` maps every relator of `R_114` to
a relator: the five quadratic relators are permuted among themselves (`a₀b₀`, `a₂b₂` fixed,
`a₁b₂ + a₂b₁` fixed, `a₀b₁ + a₁b₀`, `a₀b₂ + a₁b₁ + a₂b₀` fixed), `a₀ r b₀ ↦ a₀ σ(r) b₀`,
`a₂ r b₂ ↦ a₂ σ(r) b₂`, `(Σaᵢ) r (Σbᵢ) ↦ (Σaᵢ) σ(r) (Σbᵢ)`, `r₁r₂r₃r₄ ↦ σ(r₄)σ(r₃)σ(r₂)σ(r₁)`,
and `σ` preserves the augmentation ideal.  `FreeAlgebraStar.starRing` packages the result. -/

namespace R_114

/-- `aᵢ ↔ bᵢ`, `c ↦ c`. -/
def swap : Fin 7 → Fin 7 := ![3, 4, 5, 0, 1, 2, 6]

theorem swap_involutive : Function.Involutive swap := fun i => by fin_cases i <;> rfl

/-- The anti-homomorphism `R_114Free → R_114`. -/
noncomputable def sig (x : R_114Free) : R_114 := (FreeAlgebraStar.revHom R_114.Rel swap x).unop

theorem sig_mul (x y : R_114Free) : sig (x * y) = sig y * sig x := by
  simp [sig]

@[simp] theorem sig_zero : sig 0 = 0 := by simp [sig]

theorem sig_add (x y : R_114Free) : sig (x + y) = sig x + sig y := by
  simp [sig]

theorem sig_ι (i : Fin 7) : sig (FreeAlgebra.ι (ZMod 2) i) = R_114.mk (FreeAlgebra.ι (ZMod 2) (swap i)) := by
  simp [sig, R_114.mk]

theorem sig_A (j : Fin 3) : sig (R_114.A j) = R_114.b j := by
  rw [R_114.A, sig_ι, R_114.b, R_114.B]
  fin_cases j <;> rfl

theorem sig_B (j : Fin 3) : sig (R_114.B j) = R_114.a j := by
  rw [R_114.B, sig_ι, R_114.a, R_114.A]
  fin_cases j <;> rfl

theorem eps_sig (x : R_114Free) : R_114.eps (sig x) = R_114.epsFree x := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    simp only [sig, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
    exact R_114.eps.commutes r
  | grade1 i => rw [sig_ι, R_114.eps_mk]; simp
  | add x y hx hy => rw [sig_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [sig_mul, map_mul, map_mul, hx, hy, mul_comm]

theorem sig_rel {x y : R_114Free} (h : R_114.Rel x y) : sig x = sig y := by
  cases h with
  | a0b0 => rw [sig_mul, sig_A, sig_B, sig_zero, R_114.a_mul_b_zero]
  | a1b2_a2b1 =>
      rw [sig_add, sig_mul, sig_mul, sig_A, sig_A, sig_B, sig_B, sig_zero, add_comm,
        R_114.rel_a1b2_a2b1]
  | a0b1_a1b0 =>
      rw [sig_add, sig_mul, sig_mul, sig_A, sig_A, sig_B, sig_B, sig_zero, add_comm,
        R_114.rel_a0b1_a1b0]
  | a0b2_a1b1_a2b0 =>
      rw [sig_add, sig_add, sig_mul, sig_mul, sig_mul, sig_A, sig_A, sig_A, sig_B, sig_B, sig_B,
        sig_zero, ← R_114.rel_a0b2_a1b1_a2b0]
      abel
  | a2b2 => rw [sig_mul, sig_A, sig_B, sig_zero, R_114.rel_a2b2]
  | a0rb0 r hr =>
      rw [sig_mul, sig_mul, sig_A, sig_B, sig_zero, ← mul_assoc]
      exact R_114.rel_a0rb0 _ (by rw [eps_sig]; exact hr)
  | a2rb2 r hr =>
      rw [sig_mul, sig_mul, sig_A, sig_B, sig_zero, ← mul_assoc]
      exact R_114.rel_a2rb2 _ (by rw [eps_sig]; exact hr)
  | asumrbsum r hr =>
      rw [sig_mul, sig_mul, sig_add, sig_add, sig_add, sig_add, sig_A, sig_A, sig_A, sig_B,
        sig_B, sig_B, sig_zero, ← mul_assoc]
      exact R_114.rel_asumrbsum _ (by rw [eps_sig]; exact hr)
  | quartic r₁ r₂ r₃ r₄ h₁ h₂ h₃ h₄ =>
      rw [sig_mul, sig_mul, sig_mul, sig_zero, ← mul_assoc, ← mul_assoc]
      exact R_114.quartic _ _ _ _ (by rw [eps_sig]; exact h₄) (by rw [eps_sig]; exact h₃)
        (by rw [eps_sig]; exact h₂) (by rw [eps_sig]; exact h₁)

end R_114

/-- **`PROP_000163` (involutive) holds for `RING_000114`.** -/
@[dart_ring_property]
theorem P_163_R_114 : P_163 R_114 :=
  ⟨FreeAlgebraStar.starRing R_114.Rel R_114.swap
    (fun _ _ h => MulOpposite.unop_injective (R_114.sig_rel h))
    R_114.swap_involutive⟩

end

section

/-! ### `RING_000114` is not subdirectly irreducible (`PROP_000178`)

Since `A⁴ = 0`, every `y` acts on a product `p q r` of three augmentation elements as the scalar
`ε y` on both sides (`R_114.W.mul_triple`, `R_114.W.triple_mul`).  So `𝔽₂ c³` and `𝔽₂ c² a₀` are
two-sided ideals; both are nonzero, and they meet in `0` because `ccc` and `cca₀` are distinct
good words (`R_114.W.coef`).  A monolith would lie in both. -/

namespace R_114.W

/-- The two-sided ideal `𝔽₂ · (p q r)` for `p, q, r` in the augmentation ideal. -/
noncomputable def lineIdeal (p q r : R_114) (hp : R_114.eps p = 0) (hq : R_114.eps q = 0)
    (hr : R_114.eps r = 0) : TwoSidedIdeal R_114 :=
  TwoSidedIdeal.mk' {x | ∃ l : ZMod 2, x = l • (p * q * r)} ⟨0, by simp⟩
    (by rintro _ _ ⟨l, rfl⟩ ⟨m, rfl⟩; exact ⟨l + m, by rw [add_smul]⟩)
    (by rintro _ ⟨l, rfl⟩; exact ⟨-l, by rw [neg_smul]⟩)
    (by
      rintro y _ ⟨l, rfl⟩
      exact ⟨R_114.eps y * l, by rw [mul_smul_comm, mul_triple y p q r hp hq hr, smul_smul,
        mul_comm]⟩)
    (by
      rintro _ y ⟨l, rfl⟩
      exact ⟨l * R_114.eps y, by rw [smul_mul_assoc, triple_mul y p q r hp hq hr, smul_smul]⟩)

theorem mem_lineIdeal {p q r : R_114} (hp : R_114.eps p = 0) (hq : R_114.eps q = 0)
    (hr : R_114.eps r = 0) (x : R_114) :
    x ∈ lineIdeal p q r hp hq hr ↔ ∃ l : ZMod 2, x = l • (p * q * r) := by
  simp [lineIdeal]

end R_114.W

open R_114.W in
/-- **`PROP_000178` (subdirectly irreducible) fails for `RING_000114`.** -/
@[dart_ring_property]
theorem not_P_178_R_114 : ¬ P_178 R_114 := by
  rintro ⟨I, hI, hmin⟩
  set K₁ := lineIdeal _ _ _ eps_c eps_c eps_c
  set K₂ := lineIdeal _ _ _ eps_c eps_c (eps_a 0)
  have hK₁ : K₁ ≠ ⊥ := by
    intro h
    have hm : R_114.c * R_114.c * R_114.c ∈ K₁ := (mem_lineIdeal _ _ _ _).mpr ⟨1, by simp⟩
    rw [h, TwoSidedIdeal.mem_bot] at hm
    exact ccc_ne_zero hm
  have hK₂ : K₂ ≠ ⊥ := by
    intro h
    have hm : R_114.c * R_114.c * R_114.a 0 ∈ K₂ := (mem_lineIdeal _ _ _ _).mpr ⟨1, by simp⟩
    rw [h, TwoSidedIdeal.mem_bot] at hm
    have := coef_cca0_cca0
    rw [hm, coef_zero] at this
    exact zero_ne_one this
  apply hI
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨l, hl⟩ := (mem_lineIdeal _ _ _ _).mp (hmin K₁ hK₁ hx)
  obtain ⟨m, hm⟩ := (mem_lineIdeal _ _ _ _).mp (hmin K₂ hK₂ hx)
  have h1 := congrArg (coef [6, 6, 6]) (hl.symm.trans hm)
  rw [coef_smul, coef_smul, coef_ccc_ccc, coef_ccc_cca0, mul_one, mul_zero] at h1
  rw [TwoSidedIdeal.mem_bot, hl, h1, zero_smul]

end

end DartLean
