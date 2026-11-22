module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_16.Def
public import Mathlib.Algebra.DualNumber
public import DartLean.Slop.FreeAlgebra.FreeAlgebraStar
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Rings.R_35.Words
public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Rings.R_15.Split
public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Regular.OreIBN
public import DartLean.Slop.RingProperties.P_70.Meta
public import DartLean.Slop.Rings.R_35.Coproduct
public import DartLean.RingProperties.P_37.Def
public import Mathlib.Algebra.GroupWithZero.Idempotent

@[expose] public section

/-! # `R_35`: ring-property facts

Proofs of `P_m` facts about `R_35` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open DualNumber

namespace R_35

/-- The evaluation `s ↦ 1 + ε`, `w ↦ 1 - ε`, `v, z ↦ 1`, `t, u, x, y ↦ 0` into the dual numbers
`ℚ[ε]` (`ε² = 0`): `A = diag(1 + ε, 1)`, `B = diag(1 - ε, 1)` satisfy `AB = I₂`. -/
noncomputable def f : R_35 →ₐ[ℚ] ℚ[ε] :=
  R_35.eval ![1 + ε, 0, 0, 1, 1 - ε, 0, 0, 1]
    (by simp [mul_sub, add_mul, eps_mul_eps])
    (by simp) (by simp) (by simp)

theorem f_s : f R_35.s = 1 + ε := by
  simp [f, R_35.s, R_35Free.s]

end R_35

/-- `RING_000035` is **not fully semiprime** (`PROP_000016`): the kernel `K` of the surjection
`f : R_35 → ℚ[ε]` is a proper ideal, and `a = s - 1 ∉ K` while `a r a ↦ ε f(r) ε = 0`. -/
@[dart_ring_property]
theorem not_P_16_R_35 : ¬ P_16 R_35 := by
  intro h
  have hK : TwoSidedIdeal.ker (R_35.f : R_35 →+* ℚ[ε]) ≠ ⊤ := by
    intro htop
    have : (1 : R_35) ∈ TwoSidedIdeal.ker (R_35.f : R_35 →+* ℚ[ε]) := htop ▸ trivial
    rw [TwoSidedIdeal.mem_ker, map_one] at this
    exact one_ne_zero this
  have key := (semiprime_quotient_iff _).1 (h _ hK) (R_35.s - 1) fun r => by
    rw [TwoSidedIdeal.mem_ker]
    simp only [RingHom.coe_coe, map_mul, map_sub, map_one, R_35.f_s, add_sub_cancel_left]
    rw [mul_comm, ← mul_assoc, eps_mul_eps, zero_mul]
  rw [TwoSidedIdeal.mem_ker] at key
  simp only [RingHom.coe_coe, map_sub, map_one, R_35.f_s, add_sub_cancel_left] at key
  simpa using congrArg TrivSqZeroExt.snd key

end

section

/-- **`PROP_000041` ("Dedekind finite") for `RING_000035`**, Shepherdson's domain that is not
stably finite.  DART records `true`, reason "It is a domain".

A domain is left-cancellative, and Mathlib turns `IsLeftCancelMulZero` into
`IsDedekindFiniteMonoid` directly.  (This is exactly the contrast with `PROP_000042` in
`P_42.lean`: `R_35` itself is Dedekind finite, `M₂(R_35)` is not.) -/
@[dart_ring_property]
theorem P_41_R_35 : P_41 R_35 := by
  have : IsDomain R_35 := DartLean.R_35.Norm.isDomain
  dsimp [P_41]
  infer_instance

end

section

open R_15.Split

/-! ### `PROP_000042` ("stably finite") fails for `RING_000035`

DART records `false`, reason "The matrices `A` and `B` satisfy `AB = I₂` but `BA ≠ I₂`".  This is
the whole point of Shepherdson's example: `R_35` is a domain (hence Dedekind finite, `P_41_R_35`)
whose `2 × 2` matrix ring is *not* Dedekind finite.

`AB = I₂` is the defining relation, so the content is `BA ≠ I₂`, i.e. that the presentation does
not secretly force it.  Exactly as for `Nontrivial R_79`, one exhibits a *model*: a `ℚ`-algebra
carrying a solution of `AB = I₂` with `BA ≠ I₂`.  The full linear ring `S = End_ℚ(ℕ →₀ ℚ)`
(`RING_000015`) does it, with the splitting `V ≅ V ⊕ V` of `DartLean/Slop/Rings/R_15/Split.lean`:

  `A = [[π₁, 0], [0, 1]]`,   `B = [[ι₁, 0], [0, 1]]`,

so `AB = diag(π₁ι₁, 1) = I₂` while `(BA)₀₀ = ι₁π₁ ≠ 1` (if `ι₁π₁ = 1` then `ι₂π₂ = 0`, whose
range would be `⊥`, contradicting `range_ι₂_comp_π₂_not_fg`).

This cell is **independent of `DartLean.R_35.Norm.isDomain`**. -/

/-- `ι₁ π₁ ≠ 1` in `End_ℚ(ℕ →₀ ℚ)`: otherwise `ι₂ π₂ = 0` has a finitely generated range. -/
theorem ι₁_mul_π₁_ne_one : (ι₁ * π₁ : Module.End ℚ R_15.Split.V) ≠ 1 := by
  intro h
  have h2 : (ι₂ ∘ₗ π₂ : Module.End ℚ R_15.Split.V) = 0 := by
    rw [← Module.End.mul_eq_comp]
    have := ι₁_mul_π₁_add_ι₂_mul_π₂
    rw [h] at this
    simpa using this
  exact range_ι₂_comp_π₂_not_fg (by rw [h2, LinearMap.range_zero]; exact Submodule.fg_bot)

/-- The model of `AB = I₂` in `S = End_ℚ(ℕ →₀ ℚ)` with `BA ≠ I₂`:
`s = π₁`, `t = u = 0`, `v = 1`, `w = ι₁`, `x = y = 0`, `z = 1`. -/
noncomputable def R_35_toEnd : R_35 →ₐ[ℚ] Module.End ℚ R_15.Split.V :=
  R_35.eval ![π₁, 0, 0, 1, ι₁, 0, 0, 1]
    (by simpa using π₁_mul_ι₁) (by simp) (by simp) (by simp)

/-- `(BA)₀₀ = w s + x u ≠ 1`: it maps to `ι₁ π₁ ≠ 1` in the model. -/
theorem B_mul_A_35_ne_one : DartLean.R_35.Cop.Bm * DartLean.R_35.Cop.Am ≠ 1 := by
  intro h
  have h00 : R_35.w * R_35.s + R_35.x * R_35.u = 1 := by
    have := congrFun (congrFun h 0) 0
    simpa [DartLean.R_35.Cop.Bm, DartLean.R_35.Cop.Am, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using this
  have := congrArg R_35_toEnd h00
  rw [map_add, map_mul, map_mul, map_one] at this
  rw [show (R_35.w : R_35) = R_35.mk (R_35Free.g 4) from rfl,
    show (R_35.s : R_35) = R_35.mk (R_35Free.g 0) from rfl,
    show (R_35.x : R_35) = R_35.mk (R_35Free.g 5) from rfl,
    show (R_35.u : R_35) = R_35.mk (R_35Free.g 2) from rfl,
    R_35_toEnd, R_35.eval_g, R_35.eval_g, R_35.eval_g, R_35.eval_g] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val] at this
  exact ι₁_mul_π₁_ne_one (by simpa using this)

/-- **`PROP_000042` ("stably finite") is false for `RING_000035`.** -/
@[dart_ring_property]
theorem not_P_42_R_35 : ¬ P_42 R_35 := by
  dsimp [P_42]
  intro h
  have : IsDedekindFiniteMonoid (Matrix (Fin 2) (Fin 2) R_35) := inferInstance
  exact B_mul_A_35_ne_one (mul_eq_one_symm DartLean.R_35.Cop.Am_mul_Bm)

end

section

/-- **`PROP_000044` ("invariant basis number") for `RING_000035`**, Shepherdson's domain.
DART records `true`, reason "quotient by generators is isomorphic to `k`".

The quotient in question is `R_35_toRat : R_35 →ₐ[ℚ] ℚ`, the evaluation at the scalar solution
`A = B = I₂` of `AB = I₂`.  IBN passes *backwards* along an arbitrary ring homomorphism
(`invariantBasisNumber_of_ringHom`), and `ℚ` is a field, hence has IBN — so surjectivity is not
even needed.  Independent of `DartLean.R_35.Norm.isDomain`. -/
@[dart_ring_property]
theorem P_44_R_35 : P_44 R_35 := by
  dsimp [P_44]
  exact invariantBasisNumber_of_ringHom (R_35_toRat : R_35 →+* ℚ)

end

section

namespace R_35

/-- The relabelling `a_ij ↔ b_ji` of the generators: `s ↔ w`, `t ↔ y`, `u ↔ x`, `v ↔ z`. -/
def swap : Fin 8 → Fin 8 := ![4, 6, 5, 7, 0, 2, 1, 3]

theorem swap_involutive : Function.Involutive swap := by
  intro i
  fin_cases i <;> rfl

theorem revHom_g (i : Fin 8) :
    FreeAlgebraStar.revHom R_35Rel swap (R_35Free.g i) =
      MulOpposite.op (R_35.mk (R_35Free.g (swap i))) := by
  rw [FreeAlgebraStar.revHom_ι]
  rfl

end R_35

/-- `PROP_000163` (involutive) for `RING_000035`: the transpose anti-automorphism `a_ij ↔ b_ji`
(`s ↔ w`, `t ↔ y`, `u ↔ x`, `v ↔ z`, composed with word reversal) maps the `(i,k)` entry of
`AB = I₂` to the `(k,i)` entry, so it preserves the relations, and it is an involution on the
generators. -/
@[dart_ring_property]
theorem P_163_R_35 : P_163 R_35 := by
  refine ⟨FreeAlgebraStar.starRing R_35Rel R_35.swap ?_ R_35.swap_involutive⟩
  rintro _ _ (_ | _ | _ | _) <;>
    simp only [map_add, map_mul, map_one, map_zero, R_35.revHom_g, ← MulOpposite.op_mul,
      ← MulOpposite.op_add, ← MulOpposite.op_one, ← MulOpposite.op_zero]
  · exact congrArg MulOpposite.op (by simpa [R_35.swap, add_comm] using R_35.rel11)
  · exact congrArg MulOpposite.op (by simpa [R_35.swap, add_comm] using R_35.rel21)
  · exact congrArg MulOpposite.op (by simpa [R_35.swap, add_comm] using R_35.rel12)
  · exact congrArg MulOpposite.op (by simpa [R_35.swap, add_comm] using R_35.rel22)

end

section

/-! ### `RING_000035` is left and right hereditary (`PROP_000070`)

G. M. Bergman, *Coproducts and some universal ring constructions*, Trans. Amer. Math. Soc.
**200** (1974) 33–88, Thm 6.1 (`U_{m,n}` is hereditary over a field).  Here: `M₄(R_35)` is the
coproduct over `ℚ²` of the semisimple algebras `M₄(ℚ)` and `M₂(ℚ) × ℚ`
(`DartLean/Slop/Rings/R_35/Coproduct.lean`), so it is left hereditary (Bergman, *Modules over
coproducts of rings*, same volume, 1–32; `CoprodWords.NF.projective_ideal`), and hereditarity is
Morita invariant (`MP_1_P_70`).  The right side follows from the transpose involution. -/

/-- `RING_000035` is left hereditary. -/
@[dart_ring_property]
theorem P_70_left_R_35 : P_70.left R_35 :=
  MP_1_P_70 (IsMoritaEquivalent.symm ℤ (IsMoritaEquivalent.matrix R_35 ℤ (ι := R_35.Cop.n)))
    fun L => R_35.Cop.projective_ideal L

/-- `RING_000035` is right hereditary. -/
@[dart_ring_property]
theorem P_70_right_R_35 : P_70.right R_35 := by
  obtain ⟨_⟩ := P_163_R_35
  exact P_70.well_defined (starRingEquiv (R := R_35)) P_70_left_R_35

end

section

/-- DART records `PROP_000149` (countable) as **true** for `RING_000035`: it is a quotient of the
free `ℚ`-algebra on eight generators, which is countable. -/
@[dart_ring_property]
theorem P_149_R_35 : P_149 R_35 := by
  dsimp [P_149]
  infer_instance

end

section

/-! ### `RING_000035` is not subdirectly irreducible (`PROP_000178`)

Work in the normal form of `R_35` (reduced words, no factor `sw, sx, uw, ux`).  Left
multiplication by a letter `l` on a reduced word `r W'` either prefixes `l`, or (if `l r` is a
rewrite pair, so `r ∈ {w, x}`) replaces `r W'` by `W'` and `(σ l)(τ r) W'`.  So for a word `q`
not starting with `w, x`, the elements all of whose normal-form words contain `q` as a factor form
a left ideal `W_q`, and `K_q = {s | sR ⊆ W_q}` is a two-sided ideal.  For `q = vⁿ⁺¹` it contains
`vⁿ⁺¹ ≠ 0`, while an element `h ≠ 0` of degree `≤ n` is not in it.  Hence the nonzero ideals `K_q`
have zero intersection and there is no monolith. -/

namespace R_35

open R_35.Norm Finsupp

/-- The elements all of whose normal-form words contain `q` as a factor. -/
def Wq (q : List (Fin 8)) : Set R_35 := {x | ∀ Z ∈ (psi x).support, q <:+: Z}

theorem psi_letter_mul (l : Fin 8) (x : R_35) :
    psi (R_35.mk (R_35Free.g l) * x) = rho l (psi x) := by
  obtain ⟨m, hm, rfl⟩ := exists_rep x
  rw [← phi_rho, psi_phi (rho_mem_Vred l hm), psi_phi hm]

theorem add_mem {q : List (Fin 8)} {x y : R_35} (hx : x ∈ Wq q) (hy : y ∈ Wq q) :
    x + y ∈ Wq q := by
  intro Z hZ
  rw [map_add] at hZ
  rcases Finset.mem_union.1 (Finsupp.support_add hZ) with h | h
  exacts [hx Z h, hy Z h]

theorem smul_mem {q : List (Fin 8)} (c : ℚ) {x : R_35} (hx : x ∈ Wq q) : c • x ∈ Wq q := by
  intro Z hZ
  rw [map_smul] at hZ
  exact hx Z (Finsupp.support_smul hZ)

theorem letter_mul_mem {q : List (Fin 8)} (hq0 : q ≠ []) (hq : isR (headLtr q) = false)
    (l : Fin 8) {x : R_35} (hx : x ∈ Wq q) : R_35.mk (R_35Free.g l) * x ∈ Wq q := by
  intro Z hZ
  rw [psi_letter_mul] at hZ
  have hsum : rho l (psi x) = ∑ W ∈ (psi x).support, psi x W • act l W := by
    rw [rho, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum] at hZ
  have hZ' := Finsupp.mem_support_iff.1 hZ
  rw [Finsupp.finsetSum_apply] at hZ'
  obtain ⟨W, hW, hZW⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ'
  rw [Finsupp.smul_apply] at hZW
  have hZa : Z ∈ (act l W).support :=
    Finsupp.mem_support_iff.2 fun h0 => hZW (by rw [h0, smul_zero])
  have hqW := hx W hW
  cases W with
  | nil => exact absurd (List.eq_nil_of_infix_nil hqW) hq0
  | cons r W' =>
    by_cases hb : badPair l r = true
    · have hqW' : q <:+: W' := by
        rcases List.infix_cons_iff.1 hqW with h | h
        · exfalso
          obtain ⟨a, q', rfl⟩ := List.exists_cons_of_ne_nil hq0
          have hr : a = r := (List.cons_prefix_cons.1 h).1
          simp only [headLtr_cons] at hq
          have : isR r = true := by simp only [badPair, Bool.and_eq_true] at hb; exact hb.2
          rw [hr, this] at hq
          exact Bool.noConfusion hq
        · exact h
      rw [act_of_bad W' hb] at hZa
      rcases Finset.mem_union.1 (Finsupp.support_sub hZa) with h | h
      · have h' := Finsupp.support_single_subset (Finsupp.support_smul h)
        rw [Finset.mem_singleton.1 h']
        exact hqW'
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
        exact (hqW'.trans (List.suffix_cons _ _).isInfix).trans (List.suffix_cons _ _).isInfix
    · simp only [Bool.not_eq_true] at hb
      rw [act_of_not_bad (by simpa using hb)] at hZa
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hZa)]
      exact hqW.trans (List.suffix_cons _ _).isInfix

theorem mul_mem {q : List (Fin 8)} (hq0 : q ≠ []) (hq : isR (headLtr q) = false) (a : R_35)
    {x : R_35} (hx : x ∈ Wq q) : a * x ∈ Wq q := by
  obtain ⟨f, rfl⟩ := R_35.mk_surjective a
  induction f using FreeAlgebra.induction generalizing x with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_one_mul]
    exact smul_mem c hx
  | grade1 l => exact letter_mul_mem hq0 hq l hx
  | mul f g hf hg =>
    rw [map_mul, mul_assoc]
    exact hf (hg hx)
  | add f g hf hg =>
    rw [map_add, add_mul]
    exact add_mem (hf hx) (hg hx)

/-- `K_q = {s | sR ⊆ W_q}`. -/
noncomputable def K (q : List (Fin 8)) (hq0 : q ≠ []) (hq : isR (headLtr q) = false) : TwoSidedIdeal R_35 :=
  TwoSidedIdeal.mk' {s | ∀ p : R_35, s * p ∈ Wq q}
    (fun p Z hZ => by simp at hZ)
    (fun hs ht p => by rw [add_mul]; exact add_mem (hs p) (ht p))
    (fun {s} hs p Z hZ => by
      rw [neg_mul, map_neg, Finsupp.support_neg] at hZ
      exact hs p Z hZ)
    (fun {a s} hs p => by rw [mul_assoc]; exact mul_mem hq0 hq a (hs p))
    (fun {s a} hs p => by rw [mul_assoc]; exact hs (a * p))

theorem mem_K {q : List (Fin 8)} {hq0 : q ≠ []} {hq : isR (headLtr q) = false} {s : R_35} :
    s ∈ K q hq0 hq ↔ ∀ p : R_35, s * p ∈ Wq q :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- `q = vⁿ⁺¹`. -/
def qv (n : ℕ) : List (Fin 8) := List.replicate (n + 1) 3

theorem qv_ne_nil (n : ℕ) : qv n ≠ [] := by simp [qv]

theorem qv_head (n : ℕ) : isR (headLtr (qv n)) = false := by
  simp [qv, List.replicate_succ, isR]

theorem red_qv : ∀ n : ℕ, Red (qv n)
  | 0 => ⟨by simp [badPair, isL], trivial⟩
  | n + 1 => by
    refine ⟨by simp [badPair, isL], ?_⟩
    simpa [qv, List.replicate_succ] using red_qv n

theorem isL_last_qv : ∀ n : ℕ, isL (lastLtr (qv n)) = false
  | 0 => rfl
  | n + 1 => by
    rw [qv, List.replicate_succ, List.replicate_succ, lastLtr_cons_cons, ← List.replicate_succ]
    exact isL_last_qv n

theorem K_ne_bot (n : ℕ) : K (qv n) (qv_ne_nil n) (qv_head n) ≠ ⊥ := by
  intro hbot
  have hmem : wd (qv n) ∈ K (qv n) (qv_ne_nil n) (qv_head n) := by
    refine mem_K.2 fun p Z hZ => ?_
    rw [psi_wd_mul (red_qv n) (isL_last_qv n)] at hZ
    obtain ⟨W, -, rfl⟩ := support_mapDomain_subset hZ
    exact (List.prefix_append _ _).isInfix
  rw [hbot, TwoSidedIdeal.mem_bot] at hmem
  have h1 := psi_wd (red_qv n)
  rw [hmem, map_zero] at h1
  have h2 := congrArg (fun m : NM => m (qv n)) h1
  simp only [Finsupp.zero_apply, Finsupp.single_eq_same] at h2
  exact one_ne_zero h2.symm

end R_35

/-- **`RING_000035` is not subdirectly irreducible** (`PROP_000178`). -/
@[dart_ring_property]
theorem not_P_178_R_35 : ¬ P_178 R_35 := by
  rintro ⟨I, hI, hmin⟩
  obtain ⟨h, hhI, hh0⟩ : ∃ h ∈ I, h ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot _).2 (hcon x hx))
  set n := R_35.Norm.deg h
  have hK := hmin _ (R_35.K_ne_bot n) hhI
  have hW := R_35.mem_K.1 hK 1
  rw [mul_one] at hW
  obtain ⟨Z, hZ⟩ := Finsupp.support_nonempty_iff.2 (R_35.Norm.psi_ne_zero hh0)
  have h1 := (hW Z hZ).length_le
  have h2 := R_35.Norm.length_le_deg hZ
  simp only [R_35.qv, List.length_replicate] at h1
  omega

end

/-- **`PROP_000037` (strongly connected) for `RING_000035`**. -/
@[dart_ring_property]
theorem P_37_R_35 : P_37 R_35 := by
  have := DartLean.R_35.Norm.isDomain
  exact fun _ he => IsIdempotentElem.iff_eq_zero_or_one.mp he

end DartLean
