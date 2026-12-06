module

public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Rings.R_222.Def
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section

/-! # `RING_000222`: right hereditary, not left hereditary (`PROP_000070`)

## Right hereditary

A right ideal `K` of `R = ℚ·1 + I` (a left ideal of `Rᵐᵒᵖ`) is projective.  Write `E n` for the
right ideal of matrices whose rows `≥ n` vanish.

* **`K ⊆ ⋃ₙ E n`** (`projective_of_finRows`).  The chain `K ∩ E n` starts at `0` and exhausts `K`.
  Each step splits off a cyclic projective: if some `b ∈ K ∩ E (n+1)` has a nonzero row `n`, let
  `m` be the first column at which such a row can be nonzero and `b₀` a witness; then
  `x = b₀ E_mm = v ⊗ e_mᵀ` (`v = b₀ e_m`, `v_n ≠ 0`) and `g = v_n⁻¹ E_mn` (an endomorphism of `V`,
  *not* an element of `R`) satisfy `x g x = x`, `g` kills `K ∩ E n`, and `g b ∈ R`,
  `b - x g b ∈ K ∩ E n` for `b ∈ K ∩ E (n+1)`; so `K ∩ E (n+1) = (K ∩ E n) ⊕ xR` with `xR` a
  direct summand of `R` (`step`).  A countable chain with projective steps has a projective union
  (`projective_of_nat_chain`), being the direct sum of the steps.
* **Otherwise** `K ∋ b₀` whose rows `≥ N` are `c` times the identity rows, `c ≠ 0`.  With `f` the
  coordinate projection onto `{i ≥ N}` (an element of `R`), `x = b₀ f` and `g = c⁻¹ f` give
  `K = (K ∩ E N) ⊕ xR`, and `K ∩ E N` falls under the first case.
-/

namespace DartLean

namespace R_222.P70R

open Submodule

section Chain

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

/-- A union of an `ℕ`-chain `0 = Q₀ ≤ Q₁ ≤ ⋯` whose steps `Qₙ₊₁ = Qₙ ⊕ Dₙ` have projective
complements is projective: it is the internal direct sum of the `Dₙ`. -/
theorem projective_of_nat_chain_bot (Q : Submodule S M) (Qn D : ℕ → Submodule S M)
    (hmono : Monotone Qn) (h0 : Qn 0 = ⊥) (hsup : ⨆ n, Qn n = Q)
    (hD : ∀ n, Module.Projective S (D n)) (hdisj : ∀ n, Disjoint (Qn n) (D n))
    (hstep : ∀ n, Qn n ⊔ D n = Qn (n + 1)) : Module.Projective S Q := by
  classical
  have hDle : ∀ j n, j < n → D j ≤ Qn n := fun j n h =>
    (le_sup_right.trans (hstep j).le).trans (hmono (Nat.succ_le_of_lt h))
  have hind : iSupIndep D := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s
    induction s using Finset.induction_on_max with
    | empty => intro v _ _ i hi; simp at hi
    | insert a t hlt ih =>
      intro v hv hsum
      have ha : a ∉ t := fun h => lt_irrefl a (hlt a h)
      rw [Finset.sum_insert ha] at hsum
      have htQ : ∑ i ∈ t, v i ∈ Qn a := Submodule.sum_mem _ fun i hi =>
        hDle i a (hlt i hi) (hv i (Finset.mem_insert_of_mem hi))
      have hva : v a = 0 := by
        have h1 : v a ∈ D a := hv a (Finset.mem_insert_self a t)
        have h2 : v a ∈ Qn a := by
          rw [eq_neg_of_add_eq_zero_left hsum]; exact neg_mem htQ
        exact (Submodule.disjoint_def.mp (hdisj a)) _ h2 h1
      have ht0 : ∑ i ∈ t, v i = 0 := by rw [hva, zero_add] at hsum; exact hsum
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hva
      · exact ih v (fun j hj => hv j (Finset.mem_insert_of_mem hj)) ht0 i hi
  have hQ : ⨆ n, D n = Q := by
    apply le_antisymm
    · exact iSup_le fun n => (hDle n (n + 1) n.lt_succ_self).trans (hsup ▸ le_iSup Qn (n + 1))
    · rw [← hsup]
      refine iSup_le fun n => ?_
      induction n with
      | zero => rw [h0]; exact bot_le
      | succ n ih => rw [← hstep n]; exact sup_le ih (le_iSup D n)
  let f := DFinsupp.lsum ℕ fun i => (D i).subtype
  have hf : Function.Injective f := hind.dfinsupp_lsum_injective
  have hr : LinearMap.range f = Q := by rw [← iSup_eq_range_dfinsupp_lsum, hQ]
  exact Module.Projective.of_equiv
    ((LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr))

/-- `projective_of_nat_chain_bot` with a projective (instead of zero) start `Q₀`. -/
theorem projective_of_nat_chain (Q : Submodule S M) (Qn D : ℕ → Submodule S M)
    (hmono : Monotone Qn) (h0 : Module.Projective S (Qn 0)) (hsup : ⨆ n, Qn n = Q)
    (hD : ∀ n, Module.Projective S (D n)) (hdisj : ∀ n, Disjoint (Qn n) (D n))
    (hstep : ∀ n, Qn n ⊔ D n = Qn (n + 1)) : Module.Projective S Q := by
  let Qn' : ℕ → Submodule S M := fun n => match n with
    | 0 => ⊥
    | n + 1 => Qn n
  let D' : ℕ → Submodule S M := fun n => match n with
    | 0 => Qn 0
    | n + 1 => D n
  refine projective_of_nat_chain_bot Q Qn' D' (monotone_nat_of_le_succ fun n => ?_) rfl ?_
    (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · cases n with
    | zero => exact (bot_le : (⊥ : Submodule S M) ≤ Qn 0)
    | succ n => exact hmono n.le_succ
  · rw [← hsup]
    apply le_antisymm
    · refine iSup_le fun n => ?_
      cases n with
      | zero => exact (bot_le : (⊥ : Submodule S M) ≤ _)
      | succ n => exact le_iSup Qn n
    · exact iSup_le fun n => le_iSup Qn' (n + 1)
  · cases n with
    | zero => exact h0
    | succ n => exact hD n
  · cases n with
    | zero => exact disjoint_bot_left
    | succ n => exact hdisj n
  · cases n with
    | zero => exact bot_sup_eq (Qn 0)
    | succ n => exact hstep n

end Chain

open EndFinsupp MulOpposite

local notation "Sᵒ" => R_222ᵐᵒᵖ

/-- The right ideal `E n` of `R_222` (as a left ideal of `R_222ᵐᵒᵖ`) of elements whose rows `≥ n`
vanish. -/
noncomputable def E (n : ℕ) : Submodule Sᵒ Sᵒ where
  carrier := {a | ∀ i, n ≤ i → ∀ w, R_222.toEnd a.unop w i = 0}
  add_mem' {a b} ha hb i hi w := by
    change R_222.toEnd (a.unop + b.unop) w i = 0
    rw [map_add, LinearMap.add_apply, Finsupp.add_apply, ha i hi w, hb i hi w, add_zero]
  zero_mem' i _ w := by
    change R_222.toEnd 0 w i = 0
    rw [map_zero, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
  smul_mem' c a ha i hi w := by
    change R_222.toEnd (a.unop * c.unop) w i = 0
    rw [map_mul, mul_apply_eq_comp]
    exact ha i hi _

theorem mem_E {n : ℕ} {a : Sᵒ} : a ∈ E n ↔ ∀ i, n ≤ i → ∀ w, R_222.toEnd a.unop w i = 0 :=
  Iff.rfl

theorem E_mono : Monotone E := fun _ _ h _ ha i hi w => ha i (h.trans hi) w

theorem eq_of_toEnd {a b : Sᵒ} (h : R_222.toEnd a.unop = R_222.toEnd b.unop) : a = b :=
  unop_injective (R_222.toEnd_injective h)

theorem E_zero : E 0 = ⊥ := by
  refine eq_bot_iff.mpr fun a ha => (Submodule.mem_bot _).mpr (eq_of_toEnd ?_)
  refine LinearMap.ext fun w => Finsupp.ext fun i => ?_
  rw [ha i (Nat.zero_le i) w, unop_zero, map_zero, LinearMap.zero_apply, Finsupp.coe_zero,
    Pi.zero_apply]

/-- An element of `R_222` from an endomorphism in `R_222Sub` (typed as `R_222`). -/
noncomputable def mk (f : Module.End ℚ (ℕ →₀ ℚ)) (h : f ∈ R_222Sub) : R_222 := ⟨f, h⟩

theorem toEnd_mk (f : Module.End ℚ (ℕ →₀ ℚ)) (h : f ∈ R_222Sub) : R_222.toEnd (mk f h) = f := rfl

theorem toEnd_unop_smul (c a : Sᵒ) :
    R_222.toEnd (c • a).unop = R_222.toEnd a.unop ∘ₗ R_222.toEnd c.unop := by
  change R_222.toEnd (a.unop * c.unop) = _
  rw [map_mul, Module.End.mul_eq_comp]

/-- **One split step.**  If `x ∈ B` and an endomorphism `g` of `V` satisfy `x g x = x`, `g A = 0`,
`g B ⊆ R` and `b - x g b ∈ A` for `b ∈ B`, then `B = A ⊕ xR` and `xR` is projective. -/
theorem step (A B : Submodule Sᵒ Sᵒ) (hAB : A ≤ B) (x : R_222) (hx : op x ∈ B)
    (g : Module.End ℚ (ℕ →₀ ℚ))
    (h1 : ∀ b ∈ B, g ∘ₗ R_222.toEnd (unop b) ∈ R_222Sub)
    (h2 : ∀ a ∈ A, g ∘ₗ R_222.toEnd (unop a) = 0)
    (h3 : R_222.toEnd x ∘ₗ g ∘ₗ R_222.toEnd x = R_222.toEnd x)
    (h4 : ∀ b (hb : b ∈ B), b - op (x * (mk (g ∘ₗ R_222.toEnd (unop b)) (h1 b hb))) ∈ A) :
    Module.Projective Sᵒ (Sᵒ ∙ op x) ∧ Disjoint A (Sᵒ ∙ op x) ∧ A ⊔ (Sᵒ ∙ op x) = B := by
  have hDB : (Sᵒ ∙ op x) ≤ B := (Submodule.span_singleton_le_iff_mem _ _).mpr hx
  -- every `d ∈ xR` satisfies `x g d = d`
  have hxg : ∀ d ∈ (Sᵒ ∙ op x), R_222.toEnd x ∘ₗ g ∘ₗ R_222.toEnd d.unop = R_222.toEnd d.unop := by
    intro d hd
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hd
    rw [toEnd_unop_smul, unop_op, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      LinearMap.comp_assoc _ g, h3]
  refine ⟨?_, ?_, ?_⟩
  · let σ : (Sᵒ ∙ op x) →ₗ[Sᵒ] Sᵒ :=
      { toFun := fun d => op (mk (g ∘ₗ R_222.toEnd d.val.unop) (h1 _ (hDB d.property)))
        map_add' := fun a b => by
          apply eq_of_toEnd
          change g ∘ₗ R_222.toEnd (a.val.unop + b.val.unop) =
            g ∘ₗ R_222.toEnd a.val.unop + g ∘ₗ R_222.toEnd b.val.unop
          rw [map_add, LinearMap.comp_add]
        map_smul' := fun c d => by
          apply eq_of_toEnd
          change g ∘ₗ R_222.toEnd (c • d.val).unop =
            R_222.toEnd (c • op (mk (g ∘ₗ R_222.toEnd d.val.unop) (h1 _ (hDB d.property)))).unop
          rw [toEnd_unop_smul, toEnd_unop_smul, unop_op]
          rfl }
    let π : Sᵒ →ₗ[Sᵒ] (Sᵒ ∙ op x) :=
      LinearMap.codRestrict _ (LinearMap.toSpanSingleton Sᵒ Sᵒ (op x))
        (fun c => Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
    refine Module.Projective.of_split σ π (LinearMap.ext fun d => Subtype.ext ?_)
    apply eq_of_toEnd
    change R_222.toEnd ((σ d) • op x).unop = R_222.toEnd d.val.unop
    rw [toEnd_unop_smul, unop_op]
    exact hxg d.val d.property
  · refine Submodule.disjoint_def.mpr fun d hdA hdD => eq_of_toEnd ?_
    rw [← hxg d hdD, h2 d hdA, LinearMap.comp_zero, unop_zero, map_zero]
  · refine le_antisymm (sup_le hAB hDB) fun b hb => ?_
    have := h4 b hb
    rw [show b = (b - op (x * (mk (g ∘ₗ R_222.toEnd (unop b)) (h1 b hb)))) +
        op (x * (mk (g ∘ₗ R_222.toEnd (unop b)) (h1 b hb))) by abel]
    refine Submodule.add_mem_sup this (Submodule.mem_span_singleton.mpr ⟨op (mk _ (h1 b hb)), ?_⟩)
    rfl

/-- The diagonal idempotent `E_mm` as an element of `R_222`. -/
noncomputable def Emm (m : ℕ) : R_222 :=
  mk (rankOne m (Finsupp.single m (1 : ℚ))) ⟨rankOne_single_mem_R_176Sub m, 0, m + 1,
    fun i hi w => by
      rw [rankOne_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne' (by omega), smul_zero,
        zero_mul]⟩

theorem toEnd_Emm (m : ℕ) : R_222.toEnd (Emm m) = rankOne m (Finsupp.single m (1 : ℚ)) := rfl

/-- **The split step of the chain `K ∩ E n`.** -/
theorem exists_split (K : Submodule Sᵒ Sᵒ) (n : ℕ) :
    ∃ D : Submodule Sᵒ Sᵒ, Module.Projective Sᵒ D ∧ Disjoint (K ⊓ E n) D ∧
      K ⊓ E n ⊔ D = K ⊓ E (n + 1) := by
  classical
  have hAB : K ⊓ E n ≤ K ⊓ E (n + 1) := inf_le_inf_left _ (E_mono n.le_succ)
  by_cases h : ∃ j, ∃ b ∈ K ⊓ E (n + 1), R_222.toEnd b.unop (Finsupp.single j 1) n ≠ 0
  · let m := Nat.find h
    obtain ⟨b₀, hb₀, hv⟩ := Nat.find_spec h
    have hmin : ∀ j < m, ∀ b ∈ K ⊓ E (n + 1), R_222.toEnd b.unop (Finsupp.single j 1) n = 0 :=
      fun j hj b hb => by
        by_contra hne
        exact Nat.find_min h hj ⟨b, hb, hne⟩
    set v := R_222.toEnd b₀.unop (Finsupp.single m 1) with hvdef
    have hv0 : v n ≠ 0 := hv
    have hvlt : ∀ i, n + 1 ≤ i → v i = 0 := fun i hi => (mem_E.mp hb₀.2) i hi _
    let x : R_222 := b₀.unop * Emm m
    have hxEnd : R_222.toEnd x = rankOne m v := by
      rw [map_mul, toEnd_Emm, mul_rankOne]
    let g : Module.End ℚ (ℕ →₀ ℚ) := (v n)⁻¹ • rankOne n (Finsupp.single m 1)
    have hg : ∀ w, g w = ((v n)⁻¹ * w n) • Finsupp.single m 1 := fun w => by
      simp only [g, LinearMap.smul_apply, rankOne_apply, smul_smul]
    have h1 : ∀ b ∈ K ⊓ E (n + 1), g ∘ₗ R_222.toEnd (unop b) ∈ R_222Sub := by
      intro b hb
      refine ⟨fun i j hji => ?_, 0, m + 1, fun i hi w => ?_⟩
      · rw [entry_def, LinearMap.comp_apply, hg, Finsupp.smul_apply, smul_eq_mul]
        by_cases him : i = m
        · subst him
          rw [hmin j hji b hb, mul_zero, zero_mul]
        · rw [Finsupp.single_eq_of_ne' (Ne.symm him), mul_zero]
      · rw [LinearMap.comp_apply, hg, Finsupp.smul_apply, Finsupp.single_eq_of_ne' (by omega),
          smul_zero, zero_mul]
    refine ⟨_, step (K ⊓ E n) (K ⊓ E (n + 1)) hAB x ?_ g h1 ?_ ?_ ?_⟩
    · change op (Emm m) • b₀ ∈ _
      exact Submodule.smul_mem _ _ hb₀
    · intro a ha
      refine LinearMap.ext fun w => ?_
      rw [LinearMap.comp_apply, hg, (mem_E.mp ha.2) n le_rfl w, mul_zero, zero_smul,
        LinearMap.zero_apply]
    · rw [hxEnd]
      refine LinearMap.ext fun w => ?_
      simp only [LinearMap.comp_apply, hg, rankOne_apply, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
      congr 1
      field_simp
    · intro b hb
      refine ⟨Submodule.sub_mem _ hb.1 ?_, fun i hi w => ?_⟩
      · change op (mk (g ∘ₗ R_222.toEnd (unop b)) (h1 b hb)) • (op x) ∈ K
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hb₀.1)
      · change R_222.toEnd (b.unop - x * mk (g ∘ₗ R_222.toEnd (unop b)) (h1 b hb)) w i = 0
        rw [map_sub, map_mul, hxEnd, LinearMap.sub_apply, Finsupp.sub_apply,
          mul_apply_eq_comp]
        change R_222.toEnd b.unop w i - rankOne m v (g (R_222.toEnd b.unop w)) i = 0
        rw [rankOne_apply, hg, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, smul_eq_mul, mul_one]
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · field_simp
          ring
        · rw [hvlt i hlt, (mem_E.mp hb.2) i hlt w, mul_zero, sub_zero]
  · push Not at h
    refine ⟨_, step (K ⊓ E n) (K ⊓ E (n + 1)) hAB 0 ?_ 0 (fun _ _ => ?_) (fun _ _ => ?_) ?_
      (fun b hb => ?_)⟩
    · rw [op_zero]; exact Submodule.zero_mem _
    · rw [LinearMap.zero_comp]; exact Subalgebra.zero_mem _
    · exact LinearMap.zero_comp _
    · simp
    · rw [zero_mul, op_zero, sub_zero]
      refine ⟨hb.1, fun i hi w => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact apply_eq_zero_of_forall _ _ _ fun j _ => h j b hb
      · exact (mem_E.mp hb.2) i hlt w

/-- **Case `K ⊆ ⋃ₙ E n`**: a right ideal all of whose elements have finitely many nonzero rows is
projective. -/
theorem projective_of_finRows (K : Submodule Sᵒ Sᵒ) (hfin : ∀ b ∈ K, ∃ N, b ∈ E N) :
    Module.Projective Sᵒ K := by
  choose D hD hdisj hstep using exists_split K
  refine projective_of_nat_chain_bot K (fun n => K ⊓ E n) D
    (fun _ _ h => inf_le_inf_left _ (E_mono h)) (by rw [E_zero, inf_bot_eq]) ?_ hD hdisj hstep
  refine le_antisymm (iSup_le fun _ => inf_le_left) fun b hb => ?_
  obtain ⟨N, hN⟩ := hfin b hb
  exact le_iSup (fun n => K ⊓ E n) N ⟨hb, hN⟩

/-- The coordinate projection onto `{i | N ≤ i}`. -/
noncomputable def proj (N : ℕ) : Module.End ℚ (ℕ →₀ ℚ) where
  toFun w := w.filter (N ≤ ·)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem proj_apply (N : ℕ) (w : ℕ →₀ ℚ) (i : ℕ) :
    proj N w i = if N ≤ i then w i else 0 :=
  Finsupp.filter_apply _ _ _

theorem proj_mem (N : ℕ) : proj N ∈ R_222Sub := by
  refine ⟨fun i j hji => ?_, 1, N, fun i hi w => ?_⟩
  · rw [entry_def, proj_apply, Finsupp.single_eq_of_ne' hji.ne]
    split_ifs <;> rfl
  · simp [proj_apply, hi]

end R_222.P70R

open R_222.P70R EndFinsupp MulOpposite in
/-- **`RING_000222` is right hereditary**: every right ideal is projective. -/
@[dart_ring_property]
theorem P_70_right_R_222 : P_70.right R_222 := by
  classical
  intro K
  by_cases hfin : ∀ b ∈ K, ∃ N, b ∈ E N
  · exact projective_of_finRows K hfin
  push Not at hfin
  obtain ⟨b₀, hb₀K, hb₀⟩ := hfin
  obtain ⟨-, c, N, hcN⟩ := (unop b₀).property
  have hc : c ≠ 0 := by
    rintro rfl
    exact hb₀ N fun i hi w => by rw [← zero_mul (w i)]; exact hcN i hi w
  have hcN' : ∀ i, N ≤ i → ∀ w, R_222.toEnd b₀.unop w i = c * w i := hcN
  let f : R_222 := mk (proj N) (proj_mem N)
  let x : R_222 := b₀.unop * f
  have hxEnd : ∀ w, R_222.toEnd x w = R_222.toEnd b₀.unop (proj N w) := fun _ => rfl
  let g : Module.End ℚ (ℕ →₀ ℚ) := c⁻¹ • proj N
  have hg : ∀ w i, g w i = if N ≤ i then c⁻¹ * w i else 0 := fun w i => by
    simp only [g, LinearMap.smul_apply, Finsupp.smul_apply, proj_apply, smul_eq_mul]
    split_ifs <;> simp
  have h1 : ∀ b ∈ K, g ∘ₗ R_222.toEnd (unop b) ∈ R_222Sub := fun b _ =>
    R_222Sub.mul_mem (R_222Sub.smul_mem (proj_mem N) _) (R_222.toEnd_mem _)
  have hAB : K ⊓ E N ≤ K := inf_le_left
  have hx : op x ∈ K := by
    change op f • b₀ ∈ K
    exact Submodule.smul_mem _ _ hb₀K
  have h2 : ∀ a ∈ K ⊓ E N, g ∘ₗ R_222.toEnd (unop a) = 0 := by
    intro a ha
    refine LinearMap.ext fun w => Finsupp.ext fun i => ?_
    rw [LinearMap.comp_apply, hg, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs with hi
    · rw [(mem_E.mp ha.2) i hi w, mul_zero]
    · rfl
  have h3 : R_222.toEnd x ∘ₗ g ∘ₗ R_222.toEnd x = R_222.toEnd x := by
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply, hxEnd]
    congr 1
    ext j
    rw [proj_apply, proj_apply, hg]
    split_ifs with hj
    · rw [hcN' j hj, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, proj_apply]; simp [hj]
    · rfl
  have h4 : ∀ b (hb : b ∈ K), b - op (x * mk (g ∘ₗ R_222.toEnd (unop b)) (h1 b hb)) ∈ K ⊓ E N := by
    intro b hb
    refine ⟨Submodule.sub_mem _ hb ?_, fun i hi w => ?_⟩
    · change op (mk (g ∘ₗ R_222.toEnd (unop b)) (h1 b hb)) • (op f • b₀) ∈ K
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hb₀K)
    · change R_222.toEnd (b.unop - x * mk (g ∘ₗ R_222.toEnd (unop b)) (h1 b hb)) w i = 0
      rw [map_sub, map_mul, LinearMap.sub_apply, Finsupp.sub_apply, mul_apply_eq_comp,
        hxEnd]
      change R_222.toEnd b.unop w i - R_222.toEnd b₀.unop (proj N (g (R_222.toEnd b.unop w))) i
        = 0
      rw [hcN' i hi, proj_apply, hg]
      simp [hi, hc]
  obtain ⟨hDp, hdisj, hsup⟩ := step (K ⊓ E N) K hAB x hx g h1 h2 h3 h4
  let Qn : ℕ → Submodule R_222ᵐᵒᵖ R_222ᵐᵒᵖ := fun n => match n with
    | 0 => K ⊓ E N
    | _ + 1 => K
  let D : ℕ → Submodule R_222ᵐᵒᵖ R_222ᵐᵒᵖ := fun n => match n with
    | 0 => R_222ᵐᵒᵖ ∙ op x
    | _ + 1 => ⊥
  refine projective_of_nat_chain K Qn D (monotone_nat_of_le_succ fun n => ?_)
    (projective_of_finRows _ fun b hb => ⟨N, hb.2⟩) ?_ (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · cases n with
    | zero => exact hAB
    | succ n => exact le_rfl
  · refine le_antisymm (iSup_le fun n => ?_) (le_iSup Qn 1)
    cases n with
    | zero => exact hAB
    | succ n => exact le_rfl
  · cases n with
    | zero => exact hDp
    | succ n => exact Module.Projective.of_free
  · cases n with
    | zero => exact hdisj
    | succ n => exact disjoint_bot_right
  · cases n with
    | zero => exact hsup
    | succ n => exact sup_bot_eq K


open EndFinsupp

/-! ## `RING_000222` is not left hereditary

The left ideal `I ⊆ R_222` of matrices with only finitely many nonzero rows (the elements with
scalar part `0`) is not projective.

Suppose `s : I → (I →₀ R)` splits `Finsupp.linearCombination R id`, so that every `y ∈ I` is
`∑_p s(y)(p) p` with finitely many nonzero terms. For a row vector `w`, let `y_w = e₀ ⊗ w` (the
matrix whose only nonzero row is row `0`, equal to `w`) and `T_p(w) = s(y_w)(p) · p`.

* If `p` has all rows `≥ k` zero and `w` vanishes in columns `< k`, then `T_p(w) = 0`: writing
  `y_w = E_{0k} · (e_k ⊗ w)`, `R`-linearity of `s` gives `T_p(w) = E_{0k} z p` with `z ∈ R` upper
  triangular, and `(z (p v))_k = 0` because `p v` is supported below `k`.
* So `T_p(w)` depends only on finitely many coordinates of `w`, and `T_p(e_n) ≠ 0` forces `p` to
  have a nonzero row `≥ n`.  Choosing for every `n` some `p_n` with `T_{p_n}(e_n) ≠ 0`, the sets
  `U_m = {b ∈ Bool^ℕ | ∃ n ≥ m, T_{p_n}(b) ≠ 0}` are open and dense in the Cantor space, so by
  Baire some `b` lies in all of them; then infinitely many distinct `p_n` lie in the finite support
  of `s(y_b)`, a contradiction.

This replaces the explicit diagonal construction of DART's informal argument by the Baire category
theorem for `ℕ → Bool`. -/

namespace R_222.P70L

/-- The matrix `e_k ⊗ w` whose only nonzero row is row `k`, equal to `w`. -/
noncomputable def rowMat (k : ℕ) (w : ℕ → ℚ) : Module.End ℚ (ℕ →₀ ℚ) :=
  (Finsupp.linearCombination ℚ w).smulRight (Finsupp.single k (1 : ℚ))

theorem rowMat_apply (k : ℕ) (w : ℕ → ℚ) (v : ℕ →₀ ℚ) :
    rowMat k w v = Finsupp.linearCombination ℚ w v • Finsupp.single k (1 : ℚ) := rfl

theorem rowMat_apply_of_ne {k i : ℕ} (h : k ≠ i) (w : ℕ → ℚ) (v : ℕ →₀ ℚ) :
    rowMat k w v i = 0 := by
  rw [rowMat_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne' h, smul_zero]

theorem rowMat_mem {k : ℕ} {w : ℕ → ℚ} (hw : ∀ j < k, w j = 0) : rowMat k w ∈ R_222Sub := by
  refine ⟨fun i j hji => ?_, 0, k + 1, fun i hi v => ?_⟩
  · rw [entry_def]
    by_cases hik : k = i
    · subst hik
      rw [rowMat_apply, Finsupp.smul_apply, Finsupp.linearCombination_single, hw j hji,
        smul_zero, zero_smul]
    · exact rowMat_apply_of_ne hik w _
  · rw [rowMat_apply_of_ne (by omega), zero_mul]

theorem E_mem (k : ℕ) : rankOne k (Finsupp.single 0 (1 : ℚ)) ∈ R_222Sub :=
  ⟨rankOne_single_mem_R_176Sub' (Nat.zero_le k), 0, 1, fun i hi v => by
    rw [rankOne_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne' (by omega), smul_zero,
      zero_mul]⟩

/-- The left ideal of elements of `R_222` with only finitely many nonzero rows. -/
noncomputable def Iid : Ideal R_222 where
  carrier := {f | ∃ n : ℕ, ∀ i, n ≤ i → ∀ v, R_222.toEnd f v i = 0}
  add_mem' := by
    rintro f g ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun i hi v => ?_⟩
    rw [map_add, LinearMap.add_apply, Finsupp.add_apply, hn i (le_of_max_le_left hi),
      hm i (le_of_max_le_right hi), add_zero]
  zero_mem' := ⟨0, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨n, hn⟩
    obtain ⟨-, c₀, m, hm⟩ := R_222.toEnd_mem c
    refine ⟨max n m, fun i hi v => ?_⟩
    rw [smul_eq_mul, map_mul, mul_apply_eq_comp, hm i (le_of_max_le_right hi), hn i (le_of_max_le_left hi), mul_zero]

theorem mem_Iid {f : R_222} : f ∈ Iid ↔ ∃ n : ℕ, ∀ i, n ≤ i → ∀ v, R_222.toEnd f v i = 0 :=
  Iff.rfl

/-- `e_k ⊗ w` as an element of `R_222` (for `w` vanishing below `k`). -/
noncomputable def rowElt (k : ℕ) (w : ℕ → ℚ) (hw : ∀ j < k, w j = 0) : R_222 :=
  ⟨rowMat k w, rowMat_mem hw⟩

/-- The matrix unit `E_{0k}` as an element of `R_222`. -/
noncomputable def E (k : ℕ) : R_222 := ⟨rankOne k (Finsupp.single 0 (1 : ℚ)), E_mem k⟩

theorem rowElt_mem_Iid {k : ℕ} {w : ℕ → ℚ} (hw : ∀ j < k, w j = 0) : rowElt k w hw ∈ Iid :=
  mem_Iid.mpr ⟨k + 1, fun _ hi v => rowMat_apply_of_ne (by omega) w v⟩

/-- `e_k ⊗ w` as an element of `I`. -/
noncomputable def rowI (k : ℕ) (w : ℕ → ℚ) (hw : ∀ j < k, w j = 0) : Iid :=
  ⟨rowElt k w hw, rowElt_mem_Iid hw⟩

/-- `y w = e₀ ⊗ w ∈ I`. -/
noncomputable def y (w : ℕ → ℚ) : Iid :=
  rowI 0 w fun _ h => absurd h (Nat.not_lt_zero _)

theorem y_sub (w w' : ℕ → ℚ) : y (w - w') = y w - y w' := by
  refine Subtype.ext (Subtype.ext (LinearMap.ext fun v => ?_))
  change rowMat 0 (w - w') v = rowMat 0 w v - rowMat 0 w' v
  simp only [rowMat_apply, Finsupp.linearCombination_apply, ← sub_smul, ← Finsupp.sum_sub]
  congr 1
  refine Finsupp.sum_congr fun j _ => ?_
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, Pi.sub_apply, mul_sub]

theorem y_eq_smul {k : ℕ} {w : ℕ → ℚ} (hw : ∀ j < k, w j = 0) :
    y w = E k • rowI k w hw := by
  refine Subtype.ext (Subtype.ext (LinearMap.ext fun v => ?_))
  change rowMat 0 w v = rankOne k (Finsupp.single 0 (1 : ℚ)) (rowMat k w v)
  rw [rankOne_apply, rowMat_apply, rowMat_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

section

variable (s : Iid →ₗ[R_222] Iid →₀ R_222)

/-- `T_p(w) = s(y_w)(p) · p`. -/
noncomputable def T (p : Iid) (w : ℕ → ℚ) : R_222 := s (y w) p * (p : R_222)

theorem T_sub (p : Iid) (w w' : ℕ → ℚ) : T s p (w - w') = T s p w - T s p w' := by
  simp only [T, y_sub, map_sub, Finsupp.sub_apply, sub_mul]

theorem T_eq_zero {p : Iid} {k : ℕ}
    (hk : ∀ i, k ≤ i → ∀ v, R_222.toEnd (p : R_222) v i = 0)
    {w : ℕ → ℚ} (hw : ∀ j < k, w j = 0) : T s p w = 0 := by
  rw [T, y_eq_smul hw, map_smul, Finsupp.smul_apply, smul_eq_mul]
  set z : R_222 := s (rowI k w hw) p
  refine R_222.toEnd_injective (LinearMap.ext fun v => ?_)
  rw [map_zero, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  change rankOne k (Finsupp.single 0 (1 : ℚ)) (R_222.toEnd z (R_222.toEnd (p : R_222) v)) = 0
  rw [rankOne_apply]
  have : R_222.toEnd z (R_222.toEnd (p : R_222) v) k = 0 := by
    refine apply_eq_zero_of_forall _ _ k fun j hj => ?_
    have hjk : j < k := by
      by_contra h
      exact Finsupp.mem_support_iff.mp hj (hk j (not_lt.mp h) v)
    exact (R_222.toEnd_mem z).1 k j hjk
  rw [this, zero_smul]

theorem T_ne_zero_mem {p : Iid} {w : ℕ → ℚ} (h : T s p w ≠ 0) : p ∈ (s (y w)).support := by
  rw [Finsupp.mem_support_iff]
  intro h0
  exact h (by rw [T, h0, zero_mul])

end

/-- The left ideal `I` is not projective. -/
theorem not_projective_Iid : ¬ Module.Projective R_222 Iid := by
  intro hP
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hP
  -- a row bound for every element of `I`
  choose N hN using fun p : Iid => p.property
  -- the indicator vectors
  let ind : ℕ → ℕ → ℚ := fun n j => if j = n then 1 else 0
  have hy_ind : ∀ n, ∃ p : Iid, T s p (ind n) ≠ 0 := by
    intro n
    by_contra hcon
    push Not at hcon
    have hsum := LinearMap.congr_fun hs (y (ind n))
    rw [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.linearCombination_apply,
      Finsupp.sum] at hsum
    have h0 : y (ind n) = 0 := by
      rw [← hsum]
      refine Finset.sum_eq_zero fun p _ => Subtype.ext ?_
      simpa [T] using hcon p
    have := congrArg (fun q : Iid => R_222.toEnd (q : R_222) (Finsupp.single n 1) 0) h0
    change rowMat 0 (ind n) (Finsupp.single n 1) 0 = 0 at this
    simp [rowMat_apply, ind, Finsupp.linearCombination_single] at this
  choose P hP using hy_ind
  have hNP : ∀ n, n < N (P n) := by
    intro n
    by_contra h
    refine hP n (T_eq_zero s (hN (P n)) fun j hj => ?_)
    change (if j = n then (1 : ℚ) else 0) = 0
    rw [ite_eq_right_iff]
    omega
  -- the Cantor-space argument
  let wb : (ℕ → Bool) → ℕ → ℚ := fun b j => if b j then 1 else 0
  have hopen : ∀ p : Iid, IsOpen {b : ℕ → Bool | T s p (wb b) ≠ 0} := by
    intro p
    refine isOpen_iff_forall_mem_open.mpr fun b hb => ⟨PiNat.cylinder b (N p), fun b' hb' => ?_,
      PiNat.isOpen_cylinder _ b (N p), PiNat.self_mem_cylinder b (N p)⟩
    have heq : T s p (wb b' - wb b) = 0 := T_eq_zero s (hN p) fun j hj => by
      simp [wb, PiNat.mem_cylinder_iff.mp hb' j hj]
    rw [T_sub, sub_eq_zero] at heq
    change T s p (wb b') ≠ 0
    rw [heq]
    exact hb
  let U : ℕ → Set (ℕ → Bool) := fun m => ⋃ n, ⋃ (_ : m ≤ n), {b | T s (P n) (wb b) ≠ 0}
  have hUo : ∀ m, IsOpen (U m) := fun m => isOpen_iUnion fun n => isOpen_iUnion fun _ =>
    hopen (P n)
  have hUd : ∀ m, Dense (U m) := by
    intro m
    refine (PiNat.isTopologicalBasis_cylinders _).dense_iff.mpr ?_
    rintro _ ⟨b, L, rfl⟩ -
    set n := max m L
    let b₀ := Function.update b n false
    let b₁ := Function.update b n true
    have hdiff : wb b₁ - wb b₀ = ind n := by
      funext j
      by_cases hj : j = n
      · subst hj; simp [wb, b₀, b₁, ind]
      · simp [wb, b₀, b₁, ind, hj]
    have hT : T s (P n) (wb b₁) - T s (P n) (wb b₀) ≠ 0 := by
      rw [← T_sub, hdiff]
      exact hP n
    have hmem : ∀ c : Bool, Function.update b n c ∈ PiNat.cylinder b L := fun c =>
      PiNat.mem_cylinder_iff.mpr fun i hi => Function.update_of_ne (by omega) _ _
    by_cases h₀ : T s (P n) (wb b₀) = 0
    · refine ⟨b₁, hmem true, Set.mem_iUnion₂.mpr ⟨n, le_max_left _ _, ?_⟩⟩
      intro h₁
      exact hT (by rw [h₁, h₀, sub_zero])
    · exact ⟨b₀, hmem false, Set.mem_iUnion₂.mpr ⟨n, le_max_left _ _, h₀⟩⟩
  obtain ⟨b, hb⟩ := (dense_iInter_of_isOpen_nat hUo hUd).nonempty
  rw [Set.mem_iInter] at hb
  set B := (s (y (wb b))).support.sup N
  obtain ⟨n, hBn, hn⟩ := Set.mem_iUnion₂.mp (hb B)
  have hmem := T_ne_zero_mem s hn
  have := Finset.le_sup (f := N) hmem
  have := hNP n
  omega

end R_222.P70L

/-- `RING_000222` is not left hereditary: the left ideal of finite-row matrices is not
projective. -/
@[dart_ring_property]
theorem not_P_70_left_R_222 : ¬ P_70.left R_222 := fun h =>
  R_222.P70L.not_projective_Iid (h R_222.P70L.Iid)

end DartLean
