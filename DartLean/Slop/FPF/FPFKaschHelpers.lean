module

public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.Slop.Injectivity.MininjectiveHelpers
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.RingProperties.P_81.Def

@[expose] public section

universe u

namespace DartLean

/-! # Semilocal, left FPF, right Kasch rings are left self-injective

Left-handed: "FPF" is `P_79.left`, the conclusion is
`Module.Injective R R`, and "right Kasch" enters elementwise as `KaschElems R`: every maximal
right ideal `𝔪` (a maximal left ideal of `Rᵐᵒᵖ`) is the right annihilator `r(y)` of some `y`.

* `W = l(J)` (`lAnnJ`); right Kasch gives `r(W) ⊆ J` (`mem_jacobson_of_lAnnJ_mul`).
* **Lemma 1, left twin** (`eq_bot_of_disjoint_lAnnJ`): left FPF makes `R ⧸ C ⊕ R ⧸ W` a
  generator for an ideal `C` with `C ∩ W = 0`; its trace lies in `r(C) + J`, so `C = 0`.
* `IsPrimMod e`: `e` is idempotent modulo `J` and `ē R̄` is a simple right `R̄`-module.  Every
  maximal right ideal has a complement of this form (`exists_isPrimMod`), and finitely many such
  `eᵢ` generate `R` modulo `J` as a two-sided ideal (`exists_prim_family`).
* **Uniformity** (`exists_mul_eq_mul`): for `IsPrimMod e`, the left module
  `P_e = {w ∈ W : w e = w}` is uniform.  The left ideals `L_p = R p + ∑ R p (e r - e r e)` have
  `r(L_p) ⊆ T_e = {x : e R x ⊆ J}`, a proper ideal, so left FPF makes `R ⧸ L_a ⊕ R ⧸ L_b`
  unfaithful; a nonzero `c` with `c R ⊆ L_a ∩ L_b` has `c s e ≠ 0` for some `s` (an element `u`
  with `e r u ≡ e r` and `u ∈ R e R + J` is the right identity on `R e R` modulo `J`), and
  `L_p e ⊆ R p`.
* **(FD)** (`hasUniformFaithfulData`): the modules `R ⧸ Lᵢ` with `Lᵢ` maximal subject to
  `Lᵢ ∩ W = {w ∈ W : w eᵢ = 0}` are uniform and their product is faithful.
* **Ω** (`injective_of_kaschElems`): for an essential f.g. extension `j : R ↪ M`, the right ideal
  `I = {g (j 1)}` satisfies `I + J = R`; otherwise a Kasch element `y` of a maximal right ideal
  `𝔪 ⊇ I + J` lies in some `P_e`, and Theorem Δ\* (`FPFDeltaStar.exists_ker_le`, through the
  uniform injective hull of `R y`) gives `γ : M → R` with `γ (j y) ≠ 0`, while
  `γ (j y) = y γ (j 1) = 0`.  So some `g` has `g (j 1) = 1`: `R` is left self-injective
  (`FPFDeltaStar.injective_of_forall_retraction`).
-/

namespace FPFKasch

open MulOpposite FPFDeltaStar

variable {R : Type u} [Ring R]

/-! ### The left annihilator of `J` -/

/-- `W = l(J)`, as a left ideal (it is two-sided, `mul_mem_lAnnJ`). -/
def lAnnJ (R : Type u) [Ring R] : Ideal R where
  carrier := {w | ∀ j ∈ Ring.jacobson R, w * j = 0}
  add_mem' {a b} ha hb j hj := by rw [add_mul, ha j hj, hb j hj, add_zero]
  zero_mem' j _ := zero_mul j
  smul_mem' c w hw j hj := by rw [smul_eq_mul, mul_assoc, hw j hj, mul_zero]

theorem mem_lAnnJ {w : R} : w ∈ lAnnJ R ↔ ∀ j ∈ Ring.jacobson R, w * j = 0 := Iff.rfl

theorem mul_mem_lAnnJ {w : R} (hw : w ∈ lAnnJ R) (r : R) : w * r ∈ lAnnJ R := fun j hj => by
  rw [mul_assoc]; exact hw _ (Ideal.mul_mem_left _ r hj)

/-! ### Right Kasch, elementwise -/

/-- **Right Kasch, elementwise**: every maximal right ideal `𝔪` (a maximal left ideal of `Rᵐᵒᵖ`)
is `r(y) = {z | y z = 0}` for some `y`. -/
def KaschElems (R : Type u) [Ring R] : Prop :=
  ∀ m : Ideal Rᵐᵒᵖ, m.IsMaximal → ∃ y : R, ∀ z : R, y * z = 0 ↔ op z ∈ m

theorem kaschElems_of_P_81_right (h : P_81.right R) : KaschElems R := by
  intro m hm
  obtain ⟨k, -, hk⟩ := MinInjKasch.exists_kasch_elem (R := Rᵐᵒᵖ) h hm
  refine ⟨k.unop, fun z => ?_⟩
  rw [← hk (op z), ← op_inj (α := R), op_mul, op_unop, op_zero]

/-- Elements of the Jacobson radical lie in every maximal right ideal. -/
theorem op_mem_of_mem_jacobson {m : Ideal Rᵐᵒᵖ} (hm : m.IsMaximal) {j : R}
    (hj : j ∈ Ring.jacobson R) : op j ∈ m := by
  have : m.IsMaximal := hm
  exact Ring.jacobson_le_of_isMaximal m
    (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj)

/-- A Kasch element `y` of `𝔪` is killed by `J` on the right: `y ∈ W`. -/
theorem mem_lAnnJ_of_kasch {m : Ideal Rᵐᵒᵖ} (hm : m.IsMaximal) {y : R}
    (hy : ∀ z : R, y * z = 0 ↔ op z ∈ m) : y ∈ lAnnJ R := fun j hj =>
  (hy j).mpr (op_mem_of_mem_jacobson hm hj)

/-- **`r(W) ⊆ J` under right Kasch.**  If `b ∉ J`, some maximal right ideal `𝔪` misses `b`, and
its Kasch element `y ∈ W` has `y b ≠ 0`. -/
theorem mem_jacobson_of_lAnnJ_mul (hK : KaschElems R) {b : R}
    (hb : ∀ w ∈ lAnnJ R, w * b = 0) : b ∈ Ring.jacobson R := by
  rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, Ring.jacobson_eq_sInf_isMaximal,
    Submodule.mem_sInf]
  intro m hm
  obtain ⟨y, hy⟩ := hK m hm
  exact (hy b).mp (hb y (mem_lAnnJ_of_kasch hm hy))

/-! ### The trace of a generator -/

/-- **The trace of a f.g. faithful module is `R`** (left FPF): if every map `N → R` lands in the
left ideal `S`, then `1 ∈ S`. -/
theorem one_mem_of_trace (hfpf : P_79.{u}.left R) {N : Type u} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [FaithfulSMul R N] (S : Ideal R)
    (hS : ∀ (h : N →ₗ[R] R) (x : N), h x ∈ S) : (1 : R) ∈ S := by
  obtain ⟨n, G, hG⟩ := hfpf N inferInstance inferInstance
  obtain ⟨v, hv⟩ := hG 1
  rw [← hv, ← Finset.univ_sum_single v, map_sum]
  exact S.sum_mem fun k _ => hS (G ∘ₗ LinearMap.single R (fun _ => N) k) (v k)

/-- A map out of `R ⧸ L` is right multiplication by the image `a` of `1`, and `L a = 0`. -/
theorem apply_mk_eq_mul {L : Ideal R} (h : (R ⧸ L) →ₗ[R] R) (r : R) :
    h (Submodule.Quotient.mk r) = r * h (Submodule.Quotient.mk 1) := by
  rw [← smul_eq_mul, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

theorem mul_apply_mk_one_eq_zero {L : Ideal R} (h : (R ⧸ L) →ₗ[R] R) {c : R} (hc : c ∈ L) :
    c * h (Submodule.Quotient.mk 1) = 0 := by
  rw [← apply_mk_eq_mul, (Submodule.Quotient.mk_eq_zero L).mpr hc, map_zero]

/-- A map `R ⧸ L₁ × R ⧸ L₂ → R` lands in any left ideal `S` containing `r(L₁)` and `r(L₂)`. -/
theorem apply_mem_of_prod {L₁ L₂ S : Ideal R}
    (h₁ : ∀ a : R, (∀ c ∈ L₁, c * a = 0) → a ∈ S) (h₂ : ∀ a : R, (∀ c ∈ L₂, c * a = 0) → a ∈ S)
    (h : (R ⧸ L₁) × (R ⧸ L₂) →ₗ[R] R) (x : (R ⧸ L₁) × (R ⧸ L₂)) : h x ∈ S := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨r₁, rfl⟩ := Submodule.Quotient.mk_surjective L₁ x₁
  obtain ⟨r₂, rfl⟩ := Submodule.Quotient.mk_surjective L₂ x₂
  have hx : h (Submodule.Quotient.mk r₁, Submodule.Quotient.mk r₂) =
      (h ∘ₗ LinearMap.inl R _ _) (Submodule.Quotient.mk r₁) +
        (h ∘ₗ LinearMap.inr R _ _) (Submodule.Quotient.mk r₂) := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, LinearMap.inl_apply,
      LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  rw [hx, apply_mk_eq_mul, apply_mk_eq_mul (L := L₂)]
  exact S.add_mem (S.mul_mem_left _ (h₁ _ fun c hc => mul_apply_mk_one_eq_zero _ hc))
    (S.mul_mem_left _ (h₂ _ fun c hc => mul_apply_mk_one_eq_zero _ hc))

/-- **Lemma 1, left twin, under right Kasch** (Lemma 2.2(2)):
over a left FPF, right Kasch ring every ideal `C` with `C ∩ W = 0` is zero.  The faithful module
`R ⧸ C × R ⧸ W` is a generator, its trace lies in `r(C) + r(W) ⊆ r(C) + J`, so `r(C)` contains a
unit. -/
theorem eq_zero_of_disjoint_lAnnJ (hfpf : P_79.{u}.left R) (hK : KaschElems R) (C : Ideal R)
    (hCr : ∀ c ∈ C, ∀ r : R, c * r ∈ C) (hCW : ∀ c ∈ C, c ∈ lAnnJ R → c = 0) :
    ∀ c ∈ C, c = 0 := by
  let rC : Ideal R :=
    { carrier := {a | ∀ c ∈ C, c * a = 0}
      add_mem' := fun ha hb c hc => by rw [mul_add, ha c hc, hb c hc, add_zero]
      zero_mem' := fun c _ => mul_zero c
      smul_mem' := fun r a ha c hc => by
        rw [smul_eq_mul, ← mul_assoc]; exact ha _ (hCr c hc r) }
  have : FaithfulSMul R ((R ⧸ C) × (R ⧸ lAnnJ R)) := ⟨fun {r₁ r₂} h => by
    have h1 := h (Submodule.Quotient.mk 1, Submodule.Quotient.mk 1)
    simp only [Prod.smul_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Prod.mk.injEq, Submodule.Quotient.eq] at h1
    exact sub_eq_zero.mp (hCW _ h1.1 h1.2)⟩
  have h1 := one_mem_of_trace hfpf (rC ⊔ Ring.jacobson R)
    (apply_mem_of_prod (fun a ha => Ideal.mem_sup_left ha)
      (fun a ha => Ideal.mem_sup_right (mem_jacobson_of_lAnnJ_mul hK ha)))
  obtain ⟨a, ha, j, hj, haj⟩ := Submodule.mem_sup.mp h1
  obtain ⟨b, hb⟩ := (isUnit_of_one_sub_mem (a := a) (by
    rw [← haj, add_sub_cancel_left]; exact hj)).exists_right_inv
  intro c hc
  calc c = c * a * b := by rw [mul_assoc, hb, mul_one]
    _ = 0 := by rw [ha c hc, zero_mul]

/-! ### Primitive idempotents modulo `J` -/

/-- `e` is idempotent modulo `J` and `ē R̄` is a simple right `R̄`-module (elementwise: every
`ē z̄ ≠ 0` generates `ē`). -/
def IsPrimMod (e : R) : Prop :=
  e * e - e ∈ Ring.jacobson R ∧
    ∀ z : R, e * z ∉ Ring.jacobson R → ∃ t : R, e * z * t - e ∈ Ring.jacobson R

/-- Every maximal right ideal `𝔪` of a semilocal ring has a "primitive" complement: some `e` with
`IsPrimMod e` and `1 - e ∈ 𝔪`. -/
theorem exists_isPrimMod (h24 : P_24 R) {m : Ideal Rᵐᵒᵖ} (hm : m.IsMaximal) :
    ∃ e : R, IsPrimMod e ∧ op (1 - e) ∈ m := by
  obtain ⟨f, hfm, hff, hfix⟩ := MinInjKasch.exists_idem_mod_jacobson (P_24.symmetric h24) m
  set φ := f.unop with hφ
  have hJ : ∀ x : R, x ∈ Ring.jacobson R ↔ op x ∈ Ring.jacobson Rᵐᵒᵖ := fun x =>
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.symm
  have hφφ : φ * φ - φ ∈ Ring.jacobson R := by
    rw [hJ, op_sub, op_mul, hφ, op_unop]; exact hff
  have hfx : ∀ x : R, op x ∈ m → x - φ * x ∈ Ring.jacobson R := fun x hx => by
    rw [hJ, op_sub, op_mul, hφ, op_unop]; exact hfix _ hx
  have hee : (1 - φ) * (1 - φ) - (1 - φ) = φ * φ - φ := by noncomm_ring
  refine ⟨1 - φ, ⟨by rw [hee]; exact hφφ, fun z hz => ?_⟩, by
    rw [sub_sub_cancel, hφ, op_unop]; exact hfm⟩
  -- `op ((1 - φ) z) ∉ m`
  have hnot : op ((1 - φ) * z) ∉ m := fun h => hz (by
    have h1 := hfx _ h
    have h2 : φ * ((1 - φ) * z) = -((φ * φ - φ) * z) := by noncomm_ring
    have h4 : φ * ((1 - φ) * z) ∈ Ring.jacobson R := by
      rw [h2]; exact neg_mem (Ideal.mul_mem_right _ _ hφφ)
    have := Ideal.add_mem _ h1 h4
    rwa [sub_add_cancel] at this)
  have htop : m ⊔ Ideal.span {op ((1 - φ) * z)} = ⊤ :=
    hm.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hnot (h ▸ Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self _)))
  have h1 : (1 : Rᵐᵒᵖ) ∈ m ⊔ Ideal.span {op ((1 - φ) * z)} := htop ▸ Submodule.mem_top
  obtain ⟨μ, hμ, w, hw, hμw⟩ := Submodule.mem_sup.mp h1
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hw
  refine ⟨s.unop, ?_⟩
  have hμ' : μ.unop - φ * μ.unop ∈ Ring.jacobson R := hfx _ (by rw [op_unop]; exact hμ)
  have h1' : μ.unop + (1 - φ) * z * s.unop = 1 := by
    have := congrArg unop hμw
    simpa [unop_add, unop_mul] using this
  have e : (1 - φ) * z * s.unop - (1 - φ) =
      -((μ.unop - φ * μ.unop) + ((φ * φ - φ) * z * s.unop)) +
        (1 - φ) * (μ.unop + (1 - φ) * z * s.unop - 1) := by noncomm_ring
  rw [e, h1', sub_self, mul_zero, add_zero]
  exact neg_mem (Ideal.add_mem _ hμ'
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hφφ)))

/-- **Finitely many primitive idempotents generate `R` modulo `J`** as a two-sided ideal:
`1 ≡ ∑ cᵢ eᵢ tᵢ (mod J)`.  Otherwise the two-sided ideal `∑ R e R + J` lies in a maximal right
ideal `𝔪`, which contains the primitive complement `e` of itself (`exists_isPrimMod`). -/
theorem exists_prim_family (h24 : P_24 R) :
    ∃ (n : ℕ) (e c t : Fin n → R), (∀ i, IsPrimMod (e i)) ∧
      1 - ∑ i, c i * e i * t i ∈ Ring.jacobson R := by
  classical
  let S : Set R := {x | ∃ e t : R, IsPrimMod e ∧ x = e * t}
  have hSr : ∀ x ∈ Submodule.span R S, ∀ r : R, x * r ∈ Submodule.span R S := by
    intro x hx r
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, t, he, rfl⟩ := hx
      exact Submodule.subset_span ⟨e, t * r, he, by rw [mul_assoc]⟩
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Submodule.smul_mem _ a hx
  set T := Submodule.span R S ⊔ Ring.jacobson R with hT
  have hTr : ∀ x ∈ T, ∀ r : R, x * r ∈ T := by
    intro x hx r
    obtain ⟨a, ha, j, hj, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_mul]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hSr a ha r))
      (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ hj))
  have h1 : (1 : R) ∈ T := by
    by_contra h1
    let T' : Ideal Rᵐᵒᵖ :=
      { carrier := {z | z.unop ∈ T}
        add_mem' := fun ha hb => T.add_mem ha hb
        zero_mem' := T.zero_mem
        smul_mem' := fun s z hz => by
          change (s * z).unop ∈ T
          rw [unop_mul]; exact hTr _ hz _ }
    have hT' : T' ≠ ⊤ := fun h => h1 (by
      have : (1 : Rᵐᵒᵖ) ∈ T' := h ▸ Submodule.mem_top
      exact this)
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal T' hT'
    obtain ⟨e, he, he1⟩ := exists_isPrimMod h24 hm
    have heT : op e ∈ m := hle (show e ∈ T from
      Submodule.mem_sup_left (Submodule.subset_span ⟨e, 1, he, (mul_one e).symm⟩))
    exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by
      have := m.add_mem he1 heT
      rwa [← op_add, sub_add_cancel, op_one] at this))
  obtain ⟨s, hs, j, hj, hsj⟩ := Submodule.mem_sup.mp h1
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hs
  choose e t he het using fun i => (g i).property
  refine ⟨n, e, f, t, he, ?_⟩
  have : ∑ i, f i * e i * t i = s := by
    rw [← hfg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [het i, smul_eq_mul, mul_assoc]
  rw [this, ← hsj, add_sub_cancel_left]
  exact hj

/-- **(I0), block-free**: an element `w ∈ W` with `w R eᵢ = 0` for a generating family is `0`. -/
theorem eq_zero_of_forall_mul_mul {n : ℕ} {e c t : Fin n → R}
    (hsum : 1 - ∑ i, c i * e i * t i ∈ Ring.jacobson R) {w : R} (hw : w ∈ lAnnJ R)
    (h : ∀ i s, w * s * e i = 0) : w = 0 := by
  calc w = w * (∑ i, c i * e i * t i) + w * (1 - ∑ i, c i * e i * t i) := by
          rw [← mul_add, add_sub_cancel, mul_one]
    _ = 0 := by
      rw [hw _ hsum, add_zero, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [← mul_assoc, ← mul_assoc, h i (c i), zero_mul]

/-! ### Uniformity: `P_e = {w ∈ W : w e = w}` is uniform -/

section LemmaU

variable {e : R} (he : IsPrimMod e)
include he

/-- `a ↦ a z` is injective on `ē R̄` for `0 ≠ a ∈ P_e`. -/
theorem mem_jacobson_of_mul_eq_zero {a : R} (ha : a ∈ lAnnJ R) (hae : a * e = a) (ha0 : a ≠ 0)
    {z : R} (h : a * z = 0) : e * z ∈ Ring.jacobson R := by
  by_contra hz
  obtain ⟨t, ht⟩ := he.2 z hz
  apply ha0
  calc a = a * (e * z * t) - a * (e * z * t - e) := by rw [mul_sub, sub_sub_cancel, hae]
    _ = 0 := by
      rw [ha _ ht, sub_zero, ← mul_assoc, ← mul_assoc, hae, h, zero_mul]

/-- `L_p = R p + ∑ R p (e r - e r e)`. -/
def lIdeal (e p : R) : Ideal R :=
  Ideal.span ({p} ∪ Set.range fun r => p * (e * r - e * r * e))

omit he in
theorem lIdeal_le_lAnnJ {p : R} (hp : p ∈ lAnnJ R) : lIdeal e p ≤ lAnnJ R := by
  rw [lIdeal, Ideal.span_le]
  rintro x (rfl | ⟨r, rfl⟩)
  · exact hp
  · exact mul_mem_lAnnJ hp _

theorem exists_mul_eq_of_mem_lIdeal {p : R} (hp : p ∈ lAnnJ R) (hpe : p * e = p) {x : R}
    (hx : x ∈ lIdeal e p) : ∃ d : R, x * e = d * p := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨r, rfl⟩
    · exact ⟨1, by rw [hpe, one_mul]⟩
    · refine ⟨0, ?_⟩
      have : p * (e * r - e * r * e) * e = -(p * (e * r) * (e * e - e)) := by noncomm_ring
      rw [this, mul_mem_lAnnJ hp _ _ he.1, neg_zero, zero_mul]
  | zero => exact ⟨0, by rw [zero_mul, zero_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁⟩ := hx; obtain ⟨d₂, h₂⟩ := hy
    exact ⟨d₁ + d₂, by rw [add_mul, h₁, h₂, add_mul]⟩
  | smul a x _ hx =>
    obtain ⟨d, h⟩ := hx
    exact ⟨a * d, by rw [smul_eq_mul, mul_assoc, h, mul_assoc]⟩

/-- The right annihilator of `L_p` lies in `T_e = {x : e R x ⊆ J}`. -/
theorem mem_of_rAnn_lIdeal {p : R} (hp : p ∈ lAnnJ R) (hpe : p * e = p) (hp0 : p ≠ 0) {x : R}
    (hx : ∀ c ∈ lIdeal e p, c * x = 0) : ∀ r, e * r * x ∈ Ring.jacobson R := by
  have hpx : p * x = 0 := hx p (Ideal.subset_span (Or.inl rfl))
  have hex : e * x ∈ Ring.jacobson R := mem_jacobson_of_mul_eq_zero he hp hpe hp0 hpx
  intro r
  have h2 : p * (e * r - e * r * e) * x = 0 :=
    hx _ (Ideal.subset_span (Or.inr ⟨r, rfl⟩))
  have h3 : p * (r * x) = 0 := by
    have e1 : p * (r * x) = p * (e * r - e * r * e) * x + p * e * r * (e * x) := by
      conv_lhs => rw [← hpe]
      noncomm_ring
    rw [e1, h2, zero_add, mul_mem_lAnnJ (mul_mem_lAnnJ hp e) r _ hex]
  rw [mul_assoc]
  exact mem_jacobson_of_mul_eq_zero he hp hpe hp0 h3

/-- Two nonzero elements of `P_e` have a common nonzero left
multiple. -/
theorem exists_mul_eq_mul (hfpf : P_79.{u}.left R) (h24 : P_24 R) {a b : R} (ha : a ∈ lAnnJ R)
    (hae : a * e = a) (ha0 : a ≠ 0) (hb : b ∈ lAnnJ R) (hbe : b * e = b) (hb0 : b ≠ 0) :
    ∃ c d : R, c * a = d * b ∧ c * a ≠ 0 := by
  let T : Ideal R :=
    { carrier := {x | ∀ r, e * r * x ∈ Ring.jacobson R}
      add_mem' := fun hx hy r => by rw [mul_add]; exact Ideal.add_mem _ (hx r) (hy r)
      zero_mem' := fun r => by rw [mul_zero]; exact Ideal.zero_mem _
      smul_mem' := fun s x hx r => by
        rw [smul_eq_mul, ← mul_assoc, mul_assoc e]; exact hx (r * s) }
  have hT : (1 : R) ∉ T := fun h1 => by
    have := h1 1
    rw [mul_one, mul_one] at this
    exact ha0 (by rw [← hae, ha e this])
  -- `R ⧸ L_a × R ⧸ L_b` is not faithful.
  have hnf : ¬ FaithfulSMul R ((R ⧸ lIdeal e a) × (R ⧸ lIdeal e b)) := fun hF =>
    hT (one_mem_of_trace hfpf T (apply_mem_of_prod
      (fun x hx => mem_of_rAnn_lIdeal he ha hae ha0 hx)
      (fun x hx => mem_of_rAnn_lIdeal he hb hbe hb0 hx)))
  obtain ⟨r₁, r₂, hr, hne⟩ : ∃ r₁ r₂ : R, (∀ m : (R ⧸ lIdeal e a) × (R ⧸ lIdeal e b),
      r₁ • m = r₂ • m) ∧ r₁ ≠ r₂ := by
    by_contra hcon
    push Not at hcon
    exact hnf ⟨fun {r₁ r₂} h => hcon r₁ r₂ h⟩
  set c := r₁ - r₂ with hc
  have hc0 : c ≠ 0 := sub_ne_zero.mpr hne
  have hcs : ∀ s : R, c * s ∈ lIdeal e a ∧ c * s ∈ lIdeal e b := fun s => by
    have h1 := hr (Submodule.Quotient.mk s, Submodule.Quotient.mk s)
    simp only [Prod.smul_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, Prod.mk.injEq,
      Submodule.Quotient.eq] at h1
    rw [hc, sub_mul]
    exact h1
  have hcW : c ∈ lAnnJ R := lIdeal_le_lAnnJ ha (by simpa using (hcs 1).1)
  -- some `c s e ≠ 0`
  obtain ⟨s, hs⟩ : ∃ s, c * s * e ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨f, hfI, -, hfix⟩ := MinInjKasch.exists_idem_mod_jacobson h24
      (Submodule.span R (Set.range fun r => e * r) ⊔ Ring.jacobson R)
    have hspan : ∀ y ∈ Submodule.span R (Set.range fun r => e * r), ∀ s, c * s * y = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨r, rfl⟩ := hx
        intro s
        rw [← mul_assoc, hcon s, zero_mul]
      | zero => intro s; rw [mul_zero]
      | add x y _ _ hx hy => intro s; rw [mul_add, hx s, hy s, add_zero]
      | smul r x _ hx =>
        intro s
        rw [smul_eq_mul, ← mul_assoc, mul_assoc c, hx (s * r)]
    have hcI : ∀ y ∈ Submodule.span R (Set.range fun r => e * r) ⊔ Ring.jacobson R, ∀ s,
        c * s * y = 0 := by
      intro y hy s
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
      rw [mul_add, hspan y₁ hy₁ s, zero_add, mul_mem_lAnnJ hcW s _ hy₂]
    have hmemI : ∀ r, e * r ∈ Submodule.span R (Set.range fun r => e * r) ⊔
        Ring.jacobson R := fun r =>
      Submodule.mem_sup_left (Submodule.subset_span ⟨r, rfl⟩)
    have hfixL : ∀ x ∈ lIdeal e a, x * f = x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | ⟨r, rfl⟩
        · have h := ha _ (hfix e (by simpa using hmemI 1))
          rw [mul_sub, sub_eq_zero, ← mul_assoc, hae] at h
          exact h.symm
        · have hq : e * r - e * r * e ∈ Submodule.span R (Set.range fun r => e * r) ⊔
              Ring.jacobson R := by
            refine Submodule.sub_mem _ (hmemI r) ?_
            rw [mul_assoc]; exact hmemI (r * e)
          have h := ha _ (hfix _ hq)
          rw [mul_sub, sub_eq_zero, ← mul_assoc] at h
          exact h.symm
      | zero => rw [zero_mul]
      | add x y _ _ hx hy => rw [add_mul, hx, hy]
      | smul r x _ hx => rw [smul_eq_mul, mul_assoc, hx]
    apply hc0
    have := hcI f hfI 1
    rwa [mul_one, hfixL c (by simpa using (hcs 1).1)] at this
  obtain ⟨d₁, hd₁⟩ := exists_mul_eq_of_mem_lIdeal he ha hae (hcs s).1
  obtain ⟨d₂, hd₂⟩ := exists_mul_eq_of_mem_lIdeal he hb hbe (hcs s).2
  exact ⟨d₁, d₂, by rw [← hd₁, ← hd₂], by rw [← hd₁]; exact hs⟩

/-- `R y` is uniform for `0 ≠ y ∈ P_e`. -/
theorem isUniformSubmodule_span (hfpf : P_79.{u}.left R) (h24 : P_24 R) {y : R}
    (hy : y ∈ lAnnJ R) (hye : y * e = y) (hy0 : y ≠ 0) :
    IsUniformSubmodule (Ideal.span {y} : Submodule R R) := by
  refine ⟨fun h => hy0 (Ideal.span_singleton_eq_bot.mp h), fun K L hK hL hK0 hL0 => ?_⟩
  obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  obtain ⟨l, hlL, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hK hkK)
  obtain ⟨r', rfl⟩ := Ideal.mem_span_singleton'.mp (hL hlL)
  obtain ⟨c, d, hcd, hc0⟩ := exists_mul_eq_mul he hfpf h24 (Ideal.mul_mem_left _ r hy)
    (by rw [mul_assoc, hye]) hk0 (Ideal.mul_mem_left _ r' hy) (by rw [mul_assoc, hye]) hl0
  intro hKL
  have : c * (r * y) ∈ K ⊓ L := ⟨K.smul_mem c hkK, hcd ▸ L.smul_mem d hlL⟩
  rw [hKL, Submodule.mem_bot] at this
  exact hc0 this

end LemmaU

/-! ### (FD): a faithful product of uniform cyclic modules -/

/-- **(FD) under right Kasch** (Lemma 2.2(2), uniform part).  For a
generating family `eᵢ` (`exists_prim_family`) let `Uᵢ = {w ∈ W : w eᵢ = 0}` and let
`Nᵢ = (R ⧸ Uᵢ) ⧸ Cᵢ` with `Cᵢ` maximal disjoint from the image of `W`.  The image of `W` in `Nᵢ`
is essential and isomorphic to `W eᵢ ⊆ P_{eᵢ}`, so `Nᵢ` is uniform (`exists_mul_eq_mul`); an
element killing every `Nᵢ` generates an ideal meeting `W` only in elements with `w R eᵢ = 0`,
hence (I0) and Lemma 1 make it zero. -/
theorem hasUniformFaithfulData (hfpf : P_79.{u}.left R) (h24 : P_24 R) (hK : KaschElems R) :
    HasUniformFaithfulData R := by
  classical
  obtain ⟨n, e, c, t, he, hsum⟩ := exists_prim_family h24
  let U : Fin n → Ideal R := fun i =>
    { carrier := {w | w ∈ lAnnJ R ∧ w * e i = 0}
      add_mem' := fun ha hb =>
        ⟨(lAnnJ R).add_mem ha.1 hb.1, by rw [add_mul, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨(lAnnJ R).zero_mem, zero_mul _⟩
      smul_mem' := fun r w hw =>
        ⟨(lAnnJ R).smul_mem r hw.1, by rw [smul_eq_mul, mul_assoc, hw.2, mul_zero]⟩ }
  let Wt : ∀ i, Submodule R (R ⧸ U i) := fun i => Submodule.map (U i).mkQ (lAnnJ R)
  choose C hC using fun i => exists_maximal_disjoint (Wt i)
  let N : Fin n → Type u := fun i => (R ⧸ U i) ⧸ C i
  let π : ∀ i, R →ₗ[R] N i := fun i => (C i).mkQ ∘ₗ (U i).mkQ
  have hπ : ∀ i, ∀ w ∈ lAnnJ R, π i w = 0 ↔ w * e i = 0 := by
    intro i w hw
    constructor
    · intro h0
      have hC' : (U i).mkQ w ∈ C i := (Submodule.Quotient.mk_eq_zero _).mp h0
      have : (U i).mkQ w ∈ Wt i ⊓ C i := ⟨Submodule.mem_map_of_mem hw, hC'⟩
      rw [(hC i).1.eq_bot, Submodule.mem_bot] at this
      exact ((Submodule.Quotient.mk_eq_zero _).mp this).2
    · intro h0
      change (C i).mkQ ((U i).mkQ w) = 0
      rw [show (U i).mkQ w = 0 from (Submodule.Quotient.mk_eq_zero (U i)).mpr ⟨hw, h0⟩,
        map_zero]
  have hess : ∀ i (x : N i), x ≠ 0 → ∃ r : R, r • x ≠ 0 ∧ ∃ w ∈ lAnnJ R, r • x = π i w := by
    intro i x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨q, rfl⟩ := (C i).mkQ_surjective x
    have hdisj : Disjoint (Wt i) (C i ⊔ Submodule.span R {q}) := by
      rw [disjoint_iff_inf_le]
      rintro z ⟨hzW, hz⟩
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hzW
      obtain ⟨y, hy, z', hz', hyz⟩ := Submodule.mem_sup.mp hz
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz'
      have hπs : s • (C i).mkQ q = π i w := by
        change s • (C i).mkQ q = (C i).mkQ ((U i).mkQ w)
        rw [← hyz, map_add, show (C i).mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hy,
          zero_add, map_smul]
      have h0 : π i w = 0 := by
        by_contra hne
        exact hcon s (by rw [hπs]; exact hne) w hw hπs
      have hC' : (U i).mkQ w ∈ C i := (Submodule.Quotient.mk_eq_zero _).mp h0
      have : (U i).mkQ w ∈ Wt i ⊓ C i := ⟨Submodule.mem_map_of_mem hw, hC'⟩
      rw [(hC i).1.eq_bot] at this
      exact this
    have hle := (hC i).2 hdisj le_sup_left
    exact hx ((Submodule.Quotient.mk_eq_zero _).mpr
      (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self q))))
  have hee : ∀ i, ∀ v ∈ lAnnJ R, v * e i * e i = v * e i := fun i v hv => by
    have := hv _ (he i).1
    rw [mul_sub, sub_eq_zero] at this
    rw [mul_assoc, this]
  have hpm : ∀ i, PairwiseMeet R (N i) := by
    intro i K L hK hL hKL
    obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨l, hlL, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    obtain ⟨r, hr0, w, hw, hrw⟩ := hess i k hk0
    obtain ⟨r', hr0', w', hw', hrw'⟩ := hess i l hl0
    have hwe : w * e i ≠ 0 := fun h => hr0 (by rw [hrw, (hπ i w hw).mpr h])
    have hwe' : w' * e i ≠ 0 := fun h => hr0' (by rw [hrw', (hπ i w' hw').mpr h])
    obtain ⟨a, b, hab, ha0⟩ := exists_mul_eq_mul (he i) hfpf h24 (mul_mem_lAnnJ hw _)
      (hee i w hw) hwe (mul_mem_lAnnJ hw' _) (hee i w' hw') hwe'
    have hπa : (a * r) • k = π i (a * w) := by
      rw [mul_smul, hrw, ← map_smul, smul_eq_mul]
    have hπb : (b * r') • l = π i (b * w') := by
      rw [mul_smul, hrw', ← map_smul, smul_eq_mul]
    have heq : (a * r) • k = (b * r') • l := by
      rw [hπa, hπb, ← sub_eq_zero, ← map_sub]
      apply (hπ i _ (sub_mem (Ideal.mul_mem_left _ _ hw) (Ideal.mul_mem_left _ _ hw'))).mpr
      rw [sub_mul, mul_assoc, mul_assoc, hab, sub_self]
    have hmem : (a * r) • k ∈ K ⊓ L := ⟨K.smul_mem _ hkK, heq ▸ L.smul_mem _ hlL⟩
    rw [hKL, Submodule.mem_bot, hπa] at hmem
    apply ha0
    rw [← mul_assoc]
    exact (hπ i _ (Ideal.mul_mem_left _ _ hw)).mp hmem
  have hfaith : FaithfulSMul R ((i : Fin n) → N i) := ⟨fun {r₁ r₂} h => by
    have hann : ∀ x ∈ Module.annihilator R ((i : Fin n) → N i), x = 0 := by
      refine eq_zero_of_disjoint_lAnnJ hfpf hK _ (fun x hx r => ?_) (fun x hx hxW => ?_)
      · rw [Module.mem_annihilator] at hx ⊢
        intro m; rw [mul_smul, hx]
      · refine eq_zero_of_forall_mul_mul hsum hxW fun i s => ?_
        rw [Module.mem_annihilator] at hx
        have h2 := congrFun (hx (s • fun i => π i 1)) i
        simp only [Pi.smul_apply, Pi.zero_apply, ← map_smul, smul_eq_mul, mul_one] at h2
        exact (hπ i _ (mul_mem_lAnnJ hxW s)).mp h2
    exact sub_eq_zero.mp (hann (r₁ - r₂) (Module.mem_annihilator.mpr fun m => by
      rw [sub_smul, h m, sub_self]))⟩
  exact ⟨n, N, fun _ => inferInstance, fun _ => inferInstance, hpm, fun _ => inferInstance,
    hfaith⟩

/-! ### Theorem Ω -/

/-- **The Δ\* step**: for an essential f.g. extension `j : R ↪ M` and `y` with `R y` uniform, some
`γ : M → R` has `γ (j y) ≠ 0`.  Project an injective hull `E` of `M` onto the injective hull `A`
of `R y` inside it (uniform), and apply `FPFDeltaStar.exists_ker_le`. -/
theorem exists_apply_ne_zero (hfpf : P_79.{u}.left R) (hD : HasUniformFaithfulData R)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] {j : R →ₗ[R] M}
    (hj : Function.Injective j) (hess : IsEssential (LinearMap.range j)) {y : R}
    (hy : IsUniformSubmodule (Ideal.span {y} : Submodule R R)) :
    ∃ γ : M →ₗ[R] R, γ (j y) ≠ 0 := by
  obtain ⟨E, _, _, ιM, hhull⟩ := exists_isInjectiveHull (R := R) M
  set ι := ιM ∘ₗ j with hιdef
  have hι : Function.Injective ι := hhull.injective_map.comp hj
  have hιess : IsEssential (LinearMap.range ι) := by
    intro K hK hcon
    obtain ⟨x, ⟨⟨m, rfl⟩, hxK⟩, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (hhull.essential_range K hK)
    have hm0 : m ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    have hspan : Submodule.span R {m} ≠ ⊥ := by
      rwa [Ne, Submodule.span_singleton_eq_bot]
    obtain ⟨z, ⟨⟨s, rfl⟩, hz⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hspan)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz
    have hmem : ι s ∈ LinearMap.range ι ⊓ K := ⟨⟨s, rfl⟩, by
      change ιM (j s) ∈ K
      rw [← hr, map_smul]
      exact K.smul_mem r hxK⟩
    rw [hcon, Submodule.mem_bot] at hmem
    exact hz0 (hhull.injective_map (by rw [map_zero]; exact hmem))
  set Y : Submodule R E := Submodule.map ι (Ideal.span {y} : Submodule R R) with hY
  have hYu : IsUniformSubmodule Y := hy.map hι
  obtain ⟨A, hYA, -, ⟨A', hAA'⟩, -⟩ :=
    exists_isCompl_isEssentialIn_of_injective hhull.injective_module Y
  have hAu : IsUniformSubmodule A := hYu.of_isEssentialIn hYA
  set h : M →ₗ[R] E := A.subtype ∘ₗ A.projectionOnto A' hAA' ∘ₗ ιM with hhdef
  have hrange : LinearMap.range h ≤ A := by
    rintro _ ⟨x, rfl⟩
    exact (A.projectionOnto A' hAA' (ιM x)).property
  have hn : ¬ HasIndepChain 2 (LinearMap.range h) := by
    intro hc
    obtain ⟨V, W', hV0, hVA, hWA, hVW, hW1⟩ := hasIndepChain_succ_iff.mp (hc.mono hrange)
    exact hAu.2 V W' hVA hWA hV0 (hasIndepChain_one_iff.mp hW1) hVW.eq_bot
  obtain ⟨γ, hγ⟩ := exists_ker_le hfpf hD hhull.injective_module hι hιess h hn
  refine ⟨γ, fun h0 => ?_⟩
  have h1 := hγ _ h0
  have hyA : ιM (j y) ∈ A := hYA.le (Submodule.mem_map_of_mem (Ideal.mem_span_singleton_self y))
  have hh : h (j y) = ιM (j y) := by
    rw [hhdef, LinearMap.comp_apply, LinearMap.comp_apply,
      Submodule.projectionOnto_apply_of_mem_left hAA' hyA, Submodule.subtype_apply]
  rw [hh] at h1
  have hy0 : y ≠ 0 := fun h => hy.1 (by rw [h, Ideal.span_singleton_eq_bot])
  exact hy0 (hι (by rw [map_zero]; exact h1))

/-- **Elementwise Kasch form**: a semilocal, left
FPF ring in which every maximal right ideal is a right annihilator `r(y)` is left self-injective. -/
theorem injective_of_kaschElems (hfpf : P_79.{u}.left R) (h24 : P_24 R) (hK : KaschElems R) :
    Module.Injective R R := by
  have hD := hasUniformFaithfulData hfpf h24 hK
  refine injective_of_forall_retraction fun M _ _ _ j hj hess => ?_
  let I : Ideal Rᵐᵒᵖ :=
    { carrier := {z | ∃ g : M →ₗ[R] R, z.unop - g (j 1) ∈ Ring.jacobson R}
      add_mem' := fun {z₁ z₂} ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₁ + g₂, by
        have := Ideal.add_mem _ h₁ h₂
        rw [unop_add, LinearMap.add_apply]
        convert this using 1; abel⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun s z ⟨g, hg⟩ => ⟨LinearMap.toSpanSingleton R R s.unop ∘ₗ g, by
        rw [smul_eq_mul, unop_mul, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
          smul_eq_mul, ← sub_mul]
        exact Ideal.mul_mem_right _ _ hg⟩ }
  by_cases hI : I = ⊤
  · obtain ⟨g, hg⟩ : (1 : Rᵐᵒᵖ) ∈ I := hI ▸ Submodule.mem_top
    obtain ⟨b, hb⟩ := (isUnit_of_one_sub_mem (a := g (j 1)) hg).exists_right_inv
    refine ⟨LinearMap.toSpanSingleton R R b ∘ₗ g, fun r => ?_⟩
    have hjr : j r = r • j 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, hjr, map_smul, smul_eq_mul,
      smul_eq_mul, mul_assoc, hb, mul_one]
  · exfalso
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨y, hy⟩ := hK m hm
    obtain ⟨e, he, he1⟩ := exists_isPrimMod h24 hm
    have hyW := mem_lAnnJ_of_kasch hm hy
    have hye : y * e = y := by
      have := (hy _).mpr he1
      rw [mul_sub, mul_one, sub_eq_zero] at this
      exact this.symm
    have hy0 : y ≠ 0 := fun h0 => hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by
      have := (hy 1).mp (by rw [h0, zero_mul])
      rwa [op_one] at this))
    have hyg : ∀ g : M →ₗ[R] R, y * g (j 1) = 0 := fun g =>
      (hy _).mpr (hIm ⟨g, by rw [unop_op, sub_self]; exact Ideal.zero_mem _⟩)
    obtain ⟨γ, hγ⟩ := exists_apply_ne_zero hfpf hD hj hess
      (isUniformSubmodule_span he hfpf h24 hyW hye hy0)
    apply hγ
    have hjy : j y = y • j 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hjy, map_smul, smul_eq_mul, hyg]

/-- **T_100643, left-handed core**: semilocal ∧ left FPF ∧ right Kasch ⟹ left
self-injective. -/
theorem injective_of_P_81_right (hfpf : P_79.{u}.left R) (h24 : P_24 R)
    (hK : P_81.right R) : Module.Injective R R :=
  injective_of_kaschElems hfpf h24 (kaschElems_of_P_81_right hK)

/-! ### One block: a nonzero socle makes the ring Kasch (T_100644) -/

/-- When `R ⧸ J` is a simple ring, the core `{x | x R ⊆ m}` of a maximal left ideal is `J`. -/
theorem forall_mul_mem_iff (hs : IsSimpleRing (R ⧸ Ring.jacobson R)) {m : Ideal R}
    (hm : m.IsMaximal) (x : R) : (∀ r : R, x * r ∈ m) ↔ x ∈ Ring.jacobson R := by
  have hJm : Ring.jacobson R ≤ m := by have := hm; exact Ring.jacobson_le_of_isMaximal m
  refine ⟨fun hx => ?_, fun hx r => hJm (Ideal.mul_mem_right _ _ hx)⟩
  let I : Ideal R :=
    { carrier := {a | ∀ r, a * r ∈ m}
      add_mem' := fun ha hb r => by rw [add_mul]; exact m.add_mem (ha r) (hb r)
      zero_mem' := fun r => by rw [zero_mul]; exact m.zero_mem
      smul_mem' := fun c a ha r => by
        rw [smul_eq_mul, mul_assoc]; exact m.mul_mem_left c (ha r) }
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have htwo : (I.map π).IsTwoSided := by
    refine ⟨fun b ha => ?_⟩
    obtain ⟨a, haI, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp ha
    obtain ⟨b, rfl⟩ := hπ b
    rw [← map_mul]
    refine Ideal.mem_map_of_mem π fun r => ?_
    rw [mul_assoc a]
    exact haI (b * r)
  rcases (isSimpleRing_iff_isTwoSided_imp.mp hs).2 _ htwo with h | h
  · have : π x ∈ I.map π := Ideal.mem_map_of_mem π (show x ∈ I from hx)
    rwa [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
  · exfalso
    have : (1 : R ⧸ Ring.jacobson R) ∈ I.map π := h ▸ Submodule.mem_top
    obtain ⟨a, ha, hae⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp this
    have h1 : 1 - a ∈ Ring.jacobson R := Ideal.Quotient.eq.mp (by rw [map_one, hae])
    have h2 : a ∈ m := by simpa using ha 1
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr (by
      simpa using m.add_mem h2 (hJm h1)))

/-- **One block + nonzero left socle ⟹ left Kasch.**  If `R ⧸ J` is simple Artinian, every simple
left module has annihilator `J`, as does a minimal left ideal `R k`; so (semilocal) some
`0 ≠ w ∈ R k` has `l(w) = m` for each maximal left ideal `m`
(`MinInjKasch.exists_mem_span_leftAnn_eq`). -/
theorem P_81_left_of_P_30_of_P_100 (h30 : P_30 R) (h100 : P_100.left R) :
    P_81.left R := by
  apply p81_left_of_forall_isMaximal_ann
  intro m hm
  obtain ⟨A, hA, -⟩ := SocleAtom.exists_isAtom_le_of_le_socle le_rfl h100
  obtain ⟨k, hkA, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
  have hk := MinInjHelpers.isAtom_span_of_mem hA hkA hk0
  obtain ⟨w, -, hw0, hlw⟩ := MinInjKasch.exists_mem_span_leftAnn_eq h30.2 hm hk (fun x => by
    rw [forall_mul_mem_iff h30.1 hm, MinInjHelpers.forall_mul_mul_eq_zero_iff h30.1 hk])
  exact ⟨w, hw0, fun x hx => (hlw x).mpr hx⟩

/-- **T_100644, left-handed core**: one block ∧ left FPF ∧ nonzero right socle ⟹ left
self-injective (one block with right socle is right Kasch, then `injective_of_P_81_right`). -/
theorem injective_of_P_30_of_P_100_right (hfpf : P_79.{u}.left R) (h30 : P_30 R)
    (h100 : P_100.right R) : Module.Injective R R :=
  injective_of_P_81_right hfpf h30.2
    (P_81_left_of_P_30_of_P_100 (R := Rᵐᵒᵖ) (P_30.symmetric h30) h100)

end FPFKasch

end DartLean
