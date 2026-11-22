module

public import DartLean.Slop.Rings.R_56.LemmaY
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.Idealization.TrivialExtension

@[expose] public section

/-! # `RING_000056` is neither left nor right FPF (`¬ P_79.left`, `¬ P_79.right`)

Write `R = T(S, D)`, `J = 0 ⊕ D`, and `w · s` for the right action of `S` on `D`. In both cases
we exhibit a finitely generated faithful module all of whose maps to `R` land in `J`, so it is
not a generator.

**Right.** Let `u ∈ C_D(a) ∖ Δ₀` (`R_56.exists_lemmaY`), and
`M = (R ⊕ R) / {(j, -θ j) | j ∈ J}` with `θ(0, w) = (0, u w)`, a right `R`-map since `u`
commutes with the right action. `M` is faithful, as it contains `R`. A map `M → R` is
`(r₁, r₂) ↦ p r₁ + q r₂` with `p (0,1) = q (0,u)`, i.e. `γ(p₀) = γ(q₀) u`; `R_56.exists_lemmaY`
forces `q₀ = 0`, hence `p₀ = 0`, so `p, q ∈ J`.

**Left.** `R_56.exists_lemmaY` is not needed here. Let `π : D → C_D(a)` be left `C_D(a)`-linear with
`π(1) = 1`, and `V = π⁻¹(γ(S))`, a left `S`-submodule of `D` containing `1` and `ker π`.
`N = R / (0 ⊕ V)` is cyclic. It is faithful: a two-sided ideal inside `0 ⊕ V` is `0 ⊕ W` with `W`
a right `S`-submodule of `D`, so `W = 0` or `W = D`, and `D ≠ V` because
`γ(t)⁻¹ ∈ C_D(a) ∖ γ(S)` (`t = 1 ⊗ x - a ⊗ 1` has no left inverse). A map `N → R` is right
multiplication by `c` with `V · c₀ = 0`; since `D = C_D(a) · 1 + ker π` and the right action
commutes with left multiplication by `C_D(a)`, `D · c₀ = 0`, so `c₀ = 0` (`ρ` is injective).

Source: Faith–Menal, *A counter example to a conjecture of Johns*, Proc. AMS 116 (1992) 21–26.
-/

namespace DartLean

universe u

open TensorProduct MulOpposite TrivSqZeroExt

/-- A module all of whose maps to `B` land in a proper left ideal is not a generator. -/
theorem not_exists_surjective_of_forall_mem {B : Type u} [Ring B] (I : Submodule B B)
    (hI : (1 : B) ∉ I) (M : Type u) [AddCommGroup M] [Module B M]
    (h : ∀ (g : M →ₗ[B] B) (m : M), g m ∈ I) :
    ¬ ∃ (n : ℕ) (f : (Fin n → M) →ₗ[B] B), Function.Surjective f := by
  rintro ⟨n, f, hf⟩
  obtain ⟨v, hv⟩ := hf 1
  apply hI
  rw [← hv, ← Finset.univ_sum_single v, map_sum]
  exact I.sum_mem fun i _ => h (f.comp (LinearMap.single B (fun _ => M) i)) (v i)

namespace R_56

variable (prm : R_56.Param.{u})

theorem inr_mul_eq (w : prm.D) (r : TrivSqZeroExt (S prm) prm.D) :
    inr w * r = inr (op r.fst • w) :=
  TrivSqZeroExt.ext (zero_mul _) (by rw [snd_mul, fst_inr, snd_inr, zero_smul, zero_add]; rfl)

theorem snd_mul_inr (r : TrivSqZeroExt (S prm) prm.D) (w : prm.D) :
    TrivSqZeroExt.snd (r * inr w) = γ prm r.fst * w := by
  rw [mul_inr, snd_inr, smul_def]

/-- `J = 0 ⊕ D` as a left ideal. -/
def J : Submodule (TrivSqZeroExt (S prm) prm.D) (TrivSqZeroExt (S prm) prm.D) where
  carrier := {r | r.fst = 0}
  add_mem' {x y} hx hy := by simp_all
  zero_mem' := rfl
  smul_mem' c x hx := by simp_all [smul_eq_mul]

theorem one_not_mem_J : (1 : TrivSqZeroExt (S prm) prm.D) ∉ J prm :=
  fun h => one_ne_zero (α := S prm) h

/-- `J = 0 ⊕ D`, viewed in `Rᵐᵒᵖ`. -/
def Jop : Submodule (TrivSqZeroExt (S prm) prm.D)ᵐᵒᵖ (TrivSqZeroExt (S prm) prm.D)ᵐᵒᵖ where
  carrier := {r | (unop r).fst = 0}
  add_mem' {x y} hx hy := by simp_all
  zero_mem' := rfl
  smul_mem' c x hx := by simp_all [smul_eq_mul]

theorem one_not_mem_Jop : (1 : (TrivSqZeroExt (S prm) prm.D)ᵐᵒᵖ) ∉ Jop prm :=
  fun h => one_ne_zero (α := S prm) h

theorem mem_C_iff (x : prm.D) : x ∈ C prm ↔ x * prm.a = prm.a * x := by
  rw [Subalgebra.mem_centralizer_iff]
  exact ⟨fun h => (h _ rfl).symm, fun h g hg => (Set.mem_singleton_iff.mp hg) ▸ h.symm⟩

/-- `C_D(a)` as a skew subfield of `D`. -/
def C' : Subfield prm.D :=
  { Subring.centralizer ({prm.a} : Set prm.D) with
    inv_mem' := fun z hz => Subring.mem_centralizer_iff.mpr fun g hg =>
      (Commute.inv_right₀ (Subring.mem_centralizer_iff.mp hz g hg : Commute g z)).eq }

theorem mem_C'_iff (x : prm.D) : x ∈ C' prm ↔ x * prm.a = prm.a * x := by
  change x ∈ Subring.centralizer _ ↔ _
  rw [Subring.mem_centralizer_iff]
  exact ⟨fun h => (h _ rfl).symm, fun h g hg => (Set.mem_singleton_iff.mp hg) ▸ h.symm⟩

end R_56

/-! ### Right -/

/-- **`RING_000056` is not right FPF** (`PROP_000079`, `lacks:3`). -/
@[dart_ring_property]
theorem not_P_79_right_R_56 (prm : R_56.Param.{u}) : ¬ P_79.right (R_56 prm) := by
  change ¬ ∀ (M : Type u) [AddCommGroup M] [Module (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ M], Module.Finite (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ M →
    FaithfulSMul (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ M → ∃ (n : ℕ) (f : (Fin n → M) →ₗ[(TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ] (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ), Function.Surjective f
  intro hP
  obtain ⟨u, hua, hu⟩ := R_56.exists_lemmaY prm
  have huC : u ∈ R_56.C prm := (R_56.mem_C_iff prm u).mpr hua
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu 0 1 one_ne_zero (by simp)
  let N : Submodule (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ ((TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ × (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ) :=
    { carrier := {p | ∃ w : prm.D, p = (op (inr w), -op (inr (u * w)))}
      add_mem' := by
        rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
        refine ⟨w₁ + w₂, ?_⟩
        simp only [Prod.mk_add_mk, mul_add, inr_add, op_add, neg_add]
      zero_mem' := ⟨0, Prod.ext (by simp) (by simp)⟩
      smul_mem' := by
        rintro c _ ⟨w, rfl⟩
        refine ⟨op (unop c).fst • w, ?_⟩
        simp only [Prod.smul_mk, smul_eq_mul]
        rw [← R_56.op_smul_mul_of_mem_C prm _ huC]
        refine Prod.ext ?_ ?_
        · exact unop_injective (by simp [R_56.inr_mul_eq])
        · exact unop_injective (by simp [R_56.inr_mul_eq]) }
  have hmemN : ∀ w : prm.D, ((op (inr w), -op (inr (u * w))) : (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ × (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ) ∈ N :=
    fun w => ⟨w, rfl⟩
  let M := ((TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ × (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ) ⧸ N
  have hfin : Module.Finite (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ M := Module.Finite.of_surjective N.mkQ N.mkQ_surjective
  have hdecomp : ∀ x y : (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ, (N.mkQ (x, y) : M) = x • N.mkQ (1, 0) + y • N.mkQ (0, 1) := by
    intro x y
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hfaith : FaithfulSMul (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ M := by
    refine ⟨fun {r₁ r₂} h => ?_⟩
    have h1 := h (N.mkQ (1, 0))
    rw [← map_smul, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq] at h1
    obtain ⟨w, hw⟩ := h1
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_sub_mk, sub_zero,
      Prod.mk.injEq] at hw
    have hw0 : w = 0 := by
      have h2 := congrArg (fun z : (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ => (unop z).snd) hw.2
      simp only [unop_zero, snd_zero, unop_neg, unop_op] at h2
      rw [snd_neg, snd_inr] at h2
      exact (mul_eq_zero.mp (neg_eq_zero.mp h2.symm)).resolve_left hu0
    rw [hw0, inr_zero, op_zero, sub_eq_zero] at hw
    exact hw.1
  refine not_exists_surjective_of_forall_mem (R_56.Jop prm) (R_56.one_not_mem_Jop prm) M ?_
    (hP M hfin hfaith)
  intro g m
  set P := g (N.mkQ (1, 0))
  set Q := g (N.mkQ (0, 1))
  have hrel : op (inr (1 : prm.D)) * P + (-op (inr u)) * Q = 0 := by
    have hz : N.mkQ ((op (inr (1 : prm.D)), -op (inr (u * 1))) : (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ × (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).mpr (hmemN 1)
    rw [hdecomp, mul_one] at hz
    have := congrArg g hz
    rwa [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at this
  have hrel' : R_56.γ prm (unop P).fst = R_56.γ prm (unop Q).fst * u := by
    have := congrArg (fun z : (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ => (unop z).snd) hrel
    simp only [unop_add, unop_mul, unop_neg, unop_op, unop_zero, snd_zero] at this
    rw [mul_neg, snd_add, snd_neg, R_56.snd_mul_inr, R_56.snd_mul_inr, mul_one] at this
    exact (add_neg_eq_zero.mp this)
  have hQ : (unop Q).fst = 0 := by
    by_contra hQ
    exact hu _ _ hQ hrel'.symm
  have hP : (unop P).fst = 0 := by
    rw [hQ, map_zero, zero_mul] at hrel'
    exact R_56.γ_injective prm (hrel'.trans (map_zero _).symm)
  obtain ⟨⟨x, y⟩, rfl⟩ := N.mkQ_surjective m
  rw [hdecomp, map_add, map_smul, map_smul]
  change (unop (x * P + y * Q)).fst = 0
  rw [unop_add, unop_mul, unop_mul, fst_add, fst_mul, fst_mul, hP, hQ, zero_mul, zero_mul, add_zero]

/-! ### Left -/

/-- **`RING_000056` is not left FPF** (`PROP_000079`, `lacks:2`). -/
@[dart_ring_property]
theorem not_P_79_left_R_56 (prm : R_56.Param.{u}) : ¬ P_79.left (R_56 prm) := by
  change ¬ ∀ (M : Type u) [AddCommGroup M] [Module (TrivSqZeroExt (R_56.S prm) prm.D) M], Module.Finite (TrivSqZeroExt (R_56.S prm) prm.D) M →
    FaithfulSMul (TrivSqZeroExt (R_56.S prm) prm.D) M → ∃ (n : ℕ) (f : (Fin n → M) →ₗ[(TrivSqZeroExt (R_56.S prm) prm.D)] (TrivSqZeroExt (R_56.S prm) prm.D)), Function.Surjective f
  intro hP
  let C' := R_56.C' prm
  have hmemC' : ∀ s : R_56.S prm, R_56.γ prm s ∈ C' := fun s =>
    (R_56.mem_C'_iff prm _).mpr ((R_56.mem_C_iff prm _).mp (R_56.γ_mem_C prm s))
  -- the projection `π : D → C'` with `π(1) = 1`
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton C' prm.D 1) (LinearMap.ker_eq_bot.mpr fun x y h => by
      simpa using h)
  have hπmul : ∀ c : C', ∀ w : prm.D, π ((c : prm.D) * w) = c * π w := fun c w => by
    change π (c • w) = c • π w
    exact map_smul π c w
  have hπc : ∀ c : C', π (c : prm.D) = c := fun c => by
    calc π (c : prm.D) = π (c • (1 : prm.D)) := by
          change π (c : prm.D) = π ((c : prm.D) * 1)
          rw [mul_one]
      _ = c := LinearMap.congr_fun hπ c
  -- `V = π⁻¹(γ(S))`
  let L : Submodule (TrivSqZeroExt (R_56.S prm) prm.D) (TrivSqZeroExt (R_56.S prm) prm.D) :=
    { carrier := {r | r.fst = 0 ∧ ∃ s, ((π r.snd : C') : prm.D) = R_56.γ prm s}
      add_mem' := by
        rintro x y ⟨hx, s, hs⟩ ⟨hy, s', hs'⟩
        refine ⟨by simp [hx, hy], s + s', ?_⟩
        rw [snd_add, map_add, Subring.coe_add, hs, hs', map_add]
      zero_mem' := ⟨rfl, 0, by rw [snd_zero, map_zero, map_zero, ZeroMemClass.coe_zero]⟩
      smul_mem' := by
        rintro c x ⟨hx, s, hs⟩
        have hx' : x = inr x.snd := TrivSqZeroExt.ext hx rfl
        refine ⟨by rw [smul_eq_mul, fst_mul, hx, mul_zero], c.fst * s, ?_⟩
        rw [smul_eq_mul, hx', R_56.snd_mul_inr]
        rw [show R_56.γ prm c.fst = ((⟨_, hmemC' c.fst⟩ : C') : prm.D) from rfl, hπmul]
        rw [Subring.coe_mul, hs, map_mul] }
  have hL : ∀ v, inr v ∈ L ↔ ∃ s, ((π v : C') : prm.D) = R_56.γ prm s := fun v =>
    ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  -- `c₀ = γ(t)⁻¹ ∈ C' ∖ γ(S)`
  have hγt : R_56.γ prm (R_56.t prm) ≠ 0 := fun h =>
    R_56.t_ne_zero prm (R_56.γ_injective prm (h.trans (map_zero _).symm))
  let c₀ : C' := (⟨_, hmemC' (R_56.t prm)⟩ : C')⁻¹
  have hc₀ : ∀ s, (c₀ : prm.D) ≠ R_56.γ prm s := by
    intro s hs
    apply R_56.not_left_inv_t prm s
    apply R_56.γ_injective prm
    rw [map_mul, ← hs, map_one]
    exact inv_mul_cancel₀ hγt
  let N := (TrivSqZeroExt (R_56.S prm) prm.D) ⧸ L
  have hfin : Module.Finite (TrivSqZeroExt (R_56.S prm) prm.D) N := Module.Finite.of_surjective L.mkQ L.mkQ_surjective
  have hfaith : FaithfulSMul (TrivSqZeroExt (R_56.S prm) prm.D) N := by
    refine ⟨fun {r₁ r₂} h => ?_⟩
    rw [← sub_eq_zero]
    have hz : ∀ z : (TrivSqZeroExt (R_56.S prm) prm.D), (r₁ - r₂) * z ∈ L := fun z => by
      have := h (L.mkQ z)
      rw [← map_smul, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq, smul_eq_mul, smul_eq_mul, ← sub_mul] at this
      exact this
    obtain ⟨hfst, -⟩ := mul_one (r₁ - r₂) ▸ hz 1
    set w := (r₁ - r₂).snd
    have hx : r₁ - r₂ = inr w := TrivSqZeroExt.ext hfst rfl
    by_cases hw : w = 0
    · rw [hx, hw, inr_zero]
    exfalso
    have := hz (inl ((w⁻¹ * c₀) ⊗ₜ (1 : RatFunc prm.F)))
    rw [hx, inr_mul_inl, hL, R_56.op_tmul_one_smul, ← mul_assoc, mul_inv_cancel₀ hw, one_mul,
      hπc] at this
    obtain ⟨s, hs⟩ := this
    exact hc₀ s hs
  refine not_exists_surjective_of_forall_mem (R_56.J prm) (R_56.one_not_mem_J prm) N ?_
    (hP N hfin hfaith)
  intro g m
  set c := g (L.mkQ 1)
  have hgz : ∀ z : (TrivSqZeroExt (R_56.S prm) prm.D), g (L.mkQ z) = z * c := fun z => by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  have hV : ∀ v, inr v ∈ L → op c.fst • v = 0 := fun v hv => by
    have := hgz (inr v)
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hv, map_zero, R_56.inr_mul_eq] at this
    have := congrArg TrivSqZeroExt.snd this
    simpa using this.symm
  have hall : ∀ w : prm.D, op c.fst • w = 0 := fun w => by
    have h1 : inr (1 : prm.D) ∈ L := (hL 1).mpr ⟨1, by rw [map_one (R_56.γ prm)]; exact congrArg Subtype.val (hπc 1)⟩
    have h2 : inr (w - ((π w : C') : prm.D)) ∈ L := (hL _).mpr ⟨0, by
      rw [map_sub, hπc, sub_self, ZeroMemClass.coe_zero, map_zero]⟩
    have : w = ((π w : C') : prm.D) * 1 + (w - ((π w : C') : prm.D)) := by rw [mul_one, add_sub_cancel]
    rw [this, smul_add, R_56.op_smul_mul_of_mem_C prm _
      ((R_56.mem_C_iff prm _).mpr ((R_56.mem_C'_iff prm _).mp (π w).property)), hV _ h1, hV _ h2,
      mul_zero, add_zero]
  have hc0 : c.fst = 0 := by
    apply R_56.ρ_injective prm
    rw [map_zero]
    apply unop_injective
    ext w
    exact hall w
  obtain ⟨z, rfl⟩ := L.mkQ_surjective m
  change (g (L.mkQ z)).fst = 0
  rw [hgz, fst_mul, hc0, mul_zero]

end DartLean
