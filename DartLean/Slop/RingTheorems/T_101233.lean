module

public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_78.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_101233` — left FPF ∧ right finitely cogenerated ⟹ left finitely cogenerated

**Proof** (left-handed; a generalization of `T_100845`).  Let `R` be left FPF.  Call `R`
*ideal-f.cog* if every family of two-sided ideals with zero intersection has a finite subfamily
with zero intersection.  A right finitely cogenerated ring is ideal-f.cog, since two-sided ideals
are right ideals (`idealFCog_of_P_103_right`); so is a left finitely cogenerated ring.
1. For each `m ≠ 0`, Zorn gives a left ideal `L_m` maximal among those not containing `m`.  Every
   nonzero submodule of `R / L_m` contains `m + L_m ≠ 0`, so `R / L_m` is finitely cogenerated.
2. Let `core L = {x | xR ⊆ L}`, the largest two-sided ideal inside `L`.  A nonzero `x` is not in
   `core L_x` (as `x · 1 ∉ L_x`), so the two-sided ideals `core L_m` meet in `0`.  By ideal-f.cog,
   finitely many already do: `⋂_{m ∈ s} core L_m = 0`.
3. `G = R / K` with `K = ⋂_{m ∈ s} L_m` is cyclic and faithful (its annihilator is
   `core K = ⋂ core L_m = 0`).  It embeds in `⊕_{m ∈ s} R / L_m`, so it is finitely cogenerated
   (`P78.fc_prod`).
4. By left FPF, `G` is a generator: `Gⁿ ↠ R`, which splits, so `R ↪ Gⁿ`, and `_R R` is finitely
   cogenerated (`P78.fc_pi`, `IsFinitelyCogenerated.submodule`).

No minimal two-sided ideals, matrix units or Wedderburn–Artin are needed.  What is really used of right finite cogeneration is
only ideal-f.cog (`FPFCog.P_103_left_of_idealFCog`), which also follows from subdirect
irreducibility (`T_100845`) and from left finite cogeneration.

**Citation.**  None: this project's own proof.  The general reference for FPF rings is C. Faith and
S. Page, *FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS Lecture Note Series 88,
Cambridge Univ. Press (1984).
-/

namespace FPFCog

variable {R : Type u} [Ring R]

/-- **Ideal-finite cogeneration**: every family of two-sided ideals with zero intersection has a
finite subfamily with zero intersection (`R` is finitely cogenerated as an `R`-bimodule). -/
def IdealFCog (R : Type u) [Ring R] : Prop :=
  ∀ (ι : Type u) (N : ι → TwoSidedIdeal R), (∀ x, (∀ i, x ∈ N i) → x = 0) →
    ∃ s : Finset ι, ∀ x, (∀ i ∈ s, x ∈ N i) → x = 0

/-- A right finitely cogenerated ring is ideal-finitely cogenerated. -/
theorem idealFCog_of_P_103_right (h : P_103.right R) : IdealFCog R := by
  intro ι N hN
  obtain ⟨s, hs⟩ := h ι (fun i => (N i).asIdealOpposite) (by
    refine le_bot_iff.mp fun x hx => ?_
    rw [Submodule.mem_iInf] at hx
    have := hN x.unop fun i => TwoSidedIdeal.mem_asIdealOpposite.mp (hx i)
    rw [Submodule.mem_bot]
    exact MulOpposite.unop_injective this)
  refine ⟨s, fun x hx => ?_⟩
  have hmem : MulOpposite.op x ∈ ⨅ i ∈ s, (N i).asIdealOpposite := by
    simp only [Submodule.mem_iInf]
    exact fun i hi => TwoSidedIdeal.mem_asIdealOpposite.mpr (hx i hi)
  rw [hs, Submodule.mem_bot] at hmem
  exact MulOpposite.op_injective hmem

/-- The largest two-sided ideal inside a left ideal `L`: `{x | x R ⊆ L}`. -/
def core (L : Ideal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r | ∀ x, r * x ∈ L}
    (fun x => by rw [zero_mul]; exact L.zero_mem)
    (fun ha hb x => by rw [add_mul]; exact L.add_mem (ha x) (hb x))
    (fun ha x => by rw [neg_mul]; exact L.neg_mem (ha x))
    (fun {a b} hb x => by rw [mul_assoc]; exact L.smul_mem a (hb x))
    (fun {a b} ha x => by rw [mul_assoc]; exact ha (b * x))

theorem mem_core {L : Ideal R} {r : R} : r ∈ core L ↔ ∀ x, r * x ∈ L :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ r

/-- Zorn: a left ideal maximal among those not containing `m ≠ 0`. -/
theorem exists_maximal_avoid {m : R} (hm : m ≠ 0) :
    ∃ L : Ideal R, m ∉ L ∧ ∀ K : Ideal R, L ≤ K → m ∉ K → K ≤ L := by
  obtain ⟨L, -, hLmax⟩ := zorn_le_nonempty₀ {L : Ideal R | m ∉ L}
    (fun c hcs hc y hy => ⟨sSup c, fun hmem => by
      obtain ⟨z, hzc, hz⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).mp hmem
      exact hcs hzc hz, fun z hz => le_sSup hz⟩) ⊥ (fun hb => hm ((Submodule.mem_bot R).mp hb))
  exact ⟨L, hLmax.1, fun K hLK hK => hLmax.2 hK hLK⟩

/-- If `L` is maximal among left ideals avoiding `m`, then `R ⧸ L` is finitely cogenerated:
every nonzero submodule contains `m + L ≠ 0`. -/
theorem fc_quot_of_avoid {m : R} {L : Ideal R} (hmL : m ∉ L)
    (hmax : ∀ K : Ideal R, L ≤ K → m ∉ K → K ≤ L) : IsFinitelyCogenerated R (R ⧸ L) := by
  have hsub : ∀ K : Submodule R (R ⧸ L), K ≠ ⊥ → Submodule.Quotient.mk m ∈ K := by
    intro K hK
    obtain ⟨y, hyK, hy0⟩ := (Submodule.ne_bot_iff K).mp hK
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective L y
    by_contra hmK
    have hle : L ≤ K.comap L.mkQ := fun x hx => by
      change Submodule.Quotient.mk x ∈ K
      rw [(Submodule.Quotient.mk_eq_zero L).mpr hx]
      exact K.zero_mem
    have := hmax _ hle hmK (show z ∈ K.comap L.mkQ from hyK)
    exact hy0 ((Submodule.Quotient.mk_eq_zero L).mpr this)
  intro ι N hN
  by_cases hex : ∃ i, N i = ⊥
  · obtain ⟨i, hi⟩ := hex
    exact ⟨{i}, by simpa using hi⟩
  · push Not at hex
    exfalso
    have : Submodule.Quotient.mk m ∈ ⨅ i, N i :=
      Submodule.mem_iInf _ |>.mpr fun i => hsub (N i) (hex i)
    rw [hN, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at this
    exact hmL this

/-- `R ⧸ (A ⊓ B)` embeds in `R ⧸ A × R ⧸ B`, so it is finitely cogenerated when both are. -/
theorem fc_quot_inf {A B : Ideal R} (hA : IsFinitelyCogenerated R (R ⧸ A))
    (hB : IsFinitelyCogenerated R (R ⧸ B)) : IsFinitelyCogenerated R (R ⧸ (A ⊓ B)) := by
  let g : R →ₗ[R] (R ⧸ A) × (R ⧸ B) := A.mkQ.prod B.mkQ
  have hker : LinearMap.ker g = A ⊓ B := by
    simp [g, LinearMap.ker_prod]
  have E : (R ⧸ (A ⊓ B)) ≃ₗ[R] LinearMap.range g :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans g.quotKerEquivRange
  exact P78.fc_ofLinearEquiv E.symm ((P78.fc_prod hA hB).submodule _)

/-- A finite intersection of left ideals with finitely cogenerated quotients has a finitely
cogenerated quotient. -/
theorem fc_quot_finsetInf {ι : Type*} (L : ι → Ideal R)
    (hL : ∀ i, IsFinitelyCogenerated R (R ⧸ L i)) (s : Finset ι) :
    IsFinitelyCogenerated R (R ⧸ s.inf L) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.inf_empty]
      intro κ N _
      refine ⟨∅, ?_⟩
      have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
      exact Submodule.eq_bot_of_subsingleton
  | insert a s _ ih =>
      rw [Finset.inf_insert]
      exact fc_quot_inf (hL a) ih

/-- **Left FPF ∧ ideal-finitely cogenerated ⟹ left finitely cogenerated.** -/
theorem P_103_left_of_idealFCog (h79 : P_79.left R) (hcog : IdealFCog R) : P_103.left R := by
  classical
  -- Step 1: for each `m ≠ 0`, a left ideal maximal avoiding `m`.
  have hex : ∀ m : {m : R // m ≠ 0}, ∃ L : Ideal R, m.val ∉ L ∧
      ∀ K : Ideal R, L ≤ K → m.val ∉ K → K ≤ L := fun m => exists_maximal_avoid m.property
  choose L hmL hmax using hex
  -- Step 2: finitely many cores already meet in `0`.
  obtain ⟨s, hs⟩ := hcog {m : R // m ≠ 0} (fun m => core (L m)) (fun x hx => by
    by_contra hx0
    have := mem_core.mp (hx ⟨x, hx0⟩) 1
    rw [mul_one] at this
    exact hmL ⟨x, hx0⟩ this)
  -- Step 3: `G = R ⧸ K` is finitely cogenerated and faithful.
  set K : Ideal R := s.inf L with hK
  have hfc : IsFinitelyCogenerated R (R ⧸ K) :=
    fc_quot_finsetInf L (fun m => fc_quot_of_avoid (hmL m) (hmax m)) s
  have hfaith : FaithfulSMul R (R ⧸ K) := by
    refine ⟨fun {r₁ r₂} hr => sub_eq_zero.mp (hs _ fun m hm => mem_core.mpr fun x => ?_)⟩
    have := hr (Submodule.Quotient.mk x)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.eq] at this
    have hmem : (r₁ - r₂) * x ∈ K := by simpa [smul_eq_mul, sub_mul] using this
    exact (Finset.inf_le hm : s.inf L ≤ L m) hmem
  -- Step 4: `R` embeds in `(R ⧸ K)ⁿ`.
  obtain ⟨n, f, hf⟩ := h79 (R ⧸ K) inferInstance hfaith
  obtain ⟨v, hv⟩ := hf 1
  let g : R →ₗ[R] (Fin n → R ⧸ K) := LinearMap.toSpanSingleton R _ v
  have hg : Function.Injective g := by
    intro r t hrt
    have key : ∀ y : R, f (g y) = y := fun y => by
      simp [g, LinearMap.toSpanSingleton_apply, map_smul, hv]
    rw [← key r, ← key t, hrt]
  exact (P_103_left_iff_isFinitelyCogenerated R).mpr
    (P78.fc_ofLinearEquiv (LinearEquiv.ofInjective g hg).symm
      ((P78.fc_pi hfc n).submodule (LinearMap.range g)))

end FPFCog

variable {R : Type u} [Ring R]

/-- **T_101233** (`2:79 ∧ 3:103 ⟹ 2:103`): *left FPF ∧ right finitely cogenerated ⟹ left
finitely cogenerated.* -/
@[dart_ring_theorem]
theorem T_101233 : P_79.left R ∧ P_103.right R → P_103.left R :=
  fun ⟨h79, h103⟩ => FPFCog.P_103_left_of_idealFCog h79 (FPFCog.idealFCog_of_P_103_right h103)

/-- **T_101233, right-handed mirror** (`3:79 ∧ 2:103 ⟹ 3:103`). -/
theorem T_101233_right : P_79.right R ∧ P_103.left R → P_103.right R :=
  fun ⟨h79, h103⟩ => FPFCog.P_103_left_of_idealFCog (R := Rᵐᵒᵖ) h79
    (FPFCog.idealFCog_of_P_103_right ((RingProperty.left_iff_right_op R).mp h103))

end DartLean
