module

public import DartLean.Slop.Rings.R_188.P_74
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Rings.R_188.MaxQuotient
public import DartLean.Slop.Framework.AntiAutomorphic

@[expose] public section

namespace DartLean

/-! # `RING_000188` is **not** hereditary (`PROP_000070`, left and right)

DaRT's reason is Dicks' theorem on hereditary group rings (for locally finite `G`, `KG` is
hereditary only if `G` is countable).  `G` here has cardinality `|Λ| > 𝔠`.  (So there is no
conflict with Kaplansky's theorem that countably generated left ideals of a regular ring are
projective: `ℚG` is uncountable.)  We give a direct, elementary proof that the left ideal

  `L = ∑_{λ ∈ Λ} ℚG · e_λ`,  `e_λ = ½(1 - a_{0λ})`,

is **not projective**.

**Characters.**  For `S ⊆ Λ`, `a_{iλ} ↦ -1` (`λ ∈ S`), `↦ 1` (`λ ∉ S`) is an `H`-invariant
character of `A`, so it extends to a ring hom `ρ_S : ℚG → ℚH` (`R_188.P70.ρ`) with
`ρ_S(e_λ) = [λ ∈ S]`.  `ρ_S(y)` only depends on `S ∩ labels(y)`, where `labels(y)` is the finite set
of `λ` occurring in the support of `y` (`R_188.P70.ρ_congr`).  `ρ_∅` kills `L`.

**The argument.**  Suppose `s : L → (L →₀ ℚG)` is a dual basis: `y = ∑ₓ s(y)(x) x`.  Build a
countable infinite `D ⊆ Λ` such that for `d ∈ D` and `x ∈ supp s(e_d)`, `labels(x) ⊆ D`; pick
`q ∉ D` (`Λ` is uncountable).  Applying `ρ_{q}` to `e_q = ∑ₓ s(e_q)(x) x` gives some `x` with
`ρ_{q}(s(e_q)(x)) ρ_{q}(x) ≠ 0`.  Pick `d ∈ D` not among the labels of `s(e_q)(x)`, and apply
`ρ_{d,q}` to `e_d s(e_q)(x) = e_q s(e_d)(x)` (linearity of `s` and `e_d e_q = e_q e_d`): so
`s(e_d)(x) ≠ 0`, hence `labels(x) ⊆ D ∌ q`, hence `ρ_{q}(x) = ρ_∅(x) = 0` — contradiction.

The right-hand statement follows by the involution `g ↦ g⁻¹`. -/

namespace R_188.P70

open R_188 R_188.P74

universe u

variable (prm : R_188.Param.{u})

/-! ## Characters `ρ_S : ℚG → ℚH` -/

open Classical in
/-- The number (mod 2) of generators with label in `S`. -/
noncomputable def σ (S : Set (R_188.Lam prm)) : R_188.A prm →+ ZMod 2 :=
  Finsupp.liftAddHom fun p => if p.2 ∈ S then AddMonoidHom.id (ZMod 2) else 0

open Classical in
theorem σ_single (S : Set (R_188.Lam prm)) (p : ℕ × R_188.Lam prm) (c : ZMod 2) :
    σ prm S (Finsupp.single p c) = if p.2 ∈ S then c else 0 := by
  rw [σ, Finsupp.liftAddHom_apply_single]
  split_ifs <;> rfl

theorem σ_phi (S : Set (R_188.Lam prm)) (h : R_188.H) (n : Multiplicative (R_188.A prm)) :
    σ prm S (R_188.phi prm h n).toAdd = σ prm S n.toAdd := by
  change σ prm S (Finsupp.equivMapDomain (R_188.idxEquiv prm h) n.toAdd) = _
  rw [Finsupp.equivMapDomain_eq_mapDomain, σ, Finsupp.liftAddHom_apply,
    Finsupp.liftAddHom_apply, Finsupp.sum_mapDomain_index_addMonoidHom]
  rfl

/-- `g ↦ χ_S(g_A) · g_H`. -/
noncomputable def M (S : Set (R_188.Lam prm)) : R_188.G prm →* MonoidAlgebra ℚ R_188.H where
  toFun g := MonoidAlgebra.single g.right (DartLean.R_188.M.sg (σ prm S g.left.toAdd))
  map_one' := by
    change MonoidAlgebra.single 1 (DartLean.R_188.M.sg (σ prm S (0 : R_188.A prm))) = 1
    rw [map_zero, DartLean.R_188.M.sg_zero, MonoidAlgebra.one_def]
  map_mul' g g' := by
    change MonoidAlgebra.single (g.right * g'.right)
        (DartLean.R_188.M.sg (σ prm S (g.left * R_188.phi prm g.right g'.left).toAdd)) = _
    rw [MonoidAlgebra.single_mul_single, toAdd_mul, map_add, σ_phi, DartLean.R_188.M.sg_add]

/-- `ρ_S : ℚG → ℚH`. -/
noncomputable def ρ (S : Set (R_188.Lam prm)) : MonoidAlgebra ℚ (R_188.G prm) →+* MonoidAlgebra ℚ R_188.H :=
  (MonoidAlgebra.lift ℚ (MonoidAlgebra ℚ R_188.H) (R_188.G prm) (M prm S)).toRingHom

open Classical in
/-- The labels `λ` occurring in `y`. -/
noncomputable def labels (y : MonoidAlgebra ℚ (R_188.G prm)) : Finset (R_188.Lam prm) :=
  y.coeff.support.biUnion fun g => g.left.toAdd.support.image Prod.snd

theorem ρ_congr {S S' : Set (R_188.Lam prm)} (y : MonoidAlgebra ℚ (R_188.G prm))
    (h : ∀ l ∈ labels prm y, (l ∈ S ↔ l ∈ S')) : ρ prm S y = ρ prm S' y := by
  simp only [ρ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_apply]
  classical
  refine Finsupp.sum_congr fun g hg => ?_
  have hM : M prm S g = M prm S' g := by
    change MonoidAlgebra.single g.right (DartLean.R_188.M.sg (σ prm S g.left.toAdd)) =
      MonoidAlgebra.single g.right (DartLean.R_188.M.sg (σ prm S' g.left.toAdd))
    congr 2
    rw [σ, σ, Finsupp.liftAddHom_apply, Finsupp.liftAddHom_apply]
    refine Finsupp.sum_congr fun p hp => ?_
    have hl : p.2 ∈ labels prm y := by
      unfold labels
      exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ hp⟩
    by_cases h1 : p.2 ∈ S
    · simp only [h1, (h _ hl).mp h1, ite_true]
    · have h2 : p.2 ∉ S' := fun h2 => h1 ((h _ hl).mpr h2)
      simp only [h1, h2, ite_false]
  rw [hM]

theorem ρ_ιA_single (S : Set (R_188.Lam prm)) (n : Multiplicative (R_188.A prm)) (c : ℚ) :
    ρ prm S (ιA prm (MonoidAlgebra.single n c)) =
      MonoidAlgebra.single 1 (c * DartLean.R_188.M.sg (σ prm S n.toAdd)) := by
  simp only [ρ, ιA, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.lift_single]
  change c • MonoidAlgebra.single (1 : R_188.H) (DartLean.R_188.M.sg (σ prm S n.toAdd)) = _
  rw [MonoidAlgebra.smul_single']

/-! ## The left ideal `L` -/

/-- `e_λ = ½ (1 - a_{0λ})`. -/
noncomputable def e (l : R_188.Lam prm) : MonoidAlgebra ℚ (R_188.G prm) :=
  ιA prm (MonoidAlgebra.single 1 (1 / 2 : ℚ) * (1 - u prm 0 l))

open Classical in
theorem ρ_e (S : Set (R_188.Lam prm)) (l : R_188.Lam prm) :
    ρ prm S (e prm l) = if l ∈ S then 1 else 0 := by
  simp only [e, map_mul, map_sub, map_one, u, ρ_ιA_single, R_188.a, toAdd_ofAdd, σ_single,
    toAdd_one, map_zero, DartLean.R_188.M.sg_zero, mul_one, one_mul]
  split_ifs
  · rw [MonoidAlgebra.one_def, DartLean.R_188.M.sg, ite_eq_right one_ne_zero, ← MonoidAlgebra.single_sub,
      MonoidAlgebra.single_mul_single, one_mul]
    norm_num
  · rw [DartLean.R_188.M.sg, ite_eq_left rfl, MonoidAlgebra.one_def, sub_self, mul_zero]

theorem e_comm (l l' : R_188.Lam prm) : e prm l * e prm l' = e prm l' * e prm l := by
  rw [e, e, ← map_mul, ← map_mul, mul_comm]

/-- `L = ∑_λ ℚG e_λ`. -/
noncomputable def L : Ideal (MonoidAlgebra ℚ (R_188.G prm)) :=
  Submodule.span _ (Set.range (e prm))

theorem ρ_empty_L {x : MonoidAlgebra ℚ (R_188.G prm)} (hx : x ∈ L prm) : ρ prm ∅ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, rfl⟩ := hy
    rw [ρ_e, ite_eq_right (Set.notMem_empty l)]
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul r y _ hy => rw [smul_eq_mul, map_mul, hy, mul_zero]

theorem not_countable_Lam : ¬ Countable (R_188.Lam prm) := by
  intro h
  have h1 : Cardinal.mk (R_188.Lam prm) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr h
  exact absurd (h1.trans Cardinal.aleph0_le_continuum)
    (not_le.mpr (R_188.continuum_lt_card_Lam prm))

/-- **`L` is not projective.** -/
theorem not_projective : ¬ Module.Projective (MonoidAlgebra ℚ (R_188.G prm)) (L prm) := by
  classical
  intro hP
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hP
  let E : R_188.Lam prm → L prm := fun l => ⟨e prm l, Submodule.subset_span ⟨l, rfl⟩⟩
  -- the dual-basis expansion
  have expand : ∀ y : L prm,
      (y : MonoidAlgebra ℚ (R_188.G prm)) = ∑ x ∈ (s y).support, s y x * (x : _) := by
    intro y
    have := congrArg (fun f => (f y : MonoidAlgebra ℚ (R_188.G prm))) hs
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_smul, smul_eq_mul] at this
    exact this.symm
  let N : R_188.Lam prm → Finset (R_188.Lam prm) := fun l =>
    (s (E l)).support.biUnion fun x => labels prm (x : MonoidAlgebra ℚ (R_188.G prm))
  -- the countable closed set `D`
  have hinf : Infinite (R_188.Lam prm) := Cardinal.infinite_iff.mpr
    (le_of_lt (lt_of_le_of_lt Cardinal.aleph0_le_continuum (R_188.continuum_lt_card_Lam prm)))
  let f : ℕ ↪ R_188.Lam prm := Infinite.natEmbedding _
  let Dseq : ℕ → Set (R_188.Lam prm) := fun n => Nat.rec (Set.range f)
    (fun _ Dn => Dn ∪ ⋃ d ∈ Dn, (N d : Set (R_188.Lam prm))) n
  let D : Set (R_188.Lam prm) := ⋃ n, Dseq n
  have hDc : D.Countable := by
    refine Set.countable_iUnion fun n => ?_
    induction n with
    | zero => exact Set.countable_range f
    | succ n ih => exact ih.union (ih.biUnion fun d _ => (N d).countable_toSet)
  have hDclosed : ∀ d ∈ D, (N d : Set (R_188.Lam prm)) ⊆ D := by
    intro d hd
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hd
    intro l hl
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr (Set.mem_biUnion hn hl)⟩
  have hDinf : D.Infinite :=
    (Set.infinite_range_of_injective f.injective).mono (Set.subset_iUnion Dseq 0)
  obtain ⟨q, hq⟩ : ∃ q, q ∉ D := by
    by_contra hcon
    push Not at hcon
    exact not_countable_Lam prm ((Set.countable_univ_iff).mp
      (hDc.mono fun l _ => hcon l))
  -- apply `ρ_{q}` to the expansion of `e_q`
  have h1 := congrArg (ρ prm {q}) (expand (E q))
  rw [show ((E q : L prm) : MonoidAlgebra ℚ (R_188.G prm)) = e prm q from rfl, ρ_e,
    ite_eq_left (Set.mem_singleton q), map_sum] at h1
  obtain ⟨x, hxs, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
  rw [map_mul] at hx
  have hc : ρ prm {q} (s (E q) x) ≠ 0 := left_ne_zero_of_mul hx
  have hxq : ρ prm {q} (x : MonoidAlgebra ℚ (R_188.G prm)) ≠ 0 := right_ne_zero_of_mul hx
  -- choose `d ∈ D` not among the labels of `s(e_q)(x)`
  obtain ⟨d, hdD, hdl⟩ := hDinf.exists_notMem_finset (labels prm (s (E q) x))
  have hdq : d ≠ q := fun h => hq (h ▸ hdD)
  let S2 : Set (R_188.Lam prm) := {d, q}
  have hc2 : ρ prm S2 (s (E q) x) = ρ prm {q} (s (E q) x) := by
    refine ρ_congr prm _ fun l hl => ?_
    have : l ≠ d := fun h => hdl (h ▸ hl)
    simp [S2, this]
  -- `e_d s(e_q)(x) = e_q s(e_d)(x)`
  have key : e prm d * s (E q) x = e prm q * s (E d) x := by
    have hEE : e prm d • E q = e prm q • E d := Subtype.ext (e_comm prm d q)
    have := congrArg (fun F => F x) (congrArg s hEE)
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using this
  have hkey := congrArg (ρ prm S2) key
  rw [map_mul, map_mul, ρ_e, ρ_e, ite_eq_left (Set.mem_insert d {q}),
    ite_eq_left (Set.mem_insert_of_mem d (Set.mem_singleton q)), one_mul, one_mul, hc2] at hkey
  have hsd : s (E d) x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hkey
    exact hc hkey
  -- so `labels(x) ⊆ D`, and `ρ_{q}(x) = ρ_∅(x) = 0`
  have hlab : ∀ l ∈ labels prm (x : MonoidAlgebra ℚ (R_188.G prm)), l ∈ D := fun l hl =>
    hDclosed d hdD (Finset.mem_coe.mpr (by
      change l ∈ (s (E d)).support.biUnion fun x => labels prm (x : MonoidAlgebra ℚ (R_188.G prm))
      exact Finset.mem_biUnion.mpr ⟨x, Finsupp.mem_support_iff.mpr hsd, hl⟩))
  have hρ : ρ prm {q} (x : MonoidAlgebra ℚ (R_188.G prm)) = ρ prm ∅ x := by
    refine ρ_congr prm _ fun l hl => ?_
    have : l ≠ q := fun h => hq (h ▸ hlab l hl)
    simp [this]
  exact hxq (hρ.trans (ρ_empty_L prm x.property))

end R_188.P70

/-- **`RING_000188` is not left hereditary**: the left ideal `∑_λ ℚG (1 - a_{0λ})` is not
projective. -/
@[dart_ring_property]
theorem not_P_70_left_R_188 (prm : R_188.Param.{u}) : ¬ P_70.left (R_188 prm) := fun h =>
  R_188.P70.not_projective prm (h (R_188.P70.L prm))

/-- **`RING_000188` is not right hereditary** (by the involution `g ↦ g⁻¹`). -/
@[dart_ring_property]
theorem not_P_70_right_R_188 (prm : R_188.Param.{u}) : ¬ P_70.right (R_188 prm) := fun h =>
  not_P_70_left_R_188 prm
    ((RingProperty.left_iff_right_of_antiAutomorphic (R_188.P74.antiAutomorphic prm)).mpr h)

end DartLean
