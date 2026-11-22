module

public import DartLean.Slop.Socle.IdempotentSplitting
public import DartLean.Slop.Rings.R_126.Basic
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.Slop.Socle.MaxRingCentralRegular
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_66.Properties
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Rings.R_66.Subsets
public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Rings.R_19.Properties
public import DartLean.Slop.Rings.R_126.WeylModuleWronskian
public import DartLean.Slop.RingProperties.P_98.Def

@[expose] public section

/-! # `R_126`: ring-property facts

Proofs of `P_m` facts about `R_126` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

/-! ### Injective non-surjective right multiplication on `N` for `RING_000126`

`N = S/M` (`S = A₁(ℚ)`, `M` a maximal right ideal) is a simple right `S`-module, i.e. a left
`Sᵐᵒᵖ`-module, and `R_66.opEquiv : S ≃ Sᵐᵒᵖ` turns it into a module over `A₁(ℚ)` in which every
nonzero element generates. `R_126.WeylModule.exists_injective_not_surjective` then gives `b ∈ S` with
`n ↦ n b` injective and not surjective. -/

namespace R_126

variable (prm : R_126.Param)

theorem hgen_opEquiv : ∀ u : R_126N prm, u ≠ 0 → ∀ w : R_126N prm,
    ∃ s : R_66, w = (R_66.opEquiv : R_66 →+* R_66op) s • u := by
  intro u hu w
  obtain ⟨t, ht⟩ := exists_smul_eq prm hu w
  exact ⟨R_66.opEquiv.symm t, by simp [ht]⟩

/-- For `RING_000126`: some `b ≠ 0` in `S` acts on `N = S/M` (on the right)
injectively but not surjectively. -/
theorem lemmaW : ∃ b : R_66, b ≠ 0 ∧
    (∀ n : R_126N prm, (MulOpposite.op b : R_66op) • n = 0 → n = 0) ∧
    ∃ m : R_126N prm, ∀ n : R_126N prm, (MulOpposite.op b : R_66op) • n ≠ m := by
  obtain ⟨b, hb, hinj, hns⟩ := R_126.WeylModule.exists_injective_not_surjective
    (R_66.opEquiv : R_66 →+* R_66op) (hgen_opEquiv prm) (v1 prm) (v1_ne_zero prm)
  refine ⟨(R_66.opEquiv b).unop, ?_, ?_, ?_⟩
  · simpa using hb
  · simpa using hinj
  · simpa using hns

end R_126

end DartLean

namespace DartLean

/-! Local shortcuts for the bimodule actions on `R_126N` (instance search for these is slow). -/
noncomputable local instance (prm : R_126.Param) : DistribMulAction (ℤ × R_66) (R_126N prm) :=
  inferInstance
noncomputable local instance (prm : R_126.Param) : DistribMulAction (ℤ × R_66)ᵐᵒᵖ (R_126N prm) :=
  inferInstance
noncomputable local instance (prm : R_126.Param) : SMulZeroClass (ℤ × R_66) (R_126N prm) :=
  inferInstance
noncomputable local instance (prm : R_126.Param) : SMulZeroClass (ℤ × R_66)ᵐᵒᵖ (R_126N prm) :=
  inferInstance
noncomputable local instance (prm : R_126.Param) : DistribSMul (ℤ × R_66) (R_126N prm) :=
  inferInstance

section

/-- **`RING_000126` has nilpotent Jacobson radical (`PROP_000021`)**: the diagonal `ℤ × S` is
semiprimitive (`ℤ`, and the simple Weyl algebra `S`), so `J` is the square-zero off-diagonal
ideal. -/
@[dart_ring_property]
theorem P_21_R_126 (prm : R_126.Param) : P_21 (R_126 prm) :=
  TrivSqZeroExt.isNilpotent_jacobson_of_jacobson_eq_bot (M := R_126N prm)
    (jacobson_prod_eq_bot jacobson_int_eq_bot R_66_jacobson_eq)

end

section

/-- **`RING_000126` is 2-primal** (`PROP_000034`).  The kernel `0 ⊕ N ⊕ 0` of the diagonal
projection `T → ℤ × S` squares to zero and `ℤ × S` is reduced (a product of domains), so the
nilpotents are exactly that kernel (`RadicalShape.P_33_of_isReduced_quotient`, NI) and lie in every
prime ideal (`RadicalShape.mem_of_isPrimeIdeal_of_sqZero`); `NITwoPrimal.P_34_of_P_33` concludes. -/
@[dart_ring_property]
theorem P_34_R_126 (prm : R_126.Param) : P_34 (R_126 prm) := by
  have : IsDomain R_66 := R_66_isDomain
  let f : R_126 prm →+* ℤ × R_66 := TrivSqZeroExt.fstRingHom (ℤ × R_66) (R_126N prm)
  have hsq : ∀ x y : R_126 prm, f x = 0 → f y = 0 → x * y = 0 := fun x y hx hy => by
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [R_126.fst_mul, hx', zero_mul]; rfl
    · rw [R_126.snd_mul, hx', hy', zero_smul, MulOpposite.op_zero, zero_smul, add_zero]; rfl
  have hNI : P_33 (R_126 prm) := RadicalShape.P_33_of_isReduced_quotient f fun x hx =>
    ⟨2, by rw [pow_two]; exact hsq x x hx hx⟩
  refine NITwoPrimal.P_34_of_P_33 hNI fun P hP x hx => ?_
  have hfx : f x = 0 := IsReduced.eq_zero _ (hx.map f)
  exact RadicalShape.mem_of_isPrimeIdeal_of_sqZero f hsq hP hfx

end

section

/-- **`RING_000126` is left nonsingular** (`PROP_000073`).  Let `l(y)` be essential.  It meets the
left ideal `R E₁₁ = ℤ E₁₁`, so `a E₁₁ y = 0` for some `a ≠ 0`, forcing `y₁₁ = 0`, `y₁₂ = 0` (`N`
torsion-free).  For `y = b E₂₂` and any `0 ≠ n₀ ∈ N`, `l(y)` meets `R n₀ E₁₂ = ℤ n₀ E₁₂`, giving
`k n₀ b = 0` with `k n₀ ≠ 0`, so `n₀ b = 0`; thus `N b = 0` and `b = 0` (`S` simple). -/
@[dart_ring_property]
theorem P_73_left_R_126 (prm : R_126.Param) : P_73.left (R_126 prm) := by
  intro y hy
  -- meeting a principal left ideal
  have hmeet : ∀ g : R_126 prm, g ≠ 0 → ∃ c : R_126 prm, c * g ≠ 0 ∧ c * g * y = 0 := by
    intro g hg
    have hne : Ideal.span {g} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hg
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hy _ hne)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hz).2
    exact ⟨c, hz0, (Submodule.mem_inf.mp hz).1 y rfl⟩
  -- step 1: `y₁₁ = 0`, `y₁₂ = 0`
  obtain ⟨c, hc0, hcy⟩ := hmeet (R_126.inl prm ((1 : ℤ), (0 : R_66))) (fun h => by
    simpa only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero, Prod.fst_zero, one_ne_zero]
        using congrArg (fun p : R_126 prm => p.fst.1) h)
  have hce : c * R_126.inl prm ((1 : ℤ), (0 : R_66)) = R_126.inl prm (c.fst.1, 0) := by
    rw [R_126.mul_eq]; refine R_126.ext' prm ?_ ?_ <;> simp only [TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.inl_mul, TrivSqZeroExt.snd_inl, smul_zero, R_126.op_diag_smul,
        MulOpposite.op_zero, zero_smul, add_zero, TrivSqZeroExt.inr_zero, TrivSqZeroExt.fst_mul,
        Prod.ext_iff, Prod.fst_mul, mul_one, Prod.snd_mul, mul_zero, and_self,
        TrivSqZeroExt.snd_mul]
  rw [hce] at hc0 hcy
  have hc1 : c.fst.1 ≠ 0 := fun h => hc0 (by rw [h]; exact R_126.ext' prm rfl rfl)
  have hy1 : y.fst.1 = 0 := by
    have := congrArg (fun p : R_126 prm => p.fst.1) hcy
    simp only [R_126.fst_mul, R_126.fst_inl', Prod.fst_mul, R_126.fst_zero', Prod.fst_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hc1
  have hy2 : y.snd = 0 := by
    have := congrArg (fun p : R_126 prm => p.snd) hcy
    simp only [R_126.snd_mul, R_126.fst_inl', R_126.snd_inl', R_126.snd_zero', smul_zero,
      add_zero, R_126.smul_def] at this
    exact R_126.int_smul_eq_zero prm hc1 this
  -- step 2: `y₂₂ = 0`
  have hb : y.fst.2 = 0 := by
    by_contra hb
    obtain ⟨n₀, hn₀⟩ := R_126.exists_op_smul_ne_zero prm hb
    have hn₀0 : n₀ ≠ 0 := fun h => hn₀ (by rw [h, smul_zero])
    obtain ⟨d, hd0, hdy⟩ := hmeet (R_126.inr prm n₀) (by rwa [Ne, R_126.inr_eq_zero])
    have hdn : d * R_126.inr prm n₀ = R_126.inr prm (d.fst.1 • n₀) := by
      rw [R_126.mul_eq]; refine R_126.ext' prm ?_ ?_ <;> simp only [TrivSqZeroExt.fst_inr,
          mul_zero, TrivSqZeroExt.inl_zero, TrivSqZeroExt.snd_inr, R_126.smul_def,
          MulOpposite.op_zero, zero_smul, add_zero, TrivSqZeroExt.inr_smul, zsmul_eq_mul, zero_add,
          TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_intCast, TrivSqZeroExt.snd_mul,
          Prod.fst_intCast, Int.cast_eq, TrivSqZeroExt.snd_intCast, smul_zero]
    rw [hdn] at hd0 hdy
    have hd1 : d.fst.1 ≠ 0 := fun h => hd0 (by rw [h, zero_smul, R_126.inr_eq_zero])
    have hyv : y = R_126.inl prm ((0 : ℤ), y.fst.2) := R_126.ext' prm (Prod.ext hy1 rfl) hy2
    rw [hyv, R_126.inr_mul_inl, R_126.inr_eq_zero, ← Int.cast_smul_eq_zsmul ℚ,
      R_126.smul_rat_comm, Int.cast_smul_eq_zsmul] at hdy
    exact hn₀ (R_126.int_smul_eq_zero prm hd1 hdy)
  exact R_126.ext' prm (Prod.ext hy1 hb) hy2

end

section

namespace R_126

/-- No finitely generated `ℤ`-submodule of `N` contains the whole line `ℚ v`. -/
theorem not_rat_line_le_fg (prm : R_126.Param) {P : Submodule ℤ (R_126N prm)} (hP : P.FG)
    (h : ∀ q : ℚ, q • v1 prm ∈ P) : False := by
  let φ : ℚ →ₗ[ℤ] R_126N prm :=
    (LinearMap.toSpanSingleton ℚ (R_126N prm) (v1 prm)).toAddMonoidHom.toIntLinearMap
  have hφ : Function.Injective φ := by
    intro p q hpq
    change p • v1 prm = q • v1 prm at hpq
    rw [← sub_eq_zero, ← sub_smul] at hpq
    rcases smul_eq_zero.mp hpq with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 (v1_ne_zero prm)
  have hle : Submodule.map φ ⊤ ≤ P := by
    rintro _ ⟨q, -, rfl⟩
    exact h q
  have hfg : (⊤ : Submodule ℤ ℚ).FG :=
    Submodule.fg_of_fg_map_injective φ hφ (Submodule.FG.of_le hP hle)
  exact not_module_finite_int_rat ⟨hfg⟩

end R_126

/-- **`RING_000126` is not left coherent** (`PROP_000087`).  Take `0 ≠ a ∈ S` with `v a = 0` for
`v = 1 + M` (`M ≠ 0`) and `x = a E₂₂`.  Its left annihilator is `{z E₁₁ + m E₁₂ : m a = 0}`
(`S` is a domain), on whose `(1,2)`-entries `R` acts only through `ℤ`; so if it were finitely
generated, its `(1,2)`-entries would lie in a finitely generated `ℤ`-submodule of `N`, yet they
contain the line `ℚ v`.  Hence the principal left ideal `R x` is not finitely presented. -/
@[dart_ring_property]
theorem not_P_87_left_R_126 (prm : R_126.Param) : ¬ P_87.left (R_126 prm) := by
  intro h
  have : IsDomain R_66 := R_66_isDomain
  obtain ⟨m, hmM, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (R_126.M_ne_bot prm)
  set a : R_66 := m.unop with ha
  have ha0 : a ≠ 0 := fun h0 => hm0 (by rw [← MulOpposite.op_unop m, ← ha, h0, MulOpposite.op_zero])
  have hva : (MulOpposite.op a : R_66op) • R_126.v1 prm = 0 := by
    rw [R_126.smul_v1, Submodule.Quotient.mk_eq_zero, ha, MulOpposite.op_unop]
    exact hmM
  set x : R_126 prm := R_126.inl prm ((0 : ℤ), a) with hx
  set I : Ideal (R_126 prm) := Ideal.span {x}
  have hfp : Module.FinitePresentation (R_126 prm) I := h I ⟨{x},
      by simp only [Finset.coe_singleton, I]⟩
  let l : R_126 prm →ₗ[R_126 prm] I :=
    (LinearMap.toSpanSingleton (R_126 prm) (R_126 prm) x).codRestrict I
      (fun r => I.mul_mem_left r (Ideal.subset_span rfl))
  have hl : Function.Surjective l := by
    rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨r, rfl⟩
  have hK := Module.FinitePresentation.fg_ker l hl
  have hmemK : ∀ g : R_126 prm, g ∈ LinearMap.ker l ↔ g * x = 0 := fun g => by
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    exact Iff.rfl
  have hfst : ∀ g ∈ LinearMap.ker l, g.fst.2 = 0 := fun g hg => by
    have h1 := congrArg (fun p : R_126 prm => p.fst.2) ((hmemK g).1 hg)
    simp only [hx, R_126.fst_mul, R_126.fst_inl', Prod.snd_mul, R_126.fst_zero',
      Prod.snd_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right ha0
  obtain ⟨G, hG⟩ := hK
  classical
  set P : Submodule ℤ (R_126N prm) := Submodule.span ℤ ((G.image TrivSqZeroExt.snd : Finset _) :
    Set (R_126N prm))
  have hPfg : P.FG := ⟨_, rfl⟩
  have hsnd : ∀ g ∈ LinearMap.ker l, g.snd ∈ P := by
    intro g hg
    rw [← hG] at hg
    induction hg using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (by simpa only [Finset.coe_image, Set.mem_image,
        SetLike.mem_coe] using ⟨y, hy, rfl⟩)
    | zero => exact P.zero_mem
    | add y z _ _ hy hz => exact P.add_mem hy hz
    | smul r y hyK hy =>
      have h2 : y.fst.2 = 0 := hfst y (hG ▸ hyK)
      rw [smul_eq_mul, R_126.snd_mul, R_126.op_diag_smul, h2, MulOpposite.op_zero, zero_smul,
        add_zero, R_126.smul_def]
      exact Submodule.smul_mem _ _ hy
  refine R_126.not_rat_line_le_fg prm hPfg fun q => ?_
  have hmem : R_126.inr prm (q • R_126.v1 prm) ∈ LinearMap.ker l := by
    rw [hmemK, hx, R_126.inr_mul_inl, R_126.smul_rat_comm, hva, smul_zero, R_126.inr_eq_zero]
  exact hsnd _ hmem

end

section

namespace R_126

variable (prm : R_126.Param)

local notation "T" => R_66op

/-- `(1, 0, s)` is regular when `s ≠ 0` and `n ↦ n s` is injective on `N`. -/
theorem inl_one_mem_nonZeroDivisors {s : R_66} (hs : s ≠ 0)
    (hinj : ∀ n : R_126N prm, (MulOpposite.op s : T) • n = 0 → n = 0) :
    inl prm ((1 : ℤ), s) ∈ nonZeroDivisors (R_126 prm) := by
  have : IsDomain R_66 := R_66_isDomain
  constructor
  · intro y hy
    have h1 := congrArg (fun z : R_126 prm => z.fst.1) hy
    have h2 := congrArg (fun z : R_126 prm => z.fst.2) hy
    have h3 := congrArg (fun z : R_126 prm => z.snd) hy
    simp only [R_126.fst_mul, R_126.snd_mul, fst_inl', snd_inl', Prod.fst_mul, Prod.snd_mul,
      one_mul, smul_zero, add_zero, fst_zero', snd_zero', Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
    rw [R_126.smul_def, one_smul] at h3
    exact ext' prm (Prod.ext h1 ((mul_eq_zero.1 h2).resolve_left hs)) h3
  · intro y hy
    have h1 := congrArg (fun z : R_126 prm => z.fst.1) hy
    have h2 := congrArg (fun z : R_126 prm => z.fst.2) hy
    have h3 := congrArg (fun z : R_126 prm => z.snd) hy
    simp only [R_126.fst_mul, R_126.snd_mul, fst_inl', snd_inl', Prod.fst_mul, Prod.snd_mul,
      mul_one, smul_zero, zero_add, fst_zero', snd_zero', Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
    rw [R_126.op_smul_def] at h3
    exact ext' prm (Prod.ext h1 ((mul_eq_zero.1 h2).resolve_right hs)) (hinj _ h3)

/-- For `RING_000126`: there are `a, b ≠ 0` in `S` with `v b = 0` (`v = 1 + M`) and
`n ↦ n a b` injective on `N = S/M`. -/
theorem lemmaO : ∃ a b : R_66, a ≠ 0 ∧ b ≠ 0 ∧ (MulOpposite.op b : T) • v1 prm = 0 ∧
    ∀ n : R_126N prm, (MulOpposite.op b : T) • (MulOpposite.op a : T) • n = 0 → n = 0 := by
  obtain ⟨a, b, ha, hb, hbu, hinj⟩ := R_126.WeylModule.exists_mul_injective
    (R_66.opEquiv : R_66 →+* R_66op) (hgen_opEquiv prm) (v1 prm) (v1_ne_zero prm)
  refine ⟨(R_66.opEquiv a).unop, (R_66.opEquiv b).unop, ?_, ?_, ?_, ?_⟩
  · simpa only [ne_eq, MulOpposite.unop_eq_zero_iff, EmbeddingLike.map_eq_zero_iff] using ha
  · simpa only [ne_eq, MulOpposite.unop_eq_zero_iff, EmbeddingLike.map_eq_zero_iff] using hb
  · simpa only [MulOpposite.op_unop, RingHom.coe_coe] using hbu
  · simpa only [MulOpposite.op_unop, RingHom.coe_coe] using hinj

end R_126

/-- **`RING_000126` is not left Ore** (`PROP_000094`).  With `b` from `R_126.lemmaW` (`n ↦ n b`
injective, `m ∉ N b`), `s = (1, 0, b)` is regular and `r = (0, m, 0)`; a left Ore pair
`s' r = r' s` reads `a' m = r'₁₂ b` in the `(1,2)`-entry, with `a' = s'₁₁ ≠ 0` an integer
(`s'` is regular), so `m = (r'₁₂/a') b ∈ N b` — `N b` is a `ℚ`-subspace. -/
@[dart_ring_property]
theorem not_P_94_left_R_126 (prm : R_126.Param) : ¬ P_94.left (R_126 prm) := by
  rintro ⟨inst⟩
  obtain ⟨b, hb, hinj, m, hm⟩ := R_126.lemmaW prm
  set s : nonZeroDivisors (R_126 prm) :=
    ⟨R_126.inl prm ((1 : ℤ), b), R_126.inl_one_mem_nonZeroDivisors prm hb hinj⟩
  have he := OreLocalization.ore_eq (S := nonZeroDivisors (R_126 prm)) (R_126.inr prm m) s
  set s' := OreLocalization.oreDenom (S := nonZeroDivisors (R_126 prm)) (R_126.inr prm m) s
  set r' := OreLocalization.oreNum (S := nonZeroDivisors (R_126 prm)) (R_126.inr prm m) s
  have h3 := congrArg (fun z : R_126 prm => z.snd) he
  simp only [s, R_126.snd_mul, R_126.fst_inr', R_126.snd_inr', R_126.fst_inl', R_126.snd_inl',
    smul_zero, zero_add] at h3
  rw [R_126.op_smul_def, R_126.op_smul_def, R_126.smul_def] at h3
  simp only [MulOpposite.unop_zero, Prod.snd_zero, MulOpposite.op_zero, zero_smul, add_zero,
    MulOpposite.unop_op] at h3
  -- `a' = s'₁₁ ≠ 0`
  have hα : (s' : R_126 prm).fst.1 ≠ 0 := by
    intro hα
    have h0 : (s' : R_126 prm) * R_126.inl prm ((1 : ℤ), (0 : R_66)) = 0 := by
      refine R_126.ext' prm ?_ ?_
      · rw [R_126.fst_mul]
        exact Prod.ext (by simp only [TrivSqZeroExt.fst_inl, Prod.fst_mul, hα, mul_one,
            TrivSqZeroExt.fst_zero, Prod.fst_zero]) (by simp)
      · simp only [R_126.snd_mul, TrivSqZeroExt.snd_inl, smul_zero, TrivSqZeroExt.fst_inl,
            R_126.op_smul_def, MulOpposite.unop_op, MulOpposite.op_zero, zero_smul,
            add_zero, TrivSqZeroExt.snd_zero]
    have := s'.property.1 _ h0
    have h1 := congrArg (fun z : R_126 prm => z.fst.1) this
    simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero, Prod.fst_zero, one_ne_zero] at h1
  apply hm (((s' : R_126 prm).fst.1 : ℚ)⁻¹ • r'.snd)
  rw [R_126.smul_rat_comm, ← h3, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Int.cast_ne_zero.2 hα), one_smul]

/-- **`RING_000126` is not right Ore** (`PROP_000094`).  `R_126.lemmaO` gives `a, b ≠ 0` with
`v b = 0` and `n ↦ n a b` injective, so `s = (1, 0, ab)` is regular.  For `r = (0, 0, a)` a right
Ore pair `r s' = s r'` gives `a s'₂₂ = ab r'₂₂`, i.e. `s'₂₂ = b r'₂₂`, and then
`(0, v, 0) s' = (0, v s'₂₂, 0) = 0`, contradicting regularity of `s'`. -/
@[dart_ring_property]
theorem not_P_94_right_R_126 (prm : R_126.Param) : ¬ P_94.right (R_126 prm) := by
  rintro ⟨inst⟩
  have : IsDomain R_66 := R_66_isDomain
  obtain ⟨a, b, ha, hb, hbv, hinj⟩ := R_126.lemmaO prm
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hs := R_126.inl_one_mem_nonZeroDivisors prm hab (fun n hn => hinj n (by
    rwa [MulOpposite.op_mul, mul_smul] at hn))
  have hs' : MulOpposite.op (R_126.inl prm ((1 : ℤ), a * b)) ∈
      nonZeroDivisors (R_126 prm)ᵐᵒᵖ := by
    constructor
    · intro y h
      exact MulOpposite.unop_injective (hs.2 _ (congrArg MulOpposite.unop h))
    · intro y h
      exact MulOpposite.unop_injective (hs.1 _ (congrArg MulOpposite.unop h))
  set s : nonZeroDivisors (R_126 prm)ᵐᵒᵖ := ⟨_, hs'⟩
  set r : (R_126 prm)ᵐᵒᵖ := MulOpposite.op (R_126.inl prm ((0 : ℤ), a))
  have he := OreLocalization.ore_eq (S := nonZeroDivisors (R_126 prm)ᵐᵒᵖ) r s
  set s' := OreLocalization.oreDenom (S := nonZeroDivisors (R_126 prm)ᵐᵒᵖ) r s
  set r' := OreLocalization.oreNum (S := nonZeroDivisors (R_126 prm)ᵐᵒᵖ) r s
  have he' := congrArg (fun z : (R_126 prm)ᵐᵒᵖ => z.unop.fst.2) he
  simp only [s, r, MulOpposite.unop_mul, MulOpposite.unop_op, R_126.fst_mul, Prod.snd_mul,
    R_126.fst_inl'] at he'
  have hβ : (s' : (R_126 prm)ᵐᵒᵖ).unop.fst.2 = b * r'.unop.fst.2 :=
    mul_left_cancel₀ ha (by rw [he', mul_assoc])
  have h0 : (s' : (R_126 prm)ᵐᵒᵖ) * MulOpposite.op (R_126.inr prm (R_126.v1 prm)) = 0 := by
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero, R_126.mul_eq]
    refine R_126.ext' prm ?_ ?_
    · simp only [TrivSqZeroExt.fst_inr, zero_mul, TrivSqZeroExt.inl_zero, zero_smul,
          TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.inr_smul, TrivSqZeroExt.fst_smul,
          smul_zero, TrivSqZeroExt.fst_zero]
    · simp only [R_126.fst_inr', R_126.snd_inr', R_126.snd_add', R_126.snd_inl', R_126.snd_inr',
        zero_add, R_126.snd_zero']
      rw [R_126.smul_def, R_126.op_smul_def]
      simp only [Prod.fst_zero, zero_smul, zero_add, MulOpposite.unop_op, hβ,
        MulOpposite.op_mul, mul_smul, hbv, smul_zero]
  have := s'.property.1 _ h0
  rw [MulOpposite.op_eq_zero_iff, R_126.inr_eq_zero] at this
  exact R_126.v1_ne_zero prm this

end

section

namespace R_126

variable (prm : R_126.Param)

local notation "Rop" => (R_126 prm)ᵐᵒᵖ

/-- The right ideal `H = 0 ⊕ N ⊕ 0`, as a left ideal of `Rᵐᵒᵖ`. -/
def offRight : Ideal (R_126 prm)ᵐᵒᵖ where
  carrier := {z | z.unop.fst = 0}
  add_mem' {a b} ha hb := by
    change (a.unop + b.unop).fst = 0
    rw [fst_add', ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c z hz := by
    change (z.unop * c.unop).fst = 0
    rw [R_126.fst_mul, hz, zero_mul]

theorem mem_offRight {z : (R_126 prm)ᵐᵒᵖ} : z ∈ offRight prm ↔ z.unop.fst = 0 := Iff.rfl

/-- A right ideal containing a nonzero `(1,2)`-entry contains `H`. -/
theorem offRight_le {I : Ideal (R_126 prm)ᵐᵒᵖ} {w : R_126N prm} (hw : w ≠ 0)
    (h : MulOpposite.op (inr prm w) ∈ I) : offRight prm ≤ I := by
  intro z hz
  obtain ⟨t, ht⟩ := exists_smul_eq prm hw z.unop.snd
  have hz' : z = MulOpposite.op (inl prm ((0 : ℤ), t.unop)) * MulOpposite.op (inr prm w) := by
    rw [← MulOpposite.op_mul, inr_mul_inl, MulOpposite.op_unop, ht]
    exact MulOpposite.unop_injective (ext' prm hz rfl)
  rw [hz']
  exact I.mul_mem_left _ h

theorem offRight_ne_bot : offRight prm ≠ ⊥ := by
  intro h
  have h1 : MulOpposite.op (inr prm (v1 prm)) ∈ offRight prm := rfl
  rw [h, Ideal.mem_bot, MulOpposite.op_eq_zero_iff, inr_eq_zero] at h1
  exact v1_ne_zero prm h1

theorem isAtom_offRight : IsAtom (offRight prm) := by
  refine ⟨offRight_ne_bot prm, fun I hI => ?_⟩
  by_contra hne
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hz1 : z.unop.fst = 0 := hI.le hz
  have hzz : z = MulOpposite.op (inr prm z.unop.snd) :=
    MulOpposite.unop_injective (ext' prm hz1 rfl)
  have hw : z.unop.snd ≠ 0 := fun h0 => hz0 (by rw [hzz, h0]; simp)
  rw [hzz] at hz
  exact hI.not_ge (offRight_le prm hw hz)

/-- Every minimal right ideal is `H`. -/
theorem eq_offRight_of_isAtom {I : Ideal (R_126 prm)ᵐᵒᵖ} (hI : IsAtom I) : I = offRight prm := by
  have : IsDomain R_66 := R_66_isDomain
  have hH : ∀ {w : R_126N prm}, w ≠ 0 → MulOpposite.op (inr prm w) ∈ I → I = offRight prm :=
    fun hw h => ((hI.le_iff.mp (offRight_le prm hw h)).resolve_left (offRight_ne_bot prm)).symm
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI.1
  set y := z.unop with hy
  have hmulr : ∀ r : R_126 prm, MulOpposite.op (y * r) ∈ I := fun r => by
    rw [MulOpposite.op_mul, hy, MulOpposite.op_unop]; exact I.mul_mem_left _ hz
  by_cases ha : y.fst.1 = 0
  · by_cases hb : y.fst.2 = 0
    · have hyy : z = MulOpposite.op (inr prm y.snd) :=
        MulOpposite.unop_injective (ext' prm (Prod.ext ha hb) rfl)
      have hw : y.snd ≠ 0 := fun h0 => hz0 (by rw [hyy, h0]; simp)
      exact hH hw (hyy ▸ hz)
    · exfalso
      set g : R_126 prm := y * inl prm ((0 : ℤ), R_66.x) with hg
      have hgfst : g.fst.2 = y.fst.2 * R_66.x := by rw [hg, R_126.fst_mul]; rfl
      have hJ : Ideal.span {MulOpposite.op g} ≤ I :=
        (Ideal.span_singleton_le_iff_mem _).2 (hmulr _)
      have hJ0 : Ideal.span {MulOpposite.op g} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot, MulOpposite.op_eq_zero_iff]
        intro h0
        have := congrArg (fun p : R_126 prm => p.fst.2) h0
        simp only [hgfst, R_126.fst_zero', Prod.snd_zero] at this
        exact mul_ne_zero hb R_66.x_ne_zero this
      have heq := (hI.le_iff.mp hJ).resolve_left hJ0
      rw [← heq] at hz
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hz
      have h2 := congrArg (fun p : (R_126 prm)ᵐᵒᵖ => p.unop.fst.2) hc
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, R_126.fst_mul, Prod.snd_mul,
        hgfst] at h2
      rw [← hy, mul_assoc] at h2
      have h3 : R_66.x * (c.unop.fst.2) = 1 := mul_left_cancel₀ hb (h2.trans (mul_one _).symm)
      exact R_66.not_x_mul_eq_one _ h3
  · exfalso
    have hw : y.fst • v1 prm ≠ 0 := by
      rw [R_126.smul_def]
      exact fun h => v1_ne_zero prm (int_smul_eq_zero prm ha h)
    have hm : y * inr prm (v1 prm) = inr prm (y.fst • v1 prm) := by
      rw [mul_eq]; refine ext' prm ?_ ?_ <;> simp only [TrivSqZeroExt.fst_inr, mul_zero,
          TrivSqZeroExt.inl_zero, TrivSqZeroExt.snd_inr, MulOpposite.op_zero, zero_smul, add_zero,
          TrivSqZeroExt.inr_smul, zero_add, TrivSqZeroExt.fst_smul, smul_eq_mul,
          TrivSqZeroExt.snd_smul]
    have := hH hw (hm ▸ hmulr _)
    rw [this] at hz
    exact ha (by rw [(mem_offRight prm).1 hz]; rfl)

end R_126

/-- **`RING_000126` has simple right socle** (`PROP_000098`).  The only minimal right ideal is
`H = 0 ⊕ N ⊕ 0`: a right ideal with an element of nonzero `(1,1)`-entry contains `H` properly;
one with an element `y`, `y₁₁ = 0 ≠ y₂₂`, properly contains `y (x E₂₂) R` (`x` has no right inverse
in the domain `S`); and `H` is minimal since `N_S` is simple.  So the right socle is `H`, simple. -/
@[dart_ring_property]
theorem P_98_right_R_126 (prm : R_126.Param) : P_98.right (R_126 prm) := by
  change IsSimpleModule (R_126 prm)ᵐᵒᵖ (Ring.socle (R_126 prm)ᵐᵒᵖ)
  have hsoc : Ring.socle (R_126 prm)ᵐᵒᵖ = R_126.offRight prm := by
    rw [socle_eq_sSup_atoms]
    have : {p : Ideal (R_126 prm)ᵐᵒᵖ | IsAtom p} = {R_126.offRight prm} := by
      ext I
      exact ⟨fun hI => R_126.eq_offRight_of_isAtom prm hI,
        fun hI => hI ▸ R_126.isAtom_offRight prm⟩
    rw [this, sSup_singleton]
  rw [isSimpleModule_iff_isAtom, hsoc]
  exact R_126.isAtom_offRight prm

end

section

namespace R_126

/-- `2 · x` computed in `R_126`. -/
theorem two_mul_eq (prm : R_126.Param) (x : R_126 prm) :
    inl prm ((2 : ℤ), (0 : R_66)) * x = inl prm ((2 * x.fst.1, 0)) + inr prm (x.snd + x.snd) := by
  rw [mul_eq]
  refine ext' prm ?_ ?_
  · simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.inl_mul, TrivSqZeroExt.snd_inl, smul_zero,
        add_zero, TrivSqZeroExt.inr_smul, fst_add', TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_smul,
        TrivSqZeroExt.fst_inr, smul_eq_mul, mul_zero, TrivSqZeroExt.inr_add, TrivSqZeroExt.fst_add,
        Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, zero_mul, and_self]
  · simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.inl_mul, R_126.smul_def, two_zsmul,
        TrivSqZeroExt.snd_inl, smul_zero, add_zero, TrivSqZeroExt.inr_add, snd_add',
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr, zero_add]

end R_126

/-- **`RING_000126` has zero left socle** (`PROP_000100` fails on the left): there are no minimal
left ideals.  Every nonzero `x` has a nonzero left multiple `y` with `x ∉ R y`: `y = 2x` when
`x₂₂ = 0` (`ℤ` and the `ℚ`-space `N` have no element `2r = 1`), and `y = 2 (z E₁₂) x = 2 z x₂₂ E₁₂`
with `z x₂₂ ≠ 0` otherwise (then `R y ⊆ 0 ⊕ N ⊕ 0 ∌ x`). -/
@[dart_ring_property]
theorem not_P_100_left_R_126 (prm : R_126.Param) : ¬ P_100.left (R_126 prm) := by
  refine not_P_100_of_socle_eq_bot (socle_eq_bot_of_exists_lt fun x hx0 => ?_)
  set two : R_126 prm := R_126.inl prm ((2 : ℤ), (0 : R_66)) with htwo
  by_cases hb : x.fst.2 = 0
  · refine ⟨two * x, ⟨two, rfl⟩, ?_, fun r hr => ?_⟩
    · intro h
      rw [htwo, R_126.two_mul_eq] at h
      apply hx0
      have h1 : 2 * x.fst.1 = 0 := by
        simpa only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, TrivSqZeroExt.inr_add,
            R_126.fst_add', TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr,
            add_zero, TrivSqZeroExt.fst_zero, Prod.fst_zero]
            using congrArg (fun p : R_126 prm => p.fst.1) h
      have h2 : (2 : ℤ) • x.snd = 0 := by
        rw [two_zsmul]; simpa only [TrivSqZeroExt.inr_add, R_126.snd_add', TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_zero]
            using congrArg (fun p : R_126 prm => p.snd) h
      have h1' : x.fst.1 = 0 := by omega
      have h2' : x.snd = 0 := R_126.int_smul_eq_zero prm two_ne_zero h2
      exact R_126.ext' prm (Prod.ext (by rw [R_126.fst_zero']; exact h1') hb) h2'
    · rw [htwo, R_126.two_mul_eq, R_126.mul_eq] at hr
      have h1 : x.fst.1 = r.fst.1 * (2 * x.fst.1) := by
        simpa only [TrivSqZeroExt.inr_add, R_126.fst_add', TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.inl_mul,
            R_126.snd_add', TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr,
            zero_add, smul_add, TrivSqZeroExt.inr_smul, TrivSqZeroExt.fst_mul,
            TrivSqZeroExt.fst_smul, smul_eq_mul, mul_zero, smul_zero, Prod.fst_mul]
            using congrArg (fun p : R_126 prm => p.fst.1) hr
      have h2 : x.snd = (r.fst.1 * 2) • x.snd := by
        rw [mul_smul, two_zsmul, smul_add]
        simpa only [TrivSqZeroExt.inr_add, R_126.fst_add', TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.inl_mul,
            R_126.snd_add', TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr,
            zero_add, smul_add, R_126.smul_def, R_126.op_diag_smul, MulOpposite.op_zero,
            zero_smul, TrivSqZeroExt.inr_smul, zsmul_eq_mul, TrivSqZeroExt.snd_mul, smul_zero,
            TrivSqZeroExt.fst_intCast, Prod.fst_intCast, Int.cast_eq,
            TrivSqZeroExt.snd_intCast] using congrArg (fun p : R_126 prm => p.snd) hr
      by_cases ha : x.fst.1 = 0
      · have hn : x.snd ≠ 0 := fun hn => hx0 (R_126.ext' prm (Prod.ext ha hb) hn)
        have h3 : (1 - r.fst.1 * 2) • x.snd = 0 := by
          rw [sub_smul, one_smul]; exact sub_eq_zero.mpr h2
        have h4 := R_126.int_smul_eq_zero prm (by omega) h3
        exact hn h4
      · have h3 : (1 - r.fst.1 * 2) * x.fst.1 = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h4 | h4
        · omega
        · exact ha h4
  · obtain ⟨z, hz⟩ := R_126.exists_op_smul_ne_zero prm hb
    refine ⟨two * (R_126.inr prm z * x), ⟨two * R_126.inr prm z, by rw [mul_assoc]⟩, ?_,
      fun r hr => ?_⟩
    · intro h
      rw [htwo, R_126.two_mul_eq] at h
      have h2 := congrArg (fun p : R_126 prm => p.snd) h
      simp only [R_126.snd_add', R_126.snd_inl', R_126.snd_inr', R_126.snd_zero', zero_add,
        ← two_zsmul] at h2
      have h3 := R_126.int_smul_eq_zero prm two_ne_zero h2
      rw [R_126.mul_eq] at h3
      exact hz (by simpa only [TrivSqZeroExt.fst_inr, zero_mul, TrivSqZeroExt.inl_zero, zero_smul,
          TrivSqZeroExt.snd_inr, R_126.op_diag_smul, zero_add] using h3)
    · have h1 := congrArg (fun p : R_126 prm => p.fst.2) hr
      rw [htwo, R_126.mul_eq, R_126.two_mul_eq] at h1
      exact hb (by simpa only [TrivSqZeroExt.inr_add, R_126.fst_add', TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.inl_mul,
          R_126.snd_add', TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr,
          zero_add, smul_add, TrivSqZeroExt.inr_smul, TrivSqZeroExt.fst_mul,
          TrivSqZeroExt.fst_smul, smul_eq_mul, mul_zero, smul_zero, Prod.snd_mul] using h1)

end

section

/-- **`RING_000126` is not right CS** (`PROP_000110`).  With `b ≠ 0`, `m ∉ N b` (`R_126.lemmaW`),
the right ideal `W = (0, m, b) R` is essential in no direct summand `D = εR` (`ε` idempotent):
`g = (0, m, b) = ε g` forces `ε₂₂ = 1`; then `ε₁₁ = 0` would give `m = ε₁₂ b ∈ N b`, while
`ε₁₁ = 1` forces `ε = 1`, `D = R`, and `W` misses the nonzero right ideal `E₁₁ R`. -/
@[dart_ring_property]
theorem not_P_110_right_R_126 (prm : R_126.Param) : ¬ P_110.right (R_126 prm) := by
  intro h
  have : IsDomain R_66 := R_66_isDomain
  obtain ⟨b, hb, -, m, hm⟩ := R_126.lemmaW prm
  set g : R_126 prm := R_126.inl prm ((0 : ℤ), b) + R_126.inr prm m with hg
  have hgfst : g.fst = ((0 : ℤ), b) := by simp only [hg, R_126.fst_add', TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero]
  have hgsnd : g.snd = m := by simp only [hg, R_126.snd_add', TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add]
  obtain ⟨D, ⟨D', hDD'⟩, hWD, hess⟩ := h (Ideal.span {MulOpposite.op g}) (by
    rw [Ne, Ideal.span_singleton_eq_bot, MulOpposite.op_eq_zero_iff]
    intro h0
    apply hb
    have := congrArg (fun z : R_126 prm => z.fst.2) h0
    simpa only [hgfst, TrivSqZeroExt.fst_zero, Prod.snd_zero] using this)
  have h1mem : (1 : (R_126 prm)ᵐᵒᵖ) ∈ D ⊔ D' := by rw [hDD'.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.1 h1mem
  have hfix : ∀ d ∈ D, d = d * e := by
    intro d hd
    have he'eq : e' = 1 - e := by rw [← hee]; abel
    have hde : d * e' ∈ D ⊓ D' := by
      refine ⟨?_, D'.mul_mem_left d he'⟩
      rw [he'eq, mul_sub, mul_one]
      exact D.sub_mem hd (D.mul_mem_left d he)
    rw [hDD'.inf_eq_bot, Submodule.mem_bot] at hde
    calc d = d * (e + e') := by rw [hee, mul_one]
      _ = d * e := by rw [mul_add, hde, add_zero]
  set ε := e.unop with hε
  have hgε : g = ε * g := congrArg MulOpposite.unop
    (hfix _ (hWD (Ideal.mem_span_singleton_self _)))
  have hεε : ε = ε * ε := congrArg MulOpposite.unop (hfix e he)
  have h1 := congrArg (fun z : R_126 prm => z.fst.2) hgε
  have h2 := congrArg (fun z : R_126 prm => z.snd) hgε
  have h3 := congrArg (fun z : R_126 prm => z.fst.1) hεε
  have h4 := congrArg (fun z : R_126 prm => z.snd) hεε
  simp only [R_126.fst_mul, R_126.snd_mul, Prod.snd_mul, Prod.fst_mul, hgfst, hgsnd] at h1 h2 h3 h4
  have hβ : ε.fst.2 = 1 := mul_right_cancel₀ hb (h1.symm.trans (one_mul b).symm)
  have hα : ε.fst.1 = 0 ∨ ε.fst.1 = 1 := by
    have : ε.fst.1 * (ε.fst.1 - 1) = 0 := by rw [mul_sub, mul_one, ← h3, sub_self]
    rcases mul_eq_zero.1 this with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h0)
  rcases hα with hα | hα
  · apply hm ε.snd
    rw [h2, R_126.smul_def, hα, zero_smul, zero_add]
    rfl
  · -- `ε = 1`, so `D = R`, and `W` misses `E₁₁ R`
    have hν : ε.snd = 0 := by
      rw [R_126.smul_def, hα, one_smul, R_126.op_smul_def] at h4
      simp only [MulOpposite.unop_op, hβ, MulOpposite.op_one, one_smul] at h4
      simpa only [left_eq_add] using h4
    have hε1 : ε = 1 := R_126.ext' prm (Prod.ext hα hβ) hν
    have hD : D = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have : e = 1 := MulOpposite.unop_injective hε1
      rw [← this]; exact he
    set e1 : R_126 prm := R_126.inl prm ((1 : ℤ), (0 : R_66)) with he1
    refine hess (Ideal.span {MulOpposite.op e1}) (by rw [hD]; exact le_top) ?_ ?_
    · rw [Ne, Ideal.span_singleton_eq_bot, MulOpposite.op_eq_zero_iff]
      intro h0
      have := congrArg (fun z : R_126 prm => z.fst.1) h0
      simp only [he1, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero, Prod.fst_zero,
          one_ne_zero] at this
    · rw [eq_bot_iff]
      rintro z ⟨hzW, hzK⟩
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hzW
      obtain ⟨t', ht'⟩ := Ideal.mem_span_singleton'.1 hzK
      have hzt : z.unop = g * t.unop := by rw [← ht]; rfl
      have hzt' : z.unop = e1 * t'.unop := by rw [← ht']; rfl
      have h5 := congrArg (fun z : R_126 prm => z.fst.2) (hzt.symm.trans hzt')
      simp only [R_126.fst_mul, Prod.snd_mul, hgfst, he1, R_126.fst_inl', zero_mul] at h5
      have ht2 : t.unop.fst.2 = 0 := (mul_eq_zero.1 h5).resolve_left hb
      rw [Submodule.mem_bot]
      apply MulOpposite.unop_injective
      rw [hzt]
      refine R_126.ext' prm ?_ ?_
      · rw [R_126.fst_mul, hgfst]
        exact Prod.ext (zero_mul _) (by simp only [Prod.snd_mul, ht2, mul_zero,
            MulOpposite.unop_zero, TrivSqZeroExt.fst_zero, Prod.snd_zero])
      · rw [R_126.snd_mul, hgfst, hgsnd, R_126.smul_def, R_126.op_smul_def]
        simp only [zero_smul, MulOpposite.unop_op, ht2, MulOpposite.op_zero, add_zero,
            MulOpposite.unop_zero, TrivSqZeroExt.snd_zero]

end

section

/-- **`RING_000126` is not compressible** (`PROP_000144`).  For `e = E₂₂` the corner `eRe ≅ S`
contains the central scalar `½ E₂₂`, but `e Z(R) e` does not: a central `z` satisfies
`z₁₁ · v = v · z₂₂` on `v = 1 + M`, so `z₂₂ = ½` would force `z₁₁ v = ½ v` with `z₁₁ ∈ ℤ`. -/
@[dart_ring_property]
theorem not_P_144_R_126 (prm : R_126.Param) : ¬ P_144 (R_126 prm) := by
  intro h
  set e : R_126 prm := R_126.inl prm ((0 : ℤ), (1 : R_66)) with he
  set h2 : R_66 := algebraMap ℚ R_66 (1 / 2) with hh2
  set c : R_126 prm := R_126.inl prm ((0 : ℤ), h2) with hc
  have hcorner : ∀ r : R_126 prm, e * r * e = R_126.inl prm ((0 : ℤ), r.fst.2) := fun r => by
    rw [R_126.mul_eq, R_126.mul_eq]
    refine R_126.ext' prm ?_ ?_
    · simp only [he, TrivSqZeroExt.fst_inl, TrivSqZeroExt.inl_mul, TrivSqZeroExt.snd_inl,
          smul_zero, add_zero, TrivSqZeroExt.inr_smul, R_126.fst_add', TrivSqZeroExt.fst_mul,
          TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_inr, smul_eq_mul, mul_zero, R_126.snd_add',
          TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_inr, zero_add,
          Prod.ext_iff, Prod.fst_mul, zero_mul, Prod.snd_mul, one_mul, mul_one, and_self]
    · simp only [he, TrivSqZeroExt.fst_inl, TrivSqZeroExt.inl_mul, R_126.smul_def,
          zero_smul, TrivSqZeroExt.snd_inl, smul_zero, add_zero, TrivSqZeroExt.inr_zero,
          TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
  have hcmem : c ∈ cornerCenter e := by
    refine ⟨⟨c, by dsimp only; rw [hcorner]; rfl⟩, ?_⟩
    rintro y ⟨r, rfl⟩
    dsimp only
    rw [hcorner, hc, R_126.inl_mul_inl, R_126.inl_mul_inl]
    congr 1
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_mul, hh2]
    exact Algebra.commutes _ _
  rw [h e (by rw [IsIdempotentElem, he, R_126.inl_mul_inl]; simp)] at hcmem
  obtain ⟨z, hz, hze⟩ := hcmem
  dsimp only at hze
  rw [hcorner, hc] at hze
  have hz2 : z.fst.2 = h2 := by
    have := congrArg (fun p : R_126 prm => p.fst.2) hze
    simpa only [TrivSqZeroExt.fst_inl] using this
  rw [Semigroup.mem_center_iff] at hz
  have hcomm := hz (R_126.inr prm (R_126.v1 prm))
  rw [R_126.mul_eq, R_126.mul_eq] at hcomm
  have hs := congrArg TrivSqZeroExt.snd hcomm
  simp only [R_126.snd_add', R_126.snd_inl', R_126.snd_inr', R_126.fst_inr', zero_add,
    zero_smul, MulOpposite.op_zero, add_zero] at hs
  rw [R_126.op_diag_smul, hz2, hh2, R_126.algebraMap_op_smul, R_126.diag_smul] at hs
  have h3 : ((z.fst.1 : ℚ) - 1 / 2) • R_126.v1 prm = 0 := by
    rw [sub_smul, hs, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · have h5 : (z.fst.1 : ℚ) * 2 = 1 := by linarith
    have h6 : z.fst.1 * 2 = 1 := by exact_mod_cast h5
    omega
  · exact R_126.v1_ne_zero prm h4

end

section

/-- **`RING_000126` is not a right max ring** (`PROP_000148`): it surjects onto `ℤ` (the `(1,1)`
entry, kernel `0 ⊕ N ⊕ S`), and `2` is a central regular non-unit of `ℤ` (Camillo's lemma,
`MaxRingCentralRegular.not_P_148_right_of_surjective`); concretely the right module `ℚ` (through
`T → ℤ`) has no maximal submodule. -/
@[dart_ring_property]
theorem not_P_148_right_R_126 (prm : R_126.Param) : ¬ P_148.right (R_126 prm) :=
  MaxRingCentralRegular.not_P_148_right_of_surjective
    ((RingHom.fst ℤ R_66).comp (TrivSqZeroExt.fstRingHom (ℤ × R_66) (R_126N prm)))
    (fun a => ⟨TrivSqZeroExt.inl (a, 0), rfl⟩) (d := (2 : ℤ)) (fun a => mul_comm _ _)
    (fun x hx => by omega) (by rw [Int.isUnit_iff]; omega)

end

section

/-- `R_126` is countable: it is `(ℤ × S) × (S/M)` as a type, `S = R_66` is countable, and `S/M` is
a quotient of `Sᵐᵒᵖ`. -/
@[dart_ring_property]
theorem P_149_R_126 (prm : R_126.Param) : P_149 (R_126 prm) := by
  dsimp [P_149]
  have h66 : Countable R_66 := P_149_R_66
  have hop : Countable R_66op := Countable.of_equiv _ (MulOpposite.opEquiv (α := R_66))
  have hN : Countable (R_126N prm) := Quotient.countable
  exact inferInstanceAs (Countable ((ℤ × R_66) × R_126N prm))

end

section

namespace R_126

/-- An element of `M ⊔ R (w E₁₂)` that is a `(1,2)`-entry differs from an element of `M` by an
integer multiple of `w`: left multiplication acts on `(1,2)`-entries through `ℤ`. -/
theorem exists_inr_sub_mem (prm : R_126.Param) {M : Ideal (R_126 prm)} {u w : R_126N prm}
    (h : inr prm u ∈ M ⊔ Ideal.span {inr prm w}) : ∃ k : ℤ, inr prm (u - k • w) ∈ M := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  refine ⟨c.fst.1, ?_⟩
  have hc : c * inr prm w = inr prm (c.fst.1 • w) := by
    rw [mul_eq]; refine ext' prm ?_ ?_ <;> simp only [TrivSqZeroExt.fst_inr, mul_zero,
        TrivSqZeroExt.inl_zero, TrivSqZeroExt.snd_inr, R_126.smul_def, MulOpposite.op_zero,
        zero_smul, add_zero, TrivSqZeroExt.inr_smul, zsmul_eq_mul, zero_add, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.fst_intCast, TrivSqZeroExt.snd_mul, Prod.fst_intCast, Int.cast_eq,
        TrivSqZeroExt.snd_intCast, smul_zero]
  have : y = inr prm (u - c.fst.1 • w) := by
    rw [inr, TrivSqZeroExt.inr_sub, ← inr, ← inr, ← hyz, hc, add_sub_cancel_right]
  rwa [← this]

end R_126

/-- **`RING_000126` is not left semi-Noetherian** (`PROP_000176`): the nonzero left ideal
`H = 0 ⊕ N ⊕ 0` has no maximal left subideal.  Left ideals inside `H` are the `ℤ`-submodules of the
`ℚ`-space `N`; if `M ⊊ H` were maximal and `w E₁₂ ∉ M`, then `M + R w E₁₂ = H` contains `½ w E₁₂`,
giving `(1 - 2k) w E₁₂ ∈ M`, and then `(1 - 2k)⁻¹ w E₁₂ ∈ H` gives `w E₁₂ ∈ M`. -/
@[dart_ring_property]
theorem not_P_176_left_R_126 (prm : R_126.Param) : ¬ P_176.left (R_126 prm) := by
  intro h
  let f : R_126 prm →+* ℤ × R_66 := TrivSqZeroExt.fstRingHom (ℤ × R_66) (R_126N prm)
  have hmem : ∀ x : R_126 prm, x ∈ RingHom.ker f ↔ x.fst = 0 := fun x => by
    rw [RingHom.mem_ker]; rfl
  have hinr : ∀ u, R_126.inr prm u ∈ RingHom.ker f := fun u => (hmem _).2 rfl
  have hK : RingHom.ker f ≠ ⊥ := by
    intro h0
    have h1 := hinr (R_126.v1 prm)
    rw [h0, Ideal.mem_bot, R_126.inr_eq_zero] at h1
    exact R_126.v1_ne_zero prm h1
  obtain ⟨M, hMK, hne, hmax⟩ := h _ hK
  obtain ⟨x, hxK, hxM⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hMK hne)
  set w := x.snd
  have hxw : x = R_126.inr prm w := R_126.ext' prm ((hmem x).1 hxK) rfl
  rw [hxw] at hxM
  -- `M ⊔ R (w E₁₂) = H`
  have hsup : M ⊔ Ideal.span {R_126.inr prm w} = RingHom.ker f := by
    rcases hmax _ le_sup_left (sup_le hMK ((Ideal.span_singleton_le_iff_mem _).2 (hinr w)))
      with h1 | h1
    · exact absurd (h1 ▸ (le_sup_right : Ideal.span {R_126.inr prm w} ≤ _)
        (Ideal.subset_span rfl)) hxM
    · exact h1
  have hall : ∀ u, ∃ k : ℤ, R_126.inr prm (u - k • w) ∈ M := fun u =>
    R_126.exists_inr_sub_mem prm (hsup ▸ hinr u)
  have hzs : ∀ (j : ℤ) (u : R_126N prm), R_126.inr prm u ∈ M → R_126.inr prm (j • u) ∈ M :=
    fun j u hu => by
      have := zsmul_mem hu j
      rwa [R_126.inr, ← TrivSqZeroExt.inr_smul] at this
  -- an odd multiple of `w` lies in `M`
  obtain ⟨k, hk⟩ := hall ((1 / 2 : ℚ) • w)
  have h1 : R_126.inr prm ((1 - 2 * k) • w) ∈ M := by
    have heq : (2 : ℤ) • ((1 / 2 : ℚ) • w - k • w) = (1 - 2 * k) • w := by
      simp only [← Int.cast_smul_eq_zsmul ℚ, smul_sub, smul_smul]
      rw [← sub_smul]
      congr 1
      push_cast
      ring
    rw [← heq]
    exact hzs 2 _ hk
  have ho : ((1 - 2 * k : ℤ) : ℚ) ≠ 0 := by
    have : (1 - 2 * k : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  obtain ⟨k', hk'⟩ := hall ((((1 - 2 * k : ℤ) : ℚ))⁻¹ • w)
  have heq : (1 - 2 * k) • ((((1 - 2 * k : ℤ) : ℚ))⁻¹ • w - k' • w) + k' • ((1 - 2 * k) • w)
      = w := by
    simp only [← Int.cast_smul_eq_zsmul ℚ, smul_sub, smul_smul, mul_inv_cancel₀ ho, one_smul]
    rw [mul_comm]
    abel
  apply hxM
  have h4 := M.add_mem (hzs (1 - 2 * k) _ hk') (hzs k' _ h1)
  rwa [R_126.inr, R_126.inr, ← TrivSqZeroExt.inr_add, heq] at h4

end

section

/-- **`RING_000126` is subdirectly irreducible** (`PROP_000178`): the square-zero ideal
`H = 0 ⊕ N ⊕ 0` lies in every nonzero ideal `J`.  A nonzero `x ∈ J` yields a nonzero `(1,2)`-entry
in `J` (`x · v E₁₂ = x₁₁ v E₁₂` if `x₁₁ ≠ 0`,
    using that `N` is torsion-free; `z E₁₂ · x = z x₂₂ E₁₂`
with `z x₂₂ ≠ 0` if `x₂₂ ≠ 0`, using that `ann N = 0` as `S` is simple), and one nonzero
`(1,2)`-entry generates all of them since `N` is a simple right `S`-module. -/
@[dart_ring_property]
theorem P_178_R_126 (prm : R_126.Param) : P_178 (R_126 prm) := by
  let f : R_126 prm →+* ℤ × R_66 := TrivSqZeroExt.fstRingHom (ℤ × R_66) (R_126N prm)
  have hmem : ∀ x : R_126 prm, x ∈ TwoSidedIdeal.ker f ↔ x.fst = 0 := fun x => by
    rw [TwoSidedIdeal.mem_ker]; rfl
  refine ⟨TwoSidedIdeal.ker f, fun h => ?_, fun J hJ x hx => ?_⟩
  · have h1 : R_126.inr prm (R_126.v1 prm) ∈ TwoSidedIdeal.ker f := (hmem _).2 rfl
    rw [h, TwoSidedIdeal.mem_bot, R_126.inr_eq_zero] at h1
    exact R_126.v1_ne_zero prm h1
  · obtain ⟨y, hy, hy0⟩ : ∃ y ∈ J, y ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hJ (eq_bot_iff.2 fun y hy => (TwoSidedIdeal.mem_bot _).2 (hc y hy))
    obtain ⟨w, hw, hwJ⟩ := R_126.exists_inr_mem prm hy hy0
    have hx' : x = R_126.inr prm x.snd := R_126.ext' prm ((hmem x).1 hx) rfl
    rw [hx']
    exact R_126.inr_mem_of_inr_mem prm hw hwJ _

end

end DartLean
