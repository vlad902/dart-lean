module

public import DartLean.Slop.Rings.R_143.MaxRingReduction
public import DartLean.Slop.Rings.R_142.MaxChain
public import DartLean.Slop.Rings.R_142.P_177
public import DartLean.Slop.Rings.R_143.Radical
public import DartLean.Slop.RingProperties.P_177.Meta
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingTheorems.T_100448
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.Rings.R_142.P_9
public import DartLean.Slop.Rings.R_143.OffIdeal
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Rings.R_142.P_13
public import DartLean.Slop.Triangular.TriangularHereditary
public import DartLean.Slop.Rings.R_142.RightHereditary
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.Modules.PrincipalProjective
public import DartLean.Slop.QuasiFrobenius.DualRing

@[expose] public section

/-! # `R_143`: ring-property facts

Proofs of `P_m` facts about `R_143` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

variable (prm : R_143.Param)

section

/-- **`PROP_000021` (nilpotent radical) for `RING_000143`.**  `A = R_142` is von Neumann regular,
so `A × ℚ` is semiprimitive and `J([[A, N], [0, ℚ]]) = [[0, N], [0, 0]]` squares to zero. -/
@[dart_ring_property]
theorem P_21_R_143 : P_21 (R_143 prm) :=
  TrivSqZeroExt.isNilpotent_jacobson_of_jacobson_eq_bot R_143.jacobson_diag_eq_bot

/-- The prime radical of `R_143`: its Jacobson radical, which is nilpotent (`T_100448`). -/
@[dart_ring_fact]
theorem R_143_primeRadical_eq : (primeRadical (R_143 prm) : Set (R_143 prm))
    = {x : R_143 prm | x.fst = 0} :=
  (T_100448 (P_21_R_143 prm)).symm.trans (R_143_jacobson_eq prm)

end

section

/-- **`PROP_000031` (top regular) for `RING_000143`.**  `J(R_143)` is the kernel of the diagonal
projection onto `A × ℚ` (`A = R_142`), and `A × ℚ` is von Neumann regular: lift a witness of
`p = p y p` for the diagonal `p` of a representative. -/
@[dart_ring_property]
theorem P_31_R_143 : P_31 (R_143 prm) := by
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy⟩ := R_143.isVonNeumannRegular_diag r.fst
  refine ⟨Ideal.Quotient.mk _ (R_143.diag prm y), ?_⟩
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, R_143.mem_jacobson_iff prm]
  change r.fst - (r * R_143.diag prm y * r).fst = 0
  rw [R_143.fst_mul prm, R_143.fst_mul prm]
  change r.fst - r.fst * y * r.fst = 0
  rw [← hy, sub_self]

end

section

namespace R_143

/-- `L` is a proper left ideal, since it is not projective. -/
theorem R_143L_ne_top : prm.L ≠ ⊤ := by
  intro h
  apply not_projective_R_143L prm
  rw [h]
  exact Module.Projective.of_equiv (Submodule.topEquiv (R := R_142) (M := R_142)).symm

theorem R_143N_mk_one_ne_zero : (Submodule.Quotient.mk (1 : R_142) : R_143N prm) ≠ 0 := by
  intro h
  exact R_143L_ne_top prm ((Ideal.eq_top_iff_one _).mpr ((Submodule.Quotient.mk_eq_zero _).mp h))

end R_143

/-- `PROP_000038` (directly irreducible) for `RING_000143`: a central idempotent is
`((a, b), n)` with `a` central in the prime ring `R_142`, hence `a ∈ {0, 1}`, `b ∈ {0, 1}`, and
`a n = n b` on `N ≠ 0` forces `a = b`; centrality against `((1, 0), 0)` kills `n`. -/
@[dart_ring_property]
theorem P_38_R_143 : P_38 (R_143 prm) := by
  intro e he hc
  have hfst : e.fst * e.fst = e.fst := by
    rw [← R_143.fst_mul prm]; exact congrArg TrivSqZeroExt.fst he.eq
  -- the off-diagonal entry vanishes
  have hn : e.snd = 0 := by
    have := congrArg TrivSqZeroExt.snd (hc (R_143.diag prm ((1 : R_142), (0 : ℚ))))
    rw [R_143.snd_mul prm, R_143.snd_mul prm] at this
    have h1 : (R_143.diag prm ((1 : R_142), (0 : ℚ))).fst = (1, 0) := rfl
    have h2 : (R_143.diag prm ((1 : R_142), (0 : ℚ))).snd = 0 := rfl
    rw [h1, h2] at this
    simpa [R_143.smul_def prm, R_143.op_smul_def prm] using this.symm
  -- `a` is central in `R_142`
  have ha : ∀ r : R_142, e.fst.1 * r = r * e.fst.1 := by
    intro r
    have := congrArg (fun t => (TrivSqZeroExt.fst t).1) (hc (R_143.diag prm (r, (0 : ℚ))))
    simp only [R_143.fst_mul prm] at this
    exact this
  have ha2 : e.fst.1 * e.fst.1 = e.fst.1 := by simpa using congrArg Prod.fst hfst
  have hb2 : e.fst.2 * e.fst.2 = e.fst.2 := by simpa using congrArg Prod.snd hfst
  have ha01 : e.fst.1 = 0 ∨ e.fst.1 = 1 := by
    rcases P_9_R_142 e.fst.1 (1 - e.fst.1) (fun r => by
      rw [mul_sub, mul_one, mul_assoc, ← ha r, ← mul_assoc, ha2, sub_self]) with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [sub_eq_zero] at h; exact h.symm)
  have hb01 : e.fst.2 = 0 ∨ e.fst.2 = 1 := by
    have : e.fst.2 * (e.fst.2 - 1) = 0 := by linear_combination hb2
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination h)
  have hm : ∀ m : R_143N prm, e.fst.1 • m = e.fst.2 • m := fun m => by
    have := congrArg TrivSqZeroExt.snd (hc (R_143.offDiag prm m))
    rw [R_143.snd_mul prm, R_143.snd_mul prm] at this
    have h1 : (R_143.offDiag prm m).fst = 0 := rfl
    have h2 : (R_143.offDiag prm m).snd = m := rfl
    rw [h1, h2, hn] at this
    simpa [R_143.smul_def prm, R_143.op_smul_def prm] using this
  have hmk := R_143.R_143N_mk_one_ne_zero prm
  have hef : e = R_143.diag prm e.fst := by
    refine TrivSqZeroExt.ext rfl ?_
    exact hn
  rcases ha01 with ha | ha <;> rcases hb01 with hb | hb
  · left
    have hp : e.fst = 0 := Prod.ext ha hb
    rw [hef, hp, map_zero]
  · exfalso
    refine hmk ?_
    have := hm (Submodule.Quotient.mk 1)
    rw [ha, hb] at this
    simpa using this.symm
  · exfalso
    refine hmk ?_
    have := hm (Submodule.Quotient.mk 1)
    rw [ha, hb] at this
    simpa using this
  · right
    have hp : e.fst = 1 := Prod.ext ha hb
    rw [hef, hp, map_one]

end

section

open MulOpposite

/-! ### `RING_000143` is not Bézout on either side (`PROP_000067`)

Write `x = [[a, n], [0, q]]`, `E = [[1, 0], [0, 0]]`, `F = [[0, 0], [0, 1]]` and
`n₀ = [[0, 1̄], [0, 0]]`.

* **Left.** `R E + R n₀ = [[A, A/L], [0, 0]]` is not principal.  A generator `x` has `q = 0`;
  `r x = E` gives `r_a a = 1`, hence `a r_a = 1` (`A = R_142` is unit-regular, so Dedekind-finite)
  and `r_a n = 0` forces `n = 0`; then `s x = n₀` reads `1̄ = s_a n = 0`.
* **Right.** `F R + n₀ R` is not principal.  A generator `x` has `a = 0`; `x c = F` gives
  `q c_q = 1`, so `q ≠ 0`; `x d = n₀` gives `q d_q = 0`, so `d_q = 0`, and then
  `1̄ = a d_n + d_q n = 0`. -/

namespace R_143

/-- `R_142` is Dedekind-finite (it is unit-regular). -/
theorem R_142_mul_eq_one_comm {r a : R_142} (h : r * a = 1) : a * r = 1 := by
  obtain ⟨u, hu⟩ := P_13_R_142 a
  have h1 : (u : R_142) * a = 1 := by
    calc (u : R_142) * a = (r * a) * u * a := by rw [h, one_mul]
      _ = r * (a * u * a) := by noncomm_ring
      _ = 1 := by rw [← hu, h]
  have ha : a = ↑u⁻¹ := by
    calc a = ↑u⁻¹ * (↑u * a) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ := by rw [h1, mul_one]
  have hr : r = u := by
    calc r = r * (a * u) := by rw [ha, Units.inv_mul, mul_one]
      _ = u := by rw [← mul_assoc, h, one_mul]
  rw [ha, hr, Units.inv_mul]

/-- `E = [[1, 0], [0, 0]]`. -/
noncomputable def eA : R_143 prm := R_143.diag prm (1, 0)
/-- `F = [[0, 0], [0, 1]]`. -/
noncomputable def eQ : R_143 prm := R_143.diag prm (0, 1)

theorem snd_mul_apply (x y : R_143 prm) : (x * y).snd = x.fst.1 • y.snd + y.fst.2 • x.snd :=
  R_143.snd_mul prm x y

end R_143

/-- **`PROP_000067` (Bézout) fails on the left for `RING_000143`.** -/
@[dart_ring_property]
theorem not_P_67_left_R_143 : ¬ P_67.left (R_143 prm) := by
  intro h
  have hB : IsBezout (R_143 prm) := h
  set I : Ideal (R_143 prm) :=
      Ideal.span {R_143.eA prm, R_143.offDiag prm (R_143.oneBar prm)} with hI
  have hfg : I.FG := by rw [hI]; exact Submodule.fg_span (Set.toFinite _)
  obtain ⟨x, hx⟩ := (hB.isPrincipal_of_FG I hfg).principal
  have hq : ∀ y ∈ I, y.fst.2 = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        rcases hz with rfl | rfl <;> rfl
    | zero => rfl
    | add y z _ _ hy hz =>
        change y.fst.2 + z.fst.2 = 0
        rw [hy, hz, add_zero]
    | smul r y _ hy =>
        change (r * y).fst.2 = 0
        rw [R_143.fst_mul prm]
        change r.fst.2 * y.fst.2 = 0
        rw [hy, mul_zero]
  have hxI : x ∈ I := by rw [hx]; exact Submodule.mem_span_singleton_self x
  have hxq := hq x hxI
  have hE : R_143.eA prm ∈ I := Ideal.subset_span (by simp)
  have hn : R_143.offDiag prm (R_143.oneBar prm) ∈ I := Ideal.subset_span (by simp)
  rw [hx] at hE hn
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hE
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hn
  rw [smul_eq_mul] at hr hs
  have hr1 : r.fst.1 * x.fst.1 = 1 := by
    have := congrArg (fun t : R_143 prm => t.fst.1) hr
    simp only [R_143.fst_mul prm] at this
    exact this
  have hr2 : r.fst.1 • x.snd = 0 := by
    have := congrArg TrivSqZeroExt.snd hr
    rw [R_143.snd_mul_apply prm, hxq, zero_smul, add_zero] at this
    exact this
  have hxn : x.snd = 0 := by
    calc x.snd = (x.fst.1 * r.fst.1) • x.snd := by
          rw [R_143.R_142_mul_eq_one_comm hr1, one_smul]
      _ = 0 := by rw [mul_smul, hr2, smul_zero]
  have := congrArg TrivSqZeroExt.snd hs
  rw [R_143.snd_mul_apply prm, hxq, zero_smul, add_zero, hxn, smul_zero] at this
  exact R_143.R_143N_mk_one_ne_zero prm this.symm

/-- **`PROP_000067` (Bézout) fails on the right for `RING_000143`.** -/
@[dart_ring_property]
theorem not_P_67_right_R_143 : ¬ P_67.right (R_143 prm) := by
  intro h
  have hB : IsBezout (R_143 prm)ᵐᵒᵖ := h
  set I : Ideal (R_143 prm)ᵐᵒᵖ :=
      Ideal.span {op (R_143.eQ prm), op (R_143.offDiag prm (R_143.oneBar prm))} with hI
  have hfg : I.FG := by rw [hI]; exact Submodule.fg_span (Set.toFinite _)
  obtain ⟨x, hx⟩ := (hB.isPrincipal_of_FG I hfg).principal
  have ha : ∀ y ∈ I, y.unop.fst.1 = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        rcases hz with rfl | rfl <;> rfl
    | zero => rfl
    | add y z _ _ hy hz =>
        change y.unop.fst.1 + z.unop.fst.1 = 0
        rw [hy, hz, add_zero]
    | smul r y _ hy =>
        change (y.unop * r.unop).fst.1 = 0
        rw [R_143.fst_mul prm]
        change y.unop.fst.1 * r.unop.fst.1 = 0
        rw [hy, zero_mul]
  have hxI : x ∈ I := by rw [hx]; exact Submodule.mem_span_singleton_self x
  have hxa := ha x hxI
  have hF : op (R_143.eQ prm) ∈ I := Ideal.subset_span (by simp)
  have hn : op (R_143.offDiag prm (R_143.oneBar prm)) ∈ I := Ideal.subset_span (by simp)
  rw [hx] at hF hn
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hF
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hn
  rw [smul_eq_mul] at hc hd
  have hc' : x.unop * c.unop = R_143.eQ prm := congrArg unop hc
  have hd' : x.unop * d.unop = R_143.offDiag prm (R_143.oneBar prm) := congrArg unop hd
  have hq1 : x.unop.fst.2 * c.unop.fst.2 = 1 := by
    have := congrArg (fun t : R_143 prm => t.fst.2) hc'
    simp only [R_143.fst_mul prm] at this
    exact this
  have hdq : d.unop.fst.2 = 0 := by
    have := congrArg (fun t : R_143 prm => t.fst.2) hd'
    simp only [R_143.fst_mul prm] at this
    change x.unop.fst.2 * d.unop.fst.2 = 0 at this
    rcases mul_eq_zero.mp this with h0 | h0
    · rw [h0, zero_mul] at hq1; exact absurd hq1 zero_ne_one
    · exact h0
  have := congrArg TrivSqZeroExt.snd hd'
  rw [R_143.snd_mul_apply prm, hxa, hdq, zero_smul, zero_smul, add_zero] at this
  exact R_143.R_143N_mk_one_ne_zero prm this.symm

end

section

/-! ### `RING_000143` is right hereditary

`R_143 = [[A, A/L], [0, ℚ]]` with `A = R_142` and `L` a left ideal of `A` of projective dimension
`1` (`Def.lean`).  DART records `PROP_000070` `has_on_right = true` with citation `CITE_000546`
and no reason string.

The criterion is Chase's: `[[A, N], [0, B]]` is right hereditary as soon as `A` is right
hereditary, `B` is a division ring and `N` is **flat as a left `A`-module**
(`Triangular.projective_ideal_op`, `DartLean/Slop/Triangular/TriangularHereditary.lean`, where the necessity of the
flatness hypothesis is also discussed — the criterion as usually quoted, "`A`, `B` right
hereditary and `N` projective as a right `B`-module", is *not* sufficient).

All three hypotheses hold here, and the last one for a reason special to this ring:

* `A = R_142` is right hereditary — Kaplansky's theorem, `DartLean.P_70_right_R_142`;
* `B = ℚ` is a field;
* `A = R_142` is **von Neumann regular** (`R_142.isVonNeumannRegular_R_142`), so *every* left
  `A`-module is flat, in particular `N = A/L`.  Nothing about `L` is used.

Note that the analogous *left*-handed statement fails at the very same point: `N = A/L` is not
projective as a left `A`-module (that is `not_P_71_left_R_143`), which is what makes `R_143` the
right-but-not-left example DART records. -/

namespace R_143

/-- `ℚᵐᵒᵖ` acts on `A/L` on the right through `ℚᵐᵒᵖ ≃+* ℚ`; this is the same action as
`R_143`'s own `(R_142 × ℚ)ᵐᵒᵖ`-action, but in the shape `DartLean/Slop/Triangular/TriangularRing.lean` expects. -/
noncomputable instance : Module ℚᵐᵒᵖ (R_143N prm) :=
  Module.compHom (R_143N prm) ((RingEquiv.toOpposite ℚ).symm : ℚᵐᵒᵖ →+* ℚ)

theorem mop_smul_def (b : ℚᵐᵒᵖ) (v : R_143N prm) : b • v = b.unop • v := rfl

instance : SMulCommClass R_142 ℚᵐᵒᵖ (R_143N prm) where
  smul_comm a b v := by
    rw [mop_smul_def prm, mop_smul_def prm]
    exact smul_comm a b.unop v

end R_143

/-- `R_143` **is** the triangular ring `[[R_142, A/L], [0, ℚ]]` of `DartLean/Slop/Triangular/TriangularRing.lean`:
both are the split square-zero extension of `R_142 × ℚ` by `A/L`, with the diagonal acting through
its two projections, so the identity is a ring isomorphism. -/
noncomputable def R_143.toTriangular : R_143 prm ≃+* Triangular R_142 ℚ (R_143N prm) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- **`PROP_000070` for `RING_000143`, right side** (DART: `has_on_right = true`): `R_143` is
right hereditary.

`P_70.right R = P_70.left Rᵐᵒᵖ` unfolds to `∀ I : Ideal R_143ᵐᵒᵖ, Module.Projective R_143ᵐᵒᵖ I`,
i.e. DART's own wording "hereditary on the right", with no mirroring. -/
@[dart_ring_property]
theorem P_70_right_R_143 : P_70.right (R_143 prm) :=
  P_70.well_defined (RingEquiv.op (R_143.toTriangular prm).symm)
    (Triangular.P_70_right_triangular_of_vonNeumannRegular DartLean.P_70_right_R_142
      R_142.isVonNeumannRegular_R_142)

end

section

/-- **`PROP_000072` (Rickart) fails on the left for `RING_000143`.**  For `x = [[0, 1̄], [0, 0]]`,
a complement of the left annihilator `ker (r ↦ r x)` makes it `R e` for an idempotent `e`
(`exists_isIdempotentElem_of_isCompl`), so the principal left ideal `R x` would be projective
(`projective_span_singleton_of_ker_eq_span`); but it is not (`R_143.not_projective_offIdeal`, the
Peirce descent to the non-projective left ideal `L` of `R_142`). -/
@[dart_ring_property]
theorem not_P_72_left_R_143 : ¬ P_72.left (R_143 prm) := by
  intro h
  obtain ⟨p, hp⟩ := h (R_143.offDiag prm (R_143.oneBar prm))
  obtain ⟨e, he, hker, -⟩ := exists_isIdempotentElem_of_isCompl hp
  exact R_143.not_projective_offIdeal prm (projective_span_singleton_of_ker_eq_span he hker)

end

section

/-- **`PROP_000148` (max ring) for `RING_000143`, left side.**  By the
reduction `R_143.P_148_left_of_R_142` (square-zero kernel onto `A × ℚ`), it suffices that
`A = R_142` is a left max ring, which is the chain lemma (`R_142.P_148_left_chain`). -/
@[dart_ring_property]
theorem P_148_left_R_143 : P_148.left (R_143 prm) :=
  R_143.P_148_left_of_R_142 prm R_142.P_148_left_chain

/-- **`PROP_000148` (max ring) for `RING_000143`, right side.** -/
@[dart_ring_property]
theorem P_148_right_R_143 : P_148.right (R_143 prm) :=
  R_143.P_148_right_of_R_142 prm R_142.P_148_right_chain

end

section

/-! ### `RING_000143` is semi-Artinian on both sides (`PROP_000177`)

`R_143 ↠ A × ℚ` (`A = R_142`) has square-zero kernel `[[0, A/L], [0, 0]]`, `A` is semi-Artinian
on both sides (`P_177_left_R_142`, `P_177_right_R_142`), so is the field `ℚ`, and semi-Artinian
passes to finite products (`MP_5_P_177`) and lifts along square-zero surjections
(`SemiArtinianSqZero.P_177_left_of_sqZero`). -/

namespace R_143

theorem diagProj_sqZero (a b : R_143 prm) (ha : diagProj prm a = 0)
    (hb : diagProj prm b = 0) : a * b = 0 :=
  mul_eq_zero_of_fst_eq_zero prm ha hb

end R_143

/-- **`PROP_000177` for `RING_000143`, left side.** -/
@[dart_ring_property]
theorem P_177_left_R_143 : P_177.left (R_143 prm) :=
  SemiArtinianSqZero.P_177_left_of_sqZero (R_143.diagProj prm) (R_143.diagProj_surjective prm)
    (R_143.diagProj_sqZero prm)
    (RingProperty.left_prod_of_MP_5 MP_5_P_177 P_177_left_R_142
      (SemiArtinianSqZero.P_177_left_of_divisionRing ℚ))

/-- **`PROP_000177` for `RING_000143`, right side.** -/
@[dart_ring_property]
theorem P_177_right_R_143 : P_177.right (R_143 prm) :=
  SemiArtinianSqZero.P_177_right_of_sqZero (R_143.diagProj prm) (R_143.diagProj_surjective prm)
    (R_143.diagProj_sqZero prm)
    (P_177.well_defined (SemiArtinianSqZero.prodOpEquiv R_142 ℚ).symm
      (RingProperty.left_prod_of_MP_5 MP_5_P_177 P_177_right_R_142
        (SemiArtinianSqZero.P_177_left_of_divisionRing ℚᵐᵒᵖ)))

end

end DartLean
