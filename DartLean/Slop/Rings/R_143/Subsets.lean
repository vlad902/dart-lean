module

public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.Rings.R_143.Properties
public import DartLean.Slop.Socle.R93Tensor
public import DartLean.Slop.Radicals.FiniteRingData

@[expose] public section

namespace DartLean

variable (prm : R_143.Param)

/-! # Subsets of `RING_000143 = [[A, A/L], [0, ℚ]] = (A × ℚ) ⋉ A/L` (`A = R_142`)

An element is written `x = ((a, b), n)`: diagonal `(a, b) = x.fst ∈ A × ℚ`, corner
`n = x.snd ∈ A/L`.  The product is `((a, b), n) ((a', b'), n') = ((a a', b b'), a n' + n b')`. -/

/-- **`SUBSET_000002` (units) for `RING_000143`**: `x` is a unit iff its diagonal is, i.e. `a` is a
unit of `A = R_142` (acts bijectively on `V ⊗ V`, `DartLean.R_142.mem_units_iff`) and `b ≠ 0`. -/
theorem R_143_mem_units_iff (x : R_143 prm) :
    x ∈ units (R_143 prm) ↔ Function.Bijective (R_142.toEndVV x.fst.1) ∧ x.fst.2 ≠ 0 := by
  refine (TrivSqZeroExt.isUnit_iff_isUnit_fst (R := R_142 × ℚ) (M := R_143N prm) (x := x)).trans ?_
  rw [Prod.isUnit_iff, isUnit_iff_ne_zero]
  exact and_congr (DartLean.R_142.mem_units_iff _) Iff.rfl

/-- `units R_143` as a set (`R_143_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_143_units_eq :
    (units (R_143 prm) : Set (R_143 prm)) =
      {x : R_143 prm | Function.Bijective (R_142.toEndVV x.fst.1) ∧ x.fst.2 ≠ 0} :=
  Set.ext fun y => R_143_mem_units_iff prm (x := y)

/-- **`SUBSET_000003` (nilpotents) for `RING_000143`**: `x` is nilpotent iff `a` is nilpotent in
`R_142` (described by `DartLean.R_142.mem_nilpotents_iff`) and `b = 0`; the corner is arbitrary. -/
theorem R_143_mem_nilpotents_iff (x : R_143 prm) :
    x ∈ nilpotents (R_143 prm) ↔ x.fst.1 ∈ nilpotents R_142 ∧ x.fst.2 = 0 := by
  refine (TrivSqZeroExt.isNilpotent_iff_fst (R := R_142 × ℚ) (M := R_143N prm) (x := x)).trans ?_
  constructor
  · intro h
    exact ⟨h.map (RingHom.fst R_142 ℚ), (h.map (RingHom.snd R_142 ℚ)).eq_zero⟩
  · rintro ⟨⟨k, hk⟩, h2⟩
    refine ⟨k + 1, Prod.ext ?_ ?_⟩
    · rw [Prod.pow_fst, pow_succ, hk, zero_mul]; rfl
    · rw [Prod.pow_snd, h2, zero_pow (Nat.succ_ne_zero k)]; rfl

/-- `nilpotents R_143` as a set (`R_143_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_143_nilpotents_eq :
    (nilpotents (R_143 prm) : Set (R_143 prm))
        = {x : R_143 prm | x.fst.1 ∈ nilpotents R_142 ∧ x.fst.2 = 0} :=
  Set.ext fun y => R_143_mem_nilpotents_iff prm (x := y)

/-- **`SUBSET_000004` (idempotents) for `RING_000143`**: `((a, b), n)` is idempotent iff `a` is an
idempotent of `R_142` (`DartLean.R_142.mem_idempotents_iff`) and either `b = 0` and `a n = n`, or `b = 1`
and `a n = 0`. -/
theorem R_143_mem_idempotents_iff (x : R_143 prm) :
    x ∈ idempotents (R_143 prm) ↔ x.fst.1 ∈ idempotents R_142 ∧
      ((x.fst.2 = 0 ∧ x.fst.1 • x.snd = x.snd) ∨ (x.fst.2 = 1 ∧ x.fst.1 • x.snd = 0)) := by
  change x * x = x ↔ _
  rw [TrivSqZeroExt.ext_iff, R_143.fst_mul prm, R_143.snd_mul prm]
  obtain ⟨⟨a, b⟩, n⟩ := x
  change ((a * a, b * b) = (a, b) ∧ a • n + b • n = n) ↔
    a * a = a ∧ ((b = 0 ∧ a • n = n) ∨ (b = 1 ∧ a • n = 0))
  rw [Prod.mk.injEq]
  have hb : b * b = b ↔ b = 0 ∨ b = 1 := IsIdempotentElem.iff_eq_zero_or_one
  rw [hb]
  constructor
  · rintro ⟨⟨ha, rfl | rfl⟩, hn⟩
    · exact ⟨ha, Or.inl ⟨rfl, by simpa using hn⟩⟩
    · exact ⟨ha, Or.inr ⟨rfl, by simpa using hn⟩⟩
  · rintro ⟨ha, ⟨rfl, hn⟩ | ⟨rfl, hn⟩⟩
    · exact ⟨⟨ha, Or.inl rfl⟩, by simpa using hn⟩
    · exact ⟨⟨ha, Or.inr rfl⟩, by simp [hn]⟩

/-- `idempotents R_143` as a set (`R_143_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_143_idempotents_eq :
    (idempotents (R_143 prm) : Set (R_143 prm)) =
      {x : R_143 prm | x.fst.1 ∈ idempotents R_142 ∧
        ((x.fst.2 = 0 ∧ x.fst.1 • x.snd = x.snd) ∨ (x.fst.2 = 1 ∧ x.fst.1 • x.snd = 0))} :=
  Set.ext fun y => R_143_mem_idempotents_iff prm (x := y)

/-- **`SUBSET_000009` (zero divisors) for `RING_000143`**: exactly the non-units.  If `b = 0` then
`e₂₂ x = 0`.  Otherwise `a` is a non-unit of the von Neumann regular ring `A`, so with `a = a c a`
either `a (1 - c a) = 0` (then `x · diag (1 - c a, 0) = 0`) or `(1 - a c) a = 0` (then
`((1 - a c, 0), -b⁻¹ (1 - a c) n) · x = 0`). -/
@[dart_ring_fact]
theorem R_143_zeroDivisors_eq : zeroDivisors (R_143 prm) = (units (R_143 prm))ᶜ := by
  ext x
  simp only [zeroDivisors, units, Set.mem_ofPred_eq, Set.mem_compl_iff]
  constructor
  · intro hx hu
    exact hx hu.mem_nonZeroDivisors
  · intro hx hreg
    rw [mem_nonZeroDivisors_iff] at hreg
    have hx' : ¬ (IsUnit x.fst.1 ∧ x.fst.2 ≠ 0) := by
      intro h
      apply hx
      refine (TrivSqZeroExt.isUnit_iff_isUnit_fst (R := R_142 × ℚ) (M := R_143N prm) (x := x)).2 ?_
      rw [Prod.isUnit_iff, isUnit_iff_ne_zero]
      exact h
    obtain ⟨⟨a, b⟩, n⟩ := x
    by_cases hb : b = 0
    · subst hb
      have := hreg.2 (TrivSqZeroExt.inl ((0 : R_142), (1 : ℚ)) : R_143 prm) (by
        refine TrivSqZeroExt.ext ?_ ?_
        · change ((0 : R_142) * a, (1 : ℚ) * 0) = 0
          simp
        · change (0 : R_142) • n + ((0 : ℚ) : ℚ) • (0 : R_143N prm) = 0
          simp)
      have h2 := congrArg (fun z : R_143 prm => z.fst.2) this
      exact one_ne_zero h2
    have ha : ¬ IsUnit a := fun h => hx' ⟨h, hb⟩
    obtain ⟨c, hc⟩ := P_14_R_142 a
    by_cases hca : c * a = 1
    · have hac : a * c ≠ 1 := fun h => ha ⟨⟨a, c, h, hca⟩, rfl⟩
      set w := 1 - a * c with hw
      have hwa : w * a = 0 := by rw [hw, sub_mul, one_mul, ← hc, sub_self]
      have hw0 : w ≠ 0 := fun h => hac (sub_eq_zero.mp h).symm
      have := hreg.2 (show R_143 prm from ((w, (0 : ℚ)), -(b⁻¹ • (w • n)))) (by
        refine TrivSqZeroExt.ext ?_ ?_
        · change (w * a, (0 : ℚ) * b) = 0
          simp [hwa]
        · change w • n + b • (-(b⁻¹ • (w • n))) = 0
          rw [smul_neg, smul_smul, mul_inv_cancel₀ hb, one_smul, add_neg_cancel])
      exact hw0 (congrArg (fun z : R_143 prm => z.fst.1) this)
    · set w := 1 - c * a with hw
      have haw : a * w = 0 := by rw [hw, mul_sub, mul_one, ← mul_assoc, ← hc, sub_self]
      have hw0 : w ≠ 0 := fun h => hca (sub_eq_zero.mp h).symm
      have := hreg.1 (TrivSqZeroExt.inl (w, (0 : ℚ)) : R_143 prm) (by
        refine TrivSqZeroExt.ext ?_ ?_
        · change (a * w, b * 0) = 0
          simp [haw]
        · change a • (0 : R_143N prm) + ((0 : ℚ) • n) = 0
          simp)
      exact hw0 (congrArg (fun z : R_143 prm => z.fst.1) this)

/-! ### `R_143` as a `Triangular` ring

`R_143` is literally `[[R_142, A/L], [0, ℚ]]`; to use the generic `Triangular` socle lemmas we only
need the right `ℚᵐᵒᵖ`-action on `A/L` (the `ℚ`-action, `ℚ` being commutative). -/

namespace R_143

/-- The right `ℚ`-action on `A/L`, as a `ℚᵐᵒᵖ`-module. -/
noncomputable instance instModuleQOp : Module ℚᵐᵒᵖ (R_143N prm) :=
  Module.compHom (R_143N prm) (RingEquiv.toOpposite ℚ).symm.toRingHom

theorem qop_smul_def (q : ℚᵐᵒᵖ) (v : R_143N prm) : q • v = q.unop • v := rfl

instance : SMulCommClass R_142 ℚᵐᵒᵖ (R_143N prm) where
  smul_comm a q v := by rw [qop_smul_def prm, qop_smul_def prm]; exact smul_comm _ _ _

/-- `R_143 ≅ Triangular R_142 ℚ (A/L)`, the identity on underlying matrices. -/
noncomputable def toTri : R_143 prm ≃+* Triangular R_142 ℚ (R_143N prm) where
  toFun x := (show (R_142 × ℚ) × R_143N prm from x)
  invFun x := (show (R_142 × ℚ) × R_143N prm from x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem toTri_fst (x : R_143 prm) : (toTri prm x).fst = x.fst := rfl

theorem toTri_symm_mk (a : R_142) (b : ℚ) (n : R_143N prm) :
    (toTri prm).symm (Triangular.mk a b n) = TrivSqZeroExt.inl (a, b) + TrivSqZeroExt.inr n := rfl

end R_143

/-- **`SUBSET_000007` (right socle) for `RING_000143 = [[A, A/L], [0, ℚ]]`**: the matrices
`[[a, n], [0, b]]` with `a ∈ C ⊗ C` (the right socle of `A = R_142`, both augmentations vanish)
and `a (A/L) = 0`.  Since every nonzero two-sided ideal of `A` contains `C ⊗ C`, this is the
corner `{a = 0}` when `C ⊗ C ⊄ L`, and `{a ∈ C ⊗ C}` when `C ⊗ C ⊆ L`.

`⊆`: the radical `⊇ [[0, A/L], [0, 0]]` kills the right socle from the left, so `a (A/L) = 0`, and
the projection to `A` maps the right socle into the right socle of `A`.  `⊇`: the right column
`[[0, A/L], [0, ℚ]]` is in the right socle (`ℚ` a field), and if `a ≠ 0` the annihilator of `A/L`
is a nonzero two-sided ideal, so contains all of `C ⊗ C`, and the right socle of `A` embeds in
the top-left corner (`Triangular.op_mk_mem_socle_of_mem_socle`). -/
theorem R_143_mem_socle_op_iff (X : (R_143 prm)ᵐᵒᵖ) :
    X ∈ Ring.socle (R_143 prm)ᵐᵒᵖ ↔
      (R_142.counit X.unop.fst.1 = 0 ∧ R_142.counit' X.unop.fst.1 = 0) ∧
        ∀ m : R_143N prm, X.unop.fst.1 • m = 0 := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective X
  rw [MulOpposite.unop_op]
  constructor
  · intro hx
    refine ⟨(R_142.op_mem_socle_op_iff _).mp ?_, fun m => ?_⟩
    · exact map_mem_socle_of_surjective
        (RingHom.op ((RingHom.fst R_142 ℚ).comp
          (TrivSqZeroExt.fstRingHom (R_142 × ℚ) (R_143N prm))))
        (fun s => ⟨MulOpposite.op (show R_143 prm from TrivSqZeroExt.inl (s.unop, (0 : ℚ))),
            rfl⟩) hx
    · have hJ : MulOpposite.op (show R_143 prm from TrivSqZeroExt.inr m)
        ∈ Ring.jacobson (R_143 prm)ᵐᵒᵖ :=
        TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr
          (TrivSqZeroExt.mem_jacobson_iff.mpr (by simp))
      have h := jacobson_mul_socle_eq_zero hJ hx
      rw [← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff] at h
      have h2 := congrArg TrivSqZeroExt.snd h
      rw [R_143.snd_mul prm] at h2
      simpa [R_143.smul_def prm, R_143.op_smul_def prm] using h2
  · rintro ⟨hbot, hkill⟩
    set a := x.fst.1
    have hdecomp : x = (R_143.toTri prm).symm (Triangular.mk a 0 0) +
        (R_143.toTri prm).symm (Triangular.mk 0 x.fst.2 x.snd) := by
      rw [R_143.toTri_symm_mk prm, R_143.toTri_symm_mk prm]
      refine TrivSqZeroExt.ext ?_ ?_
      · change x.fst = (a, 0) + 0 + ((0, x.fst.2) + 0)
        ext <;> simp [a]
      · change x.snd = 0 + 0 + (0 + x.snd)
        simp
    rw [hdecomp, MulOpposite.op_add]
    refine add_mem ?_ ?_
    · by_cases ha : a = 0
      · rw [ha, Triangular.mk_zero_zero_zero, map_zero, MulOpposite.op_zero]
        exact zero_mem _
      -- the annihilator of `A/L` is a nonzero two-sided ideal, so contains `C ⊗ C`
      let I : TwoSidedIdeal R_142 := TwoSidedIdeal.mk'
        {y | ∀ m : R_143N prm, y • m = 0} (fun m => zero_smul _ _)
        (fun hy hz m => by rw [add_smul, hy m, hz m, add_zero])
        (fun hy m => by rw [neg_smul, hy m, neg_zero])
        (fun {y z} hz m => by rw [mul_smul, hz m, smul_zero])
        (fun {y z} hy m => by rw [mul_smul, hy (z • m)])
      have hmem : ∀ y, y ∈ I ↔ ∀ m : R_143N prm, y • m = 0 := fun y =>
        TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y
      have hI : I ≠ ⊥ := fun h => ha (by
        have : a ∈ I := (hmem a).mpr hkill
        rw [h] at this
        exact (TwoSidedIdeal.mem_bot _).mp this)
      have hN : ∀ a' : R_142, MulOpposite.op a' ∈ Ring.socle R_142ᵐᵒᵖ →
          ∀ m : R_143N prm, a' • m = 0 := fun a' ha' =>
        (hmem a').mp (R_142.mem_of_ne_bot hI ((R_142.op_mem_socle_op_iff a').mp ha'))
      have h := Triangular.op_mk_mem_socle_of_mem_socle (B := ℚ) (N := R_143N prm) hN
        ((R_142.op_mem_socle_op_iff a).mpr hbot)
      exact map_mem_socle_of_surjective (RingEquiv.op (R_143.toTri prm).symm).toRingHom
        (RingEquiv.op (R_143.toTri prm).symm).surjective h
    · exact map_mem_socle_of_surjective (RingEquiv.op (R_143.toTri prm).symm).toRingHom
        (RingEquiv.op (R_143.toTri prm).symm).surjective (Triangular.op_mk_zero_mem_socle _ _)

/-- `Ring.socle R_143ᵐᵒᵖ` as a set (`R_143_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_143_socle_op_eq :
    (Ring.socle (R_143 prm)ᵐᵒᵖ : Set (R_143 prm)ᵐᵒᵖ) =
      {X : (R_143 prm)ᵐᵒᵖ | (R_142.counit X.unop.fst.1 = 0 ∧ R_142.counit' X.unop.fst.1 = 0) ∧ ∀ m :
        (R_143N prm), X.unop.fst.1 • m = 0} :=
  Set.ext fun y => R_143_mem_socle_op_iff prm (X := y)

namespace R_143

/-- A cyclic submodule `R ∙ n` is an atom when every nonzero multiple `c • n` regenerates `n`. -/
theorem isAtom_span_singleton_of_mem {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {n : M}
    (hn : n ≠ 0) (h : ∀ c : R, c • n ≠ 0 → n ∈ R ∙ (c • n)) : IsAtom (R ∙ n) := by
  refine ⟨fun hb => hn (Submodule.span_singleton_eq_bot.mp hb), fun J hJ => ?_⟩
  by_contra hJ0
  obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hJ.le hyJ)
  have hle : R ∙ n ≤ J :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      (((Submodule.span_singleton_le_iff_mem _ _).mpr hyJ) (h c hy0))
  exact hJ.ne (le_antisymm hJ.le hle)

/-- The square-zero corner kills the left socle on the left, which forces `b = 0`. -/
theorem fst_snd_eq_zero_of_mem_socle {x : R_143 prm}
    (hx : x ∈ Ring.socle (R_143 prm)) : x.fst.2 = 0 := by
  have hJ : (show R_143 prm from TrivSqZeroExt.inr (Submodule.Quotient.mk 1))
      ∈ Ring.jacobson (R_143 prm) :=
    TrivSqZeroExt.mem_jacobson_iff.mpr (by simp)
  have h := congrArg TrivSqZeroExt.snd (jacobson_mul_socle_eq_zero hJ hx)
  rw [R_143.snd_mul prm] at h
  have h' : x.fst.2 • (Submodule.Quotient.mk 1 : R_143N prm) = 0 := by
    simpa [R_143.smul_def prm, R_143.op_smul_def prm] using h
  exact (smul_eq_zero.mp h').resolve_right (R_143N_mk_one_ne_zero prm)

end R_143

/-- **`SUBSET_000008` (left socle) for `RING_000143 = [[A, A/L], [0, ℚ]]`**: the matrices
`[[a, n], [0, 0]]` with `a ∈ C ⊗ C` (the left socle of `A = R_142`, both augmentations vanish) and
`n` in the socle of the left `A`-module `A/L`.

`⊆`: the corner `[[0, A/L], [0, 0]] ⊆ J` kills the socle on the left, giving `b = 0`; the projection
to `A` maps the socle into `soc(A)`; and for a minimal left ideal `K` of `R_143`, `y ↦ y₁₂` carries
`K` onto `0` or a simple submodule of `A/L` (`T` acts on the corner through `A`).  `⊇`:
`soc(A)` sits in the top-left corner (`Triangular.mk_mem_socle_of_mem_socle`), and for `n` in a
simple submodule, `R_143·[[0, n], [0, 0]] = [[0, A n], [0, 0]]` is a minimal left ideal. -/
theorem R_143_mem_socle_iff (x : R_143 prm) :
    x ∈ Ring.socle (R_143 prm) ↔ x.fst.2 = 0 ∧
      (R_142.counit x.fst.1 = 0 ∧ R_142.counit' x.fst.1 = 0) ∧
        x.snd ∈ TauCeti.socle R_142 (R_143N prm) := by
  -- left multiplication by `diag (c, 0)` on the corner
  have hinl : ∀ (c : R_142) (y : R_143 prm),
      (show R_143 prm from TrivSqZeroExt.inl (c, (0 : ℚ))) * y =
        TrivSqZeroExt.inl (c * y.fst.1, 0) + TrivSqZeroExt.inr (c • y.snd) := by
    intro c y
    refine TrivSqZeroExt.ext ?_ ?_
    · change (c * y.fst.1, 0 * y.fst.2) = (c * y.fst.1, 0) + 0
      simp
    · change (c, (0 : ℚ)) • y.snd + MulOpposite.op y.fst • (0 : R_143N prm) = 0 + c • y.snd
      simp [R_143.smul_def prm]
  constructor
  · intro hx
    have hb := R_143.fst_snd_eq_zero_of_mem_socle prm hx
    refine ⟨hb, (R_142.mem_socle_iff _).mp ?_, ?_⟩
    · exact map_mem_socle_of_surjective
        ((RingHom.fst R_142 ℚ).comp (TrivSqZeroExt.fstRingHom (R_142 × ℚ) (R_143N prm)))
        (fun s => ⟨(show R_143 prm from TrivSqZeroExt.inl (s, (0 : ℚ))), rfl⟩) hx
    -- the left ideal `{y | y₂₂ = 0 ∧ y₁₂ ∈ soc (A/L)}` contains every minimal left ideal
    let P : Ideal (R_143 prm) :=
      { carrier := {y | y.fst.2 = 0 ∧ y.snd ∈ TauCeti.socle R_142 (R_143N prm)}
        add_mem' := fun {y z} hy hz => ⟨by
            change y.fst.2 + z.fst.2 = 0
            rw [hy.1, hz.1, add_zero], add_mem hy.2 hz.2⟩
        zero_mem' := ⟨rfl, zero_mem _⟩
        smul_mem' := fun r y hy => by
          refine ⟨by
            change (r * y).fst.2 = 0
            rw [R_143.fst_mul prm]
            change r.fst.2 * y.fst.2 = 0
            rw [hy.1, mul_zero], ?_⟩
          change (r * y).snd ∈ _
          rw [R_143.snd_mul prm]
          change r.fst.1 • y.snd + y.fst.2 • r.snd ∈ _
          rw [hy.1, zero_smul, add_zero]
          exact Submodule.smul_mem _ _ hy.2 }
    have key : Ring.socle (R_143 prm) ≤ P := by
      rw [socle_eq_sSup_atoms]
      refine sSup_le fun K hK y hy => ?_
      have hyS : y ∈ Ring.socle (R_143 prm) := le_socle_of_isAtom hK hy
      have hy2 := R_143.fst_snd_eq_zero_of_mem_socle prm hyS
      refine ⟨hy2, ?_⟩
      by_cases hn : y.snd = 0
      · rw [hn]; exact zero_mem _
      refine TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr
        (R_143.isAtom_span_singleton_of_mem hn fun c hc => ?_))
            (Submodule.mem_span_singleton_self _)
      set z : R_143 prm := (show R_143 prm from TrivSqZeroExt.inl (c, (0 : ℚ))) * y with hz
      have hzK : z ∈ K := K.mul_mem_left _ hy
      have hzsnd : z.snd = c • y.snd := by
        rw [hz, hinl]
        change 0 + c • y.snd = c • y.snd
        rw [zero_add]
      have hz0 : z ≠ 0 := fun h => hc (by rw [← hzsnd, h]; rfl)
      have hyz : y ∈ Ideal.span {z} := (eq_span_of_isAtom hK hzK hz0).symm ▸ hy
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hyz
      have h2 := congrArg TrivSqZeroExt.snd ht
      rw [smul_eq_mul, R_143.snd_mul prm] at h2
      have hz2 : z.fst.2 = 0 := by
        rw [hz, R_143.fst_mul prm]
        change 0 * y.fst.2 = 0
        rw [zero_mul]
      rw [show MulOpposite.op z.fst • t.snd = z.fst.2 • t.snd from rfl, hz2, zero_smul,
        add_zero, hzsnd] at h2
      exact Submodule.mem_span_singleton.mpr ⟨t.fst.1, h2⟩
    exact (key hx).2
  · rintro ⟨hb, ha, hn⟩
    have hdecomp : x = (R_143.toTri prm).symm (Triangular.mk x.fst.1 0 0) +
        (show R_143 prm from TrivSqZeroExt.inr x.snd) := by
      rw [R_143.toTri_symm_mk prm]
      refine TrivSqZeroExt.ext ?_ ?_
      · change x.fst = (x.fst.1, 0) + 0 + 0
        ext <;> simp [hb]
      · change x.snd = 0 + 0 + x.snd
        simp
    rw [hdecomp]
    refine add_mem ?_ ?_
    · exact map_mem_socle_of_surjective (R_143.toTri prm).symm.toRingHom
        (R_143.toTri prm).symm.surjective
        (Triangular.mk_mem_socle_of_mem_socle (B := ℚ) (N := R_143N prm)
          ((R_142.mem_socle_iff _).mpr ha))
    -- the corner part: `{n | [[0, n], [0, 0]] ∈ soc}` is a submodule containing every simple one
    let Q : Submodule R_142 (R_143N prm) :=
      { carrier := {n | R_143.offDiag prm n ∈ Ring.socle (R_143 prm)}
        add_mem' := fun {m n} hm hn => by
          simp only [Set.mem_ofPred_eq, map_add] at hm hn ⊢
          exact add_mem hm hn
        zero_mem' := by
          simp only [Set.mem_ofPred_eq, map_zero]
          exact zero_mem _
        smul_mem' := fun c n hn => by
          have h := (Ring.socle (R_143 prm)).mul_mem_left
            (show R_143 prm from TrivSqZeroExt.inl (c, (0 : ℚ))) hn
          rw [hinl] at h
          change R_143.offDiag prm (c • n) ∈ Ring.socle (R_143 prm)
          convert h using 1
          refine TrivSqZeroExt.ext ?_ ?_
          · change (0 : R_142 × ℚ) = (c * 0, 0) + 0
            simp only [mul_zero, add_zero]
            rfl
          · change c • n = 0 + c • n
            simp }
    have key : TauCeti.socle R_142 (R_143N prm) ≤ Q := by
      refine TauCeti.socle_le fun m hm n hnm => ?_
      change (show R_143 prm from TrivSqZeroExt.inr n) ∈ Ring.socle (R_143 prm)
      by_cases hn0 : n = 0
      · rw [hn0, TrivSqZeroExt.inr_zero]; exact zero_mem _
      have hne : (show R_143 prm from TrivSqZeroExt.inr n) ≠ 0 := fun h =>
        hn0 (by simpa using congrArg TrivSqZeroExt.snd h)
      refine le_socle_of_isAtom (isAtom_span_singleton hne fun y hy hy0 => ?_)
        (Ideal.mem_span_singleton_self _)
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hr : r • (show R_143 prm from TrivSqZeroExt.inr n) =
          TrivSqZeroExt.inr (r.fst.1 • n) := by
        refine TrivSqZeroExt.ext ?_ ?_
        · change r.fst * 0 = 0
          rw [mul_zero]
        · change r.fst • n + MulOpposite.op (0 : R_142 × ℚ) • r.snd = r.fst.1 • n
          simp [R_143.smul_def prm]
      rw [hr] at hy0 ⊢
      have hc : r.fst.1 • n ≠ 0 := fun h => hy0 (by rw [h, TrivSqZeroExt.inr_zero])
      -- `m` is simple, so `r₁₁ n` regenerates `n`
      have htop := (eq_bot_or_eq_top (R_142 ∙ (⟨r.fst.1 • n, m.smul_mem _ hnm⟩ : m))).resolve_left
        (fun h => hc (by simpa using Submodule.span_singleton_eq_bot.mp h))
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
        (htop ▸ Submodule.mem_top : (⟨n, hnm⟩ : m) ∈ _)
      have ht' : t • r.fst.1 • n = n := congrArg Subtype.val ht
      refine Submodule.mem_span_singleton.mpr
        ⟨(show R_143 prm from TrivSqZeroExt.inl (t, (0 : ℚ))), ?_⟩
      rw [smul_eq_mul, hinl]
      refine TrivSqZeroExt.ext ?_ ?_
      · change (t * (0 : R_142), (0 : ℚ)) + 0 = 0
        simp
      · change 0 + t • (r.fst.1 • n) = n
        rw [zero_add, ht']
    exact key hn

/-- `Ring.socle R_143` as a set (`R_143_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_143_socle_eq :
    (Ring.socle (R_143 prm) : Set (R_143 prm)) =
      {x : R_143 prm | x.fst.2 = 0 ∧
          (R_142.counit x.fst.1 = 0 ∧ R_142.counit' x.fst.1 = 0) ∧ x.snd ∈
        TauCeti.socle R_142 (R_143N prm)} :=
  Set.ext fun y => R_143_mem_socle_iff prm (x := y)

namespace R_143

/-- A left ideal `J` of `A` placed in the top-left corner: `{[[c, 0], [0, 0]] : c ∈ J}`. -/
def liftIdeal (J : Ideal R_142) : Ideal (R_143 prm) where
  carrier := {r | r.fst.1 ∈ J ∧ r.fst.2 = 0 ∧ r.snd = 0}
  add_mem' := fun {r s} hr hs => ⟨J.add_mem hr.1 hs.1, by
      change r.fst.2 + s.fst.2 = 0
      rw [hr.2.1, hs.2.1, add_zero], by
      change r.snd + s.snd = 0
      rw [hr.2.2, hs.2.2, add_zero]⟩
  zero_mem' := ⟨J.zero_mem, rfl, rfl⟩
  smul_mem' := fun t r hr => by
    refine ⟨?_, ?_, ?_⟩
    · change (t * r).fst.1 ∈ J
      rw [R_143.fst_mul prm]
      exact J.mul_mem_left _ hr.1
    · change (t * r).fst.2 = 0
      rw [R_143.fst_mul prm]
      change t.fst.2 * r.fst.2 = 0
      rw [hr.2.1, mul_zero]
    · change (t * r).snd = 0
      rw [R_143.snd_mul prm, hr.2.2]
      change t.fst • (0 : R_143N prm) + r.fst.2 • t.snd = 0
      rw [hr.2.1, smul_zero, zero_smul, add_zero]

/-- If `l(x)` is essential, every nonzero left ideal `J` of `A` has a nonzero `c` with `c a = 0`
and `c n = 0` (`x = [[a, n], [0, b]]`). -/
theorem exists_of_isEssential {x : R_143 prm} (hx : IsEssential (leftAnnihilator {x}))
    {J : Ideal R_142} (hJ : J ≠ ⊥) :
    ∃ c ∈ J, c ≠ 0 ∧ c * x.fst.1 = 0 ∧ c • x.snd = 0 := by
  have hK : liftIdeal prm J ≠ ⊥ := by
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    intro h
    have hmem : (show R_143 prm from TrivSqZeroExt.inl (c, (0 : ℚ)))
        ∈ liftIdeal prm J := ⟨hc, rfl, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hc0 (congrArg (fun z : R_143 prm => z.fst.1) hmem)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx _ hK)
  obtain ⟨hyx, hyJ⟩ := Submodule.mem_inf.mp hy
  rw [mem_leftAnnihilator_singleton] at hyx
  refine ⟨y.fst.1, hyJ.1, fun h => hy0 (TrivSqZeroExt.ext (Prod.ext h hyJ.2.1) hyJ.2.2), ?_, ?_⟩
  · have h := congrArg (fun z : R_143 prm => z.fst.1) hyx
    simp only [R_143.fst_mul prm] at h
    exact h
  · have h := congrArg TrivSqZeroExt.snd hyx
    rw [R_143.snd_mul prm, hyJ.2.2] at h
    simpa [R_143.smul_def prm] using h

end R_143

/-- **`SUBSET_000006` (left singular ideal) for `RING_000143 = [[A, A/L], [0, ℚ]]`**: the corner
`[[0, Z(A/L)], [0, 0]]`, where `Z(A/L)` is the singular submodule of the left `A`-module `A/L`.

`⊆`: if `l(x)` is essential it meets `R_143 e₂₂ = [[0, A/L], [0, ℚ]]`, forcing `b = 0`; it meets
every corner copy `[[J, 0], [0, 0]]` of a left ideal `J ≠ 0` of `A`, so `l_A(a) ∩ ann_A(n)` is
essential in `A`; `A` is von Neumann regular, hence left nonsingular, so `a = 0` and `n ∈ Z(A/L)`.
`⊇`: `l([[0, n], [0, 0]]) = {r : r₁₁ n = 0}`; a nonzero `r` in a left ideal with `r₁₁ n ≠ 0` has
a multiple `s r₁₁ ≠ 0` killing `n`, since `ann_A(n)` is essential. -/
theorem R_143_mem_singularIdeal_iff (x : R_143 prm) :
    x ∈ singularIdeal (R_143 prm) ↔ x.fst = 0 ∧ x.snd ∈ singularSubmodule R_142 (R_143N prm) := by
  rw [mem_singularIdeal]
  constructor
  · intro hx
    have hb : x.fst.2 = 0 := by
      by_contra hb
      let e : R_143 prm := TrivSqZeroExt.inl ((0 : R_142), (1 : ℚ))
      have hK : Ideal.span {e} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        intro h
        exact one_ne_zero (congrArg (fun z : R_143 prm => z.fst.2) h)
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx _ hK)
      obtain ⟨hyx, hye⟩ := Submodule.mem_inf.mp hy
      rw [mem_leftAnnihilator_singleton] at hyx
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hye
      apply hy0
      have h2 := congrArg (fun z : R_143 prm => z.fst.2) hyx
      simp only [R_143.fst_mul prm] at h2
      change r.fst.2 * 1 * x.fst.2 = 0 at h2
      rw [mul_one] at h2
      have hr2 : r.fst.2 = 0 := (mul_eq_zero.mp h2).resolve_right hb
      have h3 := congrArg TrivSqZeroExt.snd hyx
      rw [R_143.snd_mul prm, R_143.snd_mul prm, R_143.fst_mul prm] at h3
      change (r.fst.1 * 0) • x.snd + x.fst.2 • (r.fst • (0 : R_143N prm) + (1 : ℚ) • r.snd)
          = 0 at h3
      rw [mul_zero, zero_smul, zero_add, smul_zero, zero_add, one_smul] at h3
      have hr3 : r.snd = 0 := (smul_eq_zero.mp h3).resolve_left hb
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [R_143.fst_mul prm]
        change (r.fst.1 * 0, r.fst.2 * 1) = (0 : R_142 × ℚ)
        rw [mul_zero, hr2, mul_one]
        rfl
      · rw [R_143.snd_mul prm]
        change r.fst • (0 : R_143N prm) + (1 : ℚ) • r.snd = 0
        rw [hr3]
        simp
    have ha : x.fst.1 = 0 := by
      set a := x.fst.1
      obtain ⟨y, hy⟩ := P_14_R_142 a
      by_contra ha
      have hJ : Ideal.span {a * y} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        intro h
        apply ha
        rw [hy, h, zero_mul]
      obtain ⟨c, hc, hc0, hca, -⟩ := R_143.exists_of_isEssential prm hx hJ
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hc
      apply hc0
      calc s * (a * y) = s * ((a * y * a) * y) := by rw [← hy]
        _ = (s * (a * y) * x.fst.1) * y := by noncomm_ring
        _ = 0 := by rw [hca, zero_mul]
    refine ⟨Prod.ext ha hb, ?_⟩
    rw [mem_singularSubmodule]
    intro J hJ
    obtain ⟨c, hc, hc0, -, hcn⟩ := R_143.exists_of_isEssential prm hx hJ
    intro h
    have hmem : c ∈ elemAnnihilator R_142 x.snd ⊓ J := Submodule.mem_inf.mpr ⟨hcn, hc⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hc0 hmem
  · rintro ⟨h0, hn⟩ K hK
    have hl : ∀ z : R_143 prm, z.fst.1 • x.snd = 0 → z ∈ leftAnnihilator {x} := by
      intro z hz
      rw [mem_leftAnnihilator_singleton]
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [R_143.fst_mul prm, h0, mul_zero]
        rfl
      · rw [R_143.snd_mul prm, h0]
        change z.fst.1 • x.snd + (0 : ℚ) • z.snd = 0
        rw [hz, zero_smul, add_zero]
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    by_cases hr1 : r.fst.1 • x.snd = 0
    · intro h
      have hmem := Submodule.mem_inf.mpr ⟨hl r hr1, hr⟩
      rw [h, Submodule.mem_bot] at hmem
      exact hr0 hmem
    have hJ : Ideal.span {r.fst.1} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      intro h
      apply hr1
      rw [h, zero_smul]
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hn _ hJ)
    obtain ⟨hcn, hcJ⟩ := Submodule.mem_inf.mp hc
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hcJ
    set z : R_143 prm := (show R_143 prm from TrivSqZeroExt.inl (s, (0 : ℚ))) * r with hz
    have hz1 : z.fst.1 = s * r.fst.1 := by
      rw [hz, R_143.fst_mul prm]
      rfl
    intro h
    have hmem := Submodule.mem_inf.mpr ⟨hl z (by rw [hz1]; exact hcn), Ideal.mul_mem_left K _ hr⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hc0 (by rw [← hz1, hmem]; rfl)

/-- `singularIdeal R_143` as a set (`R_143_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_143_singularIdeal_eq :
    (singularIdeal (R_143 prm) : Set (R_143 prm)) =
      {x : R_143 prm | x.fst = 0 ∧ x.snd ∈ singularSubmodule R_142 (R_143N prm)} :=
  Set.ext fun y => R_143_mem_singularIdeal_iff prm (x := y)

end DartLean
