module

public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.Rings.R_46.Subsets
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.QuasiFrobenius.DualRing
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.Rings.R_46.Socle
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

/-! # `R_46`: ring-property facts

Proofs of `P_m` facts about `R_46` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000022` (nil radical) as **false** for `RING_000046`:
`[[0,0],[0,2]]` lies in `J(R) = [[0,F₂],[0,2ℤ_(2)]]` but is not nilpotent, because `2` is not
nilpotent in the domain `ℤ_(2)`. -/
@[dart_ring_property]
theorem not_P_22_R_46 : ¬ P_22 R_46 := by
  intro h
  have hmem : R_46.mk 0 2 0 ∈ Ring.jacobson R_46 := by
    rw [R_46_jacobson_eq, RingHom.mem_ker, R_46top_mk]
    have : R_46residue (2 : R_69) = 0 := by rw [map_ofNat]; decide
    rw [this]
    rfl
  have hnil := h _ hmem
  have h1 : IsNilpotent ((R_46.mk 0 2 0 : R_46).fst) :=
    hnil.map (TrivSqZeroExt.fstRingHom (ZMod 2 × R_69) (TriBimod (ZMod 2) R_69 R_46N))
  have h2 : IsNilpotent (2 : R_69) := by
    have := h1.map (RingHom.snd (ZMod 2) R_69)
    rwa [R_46.mk, Triangular.fst_mk] at this
  exact R_69_two_ne_zero h2.eq_zero

end

section

/-- DART records `PROP_000034` (2-primal) as **true** for `RING_000046`.  Both corners are
commutative, so in fact *every* prime two-sided ideal of `R_46` is completely prime — in
particular DART's two listed minimal primes `[[0,F₂],[0,ℤ_(2)]]` and `[[F₂,F₂],[0,0]]`. -/
@[dart_ring_property]
theorem P_34_R_46 : P_34 R_46 :=
  Triangular.P_34 (A := ZMod 2) (B := R_69) (N := R_46N) mul_comm mul_comm

end

section

/-- DART records `PROP_000038` (directly irreducible) as **true** for `RING_000046`: both corners
`F₂` and `ℤ_(2)` have only the trivial idempotents (`F₂` is a field, `ℤ_(2)` a domain), so by
`Triangular.central_isIdempotentElem_eq` the only central idempotents of `R_46` are `0` and `1`. -/
@[dart_ring_property]
theorem P_38_R_46 : P_38 R_46 := by
  refine Triangular.central_isIdempotentElem_eq (A := ZMod 2) (B := R_69) (N := R_46N)
    (fun _ ha => IsIdempotentElem.iff_eq_zero_or_one.mp ha)
    (fun _ hb => IsIdempotentElem.iff_eq_zero_or_one.mp hb)

end

section

/-- DART records `PROP_000051` (polynomial identity) as **true** for `RING_000046`, with the
witness `(xy - yx)²`: both corners `F₂` and `ℤ_(2)` are commutative, so every commutator is
off-diagonal and any two commutators multiply to zero. -/
@[dart_ring_property]
theorem P_51_R_46 : P_51 R_46 :=
  Triangular.P_51 (A := ZMod 2) (B := R_69) (N := R_46N) mul_comm mul_comm

end

section

/-! ### `RING_000046` is left and right Noetherian (`PROP_000064`, recorded **true**)

DART cites the *"classification of left/right ideals of a triangular matrix ring"*.  A cheaper
route: the diagonal `b ↦ [[b̄, 0],[0, b]]` embeds `ℤ_(2)` into the **centre** of
`R_46 = [[F₂, F₂], [0, ℤ_(2)]]` (`R_46.mem_center_diag`), and `R_46` is generated as a
`ℤ_(2)`-module by the three matrix units `e₁₁, e₂₂, e₁₂`.  So `R_46` is a finite module over a
Noetherian *central* subring, and `IsNoetherianRing.of_finite` applies on each side — every left
(resp. right) ideal is in particular a `ℤ_(2)`-submodule. -/

namespace R_46

theorem mk_add_mk (a a' n n' : ZMod 2) (b b' : R_69) :
    mk a b n + mk a' b' n' = mk (a + a') (b + b') (n + n') := by
  change Triangular.mk a b (R_46N.of n) + Triangular.mk a' b' (R_46N.of n') = _
  rw [Triangular.mk_add_mk]
  exact Triangular.mk_eq_mk_iff.mpr ⟨rfl, rfl, rfl⟩

/-- The central embedding `ℤ_(2) ↪ R_46`, `b ↦ [[b̄, 0], [0, b]]`. -/
noncomputable def diagHom : R_69 →+* R_46 where
  toFun b := mk (R_46residue b) b 0
  map_one' := by rw [map_one]; exact mk_one
  map_zero' := by rw [map_zero]; exact mk_zero
  map_add' b b' := by
    rw [mk_add_mk, map_add, add_zero]
  map_mul' b b' := by
    rw [mk_mul_mk, map_mul]
    refine mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
    rw [mul_zero, zero_mul, add_zero]

@[simp] theorem diagHom_apply (b : R_69) : diagHom b = mk (R_46residue b) b 0 := rfl

theorem diagHom_commutes (b : R_69) (x : R_46) : diagHom b * x = x * diagHom b :=
  (Semigroup.mem_center_iff.mp (mem_center_diag b) x).symm

theorem diagHom_commute (b b' : R_69) : Commute (diagHom b) (diagHom b') :=
  diagHom_commutes b _

end R_46

noncomputable instance R_46_algebra : Algebra R_69 R_46 :=
  R_46.diagHom.toAlgebra' fun b x => R_46.diagHom_commutes b x

theorem R_46_smul_def (c : R_69) (x : R_46) : c • x = R_46.diagHom c * x := rfl

/-- `R_46` is generated as a `ℤ_(2)`-module by the three matrix units. -/
theorem R_46_eq_smul_sum (a n : ZMod 2) (b : R_69) (ca cn : R_69)
    (hca : R_46residue ca = a) (hcn : R_46residue cn = n) :
    R_46.mk a b n = ca • R_46.mk 1 0 0 + (b • R_46.mk 0 1 0 + cn • R_46.mk 0 0 1) := by
  rw [R_46_smul_def, R_46_smul_def, R_46_smul_def, R_46.diagHom_apply, R_46.diagHom_apply,
    R_46.diagHom_apply, R_46.mk_mul_mk, R_46.mk_mul_mk, R_46.mk_mul_mk, R_46.mk_add_mk,
    R_46.mk_add_mk]
  refine R_46.mk_eq_mk_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [← hca]; ring
  · ring
  · rw [← hcn, map_zero, map_one]; ring

instance R_46_moduleFinite : Module.Finite R_69 R_46 := by
  refine ⟨Submodule.fg_def.mpr
    ⟨{R_46.mk 1 0 0, R_46.mk 0 1 0, R_46.mk 0 0 1}, Set.toFinite _, ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  obtain ⟨a, b, n, rfl⟩ := R_46.exists_mk x
  obtain ⟨ca, hca⟩ := R_46.residue_surjective a
  obtain ⟨cn, hcn⟩ := R_46.residue_surjective n
  rw [R_46_eq_smul_sum a n b ca cn hca hcn]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

/-- The `ℤ_(2)`-action on `R_46ᵐᵒᵖ` (through `MulOpposite`) is compatible with multiplication,
because the scalars are central. -/
instance R_46_op_isScalarTower : IsScalarTower R_69 R_46ᵐᵒᵖ R_46ᵐᵒᵖ := by
  refine ⟨fun c X Y => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : R_46, MulOpposite.op x = X := ⟨X.unop, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y : R_46, MulOpposite.op y = Y := ⟨Y.unop, rfl⟩
  change MulOpposite.op (R_46.diagHom c * x) * MulOpposite.op y
    = MulOpposite.op (R_46.diagHom c * (y * x))
  rw [← MulOpposite.op_mul]
  congr 1
  rw [← mul_assoc, ← R_46.diagHom_commutes, mul_assoc]

instance R_46_op_moduleFinite : Module.Finite R_69 R_46ᵐᵒᵖ :=
  Module.Finite.equiv (MulOpposite.opLinearEquiv R_69 (M := R_46))

/-- **`RING_000046` is Noetherian on the left.** -/
@[dart_ring_property]
theorem P_64_left_R_46 : P_64.left R_46 := by
  dsimp [P_64, RingProperty.left]
  exact IsNoetherianRing.of_finite R_69 R_46

/-- **`RING_000046` is Noetherian on the right.** -/
@[dart_ring_property]
theorem P_64_right_R_46 : P_64.right R_46 := by
  dsimp [P_64, RingProperty.right]
  exact IsNoetherianRing.of_finite R_69 R_46ᵐᵒᵖ

end

section

/-! ## `RING_000046` is not Rickart on either side

DART's witnesses, verbatim: `l([[0,0],[0,2]])` is not a left summand, and `r([[0,1],[0,0]])` is
not a right summand.  A complemented one-sided ideal is generated by an idempotent
(`exists_isIdempotentElem_of_isCompl`), and an idempotent of `R_46` has `(2,2)`-entry `0` or `1`
(the corner `ℤ_(2)` is a domain), which is all that is needed:

* `l([[0,0],[0,2]]) = [[F₂,F₂],[0,0]]`.  A generator `e` lies in it, so `e₂₂ = 0`; then
  `R e = {[[c e₁₁, c e₁₂],[0,0]]}` has at most two elements and cannot contain both
  `[[1,0],[0,0]]` and `[[0,1],[0,0]]`.
* `r([[0,1],[0,0]]) = {[[a,n],[0,b]] : b ≡ 0 mod 2}`.  A generator `e` lies in it, so `e₂₂ = 0`
  (it is `0` or `1`, and `1` is not `≡ 0`); then every element of `e R` has `(2,2)`-entry `0`,
  missing `[[0,0],[0,2]]`.
-/

/-- An idempotent of `R_46` has `(2,2)`-entry `0` or `1`: `ℤ_(2)` is a domain. -/
theorem R_46_idempotent_snd {e : R_46} (he : IsIdempotentElem e) :
    e.fst.2 = 0 ∨ e.fst.2 = 1 := by
  have h : e.fst.2 * e.fst.2 = e.fst.2 := by
    have hf : e.fst * e.fst = e.fst := by
      rw [← TrivSqZeroExt.fst_mul]; exact congrArg TrivSqZeroExt.fst he.eq
    exact congrArg Prod.snd hf
  exact IsIdempotentElem.iff_eq_zero_or_one.mp h

theorem R_46_mk_zero_zero_eq_zero_iff (x : ZMod 2) : R_46.mk 0 0 x = 0 ↔ x = 0 := by
  rw [← DartLean.R_46.mk_zero, R_46.mk_eq_mk_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨rfl, rfl, h⟩⟩

theorem R_46_mul_two (c : ZMod 2) (d : R_69) (m : ZMod 2) :
    R_46.mk c d m * R_46.mk 0 2 0 = R_46.mk 0 (d * 2) 0 := by
  rw [R_46.mk_mul_mk, DartLean.R_46.Op.residue_two]
  exact R_46.mk_eq_mk_iff.mpr ⟨mul_zero _, rfl, by rw [mul_zero, mul_zero, add_zero]⟩

theorem R_46_off_one_mul (c : ZMod 2) (d : R_69) (m : ZMod 2) :
    R_46.mk 0 0 1 * R_46.mk c d m = R_46.mk 0 0 (R_46residue d) := by
  rw [R_46.mk_mul_mk]
  exact R_46.mk_eq_mk_iff.mpr ⟨zero_mul _, zero_mul _, by rw [zero_mul, zero_add, one_mul]⟩

theorem R_46_mem_ker_left (y : R_46) :
    y ∈ LinearMap.ker (LinearMap.mulRight R_46 (R_46.mk 0 2 0)) ↔ y.fst.2 = 0 := by
  obtain ⟨c, d, m, rfl⟩ := R_46_exists_mk y
  rw [LinearMap.mem_ker, LinearMap.mulRight_apply, R_46_mul_two, ← DartLean.R_46.mk_zero,
    R_46.mk_eq_mk_iff, R_46_fst_mk]
  constructor
  · rintro ⟨-, h2, -⟩
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h R_69_two_ne_zero
  · rintro rfl
    exact ⟨rfl, zero_mul _, rfl⟩

theorem R_46_mem_ker_right (Y : R_46ᵐᵒᵖ) :
    Y ∈ LinearMap.ker (LinearMap.mulRight R_46ᵐᵒᵖ (MulOpposite.op (R_46.mk 0 0 1))) ↔
      R_46residue (Y.unop.fst.2) = 0 := by
  obtain ⟨c, d, m, hy⟩ := R_46_exists_mk Y.unop
  have hcore : Y * MulOpposite.op (R_46.mk 0 0 1) = 0 ↔ R_46.mk 0 0 1 * Y.unop = 0 := by
    constructor
    · intro h
      have := congrArg MulOpposite.unop h
      simpa using this
    · intro h
      refine MulOpposite.unop_injective ?_
      simpa using h
  rw [LinearMap.mem_ker, LinearMap.mulRight_apply, hcore, hy, R_46_off_one_mul,
    R_46_mk_zero_zero_eq_zero_iff]
  simp only [R_46_fst_mk]

/-- **`PROP_000072` ("Rickart") fails for `RING_000046` on the left.** -/
@[dart_ring_property]
theorem not_P_72_left_R_46 : ¬ P_72.left R_46 := by
    intro h
    obtain ⟨p, hp⟩ := h (R_46.mk 0 2 0)
    obtain ⟨e, he, hker, -⟩ := exists_isIdempotentElem_of_isCompl hp
    have heker : e ∈ LinearMap.ker (LinearMap.mulRight R_46 (R_46.mk 0 2 0)) := by
      rw [hker]; exact Ideal.mem_span_singleton_self e
    have he2 : e.fst.2 = 0 := (R_46_mem_ker_left e).mp heker
    obtain ⟨ea, eb, en, hee⟩ := R_46_exists_mk e
    have hebz : eb = 0 := by rw [hee, R_46_fst_mk] at he2; exact he2
    subst hebz
    have h1 : R_46.mk 1 0 0 ∈ LinearMap.ker (LinearMap.mulRight R_46 (R_46.mk 0 2 0)) := by
      rw [R_46_mem_ker_left, R_46_fst_mk]
    have h2 : R_46.mk 0 0 1 ∈ LinearMap.ker (LinearMap.mulRight R_46 (R_46.mk 0 2 0)) := by
      rw [R_46_mem_ker_left, R_46_fst_mk]
    rw [hker, Submodule.mem_span_singleton] at h1 h2
    obtain ⟨r, hr⟩ := h1
    obtain ⟨s, hs⟩ := h2
    rw [smul_eq_mul, hee] at hr
    rw [smul_eq_mul, hee] at hs
    obtain ⟨c, d, m, rfl⟩ := R_46_exists_mk r
    obtain ⟨c', d', m', rfl⟩ := R_46_exists_mk s
    rw [R_46.mk_mul_mk] at hr hs
    simp only [map_zero, mul_zero, add_zero] at hr hs
    rw [R_46.mk_eq_mk_iff] at hr hs
    -- from `hr`: `c = 1`, `ea = 1`, `en = 0`; from `hs`: `c' * ea = 0` and `c' * en = 1`
    have hen : en = 0 := by
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with hz | hz
      · rw [hz, zero_mul] at hr; exact absurd hr.1 (by decide)
      · rw [hz] at hr; rw [← one_mul en]; exact hr.2.2
    rw [hen, mul_zero] at hs
    exact (by decide : (0 : ZMod 2) ≠ 1) hs.2.2

/-- **`PROP_000072` ("Rickart") fails for `RING_000046` on the right.** -/
@[dart_ring_property]
theorem not_P_72_right_R_46 : ¬ P_72.right R_46 := by
    intro h
    obtain ⟨p, hp⟩ := h (MulOpposite.op (R_46.mk 0 0 1))
    obtain ⟨E, hE, hker, -⟩ := exists_isIdempotentElem_of_isCompl hp
    have heidem : IsIdempotentElem E.unop := by
      have := congrArg MulOpposite.unop hE.eq
      simpa [IsIdempotentElem] using this
    have hEker : E ∈ LinearMap.ker
        (LinearMap.mulRight R_46ᵐᵒᵖ (MulOpposite.op (R_46.mk 0 0 1))) := by
      rw [hker]; exact Ideal.mem_span_singleton_self E
    have hres : R_46residue (E.unop.fst.2) = 0 := (R_46_mem_ker_right E).mp hEker
    have hE2 : E.unop.fst.2 = 0 := by
      rcases R_46_idempotent_snd heidem with h0 | h1
      · exact h0
      · rw [h1, map_one] at hres
        exact absurd hres (by decide)
    have hmem : MulOpposite.op (R_46.mk 0 2 0) ∈ LinearMap.ker
        (LinearMap.mulRight R_46ᵐᵒᵖ (MulOpposite.op (R_46.mk 0 0 1))) := by
      rw [R_46_mem_ker_right, MulOpposite.unop_op, R_46_fst_mk]
      exact DartLean.R_46.Op.residue_two
    rw [hker, Submodule.mem_span_singleton] at hmem
    obtain ⟨Y, hY⟩ := hmem
    rw [smul_eq_mul] at hY
    have hun : E.unop * Y.unop = R_46.mk 0 2 0 := by
      have := congrArg MulOpposite.unop hY
      simpa using this
    obtain ⟨ea, eb, en, hee⟩ := R_46_exists_mk E.unop
    obtain ⟨ya, yb, yn, hyy⟩ := R_46_exists_mk Y.unop
    have hebz : eb = 0 := by rw [hee, R_46_fst_mk] at hE2; exact hE2
    rw [hee, hyy, R_46.mk_mul_mk, R_46.mk_eq_mk_iff, hebz, zero_mul] at hun
    exact R_69_two_ne_zero hun.2.1.symm

end

section

namespace R_46

/-- The left ideal `R · e₁₁ = {[[c, 0], [0, 0]]}`. -/
noncomputable def K1 : Ideal R_46 := Ideal.span {R_46.mk 1 0 0}

/-- The left ideal `R · (2 e₂₂) = {[[0, 0], [0, 2c]]}`. -/
noncomputable def K2 : Ideal R_46 := Ideal.span {R_46.mk 0 2 0}

theorem mem_K1 {y : R_46} (hy : y ∈ K1) : ∃ c : ZMod 2, y = R_46.mk c 0 0 := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨a, b, n, rfl⟩ := R_46_exists_mk r
  exact ⟨a, by rw [smul_eq_mul, R_46.mk_mul_mk]; simp⟩

theorem mem_K2 {y : R_46} (hy : y ∈ K2) : ∃ c : R_69, y = R_46.mk 0 (c * 2) 0 := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨a, b, n, rfl⟩ := R_46_exists_mk r
  refine ⟨b, ?_⟩
  have h2 : R_46residue 2 = 0 := by rw [map_ofNat]; decide
  rw [smul_eq_mul, R_46.mk_mul_mk, h2]
  simp

theorem K1_ne_bot : K1 ≠ ⊥ := by
  intro h
  have : R_46.mk 1 0 0 ∈ K1 := Submodule.mem_span_singleton_self _
  rw [h, Submodule.mem_bot] at this
  have := R_46_mk_ne_zero (a := 1) (b := 0) (n := 0) (by simp)
  exact this ‹_›

theorem K2_ne_bot : K2 ≠ ⊥ := by
  intro h
  have : R_46.mk 0 2 0 ∈ K2 := Submodule.mem_span_singleton_self _
  rw [h, Submodule.mem_bot] at this
  have h0 := (R_46.mk_eq_mk_iff.mp (this.trans R_46.mk_zero.symm)).2.1
  exact R_69_two_ne_zero h0

end R_46

open R_46 in
/-- `RING_000046` is left nonsingular (`PROP_000073`): for every nonzero `x`, the left
annihilator `l(x)` misses `R e₁₁` (if `a = 1`, or `x = e₁₂`) or `R · 2e₂₂` (if `a = 0 ≠ b`). -/
@[dart_ring_property]
theorem P_73_left_R_46 : P_73.left R_46 := by
  intro x hx
  by_contra hx0
  obtain ⟨a, b, n, rfl⟩ := R_46_exists_mk x
  have hres0 : R_46residue 0 = 0 := map_zero _
  by_cases hcase : a = 1 ∨ (a = 0 ∧ b = 0)
  · -- `l(x) ⊆ {a' = 0}`, which misses `R e₁₁`
    have hn : a = 1 ∨ n = 1 := by
      rcases hcase with h | ⟨rfl, rfl⟩
      · exact Or.inl h
      · right
        rcases DartLean.SemiArtinianCompletion.zmod2_cases n with rfl | rfl
        · exact absurd R_46.mk_zero hx0
        · rfl
    refine hx K1 K1_ne_bot ?_
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨c, rfl⟩ := mem_K1 hy.2
    have hy1 := mem_leftAnnihilator_singleton.mp hy.1
    rw [R_46.mk_mul_mk] at hy1
    have h1 := R_46.mk_eq_mk_iff.mp (hy1.trans R_46.mk_zero.symm)
    rw [Submodule.mem_bot]
    have : c = 0 := by
      rcases hn with rfl | rfl
      · simpa using h1.1
      · rcases hcase with h | ⟨rfl, rfl⟩
        · subst h; simpa using h1.1
        · simpa [hres0] using h1.2.2
    rw [this]; exact R_46.mk_zero
  · push Not at hcase
    have ha0 : a = 0 := by
      rcases DartLean.SemiArtinianCompletion.zmod2_cases a with h | h
      · exact h
      · exact absurd h hcase.1
    have hb : b ≠ 0 := fun h => hcase.2 ha0 h
    refine hx K2 K2_ne_bot ?_
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨c, rfl⟩ := mem_K2 hy.2
    have hy1 := mem_leftAnnihilator_singleton.mp hy.1
    rw [R_46.mk_mul_mk] at hy1
    have h1 := R_46.mk_eq_mk_iff.mp (hy1.trans R_46.mk_zero.symm)
    rw [Submodule.mem_bot]
    have hcb : c * 2 * b = 0 := h1.2.1
    have : c * 2 = 0 := (mul_eq_zero.mp hcb).resolve_right hb
    rw [this]; exact R_46.mk_zero

end

section

open MulOpposite

namespace R_46.Op

/-- The right ideal `e₁₁ R = {[[a, n], [0, 0]]}`. -/
noncomputable def E : Ideal R_46ᵐᵒᵖ := rspan (R_46.mk 1 0 0)

theorem mem_E_iff {y : R_46} : op y ∈ E ↔ ∃ a n : ZMod 2, y = R_46.mk a 0 n := by
  rw [E, mem_rspan]
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨a', b', n', rfl⟩ := R_46.exists_mk r
    exact ⟨a', n', by rw [R_46.mk_mul_mk]; ring_nf⟩
  · rintro ⟨a, n, rfl⟩
    exact ⟨R_46.mk a 0 n, by rw [R_46.mk_mul_mk]; ring_nf⟩

theorem E_chain {A B : Ideal R_46ᵐᵒᵖ} (hA : A ≤ E) (hB : B ≤ E) : A ≤ B ∨ B ≤ A := by
  -- an ideal inside `E` is either all of `E` or inside `N`
  have key : ∀ C : Ideal R_46ᵐᵒᵖ, C ≤ E → E ≤ C ∨ C ≤ N := by
    intro C hC
    by_cases h : ∃ y : R_46, op y ∈ C ∧ ∃ n : ZMod 2, y = R_46.mk 1 0 n
    · left
      obtain ⟨y, hyC, n, rfl⟩ := h
      apply rspan_le
      have : op (R_46.mk 1 0 n * R_46.mk 1 0 0) ∈ C := by
        have := C.smul_mem (op (R_46.mk 1 0 0)) hyC
        simpa [smul_eq_mul, ← op_mul] using this
      have e : R_46.mk 1 0 n * R_46.mk 1 0 0 = R_46.mk 1 0 0 := by
        rw [R_46.mk_mul_mk]; simp
      rwa [e] at this
    · right
      intro z hz
      obtain ⟨y, rfl⟩ : ∃ y : R_46, op y = z := ⟨z.unop, rfl⟩
      obtain ⟨a, n, rfl⟩ := mem_E_iff.mp (hC hz)
      rw [mem_N_iff]
      refine ⟨n, ?_⟩
      rcases DartLean.SemiArtinianCompletion.zmod2_cases a with rfl | rfl
      · rfl
      · exact absurd ⟨_, hz, n, rfl⟩ h
  rcases key A hA with h | h
  · exact Or.inr (hB.trans h)
  rcases key B hB with h' | h'
  · exact Or.inl (hA.trans h')
  rcases isAtom_N.le_iff.mp h with hA0 | hA0
  · rw [hA0]; exact Or.inl bot_le
  rcases isAtom_N.le_iff.mp h' with hB0 | hB0
  · rw [hB0]; exact Or.inr bot_le
  rw [hA0, hB0]; exact Or.inl le_rfl

theorem J_chain {A B : Ideal R_46ᵐᵒᵖ} (hA : A ≤ J) (hB : B ≤ J) : A ≤ B ∨ B ≤ A := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hAB, hBA⟩ := hcon
  obtain ⟨x', hxA, hxB⟩ := Set.not_subset.mp hAB
  obtain ⟨y', hyB, hyA⟩ := Set.not_subset.mp hBA
  obtain ⟨x, rfl⟩ : ∃ x : R_46, op x = x' := ⟨x'.unop, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y : R_46, op y = y' := ⟨y'.unop, rfl⟩
  obtain ⟨b, rfl⟩ := mem_J_iff.mp (hA hxA)
  obtain ⟨c, rfl⟩ := mem_J_iff.mp (hB hyB)
  obtain ⟨t, ht | ht⟩ := ValuationRing.cond b c
  · apply hyA
    have := A.smul_mem (op (R_46.mk 0 t 0)) hxA
    have e : R_46.mk 0 b 0 * R_46.mk 0 t 0 = R_46.mk 0 c 0 := by
      rw [R_46.mk_mul_mk, ht]; ring_nf
    simpa [smul_eq_mul, ← op_mul, e] using this
  · apply hxB
    have := B.smul_mem (op (R_46.mk 0 t 0)) hyB
    have e : R_46.mk 0 c 0 * R_46.mk 0 t 0 = R_46.mk 0 b 0 := by
      rw [R_46.mk_mul_mk, ht]; ring_nf
    simpa [smul_eq_mul, ← op_mul, e] using this

end R_46.Op

/-- `RING_000046` is serial on the right (`PROP_000077`): `R = e₁₁R ⊕ e₂₂R`, where `e₁₁R` has
submodules `0 ⊂ F₂e₁₂ ⊂ e₁₁R` and `e₂₂R ≅ ℤ_(2)` is a chain ring. -/
theorem R_46_mk_add' (a a' : ZMod 2) (b b' : R_69) (n n' : ZMod 2) :
    R_46.mk a b n + R_46.mk a' b' n' = R_46.mk (a + a') (b + b') (n + n') := by
  change (Triangular.mk a b (R_46N.of n) + Triangular.mk a' b' (R_46N.of n') :
    Triangular (ZMod 2) R_69 R_46N) = Triangular.mk (a + a') (b + b') (R_46N.of (n + n'))
  rw [Triangular.mk_add_mk]
  rfl

@[dart_ring_property]
theorem P_77_right_R_46 : P_77.right R_46 := by
  refine ⟨ULift (Fin 2), fun i => if i.down = 0 then R_46.Op.E else R_46.Op.J, ?_, ?_, ?_⟩
  · rw [iSupIndep_pair (i := ULift.up (0 : Fin 2)) (j := ULift.up 1) (by simp)
      (by rintro ⟨k⟩; fin_cases k <;> simp)]
    refine disjoint_iff_inf_le.mpr fun z hz => ?_
    simp only [ite_true, one_ne_zero, ite_false] at hz
    obtain ⟨y, rfl⟩ : ∃ y : R_46, op y = z := ⟨z.unop, rfl⟩
    obtain ⟨a, n, hy⟩ := R_46.Op.mem_E_iff.mp hz.1
    obtain ⟨c, hc⟩ := R_46.Op.mem_J_iff.mp hz.2
    rw [hy] at hc
    obtain ⟨h1, -, h3⟩ := R_46.mk_eq_mk_iff.mp hc
    rw [Submodule.mem_bot, hy, h1, h3, R_46.mk_zero, op_zero]
  · refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨y, rfl⟩ : ∃ y : R_46, op y = z := ⟨z.unop, rfl⟩
    obtain ⟨a, b, n, rfl⟩ := R_46.exists_mk y
    have e : R_46.mk a b n = R_46.mk a 0 n + R_46.mk 0 b 0 := by
      rw [R_46_mk_add']; simp
    have h0 : op (R_46.mk a 0 n) ∈ ⨆ i : ULift (Fin 2), (if i.down = 0 then R_46.Op.E else R_46.Op.J) :=
      Submodule.mem_iSup_of_mem (ULift.up (0 : Fin 2)) (by simpa using R_46.Op.mem_E_iff.mpr ⟨a, n, rfl⟩)
    have h1 : op (R_46.mk 0 b 0) ∈ ⨆ i : ULift (Fin 2), (if i.down = 0 then R_46.Op.E else R_46.Op.J) :=
      Submodule.mem_iSup_of_mem (ULift.up (1 : Fin 2)) (by simpa using R_46.Op.mem_J_iff.mpr ⟨b, rfl⟩)
    rw [e, op_add]
    exact Submodule.add_mem _ h0 h1
  · rintro ⟨i⟩ J K hJ hK
    fin_cases i
    · exact R_46.Op.E_chain (by simpa using hJ) (by simpa using hK)
    · exact R_46.Op.J_chain (by simpa using hJ) (by simpa using hK)

end

section

/-! DART records `PROP_000083` (co-Hopfian) as **true on the left, false on the right** for
`RING_000046` — this is Varadarajan's ring, and the whole point of it (*Hopfian and co-Hopfian
objects*, 1992).

*Left*: a straightforward calculation shows that the right regular elements `x` (those with
`y x = 0 ⟹ y = 0`) of `[[F₂,F₂],[0,ℤ_(2)]]` are exactly the units.

*Right*: `[[1,1],[0,2]]` is left regular (`x y = 0 ⟹ y = 0`) but not a unit, since `2` is not a
unit of `ℤ_(2)`. -/

/-- **`PROP_000083` ("co-Hopfian") holds for `RING_000046` on the left.** -/
@[dart_ring_property]
theorem P_83_left_R_46 : P_83.left R_46 := fun _ hx => R_46_isUnit_of_rightRegular hx

/-- **`PROP_000083` ("co-Hopfian") fails for `RING_000046` on the right.** -/
@[dart_ring_property]
theorem not_P_83_right_R_46 : ¬ P_83.right R_46 := by
  intro h
  have hX : ∀ Y : R_46ᵐᵒᵖ, Y * MulOpposite.op (R_46.mk 1 2 1) = 0 → Y = 0 := by
    intro Y hY
    have hy : R_46.mk 1 2 1 * Y.unop = 0 := by
      have := congrArg MulOpposite.unop hY
      simpa using this
    exact MulOpposite.unop_injective (R_46_leftRegular_witness _ hy)
  have hu := h _ hX
  rw [isUnit_op] at hu
  exact R_46_witness_not_isUnit hu

end

section

/-! ### `RING_000046` has a simple right socle (`PROP_000098`, recorded **true** on the right)

DART: *"right socle `[[0, F₂],[0,0]]`"*.  `DartLean/Slop/Rings/R_46/Socle.lean` shows that this
right ideal is the **unique** minimal right ideal, hence is the whole right socle. -/

@[dart_ring_property]
theorem P_98_right_R_46 : P_98.right R_46 := by
  change IsSimpleModule R_46ᵐᵒᵖ (Ring.socle R_46ᵐᵒᵖ)
  rw [isSimpleModule_iff_isAtom, R_46.Op.socle_eq_N]
  exact R_46.Op.isAtom_N

namespace R_46

/-- The left ideal `R e₁₂ = {[[0, c], [0, 0]]}`. -/
noncomputable def L2 : Ideal R_46 := Ideal.span {R_46.mk 0 0 1}

theorem mem_L2 {y : R_46} (hy : y ∈ L2) : ∃ c : ZMod 2, y = R_46.mk 0 0 c := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨a, b, n, rfl⟩ := R_46.exists_mk r
  exact ⟨a, by rw [smul_eq_mul, R_46.mk_mul_mk]; simp⟩

theorem isAtom_L1 : IsAtom DartLean.R_46.K1 := by
  refine isAtom_span_singleton_of_regenerates (fun h => ?_) ?_
  · exact absurd (R_46.Op.mk_eq_zero_iff.mp h).1 (by decide)
  · intro z hz hz0
    obtain ⟨c, rfl⟩ := DartLean.R_46.mem_K1 hz
    rcases DartLean.SemiArtinianCompletion.zmod2_cases c with rfl | rfl
    · exact absurd R_46.mk_zero hz0
    · exact Submodule.mem_span_singleton_self _

theorem isAtom_L2 : IsAtom L2 := by
  refine isAtom_span_singleton_of_regenerates (fun h => ?_) ?_
  · exact absurd (R_46.Op.mk_eq_zero_iff.mp h).2.2 (by decide)
  · intro z hz hz0
    obtain ⟨c, rfl⟩ := mem_L2 hz
    rcases DartLean.SemiArtinianCompletion.zmod2_cases c with rfl | rfl
    · exact absurd R_46.mk_zero hz0
    · exact Submodule.mem_span_singleton_self _

end R_46

/-- `RING_000046` lacks a simple left socle (`PROP_000098`): the left socle contains the two
distinct minimal left ideals `R e₁₁` and `R e₁₂` (the first row `F₂ e₁₁ + F₂ e₁₂`). -/
@[dart_ring_property]
theorem not_P_98_left_R_46 : ¬ P_98.left R_46 := by
  intro h
  change IsSimpleModule R_46 (Ring.socle R_46) at h
  rw [isSimpleModule_iff_isAtom] at h
  have h1 : DartLean.R_46.K1 ≤ Ring.socle R_46 := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr R_46.isAtom_L1)
  have h2 : R_46.L2 ≤ Ring.socle R_46 := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr R_46.isAtom_L2)
  have e1 : DartLean.R_46.K1 = Ring.socle R_46 :=
    (h.le_iff.mp h1).resolve_left R_46.isAtom_L1.1
  have e2 : R_46.L2 = Ring.socle R_46 :=
    (h.le_iff.mp h2).resolve_left R_46.isAtom_L2.1
  have hm : R_46.mk 1 0 0 ∈ R_46.L2 := by
    rw [e2, ← e1]; exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := R_46.mem_L2 hm
  exact absurd (R_46.mk_eq_mk_iff.mp hc).1 (by decide)

end

section

open MulOpposite R_46.Op

/-- The right ideal `(0,2,1)R = {[[0, res b], [0, 2b]]}` meets the first row `e₁₁R` trivially. -/
theorem R_46.Op.rspan_inf_E : rspan (R_46.mk 0 2 1) ⊓ E = ⊥ := by
  set v : R_46 := R_46.mk 0 2 1 with hv
  rw [Submodule.eq_bot_iff]
  intro x ⟨hx1, hx2⟩
  rw [← op_unop x] at hx1 hx2 ⊢
  obtain ⟨r, hr⟩ := mem_rspan.mp hx1
  obtain ⟨a', n', ha'⟩ := mem_E_iff.mp hx2
  obtain ⟨a'', b'', n'', rfl⟩ := R_46.exists_mk r
  rw [hv, R_46.mk_mul_mk, ha', R_46.mk_eq_mk_iff] at hr
  obtain ⟨h1a, h2b, h3n⟩ := hr
  have hb'' : b'' = 0 := by
    rcases mul_eq_zero.mp h2b with h | h
    · exact absurd h DartLean.R_69_two_ne_zero
    · exact h
  rw [ha', op_eq_zero_iff, mk_eq_zero_iff]
  refine ⟨?_, rfl, ?_⟩
  · rw [← h1a, zero_mul]
  · rw [← h3n, hb'', map_zero, zero_mul, mul_zero, add_zero]

/-- **`RING_000046` is not right CS (`PROP_000110`).** The right ideal
`I = (0,2,1)R = {[[0, res b], [0, 2b]]}` meets the first row `e₁₁R` trivially, so it can only be
essential in a summand `dR` (`d` idempotent) missing `e₁₁R`; but `(0,2,1) = d·(0,2,1)` forces the
diagonal of `d` to be `(1,1)`, and then idempotence forces `d = 1`, so the summand is `R`. -/
@[dart_ring_property]
theorem not_P_110_right_R_46 : ¬ P_110.right R_46 := by
  intro h
  set v : R_46 := R_46.mk 0 2 1 with hv
  have hv0 : v ≠ 0 := fun hc => by
    have := (mk_eq_zero_iff.mp hc).2.2
    exact one_ne_zero this
  obtain ⟨D, ⟨D', hc⟩, hID, hess⟩ := h (rspan v) (rspan_ne_bot hv0)
  have h1 : (1 : R_46ᵐᵒᵖ) ∈ D ⊔ D' := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨d, hd, d', hd', hdd⟩ := Submodule.mem_sup.mp h1
  have hproj : ∀ x ∈ D, x = x * d := by
    intro x hx
    have hxd : x * d ∈ D := D.smul_mem x hd
    have hxd' : x * d' ∈ D' := D'.smul_mem x hd'
    have hmem : x - x * d ∈ D ⊓ D' := by
      refine ⟨D.sub_mem hx hxd, ?_⟩
      have : x - x * d = x * d' := by
        rw [sub_eq_iff_eq_add, ← mul_add, add_comm, hdd, mul_one]
      rw [this]; exact hxd'
    rw [hc.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hmem
  have hvd := congrArg unop (hproj (op v) (hID (Ideal.subset_span rfl)))
  have hdd2 := congrArg unop (hproj d hd)
  rw [unop_mul, unop_op] at hvd
  rw [unop_mul] at hdd2
  obtain ⟨a, b, n, hdmk⟩ := R_46.exists_mk (unop d)
  rw [← hdmk] at hvd hdd2
  rw [hv, R_46.mk_mul_mk, R_46.mk_eq_mk_iff] at hvd
  obtain ⟨-, hb, ha⟩ := hvd
  rw [residue_two, mul_zero, add_zero, mul_one] at ha
  have hb1 : b = 1 := by
    have : (1 : R_69) * 2 = b * 2 := by rw [one_mul]; exact hb
    exact (mul_right_cancel₀ DartLean.R_69_two_ne_zero this).symm
  rw [← ha, hb1, R_46.mk_mul_mk, R_46.mk_eq_mk_iff] at hdd2
  have hn : n = 0 := by
    have h3 := hdd2.2.2
    rw [map_one, one_mul, mul_one] at h3
    have : ∀ m : ZMod 2, m = m + m → m = 0 := by decide
    exact this n h3
  have hd1 : d = 1 := by
    apply unop_injective
    rw [← hdmk, ← ha, hb1, hn, unop_one, R_46.mk_one]
  have hDtop : D = ⊤ := (Ideal.eq_top_iff_one D).mpr (hd1 ▸ hd)
  have hE : E ≠ ⊥ := rspan_ne_bot fun hc => one_ne_zero (mk_eq_zero_iff.mp hc).1
  refine hess E (hDtop ▸ le_top) hE ?_
  exact rspan_inf_E

end

end DartLean
