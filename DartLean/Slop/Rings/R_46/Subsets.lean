module

public import DartLean.Slop.Rings.R_46.Top
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Triangular.TriangularIdempotents
public import DartLean.Slop.Triangular.TriangularZeroDivisors
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Triangular.TriangularJacobson
public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.Rings.R_46.Regular
public import DartLean.Slop.Rings.R_46.Socle
public import DartLean.Slop.Products.IdempotentsPi

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_46_jacobson_eq : Ring.jacobson R_46 = RingHom.ker R_46top := by
  ext x
  rw [R_46_mem_jacobson_iff, mem_jacobson_prod_iff, RingHom.mem_ker, R_46top_apply,
    Prod.mk_eq_zero, R_46_jacobson_zmod2, R_46_jacobson_R_69]
  simp only [Ideal.mem_bot, RingHom.mem_ker]

/-- **`R_46 / J(R_46) ≅ F₂ × F₂`** — DART's own reason for `PROP_000024` and `PROP_000029`. -/
noncomputable def R_46quotJacobsonEquiv :
    (R_46 ⧸ Ring.jacobson R_46) ≃+* (ZMod 2 × ZMod 2) :=
  (Ideal.quotEquivOfEq R_46_jacobson_eq).trans
    (RingHom.quotientKerEquivOfSurjective R_46top_surjective)

@[simp] theorem R_46quotJacobsonEquiv_mk (x : R_46) :
    R_46quotJacobsonEquiv (Ideal.Quotient.mk (Ring.jacobson R_46) x) = R_46top x := rfl

/-- **Nilpotents** of the triangular ring: the matrices with vanishing diagonal (strictly upper
triangular), since the diagonal is reduced. -/
@[dart_ring_fact]
theorem R_46_nilpotents_eq :
    nilpotents (R_46) = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := ZMod 2 × R_69) (M := TriBimod (ZMod 2) R_69 R_46N)

/-- **Idempotents** of the triangular ring: `[[0,0],[0,0]]`, `[[1,0],[0,1]]` (with vanishing
off-diagonal entry), and the matrices `[[1,n],[0,0]]`, `[[0,n],[0,1]]` with arbitrary `n`. -/
theorem R_46_mem_idempotents_iff (x : R_46) :
    x ∈ idempotents (R_46) ↔
      ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 0 ∧ (TrivSqZeroExt.snd x).val = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 1 ∧ (TrivSqZeroExt.snd x).val = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 1) := by
  exact Triangular.isIdempotentElem_iff_of_trivial_idempotents (A := ZMod 2) (B := R_69) (N := R_46N)
    (fun _ => isIdempotentElem_iff_of_noZeroDivisors.mp) (fun _ => isIdempotentElem_iff_of_noZeroDivisors.mp) x

/-- `idempotents (R_46)` as a set (`R_46_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_46_idempotents_eq :
    (idempotents (R_46) : Set R_46) =
      {x : R_46 |
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 0 ∧ (TrivSqZeroExt.snd x).val = 0)
        ∨ ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 1 ∧ (TrivSqZeroExt.snd x).val =
        0) ∨ ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 1)} :=
  Set.ext fun y => R_46_mem_idempotents_iff (x := y)

@[dart_ring_fact]
theorem R_46_units_eq :
    units R_46 = {x | (TrivSqZeroExt.fst x).1 ≠ 0 ∧ (TrivSqZeroExt.fst x).2 ∈ units R_69} := by
  ext x
  exact (TrivSqZeroExt.isUnit_iff_isUnit_fst (x := x)).trans
    (Prod.isUnit_iff.trans (and_congr isUnit_iff_ne_zero Iff.rfl))

/-- **The prime radical** (`SUBSET_000011`): the elements with vanishing diagonal, since the
diagonal is reduced and the off-diagonal part is a nilpotent ideal. -/
theorem R_46_mem_primeRadical_iff (x : R_46) :
    x ∈ primeRadical R_46 ↔ TrivSqZeroExt.fst x = 0 := by
  exact TrivSqZeroExt.mem_primeRadical_iff_of_isReduced (R := ZMod 2 × R_69) (M := TriBimod (ZMod 2) R_69 R_46N) (x := x)

/-- `primeRadical R_46` as a set (`R_46_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_46_primeRadical_eq :
    (primeRadical R_46 : Set R_46) = {x : R_46 | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_46_mem_primeRadical_iff (x := y)

/-- The residue map `ℤ_(2) → F₂` kills exactly the non-units. -/
theorem R_46residue_eq_zero_iff (b : R_69) : R_46residue b = 0 ↔ ¬ IsUnit b := by
  have hsurj : Function.Surjective R_46residue := fun c => by
    have key : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases key c with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨1, map_one _⟩
  have hmax : (RingHom.ker R_46residue).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj
  have heq : RingHom.ker R_46residue = IsLocalRing.maximalIdeal R_69 :=
    IsLocalRing.eq_maximalIdeal hmax
  rw [← RingHom.mem_ker, heq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

/-- **Zero divisors** of `[[F₂, F₂], [0, ℤ_(2)]]`: exactly the non-units. -/
@[dart_ring_fact]
theorem R_46_zeroDivisors_eq : zeroDivisors R_46 = (units R_46)ᶜ := by
  ext x
  change x ∈ zeroDivisors (Triangular (ZMod 2) R_69 R_46N) ↔
    ¬ IsUnit (x : Triangular (ZMod 2) R_69 R_46N)
  rw [Triangular.mem_zeroDivisors_iff,
    show ¬ IsUnit x ↔ ¬ (IsUnit x.fst.1 ∧ IsUnit x.fst.2) from
      not_congr (Triangular.isUnit_iff_diag (A := ZMod 2) (B := R_69) (N := R_46N)), not_and_or]
  have key : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hN : ∀ c : ZMod 2, (∃ n : R_46N, n ≠ 0 ∧ c * R_46N.val n = 0) ↔ c = 0 := fun c => by
    constructor
    · rintro ⟨n, hn, h⟩
      have hn1 : R_46N.val n = 1 := (key _).resolve_left hn
      rwa [hn1, mul_one] at h
    · rintro rfl
      exact ⟨R_46N.of 1, fun h => absurd (congrArg R_46N.val h) (by decide), zero_mul _⟩
  refine or_congr ?_ ?_
  · exact (hN x.fst.1).trans (by rw [isUnit_iff_ne_zero, not_not])
  · exact (hN (R_46residue x.fst.2)).trans (R_46residue_eq_zero_iff _)

/-- **`SUB_8` (left socle) for `RING_000046`**: the top row `[[F₂, F₂], [0, 0]]`.  The top row is
a sum of minimal left ideals (`F₂` is a field), and `[[0, 0], [0, 2]] ∈ J(R)` kills the socle,
which forces the `ℤ_(2)`-entry of a socle element to vanish. -/
theorem R_46_mem_socle_iff (x : R_46) : x ∈ Ring.socle R_46 ↔ x.fst.2 = 0 := by
  constructor
  · intro hx
    obtain ⟨a, b, n, rfl⟩ := R_46_exists_mk x
    have hJ : R_46.mk 0 2 0 ∈ Ring.jacobson R_46 := by
      rw [R_46_jacobson_eq, RingHom.mem_ker, R_46top_mk, map_ofNat]
      rfl
    have h := jacobson_mul_socle_eq_zero hJ hx
    rw [R_46.mk_mul_mk, ← DartLean.R_46.mk_zero, R_46.mk_eq_mk_iff] at h
    have hb : b = 0 := (mul_eq_zero.mp h.2.1).resolve_left R_69_two_ne_zero
    rw [R_46.mk, Triangular.fst_mk, hb]
  · intro hx
    have := Triangular.mk_zero_mem_socle (A := ZMod 2) (B := R_69) (N := R_46N) x.fst.1 x.snd.val
    rwa [← hx, Triangular.mk_fst_snd] at this

/-- `Ring.socle R_46` as a set (`R_46_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_46_socle_eq :
    (Ring.socle R_46 : Set R_46) = {x : R_46 | x.fst.2 = 0} :=
  Set.ext fun y => R_46_mem_socle_iff (x := y)

/-- **`SUB_5` (right singular ideal) for `RING_000046`**: the off-diagonal `[[0, F₂], [0, 0]]`.
If `r(x)` is essential it meets the minimal right ideal `[[0, F₂], [0, 0]]` (killing the
`F₂`-entry of `x`) and the right ideal `[[0, 0], [0, ℤ_(2)]]` (killing the `ℤ_(2)`-entry, `ℤ_(2)`
being a domain).  Conversely `r([[0, n], [0, 0]])` contains every element with `ℤ_(2)`-entry in
`2ℤ_(2)`, and every `y` has such a nonzero right multiple (`y` or `y · [[0, 0], [0, 2]]`). -/
@[dart_ring_fact]
theorem R_46_singularIdeal_op_eq :
    (singularIdeal R_46ᵐᵒᵖ : Set R_46ᵐᵒᵖ) = {X | X.unop.fst = 0} := by
  ext X
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective X
  obtain ⟨a, b, n, rfl⟩ := R_46_exists_mk x
  simp only [SetLike.mem_coe, mem_singularIdeal, Set.mem_ofPred_eq, MulOpposite.unop_op,
    R_46_fst_mk]
  have hann : ∀ y : R_46, MulOpposite.op y ∈ leftAnnihilator {MulOpposite.op (R_46.mk a b n)} ↔
      R_46.mk a b n * y = 0 := fun y => by
    rw [mem_leftAnnihilator_singleton, ← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff]
  constructor
  · intro hx
    -- the `F₂`-entry
    have hK1 : (Ideal.span {MulOpposite.op (R_46.mk 0 0 1)} : Ideal R_46ᵐᵒᵖ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot, MulOpposite.op_eq_zero_iff, ← DartLean.R_46.mk_zero,
        R_46.mk_eq_mk_iff]
      exact fun h => one_ne_zero h.2.2
    obtain ⟨Y, ⟨hYl, hYK⟩, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx _ hK1)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hYK
    obtain ⟨c, d, m, hr⟩ := R_46_exists_mk r.unop
    have hY : r • MulOpposite.op (R_46.mk 0 0 1) = MulOpposite.op (R_46.mk 0 0 (R_46residue d)) := by
      rw [smul_eq_mul, ← MulOpposite.op_unop r, ← MulOpposite.op_mul, hr, R_46.mk_mul_mk]
      simp
    rw [hY] at hY0 hYl
    rw [SetLike.mem_coe, hann, R_46.mk_mul_mk, ← DartLean.R_46.mk_zero, R_46.mk_eq_mk_iff] at hYl
    have hd : R_46residue d ≠ 0 := fun h => hY0 (by rw [h, DartLean.R_46.mk_zero, MulOpposite.op_zero])
    have ha : a = 0 := by
      have := hYl.2.2
      simp only [map_zero, mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hd
    -- the `ℤ_(2)`-entry
    have hK2 : (Ideal.span {MulOpposite.op (R_46.mk 0 1 0)} : Ideal R_46ᵐᵒᵖ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot, MulOpposite.op_eq_zero_iff, ← DartLean.R_46.mk_zero,
        R_46.mk_eq_mk_iff]
      exact fun h => one_ne_zero h.2.1
    obtain ⟨Y', ⟨hYl', hYK'⟩, hY0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx _ hK2)
    obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.mp hYK'
    obtain ⟨c', d', m', hr'⟩ := R_46_exists_mk r'.unop
    have hY' : r' • MulOpposite.op (R_46.mk 0 1 0) = MulOpposite.op (R_46.mk 0 d' 0) := by
      rw [smul_eq_mul, ← MulOpposite.op_unop r', ← MulOpposite.op_mul, hr', R_46.mk_mul_mk]
      simp
    rw [hY'] at hY0' hYl'
    rw [SetLike.mem_coe, hann, R_46.mk_mul_mk, ← DartLean.R_46.mk_zero, R_46.mk_eq_mk_iff] at hYl'
    have hd' : d' ≠ 0 := fun h => hY0' (by rw [h, DartLean.R_46.mk_zero, MulOpposite.op_zero])
    have hb : b = 0 := (mul_eq_zero.mp hYl'.2.1).resolve_right hd'
    rw [ha, hb]
    rfl
  · intro hx
    have ha : a = 0 := congrArg Prod.fst hx
    have hb : b = 0 := congrArg Prod.snd hx
    subst ha hb
    refine isEssential_of_forall_exists_smul fun Z hZ => ?_
    obtain ⟨z, rfl⟩ := MulOpposite.op_surjective Z
    obtain ⟨c, d, m, rfl⟩ := R_46_exists_mk z
    by_cases hd : R_46residue d = 0
    · refine ⟨1, by rwa [one_smul], ?_⟩
      rw [one_smul, hann, R_46.mk_mul_mk, hd]
      simp [DartLean.R_46.mk_zero]
    · have hd0 : d ≠ 0 := fun h => hd (by rw [h, map_zero])
      have hprod : R_46.mk c d m * R_46.mk 0 2 0 = R_46.mk 0 (d * 2) 0 := by
        rw [R_46.mk_mul_mk, DartLean.R_46.Op.residue_two]
        simp
      refine ⟨MulOpposite.op (R_46.mk 0 2 0), ?_, ?_⟩
      · rw [smul_eq_mul, ← MulOpposite.op_mul, hprod, Ne, MulOpposite.op_eq_zero_iff,
          ← DartLean.R_46.mk_zero, R_46.mk_eq_mk_iff]
        exact fun h => mul_ne_zero hd0 R_69_two_ne_zero h.2.1
      · rw [smul_eq_mul, ← MulOpposite.op_mul, hprod, hann, R_46.mk_mul_mk, map_mul,
          DartLean.R_46.Op.residue_two]
        simp [DartLean.R_46.mk_zero]

/-- The right socle of `R_46` (`R_46.Op.socle_eq_N`). -/
@[dart_ring_fact]
theorem R_46_socle_op_eq : Ring.socle R_46ᵐᵒᵖ = R_46.Op.N := R_46.Op.socle_eq_N

end DartLean
