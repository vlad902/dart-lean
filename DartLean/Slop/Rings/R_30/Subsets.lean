module

public import DartLean.Slop.Rings.R_30.Def
public import DartLean.Slop.Rings.R_30.Socle
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Triangular.TriangularIdempotents
public import DartLean.Slop.Triangular.TriangularZeroDivisors
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.RingTheorems.T_100448
public import DartLean.Slop.Rings.R_30.P_21

@[expose] public section

namespace DartLean

/-- The same subset as an equality of sets. -/
@[dart_ring_fact]
theorem R_30_jacobson_eq :
    (Ring.jacobson R_30 : Set R_30) = {x | ∃ q : ZMod 2, x = R_30.mk 0 0 q} :=
  Set.ext fun _ => R_30_mem_jacobson_iff_mk

/-- The prime radical of `R_30`: its Jacobson radical, which is nilpotent (`T_100448`). -/
@[dart_ring_fact]
theorem R_30_primeRadical_eq :
    (primeRadical R_30 : Set R_30) = {x | ∃ q : ZMod 2, x = R_30.mk 0 0 q} :=
  (T_100448 P_21_R_30).symm.trans R_30_jacobson_eq

/-- **DART's `SUBSET_000008` for `RING_000030`**: the left socle is `[[0, ℤ/(2)], [0, 0]]`, which
for this ring is exactly the Jacobson radical. -/
@[dart_ring_fact]
theorem R_30_socle_eq : Ring.socle R_30 = Ring.jacobson R_30 := by
  refine le_antisymm ?_ (TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr R_30_isAtom_jacobson))
  rw [socle_eq_sSup_atoms]
  exact sSup_le fun I hI => R_30_atom_le_jacobson hI

/-- The left socle, spelled out as a set of matrices. -/
theorem R_30_socle_set_eq :
    (Ring.socle R_30 : Set R_30) = {x | ∃ q : ZMod 2, x = R_30.mk 0 0 q} := by
  rw [R_30_socle_eq]
  exact R_30_jacobson_eq

/-- **DART's `SUBSET_000007` for `RING_000030`**: the right socle is `[[0, ℤ/(2)], [0, ℤ/(2)]]`,
i.e. the set of matrices whose `ℤ`-entry vanishes. -/
@[dart_ring_fact]
theorem R_30_socle_op_eq :
    (Ring.socle R_30ᵐᵒᵖ : Set R_30ᵐᵒᵖ) = {X | X.unop.fst.1 = 0} := by
  have hxOff : Ideal.span ({R_30.xOff} : Set R_30ᵐᵒᵖ) ≤ Ring.socle R_30ᵐᵒᵖ :=
    TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr R_30.isAtom_span_xOff)
  have hxDiag : Ideal.span ({R_30.xDiag} : Set R_30ᵐᵒᵖ) ≤ Ring.socle R_30ᵐᵒᵖ :=
    TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr R_30.isAtom_span_xDiag)
  have hle : Ring.socle R_30ᵐᵒᵖ ≤ R_30.rightK := by
    rw [socle_eq_sSup_atoms]
    exact sSup_le fun I hI => R_30_atom_op_le_rightK hI
  ext X
  rw [SetLike.mem_coe]
  change X ∈ Ring.socle R_30ᵐᵒᵖ ↔ X.unop.fst.1 = 0
  constructor
  · intro hX
    exact R_30.mem_rightK.mp (hle hX)
  · intro hX
    have hXeq : R_30.mk 0 X.unop.fst.2 X.unop.entry = X.unop := by
      have h := R_30.mk_fst_entry X.unop
      rwa [hX] at h
    have hsplit : X = MulOpposite.op (R_30.mk 0 X.unop.fst.2 0)
        + MulOpposite.op (R_30.mk 0 0 X.unop.entry) := by
      rw [← MulOpposite.op_add, R_30.mk_add_mk, add_zero, add_zero, zero_add, hXeq,
        MulOpposite.op_unop]
    rw [hsplit]
    exact Submodule.add_mem _ (hxDiag (R_30.mem_span_xDiag.mpr ⟨_, rfl⟩))
      (hxOff (R_30.mem_span_xOff.mpr ⟨_, rfl⟩))

/-- **Nilpotents** of the triangular ring: the matrices with vanishing diagonal (strictly upper
triangular), since the diagonal is reduced. -/
@[dart_ring_fact]
theorem R_30_nilpotents_eq :
    nilpotents (R_30) = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := ℤ × ZMod 2) (M := TriBimod ℤ (ZMod 2) R_30N)

/-- **Idempotents** of the triangular ring: `[[0,0],[0,0]]`, `[[1,0],[0,1]]` (with vanishing
off-diagonal entry), and the matrices `[[1,n],[0,0]]`, `[[0,n],[0,1]]` with arbitrary `n`. -/
theorem R_30_mem_idempotents_iff (x : R_30) :
    x ∈ idempotents R_30 ↔
      ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 0 ∧ (TrivSqZeroExt.snd x).val = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 1 ∧ (TrivSqZeroExt.snd x).val = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 1) :=
  Triangular.isIdempotentElem_iff_of_trivial_idempotents (A := ℤ) (B := ZMod 2) (N := R_30N)
    (fun _ => isIdempotentElem_iff_of_noZeroDivisors.mp) (fun _ => isIdempotentElem_iff_of_noZeroDivisors.mp) x

/-- `idempotents R_30` as a set (`R_30_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_30_idempotents_eq :
    (idempotents R_30 : Set R_30) =
      {x : R_30 |
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 0 ∧ (TrivSqZeroExt.snd x).val = 0)
        ∨ ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 1 ∧ (TrivSqZeroExt.snd x).val =
        0) ∨ ((TrivSqZeroExt.fst x).1 = 1 ∧ (TrivSqZeroExt.fst x).2 = 0) ∨
        ((TrivSqZeroExt.fst x).1 = 0 ∧ (TrivSqZeroExt.fst x).2 = 1)} :=
  Set.ext fun y => R_30_mem_idempotents_iff (x := y)

@[dart_ring_fact]
theorem R_30_units_eq : units R_30 = {x | ((TrivSqZeroExt.fst x).1 = 1 ∨ (TrivSqZeroExt.fst x).1 = -1) ∧ (TrivSqZeroExt.fst x).2 ≠ 0} := by
  ext x
  exact (TrivSqZeroExt.isUnit_iff_isUnit_fst (x := x)).trans
    (Prod.isUnit_iff.trans (and_congr Int.isUnit_iff isUnit_iff_ne_zero))

@[dart_ring_fact]
theorem R_30_zeroDivisors_eq :
    zeroDivisors R_30 = {x | (TrivSqZeroExt.fst x).1 % 2 = 0 ∨ (TrivSqZeroExt.fst x).2 = 0} := by
  ext x
  refine (Triangular.mem_zeroDivisors_iff (A := ℤ) (B := ZMod 2) (N := R_30N) x).trans ?_
  have key : ∀ a : ℤ, (a • (1 : ZMod 2) = 0 ↔ a % 2 = 0) := by
    intro a
    rw [zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
    norm_num
  constructor
  · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
    · left
      have h0 : (x.fst.1 : ℤ) • R_30N.val n = 0 := h
      have hn' : R_30N.val n ≠ 0 := hn
      have : R_30N.val n = 1 := by
        revert hn'; generalize R_30N.val n = q; revert q; decide
      rw [this] at h0
      exact (key _).mp h0
    · right
      have h0 : R_30N.val n * x.fst.2 = 0 := h
      have hn' : R_30N.val n ≠ 0 := hn
      exact (mul_eq_zero.mp h0).resolve_left hn'
  · rintro (h | h)
    · left
      refine ⟨R_30N.of 1, fun h' => one_ne_zero (R_30N.of_eq_zero_iff.mp h'), ?_⟩
      exact (key _).mpr h
    · right
      refine ⟨R_30N.of 1, fun h' => one_ne_zero (R_30N.of_eq_zero_iff.mp h'), ?_⟩
      change (1 : ZMod 2) * x.fst.2 = 0
      rw [h]; simp

/-- **`SUB_6` (left singular ideal) for `RING_000030`**: `[[0, ℤ/(2)], [0, 0]]`, the Jacobson
radical.  If `l(x)` is essential it contains the minimal left ideal `J`, so `E₁₂ x = 0` kills the
`ℤ/(2)`-diagonal entry of `x`, and it meets `R E₁₁ = [[ℤ, 0], [0, 0]]`, which kills the `ℤ`-entry.
Conversely `l([[0, n], [0, 0]])` contains `y` or `2y` for every `y`, so it is essential. -/
@[dart_ring_fact]
theorem R_30_singularIdeal_eq : (singularIdeal R_30 : Set R_30) = {x | x.fst = 0} := by
  ext x
  obtain ⟨a, b, n, rfl⟩ := R_30.exists_mk x
  simp only [SetLike.mem_coe, mem_singularIdeal, Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hJ : Ring.jacobson R_30 ≤ leftAnnihilator {R_30.mk a b n} := by
      have h := hx _ R_30_isAtom_jacobson.1
      rw [inf_comm] at h
      rcases R_30_isAtom_jacobson.le_iff.mp (inf_le_left :
          Ring.jacobson R_30 ⊓ leftAnnihilator {R_30.mk a b n} ≤ _) with h' | h'
      · exact absurd h' h
      · exact h' ▸ inf_le_right
    have hb : b = 0 := by
      have h := mem_leftAnnihilator_singleton.mp
        (hJ (R_30_mem_jacobson_iff.mpr (show (R_30.mk 0 0 1).fst = 0 from rfl)))
      rw [R_30.mk_mul_mk, ← R_30.mk_zero] at h
      have := (R_30.mk_eq_mk_iff.mp h).2.2
      simpa using this
    subst hb
    have hK : Ideal.span {R_30.mk 1 0 0} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot, ← R_30.mk_zero]
      intro h
      exact one_ne_zero (R_30.mk_eq_mk_iff.mp h).1
    obtain ⟨y, ⟨hyl, hyK⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx _ hK)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hyK
    obtain ⟨c, d, m, rfl⟩ := R_30.exists_mk r
    rw [smul_eq_mul, R_30.mk_mul_mk] at hy0 hyl
    simp only [mul_one, mul_zero, add_zero] at hy0 hyl
    rw [SetLike.mem_coe, mem_leftAnnihilator_singleton, R_30.mk_mul_mk, ← R_30.mk_zero] at hyl
    have hc : c ≠ 0 := by
      rintro rfl
      exact hy0 (by simp)
    have ha := (R_30.mk_eq_mk_iff.mp hyl).1
    have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_left hc
    subst ha0
    rw [R_30.fst_mk]
    rfl
  · intro hx
    have ha : a = 0 := by simpa [R_30.fst_mk] using congrArg Prod.fst hx
    have hb : b = 0 := by simpa [R_30.fst_mk] using congrArg Prod.snd hx
    subst ha hb
    intro K hK hbot
    obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨c, d, m, rfl⟩ := R_30.exists_mk y
    by_cases hc : c = 0
    · subst hc
      have hmem : R_30.mk 0 d m ∈ leftAnnihilator {R_30.mk 0 0 n} ⊓ K := by
        refine ⟨mem_leftAnnihilator_singleton.mpr ?_, hyK⟩
        rw [R_30.mk_mul_mk, ← R_30.mk_zero]
        simp
      rw [hbot] at hmem
      exact hy0 ((Submodule.mem_bot _).mp hmem)
    · have h2 : R_30.mk 2 0 0 * R_30.mk c d m = R_30.mk (2 * c) 0 0 := by
        rw [R_30.mk_mul_mk]
        refine R_30.mk_eq_mk_iff.mpr ⟨rfl, by simp, ?_⟩
        rw [show ((2 : ℤ) : ZMod 2) = 0 from rfl]
        simp
      have hmem : R_30.mk (2 * c) 0 0 ∈ leftAnnihilator {R_30.mk 0 0 n} ⊓ K := by
        refine ⟨mem_leftAnnihilator_singleton.mpr ?_, h2 ▸ Ideal.mul_mem_left K _ hyK⟩
        rw [R_30.mk_mul_mk, ← R_30.mk_zero]
        simp [show (((2 * c : ℤ)) : ZMod 2) = 0 by push_cast; rw [show (2 : ZMod 2) = 0 from rfl,
          zero_mul]]
      rw [hbot, Submodule.mem_bot, ← R_30.mk_zero] at hmem
      have := (R_30.mk_eq_mk_iff.mp hmem).1
      omega

end DartLean
