module

public import DartLean.Slop.Rings.R_78.Def
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_78.Properties
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Triangular.TriangularJacobson
public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.Rings.R_57.Subsets

@[expose] public section

namespace DartLean

variable {prm : R_78.Param}

/-- **DART's recorded left singular ideal** `Z(_R R) = [[0, S], [0, 0]]` — the strictly upper
triangular matrices, i.e. the elements with zero diagonal (`SUBSET_000006`, and the ring's
`notes` field: *"Left singular ideal is the subset of strictly upper triangular matrices"*).

`⊇`: for `z = [[0, n], [0, 0]]` one has `[[a, n'], [0, b]] · z = [[0, a·n], [0, 0]]`, so
`l(z) ⊇ [[M, S], [0, D]]`, and that left ideal is essential **because `M` is essential in `Q_Q`**
(`M_78_isEssential_elementwise`): a nonzero `t = [[a', n'], [0, b']]` with `a' = 0` already
annihilates `z`, and one with `a' ≠ 0` is moved by `[[c, 0], [0, 0]]`, where `0 ≠ ca' ∈ M`.

`⊆`: an element with nonzero diagonal is not left singular.  If `b ≠ 0` then `l(z)` misses the
nonzero left ideal `R·[[0, 0], [0, 1]] = [[0, S], [0, D]]`, since `D = Q/M` is a *field*.  If
`a ≠ 0` then `l(z)` misses `R·[[a, 0], [0, 0]]`, since `Q` is **Boolean** (`Q_78_sq`), so `a` is
itself the idempotent one would otherwise have to extract from von Neumann regularity. -/
@[dart_ring_fact]
theorem R_78_singularIdeal_eq (prm : R_78.Param) :
    (singularIdeal (R_78 prm) : Set (R_78 prm)) = {x : (R_78 prm) | x.fst = 0} := by
  have hmax : (I_39 prm).IsMaximal := I_39_isMaximal
  have hdom : IsDomain (A_39 prm) := Ideal.Quotient.isDomain (I_39 prm)
  have mk_eq_zero_iff : ∀ {a : Q_78} {b : (D_78 prm)} {n : (R_78N prm)},
      (Triangular.mk a b n : Triangular Q_78 (D_78 prm) (R_78N prm)) = 0 ↔ a = 0 ∧ b = 0 ∧ n = 0 := by
    intro a b n
    exact ⟨fun h => Triangular.mk_eq_mk_iff.mp (h.trans Triangular.mk_zero_zero_zero.symm),
      fun h => by rw [h.1, h.2.1, h.2.2]; exact Triangular.mk_zero_zero_zero⟩
  -- Everything is proved at `Triangular Q_78 D_78 R_78N`, where the `Ring` instance is the
  -- generic `TrivSqZeroExt.ring`, and transferred to `R_78` at the very end.
  have key : ∀ x : Triangular Q_78 (D_78 prm) (R_78N prm),
      IsEssential (leftAnnihilator {x}) ↔ x.fst = 0 := by
    intro x
    obtain ⟨a, b, n, rfl⟩ : ∃ a b n, x = Triangular.mk a b n :=
      ⟨_, _, _, (Triangular.mk_fst_snd x).symm⟩
    rw [Triangular.fst_mk, Prod.mk_eq_zero]
    constructor
    · intro hess
      refine ⟨?_, ?_⟩
      · by_contra ha
        refine not_isEssential_of_span_singleton (u := Triangular.mk a 0 0)
          (fun h => ha (mk_eq_zero_iff.mp h).1) (fun s hs => ?_) hess
        obtain ⟨a', b', n', rfl⟩ : ∃ a' b' n', s = Triangular.mk a' b' n' :=
          ⟨_, _, _, (Triangular.mk_fst_snd s).symm⟩
        have hsu : (Triangular.mk a' b' n' : Triangular Q_78 (D_78 prm) (R_78N prm)) * Triangular.mk a 0 0
            = Triangular.mk (a' * a) 0 0 := by
          rw [Triangular.mk_mul_mk]; simp
        rw [hsu] at hs ⊢
        rw [mem_leftAnnihilator_singleton, Triangular.mk_mul_mk] at hs
        have h1 : a' * a * a = 0 := (mk_eq_zero_iff.mp hs).1
        have h2 : a' * a = 0 := by
          calc a' * a = a' * (a * a) := by rw [Q_78_sq a]
            _ = a' * a * a := (mul_assoc _ _ _).symm
            _ = 0 := h1
        rw [h2]; exact Triangular.mk_zero_zero_zero
      · by_contra hb
        refine not_isEssential_of_span_singleton (u := Triangular.mk 0 1 0)
          (fun h => one_ne_zero (mk_eq_zero_iff.mp h).2.1) (fun s hs => ?_) hess
        obtain ⟨a', b', n', rfl⟩ : ∃ a' b' n', s = Triangular.mk a' b' n' :=
          ⟨_, _, _, (Triangular.mk_fst_snd s).symm⟩
        have hsu : (Triangular.mk a' b' n' : Triangular Q_78 (D_78 prm) (R_78N prm)) * Triangular.mk 0 1 0
            = Triangular.mk 0 b' n' := by
          rw [Triangular.mk_mul_mk]; simp
        rw [hsu] at hs ⊢
        rw [mem_leftAnnihilator_singleton, Triangular.mk_mul_mk] at hs
        obtain ⟨-, hbb, hnn⟩ := mk_eq_zero_iff.mp hs
        have hb' : b' = 0 := by
          rcases mul_eq_zero.mp hbb with h | h
          · exact h
          · exact absurd h hb
        have hn' : n' = 0 := by
          have hz : ((MulOpposite.op b) • n' : (R_78N prm)) = 0 := by simpa using hnn
          have hval : b * n'.val = 0 := by rw [← R_78N_val_op_smul, hz]; rfl
          rcases mul_eq_zero.mp hval with h | h
          · exact absurd h hb
          · exact R_78N_eq_zero_of_val h
        rw [hb', hn']; exact Triangular.mk_zero_zero_zero
    · rintro ⟨rfl, rfl⟩
      refine isEssential_of_forall_exists_mul fun t ht => ?_
      obtain ⟨a', b', n', rfl⟩ : ∃ a' b' n', t = Triangular.mk a' b' n' :=
        ⟨_, _, _, (Triangular.mk_fst_snd t).symm⟩
      rcases eq_or_ne a' 0 with rfl | ha'
      · refine ⟨1, by simpa using ht, ?_⟩
        rw [mem_leftAnnihilator_singleton, one_mul, Triangular.mk_mul_mk, mk_eq_zero_iff]
        refine ⟨by simp, by simp, by simp⟩
      · obtain ⟨c, hc0, hcI⟩ := M_78_isEssential_elementwise a' ha'
        have hmem : c * a' ∈ (I_39 prm) := by rw [mul_comm]; exact hcI
        refine ⟨Triangular.mk c 0 0, ?_, ?_⟩
        · rw [Triangular.mk_mul_mk]
          intro h
          exact hc0 (by rw [mul_comm]; exact (mk_eq_zero_iff.mp h).1)
        · rw [mem_leftAnnihilator_singleton, Triangular.mk_mul_mk, Triangular.mk_mul_mk,
            mk_eq_zero_iff]
          refine ⟨by simp, by simp, ?_⟩
          simp [R_78N_smul_eq_zero_of_mem hmem n]
  ext x
  rw [SetLike.mem_coe, mem_singularIdeal, Set.mem_ofPred_eq]
  exact key x

/-- `J(R_78) = [[0, S], [0, 0]]`: an element lies in the Jacobson radical iff its diagonal
`(a, b)` is zero (both corners `Q_78`, `D_78` are Boolean, hence semiprimitive). -/
theorem R_78_mem_jacobson_iff (x : (R_78 prm)) : x ∈ Ring.jacobson (R_78 prm) ↔ x.fst = 0 := by
  refine (TrivSqZeroExt.mem_jacobson_iff (R := Q_78 × (D_78 prm))).trans ?_
  rw [R_78_jacobson_diag_eq_bot, Ideal.mem_bot]

/-- `Ring.jacobson (R_78 prm)` as a set (`R_78_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_78_jacobson_eq :
    (Ring.jacobson (R_78 prm) : Set ((R_78 prm))) = {x : (R_78 prm) | x.fst = 0} :=
  Set.ext fun y => R_78_mem_jacobson_iff (x := y)

/-- **Nilpotents** of the triangular ring: the matrices with vanishing diagonal (strictly upper
triangular), since the diagonal is reduced. -/
@[dart_ring_fact]
theorem R_78_nilpotents_eq (prm : R_78.Param) :
    nilpotents ((R_78 prm)) = {x | TrivSqZeroExt.fst x = 0} := by
  have : (I_39 prm).IsMaximal := I_39_isMaximal
  have : IsDomain (A_39 prm) := Ideal.Quotient.isDomain (I_39 prm)
  exact nilpotents_trivSqZeroExt_of_isReduced (R := Q_78 × (D_78 prm)) (M := TriBimod Q_78 (D_78 prm) (R_78N prm))

/-- **The prime radical** (`SUBSET_000011`): the elements with vanishing diagonal, since the
diagonal is reduced and the off-diagonal part is a nilpotent ideal. -/
theorem R_78_mem_primeRadical_iff (x : (R_78 prm)) :
    x ∈ primeRadical (R_78 prm) ↔ TrivSqZeroExt.fst x = 0 := by
  have : (I_39 prm).IsMaximal := I_39_isMaximal
  have : IsDomain (A_39 prm) := Ideal.Quotient.isDomain (I_39 prm)
  exact TrivSqZeroExt.mem_primeRadical_iff_of_isReduced (R := Q_78 × (D_78 prm)) (M := TriBimod Q_78 (D_78 prm) (R_78N prm)) (x := x)

/-- `primeRadical (R_78 prm)` as a set (`R_78_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_78_primeRadical_eq :
    (primeRadical (R_78 prm) : Set ((R_78 prm))) = {x : (R_78 prm) | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_78_mem_primeRadical_iff (x := y)

/-- The units of Page's ring are the matrices with diagonal `1` (both diagonal corners
`Q = ∏ F₂` and `D ≅ Q/M ≅ F₂` are Boolean). -/
theorem R_78_mem_units_iff (x : (R_78 prm)) : x ∈ units (R_78 prm) ↔ x.fst = 1 := by
  have hS : ∀ s : S_39, s * s = s := fun s => funext fun i => by
    have key : ∀ a : ZMod 2, a * a = a := by decide
    exact key (s i)
  have hA : ∀ a : (A_39 prm), a * a = a := fun a => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul, hS]
  have uS : ∀ s : S_39, IsUnit s ↔ s = 1 := fun s => Set.ext_iff.mp (units_eq_of_boolean hS) s
  have uA : ∀ a : (A_39 prm), IsUnit a ↔ a = 1 := fun a => Set.ext_iff.mp (units_eq_of_boolean hA) a
  refine (Triangular.isUnit_iff_diag (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm)) (x := x)).trans ?_
  rw [Prod.ext_iff]
  exact and_congr (uS _) (uA _)

/-- `units (R_78 prm)` as a set (`R_78_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_78_units_eq :
    (units (R_78 prm) : Set ((R_78 prm))) = {x : (R_78 prm) | x.fst = 1} :=
  Set.ext fun y => R_78_mem_units_iff (x := y)

/-- **Zero divisors**: both diagonal corners are Boolean, so the zero divisors are exactly the
non-units, i.e. the matrices whose diagonal is not `1`. -/
theorem R_78_mem_zeroDivisors_iff (x : (R_78 prm)) : x ∈ zeroDivisors (R_78 prm) ↔ x.fst ≠ 1 := by
  have hS : ∀ s : S_39, s * s = s := fun s => funext fun i => by
    have key : ∀ a : ZMod 2, a * a = a := by decide
    exact key (s i)
  have hA : ∀ a : (A_39 prm), a * a = a := fun a => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul, hS]
  have h := triangular_zeroDivisors_eq_compl_units_of_boolean (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm))
    hS hA
  change x ∈ zeroDivisors (Triangular Q_78 (D_78 prm) (R_78N prm)) ↔ _
  rw [h, Set.mem_compl_iff]
  exact not_congr (R_78_mem_units_iff x)

/-- `zeroDivisors (R_78 prm)` as a set (`R_78_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_78_zeroDivisors_eq :
    (zeroDivisors (R_78 prm) : Set ((R_78 prm))) = {x : (R_78 prm) | x.fst ≠ 1} :=
  Set.ext fun y => R_78_mem_zeroDivisors_iff (x := y)

/-- **Idempotents**: both diagonal corners are Boolean, so `[[a, n], [0, b]]` is idempotent iff
`n = a • n + n • b`. -/
theorem R_78_mem_idempotents_iff (x : (R_78 prm)) :
    x ∈ idempotents (R_78 prm) ↔
      x.snd.val = x.fst.1 • x.snd.val + (MulOpposite.op x.fst.2 : (D_78 prm)ᵐᵒᵖ) • x.snd.val := by
  have hS : ∀ s : S_39, s * s = s := fun s => funext fun i => by
    have key : ∀ a : ZMod 2, a * a = a := by decide
    exact key (s i)
  have hA : ∀ a : (A_39 prm), a * a = a := fun a => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul, hS]
  exact triangular_isIdempotentElem_iff_of_boolean (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm))
    hS hA x

/-- `idempotents (R_78 prm)` as a set (`R_78_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_78_idempotents_eq :
    (idempotents (R_78 prm) : Set ((R_78 prm))) =
      {x : (R_78 prm) | x.snd.val = x.fst.1 • x.snd.val + (MulOpposite.op x.fst.2 : (D_78 prm)ᵐᵒᵖ) •
        x.snd.val} :=
  Set.ext fun y => R_78_mem_idempotents_iff (x := y)

/-! ### The socles of `R_78 = [[Q, S], [0, D]]`

`Q = ∏F₂` has socle `⊕F₂` (`R_57_socle_eq`), contained in `M = I_39` because a nonprincipal
ultrafilter contains every cofinite set; `S = D = Q/M ≅ F₂`. -/

theorem S_39_socle_eq : Ring.socle S_39 = PiSocle.finsuppIdeal (R := fun _ : ℕ => ZMod 2) :=
  R_57_socle_eq

theorem mem_I_39_of_finite {a : S_39} (ha : {i | a i ≠ 0}.Finite) : a ∈ (I_39 prm) := by
  rw [mem_I_39]
  refine U_39_le_cofinite ?_
  rw [Filter.mem_cofinite]
  simpa [Set.compl_def] using ha

/-- A residue of the Boolean ring `Q` in the field `Q/M` is `0` or `1`. -/
theorem A_39_mk_eq_zero_or_one (q : S_39) :
    Ideal.Quotient.mk (I_39 prm) q = 0 ∨ Ideal.Quotient.mk (I_39 prm) q = 1 := by
  have := I_39_isMaximal (prm := prm)
  have hq : IsIdempotentElem (Ideal.Quotient.mk (I_39 prm) q) := by
    rw [IsIdempotentElem, ← map_mul, show q * q = q from R_57_sq q]
  exact IsIdempotentElem.iff_eq_zero_or_one.mp hq

theorem Q_78_mem_socle_iff {a : Q_78} : a ∈ Ring.socle Q_78 ↔ {i | a i ≠ 0}.Finite := by
  rw [show Ring.socle Q_78 = _ from S_39_socle_eq]
  rfl

/-- **`SUB_8` (left socle) for `RING_000078`**: `[[⊕F₂, S], [0, 0]]`.  The `Q`-entry of a socle
element lies in `soc(Q) = ⊕F₂` (`Triangular.fst_fst_mem_socle`) and the `D`-entry acts as zero on
`S`, hence vanishes; conversely `[[soc Q, 0], [0, 0]]` lies in the socle
(`Triangular.mk_mem_socle_of_mem_socle`) and `R·[[0, n], [0, 0]] = {0, [[0, n], [0, 0]]}`. -/
theorem R_78_mem_socle_iff (x : (R_78 prm)) :
    x ∈ Ring.socle (R_78 prm) ↔ {i | x.fst.1 i ≠ 0}.Finite ∧ x.fst.2 = 0 := by
  constructor
  · intro hx
    refine ⟨Q_78_mem_socle_iff.mp
      (Triangular.fst_fst_mem_socle (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm)) hx), ?_⟩
    have h := Triangular.smul_eq_zero_of_mem_socle (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm)) hx
      (R_78N.of 1)
    have h' := congrArg R_78N.val h
    rw [R_78N_val_op_smul, R_78N.val_of, mul_one] at h'
    exact h'
  · rintro ⟨ha, hb⟩
    have hoff : ∀ n : (R_78N prm), (Triangular.off n : Triangular Q_78 (D_78 prm) (R_78N prm)) ∈
        Ring.socle (Triangular Q_78 (D_78 prm) (R_78N prm)) := by
      intro n
      by_cases hn : n = 0
      · rw [hn, Triangular.off_zero]
        exact zero_mem _
      refine le_socle_of_isAtom (isAtom_span_singleton
        (fun h => hn (Triangular.off_eq_zero_iff.mp h)) fun y hy hy0 => ?_)
        (Ideal.mem_span_singleton_self _)
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [smul_eq_mul, Triangular.mul_off] at hy0 ⊢
      rcases A_39_mk_eq_zero_or_one r.fst.1 with h0 | h1
      · exact absurd (by rw [show r.fst.1 • n = 0 from R_78N_eq_zero_of_val (by
          rw [R_78N_val_smul, h0, zero_mul]), Triangular.off_zero]) hy0
      · rw [show r.fst.1 • n = n from R_78N_val_inj (by rw [R_78N_val_smul, h1, one_mul])]
        exact Ideal.mem_span_singleton_self _
    have hdiag := Triangular.mk_mem_socle_of_mem_socle (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm))
      (Q_78_mem_socle_iff.mpr ha)
    have hsplit : x = Triangular.mk x.fst.1 0 0 + Triangular.off x.snd.val := by
      conv_lhs => rw [← Triangular.mk_fst_snd x, hb]
      rw [Triangular.off, Triangular.mk_add_mk, add_zero, add_zero, zero_add]
    rw [hsplit]
    exact (Ring.socle (Triangular Q_78 (D_78 prm) (R_78N prm))).add_mem hdiag (hoff _)

/-- `Ring.socle (R_78 prm)` as a set (`R_78_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_78_socle_eq :
    (Ring.socle (R_78 prm) : Set ((R_78 prm))) =
      {x : (R_78 prm) | {i | x.fst.1 i ≠ 0}.Finite ∧ x.fst.2 = 0} :=
  Set.ext fun y => R_78_mem_socle_iff (x := y)

/-- **`SUB_7` (right socle) for `RING_000078`**: `[[⊕F₂, S], [0, D]]`.  The `Q`-entry of an element
of the right socle lies in `soc(Q)` (`Triangular.op_fst_fst_mem_socle`, `Q` commutative);
conversely the right column is a sum of minimal right ideals (`D` is a field), and so is
`[[soc Q, 0], [0, 0]]`, as `soc Q ⊆ M` annihilates `S`. -/
theorem R_78_mem_socle_op_iff (x : (R_78 prm)ᵐᵒᵖ) :
    x ∈ Ring.socle (R_78 prm)ᵐᵒᵖ ↔ {i | x.unop.fst.1 i ≠ 0}.Finite := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  rw [MulOpposite.unop_op]
  have hcomm : ∀ a : Q_78, MulOpposite.op a ∈ Ring.socle Q_78ᵐᵒᵖ ↔ a ∈ Ring.socle Q_78 :=
    fun a => mem_socle_congr (RingEquiv.toOpposite Q_78)
  constructor
  · intro hx
    exact Q_78_mem_socle_iff.mp ((hcomm _).mp
      (Triangular.op_fst_fst_mem_socle (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm)) hx))
  · intro ha
    have := I_39_isMaximal (prm := prm)
    let _ : Field (A_39 prm) := Ideal.Quotient.field (I_39 prm)
    have hdiag := Triangular.op_mk_mem_socle_of_mem_socle (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm))
      (fun a ha' m => R_78N_smul_eq_zero_of_mem
        (mem_I_39_of_finite (Q_78_mem_socle_iff.mp ((hcomm a).mp ha'))) m)
      ((hcomm _).mpr (Q_78_mem_socle_iff.mpr ha))
    have hcol := Triangular.op_mk_zero_mem_socle (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm))
      x.fst.2 x.snd.val
    have hsplit : x = Triangular.mk x.fst.1 0 0 + Triangular.mk 0 x.fst.2 x.snd.val := by
      conv_lhs => rw [← Triangular.mk_fst_snd x]
      rw [Triangular.mk_add_mk, add_zero, zero_add, zero_add]
    rw [hsplit, MulOpposite.op_add]
    exact add_mem hdiag hcol

/-- `Ring.socle (R_78 prm)ᵐᵒᵖ` as a set (`R_78_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_78_socle_op_eq :
    (Ring.socle (R_78 prm)ᵐᵒᵖ : Set ((R_78 prm)ᵐᵒᵖ)) =
      {x : (R_78 prm)ᵐᵒᵖ | {i | x.unop.fst.1 i ≠ 0}.Finite} :=
  Set.ext fun y => R_78_mem_socle_op_iff (x := y)

end DartLean
