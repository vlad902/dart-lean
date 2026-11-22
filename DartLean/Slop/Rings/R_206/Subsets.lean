module

public import DartLean.Slop.Socle.SocleZeroCells
public import DartLean.Slop.Rings.R_206.Def
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Radicals.FiniteRingData
import DartLean.Slop.Rings.R_206.P_72

@[expose] public section

namespace DartLean

/-! # `RING_000206`, the Kronecker algebra `Γ₂(ℤ)`, has zero socle on both sides

DART records `PROP_000100` `false` on **both** sides, with the reason *"The socle would have to
consist of elements of finite order."*  That is exactly the mechanism formalized by
`socle_eq_bot_of_intHom_separating`: the additive group of `Γ₂(ℤ) = ℤ ⋉ ℤ²` (as a set,
`(ℤ × ℤ) × (ℤ × ℤ)`) is separated by homomorphisms to `ℤ`, so it is torsion-free *and*
`2`-adically separated.  A minimal left ideal `I` would satisfy `I = 2·I` (because `2·I` is a
nonzero ideal inside `I`), forcing every element of `I` to be divisible by `2ⁿ` for all `n`.

The hypothesis only mentions the additive group, which `Γ₂(ℤ)ᵐᵒᵖ` shares, so the same lemma
settles the right socle. -/

namespace R_206

/-- `TrivSqZeroExt.fst` as an additive hom. -/
def fstAddHom : R_206 →+ (ℤ × ℤ) :=
  AddMonoidHom.mk' TrivSqZeroExt.fst fun a b => TrivSqZeroExt.fst_add a b

/-- `TrivSqZeroExt.snd`, followed by the identification `R_206N = ℤ × ℤ`, as an additive hom. -/
def sndAddHom : R_206 →+ (ℤ × ℤ) :=
  AddMonoidHom.mk' (fun p => R_206N.val p.snd) fun a b => TrivSqZeroExt.snd_add a b

/-- The four integer coordinates separate the points of `Γ₂(ℤ)`. -/
theorem exists_intHom_ne_zero (b : R_206) (hb : b ≠ 0) : ∃ φ : R_206 →+ ℤ, φ b ≠ 0 := by
  by_cases h1 : b.fst = 0
  · have h2 : b.snd ≠ 0 := fun h => hb (TrivSqZeroExt.ext (by rw [h1]; rfl) (by rw [h]; rfl))
    have h2' : R_206N.val b.snd ≠ 0 := h2
    by_cases h3 : (R_206N.val b.snd).1 = 0
    · refine ⟨(AddMonoidHom.snd ℤ ℤ).comp sndAddHom, ?_⟩
      intro h
      exact h2' (Prod.ext h3 h)
    · exact ⟨(AddMonoidHom.fst ℤ ℤ).comp sndAddHom, h3⟩
  · by_cases h3 : b.fst.1 = 0
    · refine ⟨(AddMonoidHom.snd ℤ ℤ).comp fstAddHom, ?_⟩
      intro h
      exact h1 (Prod.ext h3 h)
    · exact ⟨(AddMonoidHom.fst ℤ ℤ).comp fstAddHom, h3⟩

end R_206

@[dart_ring_fact]
theorem R_206_socle_eq : Ring.socle R_206 = ⊥ :=
  socle_eq_bot_of_intHom_separating R_206.exists_intHom_ne_zero

@[dart_ring_fact]
theorem R_206_socle_op_eq : Ring.socle R_206ᵐᵒᵖ = ⊥ := by
  refine socle_eq_bot_of_intHom_separating fun b hb => ?_
  obtain ⟨φ, hφ⟩ := R_206.exists_intHom_ne_zero b.unop fun h => hb (MulOpposite.unop_injective h)
  exact ⟨φ.comp (MulOpposite.opAddEquiv.symm : R_206ᵐᵒᵖ ≃+ R_206).toAddMonoidHom, hφ⟩

/-- **Nilpotents** of the triangular ring: the matrices with vanishing diagonal (strictly upper
triangular), since the diagonal is reduced. -/
@[dart_ring_fact]
theorem R_206_nilpotents_eq :
    nilpotents (R_206) = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := ℤ × ℤ) (M := R_206N)

@[dart_ring_fact]
theorem R_206_units_eq :
    units R_206 = {x | ((TrivSqZeroExt.fst x).1 = 1 ∨ (TrivSqZeroExt.fst x).1 = -1) ∧
      ((TrivSqZeroExt.fst x).2 = 1 ∨ (TrivSqZeroExt.fst x).2 = -1)} := by
  ext x
  exact (TrivSqZeroExt.isUnit_iff_isUnit_fst (x := x)).trans
    (Prod.isUnit_iff.trans (and_congr Int.isUnit_iff Int.isUnit_iff))

/-- **The Jacobson radical** of the Kronecker algebra `Γ₂(ℤ)`: the strictly upper triangular
matrices (the off-diagonal part). -/
theorem R_206_mem_jacobson_iff (x : R_206) : x ∈ Ring.jacobson R_206 ↔ TrivSqZeroExt.fst x = 0 := by
  have := TrivSqZeroExt.coe_jacobson_eq_of_jacobson_eq_bot (R := ℤ × ℤ) (M := R_206N)
    (jacobson_prod_eq_bot jacobson_int_eq_bot jacobson_int_eq_bot)
  exact Set.ext_iff.mp this x

/-- `Ring.jacobson R_206` as a set (`R_206_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_206_jacobson_eq :
    (Ring.jacobson R_206 : Set R_206) = {x : R_206 | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_206_mem_jacobson_iff (x := y)

/-- **The prime radical** of the Kronecker algebra `Γ₂(ℤ)`: the off-diagonal part. -/
theorem R_206_mem_primeRadical_iff (x : R_206) :
    x ∈ primeRadical R_206 ↔ TrivSqZeroExt.fst x = 0 := by
  have hJ : IsNilpotent (Ring.jacobson R_206) :=
    TrivSqZeroExt.isNilpotent_jacobson_of_jacobson_eq_bot (R := ℤ × ℤ) (M := R_206N)
      (jacobson_prod_eq_bot jacobson_int_eq_bot jacobson_int_eq_bot)
  rw [← R_206_mem_jacobson_iff, ← SetLike.mem_coe, primeRadical_eq_jacobson_of_isNilpotent hJ,
    SetLike.mem_coe]

/-- `primeRadical R_206` as a set (`R_206_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_206_primeRadical_eq :
    (primeRadical R_206 : Set R_206) = {x : R_206 | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_206_mem_primeRadical_iff (x := y)

namespace R_206

theorem eq_mk (x : R_206) : x = mk x.fst.1 x.fst.2 x.snd :=
  ext (by rw [fst_mk]) (by rw [snd_mk])

theorem smul_eq_zero_iff {a : ℤ} (ha : a ≠ 0) (m : R_206N) : a • m = 0 ↔ m = 0 := by
  change a • (R_206N.val m) = 0 ↔ R_206N.val m = 0
  rw [smul_eq_zero]
  exact or_iff_right ha

end R_206

/-- **Zero divisors** of the Kronecker algebra `[[ℤ, ℤ²], [0, ℤ]]`: the matrices with a zero
diagonal entry. -/
theorem R_206_mem_zeroDivisors_iff (x : R_206) :
    x ∈ zeroDivisors R_206 ↔ (TrivSqZeroExt.fst x).1 = 0 ∨ (TrivSqZeroExt.fst x).2 = 0 := by
  rw [R_206.eq_mk x]
  generalize x.fst.1 = a
  generalize x.fst.2 = b
  generalize x.snd = m
  simp only [R_206.fst_mk]
  change R_206.mk a b m ∉ nonZeroDivisors R_206 ↔ _
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro h
    by_contra hab
    push Not at hab
    obtain ⟨ha, hb⟩ := hab
    apply h
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rw [R_206.eq_mk y, R_206.mk_mul_mk, R_206.mk_eq_zero_iff] at hy
      obtain ⟨h1, h2, h3⟩ := hy
      have h1' : y.fst.1 = 0 := (mul_eq_zero.mp h1).resolve_left ha
      have h2' : y.fst.2 = 0 := (mul_eq_zero.mp h2).resolve_left hb
      rw [h2', zero_smul, add_zero, R_206.smul_eq_zero_iff ha] at h3
      rw [R_206.eq_mk y, h1', h2', h3, (R_206.mk_eq_zero_iff (a := 0) (b := 0) (m := 0)).mpr ⟨rfl, rfl, rfl⟩]
    · rw [R_206.eq_mk y, R_206.mk_mul_mk, R_206.mk_eq_zero_iff] at hy
      obtain ⟨h1, h2, h3⟩ := hy
      have h1' : y.fst.1 = 0 := (mul_eq_zero.mp h1).resolve_right ha
      have h2' : y.fst.2 = 0 := (mul_eq_zero.mp h2).resolve_right hb
      rw [h1', zero_smul, zero_add, R_206.smul_eq_zero_iff hb] at h3
      rw [R_206.eq_mk y, h1', h2', h3, (R_206.mk_eq_zero_iff (a := 0) (b := 0) (m := 0)).mpr ⟨rfl, rfl, rfl⟩]
  · have hne : R_206.mk 0 0 (R_206N.of (1, 0)) ≠ 0 := by
      rw [Ne, R_206.mk_eq_zero_iff]
      rintro ⟨-, -, h⟩
      have := congrArg (fun v : R_206N => (R_206N.val v).1) h
      simp at this
    rintro (rfl | rfl) ⟨h1, h2⟩
    · refine hne (h1 _ ?_)
      rw [R_206.mk_mul_mk, R_206.mk_eq_zero_iff]
      simp
    · refine hne (h2 _ ?_)
      rw [R_206.mk_mul_mk, R_206.mk_eq_zero_iff]
      simp

/-- `zeroDivisors R_206` as a set (`R_206_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_206_zeroDivisors_eq :
    (zeroDivisors R_206 : Set R_206) =
      {x : R_206 | (TrivSqZeroExt.fst x).1 = 0 ∨ (TrivSqZeroExt.fst x).2 = 0} :=
  Set.ext fun y => R_206_mem_zeroDivisors_iff (x := y)

/-- **Idempotents** of the Kronecker algebra: `0`, `1`, and the matrices `[[1, m], [0, 0]]`,
`[[0, m], [0, 1]]` with arbitrary `m ∈ ℤ²`. -/
theorem R_206_mem_idempotents_iff (x : R_206) :
    x ∈ idempotents R_206 ↔ x = 0 ∨ x = 1 ∨ TrivSqZeroExt.fst x = (1, 0) ∨
      TrivSqZeroExt.fst x = (0, 1) := by
  have h1 : (1 : R_206) = R_206.mk 1 1 0 :=
    R_206.ext (by rw [R_206.fst_mk]; rfl) (by rw [R_206.snd_mk]; rfl)
  rw [h1, R_206.eq_mk x]
  generalize x.fst.1 = a
  generalize x.fst.2 = b
  generalize x.snd = m
  simp only [R_206.fst_mk, Prod.mk.injEq]
  change R_206.mk a b m * R_206.mk a b m = R_206.mk a b m ↔ _
  have hmk : ∀ (a b a' b' : ℤ) (m m' : R_206N),
      R_206.mk a b m = R_206.mk a' b' m' ↔ a = a' ∧ b = b' ∧ m = m' := by
    intro a b a' b' m m'
    refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => h1 ▸ h2 ▸ h3 ▸ rfl⟩
    have h1 := congrArg TrivSqZeroExt.fst h
    have h2 := congrArg TrivSqZeroExt.snd h
    rw [R_206.fst_mk, R_206.fst_mk, Prod.mk.injEq] at h1
    rw [R_206.snd_mk, R_206.snd_mk] at h2
    exact ⟨h1.1, h1.2, h2⟩
  have h0 : (0 : R_206) = R_206.mk 0 0 0 := ((R_206.mk_eq_zero_iff (a := 0) (b := 0) (m := 0)).mpr ⟨rfl, rfl, rfl⟩).symm
  rw [h0, R_206.mk_mul_mk, hmk, hmk, hmk]
  have hint : ∀ c : ℤ, c * c = c ↔ c = 0 ∨ c = 1 := fun c => by
    rw [← sub_eq_zero, show c * c - c = c * (c - 1) by ring, mul_eq_zero, sub_eq_zero]
  rw [hint, hint]
  constructor
  · rintro ⟨ha | rfl, hb | rfl, hm⟩
    · subst ha hb
      left
      simpa using hm.symm
    · right; right; right; exact ⟨ha, rfl⟩
    · right; right; left; exact ⟨rfl, hb⟩
    · right; left
      refine ⟨rfl, rfl, ?_⟩
      rw [one_smul] at hm
      have : (m : R_206N) = 0 := by
        have h2 : m + m - m = m - m := by rw [hm]
        simpa using h2
      exact this
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- `idempotents R_206` as a set (`R_206_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_206_idempotents_eq :
    (idempotents R_206 : Set R_206) =
      {x : R_206 | x = 0 ∨ x = 1 ∨ TrivSqZeroExt.fst x = (1, 0) ∨ TrivSqZeroExt.fst x = (0, 1)} :=
  Set.ext fun y => R_206_mem_idempotents_iff (x := y)

end DartLean
