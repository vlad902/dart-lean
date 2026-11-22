module

public import DartLean.Slop.Rings.R_164.Def
public import DartLean.Slop.ChainConditions.FiniteRingLength
public import DartLean.Slop.Rings.R_164.Subsets
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Triangular.TriangularSocle
public import DartLean.Slop.QuasiFrobenius.MininjectiveKaschSocle

@[expose] public section

/-! # `udim R_164 = 2`

`R_164 = ℤ/8 ⋉ ℤ/4` is finite and local, with socle `{0, 4} ⊕ {0, 2X}`, the sum of the two atoms
`R·e₁`, `R·e₂` (`e₁ = 4 = (4, 0)`, `e₂ = 2X = (0, 2)`), and it is essential.  All finite checks are
decided on the 32 elements. -/

namespace DartLean

section

namespace R_164

def e₁ : R_164 := TrivSqZeroExt.inl 4
def e₂ : R_164 := TrivSqZeroExt.inr 2

theorem e₁_ne : e₁ ≠ 0 := by decide +kernel
theorem e₂_ne : e₂ ≠ 0 := by decide +kernel

theorem mem_span_e₁ {z : R_164} : z ∈ Ideal.span ({e₁} : Set R_164) ↔ z = 0 ∨ z = e₁ := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    revert a
    decide +kernel
  · rintro (rfl | rfl)
    · exact ⟨0, zero_mul _⟩
    · exact ⟨1, one_mul _⟩

theorem mem_span_e₂ {z : R_164} : z ∈ Ideal.span ({e₂} : Set R_164) ↔ z = 0 ∨ z = e₂ := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    revert a
    decide +kernel
  · rintro (rfl | rfl)
    · exact ⟨0, zero_mul _⟩
    · exact ⟨1, one_mul _⟩

theorem isAtom_e₁ : IsAtom (Ideal.span ({e₁} : Set R_164)) :=
  isAtom_span_singleton e₁_ne fun y hy hy0 => by
    rcases mem_span_e₁.mp hy with rfl | rfl
    · exact absurd rfl hy0
    · exact Ideal.mem_span_singleton_self _

theorem isAtom_e₂ : IsAtom (Ideal.span ({e₂} : Set R_164)) :=
  isAtom_span_singleton e₂_ne fun y hy hy0 => by
    rcases mem_span_e₂.mp hy with rfl | rfl
    · exact absurd rfl hy0
    · exact Ideal.mem_span_singleton_self _

theorem disjoint_e : Disjoint (Ideal.span ({e₁} : Set R_164)) (Ideal.span ({e₂} : Set R_164)) := by
  rw [Submodule.disjoint_def]
  intro z h1 h2
  rcases mem_span_e₁.mp h1 with rfl | rfl
  · rfl
  · rcases mem_span_e₂.mp h2 with h | h
    · exact h
    · exact absurd h (by decide +kernel)

theorem isUniformSum_two :
    IsUniformSum 2 (Ideal.span ({e₁} : Set R_164) ⊔ Ideal.span ({e₂} : Set R_164)) :=
  ⟨Ideal.span {e₁}, Ideal.span {e₂}, DartLean.MinInjKasch.isUniformSubmodule_of_isAtom isAtom_e₁,
    ⟨Ideal.span {e₂}, ⊥, DartLean.MinInjKasch.isUniformSubmodule_of_isAtom isAtom_e₂, rfl, disjoint_bot_right,
      (sup_bot_eq _).symm⟩, disjoint_e, rfl⟩

theorem isEssential_sup :
    IsEssential (Ideal.span ({e₁} : Set R_164) ⊔ Ideal.span ({e₂} : Set R_164)) := by
  intro K hK
  obtain ⟨z, hzK, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have key : ∀ z : R_164, z ≠ 0 →
      ∃ r : R_164, r * z ≠ 0 ∧ (r * z = e₁ ∨ r * z = e₂ ∨ r * z = e₁ + e₂) := by
    decide +kernel
  obtain ⟨r, hr0, hr⟩ := key z hz0
  intro hbot
  have hrK : r * z ∈ K := K.smul_mem r hzK
  have hE : r * z ∈ Ideal.span ({e₁} : Set R_164) ⊔ Ideal.span ({e₂} : Set R_164) := by
    rcases hr with h | h | h
    · rw [h]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · rw [h]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    · rw [h]; exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have : r * z ∈ (Ideal.span ({e₁} : Set R_164) ⊔ Ideal.span ({e₂} : Set R_164)) ⊓ K :=
    ⟨hE, hrK⟩
  rw [hbot, Ideal.mem_bot] at this
  exact hr0 this

end R_164

end

theorem R_164_natCard_eq : Nat.card R_164 = 32 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- `DIM_000003`, as a cardinal. -/
@[dart_ring_fact]
theorem R_164_card_eq : Cardinal.mk R_164 = 32 := by
  rw [← Nat.cast_card, R_164_natCard_eq]
  norm_cast

@[dart_ring_fact]
theorem R_164_krullDim_eq : ringClassicalKrullDim R_164 = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine le_antisymm ?_ Order.krullDim_nonneg
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff]
  exact Ring.KrullDimLE.mk₀ fun P hP ↦ IsArtinianRing.isMaximal_of_isPrime P

/-- **DART's `DIM_000002` for `RING_000164`** (composition length): `5`, since `|R| = 2^5` and the
only simple module is the residue field `𝔽₂`. -/
@[dart_ring_fact]
theorem R_164_length_eq : Module.length R_164 R_164 = 5 := by
  have hB : ∀ r : R_164, r * r - r ∈ Ring.jacobson R_164 := by
    intro r
    rw [R_164_mem_jacobson_iff]
    revert r; decide
  exact length_self_eq_of_boolean hB (R_164_natCard_eq.trans (by norm_num))

/-- `J(R_164)^3 = 0`: `J = (2, X)`, `J² = (4, 2X)`, `J³ = (8, 4X) = 0`. -/
theorem R_164_jacobson_pow_three : Ring.jacobson R_164 ^ 3 = ⊥ := by
  have step2 : ∀ a b : R_164, (TrivSqZeroExt.fst a).val % 2 = 0 → (TrivSqZeroExt.fst b).val % 2 = 0 →
      (TrivSqZeroExt.fst (a * b)).val % 4 = 0 ∧ (TrivSqZeroExt.snd (a * b)).val % 2 = 0 := by
    decide +kernel
  have add2 : ∀ x y : R_164, ((TrivSqZeroExt.fst x).val % 4 = 0 ∧ (TrivSqZeroExt.snd x).val % 2 = 0) →
      ((TrivSqZeroExt.fst y).val % 4 = 0 ∧ (TrivSqZeroExt.snd y).val % 2 = 0) →
      ((TrivSqZeroExt.fst (x + y)).val % 4 = 0 ∧ (TrivSqZeroExt.snd (x + y)).val % 2 = 0) := by
    decide +kernel
  have step3 : ∀ a b : R_164, ((TrivSqZeroExt.fst a).val % 4 = 0 ∧ (TrivSqZeroExt.snd a).val % 2 = 0) →
      (TrivSqZeroExt.fst b).val % 2 = 0 → a * b = 0 := by
    decide +kernel
  have h2 : ∀ x ∈ Ring.jacobson R_164 ^ 2,
      (TrivSqZeroExt.fst x).val % 4 = 0 ∧ (TrivSqZeroExt.snd x).val % 2 = 0 := fun x hx =>
    mem_pow_succ_induction (k := 1) add2
      (fun a ha b hb => step2 a b ((R_164_mem_jacobson_iff a).1 (mem_pow_one.1 ha))
        ((R_164_mem_jacobson_iff b).1 hb)) hx
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  exact mem_pow_succ_induction (k := 2) (P := fun x => x = 0)
    (fun x y hx hy => by rw [hx, hy, add_zero])
    (fun a ha b hb => step3 a b (h2 a ha) ((R_164_mem_jacobson_iff b).1 hb)) hx

theorem R_164_jacobson_pow_two_ne_bot : Ring.jacobson R_164 ^ 2 ≠ ⊥ := by
  intro h
  have h2 : (TrivSqZeroExt.inl (2 : ZMod 8) : R_164) ∈ Ring.jacobson R_164 :=
    (R_164_mem_jacobson_iff _).2 (by decide)
  have hmem : (TrivSqZeroExt.inl (2 : ZMod 8) * TrivSqZeroExt.inl 2 : R_164) ∈
      Ring.jacobson R_164 ^ 2 :=
    mul_mem_pow_succ (k := 1) (mem_pow_one.2 h2) h2
  rw [h, Submodule.mem_bot] at hmem
  revert hmem
  decide +kernel

/-- **DART's `DIM_000007` for `RING_000164`**, left: Loewy length `3` (`J³ = 0 ≠ J²`). -/
@[dart_ring_fact]
theorem R_164_loewyLength_eq : loewyLengthLeft R_164 = 3 :=
  loewyLengthLeft_eq_three_of_finite R_164_jacobson_pow_three R_164_jacobson_pow_two_ne_bot

section
/-- **DART's `DIM_000006` for `RING_000164`**, left: uniform dimension `2`.  The ring is
commutative, so this is also the right cell. -/
@[dart_ring_fact]
theorem R_164_udim_eq : udim R_164 R_164 = 2 :=
  udim_eq_of_isUniformSum R_164.isUniformSum_two R_164.isEssential_sup
end

end DartLean
