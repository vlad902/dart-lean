module

public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UdimRingEquiv
public import DartLean.Slop.ChainConditions.CompositionLengthTriangular
public import DartLean.Slop.Triangular.TriangularSocle
public import DartLean.Slop.Rings.R_23.KleinFourSubdirect
public import DartLean.Slop.QuasiFrobenius.MininjectiveKaschSocle

@[expose] public section

/-!
# Dimensions of `R_23 = 𝔽₂[x, y]/(x, y)²`

Composition length, Loewy length and uniform dimension.
-/

namespace DartLean

section

open MvPolynomial

/-! ## `DIM_000002` (composition length) for `RING_000023`: `3` on both sides

`R_23 = 𝔽₂[x, y]/(x, y)²` is the split square-zero extension `𝔽₂ ⋉ 𝔽₂²` — that is exactly what
`Def.lean`'s separating map `toT_23 : R_23 →+* T23sub` is, and the normal form `a + bx + cy`
(`R_23_exists_repr`) plus `toT_23_repr` makes it a ring **isomorphism** (`R_23_ringEquiv`).  So
`length_trivSqZeroExt` gives

  `ℓ(R_23) = ℓ_{𝔽₂}(𝔽₂²) + ℓ(𝔽₂) = 2 + 1 = 3`,

the composition series being `0 ⊂ (x) ⊂ (x, y) ⊂ R_23`.  Consistency check: `2 ³ = 8 = |R_23|`
(`R_23_card_eq`).  The ring is commutative, so `length_op_eq_length` transports the value to
DART's right-hand cell.
-/

/-- **`R_23 ≅ 𝔽₂ ⋉ 𝔽₂²`**, DART's `𝔽₂[x, y]/(x, y)²` as a split square-zero extension. -/
noncomputable def R_23_ringEquiv : R_23 ≃+* T23sub :=
  RingEquiv.ofBijective toT_23 DartLean.R_23.toT_23_bijective

end

section

open Cardinal MvPolynomial
open MvPolynomial

/-- Krull dimension `0`: every prime contains the nil maximal ideal `ker ev_23`. -/
@[dart_ring_fact]
theorem R_23_krullDim_eq : ringClassicalKrullDim R_23 = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have h0 : Ring.KrullDimLE 0 R_23 := by
    refine Ring.KrullDimLE.mk₀ fun P hP ↦ ?_
    have hle : RingHom.ker ev_23 ≤ P := by
      intro x hx
      refine hP.mem_of_pow_mem 2 ?_
      rw [pow_two, mul_eq_zero_of_ev_eq_zero (RingHom.mem_ker.mp hx) (RingHom.mem_ker.mp hx)]
      exact P.zero_mem
    exact (R_23_ker_ev_isMaximal.eq_of_le hP.ne_top hle) ▸ R_23_ker_ev_isMaximal
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_zero, ← Ring.krullDimLE_iff]; exact h0
  · exact Order.krullDim_nonneg

@[dart_ring_fact]
theorem R_23_card_eq : Cardinal.mk R_23 = 8 := by
  rw [← Cardinal.mk_congr coordEquiv_23, Cardinal.mk_fintype]
  norm_num

/-- DART's `DIM_000002` (composition length) for `RING_000023`, **left** value: `3`. -/
@[dart_ring_fact]
theorem R_23_length_eq : Module.length R_23 R_23 = 3 := by
  rw [length_eq_of_ringEquiv R_23_ringEquiv]
  change Module.length (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2))
    (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) = 3
  rw [length_trivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2), Module.length_prod,
    length_self_eq_one_of_divisionRing (ZMod 2)]
  rfl

/-- DART's `DIM_000002` (composition length) for `RING_000023`, **right** value: `3`. -/
@[dart_ring_fact]
theorem R_23_length_op_eq : Module.length R_23ᵐᵒᵖ R_23ᵐᵒᵖ = 3 := by
  rw [length_op_eq_length R_23, R_23_length_eq]

instance : Finite (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) :=
  inferInstanceAs (Finite (ZMod 2 × (ZMod 2 × ZMod 2)))

/-- Loewy length of `𝔽₂ ⋉ 𝔽₂²`: its radical is the square-zero ideal `{inr m}`. -/
theorem loewyLengthLeft_trivSqZeroExt_zmod2_prod :
    loewyLengthLeft (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) = 2 := by
  have hJ : ∀ x : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2),
      x ∈ Ring.jacobson (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) ↔ x.fst = 0 := by
    intro x
    rw [TrivSqZeroExt.mem_jacobson_iff, jacobson_eq_bot_of_divisionRing]
    simp
  refine loewyLengthLeft_eq_two_of_finite ?_ ?_
  · rw [jacobson_sq_eq_mul, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [hJ] at ha hb
    rw [Ideal.mem_bot]
    have ha' : a = TrivSqZeroExt.inr a.snd := by
      rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq a, ha]; simp
    have hb' : b = TrivSqZeroExt.inr b.snd := by
      rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq b, hb]; simp
    rw [ha', hb']
    exact TrivSqZeroExt.inr_mul_inr _ _ _
  · intro h
    have : (TrivSqZeroExt.inr (1, 0) : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) ∈
        Ring.jacobson (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) := by
      rw [hJ]; simp
    rw [h, Ideal.mem_bot] at this
    have := congrArg TrivSqZeroExt.snd this
    simp at this

/-- **DART's `DIM_000007` for `RING_000023`**, left: Loewy length `2` (`J² = 0 ≠ J`). -/
@[dart_ring_fact]
theorem R_23_loewyLength_eq : loewyLengthLeft R_23 = 2 := by
  rw [loewyLengthLeft_ringEquiv R_23_ringEquiv]
  exact loewyLengthLeft_trivSqZeroExt_zmod2_prod

/-! ## `udim R_23 = 2`

Through `R_23_ringEquiv`, `R_23 ≅ DartLean.T23sub := 𝔽₂ ⋉ 𝔽₂²`, a finite ring.  The socle `m = {inr v}` is the
sum of the two atoms `DartLean.T23sub·e₁`, `DartLean.T23sub·e₂` (`e₁ = inr (1,0)`, `e₂ = inr (0,1)`), and it is essential, so
`udim DartLean.T23sub DartLean.T23sub = 2`.  All the finite checks are decided on the 8 elements of `DartLean.T23sub`. -/

namespace R_23

instance : DecidableEq DartLean.T23sub := inferInstanceAs (DecidableEq (ZMod 2 × (ZMod 2 × ZMod 2)))
instance : Fintype DartLean.T23sub := inferInstanceAs (Fintype (ZMod 2 × (ZMod 2 × ZMod 2)))

def e₁ : DartLean.T23sub := TrivSqZeroExt.inr (1, 0)
def e₂ : DartLean.T23sub := TrivSqZeroExt.inr (0, 1)

theorem e₁_ne : e₁ ≠ 0 := by decide +kernel
theorem e₂_ne : e₂ ≠ 0 := by decide +kernel

theorem mem_span_e₁ {z : DartLean.T23sub} : z ∈ Ideal.span ({e₁} : Set DartLean.T23sub) ↔ z = 0 ∨ z = e₁ := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    revert a
    decide +kernel
  · rintro (rfl | rfl)
    · exact ⟨0, zero_mul _⟩
    · exact ⟨1, one_mul _⟩

theorem mem_span_e₂ {z : DartLean.T23sub} : z ∈ Ideal.span ({e₂} : Set DartLean.T23sub) ↔ z = 0 ∨ z = e₂ := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    revert a
    decide +kernel
  · rintro (rfl | rfl)
    · exact ⟨0, zero_mul _⟩
    · exact ⟨1, one_mul _⟩

theorem isAtom_e₁ : IsAtom (Ideal.span ({e₁} : Set DartLean.T23sub)) :=
  isAtom_span_singleton e₁_ne fun y hy hy0 => by
    rcases mem_span_e₁.mp hy with rfl | rfl
    · exact absurd rfl hy0
    · exact Ideal.mem_span_singleton_self _

theorem isAtom_e₂ : IsAtom (Ideal.span ({e₂} : Set DartLean.T23sub)) :=
  isAtom_span_singleton e₂_ne fun y hy hy0 => by
    rcases mem_span_e₂.mp hy with rfl | rfl
    · exact absurd rfl hy0
    · exact Ideal.mem_span_singleton_self _

theorem disjoint_e : Disjoint (Ideal.span ({e₁} : Set DartLean.T23sub)) (Ideal.span ({e₂} : Set DartLean.T23sub)) := by
  rw [Submodule.disjoint_def]
  intro z h1 h2
  rcases mem_span_e₁.mp h1 with rfl | rfl
  · rfl
  · rcases mem_span_e₂.mp h2 with h | h
    · exact h
    · exact absurd h (by decide +kernel)

theorem isUniformSum_two :
    IsUniformSum 2 (Ideal.span ({e₁} : Set DartLean.T23sub) ⊔ Ideal.span ({e₂} : Set DartLean.T23sub)) :=
  ⟨Ideal.span {e₁}, Ideal.span {e₂}, DartLean.MinInjKasch.isUniformSubmodule_of_isAtom isAtom_e₁,
    ⟨Ideal.span {e₂}, ⊥, DartLean.MinInjKasch.isUniformSubmodule_of_isAtom isAtom_e₂, rfl, disjoint_bot_right,
      (sup_bot_eq _).symm⟩, disjoint_e, rfl⟩

theorem isEssential_sup :
    IsEssential (Ideal.span ({e₁} : Set DartLean.T23sub) ⊔ Ideal.span ({e₂} : Set DartLean.T23sub)) := by
  intro K hK
  obtain ⟨z, hzK, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have key : ∀ z : DartLean.T23sub, z ≠ 0 → ∃ r : DartLean.T23sub, r * z ≠ 0 ∧ (r * z = e₁ ∨ r * z = e₂ ∨ r * z = e₁ + e₂) := by
    decide +kernel
  obtain ⟨r, hr0, hr⟩ := key z hz0
  intro hbot
  have hrK : r * z ∈ K := K.smul_mem r hzK
  have hE : r * z ∈ Ideal.span ({e₁} : Set DartLean.T23sub) ⊔ Ideal.span ({e₂} : Set DartLean.T23sub) := by
    rcases hr with h | h | h
    · rw [h]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · rw [h]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    · rw [h]; exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have : r * z ∈ (Ideal.span ({e₁} : Set DartLean.T23sub) ⊔ Ideal.span ({e₂} : Set DartLean.T23sub)) ⊓ K := ⟨hE, hrK⟩
  rw [hbot, Ideal.mem_bot] at this
  exact hr0 this

theorem udim_T_eq : udim DartLean.T23sub DartLean.T23sub = 2 := udim_eq_of_isUniformSum isUniformSum_two isEssential_sup

end R_23

/-- **DART's `DIM_000006` for `RING_000023`**, left: uniform dimension `2`.  The ring is
commutative, so this is also the right cell. -/
@[dart_ring_fact]
theorem R_23_udim_eq : udim R_23 R_23 = 2 := by
  rw [udim_ringEquiv R_23_ringEquiv]
  exact R_23.udim_T_eq

end

end DartLean
