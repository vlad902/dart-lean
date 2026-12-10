module

public import DartLean.Slop.RingTheorems.T_460
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.CSContinuous.Continuous

@[expose] public section

universe u

namespace DartLean

/-! # `T_101901` — right Kasch ∧ left nonsingular ⟹ left mininjective

**Statement** (`T_101901/LOG.yaml`): *"ring is Kasch on the right AND ring is nonsingular on the
left ===> ring is mininjective on the left"* (side codes `3:81 ∧ 2:73 ⟹ 2:179`).

**Proof.**  Right Kasch gives left C2 (Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003,
Proposition 1.46, mirrored; in this repo `T_460_C2`, transported from `Rᵐᵒᵖᵐᵒᵖ` to `R`).
Let `Ra` be a simple left ideal.  Then `A = l(a)` is a maximal left ideal; as `R` is left
nonsingular and `a ≠ 0`, `A` is not essential, so `A ⊓ L = 0` for some `L ≠ 0`, and maximality gives
`R = A ⊕ L`.  Right multiplication by `a` maps `L` isomorphically onto `Ra`, so `Ra ≅ L` is
isomorphic to a summand and by C2 `Ra` is a summand, `Ra = Re`.  Writing `e = s a` we get
`a s a = a e = a`, so `1 - a s ∈ l(a)`, and `l(a) ⊆ l(b)` yields `b = a (s b)`; this is the
elementwise form of left mininjectivity (`P_179_left_iff_elementwise`).  Only left C2 and left
nonsingularity are used.  No published source is known for the combined statement.
-/

variable {R : Type u} [Ring R]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- Left C2 transports along a ring isomorphism (copy of the second half of `P_92_transfer`). -/
theorem isC2Ring_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (hC2 : IsC2Ring R) :
    IsC2Ring S := by
  let F : Submodule S S ≃o Submodule R R :=
    Submodule.orderIsoMapComap φ.symm.toSemilinearEquiv
  intro I D hDsum hiso
  obtain ⟨D', hD⟩ := hDsum
  have hiso' : Nonempty (F I ≃ₗ[R] F D) := nonempty_linearEquiv_map' φ.symm hiso
  obtain ⟨I', hI'⟩ := hC2 (F I) (F D) ⟨F D', F.isCompl hD⟩ hiso'
  exact ⟨F.symm I', by simpa using F.symm.isCompl hI'⟩

/-- Right Kasch ⟹ left C2 (N–Y Proposition 1.46 mirrored). -/
theorem isC2Ring_of_P_81_right (h : P_81.right R) : IsC2Ring R :=
  isC2Ring_of_ringEquiv (RingEquiv.opOp R).symm (T_460_C2 (R := Rᵐᵒᵖ) h)

/-- In a left C2, left nonsingular ring, every simple left ideal is a direct summand. -/
theorem exists_isCompl_of_isAtom_of_C2 (hC2 : IsC2Ring R) (hns : IsLeftNonsingular R) {a : R}
    (ha : IsAtom (Ideal.span ({a} : Set R))) : ∃ I' : Ideal R, IsCompl (Ideal.span {a}) I' := by
  have ha0 : a ≠ 0 := fun h => ha.1 (by simp [h])
  set A : Ideal R := leftAnnihilator {a} with hA
  have hAtop : A ≠ ⊤ := fun h => ha0 (by
    have : (1 : R) ∈ A := h ▸ Submodule.mem_top
    simpa using mem_leftAnnihilator_singleton.1 this)
  -- `A` is a coatom
  have hcoatom : ∀ B : Ideal R, A < B → B = ⊤ := by
    intro B hAB
    obtain ⟨y, hyB, hyA⟩ := exists_mem_notMem_of_lt hAB
    have hya : y * a ≠ 0 := fun h => hyA (mem_leftAnnihilator_singleton.2 h)
    have hle : Ideal.span ({y * a} : Set R) ≤ Ideal.span {a} :=
      (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton'.2 ⟨y, rfl⟩)
    have heq : Ideal.span ({y * a} : Set R) = Ideal.span {a} :=
      (ha.le_iff.1 hle).resolve_left fun h => hya (Ideal.span_singleton_eq_bot.1 h)
    have : a ∈ Ideal.span ({y * a} : Set R) := heq ▸ Ideal.mem_span_singleton_self a
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 this
    have h1 : 1 - z * y ∈ A := by
      rw [mem_leftAnnihilator_singleton, sub_mul, one_mul, mul_assoc, hz, sub_self]
    have : (1 : R) = (1 - z * y) + z * y := (sub_add_cancel 1 (z * y)).symm
    rw [Ideal.eq_top_iff_one, this]
    exact B.add_mem (hAB.le h1) (B.mul_mem_left z hyB)
  -- non-essential
  have hnes : ¬ IsEssential A := fun h => ha0 (hns a h)
  simp only [IsEssential, not_forall, not_not] at hnes
  obtain ⟨L, hL0, hAL⟩ := hnes
  have hsup : A ⊔ L = ⊤ := hcoatom _ (lt_of_le_of_ne le_sup_left fun h => hL0 (by
    rw [eq_bot_iff, ← hAL]; exact le_inf (h ▸ le_sup_right) le_rfl |>.trans (by rw [inf_comm])))
  have hcompl : IsCompl A L := ⟨disjoint_iff.2 hAL, codisjoint_iff.2 hsup⟩
  -- `L ≅ Ra`
  let f : L →ₗ[R] Ideal.span ({a} : Set R) :=
    LinearMap.codRestrict _ ((LinearMap.mulRight R a).comp L.subtype) (fun l =>
      Ideal.mem_span_singleton'.2 ⟨(l : R), rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro l hl
      have h0 : (l : R) * a = 0 := congrArg Subtype.val hl
      have hmem : (l : R) ∈ A ⊓ L := ⟨mem_leftAnnihilator_singleton.2 h0, l.property⟩
      rw [hAL] at hmem
      exact Subtype.ext (by simpa using hmem)
    · rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
      have h1 : (1 : R) ∈ A ⊔ L := hsup ▸ Submodule.mem_top
      obtain ⟨x, hx, l, hl, hxl⟩ := Submodule.mem_sup.1 h1
      refine ⟨⟨r * l, Ideal.mul_mem_left L r hl⟩, Subtype.ext ?_⟩
      have hxa : x * a = 0 := mem_leftAnnihilator_singleton.1 hx
      change r * l * a = r * a
      have : a = l * a := by
        have := congrArg (· * a) hxl
        simp only [add_mul, hxa, zero_add, one_mul] at this
        exact this.symm
      rw [mul_assoc, ← this]
  obtain ⟨I', hI'⟩ := hC2 (Ideal.span {a}) L ⟨A, hcompl.symm⟩
    ⟨(LinearEquiv.ofBijective f hf).symm⟩
  exact ⟨I', hI'⟩

/-- **T_101901, left-handed core**: a left nonsingular ring with left C2 is left mininjective. -/
theorem P_179_left_of_C2_of_nonsingular (hC2 : IsC2Ring R) (hns : IsLeftNonsingular R) :
    P_179.left R := by
  rw [P_179_left_iff_elementwise]
  intro a ha b hb
  obtain ⟨I', hI'⟩ := exists_isCompl_of_isAtom_of_C2 hC2 hns ha
  obtain ⟨e, he, hspan⟩ := exists_isIdempotentElem_span_eq_of_isCompl hI'
  have hea : e ∈ Ideal.span ({a} : Set R) := hspan ▸ Ideal.mem_span_singleton_self e
  have hae : a ∈ Ideal.span ({e} : Set R) := hspan ▸ Ideal.mem_span_singleton_self a
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hea
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hae
  have h1 : a * e = a := by rw [← hr, mul_assoc, he.eq]
  have h2 : (1 - a * s) * a = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hs, h1, sub_self]
  have h3 := hb _ h2
  refine ⟨s * b, ?_⟩
  rw [sub_mul, one_mul, sub_eq_zero] at h3
  rw [← mul_assoc]; exact h3

/-- **T_101901** (matching `T_101901/LOG.yaml`, side codes `3:81 ∧ 2:73 ⟹ 2:179`):
*right Kasch ∧ left nonsingular ⟹ left mininjective.* -/
@[dart_ring_theorem]
theorem T_101901 : P_81.right R ∧ P_73.left R → P_179.left R := fun ⟨h81, h73⟩ =>
  P_179_left_of_C2_of_nonsingular (isC2Ring_of_P_81_right h81) h73

end DartLean
