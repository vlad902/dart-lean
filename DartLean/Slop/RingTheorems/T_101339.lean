module

public import DartLean.Slop.Distributive.DistributiveChainTwoPrimal
public import DartLean.Slop.RingProperties.P_34.Meta
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.TauCetiBridge.Semiperfect
public import DartLean.Slop.Distributive.DistributiveCrossNoetherian
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.RingProperties.P_104.Meta
public import DartLean.Slop.FPF.StronglyRegularFPF

@[expose] public section

universe u

namespace DartLean

/-! # `T_101339` — semiperfect ∧ right distributive ∧ left nonsingular ⟹ 2-primal

**Proof** (left-handed form `T_101339_mirror` first, then `Rᵐᵒᵖ`).
1. Idempotents of a left distributive ring are central (`isCentral_of_isIdempotentElem_of_distrib`)
   and a semiperfect ring has a complete set of orthogonal local idempotents, so `R ≅ ∏ eᵢ R eᵢ`
   with every factor a local left distributive ring, hence a left chain ring
   (`DistributiveCrossNoeth.P_76_left_of_local`); its opposite is a right chain ring.
2. Right nonsingularity passes to the corners at central idempotents (`lNonsing_corner`, applied
   in `Rᵐᵒᵖ` through `opCornerEquiv'`).
3. A right chain left nonsingular ring is 2-primal (`ChainTwoPrimal.P_34_of_rChain`; see
   `DartLean/Slop/Distributive/DistributiveChainTwoPrimal.lean`), and a finite product of
   2-primal rings is 2-primal (`MP_5_P_34`).

The only literature input is Bessenrodt–Brungs–Törner,
*Right Chain Rings, Part 1* (1990), Theorem 1.15(i),(ii), which is reproved there.
No published source is known for the statement.
-/

namespace T101339

open MulOpposite ChainTwoPrimal

variable {R : Type u} [Ring R]

/-- Elementwise left nonsingularity passes to the corner at a central idempotent. -/
theorem lNonsing_corner {e : R} (he : IsIdempotentElem e) (hc : ∀ z, e * z = z * e)
    (h : LNonsing R) : LNonsing he.Corner := by
  intro x hx
  have hx' : x.val ≠ 0 := fun h0 => hx (Subtype.ext h0)
  obtain ⟨b, hb0, hb⟩ := h x.val hx'
  have hxe : e * x.val = x.val := ((Subsemigroup.mem_corner_iff he).mp x.property).1
  have hebe : e * b * e = e * b := by rw [mul_assoc, ← hc, ← mul_assoc, he.eq]
  have heb : e * b ≠ 0 := by
    intro h0
    apply hb0
    have h1 := hb 1 (by rw [one_mul, ← hxe, ← mul_assoc, ← hc, h0, zero_mul])
    rwa [one_mul] at h1
  refine ⟨⟨e * b * e, b, rfl⟩, fun h0 => heb (by rw [← hebe]; exact congrArg Subtype.val h0),
    fun s hs => Subtype.ext ?_⟩
  have hse : s.val * e = s.val := ((Subsemigroup.mem_corner_iff he).mp s.property).2
  have hsb : s.val * (e * b * e) = s.val * b := by rw [hebe, ← mul_assoc, hse]
  have hs' : s.val * (e * b * e) * x.val = 0 := congrArg Subtype.val hs
  change s.val * (e * b * e) = 0
  rw [hsb] at hs' ⊢
  exact hb s.val hs'

/-- A ring whose left ideals form a chain has a right chain opposite. -/
theorem rChain_op_of_P_76_left (h : P_76.left R) : RChain Rᵐᵒᵖ := by
  intro x y
  rcases h (Ideal.span {x.unop}) (Ideal.span {y.unop}) with hle | hle
  · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self _))
    exact Or.inl ⟨op u, by rw [← op_unop x, ← hu]; rfl⟩
  · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self _))
    exact Or.inr ⟨op u, by rw [← op_unop y, ← hu]; rfl⟩

end T101339

open T101339 ChainTwoPrimal MulOpposite

variable {R : Type u} [Ring R]

/-- **T_101339, left-handed form**: semiperfect ∧ left distributive ∧ right nonsingular ⟹
2-primal. -/
theorem T_101339_mirror : P_25 R ∧ P_104.left R ∧ P_73.right R → P_34 R := by
  rintro ⟨h25, hd, h73⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro P hP
    exact absurd (by ext x; simp [Subsingleton.elim x 0, zero_mem]) hP.1.1
  obtain ⟨n, ε, hco, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  have hcen' : ∀ i z, ε i * z = z * ε i := fun i z =>
    isCentral_of_isIdempotentElem_of_distrib hd (hco.idem i) z
  have hcen : ∀ i, IsMulCentral (ε i) := fun i =>
    Semigroup.mem_center_iff.mpr fun z => (hcen' i z).symm
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hco.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  have hns : LNonsing Rᵐᵒᵖ := lNonsing_of_isLeftNonsingular h73
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_34 (fun i => (hco.idem i).Corner)
    (hco.ringEquivOfIsMulCentral hcen) fun i => ?_
  obtain ⟨_, hlocal⟩ := isLocalIdempotent_iff.mp (hloc i)
  have h76 : P_76.left (hco.idem i).Corner :=
    @DistributiveCrossNoeth.P_76_left_of_local _ _ hlocal (MP_7_P_104 (hco.idem i) hd)
  have he' : IsIdempotentElem (op (ε i)) := by
    rw [IsIdempotentElem, ← op_mul, (hco.idem i).eq]
  have hns' : LNonsing he'.Corner :=
    lNonsing_corner he' (fun z => by simpa using congrArg op (hcen' i z.unop).symm) hns
  have hnsop : LNonsing ((hco.idem i).Corner)ᵐᵒᵖ := by
    intro x hx
    set φ := opCornerEquiv' (hco.idem i) he'
    obtain ⟨b, hb0, hb⟩ := hns' (φ x) (by simpa using hx)
    refine ⟨φ.symm b, by simpa using hb0, fun s hs => ?_⟩
    have := hb (φ s) (by simpa using congrArg φ hs)
    simpa using congrArg φ.symm this
  exact (SymmetricRingProperty.symmetric_iff' _ P_34).mpr
    (P_34_of_rChain (rChain_op_of_P_76_left h76) hnsop)

/-- **T_101339** (DaRT sides `0:25 ∧ 3:104 ∧ 2:73 ⟹ 0:34`): *a semiperfect ring whose right
ideals form a distributive lattice and which is left nonsingular is 2-primal.* -/
@[dart_ring_theorem]
theorem T_101339 : P_25 R ∧ P_104.right R ∧ P_73.left R → P_34 R := fun ⟨h25, hd, h73⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_34).mpr
    (T_101339_mirror ⟨(SymmetricRingProperty.symmetric_iff' R P_25).mp h25, hd,
      (RingProperty.left_iff_right_op R).mp h73⟩)

end DartLean
