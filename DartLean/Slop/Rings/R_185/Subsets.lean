module

public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_185.Properties
public import DartLean.Slop.Radicals.FiniteRingData

@[expose] public section

namespace DartLean

/-- `R_185` is left Artinian, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_185_zeroDivisors_eq : zeroDivisors R_185 = (units R_185)ᶜ := by
  have : IsArtinianRing R_185 := P_63_left_R_185
  exact zeroDivisors_eq_compl_units_of_artinian

namespace R_185

/-! ### The nilpotent part `N = ker α ∩ ker δ`

All subsets of `RING_000185` are read off the two characters `α, δ` and the coordinates
`cx, cy, cz` of `Mul.lean`. -/

/-- `N = ker α ∩ ker δ` squares to zero. -/
theorem mul_eq_zero_of_N {u v : R_185} (hu : alphaHom u = 0 ∧ deltaHom u = 0)
    (hv : alphaHom v = 0 ∧ deltaHom v = 0) : u * v = 0 := by
  refine ext_coords ?_ ?_ ?_ ?_ ?_ <;>
    simp [cxHom_mul, cyHom_mul, czHom_mul, hu.1, hu.2, hv.1, hv.2]

theorem mul_mem_N_left (r : R_185) {u : R_185} (hu : alphaHom u = 0 ∧ deltaHom u = 0) :
    alphaHom (r * u) = 0 ∧ deltaHom (r * u) = 0 := by
  simp [hu.1, hu.2]

end R_185

open R_185 in
/-- **`SUBSET_000001` for `RING_000185`: the Jacobson radical is `N = ℚx ⊕ ℚy ⊕ ℚz`**, the common
kernel of the two diagonal characters. -/
@[dart_ring_fact]
theorem R_185_jacobson_eq :
    (Ring.jacobson R_185 : Set R_185) = {s | alphaHom s = 0 ∧ deltaHom s = 0} := by
  ext s
  rw [SetLike.mem_coe, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hunit : ∀ (f : R_185 →ₐ[ℚ] ℚ), ∀ r, f (1 + r * s) ≠ 0 := fun f r =>
      ((h r).map f).ne_zero
    refine ⟨?_, ?_⟩
    · by_contra ha
      apply hunit alphaHom (algebraMap ℚ R_185 (-(alphaHom s)⁻¹))
      simp [ha]
    · by_contra hd
      apply hunit deltaHom (algebraMap ℚ R_185 (-(deltaHom s)⁻¹))
      simp [hd]
  · rintro hs r
    have hn := mul_mem_N_left r hs
    have h2 : (r * s) * (r * s) = 0 := mul_eq_zero_of_N hn hn
    refine ⟨⟨1 + r * s, 1 - r * s, ?_, ?_⟩, rfl⟩
    · rw [add_mul, one_mul, mul_sub, mul_one, h2]; abel
    · rw [sub_mul, one_mul, mul_add, mul_one, h2]; abel

open R_185 in
theorem R_185_mem_jacobson_iff {s : R_185} :
    s ∈ Ring.jacobson R_185 ↔ alphaHom s = 0 ∧ deltaHom s = 0 := by
  rw [← SetLike.mem_coe, R_185_jacobson_eq]; rfl

open R_185 in
/-- **`SUBSET_000011` for `RING_000185`: the prime radical is `N`** (Artinian, so `P(R) = J(R)`). -/
@[dart_ring_fact]
theorem R_185_primeRadical_eq :
    (primeRadical R_185 : Set R_185) = {s | alphaHom s = 0 ∧ deltaHom s = 0} := by
  have : IsArtinianRing R_185 := P_63_left_R_185
  rw [primeRadical_eq_jacobson_of_isNilpotent IsSemiprimaryRing.isNilpotent, R_185_jacobson_eq]

open R_185 in
/-- **`SUBSET_000003` for `RING_000185`: the nilpotents are `N`.** -/
@[dart_ring_fact]
theorem R_185_nilpotents_eq : nilpotents R_185 = {s | alphaHom s = 0 ∧ deltaHom s = 0} := by
  ext s
  simp only [nilpotents, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨(h.map alphaHom).eq_zero, (h.map deltaHom).eq_zero⟩
  · intro hs
    exact ⟨2, by rw [pow_two]; exact mul_eq_zero_of_N hs hs⟩

open R_185 in
/-- **`SUBSET_000002` for `RING_000185`: the units are the elements on which both diagonal
characters are nonzero.** -/
@[dart_ring_fact]
theorem R_185_units_eq : units R_185 = {s | alphaHom s ≠ 0 ∧ deltaHom s ≠ 0} := by
  ext s
  simp only [units, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨(h.map alphaHom).ne_zero, (h.map deltaHom).ne_zero⟩
  · rintro ⟨ha, hd⟩
    set a := alphaHom s
    set d := deltaHom s
    let t : R_185 := d⁻¹ • (1 : R_185) + (a⁻¹ - d⁻¹) • e + (-(cxHom s) / (a * d)) • x
      + (-(cyHom s) / (d * d)) • y + (-(czHom s) / (a * a)) • z
    have hta : alphaHom t = a⁻¹ := by simp [t]
    have htd : deltaHom t = d⁻¹ := by simp [t]
    have htx : cxHom t = -(cxHom s) / (a * d) := by simp [t, cxHom_smul]
    have hty : cyHom t = -(cyHom s) / (d * d) := by simp [t, cyHom_smul]
    have htz : czHom t = -(czHom s) / (a * a) := by simp [t, czHom_smul]
    refine ⟨⟨s, t, ?_, ?_⟩, rfl⟩
    · refine ext_coords ?_ ?_ ?_ ?_ ?_
      · rw [map_mul, hta, map_one]; exact mul_inv_cancel₀ ha
      · rw [map_mul, htd, map_one]; exact mul_inv_cancel₀ hd
      · rw [cxHom_mul, htx, htd, cxHom_one]; field_simp; ring
      · rw [cyHom_mul, hty, htd, cyHom_one]; field_simp; ring
      · rw [czHom_mul, htz, hta, czHom_one]; field_simp; ring
    · refine ext_coords ?_ ?_ ?_ ?_ ?_
      · rw [map_mul, hta, map_one]; exact inv_mul_cancel₀ ha
      · rw [map_mul, htd, map_one]; exact inv_mul_cancel₀ hd
      · rw [cxHom_mul, htx, hta, cxHom_one]; field_simp; ring
      · rw [cyHom_mul, hty, htd, cyHom_one]; field_simp; ring
      · rw [czHom_mul, htz, hta, czHom_one]; field_simp; ring

open R_185 in
/-- **`SUBSET_000004` for `RING_000185`: the idempotents.**  With `a = α s`, `d = δ s`:
`s² = s` iff `a, d ∈ {0, 1}`, `cy s = cz s = 0`, and `cx s = 0` when `a = d`.  So the idempotents
are `0`, `1`, and the two lines `e + ℚx`, `(1 - e) + ℚx`. -/
@[dart_ring_fact]
theorem R_185_idempotents_eq : idempotents R_185 =
    {s | (alphaHom s = 0 ∨ alphaHom s = 1) ∧ (deltaHom s = 0 ∨ deltaHom s = 1) ∧
      cyHom s = 0 ∧ czHom s = 0 ∧ (alphaHom s = deltaHom s → cxHom s = 0)} := by
  ext s
  simp only [idempotents, Set.mem_ofPred_eq, IsIdempotentElem]
  constructor
  · intro h
    have h1 : alphaHom s * alphaHom s = alphaHom s := by rw [← map_mul, h]
    have h2 : deltaHom s * deltaHom s = deltaHom s := by rw [← map_mul, h]
    have h3 := congrArg cxHom h
    have h4 := congrArg cyHom h
    have h5 := congrArg czHom h
    rw [cxHom_mul] at h3
    rw [cyHom_mul] at h4
    rw [czHom_mul] at h5
    have ha : alphaHom s = 0 ∨ alphaHom s = 1 := by
      rcases mul_eq_zero.mp (show alphaHom s * (alphaHom s - 1) = 0 by linear_combination h1)
        with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    have hd : deltaHom s = 0 ∨ deltaHom s = 1 := by
      rcases mul_eq_zero.mp (show deltaHom s * (deltaHom s - 1) = 0 by linear_combination h2)
        with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    refine ⟨ha, hd, ?_, ?_, ?_⟩
    · rcases hd with hd | hd <;> rw [hd] at h4 <;>
        first | linear_combination -h4 | linear_combination h4
    · rcases ha with ha | ha <;> rw [ha] at h5 <;>
        first | linear_combination -h5 | linear_combination h5
    · intro had
      rw [← had] at h3
      rcases ha with ha | ha <;> rw [ha] at h3 <;>
        first | linear_combination -h3 | linear_combination h3
  · rintro ⟨ha, hd, hy, hz, hx⟩
    refine ext_coords ?_ ?_ ?_ ?_ ?_
    · rw [map_mul]; rcases ha with ha | ha <;> simp [ha]
    · rw [map_mul]; rcases hd with hd | hd <;> simp [hd]
    · rw [cxHom_mul]
      rcases ha with ha | ha <;> rcases hd with hd | hd
      · simp [hx (ha.trans hd.symm)]
      · simp [ha, hd]
      · simp [ha, hd]
      · simp [hx (ha.trans hd.symm)]
    · rw [cyHom_mul, hy]; ring
    · rw [czHom_mul, hz]; ring

open R_185 in
/-- **`SUBSET_000008` for `RING_000185`: the left socle is `N`.**  `x s = δ(s) x`, `z s = α(s) z`,
so `J s = 0` forces `α s = δ s = 0`. -/
@[dart_ring_fact]
theorem R_185_socle_eq :
    (Ring.socle R_185 : Set R_185) = {s | alphaHom s = 0 ∧ deltaHom s = 0} := by
  have : IsArtinianRing R_185 := P_63_left_R_185
  ext s
  rw [SetLike.mem_coe, mem_socle_iff_of_isArtinianRing, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hx := congrArg cxHom (h x (R_185_mem_jacobson_iff.mpr ⟨by simp, by simp⟩))
    have hz := congrArg czHom (h z (R_185_mem_jacobson_iff.mpr ⟨by simp, by simp⟩))
    rw [cxHom_mul] at hx
    rw [czHom_mul] at hz
    simp only [alphaHom_x, cxHom_x, zero_mul, zero_add, one_mul, map_zero] at hx
    simp only [alphaHom_z, czHom_z, zero_mul, zero_add, one_mul, map_zero] at hz
    exact ⟨hz, hx⟩
  · intro hs j hj
    exact mul_eq_zero_of_N (R_185_mem_jacobson_iff.mp hj) hs

open R_185 in
/-- **`SUBSET_000007` for `RING_000185`: the right socle is `N`.**  `s x = α(s) x`,
`s y = δ(s) y`. -/
@[dart_ring_fact]
theorem R_185_socle_op_eq : (Ring.socle R_185ᵐᵒᵖ : Set R_185ᵐᵒᵖ) =
    {s | alphaHom s.unop = 0 ∧ deltaHom s.unop = 0} := by
  have : IsArtinianRing R_185ᵐᵒᵖ := P_63_right_R_185
  ext s
  obtain ⟨s, rfl⟩ := MulOpposite.op_surjective s
  rw [SetLike.mem_coe, op_mem_socle_iff_of_isArtinianRing, Set.mem_ofPred_eq, MulOpposite.unop_op]
  constructor
  · intro h
    have hx := congrArg cxHom (h x (R_185_mem_jacobson_iff.mpr ⟨by simp, by simp⟩))
    have hy := congrArg cyHom (h y (R_185_mem_jacobson_iff.mpr ⟨by simp, by simp⟩))
    rw [cxHom_mul] at hx
    rw [cyHom_mul] at hy
    simp only [deltaHom_x, cxHom_x, mul_zero, add_zero, mul_one, map_zero] at hx
    simp only [deltaHom_y, cyHom_y, mul_zero, add_zero, mul_one, map_zero] at hy
    exact ⟨hx, hy⟩
  · intro hs j hj
    exact mul_eq_zero_of_N hs (R_185_mem_jacobson_iff.mp hj)

open R_185 in
/-- **`SUBSET_000006` for `RING_000185`: the left singular ideal is `N`** (`soc · z = 0`). -/
@[dart_ring_fact]
theorem R_185_singularIdeal_eq :
    (singularIdeal R_185 : Set R_185) = {s | alphaHom s = 0 ∧ deltaHom s = 0} := by
  have : IsArtinianRing R_185 := P_63_left_R_185
  ext s
  rw [SetLike.mem_coe, mem_singularIdeal_iff_socle_mul_of_isArtinianRing, Set.mem_ofPred_eq]
  have hsoc : ∀ t, t ∈ Ring.socle R_185 ↔ alphaHom t = 0 ∧ deltaHom t = 0 := fun t => by
    rw [← SetLike.mem_coe, R_185_socle_eq]; rfl
  simp only [hsoc]
  constructor
  · intro h
    have hx := congrArg cxHom (h x ⟨by simp, by simp⟩)
    have hz := congrArg czHom (h z ⟨by simp, by simp⟩)
    rw [cxHom_mul] at hx
    rw [czHom_mul] at hz
    simp only [alphaHom_x, cxHom_x, zero_mul, zero_add, one_mul, map_zero] at hx
    simp only [alphaHom_z, czHom_z, zero_mul, zero_add, one_mul, map_zero] at hz
    exact ⟨hz, hx⟩
  · intro hs t ht
    exact mul_eq_zero_of_N ht hs

open R_185 in
/-- **`SUBSET_000005` for `RING_000185`: the right singular ideal is `N`.** -/
@[dart_ring_fact]
theorem R_185_singularIdeal_op_eq : (singularIdeal R_185ᵐᵒᵖ : Set R_185ᵐᵒᵖ) =
    {s | alphaHom s.unop = 0 ∧ deltaHom s.unop = 0} := by
  have : IsArtinianRing R_185ᵐᵒᵖ := P_63_right_R_185
  ext s
  obtain ⟨s, rfl⟩ := MulOpposite.op_surjective s
  rw [SetLike.mem_coe, mem_singularIdeal_iff_socle_mul_of_isArtinianRing, Set.mem_ofPred_eq,
    MulOpposite.unop_op]
  have hsoc : ∀ t, t ∈ Ring.socle R_185ᵐᵒᵖ ↔ alphaHom t.unop = 0 ∧ deltaHom t.unop = 0 :=
    fun t => by rw [← SetLike.mem_coe, R_185_socle_op_eq]; rfl
  simp only [hsoc]
  constructor
  · intro h
    have hx := congrArg (fun t => cxHom t.unop) (h (MulOpposite.op x) ⟨by simp, by simp⟩)
    have hy := congrArg (fun t => cyHom t.unop) (h (MulOpposite.op y) ⟨by simp, by simp⟩)
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero] at hx hy
    rw [cxHom_mul] at hx
    rw [cyHom_mul] at hy
    simp only [deltaHom_x, cxHom_x, mul_zero, add_zero, mul_one, map_zero] at hx
    simp only [deltaHom_y, cyHom_y, mul_zero, add_zero, mul_one, map_zero] at hy
    exact ⟨hx, hy⟩
  · intro hs t ht
    rw [← MulOpposite.op_unop t, ← MulOpposite.op_mul, mul_eq_zero_of_N hs ht,
      MulOpposite.op_zero]

end DartLean
