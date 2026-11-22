module

public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_157.P_generated
public import DartLean.Slop.Rings.R_157.Radical
public import DartLean.Slop.PowerSeries.TrivExtFamilySubsets

@[expose] public section

namespace DartLean

/-- `R_157` is left Artinian, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_157_zeroDivisors_eq : zeroDivisors R_157 = (units R_157)ᶜ := by
  have : IsArtinianRing R_157 := P_63_left_R_157
  exact zeroDivisors_eq_compl_units_of_artinian

/-! ### The radical-controlled subsets of `𝔽₂[S₄]`

`ρ = (aug, ψ) : 𝔽₂[S₄] → 𝔽₂ × M₂(𝔽₂)` is the augmentation together with the natural
`2`-dimensional representation of `S₄ ↠ S₃ ≅ GL₂(𝔽₂)` (`R_157.Rad.psiA`), and
`J(𝔽₂[S₄]) = ker ρ` (`R_157.Rad.mem_jacobson_iff`, a `19`-dimensional ideal with `J⁴ = 0`).
Everything below is read off from that. -/

open R_157.Rad in
/-- **Jacobson radical** of `𝔽₂[S₄]`: the kernel of `ρ = (aug, ψ)`. -/
theorem R_157_mem_jacobson_iff (x : R_157) :
    x ∈ Ring.jacobson R_157 ↔ augA x = 0 ∧ psiA x = 0 := by
  rw [mem_jacobson_iff, rho_eq_zero_iff]

open R_157.Rad in
/-- `Ring.jacobson R_157` as a set (`R_157_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_157_jacobson_eq :
    (Ring.jacobson R_157 : Set R_157) = {x : R_157 | augA x = 0 ∧ psiA x = 0} :=
  Set.ext fun y => R_157_mem_jacobson_iff (x := y)

open R_157.Rad in
/-- **Prime radical** of `𝔽₂[S₄]`: equal to the Jacobson radical (a finite ring), i.e. `ker ρ`. -/
theorem R_157_mem_primeRadical_iff (x : R_157) :
    x ∈ primeRadical R_157 ↔ augA x = 0 ∧ psiA x = 0 := by
  rw [← SetLike.mem_coe, primeRadical_eq_jacobson_of_finite, SetLike.mem_coe,
    R_157_mem_jacobson_iff]

open R_157.Rad in
/-- `primeRadical R_157` as a set (`R_157_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_157_primeRadical_eq :
    (primeRadical R_157 : Set R_157) = {x : R_157 | augA x = 0 ∧ psiA x = 0} :=
  Set.ext fun y => R_157_mem_primeRadical_iff (x := y)

open R_157.Rad in
/-- **Units** of `𝔽₂[S₄]`: the elements of odd augmentation whose image in `M₂(𝔽₂)` is
invertible (units lift modulo the nilpotent ideal `J = ker ρ`). -/
theorem R_157_mem_units_iff (x : R_157) :
    x ∈ units R_157 ↔ augA x = 1 ∧ (psiA x).det = 1 := by
  have hZ : ∀ a : ZMod 2, IsUnit a ↔ a = 1 := by
    intro a; rw [isUnit_iff_ne_zero]; revert a; decide
  constructor
  · intro hx
    have hx' : IsUnit x := hx
    exact ⟨(hZ _).mp (hx'.map augA),
      (hZ _).mp ((Matrix.isUnit_iff_isUnit_det _).mp (hx'.map psiA))⟩
  · rintro ⟨h1, h2⟩
    have hu : IsUnit (rho x) := Prod.isUnit_iff.mpr
      ⟨by change IsUnit (augA x); rw [h1]; exact isUnit_one,
        by change IsUnit (psiA x); rw [Matrix.isUnit_iff_isUnit_det, h2]; exact isUnit_one⟩
    obtain ⟨y, hy⟩ := rho_surjective ↑hu.unit⁻¹
    obtain ⟨a, ha⟩ := isUnit_of_rho_eq_one (z := x * y) (by rw [map_mul, hy]; exact hu.mul_val_inv)
    obtain ⟨b, hb⟩ := isUnit_of_rho_eq_one (z := y * x) (by rw [map_mul, hy]; exact hu.val_inv_mul)
    have hr : x * (y * ↑a⁻¹) = 1 := by rw [← mul_assoc, ← ha, Units.mul_inv]
    have hl : (↑b⁻¹ * y) * x = 1 := by rw [mul_assoc, ← hb, Units.inv_mul]
    refine isUnit_iff_exists.mpr ⟨y * ↑a⁻¹, hr, ?_⟩
    calc y * ↑a⁻¹ * x = (↑b⁻¹ * y * x) * (y * ↑a⁻¹) * x := by rw [hl, one_mul]
      _ = ↑b⁻¹ * y * (x * (y * ↑a⁻¹)) * x := by simp only [mul_assoc]
      _ = 1 := by rw [hr, mul_one, hl]

open R_157.Rad in
/-- `units R_157` as a set (`R_157_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_157_units_eq :
    (units R_157 : Set R_157) = {x : R_157 | augA x = 1 ∧ (psiA x).det = 1} :=
  Set.ext fun y => R_157_mem_units_iff (x := y)

open R_157.Rad in
/-- **Nilpotents** of `𝔽₂[S₄]`: the elements of even augmentation whose image in `M₂(𝔽₂)`
squares to zero (then `x² ∈ J`, which is nilpotent). -/
theorem R_157_mem_nilpotents_iff (x : R_157) :
    x ∈ nilpotents R_157 ↔ augA x = 0 ∧ psiA x * psiA x = 0 := by
  constructor
  · intro hx
    have hx' : IsNilpotent x := hx
    refine ⟨(hx'.map augA).eq_zero, ?_⟩
    have := matrix_fin_two_sq_eq_zero_of_isNilpotent (hx'.map psiA)
    rwa [sq] at this
  · rintro ⟨h1, h2⟩
    have hJ : x * x ∈ Ring.jacobson R_157 := (R_157_mem_jacobson_iff _).mpr
      ⟨by rw [map_mul, h1, mul_zero], by rw [map_mul, h2]⟩
    have hP : x * x ∈ primeRadical R_157 := by
      rw [← SetLike.mem_coe, primeRadical_eq_jacobson_of_finite]; exact hJ
    obtain ⟨n, hn⟩ := isNilpotent_of_mem_primeRadical hP
    exact ⟨2 * n, by rw [pow_mul, sq, hn]⟩

open R_157.Rad in
/-- `nilpotents R_157` as a set (`R_157_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_157_nilpotents_eq :
    (nilpotents R_157 : Set R_157) = {x : R_157 | augA x = 0 ∧ psiA x * psiA x = 0} :=
  Set.ext fun y => R_157_mem_nilpotents_iff (x := y)

open R_157.Rad in
/-- **Left socle** of `𝔽₂[S₄]`: the right annihilator of `J`, i.e. the `x` killed on the left by
the three generators `1 + (01)(23)`, `1 + (02)(13)`, `∑_{τ ∈ S₃} τ` of `J` (`R_157.Rad.gen`). -/
theorem R_157_mem_socle_iff (x : R_157) :
    x ∈ Ring.socle R_157 ↔ ∀ i, gen i * x = 0 := by
  rw [mem_socle_iff_of_finite]
  constructor
  · exact fun h i => h _ ((mem_jacobson_iff _).mpr (rho_gen i))
  · intro h j hj
    exact induction_left (fun a => a * x = 0) (zero_mul x)
      (fun a b ha hb => by rw [add_mul, ha, hb, add_zero])
      (fun r a ha => by rw [mul_assoc, ha, mul_zero]) h j ((mem_jacobson_iff j).mp hj)

open R_157.Rad in
/-- `Ring.socle R_157` as a set (`R_157_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_157_socle_eq :
    (Ring.socle R_157 : Set R_157) = {x : R_157 | ∀ i, gen i * x = 0} :=
  Set.ext fun y => R_157_mem_socle_iff (x := y)

open R_157.Rad in
/-- **Right socle** of `𝔽₂[S₄]`: the left annihilator of `J`, i.e. the `x` killed on the right by
the same three generators (which also generate `J` as a right ideal). -/
theorem R_157_mem_socle_op_iff (x : R_157ᵐᵒᵖ) :
    x ∈ Ring.socle R_157ᵐᵒᵖ ↔ ∀ i, x.unop * gen i = 0 := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  rw [op_mem_socle_iff_of_finite, MulOpposite.unop_op]
  constructor
  · exact fun h i => h _ ((mem_jacobson_iff _).mpr (rho_gen i))
  · intro h j hj
    exact induction_right (fun a => x * a = 0) (mul_zero x)
      (fun a b ha hb => by rw [mul_add, ha, hb, add_zero])
      (fun r a ha => by rw [← mul_assoc, ha, zero_mul]) h j ((mem_jacobson_iff j).mp hj)

open R_157.Rad in
/-- `Ring.socle R_157ᵐᵒᵖ` as a set (`R_157_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_157_socle_op_eq :
    (Ring.socle R_157ᵐᵒᵖ : Set R_157ᵐᵒᵖ) = {x : R_157ᵐᵒᵖ | ∀ i, x.unop * gen i = 0} :=
  Set.ext fun y => R_157_mem_socle_op_iff (x := y)

open R_157.Rad in
/-- **Left singular ideal** of `𝔽₂[S₄]`: equal to `J = ker ρ` (Utumi; `𝔽₂[S₄]` is
self-injective, being quasi-Frobenius). -/
theorem R_157_mem_singularIdeal_iff (x : R_157) :
    x ∈ singularIdeal R_157 ↔ augA x = 0 ∧ psiA x = 0 := by
  have hinj : Module.Injective R_157 R_157 :=
    (show P_64.left R_157 ∧ P_80.left R_157 from P_19_R_157).2
  rw [← SetLike.mem_coe, singularIdeal_eq_jacobson hinj, SetLike.mem_coe, R_157_mem_jacobson_iff]

open R_157.Rad in
/-- `singularIdeal R_157` as a set (`R_157_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_157_singularIdeal_eq :
    (singularIdeal R_157 : Set R_157) = {x : R_157 | augA x = 0 ∧ psiA x = 0} :=
  Set.ext fun y => R_157_mem_singularIdeal_iff (x := y)

open R_157.Rad in
/-- **Right singular ideal** of `𝔽₂[S₄]`: also `J = ker ρ`. -/
theorem R_157_mem_singularIdeal_op_iff (x : R_157ᵐᵒᵖ) :
    x ∈ singularIdeal R_157ᵐᵒᵖ ↔ augA x.unop = 0 ∧ psiA x.unop = 0 := by
  have hinj : Module.Injective R_157ᵐᵒᵖ R_157ᵐᵒᵖ := (P_19.symmetric P_19_R_157).2
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  rw [← SetLike.mem_coe, singularIdeal_eq_jacobson hinj, SetLike.mem_coe,
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, MulOpposite.unop_op, R_157_mem_jacobson_iff]

open R_157.Rad in
/-- `singularIdeal R_157ᵐᵒᵖ` as a set (`R_157_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_157_singularIdeal_op_eq :
    (singularIdeal R_157ᵐᵒᵖ : Set R_157ᵐᵒᵖ) = {x : R_157ᵐᵒᵖ | augA x.unop = 0 ∧ psiA x.unop = 0} :=
  Set.ext fun y => R_157_mem_singularIdeal_op_iff (x := y)

open R_157.Rad in
/-- **Idempotents** of `𝔽₂[S₄]`: the conjugates `u εₖ u⁻¹` of six representatives from `𝔽₂[S₃]`
(`R_157.Rad.eps`): `0`, `1`, `1 + σ + σ²`, `σ + σ²`, `1 + (01) + (02) + (12)(01)` and
`(01) + (02) + (01)(12)` (`σ = (01)(12)`), lifting the six conjugacy classes of idempotents of
`𝔽₂ × M₂(𝔽₂)`; idempotents congruent modulo `J` are conjugate. -/
theorem R_157_mem_idempotents_iff (x : R_157) :
    x ∈ idempotents R_157 ↔ ∃ (u : R_157ˣ) (k : Fin 6), x = ↑u * eps k * ↑u⁻¹ :=
  isIdempotentElem_iff x

open R_157.Rad in
/-- `idempotents R_157` as a set (`R_157_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_157_idempotents_eq :
    (idempotents R_157 : Set R_157) =
      {x : R_157 | ∃ (u : R_157ˣ) (k : Fin 6), x = ↑u * eps k * ↑u⁻¹} :=
  Set.ext fun y => R_157_mem_idempotents_iff (x := y)

end DartLean
