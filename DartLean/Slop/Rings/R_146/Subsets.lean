module

public import DartLean.Slop.Rings.R_146.Def
public import DartLean.Slop.Rings.R_146.Torch
public import DartLean.Slop.Rings.R_146.Inter
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

namespace DartLean

/-- A unit of Facchini's torch ring `T ⧸ I` is an element whose image `π(x) ∈ S = V₁ ∩ V₂` is a
unit of `S`, i.e. has value `1` under both valuations. -/
theorem R_146_mem_units_iff (prm : R_146.Param) (x : R_146 prm) :
    x ∈ units (R_146 prm) ↔
      prm.V₁.valuation
          ((R_146.Torch.piS (p := 2) (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) x :
            F₂tbar)) = 1 ∧
        prm.V₂.valuation
          ((R_146.Torch.piS (p := 2) (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) x :
            F₂tbar)) = 1 := by
  constructor
  · intro hx
    have hu := hx.map (R_146.Torch.piS (p := 2) (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm))
    exact ⟨R_146.Pair.val_eq_one_of_isUnit (V := prm.V₁) (W := prm.V₂)
        (fun y => prm.V₁.valuation_le_one ⟨_, y.property.1⟩) hu,
      R_146.Pair.val_eq_one_of_isUnit (V := prm.V₁) (W := prm.V₂)
        (fun y => prm.V₂.valuation_le_one ⟨_, y.property.2⟩) hu⟩
  · rintro ⟨h1, h2⟩
    exact R_146.Torch.isUnit_of_isUnit_piS
      (R_146.Pair.isUnit_of_val_eq_one (V := prm.V₁) (W := prm.V₂) h1 h2)

/-- `units (R_146 prm)` as a set (`R_146_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_146_units_eq (prm : R_146.Param) :
    (units (R_146 prm) : Set (R_146 prm)) =
      {x : R_146 prm | prm.V₁.valuation
        ((R_146.Torch.piS (p := 2) (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) x : F₂tbar)) = 1 ∧
        prm.V₂.valuation
        ((R_146.Torch.piS (p := 2) (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) x : F₂tbar)) = 1}
        :=
  Set.ext fun y => R_146_mem_units_iff (x := y)

/-! ### The nil ideal `P = ker π` and the cells it controls

`R = T ⧸ I` is an extension `0 → F ⧸ M₁ → R → S → 0` (`ν : F ⧸ M₁ → R`, `π : R ↠ S = V₁ ∩ V₂`)
with `r · ν(y) = ν(π(r)² y)` (`R_146.Torch.mul_nu`), `P = ker π` square-zero, and every nonzero
ideal containing `ν(1)` (`R_146.nu_one_mem`). -/

namespace R_146

open R_146.Torch R_146.Pair

variable (prm : R_146.Param)

/-- `π : R ↠ S = V₁ ∩ V₂`. -/
noncomputable abbrev pi146 : R_146 prm →+* R_146.S prm :=
  piS (p := 2) (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm)

/-- `ν : F → R`, `y ↦ (0, y)`. -/
noncomputable abbrev nu146 (y : F₂tbar) : R_146 prm :=
  nu (p := 2) (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) y

/-- `v₁(π x) ≤ 1`. -/
theorem val₁_le_one (x : R_146 prm) : prm.V₁.valuation ((pi146 prm x : R_146.S prm) : F₂tbar) ≤ 1 :=
  (prm.V₁.valuation_le_one_iff _).2 (pi146 prm x).property.1

/-- `x · ν(1) = 0` iff `v₁(π x) < 1`. -/
theorem mul_nu_one_eq_zero_iff (x : R_146 prm) :
    x * nu146 prm 1 = 0 ↔ prm.V₁.valuation ((pi146 prm x : R_146.S prm) : F₂tbar) < 1 := by
  rw [nu146, mul_nu, nu_eq_zero_iff, R_146.mem_M, mul_one, map_pow]
  constructor
  · intro h
    by_contra hc
    have h1 := le_antisymm (val₁_le_one prm x) (not_lt.mp hc)
    rw [h1, one_pow] at h
    exact lt_irrefl 1 h
  · intro h
    exact pow_lt_one₀ zero_le h two_ne_zero

end R_146

open R_146.Torch R_146 in
/-- **Nilpotents** of Facchini's torch ring: the kernel `P` of `π : R ↠ S` (square-zero; `S` is a
domain). -/
theorem R_146_mem_nilpotents_iff (prm : R_146.Param) (x : R_146 prm) :
    x ∈ nilpotents (R_146 prm) ↔ pi146 prm x = 0 := by
  constructor
  · intro hx
    exact (IsNilpotent.map hx (pi146 prm)).eq_zero
  · intro hx
    exact R_146.ker_piS_le_nilradical prm (RingHom.mem_ker.mpr hx)

open R_146.Torch R_146 in
/-- `nilpotents (R_146 prm)` as a set (`R_146_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_146_nilpotents_eq (prm : R_146.Param) :
    (nilpotents (R_146 prm) : Set (R_146 prm)) = {x : R_146 prm | pi146 prm x = 0} :=
  Set.ext fun y => R_146_mem_nilpotents_iff (x := y)

open R_146 in
/-- **Prime radical** of Facchini's torch ring: the nilradical, i.e. `P = ker π`. -/
theorem R_146_mem_primeRadical_iff (prm : R_146.Param) (x : R_146 prm) :
    x ∈ primeRadical (R_146 prm) ↔ pi146 prm x = 0 := by
  rw [← SetLike.mem_coe, primeRadical_eq_nilpotents_of_commRing]
  exact R_146_mem_nilpotents_iff prm x

open R_146 in
/-- `primeRadical (R_146 prm)` as a set (`R_146_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_146_primeRadical_eq (prm : R_146.Param) :
    (primeRadical (R_146 prm) : Set (R_146 prm)) = {x : R_146 prm | pi146 prm x = 0} :=
  Set.ext fun y => R_146_mem_primeRadical_iff (x := y)

open R_146.Torch R_146 in
/-- **Zero divisors** of Facchini's torch ring: the `x` with `v₁(π x) < 1`, i.e. the preimage of
the maximal ideal `M₁ ∩ S` of `S`.  Such an `x` kills `ν(1)`; conversely if `v₁(π x) = 1` then
`x · y = 0` forces `π y = 0`, `y = ν(z)` and `z ∈ M₁`. -/
theorem R_146_mem_zeroDivisors_iff (prm : R_146.Param) (x : R_146 prm) :
    x ∈ zeroDivisors (R_146 prm) ↔ prm.V₁.valuation ((pi146 prm x : R_146.S prm) : F₂tbar) < 1 := by
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨y, hy0, hyx⟩
    by_contra hc
    have h1 := le_antisymm (val₁_le_one prm x) (not_lt.mp hc)
    have hx0 : pi146 prm x ≠ 0 := fun h0 => by
      rw [h0] at h1; simp at h1
    have hpy : pi146 prm y = 0 := by
      have := congrArg (pi146 prm) hyx
      rw [map_mul, map_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hx0
    obtain ⟨z, rfl⟩ := exists_nu_of_piS_eq_zero hpy
    rw [mul_comm, mul_nu, nu_eq_zero_iff, R_146.mem_M, map_mul, map_pow, h1, one_pow,
      one_mul] at hyx
    exact hy0 ((nu_eq_zero_iff z).2 hyx)
  · intro h
    refine ⟨nu146 prm 1, R_146.nu_one_ne_zero prm, ?_⟩
    rw [mul_comm]
    exact (mul_nu_one_eq_zero_iff prm x).2 h

open R_146.Torch R_146 in
/-- `zeroDivisors (R_146 prm)` as a set (`R_146_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_146_zeroDivisors_eq (prm : R_146.Param) :
    (zeroDivisors (R_146 prm) : Set (R_146 prm)) =
      {x : R_146 prm | prm.V₁.valuation ((pi146 prm x : R_146.S prm) : F₂tbar) < 1} :=
  Set.ext fun y => R_146_mem_zeroDivisors_iff (x := y)

open R_146.Torch R_146 in
/-- **Singular ideal** of Facchini's torch ring: equal to the zero divisors, `v₁(π x) < 1`.  Every
nonzero ideal contains `ν(1)`, so an annihilator is essential iff it contains `ν(1)`. -/
theorem R_146_mem_singularIdeal_iff (prm : R_146.Param) (x : R_146 prm) :
    x ∈ singularIdeal (R_146 prm) ↔
      prm.V₁.valuation ((pi146 prm x : R_146.S prm) : F₂tbar) < 1 := by
  rw [mem_singularIdeal, ← mul_nu_one_eq_zero_iff]
  constructor
  · intro h
    have hne : leftAnnihilator ({x} : Set (R_146 prm)) ≠ ⊥ := by
      have := h ⊤ top_ne_bot
      rwa [inf_top_eq] at this
    have hmem := R_146.nu_one_mem prm (leftAnnihilator ({x} : Set (R_146 prm))) hne
    rw [mem_leftAnnihilator_singleton] at hmem
    rw [mul_comm]; exact hmem
  · intro h K hK hbot
    have hK1 := R_146.nu_one_mem prm K hK
    have : nu146 prm 1 ∈ leftAnnihilator ({x} : Set (R_146 prm)) ⊓ K :=
      Submodule.mem_inf.mpr ⟨mem_leftAnnihilator_singleton.mpr (by rw [mul_comm]; exact h), hK1⟩
    rw [hbot] at this
    exact R_146.nu_one_ne_zero prm this

open R_146.Torch R_146 in
/-- `singularIdeal (R_146 prm)` as a set (`R_146_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_146_singularIdeal_eq (prm : R_146.Param) :
    (singularIdeal (R_146 prm) : Set (R_146 prm)) =
      {x : R_146 prm | prm.V₁.valuation ((pi146 prm x : R_146.S prm) : F₂tbar) < 1} :=
  Set.ext fun y => R_146_mem_singularIdeal_iff (x := y)

open R_146.Torch R_146.Pair R_146 in
/-- The right singular ideal of the commutative ring `R_146`, read off the left one
(`R_146_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_146_singularIdeal_op_eq (prm : R_146.Param) :
    (singularIdeal (R_146 prm)ᵐᵒᵖ : Set (R_146 prm)ᵐᵒᵖ) = MulOpposite.op ''
      {x : R_146 prm | prm.V₁.valuation ((pi146 prm x : R_146.S prm) : F₂tbar) < 1} :=
  coe_singularIdeal_op_eq _ (R_146_singularIdeal_eq prm)

open R_146.Torch R_146.Pair R_146 in
/-- **Jacobson radical** of Facchini's torch ring: the `x` with `π x` in both maximal ideals
`M₁ ∩ S`, `M₂ ∩ S` of `S`. -/
theorem R_146_mem_jacobson_iff (prm : R_146.Param) (x : R_146 prm) :
    x ∈ Ring.jacobson (R_146 prm) ↔
      prm.V₁.valuation ((pi146 prm x : R_146.S prm) : F₂tbar) < 1 ∧
        prm.V₂.valuation ((pi146 prm x : R_146.S prm) : F₂tbar) < 1 := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  have hmaxV := Ideal.comap_isMaximal_of_surjective (pi146 prm) piS_surjective
    (K := mV prm.V₁ prm.V₂) (H := mV_isMaximal prm.ne_top₁ prm.ne_top₂ (R_146.sumTop prm))
  have hmaxW := Ideal.comap_isMaximal_of_surjective (pi146 prm) piS_surjective
    (K := mW prm.V₁ prm.V₂) (H := mW_isMaximal prm.ne_top₁ prm.ne_top₂ (R_146.sumTop prm))
  constructor
  · intro h
    have key : ∀ Q : Ideal (R_146 prm), Q.IsMaximal → x ∈ Q := by
      intro Q hQ
      by_contra hxQ
      obtain ⟨y, i, hi, hyi⟩ := hQ.exists_inv hxQ
      have hu := h (-y)
      have : 1 + -y * x = i := by rw [← hyi]; ring
      rw [this] at hu
      exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hi hu)
    exact ⟨key _ hmaxV, key _ hmaxW⟩
  · rintro ⟨h1, h2⟩ y
    refine (R_146_mem_units_iff prm _).mpr ?_
    change prm.V₁.valuation ((pi146 prm (1 + y * x) : R_146.S prm) : F₂tbar) = 1 ∧
      prm.V₂.valuation ((pi146 prm (1 + y * x) : R_146.S prm) : F₂tbar) = 1
    have hv : ∀ U : ValuationSubring F₂tbar, (∀ s : R_146.S prm, U.valuation (s : F₂tbar) ≤ 1) →
        U.valuation ((pi146 prm x : R_146.S prm) : F₂tbar) < 1 →
        U.valuation ((pi146 prm (1 + y * x) : R_146.S prm) : F₂tbar) = 1 := by
      intro U hU hx
      have hlt : U.valuation (-(((pi146 prm y : R_146.S prm) : F₂tbar) *
          ((pi146 prm x : R_146.S prm) : F₂tbar))) < 1 := by
        rw [Valuation.map_neg, map_mul]
        calc U.valuation ((pi146 prm y : R_146.S prm) : F₂tbar) *
              U.valuation ((pi146 prm x : R_146.S prm) : F₂tbar)
            ≤ 1 * U.valuation ((pi146 prm x : R_146.S prm) : F₂tbar) := mul_le_mul_left (hU _) _
          _ < 1 := by rwa [one_mul]
      have := val_one_sub_eq_one hlt
      rw [sub_neg_eq_add] at this
      rw [map_add, map_one, map_mul, Subring.coe_add, Subring.coe_one, Subring.coe_mul]
      exact this
    exact ⟨hv prm.V₁ (fun s => (prm.V₁.valuation_le_one_iff _).2 s.property.1) h1,
      hv prm.V₂ (fun s => (prm.V₂.valuation_le_one_iff _).2 s.property.2) h2⟩

open R_146.Torch R_146.Pair R_146 in
/-- `Ring.jacobson (R_146 prm)` as a set (`R_146_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_146_jacobson_eq (prm : R_146.Param) :
    (Ring.jacobson (R_146 prm) : Set (R_146 prm)) =
      {x : R_146 prm | prm.V₁.valuation ((pi146 prm x : R_146.S prm) : F₂tbar) < 1 ∧
        prm.V₂.valuation ((pi146 prm x : R_146.S prm) : F₂tbar) < 1} :=
  Set.ext fun y => R_146_mem_jacobson_iff (x := y)

open R_146.Torch R_146 in
/-- **Socle** of Facchini's torch ring: `ν(V₁) ≅ V₁ ⧸ M₁`, the unique minimal ideal (every nonzero
ideal contains `ν(1)`, and `R·ν(1) = ν(V₁)` because every `y ∈ V₁` is a square modulo `M₁` of an
element of `S`). -/
theorem R_146_mem_socle_iff (prm : R_146.Param) (x : R_146 prm) :
    x ∈ Ring.socle (R_146 prm) ↔ ∃ y : F₂tbar, prm.V₁.valuation y ≤ 1 ∧ x = nu146 prm y := by
  have hatom : IsAtom (Ideal.span {nu146 prm 1} : Ideal (R_146 prm)) := by
    refine ⟨fun h => R_146.nu_one_ne_zero prm ?_, fun J hJ => ?_⟩
    · rw [Ideal.span_singleton_eq_bot] at h; exact h
    · by_contra hJ0
      exact hJ.not_ge ((Ideal.span_singleton_le_iff_mem J).2 (R_146.nu_one_mem prm J hJ0))
  have hset : {p : Ideal (R_146 prm) | IsAtom p} = {Ideal.span {nu146 prm 1}} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hA
      have hle : Ideal.span {nu146 prm 1} ≤ A :=
        (Ideal.span_singleton_le_iff_mem A).2 (R_146.nu_one_mem prm A hA.1)
      exact ((hA.le_iff.mp hle).resolve_left hatom.1).symm
    · rintro rfl; exact hatom
  rw [socle_eq_sSup_atoms, hset, sSup_singleton, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨((pi146 prm r : R_146.S prm) : F₂tbar) ^ 2 * 1, ?_, by rw [nu146, nu146, mul_nu]⟩
    rw [mul_one, map_pow]
    exact pow_le_one₀ zero_le (val₁_le_one prm r)
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs, hsy⟩ :=
      R_146.cyc_aux prm (y := 1) (y' := y) one_ne_zero (by rwa [div_one])
    refine ⟨tau (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2) ⟨s, hs⟩, ?_⟩
    rw [nu146, nu146, tau_mul_nu, ← sub_eq_zero, ← nu_sub, nu_eq_zero_iff]
    exact hsy

open R_146.Torch R_146 in
/-- `Ring.socle (R_146 prm)` as a set (`R_146_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_146_socle_eq (prm : R_146.Param) :
    (Ring.socle (R_146 prm) : Set (R_146 prm)) =
      {x : R_146 prm | ∃ y : F₂tbar, prm.V₁.valuation y ≤ 1 ∧ x = nu146 prm y} :=
  Set.ext fun y => R_146_mem_socle_iff (x := y)

open R_146.Torch R_146.Pair R_146 in
/-- The right socle of the commutative ring `R_146`, read off the left one (`R_146_socle_eq`). -/
@[dart_ring_fact]
theorem R_146_socle_op_eq (prm : R_146.Param) :
    (Ring.socle (R_146 prm)ᵐᵒᵖ : Set (R_146 prm)ᵐᵒᵖ) = MulOpposite.op ''
      {x : R_146 prm | ∃ y : F₂tbar, prm.V₁.valuation y ≤ 1 ∧ x = nu146 prm y} :=
  coe_socle_op_eq _ (R_146_socle_eq prm)

end DartLean
