module

public import DartLean.Slop.Socle.GoodearlBergmanSocle
public import DartLean.Slop.Rings.R_82.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.Slop.Rings.R_82.Socle
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_81.Properties
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.Regular.Vaserstein
public import DartLean.RingProperties.P_52.Def
public import DartLean.Slop.Rings.R_82.GoodearlBergmanUnits

@[expose] public section

/-! # `R_82`: ring-property facts

Proofs of `P_m` facts about `R_82` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open GoodearlBergman

/-! ### `RING_000082` is not prime (`PROP_000009`, **lacks**)

With `e₁ = muV 0 0 : x ↦ x₋₁ t⁻¹` and `e₂ = singleCoeff 0 0 : x ↦ x₀ · 1`, both lie in
`R = R₁ ∩ R₂` (`R₂` with `a = 0`, `n = 1`) and are nonzero.  For `r ∈ R`, `r` preserves `T`, so
`r (e₂ x) = r (x₀ · 1) ∈ T` has vanishing `t⁻¹`-coefficient and `e₁ r e₂ = 0`. -/

namespace R_82

variable (F : Type*) [Field F]

/-- `e₂ : x ↦ (coefficient of `t⁰` in `x`) · 1`. -/
noncomputable def e2 : E F := singleCoeff F 0 0

variable {F}

theorem e2_apply (x : K F) : e2 F x = HahnSeries.single 0 (x.coeff 0) := rfl

theorem e2_mem_R1 : e2 F ∈ R1 F := by
  refine ⟨fun y hy => ?_, fun y _ => ?_⟩
  · have h0 : y.coeff 0 = 0 := (mem_V_iff.1 hy) 0 le_rfl
    rw [e2_apply, h0, HahnSeries.single_eq_zero]
    exact Submodule.zero_mem _
  · rw [e2_apply, mem_Tge]
    intro i hi
    rw [HahnSeries.coeff_single_of_ne (by omega)]

theorem e2_isR2At : IsR2At (e2 F) 0 1 := by
  refine ⟨one_pos, fun y hy => ?_, fun y => ?_⟩
  · have h0 : y.coeff 0 = 0 := hy 0 (by omega)
    rw [e2_apply, h0, HahnSeries.single_eq_zero, zero_mul]
  · rw [e2_apply, zero_mul, sub_zero, mem_Tge]
    intro i hi
    rw [HahnSeries.coeff_single_of_ne (by omega)]

theorem e2_mem_Rsub : e2 F ∈ Rsub F := ⟨e2_mem_R1, _, _, e2_isR2At⟩

theorem e2_ne_zero : e2 F ≠ 0 := by
  intro h
  have hz : e2 F (HahnSeries.single 0 (1 : F)) = 0 := by rw [h]; rfl
  rw [e2_apply, HahnSeries.coeff_single_same] at hz
  have := congrArg (fun s : K F => s.coeff 0) hz
  simp at this

theorem muV_mul_mul_e2 {r : E F} (hr : r ∈ R1 F) : muV F 0 0 * r * e2 F = 0 := by
  refine LinearMap.ext fun x => ?_
  have hmem : r (e2 F x) ∈ Tge F 0 := by
    apply hr.2
    rw [e2_apply, mem_Tge]
    intro i hi
    rw [HahnSeries.coeff_single_of_ne (by omega)]
  have h0 : (r (e2 F x)).coeff (-(((0 : ℕ) : ℤ) + 1)) = 0 := hmem _ (by omega)
  change muV F 0 0 (r (e2 F x)) = 0
  rw [muV_apply, h0, HahnSeries.single_eq_zero]

end R_82

@[dart_ring_property]
theorem not_P_9_R_82 (prm : R_82.Param.{u}) : ¬ P_9 (R_82 prm) := by
  intro h
  rcases h ⟨muV (F_82 prm) 0 0, muV_mem_Rsub 0 0⟩ ⟨R_82.e2 (F_82 prm), R_82.e2_mem_Rsub⟩
      (fun r => Subtype.ext (R_82.muV_mul_mul_e2 r.property.1)) with h1 | h1
  · exact muV_ne_zero 0 0 (congrArg Subtype.val h1)
  · exact R_82.e2_ne_zero (congrArg Subtype.val h1)

end

section

/-- **`PROP_000014` ("von Neumann regular") holds for `RING_000082`** — Goodearl, *Von Neumann
Regular Rings*, Example 5.12, p. 54 ("There exists a unit-regular ring `Q` with a **regular**
subring `R` which is not unit-regular").

`R_82 prm = ↥(Rsub (F_82 prm))` is `R = R₁ ∩ R₂`, and the proof is
`GoodearlBergman.isVonNeumannRegular_Rsub`: `ψ : R → K` is a surjective ring map onto the field
`K = F((t))` (surjective because `GoodearlBergman.mulSplit a ∈ R` has `ψ = a` for every `a`), and
every element of its kernel has finite rank and admits a quasi-inverse back inside `R`.  See
`DartLean/Slop/Regular/GoodearlBergmanRegular.lean`.

Goodearl himself factors this through the restriction `θ : R → End_F(T)` and the regularity of
its image `S` (his Example 4.26); the `ψ`-route here shortcuts that, because `ψ` is already onto
all of `K` on `R` itself, and `ker ψ|_R = J ∩ R` is regular for the same reason `ker φ` is regular
in 4.26. -/
@[dart_ring_property]
theorem P_14_R_82 (prm : R_82.Param.{u}) : P_14 (R_82 prm) :=
  GoodearlBergman.isVonNeumannRegular_Rsub (F_82 prm)

end

section

open GoodearlBergman

/-- **`RING_000082` is directly irreducible** (`PROP_000038`).  Its centre is the base field `F`
(`GoodearlBergman.eq_smul_of_mem_center`: a central element commutes with the same-sign rank-one
maps `x ↦ x_d tᶜ`, all of which lie in `R`), and the only idempotent scalars are `0` and `1`. -/
@[dart_ring_property]
theorem P_38_R_82 (prm : R_82.Param.{u}) : P_38 (R_82 prm) := by
  intro e he hc
  let e' : ↥(Rsub (F_82 prm)) := e
  have hcen : e' ∈ Set.center ↥(Rsub (F_82 prm)) :=
    Semigroup.mem_center_iff.mpr fun g => (hc g).symm
  obtain ⟨μ, hμ⟩ := eq_smul_of_mem_center hcen
  have hμ2 : μ * μ = μ := by
    have h1 := LinearMap.congr_fun (congrArg Subtype.val he.eq) (1 : K (F_82 prm))
    change (e' : E (F_82 prm)) ((e' : E (F_82 prm)) 1) = (e' : E (F_82 prm)) 1 at h1
    rw [hμ, hμ, smul_smul] at h1
    have h2 := congrArg (fun s : K (F_82 prm) => s.coeff 0) h1
    simpa using h2
  have hμ01 : μ = 0 ∨ μ = 1 := by
    have : μ * (μ - 1) = 0 := by rw [mul_sub, hμ2, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hμ01 with rfl | rfl
  · left
    exact Subtype.ext (LinearMap.ext fun x => by rw [hμ, zero_smul]; rfl)
  · right
    exact Subtype.ext (LinearMap.ext fun x => by rw [hμ, one_smul]; rfl)

end

section

/-- **`PROP_000042` ("stably finite") holds for `RING_000082`** — Goodearl, *Von Neumann Regular
Rings*, Example 5.12, p. 54, closing sentence of the statement: *"In particular, all `Mₙ(R)` are
directly finite."*

This is exactly Goodearl's own derivation, with no extra content: `R = R₁ ∩ R₂` is a subring of
the unit-regular `Q = R + J` (`R_82_le_R_81`), a unit-regular ring is stably finite
(`P_42_of_P_13`), and stable finiteness passes to subrings
(`IsStablyFiniteRing.of_injective`).

The unit-regularity of `Q` is `P_13_R_81` (`Slop/Rings/R_81/P_13.lean`).  There is no route
avoiding it:
`M_n(R)`'s direct finiteness genuinely comes from `Q`, since the restriction `R → End_F(T)` lands
in Goodearl's *directly infinite* ring `S` of Example 4.26 and so cannot see it. -/
@[dart_ring_property]
theorem P_42_R_82 (prm : R_82.Param.{u}) : P_42 (R_82 prm) := by
  have h81 : IsStablyFiniteRing ↥(GoodearlBergman.Qsub (F_82 prm)) :=
    P_42_of_P_13 (P_13_R_81 prm.toR_81)
  have hinj : Function.Injective (Subring.inclusion (R_82_le_R_81 prm)) := fun a b hab =>
    Subtype.ext (congrArg (fun z : ↥(GoodearlBergman.Qsub (F_82 prm)) => z.val) hab)
  exact IsStablyFiniteRing.of_injective _ hinj

end

section

open GoodearlBergman

/-- **`RING_000082` is not clean** (`PROP_000052`).  `ψ : R → K = F((t))` is a ring map, so an
idempotent `e` has `ψ(e) ∈ {0, 1}`; for `x = mulSplit t⁻¹` (`ψ(x) = t⁻¹`) a decomposition
`x = e + u` would give a unit `u` with `ψ(u) = t⁻¹ - c`, which `psi_ne_tinv_sub` rules out (the
inverse of a unit of `R` cannot have `ψ ∈ tT`, by a dimension count on `T/tᴺT`). -/
@[dart_ring_property]
theorem not_P_52_R_82 (prm : R_82.Param.{u}) : ¬ P_52 (R_82 prm) := by
  intro h0
  set F := F_82 prm
  have h : ∀ a : ↥(Rsub F), ∃ e u : ↥(Rsub F), IsIdempotentElem e ∧ IsUnit u ∧ a = e + u := h0
  obtain ⟨e, u, he, ⟨U, rfl⟩, hx⟩ := h ⟨mulSplit F (tinv F), mulSplit_mem_Rsub _⟩
  have hpe : psiR F e * psiR F e = psiR F e := by rw [← map_mul, he.eq]
  obtain ⟨c, hc⟩ : ∃ c : F, psiR F e = HahnSeries.single 0 c := by
    have : psiR F e * (psiR F e - 1) = 0 := by rw [mul_sub, hpe, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact ⟨0, by rw [h1, HahnSeries.single_eq_zero]⟩
    · exact ⟨1, by rw [sub_eq_zero.mp h1]; rfl⟩
  have hpu : psi ((U : ↥(Rsub F)) : E F) = tinv F - HahnSeries.single 0 c := by
    have := congrArg (psiR F) hx
    rw [(psiR F).map_add, hc, psiR_apply, psi_mulSplit] at this
    rw [← psiR_apply, this]; ring
  exact psi_ne_tinv_sub (U : ↥(Rsub F)).property (↑U⁻¹ : ↥(Rsub F)).property
    (congrArg Subtype.val U.mul_inv) (congrArg Subtype.val U.inv_mul) c hpu

end

section

open GoodearlBergman

/-- **`RING_000082` is left hereditary** (`PROP_000070`).  `R` is von Neumann regular
(`isVonNeumannRegular_Rsub`), `ker ψ` lies in the left socle and `R / ker ψ = F((t))` is a field,
so a left ideal inside `ker ψ` is a direct sum of minimal left ideals `R e`, and any other left
ideal splits as `R e ⊕ (L ∩ R(1 - e))` with `1 - e ∈ ker ψ` (`SocleDiv.p70_left`). -/
@[dart_ring_property]
theorem P_70_left_R_82 (prm : R_82.Param.{u}) : P_70.left (R_82 prm) :=
  SocleDiv.p70_left (A := ↥(Rsub (F_82 prm))) (isVonNeumannRegular_Rsub _)
    (P := fun x => psi (x : E (F_82 prm)) = 0)
    (fun _ => mem_soc_of_psi_eq_zero) R_82.hinv R_82.hmulL R_82.hmulR

end

section

open GoodearlBergman

/-! ### `RING_000082` is not right simple-injective (`PROP_000107`, right side)

With `εᵢ = singleCoeff i i : x ↦ xᵢ tⁱ` (`i ≥ 0`) and `uⱼ = singleCoeff 0 j : x ↦ xⱼ`, the right
ideal `L = Σ εᵢ R` carries the left-multiplication map `f(x) = Σⱼ uⱼ x` (a finite sum on each
element, since `uⱼ εᵢ = 0` for `j ≠ i`), with `f(εᵢ) = singleCoeff 0 i`.  Its image is the minimal
right ideal `ε₀ R` (`ε₀ = 1 ⊗ coeff₀` is a good rank-one map).  An extension would be left
multiplication by some `c ∈ R` with `c εᵢ = singleCoeff 0 i`, i.e. `c(tⁱ) = 1` for all `i ≥ 0`; but
`c = a` on `tᴺT` (`R₂`), and `a tᴺ = a tᴺ⁺¹ = 1` is impossible.  The generic engine is
`R_142.not_P_107` (from `RING_000142`), applied to `Rᵐᵒᵖ`. -/

namespace R_82

variable {F : Type*} [Field F]

theorem sc_mem (i j : ℕ) : singleCoeff F i j ∈ Rsub F :=
  singleCoeff_mem_Rsub (Or.inr ⟨by omega, by omega⟩)

/-- `x ↦ xⱼ tⁱ` as an element of `R`. -/
noncomputable def sc (i j : ℕ) : Rsub F := ⟨singleCoeff F i j, sc_mem i j⟩

theorem sc_mul (i j k l : ℕ) : (sc j i : Rsub F) * sc k l = if i = k then sc j l else 0 := by
  apply Subtype.ext
  change singleCoeff F j i * singleCoeff F k l = _
  rw [singleCoeff_mul]
  by_cases h : i = k
  · rw [ite_eq_left (by exact_mod_cast h), ite_eq_left h]; rfl
  · rw [ite_eq_right (by exact_mod_cast h), ite_eq_right h]; rfl

theorem good_sc00 : Good (singleCoeff F 0 0) := by
  refine ⟨HahnSeries.single 0 1, HahnSeries.coeff.linearMap (R := F) (V := F) (Γ := ℤ) 0,
    LinearMap.ext fun x => ?_, Or.inr ⟨single_mem_Tge 0, ?_⟩⟩
  · rw [singleCoeff_apply, LinearMap.smulRight_apply, single_eq_coeff_smul_single_one]; rfl
  · have := isTfun_coeff (F := F) (k := 0) le_rfl 1
    rwa [one_smul] at this

end R_82

open R_82 MulOpposite in
/-- **`RING_000082` is not right simple-injective.** -/
@[dart_ring_property]
theorem not_P_107_right_R_82 (prm : R_82.Param.{u}) : ¬ P_107.right (R_82 prm) := by
  set F := F_82 prm
  change ¬ P_107.left (↥(Rsub F))ᵐᵒᵖ
  refine R_142.not_P_107 (fun i : ℕ => op (sc i i : Rsub F)) (fun j : ℕ => op (sc 0 j : Rsub F))
    (op (sc 0 0)) (fun j => ?_) ?_ (fun i => op (sc 0 i)) (fun i => ⟨i + 1, fun j hj => ?_, ?_⟩)
    0 rfl ?_
  · rw [← op_mul, sc_mul, ite_eq_left rfl]
  · rw [isSimpleModule_iff_isAtom]
    exact good_sc00.isAtom_right (fun h => by
      have := LinearMap.congr_fun h (HahnSeries.single 0 1)
      rw [singleCoeff_apply, HahnSeries.coeff_single_same] at this
      simpa using congrArg (fun s : K F => s.coeff 0) this)
  · rw [← op_mul, sc_mul, ite_eq_right (by omega), op_zero]
  · rw [Finset.sum_eq_single i]
    · rw [← op_mul, sc_mul, ite_eq_left rfl]
    · intro j _ hj
      rw [← op_mul, sc_mul, ite_eq_right hj, op_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) h
  · intro c
    by_contra hall
    push Not at hall
    -- `c (tⁱ) = 1` for every `i ≥ 0`
    have hci : ∀ i : ℕ, (c.unop : E F) (HahnSeries.single (i : ℤ) 1) = 1 := by
      intro i
      have h1 := congrArg (fun z : (↥(Rsub F))ᵐᵒᵖ => ((z.unop : Rsub F) : E F)
        (HahnSeries.single (i : ℤ) 1)) (hall i)
      simp only [unop_mul, unop_op] at h1
      change (c.unop : E F) (singleCoeff F i i (HahnSeries.single (i : ℤ) 1)) =
        singleCoeff F 0 i (HahnSeries.single (i : ℤ) 1) at h1
      rw [singleCoeff_single, singleCoeff_apply, HahnSeries.coeff_single_same] at h1
      exact h1
    obtain ⟨a, n, hn, hcn, -⟩ := c.unop.property.2
    have h1 := hcn _ (single_mem_Tge n)
    have h2 := hcn (HahnSeries.single (n + 1) 1) (Tge_antitone (by omega) (single_mem_Tge _))
    rw [show n = ((n.toNat : ℕ) : ℤ) by omega, hci] at h1
    rw [show n + 1 = ((n.toNat + 1 : ℕ) : ℤ) by omega, hci] at h2
    -- `a tᴺ = 1 = a tᴺ⁺¹`, so `t = 1`
    have h3 : a * HahnSeries.single ((n.toNat : ℕ) : ℤ) 1 * (t F - 1) = 0 := by
      rw [mul_sub, mul_one, mul_assoc, t, HahnSeries.single_mul_single, one_mul, ← h1]
      rw [show ((n.toNat : ℕ) : ℤ) + 1 = ((n.toNat + 1 : ℕ) : ℤ) by push_cast; ring, ← h2,
        sub_self]
    rw [← h1, one_mul, sub_eq_zero] at h3
    have := congrArg (fun s : K F => s.coeff 0) h3
    simp [t] at this

end

section

open GoodearlBergman

/-! ### `RING_000082` is not compressible (`PROP_000144`)

With `e₁ = muV 0 0 : x ↦ x₋₁ t⁻¹` and `e₂ = singleCoeff 0 0 : x ↦ x₀`
(orthogonal idempotents of `R`) and `e = e₁ + e₂`: every `r ∈ R` preserves `V` and `T`, so
`e₁ r e₂ = e₂ r e₁ = 0`, whence `e₁ (e r e) = e₁ r e₁ = (e r e) e₁` and `e₁ ∈ Z(eRe)`.  But
`Z(R) = F` (`GoodearlBergman.eq_smul_of_mem_center`), so `e Z(R) e = F e`, and `e₁ = μ e` is
impossible (evaluate at `1` and at `t⁻¹`). -/

namespace R_82

variable {F : Type*} [Field F]

theorem e2_mul_mul_muV {r : E F} (hr : r ∈ R1 F) : R_82.e2 F * r * muV F 0 0 = 0 := by
  refine LinearMap.ext fun x => ?_
  have hmem : r (muV F 0 0 x) ∈ V F := hr.1 _ (muV_mapsTo_V 0 0 x)
  have h0 : (r (muV F 0 0 x)).coeff 0 = 0 := (mem_V_iff.mp hmem) 0 le_rfl
  change R_82.e2 F (r (muV F 0 0 x)) = 0
  rw [R_82.e2_apply, h0, HahnSeries.single_eq_zero]

theorem muV_mul_muV : muV F 0 0 * muV F 0 0 = muV F 0 0 := by
  rw [muV_mul]; simp

theorem e2_mul_e2 : R_82.e2 F * R_82.e2 F = R_82.e2 F := by
  refine LinearMap.ext fun x => ?_
  change R_82.e2 F (R_82.e2 F x) = R_82.e2 F x
  rw [R_82.e2_apply, R_82.e2_apply, HahnSeries.coeff_single_same]

theorem muV_mul_e2 : muV F 0 0 * R_82.e2 F = 0 := by
  have := R_82.muV_mul_mul_e2 (F := F) (r := 1) (R1 F).one_mem
  rwa [mul_one] at this

theorem e2_mul_muV : R_82.e2 F * muV F 0 0 = 0 := by
  have := e2_mul_mul_muV (F := F) (r := 1) (R1 F).one_mem
  rwa [mul_one] at this

end R_82

open R_82 in
/-- **`RING_000082` is not compressible.** -/
@[dart_ring_property]
theorem not_P_144_R_82 (prm : R_82.Param.{u}) : ¬ P_144 (R_82 prm) := by
  intro h0
  set F := F_82 prm
  have h : P_144 ↥(Rsub F) := h0
  let e1 : ↥(Rsub F) := ⟨muV F 0 0, muV_mem_Rsub 0 0⟩
  let e2 : ↥(Rsub F) := ⟨R_82.e2 F, R_82.e2_mem_Rsub⟩
  have h11 : e1 * e1 = e1 := Subtype.ext muV_mul_muV
  have h22 : e2 * e2 = e2 := Subtype.ext e2_mul_e2
  have h12 : e1 * e2 = 0 := Subtype.ext muV_mul_e2
  have h21 : e2 * e1 = 0 := Subtype.ext e2_mul_muV
  have h1r2 : ∀ r : ↥(Rsub F), e1 * r * e2 = 0 := fun r => Subtype.ext (R_82.muV_mul_mul_e2 r.property.1)
  have h2r1 : ∀ r : ↥(Rsub F), e2 * r * e1 = 0 := fun r => Subtype.ext (e2_mul_mul_muV r.property.1)
  set e := e1 + e2 with he_def
  have he1 : e * e1 = e1 := by rw [add_mul, h11, h21, add_zero]
  have he1' : e1 * e = e1 := by rw [mul_add, h11, h12, add_zero]
  have he : IsIdempotentElem e := by
    unfold IsIdempotentElem
    rw [he_def, add_mul, mul_add, mul_add, h11, h12, h21, h22, zero_add, add_zero]
  have hmem : e1 ∈ cornerCenter e := by
    refine ⟨⟨e1, by dsimp only; rw [he1, he1']⟩, ?_⟩
    rintro _ ⟨r, rfl⟩
    have hA : e1 * (e * r * e) = e1 * r * e1 := by
      rw [← mul_assoc, ← mul_assoc, he1', he_def, mul_add, h1r2, add_zero]
    have hB : e * r * e * e1 = e1 * r * e1 := by
      rw [mul_assoc, he1, he_def, add_mul, add_mul, h2r1, add_zero]
    rw [hA, hB]
  rw [h e he] at hmem
  obtain ⟨z, hz, hze⟩ := hmem
  simp only at hze
  obtain ⟨μ, hμ⟩ := eq_smul_of_mem_center (F := F) (z := z) hz
  -- `e z e = μ e` as maps
  have hval : ∀ x : K F, ((e * z * e : ↥(Rsub F)) : E F) x = μ • ((e : ↥(Rsub F)) : E F) x := by
    intro x
    change (e : E F) ((z : E F) ((e : E F) x)) = _
    rw [hμ, map_smul]
    have := LinearMap.congr_fun (congrArg Subtype.val he.eq) x
    change (e : E F) ((e : E F) x) = (e : E F) x at this
    rw [this]
  have hev : ∀ x : K F, ((e : ↥(Rsub F)) : E F) x = muV F 0 0 x + R_82.e2 F x := fun _ => rfl
  rw [hze] at hval
  -- at `1`
  have h1 := hval (HahnSeries.single 0 1)
  rw [hev, muV_apply, R_82.e2_apply] at h1
  change muV F 0 0 (HahnSeries.single 0 1) = _ at h1
  rw [muV_apply] at h1
  simp only [HahnSeries.coeff_single_same, Nat.cast_zero, zero_add,
    HahnSeries.coeff_single_of_ne (show (-1 : ℤ) ≠ 0 by omega), HahnSeries.single_eq_zero,
    zero_add] at h1
  have hμ0 : μ = 0 := by
    have := congrArg (fun s : K F => s.coeff 0) h1
    simpa using this.symm
  -- at `t⁻¹`
  have h2 := hval (HahnSeries.single (-1) 1)
  change muV F 0 0 (HahnSeries.single (-1) 1) = _ at h2
  rw [hμ0, zero_smul, muV_apply] at h2
  have := congrArg (fun s : K F => s.coeff (-1)) h2
  simp at this

end

section

open GoodearlBergman

/-- **`RING_000082` is a left max ring** (`PROP_000148`): the `CornerChain` criterion with `0 < ker
ψ < R`.  `ker ψ` (the finite-rank elements) is a sum of minimal left ideals generated by rank-one
maps (`GoodearlBergman.mem_soc_of_psi_eq_zero`), and `R / ker ψ = F((t))` is a field
(`SocleDiv.p148_left`). -/
@[dart_ring_property]
theorem P_148_left_R_82 (prm : R_82.Param.{u}) : P_148.left (R_82 prm) :=
  SocleDiv.p148_left (A := ↥(Rsub (F_82 prm))) (P := fun x => psi (x : E (F_82 prm)) = 0)
    (fun _ => mem_soc_of_psi_eq_zero) R_82.hinv

end

section

universe u

/-- `RING_000082` is not countable: `ψ` maps it onto `F((t))` (`psiR_surjective`), which is
uncountable. -/
@[dart_ring_property]
theorem not_P_149_R_82 (prm : R_82.Param.{u}) : ¬ P_149 (R_82 prm) := by
  intro h
  have hc : Countable ↥(GoodearlBergman.Rsub (F_82 prm)) := h
  exact not_countable_hahnSeries_int (F_82 prm) ((GoodearlBergman.psiR_surjective).countable)

end

section

open GoodearlBergman

/-- **`RING_000082` is involutive** (`PROP_000163`): the adjoint for the residue pairing
`⟨f, g⟩ = res(f g)` on `F((t))` preserves `R = R₁ ∩ R₂` and is an involutive anti-automorphism
(`GoodearlBergman.starRingRsub`). -/
@[dart_ring_property]
theorem P_163_R_82 (prm : R_82.Param.{u}) : P_163 (R_82 prm) :=
  ⟨starRingRsub⟩

end

end DartLean
