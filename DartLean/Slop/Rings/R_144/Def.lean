module

public import DartLean.Slop.Valuation.KaplanskyAlgClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

/-!
# `RING_000144` — Osofsky's Type I ring

DART: *Start with the ring of power series of the form `∑ a_α x^α` where `a_α ∈ ℂ` and `α` ranges
over a well-founded set of nonnegative rationals.  Within the field of fractions of this ring, it
can be shown there are `n` pairwise independent maximal valuation rings `D_i`.  The ring is
`R = ⋂_{i=1}^n D_i`.  For this ring we use `n = 2`.*

Source: T. S. Shores and R. Wiegand, *Rings whose finitely generated modules are direct sums of
cyclics*, J. Algebra **32** (1974), no. 1, 152–172, Theorem 4.3 and Example 4.4, p. 165–166.  The
ring is due to Barbara Osofsky; her construction never appeared in print, and Shores–Wiegand
reproduce it with her permission.

## The construction, as formalized here

* `F144 = HahnSeries ℚ ℂ` is the field of fractions in question: a Hahn series over a
  `LinearOrderedAddCommGroup` already has well-ordered support, so Mathlib's `HahnSeries ℚ ℂ`
  *is* `ℂ((x^ℚ))` on the nose (`HahnSeries.instField`).
* `D144₁` is the canonical valuation subring `{f | 0 ≤ v f}` for `v = HahnSeries.addVal`.
* `x144 = single 1 1` is the series variable; it is a nonzero element of the minimal nonzero prime
  of `D144₁` (the value group `ℚ` has no proper convex subgroup, so `D144₁` has rank one).
* `x144` and `1 - x144` are both transcendental over `ℂ` (they are not in `ℂ` and `ℂ` is
  algebraically closed), so — `F144` being algebraically closed — extending `{x144}` and
  `{1 - x144}` to transcendence bases of `F144/ℂ` produces `ℂ`-automorphisms `φ` with
  `φ x144 = 1 - x144` (`exists_ringEquiv_of_transcendental`).  There are many, and Shores–Wiegand
  take any one, so **`φ` is the family parameter** `R_144.Param` (`phi144 prm`); every fact about
  `R_144 prm` is proved for every `prm`.
* `D144₂ prm = φ (D144₁)`, and **`R_144 prm = D144₁ ∩ D144₂ prm`**.

## Fidelity to DaRT's description

DaRT only says "`n` pairwise independent maximal valuation rings `D_i`" of `F`.  Taken literally
that family is wider than Shores–Wiegand's construction formalized here, and not all of it has
the same data: `F` is abstractly isomorphic (Steinitz: algebraically closed, characteristic `0`,
cardinality `𝔠`) to `ℂ((x^{ℚ×ℚ}))`, so `F` also carries rank-2 maximal valuation rings, and the
intersection of two independent ones has Krull dimension `2`, not `1`.  The family here is
Shores–Wiegand's (Theorem 4.3 / Example 4.4: `D₁` the canonical valuation ring, value group `ℚ`,
`D₂ = φ(D₁)` for a `ℂ`-automorphism `φ` with `φ(x) = 1 - x`), with the element `x` of the maximal
ideal of `D₁` fixed to the series variable (see `docs/definition_deviations.md`).

## What is proved here and what is not

Everything is proved, including the classical input `F144_isAlgClosed` — Shores–Wiegand's own first step
in the proof of their Theorem 4.3 — which is proved in `DartLean/Slop/Valuation/HahnAlgClosed.lean`.
In particular the two key *concrete* facts are proved directly, with no valuation theory beyond
the definition:

* `x144` and `1 - x144` both lie in `R_144` and **neither is a unit**
  (`R_144_x_not_isUnit`, `R_144_one_sub_x_not_isUnit`), while `x144 + (1 - x144) = 1`.  So
  `R_144` is not local — DART's `PROP_000023 = false` — and it has at least two maximal ideals.

Maximality (linear compactness) of `D144₁` is in `DartLean/Slop/Rings/R_144/Maximal.lean`.
-/

noncomputable section

namespace DartLean

open HahnSeries

/-- **Osofsky's ambient field** `F = ℂ((x^ℚ))`: Hahn series with rational exponents and complex
coefficients.  Supports of Hahn series are well-ordered by definition, so this is literally
DART's "field of fractions of the ring of power series `∑ a_α x^α`, `α` a well-ordered set of
nonnegative rationals". -/
abbrev F144 : Type := HahnSeries ℚ ℂ

/-- The canonical additive valuation on `F144`, with value group `ℚ`. -/
abbrev v144 : AddValuation F144 (WithTop ℚ) := HahnSeries.addVal ℚ ℂ

/-- The series variable `x`. -/
def x144 : F144 := HahnSeries.single (1 : ℚ) (1 : ℂ)

theorem x144_ne_zero : x144 ≠ 0 := by
  simp [x144]

@[simp] theorem v144_x144 : v144 x144 = ((1 : ℚ) : WithTop ℚ) := by
  rw [HahnSeries.addVal_apply_of_ne x144_ne_zero]
  congr 1
  exact HahnSeries.order_single one_ne_zero

@[simp] theorem v144_x144_inv : v144 x144⁻¹ = ((-1 : ℚ) : WithTop ℚ) := by
  have h : (x144)⁻¹ = HahnSeries.single (-1 : ℚ) (1 : ℂ) := by
    simp [x144]
  rw [h, HahnSeries.addVal_apply_of_ne (by simp)]
  congr 1
  exact HahnSeries.order_single one_ne_zero

/-- **The canonical valuation ring** `D₁ = {f | v f ≥ 0}` of `F144`. -/
def D144₁ : ValuationSubring F144 where
  carrier := {f | 0 ≤ v144 f}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    exact le_trans (le_min ha hb) (AddValuation.map_add _ _ _)
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simpa using ha
  mem_or_inv_mem' := by
    intro f
    rcases eq_or_ne f 0 with rfl | hf
    · left; simp
    have h1 : v144 f + v144 f⁻¹ = 0 := by
      rw [← AddValuation.map_mul, mul_inv_cancel₀ hf, AddValuation.map_one]
    rcases le_total 0 (v144 f) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      calc (0 : WithTop ℚ) = v144 f + v144 f⁻¹ := h1.symm
        _ ≤ 0 + v144 f⁻¹ := by gcongr
        _ = v144 f⁻¹ := zero_add _

@[simp] theorem mem_D144₁ (f : F144) : f ∈ D144₁ ↔ 0 ≤ v144 f := Iff.rfl

theorem x144_mem_D144₁ : x144 ∈ D144₁ := by
  rw [mem_D144₁, v144_x144]
  exact_mod_cast (zero_le_one : (0:ℚ) ≤ 1)

theorem x144_inv_notMem_D144₁ : x144⁻¹ ∉ D144₁ := by
  rw [mem_D144₁, v144_x144_inv]
  intro h
  have : (0:ℚ) ≤ -1 := by exact_mod_cast h
  linarith

/-! ### `x` and `1 - x` are transcendental over `ℂ` -/

theorem algebraMap_ne_x144 (c : ℂ) : algebraMap ℂ F144 c ≠ x144 := by
  intro h
  have := congrArg (fun f : F144 => f.coeff 1) h
  rw [HahnSeries.algebraMap_apply] at this
  simp [x144, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne] at this

theorem x144_transcendental : Transcendental ℂ x144 :=
  transcendental_of_forall_ne algebraMap_ne_x144

theorem one_sub_x144_transcendental : Transcendental ℂ (1 - x144) := by
  refine transcendental_of_forall_ne fun c h => algebraMap_ne_x144 (1 - c) ?_
  rw [map_sub, map_one, h]
  ring

/-! ### The algebraic closedness of `F144` -/

/-- **`F = ℂ((x^ℚ))` is algebraically closed.**  This is the first step of the proof of
Shores–Wiegand's Theorem 4.3 (J. Algebra **32** (1974), p. 165).  It is proved in
`DartLean/Slop/Valuation/KaplanskyAlgClosed.lean` in the general, characteristic-free form "`k((Γ))` is
algebraically closed for `Γ` a divisible linearly ordered abelian group and `k` algebraically
closed" (Kaplansky, *Maximal fields with valuations*, Duke Math. J. **9** (1942), Theorem 5), via
the congruence form of maximality (`Torch.IsMaximalCongruence`) rather than Newton-polygon
induction; this drops the `CharZero`/`Archimedean` hypotheses that the older
`DartLean/Slop/Valuation/HahnAlgClosed.lean` needed, though `F144`'s `k = ℂ` and `Γ = ℚ` satisfy both anyway.
-/
theorem F144_isAlgClosed : IsAlgClosed F144 :=
  KaplanskyAlgClosed.isAlgClosed_hahnSeries_rat

/-! ### The automorphisms `φ` with `φ x = 1 - x`: the parameter -/

theorem exists_phi144 : ∃ φ : F144 ≃+* F144,
    φ x144 = 1 - x144 ∧ ∀ c : ℂ, φ (algebraMap ℂ F144 c) = algebraMap ℂ F144 c := by
  have := F144_isAlgClosed
  exact exists_ringEquiv_of_transcendental x144_transcendental one_sub_x144_transcendental

/-- **The parameter of `RING_000144`**: Shores–Wiegand's automorphism `φ`.

Shores–Wiegand (Theorem 4.3, `n = 2`) build `D₂ = φ(D₁)` from *any* `ℂ`-automorphism `φ` of `F`
with `φ(x) = 1 - x`, obtained by matching a transcendence basis through `x` with one through
`1 - x`; nothing singles out one such `φ`, so every one of them is a member of the family and every
fact about `R_144` is proved for all of them.  (No such `φ` is an involution: by Artin–Schreier an
automorphism of finite order `> 1` of an algebraically closed field has a real closed fixed field,
which cannot contain `ℂ`.)  The family is closed under `φ ↦ φ⁻¹` (`R_144.Param.symm`), which swaps
the roles of `D₁` and `D₂` (`R_144.swapEquiv`). -/
structure R_144.Param where
  /-- The automorphism `φ` of `F = ℂ((x^ℚ))`. -/
  φ : F144 ≃+* F144
  φ_x : φ x144 = 1 - x144
  φ_algebraMap : ∀ c : ℂ, φ (algebraMap ℂ F144 c) = algebraMap ℂ F144 c

/-- Vacuity guard: such an automorphism exists (`F144` is algebraically closed). -/
instance R_144.Param.nonempty : Nonempty R_144.Param :=
  let ⟨φ, h1, h2⟩ := exists_phi144; ⟨⟨φ, h1, h2⟩⟩

/-- One member of the family, for existence statements (a witness, not a canonical choice). -/
noncomputable def R_144.Param.default : R_144.Param := Classical.choice R_144.Param.nonempty

noncomputable instance R_144.Param.instInhabited : Inhabited R_144.Param := ⟨R_144.Param.default⟩

variable {prm : R_144.Param}

/-- The automorphism `φ` of the parameter. -/
def phi144 (prm : R_144.Param) : F144 ≃+* F144 := prm.φ

theorem phi144_x144 : phi144 prm x144 = 1 - x144 := prm.φ_x

theorem phi144_algebraMap (c : ℂ) : phi144 prm (algebraMap ℂ F144 c) = algebraMap ℂ F144
    c := prm.φ_algebraMap c

theorem phi144_symm_x144 : (phi144 prm).symm x144 = 1 - x144 := by
  have h : (phi144 prm).symm (1 - x144) = x144 := by
    rw [← phi144_x144, (phi144 prm).symm_apply_apply]
  rw [map_sub, map_one] at h
  linear_combination -h

theorem phi144_symm_one_sub_x144 : (phi144 prm).symm (1 - x144) = x144 := by
  rw [← phi144_x144, (phi144 prm).symm_apply_apply]

/-- The inverse automorphism `φ⁻¹` is again a parameter: it also sends `x` to `1 - x`. -/
def R_144.Param.symm (prm : R_144.Param) : R_144.Param where
  φ := prm.φ.symm
  φ_x := phi144_symm_x144 (prm := prm)
  φ_algebraMap c := (RingEquiv.symm_apply_eq prm.φ).mpr (prm.φ_algebraMap c).symm

/-- **The second valuation ring** `D₂ = φ(D₁)`, presented as `φ⁻¹ ⁻¹' D₁`. -/
def D144₂ (prm : R_144.Param) : ValuationSubring F144 := D144₁.comap ((phi144 prm).symm : F144 →+*
    F144)

@[simp] theorem mem_D144₂ (f : F144) : f ∈ D144₂ prm ↔ (phi144 prm).symm f ∈ D144₁ := Iff.rfl

theorem one_sub_x144_mem_D144₁ : 1 - x144 ∈ D144₁ :=
  sub_mem (one_mem _) x144_mem_D144₁

theorem x144_mem_D144₂ : x144 ∈ D144₂ prm := by
  rw [mem_D144₂, phi144_symm_x144]
  exact one_sub_x144_mem_D144₁

theorem one_sub_x144_mem_D144₂ : 1 - x144 ∈ D144₂ prm := by
  rw [mem_D144₂, phi144_symm_one_sub_x144]
  exact x144_mem_D144₁

theorem one_sub_x144_inv_notMem_D144₂ : (1 - x144)⁻¹ ∉ D144₂ prm := by
  rw [mem_D144₂, map_inv₀, phi144_symm_one_sub_x144]
  exact x144_inv_notMem_D144₁

/-! ### The ring -/

/-- **`RING_000144`** — Osofsky's Type I ring `D₁ ∩ D₂`, the intersection of two independent
maximal valuation rings of `ℂ((x^ℚ))`. -/
@[implicit_reducible]
def R_144 (prm : R_144.Param) : Type := ↥(D144₁.toSubring ⊓ (D144₂ prm).toSubring)

instance : CommRing (R_144 prm) := by unfold R_144; infer_instance

instance : Nontrivial (R_144 prm) := by unfold R_144; infer_instance

instance : IsDomain (R_144 prm) := by unfold R_144; infer_instance

theorem mem_R_144 (f : F144) :
    f ∈ (D144₁.toSubring ⊓ (D144₂ prm).toSubring) ↔ f ∈ D144₁ ∧ f ∈ D144₂ prm := Iff.rfl

/-- The series variable, as an element of `R_144`. -/
def x_R144 (prm : R_144.Param) : R_144 prm := ⟨x144, ⟨x144_mem_D144₁, x144_mem_D144₂⟩⟩

/-- `1 - x`, as an element of `R_144`. -/
def y_R144 (prm : R_144.Param) : R_144 prm := ⟨1 - x144, ⟨one_sub_x144_mem_D144₁,
    one_sub_x144_mem_D144₂⟩⟩

theorem x_add_y_R144 : x_R144 prm + y_R144 prm = 1 := by
  apply Subtype.ext
  change x144 + (1 - x144) = 1
  ring

/-- In a subring of a field, a unit has its inverse inside the subring. -/
theorem inv_mem_of_isUnit_subring {S : Subring F144} {a : S} (h : IsUnit a) :
    (a : F144)⁻¹ ∈ S := by
  obtain ⟨u, hu⟩ := h
  have h1 : (u.val : F144) * (u.inv : F144) = 1 := by
    exact_mod_cast congrArg (Subtype.val) u.val_inv
  have ha : (a : F144) ≠ 0 := by
    rw [← hu]
    intro hz
    have : (u.val : F144) * (u.inv : F144) = 0 := by rw [hz]; ring
    rw [h1] at this
    exact one_ne_zero this
  have : (a : F144)⁻¹ = (u.inv : F144) := by
    rw [← hu] at ha ⊢
    field_simp
    exact h1.symm
  rw [this]
  exact u.inv.property

theorem R_144_x_not_isUnit : ¬ IsUnit (x_R144 prm) := by
  intro h
  exact x144_inv_notMem_D144₁ (inv_mem_of_isUnit_subring (S := D144₁.toSubring ⊓
      (D144₂ prm).toSubring)
    h).1

theorem R_144_one_sub_x_not_isUnit : ¬ IsUnit (y_R144 prm) := by
  intro h
  exact one_sub_x144_inv_notMem_D144₂
    (inv_mem_of_isUnit_subring (S := D144₁.toSubring ⊓ (D144₂ prm).toSubring) h).2

/-- **`R_144` is not local** (DART's `PROP_000023 = false`): `x` and `1 - x` are two nonunits
summing to `1`. -/
theorem R_144_not_isLocalRing : ¬ IsLocalRing (R_144 prm) := by
  intro h
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (x_add_y_R144 (prm := prm)) with h1 | h1
  · exact R_144_x_not_isUnit h1
  · exact R_144_one_sub_x_not_isUnit h1

/-! ### The maximal ideal `M₁ ∩ R_144`, with residue field `ℂ` -/

/-- The inclusion of `R_144` in the ambient field `F144`. -/
def incl144 (prm : R_144.Param) : R_144 prm →+* F144 := Subring.subtype (D144₁.toSubring ⊓
    (D144₂ prm).toSubring)

@[simp] theorem incl144_mk (f : F144) (h) : incl144 prm ⟨f, h⟩ = f := rfl

theorem incl144_injective : Function.Injective (incl144 prm) := Subtype.val_injective

theorem incl144_mem_D144₁ (f : R_144 prm) : incl144 prm f ∈ D144₁ := (Subtype.property f).1

theorem incl144_mem_D144₂ (f : R_144 prm) : incl144 prm f ∈ D144₂ prm := (Subtype.property f).2

theorem v144_nonneg_of_mem (f : R_144 prm) : 0 ≤ v144 (incl144 prm f) := incl144_mem_D144₁ f

theorem algebraMap_mem_D144₁ (c : ℂ) : algebraMap ℂ F144 c ∈ D144₁ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hne : algebraMap ℂ F144 c ≠ 0 := by
      rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply]
      simpa using hc
    rw [mem_D144₁, HahnSeries.addVal_apply_of_ne hne, HahnSeries.algebraMap_apply,
      HahnSeries.C_apply, HahnSeries.order_single (by simpa using hc)]
    exact le_rfl

theorem phi144_symm_algebraMap (c : ℂ) :
    (phi144 prm).symm (algebraMap ℂ F144 c) = algebraMap ℂ F144 c :=
  (RingEquiv.symm_apply_eq (phi144 prm)).mpr (phi144_algebraMap c).symm

theorem algebraMap_mem_D144₂ (c : ℂ) : algebraMap ℂ F144 c ∈ D144₂ prm := by
  rw [mem_D144₂, phi144_symm_algebraMap]
  exact algebraMap_mem_D144₁ c

/-- `ℂ ⊆ R_144`: the coefficient field sits inside the intersection, because `φ` is a
`ℂ`-automorphism. -/
def c_R144 (prm : R_144.Param) (c : ℂ) : R_144 prm :=
  ⟨algebraMap ℂ F144 c, ⟨algebraMap_mem_D144₁ c, algebraMap_mem_D144₂ c⟩⟩

@[simp] theorem incl144_c_R144 (c : ℂ) : incl144 prm (c_R144 prm c) = algebraMap ℂ F144 c := rfl

theorem zero_lt_top_144 : (0 : WithTop ℚ) < ⊤ := by
  simp

/-- An element of `D₁` whose constant coefficient vanishes has strictly positive valuation. -/
theorem pos_v144_of_coeff_zero {h : F144} (hD : 0 ≤ v144 h) (hc : h.coeff 0 = 0) :
    0 < v144 h := by
  rcases eq_or_ne h 0 with rfl | h0
  · rw [AddValuation.map_zero]
    exact zero_lt_top_144
  · rw [HahnSeries.addVal_apply_of_ne h0] at hD ⊢
    have hord : (0 : ℚ) ≤ h.order := by exact_mod_cast hD
    have hne : h.order ≠ 0 := fun he =>
      h0 (HahnSeries.coeff_order_eq_zero.mp (by rw [he]; exact hc))
    exact_mod_cast lt_of_le_of_ne hord (Ne.symm hne)

/-- **The maximal ideal `ℳ = M₁ ∩ R_144`** of `R_144`: the elements of strictly positive
valuation.  (`R_144`'s other maximal ideal is `M₂ ∩ R_144`, which contains `1 - x`.) -/
def M144 (prm : R_144.Param) : Ideal (R_144 prm) where
  carrier := {f : R_144 prm | 0 < v144 (incl144 prm f)}
  zero_mem' := by
    change (0 : WithTop ℚ) < v144 (incl144 prm 0)
    rw [map_zero, AddValuation.map_zero]
    exact zero_lt_top_144
  add_mem' := by
    intro a b ha hb
    change (0 : WithTop ℚ) < v144 (incl144 prm (a + b))
    rw [map_add]
    exact lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add _ _ _)
  smul_mem' := by
    intro c f hf
    change (0 : WithTop ℚ) < v144 (incl144 prm (c • f))
    rw [smul_eq_mul, map_mul, AddValuation.map_mul]
    calc (0 : WithTop ℚ) < v144 (incl144 prm f) := hf
      _ ≤ v144 (incl144 prm c) + v144 (incl144 prm f) := le_add_of_nonneg_left (v144_nonneg_of_mem
          c)

@[simp] theorem mem_M144 (f : R_144 prm) : f ∈ M144 prm ↔ 0 < v144 (incl144 prm f) := Iff.rfl

@[simp] theorem incl144_x_R144 : incl144 prm (x_R144 prm) = x144 := rfl

theorem x_R144_mem_M144 : x_R144 prm ∈ M144 prm := by
  rw [mem_M144, incl144_x_R144, v144_x144]
  exact_mod_cast (zero_lt_one : (0 : ℚ) < 1)

/-- `ℳ` is a maximal ideal: `R_144/ℳ ≅ ℂ`, because `ℂ ⊆ R_144` already surjects onto the
residue field of `D₁`. -/
theorem M144_isMaximal : (M144 prm).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h
    rw [mem_M144, map_one, AddValuation.map_one] at h
    exact lt_irrefl _ h
  · intro J f hJ hfM hfJ
    have hf0 : 0 ≤ v144 (incl144 prm f) := v144_nonneg_of_mem f
    have hfne : incl144 prm f ≠ 0 := by
      intro hz
      exact hfM (by rw [mem_M144, hz, AddValuation.map_zero]; exact zero_lt_top_144)
    have hveq : v144 (incl144 prm f) = ((0 : ℚ) : WithTop ℚ) := by
      rw [mem_M144] at hfM
      push Not at hfM
      exact le_antisymm (by simpa using hfM) (by simpa using hf0)
    have hord : (incl144 prm f).order = 0 := by
      rw [HahnSeries.addVal_apply_of_ne hfne] at hveq
      exact_mod_cast hveq
    set c : ℂ := (incl144 prm f).coeff 0 with hc
    have hcne : c ≠ 0 := by
      rw [hc, ← hord]
      exact fun h => hfne (HahnSeries.coeff_order_eq_zero.mp h)
    have hmem : c_R144 prm c⁻¹ * f - 1 ∈ M144 prm := by
      have hD : 0 ≤ v144 (incl144 prm (c_R144 prm c⁻¹ * f - 1)) := v144_nonneg_of_mem _
      have hcoeff : (incl144 prm (c_R144 prm c⁻¹ * f - 1)).coeff 0 = 0 := by
        rw [map_sub, map_mul, map_one, incl144_c_R144, ← Algebra.smul_def,
          HahnSeries.coeff_sub, HahnSeries.coeff_smul, HahnSeries.coeff_one]
        simp [← hc, hcne, smul_eq_mul]
      exact pos_v144_of_coeff_zero hD hcoeff
    have h1 : c_R144 prm c⁻¹ * f ∈ J := J.mul_mem_left _ hfJ
    have h2 : c_R144 prm c⁻¹ * f - 1 ∈ J := hJ hmem
    have hrw : (1 : R_144 prm) = c_R144 prm c⁻¹ * f - (c_R144 prm c⁻¹ * f - 1) := by ring
    rw [hrw]
    exact J.sub_mem h1 h2

/-! ### `R_144` is not Noetherian: the rational powers `x^{1/(n+1)}` -/

/-- The order of a power, for a nonzero Hahn series. -/
theorem order_pow_of_ne_zero {f : F144} (hf : f ≠ 0) (k : ℕ) :
    (f ^ k).order = k • f.order := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k hf) hf, ih, succ_nsmul]

theorem one_sub_x144_ne_zero : (1 : F144) - x144 ≠ 0 := by
  intro h
  have := congrArg (fun f : F144 => f.coeff 0) h
  simp [x144] at this

theorem one_sub_x144_order : ((1 : F144) - x144).order = 0 := by
  have hle : ((1 : F144) - x144).order ≤ 0 := by
    refine HahnSeries.order_le_of_coeff_ne_zero (g := 0) ?_
    simp [x144]
  have hge : (0 : ℚ) ≤ ((1 : F144) - x144).order := by
    have := one_sub_x144_mem_D144₁
    rw [mem_D144₁, HahnSeries.addVal_apply_of_ne one_sub_x144_ne_zero] at this
    exact_mod_cast this
  exact le_antisymm hle hge

/-- The rational monomial `x^{1/(n+1)}`. -/
def xroot (n : ℕ) : F144 := HahnSeries.single (1 / ((n : ℚ) + 1)) 1

theorem xroot_ne_zero (n : ℕ) : xroot n ≠ 0 := by
  simp [xroot]

theorem xroot_pow (n : ℕ) : (xroot n) ^ (n + 1) = x144 := by
  rw [xroot, HahnSeries.single_pow]
  have h : ((n + 1 : ℕ)) • (1 / ((n : ℚ) + 1)) = 1 := by
    rw [nsmul_eq_mul]
    push_cast
    field_simp
  rw [h, one_pow]
  rfl

theorem xroot_mem_D144₁ (n : ℕ) : xroot n ∈ D144₁ := by
  rw [mem_D144₁, xroot, HahnSeries.addVal_apply_of_ne (by simp), HahnSeries.order_single
      one_ne_zero]
  have : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
  exact_mod_cast this

theorem xroot_mem_D144₂ (n : ℕ) : xroot n ∈ D144₂ prm := by
  rw [mem_D144₂, mem_D144₁]
  set y := (phi144 prm).symm (xroot n) with hy
  have hy0 : y ≠ 0 := by
    rw [hy]
    intro h
    exact xroot_ne_zero n (by simpa using congrArg (phi144 prm) h)
  have hyp : y ^ (n + 1) = 1 - x144 := by
    rw [hy, ← map_pow, xroot_pow, phi144_symm_x144]
  have h1 : ((n + 1 : ℕ)) • y.order = ((1 : F144) - x144).order := by
    rw [← order_pow_of_ne_zero hy0, hyp]
  rw [one_sub_x144_order, nsmul_eq_mul] at h1
  have hord : y.order = 0 := by
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hne
    · exact h
  rw [HahnSeries.addVal_apply_of_ne hy0, hord]
  exact le_rfl

/-- `x^{1/(n+1)}`, as an element of `R_144`. -/
def xrootR (prm : R_144.Param) (n : ℕ) : R_144 prm := ⟨xroot n, ⟨xroot_mem_D144₁ n, xroot_mem_D144₂
    n⟩⟩

@[simp] theorem incl144_xrootR (n : ℕ) : incl144 prm (xrootR prm n) = xroot n := rfl

/-- `x^{1/(n+1)} = x^{1/(n+2)} · x^{1/((n+1)(n+2))}`: the chain of principal ideals
`(x) ⊆ (x^{1/2}) ⊆ (x^{1/3}) ⊆ ⋯` is increasing. -/
theorem xrootR_mul (n : ℕ) : xrootR prm (n + 1) * xrootR prm (n * n + 3 * n + 1) = xrootR prm n :=
    by
  have hq : 1 / (((n + 1 : ℕ) : ℚ) + 1) + 1 / (((n * n + 3 * n + 1 : ℕ) : ℚ) + 1)
      = 1 / ((n : ℚ) + 1) := by
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℚ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  apply incl144_injective
  rw [map_mul, incl144_xrootR, incl144_xrootR, incl144_xrootR, xroot, xroot, xroot,
    HahnSeries.single_mul_single, one_mul, hq]

/-- The chain is **strictly** increasing: `x^{1/(n+2)}` is not a multiple of `x^{1/(n+1)}`,
because the quotient has negative valuation. -/
theorem xrootR_notMem_span (n : ℕ) : xrootR prm (n + 1) ∉ Ideal.span {xrootR prm n} := by
  intro hmem
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
  have hF : xroot n * incl144 prm r = xroot (n + 1) := by
    have := congrArg (incl144 prm) hr
    rw [map_mul, incl144_xrootR, incl144_xrootR] at this
    rw [mul_comm]
    exact this
  have hne : xroot n ≠ 0 := xroot_ne_zero n
  have hval : incl144 prm r = HahnSeries.single (-(1 / (((n : ℚ) + 1) * ((n : ℚ) + 2)))) 1 := by
    have hq : 1 / ((n : ℚ) + 1) + -(1 / (((n : ℚ) + 1) * ((n : ℚ) + 2)))
        = 1 / (((n + 1 : ℕ) : ℚ) + 1) := by
      have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℚ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have hprod : xroot n * HahnSeries.single (-(1 / (((n : ℚ) + 1) * ((n : ℚ) + 2)))) (1 : ℂ)
        = xroot (n + 1) := by
      rw [xroot, xroot, HahnSeries.single_mul_single, one_mul, hq]
    have := hF.trans hprod.symm
    exact mul_left_cancel₀ hne this
  have hD : 0 ≤ v144 (incl144 prm r) := incl144_mem_D144₁ r
  rw [hval, HahnSeries.addVal_apply_of_ne (by simp), HahnSeries.order_single one_ne_zero] at hD
  have : (0 : ℚ) ≤ -(1 / (((n : ℚ) + 1) * ((n : ℚ) + 2))) := by exact_mod_cast hD
  have hpos : (0 : ℚ) < 1 / (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by positivity
  linarith

/-- **`R_144` is not Noetherian** (DART's `PROP_000064 = false`): the principal ideals generated
by the rational powers `x^{1/(n+1)}` form a strictly increasing chain. -/
theorem R_144_not_isNoetherianRing : ¬ IsNoetherianRing (R_144 prm) := by
  intro h
  have hmono : Monotone (fun n : ℕ => Ideal.span {xrootR prm n}) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr
      ⟨xrootR prm (n * n + 3 * n + 1), (mul_comm _ _).trans (xrootR_mul (prm := prm) n)⟩
  have hnoeth : IsNoetherian (R_144 prm) (R_144 prm) := h
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth ⟨_, hmono⟩
  have hEq : Ideal.span {xrootR prm N} = Ideal.span {xrootR prm (N + 1)} := hN (N + 1) (Nat.le_succ
      N)
  refine xrootR_notMem_span (prm := prm) N ?_
  rw [hEq]
  exact Ideal.mem_span_singleton_self _

/-! ### DART's recorded subsets -/

theorem x_R144_ne_zero : x_R144 prm ≠ 0 := by
  intro h
  exact x144_ne_zero (congrArg Subtype.val h)

attribute [dart_ring] R_144

end DartLean
