module

public import DartLean.Slop.Rings.R_52.Properties
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Rings.R_104.Properties
public import DartLean.Slop.Products.PiUliftFamily
public import DartLean.Slop.Rings.R_208.Noetherian
public import DartLean.Slop.Rings.R_208.P_87
public import DartLean.Slop.Injectivity.PCI
public import DartLean.Slop.Rings.R_88.Properties
public import DartLean.Slop.Modules.SoublinCoherence
public import DartLean.Slop.Framework.FiniteTypeRefutation
public import DartLean.Slop.PI.JensenJondrupCenter
public import DartLean.Slop.Rings.R_100159.Def
public import DartLean.Slop.Rings.R_100168.Def
public import DartLean.Slop.Rings.R_100076.Def
public import DartLean.Slop.RingProperties.P_87.BooleanPolynomialCoherent
public import DartLean.Slop.NCAdicCompletion.PowerSeries

@[expose] public section

/-! # Hand-written refutations for `P_87` -/

namespace DartLean

/-- DaRT: `PROP_000087` (coherent) does not satisfy `METAPROP_000012` (polynomial rings),
witnessed by `RING_000104 = ∏ ℚ⟦X,Y⟧`: coherent (`P_87_left_R_104`) with non-coherent polynomial
ring (`DartLean.Soublin.not_coherent_polynomial_R_104`). -/
@[dart_metaproperty]
theorem not_MP_12_P_87.{u} : ¬ MP_12.{u} P_87 :=
  (show PolynomialRingOf (Polynomial R_104) R_104 from ⟨RingEquiv.refl _⟩).not_MP_12
    (P_87.ulift_iff.mpr P_87_left_R_104)
    (fun h => DartLean.Soublin.not_coherent_polynomial_R_104 (P_87.ulift_iff.mp h))

/-- DaRT: `PROP_000087` (coherent) is not stable under arbitrary products
(`METAPROP_000006`), witnessed by `RING_000208 = ∏ᵢ ℚ[x, y⃗]/(xy⃗)`: each factor is Noetherian
(`factor208_isNoetherianRing`, `DartLean/Slop/Rings/R_208/Noetherian.lean`), hence coherent
(`isLeftCoherentRing_of_isNoetherianRing`, `DartLean/Slop/Injectivity/PCI.lean`), but `R_208` itself is not
(`not_P_87_left_R_208`, `DartLean/Slop/Rings/R_208/P_87.lean`: the annihilator of the element
`(x₁, x₂, …)` is not finitely generated).  DART records `MP_5` (finite products) **true** for
`PROP_000087` (`MP_2_P_87` etc., `DartLean/Slop/RingProperties/P_87/Meta.lean`), so the
finite-product bridge does not apply; this genuinely needs the infinite, non-constant witness
family, assembled generically via `DartLean/Slop/Products/PiUliftFamily.lean`. -/
@[dart_metaproperty]
theorem not_MP_6_P_87.{u} : ¬ MP_6.{u} P_87 := by
  intro hMP
  have hfactors : ∀ i : ULiftIdx.{u} ℕ,
      P_87.left (ULiftFamily.{u} (fun n => Factor208 (n + 1)) i) :=
    fun i => P_87.ulift_iff.mpr
      (isLeftCoherentRing_of_isNoetherianRing (factor208_isNoetherianRing (i.down + 1)))
  have hP : P_87.left (∀ i : ULiftIdx.{u} ℕ, ULiftFamily.{u} (fun n => Factor208 (n + 1)) i) :=
    hMP (ULiftFamily.{u} (fun n => Factor208 (n + 1))) hfactors
  exact not_P_87_left_R_208
    (P_87.ulift_iff.mp
      (P_87.well_defined (piUliftFamilyEquiv (fun n => Factor208 (n + 1))) hP))

section NotMP4

open MvPolynomial

namespace NotMP4P87

/-- `I = (x₀x₁, x₀x₂, …) ⊆ ℝ[x₀, x₁, …]`. -/
noncomputable def I : Ideal (MvPolynomial ℕ ℝ) :=
  Ideal.span (Set.range fun i : ℕ => (X 0 * X (i + 1) : MvPolynomial ℕ ℝ))

/-- Polynomials with no constant term and no `x_N` term; an ideal by `R_208.coeff_single_one_mul`. -/
noncomputable def T (N : ℕ) : Ideal (MvPolynomial ℕ ℝ) where
  carrier := {f | constantCoeff f = 0 ∧ f.coeff (Finsupp.single N 1) = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ha.2, hb.2, add_zero]
  smul_mem' c f hf := by
    refine ⟨by simp [hf.1], ?_⟩
    rw [smul_eq_mul, R_208.coeff_single_one_mul N c hf.1, hf.2, mul_zero]

theorem I_le_T (N : ℕ) : I ≤ T N := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨by simp, R_208.coeff_single_one_mul_eq_zero N (by simp) (by simp)⟩

theorem X_notMem_T (N : ℕ) : (X N : MvPolynomial ℕ ℝ) ∉ T N := fun h => by
  simpa [MvPolynomial.coeff_X] using h.2

instance : Nontrivial (MvPolynomial ℕ ℝ ⧸ I) :=
  Ideal.Quotient.nontrivial_iff.mpr fun h => by
    have := I_le_T 0 (h ▸ Submodule.mem_top : (1 : MvPolynomial ℕ ℝ) ∈ I)
    simp [T] at this

/-- In `ℝ[x₀, x₁, …]/(x₀x₁, x₀x₂, …)` the annihilator of `x₀` is not finitely generated. -/
theorem not_fg_ann :
    ¬ (leftAnnihilator ({Ideal.Quotient.mk I (X 0)} : Set (MvPolynomial ℕ ℝ ⧸ I))).FG := by
  classical
  rintro ⟨S, hS⟩
  choose g hg using fun s : MvPolynomial ℕ ℝ ⧸ I => Ideal.Quotient.mk_surjective s
  -- every lift has no constant term
  have hcc : ∀ s ∈ S, constantCoeff (g s) = 0 := by
    intro s hs
    have hmem : s ∈ leftAnnihilator ({Ideal.Quotient.mk I (X 0)} : Set _) :=
      hS ▸ Ideal.subset_span hs
    rw [mem_leftAnnihilator_singleton, ← hg s, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hmem
    have h2 := (I_le_T 0 hmem).2
    rw [R_208.coeff_single_one_mul 0 _ (by simp), MvPolynomial.coeff_X] at h2
    simpa using h2
  -- choose `N ≥ 1` such that no lift has an `x_N` term
  have hfin : ∀ s, {N : ℕ | (g s).coeff (Finsupp.single N 1) ≠ 0}.Finite := fun s =>
    (g s).support.finite_toSet.preimage
      (Finsupp.single_left_injective one_ne_zero).injOn |>.subset fun N hN => by simpa using hN
  have hU : (insert 0 (⋃ s ∈ S, {N : ℕ | (g s).coeff (Finsupp.single N 1) ≠ 0})).Finite :=
    (S.finite_toSet.biUnion fun s _ => hfin s).insert 0
  obtain ⟨N, hN⟩ := hU.exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_not] at hN
  obtain ⟨hN0, hN⟩ := hN
  set J : Ideal (MvPolynomial ℕ ℝ) := Ideal.span (g '' S) with hJ
  have hmap : Ideal.map (Ideal.Quotient.mk I) J = Ideal.span S := by
    rw [hJ, Ideal.map_span, Set.image_image]
    simp [hg]
  have hxN : Ideal.Quotient.mk I (X N) ∈ Ideal.span (S : Set _) := by
    rw [hS, mem_leftAnnihilator_singleton, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
    rw [mul_comm]; exact Ideal.subset_span ⟨k, rfl⟩
  rw [← hmap, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker] at hxN
  refine X_notMem_T N (sup_le ?_ (I_le_T N) hxN)
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨hcc s hs, hN s hs⟩

theorem not_P_87_left_quot : ¬ P_87.left (MvPolynomial ℕ ℝ ⧸ I) := fun h =>
  not_fg_ann (fg_leftAnnihilator_singleton_of_coherent h _)

end NotMP4P87

/-- DaRT: `PROP_000087` (coherent) does not satisfy `METAPROP_000004` (quotients). DaRT's witness
is `RING_000062` (held for review); this uses `R_88 = ℝ[x₀, x₁, …]`, coherent
(`P_87_left_R_88`), and its quotient `ℝ[x₀, x₁, …]/(x₀x₁, x₀x₂, …)`, which is not: there
`ann(x₀) = (x₁, x₂, …)` is not finitely generated (`NotMP4P87.not_fg_ann`), whereas over a
coherent ring annihilators of elements are finitely generated. -/
@[dart_metaproperty]
theorem not_MP_4_P_87.{u} : ¬ MP_4.{u} P_87 :=
  (show ImageOf (MvPolynomial ℕ ℝ ⧸ NotMP4P87.I) R_88 from
      ⟨Ideal.Quotient.mk _, Ideal.Quotient.mk_surjective⟩).not_MP_4
    (P_87.ulift_iff.mpr P_87_left_R_88)
    (fun h => NotMP4P87.not_P_87_left_quot (P_87.ulift_iff.mp h))

end NotMP4

/-- `PROP_000087` (coherent) does not satisfy `METAPROP_000015` (finite-type commutative
algebras) — Rule I: `R_104 = ∏ ℚ⟦X,Y⟧` is coherent but its finite-type algebra `R_104[x]` is not
(Soublin; `DartLean.Soublin.not_coherent_polynomial_R_104`), via `PolynomialRingOf.not_MP_15`. -/
@[dart_metaproperty]
theorem not_MP_15_P_87.{u} : ¬ MP_15.{u} P_87 :=
  (show PolynomialRingOf (Polynomial R_104) R_104 from ⟨RingEquiv.refl _⟩).not_MP_15
    (P_87.ulift_iff.mpr P_87_left_R_104)
    (fun h => DartLean.Soublin.not_coherent_polynomial_R_104 (P_87.ulift_iff.mp h))

/-- `PROP_000087` (coherent) is **not** inherited by centres (`METAPROP_000010`):
Jensen–Jøndrup-type witness `R = {[[a, b, c], [0, s a, 0], [0, 0, a]]} ⊆ M₃(ℚ(t₀, t₁, …))`
(`s : tᵢ ↦ tᵢ₊₁`) is left Artinian, hence has `P_87`, while its centre `{a + c v : s a = a}`
does not: `Z(R)·v` is finitely generated but the kernel `ann(v) = K v` of
`Z(R) → Z(R)·v` is not (`not_P_87_Z`).
See `DartLean/Slop/PI/JensenJondrupCenter.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_87.{u} : ¬ MP_10.{u} P_87 :=
  JensenJondrupCenter.not_MP_10_of JensenJondrupCenter.P_87_left_R
    JensenJondrupCenter.not_P_87_Z

/-- DaRT-unrecorded: `PROP_000087` (coherent) does not satisfy `METAPROP_000007` (corners, no
fullness).  The Morita context ring `MC = [[B, V], [𝔽₂, 𝔽₂]]`, `B = 𝔽₂ ⋉ V`, `V = ℕ →₀ 𝔽₂`
(pairing `𝔽₂ ⊗_B V → 𝔽₂` zero) is left coherent — every syzygy module is generated by finitely
many explicit elements, `𝔽₂` being finite — while its corner at `E₁₁` is `B`, which is not
(`B · inr v₀` has annihilator `V`).  Engine: `DartLean/Slop/Rings/R_100159/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_7_P_87.{u} : ¬ MP_7.{u} P_87 :=
  cohCornerB_cornerOf_MC.not_MP_7 (P_87.ulift_iff.mpr R_100159.P_87_left_MC)
    (fun h => R_100159.not_P_87_left_B (P_87.ulift_iff.mp h))

/-- DaRT-unrecorded: `PROP_000087` (coherent) does not satisfy `METAPROP_000014` (power series).
Witness `RING_000052`, the Boolean ring of eventually constant `𝔽₂`-sequences: von Neumann regular,
hence coherent (`P_87_left_R_52`), while in `R_52⟦X⟧` the annihilator of `f = Σ e_{2i} Xⁱ` is not
finitely generated — its constant terms are an ideal inside `{x | x(2n) = 0}` containing every odd
`e_{2k+1}` (`R_100168.not_fg_ann`). -/
@[dart_metaproperty]
theorem not_MP_14_P_87.{u} : ¬ MP_14.{u} P_87 :=
  (show PowerSeriesOf (PowerSeries R_52) R_52 from ⟨RingEquiv.refl _⟩).not_MP_14
    (P_87.ulift_iff.mpr P_87_left_R_52)
    (fun h => R_100168.not_P_87_left_powerSeries_R_52 (P_87.ulift_iff.mp h))

/-- **`MP_11` ("is local") is FALSE for `P_87` (coherent).**  DART-unrecorded.  Witness
`R = ℚ[x] ×_ℚ S` (`R_100076`, `DartLean/Slop/Rings/R_100076/Def.lean`), the affine line
with a countable discrete family of points glued at the origin:
every stalk is Noetherian (`R_100076.isNoetherianRing_stalk`), hence coherent (`T_11`), but `R` is
not coherent (`R_100076.not_P_87_R`: `Ann (x, 0)` is the non-finitely-generated ideal of
eventually-zero `(0, s)`). -/
@[dart_metaproperty]
theorem not_MP_11_P_87.{u} : ¬ MP_11.{u} P_87 := fun h =>
  R_100076.not_P_87_R.{u} (h (R := R_100076.{u}) fun p _ =>
    T_11 (R_100076.isNoetherianRing_stalk p))

/-- **`MP_13` (`I`-adic completion) is FALSE for `P_87` (coherent).**  DART-unrecorded; a
commutative witness.  `R_52[X]` (`R_52` = eventually constant `𝔽₂`-sequences) is coherent — it is
Bézout with idempotent-generated annihilators, being coordinatewise a finite product of copies of
`𝔽₂[X]` (`P_87_left_polynomial_R_52`) — while its `(X)`-adic completion `R_52⟦X⟧` is not
(`R_100168.not_P_87_left_powerSeries_R_52`: `Ann(Σ e_{2i} Xⁱ)` is not f.g.).
Engine: `not_MP_13_of_polynomial_powerSeries`.  This is the Brewer–Rutter–Watkins phenomenon
(J. W. Brewer, E. A. Rutter, J. J. Watkins, *Coherence and weak global dimension of `R[[X]]` when
`R` is von Neumann regular*, J. Algebra **46** (1977) 278–289: for VNR `R`, `R⟦X⟧` is coherent iff
`R` is `ℵ₀`-self-injective), while `R[X]` is always coherent for VNR `R`. -/
@[dart_metaproperty]
theorem not_MP_13_P_87.{u} : ¬ MP_13.{u} P_87 :=
  not_MP_13_of_polynomial_powerSeries (S := ULift.{u} R_52)
    (P_87.well_defined ((Polynomial.mapEquiv ULift.ringEquiv).trans ULift.ringEquiv.symm).symm
      (P_87.ulift_iff.mpr P_87_left_polynomial_R_52))
    (fun h => R_100168.not_P_87_left_powerSeries_R_52
      (P_87.ulift_iff.mp (P_87.well_defined
        ((RingRelationMeta.powerSeriesMapEquiv ULift.ringEquiv).trans ULift.ringEquiv.symm) h)))

end DartLean
