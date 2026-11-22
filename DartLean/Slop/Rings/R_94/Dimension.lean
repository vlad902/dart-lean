module

public import DartLean.Slop.Rings.R_94.Def
public import DartLean.Slop.Rings.R_94.P_21
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Rings.R_94.Subsets
public import DartLean.Slop.Rings.R_94.Properties
public import DartLean.Slop.Socle.LoewyLeftovers
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open MvPolynomial

namespace DartLean

/-- DART's recorded cardinality `ℵ₀`. -/
@[dart_ring_fact]
theorem R_94_card_eq : Cardinal.mk R_94 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 R_94

/-- DART's recorded classical Krull dimension `0`. -/
@[dart_ring_fact]
theorem R_94_krullDim_eq : ringClassicalKrullDim R_94 = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have : Ring.KrullDimLE 0 R_94 := Ring.KrullDimLE.mk₀ R_94_isMaximal_of_isPrime
  exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance

/-- DART's `DIM_000002` (composition length) for `RING_000094`: `∞`.  The Jacobson radical of `R_94` is not nilpotent (`not_P_21_R_94`), while an Artinian ring is semiprimary (`T_8`) and so has nilpotent radical. -/
@[dart_ring_fact]
theorem R_94_length_eq : Module.length R_94 R_94 = ⊤ :=
  length_self_eq_top_of_not_P_21 not_P_21_R_94

/-- DART's `DIM_000002` (composition length) for `RING_000094`, **right** value: `∞`.
`R_94` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_94_length_op_eq : Module.length R_94ᵐᵒᵖ R_94ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_94]; exact R_94_length_eq

/-- No element of `I_94` has an `x₁`-term: every generator has degree `2`. -/
theorem I_94_coeff_X_zero {f : S_94} (hf : f ∈ I_94) : f.coeff (Finsupp.single 0 1) = 0 := by
  by_contra h
  obtain ⟨d, hd, hle⟩ := mem_I_94.1 hf _ (Finsupp.mem_support_iff.mpr h)
  rcases hd with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · have := hle i
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at this
    split_ifs at this <;> omega
  · have := hle j
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_apply] at this
    split_ifs at this <;> omega

/-- **`DIM_000005` for `RING_000094`: weak global dimension `∞`.**  `x₁` (here `X 0`) kills every
variable (`x₁² = 0`, `x₁xⱼ = 0` for `j ≥ 2`), and `I` lies in `𝔪²`, so `x₁` is a loop at the
maximal ideal (`GlobalDimNonReduced.weakGlobalDim_mvPolynomial_quot_eq_top`). -/
@[dart_ring_fact]
theorem R_94_weakGlobalDim_eq : weakGlobalDim R_94 = ⊤ := by
  refine GlobalDimNonReduced.weakGlobalDim_mvPolynomial_quot_eq_top I_94 0
    (fun f hf => I_94_le_ker_constantCoeff hf) (fun f hf => I_94_coeff_X_zero hf) (fun j => ?_)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [← pow_two]; exact X_sq_mem_I_94 0
  · exact X_mul_X_mem_I_94 (by omega)

/-- **`DIM_000004` for `RING_000094`: global dimension `∞`** (both sides, `R_94` being
commutative). -/
@[dart_ring_fact]
theorem R_94_globalDimension_eq : globalDimension.{0} R_94 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_94_weakGlobalDim_eq

namespace R_94

/-- **The combinatorial step.**  If `e` involves the variable `xᵢ` and `deg d ≥ i + 1`, then
`x^(d + e)` is divisible by a generator: either some exponent is `≥ 2`, or the support of `d + e`
is a set of at least `i + 2` indices with minimum `a ≤ i`, so it has an element `b ≥ a + i + 1 ≥
2a + 1`, and `x_a x_b` is a generator. -/
theorem exists_T94_le (d e : ℕ →₀ ℕ) {i : ℕ} (hi : 1 ≤ e i)
    (hdeg : i + 1 ≤ Finsupp.degree d) : ∃ t ∈ T94set, t ≤ d + e := by
  classical
  by_cases h2 : ∃ j, 2 ≤ (d + e) j
  · obtain ⟨j, hj⟩ := h2
    exact ⟨Finsupp.single j 2, Or.inl ⟨j, rfl⟩, Finsupp.single_le_iff.mpr hj⟩
  push Not at h2
  have hd1 : ∀ j, d j ≤ 1 := fun j => by have := h2 j; simp only [Finsupp.add_apply] at this; omega
  have hdi : d i = 0 := by have := h2 i; simp only [Finsupp.add_apply] at this; omega
  have hiS : i ∉ d.support := by simp [hdi]
  have hcard : i + 1 ≤ d.support.card := by
    refine hdeg.trans ?_
    rw [Finsupp.degree]
    calc ∑ j ∈ d.support, d j ≤ d.support.card • 1 := Finset.sum_le_card_nsmul _ _ _ fun j _ => hd1 j
      _ = d.support.card := by simp
  set s := insert i d.support with hs
  have hscard : i + 2 ≤ s.card := by rw [hs, Finset.card_insert_of_notMem hiS]; omega
  have hne : s.Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
  set a := s.min' hne with ha
  have hai : a ≤ i := s.min'_le i (Finset.mem_insert_self _ _)
  have hmem : ∀ j ∈ s, 1 ≤ (d + e) j := by
    intro j hj
    rw [hs, Finset.mem_insert] at hj
    rcases hj with rfl | hj
    · simp only [Finsupp.add_apply]; omega
    · have := Finsupp.mem_support_iff.mp hj
      simp only [Finsupp.add_apply]; omega
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ s, a + i + 1 ≤ b := by
    by_contra hcon
    push Not at hcon
    have hsub : s ⊆ Finset.Icc a (a + i) := fun j hj =>
      Finset.mem_Icc.mpr ⟨s.min'_le j hj, by have := hcon j hj; omega⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  have haS : a ∈ s := s.min'_mem hne
  refine ⟨Finsupp.single a 1 + Finsupp.single b 1, Or.inr ⟨a, b, by omega, rfl⟩, fun j => ?_⟩
  have h1 := hmem a haS
  have h2' := hmem b hb
  simp only [Finsupp.add_apply, Finsupp.single_apply] at h1 h2' ⊢
  have h2j := h2 j
  simp only [Finsupp.add_apply] at h2j
  split_ifs with hja hjb hjb <;> subst_vars <;> omega

/-- `J(R_94)` lies in the image of the ideal of the variables. -/
theorem jacobson_le_map : Ring.jacobson R_94 ≤ Ideal.map π_94 (idealOfVars ℕ ℚ) := by
  intro x hx
  rw [R_94_jacobson_eq, RingHom.mem_ker] at hx
  obtain ⟨f, rfl⟩ := π_94_surjective x
  rw [φ_94_π] at hx
  refine Ideal.mem_map_of_mem _ ?_
  rw [← pow_one (idealOfVars ℕ ℚ), mem_pow_idealOfVars_iff]
  intro m hm
  rcases Nat.eq_zero_or_pos (Finsupp.degree m) with h | h
  · rw [Finsupp.degree_eq_zero_iff] at h
    subst h
    rw [mem_support_iff] at hm
    exact absurd (by rw [← constantCoeff_eq]; exact hx) hm
  · exact h

/-- Every element of `J(R_94)` is killed by a power of `J(R_94)`: if `f` involves only variables
`xᵢ` with `i < N`, then `J^N · f = 0`. -/
theorem exists_jacobson_pow_mul_eq_zero {x : R_94} (hx : x ∈ Ring.jacobson R_94) :
    ∃ k : ℕ, ∀ a ∈ Ring.jacobson R_94 ^ k, a * x = 0 := by
  classical
  have hx' := hx
  rw [R_94_jacobson_eq, RingHom.mem_ker] at hx'
  obtain ⟨f, rfl⟩ := π_94_surjective x
  rw [φ_94_π] at hx'
  refine ⟨f.vars.sup (· + 1), fun a ha => ?_⟩
  have ha' : a ∈ Ideal.map π_94 (idealOfVars ℕ ℚ ^ f.vars.sup (· + 1)) := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono jacobson_le_map _ ha
  obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ π_94_surjective).mp ha'
  rw [mem_pow_idealOfVars_iff] at hg
  rw [← map_mul, π_94_eq_zero_iff, mem_I_94]
  intro m hm
  obtain ⟨m₀, hm₀, m₁, hm₁, hsum⟩ := Finset.mem_add.mp (support_mul g f hm)
  have hm₁ne : m₁ ≠ 0 := by
    rintro rfl
    rw [mem_support_iff] at hm₁
    exact hm₁ (by rw [← constantCoeff_eq]; exact hx')
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ m₁ i := by
    by_contra hcon
    push Not at hcon
    refine hm₁ne (Finsupp.ext fun k => ?_)
    have := hcon k
    rw [Finsupp.coe_zero, Pi.zero_apply]
    omega
  have hiv : i ∈ f.vars := (mem_vars_iff_mem_support i).mpr ⟨m₁, hm₁, Finsupp.mem_support_iff.mpr (by omega)⟩
  have hiN : i + 1 ≤ f.vars.sup (· + 1) := Finset.le_sup (f := (· + 1)) hiv
  rw [← hsum]
  exact exists_T94_le m₀ m₁ hi (hiN.trans (hg m₀ hm₀))

end R_94

/-- **Loewy length** of `R_94` (left, and by commutativity right): **`ω + 1`**.  `R_94` is local
with residue field `ℚ`, its radical is not nilpotent (`not_P_21_R_94`), so no finite Loewy layer
`Lₖ = ann(Jᵏ)` is all of `R`, but every element of `J` involving only `x₁, …, x_N` is killed by
`J^N` (`R_94.exists_jacobson_pow_mul_eq_zero`), so `L_ω = J` and `L_{ω+1} = R`. -/
@[dart_ring_fact]
theorem R_94_loewyLength_eq :
    loewyLengthLeft R_94 = ((Ordinal.omega0 + 1 : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  have := isSemisimpleRing_quotient_jacobson_of_P_24 (T_96 P_23_R_94).1
  exact loewyLengthLeft_eq_omega0_add_one
    (fun n h => not_P_21_R_94 ⟨n, by rwa [Submodule.zero_eq_bot]⟩)
    (fun _ hx => R_94.exists_jacobson_pow_mul_eq_zero hx)

end DartLean
