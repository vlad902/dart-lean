module

public import DartLean.Slop.Rings.R_151.Coordinates
public import DartLean.Slop.Framework.CardinalityTools

@[expose] public section

/-! # Dimensions of `R_151 = 𝔸_ℚ` -/

open NumberField IsDedekindDomain Filter Multiplicative

namespace DartLean

namespace R_151

/-! ### A uniformizer at each finite place -/

/-- The value `|π|_v = p⁻¹` of a uniformizer: `ofAdd (-1)` in `ℤᵐ⁰`. -/
noncomputable def γ : WithZero (Multiplicative ℤ) :=
  ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))

theorem γ_ne_zero : γ ≠ 0 := WithZero.coe_ne_zero

theorem γ_lt_one : γ < 1 := by
  rw [γ, ← WithZero.coe_one, WithZero.coe_lt_coe]
  change (-1 : ℤ) < 0
  norm_num

/-- A uniformizer at `v`: the valuation on `ℚ_v` is surjective onto `ℤᵐ⁰`
(`valuedAdicCompletion_surjective`), so some element has value exactly `γ`. -/
noncomputable def u (v : HeightOneSpectrum ℤ) : v.adicCompletion ℚ :=
  (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective (R := ℤ) (K := ℚ) v γ).choose

@[simp] theorem valued_u (v : HeightOneSpectrum ℤ) : Valued.v (u v) = γ :=
  (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective
    (R := ℤ) (K := ℚ) v γ).choose_spec

end R_151

/-- Every completion `ℚ_v` of `ℚ` at a finite place has cardinality `𝔠` (`ℚ_v ≅ ℚ_p`). -/
theorem R_151.mk_adicCompletion (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Cardinal.mk (v.adicCompletion ℚ) = Cardinal.continuum := by
  rw [(Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toEquiv.cardinal_eq]
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  exact mk_padic _

/-- **`RING_000151` has cardinality `𝔠`** (`DIM_000003`).  `𝔸_ℚ` embeds in
`∏_{v ∣ ∞} ℚ_v × ∏_p ℚ_p`, a countable product of fields of cardinality at most `𝔠`, and contains
a copy of each `ℚ_p`. -/
@[dart_ring_fact]
theorem R_151_card_eq : Cardinal.mk R_151 = Cardinal.continuum := by
  rw [R_151.equiv.toEquiv.cardinal_eq]
  refine le_antisymm ?_ ?_
  · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    have hinf : Cardinal.mk (InfiniteAdeleRing ℚ) ≤ Cardinal.continuum :=
      mk_pi_le_continuum _ fun v =>
        (Cardinal.mk_le_of_injective (InfinitePlace.Completion.extensionEmbedding v).injective).trans
          Cardinal.mk_complex.le
    have : Countable (IsDedekindDomain.HeightOneSpectrum ℤ) :=
      Countable.of_equiv _ (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm
    have hfin : Cardinal.mk (FiniteAdeleRing ℤ ℚ) ≤ Cardinal.continuum :=
      (Cardinal.mk_le_of_injective (f := fun x : FiniteAdeleRing ℤ ℚ =>
        fun v : IsDedekindDomain.HeightOneSpectrum ℤ => x v) fun x y h =>
          Subtype.ext (funext fun v => congrFun h v)).trans
        (mk_pi_le_continuum _ fun v => (R_151.mk_adicCompletion v).le)
    exact Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum hinf hfin
  · obtain ⟨v⟩ := (inferInstance : Nonempty (IsDedekindDomain.HeightOneSpectrum ℤ))
    rw [← R_151.mk_adicCompletion v]
    classical
    refine Cardinal.mk_le_of_injective (f := fun c => ((0 : InfiniteAdeleRing ℚ), R_151.fsingle v c))
      fun c d h => ?_
    have := congrArg (fun x : R_151.AB => x.2 v) h
    simpa using this

section

/-!
## `R_151 = 𝔸_ℚ`: the Osofsky data for `gl.dim`

`x = (1; ϖ_v)_v` (a uniformizer at every finite place) is a non-zero-divisor of `𝔸_ℚ`, and
`𝔸_ℚ / x𝔸_ℚ ≅ ∏_p 𝔽_p / ⊕_p 𝔽_p`.  Partition the finite places into infinitely many infinite
sets `N_k`; the finite adeles `χ_{⋃_{k ∈ T} N_k}` form a Boolean family whose singletons
`χ_{N_k}` avoid `x𝔸_ℚ` (a preimage would be `ϖ_v⁻¹`, non-integral, at the infinitely many
`v ∈ N_k`).  `GlobalDim.lean` turns this into `gl.dim 𝔸_ℚ = alephIndex 𝔠 + 2`
(`R_151_globalDimension_eq`).
-/

open NumberField IsDedekindDomain

namespace R_151

open R_151

/-- The uniformizers, as a finite adele (integral everywhere). -/
noncomputable def xf : FiniteAdeleRing ℤ ℚ :=
  ⟨fun v ↦ u v, Filter.Eventually.of_forall fun v ↦ by
    rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers, valued_u]
    exact γ_lt_one.le⟩

/-- `x = (1; ϖ_v)_v`. -/
noncomputable def x : AB := (1, xf)

theorem u_ne_zero (v : HeightOneSpectrum ℤ) : u v ≠ 0 := fun h ↦ γ_ne_zero (by
  rw [← valued_u v, h, map_zero])

theorem x_mem : x ∈ nonZeroDivisors AB := by
  refine mem_nonZeroDivisors_iff_right.mpr fun a ha ↦ ?_
  have h1 : a.1 * 1 = 0 := congrArg Prod.fst ha
  have h2 : a.2 * xf = 0 := congrArg Prod.snd ha
  refine Prod.ext (by simpa using h1) (Subtype.ext (funext fun v ↦ ?_))
  have := congrArg (fun z : FiniteAdeleRing ℤ ℚ ↦ z v) h2
  change a.2 v * u v = 0 at this
  exact (mul_eq_zero.mp this).resolve_right (u_ne_zero v)

/-- A bijection of the finite places with `ℕ × ℕ`; the first coordinate partitions them into
infinitely many infinite sets. -/
noncomputable def pl : HeightOneSpectrum ℤ ≃ ℕ × ℕ := by
  have : Countable (HeightOneSpectrum ℤ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).injective.countable
  exact Classical.choice (nonempty_equiv_of_countable)

open scoped Classical in
/-- The finite adele `χ_{⋃_{k ∈ T} N_k}`. -/
noncomputable def ef (T : Set ℕ) : FiniteAdeleRing ℤ ℚ :=
  ⟨fun v ↦ if (pl v).1 ∈ T then 1 else 0, Filter.Eventually.of_forall fun v ↦ by
    dsimp only
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _⟩

open scoped Classical in
theorem ef_apply (T : Set ℕ) (v : HeightOneSpectrum ℤ) :
    ef T v = if (pl v).1 ∈ T then 1 else 0 := rfl

/-- The Boolean family `(0; χ_{⋃_{k ∈ T} N_k})`. -/
noncomputable def e (T : Set ℕ) : AB := (0, ef T)

open scoped Classical in
theorem e_inter (S T : Set ℕ) : e (S ∩ T) = e S * e T := by
  refine Prod.ext (by simp [e]) (Subtype.ext (funext fun v ↦ ?_))
  change ef (S ∩ T) v = ef S v * ef T v
  rw [ef_apply, ef_apply, ef_apply]
  by_cases hS : (pl v).1 ∈ S <;> by_cases hT : (pl v).1 ∈ T <;> simp [hS, hT]

open scoped Classical in
theorem e_empty : e ∅ = 0 := by
  refine Prod.ext rfl (Subtype.ext (funext fun v ↦ ?_))
  change ef ∅ v = 0
  rw [ef_apply]
  simp

open scoped Classical in
theorem e_singleton_notMem (i : ℕ) : e {i} ∉ Ideal.span {x} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have hfin : {v : HeightOneSpectrum ℤ | 1 < Valued.v (c.2 v)}.Finite :=
    FiniteAdeleRing.finite_valued_one_lt c.2
  have hinf : {v : HeightOneSpectrum ℤ | (pl v).1 = i}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ pl.symm (i, n))
      (fun a b h ↦ by simpa using h) (fun n ↦ by simp)
  refine hinf (hfin.subset fun v hv ↦ ?_)
  have hv1 : (pl v).1 = i := hv
  have hcv := congrArg (fun z : FiniteAdeleRing ℤ ℚ ↦ z v) (congrArg Prod.snd hc)
  change c.2 v * u v = ef {i} v at hcv
  rw [ef_apply, ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hv1))] at hcv
  have hval := congrArg Valued.v hcv
  rw [map_mul, valued_u, map_one] at hval
  change 1 < Valued.v (c.2 v)
  by_contra hle
  have : Valued.v (c.2 v) * γ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' (not_lt.mp hle)) γ_lt_one
  exact absurd hval this.ne

end R_151

end

end DartLean
