module

public import DartLean.Slop.Rings.R_15.Properties
public import DartLean.Slop.RingProperties.P_14.Meta
public import DartLean.Slop.Rings.R_58.Def
public import DartLean.Slop.Rings.R_58.AntiAutCl
public import DartLean.Slop.Rings.R_58.IndexZeroStepC
public import DartLean.RingProperties.P_162.Def
public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.Rings.R_15.Split
public import DartLean.RingProperties.P_44.Def
public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_52.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.Rings.R_58.Lift
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Endomorphism.AlmostDisjointProjections
public import DartLean.Slop.Annihilators.HereditaryBaerOrthFinite
public import DartLean.Slop.Regular.OreIBN

@[expose] public section

/-! # `R_58`: ring-property facts

Proofs of `P_m` facts about `R_58` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `PROP_000003`: `R_58 = T/S` is a simple ring.  The work is in `R_58_isSimpleRing`
(`R_58/Def.lean`): a nonzero element of an ideal of `T/S` lifts to an infinite-rank endomorphism
`f` of `ℕ →₀ ℚ`, and `g f h = 1` for suitable `g, h`. -/
@[dart_ring_property]
theorem P_3_R_58 : P_3 R_58 := R_58_isSimpleRing

end

section

open R_15.Split

/-- `mk (ι₂ π₂) ≠ 0` in `R_58 = T/S`: `ι₂ π₂` has infinite rank, so it is not in the finite-rank
ideal `S`. -/
theorem R_58_mk_ι₂_mul_π₂_ne_zero : R_58.mk (ι₂ * π₂) ≠ 0 := by
  intro h
  exact range_ι₂_comp_π₂_not_fg (mem_R_58S.mp (R_58.mk_eq_zero_iff.mp h))

/-- `PROP_000041`: `R_58` is **not** Dedekind finite.

`V ≅ V ⊕ V` gives `π₁ ι₁ = 1` in `T` while `ι₁ π₁ = 1 - ι₂ π₂ ≠ 1`; both identities survive the
quotient `T ↠ T/S` because `ι₂ π₂` has infinite rank and so stays outside `S`. -/
@[dart_ring_property]
theorem not_P_41_R_58 : ¬ P_41 R_58 := by
  dsimp [P_41]
  intro hdf
  have hπι : R_58.mk π₁ * R_58.mk ι₁ = 1 := by
    rw [← map_mul]
    exact (congrArg R_58.mk π₁_mul_ι₁).trans (map_one _)
  have hιπ : R_58.mk ι₁ * R_58.mk π₁ = 1 := hdf.mul_eq_one_symm hπι
  have hsum : R_58.mk ι₁ * R_58.mk π₁ + R_58.mk ι₂ * R_58.mk π₂ = 1 := by
    rw [← map_mul, ← map_mul, ← map_add]
    exact (congrArg R_58.mk ι₁_mul_π₁_add_ι₂_mul_π₂).trans (map_one _)
  rw [hιπ] at hsum
  have : R_58.mk ι₂ * R_58.mk π₂ = 0 := by
    have := hsum
    linear_combination (norm := abel) this
  rw [← map_mul] at this
  exact R_58_mk_ι₂_mul_π₂_ne_zero this

end

section

/-- `R_58` is not semisimple: a semisimple ring is Artinian, and an Artinian ring is Dedekind
finite, but `R_58` is not (`not_P_41_R_58` — `π₁ι₁ = 1` while `ι₁π₁ ≠ 1`). -/
@[dart_ring_property]
theorem not_P_5_R_58 : ¬ P_5 R_58 := by
  dsimp [P_5]
  intro hss
  have := hss
  have : IsArtinianRing R_58 := inferInstance
  exact not_P_41_R_58 (inferInstance : IsDedekindFiniteMonoid R_58)

end

section

/-! ### `R_58` is not Baer (`PROP_000007`)

Blocks `A_n = {m | (unpair m).1 = n}` give idempotents `[E_n] = [proj A_n]`.  If the right
annihilator of `X = {[E_n]}` were `gQ` for an idempotent `g = [G]`, then `E_n G` has finite rank, so
its values vanish outside a finite set `s_n`; pick `a_n ∈ A_n \ s_n` and `y = proj {a_n}`.  Each
`E_n y = proj {a_n}` has finite rank, so `[y] ∈ r(X) = gQ`, i.e. `G y − y` has finite rank and its
values vanish outside a finite `t`.  For `a_n ∉ t` the vector `v = G (y e_{a_n})` has
`v(a_n) = 1`, but `(E_n v)(a_n) = v(a_n)` must vanish as `a_n ∉ s_n`.  (Goodearl, *von Neumann
Regular Rings*, Ex. 9.34.)  We argue in `R_58ᵐᵒᵖ` via `P_7.symmetric`. -/

open AlmostDisjointProj R_58 MulOpposite

/-- **`R_58` is not a Baer ring.** -/
@[dart_ring_property]
theorem not_P_7_R_58 : ¬ P_7 R_58 := by
  classical
  intro h
  have hop : P_7 R_58ᵐᵒᵖ := P_7.symmetric h
  set X : Set R_58ᵐᵒᵖ := Set.range (fun n => op (R_58.mk (proj (DartLean.OsofskyHered.block n)))) with hX
  obtain ⟨e', he', hspan⟩ := (P7.isCompl_iff_eq_span _).mp (hop X)
  have he'mem : e' ∈ leftAnnihilator X := hspan ▸ Ideal.mem_span_singleton_self e'
  obtain ⟨G, hG⟩ : ∃ G : Module.End ℚ (ℕ →₀ ℚ), R_58.mk G = unop e' :=
    R_58.mk_surjective (unop e')
  -- `g = [G]` annihilates every `[E_n]` from the right.
  have ha : ∀ n, R_58.mk (proj (DartLean.OsofskyHered.block n) * G) = 0 := by
    intro n
    have h0 : e' * op (R_58.mk (proj (DartLean.OsofskyHered.block n))) = 0 := he'mem _ ⟨n, rfl⟩
    have : R_58.mk (proj (DartLean.OsofskyHered.block n)) * unop e' = 0 := by
      simpa using congrArg unop h0
    rwa [← hG, mk_mul] at this
  -- Everything in the right annihilator is fixed by `g`.
  have hb : ∀ y : R_58, (∀ n, R_58.mk (proj (DartLean.OsofskyHered.block n)) * y = 0) → unop e' * y = y := by
    intro y hy
    have hmem : op y ∈ leftAnnihilator X := by
      rintro _ ⟨n, rfl⟩
      simpa using congrArg op (hy n)
    rw [hspan] at hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    rw [smul_eq_mul] at hr
    have hy' : y = unop e' * unop r := by rw [← unop_op y, ← hr]; rfl
    have hidem : unop e' * unop e' = unop e' := by
      rw [← unop_mul, he'.eq]
    rw [hy', ← mul_assoc, hidem]
  -- Finite exceptional sets for `E_n G`.
  choose s hs using fun n => exists_finset_of_mk_eq_zero (ha n)
  have hpair : ∀ n, ∃ k, Nat.pair n k ∉ s n := by
    intro n
    obtain ⟨k, _, hk⟩ := exists_notMem_of_injective
      (a := fun k => Nat.pair n k) (fun a b hab => by simpa using hab) (s n) ∅
    exact ⟨k, hk⟩
  choose k hk using hpair
  set a : ℕ → ℕ := fun n => Nat.pair n (k n) with ha_def
  have haA : ∀ n, a n ∈ DartLean.OsofskyHered.block n := fun n => by simp [DartLean.OsofskyHered.block, a]
  have ha_inj : Function.Injective a := by
    intro n m hnm
    have := congrArg (fun i => (Nat.unpair i).1) hnm
    simpa [a] using this
  set y := proj (Set.range a) with hy_def
  have hyX : ∀ n, R_58.mk (proj (DartLean.OsofskyHered.block n)) * R_58.mk y = 0 := by
    intro n
    rw [mk_mul, hy_def, proj_mul]
    refine mk_eq_zero_iff_fg.mpr (fg_range_proj ((Set.finite_singleton (a n)).subset ?_))
    rintro _ ⟨hmA, ⟨j, rfl⟩⟩
    have : j = n := by simpa [DartLean.OsofskyHered.block, a] using hmA
    simp [this]
  have hfix := hb _ hyX
  rw [← hG, mk_mul, ← sub_eq_zero, ← map_sub] at hfix
  obtain ⟨t, ht⟩ := exists_finset_of_mk_eq_zero hfix
  obtain ⟨n, -, hn⟩ := exists_notMem_of_injective ha_inj t ∅
  set v : ℕ →₀ ℚ := Finsupp.single (a n) 1 with hv
  have hyv : y v = v := by
    ext i
    rw [hy_def, proj_apply]
    split_ifs with hi
    · rfl
    · rw [hv, Finsupp.single_apply]
      split_ifs with h'
      · exact absurd ⟨n, h'⟩ hi
      · rfl
  have h1 : G (y v) (a n) = 1 := by
    have := ht v (a n) hn
    rw [LinearMap.sub_apply, mul_apply_eq_comp, Finsupp.sub_apply, sub_eq_zero] at this
    rw [this, hyv, hv, Finsupp.single_eq_same]
  have h0 := hs n (y v) (a n) (hk n)
  simp only [mul_apply_eq_comp, proj_apply, haA n, ↓reduceIte, h1] at h0
  exact one_ne_zero h0

end

section

/-- **`PROP_000014` (von Neumann regular) for `RING_000058`.**

DART's reason: *"Quotient of von Neumann regular ring."*  `RING_000058` is by construction
`R_15 / R_58S` (`R_58S.ringCon.Quotient`), `R_15` is von Neumann regular (`P_14_R_15`), and
regularity passes to proper quotients (`MP_4_P_14`). -/
@[dart_ring_property]
theorem P_14_R_58 : P_14 R_58 :=
  MP_4_P_14 R_58S R_58S_ne_top P_14_R_15

end

section

open R_15.Split

/-- `PROP_000044`: `R_58` does **not** have invariant basis number.

The splitting `V ≅ V ⊕ V` of the countable-dimensional space gives four elements of `T` satisfying
`π_i ι_j = δ_ij` and `ι₁ π₁ + ι₂ π₂ = 1`; these are ring identities, so their images in `T/S`
satisfy the same relations, which is exactly `not_invariantBasisNumber_of_split`'s hypothesis
(`R_58 ≅ R_58²` as left modules over itself).

`P_44` is a `SymmetricRingProperty`, so this covers DART's `has_on_left = has_on_right = false`. -/
@[dart_ring_property]
theorem not_P_44_R_58 : ¬ P_44 R_58 := by
  dsimp [P_44]
  refine not_invariantBasisNumber_of_split
    (a₁ := R_58.mk ι₁) (a₂ := R_58.mk ι₂) (b₁ := R_58.mk π₁) (b₂ := R_58.mk π₂)
    ?_ ?_ ?_ ?_ ?_
  · rw [← map_mul]; exact (congrArg R_58.mk π₁_mul_ι₁).trans (map_one _)
  · rw [← map_mul]; exact (congrArg R_58.mk π₁_mul_ι₂).trans (map_zero _)
  · rw [← map_mul]; exact (congrArg R_58.mk π₂_mul_ι₁).trans (map_zero _)
  · rw [← map_mul]; exact (congrArg R_58.mk π₂_mul_ι₂).trans (map_one _)
  · rw [← map_mul, ← map_mul, ← map_add]
    exact (congrArg R_58.mk ι₁_mul_π₁_add_ι₂_mul_π₂).trans (map_one _)

end

section

/-- **`PROP_000052` (clean) for `RING_000058`.**

DART records `has = true`, two-sided, with the reason *"homomorphic image of a clean ring"* —
`R_58 = T/S` with `T = R_15 = End_ℚ(ℚ^{(ℕ)})` and `S` the ideal of finite-rank endomorphisms.

Both halves of that reason are here:

* `P_52_R_15` — `T` is clean.  Not by "unit regular ⟹ clean" (`T` is not unit regular, not even
  Dedekind finite), but because `T` is **right self-injective** (`EndSelfInjective`) and von
  Neumann regular, so `Tᵐᵒᵖ` is a regular left CS ring, hence clean by Camillo–Khurana–Lam–
  Nicholson–Zhou; cleanness is left-right symmetric.
* `IsClean.surjective` — cleanness passes along any surjective ring hom: `a = e + u` maps to
  `φ a = φ e + φ u` with `φ e` idempotent and `φ u` a unit.  (This is also `MP_4_P_52`.) -/
@[dart_ring_property]
theorem P_52_R_58 : P_52 R_58 :=
  IsClean.surjective (R := R_15) (S := R_58) P_52_R_15 R_58.mk R_58.mk_surjective

end

section

/-! ### `R_58` is neither left nor right hereditary (`PROP_000070`)

Block projections `e S = [proj {n | (unpair n).1 ∈ S}]` form a `Set ℕ`-indexed Boolean family of
idempotents of `R_58` with `e {i} ≠ 0`; apply Osofsky's ultrafilter argument
(`not_P_70_left_of_booleanIdempotents`) to `R_58` and `R_58ᵐᵒᵖ`. -/

namespace R_58.Hereditary

open AlmostDisjointProj

/-- The block of indices `n` whose first `Nat.unpair` component lies in `S`. -/
def blk (S : Set ℕ) : Set ℕ := {n | (Nat.unpair n).1 ∈ S}

noncomputable def e (S : Set ℕ) : R_58 := R_58.mk (proj (blk S))

theorem e_inter (S T : Set ℕ) : e (S ∩ T) = e S * e T := by
  unfold e
  rw [← map_mul, proj_mul]
  rfl

theorem e_empty : e ∅ = 0 := by
  unfold e
  rw [R_58.mk_eq_zero_iff, mem_R_58S]
  have : blk ∅ = ∅ := by ext; simp [blk]
  rw [this]
  exact fg_range_proj Set.finite_empty

theorem e_single_ne_zero (i : ℕ) : e {i} ≠ 0 := by
  intro h
  unfold e at h
  rw [R_58.mk_eq_zero_iff, mem_R_58S] at h
  refine not_fg_range_proj ?_ h
  refine Set.infinite_of_injective_forall_mem (f := fun k => Nat.pair i k) ?_ ?_
  · intro a b hab
    simpa using hab
  · intro k
    simp [blk]

end R_58.Hereditary

/-- **`R_58` is not left hereditary.** -/
@[dart_ring_property]
theorem not_P_70_left_R_58 : ¬ P_70.left R_58 :=
  not_P_70_left_of_booleanIdempotents R_58.Hereditary.e R_58.Hereditary.e_inter
    R_58.Hereditary.e_empty R_58.Hereditary.e_single_ne_zero

/-- **`R_58` is not right hereditary.** -/
@[dart_ring_property]
theorem not_P_70_right_R_58 : ¬ P_70.right R_58 :=
  not_P_70_left_of_booleanIdempotents (R := R_58ᵐᵒᵖ) (fun S => MulOpposite.op (R_58.Hereditary.e S))
    (fun S T => by
      rw [← MulOpposite.op_mul, ← R_58.Hereditary.e_inter, Set.inter_comm])
    (by simp [R_58.Hereditary.e_empty])
    (fun i => by simpa using R_58.Hereditary.e_single_ne_zero i)

end

section

/-! ### `R_58` is not anti-automorphic (`PROP_000162`)

`R_58 = End_ℚ(ℚ^(ℕ)) / (finite rank)` has no anti-automorphism.  Given `σ : R_58 ≃+* R_58ᵐᵒᵖ`, let `D` lift `d = σ(d₀)`,
`d₀ = diag(0, 1, 2, …)`.

* By the corner lemma (`R_58.hyp_of_lift`), every `p(D)`, `p ≠ 0`, and every
  compression `p(BDB|_Z)` along a `D`-invariant complement with `[B, D] ∈ F` has index `0`.
* Hence (`R_58.mem_torsion`) every vector is `D`-torsion with
  finite-dimensional primary components, infinitely many of them nonzero.
* `R_58.no_least_of_hyp` produces `y` for which there is no least idempotent
  `p` commuting with `d` with `y (1 − p) = 0`; but `Int(d)`, the transport of
  `Cl(d₀)` (`R_58.int_d`), says there is one.

`¬ PROP_000163` (involutive) follows from the rule base (163 ⟹ 162). -/

open R_58

/-- **`R_58` has no anti-automorphism.** -/
@[dart_ring_property]
theorem not_P_162_R_58 : ¬ P_162 R_58 := by
  rintro ⟨σ⟩
  obtain ⟨D, hD⟩ := mk_surjective' (d σ)
  have hH := hyp_of_lift σ hD
  have hinf : ¬ FiniteDimensional ℚ (ℕ →₀ ℚ) := by
    intro hfin
    have hrank : Module.rank ℚ (ℕ →₀ ℚ) < Cardinal.aleph0 := Module.rank_lt_aleph0 ℚ _
    rw [rank_R_15_module] at hrank
    exact lt_irrefl _ hrank
  obtain ⟨y, G, hGi, hGc, hyG, hno⟩ := R_58.no_least_of_hyp hH hinf
  obtain ⟨p, -, hpc, hyp, hleast⟩ := int_d σ (R_58.mk y)
  obtain ⟨P, rfl⟩ := mk_surjective' p
  have hfr : ∀ X : Module.End ℚ (ℕ →₀ ℚ), R_58.mk X = 0 → X.HasFiniteRange := fun X hX =>
    LinearMap.hasFiniteRange_iff_range.mpr (mem_R_58S.mp (R_58.mk_eq_zero_iff.mp hX))
  have hGd : ∀ r, Commute (R_58.mk (G r)) (d σ) := fun r => by
    rw [← hD]
    change R_58.mk _ * R_58.mk _ = R_58.mk _ * R_58.mk _
    rw [← map_mul, ← map_mul, (hGc r).eq]
  refine hno P ?_ (hfr _ ?_) fun r => hfr _ ?_
  · refine mk_eq_mk_iff.mp ?_
    rw [map_mul, map_mul, hD]
    exact hpc.eq
  · rw [map_sub, map_mul, ← mul_one (R_58.mk y), mul_assoc, one_mul, ← mul_sub]
    exact hyp
  · have hidem : IsIdempotentElem (1 - R_58.mk (G r)) := by
      refine IsIdempotentElem.one_sub ?_
      change R_58.mk _ * R_58.mk _ = R_58.mk _
      rw [← map_mul, (hGi r).eq]
    have hcomm : Commute (1 - R_58.mk (G r)) (d σ) := (Commute.one_left _).sub_left (hGd r)
    have hy0 : R_58.mk y * (1 - (1 - R_58.mk (G r))) = 0 := by
      rw [sub_sub_cancel, ← map_mul, R_58.mk_eq_zero_iff, mem_R_58S]
      exact LinearMap.hasFiniteRange_iff_range.mp (hyG r)
    have h := hleast _ hidem hcomm hy0
    rw [mul_sub, mul_one, sub_eq_self] at h
    rw [map_mul]
    exact h

end

end DartLean
