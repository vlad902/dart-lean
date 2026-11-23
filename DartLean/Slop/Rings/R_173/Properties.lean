module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Endomorphism.ScalarPlusFiniteRank
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_173.Def
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Endomorphism.EndFinsuppTranspose
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Endomorphism.EndDiagonalIdempotents
public import DartLean.Slop.Rings.R_173.MatrixUnits
public import DartLean.Slop.RingTheorems.T_189
public import DartLean.Slop.RingTheorems.T_593
public import DartLean.Slop.RingRelations.RR_142

@[expose] public section

/-! # `R_173`: ring-property facts

Proofs of `P_m` facts about `R_173` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000173` as a "scalar + finite rank" ring

The hypotheses of `DartLean/Slop/Endomorphism/ScalarPlusFiniteRank.lean` for `R_173 = ℚ·1 + FM_ω(ℚ)`. -/

namespace R_173

open EndFinsupp

/-- The inclusion `R_173 ↪ End_ℚ(ℚ^{(ℕ)})` as a `ℚ`-algebra map. -/
noncomputable def toEndAlg : R_173 →ₐ[ℚ] Module.End ℚ (ℕ →₀ ℚ) := R_173Sub.val

theorem toEndAlg_injective : Function.Injective toEndAlg := Subtype.val_injective

theorem toEndAlg_rankOne (i : ℕ) (w : ℕ →₀ ℚ) : ∃ a : R_173, toEndAlg a = rankOne i w :=
  ⟨⟨rankOne i w, R_173FM_le_R_173Sub (rankOne_mem_R_173FM i w)⟩, rfl⟩

theorem toEndAlg_fc (x : R_173) : ∃ q : ℚ,
    {j | (toEndAlg x - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q) (Finsupp.single j 1) ≠ 0}.Finite :=
  mem_R_173Sub.mp x.property

theorem toEndAlg_fr (x : R_173) : ∃ q : ℚ,
    (LinearMap.range (toEndAlg x - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q)).FG := by
  obtain ⟨q, hq⟩ := mem_R_173Sub.mp x.property
  exact ⟨q, mem_R_58S.mp (R_173FM_subset_R_58S hq)⟩

end R_173

end

section

/-- `RING_000173` ($\mathbb Q + FM_\omega(\mathbb Q)$) is **not** orthogonally finite
(`PROP_000039`, `has_on_left = false`).

DART's reason: *"the collection of $E_{ii}$ is an infinite orthogonal set of idempotents"*.  Each
diagonal matrix unit `E_{ii}` has a single nonzero entry, so it lies in `FM_ω(ℚ) ⊆ R_173`, and the
family `(E_{ii})_{i ∈ ℕ}` is an infinite family of nonzero pairwise orthogonal idempotents. -/
@[dart_ring_property]
theorem not_P_39_R_173 : ¬ P_39 R_173 :=
  EndFinsupp.not_P_39_of_diagUnit R_173.toEnd R_173.toEnd_injective fun i =>
    R_173.rankOne_mem_range i (Finsupp.single i (1 : ℚ))

end

section

/-- `RING_000173` ($\mathbb Q + FM_\omega(\mathbb Q)$) is **not** semisimple (`PROP_000005`,
`has_on_left = false`).

A semisimple ring is semilocal (`T_189`: `P_5 ↔ P_24 ∧ P_6`) and a semilocal ring is orthogonally
finite (`T_593`), but `R_173` carries the infinite orthogonal family `(E_{ii})_i`
(`not_P_39_R_173`). -/
@[dart_ring_property]
theorem not_P_5_R_173 : ¬ P_5 R_173 := fun h => not_P_39_R_173 (T_593 (T_189.mp h).1)

end

section

open R_173 in
/-- **`PROP_000017` for `RING_000173`**, from the uniform "scalar + finite rank" theory of
`DartLean/Slop/Endomorphism/ScalarPlusFiniteRank.lean`. -/
@[dart_ring_property]
theorem P_17_R_173 : P_17 R_173 :=
  ScalarFR.p17 toEndAlg toEndAlg_injective toEndAlg_rankOne toEndAlg_fr

end

section

open R_173 in
/-- **`PROP_000045` for `RING_000173`**, from the uniform "scalar + finite rank" theory of
`DartLean/Slop/Endomorphism/ScalarPlusFiniteRank.lean`. -/
@[dart_ring_property]
theorem P_45_R_173 : P_45 R_173 :=
  ScalarFR.p45 toEndAlg toEndAlg_injective toEndAlg_fr

end

section

open EndFinsupp

namespace R_173

/-! ### `RING_000173` (`ℚ + FM_ω(ℚ)`) is involutive

DART's recorded reason for `PROP_000163` is the *"transposition map"*.  Unlike its ambient ring
`R_15 = CFM_ω(ℚ)`, which is only column-finite, `R_173 = ℚ·1 + FM_ω(ℚ)` is transpose-stable: a
scalar matrix is symmetric, and `FM` — the matrices with only finitely many nonzero *entries*
(`mem_R_173FM_iff_entries`) — is obviously closed under swapping the two indices.  The general
machinery is `EndFinsupp.starRingOfTransposeStable`. -/

theorem entry_algebraMap (q : ℚ) (i j : ℕ) :
    entry (algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q) i j = if j = i then q else 0 := by
  classical
  rw [entry_def, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
    Finsupp.smul_apply, Finsupp.single_apply]
  by_cases h : j = i <;> simp [h]

theorem entry_sub (f g : Module.End ℚ (ℕ →₀ ℚ)) (i j : ℕ) :
    entry (f - g) i j = entry f i j - entry g i j := rfl

/-- A matrix with only finitely many nonzero entries is row-finite. -/
theorem rowFinite_of_mem_R_173FM {m : Module.End ℚ (ℕ →₀ ℚ)} (hm : m ∈ R_173FM) :
    RowFinite m := by
  intro i
  have hfin : {p : ℕ × ℕ | entry m p.1 p.2 ≠ 0}.Finite := mem_R_173FM_iff_entries.mp hm
  refine Set.Finite.subset (hfin.image Prod.snd) fun j hj => ⟨(i, j), hj, rfl⟩

theorem rowFinite_of_mem_R_173Sub {f : Module.End ℚ (ℕ →₀ ℚ)} (hf : f ∈ R_173Sub) :
    RowFinite f := by
  obtain ⟨q, hq⟩ := hf
  intro i
  refine Set.Finite.subset
    ((Set.finite_singleton i).union (rowFinite_of_mem_R_173FM hq i)) fun j hj => ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hcon
  refine hj ?_
  have h1 : entry (f - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q) i j = 0 :=
    not_not.mp fun h => hcon.2 h
  rw [entry_sub, entry_algebraMap, ite_eq_right hcon.1, sub_zero] at h1
  exact h1

theorem transpose_mem_R_173Sub {f : Module.End ℚ (ℕ →₀ ℚ)} (hf : f ∈ R_173Sub) :
    transpose f (rowFinite_of_mem_R_173Sub hf) ∈ R_173Sub := by
  classical
  obtain ⟨q, hq⟩ := id hf
  refine ⟨q, ?_⟩
  rw [mem_R_173FM_iff_entries]
  have hfin : {p : ℕ × ℕ | entry (f - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q) p.1 p.2 ≠ 0}.Finite :=
    mem_R_173FM_iff_entries.mp hq
  refine Set.Finite.subset (hfin.image Prod.swap) ?_
  rintro ⟨i, j⟩ hij
  refine ⟨(j, i), ?_, rfl⟩
  simp only [Set.mem_ofPred_eq, entry_sub, entry_algebraMap] at hij ⊢
  rw [entry_transpose] at hij
  by_cases h : i = j
  · subst h; exact hij
  · rw [ite_eq_right (Ne.symm h)] at hij
    rw [ite_eq_right h]
    exact hij

/-- **Transposition is an involutive anti-automorphism of `ℚ + FM_ω(ℚ)`.** -/
@[instance_reducible]
noncomputable def starRing : StarRing R_173 :=
  starRingOfTransposeStable R_173Sub (fun _ hf => rowFinite_of_mem_R_173Sub hf)
    fun _ hf => transpose_mem_R_173Sub hf

end R_173

/-- **`PROP_000163` ("involutive") for `RING_000173`**, `ℚ + FM_ω(ℚ)`. -/
@[dart_ring_property]
theorem P_163_R_173 : P_163 R_173 := ⟨R_173.starRing⟩

end

section

open EndFinsupp

/-! ### `PROP_000107` (simple-injective) fails for `RING_000173`

Left-handed witness (the transpose of DART's right-handed one): `T = FM` is a left ideal of
`R = ℚ·1 + FM`, and `f : T → R`, `x ↦ (∑ⱼ x eⱼ) ⊗ e₀*` (the sum of the finitely many nonzero
columns of `x`, placed in column `0`) is left `R`-linear with image the minimal left ideal
`R·E₀₀`.  An extension would be right multiplication by some `c ∈ R`, and `E_ii c = E_{i0}`
forces `(c e₀)ᵢ = 1` for **every** `i`, impossible for a finitely supported vector.

The right-handed cell follows by transposition (`R_173.starRing`, `P_163_R_173`). -/

namespace R_173

/-- `FM` as a left ideal of `R_173`. -/
noncomputable def fmIdeal : Ideal R_173 where
  carrier := {x | R_173.toEnd x ∈ R_173FM}
  add_mem' {x y} hx hy := by
    change R_173.toEnd (x + y) ∈ R_173FM
    rw [map_add]
    exact R_173FM_add_mem hx hy
  zero_mem' := by
    change R_173.toEnd 0 ∈ R_173FM
    rw [map_zero]
    exact R_173FM_zero_mem
  smul_mem' c {x} hx := by
    change R_173.toEnd (c * x) ∈ R_173FM
    rw [map_mul]
    exact R_173FM_mul_mem_left _ hx

/-- A rank-one column map as an element of `R_173`. -/
noncomputable def col (i : ℕ) (w : ℕ →₀ ℚ) : R_173 :=
  ⟨rankOne i w, R_173FM_le_R_173Sub (rankOne_mem_R_173FM i w)⟩

@[simp] theorem toEnd_col (i : ℕ) (w : ℕ →₀ ℚ) : R_173.toEnd (col i w) = rankOne i w := rfl

theorem col_mem_fmIdeal (i : ℕ) (w : ℕ →₀ ℚ) : col i w ∈ fmIdeal :=
  rankOne_mem_R_173FM i w

/-- The sum of the columns of `x ∈ FM`. -/
noncomputable def colSum (x : R_173) : ℕ →₀ ℚ := ∑ᶠ j, R_173.toEnd x (Finsupp.single j 1)

theorem colSum_col (i : ℕ) (w : ℕ →₀ ℚ) : colSum (col i w) = w := by
  simp only [colSum, toEnd_col]
  rw [finsum_eq_single _ i fun j hj => rankOne_single_of_ne hj w]
  exact rankOne_single_self i w

/-- The non-extendable map `x ↦ (∑ⱼ x eⱼ) ⊗ e₀*`. -/
noncomputable def sumMap : fmIdeal →ₗ[R_173] R_173 where
  toFun x := col 0 (colSum x)
  map_add' x y := by
    refine Subtype.ext ?_
    change rankOne 0 (colSum (x + y : R_173)) = rankOne 0 (colSum x) + rankOne 0 (colSum y)
    have hx : Function.HasFiniteSupport fun j => R_173.toEnd (x : R_173) (Finsupp.single j 1) :=
      x.property
    have hy : Function.HasFiniteSupport fun j => R_173.toEnd (y : R_173) (Finsupp.single j 1) :=
      y.property
    simp only [colSum, map_add, LinearMap.add_apply]
    rw [finsum_add_distrib hx hy]
    refine LinearMap.ext fun v => ?_
    simp [rankOne_apply, smul_add]
  map_smul' c x := by
    refine Subtype.ext ?_
    change rankOne 0 (colSum (c * x : R_173)) = R_173.toEnd c * rankOne 0 (colSum x)
    have hx : Function.HasFiniteSupport fun j => R_173.toEnd (x : R_173) (Finsupp.single j 1) :=
      x.property
    rw [mul_rankOne, colSum, colSum, map_mul]
    simp only [mul_apply_eq_comp]
    rw [map_finsum _ hx]

theorem sumMap_apply (x : fmIdeal) : sumMap x = col 0 (colSum x) := rfl

theorem range_sumMap : LinearMap.range sumMap = Ideal.span {col 0 (Finsupp.single 0 1)} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine Ideal.mem_span_singleton'.mpr ⟨col 0 (colSum x), Subtype.ext ?_⟩
    change rankOne 0 (colSum x) * rankOne 0 (Finsupp.single 0 1) = rankOne 0 (colSum x)
    rw [rankOne_mul, Finsupp.single_eq_same, one_smul]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨⟨_, col_mem_fmIdeal 0 _⟩, by rw [sumMap_apply, colSum_col]⟩

end R_173

open R_173 in
/-- **`RING_000173` is not left simple-injective.** -/
@[dart_ring_property]
theorem not_P_107_left_R_173 : ¬ P_107.left R_173 := by
  intro h
  have hsimple : IsSimpleModule R_173 (LinearMap.range sumMap) := by
    rw [isSimpleModule_iff_isAtom, range_sumMap]
    exact ScalarFR.isAtom_span toEndAlg toEndAlg_injective toEndAlg_rankOne
      (Finsupp.single_ne_zero.mpr one_ne_zero) rfl
  obtain ⟨g, hg⟩ := h fmIdeal sumMap hsimple
  set c := g 1
  have hcoord : ∀ i, R_173.toEnd c (Finsupp.single 0 1) i = 1 := by
    intro i
    have h1 := hg (col i (Finsupp.single i 1)) (col_mem_fmIdeal i _)
    have h2 : g (col i (Finsupp.single i 1)) = col i (Finsupp.single i 1) * c := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [h2, sumMap_apply] at h1
    have h3 := congrArg (fun t => R_173.toEnd t (Finsupp.single 0 1)) h1
    simp only [map_mul, mul_apply_eq_comp, toEnd_col, rankOne_apply] at h3
    rw [colSum_col, Finsupp.single_eq_same, one_smul] at h3
    have h4 := congrArg (fun v : ℕ →₀ ℚ => v i) h3
    simpa using h4
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (R_173.toEnd c (Finsupp.single 0 1)).support
  rw [Finsupp.notMem_support_iff] at hi
  exact one_ne_zero ((hcoord i).symm.trans hi)

end

section

open R_173 in
/-- **`PROP_000144` for `RING_000173`**, from the uniform "scalar + finite rank" theory of
`DartLean/Slop/Endomorphism/ScalarPlusFiniteRank.lean`. -/
@[dart_ring_property]
theorem P_144_R_173 : P_144 R_173 :=
  ScalarFR.p144 toEndAlg toEndAlg_injective toEndAlg_rankOne

end

section

open R_173 in
/-- **`PROP_000148` (max ring) for `RING_000173`, on the left.**  Every nonzero left module
is either semisimple (generated by the images of the minimal left ideals `R·E_jj`) or has a
nonzero quotient on which the ring acts through `R/S ≅ ℚ`; see `ScalarFR.p148_left`. -/
@[dart_ring_property]
theorem P_148_left_R_173 : P_148.left R_173 :=
  ScalarFR.p148_left toEndAlg toEndAlg_injective toEndAlg_rankOne toEndAlg_fr

end

end DartLean
