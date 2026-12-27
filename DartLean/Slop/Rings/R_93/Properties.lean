module

public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.Regular.EndVonNeumannRegular
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.Rings.R_93.MatrixUnits
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.Regular.RegularSocleHereditary
public import DartLean.Slop.Regular.RegularCountablyGenerated
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Rings.R_93.P_107
public import DartLean.Slop.Endomorphism.EndSmulRightAtom
public import DartLean.Slop.Rings.R_93.Structure

@[expose] public section

/-! # `R_93`: ring-property facts

Proofs of `P_m` facts about `R_93` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open EndVNR

/-! ### `RING_000093` is von Neumann regular

`R_93 = ℚ·1 ⊕ S` sits inside `T = End_ℚ(V)`, which *is* von Neumann regular, but a regular
inverse taken in `T` need not land back in `R_93`.  The point of the proof below is that one can
always correct it, with no choice of complements:

* If `x ∈ S` (scalar part `0`), pick `g ∈ T` with `x g x = x` and replace it by `g x g ∈ S`;
  `x (g x g) x = x` still, and `g x g` has rank at most that of `x`.
* If the scalar part `q` is nonzero, write `x = q·A` with `A = 1 + h`, `h = q⁻¹·x − 1 ∈ S`.
  Pick `g ∈ T` with `A g A = A` and put `c = A h`.  Because `A` and `h` **commute**
  (`(1+h)h = h(1+h)`), `c` is simultaneously a left multiple *and* a right multiple of `A`, so
  `A g c = c` and `c g A = c`; hence `k := g c g` satisfies `A k A = c` and
  `A (1 − k) A = A² − c = A² − A h = A`.  Then `y = q⁻¹·(1 − k)` lies in `ℚ·1 + S = R_93` and
  `x y x = x`.

`c = A h = h A` is the operator-theoretic statement "`im c ⊆ im A` and `ker A ⊆ ker c`", which
is what makes the naive correction work; writing it as a *commuting* product removes the need for
any decomposition `V = W ⊕ W'`. -/

/-- The regular-inverse correction inside the socle: if `X` lies in the finite-rank ideal and
`X g X = X` in the ambient `End`, then `g X g` also lies in the ideal and inverts `X`. -/
theorem R_93_regular_socle {X g : Module.End ℚ (ℕ →₀ ℚ)} (hX : X ∈ R_58S)
    (hg : X = X * g * X) : (g * X * g) ∈ R_58S ∧ X = X * (g * X * g) * X := by
  refine ⟨TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hX), ?_⟩
  have h1 : X * (g * X * g) * X = (X * g * X) * g * X := by simp only [mul_assoc]
  rw [h1, ← hg, ← hg]

/-- **`PROP_000014` (von Neumann regular) for `RING_000093`.**  `P_14` is a
`SymmetricRingProperty`, so this covers DART's `has_on_left = has_on_right = true`. -/
@[dart_ring_property]
theorem P_14_R_93 : P_14 R_93 := by
  dsimp [P_14]
  intro x
  obtain ⟨q, hq⟩ := mem_R_93Sub.mp x.property
  set X : Module.End ℚ (ℕ →₀ ℚ) := x.val with hXdef
  have hq' : X - q • (1 : Module.End ℚ (ℕ →₀ ℚ)) ∈ R_58S := by
    rwa [← Algebra.algebraMap_eq_smul_one]
  rcases eq_or_ne q 0 with rfl | hq0
  · have hX : X ∈ R_58S := by simpa using hq'
    obtain ⟨g, hg⟩ := isVonNeumannRegular_moduleEnd (K := ℚ) (V := ℕ →₀ ℚ) X
    obtain ⟨hmem, heq⟩ := R_93_regular_socle hX hg
    exact ⟨⟨g * X * g, R_58S_le_R_93Sub hmem⟩, Subtype.ext heq⟩
  · set h : Module.End ℚ (ℕ →₀ ℚ) := q⁻¹ • (X - q • 1) with hhdef
    have hhmem : h ∈ R_58S := by
      rw [hhdef, Algebra.smul_def]
      exact TwoSidedIdeal.mul_mem_left _ _ _ hq'
    set A : Module.End ℚ (ℕ →₀ ℚ) := 1 + h with hAdef
    have hXA : X = q • A := by
      rw [hAdef, hhdef, smul_add, smul_smul, mul_inv_cancel₀ hq0, one_smul]
      abel
    have hcomm : A * h = h * A := by rw [hAdef]; noncomm_ring
    set c : Module.End ℚ (ℕ →₀ ℚ) := A * h with hcdef
    have hcmem : c ∈ R_58S := TwoSidedIdeal.mul_mem_left _ _ _ hhmem
    obtain ⟨g, hg⟩ := isVonNeumannRegular_moduleEnd (K := ℚ) (V := ℕ →₀ ℚ) A
    set k : Module.End ℚ (ℕ →₀ ℚ) := g * c * g with hkdef
    have hkmem : k ∈ R_58S :=
      TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hcmem)
    have hAgc : A * g * c = c := by
      rw [hcdef]
      have e : A * g * (A * h) = A * g * A * h := by simp only [mul_assoc]
      rw [e, ← hg]
    have hcgA : c * (g * A) = c := by
      have hc' : c = h * A := by rw [hcdef]; exact hcomm
      rw [hc']
      have e : h * A * (g * A) = h * (A * g * A) := by simp only [mul_assoc]
      rw [e, ← hg]
    have hAkA : A * k * A = c := by
      have hgrp : A * k * A = (A * g * c) * (g * A) := by rw [hkdef]; simp only [mul_assoc]
      rw [hgrp, hAgc, hcgA]
    have hkey : A * (1 - k) * A = A := by
      have e1 : A * (1 - k) * A = A * A - A * k * A := by rw [mul_sub, mul_one, sub_mul]
      rw [e1, hAkA, hcdef, hAdef]
      noncomm_ring
    refine ⟨⟨q⁻¹ • (1 - k), ?_⟩, ?_⟩
    · refine mem_R_93Sub.mpr ⟨q⁻¹, ?_⟩
      have hsplit : q⁻¹ • (1 - k) - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q⁻¹ = -(q⁻¹ • k) := by
        rw [Algebra.algebraMap_eq_smul_one, smul_sub]; abel
      rw [hsplit, Algebra.smul_def]
      exact TwoSidedIdeal.neg_mem _ (TwoSidedIdeal.mul_mem_left _ _ _ hkmem)
    · refine Subtype.ext ?_
      change X = X * (q⁻¹ • (1 - k)) * X
      rw [hXA]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [hkey]
      congr 1
      field_simp

end

section

open R_93 in
/-- **`PROP_000017` for `RING_000093`**, from the uniform "scalar + finite rank" theory of
`DartLean/Slop/Endomorphism/ScalarPlusFiniteRank.lean`. -/
@[dart_ring_property]
theorem P_17_R_93 : P_17 R_93 :=
  ScalarFR.p17 toEndAlg toEndAlg_injective toEndAlg_rankOne toEndAlg_fr

end

section

open MatrixUnits

/-! ### `DIM_000002` (composition length) for `RING_000093`: `∞` on both sides

The Michler–Villamayor ring `R_93 = ℚ·1 + Soc(R_15)` contains every `ω × ω` matrix unit
(`R_93_mu_mem`).  The diagonal ones `E_{nn}` form an infinite family of nonzero pairwise
orthogonal idempotents, so `R_93` is **not orthogonally finite** (`PROP_000039`), and a semilocal
ring — in particular an Artinian one — is orthogonally finite
(`orthogonallyFinite_of_isArtinianRing_quotient`).  `P_39` is symmetric, so the same family
settles DART's right-hand cell. -/

/-- The diagonal matrix units `E_{nn}` as elements of `R_93`. -/
noncomputable def R_93.diagE (n : ℕ) : R_93 := ⟨mu n n, R_93_mu_mem n n⟩

@[simp] theorem R_93.toEnd_diagE (n : ℕ) : R_93.toEnd (R_93.diagE n) = mu n n := rfl

theorem R_93.diagE_orthogonalIdempotents : OrthogonalIdempotents R_93.diagE where
  idem n := R_93.toEnd_injective (by rw [map_mul]; simp [mu_mul])
  ortho i j hij := R_93.toEnd_injective (by rw [map_mul, map_zero]; simp [mu_mul, hij])

theorem R_93.diagE_ne_zero (n : ℕ) : R_93.diagE n ≠ 0 :=
  fun h => mu_ne_zero n n (by rw [← R_93.toEnd_diagE n, h, map_zero])

/-- **`RING_000093` is not orthogonally finite** (`PROP_000039`): the diagonal matrix units are an
infinite family of nonzero orthogonal idempotents. -/
@[dart_ring_property]
theorem not_P_39_R_93 : ¬ P_39 R_93 :=
  fun h => h ⟨R_93.diagE, R_93.diagE_orthogonalIdempotents, R_93.diagE_ne_zero⟩

end

section

open R_93 in
/-- **`PROP_000045` for `RING_000093`**, from the uniform "scalar + finite rank" theory of
`DartLean/Slop/Endomorphism/ScalarPlusFiniteRank.lean`. -/
@[dart_ring_property]
theorem P_45_R_93 : P_45 R_93 :=
  ScalarFR.p45 toEndAlg toEndAlg_injective toEndAlg_fr

end

section

open Module (Dual)

/-! ### `PROP_000070` (hereditary) for `RING_000093`, on both sides

`R = ℚ·1 + S` with `S` the finite-rank maps of `V = ℚ^{(ℕ)}`.  On either side `S` is a sum of
minimal one-sided ideals (generated by rank-one maps), hence a semisimple module, and `R` is von
Neumann regular, so every one-sided ideal inside `S` is projective
(`RegularSocleHereditary.projective_of_isSemisimpleModule_ideal`).  A one-sided ideal `L ⊄ S`
contains some `x = x y x` with nonzero scalar part; `f = y x` (resp. `x y` on the right) is an
idempotent of `L` with `1 - f ∈ S`, and `L = Rf ⊕ {l ∈ L | l f = 0}` with the second summand
inside `S`. -/

namespace R_93

open RegularSocleHereditary

/-- `x = x y x` with `x ∉ S` forces `toQ y · toQ x = 1`. -/
theorem toQ_mul_eq_one {x y : R_93} (hxy : x = x * y * x) (hx : R_93.toEnd x ∉ R_58S) :
    R_93.toQ y * R_93.toQ x = 1 := by
  have hx0 : R_93.toQ x ≠ 0 := fun h => hx (toQ_eq_zero_iff.mp h)
  have h1 := congrArg R_93.toQ hxy
  rw [map_mul, map_mul] at h1
  have h2 : R_93.toQ x * (R_93.toQ y * R_93.toQ x - 1) = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h hx0
  · linear_combination h

/-- The finite-rank elements are a semisimple left module. -/
instance isSemisimpleModule_socIdeal : IsSemisimpleModule R_93 socIdeal := by
  set s : Set (Dual ℚ (ℕ →₀ ℚ) × (ℕ →₀ ℚ)) := {q | q.1 ≠ 0 ∧ q.2 ≠ 0}
  set p : Dual ℚ (ℕ →₀ ℚ) × (ℕ →₀ ℚ) → Ideal R_93 := fun q =>
    Ideal.span {rankOneElt q.1 q.2}
  have hss : IsSemisimpleModule R_93 ↥(⨆ q ∈ s, p q) :=
    isSemisimpleModule_biSup_of_isSemisimpleModule_submodule fun q hq => by
      have : IsSimpleModule R_93 (p q) := isSimpleModule_iff_isAtom.mpr
        (EndFinsupp.isAtom_span_smulRight_sub R_93.toEnd R_93.toEnd_injective
          smulRight_mem_range hq.1 hq.2 rfl)
      infer_instance
  have hle : socIdeal ≤ ⨆ q ∈ s, p q := by
    intro z hz
    obtain ⟨n, ψ, w, rfl⟩ := exists_sum_rankOneElt hz
    refine sum_mem fun i _ => ?_
    by_cases h : ψ i ≠ 0 ∧ w i ≠ 0
    · exact (le_biSup p (show (ψ i, w i) ∈ s from h)) (Ideal.mem_span_singleton_self _)
    · have : rankOneElt (ψ i) (w i) = 0 := by
        refine R_93.toEnd_injective (LinearMap.ext fun v => ?_)
        rcases not_and_or.mp h with h' | h' <;> push Not at h' <;> simp [h']
      rw [this]
      exact zero_mem _
  exact IsSemisimpleModule.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle)

/-- The finite-rank elements, as a right ideal (a left ideal of `R_93ᵐᵒᵖ`). -/
noncomputable def socIdealOp : Ideal R_93ᵐᵒᵖ where
  carrier := {z | R_93.toEnd z.unop ∈ R_58S}
  add_mem' {x y} hx hy := by
    change R_93.toEnd (x.unop + y.unop) ∈ R_58S
    rw [map_add]
    exact R_58S.add_mem hx hy
  zero_mem' := by
    change R_93.toEnd 0 ∈ R_58S
    rw [map_zero]
    exact R_58S.zero_mem
  smul_mem' c {x} hx := by
    change R_93.toEnd (x.unop * c.unop) ∈ R_58S
    rw [map_mul]
    exact R_58S.mul_mem_right _ _ hx

/-- The finite-rank elements are a semisimple right module. -/
instance isSemisimpleModule_socIdealOp : IsSemisimpleModule R_93ᵐᵒᵖ socIdealOp := by
  set s : Set (Dual ℚ (ℕ →₀ ℚ) × (ℕ →₀ ℚ)) := {q | q.1 ≠ 0 ∧ q.2 ≠ 0}
  set p : Dual ℚ (ℕ →₀ ℚ) × (ℕ →₀ ℚ) → Ideal R_93ᵐᵒᵖ := fun q =>
    Ideal.span {MulOpposite.op (rankOneElt q.1 q.2)}
  have hss : IsSemisimpleModule R_93ᵐᵒᵖ ↥(⨆ q ∈ s, p q) :=
    isSemisimpleModule_biSup_of_isSemisimpleModule_submodule fun q hq => by
      have : IsSimpleModule R_93ᵐᵒᵖ (p q) := isSimpleModule_iff_isAtom.mpr
        (EndFinsupp.isAtom_span_smulRight_sub_op R_93.toEnd R_93.toEnd_injective
          smulRight_mem_range hq.1 hq.2 rfl)
      infer_instance
  have hle : socIdealOp ≤ ⨆ q ∈ s, p q := by
    intro z hz
    obtain ⟨n, ψ, w, hsum⟩ := exists_sum_rankOneElt (z := z.unop) hz
    have hz' : z = ∑ i, MulOpposite.op (rankOneElt (ψ i) (w i)) := by
      refine MulOpposite.unop_injective ?_
      rw [hsum]
      simp
    rw [hz']
    refine sum_mem fun i _ => ?_
    by_cases h : ψ i ≠ 0 ∧ w i ≠ 0
    · exact (le_biSup p (show (ψ i, w i) ∈ s from h)) (Ideal.mem_span_singleton_self _)
    · have : rankOneElt (ψ i) (w i) = 0 := by
        refine R_93.toEnd_injective (LinearMap.ext fun v => ?_)
        rcases not_and_or.mp h with h' | h' <;> push Not at h' <;> simp [h']
      rw [this, MulOpposite.op_zero]
      exact zero_mem _
  exact IsSemisimpleModule.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle)

end R_93

open R_93 RegularSocleHereditary in
/-- **`RING_000093` is left hereditary** (`PROP_000070`, DART `has_on_left = true`). -/
@[dart_ring_property]
theorem P_70_left_R_93 : P_70.left R_93 := by
  intro L
  refine forall_projective_of_semisimple_socle P_14_R_93 socIdeal ?_ L
  intro L hL
  obtain ⟨x, hxL, hxS⟩ := Set.not_subset.mp hL
  obtain ⟨y, hy⟩ := P_14_R_93 x
  refine ⟨y * x, L.mul_mem_left y hxL, ?_, fun l _ hl => ?_⟩
  · change y * x * (y * x) = y * x
    calc y * x * (y * x) = y * (x * y * x) := by simp only [mul_assoc]
      _ = y * x := by rw [← hy]
  · have h1 : R_93.toQ (1 - y * x) = 0 := by
      rw [map_sub, map_one, map_mul, toQ_mul_eq_one hy hxS, sub_self]
    have h2 : l = l * (1 - y * x) := by rw [mul_sub, mul_one, hl, sub_zero]
    change R_93.toEnd l ∈ R_58S
    rw [h2, map_mul]
    exact R_58S.mul_mem_left _ _ (toQ_eq_zero_iff.mp h1)

open R_93 RegularSocleHereditary in
/-- **`RING_000093` is right hereditary** (`PROP_000070`, DART `has_on_right = true`). -/
@[dart_ring_property]
theorem P_70_right_R_93 : P_70.right R_93 := by
  intro L
  refine forall_projective_of_semisimple_socle (isVonNeumannRegular_op P_14_R_93) socIdealOp
    ?_ L
  intro L hL
  obtain ⟨x, hxL, hxS⟩ := Set.not_subset.mp hL
  obtain ⟨y, hy⟩ := P_14_R_93 x.unop
  have hy' : x.unop = x.unop * y * x.unop := hy
  refine ⟨MulOpposite.op y * x, L.mul_mem_left _ hxL, ?_, fun l _ hl => ?_⟩
  · refine MulOpposite.unop_injective ?_
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
    calc x.unop * y * (x.unop * y) = (x.unop * y * x.unop) * y := by simp only [mul_assoc]
      _ = x.unop * y := by rw [← hy']
  · have h1 : R_93.toQ (1 - x.unop * y) = 0 := by
      rw [map_sub, map_one, map_mul, mul_comm, toQ_mul_eq_one hy' hxS, sub_self]
    have hl' : x.unop * y * l.unop = 0 := by
      have := congrArg MulOpposite.unop hl
      simpa [mul_assoc] using this
    have h2 : l.unop = (1 - x.unop * y) * l.unop := by rw [sub_mul, one_mul, hl', sub_zero]
    change R_93.toEnd l.unop ∈ R_58S
    rw [h2, map_mul]
    exact R_58S.mul_mem_right _ _ (toQ_eq_zero_iff.mp h1)

end

section

/-! ### `PROP_000108` (FI-injective) for `RING_000093`, on the right

`R = ℚ·1 + S ⊆ End_ℚ(V)`, `V = ℚ^{(ℕ)}`.  Let `T` be a right ideal and `f : T → R` right
`R`-linear with finitely generated image.

* **The candidate.**  For finitely many `tᵢ ∈ T`, `vᵢ ∈ V` with `∑ tᵢ vᵢ = 0` we also have
  `∑ f(tᵢ) vᵢ = 0`: with rank-one `rᵢ : e₀ ↦ vᵢ`, `t' = ∑ tᵢ rᵢ ∈ T` kills `e₀`, so
  `t' p = 0` for the rank-one idempotent `p = e₀ ⊗ e₀*`, whence `0 = f(t' p) e₀ = f(t') e₀ =
  ∑ f(tᵢ) vᵢ`.  Hence there is a linear `c : V → V` with `c (t v) = f(t) v` (`exists_comp_eq`),
  i.e. `c t = f(t)` in `End V`, with range inside the span of the ranges of the `f(t)`.
* **`c ∈ R`.**  If every `f(t)` has finite rank, the image of `f` is generated by finitely many
  finite-rank maps, so `c` has finite rank.  Otherwise some `f(t₀) ∉ S`; then `t₀ ∉ S` (else
  `t₀ = t₀ p` with `p ∈ S` and `f(t₀) = f(t₀) p ∈ S`), and `g = t₀ y` (`t₀ = t₀ y t₀`) is an
  idempotent of `T` with `1 - g ∈ S`; `c = c g + c (1 - g) = f(g) + (finite rank)`.

Then `f` is left multiplication by `c`, which is DART's extension `R → R`. -/

namespace R_93

open Module (Dual)

/-- Linear algebra: if `ker Φ ≤ ker Ψ` then `Ψ` factors through `Φ`, by a map whose range is
inside `range Ψ`. -/
theorem exists_comp_eq {K X V W : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (Φ : X →ₗ[K] V)
    (Ψ : X →ₗ[K] W) (h : LinearMap.ker Φ ≤ LinearMap.ker Ψ) :
    ∃ c : V →ₗ[K] W, c ∘ₗ Φ = Ψ ∧ LinearMap.range c ≤ LinearMap.range Ψ := by
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_leftInverse_of_injective
    ((LinearMap.ker Φ).liftQ Φ le_rfl) (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  refine ⟨(LinearMap.ker Φ).liftQ Ψ h ∘ₗ ℓ, ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    have h2 : ℓ (Φ x) = (LinearMap.ker Φ).mkQ x := by
      have := LinearMap.congr_fun hℓ ((LinearMap.ker Φ).mkQ x)
      simpa using this
    simp [h2]
  · rw [LinearMap.range_comp]
    exact (LinearMap.map_le_range).trans (Submodule.range_liftQ _ _ _).le

/-- The rank-one idempotent `e₀ ⊗ e₀*`. -/
theorem toEnd_rankOneElt_e0_apply (v : ℕ →₀ ℚ) :
    R_93.toEnd (rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0)
      (Finsupp.single 0 1)) v = v 0 • Finsupp.single 0 1 := by
  simp [FunLike.evalLinearMap_apply]

end R_93

open R_93 in
/-- **`RING_000093` is right FI-injective** (`PROP_000108`, DART `has_on_right = true`). -/
@[dart_ring_property]
theorem P_108_right_R_93 : P_108.right R_93 := by
  classical
  intro T f hfg
  set e₀ : ℕ →₀ ℚ := Finsupp.single 0 1
  set φ₀ : Module.Dual ℚ (ℕ →₀ ℚ) := FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0
  -- `Φ, Ψ : ℚ^{(T × V)} → V`
  set Φ := Finsupp.linearCombination ℚ
    (fun p : T × (ℕ →₀ ℚ) => R_93.toEnd (p.1 : R_93ᵐᵒᵖ).unop p.2)
  set Ψ := Finsupp.linearCombination ℚ
    (fun p : T × (ℕ →₀ ℚ) => R_93.toEnd (f p.1).unop p.2)
  have hker : LinearMap.ker Φ ≤ LinearMap.ker Ψ := by
    intro x hx
    rw [LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum] at hx ⊢
    set r : T × (ℕ →₀ ℚ) → R_93 := fun p => rankOneElt φ₀ (x p • p.2)
    set t' : T := ∑ p ∈ x.support, MulOpposite.op (r p) • p.1
    have hr : ∀ p, R_93.toEnd (r p) e₀ = x p • p.2 := fun p => by
      simp [r, φ₀, e₀, FunLike.evalLinearMap_apply]
    have ht'e : R_93.toEnd (t' : R_93ᵐᵒᵖ).unop e₀ = 0 := by
      rw [← hx]
      simp only [t', Submodule.coe_sum, Submodule.coe_smul, Finset.unop_sum, smul_eq_mul,
        MulOpposite.unop_mul, MulOpposite.unop_op, map_sum, map_mul, LinearMap.sum_apply,
        mul_apply_eq_comp, hr, map_smul]
    have hft' : R_93.toEnd (f t').unop e₀ = ∑ p ∈ x.support, x p • R_93.toEnd (f p.1).unop p.2 := by
      simp only [t', map_sum, map_smul, smul_eq_mul, Finset.unop_sum, MulOpposite.unop_mul,
        MulOpposite.unop_op, map_mul, LinearMap.sum_apply, mul_apply_eq_comp, hr]
    set P : R_93 := rankOneElt φ₀ e₀
    have hP0 : MulOpposite.op P • t' = 0 := by
      refine Subtype.ext (MulOpposite.unop_injective (R_93.toEnd_injective ?_))
      refine LinearMap.ext fun v => ?_
      simp only [Submodule.coe_smul, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op,
        map_mul, mul_apply_eq_comp, Submodule.coe_zero, MulOpposite.unop_zero, map_zero,
        LinearMap.zero_apply]
      rw [show R_93.toEnd P v = v 0 • e₀ from rfl, map_smul, ht'e, smul_zero]
    have h1 := congrArg (fun z : R_93ᵐᵒᵖ => R_93.toEnd z.unop e₀) (map_smul f (MulOpposite.op P) t')
    simp only [hP0, map_zero, MulOpposite.unop_zero, LinearMap.zero_apply, smul_eq_mul,
      MulOpposite.unop_mul, MulOpposite.unop_op] at h1
    rw [map_mul, mul_apply_eq_comp,
      show R_93.toEnd P e₀ = e₀ by simp [P, φ₀, e₀, FunLike.evalLinearMap_apply]] at h1
    rw [← hft']
    exact h1.symm
  obtain ⟨c, hc, hcrange⟩ := R_93.exists_comp_eq Φ Ψ hker
  have hct : ∀ t : T, c * R_93.toEnd (t : R_93ᵐᵒᵖ).unop = R_93.toEnd (f t).unop := by
    intro t
    refine LinearMap.ext fun v => ?_
    have := congrArg (fun F => F (Finsupp.single (t, v) 1)) hc
    simpa [Φ, Ψ] using this
  -- `c ∈ R_93`
  have hcmem : c ∈ R_93Sub := by
    by_cases hA : ∀ t : T, R_93.toEnd (f t).unop ∈ R_58S
    · refine R_58S_le_R_93Sub (mem_R_58S.mpr ?_)
      obtain ⟨s, hs⟩ := hfg
      set U : Submodule ℚ (ℕ →₀ ℚ) := s.sup fun a => LinearMap.range (R_93.toEnd a.unop)
      have hsS : ∀ a ∈ s, R_93.toEnd a.unop ∈ R_58S := by
        intro a ha
        have : a ∈ LinearMap.range f := hs ▸ Submodule.subset_span ha
        obtain ⟨t, rfl⟩ := this
        exact hA t
      have hUfg : U.FG := Submodule.fg_finset_sup s _ fun a ha => mem_R_58S.mp (hsS a ha)
      have hspan : ∀ z ∈ Submodule.span R_93ᵐᵒᵖ (s : Set R_93ᵐᵒᵖ),
          LinearMap.range (R_93.toEnd z.unop) ≤ U := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem a ha => exact Finset.le_sup (f := fun a => LinearMap.range (R_93.toEnd a.unop)) ha
        | zero => simp
        | add x y _ _ hx hy =>
          rw [MulOpposite.unop_add, map_add]
          exact (LinearMap.range_add_le _ _).trans (sup_le hx hy)
        | smul a x _ hx =>
          rw [smul_eq_mul, MulOpposite.unop_mul, map_mul, Module.End.mul_eq_comp,
            LinearMap.range_comp]
          exact (LinearMap.map_le_range).trans hx
      refine hUfg.of_le (hcrange.trans ?_)
      rw [Finsupp.range_linearCombination, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact hspan _ (hs ▸ ⟨p.1, rfl⟩) ⟨p.2, rfl⟩
    · push Not at hA
      obtain ⟨t₀, ht₀⟩ := hA
      have ht₀S : R_93.toEnd (t₀ : R_93ᵐᵒᵖ).unop ∉ R_58S := by
        intro hS
        obtain ⟨p, hpS, hp⟩ := exists_mul_eq_self_of_socle hS
        have h1 : MulOpposite.op p • t₀ = t₀ :=
          Subtype.ext (MulOpposite.unop_injective (by simpa using hp))
        refine ht₀ ?_
        rw [← h1, map_smul, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op, map_mul]
        exact R_58S.mul_mem_left _ _ hpS
      obtain ⟨y, hy⟩ := P_14_R_93 (t₀ : R_93ᵐᵒᵖ).unop
      set gT : T := MulOpposite.op y • t₀
      have hgT : (gT : R_93ᵐᵒᵖ).unop = (t₀ : R_93ᵐᵒᵖ).unop * y := by simp [gT]
      have h1g : R_93.toEnd (1 - (gT : R_93ᵐᵒᵖ).unop) ∈ R_58S := by
        refine toQ_eq_zero_iff.mp ?_
        rw [hgT, map_sub, map_one, map_mul, mul_comm, toQ_mul_eq_one hy ht₀S, sub_self]
      set a : R_93 := (f gT).unop
      refine ⟨R_93.toQ a, ?_⟩
      have heq : c - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) (R_93.toQ a) =
          (R_93.toEnd a - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) (R_93.toQ a)) +
            c * R_93.toEnd (1 - (gT : R_93ᵐᵒᵖ).unop) := by
        rw [map_sub, map_one, mul_sub, mul_one, hct gT]
        abel
      rw [heq]
      exact R_58S.add_mem (R_93.sub_scalarPart_mem a) (R_58S.mul_mem_left _ _ h1g)
  refine ⟨LinearMap.toSpanSingleton R_93ᵐᵒᵖ R_93ᵐᵒᵖ (MulOpposite.op ⟨c, hcmem⟩), fun x hx => ?_⟩
  refine MulOpposite.unop_injective (R_93.toEnd_injective ?_)
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op,
    map_mul, ← hct ⟨x, hx⟩]
  rfl

end

section

open R_93 in
/-- **`PROP_000144` for `RING_000093`**, from the uniform "scalar + finite rank" theory of
`DartLean/Slop/Endomorphism/ScalarPlusFiniteRank.lean`. -/
@[dart_ring_property]
theorem P_144_R_93 : P_144 R_93 :=
  ScalarFR.p144 toEndAlg toEndAlg_injective toEndAlg_rankOne

end

section

open R_93 in
/-- **`PROP_000148` (max ring) for `RING_000093`, on the left.**  Every nonzero left module
is either semisimple (generated by the images of the minimal left ideals `R·E_jj`) or has a
nonzero quotient on which the ring acts through `R/S ≅ ℚ`; see `ScalarFR.p148_left`. -/
@[dart_ring_property]
theorem P_148_left_R_93 : P_148.left R_93 :=
  ScalarFR.p148_left toEndAlg toEndAlg_injective toEndAlg_rankOne toEndAlg_fr

end

end DartLean
