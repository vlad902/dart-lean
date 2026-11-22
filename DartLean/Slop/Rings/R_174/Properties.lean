module

public import DartLean.Slop.Injectivity.MatrixUnitsNotSimpleInjective
public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.Rings.R_174.MatrixUnits
public import DartLean.Slop.Endomorphism.ScalarPlusFiniteRank
public import DartLean.Slop.Endomorphism.AlmostDisjointProjections
public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents
public import DartLean.Slop.Socle.MarkovMaxPI
public import DartLean.Slop.Rings.R_174.FMIdeal
public import DartLean.Slop.Rings.R_15.Dimension
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.Rings.R_174.Pairing
public import DartLean.Slop.Rings.R_174.P_generated
public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.Rings.R_119.Def
public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Rings.R_174.Exchange
public import DartLean.Slop.RingProperties.P_47.Def
public import DartLean.Slop.Divisibility.CuntzPairBezout
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Regular.OreIBN

@[expose] public section

/-! # `R_174`: ring-property facts

Proofs of `P_m` facts about `R_174` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open EndFinsupp

/-! ### `RING_000174` is a Baer ring (`PROP_000007`)

DART records `RING_000174 × PROP_000007 = true` on both sides, citing Camillo–Costa-Cano–Simón,
*Relating properties of a ring and its ring of row and column finite matrices*, J. Algebra **244**
(2001), 435–449, Theorem 1 p. 436.  (What that paper actually contains for this direction is its
Theorem 4, p. 438, a *statement* of the Mackey–Ornstein theorem "`R` semisimple ⟹ `B_Γ(R)` Baer",
attributed to its references and proved only in the converse direction.  A self-contained proof is
given in `Splitting.lean`; see the module docstring there.)

## The reduction

Write `V = ℕ →₀ ℚ`, so that `R_174 = RCFM_ω(ℚ)` is the ring of row-finite endomorphisms of `V`.
For a set `X ⊆ R_174`, the left annihilator is

`l(X) = {y | y ∘ x = 0 for all x ∈ X} = {y | U₀ ≤ ker y}`,  `U₀ = ∑_{x ∈ X} range x`,

and every `ker y` is *closed* for the standard pairing on `V` (`R_174.isClosedSub_ker`), so `U₀` may
be replaced by its closure `U = U₀^⊥⊥`.  If `e` is an idempotent of `R_174` with `ker e = U`, then

* `e ∈ l(X)`, so `R_174 · e ≤ l(X)`;
* conversely `y ∈ l(X)` kills `U = ker e`, and `v - e v ∈ ker e` for every `v`, so `y = y ∘ e`.

Hence `l(X) = R_174 · e`, which is `P7.isCompl_iff_eq_span`'s criterion for being a summand.
The existence of such an `e` is `R_174.exists_isCompl_tailSplit`: a complement `C` of `U` splitting
every `tail m` for cofinally many `m` gives a projection that maps `tail m` into `tail m`, and
that is exactly row-and-column-finiteness (`R_174.mem_R_174Sub_of_tail`). -/

namespace R_174

/-- **From a closed subspace to an idempotent of `RCFM_ω(ℚ)`.**  Every closed subspace of
`V = ℕ →₀ ℚ` is the kernel of an idempotent row-and-column-finite matrix. -/
theorem exists_idempotent_ker_eq (U : Submodule ℚ VV) (hU : IsClosedSub U) :
    ∃ e : Module.End ℚ VV, e ∈ R_174Sub ∧ e * e = e ∧ LinearMap.ker e = U := by
  obtain ⟨C, hcompl, hsplit⟩ := exists_isCompl_tailSplit U hU
  refine ⟨Submodule.projection C U hcompl.symm, ?_,
    Submodule.isIdempotentElem_projection hcompl.symm,
    Submodule.ker_projection hcompl.symm⟩
  refine mem_R_174Sub_of_tail fun k => ?_
  obtain ⟨m, hkm, hm⟩ := hsplit k
  refine ⟨m, fun v hv => ?_⟩
  obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.mp (hm hv)
  rw [map_add, Submodule.projection_apply_of_mem_right hcompl.symm hu.1,
    Submodule.projection_apply_of_mem_left hcompl.symm hc.1, zero_add]
  exact tail_anti hkm hc.2

end R_174

open R_174

/-- `RING_000174` = `RCFM_ω(ℚ)` is a **Baer** ring (`PROP_000007`, `has_on_left = true`; the
property is left-right symmetric, and DART's right-hand cell is derived from the left one by that
symmetry). -/
@[dart_ring_property]
theorem P_7_R_174 : P_7 R_174 := by
  intro X
  classical
  -- the subspace of `V` swept out by the images of `X`
  set U₀ : Submodule ℚ VV := ⨆ x ∈ X, LinearMap.range (R_174.toEnd x) with hU₀
  set U : Submodule ℚ VV := perp (perp U₀) with hU
  obtain ⟨e, hemem, hee, hker⟩ := exists_idempotent_ker_eq U (perp_perp_perp _)
  refine (P7.isCompl_iff_eq_span _).mpr ⟨⟨e, hemem⟩, Subtype.ext hee, ?_⟩
  -- annihilating `X` is the same as killing `U`
  have hann : ∀ y : R_174, y ∈ leftAnnihilator X ↔ U ≤ LinearMap.ker (R_174.toEnd y) := by
    intro y
    constructor
    · intro hy
      have h0 : U₀ ≤ LinearMap.ker (R_174.toEnd y) := by
        rw [hU₀]
        refine iSup_le fun x => iSup_le fun hx => ?_
        rintro _ ⟨v, rfl⟩
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul, hy x hx, map_zero]
        rfl
      have hclosed := isClosedSub_ker (R_174.toEnd y) y.property
      rw [hU, ← hclosed]
      exact perp_antitone (perp_antitone h0)
    · intro hy x hx
      refine Subtype.ext ?_
      change R_174.toEnd (y * x) = 0
      rw [map_mul]
      refine LinearMap.ext fun v => ?_
      have : R_174.toEnd x v ∈ U := by
        refine (le_perp_perp U₀) ?_
        rw [hU₀]
        exact Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx ⟨v, rfl⟩)
      exact hy this
  refine le_antisymm (fun y hy => ?_) ?_
  · -- `y = y * e`
    have hyU := (hann y).mp hy
    have hfix : y * ⟨e, hemem⟩ = y := by
      refine Subtype.ext (LinearMap.ext fun v => ?_)
      change R_174.toEnd y (e v) = R_174.toEnd y v
      have hsub : v - e v ∈ LinearMap.ker e := by
        rw [LinearMap.mem_ker, map_sub, ← mul_apply_eq_comp, hee, sub_self]
      have : R_174.toEnd y (v - e v) = 0 := hyU (hker ▸ hsub)
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
    rw [← hfix]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · refine (Ideal.span_le).mpr ?_
    rw [Set.singleton_subset_iff]
    refine (hann _).mpr ?_
    rw [← hker]
    intro u hu
    rw [LinearMap.mem_ker]
    exact hu

end

section

/-! ### `RING_000174` is fully prime (`PROP_000017`)

The ideals of `R = RCFM_ω(ℚ)` are `0`, `FM` (finitely many nonzero entries) and `R`:

* a nonzero ideal contains every finite-rank element (`ScalarFR.mem_of_fg`), in particular `FM`;
* if `x ∉ FM` then `p x q = 1` for some `p, q ∈ R` (`R_174.exists_mul_mul_eq_one`).  For the
  latter: `x` has infinite rank (a row-finite map of finite rank has finitely many nonzero rows,
  hence finitely many nonzero entries), so for all `N, M` there is `v ∈ ⟨eᵢ : i ≥ N⟩` with
  `0 ≠ x v ∈ ⟨eᵢ : i ≥ M⟩`.  Choosing inductively `vₙ ∈ ⟨eᵢ : i ≥ n⟩` with `x vₙ` supported in
  `[Mₙ, Mₙ₊₁)` and `(x vₙ)_{cₙ} = 1`, the matrix `q` with columns `vₙ` and `p = ∑ E_{n,cₙ}` are
  row-and-column finite and `p x q = 1`.

Hence a proper nonzero ideal `I` has `FM ⊆ I`, and `a R b ⊆ I` with `a, b ∉ I` would give
`1 = (p a q)(p' b q') ∈ I`; for `I = 0` use that `R` is prime (`P_9_R_174`). -/

namespace R_174

open EndFinsupp R_174

/-- A row-finite map sending no nonzero vector of `tail N` into `tail M` has finitely many nonzero
columns. -/
theorem mem_FM_of_forall {f : Module.End ℚ VV} (hf : f ∈ R_174Sub) {N M : ℕ}
    (h : ∀ v ∈ tail N, f v ∈ tail M → f v = 0) : f ∈ R_173FM := by
  have hW : ((tail N).map f).FG := by
    refine Submodule.fg_of_fg_map_of_fg_inf_ker (trunc M) ?_ ?_
    · refine fg_of_le_head (m := M) ?_
      rintro _ ⟨w, -, rfl⟩
      exact trunc_mem_head M w
    · convert (Submodule.fg_bot : (⊥ : Submodule ℚ VV).FG)
      refine eq_bot_iff.mpr fun w hw => ?_
      obtain ⟨⟨v, hv, rfl⟩, hk⟩ := hw
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hk
      rw [Submodule.mem_bot]
      refine h v hv (mem_tail.mpr fun i hi => ?_)
      have := congrArg (fun z => z i) hk
      simpa [trunc_apply, hi] using this
  have hR : (LinearMap.range f).FG := by
    rw [LinearMap.range_eq_map, ← (codisjoint_head_tail N).eq_top, Submodule.map_sup]
    exact ((head_fg N).map f).sup hW
  obtain ⟨K, hK⟩ := exists_le_head hR
  refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_Iio K) fun i _ => hf i) fun j hj => ?_
  obtain ⟨i, hi⟩ : ∃ i, f (Finsupp.single j 1) i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hj (Finsupp.ext hcon)
  have hiK : i < K := by
    by_contra hle
    exact hi (mem_head.mp (hK ⟨_, rfl⟩) i (not_lt.mp hle))
  exact Set.mem_biUnion hiK (by rwa [Set.mem_ofPred_eq, entry_def])

/-- For `f ∉ FM` row-finite: a normalized test vector deep in the tail. -/
theorem exists_vec {f : Module.End ℚ VV} (hf : f ∈ R_174Sub) (hFM : f ∉ R_173FM) (N M : ℕ) :
    ∃ v ∈ tail N, ∃ c, M ≤ c ∧ f v c = 1 ∧ f v ∈ tail M := by
  by_contra hcon
  refine hFM (mem_FM_of_forall hf (N := N) (M := M) fun v hv hvM => ?_)
  by_contra hne
  obtain ⟨c, hc⟩ : ∃ c, f v c ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hne (Finsupp.ext h')
  have hcM : M ≤ c := by
    by_contra hlt
    exact hc (mem_tail.mp hvM c (not_le.mp hlt))
  refine hcon ⟨(f v c)⁻¹ • v, Submodule.smul_mem _ _ hv, c, hcM, ?_, ?_⟩
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hc]
  · rw [map_smul]
    exact Submodule.smul_mem _ _ hvM

/-- **An element outside `FM` generates `R_174` as a two-sided ideal**: `p x q = 1`. -/
theorem exists_mul_mul_eq_one {x : R_174} (hx : x ∉ R_174FMIdeal) :
    ∃ p q : R_174, p * x * q = 1 := by
  have hf : x.val ∈ R_174Sub := x.property
  have hFM : x.val ∉ R_173FM := fun h => hx (mem_R_174FMIdeal.mpr h)
  choose V hV C hCM hC1 hT using exists_vec hf hFM
  choose B hB using fun N M => exists_mem_head (x.val (V N M))
  let Ms : ℕ → ℕ := fun n => Nat.rec 0 (fun n m => B n m) n
  have hMsS : ∀ n, Ms (n + 1) = B n (Ms n) := fun _ => rfl
  let v : ℕ → VV := fun n => V n (Ms n)
  let c : ℕ → ℕ := fun n => C n (Ms n)
  have hc_ge : ∀ n, Ms n ≤ c n := fun n => hCM _ _
  have hc_lt : ∀ n, c n < Ms (n + 1) := by
    intro n
    rw [hMsS]
    by_contra hle
    have := mem_head.mp (hB n (Ms n)) (c n) (not_lt.mp hle)
    rw [hC1] at this
    exact one_ne_zero this
  have hMs_mono : StrictMono Ms :=
    strictMono_nat_of_lt_succ fun n => (hc_ge n).trans_lt (hc_lt n)
  have hc_inj : Function.Injective c :=
    (strictMono_nat_of_lt_succ fun n => (hc_lt n).trans_le (hc_ge (n + 1))).injective
  have hdelta : ∀ m n, x.val (v m) (c n) = if m = n then 1 else 0 := by
    intro m n
    split_ifs with hmn
    · subst hmn
      exact hC1 _ _
    · rcases lt_or_gt_of_ne hmn with h | h
      · have h1 := hB m (Ms m)
        rw [← hMsS] at h1
        exact mem_head.mp h1 _ ((hMs_mono.monotone (Nat.succ_le_of_lt h)).trans (hc_ge n))
      · exact mem_tail.mp (hT _ _) _
          ((hc_lt n).trans_le (hMs_mono.monotone (Nat.succ_le_of_lt h)))
  let qE : Module.End ℚ VV := Finsupp.linearCombination ℚ v
  let pE : Module.End ℚ VV := Finsupp.lcomapDomain c hc_inj
  have hq : qE ∈ R_174Sub := by
    intro i
    refine Set.Finite.subset (Set.finite_Iic i) fun n hn => ?_
    rw [Set.mem_ofPred_eq, entry_def] at hn
    rw [Set.mem_Iic]
    by_contra hlt
    refine hn ?_
    simp only [qE, Finsupp.linearCombination_single, one_smul]
    exact mem_tail.mp (hV n (Ms n)) i (not_le.mp hlt)
  have hp : pE ∈ R_174Sub := by
    intro n
    refine Set.Finite.subset (Set.finite_singleton (c n)) fun j hj => ?_
    rw [Set.mem_ofPred_eq, entry_def] at hj
    by_contra hne
    refine hj ?_
    simp only [pE, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]
    exact Finsupp.single_eq_of_ne (Ne.symm hne)
  refine ⟨⟨pE, hp⟩, ⟨qE, hq⟩, Subtype.ext (ext_of_single fun m => Finsupp.ext fun n => ?_)⟩
  change pE (x.val (qE (Finsupp.single m 1))) n = (Finsupp.single m (1 : ℚ)) n
  simp only [qE, pE, Finsupp.linearCombination_single, one_smul, Finsupp.lcomapDomain_apply,
    Finsupp.comapDomain_apply, hdelta, Finsupp.single_apply]

end R_174

/-- **`RING_000174` is fully prime** (`PROP_000017`). -/
@[dart_ring_property]
theorem P_17_R_174 : P_17 R_174 := by
  intro I hI
  rw [prime_quotient_iff]
  intro a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  by_cases hI0 : ∀ z ∈ I, z = 0
  · rcases P_9_R_174 a b (fun r => hI0 _ (hab r)) with h | h
    · exact ha (h ▸ I.zero_mem)
    · exact hb (h ▸ I.zero_mem)
  · push Not at hI0
    obtain ⟨z, hzI, hz0⟩ := hI0
    let φ : R_174 →ₐ[ℚ] Module.End ℚ (ℕ →₀ ℚ) := R_174Sub.val
    have hFM : ∀ y : R_174, y ∈ R_174FMIdeal → y ∈ I := fun y hy =>
      ScalarFR.mem_of_fg φ Subtype.val_injective
        (fun i w => ⟨⟨_, rankOne_mem_R_174Sub i w⟩, rfl⟩) I hzI hz0
        (mem_R_58S.mp (R_173FM_subset_R_58S (mem_R_174FMIdeal.mp hy)))
    obtain ⟨p, q, hpq⟩ := R_174.exists_mul_mul_eq_one (fun h => ha (hFM _ h))
    obtain ⟨p', q', hpq'⟩ := R_174.exists_mul_mul_eq_one (fun h => hb (hFM _ h))
    refine hI (TwoSidedIdeal.eq_top I ?_)
    have h1 : (1 : R_174) = p * (a * (q * p') * b) * q' := by
      rw [show p * (a * (q * p') * b) * q' = (p * a * q) * (p' * b * q') by
        simp only [mul_assoc], hpq, hpq', one_mul]
    rw [h1]
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ (hab _))

end

section

open EndFinsupp

/-! DART records `PROP_000041` (Dedekind finite) as **false on both sides** for `RING_000174`
(`RCFM_ω(ℚ)`), with `reason_left` "ring=174 lacks property=41 because ring=119 lacks property=41
and is SUBRING_OF ring=174" (`relationlogic.dl`).

That derivation is `MP_3_P_41` applied contrapositively, but `R_119 = ℚ⟨x,y⟩/(xy-1)` is realised
here as a `RingQuot`, and its shift representation `R_119.rep` into `Module.End ℚ (ℕ →₀ ℚ)` is not
known to be injective in this repo, so there is no Lean-level `Subring` witnessing
`R_119 ⊆ R_174`.  We therefore close the fact directly with the *same witnesses*: the two shifts
`L, R ∈ End ℚ (ℕ →₀ ℚ)` are each row- and column-finite (one nonzero entry per row and per
column), hence lie in `R_174`, and satisfy `L R = 1` while `R L ≠ 1`.  `P_41` is a
`SymmetricRingProperty`, so this covers `has_on_left = has_on_right = false`. -/

/-- The right shift `eₙ ↦ eₙ₊₁` is row-finite: row `i` meets only column `i - 1`. -/
private theorem shiftR_mem_R_174Sub : R_119.shiftR ∈ R_174Sub := by
  intro i
  refine Set.Finite.subset (Set.finite_singleton (i - 1)) ?_
  intro j hj
  simp only [Set.mem_ofPred_eq, entry_def, R_119.shiftR, Finsupp.linearCombination_single,
    one_smul] at hj
  have hij : i = j + 1 := by
    by_contra hne
    exact hj (Finsupp.single_eq_of_ne hne)
  simp [hij]

/-- The left shift `e₀ ↦ 0`, `eₙ₊₁ ↦ eₙ` is row-finite: row `i` meets only column `i + 1`. -/
private theorem shiftL_mem_R_174Sub : R_119.shiftL ∈ R_174Sub := by
  intro i
  refine Set.Finite.subset (Set.finite_singleton (i + 1)) ?_
  intro j hj
  simp only [Set.mem_ofPred_eq, entry_def, R_119.shiftL, Finsupp.linearCombination_single,
    one_smul] at hj
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · simp [h0] at hj
  · simp only [hpos.ne', ite_false] at hj
    have hij : j - 1 = i := by
      by_contra hne
      exact hj (Finsupp.single_eq_of_ne (Ne.symm hne))
    simp only [Set.mem_singleton_iff]
    omega

private noncomputable def L174 : R_174 := ⟨R_119.shiftL, shiftL_mem_R_174Sub⟩

private noncomputable def R174 : R_174 := ⟨R_119.shiftR, shiftR_mem_R_174Sub⟩

private theorem L174_mul_R174 : L174 * R174 = 1 :=
  R_174.toEnd_injective <| by
    rw [map_mul, map_one]
    exact R_119.shiftL_mul_shiftR

/-- `PROP_000041` (Dedekind finite) fails for `RING_000174`. -/
@[dart_ring_property]
theorem not_P_41_R_174 : ¬ P_41 R_174 := by
  dsimp [P_41]
  intro h
  have hba : R174 * L174 = 1 := h.mul_eq_one_symm L174_mul_R174
  refine R_119.shiftR_mul_shiftL_ne_one ?_
  have h' := congrArg R_174.toEnd hba
  rwa [map_mul, map_one] at h'

end

section

open EndFinsupp

/-! ### `RING_000174` has no invariant basis number

The even/odd splitting `ℕ = 2ℕ ⊔ (2ℕ+1)` gives four **row-and-column finite** matrices

* `a₁ : eⱼ ↦ e_{2j}`, `a₂ : eⱼ ↦ e_{2j+1}` (the two injections),
* `b₁ : e_{2k} ↦ e_k, e_{2k+1} ↦ 0`, `b₂ : e_{2k+1} ↦ e_k, e_{2k} ↦ 0` (the two projections),

satisfying `bᵢ aⱼ = δᵢⱼ` and `a₁b₁ + a₂b₂ = 1`.  Each of the four has at most one nonzero entry
per row and per column, so all four lie in `RCFM_ω(ℚ)`, and
`not_invariantBasisNumber_of_split` (`DartLean/Slop/Regular/OreIBN.lean`) turns them into `R_174 ≃ R_174²`. -/

namespace R_174

/-- `eⱼ ↦ e_{2j}`. -/
noncomputable def a₁ : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun j : ℕ => Finsupp.single (2 * j) (1 : ℚ)

/-- `eⱼ ↦ e_{2j+1}`. -/
noncomputable def a₂ : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun j : ℕ => Finsupp.single (2 * j + 1) (1 : ℚ)

/-- `e_{2k} ↦ e_k`, `e_{2k+1} ↦ 0`. -/
noncomputable def b₁ : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun j : ℕ => if j % 2 = 0 then Finsupp.single (j / 2) (1 : ℚ) else 0

/-- `e_{2k+1} ↦ e_k`, `e_{2k} ↦ 0`. -/
noncomputable def b₂ : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun j : ℕ => if j % 2 = 1 then Finsupp.single (j / 2) (1 : ℚ) else 0

@[simp] theorem a₁_single (j : ℕ) : a₁ (Finsupp.single j (1 : ℚ)) = Finsupp.single (2 * j) 1 := by
  rw [a₁, Finsupp.linearCombination_single, one_smul]

@[simp] theorem a₂_single (j : ℕ) :
    a₂ (Finsupp.single j (1 : ℚ)) = Finsupp.single (2 * j + 1) 1 := by
  rw [a₂, Finsupp.linearCombination_single, one_smul]

@[simp] theorem b₁_single (j : ℕ) : b₁ (Finsupp.single j (1 : ℚ)) =
    if j % 2 = 0 then Finsupp.single (j / 2) (1 : ℚ) else 0 := by
  rw [b₁, Finsupp.linearCombination_single, one_smul]

@[simp] theorem b₂_single (j : ℕ) : b₂ (Finsupp.single j (1 : ℚ)) =
    if j % 2 = 1 then Finsupp.single (j / 2) (1 : ℚ) else 0 := by
  rw [b₂, Finsupp.linearCombination_single, one_smul]

/-- All four matrices have at most one nonzero entry in each row: the columns `j` that can
contribute to row `i` all satisfy `j ≤ 2i + 1`. -/
private theorem mem_of_bound (f : Module.End ℚ (ℕ →₀ ℚ))
    (h : ∀ i j : ℕ, 2 * i + 1 < j → f (Finsupp.single j (1 : ℚ)) i = 0) : f ∈ R_174Sub := by
  intro i
  refine Set.Finite.subset (Set.finite_Iic (2 * i + 1)) fun j hj => ?_
  by_contra hlt
  simp only [Set.mem_Iic, not_le] at hlt
  exact hj (by rw [entry_def]; exact h i j hlt)

theorem a₁_mem : a₁ ∈ R_174Sub :=
  mem_of_bound _ fun i j hij => by
    rw [a₁_single, Finsupp.single_apply, ite_eq_right (by omega)]

theorem a₂_mem : a₂ ∈ R_174Sub :=
  mem_of_bound _ fun i j hij => by
    rw [a₂_single, Finsupp.single_apply, ite_eq_right (by omega)]

theorem b₁_mem : b₁ ∈ R_174Sub :=
  mem_of_bound _ fun i j hij => by
    rw [b₁_single]
    split
    · rw [Finsupp.single_apply, ite_eq_right (by omega)]
    · rfl

theorem b₂_mem : b₂ ∈ R_174Sub :=
  mem_of_bound _ fun i j hij => by
    rw [b₂_single]
    split
    · rw [Finsupp.single_apply, ite_eq_right (by omega)]
    · rfl

theorem b₁_mul_a₁ : b₁ * a₁ = 1 :=
  ext_of_single fun j => by
    rw [mul_apply_eq_comp, a₁_single, b₁_single, ite_eq_left (by omega),
      show 2 * j / 2 = j by omega, one_apply_eq_self]

theorem b₁_mul_a₂ : b₁ * a₂ = 0 :=
  ext_of_single fun j => by
    rw [mul_apply_eq_comp, a₂_single, b₁_single, ite_eq_right (by omega)]
    rfl

theorem b₂_mul_a₁ : b₂ * a₁ = 0 :=
  ext_of_single fun j => by
    rw [mul_apply_eq_comp, a₁_single, b₂_single, ite_eq_right (by omega)]
    rfl

theorem b₂_mul_a₂ : b₂ * a₂ = 1 :=
  ext_of_single fun j => by
    rw [mul_apply_eq_comp, a₂_single, b₂_single, ite_eq_left (by omega),
      show (2 * j + 1) / 2 = j by omega, one_apply_eq_self]

theorem a₁_mul_b₁_add_a₂_mul_b₂ : a₁ * b₁ + a₂ * b₂ = 1 :=
  ext_of_single fun j => by
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, b₁_single, b₂_single,
      one_apply_eq_self]
    rcases Nat.mod_two_eq_zero_or_one j with he | ho
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), a₁_single, map_zero, add_zero,
        show 2 * (j / 2) = j by omega]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), a₂_single, map_zero, zero_add,
        show 2 * (j / 2) + 1 = j by omega]

/-- The four elements, inside `R_174`. -/
noncomputable def A₁ : R_174 := ⟨a₁, a₁_mem⟩
noncomputable def A₂ : R_174 := ⟨a₂, a₂_mem⟩
noncomputable def B₁ : R_174 := ⟨b₁, b₁_mem⟩
noncomputable def B₂ : R_174 := ⟨b₂, b₂_mem⟩

end R_174

open R_174 in
/-- `RING_000174` ($RCFM_\omega(\mathbb Q)$) **lacks invariant basis number** (`PROP_000044`,
`has_on_left = false`): `R_174 ≃ R_174 × R_174` as left modules over itself. -/
@[dart_ring_property]
theorem not_P_44_R_174 : ¬ P_44 R_174 := by
  refine not_invariantBasisNumber_of_split (a₁ := A₁) (a₂ := A₂) (b₁ := B₁) (b₂ := B₂)
    (Subtype.ext b₁_mul_a₁) (Subtype.ext b₁_mul_a₂) (Subtype.ext b₂_mul_a₁)
    (Subtype.ext b₂_mul_a₂) (Subtype.ext a₁_mul_b₁_add_a₂_mul_b₂)

end

section

/-! ### `RING_000174` is an exchange ring (`PROP_000047`)

DART records `RING_000174 × PROP_000047 = true`, citing K. C. O'Meara, *The exchange property for
row and column-finite matrix rings*, J. Algebra **268** (2003), 744–749, Theorem 1 p. 745: *`B(R)`
is an exchange ring for every von Neumann regular ring `R`*.  `ℚ` is a field, hence regular, and
`RING_000174 = B(ℚ)`, so the cell is exactly that theorem.

Note that DART's own logic cannot reach this cell: `R_174` is **not** von Neumann regular
(`¬ P_14 R_174` is proved in `P_14.lean` — `B(F)` is never regular) and it is not semiregular
(its Jacobson radical is `0`), so the usual routes (`T_131`, semiregular ⟹ exchange) are closed
off and the geometry has to be done by hand.  That geometry — O'Meara's staircase, specialised to
a field — is `Exchange.lean`; here it is only packaged into DART's right-handed formulation of the
exchange condition. -/

open R_174

/-- `RING_000174` = `RCFM_ω(ℚ)` is an **exchange** ring (`PROP_000047`; the property is
left-right symmetric by Nicholson's theorem, which is `P_47`'s `symmetric` field). -/
@[dart_ring_property]
theorem P_47_R_174 : P_47 R_174 := by
  intro α β hαβ
  obtain ⟨e, hemem, hee, ⟨r, hr, her⟩, ⟨s, hs, hes⟩⟩ :=
    exists_exchange_idempotent (R_174.toEnd α) α.property
  have hβv : R_174.toEnd β = 1 - R_174.toEnd α := by
    have hsum : R_174.toEnd (α + β) = 1 := by rw [hαβ, map_one]
    rw [map_add] at hsum
    rw [← hsum]
    abel
  let ε : R_174 := ⟨e, hemem⟩
  let ρ : R_174 := ⟨r, hr⟩
  let σ : R_174 := ⟨s, hs⟩
  have hidem : IsIdempotentElem ε := Subtype.ext hee
  have h1 : α * ρ = ε := Subtype.ext her.symm
  have h2 : β * σ = 1 - ε := by
    refine Subtype.ext ?_
    change R_174.toEnd β * s = 1 - e
    rw [hβv, ← hes]
  refine ⟨ρ, σ, ?_, ?_, ?_⟩
  · rw [h1]; exact hidem
  · rw [h2]; exact hidem.one_sub
  · rw [h1, h2]; abel

end

section

open EndFinsupp

namespace R174

/-- `s_j : e_i ↦ e_{2i+j}`. -/
noncomputable def sMap (j : ℕ) : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ (fun i : ℕ => 2 * i + j)

/-- `t_j : e_{2i+j} ↦ e_i`, `e_{2i+1-j} ↦ 0` (for `j < 2`). -/
noncomputable def tMap (j : ℕ) : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun k : ℕ => if k % 2 = j then Finsupp.single (k / 2) (1 : ℚ) else 0

theorem sMap_single (j k : ℕ) : sMap j (Finsupp.single k (1 : ℚ)) = Finsupp.single (2 * k + j) 1 := by
  simp [sMap]

theorem tMap_single (j k : ℕ) :
    tMap j (Finsupp.single k (1 : ℚ)) = if k % 2 = j then Finsupp.single (k / 2) (1 : ℚ) else 0 := by
  simp [tMap]

theorem sMap_mem (j : ℕ) : sMap j ∈ R_174Sub := by
  intro i
  refine (Set.finite_Iic i).subset fun k hk => ?_
  have hk' : entry (sMap j) i k ≠ 0 := hk
  rw [entry_def, sMap_single] at hk'
  have : i = 2 * k + j := by
    by_contra h
    exact hk' (by simp [Ne.symm h])
  exact Set.mem_Iic.2 (by omega)

theorem tMap_mem (j : ℕ) : tMap j ∈ R_174Sub := by
  intro i
  refine (Set.finite_Iic (2 * i + 1)).subset fun k hk => ?_
  have hk' : entry (tMap j) i k ≠ 0 := hk
  rw [entry_def, tMap_single] at hk'
  by_cases h : k % 2 = j
  · rw [ite_eq_left h] at hk'
    have : i = k / 2 := by
      by_contra h'
      exact hk' (by simp [Ne.symm h'])
    exact Set.mem_Iic.2 (by omega)
  · rw [ite_eq_right h] at hk'
    simp at hk'

theorem tMap_mul_sMap (j l : ℕ) (hj : j < 2) (hl : l < 2) :
    tMap j * sMap l = if j = l then 1 else 0 := by
  apply Finsupp.lhom_ext
  intro k c
  have hs : sMap l (Finsupp.single k c) = Finsupp.single (2 * k + l) c := by
    simp [sMap]
  have ht : ∀ m : ℕ, tMap j (Finsupp.single m c) =
      if m % 2 = j then Finsupp.single (m / 2) c else 0 := by
    intro m; simp [tMap]
  rw [mul_apply_eq_comp, hs, ht]
  by_cases h : j = l
  · subst h
    have : (2 * k + j) % 2 = j := by omega
    have h2 : (2 * k + j) / 2 = k := by omega
    simp [this, h2]
  · have : ¬ (2 * k + l) % 2 = j := by omega
    have h3 : ¬ l % 2 = j := by omega
    simp [h, h3]

end R174

/-- **`RING_000174` is left Bezout** (`PROP_000067`): the shifts `s_j : e_i ↦ e_{2i+j}` and
their row/column-finite left inverses `t_j` form a Cuntz pair. -/
@[dart_ring_property]
theorem P_67_left_R_174 : P_67.left R_174 := by
  have k : ∀ j l : ℕ, j < 2 → l < 2 →
      ((⟨R174.tMap j, R174.tMap_mem j⟩ : R_174) * ⟨R174.sMap l, R174.sMap_mem l⟩).val =
        if j = l then 1 else 0 := fun j l hj hl => R174.tMap_mul_sMap j l hj hl
  have k00 : R174.tMap 0 * R174.sMap 0 = 1 := by simpa using k 0 0 (by omega) (by omega)
  have k01 : R174.tMap 0 * R174.sMap 1 = 0 := by simpa using k 0 1 (by omega) (by omega)
  have k10 : R174.tMap 1 * R174.sMap 0 = 0 := by simpa using k 1 0 (by omega) (by omega)
  have k11 : R174.tMap 1 * R174.sMap 1 = 1 := by simpa using k 1 1 (by omega) (by omega)
  exact isBezout_of_cuntz ⟨R174.sMap 0, R174.sMap_mem 0⟩ ⟨R174.sMap 1, R174.sMap_mem 1⟩
    ⟨R174.tMap 0, R174.tMap_mem 0⟩ ⟨R174.tMap 1, R174.tMap_mem 1⟩
    (Subtype.ext k00) (Subtype.ext k01) (Subtype.ext k10) (Subtype.ext k11)

end

section

/-! ### `RING_000174` is not right Ore (`PROP_000094`)

`RCFM_ω(ℚ)` acts on `V = ℕ →₀ ℚ`.  `s = I + S` (`S` the shift `eᵢ ↦ eᵢ₊₁`) is row-finite and
regular: it is injective on `V`, and a row-finite `x` with `x s = 0` has columns
`x eⱼ = (-1)ʲ x e₀`, which forces `x e₀ = 0` by row-finiteness.  Take `a = E₀₀`.  If `a t = s b`
with `t` regular, then `a t ≠ 0`, so some column of `a t` is `c e₀` with `c ≠ 0`; but
`s w = c e₀` forces `wᵢ = (-1)ⁱ c` for all `i`, contradicting finite support. -/

namespace R_174

open EndFinsupp

/-- The shift `eᵢ ↦ eᵢ₊₁`. -/
noncomputable def shift : Module.End ℚ (ℕ →₀ ℚ) := Finsupp.lmapDomain ℚ ℚ Nat.succ

theorem shift_apply_zero (v : ℕ →₀ ℚ) : shift v 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

theorem shift_apply_succ (v : ℕ →₀ ℚ) (i : ℕ) : shift v (i + 1) = v i :=
  Finsupp.mapDomain_apply_of_injective Nat.succ_injective v i

/-- `s = I + S`. -/
noncomputable def sE : Module.End ℚ (ℕ →₀ ℚ) := 1 + shift

theorem sE_apply_zero (v : ℕ →₀ ℚ) : sE v 0 = v 0 := by
  simp [sE, shift_apply_zero]

theorem sE_apply_succ (v : ℕ →₀ ℚ) (i : ℕ) : sE v (i + 1) = v (i + 1) + v i := by
  simp [sE, shift_apply_succ]

theorem sE_mem : sE ∈ R_174Sub := by
  intro i
  refine Set.Finite.subset (Set.finite_Iic i) fun j hj => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_Iic] at hj ⊢
  by_contra hij
  refine hj ?_
  rw [entry_def]
  cases i with
  | zero => rw [sE_apply_zero, Finsupp.single_eq_of_ne (by omega)]
  | succ i => rw [sE_apply_succ, Finsupp.single_eq_of_ne (by omega),
      Finsupp.single_eq_of_ne (by omega), add_zero]

/-- `s` as an element of `R_174`. -/
noncomputable def s : R_174 := ⟨sE, sE_mem⟩

/-- `a = E₀₀`. -/
noncomputable def a : R_174 := ⟨rankOne 0 (Finsupp.single 0 1), rankOne_mem_R_174Sub 0 _⟩

theorem a_ne_zero : a ≠ 0 := by
  intro h
  have := congrArg (fun g : R_174 => g.val (Finsupp.single 0 1) 0) h
  simp [a] at this

theorem sE_injective {w : ℕ →₀ ℚ} (h : sE w = 0) : w = 0 := by
  have hw : ∀ i, w i = 0 := by
    intro i
    induction i with
    | zero => rw [← sE_apply_zero, h, Finsupp.zero_apply]
    | succ i ih =>
      have := sE_apply_succ w i
      rw [h, Finsupp.zero_apply, ih, add_zero] at this
      exact this.symm
  exact Finsupp.ext hw

/-- `s w = c e₀` forces `wᵢ = (-1)ⁱ c`. -/
theorem sE_eq_single {w : ℕ →₀ ℚ} {c : ℚ} (h : sE w = c • Finsupp.single 0 1) (i : ℕ) :
    w i = (-1) ^ i * c := by
  induction i with
  | zero =>
    have := sE_apply_zero w
    rw [h] at this
    simp at this
    simp [this]
  | succ i ih =>
    have := sE_apply_succ w i
    rw [h, ih] at this
    simp at this
    rw [pow_succ]
    linarith

theorem s_mem_nonZeroDivisors : s ∈ nonZeroDivisors R_174 := by
  refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · -- `s * x = 0`
    refine Subtype.ext (LinearMap.ext fun z => ?_)
    exact sE_injective (congrArg (fun g : R_174 => g.val z) hx)
  · -- `x * s = 0`
    have hcol : ∀ j, x.val (Finsupp.single (j + 1) 1) = -x.val (Finsupp.single j 1) := by
      intro j
      have h0 : x.val (sE (Finsupp.single j 1)) = 0 :=
        congrArg (fun g : R_174 => g.val (Finsupp.single j 1)) hx
      have hse : sE (Finsupp.single j (1 : ℚ)) = Finsupp.single j 1 + Finsupp.single (j + 1) 1 := by
        simp [sE, shift, Finsupp.mapDomain_single]
      rw [hse, map_add] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hpow : ∀ j, x.val (Finsupp.single j 1) = (-1 : ℚ) ^ j • x.val (Finsupp.single 0 1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [hcol, ih, pow_succ, mul_neg_one, neg_smul]
    have h0 : x.val (Finsupp.single 0 1) = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ : ∃ i, x.val (Finsupp.single 0 1) i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hne (Finsupp.ext hcon)
      refine Set.infinite_univ (Set.Finite.subset (x.property i) fun j _ => ?_)
      change x.val (Finsupp.single j 1) i ≠ 0
      rw [hpow, Finsupp.smul_apply, smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hi
    refine Subtype.ext (ext_of_single fun j => ?_)
    rw [hpow, h0, smul_zero]
    rfl

end R_174

open MulOpposite in
/-- **`RING_000174` is not right Ore** (`PROP_000094`). -/
@[dart_ring_property]
theorem not_P_94_right_R_174 : ¬ P_94.right R_174 := by
  intro h
  obtain ⟨-, hore⟩ := OreLocalization.nonempty_oreSet_iff.mp h
  have hs : op R_174.s ∈ nonZeroDivisors R_174ᵐᵒᵖ := by
    have hs := R_174.s_mem_nonZeroDivisors
    refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := congrArg unop hx
      simp only [unop_mul, unop_op, unop_zero] at this
      exact unop_injective ((mem_nonZeroDivisors_iff.mp hs).2 _ this)
    · have := congrArg unop hx
      simp only [unop_mul, unop_op, unop_zero] at this
      exact unop_injective ((mem_nonZeroDivisors_iff.mp hs).1 _ this)
  obtain ⟨r', s', heq⟩ := hore (op R_174.a) ⟨_, hs⟩
  have heq' := congrArg unop heq
  simp only [unop_mul, unop_op] at heq'
  obtain ⟨t, ht⟩ : ∃ t, unop (s' : R_174ᵐᵒᵖ) = t := ⟨_, rfl⟩
  have hs't : (s' : R_174ᵐᵒᵖ) = op t := by rw [← ht, op_unop]
  rw [ht] at heq'
  have htr : ∀ x : R_174, x * t = 0 → x = 0 := fun x hx => by
    have := (mem_nonZeroDivisors_iff.mp s'.property).1 (op x) (by rw [hs't, ← op_mul, hx, op_zero])
    exact op_injective this
  have hat : R_174.a * t ≠ 0 := fun h0 => R_174.a_ne_zero (htr _ h0)
  obtain ⟨z, hz⟩ : ∃ z, (R_174.a * t).val z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hat (Subtype.ext (LinearMap.ext hcon))
  have hval : (R_174.a * t).val z = (t.val z) 0 • Finsupp.single 0 1 := rfl
  have hc : (t.val z) 0 ≠ 0 := fun hc0 => hz (by rw [hval, hc0, zero_smul])
  have heqz : R_174.sE ((unop r').val z) = (t.val z) 0 • Finsupp.single 0 1 := by
    rw [← hval, heq']; rfl
  have hw := R_174.sE_eq_single heqz
  have hy : ∀ i : ℕ, i ∈ (((unop r').val z).support : Set ℕ) := by
    intro i
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hw]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hc
  exact Set.infinite_univ (Set.Finite.subset ((unop r').val z).support.finite_toSet
    fun i _ => hy i)

end

section

open EndFinsupp

namespace R174

/-- `E₀₀ · b` as a map: `v ↦ (b v)₀ • e₀`. -/
theorem matrixUnit00_mul_val (b : R_174) :
    (R_174.matrixUnit 0 0 * b).val = MatrixUnits.mu 0 0 * b.val := rfl

/-- **`E₀₀ · R_174` is a minimal right ideal.** -/
theorem isAtom_span_matrixUnit00_op :
    IsAtom (Ideal.span ({MulOpposite.op (R_174.matrixUnit 0 0)} : Set R_174ᵐᵒᵖ)) := by
  classical
  refine isAtom_span_singleton_of_regenerates
    (fun h => R_174.matrixUnit_ne_zero 0 0 (MulOpposite.op_injective h)) fun z hz hz0 => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hz
  rw [smul_eq_mul] at hc
  set b : R_174 := c.unop with hb
  have hzeq : z = MulOpposite.op (R_174.matrixUnit 0 0 * b) := by rw [← hc]; rfl
  have hne : R_174.matrixUnit 0 0 * b ≠ 0 := by
    intro h
    exact hz0 (by rw [hzeq, h]; rfl)
  have hmu : ∀ v, (R_174.matrixUnit 0 0 * b).val v = (b.val v) 0 • Finsupp.single 0 (1 : ℚ) :=
    fun v => rfl
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, (b.val v₀) 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hne (Subtype.ext (LinearMap.ext fun v => ?_))
    rw [hmu, hall v, zero_smul]
    rfl
  set v₁ : ℕ →₀ ℚ := ((b.val v₀) 0)⁻¹ • v₀ with hv₁
  have hμ1 : (b.val v₁) 0 = 1 := by
    rw [hv₁, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hv₀
  refine Submodule.mem_span_singleton.2
    ⟨MulOpposite.op (⟨rankOne 0 v₁, rankOne_mem_R_174Sub 0 v₁⟩ : R_174), ?_⟩
  rw [smul_eq_mul, hzeq]
  refine congrArg MulOpposite.op (Subtype.ext ?_)
  change (R_174.matrixUnit 0 0 * b).val * rankOne 0 v₁ = MatrixUnits.mu 0 0
  rw [mul_rankOne, hmu, hμ1, one_smul]
  rfl

end R174

/-- **`RING_000174` is not right simple-injective** (`PROP_000107`): matrix units with a finite
row `0`, via `MUNotSI.not_P_107_right`. -/
@[dart_ring_property]
theorem not_P_107_right_R_174 : ¬ P_107.right R_174 := by
  refine MUNotSI.not_P_107_right (u := R_174.matrixUnit) R_174.matrixUnit_mul
    (R_174.matrixUnit_ne_zero 0 0) R174.isAtom_span_matrixUnit00_op fun a => ?_
  obtain ⟨n, hn⟩ := (a.property 0).bddAbove
  refine ⟨n + 1, fun i hi => ?_⟩
  have hin : entry a.val 0 i = 0 := by
    by_contra h
    have := hn (show i ∈ {j : ℕ | entry a.val 0 j ≠ 0} from h)
    omega
  refine Subtype.ext ?_
  change MatrixUnits.mu 0 0 * a.val * MatrixUnits.mu i i = 0
  have h0 : (MatrixUnits.mu 0 0 * a.val) (Finsupp.single i (1 : ℚ)) = 0 := by
    rw [mul_apply_eq_comp]
    have := hin
    rw [entry_def] at this
    simp only [MatrixUnits.mu, rankOne_apply, this, zero_smul]
  rw [show MatrixUnits.mu i i = rankOne i (Finsupp.single i (1 : ℚ)) from rfl, mul_rankOne, h0]
  exact rankOne_eq_zero_iff.mpr rfl

end

section

/-- **`RING_000174` is compressible** (`PROP_000144`): `R_174` is a `ℚ`-subalgebra of
`End_ℚ(ℚ^{(ℕ)})` containing every rank-one map, so `ScalarFR.p144` applies. -/
@[dart_ring_property]
theorem P_144_R_174 : P_144 R_174 :=
  ScalarFR.p144 (K := ℚ) (ι := ℕ) R_174Sub.val Subtype.val_injective
    fun i w => ⟨(⟨EndFinsupp.rankOne i w, rankOne_mem_R_174Sub i w⟩ : R_174Sub), rfl⟩

end

section

/-! ### `R_174 = RCFM_ω(ℚ)` is neither a left nor a right max ring (`PROP_000148`)

`R_174` is **not** countable (`not_P_149_R_174`: it contains all diagonal matrices), so the
countable form (`MaxRingIND.P_85_left_of_countable_of_P_148_left`) does not apply to `R_174`
itself.  Instead pass to
`Q = R_174 / FM` (`FM` = matrices with finitely many nonzero columns, `R_174FMIdeal`), with
`|Q| ≤ |R_174| ≤ 𝔠`.  The coordinate projections `p_{B_x}` onto the `𝔠` almost-disjoint branch
sets `B_x ⊆ ℕ` are row-and-column finite (diagonal), and their images in `Q` are orthogonal
idempotents.  Each `p_{B_x}` is *full*: with the partial permutations `embed`/`restrict` of an
enumeration of `B_x`, `restrict * p_{B_x} * embed = 1`.  So
`MaxRingIND.not_P_148_left_of_orthogonalIdempotents_of_full` gives `2^𝔠 ≤ |Q| ≤ 𝔠` if `Q`
were max, and max passes to quotients. -/

namespace R_174

open AlmostDisjointProj EndFinsupp

theorem proj_mem (s : Set ℕ) : proj s ∈ R_174Sub := by
  intro i
  refine (Set.finite_singleton i).subset fun j hj => ?_
  by_contra hne
  exact hj (by simp [entry_proj, Ne.symm hne])

theorem embed_mem {β : ℕ → ℕ} (hβ : Function.Injective β) : embed β ∈ R_174Sub := by
  intro i
  refine ((Set.finite_singleton i).preimage hβ.injOn).subset fun j hj => ?_
  by_contra hne
  exact hj (by simpa [entry_embed, Finsupp.single_apply] using hne)

theorem restrict_mem {β : ℕ → ℕ} (hβ : Function.Injective β) : restrict β hβ ∈ R_174Sub := by
  intro i
  refine (Set.finite_singleton (β i)).subset fun j hj => ?_
  by_contra hne
  exact hj (by simpa [entry_restrict, Finsupp.single_apply] using hne)

/-- `Q = R_174 / FM`. -/
@[implicit_reducible]
noncomputable def Q := R_174FMIdeal.ringCon.Quotient

noncomputable instance : Ring Q := inferInstanceAs (Ring R_174FMIdeal.ringCon.Quotient)

noncomputable def mk : R_174 →+* Q := R_174FMIdeal.ringCon.mk'

theorem mk_surjective : Function.Surjective mk := R_174FMIdeal.ringCon.mk'_surjective

theorem mk_eq_zero_iff {f : R_174} : mk f = 0 ↔ f ∈ R_174FMIdeal := by
  change (R_174FMIdeal.ringCon.toQuotient f) = (R_174FMIdeal.ringCon.toQuotient 0) ↔ _
  rw [RingCon.eq, TwoSidedIdeal.rel_iff, sub_zero]

instance : Nontrivial Q := by
  refine ⟨1, 0, fun h => R_174FMIdeal_ne_top ?_⟩
  have h1 : (1 : R_174) ∈ R_174FMIdeal := mk_eq_zero_iff.mp (by simpa using h)
  exact eq_top_iff.mpr fun x _ => by
    simpa using TwoSidedIdeal.mul_mem_right _ _ x h1

/-- The projection onto `s`, as an element of `R_174`. -/
noncomputable def p (s : Set ℕ) : R_174 := ⟨proj s, proj_mem s⟩

theorem p_mul (s t : Set ℕ) : p s * p t = p (s ∩ t) :=
  Subtype.ext (proj_mul s t)

theorem p_mem_FM {s : Set ℕ} (hs : s.Finite) : p s ∈ R_174FMIdeal := by
  rw [mem_R_174FMIdeal, mem_R_173FM]
  refine hs.subset fun j hj => ?_
  by_contra hjs
  refine hj (Finsupp.ext fun i => ?_)
  change proj s (Finsupp.single j 1) i = 0
  rw [proj_apply]
  split_ifs with his
  · simp [show j ≠ i by rintro rfl; exact hjs his]
  · rfl

/-- The `𝔠` idempotents of `Q`. -/
noncomputable def e (x : ℕ → Bool) : Q := mk (p (B x))

theorem orthogonalIdempotents_e : OrthogonalIdempotents e where
  idem x := by
    change mk _ * mk _ = mk _
    rw [← map_mul, p_mul, Set.inter_self]
  ortho x y hxy := by
    change mk _ * mk _ = 0
    rw [← map_mul, p_mul, mk_eq_zero_iff]
    exact p_mem_FM (B_inter_finite hxy)

theorem full_e (x : ℕ → Bool) : ∃ a b : Q, a * e x * b = 1 := by
  refine ⟨mk ⟨restrict (pre x) (pre_injective x), restrict_mem _⟩,
    mk ⟨embed (pre x), embed_mem (pre_injective x)⟩, ?_⟩
  rw [e, ← map_mul, ← map_mul, ← map_one mk]
  congr 1
  exact Subtype.ext (restrict_mul_proj_mul_embed (pre_injective x) le_rfl)

theorem card_lt : Cardinal.mk Q < 2 ^ Cardinal.mk (ℕ → Bool) := by
  have h0 : Cardinal.mk R_174 ≤ Cardinal.mk R_15 :=
    Cardinal.mk_le_of_injective (f := fun x : R_174 => (x.val : R_15)) fun _ _ h => Subtype.ext h
  have h1 : Cardinal.mk Q ≤ Cardinal.continuum :=
    ((Cardinal.mk_le_of_surjective mk_surjective).trans h0).trans R_15_card_eq.le
  have h2 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
  rw [h2]
  exact h1.trans_lt (Cardinal.cantor _)

end R_174

/-- **`R_174 = RCFM_ω(ℚ)` is not a left max ring.** -/
@[dart_ring_property]
theorem not_P_148_left_R_174 : ¬ P_148.left R_174 := fun h =>
  MaxRingIND.not_P_148_left_of_orthogonalIdempotents_of_full R_174.orthogonalIdempotents_e
    R_174.full_e R_174.card_lt
    (MarkovMaxPI.P_148_left_of_surjective R_174.mk R_174.mk_surjective h)

/-- **`R_174 = RCFM_ω(ℚ)` is not a right max ring.** -/
@[dart_ring_property]
theorem not_P_148_right_R_174 : ¬ P_148.right R_174 := fun h =>
  MaxRingIND.not_P_148_right_of_orthogonalIdempotents_of_full R_174.orthogonalIdempotents_e
    R_174.full_e R_174.card_lt
    (MarkovMaxPI.P_148_right_of_surjective R_174.mk R_174.mk_surjective h)

end

section

open EndFinsupp

/-- **`PROP_000163` ("involutive") for `RING_000174`** (`RCFM_ω(ℚ)`): DART's recorded reason is
*"transposition works"*.  `R_174Sub` is *defined* as the row-finite part of the column-finite
matrix ring, so `EndFinsupp.starRingOfTransposeStable` applies with no side condition beyond
`rowFinite_transpose` — the transpose of a row-finite matrix is again row-finite because the
columns of an endomorphism of `ℕ →₀ ℚ` are automatically finitely supported. -/
@[instance_reducible]
noncomputable def R_174.starRing : StarRing R_174 :=
  starRingOfTransposeStable R_174Sub (fun _ hf => hf) fun f hf => rowFinite_transpose f hf

@[dart_ring_property]
theorem P_163_R_174 : P_163 R_174 := ⟨R_174.starRing⟩

end

end DartLean
