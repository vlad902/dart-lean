module

public import DartLean.Slop.Endomorphism.EndModFiniteRankNotSemiArtinian
public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

namespace DartLean

universe u

/-! # `End_K(K^(ℕ)) ⧸ finite rank` is max on neither side, for every field `K`

A dual-family form of `MaxRingIND.exists_injective_set_of_baer`, applied to the quotient by
the socle.

**Lemma** (`MaxRingIND.not_P_148_left_of_dual`).  Let `R` be simple, `(w x)_{x ∈ ι}` elements such
that every finite `S ⊆ ι` has `(t y)_{y ∈ S}` with `w x * t y = δ_{xy}` on `S`.  Then the left ideals
`R w x` are independent and nonzero, so if `R` is left max, `|R| ≥ 2^|ι|`.  The right
side is the same statement in `Rᵐᵒᵖ` (`t x * s y = δ_{xy}`).

**Application** to `Q = End_K(V) ⧸ finite rank`, `V = K^(ℕ)`, with `ι = ℕ → K`:
`|Q| ≤ |ℕ → V| ≤ |ℕ → K| < 2^|ℕ → K|`.  The dual families are computed in `End_K(V)` up to maps
killing all but finitely many basis vectors (`mem_I_of_eventually`).
* `K` infinite (Vandermonde): code `x ↾ n` injectively as a scalar `φ x n`, so distinct `x` have
  distinct `φ x n` for large `n`.  With coordinates `(n, i)` (`Nat.pair`), `row a` sends
  `e_{(n,i)} ↦ a n i e_n` (`i < n`) and `col b` sends `e_n ↦ ∑_{i<n} b n i e_{(n,i)}`, so
  `row a * col b` is diagonal with entries `∑_{i<n} a n i b n i`.  Take `a = (φ x n)^i` and `b`
  the coefficients of the Lagrange basis polynomials at the nodes `φ y n`, `y ∈ S`: the entries
  are `L_y(φ x n) = δ_{xy}` for large `n`.  Left: `w = row a`, `t = col b`; right: `t = row b`,
  `s = col a`.
* `K` countable (almost-disjoint): code `x ↾ n` injectively as a natural number `β x n`; then
  `restrict (β x) * embed (β y)` is `1` for `x = y` and kills `e_n` for large `n` for `x ≠ y`.
-/

namespace MaxRingIND

variable {R : Type u} [Ring R]

/-- **Dual-family form.** -/
theorem not_P_148_left_of_dual [IsSimpleRing R] {ι : Type u} [DecidableEq ι] (w : ι → R)
    (hdual : ∀ S : Finset ι, ∃ t : ι → R, ∀ x ∈ S, ∀ y ∈ S, w x * t y = if x = y then 1 else 0)
    (hlt : Cardinal.mk R < 2 ^ Cardinal.mk ι) : ¬ P_148.left R := by
  classical
  intro h
  let p : ι → Submodule R R := fun x => Submodule.span R {w x}
  have hind : iSupIndep p := by
    refine iSupIndep_of_dfinsupp_lsum_injective p ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    obtain ⟨t, ht⟩ := hdual f.support
    have hr : ∀ x, ∃ r : R, (f x : R) = r * w x := fun x => by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (f x).property
      exact ⟨r, hr.symm⟩
    choose r hr using hr
    ext x : 1
    by_cases hx : x ∈ f.support
    · have hsum : (∑ y ∈ f.support, (f y : R)) * t x = 0 := by
        rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum] at hf
        rw [show (∑ y ∈ f.support, (f y : R)) = 0 from hf, zero_mul]
      rw [Finset.sum_mul, Finset.sum_eq_single x] at hsum
      · have : r x = 0 := by
          rw [hr, mul_assoc, ht x hx x hx, ite_eq_left rfl, mul_one] at hsum
          exact hsum
        exact Subtype.ext (by rw [hr, this, zero_mul]; rfl)
      · intro y hy hyx
        rw [hr, mul_assoc, ht y hy x hx, ite_eq_right hyx, mul_zero]
      · intro hx'; exact absurd hx hx'
    · simpa using hx
  have hne : ∀ x, p x ≠ ⊥ := fun x => by
    obtain ⟨t, ht⟩ := hdual {x}
    have h1 := ht x (Finset.mem_singleton_self x) x (Finset.mem_singleton_self x)
    rw [ite_eq_left rfl] at h1
    simp only [p, ne_eq, Submodule.span_singleton_eq_bot]
    rintro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  obtain ⟨F, hF⟩ := exists_injective_set_of_P_148_left h p hne hind
  have := Cardinal.mk_le_of_injective hF
  rw [Cardinal.mk_set] at this
  exact absurd hlt (not_lt.mpr this)

/-- Right-handed mirror of `not_P_148_left_of_dual`: `t x * s y = δ_{xy}`. -/
theorem not_P_148_right_of_dual [IsSimpleRing R] {ι : Type u} [DecidableEq ι] (s : ι → R)
    (hdual : ∀ S : Finset ι, ∃ t : ι → R, ∀ x ∈ S, ∀ y ∈ S, t x * s y = if x = y then 1 else 0)
    (hlt : Cardinal.mk R < 2 ^ Cardinal.mk ι) : ¬ P_148.right R :=
  not_P_148_left_of_dual (R := Rᵐᵒᵖ) (fun x => MulOpposite.op (s x))
    (fun S => by
      obtain ⟨t, ht⟩ := hdual S
      refine ⟨fun y => MulOpposite.op (t y), fun x hx y hy => ?_⟩
      rw [← MulOpposite.op_mul, ht y hy x hx]
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, Ne.symm hxy])
    (by rwa [Cardinal.mk_congr MulOpposite.opEquiv.symm])

end MaxRingIND

namespace EndModFin

open Finsupp

variable {K : Type u} [Field K]

/-- A map killing `e_n` for all `n ≥ N` has finite rank. -/
theorem mem_I_of_eventually {f : Module.End K (V K)} {N : ℕ}
    (hf : ∀ n, N ≤ n → f (single n 1) = 0) : f ∈ I K := by
  classical
  refine mem_finiteRankIdeal.mpr ⟨(Finset.range N).image fun n => f (single n 1), ?_⟩
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · intro z hz
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨_, rfl⟩
  · rintro _ ⟨v, rfl⟩
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | single n c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hn : n < N
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
      · rw [hf n (not_lt.mp hn)]; exact Submodule.zero_mem _

/-- A map acting as the scalar `c` on `e_n` for all `n ≥ N` is `c` modulo finite rank. -/
theorem mk_eq_of_eventually {f : Module.End K (V K)} {N : ℕ} (c : K)
    (hf : ∀ n, N ≤ n → f (single n 1) = c • single n 1) :
    mk K f = mk K (c • (1 : Module.End K (V K))) := by
  rw [mk_eq_mk_iff]
  exact mem_I_of_eventually (N := N) fun n hn => by simp [hf n hn]

theorem mk_eq_one_of_eventually {f : Module.End K (V K)} {N : ℕ}
    (hf : ∀ n, N ≤ n → f (single n 1) = single n 1) : mk K f = 1 := by
  rw [mk_eq_of_eventually (N := N) 1 (fun n hn => by rw [hf n hn, one_smul]), one_smul, map_one]

theorem mk_eq_zero_of_eventually {f : Module.End K (V K)} {N : ℕ}
    (hf : ∀ n, N ≤ n → f (single n 1) = 0) : mk K f = 0 :=
  mk_eq_zero_iff.mpr (mem_I_of_eventually hf)

/-- `|Q| ≤ |ℕ → K| < 2^|ℕ → K|`. -/
theorem card_lt : Cardinal.mk (Q K) < 2 ^ Cardinal.mk (ℕ → K) := by
  refine lt_of_le_of_lt ?_ (Cardinal.cantor _)
  have h1 : Cardinal.mk (Q K) ≤ Cardinal.mk (Module.End K (V K)) :=
    Cardinal.mk_le_of_surjective mk_surjective
  have h2 : Cardinal.mk (Module.End K (V K)) ≤ Cardinal.mk (ℕ → ℕ → K) := by
    refine Cardinal.mk_le_of_injective (f := fun f n => ⇑(f (single n 1))) ?_
    intro f g hfg
    refine Finsupp.basisSingleOne.ext fun n => ?_
    exact DFunLike.coe_injective (by simpa using congrFun hfg n)
  have h3 : Cardinal.mk (ℕ → ℕ → K) = Cardinal.mk (ℕ → K) :=
    Cardinal.mk_congr ((Equiv.curry ℕ ℕ K).symm.trans (Equiv.arrowCongr Nat.pairEquiv
      (Equiv.refl K)))
  exact h1.trans (h2.trans h3.le)

/-! ### The Vandermonde family (`K` infinite) -/

/-- `row a : e_{(n,i)} ↦ a n i • e_n` for `i < n`, and `0` on the other coordinates. -/
noncomputable def row (a : ℕ → ℕ → K) : Module.End K (V K) :=
  linearCombination K fun m =>
    if (Nat.unpair m).2 < (Nat.unpair m).1 then a (Nat.unpair m).1 (Nat.unpair m).2 •
      single (Nat.unpair m).1 1 else 0

/-- `col b : e_n ↦ ∑_{i<n} b n i • e_{(n,i)}`. -/
noncomputable def col (b : ℕ → ℕ → K) : Module.End K (V K) :=
  linearCombination K fun n => ∑ i ∈ Finset.range n, b n i • single (Nat.pair n i) 1

theorem row_mul_col_single (a b : ℕ → ℕ → K) (n : ℕ) :
    (row a * col b) (single n 1) = (∑ i ∈ Finset.range n, a n i * b n i) • single n 1 := by
  rw [mul_apply_eq_comp, col, linearCombination_single, one_smul, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, row, linearCombination_single, one_smul, Nat.unpair_pair,
    ite_eq_left (Finset.mem_range.mp hi), smul_smul, mul_comm]

omit [Field K] in
/-- Prefix of `x` of length `n`. -/
def pre (x : ℕ → K) (n : ℕ) : List K := (List.range n).map x

omit [Field K] in
theorem eq_of_pre_eq {x y : ℕ → K} {n m : ℕ} (h : pre x n = pre y n) (hm : m < n) :
    x m = y m := by
  have := (List.map_inj_left.mp h) m (List.mem_range.mpr hm)
  exact this

omit [Field K] in
theorem length_pre (x : ℕ → K) (n : ℕ) : (pre x n).length = n := by simp [pre]

omit [Field K] in
/-- For a finite set of sequences, a length beyond which all prefixes are distinct. -/
theorem exists_sep (S : Finset (ℕ → K)) :
    ∃ N, S.card ≤ N ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ m < N, x m ≠ y m := by
  classical
  let g : (ℕ → K) × (ℕ → K) → ℕ := fun p =>
    if h : p.1 ≠ p.2 then (Function.ne_iff.mp h).choose + 1 else 0
  refine ⟨S.card + (S ×ˢ S).sup g, by omega, fun x hx y hy hxy => ?_⟩
  refine ⟨(Function.ne_iff.mp hxy).choose, ?_, (Function.ne_iff.mp hxy).choose_spec⟩
  have : g (x, y) ≤ (S ×ˢ S).sup g := Finset.le_sup (Finset.mem_product.mpr ⟨hx, hy⟩)
  have hg : g (x, y) = (Function.ne_iff.mp hxy).choose + 1 := dite_eq_left hxy
  omega

section Infinite

variable [Infinite K]

/-- An injective code `List K → K`. -/
noncomputable def code : List K ↪ K :=
  Classical.choice (Cardinal.le_def _ _ |>.mp (Cardinal.mk_list_eq_mk K).le)

/-- The node `φ x n`, coding the prefix of `x` of length `n`. -/
noncomputable def phi (x : ℕ → K) (n : ℕ) : K := code (pre x n)

/-- The Lagrange coefficients at level `n` for the finite set `S`, zero below `N`. -/
noncomputable def lag (S : Finset (ℕ → K)) (N : ℕ) (y : ℕ → K) (n i : ℕ) : K := by
  classical
  exact if N ≤ n then (Lagrange.basis S (fun z => phi z n) y).coeff i else 0

open Classical in
theorem sum_lag {S : Finset (ℕ → K)} {N : ℕ} (hN : S.card ≤ N ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∃ m < N, x m ≠ y m) {x y : ℕ → K} (hx : x ∈ S) (hy : y ∈ S) {n : ℕ} (hn : N ≤ n) :
    ∑ i ∈ Finset.range n, phi x n ^ i * lag S N y n i = if x = y then 1 else 0 := by
  classical
  have hinj : Set.InjOn (fun z => phi z n) (S : Set (ℕ → K)) := by
    intro z hz z' hz' hzz
    by_contra hne
    obtain ⟨m, hm, hm'⟩ := hN.2 z hz z' hz' hne
    exact hm' (eq_of_pre_eq (code.injective hzz) (by omega))
  have hdeg : (Lagrange.basis S (fun z => phi z n) y).natDegree < n := by
    rw [Lagrange.natDegree_basis hinj hy]
    have : 0 < S.card := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  have : ∑ i ∈ Finset.range n, phi x n ^ i * lag S N y n i =
      (Lagrange.basis S (fun z => phi z n) y).eval (phi x n) := by
    rw [Polynomial.eval_eq_sum_range' hdeg]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lag, ite_eq_left hn]
    ring
  rw [this]
  by_cases hxy : x = y
  · subst hxy; rw [ite_eq_left (show x = x from rfl)]; exact Lagrange.eval_basis_self hinj hy
  · rw [ite_eq_right hxy]; exact Lagrange.eval_basis_of_ne (v := fun z => phi z n) (Ne.symm hxy) hx

/-- **`Q` is not left max (`K` infinite).** -/
theorem not_P_148_left_of_infinite : ¬ P_148.left (Q K) := by
  classical
  refine MaxRingIND.not_P_148_left_of_dual
    (fun x => mk K (row fun n i => phi x n ^ i)) (fun S => ?_) card_lt
  obtain ⟨N, hN⟩ := exists_sep S
  refine ⟨fun y => mk K (col (lag S N y)), fun x hx y hy => ?_⟩
  rw [← map_mul]
  split_ifs with hxy
  · exact mk_eq_one_of_eventually (N := N) fun n hn => by
      rw [row_mul_col_single, sum_lag hN hx hy hn, ite_eq_left hxy, one_smul]
  · exact mk_eq_zero_of_eventually (N := N) fun n hn => by
      rw [row_mul_col_single, sum_lag hN hx hy hn, ite_eq_right hxy, zero_smul]

/-- **`Q` is not right max (`K` infinite).** -/
theorem not_P_148_right_of_infinite : ¬ P_148.right (Q K) := by
  classical
  refine MaxRingIND.not_P_148_right_of_dual
    (fun x => mk K (col fun n i => phi x n ^ i)) (fun S => ?_) card_lt
  obtain ⟨N, hN⟩ := exists_sep S
  refine ⟨fun y => mk K (row (lag S N y)), fun y hy x hx => ?_⟩
  rw [← map_mul]
  have hs : ∀ n, N ≤ n → ∑ i ∈ Finset.range n, lag S N y n i * phi x n ^ i =
      if x = y then 1 else 0 := fun n hn => by
    rw [← sum_lag hN hx hy hn]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  by_cases hxy : x = y
  · rw [ite_eq_left hxy.symm]
    exact mk_eq_one_of_eventually (N := N) fun n hn => by
      rw [row_mul_col_single, hs n hn, ite_eq_left hxy, one_smul]
  · rw [ite_eq_right (Ne.symm hxy)]
    exact mk_eq_zero_of_eventually (N := N) fun n hn => by
      rw [row_mul_col_single, hs n hn, ite_eq_right hxy, zero_smul]

end Infinite

/-! ### The almost-disjoint family (`K` countable) -/

section Countable

variable [Countable K]

/-- An injective code `List K → ℕ`. -/
noncomputable def ncode : List K → ℕ := (Countable.exists_injective_nat (List K)).choose

omit [Field K] in
theorem ncode_injective : Function.Injective (ncode (K := K)) :=
  (Countable.exists_injective_nat (List K)).choose_spec

/-- `β x n` codes the prefix of `x` of length `n`. -/
noncomputable def beta (x : ℕ → K) (n : ℕ) : ℕ := ncode (pre x n)

omit [Field K] in
theorem beta_injective (x : ℕ → K) : Function.Injective (beta x) := fun n m h => by
  simpa [length_pre] using congrArg List.length (ncode_injective h)

/-- `restr x : e_{β x n} ↦ e_n`, the left inverse of `emb x`. -/
noncomputable def restr (x : ℕ → K) : Module.End K (V K) :=
  lcomapDomain (R := K) (M := K) (beta x) (beta_injective x)

/-- `emb x : e_n ↦ e_{β x n}`. -/
noncomputable def emb (x : ℕ → K) : Module.End K (V K) := lmapDomain K K (beta x)

theorem restr_mul_emb_self (x : ℕ → K) : restr x * emb x = 1 :=
  LinearMap.ext (leftInverse_lcomapDomain_mapDomain (R := K) (M := K) _ (beta_injective x))

theorem restr_mul_emb_of_ne {x y : ℕ → K} (hxy : x ≠ y) :
    ∃ N, ∀ n, N ≤ n → (restr x * emb y) (single n 1) = 0 := by
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hxy
  refine ⟨m₀ + 1, fun n hn => ?_⟩
  ext m
  simp only [restr, emb, mul_apply_eq_comp, lmapDomain_apply, mapDomain_single, lcomapDomain,
    LinearMap.coe_mk, AddHom.coe_mk, comapDomain_apply, single_apply, FunLike.coe_zero, Pi.zero_apply]
  refine ite_eq_right fun h => ?_
  have hl := ncode_injective h
  have hmn : m = n := by simpa [length_pre] using congrArg List.length hl
  subst hmn
  exact hm₀ (eq_of_pre_eq hl (by omega))

open Classical in
theorem mk_restr_mul_emb (x y : ℕ → K) :
    mk K (restr x * emb y) = if x = y then 1 else 0 := by
  split_ifs with hxy
  · subst hxy; rw [restr_mul_emb_self]; exact map_one _
  · obtain ⟨N, hN⟩ := restr_mul_emb_of_ne hxy
    exact mk_eq_zero_of_eventually hN

/-- **`Q` is not left max (`K` countable).** -/
theorem not_P_148_left_of_countable : ¬ P_148.left (Q K) := by
  classical
  exact MaxRingIND.not_P_148_left_of_dual (fun x => mk K (restr x))
    (fun _ => ⟨fun y => mk K (emb y), fun x _ y _ => by
      rw [← map_mul, mk_restr_mul_emb]⟩) card_lt

/-- **`Q` is not right max (`K` countable).** -/
theorem not_P_148_right_of_countable : ¬ P_148.right (Q K) := by
  classical
  exact MaxRingIND.not_P_148_right_of_dual (fun y => mk K (emb y))
    (fun _ => ⟨fun x => mk K (restr x), fun x _ y _ => by
      rw [← map_mul, mk_restr_mul_emb]⟩) card_lt

end Countable

/-- **`End_K(K^(ℕ)) ⧸ finite rank` is not a left max ring**, for every field `K`. -/
theorem not_P_148_left : ¬ P_148.left (Q K) := by
  rcases finite_or_infinite K with hK | hK
  · exact not_P_148_left_of_countable
  · exact not_P_148_left_of_infinite

/-- **`End_K(K^(ℕ)) ⧸ finite rank` is not a right max ring**, for every field `K`. -/
theorem not_P_148_right : ¬ P_148.right (Q K) := by
  rcases finite_or_infinite K with hK | hK
  · exact not_P_148_right_of_countable
  · exact not_P_148_right_of_infinite

end EndModFin

end DartLean
