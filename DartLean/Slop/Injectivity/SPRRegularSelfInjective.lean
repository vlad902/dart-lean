module

public import DartLean.Slop.Injectivity.RegularSelfInjectiveTypes
public import DartLean.Slop.Injectivity.OrthogonalShift
public import DartLean.Slop.Regular.RankNilpotentSum
public import DartLean.Slop.FPF.StronglyRegularFPF
public import DartLean.Slop.Regular.ContinuousRegularUnitRegular
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.RingProperties.P_75.Meta
public import DartLean.Slop.RingTheorems.T_379

@[expose] public section

/-! # Regular, left self-injective, strongly π-regular rings have a full abelian idempotent

Let `R` be von Neumann regular, left self-injective and strongly π-regular.  The main result,
`SPRRegularSI.exists_full_abelianIdem`, is an abelian idempotent `G` with `R G R = R`.  It is the
structural form of "`R` is of type `I_f` with bounded index" (Goodearl, *Von Neumann Regular
Rings*, Pitman 1979, Thms 10.22, 10.24 and 7.20).  The proof uses neither type theory nor
maximal quotient rings.

* `false_of_orthogonal_nilpotents`: the strong π-regularity input.  A left self-injective
  strongly π-regular ring has no orthogonal family `hᵢ` carrying nilpotents `tᵢ ∈ hᵢ R hᵢ` of
  unbounded index.  Glue the `tᵢ` into one `x` with `hᵢ x = tᵢ`
  (`exists_mul_eq_of_orthogonal'`).  From `xⁿ = xⁿ⁺¹ y` we get `tᵢⁿ = tᵢⁿ⁺¹ y`, so `tᵢⁿ = 0`.
* `exists_abelianIdem_le` (no type `II`/`III` part).  If no nonzero abelian idempotent lies
  under `d`, iterated halving (`exists_copies`) gives many copies of some `R f` inside every
  nonzero `R d' ⊆ R d`.  Their matrix units split `d'` into orthogonal `a`, `b ≠ 0` with a
  nilpotent of index `N` in `a R a`.  Recursing into `b` yields a forbidden orthogonal family.
* `gc_step`: generalized comparability for an orthogonal pair `e`, `f`.  A maximal matching
  between `R e` and `R f` (`CSHalving`) gives `p ≤ e`, `q ≤ f` with `R p ≅ R q`.  The leftovers
  `e - p` and `f - q` satisfy `(e - p) R (f - q) = 0`, so they are separated by a central
  idempotent `z`.
* `exists_countData` (density).  For an idempotent `m` and a central `w` with `m w ≠ 0`,
  comparing `w - (copies so far)` with `f = m w` either produces a new copy of `R f` or a nonzero
  central `v ≤ w` with `v ∈ R m R`.  Dedekind finiteness stops the first branch
  (`not_isDedekindFiniteMonoid_of_orthogonal_iso_family`).  Each such `v` comes with `L + 1`
  copies of `R m v` inside `R v` and with a representation `v = ∑_{j < L + 2} αⱼ m βⱼ`.
* `exists_sum_eq_one_of_faithful`.  For a faithful `m`, the counts `L` are bounded on a maximal
  orthogonal family of such `v`: unbounded counts give nilpotents of unbounded index, forbidden
  by the first item.  Gluing the bounded representations gives `1 ∈ R m R`.
* `exists_full_abelianIdem`: glue a maximal family of abelian idempotents with orthogonal central
  covers into one faithful abelian `m`, as in `FPFRegular.exists_full_abelianIdem`.

Consequences: `P_80_right_and_P_79` (right self-injective, FPF on both sides) and
`P_75_of_P_80_left` (V ring on both sides).  `exists_split_abelian` (Goodearl 13.17) and
`left_of_central_corners` / `right_of_central_corners` reduce the left CS case to these.
-/

universe u

namespace DartLean

namespace SPRRegularSI

open MulOpposite

variable {R : Type u} [Ring R]

/-! ### The strong π-regularity input -/

/-- **Orthogonal nilpotents of unbounded index refute strong π-regularity** in a left
self-injective (Baer) ring. -/
theorem false_of_orthogonal_nilpotents {ι : Type*} (hbaer : Module.Baer R R) (hspr : P_45 R)
    {h t : ι → R} (horth : ∀ i j, i ≠ j → h i * h j = 0) (hht : ∀ i, h i * t i = t i)
    (hth : ∀ i, t i * h i = t i) (hnil : ∀ i, IsNilpotent (t i))
    (hunb : ∀ n, ∃ i, t i ^ n ≠ 0) : False := by
  obtain ⟨x, hx⟩ := exists_mul_eq_of_orthogonal' hbaer horth hht
  have hpow : ∀ i k, h i * x ^ (k + 1) = t i ^ (k + 1) := by
    intro i k
    induction k with
    | zero => rw [zero_add, pow_one, pow_one, hx]
    | succ k ih =>
      have hth' : t i ^ (k + 1) * h i = t i ^ (k + 1) := by
        rw [pow_succ, mul_assoc, hth]
      calc h i * x ^ (k + 1 + 1) = h i * x ^ (k + 1) * x := by rw [pow_succ, mul_assoc]
        _ = t i ^ (k + 1) * h i * x := by rw [ih, hth']
        _ = t i ^ (k + 1 + 1) := by rw [mul_assoc, hx, ← pow_succ]
  obtain ⟨n, y, hn, hy⟩ := hspr x
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨i, hi⟩ := hunb (n' + 1)
  have hb : t i ^ (n' + 1) = t i ^ (n' + 1 + 1) * y := by
    rw [← hpow, hy, ← mul_assoc, hpow]
  obtain ⟨M, hM⟩ := hnil i
  apply hi
  rw [P45.pow_eq_pow_add_mul_pow _ _ _ hb M, pow_eq_zero_of_le (by omega) hM, zero_mul]

/-- A strongly π-regular ring is Dedekind finite. -/
theorem isDedekindFiniteMonoid (hspr : P_45 R) : IsDedekindFiniteMonoid R :=
  ⟨fun {a b} h => P45.mul_eq_one_comm hspr a b h⟩

/-! ### Nilpotents from matrix units -/

section MatrixUnits

variable {x y : ℕ → R} {f : R} {L : ℕ}

/-- The ordered product of the chain `x₀ y₁, x₁ y₂, …` is `x₀ y_n`. -/
theorem chainProd_eq (hxy : ∀ j k, j ≤ L → k ≤ L → y j * x k = if j = k then f else 0)
    (hfy : ∀ j, j ≤ L → f * y j = y j) :
    ∀ n, 0 < n → n ≤ L →
      RankNilpotentSum.chainProd (fun s => x s * y (s + 1)) 0 n = x 0 * y n := by
  intro n hn hnL
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [RankNilpotentSum.chainProd]
    · change RankNilpotentSum.chainProd (fun s => x s * y (s + 1)) 0 n * (x (0 + n) * y (0 + n + 1))
        = _
      rw [ih hpos (by omega), zero_add,
        show x 0 * y n * (x n * y (n + 1)) = x 0 * (y n * x n) * y (n + 1) by noncomm_ring,
        hxy n n (by omega) (by omega), ite_eq_left rfl, mul_assoc, hfy (n + 1) hnL]

/-- **Matrix units give a nilpotent of index exactly `L + 1`.**  If `y j x k = δⱼₖ f` for
`j, k ≤ L` with `f ≠ 0` idempotent and `f y j = y j`, then `t = ∑_{s < L} x s y (s+1)` satisfies
`t ^ (L + 1) = 0` and `t ^ L ≠ 0`. -/
theorem chain_spec (hf : IsIdempotentElem f) (hf0 : f ≠ 0)
    (hxy : ∀ j k, j ≤ L → k ≤ L → y j * x k = if j = k then f else 0)
    (hfy : ∀ j, j ≤ L → f * y j = y j) :
    (∑ s ∈ Finset.range L, x s * y (s + 1)) ^ (L + 1) = 0 ∧
      (∑ s ∈ Finset.range L, x s * y (s + 1)) ^ L ≠ 0 := by
  classical
  set p : ℕ → R := fun s => if s ≤ L then x s * y s else 0 with hpdef
  set w : ℕ → R := fun s => x s * y (s + 1) with hwdef
  have hpw : ∀ s t, t < L → p s * w t = if s = t then w t else 0 := by
    intro s t ht
    simp only [hpdef, hwdef]
    by_cases hs : s ≤ L
    · rw [ite_eq_left hs, show x s * y s * (x t * y (t + 1)) = x s * (y s * x t) * y (t + 1) by
        noncomm_ring, hxy s t hs (by omega)]
      by_cases hst : s = t
      · subst hst
        rw [ite_eq_left rfl, ite_eq_left rfl, mul_assoc, hfy (s + 1) (by omega)]
      · rw [ite_eq_right hst, ite_eq_right hst, mul_zero, zero_mul]
    · rw [ite_eq_right hs, zero_mul, ite_eq_right (by omega)]
  have hwp : ∀ t, t < L → w t * p (t + 1) = w t := by
    intro t ht
    simp only [hpdef, hwdef]
    rw [ite_eq_left (by omega), show x t * y (t + 1) * (x (t + 1) * y (t + 1)) =
      x t * (y (t + 1) * x (t + 1)) * y (t + 1) by noncomm_ring,
      hxy (t + 1) (t + 1) (by omega) (by omega), ite_eq_left rfl, mul_assoc, hfy (t + 1) (by omega)]
  refine ⟨RankNilpotentSum.chain_pow_eq_zero hpw hwp, ?_⟩
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero]
    intro h
    exact hf0 (by rw [← hf.eq, ← mul_one f, h, mul_zero, mul_zero])
  · refine RankNilpotentSum.chain_pow_ne_zero hpw hwp hL ?_
    rw [chainProd_eq hxy hfy L hL le_rfl]
    intro h0
    apply hf0
    calc f = (y 0 * x 0) * (y L * x L) := by
          rw [hxy 0 0 (Nat.zero_le _) (Nat.zero_le _), hxy L L le_rfl le_rfl, ite_eq_left rfl, ite_eq_left rfl, hf.eq]
      _ = y 0 * (x 0 * y L) * x L := by noncomm_ring
      _ = 0 := by rw [h0, mul_zero, zero_mul]

end MatrixUnits


/-! ### No type `II`/`III` part -/

section TypeI

/-- **Dual family of copies**, relative to `R d`.  In a left self-injective ring, `ι` independent
copies of `R f` inside `R d` yield `y j ∈ f R d` and `z i ∈ d R` with `y j z i = δᵢⱼ f`. -/
theorem exists_dual_family (hinj : Module.Injective R R) {f d : R} (hf : IsIdempotentElem f)
    (hd : IsIdempotentElem d) {ι : Type} [DecidableEq ι]
    (φ : (ι → ↥(Ideal.span {f} : Ideal R)) →ₗ[R] ↥(Ideal.span {d} : Ideal R))
    (hφ : Function.Injective φ) :
    ∃ y z : ι → R, (∀ j, f * y j = y j) ∧ (∀ j, y j * d = y j) ∧ (∀ i, d * z i = z i) ∧
      (∀ i, z i * f = z i) ∧ ∀ i j, y j * z i = if i = j then f else 0 := by
  have hfmem : f ∈ (Ideal.span {f} : Ideal R) := Ideal.mem_span_singleton_self f
  set φ' := (Ideal.span {d} : Ideal R).subtype ∘ₗ φ with hφ'
  have hφ'inj : Function.Injective φ' := Subtype.val_injective.comp hφ
  set y : ι → R := fun j => φ' (Pi.single j ⟨f, hfmem⟩) with hy
  have hz : ∀ i, ∃ z : R, ∀ v, φ' v * z = ((v i : ↥(Ideal.span {f} : Ideal R)) : R) := by
    intro i
    obtain ⟨h, hh⟩ := hinj.out φ' hφ'inj
      ((Ideal.span {f} : Ideal R).subtype ∘ₗ LinearMap.proj i)
    refine ⟨h 1, fun v => ?_⟩
    rw [show φ' v * h 1 = h (φ' v) by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one], hh v]
    rfl
  choose z hz using hz
  have hyd : ∀ v, φ' v * d = φ' v := fun v => (TauCeti.mem_span_singleton_iff_mul_eq_self hd).mp (φ v).property
  refine ⟨y, fun i => d * z i * f, fun j => ?_, fun j => hyd _,
    fun i => by rw [← mul_assoc, ← mul_assoc, hd.eq], fun i => by rw [mul_assoc, hf.eq],
    fun i j => ?_⟩
  · have hsm : f • (Pi.single j ⟨f, hfmem⟩ : ι → ↥(Ideal.span {f} : Ideal R)) =
        Pi.single j ⟨f, hfmem⟩ := by
      rw [← Pi.single_smul]
      congr 1
      exact Subtype.ext hf.eq
    change f * φ' _ = φ' _
    rw [← smul_eq_mul, ← map_smul, hsm]
  · change φ' _ * (d * z i * f) = _
    rw [← mul_assoc, ← mul_assoc, hyd, hz]
    by_cases hij : i = j
    · subst hij; simp [hf.eq]
    · simp [hij]

/-- Partial sums of matrix-unit diagonals act as the identity on the units they contain. -/
theorem sum_diag_mul {x y : ℕ → R} {f : R} {L : ℕ}
    (hxy : ∀ j k, j ≤ L → k ≤ L → y j * x k = if j = k then f else 0)
    (hxf : ∀ k, k ≤ L → x k * f = x k) {n k : ℕ} (hn : n ≤ L + 1) (hk : k ≤ L) :
    (∑ s ∈ Finset.range n, x s * y s) * x k = if k < n then x k else 0 := by
  classical
  rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl fun s hs => show x s * y s * x k = if s = k then x k else 0 by
    rw [mul_assoc, hxy s k (by have := Finset.mem_range.mp hs; omega) hk]
    split_ifs with h
    · subst h; exact hxf s hk
    · exact mul_zero _]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem mul_sum_diag {x y : ℕ → R} {f : R} {L : ℕ}
    (hxy : ∀ j k, j ≤ L → k ≤ L → y j * x k = if j = k then f else 0)
    (hfy : ∀ k, k ≤ L → f * y k = y k) {n k : ℕ} (hn : n ≤ L + 1) (hk : k ≤ L) :
    y k * (∑ s ∈ Finset.range n, x s * y s) = if k < n then y k else 0 := by
  classical
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun s hs => show y k * (x s * y s) = if k = s then y k else 0 by
    rw [← mul_assoc, hxy k s hk (by have := Finset.mem_range.mp hs; omega)]
    split_ifs with h
    · subst h; exact hfy k hk
    · exact zero_mul _]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

/-- **One splitting step of a type `II`/`III` part.**  Under a nonzero idempotent `d` with no
nonzero abelian idempotent below it, there are orthogonal idempotents `a, b ≤ d`, `b ≠ 0`, and a
nilpotent `t ∈ a R a` with `t ^ N ≠ 0`. -/
theorem exists_split (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R) {d : R}
    (hd : IsIdempotentElem d) (hd0 : d ≠ 0)
    (hno : ∀ f : R, IsIdempotentElem f → f * d = f → IsAbelianIdem f → f = 0) (N : ℕ) :
    ∃ a b t : R, IsIdempotentElem a ∧ IsIdempotentElem b ∧ a * b = 0 ∧ b * a = 0 ∧
      d * a = a ∧ a * d = a ∧ d * b = b ∧ b * d = b ∧ b ≠ 0 ∧ a * t = t ∧ t * a = t ∧
      IsNilpotent t ∧ t ^ N ≠ 0 := by
  classical
  obtain ⟨f, hf, hf0, -, -, ι, hι, hcard, φ, hφ⟩ := exists_copies hreg (isCSRing_of_injective hinj)
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg) hd hd0 hno (N + 2)
  obtain ⟨y, z, hfy, hyd, hdz, hzf, hyz⟩ := exists_dual_family hinj hf hd φ hφ
  have hle : Fintype.card (Fin (N + 2)) ≤ Fintype.card ι := by
    rw [Fintype.card_fin, hcard]; exact Nat.lt_two_pow_self.le
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
  set idx : ℕ → ι := fun s => emb ⟨s % (N + 2), Nat.mod_lt _ (by omega)⟩ with hidx
  have hidx_inj : ∀ j k, j ≤ N + 1 → k ≤ N + 1 → (idx k = idx j ↔ j = k) := by
    intro j k hj hk
    constructor
    · intro h
      have := congrArg Fin.val (emb.injective h)
      simp only [Nat.mod_eq_of_lt (show j < N + 2 by omega),
        Nat.mod_eq_of_lt (show k < N + 2 by omega)] at this
      exact this.symm
    · rintro rfl; rfl
  set X : ℕ → R := fun s => z (idx s) with hX
  set Y : ℕ → R := fun s => y (idx s) with hY
  have hXY : ∀ j k, j ≤ N + 1 → k ≤ N + 1 → Y j * X k = if j = k then f else 0 := by
    intro j k hj hk
    simp only [hX, hY]
    rw [hyz]
    by_cases h : j = k
    · rw [ite_eq_left ((hidx_inj j k hj hk).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((hidx_inj j k hj hk).mp h')), ite_eq_right h]
  have hfY : ∀ k, k ≤ N + 1 → f * Y k = Y k := fun k _ => hfy _
  have hXf : ∀ k, k ≤ N + 1 → X k * f = X k := fun k _ => hzf _
  have hdX : ∀ k, d * X k = X k := fun k => hdz _
  have hYd : ∀ k, Y k * d = Y k := fun k => hyd _
  have hXY' : ∀ j k, j ≤ N → k ≤ N → Y j * X k = if j = k then f else 0 :=
    fun j k hj hk => hXY j k (by omega) (by omega)
  set a : R := ∑ s ∈ Finset.range (N + 1), X s * Y s with ha
  set b : R := X (N + 1) * Y (N + 1) with hb
  set t : R := ∑ s ∈ Finset.range N, X s * Y (s + 1) with ht
  have haX : ∀ k, k ≤ N + 1 → a * X k = if k < N + 1 then X k else 0 :=
    fun k hk => sum_diag_mul hXY hXf (by omega) hk
  have hYa : ∀ k, k ≤ N + 1 → Y k * a = if k < N + 1 then Y k else 0 :=
    fun k hk => mul_sum_diag hXY hfY (by omega) hk
  have hbb : Y (N + 1) * X (N + 1) = f := by rw [hXY _ _ le_rfl le_rfl, ite_eq_left rfl]
  obtain ⟨hnil, hne⟩ := chain_spec hf hf0 hXY' fun j hj => hfY j (by omega)
  refine ⟨a, b, t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨N + 1, hnil⟩, hne⟩
  · change a * a = a
    conv_lhs => rw [ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    rw [← mul_assoc, haX s (by omega), ite_eq_left hs']
  · change b * b = b
    rw [hb, show X (N + 1) * Y (N + 1) * (X (N + 1) * Y (N + 1)) =
      X (N + 1) * (Y (N + 1) * X (N + 1)) * Y (N + 1) by noncomm_ring, hbb, hXf _ le_rfl]
  · rw [hb, ← mul_assoc, haX _ le_rfl, ite_eq_right (lt_irrefl _), zero_mul]
  · rw [hb, mul_assoc, hYa _ le_rfl, ite_eq_right (lt_irrefl _), mul_zero]
  · rw [ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [← mul_assoc, hdX]
  · rw [ha, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [mul_assoc, hYd]
  · rw [hb, ← mul_assoc, hdX]
  · rw [hb, mul_assoc, hYd]
  · intro h0
    apply hf0
    calc f = Y (N + 1) * X (N + 1) * (Y (N + 1) * X (N + 1)) := by rw [hbb, hf.eq]
      _ = Y (N + 1) * b * X (N + 1) := by rw [hb]; noncomm_ring
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  · rw [ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    rw [← mul_assoc, haX s (by omega), ite_eq_left (by omega)]
  · rw [ht, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    rw [mul_assoc, hYa (s + 1) (by omega), ite_eq_left (by omega)]

/-- **No type `II`/`III` part.**  In a regular, left self-injective, strongly π-regular ring every
nonzero idempotent `d` has a nonzero abelian idempotent below it.

Otherwise `exists_split` applies to every nonzero idempotent below `d`.  Recursing into the
`b`-part produces orthogonal `aₙ` carrying nilpotents `tₙ` with `tₙⁿ ≠ 0`, which
`false_of_orthogonal_nilpotents` forbids. -/
theorem exists_abelianIdem_le (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hspr : P_45 R) {d : R} (hd : IsIdempotentElem d) (hd0 : d ≠ 0) :
    ∃ f : R, IsIdempotentElem f ∧ f ≠ 0 ∧ f * d = f ∧ IsAbelianIdem f := by
  classical
  by_contra hcon
  push Not at hcon
  have hno : ∀ f : R, IsIdempotentElem f → f * d = f → IsAbelianIdem f → f = 0 :=
    fun f hf hfd hab => by_contra fun h => hcon f hf h hfd hab
  set Q : R → Prop := fun d' => IsIdempotentElem d' ∧ d' ≠ 0 ∧ d' * d = d' with hQ
  set P : ℕ → R → R × R × R → Prop := fun N d' abt =>
    IsIdempotentElem abt.1 ∧ IsIdempotentElem abt.2.1 ∧ abt.1 * abt.2.1 = 0 ∧
      abt.2.1 * abt.1 = 0 ∧ d' * abt.1 = abt.1 ∧ abt.1 * d' = abt.1 ∧ d' * abt.2.1 = abt.2.1 ∧
      abt.2.1 * d' = abt.2.1 ∧ abt.2.1 ≠ 0 ∧ abt.1 * abt.2.2 = abt.2.2 ∧
      abt.2.2 * abt.1 = abt.2.2 ∧ IsNilpotent abt.2.2 ∧ abt.2.2 ^ N ≠ 0 with hP
  have hex : ∀ N d', Q d' → ∃ abt, P N d' abt := by
    rintro N d' ⟨hd', hd'0, hd'd⟩
    obtain ⟨a, b, t, h⟩ := exists_split hreg hinj hd' hd'0
      (fun f hf hfd' hab => hno f hf (by rw [← hfd', mul_assoc, hd'd]) hab) N
    exact ⟨(a, b, t), h⟩
  set S : ℕ → R → R × R × R := fun N d' => if h : Q d' then (hex N d' h).choose else 0 with hS
  have hSspec : ∀ N d', Q d' → P N d' (S N d') := fun N d' h => by
    simp only [hS, dite_eq_left h]
    exact (hex N d' h).choose_spec
  set D : ℕ → R := fun n => Nat.rec d (fun k r => (S k r).2.1) n with hD
  have hDsucc : ∀ n, D (n + 1) = (S n (D n)).2.1 := fun n => rfl
  have hDQ : ∀ n, Q (D n) := by
    intro n
    induction n with
    | zero => exact ⟨hd, hd0, hd.eq⟩
    | succ n ih =>
      obtain ⟨-, hb, -, -, -, -, -, hbD, hb0, -⟩ := hSspec n (D n) ih
      refine ⟨by rw [hDsucc]; exact hb, by rw [hDsucc]; exact hb0, ?_⟩
      rw [hDsucc, ← hbD, mul_assoc, ih.2.2]
  have hspec : ∀ n, P n (D n) (S n (D n)) := fun n => hSspec n (D n) (hDQ n)
  -- `D m ≤ D (n + 1)` for `n < m`
  have hle : ∀ n m, n + 1 ≤ m → D (n + 1) * D m = D m ∧ D m * D (n + 1) = D m := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨(hDQ (n + 1)).1.eq, (hDQ (n + 1)).1.eq⟩
    | succ m hnm ih =>
      obtain ⟨-, -, -, -, -, -, hDb, hbD, -⟩ := hspec m
      rw [← hDsucc] at hDb hbD
      exact ⟨by rw [← hDb, ← mul_assoc, ih.1], by rw [← hbD, mul_assoc, ih.2]⟩
  set a : ℕ → R := fun n => (S n (D n)).1 with ha
  set t : ℕ → R := fun n => (S n (D n)).2.2 with ht
  have horth : ∀ i j, i < j → a i * a j = 0 ∧ a j * a i = 0 := by
    intro i j hij
    obtain ⟨-, -, hab, hba, -, -, -, -, -⟩ := hspec i
    obtain ⟨-, -, -, -, hDa, haD, -⟩ := hspec j
    obtain ⟨h1, h2⟩ := hle i j hij
    rw [← hDsucc] at hab hba
    refine ⟨?_, ?_⟩
    · change (S i (D i)).1 * (S j (D j)).1 = 0
      calc (S i (D i)).1 * (S j (D j)).1
          = (S i (D i)).1 * D (i + 1) * D j * (S j (D j)).1 := by
            rw [mul_assoc _ (D (i + 1)), h1, mul_assoc, hDa]
        _ = 0 := by rw [hab, zero_mul, zero_mul]
    · change (S j (D j)).1 * (S i (D i)).1 = 0
      calc (S j (D j)).1 * (S i (D i)).1
          = (S j (D j)).1 * (D j * (D (i + 1) * (S i (D i)).1)) := by
            rw [← mul_assoc (D j), h2, ← mul_assoc, haD]
        _ = 0 := by rw [hba, mul_zero, mul_zero]
  refine false_of_orthogonal_nilpotents (Module.Baer.of_injective hinj) hspr (h := a) (t := t)
    (fun i j hij => ?_) (fun n => (hspec n).2.2.2.2.2.2.2.2.2.1)
    (fun n => (hspec n).2.2.2.2.2.2.2.2.2.2.1) (fun n => (hspec n).2.2.2.2.2.2.2.2.2.2.2.1)
    (fun n => ⟨n, (hspec n).2.2.2.2.2.2.2.2.2.2.2.2⟩)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact (horth i j h).1
  · exact (horth j i h).2

end TypeI

/-! ### Generalized comparability for an orthogonal pair -/

section Comparability

/-- **Generalized comparability, orthogonal case** (Goodearl `VNRR` 9.14 in elementwise form).
For orthogonal idempotents `e`, `f` of a regular left self-injective ring there are `p ≤ e`,
`q ≤ f` with `R p ≅ R q` (via `a ∈ p R q`, `b ∈ q R p`) and a central idempotent `z` with
`z (e - p) = e - p` and `z (f - q) = 0`.

A maximal matching between `R e` and `R f` closes up to `R e₁ ≅ R f₁` (`CSHalving`).  The
leftovers satisfy `(e - p) R (f - q) = 0`: a nonzero `x ∈ (e - p) R (f - q)` would add the pair
`(x y, x)` to the matching.  Semiprimeness turns this into `(f - q) R (e - p) = 0`, and the central
cover `z` of `e - p` then kills `f - q`. -/
theorem gc_step (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R) {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hfe : f * e = 0) :
    ∃ z p q a b : R, IsIdempotentElem z ∧ z ∈ Set.center R ∧ IsIdempotentElem p ∧
      IsIdempotentElem q ∧ e * p = p ∧ p * e = p ∧ f * q = q ∧ q * f = q ∧ p * a = a ∧
      a * q = a ∧ q * b = b ∧ b * p = b ∧ a * b = p ∧ b * a = q ∧ z * (e - p) = e - p ∧
      z * (f - q) = 0 := by
  have hcs := isCSRing_of_injective hinj
  have hns := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  have hsemi := isSemiprime_of_isVonNeumannRegular hreg
  obtain ⟨G, hGmax⟩ := exists_maximal_good (Ideal.span {e} : Ideal R) (Ideal.span {f})
  have hG := hGmax.1
  obtain ⟨e₁, f₁, he₁, hf₁, h12, h21, he₁e, hf₁f, hess1, hess2⟩ :=
    exists_closure_pair hreg hcs hns he hf hG
  obtain ⟨a₀, b₀, ha0l, ha0r, hb0l, hb0r, hab0, hba0⟩ :=
    exists_partial_isometry_of_matching hreg hcs hns hG he₁ hf₁ h12 h21 hess1 hess2
  set p := e * e₁ with hp
  set q := f * f₁ with hq
  have ha0f : a₀ * f = a₀ := by rw [← ha0r, mul_assoc, hf₁f]
  have hb0e : b₀ * e = b₀ := by rw [← hb0r, mul_assoc, he₁e]
  have hpi : IsIdempotentElem p := by
    change e * e₁ * (e * e₁) = e * e₁
    rw [mul_assoc, ← mul_assoc e₁, he₁e, he₁.eq]
  have hqi : IsIdempotentElem q := by
    change f * f₁ * (f * f₁) = f * f₁
    rw [mul_assoc, ← mul_assoc f₁, hf₁f, hf₁.eq]
  have hep : e * p = p := by rw [hp, ← mul_assoc, he.eq]
  have hpe : p * e = p := by rw [hp, mul_assoc, he₁e]
  have hfq : f * q = q := by rw [hq, ← mul_assoc, hf.eq]
  have hqf : q * f = q := by rw [hq, mul_assoc, hf₁f]
  -- the leftovers
  set r := e - p with hr
  set s := f - q with hs
  have hri : IsIdempotentElem r := by
    change (e - p) * (e - p) = e - p
    rw [sub_mul, mul_sub, mul_sub, he.eq, hep, hpe, hpi.eq]; abel
  have hsi : IsIdempotentElem s := by
    change (f - q) * (f - q) = f - q
    rw [sub_mul, mul_sub, mul_sub, hf.eq, hfq, hqf, hqi.eq]; abel
  have hre : r * e = r := by rw [hr, sub_mul, he.eq, hpe]
  have hsf : s * f = s := by rw [hs, sub_mul, hf.eq, hqf]
  have hrp : r * p = 0 := by rw [hr, sub_mul, hep, hpi.eq, sub_self]
  have hsq : s * q = 0 := by rw [hs, sub_mul, hfq, hqi.eq, sub_self]
  -- projections of `G` sit in `R p` and `R q`
  have hG1 : ∀ g ∈ G, g.1 * p = g.1 := by
    intro g hg
    have h1 : g.1 * e₁ = g.1 := (TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mp (hess1.le (mem_proj1.mpr ⟨g, hg, rfl⟩))
    have h2 : g.1 * e = g.1 := by rw [← h1, mul_assoc, he₁e]
    rw [hp, ← mul_assoc, h2, h1]
  have hG2 : ∀ g ∈ G, g.2 * q = g.2 := by
    intro g hg
    have h1 : g.2 * f₁ = g.2 := (TauCeti.mem_span_singleton_iff_mul_eq_self hf₁).mp (hess2.le (mem_proj2.mpr ⟨g, hg, rfl⟩))
    have h2 : g.2 * f = g.2 := by rw [← h1, mul_assoc, hf₁f]
    rw [hq, ← mul_assoc, h2, h1]
  have hdisj1 : ∀ u : R, u * p = u → u * r = u → u = 0 := fun u h1 h2 => by
    have : u = u * r * p := by rw [h2, h1]
    rw [this, mul_assoc, hrp, mul_zero]
  have hdisj2 : ∀ u : R, u * q = u → u * s = u → u = 0 := fun u h1 h2 => by
    have : u = u * s * q := by rw [h2, h1]
    rw [this, mul_assoc, hsq, mul_zero]
  -- `(e - p) R (f - q) = 0`, by maximality of the matching
  have hrs : ∀ x : R, r * x * s = 0 := by
    intro x
    by_contra hx0
    set x₀ := r * x * s with hx₀
    have hrx : r * x₀ = x₀ := by rw [hx₀, ← mul_assoc, ← mul_assoc, hri.eq]
    have hxs : x₀ * s = x₀ := by rw [hx₀, mul_assoc, hsi.eq]
    obtain ⟨y, hy⟩ := hreg x₀
    set c₀ := x₀ * (s * y * r) with hc₀
    have hc0x : c₀ * x₀ = x₀ := by
      rw [hc₀, show x₀ * (s * y * r) * x₀ = (x₀ * s) * y * (r * x₀) by noncomm_ring, hxs, hrx,
        ← hy]
    have hc0r : c₀ * r = c₀ := by simp only [hc₀, mul_assoc, hri.eq]
    have hc0e : c₀ * e = c₀ := by rw [← hc0r, mul_assoc, hre]
    have hx0f : x₀ * f = x₀ := by rw [← hxs, mul_assoc, hsf]
    set G' := G ⊔ Submodule.span R {((c₀, x₀) : R × R)} with hG'
    have hmem : ∀ z ∈ G', ∃ g ∈ G, ∃ t : R, z = g + t • ((c₀, x₀) : R × R) := by
      intro z hz
      obtain ⟨g, hg, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact ⟨g, hg, t, rfl⟩
    have hgood : Good (Ideal.span {e} : Ideal R) (Ideal.span {f}) G' := by
      refine ⟨fun z hz hz1 => ?_, fun z hz hz2 => ?_, fun z hz z' hz' hzz => ?_,
        fun z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨g, hg, t, rfl⟩ := hmem z hz
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hz1
        have hg1 : g.1 = -(t * c₀) := eq_neg_of_add_eq_zero_left hz1
        have h0 : g.1 = 0 := hdisj1 _ (hG1 g hg) (by rw [hg1, neg_mul, mul_assoc, hc0r])
        have ht : t * c₀ = 0 := by rw [h0, zero_eq_neg] at hg1; exact hg1
        have ht' : t * x₀ = 0 := by rw [← hc0x, ← mul_assoc, ht, zero_mul]
        rw [hG.inj1 g hg h0, zero_add]
        ext <;> simp [ht, ht']
      · obtain ⟨g, hg, t, rfl⟩ := hmem z hz
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hz2
        have hg2 : g.2 = -(t * x₀) := eq_neg_of_add_eq_zero_left hz2
        have h0 : g.2 = 0 := hdisj2 _ (hG2 g hg) (by rw [hg2, neg_mul, mul_assoc, hxs])
        have ht' : t * x₀ = 0 := by rw [h0, zero_eq_neg] at hg2; exact hg2
        have ht : t * c₀ = 0 := by rw [hc₀, ← mul_assoc, ht', zero_mul]
        rw [hG.inj2 g hg h0, zero_add]
        ext <;> simp [ht, ht']
      · obtain ⟨g, hg, t, rfl⟩ := hmem z hz
        obtain ⟨g', hg', t', rfl⟩ := hmem z' hz'
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd] at hzz ⊢
        have h1 : (g.1 + t * c₀) * e = g.1 + t * c₀ := by
          rw [add_mul, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hG.mem1 g hg), mul_assoc, hc0e]
        have h2 : (g'.2 + t' * x₀) * f = g'.2 + t' * x₀ := by
          rw [add_mul, (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp (hG.mem2 g' hg'), mul_assoc, hx0f]
        rw [← h1, hzz, ← h2, mul_assoc, hfe, mul_zero]
      · obtain ⟨g, hg, t, rfl⟩ := hmem z hz
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        refine (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr ?_
        rw [add_mul, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hG.mem1 g hg), mul_assoc, hc0e]
      · obtain ⟨g, hg, t, rfl⟩ := hmem z hz
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        refine (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mpr ?_
        rw [add_mul, (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp (hG.mem2 g hg), mul_assoc, hx0f]
    have hle : G' ≤ G := hGmax.2 hgood le_sup_left
    have hin : ((c₀, x₀) : R × R) ∈ G :=
      hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have hc0 : c₀ = 0 := hdisj1 c₀ (hG1 _ hin) hc0r
    exact hx0 (by rw [← hc0x, hc0, zero_mul])
  -- hence `(f - q) R (e - p) = 0`
  have hsr : ∀ x : R, s * x * r = 0 := by
    intro x
    refine hsemi _ fun t => ?_
    rw [show s * x * r * t * (s * x * r) = s * x * (r * t * s) * x * r by noncomm_ring, hrs,
      mul_zero, zero_mul, zero_mul]
  obtain ⟨z, hz, hzc, hzr, -, hzf⟩ := exists_centralCover hsemi hns hcs r
  have hzcomm := Semigroup.mem_center_iff.mp hzc
  have hsz : s * z = 0 := by
    refine hzf _ (by rw [mul_assoc, hz.eq]) fun c d => ?_
    rw [mul_assoc, ← hzcomm, ← mul_assoc, ← mul_assoc, ← mul_assoc, hsr, zero_mul, zero_mul]
  refine ⟨z, p, q, e * a₀, f * b₀, hz, hzc, hpi, hqi, hep, hpe, hfq, hqf, ?_, ?_, ?_, ?_, ?_, ?_,
    hzr, ?_⟩
  · rw [hp, mul_assoc, ← mul_assoc e₁, he₁e, ha0l]
  · rw [hq, mul_assoc, ← mul_assoc a₀, ha0f, ha0r]
  · rw [hq, mul_assoc, ← mul_assoc f₁, hf₁f, hb0l]
  · rw [hp, mul_assoc, ← mul_assoc b₀, hb0e, hb0r]
  · rw [mul_assoc, ← mul_assoc a₀, ha0f, hab0]
  · rw [mul_assoc, ← mul_assoc b₀, hb0e, hba0]
  · rw [← hzcomm (f - q)]; exact hsz

/-! ### Density of central idempotents in `R m R`, with counts -/

/-- **Count data** for an idempotent `m` at a central idempotent `v`: `v` is a sum of `L + 2`
terms `αⱼ m βⱼ`, and `R v` contains `L + 1` copies of `R m v`, recorded as matrix units
`y j x k = δⱼₖ m v`. -/
def CountData (m v : R) (L : ℕ) : Prop :=
  (∃ α β : ℕ → R, ∑ j ∈ Finset.range (L + 2), α j * m * β j = v) ∧
    ∃ x y : ℕ → R, (∀ j k, j ≤ L → k ≤ L → y j * x k = if j = k then m * v else 0) ∧
      (∀ j, j ≤ L → m * v * y j = y j) ∧ (∀ j, j ≤ L → v * x j = x j) ∧
      (∀ j, j ≤ L → y j * v = y j)

/-- The output of `gc_step`, as a predicate. -/
def GCSpec (e f z p q a b : R) : Prop :=
  IsIdempotentElem z ∧ z ∈ Set.center R ∧ IsIdempotentElem p ∧ IsIdempotentElem q ∧ e * p = p ∧
    p * e = p ∧ f * q = q ∧ q * f = q ∧ p * a = a ∧ a * q = a ∧ q * b = b ∧ b * p = b ∧
    a * b = p ∧ b * a = q ∧ z * (e - p) = e - p ∧ z * (f - q) = 0

/-- **Density with counts.**  In a regular, left self-injective, Dedekind-finite ring, let `m` be
an idempotent and `w` a central idempotent with `m w ≠ 0`.  Then some nonzero central idempotent
`v ≤ w` carries count data for `m`.

Put `f = m w`.  Starting from `S₀ = f`, compare `w - Sₙ` with `f` (`gc_step`).  While the central
idempotent `z` produced by `gc_step` covers `w`, it yields a copy `pₙ ≤ w - Sₙ` of `R f`; set
`Sₙ₊₁ = Sₙ + pₙ`.  The first time it does not, `v = (1 - z) w` works.  If that never happens,
`f, p₀, p₁, …` is an infinite orthogonal family of copies of `R f`, contradicting Dedekind
finiteness. -/
theorem exists_countData (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    [IsDedekindFiniteMonoid R] {m w : R} (hm : IsIdempotentElem m) (hw : IsIdempotentElem w)
    (hwc : w ∈ Set.center R) (hmw : m * w ≠ 0) :
    ∃ v : R, IsIdempotentElem v ∧ v ∈ Set.center R ∧ v ≠ 0 ∧ v * w = v ∧
      ∃ L, CountData m v L := by
  classical
  by_contra H
  push Not at H
  have hwcomm := Semigroup.mem_center_iff.mp hwc
  set f := m * w with hfdef
  have hfi : IsIdempotentElem f := by
    change m * w * (m * w) = m * w
    rw [mul_assoc, ← mul_assoc w, ← hwcomm m, mul_assoc, hw.eq, ← mul_assoc, hm.eq]
  have hwf : w * f = f := by rw [hfdef, ← hwcomm, mul_assoc, hw.eq]
  have hfw : f * w = f := by rw [hfdef, mul_assoc, hw.eq]
  -- the step
  have hex : ∀ S : R, IsIdempotentElem (w - S) → f * (w - S) = 0 →
      ∃ o : R × R × R × R × R, GCSpec (w - S) f o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2 := by
    intro S he hfe
    obtain ⟨z, p, q, a, b, h⟩ := gc_step hreg hinj he hfi hfe
    exact ⟨(z, p, q, a, b), h⟩
  set pick : R → R × R × R × R × R := fun S =>
    if h : IsIdempotentElem (w - S) ∧ f * (w - S) = 0 then (hex S h.1 h.2).choose else 0
    with hpick
  have hpickspec : ∀ S, IsIdempotentElem (w - S) → f * (w - S) = 0 →
      GCSpec (w - S) f (pick S).1 (pick S).2.1 (pick S).2.2.1 (pick S).2.2.2.1
        (pick S).2.2.2.2 := fun S h1 h2 => by
    simp only [hpick, dite_eq_left (show IsIdempotentElem (w - S) ∧ f * (w - S) = 0 from ⟨h1, h2⟩)]
    exact (hex S h1 h2).choose_spec
  set S : ℕ → R := fun n => Nat.rec f (fun _ T => T + (pick T).2.1) n with hSdef
  have hSsucc : ∀ n, S (n + 1) = S n + (pick (S n)).2.1 := fun n => rfl
  set z : ℕ → R := fun n => (pick (S n)).1 with hz
  set p : ℕ → R := fun n => (pick (S n)).2.1 with hp
  set q : ℕ → R := fun n => (pick (S n)).2.2.1 with hq
  set a : ℕ → R := fun n => (pick (S n)).2.2.2.1 with ha
  set b : ℕ → R := fun n => (pick (S n)).2.2.2.2 with hb
  -- the invariant
  have hInv : ∀ n, IsIdempotentElem (S n) ∧ f * S n = f ∧ S n * f = f ∧ S n * w = S n := by
    intro n
    induction n with
    | zero => exact ⟨hfi, hfi.eq, hfi.eq, hfw⟩
    | succ n ih =>
      obtain ⟨hSi, hfS, hSf, hSw⟩ := ih
      have hwS : w * S n = S n := by rw [← hwcomm, hSw]
      have he : IsIdempotentElem (w - S n) := by
        change (w - S n) * (w - S n) = w - S n
        rw [sub_mul, mul_sub, mul_sub, hw.eq, hwS, hSw, hSi.eq]; abel
      have hfe : f * (w - S n) = 0 := by rw [mul_sub, hfw, hfS, sub_self]
      have hef : (w - S n) * f = 0 := by rw [sub_mul, hwf, hSf, sub_self]
      obtain ⟨-, -, hpi, -, hep, hpe, -⟩ := hpickspec (S n) he hfe
      have hSp : S n * (pick (S n)).2.1 = 0 := by
        rw [← hep, ← mul_assoc, mul_sub, hSw, hSi.eq, sub_self, zero_mul]
      have hpS : (pick (S n)).2.1 * S n = 0 := by
        rw [← hpe, mul_assoc, sub_mul, hwS, hSi.eq, sub_self, mul_zero]
      rw [hSsucc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (S n + _) * (S n + _) = S n + _
        rw [add_mul, mul_add, mul_add, hSi.eq, hSp, hpS, hpi.eq, add_zero, zero_add]
      · rw [mul_add, hfS, ← hep, ← mul_assoc, hfe, zero_mul, add_zero]
      · rw [add_mul, hSf, ← hpe, mul_assoc, hef, mul_zero, add_zero]
      · have hPw : (pick (S n)).2.1 * w = (pick (S n)).2.1 := by
          conv_lhs => rw [← hpe]
          rw [mul_assoc, sub_mul, hw.eq, hSw, hpe]
        rw [add_mul, hSw, hPw]
  have hwS : ∀ n, w * S n = S n := fun n => by rw [← hwcomm, (hInv n).2.2.2]
  have hspec : ∀ n, GCSpec (w - S n) f (z n) (p n) (q n) (a n) (b n) := by
    intro n
    obtain ⟨hSi, hfS, hSf, hSw⟩ := hInv n
    refine hpickspec (S n) ?_ (by rw [mul_sub, hfw, hfS, sub_self])
    change (w - S n) * (w - S n) = w - S n
    rw [sub_mul, mul_sub, mul_sub, hw.eq, hwS n, hSw, hSi.eq]; abel
  have hSp : ∀ n, S n * p n = 0 := fun n => by
    obtain ⟨-, -, -, -, hep, -⟩ := hspec n
    rw [← hep, ← mul_assoc, mul_sub, (hInv n).2.2.2, (hInv n).1.eq, sub_self, zero_mul]
  have hpS : ∀ n, p n * S n = 0 := fun n => by
    obtain ⟨-, -, -, -, -, hpe, -⟩ := hspec n
    rw [← hpe, mul_assoc, sub_mul, hwS n, (hInv n).1.eq, sub_self, mul_zero]
  have hSsucc' : ∀ n, S (n + 1) = S n + p n := hSsucc
  have hmono : ∀ k n, k ≤ n → S n * S k = S k ∧ S k * S n = S k := by
    intro k n hkn
    induction n, hkn using Nat.le_induction with
    | base => exact ⟨(hInv k).1.eq, (hInv k).1.eq⟩
    | succ n hkn ih =>
      rw [hSsucc']
      refine ⟨?_, ?_⟩
      · rw [add_mul, ih.1, ← ih.1, ← mul_assoc, hpS, zero_mul, add_zero]
      · rw [mul_add, ih.2, ← ih.2, mul_assoc, hSp, mul_zero, add_zero]
  have hpk : ∀ k n, k < n → S n * p k = p k ∧ p k * S n = p k := by
    intro k n hkn
    obtain ⟨h1, h2⟩ := hmono (k + 1) n hkn
    have hpi := (hspec k).2.2.1
    have e1 : S (k + 1) * p k = p k := by rw [hSsucc', add_mul, hSp, hpi.eq, zero_add]
    have e2 : p k * S (k + 1) = p k := by rw [hSsucc', mul_add, hpS, hpi.eq, zero_add]
    exact ⟨by rw [← e1, ← mul_assoc, h1], by rw [← e2, mul_assoc, h2]⟩
  have horth : ∀ k n, k < n → p n * p k = 0 ∧ p k * p n = 0 := by
    intro k n hkn
    obtain ⟨h1, h2⟩ := hpk k n hkn
    exact ⟨by rw [← h1, ← mul_assoc, hpS, zero_mul], by rw [← h2, mul_assoc, hSp, mul_zero]⟩
  have hfp : ∀ k, f * p k = 0 := fun k => by rw [← (hInv k).2.1, mul_assoc, hSp, mul_zero]
  have hpf : ∀ k, p k * f = 0 := fun k => by rw [← (hInv k).2.2.1, ← mul_assoc, hpS, zero_mul]
  have haf : ∀ k, a k * f = a k := fun k => by
    obtain ⟨-, -, -, -, -, -, -, hqf, -, haq, -⟩ := hspec k
    rw [← haq, mul_assoc, hqf]
  have hfa : ∀ k, f * a k = 0 := fun k => by
    obtain ⟨-, -, -, -, -, -, -, -, hpa, -⟩ := hspec k
    rw [← hpa, ← mul_assoc, hfp, zero_mul]
  have hbf : ∀ k, b k * f = 0 := fun k => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hbp, -⟩ := hspec k
    rw [← hbp, mul_assoc, hpf, mul_zero]
  have hba' : ∀ j k, j ≠ k → b j * a k = 0 := fun j k hjk => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hbp, -⟩ := hspec j
    obtain ⟨-, -, -, -, -, -, -, -, hpa, -⟩ := hspec k
    rw [← hbp, ← hpa, mul_assoc, ← mul_assoc (p j)]
    rcases Nat.lt_or_gt_of_ne hjk with h | h
    · rw [(horth j k h).2, zero_mul, mul_zero]
    · rw [(horth k j h).1, zero_mul, mul_zero]
  have hSsum : ∀ n, S n = f + ∑ k ∈ Finset.range n, p k := by
    intro n
    induction n with
    | zero => simp [hSdef]
    | succ n ih => rw [hSsucc', ih, Finset.sum_range_succ, add_assoc]
  -- in the "copy" case, `q = f`
  have hqf_of : ∀ n, z n * w = w → q n = f := by
    intro n hzw
    obtain ⟨-, hzc, -, -, -, -, hfq, hqf, -, -, -, -, -, -, -, hzfq⟩ := hspec n
    have hzcomm := Semigroup.mem_center_iff.mp hzc
    have hwq : w * q n = q n := by rw [← hqf, ← mul_assoc, ← hwcomm, mul_assoc, hwf, hqf]
    have : f - q n = 0 := by
      calc f - q n = w * (f - q n) := by rw [mul_sub, hwf, hwq]
        _ = z n * w * (f - q n) := by rw [hzw]
        _ = w * (z n * (f - q n)) := by rw [← hzcomm w, mul_assoc]
        _ = 0 := by rw [hzfq, mul_zero]
    exact (sub_eq_zero.mp this).symm
  -- every step is a "copy" step
  have hall : ∀ n, z n * w = w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    by_contra hne
    obtain ⟨hzi, hzc, -, -, -, -, -, -, -, -, -, -, hab, -, hzep, -⟩ := hspec n
    have hzcomm := Semigroup.mem_center_iff.mp hzc
    have hqk : ∀ k, k < n → q k = f := fun k hk => hqf_of k (ih k hk)
    set v := (1 - z n) * w with hv
    have hone : ∀ g, g * (1 - z n) = (1 - z n) * g :=
      Semigroup.mem_center_iff.mp (one_sub_mem_center hzc)
    have hvc' : ∀ g, g * v = v * g := fun g => by
      rw [hv, ← mul_assoc, hone g, mul_assoc, hwcomm g, ← mul_assoc]
    have hvi : IsIdempotentElem v := by
      change (1 - z n) * w * ((1 - z n) * w) = (1 - z n) * w
      rw [mul_assoc, ← mul_assoc w, ← hwcomm, mul_assoc, hw.eq, ← mul_assoc, hzi.one_sub.eq]
    have hv0 : v ≠ 0 := fun h0 => hne (by
      rw [hv, sub_mul, one_mul, sub_eq_zero] at h0; exact h0.symm)
    have hvw : v * w = v := by rw [hv, mul_assoc, hw.eq]
    have hmv : m * v = v * f := by
      calc m * v = (1 - z n) * (m * w) := by rw [hv, ← mul_assoc, hone m, mul_assoc]
        _ = (1 - z n) * (w * m * w) := by rw [← hwcomm m, mul_assoc m w w, hw.eq]
        _ = v * f := by rw [hv, hfdef]; noncomm_ring
    have hvv : ∀ X Y, v * X * (v * Y) = v * (X * Y) := fun X Y => by
      calc v * X * (v * Y) = v * (X * v) * Y := by noncomm_ring
        _ = v * (v * X) * Y := by rw [hvc']
        _ = v * (X * Y) := by rw [← mul_assoc, hvi.eq, mul_assoc]
    have hfb : ∀ k, k < n → f * b k = b k := fun k hk => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hqb, -⟩ := hspec k
      rw [← hqk k hk]; exact hqb
    have hbak : ∀ k, k < n → b k * a k = f := fun k hk => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hba, -⟩ := hspec k
      rw [hba, hqk k hk]
    refine H v hvi (Semigroup.mem_center_iff.mpr hvc') hv0 hvw n ⟨?_, ?_⟩
    · refine ⟨fun j => if j = 0 then 1 - z n else (1 - z n) * a (j - 1),
        fun j => if j = 0 then w else w * b (j - 1), ?_⟩
      rw [Finset.sum_range_succ']
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hterm : ∀ k, (1 - z n) * a k * m * (w * b k) = (1 - z n) * p k := by
        intro k
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, habk, -⟩ := hspec k
        rw [show (1 - z n) * a k * m * (w * b k) = (1 - z n) * (a k * (m * w) * b k) by
          noncomm_ring, ← hfdef, haf, habk]
      rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum, Finset.sum_range_succ]
      have h0 : (1 - z n) * (w - S n - p n) = 0 := by rw [sub_mul, one_mul, hzep, sub_self]
      calc (1 - z n) * (∑ x ∈ Finset.range n, p x + p n) + (1 - z n) * m * w
          = (1 - z n) * (S n + p n) := by rw [hSsum n, mul_assoc (1 - z n) m w, ← hfdef]; noncomm_ring
        _ = v := by
          rw [hv, ← sub_eq_zero, ← mul_sub, show S n + p n - w = -(w - S n - p n) by abel, mul_neg,
            h0, neg_zero]
    · refine ⟨fun j => if j = 0 then v * f else v * a (j - 1),
        fun j => if j = 0 then v * f else v * b (j - 1), ?_, ?_, ?_, ?_⟩
      · intro j k hj hk
        rcases j with _ | j <;> rcases k with _ | k <;>
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hvv]
        · rw [hfi.eq, hmv]
        · rw [hfa, mul_zero, ite_eq_right (by omega)]
        · rw [hbf, mul_zero]
        · by_cases hjk : j = k
          · subst hjk
            rw [hbak j (by omega), ite_eq_left rfl, hmv]
          · rw [hba' j k hjk, mul_zero, ite_eq_right (by omega)]
      · intro j hj
        rw [hmv]
        rcases j with _ | j <;> simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hvv]
        · rw [hfi.eq]
        · rw [hfb j (by omega)]
      · intro j hj
        rcases j with _ | j <;> simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] <;>
          rw [← mul_assoc, hvi.eq]
      · intro j hj
        rcases j with _ | j <;> simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] <;>
          rw [mul_assoc, hvc', ← mul_assoc, hvi.eq]
  -- an infinite orthogonal family of copies of `R f`
  have hq : ∀ k, q k = f := fun k => hqf_of k (hall k)
  set h : ℕ → R := fun i => Nat.casesOn i f p with hh
  have hcs := isCSRing_of_injective hinj
  have hns := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  refine not_isDedekindFiniteMonoid_of_orthogonal_iso_family hcs hns
    (Module.Baer.of_injective hinj) (h := h) (e := f) hmw (fun i j hij => ?_) (fun i => ?_)
    inferInstance
  · rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · exact hfp j
    · exact hpf i
    · rcases Nat.lt_or_gt_of_ne (show i ≠ j by omega) with h | h
      · exact (horth i j h).2
      · exact (horth j i h).1
  · rcases i with _ | i
    · exact ⟨f, f, hfi.eq, hfi.eq, hfi.eq, hfi.eq, hfi.eq, hfi.eq⟩
    · obtain ⟨-, -, -, -, -, -, -, -, hpa, haq, hqb, hbp, hab, hba, -⟩ := hspec i
      rw [hq i] at haq hqb hba
      exact ⟨b i, a i, hqb, hbp, hpa, haq, hba, hab⟩

/-- For a central idempotent `v`: `(v X) m (v Y) = v (X m Y)`. -/
theorem central_mul_triple {v : R} (hv : IsIdempotentElem v) (hvc : ∀ g, g * v = v * g)
    (X m Y : R) : v * X * m * (v * Y) = v * (X * m * Y) := by
  calc v * X * m * (v * Y) = v * X * (m * v) * Y := by noncomm_ring
    _ = v * X * (v * m) * Y := by rw [hvc m]
    _ = v * (X * v) * m * Y := by noncomm_ring
    _ = v * (v * X) * m * Y := by rw [hvc X]
    _ = v * (X * m * Y) := by rw [← mul_assoc v v, hv.eq]; noncomm_ring

/-! ### The uniform bound -/

/-- **A faithful idempotent is full.**  In a regular, left self-injective, strongly π-regular
ring, an idempotent `m` with `r R m = 0 ⟹ r = 0` satisfies `1 ∈ R m R`.

Take a maximal orthogonal family `F` of nonzero central idempotents carrying count data
(`exists_countData`); it has zero annihilator.  If the counts `L_v` were unbounded on `F`, the
matrix units would give nilpotents of unbounded index in the orthogonal blocks `R v`, which
`false_of_orthogonal_nilpotents` forbids.  So every `v ∈ F` is a sum of at most `K + 2` terms
`αⱼ m βⱼ`; gluing the coefficients over `F` writes `1` as such a sum. -/
theorem exists_sum_eq_one_of_faithful (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) (hspr : P_45 R) {m : R} (hm : IsIdempotentElem m)
    (hfaith : ∀ r : R, (∀ s : R, r * s * m = 0) → r = 0) :
    ∃ (K : ℕ) (α β : ℕ → R), ∑ j ∈ Finset.range K, α j * m * β j = 1 := by
  classical
  have := isDedekindFiniteMonoid hspr
  have hns := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  have hcs := isCSRing_of_injective hinj
  have hsemi := isSemiprime_of_isVonNeumannRegular hreg
  have hbaer := Module.Baer.of_injective hinj
  -- `m v ≠ 0` for a nonzero central `v`
  have hmv0 : ∀ v : R, v ∈ Set.center R → v ≠ 0 → m * v ≠ 0 := fun v hvc hv0 h0 => hv0 (hfaith v
    fun s => by
      rw [← Semigroup.mem_center_iff.mp hvc s, mul_assoc, ← Semigroup.mem_center_iff.mp hvc m, h0,
        mul_zero])
  set Good : R → Prop := fun v => IsIdempotentElem v ∧ v ∈ Set.center R ∧ v ≠ 0 ∧
    ∃ L, CountData m v L with hGood
  set S : Set (Set R) := {F | (∀ v ∈ F, Good v) ∧
    ∀ v ∈ F, ∀ v' ∈ F, v ≠ v' → v * v' = 0} with hSdef
  obtain ⟨F, hFmax⟩ := zorn_subset S (by
    intro ch hch hchain
    refine ⟨⋃₀ ch, ⟨fun e he => ?_, fun e he e' he' hne => ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨t, ht, het⟩ := Set.mem_sUnion.mp he
      exact (hch ht).1 e het
    · obtain ⟨t, ht, het⟩ := Set.mem_sUnion.mp he
      obtain ⟨t', ht', het'⟩ := Set.mem_sUnion.mp he'
      rcases hchain.total ht ht' with h | h
      · exact (hch ht').2 e (h het) e' het' hne
      · exact (hch ht).2 e het e' (h het') hne)
  obtain ⟨hF1, hF2⟩ := hFmax.1
  have hFc : ∀ v ∈ F, ∀ g : R, g * v = v * g := fun v hv =>
    Semigroup.mem_center_iff.mp (hF1 v hv).2.1
  obtain ⟨h, hh, hhc, hmem⟩ := exists_central_isIdempotentElem_leftAnnihilator hsemi hns hcs
    (X := F) (by
      intro r hr s v hv
      rw [mul_assoc, hFc v hv s, ← mul_assoc, hr v hv, zero_mul])
  have hhF : ∀ u ∈ F, h * u = 0 := fun u hu => ((hmem h).mpr hh.eq) u hu
  have hh0 : h = 0 := by
    by_contra hh0
    obtain ⟨v, hv, hvc, hv0, hvh, L, hL⟩ := exists_countData hreg hinj hm hh hhc (hmv0 h hhc hh0)
    have hvF : v ∉ F := fun hvF => hv0 (by
      rw [← hvh, Semigroup.mem_center_iff.mp hhc v, hhF v hvF])
    have hins : insert v F ∈ S := by
      refine ⟨fun e he => ?_, fun e he e' he' hne => ?_⟩
      · rcases Set.mem_insert_iff.mp he with rfl | he
        · exact ⟨hv, hvc, hv0, L, hL⟩
        · exact hF1 e he
      · have key : ∀ u ∈ F, v * u = 0 := fun u hu => by
          rw [← hvh, mul_assoc, hhF u hu, mul_zero]
        rcases Set.mem_insert_iff.mp he with rfl | he1 <;>
          rcases Set.mem_insert_iff.mp he' with rfl | he2
        · exact absurd rfl hne
        · exact key e' he2
        · rw [← hFc e he1 e']; exact key e he1
        · exact hF2 e he1 e' he2 hne
    exact hvF (hFmax.2 hins (Set.subset_insert v F) (Set.mem_insert v F))
  have hl : ∀ r : R, (∀ u ∈ F, r * u = 0) → r = 0 := fun r hr => by
    rw [← (hmem r).mp hr, hh0, mul_zero]
  -- the data on `F`
  have hdata : ∀ v : F, ∃ L, CountData m v.val L := fun v => (hF1 v.val v.property).2.2.2
  choose L hL using hdata
  choose hαβ hxy using hL
  choose α β hαβ using hαβ
  choose x y hxy hfy hvx hyv using hxy
  have horthF : ∀ v v' : F, v ≠ v' → v.val * v'.val = 0 :=
    fun v v' hne => hF2 v.val v.property v'.val v'.property (fun h => hne (Subtype.ext h))
  -- the counts are bounded
  obtain ⟨K, hK⟩ : ∃ K, ∀ v : F, L v ≤ K := by
    by_contra hunb
    push Not at hunb
    set t : F → R := fun v => ∑ s ∈ Finset.range (L v), x v s * y v (s + 1) with ht
    have hmvi : ∀ v : F, IsIdempotentElem (m * v.val) := fun v => by
      change m * v.val * (m * v.val) = m * v.val
      rw [mul_assoc, ← mul_assoc v.val, ← hFc v.val v.property m, mul_assoc, (hF1 v.val v.property).1.eq,
        ← mul_assoc, hm.eq]
    have hspec := fun v : F => chain_spec (hmvi v) (hmv0 v.val (hF1 v.val v.property).2.1 (hF1 v.val v.property).2.2.1)
      (hxy v) (hfy v)
    refine false_of_orthogonal_nilpotents hbaer hspr (h := fun v : F => v.val) (t := t) horthF
      (fun v => ?_) (fun v => ?_) (fun v => ⟨L v + 1, (hspec v).1⟩) (fun n => ?_)
    · rw [ht, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← mul_assoc, hvx v s (by have := Finset.mem_range.mp hs; omega)]
    · rw [ht, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [mul_assoc, hyv v (s + 1) (by have := Finset.mem_range.mp hs; omega)]
    · obtain ⟨v, hv⟩ := hunb n
      exact ⟨v, RankNilpotentSum.pow_ne_zero_of_le (hspec v).2 hv.le⟩
  -- glue the coefficients
  set α' : F → ℕ → R := fun v j => if j < L v + 2 then α v j else 0 with hα'
  have hglue : ∀ c : F → R, ∃ A : R, ∀ v : F, v.val * A = v.val * c v := fun c =>
    exists_mul_eq_of_orthogonal' hbaer horthF (c := fun v => v.val * c v)
      fun v => by rw [← mul_assoc, (hF1 v.val v.property).1.eq]
  choose A hA using fun j => hglue fun v => α' v j
  choose B hB using fun j => hglue fun v => β v j
  refine ⟨K + 2, A, B, ?_⟩
  symm
  refine sub_eq_zero.mp (hl _ fun u hu => ?_)
  set v : F := ⟨u, hu⟩
  change (1 - ∑ j ∈ Finset.range (K + 2), A j * m * B j) * v.val = 0
  have hvc := hFc v.val v.property
  have hterm : ∀ j, (A j * m * B j) * v.val = v.val * (α' v j * m * β v j) := fun j => by
    rw [hvc, ← central_mul_triple (hF1 v.val v.property).1 hvc, hA, hB,
      central_mul_triple (hF1 v.val v.property).1 hvc]
  have hpad : ∑ j ∈ Finset.range (K + 2), α' v j * m * β v j =
      ∑ j ∈ Finset.range (L v + 2), α v j * m * β v j := by
    rw [← Finset.sum_range_add_sum_Ico _ (show L v + 2 ≤ K + 2 by have := hK v; omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico _ _) fun j hj => by
      change (if j < L v + 2 then α v j else 0) * m * β v j = 0
      rw [ite_eq_right (by have := Finset.mem_Ico.mp hj; omega), zero_mul, zero_mul], add_zero]
    exact Finset.sum_congr rfl fun j hj => by
      change (if j < L v + 2 then α v j else 0) * m * β v j = _
      rw [ite_eq_left (Finset.mem_range.mp hj)]
  rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_congr rfl (fun j _ => hterm j),
    ← Finset.mul_sum, hpad, hαβ v, (hF1 v.val v.property).1.eq, sub_self]


end Comparability

/-! ### A full abelian idempotent -/

/-- **A regular, left self-injective, strongly π-regular ring has a full abelian idempotent** `G`
(`R G R = R`).  Hence `R` is Morita equivalent to the strongly regular corner `G R G`.

The gluing is `FPFRegular.exists_faithful_abelianIdem` (fed by `exists_abelianIdem_le`): one
abelian `m` with central cover `1`.  Fullness of `m` is
`exists_sum_eq_one_of_faithful`, where Faith–Page use FPF instead. -/
theorem exists_full_abelianIdem (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hspr : P_45 R) :
    ∃ G : R, IsIdempotentElem G ∧ IsAbelianIdem G ∧ TwoSidedIdeal.span ({G} : Set R) = ⊤ := by
  obtain ⟨m, hmi, hmab, hmfaith⟩ := FPFRegular.exists_faithful_abelianIdem hreg hinj
    fun c hc _ hc0 => exists_abelianIdem_le hreg hinj hspr hc hc0
  obtain ⟨K, α, β, hsum⟩ := exists_sum_eq_one_of_faithful hreg hinj hspr hmi hmfaith
  refine ⟨m, hmi, hmab, span_eq_top_of_sum (a := fun i : Fin K => α i) (b := fun i => β i) ?_⟩
  rw [← hsum, Finset.sum_range]

/-- **A regular, left self-injective, strongly π-regular ring is right self-injective**, and left
and right FPF. -/
theorem P_80_right_and_P_79 (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hspr : P_45 R) : P_80.right R ∧ P_79.left R ∧ P_79.right R := by
  obtain ⟨G, hG, hab, hfull⟩ := exists_full_abelianIdem hreg hinj hspr
  obtain ⟨h80, h79⟩ := P_80_right_and_P_79_right_of_full_abelianIdem hreg hinj hG hab hfull
  exact ⟨h80, P_79_left_of_full_abelianIdem hreg hinj hG hab hfull, h79⟩

/-! ### Splitting off the abelian part (Goodearl 13.17) -/

/-- A ring property stable under finite products holds for `R` once it holds for both corners of
a central idempotent. -/
theorem left_of_central_corners {P : RingProperty} (hP : MP_5.{u} P) {e : R}
    (he : IsIdempotentElem e) (hc : e ∈ Set.center R) (h1 : P.left he.Corner)
    (h2 : P.left he.one_sub.Corner) : P.left R := by
  have hco := CompleteOrthogonalIdempotents.of_isIdempotentElem he
  have hcen : ∀ i, IsMulCentral (![e, 1 - e] i) := fun i => by
    fin_cases i
    · exact Set.mem_center_iff.mp hc
    · exact Set.mem_center_iff.mp (one_sub_mem_center hc)
  refine PIRNIDecomposition.left_of_ringEquiv_pi hP (fun i => (hco.idem i).Corner)
    (hco.ringEquivOfIsMulCentral hcen) fun i => ?_
  fin_cases i
  · exact h1
  · exact h2

/-- The right-hand version of `left_of_central_corners`. -/
theorem right_of_central_corners {P : RingProperty} (hP : MP_5.{u} P) {e : R}
    (he : IsIdempotentElem e) (hc : e ∈ Set.center R) (h1 : P.right he.Corner)
    (h2 : P.right he.one_sub.Corner) : P.right R := by
  have he' : IsIdempotentElem (op e) := by
    change op e * op e = op e
    rw [← op_mul, he.eq]
  have hc' : op e ∈ Set.center Rᵐᵒᵖ := Semigroup.mem_center_iff.mpr fun g =>
    unop_injective (by simp only [unop_mul, unop_op]; exact (Semigroup.mem_center_iff.mp hc _).symm)
  have he2 : IsIdempotentElem (op (1 - e)) := by
    change op (1 - e) * op (1 - e) = op (1 - e)
    rw [← op_mul, he.one_sub.eq]
  exact left_of_central_corners (R := Rᵐᵒᵖ) hP he' hc'
    (P.well_defined (opCornerEquiv' he he') h1) (P.well_defined (opCornerEquiv' he.one_sub he2) h2)

/-- **Goodearl 13.17, split form.**  A regular left CS ring has a central idempotent `u` such that
the corner `u R u` is strongly regular and the corner `(1 - u) R (1 - u)` is left self-injective. -/
theorem exists_split_abelian (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R) :
    ∃ u : R, ∃ hu : IsIdempotentElem u, u ∈ Set.center R ∧ P_12 hu.Corner ∧
      Module.Injective hu.one_sub.Corner hu.one_sub.Corner := by
  obtain ⟨u, hu, huc, hab, hmax⟩ := exists_isAbelianAt_central_idempotent
    (isSemiprime_of_isVonNeumannRegular hreg)
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg) hcs
  have hc : ∀ x : R, u * x = x * u := fun x => ((Semigroup.mem_center_iff.mp huc) x).symm
  have hg : IsIdempotentElem (1 - u) := hu.one_sub
  have hgc : ∀ x : R, (1 - u) * x = x * (1 - u) := fun x => by
    rw [sub_mul, mul_sub, one_mul, mul_one, hc x]
  refine ⟨u, hu, huc, ?_, ?_⟩
  · have hregA := Corner.isVonNeumannRegular hu hreg
    refine ⟨hregA, isReduced_of_abelian_of_vonNeumannRegular (fun f hf r => ?_) hregA⟩
    have hf1 : IsIdempotentElem f.val := congrArg Subtype.val hf
    have hcen := hab f.val hf1 (Corner.coe_mul_e hu f)
    exact Subtype.ext ((Semigroup.mem_center_iff.mp hcen r.val).symm)
  · have hregC := Corner.isVonNeumannRegular hg hreg
    have hcsC := Corner.isCSRing_of_central hg hgc hcs
    have hno : ∀ v : hg.Corner, IsIdempotentElem v → v ∈ Set.center hg.Corner →
        IsAbelianAt v → v = 0 := by
      intro v hv hvc hvab
      have hv1 : IsIdempotentElem v.val := congrArg Subtype.val hv
      have hvc1 := Corner.val_mem_center_of_central hg hgc hvc
      have hvab1 : IsAbelianAt v.val := by
        intro f hf hfv
        have hfg : f * (1 - u) = f := by rw [← hfv, mul_assoc, Corner.coe_mul_e hg v]
        have hmem : f ∈ Subsemigroup.corner (1 - u) :=
          (Subsemigroup.mem_corner_iff hg).2 ⟨by rw [hgc, hfg], hfg⟩
        exact Corner.val_mem_center_of_central hg hgc
          (q := ⟨f, hmem⟩) (hvab ⟨f, hmem⟩ (Subtype.ext hf) (Subtype.ext hfv))
      have h1 := hmax v.val hv1 hvc1 hvab1
      refine Subtype.ext ?_
      change v.val = 0
      calc v.val = v.val * (1 - u) := (Corner.coe_mul_e hg v).symm
        _ = v.val * u * (1 - u) := by rw [h1]
        _ = 0 := by rw [mul_assoc, mul_sub, mul_one, hu.eq, sub_self, mul_zero]
    exact injective_of_isCSRing_of_no_abelian_central hregC hcsC
      (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hregC)
      (isSemiprime_of_isVonNeumannRegular hregC) hno

attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- **A regular, left self-injective, strongly π-regular ring is a V ring on both sides**: it is
Morita equivalent to the strongly regular corner at a full abelian idempotent (`T_379`,
`MP_1_P_75`). -/
theorem P_75_of_P_80_left (hreg : IsVonNeumannRegular R) (hinj : Module.Injective R R)
    (hspr : P_45 R) : P_75.left R ∧ P_75.right R := by
  obtain ⟨G, hG, hab, hfull⟩ := exists_full_abelianIdem hreg hinj hspr
  have h12 : P_12 hG.Corner := P_12_corner_of_isAbelianIdem hreg hG hab
  obtain ⟨hl, hr⟩ := T_379 h12
  have hG' : IsIdempotentElem (op G) := by
    change op G * op G = op G
    rw [← op_mul, hG.eq]
  have hfull' := RingRelationMeta.span_op_eq_top hfull
  refine ⟨MP_1_P_75 (IsMoritaEquivalent.symm ℤ (Corner.corner_isMoritaEquivalent hG hfull)) hl,
    ?_⟩
  exact MP_1_P_75 (IsMoritaEquivalent.symm ℤ (Corner.corner_isMoritaEquivalent hG' hfull'))
    (P_75.well_defined (opCornerEquiv' hG hG') hr)

end SPRRegularSI

end DartLean
