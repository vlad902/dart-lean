module

public import DartLean.Slop.BaerStar.RankFunction
public import DartLean.Slop.Regular.RankFunctionCompletion
public import DartLean.Slop.Localization.MaximalQuotientRing

@[expose] public section

/-! # The rank completion `Ŝ` of a finite Baer \*-factor

Setting: `H : BaerDimData A` (`DartLean/Slop/BaerStar/RankFunction.lean`): a Baer \*-ring `A`
with the weak EP-axiom, `LP ~* RP`, a dimension function `D`, and the rank function
`N = H.rank`, `N x = D (LP x)`.

## E′3
`H.Hat := NCompletion H.rank` is Goodearl's `N`-completion (`DartLean/Slop/Regular/RankFunctionCompletion.lean`),
with the embedding `H.toHat : A →+* H.Hat` (injective: `N` is a rank function) and the extended
rank `H.hatRank = N̂` (nonnegative, subadditive, `N̂ (x y) ≤ N̂ x, N̂ y`, `N̂ x = 0 ↔ x = 0`,
`dist x y = N̂ (x - y)`).  The involution extends by uniform continuity (`N x* = N x`), making
`Ŝ` a \*-ring (`StarRing H.Hat`) with `N̂ x* = N̂ x`.  (Regularity of `Ŝ` is **not** obtained from
Goodearl 19.6 — `A` is not regular — but from `Ŝ ≅ Qʳ_max(A)`, E′5, `BaerStar/QuotientIso.lean`.)

## E′4 — `A ⊆ Ŝ` is a right ring of quotients
Right ideals of `A` are left ideals `J : Submodule Aᵐᵒᵖ Aᵐᵒᵖ` (the encoding of
`DartLean/Slop/Localization/MaximalQuotientRing.lean`), dense in the sense of `isDenseLeftIdeal_op_iff`.

* `exists_proj_of_isDenseLeftIdeal` — (E′4 (a)) a dense right ideal contains projections `P`
  with `D (1 - P)` arbitrarily small: a maximal orthogonal family of nonzero projections of `J`
  (Zorn) has supremum `1` (otherwise density and the EP-axiom produce a nonzero projection
  `z z* s² ∈ J` below `1 - sup`), so its dimensions sum to `1` (D11, `hasSum_set`); take a finite
  partial sum.
* `isDenseLeftIdeal_of_forall_proj` — conversely, such a right ideal is dense: for `y` and
  `x ≠ 0` take `r = 1 - RP((1 - P) y)`, with `D (1 - P) < D (RP x)`.
* `exists_proj_mul_eq` — (E′4 (b)) for `ŷ = lim sₙ` with `N (sₙ - sₙ₊₁)` summable, and
  `q = 1 - sup RP(sₙ - sₙ₊₁)`: `ŷ q = s₀ q ∈ A` and `D (1 - q) ≤ Σ N (sₙ - sₙ₊₁)` (countable
  subadditivity `DimensionFunction.le_tsum`).
* `isDenseLeftIdeal_dom` — hence `{a | ŷ a ∈ A}` is a dense right ideal (`H.dom ŷ`), and
  `eq_zero_of_forall_mul_eq_zero` — `ŷ J = 0` for a dense `J` forces `ŷ = 0`.
-/

namespace DartLean

namespace BaerStar

open UniformSpace PseudoRankFunction MulOpposite

namespace BaerDimData

variable {A : Type*} [Ring A] [StarRing A] (H : BaerDimData A)

/-! ### E′3: the completion and its involution -/

/-- `Ŝ`, the `N`-completion of `A`. -/
abbrev Hat : Type _ := NCompletion H.rank

instance : StarRing (WithRank H.rank) := inferInstanceAs (StarRing A)

/-- `A → WithRank N` (the identity). -/
def toW (a : A) : WithRank H.rank := a

/-- `WithRank N → A` (the identity). -/
def ofW (a : WithRank H.rank) : A := a

/-- The embedding `A → Ŝ`. -/
noncomputable def toHat : A →+* H.Hat :=
  (Completion.coeRingHom (α := WithRank H.rank)).comp (RingHom.id A)

theorem toHat_apply (a : A) :
    H.toHat a = ((H.toW a : WithRank H.rank) : Completion (WithRank H.rank)) := rfl

theorem coe_eq_toHat (a : WithRank H.rank) :
    ((a : Completion (WithRank H.rank)) : H.Hat) = H.toHat (H.ofW a) := rfl

/-- The extended rank `N̂` on `Ŝ`. -/
noncomputable def hatRank : H.Hat → ℝ := (WithRank.rank H.rank).extend

theorem continuous_hatRank : Continuous H.hatRank := (WithRank.rank H.rank).continuous_extend

theorem dist_toHat (a b : A) : dist (H.toHat a) (H.toHat b) = H.rank (a - b) := by
  change dist ((H.toW a : WithRank H.rank) : Completion (WithRank H.rank)) (H.toW b) = _
  rw [Completion.dist_eq, WithRank.dist_eq]; rfl

theorem hatRank_toHat (a : A) : H.hatRank (H.toHat a) = H.rank a :=
  (WithRank.rank H.rank).extend_coe (WithRank.dist_eq H.rank) a

theorem dist_eq_hatRank (x y : H.Hat) : dist x y = H.hatRank (x - y) :=
  (WithRank.rank H.rank).dist_eq_extend (WithRank.dist_eq H.rank) x y

theorem hatRank_nonneg (x : H.Hat) : 0 ≤ H.hatRank x :=
  (WithRank.rank H.rank).extend_nonneg (WithRank.dist_eq H.rank) x

theorem hatRank_add_le (x y : H.Hat) : H.hatRank (x + y) ≤ H.hatRank x + H.hatRank y :=
  (WithRank.rank H.rank).extend_add_le (WithRank.dist_eq H.rank) x y

theorem hatRank_mul_le_left (x y : H.Hat) : H.hatRank (x * y) ≤ H.hatRank x :=
  (WithRank.rank H.rank).extend_mul_le_left (WithRank.dist_eq H.rank) x y

theorem hatRank_mul_le_right (x y : H.Hat) : H.hatRank (x * y) ≤ H.hatRank y :=
  (WithRank.rank H.rank).extend_mul_le_right (WithRank.dist_eq H.rank) x y

theorem hatRank_eq_zero_iff (x : H.Hat) : H.hatRank x = 0 ↔ x = 0 :=
  (WithRank.rank H.rank).extend_eq_zero_iff (WithRank.dist_eq H.rank) x

theorem hatRank_one : H.hatRank 1 = 1 :=
  (WithRank.rank H.rank).extend_one (WithRank.dist_eq H.rank)

/-- The embedding `A → Ŝ` is injective (`N` is a rank function). -/
theorem toHat_injective : Function.Injective H.toHat := fun a b h => by
  have := H.dist_toHat a b
  rw [h, dist_self] at this
  exact sub_eq_zero.1 (H.isRankFunction_rank _ this.symm)

theorem isometry_star : Isometry (star : WithRank H.rank → WithRank H.rank) :=
  Isometry.of_dist_eq fun x y => by
    rw [WithRank.dist_eq, WithRank.dist_eq]
    change H.rank (star (H.ofW x) - star (H.ofW y)) = H.rank (H.ofW x - H.ofW y)
    rw [← star_sub, H.rank_star]

/-- The involution of `Ŝ`, extended by uniform continuity. -/
noncomputable instance : Star H.Hat := ⟨Completion.map (star : WithRank H.rank → WithRank H.rank)⟩

theorem star_toHat (a : A) : star (H.toHat a) = H.toHat (star a) :=
  Completion.map_coe H.isometry_star.uniformContinuous (H.toW a)

theorem continuous_star_hat : Continuous (star : H.Hat → H.Hat) := Completion.continuous_map

/-- **E′3**: `Ŝ` is a \*-ring. -/
noncomputable instance : StarRing H.Hat where
  star_involutive x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (H.continuous_star_hat.comp H.continuous_star_hat) continuous_id
    | ih a =>
      rw [coe_eq_toHat]
      rw [star_toHat, star_toHat, star_star]
  star_mul x y := by
    induction x, y using Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq (H.continuous_star_hat.comp (continuous_fst.mul continuous_snd))
        ((H.continuous_star_hat.comp continuous_snd).mul
          (H.continuous_star_hat.comp continuous_fst))
    | ih a b =>
      rw [coe_eq_toHat, coe_eq_toHat]
      rw [← map_mul, star_toHat, star_toHat, star_toHat, star_mul, map_mul]
  star_add x y := by
    induction x, y using Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq (H.continuous_star_hat.comp (continuous_fst.add continuous_snd))
        ((H.continuous_star_hat.comp continuous_fst).add
          (H.continuous_star_hat.comp continuous_snd))
    | ih a b =>
      rw [coe_eq_toHat, coe_eq_toHat]
      rw [← map_add, star_toHat, star_toHat, star_toHat, star_add, map_add]

/-- `N̂ x* = N̂ x`. -/
theorem hatRank_star (x : H.Hat) : H.hatRank (star x) = H.hatRank x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (H.continuous_hatRank.comp H.continuous_star_hat) H.continuous_hatRank
  | ih a =>
    rw [coe_eq_toHat]
    rw [star_toHat, hatRank_toHat, hatRank_toHat, rank_star]

/-! ### E′4: density -/

/-- A dense right ideal contains an orthogonal family of nonzero projections with supremum one. -/
theorem exists_orthogonal_proj_of_isDenseLeftIdeal (H : BaerDimData A) {J : Submodule Aᵐᵒᵖ Aᵐᵒᵖ}
    (hJ : IsDenseLeftIdeal J) :
    ∃ M : Set A, (∀ p ∈ M, IsStarProjection p ∧ op p ∈ J ∧ p ≠ 0) ∧
      M.Pairwise (fun p q => p * q = 0) ∧ IsPSup M 1 := by
  obtain ⟨M, hMG, hMp, hMmax⟩ := exists_maximal_pairwise
    (fun p : A => IsStarProjection p ∧ op p ∈ J ∧ p ≠ 0) (fun p q => p * q = 0)
  have hMproj : ∀ p ∈ M, IsStarProjection p := fun p hp => (hMG p hp).1
  obtain ⟨E, hE⟩ := H.baer.exists_isPSup M hMproj
  have hE1 : E = 1 := by
    by_contra hne
    have hne' : 1 - E ≠ 0 := fun h => hne (sub_eq_zero.1 h).symm
    obtain ⟨r, hrJ, hr0⟩ := (isDenseLeftIdeal_op_iff J).1 hJ (1 - E) (1 - E) hne'
    set z := (1 - E) * r with hz
    obtain ⟨s, -, -, hgp, hg0⟩ := H.weakEP (star z) (star_ne_zero.2 hr0)
    rw [star_star] at hgp hg0
    set g := z * star z * (s * s) with hg_def
    have hgJ : op g ∈ J := by
      rw [hg_def, mul_assoc, op_mul, ← smul_eq_mul]
      exact J.smul_mem _ hrJ
    have hEg : ∀ p ∈ M, p * g = 0 := fun p hp => by
      have hpE : p * E = p := PLE.mul_left (hMproj p hp) hE.1 (hE.2.1 p hp)
      have hpz : p * z = 0 := by rw [hz, ← mul_assoc, mul_sub, mul_one, hpE, sub_self, zero_mul]
      rw [hg_def, mul_assoc z, ← mul_assoc, hpz, zero_mul]
    have hgM : g ∈ M := hMmax g ⟨hgp, hgJ, hg0⟩ fun p hp _ =>
      ⟨(mul_eq_zero_comm (hMproj p hp) hgp).1 (hEg p hp), hEg p hp⟩
    exact hg0 (by rw [← proj_mul_self hgp]; exact hEg g hgM)
  subst hE1
  exact ⟨M, hMG, hMp, hE⟩

/-- **E′4 (a)**: a dense right ideal `J` of `A` contains projections `P` with `D (1 - P) < ε`. -/
theorem exists_proj_of_isDenseLeftIdeal {J : Submodule Aᵐᵒᵖ Aᵐᵒᵖ} (hJ : IsDenseLeftIdeal J)
    {ε : ℝ} (hε : 0 < ε) : ∃ P : A, IsStarProjection P ∧ op P ∈ J ∧ H.dim.D (1 - P) < ε := by
  obtain ⟨M, hMG, hMp, hE⟩ := H.exists_orthogonal_proj_of_isDenseLeftIdeal hJ
  have hMproj : ∀ p ∈ M, IsStarProjection p := fun p hp => (hMG p hp).1
  have hsum := H.dim.hasSum_set M 1 hMproj (fun p hp q hq hpq => hMp hp hq hpq) hE
  rw [H.dim.map_one] at hsum
  obtain ⟨s, hs⟩ := (hsum.eventually_const_lt (show 1 - ε < 1 by linarith)).exists
  obtain ⟨hPp, -, hPD⟩ := H.dim.finset_sum hMproj (fun p hp q hq hpq => hMp hp hq hpq) hE.2.1 s
  refine ⟨∑ p ∈ s, (p : A), hPp, ?_, ?_⟩
  · rw [show op (∑ p ∈ s, (p : A)) = ∑ p ∈ s, op (p : A) from
      map_sum (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ) _ s]
    exact J.sum_mem fun p _ => (hMG p p.property).2.1
  · rw [H.dim.one_sub hPp, hPD]
    linarith

/-- A right ideal containing projections `P` with `D (1 - P)` arbitrarily small is dense. -/
theorem isDenseLeftIdeal_of_forall_proj (J : Submodule Aᵐᵒᵖ Aᵐᵒᵖ)
    (h : ∀ ε > 0, ∃ P : A, IsStarProjection P ∧ op P ∈ J ∧ H.dim.D (1 - P) < ε) :
    IsDenseLeftIdeal J := by
  rw [isDenseLeftIdeal_op_iff]
  intro y x hx
  have hRx0 : H.rp x ≠ 0 := fun h => hx (H.eq_zero_of_rp_eq_zero h)
  obtain ⟨P, hP, hPJ, hPD⟩ := h _ (H.dim.pos (H.isStarProjection_rp x) hRx0)
  set t := H.rp ((1 - P) * y) with ht
  refine ⟨1 - t, ?_, fun hxr => ?_⟩
  · have h0 : (1 - P) * y * (1 - t) = 0 := by rw [mul_sub, mul_one, ht, H.mul_rp, sub_self]
    have : y * (1 - t) = P * (y * (1 - t)) := by
      rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at h0
      exact h0
    rw [this, op_mul, ← smul_eq_mul]
    exact J.smul_mem _ hPJ
  · have hle : H.rp x ≤ₚ t := by
      rw [ple_iff_mul_one_sub_eq_zero (H.isStarProjection_rp x) (H.isStarProjection_rp _)]
      exact (H.isRP_rp x).2.2 _ hxr
    have h1 := H.dim.mono (H.isStarProjection_rp x) (H.isStarProjection_rp _) hle
    have h2 : H.dim.D t ≤ H.dim.D (1 - P) := by
      rw [ht, ← rank_eq_D_rp, ← H.rank_proj hP.one_sub]
      exact H.rank.mul_le_left _ _
    linarith

/-- **E′4 (b)**: for `ŷ ∈ Ŝ` and `ε > 0` there is a projection `q` of `A` with
`D (1 - q) < ε` and `ŷ q ∈ A`. -/
theorem exists_proj_mul_eq (y : H.Hat) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : A, IsStarProjection q ∧ H.dim.D (1 - q) < ε ∧ ∃ s : A, y * H.toHat q = H.toHat s := by
  have hδ : ∀ n : ℕ, 0 < ε / 16 / 2 ^ n := fun n => by positivity
  choose a₀ ha using fun n => (Completion.denseRange_coe (α := WithRank H.rank)).exists_dist_lt y
    (hδ n)
  set a : ℕ → A := fun n => H.ofW (a₀ n) with ha_def
  have ha' : ∀ n, dist y (H.toHat (a n)) < ε / 16 / 2 ^ n := ha
  set x : ℕ → A := fun n => a n - a (n + 1) with hx
  have hxN : ∀ n, H.rank (x n) ≤ ε / 4 / 2 / 2 ^ n := fun n => by
    have h1 := ha' n
    have h2 := ha' (n + 1)
    have h3 := dist_triangle_left (H.toHat (a n)) (H.toHat (a (n + 1))) y
    rw [H.dist_toHat] at h3
    have h4 : ε / 16 / 2 ^ (n + 1) = ε / 32 / 2 ^ n := by rw [pow_succ]; field_simp; norm_num
    have h5 : ε / 16 / 2 ^ n + ε / 32 / 2 ^ n ≤ ε / 4 / 2 / 2 ^ n := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    change H.rank (a n - a (n + 1)) ≤ _
    linarith
  set r : ℕ → A := fun n => H.rp (x n) with hr
  have hrp : ∀ n, IsStarProjection (r n) := fun n => H.isStarProjection_rp _
  obtain ⟨E, hE⟩ := H.baer.exists_isPSup (Set.range r) (by rintro _ ⟨n, rfl⟩; exact hrp n)
  have hrD : ∀ n, H.dim.D (r n) ≤ ε / 4 / 2 / 2 ^ n := fun n => by
    rw [hr, ← rank_eq_D_rp]; exact hxN n
  have hgeo := hasSum_geometric_two' (ε / 4)
  have hsummable : Summable fun n => H.dim.D (r n) :=
    Summable.of_nonneg_of_le (fun n => H.dim.nonneg _ (hrp n)) hrD hgeo.summable
  have hED : H.dim.D E ≤ ε / 4 :=
    (H.dim.le_tsum r E hrp hE hsummable).trans (hasSum_le hrD hsummable.hasSum hgeo)
  refine ⟨1 - E, hE.1.one_sub, by rw [sub_sub_cancel]; linarith, ?_⟩
  -- `x n (1 - E) = 0`
  have hx0 : ∀ n, x n * (1 - E) = 0 := fun n => by
    have hrE : r n * E = r n := PLE.mul_left (hrp n) hE.1 (hE.2.1 _ ⟨n, rfl⟩)
    rw [← H.mul_rp (x n), mul_assoc, mul_sub, mul_one]
    change x n * (r n - r n * E) = 0
    rw [hrE, sub_self, mul_zero]
  have hconst : ∀ n, a n * (1 - E) = a 0 * (1 - E) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      have := hx0 n
      rw [hx, sub_mul, sub_eq_zero] at this
      exact this.symm
  refine ⟨a 0 * (1 - E), ?_⟩
  have hlim : Filter.Tendsto (fun n => H.toHat (a n)) Filter.atTop (nhds y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (ha' n).le) ?_
    have : Filter.Tendsto (fun n : ℕ => ε / 16 * (1 / 2) ^ n) Filter.atTop (nhds (ε / 16 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div, inv_pow, div_eq_mul_inv, div_eq_mul_inv]
  have h2 := hlim.mul_const (H.toHat (1 - E))
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => ?_)
  rw [← map_mul, hconst n]

/-- The right ideal `{a ∈ A | ŷ a ∈ A}` of `A` (as a left ideal of `Aᵐᵒᵖ`). -/
def dom (y : H.Hat) : Submodule Aᵐᵒᵖ Aᵐᵒᵖ where
  carrier := {a | ∃ s : A, y * H.toHat a.unop = H.toHat s}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun {a b} ⟨s, hs⟩ ⟨t, ht⟩ => ⟨s + t, by
    rw [unop_add, map_add, mul_add, hs, ht, map_add]⟩
  smul_mem' := fun c a ⟨s, hs⟩ => ⟨s * c.unop, by
    rw [smul_eq_mul, unop_mul, map_mul, ← mul_assoc, hs, map_mul]⟩

theorem mem_dom {y : H.Hat} {a : Aᵐᵒᵖ} : a ∈ H.dom y ↔ ∃ s : A, y * H.toHat a.unop = H.toHat s :=
  Iff.rfl

/-- **E′4**: `{a ∈ A | ŷ a ∈ A}` is a dense right ideal. -/
theorem isDenseLeftIdeal_dom (y : H.Hat) : IsDenseLeftIdeal (H.dom y) :=
  H.isDenseLeftIdeal_of_forall_proj _ fun _ hε => by
    obtain ⟨q, hq, hqD, s, hs⟩ := H.exists_proj_mul_eq y hε
    exact ⟨q, hq, ⟨s, hs⟩, hqD⟩

/-- **E′4**: if `ŷ J = 0` for a dense right ideal `J`, then `ŷ = 0`. -/
theorem eq_zero_of_forall_mul_eq_zero {y : H.Hat} {J : Submodule Aᵐᵒᵖ Aᵐᵒᵖ}
    (hJ : IsDenseLeftIdeal J) (h : ∀ a : A, op a ∈ J → y * H.toHat a = 0) : y = 0 := by
  refine (H.hatRank_eq_zero_iff y).1 (le_antisymm ?_ (H.hatRank_nonneg y))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨P, hP, hPJ, hPD⟩ := H.exists_proj_of_isDenseLeftIdeal hJ hε
  have hy : y = y * H.toHat (1 - P) := by
    rw [map_sub, _root_.map_one, mul_sub, mul_one, h P hPJ, sub_zero]
  have := H.hatRank_mul_le_right y (H.toHat (1 - P))
  rw [← hy, hatRank_toHat, H.rank_proj hP.one_sub] at this
  linarith

end BaerDimData

end BaerStar

end DartLean
