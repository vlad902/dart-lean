module

public import DartLean.Slop.Rings.R_99.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.RingProperties.P_153.Def
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Rings.R_99.P_154
public import DartLean.Slop.RingTheorems.T_591
public import DartLean.Slop.RingTheorems.T_462
public import DartLean.Slop.RingTheorems.T_70
public import DartLean.Slop.RingTheorems.T_425
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.Tactic.Linter.Style

@[expose] public section

namespace DartLean

/-! # DART `DIM_000003` (cardinality) for `RING_000099`: `ℵ₀`

`R_99` is countable (a subring of the countable field `prm.K`, `P_149_R_99`), so it remains only to
exhibit infinitely many elements: the constant vectors `g k := toLex (fun _ => (k : ℤ))`,
`k : ℕ`, are pairwise distinct, non-negative in the lexicographic order (`toLex_monotone`, since
they are pointwise non-negative), hence witnessed by elements of `R_99` (`prm.value_group`) that
are pairwise distinct (different valuations). -/

/-- The constant lex vector `(k, k, …, k)`. -/
private def R99Const (n : ℕ) (k : ℕ) : Lex (Fin n → ℤ) := toLex fun _ => (k : ℤ)

private theorem R99Const_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (R99Const n) := by
  intro k k' h
  have hi : (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ := rfl
  have := congrFun (toLex.injective h) (⟨0, hn⟩ : Fin n)
  exact_mod_cast this

private theorem R99Const_nonneg (n : ℕ) (k : ℕ) : (0 : Lex (Fin n → ℤ)) ≤ R99Const n k := by
  refine Pi.toLex_monotone (fun i => ?_)
  exact_mod_cast Nat.zero_le k

/-- **`RING_000099` is countably infinite (`DIM_000003 = ℵ₀`).** -/
@[dart_ring_fact]
theorem R_99_card_eq (prm : R_99.Param.{u}) : Cardinal.mk (R_99 prm) = Cardinal.aleph0 := by
  have hcount : Countable (R_99 prm) := by dsimp [R_99]; infer_instance
  have hn : 0 < prm.n := by have := prm.one_lt_n; omega
  choose a ha using fun k : ℕ =>
    prm.value_group (R99Const prm.n k)
  have hmem : ∀ k : ℕ, a k ∈ addValuationRing prm.v := fun k => by
    rw [mem_addValuationRing_iff, ha]
    exact_mod_cast R99Const_nonneg prm.n k
  have hinj : Function.Injective (fun k : ℕ => (⟨a k, hmem k⟩ : R_99 prm)) := by
    intro k k' h
    have hval : (a k : prm.K) = a k' := congrArg Subtype.val h
    have : prm.v (a k) = prm.v (a k') := by rw [hval]
    rw [ha, ha] at this
    have hc : R99Const prm.n k = R99Const prm.n k' := by exact_mod_cast this
    exact R99Const_injective prm.n hn hc
  have hinf : Infinite (R_99 prm) := Infinite.of_injective _ hinj
  exact Cardinal.mk_eq_aleph0 (R_99 prm)

/-! # `DIM_000001` for `RING_000099`: the Krull dimension is `n`

**Lower bound (`n ≤ ringKrullDim (R_99 prm)`).**  For `j : ℕ`, truncate `v` to its first `j`
coordinates: `truncFun j : (Fin prm.n → ℤ) →+ (Fin prm.n → ℤ)` zeroes out coordinates `≥ j`,
lifted to `Lex (Fin prm.n → ℤ)` and then to `WithTop`, this is a *monotone* endomorphism fixing
`⊤`, so composing it with `prm.v` (`AddValuation.map`) gives a new additive valuation `w j` on
`prm.K`.  `addValuationRing (w j)` is a valuation ring, hence local
(`PreValuationRing.isLocalRing`), and `R_99 prm ⊆ addValuationRing (w j)` (as subrings of
`prm.K`, since `v a ≥ 0 ⟹ w j a ≥ 0`), so pulling back its maximal ideal gives a *prime* ideal
`p j` of `R_99 prm` — without needing the (harder) fact that every prime arises this way.  The
`p j`, `j = 0, …, n`, form a chain `p 0 = ⊥ ⊊ p 1 ⊊ ⋯ ⊊ p n = 𝔪`, witnessed by the standard basis
vectors `e i` (`v (a i) = e i`): `e (j - 1)` lies in `p j` but not `p (j - 1)`, since truncating
at `j` keeps coordinate `j - 1` but truncating at `j - 1` kills it. -/

namespace R_99.Dim

section LowerBound

variable (prm : R_99.Param.{u})

/-- Truncate a vector to its first `j` coordinates, zeroing the rest. -/
def truncFun (j : ℕ) : (Fin prm.n → ℤ) →+ (Fin prm.n → ℤ) where
  toFun g i := if i.val < j then g i else 0
  map_zero' := by ext i; simp
  map_add' g h := by ext i; simp only [Pi.add_apply]; split <;> simp

theorem truncFun_toLex_monotone (j : ℕ) {a b : Fin prm.n → ℤ}
    (hab : (toLex a : Lex (Fin prm.n → ℤ)) ≤ toLex b) :
    (toLex (truncFun prm j a) : Lex (Fin prm.n → ℤ)) ≤ toLex (truncFun prm j b) := by
  rcases hab.lt_or_eq with hlt | heq
  · obtain ⟨i, hbefore, hi⟩ := hlt
    by_cases hij : i.val < j
    · refine le_of_lt ⟨i, fun k hk => ?_, ?_⟩
      · have hkj : k.val < j := by
          have : k.val < i.val := hk
          omega
        change (if k.val < j then a k else 0) = (if k.val < j then b k else 0)
        rw [ite_eq_left hkj, ite_eq_left hkj]
        exact hbefore k hk
      · change (if i.val < j then a i else 0) < (if i.val < j then b i else 0)
        rw [ite_eq_left hij, ite_eq_left hij]
        exact hi
    · have hji : j ≤ i.val := not_lt.mp hij
      have heq2 : truncFun prm j a = truncFun prm j b := by
        ext k
        change (if k.val < j then a k else 0) = (if k.val < j then b k else 0)
        by_cases hkj : k.val < j
        · have hki : k < i := by
            change k.val < i.val
            omega
          rw [ite_eq_left hkj, ite_eq_left hkj]
          exact hbefore k hki
        · rw [ite_eq_right hkj, ite_eq_right hkj]
      rw [heq2]
  · have hab2 := toLex.injective heq
    rw [hab2]

/-- `truncFun`, transported to `Lex (Fin prm.n → ℤ)`: same underlying additive map. -/
def truncFunLex (j : ℕ) : Lex (Fin prm.n → ℤ) →+ Lex (Fin prm.n → ℤ) := truncFun prm j

theorem truncFunLex_monotone (j : ℕ) : Monotone (truncFunLex prm j) := by
  intro a b hab
  exact truncFun_toLex_monotone prm j (a := ofLex a) (b := ofLex b) hab

/-- `truncFunLex`, lifted to `WithTop`: the endomorphism of the value group used to build `w j`. -/
def truncFunTop (j : ℕ) :
    WithTop (Lex (Fin prm.n → ℤ)) →+ WithTop (Lex (Fin prm.n → ℤ)) :=
  AddMonoidHom.withTopMap (truncFunLex prm j)

theorem truncFunTop_top (j : ℕ) : truncFunTop prm j ⊤ = ⊤ := rfl

theorem truncFunTop_coe (j : ℕ) (a : Lex (Fin prm.n → ℤ)) :
    truncFunTop prm j (a : WithTop (Lex (Fin prm.n → ℤ))) = (truncFunLex prm j a : _) := rfl

theorem truncFunTop_monotone (j : ℕ) : Monotone (truncFunTop prm j) := by
  intro a b hab
  match a, b, hab with
  | ⊤, ⊤, _ => exact le_refl _
  | (a' : Lex (Fin prm.n → ℤ)), ⊤, _ => exact le_top
  | ⊤, (b' : Lex (Fin prm.n → ℤ)), hab => exact absurd hab (by simp)
  | (a' : Lex (Fin prm.n → ℤ)), (b' : Lex (Fin prm.n → ℤ)), hab =>
      have hab' : a' ≤ b' := by exact_mod_cast hab
      rw [truncFunTop_coe, truncFunTop_coe]
      exact_mod_cast truncFunLex_monotone prm j hab'

/-- The `j`-th truncated valuation: `v`, cut off after coordinate `j`. -/
noncomputable def w (j : ℕ) : AddValuation prm.K (WithTop (Lex (Fin prm.n → ℤ))) :=
  prm.v.map { truncFunTop prm j with monotone' := truncFunTop_monotone prm j } (truncFunTop_top prm j)

theorem w_apply (j : ℕ) (x : prm.K) : w prm j x = truncFunTop prm j (prm.v x) :=
  AddValuation.map_apply _ _ _ _

/-- `R_99`'s ring is contained in the valuation ring of the truncated valuation `w j`. -/
theorem addValuationRing_le (j : ℕ) :
    addValuationRing prm.v ≤ addValuationRing (w prm j) := by
  intro a ha
  rw [mem_addValuationRing_iff] at ha ⊢
  rw [w_apply]
  have h0 : truncFunTop prm j 0 = 0 := map_zero _
  rw [← h0]
  exact truncFunTop_monotone prm j ha

noncomputable instance (j : ℕ) : PreValuationRing (addValuationRing (w prm j)) :=
  preValuationRing_addValuationRing (w prm j)

/-- **The `j`-th prime**: the maximal ideal of the (local) valuation ring of `w j`, pulled back
to `R_99 prm`. -/
noncomputable def p (j : ℕ) : Ideal (addValuationRing prm.v) :=
  Ideal.comap (Subring.inclusion (addValuationRing_le prm j))
    (IsLocalRing.maximalIdeal (addValuationRing (w prm j)))

instance (j : ℕ) : (p prm j).IsPrime :=
  Ideal.IsPrime.comap _

/-- A zero-valued element of a valuation ring is a unit: its inverse also has valuation `0`
(hence lies in the ring), witnessing the unit. -/
theorem isUnit_of_val_eq_zero {K Γ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ]
    (v : AddValuation K Γ) {a : addValuationRing v} (ha : v (a : K) = 0) : IsUnit a := by
  have hane : (a : K) ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at ha
    exact LinearOrderedAddCommGroupWithTop.top_ne_zero ha
  have hinv : (0 : Γ) ≤ v (a : K)⁻¹ := by rw [AddValuation.map_inv, ha, neg_zero]
  refine isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, hinv⟩, Subtype.ext ?_⟩
  change (a : K) * (a : K)⁻¹ = 1
  field_simp

/-- **`v a = 0` iff `a` is a unit of the valuation ring.** -/
theorem val_eq_zero_iff_isUnit {K Γ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ]
    (v : AddValuation K Γ) (a : addValuationRing v) : v (a : K) = 0 ↔ IsUnit a := by
  refine ⟨isUnit_of_val_eq_zero v, fun hu => ?_⟩
  by_contra hne
  exact not_isUnit_of_val_ne_zero v hne hu

/-- **Membership in `p j`, concretely**: `a ∈ p j ↔ w j a ≠ 0`. -/
theorem mem_p_iff (j : ℕ) (a : addValuationRing prm.v) :
    a ∈ p prm j ↔ w prm j (a : prm.K) ≠ 0 := by
  change (Subring.inclusion (addValuationRing_le prm j) a)
      ∈ IsLocalRing.maximalIdeal (addValuationRing (w prm j)) ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hval : ((Subring.inclusion (addValuationRing_le prm j) a : addValuationRing (w prm j)) : prm.K)
      = (a : prm.K) := rfl
  rw [show IsUnit (Subring.inclusion (addValuationRing_le prm j) a)
      ↔ w prm j ((Subring.inclusion (addValuationRing_le prm j) a : addValuationRing (w prm j)) : prm.K) = 0
      from (val_eq_zero_iff_isUnit (w prm j) _).symm, hval]

/-! ### Monotonicity and strictness of the chain `p 0 ≤ p 1 ≤ ⋯ ≤ p n` -/

theorem truncFun_ne_zero_mono {j j' : ℕ} (hjj' : j ≤ j') {x : Fin prm.n → ℤ}
    (h : truncFun prm j x ≠ 0) : truncFun prm j' x ≠ 0 := by
  intro h0
  apply h
  funext i
  have hi := congrFun h0 i
  change (if i.val < j' then x i else 0) = 0 at hi
  change (if i.val < j then x i else 0) = 0
  by_cases hij : i.val < j
  · rw [ite_eq_left (lt_of_lt_of_le hij hjj')] at hi
    rw [ite_eq_left hij]
    exact hi
  · rw [ite_eq_right hij]

theorem w_ne_zero_mono {j j' : ℕ} (hjj' : j ≤ j') (x : prm.K) (h : w prm j x ≠ 0) :
    w prm j' x ≠ 0 := by
  rw [w_apply] at h ⊢
  set γ := prm.v x with hγdef
  match γ, hγdef with
  | ⊤, _ => rw [truncFunTop_top]; exact WithTop.top_ne_zero
  | (γ' : Lex (Fin prm.n → ℤ)), _ =>
      rw [truncFunTop_coe] at h ⊢
      intro h0
      have hz : truncFunLex prm j' γ' = 0 := by exact_mod_cast h0
      have hne0 : truncFunLex prm j γ' ≠ 0 := by exact_mod_cast h
      exact truncFun_ne_zero_mono prm hjj' hne0 hz

/-- **The chain of primes `p j` is monotone in `j`.** -/
theorem p_mono {j j' : ℕ} (hjj' : j ≤ j') : p prm j ≤ p prm j' := by
  intro a ha
  rw [mem_p_iff] at ha ⊢
  exact w_ne_zero_mono prm hjj' _ ha

/-! ### Strict witnesses: the basis vectors -/

/-- The `i`-th coordinate vector, `1` at `i` and `0` elsewhere. -/
def eFun (i : Fin prm.n) : Fin prm.n → ℤ := Function.update (0 : Fin prm.n → ℤ) i (1 : ℤ)

/-- The standard basis vector `e i` of the value group. -/
def e (i : Fin prm.n) : Lex (Fin prm.n → ℤ) := toLex (eFun prm i)

theorem eFun_self (i : Fin prm.n) : eFun prm i i = 1 := Function.update_self i 1 _

theorem eFun_of_ne (i k : Fin prm.n) (h : k ≠ i) : eFun prm i k = 0 := by
  rw [eFun, Function.update_of_ne h]; rfl

/-- A witness in `prm.K` of value `e i`. -/
noncomputable def bK (i : Fin prm.n) : prm.K := (prm.value_group (e prm i)).choose

theorem v_bK (i : Fin prm.n) : prm.v (bK prm i) = (↑(e prm i) : WithTop (Lex (Fin prm.n → ℤ))) :=
  (prm.value_group (e prm i)).choose_spec

theorem zero_le_e (i : Fin prm.n) : (0 : Lex (Fin prm.n → ℤ)) ≤ e prm i := by
  refine le_of_lt ⟨i, fun k hk => ?_, ?_⟩
  · change (0 : Fin prm.n → ℤ) k = eFun prm i k
    rw [eFun_of_ne prm i k (Fin.ne_of_lt hk)]
    rfl
  · change (0 : Fin prm.n → ℤ) i < eFun prm i i
    rw [eFun_self]; norm_num

/-- `b i`, the witness `bK i` viewed as an element of `R_99 prm`. -/
noncomputable def b (i : Fin prm.n) : addValuationRing prm.v :=
  ⟨bK prm i, by
    rw [mem_addValuationRing_iff, v_bK]
    exact_mod_cast zero_le_e prm i⟩

/-- `truncFun j` applied to `e i`'s underlying function: `e i` if `i.val < j`, else `0`. -/
theorem truncFun_e (j : ℕ) (i : Fin prm.n) :
    truncFun prm j (eFun prm i) = if i.val < j then eFun prm i else 0 := by
  funext k
  by_cases hij : i.val < j
  · rw [ite_eq_left hij]
    change (if k.val < j then eFun prm i k else 0) = eFun prm i k
    by_cases hkj : k.val < j
    · rw [ite_eq_left hkj]
    · rw [ite_eq_right hkj]
      rw [eFun_of_ne prm i k (by rintro rfl; exact hkj hij)]
  · rw [ite_eq_right hij]
    change (if k.val < j then eFun prm i k else 0) = 0
    by_cases hkj : k.val < j
    · rw [ite_eq_left hkj, eFun_of_ne prm i k (by rintro rfl; exact hij hkj)]
    · rw [ite_eq_right hkj]

theorem w_b_ne_zero_iff (j : ℕ) (i : Fin prm.n) : w prm j (bK prm i) ≠ 0 ↔ i.val < j := by
  rw [w_apply, v_bK]
  show truncFunTop prm j (e prm i : WithTop (Lex (Fin prm.n → ℤ))) ≠ 0 ↔ _
  rw [truncFunTop_coe]
  by_cases hij : i.val < j
  · simp only [hij, iff_true]
    have heq : truncFunLex prm j (e prm i) = e prm i := by
      change truncFun prm j (eFun prm i) = eFun prm i
      rw [truncFun_e, ite_eq_left hij]
    rw [heq]
    intro h0
    have h1 : e prm i = (0 : Lex (Fin prm.n → ℤ)) := by exact_mod_cast h0
    have h2 := congrFun (toLex.injective h1) i
    change eFun prm i i = (0 : Fin prm.n → ℤ) i at h2
    rw [eFun_self] at h2
    norm_num at h2
  · simp only [hij, iff_false, not_not]
    have heq : truncFunLex prm j (e prm i) = 0 := by
      change truncFun prm j (eFun prm i) = 0
      rw [truncFun_e, ite_eq_right hij]
    rw [heq]
    exact_mod_cast rfl

/-- **`b j` witnesses the strict step `p j < p (j + 1)`**: `w (j+1) (b j) ≠ 0` (in `p (j+1)`) but
`w j (b j) = 0` (not in `p j`). -/
theorem p_lt_succ (j : ℕ) (hj : j < prm.n) : p prm j < p prm (j + 1) := by
  refine lt_of_le_of_ne (p_mono prm (Nat.le_succ j)) (fun heq => ?_)
  have hmem : b prm ⟨j, hj⟩ ∈ p prm (j + 1) := by
    rw [mem_p_iff]
    exact (w_b_ne_zero_iff prm (j + 1) ⟨j, hj⟩).mpr (by simp)
  rw [← heq] at hmem
  rw [mem_p_iff] at hmem
  have hz : w prm j (bK prm ⟨j, hj⟩) = 0 := by
    by_contra hne
    exact absurd ((w_b_ne_zero_iff prm j ⟨j, hj⟩).mp hne) (lt_irrefl j)
  exact hmem hz

/-- **`m ≤ height (p m)`, by induction on `m ≤ prm.n`.** -/
theorem le_height_p : ∀ m : ℕ, m ≤ prm.n → (m : ℕ∞) ≤ (p prm m).height
  | 0, _ => by simp
  | (m + 1), hm => by
      have hm' : m ≤ prm.n := Nat.le_of_succ_le hm
      have hlt : m < prm.n := Nat.lt_of_succ_le hm
      have ih := le_height_p m hm'
      have hstep := Ideal.height_add_one_le_of_lt_of_isPrime (p_lt_succ prm m hlt)
      calc ((m + 1 : ℕ) : ℕ∞) = (m : ℕ∞) + 1 := by push_cast; ring
        _ ≤ (p prm m).height + 1 := by gcongr
        _ ≤ (p prm (m + 1)).height := hstep

/-- **The lower bound: `n ≤ ringKrullDim (R_99 prm)`.** -/
theorem n_le_ringKrullDim : (prm.n : WithBot ℕ∞) ≤ ringKrullDim (addValuationRing prm.v) := by
  have h1 : (prm.n : ℕ∞) ≤ (p prm prm.n).height := le_height_p prm prm.n le_rfl
  have h2 : ((p prm prm.n).height : WithBot ℕ∞) ≤ ringKrullDim (addValuationRing prm.v) :=
    Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top (inferInstance))
  calc (prm.n : WithBot ℕ∞) = ((prm.n : ℕ∞) : WithBot ℕ∞) := rfl
    _ ≤ ((p prm prm.n).height : WithBot ℕ∞) := by exact_mod_cast h1
    _ ≤ ringKrullDim (addValuationRing prm.v) := h2

end LowerBound

/-! ### Upper bound: every prime is one of the `p j`

For a prime `P`, let `j` be the largest `j ≤ n` with `p j ≤ P`. If `P ⊄ p j` then `j < n` (as
`p n` is the maximal ideal) and there is `a ∈ P` whose value `ga` vanishes on coordinates `< j`.
Any `b ∈ p (j + 1) \ p j` has value `gb` vanishing on coordinates `< j` and `gb j > 0`, so
`v (b ^ m) = m • gb > ga` for `m = ga j + 1`; hence `a ∣ b ^ m`, `b ^ m ∈ P`, `b ∈ P`, i.e.
`p (j + 1) ≤ P`, contradicting maximality of `j`. So `j ↦ p j` exhausts `Spec R_99`, and a chain
of primes maps strictly monotonically into `{0, …, n}`. -/

section UpperBound

variable (prm : R_99.Param.{u})

/-- A lex-nonnegative vector vanishing below `j` is nonnegative at `j`. -/
theorem nonneg_at_of_nonneg {x : Fin prm.n → ℤ} (hx : (0 : Lex (Fin prm.n → ℤ)) ≤ toLex x)
    (j : Fin prm.n) (hlow : ∀ k : Fin prm.n, k < j → x k = 0) : 0 ≤ x j := by
  by_contra hneg
  push Not at hneg
  have hlt : toLex x < (0 : Lex (Fin prm.n → ℤ)) :=
    ⟨j, fun k hk => hlow k hk, hneg⟩
  exact absurd hx (not_le.mpr hlt)

theorem truncFunLex_eq_zero_iff (j : ℕ) (g : Lex (Fin prm.n → ℤ)) :
    truncFunLex prm j g = 0 ↔ ∀ k : Fin prm.n, k.val < j → ofLex g k = 0 := by
  constructor
  · intro h k hk
    have := congrFun (congrArg ofLex h) k
    change (if k.val < j then ofLex g k else 0) = 0 at this
    rwa [ite_eq_left hk] at this
  · intro h
    apply toLex.symm.injective
    funext k
    change (if k.val < j then ofLex g k else 0) = 0
    split_ifs with hk
    · exact h k hk
    · rfl

/-- For nonzero `a`, membership in `p j` via the value vector. -/
theorem mem_p_iff_coe (j : ℕ) (a : addValuationRing prm.v) (g : Lex (Fin prm.n → ℤ))
    (hg : prm.v (a : prm.K) = (g : WithTop (Lex (Fin prm.n → ℤ)))) :
    a ∈ p prm j ↔ ¬ ∀ k : Fin prm.n, k.val < j → ofLex g k = 0 := by
  rw [mem_p_iff, w_apply, hg, truncFunTop_coe, ← truncFunLex_eq_zero_iff]
  exact not_congr (by exact_mod_cast Iff.rfl)

theorem exists_coe_of_ne_zero {a : addValuationRing prm.v} (ha : a ≠ 0) :
    ∃ g : Lex (Fin prm.n → ℤ), prm.v (a : prm.K) = (g : WithTop (Lex (Fin prm.n → ℤ))) := by
  have hne : prm.v (a : prm.K) ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact fun h => ha (Subtype.ext h)
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp hne
  exact ⟨g, hg.symm⟩

theorem p_zero_le (P : Ideal (addValuationRing prm.v)) : p prm 0 ≤ P := by
  intro a ha
  by_cases ha0 : a = 0
  · rw [ha0]; exact P.zero_mem
  obtain ⟨g, hg⟩ := exists_coe_of_ne_zero prm ha0
  rw [mem_p_iff_coe prm 0 a g hg] at ha
  exact absurd (fun k hk => absurd hk (Nat.not_lt_zero _)) ha

theorem mem_p_n_of_not_isUnit (a : addValuationRing prm.v) (ha : ¬ IsUnit a) :
    a ∈ p prm prm.n := by
  by_cases ha0 : a = 0
  · rw [ha0]; exact (p prm prm.n).zero_mem
  obtain ⟨g, hg⟩ := exists_coe_of_ne_zero prm ha0
  rw [mem_p_iff_coe prm prm.n a g hg]
  intro h
  apply ha
  apply isUnit_of_val_eq_zero prm.v
  rw [hg]
  have : g = 0 := by
    apply toLex.symm.injective
    funext k
    exact h k k.isLt
  rw [this]; rfl

/-- **The key step**: if `a ∈ P \ p j` and `b ∈ p (j + 1) \ p j`, then `b ∈ P`. -/
theorem mem_of_mem_succ (P : Ideal (addValuationRing prm.v)) [P.IsPrime] (j : ℕ)
    (hj : j < prm.n) (a b : addValuationRing prm.v) (haP : a ∈ P) (ha : a ∉ p prm j)
    (hb1 : b ∈ p prm (j + 1)) (hb : b ∉ p prm j) : b ∈ P := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ (p prm j).zero_mem)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ (p prm j).zero_mem)
  obtain ⟨ga, hga⟩ := exists_coe_of_ne_zero prm ha0
  obtain ⟨gb, hgb⟩ := exists_coe_of_ne_zero prm hb0
  rw [mem_p_iff_coe prm j a ga hga, not_not] at ha
  rw [mem_p_iff_coe prm j b gb hgb, not_not] at hb
  rw [mem_p_iff_coe prm (j + 1) b gb hgb] at hb1
  set J : Fin prm.n := ⟨j, hj⟩
  have hbJ : ofLex gb J ≠ 0 := by
    intro h0
    apply hb1
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact hb k hk
    · have : k = J := Fin.ext hk
      rw [this]; exact h0
  have hnonneg : ∀ (x : addValuationRing prm.v) (g : Lex (Fin prm.n → ℤ)),
      prm.v (x : prm.K) = (g : WithTop _) → (0 : Lex (Fin prm.n → ℤ)) ≤ g := by
    intro x g hg
    have := x.property
    rw [mem_addValuationRing_iff, hg] at this
    exact_mod_cast this
  have haJ : 0 ≤ ofLex ga J :=
    nonneg_at_of_nonneg prm (x := ofLex ga) (hnonneg a ga hga) J (fun k hk => ha k hk)
  have hbJ' : 0 < ofLex gb J :=
    lt_of_le_of_ne (nonneg_at_of_nonneg prm (x := ofLex gb) (hnonneg b gb hgb) J
      (fun k hk => hb k hk)) (Ne.symm hbJ)
  set m : ℕ := (ofLex ga J).toNat + 1
  have hlt : ga < m • gb := by
    refine ⟨J, fun k hk => ?_, ?_⟩
    · change ofLex ga k = (m • ofLex gb) k
      rw [Pi.smul_apply, ha k hk, hb k hk, smul_zero]
    · change ofLex ga J < (m • ofLex gb) J
      rw [Pi.smul_apply, nsmul_eq_mul]
      have h1 : ofLex ga J < (m : ℤ) := by
        simp only [m]; push_cast; have := Int.self_le_toNat (ofLex ga J); omega
      have h2 : (m : ℤ) ≤ (m : ℤ) * ofLex gb J := by
        have : (0 : ℤ) ≤ m := by positivity
        nlinarith
      exact lt_of_lt_of_le h1 h2
  have hdvd : a ∣ b ^ m := by
    apply addValuationRing_dvd_of_le prm.v (fun h => ha0 (Subtype.ext h))
    have : ((b ^ m : addValuationRing prm.v) : prm.K) = (b : prm.K) ^ m := rfl
    rw [this, AddValuation.map_pow, hga, hgb, ← WithTop.coe_nsmul]
    exact_mod_cast hlt.le
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance m (Ideal.mem_of_dvd _ hdvd haP)

/-- **Every prime of `R_99` is one of the `p j`, `j ≤ n`.** -/
theorem exists_eq_p (P : Ideal (addValuationRing prm.v)) [hP : P.IsPrime] :
    ∃ j ≤ prm.n, P = p prm j := by
  classical
  set j := Nat.findGreatest (fun j => p prm j ≤ P) prm.n with hjdef
  have hjn : j ≤ prm.n := Nat.findGreatest_le _
  have hle : p prm j ≤ P :=
    Nat.findGreatest_spec (P := fun j => p prm j ≤ P) (Nat.zero_le _) (p_zero_le prm P)
  refine ⟨j, hjn, le_antisymm (fun a haP => ?_) hle⟩
  by_contra ha
  rcases hjn.lt_or_eq with hlt | heq
  · have hnot : ¬ p prm (j + 1) ≤ P :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self j) (Nat.succ_le_of_lt hlt)
    apply hnot
    intro b hb1
    by_cases hb : b ∈ p prm j
    · exact hle hb
    · exact mem_of_mem_succ prm P j hlt a b haP ha hb1 hb
  · apply ha
    rw [heq]
    exact mem_p_n_of_not_isUnit prm a (fun hu => hP.ne_top (P.eq_top_of_isUnit_mem haP hu))

/-- The index of a prime in the chain `p 0 < ⋯ < p n`. -/
noncomputable def primeIndex (P : PrimeSpectrum (addValuationRing prm.v)) : ℕ :=
  (exists_eq_p prm P.asIdeal).choose

theorem primeIndex_le (P : PrimeSpectrum (addValuationRing prm.v)) : primeIndex prm P ≤ prm.n :=
  (exists_eq_p prm P.asIdeal).choose_spec.1

theorem eq_p_primeIndex (P : PrimeSpectrum (addValuationRing prm.v)) :
    P.asIdeal = p prm (primeIndex prm P) :=
  (exists_eq_p prm P.asIdeal).choose_spec.2

theorem primeIndex_strictMono : StrictMono (primeIndex prm) := by
  intro P Q hPQ
  by_contra h
  push Not at h
  have : Q.asIdeal ≤ P.asIdeal := by
    rw [eq_p_primeIndex prm P, eq_p_primeIndex prm Q]; exact p_mono prm h
  exact absurd (lt_of_lt_of_le hPQ this) (lt_irrefl _)

/-- **The upper bound: `ringKrullDim (R_99 prm) ≤ n`.** -/
theorem ringKrullDim_le_n : ringKrullDim (addValuationRing prm.v) ≤ prm.n := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun s => ?_
  have h1 := LTSeries.head_add_length_le_nat (s.map _ (primeIndex_strictMono prm))
  have h2 : (s.map _ (primeIndex_strictMono prm)).last ≤ prm.n := primeIndex_le prm _
  have h3 : s.length ≤ prm.n := by
    have : (s.map _ (primeIndex_strictMono prm)).length = s.length := rfl
    omega
  exact_mod_cast h3

end UpperBound

end R_99.Dim

/-- **DART `DIM_000001` for `RING_000099` is `n`**: the lower bound is the explicit chain
`p 0 < p 1 < ⋯ < p n` (`R_99.Dim.n_le_ringKrullDim`); the upper bound is that every prime is one of
the `p j` (`R_99.Dim.exists_eq_p`), so chains of primes embed strictly monotonically into
`{0, …, n}` (`R_99.Dim.ringKrullDim_le_n`). -/
@[dart_ring_fact]
theorem R_99_krullDim_eq (prm : R_99.Param.{u}) : ringClassicalKrullDim (R_99 prm) = prm.n := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  unfold R_99
  exact le_antisymm (R_99.Dim.ringKrullDim_le_n prm) (R_99.Dim.n_le_ringKrullDim prm)

/-- The right-hand `DIM_000001` cell: `ringClassicalKrullDim` is left/right symmetric. -/
@[dart_ring_fact]
theorem R_99_krullDim_op_eq (prm : R_99.Param.{u}) :
    ringClassicalKrullDim (R_99 prm)ᵐᵒᵖ = prm.n := by
  rw [ringClassicalKrullDim_op]; exact R_99_krullDim_eq prm

/-- `RING_000099` is not an almost Dedekind domain: it is a valuation ring of Krull dimension
`n ≥ 2`, whereas an almost Dedekind domain has local DVR localizations (dimension `1`) or is a
field. -/
theorem R_99_not_P_153 (prm : R_99.Param.{u}) : ¬ P_153 (R_99 prm) := by
  have hdim : (2 : WithBot ℕ∞) ≤ ringKrullDim (R_99 prm) := by
    rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans (R_99_krullDim_eq _))]
    exact_mod_cast prm.one_lt_n
  dsimp [P_153]
  rintro ⟨_, _, hfield | hloc⟩
  · rw [ringKrullDim_eq_zero_of_isField hfield] at hdim
    exact absurd hdim (by decide)
  · have : PreValuationRing (R_99 prm) := preValuationRing_addValuationRing prm.v
    have : IsLocalRing (R_99 prm) := inferInstance
    let 𝔪 := IsLocalRing.maximalIdeal (R_99 prm)
    have hdvr := hloc 𝔪 inferInstance
    let e : R_99 prm ≃ₐ[R_99 prm] Localization.AtPrime 𝔪 :=
      IsLocalization.atUnits (R_99 prm) 𝔪.primeCompl (S := Localization.AtPrime 𝔪)
        (fun x hx => IsLocalRing.notMem_maximalIdeal.mp hx)
    have h1 := IsDiscreteValuationRing.ringKrullDim_eq_one (R := Localization.AtPrime 𝔪)
    rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv] at h1
    rw [h1] at hdim
    exact absurd hdim (by decide)

/-- DART `DIM_000004` (left) for `RING_000099`: **`2`**.  `R_99 prm` is a countable valuation
domain, hence semihereditary (`T_425`, `T_70`, `T_462`, `T_591`), so `gl.dim ≤ 2`; it is not almost
Dedekind, hence not Dedekind, hence not hereditary (`gl.dim ≥ 2`). -/
@[dart_ring_fact]
theorem R_99_globalDimension_eq (prm : R_99.Param.{u}) : globalDimension.{u} (R_99 prm) = 2 := by
  have : Countable (R_99 prm) := Cardinal.mk_le_aleph0_iff.mp (R_99_card_eq prm).le
  have h8 : P_8 (R_99 prm) := (inferInstance : IsDomain (R_99 prm))
  exact globalDimension_eq_two_of_countable_of_not_P_111
    (T_591 ⟨(T_462.mpr h8).1, T_70 (T_425.mpr (P_154_left_R_99 prm)).2⟩)
    (not_P_111_of_not_P_153 (R_99_not_P_153 prm))

end DartLean
