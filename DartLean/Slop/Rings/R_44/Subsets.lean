module

public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.Rings.R_44.P_23
public import DartLean.Slop.Rings.R_44.LeftSocle
public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Ring
public import DartLean.Slop.Rings.R_44.Socle

@[expose] public section

namespace DartLean

open Module (End)

/-- **DART's `SUBSET_000001` (and `SUBSET_000010`, `SUBSET_000011`)**: the Jacobson radical of
`RING_000044` is `S`, so `S` is also its unique maximal ideal and its prime radical. -/
@[dart_ring_fact]
theorem R_44_jacobson_eq : (Ring.jacobson R_44 : Set R_44) = R_44.J := by
  ext x
  rw [SetLike.mem_coe, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  constructor
  · intro h
    by_contra hxJ
    obtain ⟨c, s, hs, hx⟩ := R_44.exists_repr x
    have hc : c ≠ 0 := fun hc0 => hxJ ((R_44.mem_J_iff_coeff_eq_zero hs hx).mpr hc0)
    have hy := h (algebraMap ℚ R_44 (-c⁻¹))
    have hA : ((algebraMap ℚ R_44 (-c⁻¹) : R_44) : End ℚ V_44)
        = (-c⁻¹) • (1 : End ℚ V_44) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    have hmem : (1 : R_44) + algebraMap ℚ R_44 (-c⁻¹) * x ∈ R_44.J := by
      rw [R_44.mem_J_iff]
      have hval : (((1 : R_44) + algebraMap ℚ R_44 (-c⁻¹) * x : R_44) : End ℚ V_44)
          = (-c⁻¹) • s := by
        change (1 : End ℚ V_44)
          + ((algebraMap ℚ R_44 (-c⁻¹) : R_44) : End ℚ V_44) * (x : End ℚ V_44) = _
        rw [hA, hx, smul_mul_assoc, one_mul, smul_add, smul_smul, neg_mul,
          inv_mul_cancel₀ hc, neg_smul, one_smul]
        abel
      rw [hval]
      exact Submodule.smul_mem _ _ hs
    exact absurd hy (fun hu => (R_44.isUnit_iff.mp hu) hmem)
  · intro hx y
    refine IsNilpotent.isUnit_one_add (R_44.isNilpotent_of_mem_J ?_)
    rw [R_44.mem_J_iff]
    change (y : End ℚ V_44) * (x : End ℚ V_44) ∈ S_44
    obtain ⟨c, s, hs, hy⟩ := R_44.exists_repr y
    rw [hy, add_mul]
    refine Submodule.add_mem _ ?_ (S_44.mul_mem hs hx)
    rw [smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ _ hx

namespace R_44

/-- Elements of `J = S` lie in the Jacobson radical (`R_44_jacobson_eq`). -/
theorem mem_jacobson_of_mem_J {y : R_44} (hy : y ∈ J) : y ∈ Ring.jacobson R_44 := by
  have h : y ∈ (Ring.jacobson R_44 : Set R_44) := by rw [R_44_jacobson_eq]; exact hy
  exact h

/-! # DART's `SUBSET_000011` (prime radical) for `RING_000044`, Bass's right-perfect ring

DART records the prime radical of `R = ℚ·1 + S` as `S`, the same set it records for the Jacobson
radical, the nilpotents, the zero divisors and the unique maximal ideal.

**The easy argument does not work here.**  `S` is nil but *not* nilpotent (that is exactly why
Bass's ring is right but not left perfect), and a nil ideal need only lie in the **upper**
nilradical — the prime radical contains only the *strongly* nilpotent elements.  So `S ≤ Nil_*`
has to be proved via the filtration `Vlt 0 ⊆ Vlt 1 ⊆ ⋯` that Lam uses for nilness, run one level
at a time:

* every `y ∈ S` with all columns `≥ N` zero maps `Vₘ` into `V_{m-1}` (`map_Vlt_le_pred`) and
  kills `e_j` for `j ≥ N`;
* every `r ∈ R` maps `Vₘ` into `Vₘ` (`map_Vlt_le_of_mem`, since `r = c·1 + s`);
* so the sandwiching `y ↦ y r y` **doubles** the drop, and after `⌈log₂ N⌉` doublings the
  element maps `V_{j+1}` into `V₀ = 0` for every `j < N` and kills `e_j` for `j ≥ N`, i.e. it is
  `0`.

That is `SNil x n` in the sense of `DartLean/Slop/Radicals/PrimeRadical.lean`, and
`mem_primeRadical_of_filtration` turns it into membership in every prime ideal.

The reverse inclusion is immediate: `S` is itself a prime two-sided ideal, because its complement
is exactly the units (`isUnit_iff`) and a product of units is a unit. -/

/-! ### `S` as a two-sided ideal, and its primeness -/

/-- DART's `S`, bundled as a two-sided ideal of `R_44`. -/
noncomputable def Jideal : TwoSidedIdeal R_44 :=
  TwoSidedIdeal.mk' J
    (by simp [J])
    (fun {a b} ha hb => by
      have : ((a : End ℚ V_44) + (b : End ℚ V_44)) ∈ S_44 := Submodule.add_mem _ ha hb
      exact this)
    (fun {a} ha => by
      have : (-(a : End ℚ V_44)) ∈ S_44 := Submodule.neg_mem _ ha
      exact this)
    (fun {x y} hy => by
      obtain ⟨c, s, hs, hx⟩ := exists_repr x
      have hxy : ((x * y : R_44) : End ℚ V_44) = c • (y : End ℚ V_44) + s * (y : End ℚ V_44) := by
        change (x : End ℚ V_44) * (y : End ℚ V_44) = _
        rw [hx, add_mul, smul_mul_assoc, one_mul]
      have : ((x * y : R_44) : End ℚ V_44) ∈ S_44 := by
        rw [hxy]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hy) (S_44.mul_mem hs hy)
      exact this)
    (fun {x y} hx => by
      obtain ⟨c, s, hs, hy⟩ := exists_repr y
      have hxy : ((x * y : R_44) : End ℚ V_44) = c • (x : End ℚ V_44) + (x : End ℚ V_44) * s := by
        change (x : End ℚ V_44) * (y : End ℚ V_44) = _
        rw [hy, mul_add, mul_smul_comm, mul_one]
      have : ((x * y : R_44) : End ℚ V_44) ∈ S_44 := by
        rw [hxy]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (S_44.mul_mem hx hs)
      exact this)

@[simp] theorem mem_Jideal {x : R_44} : x ∈ Jideal ↔ x ∈ J := by
  rw [Jideal, TwoSidedIdeal.mem_mk']

/-- **`S` is a prime two-sided ideal**: its complement is the unit group (`isUnit_iff`), so if
`a, b ∉ S` then `a * 1 * b` is a unit and hence not in `S`. -/
theorem isPrimeIdeal_Jideal : IsPrimeIdeal Jideal := by
  refine ⟨fun htop => ?_, fun a b hab => ?_⟩
  · have h1 : (1 : R_44) ∈ Jideal := htop ▸ TwoSidedIdeal.mem_top (x := (1 : R_44))
    exact (isUnit_iff.mp isUnit_one) (mem_Jideal.mp h1)
  · by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    have hua : IsUnit a := isUnit_iff.mpr fun h => ha (mem_Jideal.mpr h)
    have hub : IsUnit b := isUnit_iff.mpr fun h => hb (mem_Jideal.mpr h)
    have h1 := hab 1
    rw [mul_one] at h1
    exact (isUnit_iff.mp (hua.mul hub)) (mem_Jideal.mp h1)

/-! ### The filtration -/

/-- Every element of `R = ℚ·1 + S` preserves each `Vₘ`. -/
theorem map_Vlt_le_of_mem (r : R_44) (m : ℕ) : (Vlt m).map (r : End ℚ V_44) ≤ Vlt m := by
  obtain ⟨c, s, hs, hr⟩ := exists_repr r
  rintro _ ⟨v, hv, rfl⟩
  have hval : (r : End ℚ V_44) v = c • v + s v := by rw [hr]; simp
  rw [hval]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv) (map_Vlt_le hs.1 m ⟨v, hv, rfl⟩)

/-- The `k`-th layer of the filtration attached to a bound `N` on the nonzero columns: the
elements of `R` that drop the `V`-filtration by `k` and kill every `e_j` with `j ≥ N`. -/
def Layer (N : ℕ) (k : ℕ) : Set R_44 :=
  {y | (∀ m, (Vlt m).map (y : End ℚ V_44) ≤ Vlt (m - k)) ∧
       (∀ j, N ≤ j → (y : End ℚ V_44) (ev44 j) = 0)}

theorem layer_mul (N k l : ℕ) (a : R_44) (ha : a ∈ Layer N k) (r : R_44) (b : R_44)
    (hb : b ∈ Layer N l) : a * r * b ∈ Layer N (k + l) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  constructor
  · intro m
    rintro _ ⟨v, hv, rfl⟩
    have hcoe : ((a * r * b : R_44) : End ℚ V_44) v
        = (a : End ℚ V_44) ((r : End ℚ V_44) ((b : End ℚ V_44) v)) := rfl
    rw [hcoe]
    have h1 : (b : End ℚ V_44) v ∈ Vlt (m - l) := hb1 m ⟨v, hv, rfl⟩
    have h2 : (r : End ℚ V_44) ((b : End ℚ V_44) v) ∈ Vlt (m - l) :=
      map_Vlt_le_of_mem r (m - l) ⟨_, h1, rfl⟩
    have h3 : (a : End ℚ V_44) ((r : End ℚ V_44) ((b : End ℚ V_44) v)) ∈ Vlt (m - l - k) :=
      ha1 (m - l) ⟨_, h2, rfl⟩
    have he : m - l - k = m - (k + l) := by omega
    rwa [he] at h3
  · intro j hj
    have hcoe : ((a * r * b : R_44) : End ℚ V_44) (ev44 j)
        = (a : End ℚ V_44) ((r : End ℚ V_44) ((b : End ℚ V_44) (ev44 j))) := rfl
    rw [hcoe, hb2 j hj, map_zero, map_zero]

theorem layer_eq_zero (N : ℕ) {m : ℕ} (hm : N ≤ m) {y : R_44} (hy : y ∈ Layer N m) : y = 0 := by
  obtain ⟨hy1, hy2⟩ := hy
  have hzero : ∀ j : ℕ, (y : End ℚ V_44) (ev44 j) = 0 := by
    intro j
    rcases lt_or_ge j N with hj | hj
    · have hmem : (y : End ℚ V_44) (ev44 j) ∈ Vlt (j + 1 - m) :=
        hy1 (j + 1) ⟨ev44 j, ev_mem_Vlt (Nat.lt_succ_self j), rfl⟩
      have he : j + 1 - m = 0 := by omega
      rw [he, Vlt_zero, Submodule.mem_bot] at hmem
      exact hmem
    · exact hy2 j hj
  refine R_44_coe_injective ?_
  change (y : End ℚ V_44) = ((0 : R_44) : End ℚ V_44)
  have h0 : ((0 : R_44) : End ℚ V_44) = 0 := rfl
  rw [h0]
  refine LinearMap.ext_on top_eq_span_ev.symm ?_
  rintro _ ⟨j, rfl⟩
  rw [hzero j]
  rfl

/-! ### The prime radical -/

/-- **DART's `SUBSET_000011` for `RING_000044`**: the prime radical is `S`. -/
@[dart_ring_fact]
theorem R_44_primeRadical_eq : (primeRadical R_44 : Set R_44) = J := by
  ext x
  simp only [SetLike.mem_coe]
  constructor
  · intro hx
    exact mem_Jideal.mp (mem_primeRadical.mp hx Jideal isPrimeIdeal_Jideal)
  · intro hx
    obtain ⟨hx1, N, hN⟩ := mem_J_iff.mp hx
    refine mem_primeRadical_of_filtration (A := Layer N) (M := N)
      (fun k l a ha r b hb => layer_mul N k l a ha r b hb)
      (fun m hm a ha => layer_eq_zero N hm ha) ?_
    exact ⟨fun m => map_Vlt_le_pred hx1 m, hN⟩

/-! ### The unique maximal ideal (`SUBSET_000010`)

`R_44` is local (`P_23_R_44`) but **noncommutative**, so Mathlib's `IsLocalRing.maximalIdeal`
(a `CommSemiring`-only definition) does not apply.  Its unique maximal *left* ideal is the ideal
of nonunits, `DartLean.IsLocalRing.nonunitsIdeal` (`DartLean/Slop/Radicals/LocalRingBasic.lean`:
`eq_nonunitsIdeal_of_isMaximal`), and here the nonunits are exactly `S` by `isUnit_iff`. -/

/-- **DART's `SUBSET_000010` for `RING_000044`**: the unique maximal (left) ideal of
`R = ℚ·1 + S` is `S`. -/
instance instIsLocalRing_44 : IsLocalRing R_44 := P_23_R_44

@[dart_ring_fact]
theorem R_44_maximalIdeal_eq : (IsLocalRing.nonunitsIdeal R_44 : Set R_44) = J := by
  ext x
  rw [SetLike.mem_coe, IsLocalRing.mem_nonunitsIdeal, isUnit_iff, not_not]

end R_44

/-- **DART's `Right socle = {0}` for `RING_000044`** — equivalently `PROP_000100`
`has_on_right = false`.  The socle is annihilated by the Jacobson radical, which here is `S`,
and only `0` annihilates `S` on the left (`R_44.eq_zero_of_mul_J_eq_zero`). -/
@[dart_ring_fact]
theorem R_44_socle_op_eq : Ring.socle (R_44ᵐᵒᵖ) = ⊥ := by
  refine eq_bot_iff.mpr fun X hX => Submodule.mem_bot _ |>.mpr ?_
  have hunop : X.unop = 0 := by
    refine R_44.eq_zero_of_mul_J_eq_zero fun y hy => ?_
    have hjac : MulOpposite.op y ∈ Ring.jacobson (R_44ᵐᵒᵖ) :=
      TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (R_44.mem_jacobson_of_mem_J hy)
    have h0 := jacobson_mul_socle_eq_zero hjac hX
    have h1 := congrArg MulOpposite.unop h0
    simpa using h1
  exact MulOpposite.unop_injective (by simpa using hunop)

/-- **DART's `SUBSET_000002` for `RING_000044`**: `Units = R ∖ S`. -/
@[dart_ring_fact]
theorem R_44_units_eq : units R_44 = (R_44.J)ᶜ := by
  ext x
  exact R_44.isUnit_iff

/-- **DART's `SUBSET_000003`**: `Nilpotents = S`. -/
@[dart_ring_fact]
theorem R_44_nilpotents_eq : nilpotents R_44 = R_44.J := by
  ext x
  refine ⟨fun hx => ?_, fun hx => R_44.isNilpotent_of_mem_J hx⟩
  by_contra hxJ
  obtain ⟨n, hn⟩ := hx
  exact not_isUnit_zero (hn ▸ (R_44.isUnit_iff.mpr hxJ).pow n)

/-- **DART's `SUBSET_000009`**: `Zero divisors = S`. -/
@[dart_ring_fact]
theorem R_44_zeroDivisors_eq : zeroDivisors R_44 = R_44.J := by
  ext x
  constructor
  · intro hx
    by_contra hxJ
    exact hx (IsUnit.mem_nonZeroDivisors (R_44.isUnit_iff.mpr hxJ))
  · intro hx hmem
    obtain ⟨m, hm⟩ := R_44.isNilpotent_of_mem_J hx
    have hzero : (0 : R_44) ∈ nonZeroDivisors R_44 := by
      have hp : x ^ m ∈ nonZeroDivisors R_44 := pow_mem hmem m
      rwa [hm] at hp
    exact one_ne_zero ((mem_nonZeroDivisors_iff.mp hzero).2 1 (mul_zero 1))

/-- **DART's `SUBSET_000004`**: `Idempotents = {0, 1}`. -/
@[dart_ring_fact]
theorem R_44_idempotents_eq : idempotents R_44 = {0, 1} := by
  ext e
  constructor
  · intro hemem
    have he : IsIdempotentElem e := hemem
    by_cases hu : IsUnit e
    · right
      obtain ⟨v, rfl⟩ := hu
      have h1 : (↑v⁻¹ : R_44) * ((v : R_44) * (v : R_44)) = (↑v⁻¹ : R_44) * (v : R_44) :=
        congrArg (fun z : R_44 => (↑v⁻¹ : R_44) * z) he.eq
      rw [← mul_assoc, v.inv_mul, one_mul] at h1
      exact h1
    · left
      have hJ : e ∈ R_44.J := by
        by_contra h
        exact hu (R_44.isUnit_iff.mpr h)
      obtain ⟨n, hn⟩ := R_44.isNilpotent_of_mem_J hJ
      cases n with
      | zero =>
        rw [pow_zero] at hn
        exact absurd hn one_ne_zero
      | succ m =>
        rw [← he.pow_succ_eq m]
        exact hn
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-- **DART's `SUBSET_000008` (left socle) for `RING_000044`**: the left socle is exactly the set of
elements of `S` that are nonzero only on the top row. -/
@[dart_ring_fact]
theorem R_44_socle_eq : (Ring.socle R_44 : Set R_44) = R_44.topRow := by
  ext x
  rw [SetLike.mem_coe]
  constructor
  · intro hx
    -- every entry of `x` in a row `j ≥ 1` vanishes
    have hrow : ∀ k, (x : Module.End ℚ V_44) (ev44 k) ∈ Vlt 1 := by
      intro k
      rw [Vlt, Finsupp.mem_supported]
      intro j hj
      simp only [Set.mem_ofPred_eq]
      by_contra hcon
      have hj1 : 0 < j := by omega
      have hE : (R_44.E 0 j : R_44) ∈ R_44.J := by
        rw [R_44.mem_J_iff, R_44.coe_E hj1]
        exact muMat_mem_S_44 hj1
      have h0 := jacobson_mul_socle_eq_zero (R_44.mem_jacobson_of_mem_J hE) hx
      have h1 : muMat 0 j * (x : Module.End ℚ V_44) = 0 := by
        have := congrArg (fun y : R_44 => (y : Module.End ℚ V_44)) h0
        simpa [R_44.coe_E hj1] using this
      have h2 : muMat 0 j ((x : Module.End ℚ V_44) (ev44 k)) = 0 := by
        have h := congrArg (fun f : Module.End ℚ V_44 => f (ev44 k)) h1
        simpa [mul_apply_eq_comp] using h
      rw [R_44.muMat_apply] at h2
      exact (Finsupp.mem_support_iff.mp hj) (Finsupp.single_eq_zero.mp h2)
    obtain ⟨c, s, hs, hxr⟩ := R_44.exists_repr x
    have hc : c = 0 := by
      have h1 := hrow 1
      rw [Vlt, Finsupp.mem_supported] at h1
      have hx1 : ((x : Module.End ℚ V_44) (ev44 1)) 1 = 0 := by
        by_contra hne
        have := h1 (Finsupp.mem_support_iff.mpr hne)
        simp only [Set.mem_ofPred_eq] at this
        omega
      have hs1 : (s (ev44 1)) 1 = 0 := by
        have h := hs.1 1
        rw [Vlt, Finsupp.mem_supported] at h
        by_contra hne
        have := h (Finsupp.mem_support_iff.mpr hne)
        simp only [Set.mem_ofPred_eq] at this
        omega
      rw [hxr] at hx1
      simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hs1, add_zero] at hx1
      simpa [ev44] using hx1
    subst hc
    refine ⟨?_, hrow⟩
    rw [hxr]
    simpa using hs
  · rintro ⟨hxS, hrow⟩
    obtain ⟨hup, n, hn⟩ := hxS
    set lam : ℕ → ℚ := fun k => ((x : Module.End ℚ V_44) (ev44 k)) 0 with hlamdef
    have hval : ∀ k, (x : Module.End ℚ V_44) (ev44 k) = lam k • ev44 0 := by
      intro k
      have h := hrow k
      rw [Vlt, Finsupp.mem_supported] at h
      ext m
      by_cases hm : m = 0
      · subst hm
        simp [hlamdef, ev44]
      · have hns : m ∉ ((x : Module.End ℚ V_44) (ev44 k)).support := by
          intro hmem
          have := h hmem
          simp only [Set.mem_ofPred_eq] at this
          omega
        rw [Finsupp.notMem_support_iff.mp hns]
        simp [ev44, Ne.symm hm]
    have hlam0 : lam 0 = 0 := by
      have h0 := hup 0
      rw [Vlt_zero, Submodule.mem_bot] at h0
      simp [hlamdef, h0]
    have hlamn : ∀ k, n ≤ k → lam k = 0 := by
      intro k hk
      simp [hlamdef, hn k hk]
    have hsum : (x : Module.End ℚ V_44)
        = ∑ k ∈ Finset.Ico 1 n, lam k • muMat 0 k := by
      refine End_ext_ev fun m => ?_
      rw [hval m]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, muMat_ev]
      rw [Finset.sum_congr rfl (fun k _ => by
        rw [show (if m = k then ev44 0 else 0) = (if k = m then ev44 0 else 0) from by
          by_cases h : m = k
          · simp [h]
          · simp [h, Ne.symm h]])]
      simp only [smul_ite, smul_zero]
      rw [Finset.sum_ite_eq' (Finset.Ico 1 n) m (fun k => lam k • ev44 0)]
      by_cases hmem : m ∈ Finset.Ico 1 n
      · simp [hmem]
      · rw [ite_eq_right hmem]
        rw [Finset.mem_Ico] at hmem
        have : lam m = 0 := by
          rcases Nat.eq_zero_or_pos m with rfl | hm1
          · exact hlam0
          · exact hlamn m (by omega)
        rw [this, zero_smul]
    have hco : ((∑ k ∈ Finset.Ico 1 n, lam k • (R_44.E 0 k : R_44) : R_44) :
          Module.End ℚ V_44)
        = ∑ k ∈ Finset.Ico 1 n, lam k • muMat 0 k := by
      have hstep : ((∑ k ∈ Finset.Ico 1 n, lam k • (R_44.E 0 k : R_44) : R_44) :
            Module.End ℚ V_44)
          = ∑ k ∈ Finset.Ico 1 n, lam k • ((R_44.E 0 k : R_44) : Module.End ℚ V_44) := by
        simp
      rw [hstep]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [R_44.coe_E (Finset.mem_Ico.mp hk).1]
    have hxeq : x = ∑ k ∈ Finset.Ico 1 n, lam k • (R_44.E 0 k : R_44) :=
      Subtype.ext (hsum.trans hco.symm)
    rw [hxeq]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (R_44.E_zero_mem_socle k)

/-! ### The left singular ideal: the top row again

The left socle (the top row) is essential, so the left singular ideal is its right annihilator
(`mem_singularIdeal_iff_of_isEssential_socle`): the elements whose rows `≥ 1` vanish, i.e. the top
row itself. -/

namespace R_44

/-- An element whose rows `≥ 1` vanish has every column a multiple of `e₀`. -/
theorem apply_ev_eq_of_rows {x : R_44} (hrow : ∀ k, (x : Module.End ℚ V_44) (ev44 k) ∈ Vlt 1)
    (k : ℕ) : (x : Module.End ℚ V_44) (ev44 k) = ((x : Module.End ℚ V_44) (ev44 k)) 0 • ev44 0 := by
  have h := hrow k
  rw [Vlt, Finsupp.mem_supported] at h
  ext m
  by_cases hm : m = 0
  · subst hm
    simp [ev44]
  · have hns : m ∉ ((x : Module.End ℚ V_44) (ev44 k)).support := by
      intro hmem
      have := h hmem
      simp only [Set.mem_ofPred_eq] at this
      omega
    rw [Finsupp.notMem_support_iff.mp hns]
    simp [ev44, Ne.symm hm]

/-- An element whose rows `≥ 1` vanish lies on the top row: its scalar part is `0`, read off at
the diagonal entry `(1, 1)`. -/
theorem mem_topRow_of_rows {x : R_44} (hrow : ∀ k, (x : Module.End ℚ V_44) (ev44 k) ∈ Vlt 1) :
    x ∈ topRow := by
  obtain ⟨c, s, hs, hxr⟩ := exists_repr x
  have hc : c = 0 := by
    have h1 := hrow 1
    rw [Vlt, Finsupp.mem_supported] at h1
    have hx1 : ((x : Module.End ℚ V_44) (ev44 1)) 1 = 0 := by
      by_contra hne
      have := h1 (Finsupp.mem_support_iff.mpr hne)
      simp only [Set.mem_ofPred_eq] at this
      omega
    have hs1 : (s (ev44 1)) 1 = 0 := by
      have h := hs.1 1
      rw [Vlt, Finsupp.mem_supported] at h
      by_contra hne
      have := h (Finsupp.mem_support_iff.mpr hne)
      simp only [Set.mem_ofPred_eq] at this
      omega
    rw [hxr] at hx1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hs1, add_zero] at hx1
    simpa [ev44] using hx1
  subst hc
  refine ⟨?_, hrow⟩
  rw [hxr]
  simpa using hs

/-- `E₀ⱼ x = 0` for all `j ≥ 1` says the rows `≥ 1` of `x` vanish. -/
theorem rows_of_E_mul_eq_zero {x : R_44} (h : ∀ j, 0 < j → E 0 j * x = 0) (k : ℕ) :
    (x : Module.End ℚ V_44) (ev44 k) ∈ Vlt 1 := by
  rw [Vlt, Finsupp.mem_supported]
  intro j hj
  simp only [Set.mem_ofPred_eq]
  by_contra hcon
  have hj1 : 0 < j := by omega
  have h1 : muMat 0 j * (x : Module.End ℚ V_44) = 0 := by
    have := congrArg (fun y : R_44 => (y : Module.End ℚ V_44)) (h j hj1)
    simpa [R_44.coe_E hj1] using this
  have h2 : muMat 0 j ((x : Module.End ℚ V_44) (ev44 k)) = 0 := by
    have h := congrArg (fun f : Module.End ℚ V_44 => f (ev44 k)) h1
    simpa [mul_apply_eq_comp] using h
  rw [R_44.muMat_apply] at h2
  exact (Finsupp.mem_support_iff.mp hj) (Finsupp.single_eq_zero.mp h2)

theorem mem_socle_of_rows {x : R_44} (hrow : ∀ k, (x : Module.End ℚ V_44) (ev44 k) ∈ Vlt 1) :
    x ∈ Ring.socle R_44 := by
  rw [← SetLike.mem_coe, R_44_socle_eq]
  exact mem_topRow_of_rows hrow

/-- **The left socle of `R_44` is essential**: a nonzero `y` either lies on the top row already,
or has a nonzero entry in some row `j ≥ 1`, which `E₀ⱼ` moves to a nonzero top-row element. -/
theorem isEssential_socle : IsEssential (Ring.socle R_44) := by
  intro I hI hbot
  obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  by_cases hrow : ∀ k, (y : Module.End ℚ V_44) (ev44 k) ∈ Vlt 1
  · have hmem : y ∈ Ring.socle R_44 ⊓ I := ⟨mem_socle_of_rows hrow, hyI⟩
    rw [hbot] at hmem
    exact hy0 ((Submodule.mem_bot _).mp hmem)
  push Not at hrow
  obtain ⟨k, hk⟩ := hrow
  rw [Vlt, Finsupp.mem_supported, Set.not_subset] at hk
  obtain ⟨j, hj, hj1⟩ := hk
  simp only [Set.mem_ofPred_eq, not_lt] at hj1
  have hj0 : 0 < j := hj1
  set a := E 0 j * y with ha
  have hacoe : ∀ v, (a : Module.End ℚ V_44) v = Finsupp.single 0 ((y : Module.End ℚ V_44) v j) := by
    intro v
    change ((E 0 j : R_44) : Module.End ℚ V_44) ((y : Module.End ℚ V_44) v) = _
    rw [R_44.coe_E hj0, R_44.muMat_apply]
  have ha0 : a ≠ 0 := by
    intro h
    have := hacoe (ev44 k)
    rw [h] at this
    exact (Finsupp.mem_support_iff.mp hj) (Finsupp.single_eq_zero.mp this.symm)
  have hasoc : a ∈ Ring.socle R_44 := mem_socle_of_rows fun m => by
    rw [hacoe, Vlt, Finsupp.mem_supported]
    intro i hi
    have : i = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hi)
    simp [this]
  have hmem : a ∈ Ring.socle R_44 ⊓ I := ⟨hasoc, Ideal.mul_mem_left I _ hyI⟩
  rw [hbot] at hmem
  exact ha0 ((Submodule.mem_bot _).mp hmem)

end R_44

/-- **`SUB_6` (left singular ideal) for `RING_000044`**: the top row, which is also the left
socle.  The socle is essential, so `Z(_R R)` is its right annihilator; `E₀ⱼ x = 0` for all `j ≥ 1`
forces `x` onto the top row, and the top row is killed by `S ⊇ topRow` since `S e₀ = 0`. -/
@[dart_ring_fact]
theorem R_44_singularIdeal_eq : (singularIdeal R_44 : Set R_44) = R_44.topRow := by
  ext x
  rw [SetLike.mem_coe, mem_singularIdeal_iff_of_isEssential_socle R_44.isEssential_socle]
  constructor
  · intro h
    exact R_44.mem_topRow_of_rows (R_44.rows_of_E_mul_eq_zero fun j _ =>
      h _ (R_44.E_zero_mem_socle j))
  · intro hx s hs
    rw [← SetLike.mem_coe, R_44_socle_eq] at hs
    have hs0 : (s : Module.End ℚ V_44) (ev44 0) = 0 := by
      have h := hs.1.1 0
      rwa [Vlt_zero, Submodule.mem_bot] at h
    refine R_44_coe_injective (End_ext_ev fun k => ?_)
    change (s : Module.End ℚ V_44) ((x : Module.End ℚ V_44) (ev44 k)) = 0
    rw [R_44.apply_ev_eq_of_rows hx.2 k, map_smul, hs0, smul_zero]

end DartLean
