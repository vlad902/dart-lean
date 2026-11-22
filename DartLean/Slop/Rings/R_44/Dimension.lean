module

public import DartLean.Slop.Rings.R_44.P_82
public import DartLean.Slop.Rings.R_44.P_156
public import DartLean.Slop.Rings.R_44.LoopRightGlobalDim
public import DartLean.Slop.Rings.R_44.P_generated
public import DartLean.Slop.Socle.LoewyLeftovers
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

section

namespace R_44

/-- **`S` is the only prime two-sided ideal of `R_44`.**

`⊇`: the prime radical is the intersection of all primes, and `R_44_primeRadical_eq` computes it
to be `S`, so `S ≤ P`.

`⊆`: `R_44` is local with `S` as its set of nonunits (`isUnit_iff`), so a prime `P` — being
proper — cannot contain any element outside `S`: such an element is a unit, and a two-sided ideal
containing a unit is `⊤`. -/
theorem eq_Jideal_of_isPrimeIdeal {P : TwoSidedIdeal R_44} (hP : IsPrimeIdeal P) : P = Jideal := by
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · rw [mem_Jideal]
    by_contra hxJ
    obtain ⟨v, hv⟩ := isUnit_iff.mpr hxJ
    refine hP.1 (TwoSidedIdeal.one_mem_iff P |>.mp ?_)
    have : ((v⁻¹ : R_44ˣ) : R_44) * x ∈ P := P.mul_mem_left _ _ hx
    rwa [← hv, ← Units.val_mul, inv_mul_cancel, Units.val_one] at this
  · rw [mem_Jideal] at hx
    have hmem : x ∈ primeRadical R_44 := by
      rw [← SetLike.mem_coe, R_44_primeRadical_eq]; exact hx
    exact mem_primeRadical.mp hmem P hP

end R_44

end

/-- **DART's recorded cardinality `ℵ₀` for `RING_000044`.** -/
@[dart_ring_fact]
theorem R_44_card_eq : Cardinal.mk R_44 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 _

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000044`, Bass's right-perfect ring:
**`0`**, with DART's own reason *"The unique maximal ideal is a union of nilpotent ideals, and so
is clearly the only prime ideal."*

⚠ **This is *not* an instance of `T_544`** (`LOG_000544`, "Artinian on one side ⟹ Krull dimension
0"), even though it resembles `R_72`/`R_170`: DART itself records
`PROP_000063` (Artinian) as **false on both sides** for `RING_000044` — `S` is nil but not
nilpotent, which is exactly what makes Bass's ring right but not left perfect.  What replaces the
Artinian hypothesis is `R_44_primeRadical_eq` (DART's `SUBSET_000011`), the genuinely harder
statement that `S` consists of *strongly* nilpotent elements.

Since the prime two-sided ideals of `R_44` are exactly `{S}` (`eq_Jideal_of_isPrimeIdeal`), the
poset of primes is a nonempty subsingleton and `Order.krullDim_eq_zero` applies.  `R_44` is
noncommutative (`R_44_not_forall_mul_comm`), so `ringClassicalKrullDim` is the only available
formulation. -/
@[dart_ring_fact]
theorem R_44_krullDim_eq : ringClassicalKrullDim R_44 = 0 := by
  have hne : Nonempty {P : TwoSidedIdeal R_44 // IsPrimeIdeal P} :=
    ⟨⟨R_44.Jideal, R_44.isPrimeIdeal_Jideal⟩⟩
  have hss : Subsingleton {P : TwoSidedIdeal R_44 // IsPrimeIdeal P} :=
    ⟨fun P Q => Subtype.ext ((R_44.eq_Jideal_of_isPrimeIdeal P.property).trans
      (R_44.eq_Jideal_of_isPrimeIdeal Q.property).symm)⟩
  exact Order.krullDim_eq_zero

/-- The same on the right (DART records `DIM_000001` as `0` on both sides);
`ringClassicalKrullDim` is left/right symmetric. -/
@[dart_ring_fact]
theorem R_44_krullDim_op_eq : ringClassicalKrullDim R_44ᵐᵒᵖ = 0 := by
  rw [ringClassicalKrullDim_op]; exact R_44_krullDim_eq

/-! ## `DIM_000002` (composition length) for `RING_000044`: `∞` on both sides

DART records `PROP_000063` (Artinian) **false on both sides** for `RING_000044`, and the two sides
are refuted by genuinely different facts:

* **Left.** `R_44` is *not left perfect* (`not_P_82_left_R_44`: the index-order products
  `E_{0,1}·E_{1,2}⋯E_{n,n+1} = E_{0,n+1}` never vanish), and a left Artinian ring is left perfect.
* **Right.** The *right* socle of `R_44` is zero (`R_44_socle_op_eq` — DART's own
  reason, "left annihilator of the Jacobson radical is zero"), and a nontrivial ring with zero
  socle is not Artinian.

Note the Krull-dimension route is unavailable here: `R_44` has `ringClassicalKrullDim = 0`.
-/

/-- DART's `DIM_000002` (composition length) for `RING_000044`, **left** value: `∞`. -/
@[dart_ring_fact]
theorem R_44_length_eq : Module.length R_44 R_44 = ⊤ :=
  length_self_eq_top_of_not_P_82_left R_44.not_P_82_left_R_44

/-- DART's `DIM_000002` (composition length) for `RING_000044`, **right** value: `∞`. -/
@[dart_ring_fact]
theorem R_44_length_op_eq : Module.length R_44ᵐᵒᵖ R_44ᵐᵒᵖ = ⊤ :=
  length_self_eq_top (not_isArtinianRing_of_socle_eq_bot R_44_socle_op_eq)

namespace R_44

section

open Module (End)

/-- An element of `Vₖ` has zero coefficient in every position `≥ k`. -/
theorem Vlt_apply_eq_zero {k m : ℕ} (hkm : k ≤ m) {v : V_44} (hv : v ∈ Vlt k) : v m = 0 := by
  by_contra hm
  have hmem : m ∈ v.support := Finsupp.mem_support_iff.mpr hm
  have : m < k := (Finsupp.mem_supported ℚ v).mp hv hmem
  omega

/-- An element of `V₁` is a `ℚ`-multiple of `e₀`. -/
theorem Vlt_one_eq {v : V_44} (hv : v ∈ Vlt 1) : v = (v 0) • ev44 0 := by
  rw [ev44, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine Finsupp.ext fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk0 : ¬ (0 : ℕ) = k := by omega
    rw [Vlt_apply_eq_zero hk hv]
    simp [hk0]

/-- The **scalar part** of `x = c·1 + s ∈ R_44`, read off as the `(0,0)` entry. -/
noncomputable def sc (r : R_44) : ℚ := ((r : End ℚ V_44) (ev44 0)) 0

theorem coe_apply_ev_zero' {r : R_44} {c : ℚ} {s : End ℚ V_44} (hs : s ∈ S_44)
    (hr : (r : End ℚ V_44) = c • 1 + s) : (r : End ℚ V_44) (ev44 0) = c • ev44 0 := by
  have hs0 : s (ev44 0) = 0 := by
    have h := hs.1 0
    rwa [Vlt_zero, Submodule.mem_bot] at h
  rw [hr]
  simp [hs0]

theorem sc_eq {r : R_44} {c : ℚ} {s : End ℚ V_44} (hs : s ∈ S_44)
    (hr : (r : End ℚ V_44) = c • 1 + s) : sc r = c := by
  rw [sc, coe_apply_ev_zero' hs hr]
  simp [ev44]

theorem coe_apply_ev_zero (r : R_44) : (r : End ℚ V_44) (ev44 0) = sc r • ev44 0 := by
  obtain ⟨c, s, hs, hr⟩ := exists_repr r
  rw [sc_eq hs hr, coe_apply_ev_zero' hs hr]

/-- The `(0,1)` matrix entry of an element of `R_44`. -/
noncomputable def phi44 (a : R_44) : ℚ := ((a : End ℚ V_44) (ev44 1)) 0

theorem phi44_add (a b : R_44) : phi44 (a + b) = phi44 a + phi44 b := rfl

@[simp] theorem phi44_E01 : phi44 (E 0 1 : R_44) = 1 := by
  rw [phi44, coe_E (by omega : (0:ℕ) < 1), muMat_apply]
  simp [ev44]

/-- **Left multiplication only sees the scalar part on column `1` of `S`.** -/
theorem phi44_mul {r a : R_44} (ha : a ∈ J) : phi44 (r * a) = sc r * phi44 a := by
  have hv : (a : End ℚ V_44) (ev44 1) ∈ Vlt 1 := (mem_J_iff.mp ha).1 1
  have h1 : ((r * a : R_44) : End ℚ V_44) (ev44 1)
      = (r : End ℚ V_44) ((a : End ℚ V_44) (ev44 1)) := rfl
  rw [phi44, phi44, h1]
  conv_lhs => rw [Vlt_one_eq hv]
  rw [map_smul, coe_apply_ev_zero]
  simp [ev44, mul_comm]

/-- **Left multiplication only scales `E₀₁`.** -/
theorem mul_E01 (r : R_44) : r * (E 0 1 : R_44) = sc r • (E 0 1 : R_44) := by
  obtain ⟨c, s, hs, hr⟩ := exists_repr r
  refine R_44_coe_injective ?_
  change ((r * E 0 1 : R_44) : End ℚ V_44) = ((sc r • (E 0 1 : R_44) : R_44) : End ℚ V_44)
  have hl : ((r * E 0 1 : R_44) : End ℚ V_44) = (r : End ℚ V_44) * muMat 0 1 := by
    change (r : End ℚ V_44) * ((E 0 1 : R_44) : End ℚ V_44) = _
    rw [coe_E (by omega : (0:ℕ) < 1)]
  have hrt : ((sc r • (E 0 1 : R_44) : R_44) : End ℚ V_44) = sc r • muMat 0 1 := by
    change sc r • ((E 0 1 : R_44) : End ℚ V_44) = _
    rw [coe_E (by omega : (0:ℕ) < 1)]
  rw [hl, hrt, hr, add_mul, smul_mul_assoc, one_mul, S_44_mul_muMat_zero_one hs, add_zero,
    sc_eq hs hr]

end

section

-- Try `Submodule.smul` first for `SMul R_44 (RingHom.ker scHom)`: the default search order spends
-- more than the default `synthInstance.maxHeartbeats` on other routes before reaching it.
attribute [local instance 2000] Submodule.smul

open R_44.P156 in
/-- The "loop" data of `R_44` at `J = ker sc`: `E₀₁` (`J E₀₁ = 0`, `E₀₁ ∉ E₀₁ J`), and the
`(0,1)` entry `phi44`, which is left linear over `sc` on `J`. -/
theorem loop_data :
    ∃ (hv : scHom (E 0 1 : R_44) = 0), (∀ a, scHom a = 0 → a * (E 0 1 : R_44) = 0) ∧
      (∀ a, scHom a = 0 → (E 0 1 : R_44) * a ≠ E 0 1) ∧
      ∃ β : RingHom.ker scHom →+ ℚ,
        (∀ (r : R_44) (x : RingHom.ker scHom), β (r • x) = scHom r * β x) ∧
        β ⟨E 0 1, hv⟩ = 1 := by
  have hv : scHom (E 0 1 : R_44) = 0 := by
    change ((E 0 1 : R_44) : Module.End ℚ V_44) (ev44 0) 0 = 0
    rw [coe_E (by omega : (0:ℕ) < 1), muMat_ev]; simp
  refine ⟨hv, fun a ha => ?_, fun a ha h => ?_, ⟨⟨fun x => phi44 x.val, rfl⟩, fun x y => phi44_add x.val y.val⟩,
    fun r x => ?_, phi44_E01⟩
  · rw [mul_E01]; change R_44.P156.sc a = 0 at ha; rw [show
      R_44.sc a = R_44.P156.sc a from rfl, ha, zero_smul]
  · have haJ : a ∈ J := mem_J_of_sc_eq_zero ha
    have := congrArg phi44 h
    rw [phi44_mul haJ, phi44_E01, show R_44.sc (E 0 1 : R_44) = scHom (E 0 1) from rfl, hv,
      zero_mul] at this
    exact zero_ne_one this
  · have hxJ : x.val ∈ J := mem_J_of_sc_eq_zero x.property
    exact phi44_mul hxJ

end

end R_44

open R_44.P156 in
/-- **`DIM_000005` for `RING_000044`: weak global dimension `∞`.**  `E₀₁` spans a simple left
ideal `ℚ E₀₁ ≅ R ⧸ J` which the `(0,1)`-entry splits off `J`, and `R ⧸ J` is not flat because
`E₀₁ ∉ E₀₁ J` (`GlobalDimNonReduced.weakGlobalDim_eq_top_of_loop_char'`). -/
@[dart_ring_fact]
theorem R_44_weakGlobalDim_eq : weakGlobalDim R_44 = ⊤ := by
  obtain ⟨hv, hIv, hbase, β, hβ, hβv⟩ := R_44.loop_data
  exact GlobalDimNonReduced.weakGlobalDim_eq_top_of_loop_char' scHom
    (fun q => ⟨algebraMap ℚ R_44 q, sc_algebraMap q⟩) hv hIv hbase β hβ hβv

/-- **`DIM_000004` (left) for `RING_000044`: global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_44_globalDimension_eq : globalDimension.{0} R_44 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_44_weakGlobalDim_eq

section

open Module (End)

namespace R_44

/-- An element of `J(R)^k` lowers the filtration `V₀ ⊆ V₁ ⊆ ⋯` by `k`. -/
theorem map_Vlt_le_of_mem_jacobson_pow (k : ℕ) :
    ∀ a ∈ Ring.jacobson R_44 ^ k, ∀ m, (Vlt m).map (a : End ℚ V_44) ≤ Vlt (m - k) := by
  induction k with
  | zero => intro a _ m; simpa using map_Vlt_le_of_mem a m
  | succ k ih =>
    intro a ha m
    rw [Submodule.pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) (fun b c hb hc => ?_)
    · have hc' : c ∈ (Ring.jacobson R_44 : Set R_44) := hc
      rw [R_44_jacobson_eq] at hc'
      rintro _ ⟨v, hv, rfl⟩
      have h1 : (c : End ℚ V_44) v ∈ Vlt (m - 1) := map_Vlt_le_pred hc'.1 m ⟨v, hv, rfl⟩
      have h2 := ih b hb (m - 1) ⟨_, h1, rfl⟩
      rw [show m - 1 - k = m - (k + 1) by omega] at h2
      exact h2
    · rintro _ ⟨v, hv, rfl⟩
      exact Submodule.add_mem _ (hb ⟨v, hv, rfl⟩) (hc ⟨v, hv, rfl⟩)

/-- Each `x ∈ J(R_44)` is killed on the left by a power of `J(R_44)`: its range lies in some
`Vₙ`, and `J(R)ⁿ` maps `Vₙ` to `0`. -/
theorem exists_jacobson_pow_mul_eq_zero {x : R_44} (hx : x ∈ Ring.jacobson R_44) :
    ∃ k : ℕ, ∀ a ∈ Ring.jacobson R_44 ^ k, a * x = 0 := by
  have hx' : x ∈ (Ring.jacobson R_44 : Set R_44) := hx
  rw [R_44_jacobson_eq] at hx'
  obtain ⟨hx1, n, hn⟩ := mem_J_iff.mp hx'
  refine ⟨n, fun a ha => R_44_coe_injective (LinearMap.ext fun v => ?_)⟩
  have h1 : (x : End ℚ V_44) v ∈ Vlt n := range_le_Vlt hx1 hn ⟨v, rfl⟩
  have h2 := map_Vlt_le_of_mem_jacobson_pow n a ha n ⟨_, h1, rfl⟩
  rw [Nat.sub_self, Vlt_zero, Submodule.mem_bot] at h2
  exact h2

end R_44

/-- **Loewy length** of Bass's ring `R_44` (left): **`ω + 1`**.  `R_44` is local, `J = S` is not
nilpotent (`not_P_21_R_44`), so every finite Loewy layer `Lₖ = r.ann(Jᵏ)` is proper, but every
`x ∈ S` is killed by some `Jᵏ`, so `L_ω = S` and `L_{ω+1} = R`.  (The right cell is `∞`: `R_44`
is not right semi-Artinian.) -/
@[dart_ring_fact]
theorem R_44_loewyLength_eq :
    loewyLengthLeft R_44 = ((Ordinal.omega0 + 1 : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  have := isSemisimpleRing_quotient_jacobson_of_P_24 R_44.P_24_R_44
  exact loewyLengthLeft_eq_omega0_add_one
    (fun n h => not_P_21_R_44 ⟨n, by rwa [Submodule.zero_eq_bot]⟩)
    (fun _ hx => R_44.exists_jacobson_pow_mul_eq_zero hx)

end

open R_44.P156 in
/-- **`DIM_000004` (right) for `RING_000044`: global dimension `∞`.**  The left loop of
`R_44.loop_data` makes the character module `(R ⧸ J)⁺` a right module of infinite injective
dimension (`GlobalDimNonReduced.globalDimension_op_eq_top_of_loop_char'`); this is
`wgd R ≤ r.gl.dim R` in the loop case.  (There is no loop on the right: the right socle is `0`.) -/
@[dart_ring_fact]
theorem R_44_globalDimension_op_eq : globalDimension.{0} R_44ᵐᵒᵖ = ⊤ := by
  obtain ⟨hv, hIv, hbase, β, hβ, hβv⟩ := R_44.loop_data
  exact GlobalDimNonReduced.globalDimension_op_eq_top_of_loop_char' scHom
    (fun q => ⟨algebraMap ℚ R_44 q, sc_algebraMap q⟩) hv hIv hbase β hβ hβv

end DartLean
