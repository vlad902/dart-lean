module

public import DartLean.Slop.Rings.R_28.Members
public import DartLean.Slop.Rings.R_108.Properties
public import DartLean.Slop.OreExtension.DiffPolySolutions
public import DartLean.Slop.Socle.MaxRingPrincipal
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.Framework.StarChirality

@[expose] public section

namespace DartLean

universe u

/-! # Seed facts for the member `W1 = (ℚ(t), d/dt)` of `RING_000028`

`R = ℚ(t)[x; d/dt]` (`R_28.paramW1`, in `Members.lean`).  Already proved there: `R` is a
principal ideal domain on both sides (`P_65_left_R_28_paramW1`, `P_65_right_R_28_paramW1`),
countable (`P_149_R_28_paramW1`) and involutive (`P_163_R_28_paramW1`).  This file adds:

* `not_P_27_R_28_paramW1`: `R` does not have stable range 1 (`P_27` is symmetric, so unsided).
  With `a = x`, `b = 1 + x²`, `(-x) a + b = 1`, but `a + r b` has degree `≥ 1` and units have
  degree `0` (`DiffPoly.not_isStableRange1`, shared with `RING_000108`).
* `not_P_148_left_R_28_paramW1`, `not_P_148_right_R_28_paramW1`: `R` is not a max ring on either
  side.  This is Camillo's test (V. P. Camillo, *On some rings whose modules have maximal
  submodules*, Proc. Amer. Math. Soc. **50** (1975) 97–100, Proposition 2(a)) with `a = x`,
  `b = x − t`, mirrored to the left.

## Camillo's test (`R_28.not_P_148_left`)

Let `R` be a domain, `a, b ∈ R` with `ab` not a unit, and let `V = U ⧸ R` where
`U = lim→ (R --·ab--> R --·ab--> ⋯)` (morally `⋃ₙ R (ab)⁻ⁿ`).  Write `gₙ` for the image of `1`
from the `n`-th stage, so `ab • gₙ₊₁ = gₙ`, `g₀ = 0`, and `V ≠ 0` because `g₁ ∉ R g₀`.
If `P` is a maximal submodule of `V`, take `m` least with `gₘ ∉ P`; then `m ≥ 1`.  Either
`z = b gₘ ∉ P` with `a z ∈ P`, or `z = gₘ = a (b gₘ₊₁) ∉ P` with `b z ∈ P`.  In both cases
`z = s y ∉ P`, `s' z ∈ P`, and `y = r z + p` (`P` maximal) gives `(1 − s r) z ∈ P`.  So
`z ∈ P` as soon as `R s' + R (1 − s r) = R`.  Hence `R` is not a left max ring provided

  `R a + R (1 − b r) = R` and `R b + R (1 − a r) = R` for every `r`.

(Camillo's statement is that `R/Rab` or `R/Rba` is semisimple; the two displayed conditions are
exactly the failure of that, given that `R a`, `R b` are maximal.)

## The ring-specific input

For `R = K[x; d]`, `K` a field, let `ρ : R → End(K)` be the action by differential operators
(`x ↦ d`), and `σᵤ` the automorphism `x ↦ x + u`.  Every `s` is `q x + ρ(s)(1)`, so
`R (x − u) + R s = R` whenever `ρ(σᵤ s)(1) ≠ 0` (`DiffPoly.exists_comb`).  With `a = x`,
`b = x − t`, `f = ρ(r)(1)` resp. `f = ρ(σₜ r)(1)`, the two values are `1 − (f' − t f)` and
`1 − (f' + t f)`, and `f' ± t f = 1` has no solution in `ℚ(t)` (`ratDeriv_add_mul_ne_one`): a
pole of `f` would be a pole of `f'` of higher order, and for a polynomial `f ≠ 0` the term `t f`
has top degree.  (The solutions are `e^{±t²/2} ∫ e^{∓t²/2}`.)
-/

/-! ## Camillo's test -/

namespace R_28

open MaxRingPrincipal

variable {R : Type u} [Ring R]

/-- The step: `z = s • y ∉ P`, `s' • z ∈ P` and `R s' + R (1 − s r) = R` for all `r` contradict
maximality of `P`. -/
theorem false_of_step {M : Type*} [AddCommGroup M] [Module R M] {P : Submodule R M}
    (hP : IsCoatom P) {s s' : R} (h : ∀ r : R, ∃ c e : R, c * s' + e * (1 - s * r) = 1)
    {y z : M} (hzy : s • y = z) (hz : z ∉ P) (hs' : s' • z ∈ P) : False := by
  have hsup : Submodule.span R {z} ⊔ P = ⊤ :=
    hP.2 _ (lt_of_le_of_ne le_sup_right fun hcon => hz (by
      rw [hcon]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
  have hmem : y ∈ Submodule.span R {z} ⊔ P := by rw [hsup]; exact Submodule.mem_top
  obtain ⟨w, hw, p, hp, hsum⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
  obtain ⟨c, e, hce⟩ := h r
  have h1 : (1 - s * r) • z = s • p := by
    have hz' : z = s • (r • z) + s • p := by rw [← smul_add, hsum, hzy]
    rw [sub_smul, one_smul, mul_smul, sub_eq_iff_eq_add, add_comm]
    exact hz'
  apply hz
  have : z = c • (s' • z) + e • ((1 - s * r) • z) := by
    rw [smul_smul, smul_smul, ← add_smul, hce, one_smul]
  rw [this, h1]
  exact P.add_mem (P.smul_mem c hs') (P.smul_mem e (P.smul_mem s hp))

/-- **Camillo's test** (Proposition 2(a) of Camillo 1975, left-handed, in the form used here):
a domain with `a b` nonzero and not a unit,
`R a + R (1 − b r) = R` and `R b + R (1 − a r) = R` for every
`r`, is not a left max ring. -/
theorem not_P_148_left [IsDomain R] {a b : R} (hd0 : a * b ≠ 0) (hab : ¬ IsUnit (a * b))
    (h1 : ∀ r : R, ∃ c e : R, c * a + e * (1 - b * r) = 1)
    (h2 : ∀ r : R, ∃ c e : R, c * b + e * (1 - a * r) = 1) : ¬ P_148.left R := by
  intro hmax
  classical
  set N : Submodule R (Colim (a * b)) := Submodule.span R {Colim.gen (a * b) 0} with hN_def
  have hN : N ≠ ⊤ := by
    intro hN
    have hg1 : Colim.gen (a * b) 1 ∈ N := hN ▸ Submodule.mem_top
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 hg1
    have hx1 : x * (a * b) = 1 := by
      refine Colim.of_injective hd0 1 ?_
      rw [← Colim.smul_gen, ← Colim.smul_gen, mul_smul, Colim.smul_gen_succ, hx, one_smul]
    have hx2 : a * b * x = 1 := by
      have : (a * b * x - 1) * (a * b) = 0 := by
        rw [sub_mul, mul_assoc, hx1, mul_one, one_mul, sub_self]
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd0)
    exact hab ⟨⟨a * b, x, hx2, hx1⟩, rfl⟩
  have hnt : Nontrivial (Colim (a * b) ⧸ N) := Submodule.Quotient.nontrivial_iff.2 hN
  obtain ⟨P, hP⟩ := hmax (Colim (a * b) ⧸ N) hnt
  set g : ℕ → (Colim (a * b) ⧸ N) := fun n => N.mkQ (Colim.gen (a * b) n) with hg_def
  have hg0 : g 0 ∈ P := by
    have hz : g 0 = 0 := by
      simp only [hg_def, Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_span_singleton_self _)
    rw [hz]; exact P.zero_mem
  have hgs : ∀ n, (a * b) • g (n + 1) = g n := by
    intro n
    simp only [hg_def]
    rw [← map_smul, Colim.smul_gen_succ]
  have hspan : ∀ z : Colim (a * b) ⧸ N, ∃ (n : ℕ) (x : R), x • g n = z := by
    intro z
    obtain ⟨w, rfl⟩ := N.mkQ_surjective z
    obtain ⟨n, x, hx⟩ := Colim.exists_gen (a * b) w
    exact ⟨n, x, by simp only [hg_def]; rw [← map_smul, hx]⟩
  have hex : ∃ n, g n ∉ P := by
    by_contra hcon
    have hall : ∀ n, g n ∈ P := fun n => not_not.1 fun h => hcon ⟨n, h⟩
    refine hP.1 (eq_top_iff.2 fun z _ => ?_)
    obtain ⟨n, x, hx⟩ := hspan z
    exact hx ▸ P.smul_mem x (hall n)
  obtain ⟨n, hn, hlt⟩ : ∃ n, g n ∉ P ∧ ∀ k, k < n → g k ∈ P :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.1 (Nat.find_min hex hk)⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    cases n with
    | zero => exact absurd hg0 hn
    | succ m => exact ⟨m, rfl⟩
  have hgm : g m ∈ P := hlt m (Nat.lt_succ_self m)
  by_cases hb : b • g (m + 1) ∈ P
  · refine false_of_step hP h2 (y := b • g (m + 1 + 1)) ?_ hn hb
    rw [smul_smul, hgs]
  · refine false_of_step hP h1 (y := g (m + 1)) rfl hb ?_
    rw [smul_smul, hgs]
    exact hgm

end R_28

/-! ## `K[x; d]` over a field: the differential-operator action and the shifts `x ↦ x + u` -/

namespace DiffPoly

section Field

variable {K : Type u} [Field K] (d : RingDerivation K)


theorem actHY (a : K) : dEnd d * Module.toAddMonoidEnd K K a
    = Module.toAddMonoidEnd K K a * dEnd d + Module.toAddMonoidEnd K K (d a) :=
  AddMonoidHom.ext fun g => by
    change d (a * g) = a * d g + d a * g
    rw [d.leibniz]; ring

/-- `K[x; d]` acting on `K` by differential operators: `a ↦ (a * ·)`, `x ↦ d`. -/
noncomputable def ρ : DiffPoly d →+* AddMonoid.End K :=
  lift (Module.toAddMonoidEnd K K) (dEnd d) (actHY d)

theorem ρ_mul_apply (p q : DiffPoly d) (g : K) : ρ d (p * q) g = ρ d p (ρ d q g) := by
  rw [map_mul]; rfl

theorem ρ_sub_apply (p q : DiffPoly d) (g : K) : ρ d (p - q) g = ρ d p g - ρ d q g := by
  rw [map_sub]; rfl

theorem ρ_add_apply (p q : DiffPoly d) (g : K) : ρ d (p + q) g = ρ d p g + ρ d q g := by
  rw [map_add]; rfl

theorem ρ_one_apply (g : K) : ρ d 1 g = g := by
  rw [map_one]; rfl

theorem ρ_C_apply (a g : K) : ρ d (C d a) g = a * g := by
  rw [ρ, lift_C]; rfl

theorem ρ_X_apply (g : K) : ρ d (X d) g = d g := by
  rw [ρ, lift_X]; rfl

/-- Every `s` is `q x + ρ(s)(1)`. -/
theorem exists_eq_mul_X_add_C_ρ (s : DiffPoly d) : ∃ q, s = q * X d + C d (ρ d s 1) := by
  obtain ⟨q, hq⟩ := exists_eq_mul_X (d := d) (f := s - C d (coeff d s 0))
    (by rw [coeff_sub_eq, coeff_C, ite_eq_left_iff.2 (fun h => (h rfl).elim), sub_self])
  have hs : s = q * X d + C d (coeff d s 0) := by rw [← hq, sub_add_cancel]
  refine ⟨q, ?_⟩
  have hρ : ρ d s 1 = coeff d s 0 := by
    conv_lhs => rw [hs]
    rw [map_add]
    change ρ d (q * X d) 1 + ρ d (C d (coeff d s 0)) 1 = _
    rw [ρ_mul_apply, ρ_X_apply, RingDerivation.map_one,
      map_zero, ρ_C_apply, mul_one, zero_add]
  rw [hρ]; exact hs

theorem shiftHY (u a : K) :
    (X d + C d u) * C d a = C d a * (X d + C d u) + C d (d a) := by
  rw [add_mul, mul_add, X_mul_C, ← map_mul, ← map_mul, mul_comm]
  abel

/-- The automorphism `x ↦ x + u` of `K[x; d]`. -/
noncomputable def xShift (u : K) : DiffPoly d →+* DiffPoly d :=
  lift (C d) (X d + C d u) (shiftHY d u)

theorem xShift_C (u a : K) : xShift d u (C d a) = C d a := lift_C _ a

theorem xShift_X (u : K) : xShift d u (X d) = X d + C d u := lift_X _

theorem xShift_neg_xShift (u : K) (s : DiffPoly d) : xShift d (-u) (xShift d u s) = s := by
  have : (xShift d (-u)).comp (xShift d u) = RingHom.id _ := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, xShift_C, RingHom.id_apply]
    · simp only [RingHom.comp_apply, xShift_X, map_add, xShift_C, RingHom.id_apply, map_neg]
      abel
  exact congrArg (fun φ : DiffPoly d →+* DiffPoly d => φ s) this

/-- `R (x − u) + R s = R` as soon as `ρ(σᵤ s)(1) ≠ 0`, where `σᵤ : x ↦ x + u`. -/
theorem exists_comb (u : K) (s : DiffPoly d) (hne : ρ d (xShift d u s) 1 ≠ 0) :
    ∃ c e : DiffPoly d, c * (X d - C d u) + e * s = 1 := by
  obtain ⟨q, hq⟩ := exists_eq_mul_X_add_C_ρ d (xShift d u s)
  set g := ρ d (xShift d u s) 1
  have h := congrArg (xShift d (-u)) hq
  rw [xShift_neg_xShift, map_add, map_mul, xShift_X, xShift_C, map_neg, ← sub_eq_add_neg] at h
  have hg : C d g⁻¹ * C d g = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
  refine ⟨-(C d g⁻¹ * xShift d (-u) q), C d g⁻¹, ?_⟩
  rw [h, ← hg]
  noncomm_ring

end Field

end DiffPoly

/-! ## `f' + w f = 1` has no solution in `ℚ(t)` when `deg w ≥ 1` -/

namespace R_28

section

attribute [local instance 2000] Ring.toIntAlgebra

open Polynomial in
theorem ratDeriv_algebraMap (p : ℚ[X]) :
    ratDeriv (algebraMap ℚ[X] (RatFunc ℚ) p) = algebraMap ℚ[X] (RatFunc ℚ) (derivative p) := by
  rw [ratDeriv, derivLocalization_algebraMap]; rfl

end

open Polynomial in
/-- **`f' + w f = 1` has no rational solution** for a polynomial `w` of degree `≥ 1`: writing
`f = p / q` in lowest terms, `q ∣ p q'` forces `q' = 0`, and then `q = p' + w p` has degree
`deg w + deg p ≥ 1`. -/
theorem ratDeriv_add_mul_ne_one {w : ℚ[X]} (hw : 1 ≤ w.natDegree) (f : RatFunc ℚ) :
    ratDeriv f + algebraMap ℚ[X] (RatFunc ℚ) w * f ≠ 1 := by
  intro hf
  set p := f.num with hp_def
  set q := f.denom with hq_def
  have hq0 : q ≠ 0 := f.denom_ne_zero
  have hQ0 : algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 := RatFunc.algebraMap_ne_zero hq0
  have hfq : algebraMap ℚ[X] (RatFunc ℚ) p = f * algebraMap ℚ[X] (RatFunc ℚ) q :=
    (div_eq_iff hQ0).1 f.num_div_denom
  have hD : ratDeriv (algebraMap ℚ[X] (RatFunc ℚ) p)
      = ratDeriv f * algebraMap ℚ[X] (RatFunc ℚ) q
        + f * ratDeriv (algebraMap ℚ[X] (RatFunc ℚ) q) := by
    rw [hfq]; exact ratRingDeriv.leibniz f _
  rw [ratDeriv_algebraMap, ratDeriv_algebraMap] at hD
  have key : p * derivative q + q ^ 2 - w * p * q - derivative p * q = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    simp only [map_sub, map_add, map_mul, map_pow, map_zero]
    linear_combination -(algebraMap ℚ[X] (RatFunc ℚ) q) * hD
      - (algebraMap ℚ[X] (RatFunc ℚ) q) ^ 2 * hf
      + (algebraMap ℚ[X] (RatFunc ℚ) (derivative q)
        - algebraMap ℚ[X] (RatFunc ℚ) w * algebraMap ℚ[X] (RatFunc ℚ) q) * hfq
  have hdvd : q ∣ derivative q * p :=
    ⟨derivative p + w * p - q, by linear_combination key⟩
  have hdq : q ∣ derivative q :=
    (f.isCoprime_num_denom.symm).dvd_of_dvd_mul_right hdvd
  have hq' : derivative q = 0 := by
    by_contra h
    have h1 := natDegree_le_of_dvd hdq h
    have h2 : q.natDegree ≠ 0 := fun h0 => h (derivative_of_natDegree_zero h0)
    have h3 := natDegree_derivative_lt h2
    omega
  have hqdeg : q.natDegree = 0 := derivative_eq_zero.1 hq'
  have hqe : q = derivative p + w * p := by
    have : q * (q - (derivative p + w * p)) = 0 := by
      rw [hq', mul_zero, zero_add] at key; linear_combination key
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hq0)
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, derivative_zero, mul_zero, add_zero] at hqe
    exact hq0 hqe
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hwp : (w * p).natDegree = w.natDegree + p.natDegree := natDegree_mul hw0 hp0
  have hlt : (derivative p).natDegree < (w * p).natDegree := by
    have := natDegree_derivative_le p
    omega
  rw [hqe, natDegree_add_eq_right_of_natDegree_lt hlt, hwp] at hqdeg
  omega

end R_28


/-! ## The seed facts for `W1` -/

theorem R_28.witDeriv_add_mul_ne_one {w : Polynomial ℚ} (hw : 1 ≤ w.natDegree) (F : R_28.Wit.{u}) :
    R_28.witDeriv.{u} F + ULift.up (algebraMap (Polynomial ℚ) (RatFunc ℚ) w) * F ≠ 1 := fun h =>
  R_28.ratDeriv_add_mul_ne_one hw F.down (congrArg ULift.down h)

/-- **`ℚ(t)[x; d/dt]` does not have stable range 1** (`PROP_000027`). -/
theorem not_P_27_R_28_paramW1 : ¬ P_27 (R_28 R_28.paramW1.{u}) :=
  DiffPoly.not_isStableRange1 (d := R_28.witDeriv.{u})

open DiffPoly in
/-- **`ℚ(t)[x; d/dt]` is not a left max ring** (`PROP_000148`): Camillo's test with `a = x`,
`b = x − t`. -/
theorem not_P_148_left_R_28_paramW1 : ¬ P_148.left (R_28 R_28.paramW1.{u}) := by
  let d := R_28.witDeriv.{u}
  change ¬ P_148.left (DiffPoly d)
  have : IsDomain (DiffPoly d) := DiffPoly.isDomain
  set t : R_28.Wit.{u} := ULift.up RatFunc.X with ht
  have hX1 : DegLe d (X d) 1 := by simpa using degLe_X_pow (d := d) 1
  have hXc : coeff d (X d) 1 = 1 := by simpa using coeff_X_pow_self (d := d) 1
  have hb1 : DegLe d (X d - C d t) 1 := by
    rw [sub_eq_add_neg]
    exact degLe_add hX1 (degLe_neg (degLe_mono (degLe_C t) (Nat.zero_le 1)))
  have hbc : coeff d (X d - C d t) 1 = 1 := by
    rw [coeff_sub_eq, hXc, coeff_C]; simp
  have hb0 : X d - C d t ≠ 0 := fun h => by
    rw [h] at hbc
    exact one_ne_zero (hbc.symm.trans (by rfl))
  have hd0 : X d * (X d - C d t) ≠ 0 := mul_ne_zero X_ne_zero hb0
  have hab : ¬ IsUnit (X d * (X d - C d t)) := fun hu => by
    have := eq_zero_of_isUnit hu (degLe_mul hX1 hb1)
      (by rw [coeff_mul_top hX1 hb1, hXc, hbc, one_mul]; exact one_ne_zero)
    omega
  refine R_28.not_P_148_left hd0 hab (fun r => ?_) (fun r => ?_)
  · have hne : ρ d (xShift d 0 (1 - (X d - C d t) * r)) 1 ≠ 0 := by
      intro h0
      apply R_28.witDeriv_add_mul_ne_one (w := -Polynomial.X) (by simp) (ρ d (xShift d 0 r) 1)
      rw [map_sub (xShift d 0), map_one (xShift d 0), map_mul (xShift d 0), map_sub (xShift d 0),
        xShift_X, xShift_C, ρ_sub_apply,
        ρ_one_apply, ρ_mul_apply, ρ_sub_apply, ρ_add_apply, ρ_X_apply, ρ_C_apply, ρ_C_apply]
        at h0
      have : ULift.up (algebraMap (Polynomial ℚ) (RatFunc ℚ) (-Polynomial.X)) = -t := by
        rw [map_neg, RatFunc.algebraMap_X]; rfl
      rw [this]
      linear_combination -h0
    obtain ⟨c, e, h⟩ := exists_comb d 0 _ hne
    rw [map_zero, sub_zero] at h
    exact ⟨c, e, h⟩
  · have hne : ρ d (xShift d t (1 - X d * r)) 1 ≠ 0 := by
      intro h0
      apply R_28.witDeriv_add_mul_ne_one (w := Polynomial.X) (by simp) (ρ d (xShift d t r) 1)
      rw [map_sub (xShift d t), map_one (xShift d t), map_mul (xShift d t), xShift_X, ρ_sub_apply,
        ρ_one_apply, ρ_mul_apply,
        ρ_add_apply, ρ_X_apply, ρ_C_apply] at h0
      have : ULift.up (algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) = t := by
        rw [RatFunc.algebraMap_X]
      rw [this]
      linear_combination -h0
    exact exists_comb d t _ hne

/-- **`ℚ(t)[x; d/dt]` is not a right max ring** (`PROP_000148`), via the involution
`a ↦ a`, `x ↦ −x`. -/
theorem not_P_148_right_R_28_paramW1 : ¬ P_148.right (R_28 R_28.paramW1.{u}) := by
  obtain ⟨st⟩ := P_163_R_28_paramW1.{u}
  exact RingProperty.not_right_of_starRing st not_P_148_left_R_28_paramW1

end DartLean
