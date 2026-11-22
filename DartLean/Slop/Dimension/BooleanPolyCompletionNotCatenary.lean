module

public import DartLean.Slop.Excellence.FieldExcellent
public import DartLean.Slop.Dimension.CatenaryChainBound
public import DartLean.Slop.Completion.AdicCompletionSection
public import Mathlib.Algebra.Field.ULift
public import DartLean.Slop.Products.PiIntegerRegularLocus

@[expose] public section

/-! # `(∏_ℕ 𝔽₂)[X]` is universally catenary, its `(X)`-adic completion is not catenary

* **Base.**  Over a ring `B` all of whose primes are maximal (e.g. a Boolean ring), every
  finite-type algebra `A` is catenary: comparable primes of `A` lie over the same (maximal) prime
  `𝔭` of `B`, the primes over `𝔭` form the up-set `Spec (A ⧸ 𝔭A)` of `Spec A`, and `A ⧸ 𝔭A` is of
  finite type over the field `B ⧸ 𝔭` (`isUniversallyCatenaryRing_of_forall_isMaximal`).  So
  `B = ∏_ℕ 𝔽₂` is universally catenary, and so is `B[X]`.
* **Completion.**  The `(X)`-adic completion of `B[X]` is `B⟦X⟧ = (∏_ℕ 𝔽₂)⟦X⟧`
  (`AdicCompletionSection.equiv`).  Fix a non-principal ultrafilter `𝒰` on `ℕ` and write
  `ord xₙ` for the `X`-adic order of the `n`-th coordinate series.  For `h : ℕ → ℕ` the set
  `Q h = {x | ∀ m, ord xₙ > m·h(n) for 𝒰-almost all n}` is a prime ideal (`ord` is additive),
  and `P₀ = {x | xₙ = 0 𝒰-a.e.} ⊊ Q (n^L) ⊊ Q (n^{L-1}) ⊊ ⋯ ⊊ Q (n⁰)` is a chain of length
  `L + 1` between two *fixed* primes, for every `L`.  Hence no saturated chain from `P₀` to
  `Q 1` bounds all chains, and `Spec B⟦X⟧` is not catenary
  (`not_isCatenaryOrder_of_unbounded_chains`).

This refutes `MP_13` for `P_131` (catenary) and `P_132` (universally catenary): the base ring
`B[X]` has both. -/

noncomputable section

namespace DartLean

universe u

/-! ### Universal catenarity over a zero-dimensional base -/

/-- **A ring all of whose primes are maximal is universally catenary.** -/
theorem isUniversallyCatenaryRing_of_forall_isMaximal {B : Type u} [CommRing B]
    (hB : ∀ p : Ideal B, p.IsPrime → p.IsMaximal) : IsUniversallyCatenaryRing B := by
  intro A _ _ hft
  let s : PrimeSpectrum B → Set (PrimeSpectrum A) := fun p =>
    {Q | RingHom.ker (Ideal.Quotient.mk (p.asIdeal.map (algebraMap B A))) ≤ Q.asIdeal}
  have hs : ∀ p Q, Q ∈ s p ↔ p.asIdeal ≤ Q.asIdeal.comap (algebraMap B A) := by
    intro p Q
    change RingHom.ker _ ≤ _ ↔ _
    rw [Ideal.mk_ker, Ideal.map_le_iff_le_comap]
  refine IsCatenaryOrder.of_cover s (fun Q => ⟨⟨Q.asIdeal.comap (algebraMap B A),
    Ideal.comap_isPrime _ _⟩, (hs _ _).mpr le_rfl⟩) ?_ ?_
  · intro p q x y hx hy hxy
    have hpmax := hB p.asIdeal p.isPrime
    have hqmax := hB q.asIdeal q.isPrime
    have hx' := (hs p x).mp hx
    have hy' := (hs q y).mp hy
    have hxp : x.asIdeal.comap (algebraMap B A) = p.asIdeal :=
      (hpmax.eq_of_le (Ideal.comap_isPrime (algebraMap B A) x.asIdeal).ne_top hx').symm
    have hyq : y.asIdeal.comap (algebraMap B A) = q.asIdeal :=
      (hqmax.eq_of_le (Ideal.comap_isPrime (algebraMap B A) y.asIdeal).ne_top hy').symm
    have hpq : p = q := by
      have hle : p.asIdeal ≤ q.asIdeal := by
        rw [← hxp, ← hyq]; exact Ideal.comap_mono hxy
      exact PrimeSpectrum.ext (hpmax.eq_of_le q.isPrime.ne_top hle)
    rw [hpq]
  · intro p
    have : p.asIdeal.IsMaximal := hB p.asIdeal p.isPrime
    let : Field (B ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    have hft' : Algebra.FiniteType (B ⧸ p.asIdeal) (A ⧸ p.asIdeal.map (algebraMap B A)) := by
      have : Algebra.FiniteType B (A ⧸ p.asIdeal.map (algebraMap B A)) :=
        Algebra.FiniteType.trans hft (Algebra.FiniteType.of_surjective
          (Ideal.Quotient.mkₐ A _) (Ideal.Quotient.mkₐ_surjective A _))
      exact Algebra.FiniteType.of_restrictScalars_finiteType B _ _
    exact IsCatenaryOrder.of_orderIso
      (specOrderIsoOfSurjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective)
      (isCatenaryOrder_of_finiteType_field _ hft')

namespace BoolPolyCompletion

/-- The field `𝔽₂`, lifted to universe `u`. -/
abbrev F : Type u := ULift.{u} (ZMod 2)

instance : Field F.{u} := inferInstance

instance : NoZeroDivisors F.{u} := IsDomain.to_noZeroDivisors _

/-- `B = ∏_ℕ 𝔽₂`. -/
abbrev B : Type u := ℕ → F

theorem mul_self_F (a : F) : a * a = a := by
  obtain ⟨a⟩ := a
  apply ULift.ext
  change a * a = a
  fin_cases a <;> rfl

theorem isMaximal_of_isPrime (p : Ideal B) (hp : p.IsPrime) : p.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h1),
    fun J x hpJ hx hxJ => ?_⟩
  have h0 : x * (x - 1) ∈ p := by
    have : x * (x - 1) = 0 := by
      funext n; simp [mul_sub, mul_self_F]
    rw [this]; exact p.zero_mem
  have h1 : x - 1 ∈ J := hpJ ((hp.mem_or_mem h0).resolve_left hx)
  have : (1 : B) = x - (x - 1) := by ring
  rw [this]; exact J.sub_mem hxJ h1

theorem P_132_B : P_132.left B.{u} :=
  ⟨inferInstance, isUniversallyCatenaryRing_of_forall_isMaximal isMaximal_of_isPrime⟩

/-! ### The completion is `B⟦X⟧` -/

open Polynomial in
/-- `AdicCompletion (X) B[X] ≃+* B⟦X⟧`. -/
def completionEquiv : AdicCompletion (Ideal.span {(X : B[X])}) B[X] ≃+* PowerSeries B :=
  AdicCompletionSection.equiv (φ := Polynomial.coeToPowerSeries.ringHom) (f := X)
    (by simp) (fun b => ⟨C b, by simp⟩) (fun a ha => by
      rw [Ideal.mem_span_singleton]
      apply Polynomial.X_dvd_iff.mpr
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using ha)

/-! ### `B⟦X⟧` is not catenary -/

/-- The `n`-th coordinate series. -/
def c (n : ℕ) : PowerSeries B →+* PowerSeries F :=
  PowerSeries.map (Pi.evalRingHom (fun _ : ℕ => F) n)

theorem eventually_ge (N : ℕ) : ∀ᶠ n in (DartLean.PiIntJ1.Uf : Filter ℕ), N ≤ n :=
  Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop N)

/-- `P₀ = {x | xₙ = 0 𝒰-a.e.}`. -/
def P0 : Ideal (PowerSeries B) where
  carrier := {x | ∀ᶠ n in (DartLean.PiIntJ1.Uf : Filter ℕ), c n x = 0}
  add_mem' ha hb := (ha.and hb).mono fun n h => by simp [h.1, h.2]
  zero_mem' := Filter.Eventually.of_forall fun n => by simp
  smul_mem' r _ ha := ha.mono fun n h => by simp [h]

instance P0_isPrime : P0.IsPrime where
  ne_top' h := by
    have : (1 : PowerSeries B) ∈ P0 := h ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := (this : ∀ᶠ n in (DartLean.PiIntJ1.Uf : Filter ℕ), c n 1 = 0).exists
    simp at hn
  mem_or_mem' {x y} h := by
    have : ∀ᶠ n in (DartLean.PiIntJ1.Uf : Filter ℕ), c n x = 0 ∨ c n y = 0 :=
      (h : ∀ᶠ n in (DartLean.PiIntJ1.Uf : Filter ℕ), c n (x * y) = 0).mono fun n hn => by
        rw [map_mul] at hn; exact mul_eq_zero.mp hn
    exact Ultrafilter.eventually_or.mp this

/-- `Q h = {x | ∀ m, ord xₙ > m·h(n) 𝒰-a.e.}`. -/
def Q (h : ℕ → ℕ) : Ideal (PowerSeries B) where
  carrier := {x | ∀ m : ℕ, ∀ᶠ n in (DartLean.PiIntJ1.Uf : Filter ℕ), ((m * h n : ℕ) : ℕ∞) < (c n x).order}
  add_mem' {a b} ha hb m := ((ha m).and (hb m)).mono fun n hn => by
    rw [map_add]
    exact lt_of_lt_of_le (lt_min hn.1 hn.2) (PowerSeries.min_order_le_order_add _ _)
  zero_mem' m := Filter.Eventually.of_forall fun n => by
    rw [map_zero, PowerSeries.order_zero]; exact ENat.natCast_lt_top _
  smul_mem' r {a} ha m := (ha m).mono fun n hn => by
    rw [smul_eq_mul, map_mul, PowerSeries.order_mul]
    exact lt_of_lt_of_le hn le_add_self

instance Q_isPrime (h : ℕ → ℕ) : (Q h).IsPrime where
  ne_top' hQ := by
    have : (1 : PowerSeries B) ∈ Q h := hQ ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := (this 0).exists
    simp at hn
  mem_or_mem' {x y} hxy := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hx, hy⟩ := hcon
    simp only [Q, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, not_forall] at hx hy
    obtain ⟨m₁, hm₁⟩ := hx
    obtain ⟨m₂, hm₂⟩ := hy
    rw [← Ultrafilter.eventually_not] at hm₁ hm₂
    obtain ⟨n, ⟨h1, h2⟩, h3⟩ := ((hm₁.and hm₂).and (hxy (m₁ + m₂))).exists
    rw [map_mul, PowerSeries.order_mul] at h3
    have := add_le_add (not_lt.mp h1) (not_lt.mp h2)
    push_cast at h3 this
    rw [add_mul] at h3
    exact absurd (lt_of_lt_of_le h3 this) (lt_irrefl _)

/-- A monomial in every coordinate: `wₙ = X^{h n}`. -/
def w (h : ℕ → ℕ) : PowerSeries B := PowerSeries.mk fun j n => if j = h n then 1 else 0

theorem c_w (h : ℕ → ℕ) (n : ℕ) : c n (w h) = PowerSeries.X ^ h n := by
  ext j
  simp [c, w, PowerSeries.coeff_map, PowerSeries.coeff_X_pow]

theorem order_c_w (h : ℕ → ℕ) (n : ℕ) : (c n (w h)).order = h n := by
  rw [c_w, PowerSeries.order_X_pow]

theorem P0_lt_Q (h : ℕ → ℕ) : P0 < Q h := by
  refine lt_of_le_of_ne (fun x hx m => hx.mono fun n hn => by
    rw [hn, PowerSeries.order_zero]; exact ENat.natCast_lt_top _) fun heq => ?_
  have hw : w (fun n => n * h n + 1) ∈ Q h := fun m => (eventually_ge m).mono fun n hn => by
    rw [order_c_w]
    exact_mod_cast Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hn)
  rw [← heq] at hw
  obtain ⟨n, hn⟩ := (hw : ∀ᶠ n in (DartLean.PiIntJ1.Uf : Filter ℕ), c n _ = 0).exists
  rw [c_w] at hn
  exact pow_ne_zero _ PowerSeries.X_ne_zero hn

theorem Q_lt_Q {h h' : ℕ → ℕ} (hh : ∀ m : ℕ, ∀ᶠ n in (DartLean.PiIntJ1.Uf : Filter ℕ), m * h' n < h n) :
    Q h < Q h' := by
  refine lt_of_le_of_ne (fun x hx m => ((hx m).and (hh 1)).mono fun n hn => ?_) fun heq => ?_
  · refine lt_of_le_of_lt ?_ hn.1
    exact_mod_cast Nat.mul_le_mul_left _ (by simpa using hn.2.le)
  · have hw : w h ∈ Q h' := fun m => (hh m).mono fun n hn => by
      rw [order_c_w]; exact_mod_cast hn
    rw [← heq] at hw
    obtain ⟨n, hn⟩ := (hw 1).exists
    rw [order_c_w] at hn
    simp at hn

theorem pow_step (j m : ℕ) : ∀ᶠ n in (DartLean.PiIntJ1.Uf : Filter ℕ), m * n ^ j < n ^ (j + 1) :=
  (eventually_ge (m + 1)).mono fun n hn => by
    rw [pow_succ]
    have : 0 < n ^ j := pow_pos (by omega) j
    nlinarith

/-- The chain `P₀ < Q(n^L) < ⋯ < Q(n⁰)`, as a function of the position. -/
def chainPt (L i : ℕ) : PrimeSpectrum (PowerSeries B.{u}) :=
  if i = 0 then ⟨P0, inferInstance⟩ else ⟨Q fun n => n ^ (L + 1 - i), inferInstance⟩

theorem chainPt_lt (L i : ℕ) (hi : i < L + 1) : chainPt.{u} L i < chainPt L (i + 1) := by
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
  rcases i with _ | i
  · simp only [chainPt, show (0 + 1 : ℕ) ≠ 0 by omega, ite_false]
    exact P0_lt_Q _
  · simp only [chainPt, show i + 1 ≠ 0 by omega, show i + 1 + 1 ≠ 0 by omega, ite_false]
    have : L + 1 - (i + 1) = (L + 1 - (i + 1 + 1)) + 1 := by omega
    rw [this]
    exact Q_lt_Q (pow_step _)

/-- The chain as an `LTSeries` of length `L + 1`. -/
def chain (L : ℕ) : LTSeries (PrimeSpectrum (PowerSeries B.{u})) where
  length := L + 1
  toFun i := chainPt L i
  step i := by simpa using chainPt_lt L i i.isLt

/-- **`(∏_ℕ 𝔽₂)⟦X⟧` is not catenary.** -/
theorem not_isCatenaryOrder : ¬ IsCatenaryOrder (PrimeSpectrum (PowerSeries B.{u})) :=
  not_isCatenaryOrder_of_unbounded_chains (p := chainPt 0 0)
    (q := ⟨Q fun n => n ^ 0, inferInstance⟩) fun L =>
    ⟨chain L, by simp [chain, RelSeries.head, chainPt], by
      simp [chain, RelSeries.last, chainPt], by simp [chain]⟩

theorem not_P_131_powerSeries : ¬ P_131.left (PowerSeries B.{u}) := by
  rintro ⟨_, hcat⟩
  exact not_isCatenaryOrder hcat

theorem not_P_131_completion :
    ¬ P_131.left (AdicCompletion (Ideal.span {(Polynomial.X : Polynomial B.{u})})
      (Polynomial B.{u})) := by
  rintro ⟨_, hcat⟩
  exact not_isCatenaryOrder
    (IsCatenaryOrder.of_orderIso (PrimeSpectrum.comapEquiv completionEquiv) hcat)

theorem span_X_ne_top : Ideal.span {(Polynomial.X : Polynomial B.{u})} ≠ ⊤ := by
  rw [Ne, Ideal.span_singleton_eq_top]
  exact Polynomial.not_isUnit_X

end BoolPolyCompletion

end DartLean
