module

public import DartLean.Slop.Products.UltrafilterPiPrime
public import DartLean.Slop.CommutativeAlgebra.CuspSubalgebra
public import DartLean.Slop.Products.PiBooleanProducts
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import DartLean.Slop.RingProperties.P_138.Def

@[expose] public section

universe u

/- `Sr`/`Pr`/`Aq` below form a tower of subalgebras, products and quotients; instance search has
to postpone a `CommSemiring` goal or two while elaborating `algebraMap Aq (FractionRing Aq)`.
This is the standard remedy. -/

namespace DartLean

/-!
# An infinite product of cusps has a finite-type domain quotient that is not N-1

The engine of the `MP_6` (arbitrary products) refutation for `PROP_000139` (universally Japanese),
Fix `𝔽₂` and, for `i ∈ ℕ`, the *multiplicity-`mᵢ` cusp* `Sᵢ = 𝔽₂ + X^{mᵢ}·𝔽₂[X]` with
`mᵢ = 2ⁱ` (`DartLean/Slop/CommutativeAlgebra/CuspSubalgebra.lean`).  Each `Sᵢ` is a finite-type `𝔽₂`-algebra and a
domain, hence **universally Japanese** (`P_139_Sr`, via `P_139_of_field` and
`P139.universallyJapanese_of_finiteType`).  Let `𝒰` be a non-principal ultrafilter on `ℕ` and

  `A := (∏ᵢ Sᵢ) ⧸ nilGerm 𝒰`,

the ultraproduct.  It is a domain and a quotient of `∏ᵢ Sᵢ`, hence a **finite-type domain
`∏ᵢSᵢ`-algebra** — exactly what `PROP_000139` quantifies over.  We show `A` is not even N-1: the
integral closure of `A` in `Frac A` is not a finite `A`-module.

**The witnesses.**  Write `y = [X^{mᵢ}]` (the conductor) and, for `n ∈ ℕ`,

  `bₙ = [X^{mᵢ + cₙᵢ}] / y`,  `cₙᵢ = 2^{i - (n+1)}`,

so `bₙ` "is" `[X^{cₙᵢ}]`, an element of `Frac A` with `bₙ^{2^{n+1}} = [X^{2^{n+1}cₙᵢ}] ∈ A`
(because `2^{n+1}·2^{i-(n+1)} ≥ 2ⁱ`).  So every `bₙ` is integral over `A`.

**Why they cannot be squeezed into finitely many module generators.**  Two facts:

1. `y·A' ⊆ 𝔮` where `𝔮 = [X^{mᵢ}·𝔽₂[X]]` is the conductor germ ideal and `A'` is the integral
   closure (`exists_mem_cond`).  This is the only place integral closedness of `𝔽₂[X]` is used
   (`dvd_of_monic_relation`): an integral `x = a/s` has `sᵢ ∣ aᵢ` coordinatewise, so `y·x` is
   represented by `X^{mᵢ}·(aᵢ/sᵢ)`, visibly in `𝔮`.
2. Every element of `∏ᵢSᵢ` is `(a constant in 𝔽₂) + (an element of 𝔮)` — the defining property of
   the cusp, `Cusp.sub_C_dvd_of_mem_cusp`, transported through the ultrafilter (the constant is
   `𝒰`-constant because `𝔽₂` is **finite**).

If `A' = Σ_{l<m} A·xₗ`, then writing `bₙ = Σₗ aₗ xₗ` and splitting each `aₗ = εₗ + zₗ` gives
`y·bₙ ≡ Σₗ εₗ·(y·xₗ)  (mod 𝔮²)`, with `εₗ ∈ 𝔽₂`.  There are only `2^m` possible vectors `ε` and
infinitely many `n`, so two of them agree and `y·(bₙ - bₙ') ∈ 𝔮²`.  But `y·(bₙ - bₙ')` is
`[X^{mᵢ+cₙᵢ} - X^{mᵢ+cₙ'ᵢ}]`, whose order is `mᵢ + min(cₙᵢ, cₙ'ᵢ) < 2mᵢ` for almost all `i`, so it
is *not* in `𝔮² ⊆ [X^{2mᵢ}·𝔽₂[X]]`.  Contradiction.

No Łoś theorem, no `Filter.Germ`, and no ultraproduct *ring* is constructed: everything happens
among ideals of `∏ᵢSᵢ` and its quotient, using the germ-ideal calculus of
`DartLean/Slop/Products/UltrafilterPiPrime.lean`.
-/

namespace R_100104

open Filter UPi Polynomial

/-! ## The standing family -/

/-- The base field `𝔽₂`, in `Type u`.  Finiteness is used exactly once, in the pigeonhole. -/
abbrev Kf : Type u := F2Witness.{u}

/-- The index type `ℕ`, in `Type u`. -/
abbrev Ix : Type u := ULift.{u} ℕ

/-- The multiplicity of the `i`-th cusp, `2ⁱ`: chosen so that every exponent computation below is
about powers of two. -/
def mlt (i : Ix.{u}) : ℕ := 2 ^ i.down

theorem mlt_pos (i : Ix.{u}) : 0 < mlt i := pow_pos (by norm_num) _

/-- The `i`-th factor `Sᵢ = 𝔽₂ + X^{mᵢ}·𝔽₂[X]`.  Deliberately a `def` rather than an `abbrev`:
instance search must not unfold it into `Algebra.adjoin`, or every downstream `CommSemiring`
goal blows up. -/
def Sr (i : Ix.{u}) : Type u := ↥(Cusp.cusp Kf.{u} (mlt i))

noncomputable instance (i : Ix.{u}) : CommRing (Sr.{u} i) :=
  inferInstanceAs (CommRing ↥(Cusp.cusp Kf.{u} (mlt i)))

instance (i : Ix.{u}) : IsDomain (Sr.{u} i) :=
  inferInstanceAs (IsDomain ↥(Cusp.cusp Kf.{u} (mlt i)))

noncomputable instance (i : Ix.{u}) : Algebra Kf.{u} (Sr.{u} i) :=
  inferInstanceAs (Algebra Kf.{u} ↥(Cusp.cusp Kf.{u} (mlt i)))

instance (i : Ix.{u}) : Algebra.FiniteType Kf.{u} (Sr.{u} i) :=
  inferInstanceAs (Algebra.FiniteType Kf.{u} ↥(Cusp.cusp Kf.{u} (mlt i)))

/-- The inclusion `Sᵢ ↪ 𝔽₂[X]`. -/
noncomputable def srVal (i : Ix.{u}) : Sr.{u} i →+* Kf.{u}[X] :=
  (Cusp.cusp Kf.{u} (mlt i)).val.toRingHom

theorem srVal_injective (i : Ix.{u}) : Function.Injective (srVal.{u} i) :=
  fun _ _ h => Subtype.ext h

theorem srVal_mem (i : Ix.{u}) (z : Sr.{u} i) : srVal i z ∈ Cusp.cusp Kf.{u} (mlt i) :=
  Subtype.property (p := fun p => p ∈ Cusp.cusp Kf.{u} (mlt i)) z

/-- The standing product `∏_{i ∈ ℕ} Sᵢ`. -/
abbrev Pr : Type u := ∀ i : Ix.{u}, Sr.{u} i

/-- A fixed non-principal ultrafilter on the index set. -/
noncomputable def Uf : Ultrafilter Ix.{u} := hyperfilter Ix.{u}

/-- Cofinite tails are `𝒰`-large — the only use of non-principality. -/
theorem tail_mem_Uf (n : ℕ) : {i : Ix.{u} | n ≤ i.down} ∈ Uf.{u} := by
  have hfin : {i : Ix.{u} | i.down < n}.Finite := by
    refine Set.Finite.subset ((Set.finite_Iio n).image ULift.up) ?_
    intro i hi
    exact ⟨i.down, hi, rfl⟩
  have h := hfin.compl_mem_hyperfilter
  have he : {i : Ix.{u} | i.down < n}ᶜ = {i : Ix.{u} | n ≤ i.down} := by
    ext i; simp
  rwa [he] at h

/-- Reading off the `i`-th coordinate of an element of `∏ᵢSᵢ` as a polynomial. -/
noncomputable def cf (i : Ix.{u}) : Pr.{u} →+* Kf.{u}[X] := (srVal i).comp (Pi.evalRingHom _ i)

theorem cf_apply (i : Ix.{u}) (w : Pr.{u}) : cf i w = srVal i (w i) := rfl

/-! ## Monomial elements of the product -/

/-- The element of `∏ᵢSᵢ` whose `i`-th coordinate is `X^{e i}`, for a "large enough" exponent
function `e`. -/
noncomputable def mono (e : Ix.{u} → ℕ) (he : ∀ i, mlt i ≤ e i) : Pr.{u} :=
  fun i => (⟨(X : Kf.{u}[X]) ^ e i, Cusp.X_pow_mem_cusp Kf.{u} (mlt_pos i) (he i)⟩ : Sr.{u} i)

theorem cf_mono (e : Ix.{u} → ℕ) (he : ∀ i, mlt i ≤ e i) (i : Ix.{u}) :
    cf i (mono e he) = (X : Kf.{u}[X]) ^ e i := rfl

/-- The conductor element `y = [X^{mᵢ}]`. -/
noncomputable def cnd : Pr.{u} := mono mlt fun _ => le_rfl

theorem cf_cnd (i : Ix.{u}) : cf i cnd.{u} = (X : Kf.{u}[X]) ^ mlt i := rfl

/-- The exponent `cₙᵢ = 2^{i-(n+1)}`. -/
def cv (n : ℕ) (i : Ix.{u}) : ℕ := 2 ^ (i.down - (n + 1))

/-- `y·bₙ = [X^{mᵢ + cₙᵢ}]`. -/
noncomputable def numer (n : ℕ) : Pr.{u} :=
  mono (fun i => mlt i + cv n i) fun _ => Nat.le_add_right _ _

theorem cf_numer (n : ℕ) (i : Ix.{u}) :
    cf i (numer.{u} n) = (X : Kf.{u}[X]) ^ (mlt i + cv n i) := rfl

theorem pow_cv_ge (n : ℕ) (i : Ix.{u}) : mlt i ≤ 2 ^ (n + 1) * cv n i := by
  have hrw : 2 ^ (n + 1) * cv n i = 2 ^ ((n + 1) + (i.down - (n + 1))) := by
    rw [cv, ← pow_add]
  rw [hrw, mlt]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `bₙ^{2^{n+1}} = [X^{2^{n+1}cₙᵢ}]`, an honest element of `∏ᵢSᵢ`. -/
noncomputable def bpow (n : ℕ) : Pr.{u} := mono (fun i => 2 ^ (n + 1) * cv n i) (pow_cv_ge n)

theorem cf_bpow (n : ℕ) (i : Ix.{u}) :
    cf i (bpow.{u} n) = (X : Kf.{u}[X]) ^ (2 ^ (n + 1) * cv n i) := rfl

theorem cv_lt_mlt {n : ℕ} {i : Ix.{u}} (hi : 1 ≤ i.down) : cv n i < mlt i := by
  rw [cv, mlt]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-! ## The germ ideals -/

/-- The `i`-th conductor ideal `X^{mᵢ}·𝔽₂[X] ⊆ Sᵢ`. -/
noncomputable def condI (i : Ix.{u}) : Ideal (Sr.{u} i) :=
  Ideal.comap (srVal i) (Ideal.span {(X : Kf.{u}[X]) ^ mlt i})

/-- The `i`-th squared conductor ideal `X^{2mᵢ}·𝔽₂[X] ⊆ Sᵢ`. -/
noncomputable def condI2 (i : Ix.{u}) : Ideal (Sr.{u} i) :=
  Ideal.comap (srVal i) (Ideal.span {(X : Kf.{u}[X]) ^ (2 * mlt i)})

theorem mem_condI {i : Ix.{u}} {z : Sr.{u} i} :
    z ∈ condI i ↔ (X : Kf.{u}[X]) ^ mlt i ∣ srVal i z := by
  simp [condI, Ideal.mem_comap, Ideal.mem_span_singleton]

theorem mem_condI2 {i : Ix.{u}} {z : Sr.{u} i} :
    z ∈ condI2 i ↔ (X : Kf.{u}[X]) ^ (2 * mlt i) ∣ srVal i z := by
  simp [condI2, Ideal.mem_comap, Ideal.mem_span_singleton]

theorem condI_mul_le (i : Ix.{u}) : condI i * condI i ≤ condI2 i := by
  rw [Ideal.mul_le]
  intro a ha b hb
  rw [mem_condI] at ha hb
  rw [mem_condI2, map_mul]
  obtain ⟨v, hv⟩ := ha
  obtain ⟨w, hw⟩ := hb
  refine ⟨v * w, ?_⟩
  rw [hv, hw, two_mul, pow_add]
  ring

/-- The nil-germ prime: the kernel of `∏ᵢSᵢ → ∏ᵢSᵢ/𝒰`. -/
noncomputable def Nl : Ideal Pr.{u} := nilGerm (R := Sr.{u}) Uf.{u}

instance : Nl.{u}.IsPrime := nilGerm_isPrime (R := Sr.{u}) Uf.{u}

theorem mem_Nl {z : Pr.{u}} : z ∈ Nl.{u} ↔ {i : Ix.{u} | cf i z = 0} ∈ Uf.{u} := by
  rw [Nl, mem_nilGerm]
  have hset : {i : Ix.{u} | z i = 0} = {i : Ix.{u} | cf i z = 0} := by
    ext i
    change z i = 0 ↔ cf i z = 0
    constructor
    · intro h; rw [cf_apply, h, map_zero]
    · intro h; exact srVal_injective i (by rw [← cf_apply, h, map_zero])
  rw [hset]

/-- The conductor germ ideal `𝔮`. -/
noncomputable def Cn : Ideal Pr.{u} := germIdeal Uf.{u} condI

/-- The squared conductor germ ideal. -/
noncomputable def Cn2 : Ideal Pr.{u} := germIdeal Uf.{u} condI2

theorem mem_Cn {z : Pr.{u}} :
    z ∈ Cn.{u} ↔ {i : Ix.{u} | (X : Kf.{u}[X]) ^ mlt i ∣ cf i z} ∈ Uf.{u} := by
  rw [Cn, mem_germIdeal]
  have hset : {i : Ix.{u} | z i ∈ condI i} =
      {i : Ix.{u} | (X : Kf.{u}[X]) ^ mlt i ∣ cf i z} := by
    ext i; exact mem_condI
  rw [hset]

theorem mem_Cn2 {z : Pr.{u}} :
    z ∈ Cn2.{u} ↔ {i : Ix.{u} | (X : Kf.{u}[X]) ^ (2 * mlt i) ∣ cf i z} ∈ Uf.{u} := by
  rw [Cn2, mem_germIdeal]
  have hset : {i : Ix.{u} | z i ∈ condI2 i} =
      {i : Ix.{u} | (X : Kf.{u}[X]) ^ (2 * mlt i) ∣ cf i z} := by
    ext i; exact mem_condI2
  rw [hset]

theorem Cn_mul_le : Cn.{u} * Cn.{u} ≤ Cn2.{u} :=
  le_trans (germIdeal_mul_le _ _ _) (germIdeal_mono _ condI_mul_le)

theorem Nl_le_Cn2 : Nl.{u} ≤ Cn2.{u} := nilGerm_le _ _

/-! ## The ultraproduct `A` -/

/-- The ultraproduct `A = (∏ᵢSᵢ)/𝒰`. -/
abbrev Aq : Type u := Pr.{u} ⧸ Nl.{u}

instance instIsDomainAq : IsDomain Aq.{u} := Ideal.Quotient.isDomain _

instance instNontrivialAq : Nontrivial Aq.{u} := IsDomain.toNontrivial

/-- The quotient map. -/
noncomputable abbrev qk := Ideal.Quotient.mk Nl.{u}

/-- The fraction field of the ultraproduct. -/
abbrev Kq : Type u := FractionRing Aq.{u}

theorem gq_injective : Function.Injective (algebraMap Aq.{u} Kq.{u}) :=
  IsFractionRing.injective Aq.{u} Kq.{u}

theorem cnd_ne_zero : (qk.{u} cnd.{u}) ≠ 0 := by
  intro h
  have hmem : cnd.{u} ∈ Nl.{u} := (Ideal.Quotient.eq_zero_iff_mem).mp h
  obtain ⟨i, hi⟩ := Filter.nonempty_of_mem (mem_Nl.mp hmem)
  have hi' : cf i cnd.{u} = 0 := hi
  rw [cf_cnd] at hi'
  exact pow_ne_zero _ Polynomial.X_ne_zero hi'

theorem cnd_mem_nzd : (qk.{u} cnd.{u}) ∈ nonZeroDivisors Aq.{u} :=
  mem_nonZeroDivisors_of_ne_zero cnd_ne_zero.{u}

/-- The element `bₙ = [X^{cₙᵢ}] ∈ Frac A`. -/
noncomputable def bel (n : ℕ) : Kq.{u} :=
  IsLocalization.mk' Kq.{u} (qk.{u} (numer n)) ⟨qk.{u} cnd.{u}, cnd_mem_nzd.{u}⟩

theorem bel_mul_cnd (n : ℕ) :
    bel.{u} n * algebraMap Aq.{u} Kq.{u} (qk.{u} cnd.{u}) =
      algebraMap Aq.{u} Kq.{u} (qk.{u} (numer n)) :=
  IsLocalization.mk'_spec Kq.{u} (qk.{u} (numer n)) ⟨qk.{u} cnd.{u}, cnd_mem_nzd.{u}⟩

theorem gq_cnd_ne_zero : (algebraMap Aq.{u} Kq.{u}) (qk.{u} cnd.{u}) ≠ 0 :=
  fun h => cnd_ne_zero.{u} (gq_injective (by rw [h, map_zero]))

/-- **Every `bₙ` is integral over `A`**, of degree `2^{n+1}`. -/
theorem isIntegral_bel (n : ℕ) : IsIntegral Aq.{u} (bel.{u} n) := by
  have hkey : (numer.{u} n) ^ (2 ^ (n + 1)) = bpow.{u} n * cnd.{u} ^ (2 ^ (n + 1)) := by
    funext i
    apply srVal_injective i
    have h1 : cf i ((numer.{u} n) ^ (2 ^ (n + 1))) =
        (X : Kf.{u}[X]) ^ ((mlt i + cv n i) * 2 ^ (n + 1)) := by
      rw [map_pow, cf_numer, ← pow_mul]
    have h2 : cf i (bpow.{u} n * cnd.{u} ^ (2 ^ (n + 1))) =
        (X : Kf.{u}[X]) ^ (2 ^ (n + 1) * cv n i + mlt i * 2 ^ (n + 1)) := by
      rw [map_mul, map_pow, cf_bpow, cf_cnd, ← pow_mul, ← pow_add]
    change cf i ((numer.{u} n) ^ (2 ^ (n + 1))) = cf i (bpow.{u} n * cnd.{u} ^ (2 ^ (n + 1)))
    rw [h1, h2]
    congr 1
    ring
  have hkeyA : qk.{u} (numer.{u} n) ^ (2 ^ (n + 1)) =
      qk.{u} (bpow.{u} n) * qk.{u} cnd.{u} ^ (2 ^ (n + 1)) := by
    rw [← map_pow, ← map_pow, ← map_mul, hkey]
  have hb : bel.{u} n ^ (2 ^ (n + 1)) = (algebraMap Aq.{u} Kq.{u}) (qk.{u} (bpow n)) := by
    refine mul_right_cancel₀ (pow_ne_zero (2 ^ (n + 1)) gq_cnd_ne_zero) ?_
    rw [← mul_pow, bel_mul_cnd, ← map_pow, hkeyA, map_mul, map_pow]
  refine ⟨Polynomial.X ^ (2 ^ (n + 1)) - Polynomial.C (qk.{u} (bpow n)),
    Polynomial.monic_X_pow_sub_C _ (pow_pos (by norm_num : (0 : ℕ) < 2) (n + 1)).ne', ?_⟩
  change Polynomial.eval₂ (algebraMap Aq.{u} Kq.{u}) (bel.{u} n)
    (Polynomial.X ^ (2 ^ (n + 1)) - Polynomial.C (qk.{u} (bpow n))) = 0
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hb, sub_self]

/-! ## Integral elements have conductor-bounded numerators -/

/-- **The key denominator bound.**  For `x` integral over `A`, `y·x` is represented by an element
of the conductor germ ideal `𝔮`.

Writing `x = a/s` and clearing denominators in the monic equation for `x` gives, coordinatewise
and `𝒰`-almost everywhere, a homogenized monic relation in `𝔽₂[X]`; since `𝔽₂[X]` is integrally
closed, `sᵢ ∣ aᵢ` (`dvd_of_monic_relation`).  Then `X^{mᵢ}·(aᵢ/sᵢ)` lies in `Sᵢ` and is divisible
by `X^{mᵢ}`. -/
theorem exists_mem_cond {x : Kq.{u}} (hx : IsIntegral Aq.{u} x) :
    ∃ z : Pr.{u}, z ∈ Cn.{u} ∧
      (algebraMap Aq.{u} Kq.{u}) (qk.{u} z) =
        (algebraMap Aq.{u} Kq.{u}) (qk.{u} cnd.{u}) * x := by
  classical
  obtain ⟨⟨a, s, hs⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors Aq.{u}) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hgs : (algebraMap Aq.{u} Kq.{u}) s ≠ 0 := fun h => hs0 (gq_injective (by rw [h, map_zero]))
  have hxa : (algebraMap Aq.{u} Kq.{u}) s * x = (algebraMap Aq.{u} Kq.{u}) a := by
    rw [mul_comm]; exact hxs
  obtain ⟨d, γ, hd, hrel⟩ := exists_homog_relation hx hs0 hxa
  obtain ⟨ab, hab⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective s
  have hgex : ∀ j : ℕ, ∃ g : Pr.{u}, qk.{u} g = γ j := fun j => Ideal.Quotient.mk_surjective (γ j)
  choose gb hgb using hgex
  set E : Pr.{u} := ab ^ d + ∑ j ∈ Finset.range d, gb j * (ab ^ j * sb ^ (d - j)) with hE
  have hrelP : E ∈ Nl.{u} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hE, map_add, map_pow, map_sum, hab, ← hrel]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hab, hsb, hgb]
  have hV : {i : Ix.{u} | cf i E = 0} ∈ Uf.{u} := mem_Nl.mp hrelP
  have hW : {i : Ix.{u} | cf i sb ≠ 0} ∈ Uf.{u} := by
    have hns : sb ∉ Nl.{u} := by
      intro hmem
      exact hs0 (by rw [← hsb, Ideal.Quotient.eq_zero_iff_mem]; exact hmem)
    have h1 : {i : Ix.{u} | cf i sb = 0} ∉ Uf.{u} := fun h => hns (mem_Nl.mpr h)
    have h2 := (Ultrafilter.compl_mem_iff_notMem (f := Uf.{u})).mpr h1
    simpa [Set.compl_ofPred] using h2
  have hdvd : ∀ i ∈ {i : Ix.{u} | cf i E = 0} ∩ {i : Ix.{u} | cf i sb ≠ 0},
      cf i sb ∣ cf i ab := by
    rintro i ⟨hi1, hi2⟩
    refine dvd_of_monic_relation hi2 hd (fun j => cf i (gb j)) ?_
    have hexp : cf i E = (cf i ab) ^ d +
        ∑ j ∈ Finset.range d, cf i (gb j) * ((cf i ab) ^ j * (cf i sb) ^ (d - j)) := by
      rw [hE, map_add, map_pow, map_sum]
      congr 1
    rw [← hexp]
    exact hi1
  have hchoice : ∀ i : Ix.{u}, ∃ t : Kf.{u}[X],
      i ∈ {i : Ix.{u} | cf i E = 0} ∩ {i : Ix.{u} | cf i sb ≠ 0} →
        cf i ab = cf i sb * t := by
    intro i
    by_cases hi : i ∈ {i : Ix.{u} | cf i E = 0} ∩ {i : Ix.{u} | cf i sb ≠ 0}
    · obtain ⟨t, ht⟩ := hdvd i hi
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose r hrspec using hchoice
  set z : Pr.{u} := fun i => (⟨(X : Kf.{u}[X]) ^ mlt i * r i,
    Cusp.X_pow_mul_mem_cusp Kf.{u} (mlt_pos i) (r i)⟩ : Sr.{u} i) with hz
  have hcfz : ∀ i, cf i z = (X : Kf.{u}[X]) ^ mlt i * r i := fun _ => rfl
  refine ⟨z, ?_, ?_⟩
  · rw [mem_Cn]
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro i _
    exact ⟨r i, hcfz i⟩
  · have hAeq : qk.{u} z * s = qk.{u} cnd.{u} * a := by
      rw [← hab, ← hsb, ← map_mul, ← map_mul, Ideal.Quotient.eq, ← Ideal.neg_mem_iff, mem_Nl]
      refine Filter.mem_of_superset (Filter.inter_mem hV hW) ?_
      rintro i ⟨hi1, hi2⟩
      have hri : cf i ab = cf i sb * r i := hrspec i ⟨hi1, hi2⟩
      change cf i (-(z * sb - cnd.{u} * ab)) = 0
      rw [map_neg, map_sub, map_mul, map_mul, hcfz, cf_cnd, hri]
      ring
    have hg := congrArg (algebraMap Aq.{u} Kq.{u}) hAeq
    rw [map_mul, map_mul] at hg
    refine mul_right_cancel₀ hgs ?_
    rw [hg, ← hxa]
    ring

/-! ## Splitting an element of the product into a constant and a conductor part -/

/-- The constant sequence attached to `e ∈ 𝔽₂`. -/
noncomputable def constElt (e : Kf.{u}) : Pr.{u} := fun i => algebraMap Kf.{u} (Sr.{u} i) e

theorem cf_constElt (e : Kf.{u}) (i : Ix.{u}) : cf i (constElt.{u} e) = Polynomial.C e := rfl

/-- **Every element of `∏ᵢSᵢ` is `𝒰`-congruent to a constant modulo the conductor.**  Its
`i`-th coordinate has zero coefficients in degrees `1, …, mᵢ-1`, so it is
`(constant term) + (multiple of X^{mᵢ})`; and the constant term takes only two values, so it is
`𝒰`-constant. -/
theorem exists_const_sub_mem (w : Pr.{u}) : ∃ e : Kf.{u}, w - constElt.{u} e ∈ Cn.{u} := by
  obtain ⟨e, he⟩ := exists_setOf_eq_mem Uf.{u} (fun i => (cf i w).coeff 0)
  refine ⟨e, ?_⟩
  rw [mem_Cn]
  refine Filter.mem_of_superset he ?_
  intro i hi
  have hi' : (cf i w).coeff 0 = e := hi
  have hval : cf i (w - constElt.{u} e) = cf i w - Polynomial.C ((cf i w).coeff 0) := by
    rw [map_sub, cf_constElt, hi']
  change (X : Kf.{u}[X]) ^ mlt i ∣ cf i (w - constElt.{u} e)
  rw [hval]
  exact Cusp.sub_C_dvd_of_mem_cusp Kf.{u} (srVal_mem i (w i))

/-! ## The refutation -/

/-- The exponents `cₙᵢ` are pairwise distinct once `i` is large. -/
theorem cv_ne {n n' : ℕ} (hne : n ≠ n') {i : Ix.{u}} (hi : n + 1 ≤ i.down)
    (hi' : n' + 1 ≤ i.down) : cv n i ≠ cv n' i := by
  rw [cv, cv]
  intro h
  have := Nat.pow_right_injective (le_refl 2) h
  omega

/-- **`[X^{mᵢ+cₙᵢ}] - [X^{mᵢ+cₙ'ᵢ}]` escapes the squared conductor** for `n ≠ n'`. -/
theorem numer_sub_notMem_Cn2 {n n' : ℕ} (hne : n ≠ n') :
    numer.{u} n - numer.{u} n' ∉ Cn2.{u} := by
  intro hmem
  rw [mem_Cn2] at hmem
  obtain ⟨i, hi1, hi2⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem hmem (tail_mem_Uf.{u} (max n n' + 1)))
  have hidn : (max n n') + 1 ≤ i.down := hi2
  have hn1 : n + 1 ≤ i.down := by omega
  have hn'1 : n' + 1 ≤ i.down := by omega
  have hne' : cv.{u} n i ≠ cv.{u} n' i := cv_ne hne hn1 hn'1
  have hlt : cv.{u} n i < mlt i := cv_lt_mlt (by omega)
  have hlt' : cv.{u} n' i < mlt i := cv_lt_mlt (by omega)
  have hval : cf i (numer.{u} n - numer.{u} n') =
      (X : Kf.{u}[X]) ^ (mlt i + cv.{u} n i) - (X : Kf.{u}[X]) ^ (mlt i + cv.{u} n' i) := by
    rw [map_sub, cf_numer, cf_numer]
  have hdvd : (X : Kf.{u}[X]) ^ (2 * mlt i) ∣
      (X : Kf.{u}[X]) ^ (mlt i + cv.{u} n i) - (X : Kf.{u}[X]) ^ (mlt i + cv.{u} n' i) := by
    rw [← hval]; exact hi1
  have hDlt : mlt i + min (cv.{u} n i) (cv.{u} n' i) < 2 * mlt i := by omega
  have hcoeff :=
    (Polynomial.X_pow_dvd_iff.mp hdvd) (mlt i + min (cv.{u} n i) (cv.{u} n' i)) hDlt
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow] at hcoeff
  rcases lt_or_gt_of_ne hne' with h | h
  · rw [show mlt i + min (cv.{u} n i) (cv.{u} n' i) = mlt i + cv.{u} n i by omega] at hcoeff
    rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ (mlt i + cv.{u} n i = mlt i + cv.{u} n' i)),
      sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  · rw [show mlt i + min (cv.{u} n i) (cv.{u} n' i) = mlt i + cv.{u} n' i by omega] at hcoeff
    rw [ite_eq_right (by omega : ¬ (mlt i + cv.{u} n' i = mlt i + cv.{u} n i)), ite_eq_left rfl,
      zero_sub, neg_eq_zero] at hcoeff
    exact one_ne_zero hcoeff

/-- **The ultraproduct `A` is not N-1**: the integral closure of `A` in its own fraction field is
not a finite `A`-module. -/
theorem not_module_finite_integralClosure :
    ¬ Module.Finite Aq.{u} (integralClosure Aq.{u} Kq.{u}) := by
  classical
  intro hfin
  obtain ⟨m, gens, hspan⟩ :=
    Module.Finite.exists_fin (R := Aq.{u}) (M := integralClosure Aq.{u} Kq.{u})
  have hg : ∀ l : Fin m, ∃ z : Pr.{u}, z ∈ Cn.{u} ∧
      (algebraMap Aq.{u} Kq.{u}) (qk.{u} z) =
        (algebraMap Aq.{u} Kq.{u}) (qk.{u} cnd.{u}) * ((gens l : Kq.{u})) :=
    fun l => exists_mem_cond (gens l).property
  choose zg hzgC hzg using hg
  have main : ∀ n : ℕ, ∃ e : Fin m → Kf.{u},
      numer.{u} n - ∑ l : Fin m, constElt.{u} (e l) * zg l ∈ Cn2.{u} := by
    intro n
    have hb : (⟨bel.{u} n, isIntegral_bel n⟩ : integralClosure Aq.{u} Kq.{u}) ∈
        Submodule.span Aq.{u} (Set.range gens) := by rw [hspan]; exact Submodule.mem_top
    obtain ⟨coef, hcoef⟩ := (Submodule.mem_span_range_iff_exists_fun Aq.{u}).mp hb
    have hcoefK : ∑ l : Fin m, (algebraMap Aq.{u} Kq.{u}) (coef l) * ((gens l : Kq.{u})) =
        bel.{u} n := by
      have hc : (Subalgebra.val (integralClosure Aq.{u} Kq.{u}))
          (∑ l : Fin m, coef l • gens l) = bel.{u} n := congrArg _ hcoef
      rw [map_sum] at hc
      rw [← hc]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul]
      exact (Algebra.smul_def _ _).symm
    have hlift : ∀ l : Fin m, ∃ w : Pr.{u}, qk.{u} w = coef l :=
      fun l => Ideal.Quotient.mk_surjective (coef l)
    choose co hco using hlift
    have hsplit : ∀ l : Fin m, ∃ e : Kf.{u}, co l - constElt.{u} e ∈ Cn.{u} :=
      fun l => exists_const_sub_mem (co l)
    choose e he using hsplit
    refine ⟨e, ?_⟩
    have hKey : qk.{u} (numer.{u} n) = ∑ l : Fin m, qk.{u} (co l) * qk.{u} (zg l) := by
      apply gq_injective
      rw [map_sum, ← bel_mul_cnd n, ← hcoefK, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, hzg l, hco l]
      ring
    have hN : numer.{u} n - ∑ l : Fin m, co l * zg l ∈ Nl.{u} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
      simp only [map_mul]
      rw [hKey, sub_self]
    have hrest : ∑ l : Fin m, (co l - constElt.{u} (e l)) * zg l ∈ Cn2.{u} :=
      Ideal.sum_mem _ fun l _ => Cn_mul_le (Ideal.mul_mem_mul (he l) (hzgC l))
    have hexp : ∑ l : Fin m, (co l - constElt.{u} (e l)) * zg l
        = (∑ l : Fin m, co l * zg l) - ∑ l : Fin m, constElt.{u} (e l) * zg l := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hdecomp : numer.{u} n - ∑ l : Fin m, constElt.{u} (e l) * zg l =
        (numer.{u} n - ∑ l : Fin m, co l * zg l) +
          ∑ l : Fin m, (co l - constElt.{u} (e l)) * zg l := by
      rw [hexp]; ring
    rw [hdecomp]
    exact Ideal.add_mem _ (Nl_le_Cn2 hN) hrest
  choose ev hev using main
  obtain ⟨n, n', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite ev
  have hsub : numer.{u} n - numer.{u} n' ∈ Cn2.{u} := by
    have h := Ideal.sub_mem _ (hev n) (hev n')
    rw [heq] at h
    simpa using h
  exact numer_sub_notMem_Cn2 hne hsub

/-! ## `A` is a finite-type domain algebra over `∏ᵢSᵢ` that is not Japanese -/

/-- **`A` is not N-2**, taking `L = Frac A` in the definition of `PROP_000138`. -/
theorem not_isJapanese_Aq : ¬ P138.IsJapanese Aq.{u} := by
  intro h
  exact not_module_finite_integralClosure (h Kq.{u} inferInstance)

end R_100104

end DartLean
