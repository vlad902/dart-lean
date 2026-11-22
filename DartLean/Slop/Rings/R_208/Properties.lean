module

public import DartLean.Slop.Rings.R_208.Components
public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.Excellence.NotJ2Constructions
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_27.Meta
public import DartLean.Slop.Rings.R_7.Properties
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.Rings.R_208.Subsets
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

/-! # `R_208`: ring-property facts

Proofs of `P_m` facts about `R_208` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000001` (commutative) as **true** for `RING_000208`: it is a product of
quotients of commutative polynomial rings. -/
@[dart_ring_property]
theorem P_1_R_208 : P_1 R_208 := ⟨⟨mul_comm⟩⟩

end

section

/-- The first factor `R₁ = ℚ[x, y₁]/(x y₁)` maps onto `ℚ[x]` by killing `y₁`. -/
noncomputable def R_208.toPolyFactor : Factor208 (0 + 1) →+* R_7 :=
  Ideal.Quotient.lift (I_208 (0 + 1)) (MvPolynomial.constantCoeff : Poly208 (0 + 1) →+* Polynomial ℚ)
    (fun a ha => by
      induction ha using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          simp [x208]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul r x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero])

/-- The surjection `R_208 ↠ ℚ[x]`: project to the first factor and kill `y₁`. -/
noncomputable def R_208.toPoly : R_208 →+* R_7 :=
  R_208.toPolyFactor.comp (Pi.evalRingHom (fun n : ℕ => Factor208 (n + 1)) 0)

theorem R_208.toPoly_surjective : Function.Surjective R_208.toPoly := by
  intro p
  refine ⟨(Pi.single (M := fun n : ℕ => Factor208 (n + 1)) 0
    (Ideal.Quotient.mk (I_208 (0 + 1)) (MvPolynomial.C p)) : ∀ n : ℕ, Factor208 (n + 1)), ?_⟩
  change R_208.toPolyFactor ((Pi.single (M := fun n : ℕ => Factor208 (n + 1)) 0
    (Ideal.Quotient.mk (I_208 (0 + 1)) (MvPolynomial.C p)) : ∀ n : ℕ, Factor208 (n + 1)) 0) = p
  rw [Pi.single_eq_same]
  simp [R_208.toPolyFactor]

/-- `RING_000208` does not have stable range 1 (`PROP_000027`): it surjects onto `ℚ[x]`
(project to a factor and kill the `yᵢ`), and stable range 1 passes to quotients
(`MP_4_P_27`). -/
@[dart_ring_property]
theorem not_P_27_R_208 : ¬ P_27 R_208 := fun h =>
  not_P_27_R_7 (ImageOf.left_of_MP_4 MP_4_P_27 ⟨R_208.toPoly, R_208.toPoly_surjective⟩ h)

end

section

/-- DART records `PROP_000039` (orthogonally finite) as **false** for `RING_000208`, with the
reason *"infinite product of nonzero rings"*.

The coordinate idempotents `Pi.single n 1` form an infinite family of nonzero pairwise
orthogonal idempotents. -/
@[dart_ring_property]
theorem not_P_39_R_208 : ¬ P_39 R_208 := by
  dsimp [P_39]
  intro h
  exact h R_208_orthogonalIdempotents

end

section

/-! ### `RING_000208` is not an `I₀` ring (`PROP_000048`, **lacks**)

`J(R) = 0`, and the nonzero ideal `x̃R` (`x̃ = (x)ₙ`) contains no nonzero idempotent: every factor
`Rₙ` is connected (`R_208.idem_eq_zero_or_one`), so an idempotent `r x̃` has coordinates `0` or `1`,
and `1 ∉ xRₙ` (kill `x`). -/

@[dart_ring_property]
theorem not_P_48_R_208 : ¬ P_48 R_208 := by
  intro h
  have h' : ∀ I : Ideal R_208, ¬ I ≤ Ring.jacobson R_208 →
      ∃ e ∈ I, IsIdempotentElem e ∧ e ≠ 0 := h
  let xt : R_208 := fun n => R_208.xx (n + 1)
  have hxt : xt ≠ 0 := by
    intro h0
    have := congrArg (R_208.phiB (0 + 1)) (congrFun h0 0)
    change R_208.phiB (0 + 1) (R_208.xx (0 + 1)) = R_208.phiB (0 + 1) 0 at this
    rw [R_208.phiB_xx, map_zero] at this
    exact Polynomial.X_ne_zero this
  obtain ⟨e, he, hidem, hne⟩ := h' (Ideal.span {xt}) (by
    rw [R_208_jacobson_eq, le_bot_iff, Ideal.span_singleton_eq_bot]
    exact hxt)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp he
  refine hne (funext fun n => ?_)
  have hi : IsIdempotentElem (r n * R_208.xx (n + 1)) := congrFun hidem n
  rcases R_208.idem_eq_zero_or_one hi with h0 | h1
  · exact h0
  · have := congrArg (R_208.phiA (n + 1)) h1
    rw [map_mul, R_208.phiA_xx, mul_zero, map_one] at this
    exact absurd this zero_ne_one

end

section

/-! ### `RING_000208` is not Rickart (`PROP_000072`, **lacks**)

Let `x̃ = x·e₁` (the variable `x` in the first factor `R₁ = ℚ[x, y₁]/(xy₁)`, zero elsewhere).
If `ann(x̃)` had a complement, then `1 = k + q` with `k ∈ ann(x̃)`, and `ann(x̃) = R k` with `k`
idempotent.  The first coordinate `k₁` is an idempotent of the connected ring `R₁`: `k₁ = 1`
contradicts `k₁ x = 0`, and `k₁ = 0` contradicts `y₁ e₁ ∈ ann(x̃)` (`y₁ e₁ = y₁ e₁ · k`). -/

@[dart_ring_property]
theorem not_P_72_left_R_208 : ¬ P_72.left R_208 := by
  classical
  intro h
  let xt : R_208 := Pi.single (M := fun n : ℕ => Factor208 (n + 1)) 0 (R_208.xx 1)
  obtain ⟨p, hp⟩ := h xt
  have memK : ∀ a : R_208, a ∈ LinearMap.ker (LinearMap.mulRight R_208 xt) ↔ a * xt = 0 :=
    fun a => by rw [LinearMap.mem_ker, LinearMap.mulRight_apply]
  have h1 : (1 : R_208) ∈ LinearMap.ker (LinearMap.mulRight R_208 xt) ⊔ p := by
    rw [hp.sup_eq_top]; trivial
  obtain ⟨k, hk, q, hq, hkq⟩ := Submodule.mem_sup.mp h1
  have hkx : k * xt = 0 := (memK k).mp hk
  -- every element of the annihilator is a multiple of `k`
  have hmul : ∀ a : R_208, a * xt = 0 → a = a * k := by
    intro a ha
    have haq : a * q = 0 := by
      have hin : a * q ∈ LinearMap.ker (LinearMap.mulRight R_208 xt) ⊓ p := by
        refine ⟨(memK _).mpr ?_, ?_⟩
        · rw [mul_comm a q, mul_assoc, ha, mul_zero]
        · exact p.smul_mem a hq
      rw [hp.inf_eq_bot] at hin
      exact hin
    calc a = a * (k + q) := by rw [hkq, mul_one]
      _ = a * k := by rw [mul_add, haq, add_zero]
  have hidem : IsIdempotentElem (k 0) := by
    have := congrFun (hmul k hkx) 0
    exact this.symm
  let yt : R_208 := Pi.single (M := fun n : ℕ => Factor208 (n + 1)) 0 (R_208.yy 0)
  have hyx : yt * xt = 0 := by
    funext n
    by_cases hn : n = 0
    · subst hn
      change yt 0 * xt 0 = 0
      simp only [yt, xt, Pi.single_eq_same]
      linear_combination R_208.xx_mul_yy (n := 0 + 1) 0
    · change yt n * xt n = 0
      simp [yt, xt, Pi.single_eq_of_ne hn]
  have hy := congrFun (hmul yt hyx) 0
  have hx := congrFun hkx 0
  change yt 0 = yt 0 * k 0 at hy
  change k 0 * xt 0 = 0 at hx
  simp only [yt, xt, Pi.single_eq_same] at hy hx
  rcases R_208.idem_eq_zero_or_one hidem with h0 | h0
  · rw [h0, mul_zero] at hy
    have := congrArg (R_208.phiA (0 + 1)) hy
    rw [R_208.phiA_yy, map_zero] at this
    exact MvPolynomial.X_ne_zero _ this
  · rw [h0, one_mul] at hx
    have := congrArg (R_208.phiB (0 + 1)) hx
    rw [R_208.phiB_xx, map_zero] at this
    exact Polynomial.X_ne_zero this

/-- `RING_000208` is not right Rickart, as DART records; it is commutative. -/
@[dart_ring_property]
theorem not_P_72_right_R_208 : ¬ P_72.right R_208 := fun h =>
  not_P_72_left_R_208 ((RingProperty.left_iff_right_of_isMulCommutative P_1_R_208).mpr h)

end

section

/-! ### `RING_000208` is not co-Hopfian (`PROP_000083`, **lacks**)

In each factor `Rₙ` (reduced, components `ℚ[x]` and `ℚ[y₁, …, yₙ]`) the element `x + y₁` is
nonzero on both components, hence a non-zero-divisor, and it vanishes at the origin, hence is not
a unit.  So `(x + y₁)ₙ` is a non-zero-divisor non-unit of the product. -/

@[dart_ring_property]
theorem not_P_83_left_R_208 : ¬ P_83.left R_208 := by
  intro h
  have hu := h (show R_208 from fun n => R_208.ww n)
    (fun y hy => funext fun n => R_208.eq_zero_of_mul_ww (congrFun hy n))
  exact R_208.not_isUnit_ww (Pi.isUnit_iff.mp hu 0)

/-- `RING_000208` is not right co-Hopfian, as DART records; it is commutative. -/
@[dart_ring_property]
theorem not_P_83_right_R_208 : ¬ P_83.right R_208 := fun h =>
  not_P_83_left_R_208 ((RingProperty.left_iff_right_of_isMulCommutative P_1_R_208).mpr h)

end

section

/-! ### `RING_000208` has zero socle (`PROP_000100`, **lacks**)

No factor `Rₙ` has a minimal ideal (`R_208.not_isAtom`: for `a ≠ 0`, `(x + y₁)a` generates a
nonzero strictly smaller ideal), so `soc(Rₙ) = 0`, and `soc(∏ Rₙ) ≤ ∏ soc(Rₙ)`
(`PiSocle.socle_le_pi`). -/

theorem R_208_socle_eq_bot : Ring.socle R_208 = ⊥ := by
  have hle := PiSocle.socle_le_pi (R := fun n : ℕ => Factor208 (n + 1))
  have hb : ∀ n : ℕ, Ring.socle (Factor208 (n + 1)) = ⊥ := fun n => by
    rw [socle_eq_sSup_atoms, sSup_eq_bot]
    intro p hp
    exact absurd hp (R_208.not_isAtom p)
  refine eq_bot_iff.mpr fun x hx => ?_
  have hx' := (Ideal.mem_pi _ _).mp (hle hx)
  rw [Submodule.mem_bot]
  funext n
  have := hx' n
  rw [hb n, Submodule.mem_bot] at this
  exact this

@[dart_ring_property]
theorem not_P_100_left_R_208 : ¬ P_100.left R_208 := fun h => h R_208_socle_eq_bot

end

section

/-! ### `RING_000208` is not normal (`PROP_000118`, **lacks**)

Let `P` be the kernel of `R → R₁ → ℚ` (first coordinate, then evaluation at the origin); it is
prime.  In `R_P` the elements `x e₁` and `y₁ e₁` multiply to `0`, but neither dies: `s·x e₁ = 0`
forces `s₁ ∈ ann(x) ⊆ (y₁)` (look at the component `ℚ[x]`), so `s₁` vanishes at the origin and
`s ∈ P`; symmetrically for `y₁`.  So `R_P` is not a domain. -/

namespace R_208

/-- `R → R₁ → ℚ`. -/
noncomputable def chi : R_208 →+* ℚ :=
  (R_208.ev0 (0 + 1)).comp (Pi.evalRingHom (fun n : ℕ => Factor208 (n + 1)) 0)

noncomputable def P : Ideal R_208 := RingHom.ker chi

instance : P.IsPrime := RingHom.ker_isPrime _

end R_208

@[dart_ring_property]
theorem not_P_118_R_208 : ¬ P_118 R_208 := by
  classical
  rintro ⟨hcomm, hnorm⟩
  have hdom := (@hnorm R_208.P inferInstance).1
  let L := Localization.AtPrime R_208.P
  let xt : R_208 := Pi.single (M := fun n : ℕ => Factor208 (n + 1)) 0 (R_208.xx 1)
  let yt : R_208 := Pi.single (M := fun n : ℕ => Factor208 (n + 1)) 0 (R_208.yy 0)
  have hxy : xt * yt = 0 := by
    funext n
    by_cases hn : n = 0
    · subst hn
      change xt 0 * yt 0 = 0
      simp only [xt, yt, Pi.single_eq_same]
      exact R_208.xx_mul_yy 0
    · change xt n * yt n = 0
      simp [xt, yt, Pi.single_eq_of_ne hn]
  have hL : algebraMap R_208 L xt * algebraMap R_208 L yt = 0 := by
    rw [← map_mul, hxy, map_zero]
  rcases mul_eq_zero.mp hL with h | h
  · obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff R_208.P.primeCompl L xt).mp h
    apply hs
    have h0 := congrFun hsx 0
    change s 0 * xt 0 = 0 at h0
    simp only [xt, Pi.single_eq_same] at h0
    have hB := congrArg (R_208.phiB (0 + 1)) h0
    rw [map_mul, R_208.phiB_xx, map_zero] at hB
    have hB' := (mul_eq_zero.mp hB).resolve_right Polynomial.X_ne_zero
    change R_208.ev0 (0 + 1) (s 0) = 0
    simp [R_208.ev0, hB']
  · obtain ⟨⟨s, hs⟩, hsy⟩ := (IsLocalization.map_eq_zero_iff R_208.P.primeCompl L yt).mp h
    apply hs
    have h0 := congrFun hsy 0
    change s 0 * yt 0 = 0 at h0
    simp only [yt, Pi.single_eq_same] at h0
    have hA := congrArg (R_208.phiA (0 + 1)) h0
    rw [map_mul, R_208.phiA_yy, map_zero] at hA
    have hA' := (mul_eq_zero.mp hA).resolve_right (MvPolynomial.X_ne_zero _)
    change R_208.ev0 (0 + 1) (s 0) = 0
    rw [← R_208.constantCoeff_phiA, hA', map_zero]

end

section

/-! ### `RING_000208` is J-0 (`PROP_000142`)

Let `φ : R → R₁ → ℚ[x]` (first coordinate, then kill `y₁`) and `g = x·e₁`.  Every `a ∈ ker φ`
has `g a = 0` (its first coordinate lies in `(y₁)`, which `x` kills).  So at a prime `P ∌ g`
the kernel of `φ` dies in `R_P`, and `R_P ≅ ℚ[x]_Q` for `Q = φ(P)` is regular (`ℚ[x]` is a PID;
`NotJ2.isRegularLocalRing_comap_of_surjective`).  `D(g)` is nonempty: it contains `ker φ`. -/

namespace R_208

noncomputable def φ : R_208 →+* Polynomial ℚ :=
  (R_208.phiB (0 + 1)).comp (Pi.evalRingHom (fun n : ℕ => Factor208 (n + 1)) 0)

theorem φ_surjective : Function.Surjective φ := by
  classical
  intro p
  refine ⟨(Pi.single (M := fun n : ℕ => Factor208 (n + 1)) 0
    (Ideal.Quotient.mk (I_208 (0 + 1)) (MvPolynomial.C p)) : ∀ n : ℕ, Factor208 (n + 1)), ?_⟩
  change R_208.phiB (0 + 1) ((Pi.single (M := fun n : ℕ => Factor208 (n + 1)) 0
    (Ideal.Quotient.mk (I_208 (0 + 1)) (MvPolynomial.C p)) : ∀ n : ℕ, Factor208 (n + 1)) 0) = p
  rw [Pi.single_eq_same, R_208.phiB_mk, MvPolynomial.constantCoeff_C]

open Classical in
noncomputable def g : R_208 := Pi.single (M := fun n : ℕ => Factor208 (n + 1)) 0 (R_208.xx 1)

theorem φ_g : φ g = Polynomial.X := by
  change R_208.phiB (0 + 1) (g 0) = _
  simp [g]

theorem g_mul_of_mem_ker {a : R_208} (ha : φ a = 0) : g * a = 0 := by
  classical
  funext n
  change g n * a n = 0
  by_cases hn : n = 0
  · subst hn
    simp only [g, Pi.single_eq_same]
    refine R_208.eq_zero_of_phi ?_ ?_
    · rw [map_mul, R_208.phiA_xx, zero_mul]
    · have : R_208.phiB (0 + 1) (a 0) = 0 := ha
      rw [map_mul, this, mul_zero]
  · simp [g, Pi.single_eq_of_ne hn]

theorem ker_le (P : Ideal R_208) [P.IsPrime] (hg : g ∉ P) :
    RingHom.ker φ ≤ RingHom.ker (algebraMap R_208 (Localization.AtPrime P)) := by
  intro a ha
  rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff P.primeCompl]
  exact ⟨⟨g, hg⟩, g_mul_of_mem_ker ha⟩

theorem mem_regularLocus (P : PrimeSpectrum R_208) (hg : g ∉ P.asIdeal) :
    P ∈ regularLocus R_208 := by
  change IsRegularLocalRing (Localization.AtPrime P.asIdeal)
  have hkerP : RingHom.ker φ ≤ P.asIdeal := fun a ha =>
    (P.isPrime.mem_or_mem (g_mul_of_mem_ker ha ▸ P.asIdeal.zero_mem)).resolve_left hg
  have hQ : (P.asIdeal.map φ).IsPrime := Ideal.map_isPrime_of_surjective φ_surjective hkerP
  have hcomap : (P.asIdeal.map φ).comap φ = P.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ φ_surjective]
    exact sup_eq_left.mpr (fun z hz => hkerP (by simpa using hz))
  exact NotJ2.isRegularLocalRing_comap_of_surjective φ φ_surjective
    (P.asIdeal.map φ) P.asIdeal hcomap (ker_le P.asIdeal hg)

end R_208

open R_208 in
/-- **`RING_000208` is J-0**: `D(x·e₁)` is a nonempty open subset of the regular locus. -/
@[dart_ring_property]
theorem P_142_R_208 : P_142 R_208 := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  change ∃ U : Set (PrimeSpectrum R_208), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R_208
  refine ⟨PrimeSpectrum.basicOpen g, PrimeSpectrum.isOpen_basicOpen, ?_,
    fun P hP => mem_regularLocus P hP⟩
  refine ⟨⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩, ?_⟩
  change g ∉ RingHom.ker φ
  rw [RingHom.mem_ker, φ_g]
  exact Polynomial.X_ne_zero

end

section

/-- DART records `PROP_000149` (countable) as **false** for `RING_000208`.

DART's own stated reason is *"by construction"*; concretely, `a ↦ (a n · 1)ₙ` embeds `ℕ → Bool`
into the product, and each factor is nontrivial (`I_208_ne_top`). -/
@[dart_ring_property]
theorem not_P_149_R_208 : ¬ P_149 R_208 := R_208_not_countable

end

end DartLean
