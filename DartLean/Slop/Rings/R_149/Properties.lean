module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.Excellence.NotJ2Constructions
public import DartLean.Slop.Rings.R_149.KillX
public import DartLean.Slop.CommutativeAlgebra.CompleteLocalDVR
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Polynomial.CoeffVanishTwisted
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.Rings.R_149.Subsets

@[expose] public section

/-! # `R_149`: ring-property facts

Proofs of `P_m` facts about `R_149` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

universe u

/-- `k[[x, y]]/(x², xy)` is **commutative**: a quotient of a commutative ring. -/
@[dart_ring_property]
theorem P_1_R_149 (prm : R_149.Param.{u}) : P_1 (R_149 prm) := by
  dsimp [P_1, R_149]
  infer_instance

end

section

universe u

/-- `k[[x, y]]/(x², xy)` is **Noetherian**: a quotient of `k[[x, y]]`, which is Noetherian since
`k` is and there are finitely many variables.  **`PROP_000064` on the left.** -/
@[dart_ring_property]
theorem P_64_left_R_149 (prm : R_149.Param.{u}) : P_64.left (R_149 prm) := by
  dsimp [P_64, RingProperty.left]
  infer_instance

/-- **`PROP_000064` on the right**, transported from the left by commutativity. -/
@[dart_ring_property]
theorem P_64_right_R_149 (prm : R_149.Param.{u}) : P_64.right (R_149 prm) :=
  P_64.well_defined (RingEquiv.toOpposite (R_149 prm)) (P_64_left_R_149 prm)

end

section

universe u

/-- The socle of `k[[x, y]]/(x², xy)` is `(x) = k·x`, a minimal ideal, so `RING_000149` has
**simple socle** on the left. -/
@[dart_ring_property]
theorem P_98_left_R_149 (prm : R_149.Param.{u}) : P_98.left (R_149 prm) := by
  dsimp [P_98, RingProperty.left]
  rw [isSimpleModule_iff_isAtom, R_149_socle_eq]
  exact isAtom_span_x_149 prm

/-- **`PROP_000098` on the right**, transported from the left by commutativity. -/
@[dart_ring_property]
theorem P_98_right_R_149 (prm : R_149.Param.{u}) : P_98.right (R_149 prm) :=
  have hcomm : IsMulCommutative (R_149 prm) := P_1_R_149 prm
  RingProperty.right_of_isMulCommutative hcomm (P_98_left_R_149 prm)

end

section

universe u

/-! ### `RING_000149 = k[[x, y]]/(x², xy)` is J-0 (`PROP_000142`)

As for the polynomial analogue `R_90`: the kernel `(x)` of `φ₀ : R ↠ k[[y]]` dies in `R_P` for
every prime `P ∌ y` (`y·x = 0`), so `R_P ≅ k[[y]]_Q` is regular (`k[[y]]` is a DVR, hence
Dedekind; `NotJ2.isRegularLocalRing_comap_of_surjective`).  `D(y)` is nonempty: it contains the
prime `(x) = ker φ₀`. -/

namespace R_149

open R_149

variable (prm : R_149.Param.{u})

theorem φ₀_surjective : Function.Surjective (φ₀ prm) := by
  intro p
  refine ⟨π_149 prm (MvPowerSeries.rename eY p), ?_⟩
  rw [φ₀_π, kill, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.killCompl_rename_app]

theorem ker_le_of_y_notMem (P : Ideal (R_149 prm)) [P.IsPrime] (hy : y_149 prm ∉ P) :
    RingHom.ker (φ₀ prm) ≤ RingHom.ker (algebraMap (R_149 prm) (Localization.AtPrime P)) := by
  intro z hz
  rw [ker_φ₀] at hz
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff P.primeCompl]
  exact ⟨⟨y_149 prm, hy⟩, by
    change y_149 prm * (s * x_149 prm) = 0
    rw [mul_left_comm, mul_comm (y_149 prm), DartLean.R_149.x_mul_y, mul_zero]⟩

theorem mem_regularLocus (P : PrimeSpectrum (R_149 prm)) (hy : y_149 prm ∉ P.asIdeal) :
    P ∈ regularLocus (R_149 prm) := by
  change IsRegularLocalRing (Localization.AtPrime P.asIdeal)
  have hkerP : RingHom.ker (φ₀ prm) ≤ P.asIdeal := by
    rw [ker_φ₀, Ideal.span_le, Set.singleton_subset_iff]
    have : x_149 prm * x_149 prm ∈ P.asIdeal := by
      rw [x_149_mul_self]; exact P.asIdeal.zero_mem
    exact P.isPrime.mem_of_pow_mem 2 (by rwa [pow_two])
  have hQ : (P.asIdeal.map (φ₀ prm)).IsPrime :=
    Ideal.map_isPrime_of_surjective (φ₀_surjective prm) hkerP
  have hcomap : (P.asIdeal.map (φ₀ prm)).comap (φ₀ prm) = P.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ (φ₀_surjective prm)]
    exact sup_eq_left.mpr (by
      intro z hz
      exact hkerP (by simpa using hz))
  exact NotJ2.isRegularLocalRing_comap_of_surjective (φ₀ prm) (φ₀_surjective prm)
    (P.asIdeal.map (φ₀ prm)) P.asIdeal hcomap (ker_le_of_y_notMem prm P.asIdeal hy)

end R_149

open R_149 R_149 in
/-- **`RING_000149` is J-0** (`PROP_000142`): `D(y)` is a nonempty open subset of the regular
locus. -/
@[dart_ring_property]
theorem P_142_R_149 (prm : R_149.Param.{u}) : P_142 (R_149 prm) := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  change ∃ U : Set (PrimeSpectrum (R_149 prm)), IsOpen U ∧ U.Nonempty ∧
    U ⊆ regularLocus (R_149 prm)
  refine ⟨PrimeSpectrum.basicOpen (y_149 prm), PrimeSpectrum.isOpen_basicOpen, ?_, ?_⟩
  · have : (Ideal.span {x_149 prm}).IsPrime := by
      rw [← ker_φ₀]
      exact RingHom.ker_isPrime _
    refine ⟨⟨Ideal.span {x_149 prm}, this⟩, ?_⟩
    change y_149 prm ∉ Ideal.span {x_149 prm}
    rw [← ker_φ₀, RingHom.mem_ker, φ₀_y]
    exact PowerSeries.X_ne_zero
  · intro P hP
    exact mem_regularLocus prm P hP

end

section

universe u

/-- **`RING_000149 = k[[x, y]]/(x², xy)` is complete local** (`PROP_000143`): a quotient of the
Noetherian complete local ring `k[[x, y]]` (`isAdicComplete_maximalIdeal_mvPowerSeries`) is
complete (`isAdicComplete_quotient`, Matsumura Thm 8.7). -/
@[dart_ring_property]
theorem P_143_R_149 (prm : R_149.Param.{u}) : P_143 (R_149 prm) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal (R_149Series prm)) (R_149Series prm) :=
    isAdicComplete_maximalIdeal_mvPowerSeries 2 prm.k
  have : IsLocalRing (R_149Series prm ⧸ I_149 prm) := inferInstanceAs (IsLocalRing (R_149 prm))
  have : IsAdicComplete (IsLocalRing.maximalIdeal (R_149 prm)) (R_149 prm) :=
    isAdicComplete_quotient (I_149 prm)
  exact P_143_of_isAdicComplete (R_149 prm)

end

section

/-! ### `RING_000149 = k[[x, y]]/(x², xy)` is Armendariz (`PROP_000155`)

`φ₀ : R → k[[y]]` (kill `x`) is a ring map onto a domain whose kernel is `k·x`, and
`r·x = ev(r)·x` (`mul_x_149`).  Let `fg = 0` in `R[t]`.  If some `φ₀(gⱼ) ≠ 0`, then every `fᵢ`
lies in `ker φ₀`, `fᵢ = cᵢ x`; then `fg = (Σ cᵢ tⁱ)(Σ ev(gⱼ) tʲ) · x`, so in the domain `k[t]`
either all `cᵢ = 0` (`f = 0`) or all `ev(gⱼ) = 0`, and in both cases `fᵢ gⱼ = cᵢ ev(gⱼ) x = 0`.
Otherwise every `gⱼ` lies in `ker φ₀` and the same argument with `f, g` swapped applies. -/



universe u

namespace R_149

open MvPowerSeries R_149

variable (prm : R_149.Param.{u})

open Polynomial in
/-- If every coefficient of `f` lies in `ker φ₀` and `fg = 0`, every `fᵢ gⱼ` vanishes. -/
theorem key {f g : Polynomial (R_149 prm)} (hfg : f * g = 0) (hf : ∀ i, φ₀ prm (f.coeff i) = 0)
    (i j : ℕ) : f.coeff i * g.coeff j = 0 := by
  classical
  choose c hc using fun i => exists_eq_of_φ₀_eq_zero prm (hf i)
  have hc' : ∀ i, f.coeff i = ι prm (c i) * x_149 prm := hc
  have hprod : ∀ i j, f.coeff i * g.coeff j =
      ι prm (c i * ev_149 prm (g.coeff j)) * x_149 prm := by
    intro i j
    rw [hc' i, mul_assoc, mul_comm (x_149 prm), mul_x_149, map_mul, ← ι_apply, mul_assoc]
  have hc0 : ∀ i, i ∉ f.support → c i = 0 := by
    intro i hi
    rw [Polynomial.notMem_support_iff, hc' i, ι_apply, C_mul_x_149_eq_zero_iff] at hi
    exact hi
  set F : Polynomial prm.k := ∑ i ∈ f.support, Polynomial.monomial i (c i) with hF
  have hFc : ∀ i, F.coeff i = c i := by
    intro i
    rw [hF, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (hc0 i h).symm
  set G : Polynomial prm.k := g.map (ev_149 prm) with hG
  have hFG : F * G = 0 := by
    ext n
    rw [Polynomial.coeff_zero, ← C_mul_x_149_eq_zero_iff prm, ← ι_apply]
    have hn := congrArg (fun p => p.coeff n) hfg
    simp only [Polynomial.coeff_mul, Polynomial.coeff_zero] at hn
    rw [Polynomial.coeff_mul, map_sum, Finset.sum_mul, ← hn]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    rw [hprod, hFc, hG, Polynomial.coeff_map]
  rcases mul_eq_zero.mp hFG with h | h
  · rw [hprod, ← hFc, h, Polynomial.coeff_zero, zero_mul, map_zero, zero_mul]
  · have : ev_149 prm (g.coeff j) = 0 := by
      have := congrArg (fun p => p.coeff j) h
      simpa [hG] using this
    rw [hprod, this, mul_zero, map_zero, zero_mul]

end R_149

open Polynomial in
/-- **`RING_000149 = k[[x, y]]/(x², xy)` is Armendariz** (`PROP_000155`). -/
@[dart_ring_property]
theorem P_155_R_149 (prm : R_149.Param.{u}) : P_155 (R_149 prm) := by
  intro f g hfg i j
  by_cases hg : ∃ j₁, R_149.φ₀ prm (g.coeff j₁) ≠ 0
  · obtain ⟨j₁, hj₁⟩ := hg
    have hf : ∀ i, R_149.φ₀ prm (f.coeff i) = 0 :=
      McCoy.coeff_vanish_twisted (R_149.φ₀ prm).toAddMonoidHom
        (R_149.φ₀ prm).toAddMonoidHom (R_149.φ₀ prm).toAddMonoidHom (fun _ => True)
        (fun _ => True) (fun u s _ _ => by simp [mul_comm]) (fun _ => trivial)
        (fun _ => trivial) hfg hj₁
    exact R_149.key prm hfg hf i j
  · push Not at hg
    rw [mul_comm]
    exact R_149.key prm (by rw [mul_comm, hfg]) hg j i

end

end DartLean
