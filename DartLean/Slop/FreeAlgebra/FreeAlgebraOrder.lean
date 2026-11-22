module

public import DartLean.Slop.Completion.AdicTowerDomain
public import DartLean.Slop.FreeAlgebra.FreeAlgebraWords

@[expose] public section

/-!
# The length filtration of a free algebra is its augmentation-ideal filtration

For the free algebra `FA K σ = K⟨σ⟩` and its augmentation ideal `𝔞 = (x_g : g ∈ σ)`, the power
`𝔞ⁿ` is *exactly* the span of the words of length `≥ n` (`FA.lowDeg_iff_mem_augIdeal_pow`), so
the associated graded ring of the `𝔞`-adic filtration is `K⟨σ⟩` itself — in particular a
domain.  The consequence packaged here is `FA.strictPow_augIdeal`, the
`AdicTower.StrictPow` hypothesis of `DartLean/Slop/Completion/AdicTowerDomain.lean`, which makes the
`𝔞`-adic completion (the **Magnus algebra**, DART `RING_000192`) a domain.

The computational core is `FA.coeff_mul_of_minLen`, the exact mirror of
`FA.coeff_mul_of_maxLen` in `DartLean/Slop/FreeAlgebra/FreeAlgebraWords.lean`: if `wx` has *minimal*
length in the support of `x` and `wy` in that of `y`, then no other pair of support words
multiplies to `wx · wy`, so `(x y)_{wx wy} = x_{wx} y_{wy}`.
-/

namespace DartLean

namespace FA

open MonoidAlgebra Finsupp

variable {K : Type*} [Field K] {σ : Type*}

/-! ### Closure properties of `LowDeg` -/

theorem lowDeg_of_zero (n : ℕ) : LowDeg (0 : FA K σ) n := by
  intro w hw
  simp at hw

theorem lowDeg_add {x y : FA K σ} {n : ℕ} (hx : LowDeg x n) (hy : LowDeg y n) :
    LowDeg (x + y) n := by
  intro w hw
  rcases mem_support_add hw with h | h
  · exact hx w h
  · exact hy w h

theorem lowDeg_smul {x : FA K σ} {n : ℕ} (c : FA K σ) (hx : LowDeg x n) :
    LowDeg (c * x) n := by
  have := lowDeg_mul (lowDeg_zero c) hx
  rwa [Nat.zero_add] at this

theorem lowDeg_mono {x : FA K σ} {m n : ℕ} (hmn : m ≤ n) (hx : LowDeg x n) : LowDeg x m :=
  fun w hw => le_trans hmn (hx w hw)

theorem lowDeg_one_iff {h : FA K σ} : LowDeg h 1 ↔ eps h = 0 := by
  refine ⟨fun hh => ?_, lowDeg_one_of_eps_eq_zero⟩
  rw [eps_apply]
  by_contra hcon
  have h1 : (1 : FreeMonoid σ) ∈ h.coeff.support := Finsupp.mem_support_iff.mpr hcon
  simpa using hh 1 h1

/-- Stripping a leading generator lowers the length bound by one. -/
theorem lowDeg_del {h : FA K σ} {n : ℕ} (g : σ) (hh : LowDeg h (n + 1)) :
    LowDeg (del g h) n := by
  intro w hw
  have hw' : FreeMonoid.of g * w ∈ h.coeff.support := by
    rw [Finsupp.mem_support_iff] at hw ⊢
    rwa [coeff_del] at hw
  have hlen := hh _ hw'
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
    List.length_singleton] at hlen
  omega

/-! ### The augmentation ideal -/

variable (K σ) in
/-- The augmentation ideal `(x_g : g ∈ σ)` of the free algebra, as a (left) ideal. -/
noncomputable def augIdeal : Ideal (FA K σ) := Ideal.span (Set.range (gen : σ → FA K σ))

theorem gen_mem_augIdeal (g : σ) : gen (K := K) g ∈ augIdeal K σ :=
  Ideal.subset_span ⟨g, rfl⟩

/-- Every word of positive length ends in a generator. -/
theorem exists_eq_mul_of_ne_one {w : FreeMonoid σ} (hw : w ≠ 1) :
    ∃ (w' : FreeMonoid σ) (g : σ), w = w' * FreeMonoid.of g := by
  rcases List.eq_nil_or_concat (FreeMonoid.toList w) with h | ⟨L, b, h⟩
  · exact absurd (FreeMonoid.ext (by simpa using h)) hw
  · refine ⟨FreeMonoid.ofList L, b, FreeMonoid.ext ?_⟩
    simpa using h

/-- The augmentation ideal is the kernel of the augmentation; in particular it is two-sided.
The inclusion `ker ε ⊆ 𝔞` is the *last*-letter decomposition (`𝔞` is the **left** ideal spanned
by the generators), so it is not `FA.recon`, which strips a leading letter. -/
theorem augIdeal_eq_ker :
    augIdeal K σ = RingHom.ker (eps : FA K σ →ₐ[K] K).toRingHom := by
  classical
  refine le_antisymm ?_ ?_
  · rw [augIdeal, Ideal.span_le]
    rintro _ ⟨g, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact eps_gen g
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hx1 : x.coeff 1 = 0 := by
      rw [← eps_apply]
      exact hx
    rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum]
    refine Ideal.sum_mem _ fun w hw => ?_
    have hw1 : w ≠ 1 := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hw) hx1
    obtain ⟨w', g, rfl⟩ := exists_eq_mul_of_ne_one hw1
    have hsplit : MonoidAlgebra.single (w' * FreeMonoid.of g) (x.coeff (w' * FreeMonoid.of g))
        = MonoidAlgebra.single w' (x.coeff (w' * FreeMonoid.of g)) * gen (K := K) g := by
      rw [gen, MonoidAlgebra.single_mul_single, mul_one]
    rw [hsplit]
    exact Ideal.mul_mem_left _ _ (gen_mem_augIdeal g)

instance : (augIdeal K σ).IsTwoSided := by rw [augIdeal_eq_ker]; infer_instance

theorem lowDeg_one_of_mem_augIdeal {x : FA K σ} (hx : x ∈ augIdeal K σ) : LowDeg x 1 := by
  refine Submodule.span_induction ?_ (lowDeg_of_zero 1) (fun _ _ _ _ => lowDeg_add)
    (fun c x _ hx => ?_) hx
  · rintro _ ⟨g, rfl⟩ w hw
    rw [Finsupp.mem_support_iff] at hw
    by_cases hg : w = FreeMonoid.of g
    · simp [hg]
    · exact absurd (coeff_gen_of_ne hg) hw
  · exact lowDeg_smul c hx

/-- One direction: an element of `𝔞ⁿ` involves only words of length `≥ n`. -/
theorem lowDeg_of_mem_augIdeal_pow {x : FA K σ} {n : ℕ} (hx : x ∈ augIdeal K σ ^ n) :
    LowDeg x n := by
  induction n generalizing x with
  | zero => exact lowDeg_zero x
  | succ n ih =>
      rw [Submodule.pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ (fun _ _ hy hz => lowDeg_add hy hz)
      intro y hy z hz
      exact lowDeg_mul (ih hy) (lowDeg_one_of_mem_augIdeal hz)

/-- The converse, by the reconstruction `h = ε(h) + ∑_g x_g · ∂_g h`: an element involving only
words of length `≥ n` lies in `𝔞ⁿ`. -/
theorem mem_augIdeal_pow_of_lowDeg [Finite σ] {x : FA K σ} {n : ℕ} (hx : LowDeg x n) :
    x ∈ augIdeal K σ ^ n := by
  have : Fintype σ := Fintype.ofFinite σ
  induction n generalizing x with
  | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      trivial
  | succ n ih =>
      have heps : eps x = 0 := (lowDeg_one_iff).1 (lowDeg_mono (by omega) hx)
      have hrec := recon x
      rw [heps, map_zero, zero_add] at hrec
      rw [hrec, Ideal.IsTwoSided.pow_succ]
      refine Ideal.sum_mem _ fun g _ => ?_
      exact Submodule.mul_mem_mul (gen_mem_augIdeal g) (ih (lowDeg_del g hx))

/-- **The length filtration is the `𝔞`-adic filtration.** -/
theorem lowDeg_iff_mem_augIdeal_pow [Finite σ] {x : FA K σ} {n : ℕ} :
    LowDeg x n ↔ x ∈ augIdeal K σ ^ n :=
  ⟨mem_augIdeal_pow_of_lowDeg, lowDeg_of_mem_augIdeal_pow⟩

/-! ### The lowest-degree coefficient of a product -/

/-- The coefficient of `wx * wy` in `x * y`, when `wx` and `wy` have **minimal** length in the
supports of `x` and `y`: no other pair of words can multiply to it.  Mirror of
`FA.coeff_mul_of_maxLen`. -/
theorem coeff_mul_of_minLen {x y : FA K σ} {wx wy : FreeMonoid σ}
    (hxmin : ∀ w ∈ x.coeff.support, wx.toList.length ≤ w.toList.length)
    (hymin : ∀ w ∈ y.coeff.support, wy.toList.length ≤ w.toList.length) :
    (x * y).coeff (wx * wy) = x.coeff wx * y.coeff wy := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  rw [Finsupp.sum_eq_single (a := wx)]
  · rw [Finsupp.sum_eq_single (a := wy)]
    · simp
    · intro w hw hne
      simp only [ite_eq_right_iff]
      intro hcon
      exact absurd (mul_left_cancel hcon) hne
    · intro h; simp
  · intro w hw hne
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun v hv => ?_
    simp only [ite_eq_right_iff]
    intro hcon
    exfalso
    have hlen : w.toList.length + v.toList.length
        = wx.toList.length + wy.toList.length := by
      simpa using congrArg (fun w => (FreeMonoid.toList w).length) hcon
    have h1 := hxmin w (Finsupp.mem_support_iff.mpr hw)
    have h2 := hymin v hv
    have hwlen : w.toList.length = wx.toList.length := by omega
    refine hne ?_
    have hlist := congrArg FreeMonoid.toList hcon
    simp only [FreeMonoid.toList_mul] at hlist
    exact FreeMonoid.ext
      (List.append_inj hlist (by simpa using hwlen)).1
  · intro h; simp

/-! ### Strict multiplicativity of the augmentation filtration -/

/-- If `x` involves only words of length `≥ n` but is not in `𝔞ⁿ⁺¹`, it has a support word of
length exactly `n`, of minimal length. -/
theorem exists_minLen_word [Finite σ] {x : FA K σ} {n : ℕ}
    (hx : x ∈ augIdeal K σ ^ n) (hx' : x ∉ augIdeal K σ ^ (n + 1)) :
    ∃ w ∈ x.coeff.support, w.toList.length = n := by
  by_contra hcon
  push Not at hcon
  refine hx' (mem_augIdeal_pow_of_lowDeg fun w hw => ?_)
  have h1 := lowDeg_of_mem_augIdeal_pow hx w hw
  have h2 := hcon w hw
  omega

/-- **The augmentation ideal of a free algebra is strictly multiplicative**: its associated
graded ring is the free algebra itself, a domain. -/
theorem strictPow_augIdeal [Finite σ] : AdicTower.StrictPow (augIdeal K σ) := by
  intro a b u v hu hu' hv hv' huv
  obtain ⟨wu, hwu, hwulen⟩ := exists_minLen_word hu hu'
  obtain ⟨wv, hwv, hwvlen⟩ := exists_minLen_word hv hv'
  have hcoeff : (u * v).coeff (wu * wv) = u.coeff wu * v.coeff wv := by
    refine coeff_mul_of_minLen (fun w hw => ?_) (fun w hw => ?_)
    · rw [hwulen]; exact lowDeg_of_mem_augIdeal_pow hu w hw
    · rw [hwvlen]; exact lowDeg_of_mem_augIdeal_pow hv w hw
  have hne : (u * v).coeff (wu * wv) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hwu) (Finsupp.mem_support_iff.mp hwv)
  have := lowDeg_of_mem_augIdeal_pow huv (wu * wv) (Finsupp.mem_support_iff.mpr hne)
  rw [FreeMonoid.toList_mul, List.length_append, hwulen, hwvlen] at this
  omega

end FA

end DartLean
