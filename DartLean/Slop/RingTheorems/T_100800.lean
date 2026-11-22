module

public import DartLean.Slop.Distributive.DuoDistributiveHereditary
public import DartLean.Slop.Modules.FlatKernelNoncomm
public import DartLean.Slop.Dimension.WeakGlobalDimSymmetric

@[expose] public section

universe u

namespace DartLean

/-! # `T_100800` — right duo ∧ right Rickart ∧ weak global dimension `≤ 1` ⟹ right semihereditary

**Source.**  A. W. Chatters, W. Xue, *On right duo p.p. rings*, Glasgow Math. J. 32 (1990)
221–225, Theorem 1 (3)⟹(1).  Their proof runs through two results of Tuganbaev; the proof below
is self-contained (this project's own, written for the formalization) and uses neither.

**Proof** (left-handed; `R` left duo and left Rickart).
1. Idempotents are central, and `l(x) = R fₓ` for a central idempotent `fₓ` with `x fₓ = 0`
   (`DuoDistributive.exists_idem_of_projective`); `R` is reduced (`isReduced_of_duo`).
2. For a finitely generated left ideal `I = Σ R xᵢ` there is a central idempotent `e` with
   `I e = 0` and `c ∈ I` such that `w = c + e` is regular (`exists_regular`, induction on the
   generators: `c ↦ c + e x₀`, `e ↦ e f_{x₀}`).
3. **Dual basis** (`projective_of_isFlat_of_regular`).  If a finitely generated left ideal
   `K = Σ R yⱼ` is flat and contains a regular `w` with `w R ⊆ R w`, then `K` is projective.
   Write `w yⱼ = y'ⱼ w`; the relations `y'ⱼ · w - w · yⱼ = 0` in `K` factor through a free module
   (multi-relation equational criterion): `w = Σ B₀ₗ zₗ`, `yⱼ = Σ Bⱼₗ zₗ` with
   `y'ⱼ B₀ₗ = w Bⱼₗ`.  Then `Σ vⱼ yⱼ ↦ (Σ vⱼ Bⱼₗ)ₗ` is well defined (cancel `w` on both sides)
   and splits `zₗ`.
4. Apply 3 to `K = I ⊕ R e` (flat, as `w.gl.dim ≤ 1`, and containing `w`); `I` is a summand
   of `K` via `k ↦ k (1 - e)`.

**Strengthening.**  Proved for `weakGlobalDim R ≤ 1` (DaRT's row has `= 1`; `= 0` is included).
-/

namespace DuoRickartFlat

open MulOpposite DuoDistributive

variable {R : Type u} [Ring R]

/-- **Dual basis lemma.** A flat finitely generated left ideal containing a regular element `w`
with `w R ⊆ R w` is projective. -/
theorem projective_of_isFlat_of_regular {K : Ideal R} (hK : IsFlat R K) {m : ℕ} (y : Fin m → R)
    (hKy : K = Ideal.span (Set.range y)) {w : R} (hw : w ∈ K) (hwl : ∀ r, r * w = 0 → r = 0)
    (hwr : ∀ r, w * r = 0 → r = 0) (hwd : ∀ r, ∃ r', w * r = r' * w) :
    Module.Projective R K := by
  classical
  have hyK : ∀ j, y j ∈ K := fun j => hKy ▸ Ideal.subset_span (Set.mem_range_self j)
  choose y' hy' using fun j => hwd (y j)
  set v : Fin (m + 1) → K := Fin.cons ⟨w, hw⟩ (fun j => ⟨y j, hyK j⟩) with hv
  set A : Fin m → Fin (m + 1) → R :=
    fun j => Fin.cons (y' j) (fun j' => if j' = j then -w else 0) with hA
  have hrel : ∀ j, ∑ t, A j t • v t = 0 := by
    intro j
    rw [Fin.sum_univ_succ]
    apply Subtype.ext
    simp only [hA, hv, Fin.cons_zero, Fin.cons_succ, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_sum, smul_eq_mul, ite_mul, zero_mul, Submodule.coe_zero]
    rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ _), ← hy' j]
    noncomm_ring
  obtain ⟨k, B, z, hvB, hAB⟩ := hK.exists_matrix A v hrel
  have hB : ∀ j l, y' j * B 0 l = w * B j.succ l := by
    intro j l
    have := hAB j l
    rw [Fin.sum_univ_succ] at this
    simp only [hA, Fin.cons_zero, Fin.cons_succ, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, neg_mul] at this
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using this)
  have hyB : ∀ j, (⟨y j, hyK j⟩ : K) = ∑ l, B j.succ l • z l := by
    intro j
    have := hvB j.succ
    simpa [hv] using this
  set π : (Fin m → R) →ₗ[R] K := Fintype.linearCombination R (fun j => (⟨y j, hyK j⟩ : K))
    with hπ
  set α : (Fin m → R) →ₗ[R] (Fin k → R) :=
    LinearMap.pi fun l => Fintype.linearCombination R (fun j => B j.succ l) with hα
  set β : (Fin k → R) →ₗ[R] K := Fintype.linearCombination R z with hβ
  have hπsurj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    rw [hKy, Ideal.span, Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨c, Subtype.ext ?_⟩
    simp only [hπ, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul]
    exact hc
  have hβα : ∀ u, β (α u) = π u := by
    intro u
    rw [hβ, hπ, Fintype.linearCombination_apply, Fintype.linearCombination_apply]
    simp_rw [hyB, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [hα, LinearMap.pi_apply, Fintype.linearCombination_apply, smul_eq_mul,
      Finset.sum_smul]
  have hker : LinearMap.ker π ≤ LinearMap.ker α := by
    intro u hu
    rw [LinearMap.mem_ker] at hu ⊢
    have hu' : ∑ j, u j * y j = 0 := by
      have := congrArg Subtype.val hu
      simpa [hπ, Fintype.linearCombination_apply] using this
    choose u' hu'' using fun j => hwd (u j)
    -- `Σ u'ⱼ y'ⱼ = 0` by cancelling `w` on the right.
    have h1 : ∑ j, u' j * y' j = 0 := by
      apply hwl
      calc (∑ j, u' j * y' j) * w = ∑ j, u' j * (y' j * w) := by
              simp [Finset.sum_mul, mul_assoc]
        _ = ∑ j, (u' j * w) * y j := by simp [← hy', mul_assoc]
        _ = w * ∑ j, u j * y j := by simp [Finset.mul_sum, ← hu'', mul_assoc]
        _ = 0 := by rw [hu', mul_zero]
    funext l
    simp only [hα, LinearMap.pi_apply, Fintype.linearCombination_apply, smul_eq_mul,
      Pi.zero_apply]
    apply hwr
    calc w * ∑ j, u j * B j.succ l = ∑ j, u' j * (w * B j.succ l) := by
            simp [Finset.mul_sum, ← mul_assoc, hu'']
      _ = (∑ j, u' j * y' j) * B 0 l := by simp [Finset.sum_mul, ← hB, mul_assoc]
      _ = 0 := by rw [h1, zero_mul]
  set e := π.quotKerEquivOfSurjective hπsurj with he
  set s : K →ₗ[R] (Fin k → R) := (LinearMap.ker π).liftQ α hker ∘ₗ e.symm.toLinearMap with hs
  refine Module.Projective.of_split s β (LinearMap.ext fun x => ?_)
  obtain ⟨u, rfl⟩ := hπsurj x
  have : e.symm (π u) = Submodule.Quotient.mk u :=
    e.symm_apply_eq.mpr (by rw [he, LinearMap.quotKerEquivOfSurjective_apply_mk])
  simp [hs, this, hβα]

/-- Rickart idempotents: in a left duo, left Rickart ring every `x` has a central idempotent `f`
with `x f = 0` and `l(x) ⊆ R f`. -/
theorem exists_idem (hL : P_84.left R) (hr : P_72.left R) (x : R) :
    ∃ f : R, f * f = f ∧ x * f = 0 ∧ ∀ r, r * x = 0 → r * f = r := by
  have := projective_span_singleton_of_P_72 hr x
  obtain ⟨c, hcc, hcx, hann⟩ := exists_idem_of_projective x
  have hf : (1 - c) * (1 - c) = 1 - c := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hcc, sub_self, sub_zero]
  refine ⟨1 - c, hf, ?_, fun r hrx => ?_⟩
  · rw [← idem_comm_of_duo hL hf x, sub_mul, one_mul, hcx, sub_self]
  · rw [mul_sub, mul_one, hann r hrx, sub_zero]

/-- **Regular element** (left-handed): for generators `x : Fin n → R` of a left ideal `I` of a
left duo, left Rickart ring there are an idempotent `e` with `I e = 0` and `c ∈ I` such that
`c + e` has zero left annihilator. -/
theorem exists_regular (hL : P_84.left R) (hr : P_72.left R) :
    ∀ (n : ℕ) (x : Fin n → R), ∃ e c : R, e * e = e ∧ c ∈ Ideal.span (Set.range x) ∧
      (∀ i, x i * e = 0) ∧ ∀ r, r * (c + e) = 0 → r = 0 := by
  intro n
  induction n with
  | zero =>
    intro x
    exact ⟨1, 0, mul_one 1, Submodule.zero_mem _, fun i => i.elim0, fun r h => by simpa using h⟩
  | succ n ih =>
    intro x
    obtain ⟨e', c', he', hc', hxe', hreg⟩ := ih (Fin.tail x)
    obtain ⟨f, hf, hx0f, hann⟩ := exists_idem hL hr (x 0)
    have hce : ∀ r, e' * r = r * e' := fun r => idem_comm_of_duo hL he' r
    have hcf : ∀ r, f * r = r * f := fun r => idem_comm_of_duo hL hf r
    have hc'e' : c' * e' = 0 := by
      have hle : Ideal.span (Set.range (Fin.tail x)) ≤ LinearMap.ker (LinearMap.mulRight R e') := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hxe' i
      exact hle hc'
    refine ⟨e' * f, c' + e' * x 0, ?_, ?_, ?_, ?_⟩
    · calc e' * f * (e' * f) = e' * e' * (f * f) := by rw [mul_assoc, ← mul_assoc f, ← hce f,
            mul_assoc, mul_assoc]
        _ = e' * f := by rw [he', hf]
    · refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
      refine Ideal.span_mono ?_ hc'
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, rfl⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [← mul_assoc, ← hce, mul_assoc, hx0f, mul_zero]
      · have : x j.succ * e' = 0 := hxe' j
        rw [← mul_assoc, this, zero_mul]
    · intro r hr0
      -- `r c' = 0`
      have hu : (c' + e' * x 0 + e' * f) * (1 - e') = c' := by
        have h : (c' + e' * x 0 + e' * f) * (1 - e') =
            c' - c' * e' + (e' * x 0 - e' * (x 0 * e')) + (e' * f - e' * (f * e')) := by
          noncomm_ring
        rw [h, hc'e', ← hce (x 0), ← hce f, ← mul_assoc, ← mul_assoc, he']
        abel
      have hrc' : r * c' = 0 := by
        rw [← hu, ← mul_assoc, hr0, zero_mul]
      -- so `r = r e'`
      have hre : r = r * e' := by
        have h : (r - r * e') * (c' + e') = 0 := by
          have : (r - r * e') * (c' + e') = r * c' + r * e' - r * (e' * c') - r * (e' * e') := by
            noncomm_ring
          rw [this, hrc', he', hce c', hc'e']
          simp
        exact (sub_eq_zero.mp (hreg _ h))
      -- then `r (x₀ + f) = 0`
      have h2 : r * (x 0 + f) = 0 := by
        calc r * (x 0 + f) = r * e' * (x 0 + f) := by rw [← hre]
          _ = r * (c' + e' * x 0 + e' * f) - r * c' := by noncomm_ring
          _ = 0 := by rw [hr0, hrc', sub_zero]
      have hrf : r * f = 0 := by
        have := congrArg (· * f) h2
        simp only [zero_mul, add_mul, mul_assoc, hx0f, zero_add, hf] at this
        exact this
      have hrx : r * x 0 = 0 := by
        rw [mul_add, hrf, add_zero] at h2
        exact h2
      rw [← hann r hrx, hrf]

/-- **Left duo ∧ left Rickart ∧ all left ideals flat ⟹ left semihereditary.** -/
theorem P_71_left_of_isFlat (hL : P_84.left R) (hr : P_72.left R)
    (hflat : ∀ I : Ideal R, IsFlat R I) : P_71.left R := by
  classical
  have hred : IsReduced R := isReduced_of_duo hL (projective_span_singleton_of_P_72 hr)
  have hcomm : ∀ a b : R, a * b = 0 → b * a = 0 := fun a b h => by
    have : (b * a) ^ 2 = 0 := by rw [sq, mul_assoc, ← mul_assoc a, h, zero_mul, mul_zero]
    exact IsReduced.eq_zero _ ⟨2, this⟩
  intro I hI
  obtain ⟨n, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  obtain ⟨e, c, he, hc, hxe, hreg⟩ := exists_regular hL hr n x
  rw [Ideal.span, hx] at hc
  have hIe : ∀ i ∈ I, i * e = 0 := by
    have hle : I ≤ LinearMap.ker (LinearMap.mulRight R e) := by
      rw [← hx, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hxe i
    exact fun i hi => hle hi
  set K : Ideal R := I ⊔ Ideal.span {e} with hK
  have hKy : K = Ideal.span (Set.range (Fin.cons e x : Fin (n + 1) → R)) := by
    rw [Fin.range_cons, Ideal.span_insert, hK, ← hx, sup_comm]
  have hwK : c + e ∈ K := K.add_mem (Submodule.mem_sup_left hc)
    (Submodule.mem_sup_right (Ideal.subset_span rfl))
  have : Module.Projective R K :=
    projective_of_isFlat_of_regular (hflat K) _ hKy hwK hreg
      (fun r h => hreg r (hcomm _ _ h)) (fun r => by
        obtain ⟨r', h⟩ := exists_mul_eq_of_duo hL (c + e) r
        exact ⟨r', h.symm⟩)
  have hmem : ∀ k ∈ K, k * (1 - e) ∈ I := by
    intro k hk
    obtain ⟨i, hi, t, ht, rfl⟩ := Submodule.mem_sup.mp hk
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp ht
    have : (i + s * e) * (1 - e) = i - i * e + s * (e - e * e) := by noncomm_ring
    rw [this, hIe i hi, he]
    simpa using hi
  let ρ : K →ₗ[R] I := ((LinearMap.mulRight R (1 - e)).comp K.subtype).codRestrict I
    (fun k => hmem k k.property)
  refine Module.Projective.of_split (Submodule.inclusion (le_sup_left : I ≤ K)) ρ ?_
  refine LinearMap.ext fun i => Subtype.ext ?_
  change (i : R) * (1 - e) = i
  rw [mul_sub, mul_one, hIe i i.property, sub_zero]

end DuoRickartFlat

variable {R : Type u} [Ring R]

/-- Mirror of **T_100800** (side codes `2:84 ∧ 2:72 ∧ DIM_000005 = 1 ⟹ 2:71`), strengthened to
`≤ 1`: *left duo ∧ left Rickart ∧ weak global dimension `≤ 1` ⟹ left semihereditary.* -/
theorem T_100800_left : P_84.left R ∧ P_72.left R ∧ weakGlobalDim R ≤ 1 → P_71.left R :=
  fun ⟨hL, hr, hw⟩ => DuoRickartFlat.P_71_left_of_isFlat hL hr
    (isFlat_ideal_of_weakGlobalDim_le_one hw)

/-- **T_100800**, strengthened to `weakGlobalDim R ≤ 1`: *right duo ∧ right Rickart ∧ weak global
dimension `≤ 1` ⟹ right semihereditary* (Chatters–Xue 1990, Thm 1 (3)⟹(1)). -/
theorem T_100800_le_one : P_84.right R ∧ P_72.right R ∧ weakGlobalDim R ≤ 1 → P_71.right R :=
  fun ⟨hL, hr, hw⟩ => T_100800_left (R := Rᵐᵒᵖ)
    ⟨hL, hr, (weakGlobalDim_op_eq_weakGlobalDim R).le.trans hw⟩

/-- **T_100800** (side codes `3:84 ∧ 3:72 ∧ DIM_000005 = 1 ⟹ 3:71`, matching `T_100800/LOG.yaml`):
*right duo ∧ right Rickart ∧ weak global dimension `1` ⟹ right semihereditary.* -/
@[dart_ring_theorem]
theorem T_100800 : P_84.right R ∧ P_72.right R ∧ weakGlobalDim R = 1 → P_71.right R :=
  fun ⟨hL, hr, hw⟩ => T_100800_le_one ⟨hL, hr, hw.le⟩

end DartLean
