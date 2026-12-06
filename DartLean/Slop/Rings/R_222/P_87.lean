module

public import DartLean.Slop.Rings.R_222.Def
public import DartLean.Slop.Rings.R_176.Flag
public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import Mathlib.Algebra.Module.FinitePresentation

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `RING_000222` is left semihereditary, hence left coherent (`PROP_000087`)

`R = ℚ·1 + I ⊆ T_ω(ℚ)` acts on `V = ℚ^{(ω)}` preserving the flag `V_{≤n}`.  A f.g. left ideal
`L = Σ R xₖ` is shown to be a direct summand of `Rᵐ` by a split presentation, as for `T_ω(ℚ)`
(`P_71_left_R_176`): with `X = (x₁, …, xₘ) : V → Vᵐ`, a flag-preserving `f : Vᵐ → Vᵐ` fixing
`im X` and `g : Vᵐ → V` with `X g = f`, the section is `y ↦ (y g ιₖ)ₖ`.  In `R` the columns
`y g ιₖ` must moreover be scalar on all but finitely many rows.  Let `aₖ` be the scalar part of
`xₖ` and `N` a common bound past which every `xₖ` is scalar.

* If all `aₖ = 0`, every `y ∈ L` vanishes on rows `≥` some bound, and so does `y g ιₖ`; any
  `f`, `g` from the IMG lemma work.
* If `a_{k₀} ≠ 0`, let `Θ u = a_{k₀}⁻¹ · (u_{k₀} restricted to coordinates ≥ N)` and
  `Φ = 1 - X Θ`.  `Φ` maps `im X` onto `W₀ = im X ∩ {u_{k₀} supported below N} = X(V_{<N})`,
  fixing `W₀`.  With `f'` a flag-preserving projection onto `W₀` and `s : W₀ → V_{<N}` a section
  of `X`, put `f = f' Φ + X Θ` and `g = Θ + s f' Φ`.  Then `X g = f`, `f` fixes `im X` and preserves
  the flag, and `g ιₖ` is the scalar `δ_{k k₀} a_{k₀}⁻¹` on rows `≥ N`.

So every f.g. left ideal is f.g. projective, hence finitely presented. -/

namespace R_222.P71L

open R_176

theorem mem_Vle_iff {n : ℕ} {v : ℕ →₀ ℚ} : v ∈ Vle n ↔ ∀ i, n < i → v i = 0 := by
  rw [Vle, Finsupp.mem_supported']
  simp only [Set.mem_ofPred_eq, not_le]

theorem toEnd_preserves (x : R_222) {n : ℕ} {u : ℕ →₀ ℚ} (hu : u ∈ Vle n) :
    R_222.toEnd x u ∈ Vle n :=
  mem_R_176Sub_iff.mp (R_222.toEnd_mem x).1 n u hu

theorem single_mem_VleM {m n : ℕ} (k : Fin m) {v : ℕ →₀ ℚ} (hv : v ∈ Vle n) :
    (Pi.single k v : Fin m → ℕ →₀ ℚ) ∈ VleM m n := by
  classical
  refine mem_VleM.mpr fun k' => ?_
  by_cases h : k' = k
  · subst h; rw [Pi.single_eq_same]; exact hv
  · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _

/-- The columns `y g ιₖ` of the section. -/
noncomputable def colMap {m : ℕ} (g : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ)) (y : R_222) (k : Fin m) :
    Module.End ℚ (ℕ →₀ ℚ) :=
  R_222.toEnd y ∘ₗ g ∘ₗ LinearMap.single ℚ (fun _ => ℕ →₀ ℚ) k

/-- **Split presentation of a f.g. left ideal of `R_222`.** -/
theorem projective_of_split (L : Ideal R_222) {m : ℕ} (x : Fin m → R_222)
    (hx : Submodule.span R_222 (Set.range x) = L)
    (f : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (Fin m → ℕ →₀ ℚ)) (g : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ))
    (hXg : ∀ u k, R_222.toEnd (x k) (g u) = f u k)
    (hffix : ∀ v, f (fun k => R_222.toEnd (x k) v) = fun k => R_222.toEnd (x k) v)
    (hfflag : ∀ n, ∀ u ∈ VleM m n, f u ∈ VleM m n)
    (hscal : ∀ y ∈ L, ∀ k, ∃ c : ℚ, ∃ n : ℕ, ∀ i, n ≤ i → ∀ v, colMap g y k v i = c * v i) :
    Module.Projective R_222 L := by
  classical
  have key : ∀ y ∈ L, ∃ c : Fin m → R_222,
      R_222.toEnd y = ∑ i, R_222.toEnd (c i) * R_222.toEnd (x i) ∧
      ∀ u, R_222.toEnd y (g u) = ∑ i, R_222.toEnd (c i) ((f u) i) := by
    intro y hy
    rw [← hx] at hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R_222).mp hy
    have hc : R_222.toEnd (∑ i, c i • x i) = ∑ i, R_222.toEnd (c i) * R_222.toEnd (x i) := by
      simp only [map_sum, smul_eq_mul, map_mul]
    refine ⟨c, hc, fun u => ?_⟩
    rw [hc, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, hXg]
  have hmem : ∀ y ∈ L, ∀ k, colMap g y k ∈ R_222Sub := by
    intro y hy k
    refine ⟨mem_R_176Sub_iff.mpr fun n v hv => ?_, hscal y hy k⟩
    obtain ⟨c, -, hc⟩ := key y hy
    simp only [colMap, LinearMap.comp_apply, LinearMap.coe_single]
    rw [hc]
    exact Submodule.sum_mem _ fun i _ =>
      toEnd_preserves (c i) (mem_VleM.mp (hfflag n _ (single_mem_VleM k hv)) i)
  let σ : L →ₗ[R_222] (Fin m → R_222) :=
    { toFun := fun y k => ⟨colMap g y.val k, hmem y.val y.property k⟩
      map_add' := fun a b => by
        funext k
        apply Subtype.ext
        change colMap g (a.val + b.val) k = colMap g a.val k + colMap g b.val k
        simp only [colMap, map_add, LinearMap.add_comp]
      map_smul' := fun r y => by
        funext k
        apply Subtype.ext
        change colMap g (r * y.val) k = R_222.toEnd r * colMap g y.val k
        simp only [colMap, map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc] }
  have hσ : ∀ (y : L) (k : Fin m), R_222.toEnd (σ y k) = colMap g y.val k := fun _ _ => rfl
  let π : (Fin m → R_222) →ₗ[R_222] L :=
    LinearMap.codRestrict L (Fintype.linearCombination R_222 x)
      (fun c => by
        rw [Fintype.linearCombination_apply, ← hx]
        exact (Submodule.mem_span_range_iff_exists_fun R_222).mpr ⟨c, rfl⟩)
  refine Module.Projective.of_split σ π (LinearMap.ext fun y => Subtype.ext ?_)
  change Fintype.linearCombination R_222 x (σ y) = y.val
  rw [Fintype.linearCombination_apply]
  apply R_222.toEnd_injective
  refine LinearMap.ext fun v => ?_
  obtain ⟨c, hc1, hc⟩ := key y.val y.property
  have hid : ∑ k, R_222.toEnd y.val (g (Pi.single k (R_222.toEnd (x k) v))) =
      R_222.toEnd y.val v := by
    rw [← map_sum, ← map_sum, Finset.univ_sum_single, hc, hffix, hc1, LinearMap.sum_apply]
    rfl
  rw [map_sum, LinearMap.sum_apply, ← hid]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, map_mul, mul_apply_eq_comp, hσ]
  rfl

/-- **`R_222` is left semihereditary.** -/
theorem semihereditary_left : P_71.left R_222 := by
  classical
  intro L hL
  obtain ⟨m, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hL
  obtain ⟨X, hXapp⟩ : ∃ X : (ℕ →₀ ℚ) →ₗ[ℚ] (Fin m → ℕ →₀ ℚ),
      ∀ v k, X v k = R_222.toEnd (x k) v :=
    ⟨LinearMap.pi fun k => R_222.toEnd (x k), fun _ _ => rfl⟩
  have hXv : ∀ v, X v = fun k => R_222.toEnd (x k) v := fun v => funext (hXapp v)
  have hXflag : ∀ n, ∀ w ∈ Vle n, X w ∈ VleM m n := fun n w hw =>
    mem_VleM.mpr fun k => (hXapp w k).symm ▸ toEnd_preserves (x k) hw
  choose a n hn using fun k => (x k).property.2
  set N := Finset.univ.sup n with hNdef
  have hN : ∀ k i, N ≤ i → ∀ v, R_222.toEnd (x k) v i = a k * v i := fun k i hi v =>
    hn k i (le_trans (Finset.le_sup (Finset.mem_univ k)) hi) v
  by_cases ha : ∀ k, a k = 0
  · obtain ⟨f, hfW, hffix, hfflag⟩ := exists_proj_VleM (LinearMap.range X)
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective X.rangeRestrict
      (LinearMap.range_rangeRestrict X)
    obtain ⟨g, hXg⟩ : ∃ g : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ), ∀ u, X (g u) = f u :=
      ⟨s ∘ₗ LinearMap.codRestrict _ f hfW, fun u =>
        congrArg Subtype.val (LinearMap.congr_fun hs (LinearMap.codRestrict _ f hfW u))⟩
    refine projective_of_split L x hx f g (fun u k => by rw [← hXapp, hXg])
      (fun v => by rw [← hXv]; exact hffix _ ⟨v, rfl⟩) hfflag (fun y hy k => ⟨0, ?_⟩)
    rw [← hx] at hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R_222).mp hy
    choose γ nc hc using fun i => (c i).property.2
    refine ⟨max N (Finset.univ.sup nc), fun r hr v => ?_⟩
    rw [zero_mul]
    simp only [colMap, LinearMap.comp_apply, map_sum, LinearMap.sum_apply, smul_eq_mul, map_mul,
      mul_apply_eq_comp, Finset.sum_apply']
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : R_222.toEnd (c i) (R_222.toEnd (x i) (g (LinearMap.single ℚ _ k v))) r =
        γ i * R_222.toEnd (x i) (g (LinearMap.single ℚ _ k v)) r :=
      hc i r (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_of_max_le_right hr)) _
    rw [h1, hN i r (le_of_max_le_left hr), ha i, zero_mul, mul_zero]
  · push Not at ha
    obtain ⟨k0, hk0⟩ := ha
    -- projection onto the coordinates `≥ N`
    let Pt : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) :=
      (Finsupp.supported ℚ ℚ {r | N ≤ r}).subtype ∘ₗ Finsupp.restrictDom ℚ ℚ {r | N ≤ r}
    have hPt : ∀ v r, Pt v r = if N ≤ r then v r else 0 := fun v r => by
      simp only [Pt, LinearMap.comp_apply, Submodule.coe_subtype, Finsupp.restrictDom_apply,
        Finsupp.filter_apply, Set.mem_ofPred_eq]
    let Θ : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) := (a k0)⁻¹ • (Pt ∘ₗ LinearMap.proj k0)
    have hΘ : ∀ u r, Θ u r = (a k0)⁻¹ * (if N ≤ r then u k0 r else 0) := fun u r => by
      simp only [Θ, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        Finsupp.smul_apply, smul_eq_mul, hPt]
    let Φ : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (Fin m → ℕ →₀ ℚ) := LinearMap.id - X ∘ₗ Θ
    have hΦ : ∀ u, Φ u = u - X (Θ u) := fun _ => rfl
    let Low : Submodule ℚ (ℕ →₀ ℚ) := Finsupp.supported ℚ ℚ {r | r < N}
    have hLow : ∀ {v : ℕ →₀ ℚ}, v ∈ Low ↔ ∀ r, N ≤ r → v r = 0 := by
      intro v
      simp only [Low, Finsupp.mem_supported', Set.mem_ofPred_eq, not_lt]
    let W0 : Submodule ℚ (Fin m → ℕ →₀ ℚ) :=
      LinearMap.range X ⊓ Low.comap (LinearMap.proj k0)
    have hW0 : ∀ {u}, u ∈ W0 ↔ u ∈ LinearMap.range X ∧ ∀ r, N ≤ r → u k0 r = 0 := by
      intro u
      simp only [W0, Submodule.mem_inf, Submodule.mem_comap, LinearMap.proj_apply, hLow]
    have hΦW : ∀ v, Φ (X v) ∈ W0 := by
      intro v
      refine hW0.mpr ⟨?_, fun r hr => ?_⟩
      · rw [hΦ, ← map_sub]; exact ⟨_, rfl⟩
      · rw [hΦ, Pi.sub_apply, Finsupp.sub_apply, hXapp, hXapp, hN k0 r hr, hN k0 r hr, hΘ,
          ite_eq_left hr, hXapp, hN k0 r hr, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul,
          sub_self]
    obtain ⟨f', hf'W, hf'fix, hf'flag⟩ := exists_proj_VleM W0
    let Y : Low →ₗ[ℚ] W0 := LinearMap.codRestrict W0 (X ∘ₗ Low.subtype) (fun v => by
      refine hW0.mpr ⟨⟨_, rfl⟩, fun r hr => ?_⟩
      rw [LinearMap.comp_apply, Submodule.subtype_apply, hXapp, hN k0 r hr, hLow.mp v.property r hr, mul_zero])
    have hY : Function.Surjective Y := by
      rintro ⟨w, hw⟩
      obtain ⟨⟨v, rfl⟩, hv⟩ := hW0.mp hw
      have hvL : v ∈ Low := hLow.mpr fun r hr => by
        have := hv r hr
        rw [hXapp, hN k0 r hr] at this
        exact (mul_eq_zero.mp this).resolve_left hk0
      exact ⟨⟨v, hvL⟩, rfl⟩
    obtain ⟨t, ht⟩ := LinearMap.exists_rightInverse_of_surjective Y (LinearMap.range_eq_top.mpr hY)
    have hXt : ∀ w : W0, X (t w : ℕ →₀ ℚ) = w := fun w =>
      congrArg Subtype.val (LinearMap.congr_fun ht w)
    let f : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (Fin m → ℕ →₀ ℚ) := f' ∘ₗ Φ + X ∘ₗ Θ
    have hf : ∀ u, f u = f' (Φ u) + X (Θ u) := fun _ => rfl
    let g : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) :=
      Θ + Low.subtype ∘ₗ t ∘ₗ LinearMap.codRestrict W0 (f' ∘ₗ Φ) (fun u => hf'W _)
    have hg : ∀ u, g u = Θ u + (t ⟨f' (Φ u), hf'W _⟩ : ℕ →₀ ℚ) := fun _ => rfl
    have hXg : ∀ u, X (g u) = f u := fun u => by
      rw [hg, map_add, hXt, hf, add_comm]
    refine projective_of_split L x hx f g (fun u k => by rw [← hXapp, hXg])
      (fun v => ?_) (fun n u hu => ?_) (fun y _ k => ?_)
    · rw [← hXv, hf, hf'fix _ (hΦW v), hΦ, sub_add_cancel]
    · have hΘu : Θ u ∈ Vle n := mem_Vle_iff.mpr fun i hi => by
        rw [hΘ, mem_Vle_iff.mp (mem_VleM.mp hu k0) i hi]
        simp
      rw [hf]
      refine Submodule.add_mem _ (hf'flag n _ ?_) (hXflag n _ hΘu)
      rw [hΦ]
      exact Submodule.sub_mem _ hu (hXflag n _ hΘu)
    · obtain ⟨γ, ny, hy⟩ := y.property.2
      refine ⟨γ * ((a k0)⁻¹ * if k0 = k then 1 else 0), max ny N, fun r hr v => ?_⟩
      have h1 : colMap g y k v r = γ * g (Pi.single k v) r := hy r (le_of_max_le_left hr) _
      have hr' : N ≤ r := le_of_max_le_right hr
      rw [h1, hg, Finsupp.add_apply, hLow.mp (t _).property r hr', add_zero, hΘ, ite_eq_left hr',
        Pi.single_apply]
      split_ifs <;> simp [mul_assoc]

end R_222.P71L

/-- **`RING_000222` is left coherent**: every f.g. left ideal is f.g. projective
(`R_222.P71L.semihereditary_left`), hence finitely presented. -/
@[dart_ring_property]
theorem P_87_left_R_222 : P_87.left R_222 := by
  intro I hI
  have : Module.Finite R_222 I := ⟨(Submodule.fg_top I).mpr hI⟩
  have : Module.Projective R_222 I := R_222.P71L.semihereditary_left I hI
  exact Module.finitePresentation_of_projective R_222 I

end DartLean
