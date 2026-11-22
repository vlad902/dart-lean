module

public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.FPF.FPFRegularSelfInjective
public import DartLean.Slop.Socle.SemiArtinianComparability
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.FPF.DuoBezoutFPF

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_101060` — left FPF ∧ right duo ∧ nonzero right socle ⟹ nonzero left socle

**Strengthening.**  The rule as found asked for a *simple* right socle (`3:98`); the proof only
needs one minimal right ideal, so the hypothesis is weakened to a *nonzero* right socle (`3:100`,
implied by `3:98`).  The conclusion is in fact that every minimal right ideal is a minimal left
ideal.

**Proof.**  Let `T = kR` be a minimal right ideal (`k ≠ 0`).  Right duo means `Ra ⊆ aR` for all
`a`, so every right ideal is two-sided.
1. *Some `r ≠ 0` has `rR ⊆ Rk`.*  Otherwise the cyclic left module `R ⧸ Rk` is faithful, and left
   FPF writes `1 = ∑ sᵢ zᵢ` with `k zᵢ = 0` (the `zᵢ` are images of `1` under maps
   `R ⧸ Rk → R`).  By duo `sᵢ zᵢ = zᵢ tᵢ`, so `k = ∑ k zᵢ tᵢ = 0`.
2. *`kR ⊆ Rk`.*  `r ∈ Rk ⊆ kR` gives `r = k s₀ ≠ 0`, so minimality of `kR` gives `k = r y`, and
   `kR = r y R ⊆ rR ⊆ Rk`.
3. *`Rk` is a minimal left ideal.*  For `xk ≠ 0`, duo gives `xk = kt`, and `k' := kt` again
   generates the minimal right ideal `kR` (`k = k'y` for some `y`).  Step 2 for `k'` gives
   `k ∈ k'R ⊆ Rk'`, i.e. `k ∈ R x k`.

Citation: none; the argument is this project's own. -/

namespace FPFDuoSocle

variable {R : Type u} [Ring R]

/-- Steps 1–2: in a left FPF ring with `Ra ⊆ aR` for all `a`, a nonzero `k` generating a minimal
right ideal satisfies `kR ⊆ Rk`. -/
theorem exists_mul_eq_mul (hfpf : P_79.left R) (hduo : ∀ a r : R, ∃ s, r * a = a * s) {k : R}
    (hk : k ≠ 0) (hmin : ∀ x, k * x ≠ 0 → ∃ y, k * x * y = k) (t : R) :
    ∃ u, k * t = u * k := by
  classical
  set L : Ideal R := Ideal.span {k}
  have hkL : k ∈ L := Ideal.mem_span_singleton_self k
  obtain ⟨r, hr0, hr⟩ : ∃ r : R, r ≠ 0 ∧ ∀ s, r * s ∈ L := by
    by_contra h
    push Not at h
    obtain ⟨n, s₁, z₁, s₂, z₂, h1, h2, hs⟩ :=
      FPFRegular.exists_sum_eq_one_of_faithful hfpf L L fun r hr _ => by
        by_contra h0
        obtain ⟨s, hs⟩ := h r h0
        exact hs (hr s)
    apply hk
    have : k * ∑ i, (s₁ i * z₁ i + s₂ i * z₂ i) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨a, ha⟩ := hduo (z₁ i) (s₁ i)
      obtain ⟨b, hb⟩ := hduo (z₂ i) (s₂ i)
      rw [mul_add, ha, hb, ← mul_assoc, ← mul_assoc, h1 i k hkL, h2 i k hkL, zero_mul,
        zero_mul, add_zero]
    rwa [hs, mul_one] at this
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp (by simpa using hr 1)
  obtain ⟨s₀, hs₀⟩ := hduo k v
  have hks : k * s₀ ≠ 0 := by rw [← hs₀, hv]; exact hr0
  obtain ⟨y, hy⟩ := hmin s₀ hks
  have hry : r * y = k := by rw [← hv, hs₀, hy]
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (hr (y * t))
  exact ⟨u, by rw [hu, ← mul_assoc, hry]⟩

/-- Step 3: `Rk` is a minimal left ideal. -/
theorem isAtom_span (hfpf : P_79.left R) (hduo : ∀ a r : R, ∃ s, r * a = a * s) {k : R}
    (hk : k ≠ 0) (hmin : ∀ x, k * x ≠ 0 → ∃ y, k * x * y = k) :
    IsAtom (Submodule.span R {k}) := by
  refine ⟨by simpa [Submodule.span_singleton_eq_bot] using hk, fun N hN => ?_⟩
  by_contra hN0
  obtain ⟨z, hzN, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
  obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp (hN.le hzN)
  rw [smul_eq_mul] at hzN hz0
  obtain ⟨t, ht⟩ := hduo k x
  rw [ht] at hz0
  obtain ⟨y, hy⟩ := hmin t hz0
  have hmin' : ∀ w, k * t * w ≠ 0 → ∃ y', k * t * w * y' = k * t := by
    intro w hw
    obtain ⟨y', hy'⟩ := hmin (t * w) (by rwa [← mul_assoc])
    exact ⟨y' * t, by rw [← mul_assoc, mul_assoc k t w, hy']⟩
  obtain ⟨u, hu⟩ := exists_mul_eq_mul hfpf hduo hz0 hmin' y
  have hkN : k ∈ N := by
    rw [← hy, hu, ← ht, ← smul_eq_mul]
    exact N.smul_mem u hzN
  exact hN.not_ge ((Submodule.span_singleton_le_iff_mem _ _).mpr hkN)

/-- A nonzero right socle provides `k ≠ 0` with `kR` a minimal right ideal. -/
theorem exists_min_of_P_100_right (hsoc : P_100.right R) :
    ∃ k : R, k ≠ 0 ∧ ∀ x, k * x ≠ 0 → ∃ y, k * x * y = k := by
  obtain ⟨a, ha⟩ := SemiArtinianComparability.exists_atom_span hsoc
  have ha0 : a ≠ 0 := fun h => ha.1 (by simp [h])
  refine ⟨unop a, by simpa using ha0, fun x hx => ?_⟩
  have hmem : op x * a ∈ Submodule.span Rᵐᵒᵖ {a} :=
    Submodule.smul_mem _ (op x) (Submodule.mem_span_singleton_self a)
  have hne : op x * a ≠ 0 := by
    intro h; apply hx; simpa using congrArg unop h
  have hle : Submodule.span Rᵐᵒᵖ {op x * a} ≤ Submodule.span Rᵐᵒᵖ {a} :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
  rcases (IsAtom.le_iff ha).mp hle with h | h
  · exact absurd h (by simpa [Submodule.span_singleton_eq_bot] using hne)
  · have : a ∈ Submodule.span Rᵐᵒᵖ {op x * a} := h ▸ Submodule.mem_span_singleton_self a
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    refine ⟨unop c, ?_⟩
    have := congrArg unop hc
    simpa [mul_assoc] using this

end FPFDuoSocle

variable {R : Type u} [Ring R]

/-- **T_101060** (matching `T_101060/LOG.yaml`, side codes `2:79 ∧ 3:84 ∧ 3:100 ⟹ 2:100`):
*left FPF ∧ right duo ∧ nonzero right socle ⟹ nonzero left socle* (strengthened from the found
form with a simple right socle `3:98`). -/
@[dart_ring_theorem]
theorem T_101060 : P_79.left R ∧ P_84.right R ∧ P_100.right R → P_100.left R := by
  rintro ⟨hfpf, hduo, hsoc⟩
  obtain ⟨k, hk, hmin⟩ := FPFDuoSocle.exists_min_of_P_100_right hsoc
  have hat := FPFDuoSocle.isAtom_span hfpf (DartLean.DuoBezoutFPF.rightDuo_elem hduo) hk hmin
  have hle : Submodule.span R {k} ≤ Ring.socle R :=
    TauCeti.le_socle ((isSimpleModule_iff_isAtom).mpr hat)
  intro h0
  rw [h0] at hle
  exact hat.1 (le_bot_iff.mp hle)

end DartLean
