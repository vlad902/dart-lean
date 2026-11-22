module

public import DartLean.Slop.Rings.R_141.P_166
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section

namespace DartLean

variable {𝕜 : Type*} [Field 𝕜]

open AddMonoidAlgebra

/-! # Maximal ideals and localizations of `RING_000141`

`R = (k[G⁺])_T` (Jaffard–Ohm–Kaplansky, `G` = eventually constant sequences in `ℤ^ℕ`).  Writing
`X^s` for the monomial `mo 𝕜 s`:

* every nonzero element is a unit times some `X^s` (`R_141.exists_eq_unit_mul_mo`);
* `X^𝟙` lies in every maximal ideal (`R_141.mo_one_mem`): otherwise no `X^{eₙ}` lies in `𝔪`, so
  no finitely supported monomial does, and every `X^s` is `X^{c·𝟙}` up to such monomials (`c` the
  eventual value of `s`);
* for every maximal `𝔪` there is `π ∈ 𝔪` (`X^{eₙ}` if some `X^{eₙ} ∈ 𝔪`, else `X^𝟙`) such that every
  nonzero element is `π^k` up to elements outside `𝔪` (`R_141.exists_uniformizer`), so `R_𝔪` is a
  DVR (`R_141.isDiscreteValuationRing_localization`). -/

namespace R_141

/-- Build an element of `G⁺` from a nonnegative eventually constant sequence. -/
def mkPos (f : ℕ → ℤ) (h0 : ∀ n, 0 ≤ f n) (N : ℕ) (c : ℤ) (hc : ∀ n, N ≤ n → f n = c) :
    Pos_141 :=
  ⟨f, h0, N, c, hc⟩

@[simp] theorem mkPos_coe (f : ℕ → ℤ) (h0 : ∀ n, 0 ≤ f n) (N : ℕ) (c : ℤ)
    (hc : ∀ n, N ≤ n → f n = c) : ((mkPos f h0 N c hc : Pos_141) : ℕ → ℤ) = f := rfl

@[simp] theorem Pos_nsmul_coe (k : ℕ) (s : Pos_141) (n : ℕ) :
    ((k • s : Pos_141) : ℕ → ℤ) n = k * (s : ℕ → ℤ) n := by
  rw [AddSubmonoidClass.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]

theorem Pos_ext {s t : Pos_141} (h : ∀ n, (s : ℕ → ℤ) n = (t : ℕ → ℤ) n) : s = t :=
  Subtype.ext (funext h)

variable (𝕜) in
/-- The monomial `X^s` of `R`. -/
noncomputable def mo (s : Pos_141) : Localization (T141sub 𝕜) := iota141 (mono141 𝕜 s)

theorem mo_add (s t : Pos_141) : mo 𝕜 (s + t) = mo 𝕜 s * mo 𝕜 t := by
  rw [mo, mo, mo, ← map_mul, mono141_mul]

theorem mo_zero : mo 𝕜 0 = 1 := by rw [mo, mono141_zero, map_one]

theorem mo_nsmul (k : ℕ) (s : Pos_141) : mo 𝕜 (k • s) = mo 𝕜 s ^ k := by
  induction k with
  | zero => rw [zero_nsmul, mo_zero, pow_zero]
  | succ k ih => rw [succ_nsmul, mo_add, ih, pow_succ]

theorem iota_injective : Function.Injective (iota141 (k := 𝕜)) :=
  IsLocalization.injective (Localization (T141sub 𝕜)) (T_141_le_nonZeroDivisors _)

theorem mo_ne_zero (s : Pos_141) : mo 𝕜 s ≠ 0 := fun h =>
  mono141_ne_zero s (iota_injective (h.trans (map_zero _).symm))

theorem mo_dvd_of_le {s t : Pos_141} (h : ∀ n, (s : ℕ → ℤ) n ≤ (t : ℕ → ℤ) n) : mo 𝕜 s ∣ mo 𝕜 t :=
  ⟨mo 𝕜 (shift141 _ s.property t), by rw [← mo_add]; congr 1; exact (shift141_add h).symm⟩

/-- Every nonzero element of `R` is a unit times a monomial. -/
theorem exists_eq_unit_mul_mo {r : Localization (T141sub 𝕜)} (hr : r ≠ 0) :
    ∃ s : Pos_141, ∃ u : Localization (T141sub 𝕜), IsUnit u ∧ r = u * mo 𝕜 s := by
  obtain ⟨⟨p, t⟩, rfl⟩ := IsLocalization.mk'_surjective (T141sub 𝕜) r
  have hspec := IsLocalization.mk'_spec (Localization (T141sub 𝕜)) p t
  have hp : p ≠ 0 := by
    rintro rfl
    exact hr (by simp)
  have hs : p.coeff.support.Nonempty := ne_zero_iff_support_nonempty.mp hp
  set c : Pos_141 := ⟨cont141 p hs, cont141_mem p hs⟩
  have ht : IsUnit (iota141 (t : (A_141 𝕜))) := isUnit_iota_of_primitive t.property
  have hpr : IsUnit (iota141 (primPart141 p hs)) :=
    isUnit_iota_of_primitive (isPrimitive_primPart141 p hs)
  have h1 : IsLocalization.mk' (Localization (T141sub 𝕜)) p t * iota141 (t : (A_141 𝕜))
      = mo 𝕜 c * iota141 (primPart141 p hs) := by
    rw [mo, ← map_mul, mono_cont_mul_primPart p hs]
    exact hspec
  refine ⟨c, iota141 (primPart141 p hs) * ↑ht.unit⁻¹, hpr.mul ht.unit⁻¹.isUnit, ?_⟩
  change IsLocalization.mk' (Localization (T141sub 𝕜)) p t = _
  rw [(Units.eq_mul_inv_iff_mul_eq ht.unit).mpr h1]
  ring

/-- If `X^a ∈ 𝔪 ≠ R` and `a ⊓ b = 0`, then `X^b ∉ 𝔪`. -/
theorem mo_notMem_of_meet_eq_zero {𝔪 : Ideal (Localization (T141sub 𝕜))} (h𝔪 : 𝔪 ≠ ⊤)
    {a b : Pos_141} (hab : meet141 a b = 0) (ha : mo 𝕜 a ∈ 𝔪) : mo 𝕜 b ∉ 𝔪 := by
  intro hb
  apply h𝔪
  have hle : (Ideal.span {mo 𝕜 a, mo 𝕜 b} : Ideal (Localization (T141sub 𝕜))) ≤ 𝔪 := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ha, hb⟩
  rw [mo, mo, span_pair_mono, hab, ← mo, mo_zero, Ideal.span_singleton_one] at hle
  exact top_le_iff.mp hle

/-- `s` with its `n`-th coordinate set to `0`. -/
noncomputable def zeroAt (s : Pos_141) (n : ℕ) : Pos_141 :=
  mkPos (fun k => if k = n then 0 else (s : ℕ → ℤ) k)
    (fun k => by split_ifs <;> [exact le_rfl; exact P_141_nonneg s k])
    (max s.property.2.choose (n + 1)) s.property.2.choose_spec.choose (fun k hk => by
      have hk1 : k ≠ n := by have := le_max_right s.property.2.choose (n + 1); omega
      simp only [hk1, ite_false]
      exact s.property.2.choose_spec.choose_spec k (le_trans (le_max_left _ _) hk))

@[simp] theorem zeroAt_coe (s : Pos_141) (n k : ℕ) :
    ((zeroAt s n : Pos_141) : ℕ → ℤ) k = if k = n then 0 else (s : ℕ → ℤ) k := rfl

/-- `X^s = (X^{eₙ})^{s n} · X^{s with n-th coordinate 0}`. -/
theorem mo_split (s : Pos_141) (n : ℕ) :
    mo 𝕜 s = mo 𝕜 (e141 n) ^ ((s : ℕ → ℤ) n).toNat * mo 𝕜 (zeroAt s n) := by
  rw [← mo_nsmul, ← mo_add]
  congr 1
  refine Pos_ext fun k => ?_
  simp only [P_141_coe_add, Pos_nsmul_coe, e141_coe, zeroAt_coe]
  by_cases hk : k = n
  · subst hk
    have := P_141_nonneg s k
    simp only [ite_true, mul_one, add_zero]
    omega
  · simp [hk]

theorem meet_e141_zeroAt (s : Pos_141) (n : ℕ) : meet141 (e141 n) (zeroAt s n) = 0 := by
  refine Pos_ext fun k => ?_
  simp only [meet141_coe, e141_coe, zeroAt_coe, P_141_coe_zero]
  by_cases hk : k = n
  · simp [hk]
  · simp only [hk, ite_false]
    exact min_eq_left (P_141_nonneg s k)

/-- If no `X^{eₙ}` lies in the prime `𝔪`, no finitely supported monomial does. -/
theorem mo_notMem_of_finite {𝔪 : Ideal (Localization (T141sub 𝕜))} [h𝔪 : 𝔪.IsPrime]
    (hno : ∀ n, mo 𝕜 (e141 n) ∉ 𝔪) :
    ∀ N : ℕ, ∀ t : Pos_141, (∀ n, N ≤ n → (t : ℕ → ℤ) n = 0) → mo 𝕜 t ∉ 𝔪 := by
  intro N
  induction N with
  | zero =>
    intro t ht
    have : t = 0 := Pos_ext fun n => by simpa using ht n (Nat.zero_le n)
    rw [this, mo_zero]
    exact fun h => h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  | succ N ih =>
    intro t ht
    rw [mo_split t N]
    intro hmem
    rcases h𝔪.mem_or_mem hmem with h | h
    · exact hno N (h𝔪.mem_of_pow_mem _ h)
    · refine ih (zeroAt t N) (fun n hn => ?_) h
      simp only [zeroAt_coe]
      split_ifs with h'
      · rfl
      · exact ht n (by omega)

/-- **The eventual-value relation**: for `s` with eventual value `c` from `N` on,
`X^s · X^{t₁} = (X^𝟙)^c · X^{t₂}` with `t₁, t₂` supported below `N`. -/
theorem exists_relation (s : Pos_141) :
    ∃ (N : ℕ) (c : ℕ) (t₁ t₂ : Pos_141), (∀ n, N ≤ n → (t₁ : ℕ → ℤ) n = 0) ∧
      (∀ n, N ≤ n → (t₂ : ℕ → ℤ) n = 0) ∧ (∀ n, N ≤ n → (s : ℕ → ℤ) n = c) ∧
      mo 𝕜 s * mo 𝕜 t₁ = mo 𝕜 one141 ^ c * mo 𝕜 t₂ := by
  obtain ⟨N, c, hc⟩ := s.property.2
  have hc0 : 0 ≤ c := hc N le_rfl ▸ P_141_nonneg s N
  set t₁ : Pos_141 := mkPos (fun k => if k < N then c else 0)
    (fun k => by split_ifs <;> omega) N 0 (fun k hk => by simp [show ¬ k < N by omega])
  set t₂ : Pos_141 := mkPos (fun k => if k < N then (s : ℕ → ℤ) k else 0)
    (fun k => by split_ifs <;> [exact P_141_nonneg s k; exact le_rfl]) N 0
    (fun k hk => by simp [show ¬ k < N by omega])
  refine ⟨N, c.toNat, t₁, t₂, fun n hn => by simp [t₁, show ¬ n < N by omega],
    fun n hn => by simp [t₂, show ¬ n < N by omega],
    fun n hn => by rw [hc n hn]; omega, ?_⟩
  rw [← mo_add, ← mo_nsmul, ← mo_add]
  congr 1
  refine Pos_ext fun k => ?_
  simp only [P_141_coe_add, Pos_nsmul_coe, one141_coe, t₁, t₂, mkPos_coe]
  by_cases hk : k < N
  · simp only [hk, ite_true]; omega
  · simp only [hk, ite_false]; rw [hc k (by omega)]; omega

/-- Maximal ideals of `R` are nonzero (`R` is not a field). -/
theorem ne_bot_of_isMaximal {𝔪 : Ideal (Localization (T141sub 𝕜))} (h𝔪 : 𝔪.IsMaximal) : 𝔪 ≠ ⊥ := by
  rintro rfl
  have := h𝔪.eq_of_le (span_mono_e141_ne_top 0) bot_le
  have h0 : mo 𝕜 (e141 0) ∈ (⊥ : Ideal (Localization (T141sub 𝕜))) := by
    rw [this]; exact Ideal.subset_span rfl
  exact mo_ne_zero _ ((Submodule.mem_bot _).mp h0)

/-- Every nonzero ideal contains a monomial. -/
theorem exists_mo_mem {𝔪 : Ideal (Localization (T141sub 𝕜))} (h : 𝔪 ≠ ⊥) : ∃ s, mo 𝕜 s ∈ 𝔪 := by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨s, u, hu, rfl⟩ := exists_eq_unit_mul_mo hr0
  refine ⟨s, ?_⟩
  have : mo 𝕜 s = ↑hu.unit⁻¹ * (u * mo 𝕜 s) := by rw [← mul_assoc, hu.val_inv_mul, one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ hr

/-- **`X^𝟙` lies in every maximal ideal.** -/
theorem mo_one_mem {𝔪 : Ideal (Localization (T141sub 𝕜))} (h𝔪 : 𝔪.IsMaximal) : mo 𝕜 one141 ∈ 𝔪 := by
  by_contra hone
  have hP := h𝔪.isPrime
  have hno : ∀ n, mo 𝕜 (e141 n) ∉ 𝔪 := fun n hn => by
    obtain ⟨w, hw⟩ := mono_e141_dvd (k := 𝕜) n
    apply hone
    rw [mo, hw, map_mul]
    exact Ideal.mul_mem_right _ _ hn
  obtain ⟨s, hs⟩ := exists_mo_mem (ne_bot_of_isMaximal h𝔪)
  obtain ⟨N, c, t₁, t₂, h₁, h₂, -, hrel⟩ := exists_relation (𝕜 := 𝕜) s
  have hmem : mo 𝕜 one141 ^ c * mo 𝕜 t₂ ∈ 𝔪 := hrel ▸ Ideal.mul_mem_right _ _ hs
  rcases hP.mem_or_mem hmem with h | h
  · exact hone (hP.mem_of_pow_mem _ h)
  · exact mo_notMem_of_finite hno N t₂ h₂ h

/-- **A uniformizer for each maximal ideal.** -/
theorem exists_uniformizer {𝔪 : Ideal (Localization (T141sub 𝕜))} (h𝔪 : 𝔪.IsMaximal) :
    ∃ π ∈ 𝔪, π ≠ 0 ∧ ∀ r : Localization (T141sub 𝕜), r ≠ 0 →
      ∃ (k : ℕ) (a b : Localization (T141sub 𝕜)), a ∉ 𝔪 ∧ b ∉ 𝔪 ∧ a * r = b * π ^ k := by
  have hP := h𝔪.isPrime
  have hunit : ∀ {u b : Localization (T141sub 𝕜)}, IsUnit u → b ∉ 𝔪 → u * b ∉ 𝔪 := by
    intro u b hu hb h
    apply hb
    have : b = ↑hu.unit⁻¹ * (u * b) := by rw [← mul_assoc, hu.val_inv_mul, one_mul]
    rw [this]; exact Ideal.mul_mem_left _ _ h
  by_cases hcase : ∃ n, mo 𝕜 (e141 n) ∈ 𝔪
  · obtain ⟨n, hn⟩ := hcase
    refine ⟨mo 𝕜 (e141 n), hn, mo_ne_zero _, fun r hr => ?_⟩
    obtain ⟨s, u, hu, rfl⟩ := exists_eq_unit_mul_mo hr
    refine ⟨((s : ℕ → ℤ) n).toNat, 1, u * mo 𝕜 (zeroAt s n),
      fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h),
      hunit hu (mo_notMem_of_meet_eq_zero hP.ne_top (meet_e141_zeroAt s n) hn), ?_⟩
    rw [one_mul, mo_split s n]
    ring
  · push Not at hcase
    refine ⟨mo 𝕜 one141, mo_one_mem h𝔪, mo_ne_zero _, fun r hr => ?_⟩
    obtain ⟨s, u, hu, rfl⟩ := exists_eq_unit_mul_mo hr
    obtain ⟨N, c, t₁, t₂, h₁, h₂, -, hrel⟩ := exists_relation (𝕜 := 𝕜) s
    refine ⟨c, mo 𝕜 t₁, u * mo 𝕜 t₂, mo_notMem_of_finite hcase N t₁ h₁,
      hunit hu (mo_notMem_of_finite hcase N t₂ h₂), ?_⟩
    calc mo 𝕜 t₁ * (u * mo 𝕜 s) = u * (mo 𝕜 s * mo 𝕜 t₁) := by ring
      _ = u * mo 𝕜 t₂ * mo 𝕜 one141 ^ c := by rw [hrel]; ring

/-- A local domain in which a nonzero non-unit `π` divides every nonzero element up to a unit
times a power is a DVR. -/
theorem isDiscreteValuationRing_of_forall_eq_unit_mul_pow {V : Type*} [CommRing V] [IsDomain V]
    [IsLocalRing V] {π : V} (hπ : π ∈ IsLocalRing.maximalIdeal V) (hπ0 : π ≠ 0)
    (h : ∀ z : V, z ≠ 0 → ∃ (k : ℕ) (u : Vˣ), z = u * π ^ k) : IsDiscreteValuationRing V := by
  have hspan : IsLocalRing.maximalIdeal V = Ideal.span {π} := by
    refine le_antisymm (fun z hz => ?_) ?_
    · by_cases hz0 : z = 0
      · rw [hz0]; exact Ideal.zero_mem _
      obtain ⟨k, u, rfl⟩ := h z hz0
      rcases k with _ | k
      · exact absurd (by simp) ((IsLocalRing.mem_maximalIdeal _).mp hz)
      · exact Ideal.mem_span_singleton.mpr ⟨u * π ^ k, by ring⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hπ
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨π, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π hπ0 hspan, fun {z} hz => ?_⟩
  obtain ⟨k, u, rfl⟩ := h z hz
  exact ⟨k, u, by ring⟩

end R_141

end DartLean
