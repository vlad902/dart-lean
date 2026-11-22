module

public import DartLean.Slop.Excellence.FieldExcellent
public import DartLean.Slop.Rings.R_194.Lemma22

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000194` is a G-ring (`PROP_000133`)

DaRT's reason is "locally excellent ⟹ Grothendieck", and the local excellence is Heitmann's
observation in the proof of Proposition 2.5 (J. Pure Appl. Algebra **226** (2022) 106985):
`R_(fᵢ) = K[x, yᵢ₊₁]_(fᵢ)`, a localization of a polynomial ring over a field.

Formalized uniformly over all primes `𝔭` of `R`: since distinct `fₜ` are comaximal, at most one
`fₜ` lies in `𝔭`, so there is `n` with `fₜ ∉ 𝔭` for all `t ≥ n` (`R_194.exists_n`).  Every element
of `A` becomes an element of `K[x, yₙ]` after multiplying by a product of `fₜ`, `t ≥ n`
(`R_194.rep'`; `yₜ₊₁ = (yₜ − bₜ)/fₜᵖ`), and those products are units in `R_𝔭`.  Hence `R_𝔭` is a
localization of `B = K[x][Y] ≅ K[x, yₙ]` (`R_194.isLocalization`; `G ↦ G(x, yₙ)` is injective,
`R_194.ev_injective`).  `B` is of finite type over the field `K`, hence a G-ring
(`isGrothendieckRing_of_finiteType_field`, Stacks 07PV), localizations of G-rings are G-rings, and
a local G-ring has geometrically regular formal fibres. -/

namespace R_194

open R_194.Core R_194 Polynomial

variable (prm : R_194.Param.{u})

/-- `B = K[x][Y]`. -/
abbrev B : Type u := Polynomial (Polynomial prm.K)

/-- **`G ↦ G(x, yₙ)` is injective** (`yₙ` is transcendental over `K(x)`). -/
theorem ev_injective (n : ℕ) : Function.Injective (ev prm n) := by
  rw [injective_iff_map_eq_zero]
  intro G hG
  have h' : ev' prm n G = 0 := incl_injective (by rw [incl_ev', hG, map_zero])
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (Polynomial.C_injective (R := prm.K)))
  rintro _ ⟨k, rfl⟩
  have hev := congrArg
    (Polynomial.eval (kxOf (cseq prm.f prm.b prm.p n + Polynomial.C k * Fseq prm.f prm.p n))) h'
  rw [eval_ev', eval_ys'_at, Polynomial.eval₂_at_apply, Polynomial.eval_zero] at hev
  exact (map_eq_zero_iff _ kxOf_injective).mp hev

theorem pol_mem_range (m : ℕ) (q : Polynomial prm.K) : pol q ∈ (ev prm m).range :=
  ⟨Polynomial.C q, ev_C prm m q⟩

/-- `K[x, yₘ₊₁] ⊆ K[x, yₘ][fₘ⁻¹]`. -/
theorem step_mem (m : ℕ) (G : B prm) :
    ∃ k : ℕ, pol (prm.f m ^ prm.p) ^ k * ev prm (m + 1) G ∈ (ev prm m).range := by
  have hY : pol (prm.f m ^ prm.p) * ys prm.f prm.b prm.p (m + 1) ∈ (ev prm m).range := by
    refine ⟨Polynomial.X - Polynomial.C (Polynomial.C (prm.b m)), ?_⟩
    have hX : ev prm m Polynomial.X = ys prm.f prm.b prm.p m := by simp [ev_apply]
    rw [map_sub, ev_C, hX, ys_eq prm m, map_pow]
    ring
  induction G using Polynomial.induction_on with
  | C a => exact ⟨0, by rw [pow_zero, one_mul, ev_C]; exact pol_mem_range prm m a⟩
  | add q r hq hr =>
      obtain ⟨k₁, h₁⟩ := hq
      obtain ⟨k₂, h₂⟩ := hr
      refine ⟨k₁ + k₂, ?_⟩
      have : pol (prm.f m ^ prm.p) ^ (k₁ + k₂) * ev prm (m + 1) (q + r) =
          pol (prm.f m ^ prm.p) ^ k₂ * (pol (prm.f m ^ prm.p) ^ k₁ * ev prm (m + 1) q) +
          pol (prm.f m ^ prm.p) ^ k₁ * (pol (prm.f m ^ prm.p) ^ k₂ * ev prm (m + 1) r) := by
        rw [map_add, pow_add]; ring
      rw [this]
      exact add_mem (mul_mem (pow_mem (pol_mem_range prm m _) _) h₁)
        (mul_mem (pow_mem (pol_mem_range prm m _) _) h₂)
  | monomial j a ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      have hX : ev prm (m + 1) Polynomial.X = ys prm.f prm.b prm.p (m + 1) := by simp [ev_apply]
      have : pol (prm.f m ^ prm.p) ^ (k + 1) *
            ev prm (m + 1) (Polynomial.C a * Polynomial.X ^ (j + 1)) =
          (pol (prm.f m ^ prm.p) ^ k * ev prm (m + 1) (Polynomial.C a * Polynomial.X ^ j)) *
            (pol (prm.f m ^ prm.p) * ys prm.f prm.b prm.p (m + 1)) := by
        rw [pow_succ Polynomial.X, ← mul_assoc, map_mul, hX, pow_succ]
        ring
      rw [this]
      exact mul_mem hk hY

/-- Products of `fₜ`, `t ≥ n`. -/
noncomputable def Mn (n : ℕ) : Submonoid (Polynomial prm.K) :=
  Submonoid.closure {q | ∃ t, n ≤ t ∧ q = prm.f t}

theorem f_mem_Mn {n t : ℕ} (h : n ≤ t) : prm.f t ∈ Mn prm n :=
  Submonoid.subset_closure ⟨t, h, rfl⟩

theorem rep (n : ℕ) : ∀ (d : ℕ) (G : B prm),
    ∃ D ∈ Mn prm n, pol D * ev prm (n + d) G ∈ (ev prm n).range := by
  intro d
  induction d with
  | zero => exact fun G => ⟨1, one_mem _, by rw [map_one, one_mul, add_zero]; exact ⟨G, rfl⟩⟩
  | succ d ih =>
      intro G
      obtain ⟨k, G', hG'⟩ := step_mem prm (n + d) G
      obtain ⟨D, hD, hmem⟩ := ih G'
      refine ⟨D * (prm.f (n + d) ^ prm.p) ^ k,
        mul_mem hD (pow_mem (pow_mem (f_mem_Mn prm (Nat.le_add_right n d)) _) _), ?_⟩
      rw [show n + (d + 1) = n + d + 1 by omega, map_mul, map_pow, mul_assoc, ← hG']
      exact hmem

/-- **Every element of `A` lies in `K[x, yₙ][fₜ⁻¹ : t ≥ n]`.** -/
theorem rep' (n : ℕ) {a : Amb prm.K} (ha : a ∈ R_194.Asub prm) :
    ∃ D ∈ Mn prm n, pol D * a ∈ (ev prm n).range := by
  obtain ⟨m, hm⟩ := exists_ev prm ha
  obtain ⟨G, rfl⟩ := hm (n + m) (by omega)
  exact rep prm n m G

/-- At most one `fₜ` lies in a given prime of `R`. -/
theorem exists_n (𝔭 : Ideal (Loc prm)) [h𝔭 : 𝔭.IsPrime] : ∃ n, ∀ t, n ≤ t → fR prm t ∉ 𝔭 := by
  by_cases h : ∃ t₀, fR prm t₀ ∈ 𝔭
  · obtain ⟨t₀, ht₀⟩ := h
    refine ⟨t₀ + 1, fun t ht htP => ?_⟩
    obtain ⟨a, b, hab⟩ := fR_coprime prm (show t₀ ≠ t by omega)
    exact h𝔭.ne_top ((Ideal.eq_top_iff_one _).mpr
      (hab ▸ add_mem (Ideal.mul_mem_left _ a ht₀) (Ideal.mul_mem_left _ b htP)))
  · push Not at h
    exact ⟨0, fun t _ => h t⟩

/-- `ev n`, landing in `A`. -/
noncomputable def evA (n : ℕ) : B prm →+* R_194.A prm :=
  RingHom.codRestrict (ev prm n) (R_194.Asub prm) (ev_mem prm n)

/-- `B → R`. -/
noncomputable def ψ (n : ℕ) : B prm →+* Loc prm :=
  (algebraMap (R_194.A prm) (Loc prm)).comp (evA prm n)

theorem ψ_C (n : ℕ) (q : Polynomial prm.K) : ψ prm n (Polynomial.C q) = θ prm q := by
  simp only [ψ, θ, RingHom.comp_apply]
  congr 1
  exact Subtype.ext (ev_C prm n q)

theorem algebraMap_A_injective :
    Function.Injective (algebraMap (R_194.A prm) (Loc prm)) :=
  IsLocalization.injective (Loc prm) (R_194.Core.Sm_le_nonZeroDivisors _ _ _)

theorem ψ_injective (n : ℕ) : Function.Injective (ψ prm n) :=
  (algebraMap_A_injective prm).comp fun _ _ h => ev_injective prm n (congrArg Subtype.val h)

theorem θ_notMem (𝔭 : Ideal (Loc prm)) [𝔭.IsPrime] {n : ℕ}
    (hn : ∀ t, n ≤ t → fR prm t ∉ 𝔭) {D : Polynomial prm.K} (hD : D ∈ Mn prm n) :
    θ prm D ∉ 𝔭 := by
  have : Mn prm n ≤ (𝔭.comap (θ prm)).primeCompl := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hn t ht
  exact this hD

theorem algebraMap_A_notMem_of_mem_Sm (𝔭 : Ideal (Loc prm)) [h𝔭 : 𝔭.IsPrime]
    {s : R_194.A prm} (hs : s ∈ R_194.Sm prm) : algebraMap (R_194.A prm) (Loc prm) s ∉ 𝔭 :=
  fun h => h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem _ h
    (IsLocalization.map_units (M := R_194.Sm prm) (Loc prm) ⟨s, hs⟩))

/-- **`R_𝔭` is a localization of `B = K[x][Y]`.** -/
theorem isLocalization (𝔭 : Ideal (Loc prm)) [h𝔭 : 𝔭.IsPrime] (n : ℕ)
    (hn : ∀ t, n ≤ t → fR prm t ∉ 𝔭) :
    letI : Algebra (B prm) (Localization.AtPrime 𝔭) :=
      ((algebraMap (Loc prm) (Localization.AtPrime 𝔭)).comp (ψ prm n)).toAlgebra
    IsLocalization (𝔭.comap (ψ prm n)).primeCompl (Localization.AtPrime 𝔭) := by
  let : Algebra (B prm) (Localization.AtPrime 𝔭) :=
    ((algebraMap (Loc prm) (Localization.AtPrime 𝔭)).comp (ψ prm n)).toAlgebra
  have halg : ∀ G : B prm, algebraMap (B prm) (Localization.AtPrime 𝔭) G =
      algebraMap (Loc prm) (Localization.AtPrime 𝔭) (ψ prm n G) := fun _ => rfl
  set ιA := algebraMap (R_194.A prm) (Loc prm)
  set j := algebraMap (Loc prm) (Localization.AtPrime 𝔭)
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨G, hG⟩
    rw [halg]
    exact IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨ψ prm n G, hG⟩ : 𝔭.primeCompl)
  · intro z
    obtain ⟨⟨w, t⟩, hwt⟩ := IsLocalization.surj 𝔭.primeCompl z
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (R_194.Sm prm) w
    obtain ⟨⟨a', s'⟩, has'⟩ := IsLocalization.surj (R_194.Sm prm) (t : Loc prm)
    simp only at hwt has has'
    have hs := algebraMap_A_notMem_of_mem_Sm prm 𝔭 s.property
    have hs' := algebraMap_A_notMem_of_mem_Sm prm 𝔭 s'.property
    have ha' : ιA a' ∉ 𝔭 := by
      rw [← has']
      exact fun h => (h𝔭.mem_or_mem h).elim t.property hs'
    -- `z · (a' s) = a s'`
    have hz : z * j (ιA (a' * s)) = j (ιA (a * s')) := by
      have e1 : ιA (a' * s) = t * ιA s' * ιA s := by rw [map_mul, ← has']
      have e2 : ιA (a * s') = w * ιA s * ιA s' := by rw [map_mul, ← has]
      rw [e1, e2, map_mul, map_mul, map_mul, map_mul, ← hwt]
      ring
    obtain ⟨D₁, hD₁, G₁, hG₁⟩ := rep' prm n (a * s').property
    obtain ⟨D₂, hD₂, G₂, hG₂⟩ := rep' prm n (a' * s).property
    have hψ₁ : ψ prm n G₁ = θ prm D₁ * ιA (a * s') := by
      change ιA (evA prm n G₁) = _
      rw [show evA prm n G₁ = ⟨pol D₁, pol_mem_Asub _ _ _ _⟩ * (a * s') from Subtype.ext hG₁,
        map_mul]
      rfl
    have hψ₂ : ψ prm n G₂ = θ prm D₂ * ιA (a' * s) := by
      change ιA (evA prm n G₂) = _
      rw [show evA prm n G₂ = ⟨pol D₂, pol_mem_Asub _ _ _ _⟩ * (a' * s) from Subtype.ext hG₂,
        map_mul]
      rfl
    have hden : ψ prm n (G₂ * Polynomial.C D₁) ∉ 𝔭 := by
      rw [map_mul, hψ₂, ψ_C, map_mul]
      intro h
      rcases h𝔭.mem_or_mem h with h | h
      · rcases h𝔭.mem_or_mem h with h | h
        · exact θ_notMem prm 𝔭 hn hD₂ h
        · rcases h𝔭.mem_or_mem h with h | h
          exacts [ha' h, hs h]
      · exact θ_notMem prm 𝔭 hn hD₁ h
    refine ⟨⟨G₁ * Polynomial.C D₂, ⟨G₂ * Polynomial.C D₁, hden⟩⟩, ?_⟩
    simp only
    rw [halg, halg, map_mul, map_mul (ψ prm n) G₁, hψ₁, hψ₂, ψ_C, ψ_C]
    simp only [map_mul] at hz ⊢
    calc _ = (z * (j (ιA a') * j (ιA s))) * (j (θ prm D₂) * j (θ prm D₁)) := by ring
      _ = _ := by rw [hz]; ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    rw [halg, halg] at hxy
    have := ψ_injective prm n
      (IsLocalization.injective (Localization.AtPrime 𝔭) 𝔭.primeCompl_le_nonZeroDivisors hxy)
    rw [this]

theorem finiteType_B : Algebra.FiniteType prm.K (B prm) :=
  Algebra.FiniteType.trans (S := Polynomial prm.K) inferInstance inferInstance

/-- **Every local ring of `R` has geometrically regular formal fibres.** -/
theorem hasGeometricallyRegularFormalFibers (𝔭 : Ideal (Loc prm)) [𝔭.IsPrime] :
    HasGeometricallyRegularFormalFibers (Localization.AtPrime 𝔭) := by
  obtain ⟨n, hn⟩ := exists_n prm 𝔭
  let : Algebra (B prm) (Localization.AtPrime 𝔭) :=
    ((algebraMap (Loc prm) (Localization.AtPrime 𝔭)).comp (ψ prm n)).toAlgebra
  have := isLocalization prm 𝔭 n hn
  exact ((isGrothendieckRing_of_finiteType_field (B prm) (finiteType_B prm)).of_isLocalization
    (𝔭.comap (ψ prm n)).primeCompl (Localization.AtPrime 𝔭)).hasGeometricallyRegularFormalFibers

theorem isGrothendieckRing : IsGrothendieckRing (Loc prm) := by
  have := isPrincipalIdealRing prm
  exact ⟨inferInstance, fun 𝔭 _ => hasGeometricallyRegularFormalFibers prm 𝔭⟩

end R_194

/-- **`RING_000194` has `PROP_000133`** (Grothendieck / G-ring): every local ring of `R_194` is a
localization of the finite-type `K`-algebra `K[x][Y]` (`R_194.isLocalization`). -/
@[dart_ring_property]
theorem P_133_R_194 (prm : R_194.Param.{u}) : P_133 (R_194 prm) :=
  ⟨⟨⟨mul_comm⟩⟩, R_194.isGrothendieckRing prm⟩

end DartLean
