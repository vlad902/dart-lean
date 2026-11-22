module

public import DartLean.Slop.Rings.R_135.Subsets
public import DartLean.Slop.Rings.R_135.Dimension
public import DartLean.Slop.RingProperties.P_133.Def
public import DartLean.Slop.Excellence.GRingFiniteConductor

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000135` is a G-ring

Matsumura, *Commutative Algebra*, 2nd ed. (1980), (34.B), p. 257, claims without proof that the
ring `A` of (14.E) (Stacks [02JE]) is a G-ring.  This holds when the base field `k` has
characteristic `0`, in particular for DaRT's `k = ℚ` (over a perfect field of characteristic
`p > 0` it fails: `DartLean/Slop/Counterexamples/Issue185/`):

* `R = k[x, z₁, z₂, …]` is a G-ring (`isGrothendieckRing_R`).  A prime `P ∌ x` has
  `R_P = k[x, z]_{P ∩ k[x, z]}`, since `xᴺ R ⊆ k[x, z]` elementwise (`R_135.exists_phiR`), and
  `k[x, z]` is a G-ring.  A prime `P ∋ x` is `𝔪 = (x)`, and `R_𝔪` is a DVR of characteristic `0`,
  a G-ring by Stacks [07QS] (`isGrothendieckRing_of_charZero_dimensionLEOne`).
* `B = S⁻¹R` is then a G-ring (localization).
* `A = k + rad(B)` is local, `A ⊆ B` is finite and `𝔪_A = rad(B)` lies in the conductor, so `A`
  is a G-ring by `IsGrothendieckRing.of_finite_of_conductor`.
-/

namespace R_135

open PowerSeries

open R_135

variable (prm : R_135.Param.{u})

/-! ### `R = k[x, z₁, z₂, …]` is Noetherian

Two facts about `R` do all the work:

* every `f ∈ R` has `xᴺ·f ∈ k[x, z]` (`R_135.exists_phiR`), and `k[x, z]` is Noetherian;
* if `xⁿ ∣ f` in `k⟦x⟧` then `f = xⁿ·g` with `g ∈ R` (`exists_eq_x_pow_mul`), so `R_𝔪` is a DVR.

For a nonzero ideal `I`, take `f₀ = xⁿ·v ∈ I` of minimal `x`-adic order `n` (so `v(0) ≠ 0`), and
`J = (Φ(Φ⁻¹ I)) + (f₀)`, finitely generated.  For `g ∈ I`, the colon ideal `(J : g)` contains a
power of `x` (from `xᴺ g ∈ k[x, z] ∩ I`) and `v` (from `v·g = f₀·w`), and no maximal ideal contains
both: a maximal ideal containing `x` is `𝔪 = (x)`, and `v ∉ 𝔪`.  So `g ∈ J`, and `I = J`. -/

/-- If `xⁿ ∣ f` in `k⟦x⟧`, then `f = xⁿ·g` with `g ∈ R`. -/
theorem exists_eq_x_pow_mul : ∀ (n : ℕ) (f : R_135T prm),
    (X : PowerSeries (R_135k prm)) ^ n ∣ (f : PowerSeries (R_135k prm)) →
      ∃ g : R_135T prm, f = x_135 prm ^ n * g
  | 0, f, _ => ⟨f, by simp⟩
  | n + 1, f, hf => by
      obtain ⟨g, rfl⟩ := exists_eq_x_pow_mul n f ((pow_dvd_pow _ n.le_succ).trans hf)
      have hX : (X : PowerSeries (R_135k prm)) ∣ (g : PowerSeries (R_135k prm)) := by
        have h2 : (X : PowerSeries (R_135k prm)) ^ n * X
            ∣ X ^ n * (g : PowerSeries (R_135k prm)) := by
          rw [← pow_succ]
          simpa [x_135] using hf
        exact (mul_dvd_mul_iff_left (pow_ne_zero n X_ne_zero)).mp h2
      have hgm : g ∈ m_135 prm := by
        rw [← ker_cc_135, RingHom.mem_ker, cc_135_apply]
        exact X_dvd_iff.mp hX
      obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.mp hgm
      exact ⟨h, by rw [x_135]; ring⟩

/-- **`R = k[x, z₁, z₂, …]` is Noetherian.** -/
theorem isNoetherianRing_R : IsNoetherianRing (R_135T prm) := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact Submodule.fg_bot
  have hex : ∃ n, ∃ f ∈ I, coeff n (f : PowerSeries (R_135k prm)) ≠ 0 := by
    obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have : (f : PowerSeries (R_135k prm)) ≠ 0 := fun h => hf0 (Subtype.ext h)
    obtain ⟨n, hn⟩ : ∃ n, coeff n (f : PowerSeries (R_135k prm)) ≠ 0 := by
      by_contra h
      push Not at h
      exact this (PowerSeries.ext fun n => by simpa using h n)
    exact ⟨n, f, hfI, hn⟩
  obtain ⟨f₀, hf₀I, hf₀⟩ := Nat.find_spec hex
  have hdvd : ∀ g ∈ I, (X : PowerSeries (R_135k prm)) ^ Nat.find hex
      ∣ (g : PowerSeries (R_135k prm)) := by
    intro g hg
    rw [X_pow_dvd_iff]
    intro m hm
    by_contra h
    exact Nat.find_min hex hm ⟨g, hg, h⟩
  obtain ⟨v, hv⟩ := exists_eq_x_pow_mul prm _ f₀ (hdvd f₀ hf₀I)
  have hv0 : v ∉ m_135 prm := by
    rw [← ker_cc_135, RingHom.mem_ker, cc_135_apply, ← coeff_zero_eq_constantCoeff_apply]
    intro h
    apply hf₀
    rw [hv]
    simp only [x_135, Subalgebra.coe_mul, Subalgebra.coe_pow]
    have hc := coeff_X_pow_mul (v : PowerSeries (R_135k prm)) (Nat.find hex) 0
    rw [zero_add] at hc
    rw [hc]
    exact h
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (Ideal.comap (phiR prm) I) :
    (Ideal.comap (phiR prm) I).FG)
  let J : Ideal (R_135T prm) :=
    Ideal.map (phiR prm) (Ideal.comap (phiR prm) I) ⊔ Ideal.span {f₀}
  have hJfg : J.FG := Submodule.FG.sup (Ideal.FG.map ⟨s, hs⟩ _) (Submodule.fg_span_singleton f₀)
  have hJI : J ≤ I := sup_le Ideal.map_comap_le
    (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hf₀I)
  suffices hIJ : I ≤ J by rwa [le_antisymm hIJ hJI]
  intro g hg
  have hK : J.colon {g} = ⊤ := by
    by_contra hK
    obtain ⟨M, hM, hKM⟩ := Ideal.exists_le_maximal _ hK
    obtain ⟨N, P, hP⟩ := exists_phiR prm g
    have hxN : x_135 prm ^ N ∈ J.colon {g} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, hP]
      refine Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ?_)
      rw [Ideal.mem_comap, ← hP]
      exact I.mul_mem_left _ hg
    have hxM : x_135 prm ∈ M := hM.isPrime.mem_of_pow_mem _ (hKM hxN)
    have hmM : m_135 prm = M := (m_135_isMaximal prm).eq_of_le hM.ne_top
      (by rw [m_135, Ideal.span_le, Set.singleton_subset_iff]; exact hxM)
    have hvK : v ∈ J.colon {g} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      obtain ⟨w, hw⟩ := exists_eq_x_pow_mul prm _ g (hdvd g hg)
      refine Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨w, ?_⟩)
      rw [hw, hv]; ring
    exact hv0 (hmM ▸ hKM hvK)
  have h1 : (1 : R_135T prm) ∈ J.colon {g} := hK ▸ Submodule.mem_top
  simpa using Submodule.mem_colon_singleton.mp h1

/-- **`B = S⁻¹R` is Noetherian**, as a localization of `R`. -/
theorem isNoetherianRing_B : IsNoetherianRing (B_135 prm) :=
  IsLocalization.isNoetherianRing (S_135 prm) (B_135 prm) (isNoetherianRing_R prm)

/-! ### `A = k + rad(B)` is Noetherian

No Eakin–Nagata: write `𝔍 = rad(B) ⊆ A`.  For an `A`-submodule `N ⊆ B`, let `N' = B·N` (an ideal of
the Noetherian ring `B`, generated by a finite `G ⊆ N`) and `C = 𝔍·N'`.  Then `C ⊆ N` (as
`𝔍·B ⊆ A`), and `C` is finitely generated over `A` because `B` is finite over `A`.  Every `b ∈ B`
is `c + d·x + j` with `c, d ∈ k`, `j ∈ 𝔍` (`B = A + A·x`), so every `n ∈ N` is
`∑ c_g g + ∑ d_g x g + (element of C)`.  The `d ∈ k^G` that occur form a `k`-subspace `W` of the
finite-dimensional `k^G`; a finite `k`-basis of `W` together with `G` and generators of `C`
generates `N` over `A`.  So `B` is a Noetherian `A`-module, and so is `A ⊆ B`. -/

theorem mul_mem_of_mem_A {N : Submodule (A_135 prm) (B_135 prm)} {a y : B_135 prm}
    (ha : a ∈ A_135 prm) (hy : y ∈ N) : a * y ∈ N :=
  N.smul_mem ⟨a, ha⟩ hy

theorem jacobson_le_A {j : B_135 prm} (hj : j ∈ Ring.jacobson (B_135 prm)) : j ∈ A_135 prm :=
  ⟨0, j, hj, by simp⟩

/-- `𝔍·(B·N) ⊆ N`. -/
theorem jac_mul_mem {N : Submodule (A_135 prm) (B_135 prm)} {y : B_135 prm}
    (hy : y ∈ Submodule.span (B_135 prm) (N : Set (B_135 prm))) :
    ∀ j ∈ Ring.jacobson (B_135 prm), j * y ∈ N := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact fun j hj => mul_mem_of_mem_A prm (jacobson_le_A prm hj) hy
  | zero => exact fun j _ => by simp
  | add y z _ _ hy hz => exact fun j hj => by rw [mul_add]; exact N.add_mem (hy j hj) (hz j hj)
  | smul b y _ hy =>
      intro j hj
      rw [smul_eq_mul, ← mul_assoc]
      exact hy _ (Ideal.mul_mem_right _ _ hj)

/-- Every `β ∈ B` is `c + d·x` modulo `rad(B)`, with `c, d ∈ k`. -/
theorem exists_decomp (β : B_135 prm) : ∃ c d : R_135k prm,
    β - kToB_135 prm c - kToB_135 prm d * xB prm ∈ Ring.jacobson (B_135 prm) := by
  obtain ⟨a, ⟨c', r, hr, rfl⟩, c, rfl⟩ := exists_eq_add_mul_xB prm β
  exact ⟨c', c, by convert hr using 1; ring⟩

/-- **Every `A`-submodule of `B` is finitely generated.** -/
theorem fg_submodule (N : Submodule (A_135 prm) (B_135 prm)) : N.FG := by
  classical
  have := isNoetherianRing_B prm
  obtain ⟨G, hGN, hG⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := B_135 prm)
    (N : Set (B_135 prm))).mp (IsNoetherian.noetherian _)
  let C : Ideal (B_135 prm) :=
    Ring.jacobson (B_135 prm) * Submodule.span (B_135 prm) (N : Set (B_135 prm))
  have hCfg : (C.restrictScalars (A_135 prm)).FG :=
    Submodule.FG.restrictScalars (IsNoetherian.noetherian C)
  have hCN : C.restrictScalars (A_135 prm) ≤ N := by
    intro y hy
    change y ∈ C at hy
    exact Submodule.mul_induction_on hy (fun j hj z hz => jac_mul_mem prm hz j hj)
      (fun a b ha hb => N.add_mem ha hb)
  let v : (G → R_135k prm) → B_135 prm := fun d => ∑ g : G, kToB_135 prm (d g) * xB prm * g
  have hv_add : ∀ d e, v (d + e) = v d + v e := by
    intro d e
    simp only [v, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hv_smul : ∀ (c : R_135k prm) d, v (c • d) = kToB_135 prm c * v d := by
    intro c d
    simp only [v, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hv_zero : v 0 = 0 := by simp [v]
  let W : Submodule (R_135k prm) (G → R_135k prm) :=
    { carrier := {d | v d ∈ N}
      add_mem' := fun {d e} hd he => by
        change v (d + e) ∈ N
        rw [hv_add]; exact N.add_mem hd he
      zero_mem' := by
        change v 0 ∈ N
        rw [hv_zero]; exact N.zero_mem
      smul_mem' := fun c d hd => by
        change v (c • d) ∈ N
        rw [hv_smul]; exact mul_mem_of_mem_A prm (kToB_mem_A prm c) hd }
  obtain ⟨D, hD⟩ := (IsNoetherian.noetherian W : W.FG)
  let T : Submodule (A_135 prm) (B_135 prm) :=
    Submodule.span (A_135 prm) ((G : Set (B_135 prm)) ∪ v '' (D : Set (G → R_135k prm)))
      ⊔ C.restrictScalars (A_135 prm)
  have hTfg : T.FG :=
    (Submodule.fg_span ((G.finite_toSet).union (D.finite_toSet.image v))).sup hCfg
  have hspan : ∀ e ∈ Submodule.span (R_135k prm) (D : Set (G → R_135k prm)),
      v e ∈ Submodule.span (A_135 prm) (v '' (D : Set (G → R_135k prm))) := by
    intro e he
    induction he using Submodule.span_induction with
    | mem e he => exact Submodule.subset_span ⟨e, he, rfl⟩
    | zero => rw [hv_zero]; exact Submodule.zero_mem _
    | add e f _ _ he hf => rw [hv_add]; exact Submodule.add_mem _ he hf
    | smul a e _ he => rw [hv_smul]; exact mul_mem_of_mem_A prm (kToB_mem_A prm a) he
  suffices hNT : N = T by rw [hNT]; exact hTfg
  apply le_antisymm
  · intro n hn
    have hnI : n ∈ Submodule.span (B_135 prm) (Set.range fun g : G => (g : B_135 prm)) := by
      have hr : (Set.range fun g : G => (g : B_135 prm)) = G := by ext; simp
      rw [hr, ← hG]
      exact Submodule.subset_span hn
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun (B_135 prm)).mp hnI
    choose c d hcd using fun g => exists_decomp prm (b g)
    let rest : B_135 prm :=
      ∑ g : G, (b g - kToB_135 prm (c g) - kToB_135 prm (d g) * xB prm) * g
    let cg : B_135 prm := ∑ g : G, kToB_135 prm (c g) * g
    have hsplit : n = cg + v d + rest := by
      rw [← hb]
      simp only [cg, v, rest, smul_eq_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hrest : rest ∈ C := Ideal.sum_mem _ fun g _ =>
      Ideal.mul_mem_mul (hcd g) (Submodule.subset_span (hGN g.property))
    have hcg : cg ∈ N := Submodule.sum_mem _ fun g _ =>
      mul_mem_of_mem_A prm (kToB_mem_A prm _) (hGN g.property)
    have hdW : d ∈ W := by
      change v d ∈ N
      have : v d = n - cg - rest := by rw [hsplit]; ring
      rw [this]
      exact N.sub_mem (N.sub_mem hn hcg) (hCN hrest)
    rw [← hD] at hdW
    have hvT := hspan d hdW
    rw [hsplit]
    refine T.add_mem (T.add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_left ?_))
      (Submodule.mem_sup_right hrest)
    · exact Submodule.sum_mem _ fun g _ => mul_mem_of_mem_A prm (kToB_mem_A prm _)
        (Submodule.subset_span (Or.inl g.property))
    · exact Submodule.span_mono Set.subset_union_right hvT
  · refine sup_le (Submodule.span_le.mpr (Set.union_subset hGN ?_)) hCN
    rintro _ ⟨e, he, rfl⟩
    have : e ∈ W := hD ▸ Submodule.subset_span he
    exact this

instance isNoetherian_A_B : IsNoetherian (A_135 prm) (B_135 prm) := ⟨fg_submodule prm⟩

/-- **`A = k + rad(B)` is Noetherian**: it is an `A`-submodule of the Noetherian `A`-module `B`. -/
theorem isNoetherianRing_A : IsNoetherianRing (A_135 prm) :=
  isNoetherianRing_iff.mpr <|
    isNoetherian_of_injective (Algebra.linearMap (A_135 prm) (B_135 prm)) Subtype.val_injective

end R_135

namespace R_135

open R_135

variable (prm : R_135.Param.{u})

/-! ### `R_𝔪` is a DVR -/

theorem maximalIdeal_Dm :
    IsLocalRing.maximalIdeal (Localization.AtPrime (m_135 prm)) =
      Ideal.span {algebraMap (R_135T prm) (Localization.AtPrime (m_135 prm)) (x_135 prm)} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  change Ideal.map _ (Ideal.span {x_135 prm}) = _
  rw [Ideal.map_span, Set.image_singleton]

instance instIsDomainDm : IsDomain (Localization.AtPrime (m_135 prm)) :=
  IsLocalization.isDomain_localization (m_135 prm).primeCompl_le_nonZeroDivisors

/-- **`R_𝔪` is a DVR** (as a Dedekind domain): a Noetherian local domain whose maximal ideal
`(x)` is principal and nonzero. -/
theorem isDedekindDomain_Dm : IsDedekindDomain (Localization.AtPrime (m_135 prm)) := by
  have : IsNoetherianRing (R_135T prm) := R_135.isNoetherianRing_R prm
  have : IsNoetherianRing (Localization.AtPrime (m_135 prm)) :=
    IsLocalization.isNoetherianRing (m_135 prm).primeCompl _ inferInstance
  have hx : algebraMap (R_135T prm) (Localization.AtPrime (m_135 prm)) (x_135 prm) ≠ 0 := by
    rw [ne_eq, ← map_zero (algebraMap (R_135T prm) (Localization.AtPrime (m_135 prm)))]
    exact (IsLocalization.injective (Localization.AtPrime (m_135 prm))
      (m_135 prm).primeCompl_le_nonZeroDivisors).ne (x_ne_zero prm)
  refine ((IsDiscreteValuationRing.TFAE (Localization.AtPrime (m_135 prm)) ?_).out 3 5).mpr
    (⟨⟨_, maximalIdeal_Dm prm⟩⟩ : (IsLocalRing.maximalIdeal _).IsPrincipal)
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, maximalIdeal_Dm, Ideal.span_singleton_eq_bot]
  exact hx

/-- **`R_𝔪` has geometrically regular formal fibres** in characteristic `0`. -/
theorem hasGRFF_Dm :
    HasGeometricallyRegularFormalFibers (Localization.AtPrime (m_135 prm)) := by
  have := isDedekindDomain_Dm prm
  have : CharZero (Localization.AtPrime (m_135 prm)) :=
    (RingHom.charZero_iff ((algebraMap (R_135T prm) (Localization.AtPrime (m_135 prm))).comp
      (algebraMap (R_135k prm) (R_135T prm))).injective).mp inferInstance
  exact (isGrothendieckRing_of_charZero_dimensionLEOne _).hasGeometricallyRegularFormalFibers

/-! ### Primes not containing `x` -/

/-- **`R_P = k[x, z]_{P ∩ k[x, z]}` for `x ∉ P`**, so `R_P` has geometrically regular formal
fibres. -/
theorem hasGRFF_of_x_notMem (P : Ideal (R_135T prm)) [P.IsPrime] (hx : x_135 prm ∉ P) :
    HasGeometricallyRegularFormalFibers (Localization.AtPrime P) := by
  let T := Polynomial (Polynomial (R_135k prm))
  let Q : Ideal T := P.comap (phiR prm)
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  let : Algebra T (Localization.AtPrime P) :=
    ((algebraMap (R_135T prm) (Localization.AtPrime P)).comp (phiR prm)).toAlgebra
  have hu : ∀ t : R_135T prm, t ∉ P →
      IsUnit (algebraMap (R_135T prm) (Localization.AtPrime P) t) := fun t ht ↦
    IsLocalization.map_units (M := P.primeCompl) _ ⟨t, ht⟩
  have hxN : ∀ N : ℕ, x_135 prm ^ N ∉ P := fun N h ↦ hx (‹P.IsPrime›.mem_of_pow_mem N h)
  have : IsLocalization Q.primeCompl (Localization.AtPrime P) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, ha⟩
      exact hu _ ha
    · intro z
      obtain ⟨⟨f, t⟩, hz⟩ := IsLocalization.surj P.primeCompl z
      dsimp only at hz
      obtain ⟨N, F, hF⟩ := exists_phiR prm f
      obtain ⟨M, G, hG⟩ := exists_phiR prm (t : R_135T prm)
      have hGP : G * Polynomial.C (Polynomial.X ^ N) ∈ Q.primeCompl := by
        change phiR prm (G * Polynomial.C (Polynomial.X ^ N)) ∉ P
        rw [map_mul, phiR_C_X_pow, ← hG]
        intro h
        rcases ‹P.IsPrime›.mem_or_mem h with h | h
        · rcases ‹P.IsPrime›.mem_or_mem h with h | h
          · exact hxN M h
          · exact t.property h
        · exact hxN N h
      refine ⟨⟨F * Polynomial.C (Polynomial.X ^ M), ⟨_, hGP⟩⟩, ?_⟩
      change z * algebraMap (R_135T prm) (Localization.AtPrime P)
          (phiR prm (G * Polynomial.C (Polynomial.X ^ N))) =
        algebraMap (R_135T prm) (Localization.AtPrime P)
          (phiR prm (F * Polynomial.C (Polynomial.X ^ M)))
      simp only [map_mul, phiR_C_X_pow]
      rw [← hF, ← hG]
      simp only [map_mul, map_pow]
      rw [← hz]
      ring
    · intro a b h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      exact phiR_injective prm (IsLocalization.injective (Localization.AtPrime P)
        P.primeCompl_le_nonZeroDivisors h)
  have hT : IsGrothendieckRing T := (isGrothendieckRing_of_field (R_135k prm)).polynomial.polynomial
  exact DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv'
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q)
      (Localization.AtPrime P)).toRingEquiv (hT.2 Q)

/-! ### `R`, `B` and `A` are G-rings -/

/-- **`R = k[x, z₁, z₂, …]` is a G-ring** in characteristic `0`. -/
theorem isGrothendieckRing_R : IsGrothendieckRing (R_135T prm) := by
  refine ⟨R_135.isNoetherianRing_R prm, fun P hP ↦ ?_⟩
  by_cases hx : x_135 prm ∈ P
  · have hmP : m_135 prm = P := (m_135_isMaximal prm).eq_of_le hP.ne_top (by
      rw [m_135, Ideal.span_le, Set.singleton_subset_iff]; exact hx)
    subst hmP
    exact hasGRFF_Dm prm
  · exact hasGRFF_of_x_notMem prm P hx

/-- **`B = S⁻¹R` is a G-ring** in characteristic `0`. -/
theorem isGrothendieckRing_B : IsGrothendieckRing (B_135 prm) :=
  (isGrothendieckRing_R prm).of_isLocalization (S_135 prm) (B_135 prm)

/-- **`A = k + rad(B)` is a G-ring** in characteristic `0`: `A ⊆ B` is finite and the maximal
ideal `rad(B)` of `A` lies in the conductor. -/
theorem isGrothendieckRing_A : IsGrothendieckRing ↥(A_135 prm) := by
  have : IsLocalRing (A_135 prm) := isLocalRing_A prm
  have : IsNoetherianRing (A_135 prm) := R_135.isNoetherianRing_A prm
  refine IsGrothendieckRing.of_finite_of_conductor (B := B_135 prm) Subtype.val_injective
    (fun m hm b ↦ ?_) (isGrothendieckRing_B prm)
  have hmJ : (m : B_135 prm) ∈ Ring.jacobson (B_135 prm) :=
    (R_135_mem_maximalIdeal_iff prm m).mp hm
  exact ⟨⟨m * b, 0, m * b, Ideal.mul_mem_right b _ hmJ, by simp⟩, rfl⟩

end R_135

/-- **`PROP_000133` (G-ring) holds for `RING_000135`**, as Matsumura claims (34.B): the base field
`ℚ` has characteristic `0`.  Over a perfect field of characteristic `p > 0` the construction is
not a G-ring (`DartLean/Slop/Counterexamples/Issue185/`). -/
@[dart_ring_property]
theorem P_133_R_135 (prm : R_135.Param.{u}) : P_133 (R_135 prm) := by
  dsimp [P_133]
  exact ⟨⟨⟨mul_comm⟩⟩, R_135.isGrothendieckRing_A prm⟩

end DartLean
