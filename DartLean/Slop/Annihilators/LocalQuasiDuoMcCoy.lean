module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.Distributive.Distributive
public import DartLean.Slop.Radicals.TNilpotent
public import DartLean.Slop.Annihilators.McCoyCornerTriangular
public import DartLean.Slop.Radicals.RadicalShape

@[expose] public section

/-! # Helpers for the local / quasi-duo / McCoy rules (T_100671, T_100681, T_100682)

* `isLocalRing_of_forall_isMaximal_eq`: a nontrivial ring whose maximal left ideals all equal one
  two-sided left ideal `M` is local.
* `exists_right_annihilator_of_P_96_of_P_81` (T_100671 core): in a left quasi-duo left Kasch ring,
  `f g = 0` with `g ≠ 0` forces a nonzero common right annihilator of the coefficients of `f`.
* `P_156_and_right_of_locallyNilpotent`: a local ring whose Jacobson radical is
  locally nilpotent is McCoy on both sides.
-/

universe u

namespace DartLean

namespace LocalQuasiDuoMcCoy

open Polynomial
open scoped Pointwise

variable {R : Type u} [Ring R]

/-! ### Unique maximal left ideal -/

/-- A nontrivial ring all of whose maximal left ideals equal a single left ideal `M` that is
closed under right multiplication is local: an element outside `M` has a left inverse (else it lies
in a maximal left ideal, i.e. in `M`), that left inverse is again outside `M` (as `M` is two-sided),
so it has a left inverse too, and the two coincide. -/
theorem isLocalRing_of_forall_isMaximal_eq [Nontrivial R] (M : Ideal R)
    (hM : ∀ x ∈ M, ∀ r : R, x * r ∈ M) (h : ∀ L : Ideal R, L.IsMaximal → L = M) :
    IsLocalRing R := by
  have hMne : M ≠ ⊤ := by
    obtain ⟨L, hL⟩ := Ideal.exists_maximal R
    exact h L hL ▸ hL.ne_top
  have hleft : ∀ x : R, x ∉ M → ∃ y, y * x = 1 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hspan : Ideal.span {x} ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ Ideal.span {x} := htop ▸ Submodule.mem_top
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h1
      exact hcon y hy
    obtain ⟨L, hL, hxL⟩ := Ideal.exists_le_maximal _ hspan
    exact hx (h L hL ▸ hxL (Ideal.mem_span_singleton_self x))
  have hunit : ∀ x : R, x ∉ M → IsUnit x := by
    intro x hx
    obtain ⟨y, hy⟩ := hleft x hx
    have hyM : y ∉ M := fun hyM => hMne ((Ideal.eq_top_iff_one _).mpr (hy ▸ hM y hyM x))
    obtain ⟨z, hz⟩ := hleft y hyM
    have hzx : z = x := by
      calc z = z * (y * x) := by rw [hy, mul_one]
        _ = (z * y) * x := by rw [mul_assoc]
        _ = x := by rw [hz, one_mul]
    subst hzx
    exact ⟨⟨z, y, hz, hy⟩, rfl⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : a ∈ M
  · refine Or.inr (hunit _ fun h1a => hMne ((Ideal.eq_top_iff_one _).mpr ?_))
    simpa using M.add_mem ha h1a
  · exact Or.inl (hunit a ha)

/-! ### T_100671: left quasi-duo ∧ left Kasch ⟹ right McCoy -/

/-- **T_100671's reduction.**  In a left quasi-duo ring, if `f g = 0` with `g ≠ 0`, then all
coefficients of `f` lie in one maximal left ideal.

Let `C` be the left ideal spanned by the coefficients of `g`, `K` a maximal submodule of `C`,
`V = C ⧸ K` (simple), `v ≠ 0` the image of a coefficient of `g` outside `K`, and
`𝔪 = l.ann(v)`, a maximal left ideal, two-sided by quasi-duo. Then `𝔪` kills `V` and every
`a ∉ 𝔪` acts injectively on `V`; the top-degree comparison in `f g = 0`, read in `V`, puts every
coefficient of `f` in `𝔪`. -/
theorem exists_isMaximal_coeff_mem (h96 : P_96.left R) {f g : R[X]} (hg : g ≠ 0)
    (hfg : f * g = 0) : ∃ 𝔪 : Ideal R, 𝔪.IsMaximal ∧ ∀ i, f.coeff i ∈ 𝔪 := by
  classical
  set C : Ideal R := Ideal.span (g.coeffs : Set R) with hC
  have hmemC : ∀ j, g.coeff j ∈ C := by
    intro j
    by_cases hj : g.coeff j = 0
    · rw [hj]; exact C.zero_mem
    · exact Ideal.subset_span (coeff_mem_coeffs hj)
  have hfin : Module.Finite R C := Module.Finite.iff_fg.mpr ⟨g.coeffs, rfl⟩
  set β : ℕ → C := fun j => ⟨g.coeff j, hmemC j⟩ with hβ
  have hCnt : Nontrivial C := by
    refine ⟨⟨β g.natDegree, 0, fun h => ?_⟩⟩
    have := congrArg Subtype.val h
    exact (leadingCoeff_ne_zero.mpr hg) this
  obtain ⟨K, hK⟩ : ∃ K : Submodule R C, IsCoatom K := by
    rcases IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule R C) with h | ⟨K, hK⟩
    · exact absurd h bot_ne_top
    · exact ⟨K, hK.1⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, β n₀ ∉ K := by
    by_contra hcon
    push Not at hcon
    apply hK.1
    rw [eq_top_iff]
    rintro c -
    have hle : C ≤ K.map C.subtype := by
      refine Ideal.span_le.mpr ?_
      intro x hx
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hx
      exact ⟨β n, hcon n, rfl⟩
    obtain ⟨k, hk, hkc⟩ := hle c.property
    rwa [show k = c from Subtype.ext hkc] at hk
  set V := C ⧸ K with hV
  have hsimple : IsSimpleModule R V := (isSimpleModule_iff_isCoatom).mpr hK
  set bv : ℕ → V := fun j => Submodule.Quotient.mk (β j) with hbv
  set v : V := bv n₀ with hv
  have hv0 : v ≠ 0 := by
    exact (Submodule.Quotient.mk_eq_zero K).not.mpr hn₀
  set φ : R →ₗ[R] V := LinearMap.toSpanSingleton R V v with hφ
  set 𝔪 : Ideal R := LinearMap.ker φ with h𝔪
  have hmem𝔪 : ∀ r : R, r ∈ 𝔪 ↔ r • v = 0 := fun r => by
    simp [h𝔪, hφ, LinearMap.toSpanSingleton_apply]
  have hrange : LinearMap.range φ = ⊤ := by
    have hne : LinearMap.range φ ≠ ⊥ := by
      intro hc
      have h1 : φ 1 ∈ LinearMap.range φ := ⟨1, rfl⟩
      rw [hc] at h1
      exact hv0 (by simpa [hφ, LinearMap.toSpanSingleton_apply] using h1)
    exact (hsimple.eq_bot_or_eq_top _).resolve_left hne
  have hspan : ∀ w : V, ∃ t : R, t • v = w := by
    intro w
    have hw : w ∈ LinearMap.range φ := hrange ▸ Submodule.mem_top
    obtain ⟨t, ht⟩ := hw
    exact ⟨t, by simpa [hφ, LinearMap.toSpanSingleton_apply] using ht⟩
  have hmax : 𝔪.IsMaximal := by
    obtain ⟨e⟩ : Nonempty ((R ⧸ 𝔪) ≃ₗ[R] V) :=
      ⟨(φ.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ hrange |>.trans Submodule.topEquiv)⟩
    have hs : IsSimpleModule R (R ⧸ 𝔪) := IsSimpleModule.congr e
    exact Ideal.isMaximal_def.mpr ((isSimpleModule_iff_isCoatom).mp hs)
  have hkill : ∀ m ∈ 𝔪, ∀ w : V, m • w = 0 := by
    intro m hm w
    obtain ⟨t, rfl⟩ := hspan w
    rw [smul_smul]
    exact (hmem𝔪 _).mp (h96 𝔪 hmax m hm t)
  have hinj : ∀ a : R, a ∉ 𝔪 → ∀ w : V, a • w = 0 → w = 0 := by
    intro a ha w haw
    obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv ha
    calc w = (1 : R) • w := (one_smul _ _).symm
      _ = y • (a • w) + i • w := by rw [← hyi, add_smul, mul_smul]
      _ = 0 := by rw [haw, smul_zero, hkill i hi w, add_zero]
  have hcoef : ∀ n, ∑ x ∈ Finset.antidiagonal n, f.coeff x.1 • bv x.2 = 0 := by
    intro n
    have hC0 : ∑ x ∈ Finset.antidiagonal n, f.coeff x.1 • β x.2 = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, smul_eq_mul, hβ, Submodule.coe_zero]
      rw [← coeff_mul, hfg, coeff_zero]
    have := congrArg K.mkQ hC0
    rw [map_sum, map_zero] at this
    simpa [hbv] using this
  refine ⟨𝔪, hmax, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨i₁, hi₁⟩ := hcon
  set S := f.support.filter (fun i => f.coeff i ∉ 𝔪) with hSdef
  set T := g.support.filter (fun j => bv j ≠ 0) with hTdef
  have hi₁S : i₁ ∈ S := by
    rw [hSdef, Finset.mem_filter]
    exact ⟨mem_support_iff.mpr (fun h => hi₁ (by rw [h]; exact 𝔪.zero_mem)), hi₁⟩
  have hn₀T : n₀ ∈ T := by
    rw [hTdef, Finset.mem_filter]
    refine ⟨mem_support_iff.mpr (fun h => hv0 ?_), hv0⟩
    rw [hv, hbv]
    simp only
    rw [show β n₀ = 0 from Subtype.ext (by simpa [hβ] using h)]
    simp
  set i₀ := S.max' ⟨i₁, hi₁S⟩ with hi₀
  set j₀ := T.max' ⟨n₀, hn₀T⟩ with hj₀
  have hi₀S : i₀ ∈ S := S.max'_mem _
  have hj₀T : j₀ ∈ T := T.max'_mem _
  have hcS : ∀ i, i₀ < i → f.coeff i ∈ 𝔪 := by
    intro i hlt
    by_contra hne
    have hmem : i ∈ S := by
      rw [hSdef, Finset.mem_filter]
      exact ⟨mem_support_iff.mpr (fun h => hne (by rw [h]; exact 𝔪.zero_mem)), hne⟩
    have := S.le_max' i hmem
    omega
  have hcT : ∀ j, j₀ < j → bv j = 0 := by
    intro j hlt
    by_contra hne
    have hmem : j ∈ T := by
      rw [hTdef, Finset.mem_filter]
      refine ⟨mem_support_iff.mpr (fun h => hne ?_), hne⟩
      rw [hbv]
      simp only
      rw [show β j = 0 from Subtype.ext (by simpa [hβ] using h)]
      simp
    have := T.le_max' j hmem
    omega
  have hzero := hcoef (i₀ + j₀)
  rw [Finset.sum_eq_single_of_mem ((i₀, j₀) : ℕ × ℕ) (Finset.mem_antidiagonal.mpr rfl)]
    at hzero
  · exact (Finset.mem_filter.mp hj₀T).2
      (hinj _ (Finset.mem_filter.mp hi₀S).2 _ hzero)
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rcases lt_trichotomy i i₀ with h | h | h
    · simp only
      rw [hcT j (by omega), smul_zero]
    · exact absurd (Prod.ext h (by simp only at hij ⊢; omega)) hne
    · exact hkill _ (hcS i h) _

/-- **T_100671's core.**  Left quasi-duo and left Kasch: if `f g = 0` with `g ≠ 0`, some `s ≠ 0`
right-annihilates every coefficient of `f`: they all lie in one maximal left ideal `𝔪`
(`exists_isMaximal_coeff_mem`), and Kasch embeds `R ⧸ 𝔪` into `R`; take `s` the image of `1`. -/
theorem exists_right_annihilator_of_P_96_of_P_81 (h96 : P_96.left R) (h81 : P_81.left R) {f g : R[X]}
    (hg : g ≠ 0) (hfg : f * g = 0) : ∃ s : R, s ≠ 0 ∧ ∀ i, f.coeff i * s = 0 := by
  obtain ⟨𝔪, hmax, hall⟩ := exists_isMaximal_coeff_mem h96 hg hfg
  have hs : IsSimpleModule R (R ⧸ 𝔪) := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hmax)
  -- Kasch: `R ⧸ 𝔪` embeds in `R`
  obtain ⟨I, -, ⟨e⟩⟩ := h81 (R ⧸ 𝔪 : Type u) hs
  have h1 : (Submodule.Quotient.mk 1 : R ⧸ 𝔪) ≠ 0 := fun h =>
    hmax.ne_top ((Ideal.eq_top_iff_one _).mpr ((Submodule.Quotient.mk_eq_zero 𝔪).mp h))
  refine ⟨(e (Submodule.Quotient.mk 1) : R), fun h => h1 (e.injective ?_), fun i => ?_⟩
  · rw [map_zero]; exact Subtype.ext h
  · have h2 : e (f.coeff i • Submodule.Quotient.mk 1) = f.coeff i • e (Submodule.Quotient.mk 1) :=
      e.map_smul _ _
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      (Submodule.Quotient.mk_eq_zero 𝔪).mpr (hall i), map_zero] at h2
    have := congrArg Subtype.val h2
    simpa using this.symm

/-- **T_100671** in DaRT form: left quasi-duo ∧ left Kasch ⟹ right McCoy. -/
theorem P_156_right_of_P_96_of_P_81 (h96 : P_96.left R) (h81 : P_81.left R) : P_156.right R :=
  McCoyCorner.P_156_right_of fun _ _ _ hg hfg => exists_right_annihilator_of_P_96_of_P_81 h96 h81 hg hfg

/-! ### Local rings with locally nilpotent radical are McCoy -/

/-- Some word in a finite set whose words of length `N` all vanish is nonzero but is killed by
every letter, on both sides. -/
theorem exists_ne_zero_mul_eq_zero [Nontrivial R] (G : Set R) {N : ℕ}
    (hN : ∀ y ∈ G ^ N, y = 0) :
    ∃ w : R, w ≠ 0 ∧ (∀ b ∈ G, w * b = 0) ∧ (∀ b ∈ G, b * w = 0) := by
  classical
  set P : ℕ → Prop := fun n => ∀ y ∈ G ^ n, y = 0 with hP
  have hP0 : ¬ P 0 := fun h => one_ne_zero (h 1 (by simp))
  have hex : ∃ n, P (n + 1) := by
    rcases N with _ | N
    · exact absurd hN hP0
    · exact ⟨N, hN⟩
  set n := Nat.find hex with hn
  have hPn1 : P (n + 1) := Nat.find_spec hex
  have hnPn : ¬ P n := by
    rcases hnn : n with _ | m
    · exact hP0
    · have hlt : m < Nat.find hex := by omega
      have := Nat.find_min hex hlt
      exact this
  simp only [hP, not_forall] at hnPn
  obtain ⟨w, hw, hw0⟩ := hnPn
  refine ⟨w, hw0, fun b hb => hPn1 _ ?_, fun b hb => hPn1 _ ?_⟩
  · rw [pow_succ]; exact Set.mul_mem_mul hw hb
  · rw [pow_succ']; exact Set.mul_mem_mul hb hw

/-- **Local Lemma, left-module half.** In a local ring, if `f g = 0` and some coefficient of `f`
is a unit, then `g = 0`.

`C = Σ R g_j`; with `p` the top index where `f` has a unit coefficient and `q` the top index with
`g_q ∉ J C`, the coefficient `p + q` of `f g` gives `f_p g_q ∈ J C`, so `g_q ∈ J C`. Hence
`C ≤ J C` and Nakayama (`Submodule.FG.eq_bot_of_le_jacobson_smul`) gives `C = 0`. -/
theorem eq_zero_of_isUnit_coeff [IsLocalRing R] {f g : R[X]} (hfg : f * g = 0) {p : ℕ}
    (hp : IsUnit (f.coeff p)) : g = 0 := by
  classical
  set C : Ideal R := Ideal.span (g.coeffs : Set R) with hC
  have hmemC : ∀ j, g.coeff j ∈ C := by
    intro j
    by_cases hj : g.coeff j = 0
    · rw [hj]; exact C.zero_mem
    · exact Ideal.subset_span (coeff_mem_coeffs hj)
  set JC : Submodule R R := Ring.jacobson R • C with hJC
  have hall : ∀ j, g.coeff j ∈ JC := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j₁, hj₁⟩ := hcon
    set S := f.support.filter (fun i => IsUnit (f.coeff i)) with hSdef
    set T := g.support.filter (fun j => g.coeff j ∉ JC) with hTdef
    have hpS : p ∈ S := by
      rw [hSdef, Finset.mem_filter]
      exact ⟨mem_support_iff.mpr hp.ne_zero, hp⟩
    have hj₁T : j₁ ∈ T := by
      rw [hTdef, Finset.mem_filter]
      exact ⟨mem_support_iff.mpr (fun h => hj₁ (by rw [h]; exact JC.zero_mem)), hj₁⟩
    set i₀ := S.max' ⟨p, hpS⟩ with hi₀
    set j₀ := T.max' ⟨j₁, hj₁T⟩ with hj₀
    have hi₀S : i₀ ∈ S := S.max'_mem _
    have hj₀T : j₀ ∈ T := T.max'_mem _
    have hcS : ∀ i, i₀ < i → f.coeff i ∈ Ring.jacobson R := by
      intro i hlt
      by_contra hne
      have hu : IsUnit (f.coeff i) := by
        by_contra hu
        exact hne (IsLocalRing.mem_jacobson_of_not_isUnit hu)
      have hmem : i ∈ S := by
        rw [hSdef, Finset.mem_filter]
        exact ⟨mem_support_iff.mpr hu.ne_zero, hu⟩
      have := S.le_max' i hmem
      omega
    have hcT : ∀ j, j₀ < j → g.coeff j ∈ JC := by
      intro j hlt
      by_contra hne
      have hmem : j ∈ T := by
        rw [hTdef, Finset.mem_filter]
        exact ⟨mem_support_iff.mpr (fun h => hne (by rw [h]; exact JC.zero_mem)), hne⟩
      have := T.le_max' j hmem
      omega
    have hzero : (f * g).coeff (i₀ + j₀) = 0 := by rw [hfg, coeff_zero]
    rw [coeff_mul, ← Finset.add_sum_erase (Finset.antidiagonal (i₀ + j₀))
      (fun x => f.coeff x.1 * g.coeff x.2)
      (Finset.mem_antidiagonal.mpr (rfl : (i₀, j₀).1 + (i₀, j₀).2 = i₀ + j₀))] at hzero
    have hrest : ∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
        f.coeff x.1 * g.coeff x.2 ∈ JC := by
      refine Submodule.sum_mem _ fun ⟨i, j⟩ hij => ?_
      obtain ⟨hne, hij⟩ := Finset.mem_erase.mp hij
      rw [Finset.mem_antidiagonal] at hij
      simp only at hij ⊢
      rcases lt_trichotomy i i₀ with h | h | h
      · exact JC.smul_mem (f.coeff i) (hcT j (by omega))
      · exact absurd (Prod.ext h (by simp only; omega)) hne
      · exact Submodule.smul_mem_smul (hcS i h) (hmemC j)
    have hterm : f.coeff i₀ * g.coeff j₀ ∈ JC := by
      have : f.coeff i₀ * g.coeff j₀ = -∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
          f.coeff x.1 * g.coeff x.2 := eq_neg_of_add_eq_zero_left hzero
      rw [this]
      exact JC.neg_mem hrest
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hi₀S).2
    apply (Finset.mem_filter.mp hj₀T).2
    have := JC.smul_mem ((u⁻¹ : Rˣ) : R) hterm
    rwa [smul_eq_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul] at this
  have hCle : C ≤ Ring.jacobson R • C := by
    refine Ideal.span_le.mpr ?_
    intro x hx
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hx
    exact hall n
  have hCbot := Submodule.FG.eq_bot_of_le_jacobson_smul ⟨g.coeffs, rfl⟩ hCle
  ext j
  rw [coeff_zero]
  exact (Submodule.eq_bot_iff _).mp hCbot _ (hmemC j)

/-- **Local Lemma, right-module half** (the mirror, via `Rᵐᵒᵖ`): in a local ring, if `f g = 0`
and some coefficient of `g` is a unit, then `f = 0`. -/
theorem eq_zero_of_isUnit_coeff' [IsLocalRing R] {f g : R[X]} (hfg : f * g = 0) {q : ℕ}
    (hq : IsUnit (g.coeff q)) : f = 0 := by
  have : IsLocalRing Rᵐᵒᵖ := P_23.symmetric (R := R) ‹_›
  set F := opRingEquiv R (MulOpposite.op g) with hF
  set G := opRingEquiv R (MulOpposite.op f) with hG
  have hFG : F * G = 0 := by
    rw [hF, hG, ← map_mul, ← MulOpposite.op_mul, hfg]
    simp
  have hFq : IsUnit (F.coeff q) := by
    rw [hF, coeff_opRingEquiv, MulOpposite.unop_op]
    exact hq.op
  have hG0 := eq_zero_of_isUnit_coeff hFG hFq
  rw [hG] at hG0
  simpa using hG0

/-- A local ring whose Jacobson radical is locally nilpotent (every finite subset
has all words of some length zero) is McCoy on both sides. By the Local Lemma every zero-divisor
pair `f g = 0` (`f, g ≠ 0`) has all coefficients in `J`; a nonzero word of maximal length in the
coefficients of `g` (resp. `f`) is then a left (resp. right) annihilator. -/
theorem P_156_and_right_of_locallyNilpotent [IsLocalRing R]
    (hLN : ∀ G : Finset R, (∀ x ∈ G, x ∈ Ring.jacobson R) →
      ∃ N : ℕ, ∀ y ∈ (G : Set R) ^ N, y = 0) :
    P_156.left R ∧ P_156.right R := by
  classical
  have hJ : ∀ x : R, ¬ IsUnit x → x ∈ Ring.jacobson R :=
    fun x hx => IsLocalRing.mem_jacobson_of_not_isUnit hx
  constructor
  · intro f g hf hg hfg
    have hgJ : ∀ x ∈ g.coeffs, x ∈ Ring.jacobson R := by
      intro x hx
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hx
      exact hJ _ fun hu => hf (eq_zero_of_isUnit_coeff' hfg hu)
    obtain ⟨N, hN⟩ := hLN g.coeffs hgJ
    obtain ⟨w, hw0, hw, -⟩ := exists_ne_zero_mul_eq_zero _ hN
    refine ⟨w, hw0, ?_⟩
    ext i
    rw [coeff_C_mul, coeff_zero]
    by_cases hi : g.coeff i = 0
    · rw [hi, mul_zero]
    · exact hw _ (coeff_mem_coeffs hi)
  · refine McCoyCorner.P_156_right_of fun f g hf hg hfg => ?_
    have hfJ : ∀ x ∈ f.coeffs, x ∈ Ring.jacobson R := by
      intro x hx
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hx
      exact hJ _ fun hu => hg (eq_zero_of_isUnit_coeff hfg hu)
    obtain ⟨N, hN⟩ := hLN f.coeffs hfJ
    obtain ⟨w, hw0, -, hw⟩ := exists_ne_zero_mul_eq_zero _ hN
    refine ⟨w, hw0, fun i => ?_⟩
    by_cases hi : f.coeff i = 0
    · rw [hi, zero_mul]
    · exact hw _ (coeff_mem_coeffs hi)

/-- **König's lemma for a left T-nilpotent ideal**: a finite subset `G` of a left T-nilpotent ideal
has all words of some length equal to zero (otherwise `HasLongWords G 1`, and the greedy recursion
`exists_hasLongWords_mul` builds a sequence in `G` with all initial products nonzero). Same
recursion as `isNilpotent_of_fg_of_isLeftTNilpotent`, without the two-sided f.g. ideal. -/
theorem exists_pow_eq_zero_of_isLeftTNilpotent {J : Ideal R} (hT : IsLeftTNilpotent J)
    (G : Finset R) (hGJ : ∀ g ∈ G, g ∈ J) : ∃ N : ℕ, ∀ y ∈ (G : Set R) ^ N, y = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : HasLongWords (G : Set R) 1 := by
    intro n
    obtain ⟨y, hy, hy0⟩ := hcon n
    exact ⟨y, hy, by rwa [one_mul]⟩
  choose g hgG hgExt using fun p : {x : R // HasLongWords (G : Set R) x} =>
    exists_hasLongWords_mul p.property
  set next : {x : R // HasLongWords (G : Set R) x} → {x : R // HasLongWords (G : Set R) x} :=
    fun p => ⟨(p : R) * g p, hgExt p⟩ with hnext
  set p₀ : {x : R // HasLongWords (G : Set R) x} := ⟨1, h1⟩ with hp₀
  set seq : ℕ → {x : R // HasLongWords (G : Set R) x} := fun n => next^[n] p₀ with hseq
  set f : ℕ → R := fun n => g (seq n) with hf
  have hfJ : ∀ i, f i ∈ J := fun i => hGJ _ (hgG (seq i))
  have hstep : ∀ n, ((seq (n + 1) : R)) = (seq n : R) * f n := by
    intro n
    rw [hseq]
    simp only [Function.iterate_succ_apply', hnext, hf, hseq]
  have hzero : (seq 0 : R) = 1 := by rw [hseq]; simp [hp₀]
  have hprod : ∀ n : ℕ, (seq (n + 1) : R) = (List.ofFn (fun i : Fin (n + 1) => f i)).prod := by
    intro n
    induction n with
    | zero => rw [hstep 0, hzero, one_mul]; simp
    | succ n ih =>
      have hlast : (List.ofFn (fun i : Fin (n + 1 + 1) => f i)).prod
          = (List.ofFn (fun i : Fin (n + 1) => f i)).prod * f (n + 1) := by
        rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
        simp
      rw [hstep (n + 1), ih, hlast]
  obtain ⟨n, hn⟩ := (isLeftTNilpotent_iff_old.mp hT) f hfJ
  exact ne_zero_of_hasLongWords (seq (n + 1)).property (by rw [hprod n, hn])

/-- Words over `op '' G` in `Rᵐᵒᵖ` are the `op`s of reversed words over `G`. -/
theorem op_mem_pow {G : Set R} : ∀ (n : ℕ) {y : R}, y ∈ G ^ n →
    MulOpposite.op y ∈ (MulOpposite.op '' G) ^ n
  | 0, y, hy => by
    rw [pow_zero, Set.mem_one] at hy
    simp [hy]
  | n + 1, y, hy => by
    rw [pow_succ] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hy
    rw [MulOpposite.op_mul, pow_succ']
    exact Set.mul_mem_mul ⟨b, hb, rfl⟩ (op_mem_pow n ha)

/-- Local ∧ T-nilpotent radical on either side ⟹ McCoy on both sides. -/
theorem P_156_and_right_of_P_23_of_P_97 (h23 : P_23 R) (h97 : P_97.left R ∨ P_97.right R) :
    P_156.left R ∧ P_156.right R := by
  have : IsLocalRing R := h23
  refine P_156_and_right_of_locallyNilpotent ?_
  rcases h97 with hl | hr
  · exact fun G hG => exists_pow_eq_zero_of_isLeftTNilpotent (isLeftTNilpotent_iff_old.mpr hl) G hG
  · intro G hG
    classical
    have : IsLocalRing Rᵐᵒᵖ := P_23.symmetric (R := R) h23
    set G' : Finset Rᵐᵒᵖ := G.image MulOpposite.op with hG'
    have hG'J : ∀ x ∈ G', x ∈ Ring.jacobson Rᵐᵒᵖ := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      refine IsLocalRing.mem_jacobson_of_not_isUnit fun hu => ?_
      exact DartLean.RadicalShape.not_isUnit_of_mem_jacobson (hG y hy) (isUnit_op.mp hu)
    obtain ⟨N, hN⟩ := exists_pow_eq_zero_of_isLeftTNilpotent (J := Ring.jacobson Rᵐᵒᵖ)
      (isLeftTNilpotent_iff_old.mpr hr) G' hG'J
    refine ⟨N, fun y hy => MulOpposite.op_injective ?_⟩
    rw [MulOpposite.op_zero]
    refine hN _ ?_
    rw [hG', Finset.coe_image]
    exact op_mem_pow N hy

end LocalQuasiDuoMcCoy

end DartLean
