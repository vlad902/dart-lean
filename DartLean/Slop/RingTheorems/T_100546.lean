module

public import DartLean.Slop.FPF.SemiperfectFPFSimpleInjective
public import DartLean.Slop.RingProperties.P_81.Def

@[expose] public section

universe u v w

namespace DartLean

/-! # `T_100546` — semiperfect + FPF + essential socle ⟹ Kasch

**Citation** (`T_100546/CITE.yaml`): T. G. Faticoni, *Semi-perfect FPF rings and applications*,
J. Algebra 107 (1987) 297–315, Lemma 5.2 (the "right Kasch" half of its proof).  Faticoni's step
"a nonsingular element of `E(e₂R)` generates a copy of `e₂R`" is replaced here by Camillo's
condition 1 (V. Camillo, *How injective is a semiperfect F.P.F. ring?*, Comm. Algebra 17 (1989)
1951–1954; `SPFPF.exists_mul_of_not_iso`), which avoids injective hulls of `e R` and the basic
ring.

**Proof** (`SPFPFKasch.P_81_left_of_P_25_of_P_79_of_P_101`, left-handed).  Write
`1 = ε₁ + ⋯ + εₙ` with local idempotents and uniform `R εᵢ` (Faith–Page 2.1A), and let `T` be a
set of representatives of the isomorphism types of the `R εᵢ`.
* Essential socle: each `R εₕ` contains a simple left ideal `Sₕ`.
* A simple module `M` with `e M ≠ 0` (`e` local) is `≅ R / ann(e m)`, and that annihilator only
  depends on `e` (`smul_eq_zero_of_smul_eq_zero`); so simple modules not killed by the same local
  idempotent are isomorphic (`nonempty_linearEquiv_of_smul_ne_zero`), and `e M ≠ 0` only depends
  on the isomorphism type of `R e` (`exists_smul_ne_zero_of_linearEquiv`).
* `Sₕ ≅ Sₕ'` forces `R εₕ ≅ R εₕ'` (`nonempty_linearEquiv_of_le_span`): by Camillo's condition 1
  both `Sₕ' → Sₕ` and its inverse are right multiplications, which makes `R εₕ'` a summand of
  `R εₕ`.
* Sending `h ∈ T` to the `g ∈ T` with `ε_g Sₕ ≠ 0` is thus injective, hence surjective; every
  simple `M` has `ε_g M ≠ 0` for some `g ∈ T`, so `M ≅ Sₕ` for the `h` with `h ↦ g`.

Only the socle of each `R εₕ` being nonzero is used (this is where *essential* socle enters:
a semiperfect FPF ring with merely nonzero socle need not be Kasch).
-/

namespace SPFPFKasch

open FaithPage PageFPF SPFPF

variable {R : Type u} [Ring R]

/-- For a local idempotent `e`, the annihilator of a nonzero `m = e m` in a module and of a
nonzero `n = e n` in a simple module: `x m = 0 → x n = 0`. -/
theorem smul_eq_zero_of_smul_eq_zero {e : R} (he : IsLocalIdempotent e)
    {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
    [IsSimpleModule R N] {m : M} {n : N} (hm : e • m = m) (hm0 : m ≠ 0) (hn : e • n = n)
    (hn0 : n ≠ 0) {x : R} (hx : x • m = 0) : x • n = 0 := by
  by_contra hxn
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp
    ((IsSimpleModule.span_singleton_eq_top R hxn).symm ▸ Submodule.mem_top (x := n))
  have hei := he.isIdempotentElem
  set c := e * y * x * e with hc
  have hcl : e * c = c := by simp only [hc, ← mul_assoc, hei.eq]
  have hcr : c * e = c := by simp only [hc, mul_assoc, hei.eq]
  have hcn : c • n = n := by
    rw [hc, mul_smul, mul_smul, mul_smul, hn, hy, hn]
  have hcm : c • m = 0 := by
    rw [hc, mul_smul, hm, mul_smul, hx, smul_zero]
  rcases he.mem_jacobson_or_isUnit c hcl hcr with hJ | ⟨b, -, -, -, hbc⟩
  · have hu : IsUnit (1 + (-1) * c) := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.1 hJ) _
    apply hn0
    rw [← hu.smul_eq_zero, add_smul, one_smul, mul_smul, hcn, neg_one_smul, add_neg_cancel]
  · apply hm0
    rw [← hm, ← hbc, mul_smul, hcm, smul_zero]

/-- Two simple modules not killed by the same local idempotent are isomorphic. -/
theorem nonempty_linearEquiv_of_smul_ne_zero {e : R} (he : IsLocalIdempotent e)
    {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
    [IsSimpleModule R M] [IsSimpleModule R N] {m : M} {n : N} (hm : e • m ≠ 0)
    (hn : e • n ≠ 0) : Nonempty (M ≃ₗ[R] N) := by
  have hei := he.isIdempotentElem
  have hm' : e • e • m = e • m := by rw [← mul_smul, hei.eq]
  have hn' : e • e • n = e • n := by rw [← mul_smul, hei.eq]
  set f := LinearMap.toSpanSingleton R M (e • m)
  set g := LinearMap.toSpanSingleton R N (e • n)
  have hker : LinearMap.ker f = LinearMap.ker g := by
    ext x
    simp only [LinearMap.mem_ker, f, g, LinearMap.toSpanSingleton_apply]
    exact ⟨smul_eq_zero_of_smul_eq_zero he hm' hm hn' hn,
      smul_eq_zero_of_smul_eq_zero he hn' hn hm' hm⟩
  exact ⟨(f.quotKerEquivOfSurjective (IsSimpleModule.toSpanSingleton_surjective R hm)).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      (g.quotKerEquivOfSurjective (IsSimpleModule.toSpanSingleton_surjective R hn)))⟩

/-- `a M ≠ 0` only depends on the isomorphism type of `R a`. -/
theorem exists_smul_ne_zero_of_linearEquiv {a b : R} (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b) (φ : ↥(Ideal.span ({a} : Set R)) ≃ₗ[R] ↥(Ideal.span ({b} : Set R)))
    {M : Type v} [AddCommGroup M] [Module R M] {m : M} (hm : a • m ≠ 0) :
    ∃ m' : M, b • m' ≠ 0 := by
  obtain ⟨p, q, hp, -, hx⟩ := exists_mul_of_linearEquiv ha hb φ
  refine ⟨q • m, fun h => hm ?_⟩
  have : a = a * p * b * q := by rw [mul_assoc a p b, hp, hx a ha.eq]
  rw [this, mul_smul, mul_smul, h, smul_zero]

/-- Some idempotent of a complete orthogonal family does not kill a given nonzero element. -/
theorem exists_smul_ne_zero {n : ℕ} {ε : Fin n → R} (hc : CompleteOrthogonalIdempotents ε)
    {M : Type v} [AddCommGroup M] [Module R M] {m : M} (hm : m ≠ 0) : ∃ j, ε j • m ≠ 0 := by
  by_contra h
  push Not at h
  apply hm
  rw [← one_smul R m, ← hc.complete, Finset.sum_smul]
  exact Finset.sum_eq_zero fun j _ => h j

/-- **Isomorphic simple subideals force isomorphic principal ideals.**  Over a left FPF ring
presented by complete orthogonal local idempotents with uniform `R εᵢ`, if simple left ideals
`Sᵢ ≤ R εᵢ` and `Sⱼ ≤ R εⱼ` are isomorphic then so are `R εᵢ` and `R εⱼ`.  (Camillo's condition 1
makes both `Sⱼ → Sᵢ` and its inverse right multiplications.) -/
theorem nonempty_linearEquiv_of_le_span (hFPF : P_79.{u}.left R) {n : ℕ} {ε : Fin n → R}
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ j, IsLocalIdempotent (ε j))
    (huni : ∀ i, IsUniformSubmodule (Ideal.span {ε i} : Submodule R R)) {i j : Fin n}
    {Si Sj : Ideal R} (hSi : Si ≤ Ideal.span {ε i}) (hSj : Sj ≤ Ideal.span {ε j})
    (hSj0 : Sj ≠ ⊥) (σ : Sj ≃ₗ[R] Si) :
    Nonempty (↥(Ideal.span ({ε i} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ε j} : Set R))) := by
  by_contra hnot
  have hnot' : ¬ Nonempty (↥(Ideal.span ({ε j} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ε i} : Set R))) :=
    fun ⟨φ⟩ => hnot ⟨φ.symm⟩
  obtain ⟨a, ha⟩ := exists_mul_of_not_iso hFPF hc hloc huni i j hnot Sj hSj
    (Si.subtype ∘ₗ σ.toLinearMap) (by
      rintro _ ⟨x, rfl⟩
      exact hSi (σ x).property)
  obtain ⟨b, hb⟩ := exists_mul_of_not_iso hFPF hc hloc huni j i hnot' Si hSi
    (Sj.subtype ∘ₗ σ.symm.toLinearMap) (by
      rintro _ ⟨x, rfl⟩
      exact hSj (σ.symm x).property)
  set e := ε j with he_def
  set f := ε i with hf_def
  have hei : IsIdempotentElem e := hc.idem j
  have hfi : IsIdempotentElem f := hc.idem i
  -- `x a b = x` on `Sj`
  have hab : ∀ x ∈ Sj, x * a ∈ Si ∧ x * a * b = x := by
    intro x hx
    have h1 : (σ ⟨x, hx⟩ : R) = x * a := ha x hx
    have hxa : x * a ∈ Si := h1 ▸ (σ ⟨x, hx⟩).property
    refine ⟨hxa, ?_⟩
    have h2 := hb (x * a) hxa
    have : (⟨x * a, hxa⟩ : Si) = σ ⟨x, hx⟩ := Subtype.ext h1.symm
    rw [this] at h2
    simpa using h2.symm
  obtain ⟨x0, hx0, hx00⟩ := (Submodule.ne_bot_iff _).mp hSj0
  set c := e * a * f * b * e with hc_def
  have hcl : e * c = c := by simp only [hc_def, ← mul_assoc, hei.eq]
  have hcr : c * e = c := by simp only [hc_def, mul_assoc, hei.eq]
  have hx0c : x0 * c = x0 := by
    obtain ⟨hxa, hxab⟩ := hab x0 hx0
    have h1 : x0 * e = x0 := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (hSj hx0)
    have h2 : x0 * a * f = x0 * a := (TauCeti.mem_span_singleton_iff_mul_eq_self hfi).mp (hSi hxa)
    have h3 : x0 * a * b * e = x0 * a * b := by
      rw [hxab]; exact h1
    calc x0 * c = x0 * e * a * f * b * e := by simp only [hc_def, mul_assoc]
      _ = x0 := by rw [h1, h2, h3, hxab]
  rcases (hloc j).mem_jacobson_or_isUnit c hcl hcr with hJ | ⟨w, -, hwe, -, hwc⟩
  · have hu : IsUnit (1 + (-1) * c) :=
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.1 hJ) _
    apply hx00
    have : x0 * (1 + (-1) * c) = 0 := by
      rw [mul_add, mul_one, ← mul_assoc, mul_neg_one, neg_mul, hx0c, add_neg_cancel]
    exact (hu.mul_left_eq_zero).mp this
  · have ht : w * e * a * f * f = w * e * a * f := by rw [mul_assoc _ f f, hfi.eq]
    have ht' : f * b * e * e = f * b * e := by rw [mul_assoc _ e e, hei.eq]
    set α : ↥(Ideal.span ({e} : Set R)) →ₗ[R] ↥(Ideal.span ({f} : Set R)) := mulRightMap ht hfi
    set β : ↥(Ideal.span ({f} : Set R)) →ₗ[R] ↥(Ideal.span ({e} : Set R)) := mulRightMap ht' hei
    have hβα : ∀ y, β (α y) = y := by
      intro y
      apply Subtype.ext
      simp only [α, β, mulRightMap_apply]
      have key : (w * e * a * f) * (f * b * e) = w * c := by
        calc (w * e * a * f) * (f * b * e) = w * (e * a * (f * f) * b * e) := by noncomm_ring
          _ = w * c := by rw [hfi.eq]
      rw [mul_assoc (y : R), key, hwc]
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp y.property
    exact hnot' (nonempty_linearEquiv_of_split (hloc j) (hloc i) α β hβα)

/-- **T_100546, left-handed core**: a semiperfect, left FPF ring with essential left socle is left
Kasch. -/
theorem P_81_left_of_P_25_of_P_79_of_P_101 (h25 : P_25 R) (hFPF : P_79.{u}.left R)
    (h101 : P_101.left R) : P_81.left R := by
  classical
  obtain ⟨n, ε, hc, hloc, huni⟩ := exists_decomposition h25 hFPF
  obtain ⟨T, hTall, hTdist⟩ := exists_reps ε
  -- a simple left ideal inside each `R εₕ`
  have hS : ∀ h, ∃ S : Ideal R, IsSimpleModule R S ∧ S ≤ Ideal.span {ε h} := by
    intro h
    have hne : (Ideal.span {ε h} : Ideal R) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact (hloc h).ne_zero
    have h0 := h101 _ hne
    have : IsSemisimpleModule R ↥(Ring.socle R ⊓ Ideal.span {ε h}) :=
      IsSemisimpleModule.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective _)
    rcases IsSemisimpleModule.eq_bot_or_exists_simple_le (Ring.socle R ⊓ Ideal.span {ε h})
      with h' | ⟨S, hSle, hSs⟩
    · exact absurd h' h0
    · exact ⟨S, hSs, hSle.trans inf_le_right⟩
  choose S hSs hSle using hS
  -- every module with `εⱼ M ≠ 0` has `ε_g M ≠ 0` for some representative `g ∈ T`
  have hrep : ∀ {M : Type u} [AddCommGroup M] [Module R M] (j : Fin n) (m : M),
      ε j • m ≠ 0 → ∃ g ∈ T, ∃ m' : M, ε g • m' ≠ 0 := by
    intro M _ _ j m hm
    obtain ⟨g, hg, ⟨φ⟩⟩ := hTall j
    exact ⟨g, hg, exists_smul_ne_zero_of_linearEquiv (hc.idem j) (hc.idem g) φ hm⟩
  have hSrep : ∀ h, ∃ g ∈ T, ∃ s : S h, ε g • s ≠ 0 := by
    intro h
    have := hSs h
    have := IsSimpleModule.nontrivial R (S h)
    obtain ⟨s, hs⟩ := exists_ne (0 : S h)
    obtain ⟨j, hj⟩ := exists_smul_ne_zero hc hs
    exact hrep j s hj
  choose g hgT hg using hSrep
  let F : T → T := fun h => ⟨g h, hgT h⟩
  have hFinj : Function.Injective F := by
    rintro ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ heq
    have hg' : g h₁ = g h₂ := congrArg Subtype.val heq
    obtain ⟨s₁, hs₁⟩ := hg h₁
    obtain ⟨s₂, hs₂⟩ := hg h₂
    rw [hg'] at hs₁
    have := hSs h₁
    have := hSs h₂
    obtain ⟨σ⟩ := nonempty_linearEquiv_of_smul_ne_zero (hloc (g h₂)) hs₁ hs₂
    have hS0 : S h₁ ≠ ⊥ := (isSimpleModule_iff_isAtom.mp (hSs h₁)).ne_bot
    have hiso := nonempty_linearEquiv_of_le_span hFPF hc hloc huni (hSle h₂) (hSle h₁) hS0 σ
    by_contra hne
    exact hTdist h₂ hh₂ h₁ hh₁ (fun h => hne (Subtype.ext h.symm)) hiso
  have hFsurj : Function.Surjective F := Finite.injective_iff_surjective.mp hFinj
  intro M _ _ hM
  have := IsSimpleModule.nontrivial R M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨j, hj⟩ := exists_smul_ne_zero hc hm
  obtain ⟨g₀, hg₀, ⟨φ⟩⟩ := hTall j
  obtain ⟨m', hm'⟩ := exists_smul_ne_zero_of_linearEquiv (hc.idem j) (hc.idem g₀) φ hj
  obtain ⟨⟨h, hh⟩, hFh⟩ := hFsurj ⟨g₀, hg₀⟩
  have hgh : g h = g₀ := congrArg Subtype.val hFh
  obtain ⟨s, hs⟩ := hg h
  rw [hgh] at hs
  have := hSs h
  exact ⟨S h, hSs h, nonempty_linearEquiv_of_smul_ne_zero (hloc g₀) hm' hs⟩

end SPFPFKasch

variable {R : Type u} [Ring R]

/-- **T_100546, mirror** (side codes `0 ∧ 2 ∧ 2 ⟹ 2`): *semiperfect ∧ left FPF ∧ essential left socle
⟹ left Kasch*. -/
theorem T_100546_left : P_25 R ∧ P_79.{u}.left R ∧ P_101.left R → P_81.left R :=
  fun ⟨h25, h79, h101⟩ => SPFPFKasch.P_81_left_of_P_25_of_P_79_of_P_101 h25 h79 h101

/-- **T_100546** (matching `T_100546/LOG.yaml`, side codes `0 ∧ 3 ∧ 3 ⟹ 3`). -/
@[dart_ring_theorem]
theorem T_100546 : P_25 R ∧ P_79.{u}.right R ∧ P_101.right R → P_81.right R :=
  fun ⟨h25, h79, h101⟩ =>
    SPFPFKasch.P_81_left_of_P_25_of_P_79_of_P_101 (R := Rᵐᵒᵖ) (P_25.symmetric h25) h79 h101

end DartLean
