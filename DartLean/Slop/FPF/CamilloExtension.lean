module

public import DartLean.Slop.FPF.SemiperfectFPFSimpleInjective

@[expose] public section

universe u

namespace DartLean

/-! # Camillo's extension conditions for semiperfect FPF rings, same-row case

V. Camillo, *How injective is a semiperfect f.p.f ring?*, Comm. Algebra 17 (1989) 1951–1954,
**Theorem**, conditions 1 and 2, with the proof of condition 2 on p. 1953.  Everything here is
left-handed (`P_79.left`, left ideals), the mirror of Camillo's right-handed statement.

Fix complete orthogonal local idempotents `εᵢ` with uniform `R εᵢ`.

* `isUniformSubmodule_span_of_fpf`: over a left FPF ring each `R εᵢ` is uniform (Faith–Page 2.1A,
  `InjectivityRules.uniform_of_fpf`).
* `exists_mul_of_ker_ne_zero` (**Camillo's condition 2**): a map `σ : X → R εᵢ` from a left ideal
  `X ≤ R εᵢ` with a nonzero kernel is right multiplication.  This is the `j = i`, kernel case of
  `SPFPF.exists_mul_of_not_iso_or_ker`, which proves conditions 1 and 2 together.
* `exists_mul_of_pair`: in a ring where distinct `R εᵢ` are non-isomorphic (e.g. a basic ring),
  for `u, v ∈ R εᵢ` with `u ≠ 0` and `r u + s v = 0 ⟹ s w = 0`, the map `r u + s v ↦ s w` is right
  multiplication by some `d` (so `u d = 0`, `v d = w`).  Componentwise into each `R εⱼ`, this is
  condition 1 for `j ≠ i` and condition 2 for `j = i`, whose kernel contains `u`.
-/

namespace CamilloExt

open FaithPage PageFPF SPFPF

variable {R : Type u} [Ring R] {n : ℕ} {ε : Fin n → R}

/-- Over a left FPF ring, each principal left ideal `R εᵢ` of a complete orthogonal family of
local idempotents is uniform. -/
theorem isUniformSubmodule_span_of_fpf (hFPF : P_79.{u}.left R)
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ j, IsLocalIdempotent (ε j)) (i : Fin n) :
    IsUniformSubmodule (Ideal.span {ε i} : Submodule R R) := by
  have hei := (hloc i).isIdempotentElem
  refine ⟨fun h => (hloc i).ne_zero (Ideal.span_singleton_eq_bot.mp h),
    fun K L hK hL hK0 hL0 hKL => ?_⟩
  rcases InjectivityRules.uniform_of_fpf hFPF hc hloc i
      (fun y hy => (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (hK hy))
      (fun y hy => (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (hL hy))
      (fun y hy1 hy2 => by
        have : y ∈ K ⊓ L := Submodule.mem_inf.mpr ⟨hy1, hy2⟩
        rwa [hKL, Submodule.mem_bot] at this) with h | h
  · exact hK0 (eq_bot_iff.mpr fun y hy => (Submodule.mem_bot R).mpr (h y hy))
  · exact hL0 (eq_bot_iff.mpr fun y hy => (Submodule.mem_bot R).mpr (h y hy))

/-- **Camillo's condition 2** (Camillo 1989, p. 1953): over a left FPF ring, presented by complete
orthogonal local idempotents with uniform principal left ideals, a map from a left ideal
`X ≤ R εᵢ` into `R εᵢ` with a nonzero kernel is right multiplication. -/
theorem exists_mul_of_ker_ne_zero (hFPF : P_79.{u}.left R) (hc : CompleteOrthogonalIdempotents ε)
    (hloc : ∀ j, IsLocalIdempotent (ε j))
    (huni : ∀ i, IsUniformSubmodule (Ideal.span {ε i} : Submodule R R)) (i : Fin n)
    (X : Ideal R) (hX : X ≤ Ideal.span {ε i}) (σ : X →ₗ[R] R)
    (hσ : LinearMap.range σ ≤ Ideal.span {ε i}) {x₀ : R} (hx₀X : x₀ ∈ X) (hx₀ : x₀ ≠ 0)
    (hσx₀ : σ ⟨x₀, hx₀X⟩ = 0) :
    ∃ a : R, ∀ (x : R) (hx : x ∈ X), σ ⟨x, hx⟩ = x * a :=
  exists_mul_of_not_iso_or_ker hFPF hc hloc huni i i X hX σ hσ (Or.inr ⟨x₀, hx₀X, hx₀, hσx₀⟩)

/-- **Pair-form extension** (Camillo 1989, conditions 1 and 2 combined): if distinct `R εⱼ` are
non-isomorphic, `u, v ∈ R εᵢ` with `u ≠ 0`, and `r u + s v = 0` forces `s w = 0`, then the map
`r u + s v ↦ s w` is right multiplication by some `d`: `u d = 0` and `v d = w`. -/
theorem exists_mul_of_pair (hFPF : P_79.{u}.left R) (hc : CompleteOrthogonalIdempotents ε)
    (hloc : ∀ j, IsLocalIdempotent (ε j))
    (hnot : ∀ i j, i ≠ j →
      ¬ Nonempty (↥(Ideal.span ({ε i} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ε j} : Set R))))
    (i : Fin n) {u v w : R} (hu : u * ε i = u) (hv : v * ε i = v) (hu0 : u ≠ 0)
    (hrel : ∀ r s : R, r * u + s * v = 0 → s * w = 0) :
    ∃ d : R, u * d = 0 ∧ v * d = w := by
  classical
  have huni := isUniformSubmodule_span_of_fpf hFPF hc hloc
  set φ : R × R →ₗ[R] R :=
    LinearMap.coprod (LinearMap.toSpanSingleton R R u) (LinearMap.toSpanSingleton R R v)
  set ψ : R × R →ₗ[R] R := (LinearMap.toSpanSingleton R R w).comp (LinearMap.snd R R R)
  have hφ : ∀ r s : R, φ (r, s) = r * u + s * v := fun r s => by simp [φ]
  have hψ : ∀ r s : R, ψ (r, s) = s * w := fun r s => by simp [ψ]
  have hle : LinearMap.ker φ ≤ LinearMap.ker ψ := by
    rintro ⟨r, s⟩ h
    rw [LinearMap.mem_ker, hφ] at h
    rw [LinearMap.mem_ker, hψ]
    exact hrel r s h
  set X : Ideal R := LinearMap.range φ
  set σ : X →ₗ[R] R := (LinearMap.ker φ).liftQ ψ hle ∘ₗ φ.quotKerEquivRange.symm.toLinearMap
  have key : ∀ (m : R × R) (h : φ m ∈ X), σ ⟨φ m, h⟩ = ψ m := by
    intro m h
    have : (⟨φ m, h⟩ : X) = φ.quotKerEquivRange (Submodule.Quotient.mk m) :=
      Subtype.ext (by rw [LinearMap.quotKerEquivRange_apply_mk])
    simp only [σ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, this,
      LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  have hX : X ≤ Ideal.span {ε i} := by
    rintro x ⟨⟨r, s⟩, rfl⟩
    refine (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem i)).mpr ?_
    rw [hφ, add_mul, mul_assoc, mul_assoc, hu, hv]
  have huX : u ∈ X := ⟨(1, 0), by rw [hφ]; simp⟩
  have hvX : v ∈ X := ⟨(0, 1), by rw [hφ]; simp⟩
  have hσu : σ ⟨u, huX⟩ = 0 := by
    have h := key (1, 0) (LinearMap.mem_range_self φ _)
    rw [hψ, zero_mul] at h
    rw [← h]; congr 2; rw [hφ]; simp
  have hσv : σ ⟨v, hvX⟩ = w := by
    have h := key (0, 1) (LinearMap.mem_range_self φ _)
    rw [hψ, one_mul] at h
    rw [← h]; congr 2; rw [hφ]; simp
  have hcomp : ∀ j, ∃ a : R, ∀ (x : R) (hx : x ∈ X), σ ⟨x, hx⟩ * ε j = x * a := by
    intro j
    set σj : X →ₗ[R] R := LinearMap.mulRight R (ε j) ∘ₗ σ
    have hσj : LinearMap.range σj ≤ Ideal.span {ε j} := by
      rintro _ ⟨x, rfl⟩
      refine (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem j)).mpr ?_
      simp only [σj, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
        mul_assoc, (hc.idem j).eq]
    by_cases hji : j = i
    · subst hji
      exact exists_mul_of_ker_ne_zero hFPF hc hloc huni j X hX σj hσj huX hu0
        (by simp only [σj, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
          hσu, zero_mul])
    · exact exists_mul_of_not_iso hFPF hc hloc huni j i (hnot j i hji) X hX σj hσj
  choose a ha using hcomp
  have hd : ∀ (x : R) (hx : x ∈ X), σ ⟨x, hx⟩ = x * ∑ j, a j := by
    intro x hx
    rw [Finset.mul_sum, ← Finset.sum_congr rfl fun j _ => ha j x hx, ← Finset.mul_sum,
      hc.complete, mul_one]
  exact ⟨∑ j, a j, by rw [← hd u huX, hσu], by rw [← hd v hvX, hσv]⟩

end CamilloExt

end DartLean
