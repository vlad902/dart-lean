module

public import DartLean.Slop.Rings.R_56.Def
public import DartLean.Slop.Rings.R_56.Center
public import TauCeti.Algebra.CentralSimple.TensorProduct

@[expose] public section

/-! # `RING_000056` has zero left socle: `¬ P_100.left (R_56 prm)`

The left socle of the Faith–Menal ring `R = T(S, D)` is `0`, while the right socle `0 ⊕ D` is
not (`R_56/Subsets.lean`).

Proof. `D` is central over `F` (`DartLean.R_56.isCentral_of_isExistentiallyClosed`), so
`S = D ⊗_F F(x)` is simple (TauCeti's `IsSimpleRing.tensorProduct`). Hence both
actions of `S` on `D` are faithful: `γ : S → D` and `ρ : S → (End_F D)ᵐᵒᵖ` are injective.
Let `I` be a minimal left ideal of `R`, and `0 ≠ x = (s, m) ∈ I`.
* If `s ≠ 0`, pick `n` with `n · s ≠ 0` (`ρ` injective); then `(0, n) x = (0, n · s) ∈ I`.
  So in any case `I` contains some `(0, w)` with `w ≠ 0`.
* Let `t = 1 ⊗ x - a ⊗ 1 ∈ S`. It has no left inverse: under the left action
  `d ⊗ p ↦ (w ↦ d w p(a))` of `S` on `D`, `t` kills `1`. It is nonzero, since `a` is not central
  in `D`. So `(t, 0)(0, w) = (0, γ(t) w)` is a nonzero element of `I`, hence generates `I`:
  `(0, w) = r (0, γ(t) w) = (0, γ(r₁ t) w)`, so `γ(r₁ t) = 1`, so `r₁ t = 1`. Contradiction.
-/

namespace DartLean

universe u

namespace R_56

open TensorProduct MulOpposite

variable (prm : R_56.Param.{u})

instance isCentral : Algebra.IsCentral prm.F prm.D :=
  isCentral_of_isExistentiallyClosed prm.existentiallyClosed

/-- `S = D ⊗_F F(x)` is simple. -/
instance isSimpleRing_S : IsSimpleRing (S prm) :=
  IsSimpleRing.tensorProduct prm.F prm.D (RatFunc prm.F)

theorem γ_injective : Function.Injective (γ prm) := (γ prm).toRingHom.injective

theorem ρ_injective : Function.Injective (ρ prm) := (ρ prm).toRingHom.injective

/-- `p ↦ (w ↦ w p(a))`. -/
noncomputable def rmulβ : RatFunc prm.F →ₐ[prm.F] Module.End prm.F prm.D where
  toFun p := LinearMap.mulRight prm.F (β prm p : prm.D)
  map_one' := by ext; simp
  map_mul' x y := by
    ext w
    simp only [map_mul, Subalgebra.coe_mul, LinearMap.mulRight_apply, mul_apply_eq_comp]
    rw [mul_assoc, K_comm]
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]
  commutes' r := by
    ext w
    change w * (β prm (algebraMap _ _ r) : prm.D) = _
    rw [AlgHom.commutes]
    simp [Algebra.smul_def, Algebra.commutes]

/-- The left action `d ⊗ p ↦ (w ↦ d w p(a))` of `S` on `D`. -/
noncomputable def ψ : S prm →ₐ[prm.F] Module.End prm.F prm.D :=
  Algebra.TensorProduct.lift (Algebra.lmul prm.F prm.D) (rmulβ prm) fun x y =>
    LinearMap.ext fun w => by simp [rmulβ, mul_assoc]

/-- `t = 1 ⊗ x - a ⊗ 1`. -/
noncomputable def t : S prm := (1 : prm.D) ⊗ₜ RatFunc.X - prm.a ⊗ₜ (1 : RatFunc prm.F)

theorem ψ_t_apply (w : prm.D) : ψ prm (t prm) w = w * prm.a - prm.a * w := by
  simp [ψ, t, rmulβ, β_X]

theorem not_left_inv_t (u : S prm) : u * t prm ≠ 1 := by
  intro h
  have := congrArg (fun f : S prm => ψ prm f 1) h
  simp only [map_mul, mul_apply_eq_comp, ψ_t_apply, one_mul, mul_one, sub_self, map_zero,
    map_one, one_apply_eq_self] at this
  exact zero_ne_one this

theorem t_ne_zero : t prm ≠ 0 := by
  intro h
  have hc : prm.a ∈ Subalgebra.center prm.F prm.D := by
    rw [Subalgebra.mem_center_iff]
    intro w
    have := ψ_t_apply prm w
    rw [h, map_zero, LinearMap.zero_apply, eq_comm, sub_eq_zero] at this
    exact this
  obtain ⟨k, hk⟩ := (Algebra.IsCentral.mem_center_iff prm.F).mp hc
  exact prm.transcendental (hk ▸ isAlgebraic_algebraMap k)

/-- The key lemma: `T(S, D)` has no minimal left ideal. -/
theorem not_isSimpleModule (I : Submodule (TrivSqZeroExt (S prm) prm.D)
    (TrivSqZeroExt (S prm) prm.D)) : ¬ IsSimpleModule (TrivSqZeroExt (S prm) prm.D) I := by
  intro hI
  have hatom : IsAtom I := isSimpleModule_iff_isAtom.mp hI
  -- every nonzero element of `I` generates `I`
  have hgen : ∀ x ∈ I, x ≠ 0 → ∀ y ∈ I, ∃ r : TrivSqZeroExt (S prm) prm.D, r * x = y := by
    intro x hx hx0 y hy
    have hle : Submodule.span _ {x} ≤ I := (Submodule.span_singleton_le_iff_mem _ _).mpr hx
    rcases hatom.le_iff.mp hle with h | h
    · exact absurd (Submodule.span_singleton_eq_bot.mp h) hx0
    · rw [← h] at hy
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨r, hr⟩
  -- a nonzero element of `I`
  have := IsSimpleModule.nontrivial (TrivSqZeroExt (S prm) prm.D) I
  obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (0 : I)
  have hx0' : x ≠ 0 := fun h => hx0 (Subtype.ext h)
  -- `I` contains some `(0, w)`, `w ≠ 0`
  obtain ⟨w, hw0, hwI⟩ : ∃ w : prm.D, w ≠ 0 ∧ TrivSqZeroExt.inr w ∈ I := by
    by_cases hs : x.fst = 0
    · refine ⟨x.snd, fun h => hx0' (TrivSqZeroExt.ext hs h), ?_⟩
      have : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext hs rfl
      rwa [← this]
    · have hρ : ρ prm x.fst ≠ 0 := fun h => hs (ρ_injective prm (h.trans (map_zero _).symm))
      obtain ⟨n, hn⟩ : ∃ n, unop (ρ prm x.fst) n ≠ 0 := by
        by_contra! hcon
        exact hρ (unop_injective (LinearMap.ext fun n => by simpa using hcon n))
      refine ⟨op x.fst • n, hn, ?_⟩
      have hmem := I.smul_mem (TrivSqZeroExt.inr n) hx
      have : (TrivSqZeroExt.inr n : TrivSqZeroExt (S prm) prm.D) • x =
          TrivSqZeroExt.inr (op x.fst • n) := by
        ext
        · simp [smul_eq_mul]
        · simp [smul_eq_mul]
      rwa [this] at hmem
  -- `(t, 0)(0, w) = (0, γ(t) w)` generates `I`
  have hγt : γ prm (t prm) ≠ 0 := fun h =>
    t_ne_zero prm (γ_injective prm (h.trans (map_zero _).symm))
  have hmem := I.smul_mem (TrivSqZeroExt.inl (t prm) : TrivSqZeroExt (S prm) prm.D) hwI
  have heq : (TrivSqZeroExt.inl (t prm) : TrivSqZeroExt (S prm) prm.D) • TrivSqZeroExt.inr w =
      (TrivSqZeroExt.inr (γ prm (t prm) * w) : TrivSqZeroExt (S prm) prm.D) := by
    ext
    · simp [smul_eq_mul]
    · simp [smul_eq_mul, smul_def]
  rw [heq] at hmem
  have hne : (TrivSqZeroExt.inr (γ prm (t prm) * w) : TrivSqZeroExt (S prm) prm.D) ≠ 0 :=
    fun h => mul_ne_zero hγt hw0 (by simpa using congrArg TrivSqZeroExt.snd h)
  obtain ⟨r, hr⟩ := hgen _ hmem hne _ hwI
  have hsnd := congrArg TrivSqZeroExt.snd hr
  simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr, op_zero,
    zero_smul, add_zero, smul_def] at hsnd
  have h1 : γ prm (r.fst * t prm) = 1 := by
    rw [map_mul]
    apply mul_right_cancel₀ hw0
    rw [one_mul, mul_assoc, hsnd]
  exact not_left_inv_t prm r.fst (γ_injective prm (h1.trans (map_one _).symm))

end R_56

end DartLean
