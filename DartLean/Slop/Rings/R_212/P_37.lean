module

public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.Rings.R_212.Semilocal
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `RING_000212` is connected (`PROP_000037`)

`R = R₀[S⁻¹]` with `R₀ = K[X, Y]/I`, `I = (X_k(Y_n − 1) : n ≥ k)`, `S = R₀ ∖ (M ∪ Q)`.
Verdict: **has** — the only idempotents of `R` are `0` and `1`.

Argument.  The map `ψ : K[X, Y] → K[T]`, `X_n ↦ 0`, `Y_n ↦ T` kills `I` (every generator carries
a factor `X_k`), and on `R₀`

* `evM = ev_{T=0} ∘ ψ`,  `evQ = ev_{T=1} ∘ ψ`.

Elements of `S` have nonzero `evM`, hence nonzero image in `K[T]`, so `ψ` extends to
`Ψ : R → K(T)` (`R_212.lineLoc`).  If `e` is idempotent, `Ψ e ∈ {0, 1}` since `K(T)` is a field;
replacing `e` by `1 − e`, assume `Ψ e = 0`.  Writing `e = a/s`, `ψ a = 0`, so `evM' e = evQ' e = 0`.
Then `1 − e` survives both residue maps, so it is a unit (`R_212.isUnit_iff`), and
`e(1 − e) = 0` forces `e = 0`. -/

namespace R_212

variable (prm : R_212.Param.{u})

/-- `X_n ↦ 0`, `Y_n ↦ T` on `K[X, Y]`. -/
noncomputable def lineHomPoly : R_212Poly prm →+* Polynomial prm.K :=
  eval₂Hom Polynomial.C (Sum.elim 0 fun _ => Polynomial.X)

theorem I_212_le_ker_lineHomPoly : I_212 prm ≤ RingHom.ker (lineHomPoly prm) := by
  rw [I_212, Ideal.span_le]
  rintro _ ⟨k, n, -, rfl⟩
  simp [SetLike.mem_coe, RingHom.mem_ker, lineHomPoly]

/-- `ψ : R₀ → K[T]`, `x_n ↦ 0`, `y_n ↦ T`. -/
noncomputable def lineHom : R_212Base prm →+* Polynomial prm.K :=
  Ideal.Quotient.lift (I_212 prm) (lineHomPoly prm)
    fun _ ha => RingHom.mem_ker.mp (I_212_le_ker_lineHomPoly prm ha)

theorem eval_zero_lineHom (f : R_212Base prm) : (lineHom prm f).eval 0 = evM_212 prm f := by
  obtain ⟨f, rfl⟩ := π_212_surjective prm f
  have h : (Polynomial.evalRingHom (0 : prm.K)).comp (lineHomPoly prm)
      = MvPolynomial.eval (0 : ℕ ⊕ ℕ → prm.K) := by
    ext i
    · simp [lineHomPoly]
    · cases i <;> simp [lineHomPoly]
  exact congrArg (fun φ : R_212Poly prm →+* prm.K => φ f) h

theorem eval_one_lineHom (f : R_212Base prm) : (lineHom prm f).eval 1 = evQ_212 prm f := by
  obtain ⟨f, rfl⟩ := π_212_surjective prm f
  have h : (Polynomial.evalRingHom (1 : prm.K)).comp (lineHomPoly prm)
      = MvPolynomial.eval (φ_212 prm) := by
    ext i
    · simp [lineHomPoly]
    · cases i <;> simp [lineHomPoly, φ_212]
  exact congrArg (fun φ : R_212Poly prm →+* prm.K => φ f) h

/-- `Ψ : R → K(T)`, the extension of `ψ` to the localization. -/
noncomputable def lineLoc : R_212 prm →+* FractionRing (Polynomial prm.K) :=
  IsLocalization.lift (M := S_212 prm)
    (g := (algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K))).comp (lineHom prm))
    fun y => by
      refine isUnit_iff_ne_zero.mpr ?_
      rw [RingHom.comp_apply, ne_eq,
        IsFractionRing.to_map_eq_zero_iff (K := FractionRing (Polynomial prm.K))]
      intro h0
      apply evM_212_ne_zero_of_mem_S prm y.property
      rw [← eval_zero_lineHom, h0, Polynomial.eval_zero]

/-- If `Ψ r = 0` then `r` lies in both maximal ideals. -/
theorem ev_eq_zero_of_lineLoc_eq_zero (r : R_212 prm) (hr : lineLoc prm r = 0) :
    evM_212' prm r = 0 ∧ evQ_212' prm r = 0 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S_212 prm) r
  have ha : lineHom prm a = 0 := by
    have := (IsLocalization.lift_mk'_spec _ _ _ _).mp hr
    rw [mul_zero, RingHom.comp_apply,
      IsFractionRing.to_map_eq_zero_iff (K := FractionRing (Polynomial prm.K))] at this
    exact this
  refine ⟨(IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_, (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_⟩
  · rw [mul_zero, ← eval_zero_lineHom, ha, Polynomial.eval_zero]
  · rw [mul_zero, ← eval_one_lineHom, ha, Polynomial.eval_zero]

/-- An idempotent killed by `Ψ` is `0`. -/
theorem eq_zero_of_isIdempotentElem_of_lineLoc {e : R_212 prm} (he : IsIdempotentElem e)
    (h : lineLoc prm e = 0) : e = 0 := by
  obtain ⟨hM, hQ⟩ := ev_eq_zero_of_lineLoc_eq_zero prm e h
  have hu : IsUnit (1 - e) := (isUnit_iff prm _).mpr (by simp [hM, hQ])
  have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  simpa using (hu.mul_left_eq_zero).mp h0

end R_212

/-- **`PROP_000037` ("connected": no nontrivial idempotents) holds for `RING_000212`.** -/
@[dart_ring_property]
theorem P_37_R_212 (prm : R_212.Param.{u}) : P_37 (R_212 prm) := by
  intro e he
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map (R_212.lineLoc prm)) with h | h
  · exact .inl (R_212.eq_zero_of_isIdempotentElem_of_lineLoc prm he h)
  · refine .inr (sub_eq_zero.mp ?_).symm
    exact R_212.eq_zero_of_isIdempotentElem_of_lineLoc prm he.one_sub (by simp [h])

end DartLean
