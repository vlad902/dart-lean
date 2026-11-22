module

public import DartLean.Slop.Radicals.SemilocalRefutations
public import DartLean.Slop.Rings.R_212.Semilocal

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `RING_000212` is semilocal (`PROP_000024`)

DaRT records `has_on_left = true` / `has_on_right = true`: `R` is by construction the
semilocalization of `R₀` at the two maximal ideals `M` and `Q`, so it has exactly two maximal
ideals, `ker evM_212'` and `ker evQ_212'` (`R_212.le_or_le_of_ne_top`), and

    (evM_212', evQ_212') : R ↠ K × K

is a surjection whose kernel lies in `J(R)`.  `SemilocalRefute.P_24_of_surjective` then gives
`IsArtinianRing (R ⧸ J(R))` from `IsArtinianRing (K × K)`.

Surjectivity is the Chinese-remainder witness `c(1 − y₀) + d y₀`: `y₀` is `0` at `M` and `1` at
`Q`. -/

/-- **`PROP_000024` ("semilocal") holds for `RING_000212`.** -/
@[dart_ring_property]
theorem P_24_R_212 (prm : R_212.Param.{u}) : P_24 (R_212 prm) := by
  set f : R_212 prm →+* prm.K × prm.K := (evM_212' prm).prod (evQ_212' prm) with hf
  set a : R_212 prm := algebraMap (R_212Base prm) (R_212 prm) (y_212 prm 0) with ha
  have haM : evM_212' prm a = 0 := by rw [ha, evM_212'_algebraMap]; simp [y_212]
  have haQ : evQ_212' prm a = 1 := by rw [ha, evQ_212'_algebraMap]; simp [y_212, φ_212]
  refine SemilocalRefute.P_24_of_surjective f ?_ ?_ inferInstance
  · rintro ⟨c, d⟩
    refine ⟨R_212.cst prm c * (1 - a) + R_212.cst prm d * a, ?_⟩
    have h1 : evM_212' prm (R_212.cst prm c * (1 - a) + R_212.cst prm d * a) = c := by
      simp [haM]
    have h2 : evQ_212' prm (R_212.cst prm c * (1 - a) + R_212.cst prm d * a) = d := by
      simp [haQ]
    simp [hf, RingHom.prod_apply, h1, h2]
  · rw [Ring.jacobson_eq_sInf_isMaximal]
    refine le_sInf fun I hI => ?_
    have hImax : I.IsMaximal := hI
    intro x hx
    have hx' : evM_212' prm x = 0 ∧ evQ_212' prm x = 0 := by
      have hker := RingHom.mem_ker.mp hx
      rw [hf, RingHom.prod_apply] at hker
      simpa [Prod.ext_iff] using hker
    rcases R_212.le_or_le_of_ne_top prm I hImax.ne_top with hle | hle
    · rw [hImax.eq_of_le (R_212.ker_evM'_ne_top prm) hle]
      exact RingHom.mem_ker.mpr hx'.1
    · rw [hImax.eq_of_le (R_212.ker_evQ'_ne_top prm) hle]
      exact RingHom.mem_ker.mpr hx'.2

end DartLean
