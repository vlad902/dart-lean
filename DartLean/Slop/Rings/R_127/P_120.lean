module

public import DartLean.Slop.RingProperties.P_120.Def
public import DartLean.Slop.Completion.AdicCompletionReducedCriterion
public import DartLean.Slop.Rings.R_127.OrderS
public import DartLean.Slop.Rings.R_127.Properties

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000127` is analytically unramified (`PROP_000120`)

Nagata: `R̂ = K[[x,y,W]]/((W − v)(W + v))`, `v = y + w`, is reduced.  We do not compute `R̂`;
instead the two maps `φ± : R → A = K⟦x⟧⟦y⟧`, `W ↦ ±v`, control the `𝔪_R`-adic filtration:

* `φ±(𝔪_Rᴹ) ⊆ (x, y)ᴹ` (`𝔪_R = {aW + b | b ∈ 𝔪_S}`);
* conversely, if `φ±(aW + b) ∈ (x, y)^{N+1}` then (`2` is a unit, `char K ≠ 2`)
  `toA b ∈ (x,y)^{N+1}` and `toA a · v ∈ (x,y)^{N+1}`, so `toA a ∈ (x,y)ᴺ` (`v` has order `1`),
  whence `a, b ∈ 𝔪_Sᴺ` (`R_127.Ord.mem_pow_of_hasOrd`) and `aW + b ∈ 𝔪_Rᴺ`;
* the total order on `A` is multiplicative, so `r^{k+1} ∈ 𝔪_R^{(k+1)(n+1)}` forces
  `φ±(r) ∈ (x,y)^{n+1}`, hence `r ∈ 𝔪_Rⁿ`.

`isReduced_adicCompletion_of_pow_mem` turns this into reducedness of `R̂`. -/

namespace R_127.P120

open Polynomial R_127.N R_127.Ord IsLocalRing

variable (prm : R_127.Param.{u})

local notation "Aₖ" => R_127.Core.A (R_127k prm)

/-- `v = y + w`. -/
noncomputable def v : Aₖ := R_127.Core.yA _ + R_127.Core.wA prm.w

/-- `φ_ε : R → A`, `W ↦ ε·v` (`ε = ±1`). -/
noncomputable def φ (ε : Aₖ) (hε : ε ^ 2 = 1) : R_127 prm →+* Aₖ :=
  Ideal.Quotient.lift (Ideal.span {f_127 prm})
    (eval₂RingHom (toA prm) (ε * v prm)) fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul]
      refine mul_eq_zero_of_right _ ?_
      simp only [f_127, coe_eval₂RingHom, eval₂_sub, eval₂_X_pow, eval₂_C, toA_zS, R_127.Core.zA, v]
      rw [mul_pow, hε, one_mul, sub_self]

/-- `S[W] → R`. -/
noncomputable def mkR (p : Polynomial (S_127 prm)) : R_127 prm :=
  Ideal.Quotient.mk (Ideal.span {f_127 prm}) p

theorem exists_normal_form (r : R_127 prm) : ∃ a b : S_127 prm, r = mkR prm (C a * X + C b) :=
  R_127.Core.exists_normal_form (zS_127 prm) r

theorem mkR_mem_maximalIdeal_iff (a b : S_127 prm) :
    mkR prm (C a * X + C b) ∈ maximalIdeal (R_127 prm) ↔ b ∈ maximalIdeal (S_127 prm) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr (R_127.Core.isUnit_iff_isUnit_coeff_zero (zS_127_mem_maximalIdeal prm))

theorem φ_mk (ε : Aₖ) (hε : ε ^ 2 = 1) (a b : S_127 prm) :
    φ prm ε hε (mkR prm (C a * X + C b)) = toA prm a * (ε * v prm) + toA prm b := by
  rw [φ, mkR, Ideal.Quotient.lift_mk]
  simp

theorem hasOrd_v : HasOrd 1 (v prm) := hasOrd_yA_add_wA prm.constantCoeff_eq

theorem maximalIdeal_le_comap (ε : Aₖ) (hε : ε ^ 2 = 1) :
    maximalIdeal (R_127 prm) ≤ (JI (R_127k prm) 1).comap (φ prm ε hε) := by
  intro r hr
  obtain ⟨a, b, rfl⟩ := exists_normal_form prm r
  have hb := (mkR_mem_maximalIdeal_iff prm a b).mp hr
  have hb1 : b ∈ maximalIdeal (S_127 prm) ^ 1 := by rw [pow_one]; exact hb
  rw [Ideal.mem_comap, mem_JI, φ_mk]
  refine HasOrd.add ?_ (hasOrd_toA_of_mem prm hb1)
  rw [← mul_assoc]
  exact (hasOrd_v prm).mul_left _

/-- `φ_ε(𝔪_Rᴹ) ⊆ (x, y)ᴹ`. -/
theorem hasOrd_of_mem (ε : Aₖ) (hε : ε ^ 2 = 1) {M : ℕ} {r : R_127 prm}
    (hr : r ∈ maximalIdeal (R_127 prm) ^ M) : HasOrd M (φ prm ε hε r) := by
  have h1 : maximalIdeal (R_127 prm) ^ M ≤ ((JI (R_127k prm) 1) ^ M).comap (φ prm ε hε) :=
    (Ideal.pow_right_mono (maximalIdeal_le_comap prm ε hε) M).trans (Ideal.le_comap_pow _ M)
  exact JI_pow_le M (h1 hr)

theorem neg_one_sq : (-1 : Aₖ) ^ 2 = 1 := by ring

/-- `½ ∈ A`. -/
noncomputable def half : Aₖ := algebraMap (R_127k prm) Aₖ (2 : R_127k prm)⁻¹

theorem half_mul_two : half prm * 2 = 1 := by
  have h2 : (2 : R_127k prm) ≠ 0 := Ring.two_ne_zero prm.ringChar_ne_two
  rw [half, ← map_ofNat (algebraMap (R_127k prm) Aₖ) 2, ← map_mul, inv_mul_cancel₀ h2,
    map_one]

theorem algebraMap_mem_pow {N : ℕ} {s : S_127 prm} (hs : s ∈ maximalIdeal (S_127 prm) ^ N) :
    mkR prm (C s) ∈ maximalIdeal (R_127 prm) ^ N := by
  let g : S_127 prm →+* R_127 prm := (Ideal.Quotient.mk (Ideal.span {f_127 prm})).comp C
  have hle : (maximalIdeal (S_127 prm)).map g ≤ maximalIdeal (R_127 prm) := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    have e : g t = mkR prm (C 0 * X + C t) := by simp [g, mkR]
    rw [Ideal.mem_comap, e]
    exact (mkR_mem_maximalIdeal_iff prm 0 t).mpr ht
  have h1 : g s ∈ ((maximalIdeal (S_127 prm)) ^ N).map g := Ideal.mem_map_of_mem g hs
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono hle N h1

/-- **The converse bound**: `φ±(r) ∈ (x, y)^{N+1}` forces `r ∈ 𝔪_Rᴺ`. -/
theorem mem_pow_of_hasOrd {N : ℕ} (r : R_127 prm)
    (h1 : HasOrd (N + 1) (φ prm 1 (one_pow 2) r))
    (h2 : HasOrd (N + 1) (φ prm (-1) (neg_one_sq prm) r)) :
    r ∈ maximalIdeal (R_127 prm) ^ N := by
  obtain ⟨a, b, rfl⟩ := exists_normal_form prm r
  rw [φ_mk] at h1 h2
  have hb : HasOrd (N + 1) (toA prm b) := by
    have e : toA prm b = half prm * ((toA prm a * (1 * v prm) + toA prm b)
        + (toA prm a * (-1 * v prm) + toA prm b)) := by
      linear_combination (-(toA prm b)) * half_mul_two prm
    rw [e]
    exact (h1.add h2).mul_left _
  have ha : HasOrd N (toA prm a) := by
    have e : toA prm a * v prm = half prm * ((toA prm a * (1 * v prm) + toA prm b)
        - (toA prm a * (-1 * v prm) + toA prm b)) := by
      linear_combination (-(toA prm a * v prm)) * half_mul_two prm
    have h3 : HasOrd (N + 1) (toA prm a * v prm) := by
      rw [e]; exact (h1.sub h2).mul_left _
    exact h3.of_mul_right (not_hasOrd_two_yA_add_wA prm.w)
  have ha' := R_127.Ord.mem_pow_of_hasOrd prm N a ha
  have hb' := R_127.Ord.mem_pow_of_hasOrd prm (N + 1) b hb
  rw [mkR, map_add, map_mul]
  refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (algebraMap_mem_pow prm ha'))
    (algebraMap_mem_pow prm (Ideal.pow_le_pow_right (Nat.le_succ N) hb'))

theorem mem_pow_of_pow_mem (k n : ℕ) (r : R_127 prm)
    (hr : r ^ (k + 1) ∈ maximalIdeal (R_127 prm) ^ ((k + 1) * (n + 1))) :
    r ∈ maximalIdeal (R_127 prm) ^ n := by
  refine mem_pow_of_hasOrd prm r ?_ ?_
  · have := hasOrd_of_mem prm 1 (one_pow 2) hr
    rw [map_pow] at this
    exact this.of_pow
  · have := hasOrd_of_mem prm (-1) (neg_one_sq prm) hr
    rw [map_pow] at this
    exact this.of_pow

end R_127.P120

/-- **`RING_000127` is analytically unramified** (`PROP_000120`): its `𝔪`-adic completion is
reduced (Nagata, *Local Rings*, App. Ex. 7: `R̂ = K[[x,y,W]]/((W − y − w)(W + y + w))`). -/
@[dart_ring_property]
theorem P_120_R_127 (prm : R_127.Param.{u}) : P_120 (R_127 prm) := by
  refine ⟨CommMagma.to_isCommutative, inferInstance,
    isReduced_adicCompletion_of_pow_mem _ fun k n => ⟨(k + 1) * (n + 1), ?_, ?_⟩⟩
  · nlinarith
  · exact R_127.P120.mem_pow_of_pow_mem prm k n

end DartLean
