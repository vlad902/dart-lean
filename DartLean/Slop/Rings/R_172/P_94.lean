module

public import DartLean.Slop.RingRelations.RR_24
public import DartLean.Slop.Rings.R_171.P_94

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000172` is not a left Ore ring (`PROP_000094`)

Transported from `R_171`
(`not_P_94_left_R_171`) through the corner `h R_172 h ≅ eSe`, `h = L_e : (m, t) ↦ (0, e t)`.
With `z₁ = e x₀ e`, `z₂ = e x₁ e` (in `S = R_171`) and `s = L_{z₂} + (1 − h)`:

* `s` is regular in `R_172 = End_S(M ⊕ S)`.  If `s φ = 0`, then for every `v` the vector
  `φ v = (m, y)` has `m = 0`, `z₂ y + y − e y = 0`, hence `z₂ y = 0` and `y = e y`, so `y = 0`
  (`R_171.eq_zero_of_P2_mul`).  If `φ s = 0`, write `φ(0, 1) = (a, b)`, so `φ(0, t) = (a t, b t)`;
  `s(0, e) = (0, z₂)` and `s(0, 1) = (0, 1 + z₂ − e)` give `a z₂ = b z₂ = 0`, `a = a e`, `b = b e`,
  so `a = b = 0` (`R_171.eq_zero_of_mul_P2`); and `s(m, 0) = (m, 0)` gives `φ(m, 0) = 0`.
* For `r = L_{z₁}`: `s' r = r' s` evaluated at `(0, e)` reads `s'(0, z₁) = r'(0, z₂)`, i.e.
  `a z₁ = c z₂` and `b z₁ = d z₂` in `S`, and `S z₁ ∩ S z₂ = 0` in Bergman's normal form
  (`R_172.mul_P1_eq_zero`).  So `s' L_{z₁} = 0`, and `s'` regular forces `z₁ = 0`. -/

namespace R_172

open R_171 RR_24

variable (prm : R_171.Param.{u})

/-- `S z₁ ∩ S z₂ = 0` (Bergman's normal form; the computation of `not_P_94_left_R_171`). -/
theorem mul_P1_eq_zero {a c : R_171 prm}
    (heq : a * R_171.word prm R_171.P1 = c * R_171.word prm R_171.P2) :
    a * R_171.word prm R_171.P1 = 0 := by
  set V := R_171.coefVec prm (a * R_171.word prm R_171.P1) with hV
  have h1 : V ∈ R_171.SufW prm R_171.P1 := by
    rw [hV, R_171.coefVec_mul, R_171.coefVec_word prm rfl]
    exact R_171.nfRep_mem_SufW prm ⟨_, rfl⟩ _ (R_171.sgl_mem_SufW prm (List.suffix_refl _))
  have h2 : V ∈ R_171.SufW prm R_171.P2 := by
    rw [hV, heq, R_171.coefVec_mul, R_171.coefVec_word prm rfl]
    exact R_171.nfRep_mem_SufW prm ⟨_, rfl⟩ _ (R_171.sgl_mem_SufW prm (List.suffix_refl _))
  have hV0 : V = 0 := by
    by_contra hne
    obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hne
    have a1 := List.suffix_iff_eq_drop.mp ((Finsupp.mem_supported _ _).mp h1 hw)
    have a2 := List.suffix_iff_eq_drop.mp ((Finsupp.mem_supported _ _).mp h2 hw)
    have : R_171.P1 = R_171.P2 := by rw [a1, a2]; rfl
    exact absurd this (by decide)
  exact (R_171.coefVec_eq_zero prm).mp hV0

/-- A right-`S`-linear map out of `M ⊕ S` on the `S` summand: `φ(0, t) = φ(0, 1) t`. -/
theorem apply_zero_t (φ : E prm) (t : R_171 prm) :
    φ (0, t) = MulOpposite.op t • φ (0, 1) := by
  rw [← map_smul]
  congr 1
  ext <;> simp

theorem smul_fst (p : R_172.M prm × R_171 prm) (t : R_171 prm) :
    ((MulOpposite.op t • p).1 : R_171 prm) = (p.1 : R_171 prm) * t := rfl

theorem smul_snd (p : R_172.M prm × R_171 prm) (t : R_171 prm) :
    (MulOpposite.op t • p).2 = p.2 * t := rfl

/-- `h = L_e`. -/
noncomputable def h : E prm := L prm (R_171.e prm)

/-- The regular element `s = L_{z₂} + (1 − h)`. -/
noncomputable def s : E prm := L prm (R_171.word prm R_171.P2) + (1 - h prm)

theorem s_apply (v : R_172.M prm × R_171 prm) :
    s prm v = (v.1, R_171.word prm R_171.P2 * v.2 + (v.2 - R_171.e prm * v.2)) := by
  change L prm _ v + (v - L prm _ v) = _
  ext <;> simp

theorem s_mul_eq_zero {φ : E prm} (hφ : s prm * φ = 0) : φ = 0 := by
  refine LinearMap.ext fun v => ?_
  have hv := LinearMap.congr_fun hφ v
  change s prm (φ v) = 0 at hv
  rw [s_apply] at hv
  set y := (φ v).2
  have h1 : ((φ v).1 : R_171 prm) = 0 := congrArg (fun p => (p.1 : R_171 prm)) hv
  have h2 : R_171.word prm R_171.P2 * y + (y - R_171.e prm * y) = 0 := congrArg Prod.snd hv
  have h3 : R_171.word prm R_171.P2 * y = 0 := by
    have := congrArg (R_171.e prm * ·) h2
    simp only [mul_add, mul_sub, ← mul_assoc, R_171.e_mul_word_P2, R_171.e_mul_e, sub_self,
      add_zero, mul_zero] at this
    exact this
  have h4 : R_171.e prm * y = y := by
    rw [h3, zero_add, sub_eq_zero] at h2
    exact h2.symm
  have h5 : y = 0 := R_171.eq_zero_of_P2_mul prm h4 h3
  ext
  · exact h1
  · exact h5

theorem mul_s_eq_zero {φ : E prm} (hφ : φ * s prm = 0) : φ = 0 := by
  have hφv : ∀ v, φ (s prm v) = 0 := fun v => LinearMap.congr_fun hφ v
  set a : R_171 prm := ((φ (0, 1)).1 : R_171 prm)
  set b : R_171 prm := (φ (0, 1)).2
  have hφt : ∀ t, ((φ (0, t)).1 : R_171 prm) = a * t ∧ (φ (0, t)).2 = b * t := fun t => by
    rw [apply_zero_t]; exact ⟨rfl, rfl⟩
  -- at `(0, e)`: `s (0, e) = (0, z₂)`
  have he : s prm (0, R_171.e prm) = (0, R_171.word prm R_171.P2) := by
    rw [s_apply]
    ext
    · rfl
    · simp [R_171.word_P2_mul_e, R_171.e_mul_e]
  have hz := hφv (0, R_171.e prm)
  rw [he] at hz
  have haz : a * R_171.word prm R_171.P2 = 0 := by
    rw [← (hφt _).1, hz]; rfl
  have hbz : b * R_171.word prm R_171.P2 = 0 := by
    rw [← (hφt _).2, hz]; rfl
  -- at `(0, 1)`: `s (0, 1) = (0, z₂ + (1 - e))`
  have h1 := hφv (0, 1)
  rw [s_apply] at h1
  simp only [mul_one] at h1
  have hae : a * R_171.e prm = a := by
    have := (hφt (R_171.word prm R_171.P2 + (1 - R_171.e prm))).1
    rw [h1, mul_add, haz, zero_add, mul_sub, mul_one] at this
    exact (sub_eq_zero.mp this.symm).symm
  have hbe : b * R_171.e prm = b := by
    have := (hφt (R_171.word prm R_171.P2 + (1 - R_171.e prm))).2
    rw [h1, mul_add, hbz, zero_add, mul_sub, mul_one] at this
    exact (sub_eq_zero.mp this.symm).symm
  have ha0 : a = 0 := R_171.eq_zero_of_mul_P2 prm hae haz
  have hb0 : b = 0 := R_171.eq_zero_of_mul_P2 prm hbe hbz
  have hS : ∀ t, φ (0, t) = 0 := fun t => by
    ext
    · rw [(hφt t).1, ha0, zero_mul]; rfl
    · rw [(hφt t).2, hb0, zero_mul]; rfl
  have hM : ∀ m, φ (m, 0) = 0 := fun m => by
    simpa [s_apply] using hφv (m, 0)
  refine LinearMap.ext fun v => ?_
  have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
  rw [hv, map_add, hM, hS, add_zero]
  rfl

theorem s_mem : s prm ∈ nonZeroDivisors (R_172 prm) :=
  mem_nonZeroDivisors_iff.mpr ⟨fun _ hx => s_mul_eq_zero prm hx, fun _ hx => mul_s_eq_zero prm hx⟩

end R_172

open R_172 RR_24 in
/-- **`PROP_000094` (Ore ring) fails on the left for `RING_000172`.** -/
@[dart_ring_property]
theorem not_P_94_left_R_172 (prm : R_172.Param.{u}) : ¬ P_94.left (R_172 prm) := by
  rintro ⟨inst⟩
  set r : E prm := L prm (R_171.word prm R_171.P1)
  have hore := inst.ore_eq r ⟨s prm, s_mem prm⟩
  set s' : E prm := (inst.oreDenom r ⟨s prm, s_mem prm⟩ : R_172 prm) with hs'
  have hs'm : s' ∈ nonZeroDivisors (R_172 prm) := Subtype.prop _
  set r' : E prm := inst.oreNum r ⟨s prm, s_mem prm⟩
  have hore' : s' * r = r' * s prm := hore
  -- evaluate `s' r = r' s` at `(0, e)`
  have hev := LinearMap.congr_fun hore' (0, R_171.e prm)
  change s' (L prm _ (0, R_171.e prm)) = r' (s prm (0, R_171.e prm)) at hev
  have hsv : s prm (0, R_171.e prm) = (0, R_171.word prm R_171.P2) := by
    rw [s_apply]
    ext
    · rfl
    · simp [R_171.word_P2_mul_e, R_171.e_mul_e]
  rw [hsv, L_apply, R_171.word_P1_mul_e, apply_zero_t, apply_zero_t (φ := r')] at hev
  have hfst := congrArg (fun p : R_172.M prm × R_171 prm => (p.1 : R_171 prm)) hev
  have hsnd := congrArg Prod.snd hev
  simp only [smul_fst, smul_snd] at hfst hsnd
  have h0 : s' (0, R_171.word prm R_171.P1) = 0 := by
    rw [apply_zero_t]
    ext
    · rw [smul_fst, mul_P1_eq_zero prm hfst]; rfl
    · rw [smul_snd, mul_P1_eq_zero prm hsnd]; rfl
  have hz : (s' : R_172 prm) * r = 0 := by
    refine LinearMap.ext fun v => ?_
    change s' (L prm _ v) = 0
    rw [L_apply, show ((0 : R_172.M prm), R_171.word prm R_171.P1 * v.2) =
      MulOpposite.op v.2 • ((0 : R_172.M prm), R_171.word prm R_171.P1) by ext <;> simp,
      map_smul, h0, smul_zero]
  have hr0 : r = 0 := (mem_nonZeroDivisors_iff.mp hs'm).1 _ hz
  have := congrArg (fun p : R_172.M prm × R_171 prm => p.2) (LinearMap.congr_fun hr0 (0, 1))
  change R_171.word prm R_171.P1 * 1 = 0 at this
  rw [mul_one] at this
  exact R_171.word_ne_zero prm (l := R_171.P1) rfl this

end DartLean
