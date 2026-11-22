module

public import DartLean.Slop.Products.EventuallyConstSubring
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_47.Def
public import DartLean.Slop.RingProperties.P_48.Def

@[expose] public section

namespace DartLean

/-! # Exchange, `I₀` and regularity for Nicholson's rings `R(D, S)`

`R(D, S) = EvConst S` is the ring of eventually constant sequences `ℕ → D` whose eventual value
lies in the subring `S` (`DartLean/Slop/Products/EventuallyConstSubring.lean`).  For `D` a field the
behaviour of the three properties below is governed *entirely* by `S`:

* **`P_48` (`I₀`)** always holds — a nonzero element has a nonzero coordinate, and rescaling that
  coordinate produces a coordinate idempotent inside the ideal.  (`Ring.jacobson (R(D,S)) = ⊥`,
  so "not inside the radical" just means "nonzero".)
* **`P_47` (exchange)** holds as soon as `S` is local: split off the support of `a` as an
  idempotent, using that the eventual value of `a` (or of `1 - a`) is invertible *in `S`*.
* **`P_14` (von Neumann regular)** fails as soon as some nonzero `c ∈ S` has `c⁻¹ ∉ S`: the
  constant sequence `c` forces its quasi-inverse to be the constant sequence `c⁻¹`.
* **`P_47` fails** as soon as some `c ∈ S` has neither `c` nor `1 - c` invertible in `S`.

This is Nicholson's Example 1.7 (W. K. Nicholson, *Lifting idempotents and exchange rings*,
Trans. Amer. Math. Soc. **229** (1977) 269–278): `R(ℚ, ℤ_(2))` (`RING_000095`) is exchange because
`ℤ_(2)` is local, while `R(ℚ, ℤ)` (`RING_000096`) is only `I₀`, `ℤ` not being local.
-/

section Field

variable {D : Type*} [Field D] (S : Subring D)

/-! ### `P_48`: `R(D, S)` is always an `I₀` ring -/

/-- The rescaled coordinate vector `q · δᵢ`, as an element of `R(D, S)`. -/
def EvConst.coord (i : ℕ) (q : D) : EvConst S :=
  ⟨fun j => if j = i then q else 0,
    ⟨0, S.zero_mem, i + 1, fun j hj => by
      have : j ≠ i := by omega
      simp [this]⟩⟩

@[simp] theorem EvConst.coord_coe (i : ℕ) (q : D) :
    ((EvConst.coord S i q : EvConst S) : ℕ → D) = fun j => if j = i then q else 0 := rfl

/-- **`R(D, S)` is an `I₀` ring (`PROP_000048`)**: every ideal not contained in the (zero)
Jacobson radical contains a nonzero idempotent, namely a coordinate idempotent. -/
theorem P_48_EvConst : P_48 (EvConst S) := by
  classical
  intro I hI
  rw [EvConst.jacobson_eq_bot] at hI
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hI fun y hy => by simp [hc y hy]
  obtain ⟨i, hi⟩ : ∃ i, (x : ℕ → D) i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx0 (Subtype.ext (funext hc))
  have hkey : EvConst.coord S i ((x : ℕ → D) i)⁻¹ * x = EvConst.coord S i 1 := by
    refine Subtype.ext (funext fun j => ?_)
    simp only [Subring.coe_mul, Pi.mul_apply, EvConst.coord_coe]
    by_cases hj : j = i
    · subst hj; simp [inv_mul_cancel₀ hi]
    · simp [hj]
  refine ⟨EvConst.coord S i ((x : ℕ → D) i)⁻¹ * x, Ideal.mul_mem_left _ _ hxI, ?_, ?_⟩
  · rw [hkey]
    refine Subtype.ext (funext fun j => ?_)
    simp only [Subring.coe_mul, Pi.mul_apply, EvConst.coord_coe]
    by_cases hj : j = i <;> simp [hj]
  · rw [hkey]
    intro hzero
    have := congrFun (congrArg (fun y : EvConst S => (y : ℕ → D)) hzero) i
    simp [EvConst.coord] at this

/-! ### `P_47`: exchange when `S` is local -/

private theorem EvConst.exchange_step {a b : EvConst S} (hab : a + b = 1)
    {c c' : D} (hc'S : c' ∈ S) (hcc' : c * c' = 1)
    {N : ℕ} (hN : ∀ i ≥ N, (a : ℕ → D) i = c) :
    ∃ r s : EvConst S,
      IsIdempotentElem (a * r) ∧ IsIdempotentElem (b * s) ∧ a * r + b * s = 1 := by
  classical
  have hc0 : c ≠ 0 := by rintro rfl; simp at hcc'
  have hcinv : (c : D)⁻¹ = c' := inv_eq_of_mul_eq_one_right hcc'
  have hba : ∀ i, (b : ℕ → D) i = 1 - (a : ℕ → D) i := by
    intro i
    have := congrFun (congrArg (fun y : EvConst S => (y : ℕ → D)) hab) i
    simp only [Subring.coe_add, Pi.add_apply, OneMemClass.coe_one, Pi.one_apply] at this
    exact eq_sub_of_add_eq' this
  have hemem : (fun i => if (a : ℕ → D) i = 0 then (0 : D) else 1) ∈ EvConst S :=
    ⟨1, S.one_mem, N, fun i hi => by simp [hN i hi, hc0]⟩
  have hrmem : (fun i => if (a : ℕ → D) i = 0 then (0 : D) else ((a : ℕ → D) i)⁻¹) ∈ EvConst S :=
    ⟨c', hc'S, N, fun i hi => by simp [hN i hi, hc0, hcinv]⟩
  set e : EvConst S := ⟨_, hemem⟩ with he
  set r : EvConst S := ⟨_, hrmem⟩ with hr
  have hae : a * r = e := by
    refine Subtype.ext (funext fun i => ?_)
    simp only [Subring.coe_mul, Pi.mul_apply, he, hr]
    by_cases h : (a : ℕ → D) i = 0 <;> simp [h]
  have hbs : b * (1 - e) = 1 - e := by
    refine Subtype.ext (funext fun i => ?_)
    simp only [Subring.coe_mul, Pi.mul_apply, AddSubgroupClass.coe_sub, Pi.sub_apply,
      OneMemClass.coe_one, Pi.one_apply, he, hba i]
    by_cases h : (a : ℕ → D) i = 0 <;> simp [h]
  have heidem : IsIdempotentElem e := by
    refine Subtype.ext (funext fun i => ?_)
    simp only [Subring.coe_mul, Pi.mul_apply, he]
    by_cases h : (a : ℕ → D) i = 0 <;> simp [h]
  refine ⟨r, 1 - e, by rw [hae]; exact heidem, by rw [hbs]; exact heidem.one_sub, ?_⟩
  rw [hae, hbs]
  ring

/-- **`R(D, S)` is an exchange ring (`PROP_000047`) when `S` is local.**

Given `a + b = 1`, let `c` be the eventual value of `a`.  If `c` is invertible in `S` then the
"support idempotent" `e` of `a` lies in `aR` — the required quasi-inverse is eventually `c⁻¹ ∈ S`
— and `1 - e` lies in `bR`; otherwise `1 - c` is invertible in `S` and the roles of `a` and `b`
are swapped. -/
theorem P_47_EvConst_of_local
    (hloc : ∀ c ∈ S, (∃ c' ∈ S, c * c' = 1) ∨ (∃ d ∈ S, (1 - c) * d = 1)) :
    P_47 (EvConst S) := by
  intro a b hab
  obtain ⟨c, hcS, N, hN⟩ := a.property
  rcases hloc c hcS with ⟨c', hc'S, hcc'⟩ | ⟨d, hdS, hd⟩
  · exact EvConst.exchange_step S hab hc'S hcc' hN
  · have hba : b + a = 1 := by rw [add_comm]; exact hab
    have hNb : ∀ i ≥ N, (b : ℕ → D) i = 1 - c := by
      intro i hi
      have := congrFun (congrArg (fun y : EvConst S => (y : ℕ → D)) hab) i
      simp only [Subring.coe_add, Pi.add_apply, OneMemClass.coe_one, Pi.one_apply] at this
      rw [hN i hi] at this
      exact eq_sub_of_add_eq' this
    obtain ⟨s, r, hbs, har, hsum⟩ := EvConst.exchange_step S hba hdS hd hNb
    exact ⟨r, s, har, hbs, by rw [add_comm]; exact hsum⟩

/-! ### Failures -/

/-- **`R(D, S)` is not von Neumann regular** as soon as some nonzero `c ∈ S` has `c⁻¹ ∉ S`: the
constant sequence at `c` forces its quasi-inverse to be the constant sequence at `c⁻¹`. -/
theorem not_P_14_EvConst_of {c : D} (hcS : c ∈ S) (hc0 : c ≠ 0) (hinv : c⁻¹ ∉ S) :
    ¬ P_14 (EvConst S) := by
  intro h
  obtain ⟨y, hy⟩ := h ⟨constSeq c, constSeq_mem_EvConst hcS⟩
  obtain ⟨b, hbS, N, hN⟩ := y.property
  have hcoord := congrFun (congrArg (fun z : EvConst S => (z : ℕ → D)) hy) N
  simp only [Subring.coe_mul, Pi.mul_apply, hN N le_rfl] at hcoord
  have hc : c * b * c = c := hcoord.symm
  have hbc : b * c = 1 := mul_left_cancel₀ hc0 (by rw [← mul_assoc, hc, mul_one])
  have hb : b = c⁻¹ := by
    calc b = b * (c * c⁻¹) := by rw [mul_inv_cancel₀ hc0, mul_one]
      _ = (b * c) * c⁻¹ := by rw [mul_assoc]
      _ = c⁻¹ := by rw [hbc, one_mul]
  exact hinv (hb ▸ hbS)

/-- **`R(D, S)` is not an exchange ring** as soon as some `c ∈ S` has neither `c` nor `1 - c`
invertible in `S`.  The witness pair is the constant sequences at `c` and at `1 - c`: every
coordinate of `a·r` is `0` or `1`, so its (constant) eventual value forces either `c⁻¹` or
`(1-c)⁻¹` into `S`. -/
theorem not_P_47_EvConst_of {c : D} (hcS : c ∈ S)
    (h1 : ∀ c' ∈ S, c * c' ≠ 1) (h2 : ∀ d ∈ S, (1 - c) * d ≠ 1) :
    ¬ P_47 (EvConst S) := by
  intro h
  set a : EvConst S := ⟨constSeq c, constSeq_mem_EvConst hcS⟩ with ha
  set b : EvConst S := ⟨constSeq (1 - c), constSeq_mem_EvConst (S.sub_mem S.one_mem hcS)⟩ with hb
  have hab : a + b = 1 := by
    refine Subtype.ext (funext fun i => ?_)
    simp [ha, hb, constSeq]
  obtain ⟨r, s, hr, hs, hsum⟩ := h a b hab
  obtain ⟨ρ, hρS, N₁, hN₁⟩ := r.property
  obtain ⟨σ, hσS, N₂, hN₂⟩ := s.property
  set i := max N₁ N₂ with hi
  have hri : (r : ℕ → D) i = ρ := hN₁ i (le_max_left _ _)
  have hsi : (s : ℕ → D) i = σ := hN₂ i (le_max_right _ _)
  have hidem : (c * ρ) * (c * ρ) = c * ρ := by
    have := congrFun (congrArg (fun z : EvConst S => (z : ℕ → D)) hr) i
    simpa [ha, constSeq, hri] using this
  have hsumi : c * ρ + (1 - c) * σ = 1 := by
    have := congrFun (congrArg (fun z : EvConst S => (z : ℕ → D)) hsum) i
    simpa [ha, hb, constSeq, hri, hsi] using this
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (show IsIdempotentElem (c * ρ) from hidem) with
    h0 | h1'
  · exact h2 σ hσS (by rw [h0, zero_add] at hsumi; exact hsumi)
  · exact h1 ρ hρS h1'

end Field

end DartLean
