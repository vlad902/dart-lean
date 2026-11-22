module

public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.Rings.R_185.Opposite
public import DartLean.Slop.Rings.R_185.Mul
public import DartLean.Slop.Rings.R_26.P_144
public import DartLean.Slop.RingProperties.P_144.Meta
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Rings.R_185.Coords
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.PI.PIModuleFinite
public import DartLean.RingProperties.P_63.Def

@[expose] public section

/-! # `R_185`: ring-property facts

Proofs of `P_m` facts about `R_185` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000185` is not CS on either side (`PROP_000110`)

`R_185 = ℚ⟨e,x,y,z⟩/I` is `5`-dimensional with basis `1, e, x, y, z`; left multiplication acts on
`x` and `y` by the characters `α` (`e ↦ 1`) and `δ` (the `1 - e`-coefficient):
`s x = α(s) x` and `s y = δ(s) y` (`R_185.mul_x`, `R_185.mul_y`), while on the right
`x s = δ(s) x` and `y s = δ(s) y` (`R_185.x_mul`, `R_185.y_mul`).  So `Rx = ℚx` and `Ry = ℚy`
are left ideals with `Rx ∩ Ry = 0`.

The left ideal `Rx` is essential in no direct summand `D` of `_R R`: write `R = D ⊕ D'` and
`1 = d + d'`.  Then `x d' = x - x d ∈ D ∩ D' = 0` (as `x ∈ Rx ≤ D`), so `δ(d') = 0`, hence
`y d' = δ(d') y = 0` and `y = y d ∈ D`.  Thus `Ry ≤ D` is a nonzero left ideal meeting `Rx` in
`0`, contradicting essentiality.  The right side follows from `R_185 ≅ R_185ᵐᵒᵖ`
(`R_185.opRingEquiv`).
-/

namespace R_185

/-- `s · x = α(s) · x`. -/
theorem mul_x (s : R_185) : s * x = alphaHom s • x := by
  induction mem_span5 s using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [e_mul_x, alphaHom_e, one_smul]
    · rw [x_mul_x, alphaHom_x, zero_smul]
    · rw [y_mul_x, alphaHom_y, zero_smul]
    · rw [z_mul_x, alphaHom_z, zero_smul]
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, ha, hb, map_add, add_smul]
  | smul c a _ ha => rw [smul_mul_assoc, ha, map_smul, smul_smul, smul_eq_mul]

/-- `s · y = δ(s) · y`. -/
theorem mul_y (s : R_185) : s * y = deltaHom s • y := by
  induction mem_span5 s using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [e_mul_y, deltaHom_e, zero_smul]
    · rw [x_mul_y, deltaHom_x, zero_smul]
    · rw [y_mul_y, deltaHom_y, zero_smul]
    · rw [z_mul_y, deltaHom_z, zero_smul]
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, ha, hb, map_add, add_smul]
  | smul c a _ ha => rw [smul_mul_assoc, ha, map_smul, smul_smul, smul_eq_mul]

theorem y_ne_zero : y ≠ 0 := by
  intro h
  have := cyHom_y
  rw [h, map_zero] at this
  exact one_ne_zero this.symm

end R_185

open R_185 in
/-- **`PROP_000110` ("CS") fails for `RING_000185` on the left**: the left ideal `Rx` is
essential in no direct summand. -/
@[dart_ring_property]
theorem not_P_110_left_R_185 : ¬ P_110.left R_185 := by
  intro h
  obtain ⟨D, ⟨D', hc⟩, hND, hess⟩ :=
    h (Ideal.span {x}) (by rw [Ne, Ideal.span_singleton_eq_bot]; exact x_ne_zero)
  have hxD : x ∈ D := hND (Ideal.subset_span rfl)
  obtain ⟨d, hd, d', hd', hsum⟩ :=
    Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top : (1 : R_185) ∈ D ⊔ D')
  have hxd' : x * d' = 0 := by
    have h1 : x * d' ∈ D' := D'.mul_mem_left x hd'
    have h2 : x * d' ∈ D := by
      rw [show x * d' = x - x * d by
        rw [eq_sub_iff_add_eq, ← mul_add, add_comm d' d, hsum, mul_one]]
      exact D.sub_mem hxD (D.mul_mem_left x hd)
    have h3 : x * d' ∈ D ⊓ D' := Submodule.mem_inf.mpr ⟨h2, h1⟩
    rwa [hc.inf_eq_bot, Submodule.mem_bot] at h3
  have hδ : deltaHom d' = 0 := by
    rw [x_mul, smul_eq_zero] at hxd'
    exact hxd'.resolve_right x_ne_zero
  have hyD : y ∈ D := by
    have hy : y = y * d := by
      rw [show y * d = y * (d + d') - y * d' by rw [mul_add, add_sub_cancel_right], hsum, mul_one, y_mul d', hδ,
        zero_smul, sub_zero]
    rw [hy]
    exact D.mul_mem_left y hd
  refine hess (Ideal.span {y}) ((Ideal.span_le).mpr (by simpa using hyD))
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact y_ne_zero) ?_
  rw [eq_bot_iff]
  rintro u ⟨hux, huy⟩
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hux
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp huy
  rw [mul_y] at hb
  rw [mul_x] at hb ⊢
  have hc' := congrArg cyHom hb
  rw [cyHom_smul, cyHom_smul, cyHom_x, cyHom_y] at hc'
  simp only [mul_zero, mul_one] at hc'
  rw [← hb, hc', zero_smul]
  exact Submodule.zero_mem _

/-- **`PROP_000110` ("CS") fails for `RING_000185` on the right**, via `R_185 ≅ R_185ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem not_P_110_right_R_185 : ¬ P_110.right R_185 := fun h =>
  not_P_110_left_R_185 (P_110.well_defined R_185.opRingEquiv.symm h)

end

section

open R_185

/-- **`RING_000185` is directly irreducible (`PROP_000038`)**: a central idempotent `c` has
`α(c) = δ(c)` (compare `c x = α(c) x` with `x c = δ(c) x`, `x ≠ 0`), both in `{0, 1}`; an idempotent
killed by both characters is square-zero (`N_mul`), hence `0`, and `1 - c` handles the case `1`. -/
@[dart_ring_property]
theorem P_38_R_185 : P_38 R_185 := by
  intro c hc hcen
  have key : ∀ u : R_185, IsIdempotentElem u → alphaHom u = 0 → deltaHom u = 0 → u = 0 := by
    intro u hu ha hd
    have h := N_mul ha hd u
    rw [ha, hd] at h
    simp only [zero_mul, zero_smul, add_zero] at h
    exact hu.eq.symm.trans h
  have hαδ : alphaHom c = deltaHom c := by
    have h := hcen x
    rw [mul_x, x_mul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right x_ne_zero)
  have hα : alphaHom c = 0 ∨ alphaHom c = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp (hc.map alphaHom)
  rcases hα with h0 | h1
  · exact Or.inl (key c hc h0 (hαδ ▸ h0))
  · right
    have h1' : alphaHom (1 - c) = 0 := by rw [map_sub, map_one, h1, sub_self]
    have h2' : deltaHom (1 - c) = 0 := by rw [map_sub, map_one, ← hαδ, h1, sub_self]
    exact (sub_eq_zero.mp (key (1 - c) hc.one_sub h1' h2')).symm

end

section

/-- `RING_000185` is **not Abelian** (`PROP_000040`, `has_on_left = has_on_right = false`) — this
is the whole point of the ring: `e` is an idempotent with `e x = x ≠ 0 = x e`. -/
@[dart_ring_property]
theorem not_P_40_R_185 : ¬ P_40 R_185 := by
  dsimp [P_40]
  intro h
  exact R_185.e_not_central (h R_185.e R_185.e_isIdempotentElem R_185.x)

end

section

/-- **`RING_000185` is a PI ring (`PROP_000051`)**: it is `5`-dimensional over `ℚ`
(spanned by `1, e, x, y, z`), hence module-finite over a central subfield. -/
@[dart_ring_property]
theorem P_51_R_185 : P_51 R_185 := P51.P_51_of_moduleFinite ℚ R_185

end

section

/-- The opposite ring is the same `ℚ`-vector space, so it too is `5`-dimensional. -/
instance : Module.Finite ℚ R_185ᵐᵒᵖ :=
  Module.Finite.equiv (MulOpposite.opLinearEquiv ℚ (M := R_185))

instance R_185_op_isArtinianRing : IsArtinianRing R_185ᵐᵒᵖ :=
  IsArtinianRing.of_finite ℚ R_185ᵐᵒᵖ

/-! **DART's `PROP_000063` (Artinian) for `RING_000185`, on both sides** — the reason recorded is
"5 dimensional as a vector space" (`R_185.span5_eq_top`). -/

/-- `PROP_000063` for `RING_000185`, **left** — see the note above. -/
@[dart_ring_property]
theorem P_63_left_R_185 : P_63.left R_185 := R_185_isArtinianRing

/-- `PROP_000063` for `RING_000185`, **right** — see the note above. -/
@[dart_ring_property]
theorem P_63_right_R_185 : P_63.right R_185 := R_185_op_isArtinianRing

end

section

/-! ### `RING_000185` is compressible (`PROP_000144`)

In coordinates an idempotent `ε` has `α(ε), δ(ε) ∈ {0, 1}`, and `ε² = ε` forces
`cy(ε) = cz(ε) = 0` unless `ε ∈ {0, 1}`: the idempotents are `0`, `1`, `e + t x` and
`1 - e + t x`.  For `ε = 1` both sides are `Z(R)`.  For every other idempotent each corner element
`ε r ε` equals `ε c ε` for the central element
`c = α(ε)α(r) + δ(ε)δ(r) + cy(r) y + cz(r) z` (`R_185.mem_center_of_coords`), so
`cornerCenter_eq_centerCorner_of_forall_exists_center` applies. -/

namespace R_185

theorem sq_cases {a : ℚ} (h : a * a = a) : a = 0 ∨ a = 1 := by
  have : a * (a - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

end R_185

open R_185 in
@[dart_ring_property]
theorem P_144_R_185 : P_144 R_185 := by
  intro ε hε
  have hsq : ε * ε = ε := hε
  have hα : alphaHom ε * alphaHom ε = alphaHom ε := by rw [← map_mul, hsq]
  have hδ : deltaHom ε * deltaHom ε = deltaHom ε := by rw [← map_mul, hsq]
  have hcx := congrArg cxHom hsq
  have hcy := congrArg cyHom hsq
  have hcz := congrArg czHom hsq
  rw [cxHom_mul] at hcx
  rw [cyHom_mul] at hcy
  rw [czHom_mul] at hcz
  rcases sq_cases hα with ha | ha <;> rcases sq_cases hδ with hd | hd
  rotate_right
  · -- `ε = 1`
    have h1 : ε = 1 := by
      refine ext_coords ?_ ?_ ?_ ?_ ?_
      · simp [ha]
      · simp [hd]
      · rw [ha, hd] at hcx; simp; linarith
      · rw [hd] at hcy; simp; linarith
      · rw [ha] at hcz; simp; linarith
    subst h1
    rw [cornerCenter_one]
    ext w
    simp [centerCorner]
  all_goals
    refine cornerCenter_eq_centerCorner_of_forall_exists_center hε fun r => ?_
    obtain ⟨p, hp⟩ : ∃ p : ℚ, p = alphaHom ε * alphaHom r + deltaHom ε * deltaHom r := ⟨_, rfl⟩
    set c : R_185 := algebraMap ℚ R_185 p + cyHom r • y + czHom r • z with hc
    refine ⟨c, mem_center_of_coords (by simp [hc]) (by simp [hc, cxHom_smul]), ?_⟩
    rw [ha] at hcx hcz
    rw [hd] at hcx hcy
    refine ext_coords ?_ ?_ ?_ ?_ ?_ <;>
      simp [hc, hp, ha, hd, cxHom_mul, cyHom_mul, czHom_mul, cxHom_smul, cyHom_smul,
        czHom_smul]

end

section

namespace R_185

/-! ### `RING_000185` is a McCoy ring

DART's `PROP_000156` for `RING_000185` is recorded true on both sides, and the ring's whole point
is that this happens *without* the ring being Abelian (`PROP_000040` is false, `not_P_40_R_185`) — so
the usual "Armendariz ⟹ McCoy" route is unavailable, Armendariz rings being Abelian.

The proof here is a direct consequence of the corner structure of `Coords.lean`.  Write
`α, δ : R_185 →ₐ[ℚ] ℚ` for the two diagonal characters; they are *ring* maps, so they extend to
`R_185[X] → ℚ[X]`, and `ℚ[X]` is a domain.  Given `f g = 0` with `f, g ≠ 0`:

* if `α(g) = 0` then `z · g = 0` coefficientwise (`z · s = α(s)·z`), so `r = z` works;
* if `δ(g) = 0` then `x · g = 0` (`x · s = δ(s)·x`), so `r = x` works;
* otherwise `α(f) = δ(f) = 0`, i.e. every coefficient of `f` lies in `N = ℚx ⊕ ℚy ⊕ ℚz`.  Then
  each of the three coordinate functionals `cx, cy, cz` satisfies `c(u s) = χ(s) c(u)` for the
  appropriate character `χ`, and a leading-coefficient argument in `f g = 0` forces
  `c(fᵢ) = 0` for every `i` and every `c` — so `f = 0`, contradiction.

The last step is `coeff_vanish`: pick the largest `i₀` with `c(fᵢ) ≠ 0` and the largest `j₀` with
`χ(g_{j₀}) ≠ 0`; in the coefficient `Σ_{i+j = i₀+j₀} fᵢ gⱼ = 0` every term but `(i₀, j₀)` dies, so
`χ(g_{j₀}) c(f_{i₀}) = 0`, a contradiction. -/

/-- The leading-coefficient lemma driving the third case. -/
theorem coeff_vanish (c : R_185 →+ ℚ) (χ : R_185 →+* ℚ)
    (hmul : ∀ u s : R_185, alphaHom u = 0 → deltaHom u = 0 → c (u * s) = χ s * c u)
    {f g : Polynomial R_185}
    (hfN : ∀ i, alphaHom (f.coeff i) = 0 ∧ deltaHom (f.coeff i) = 0)
    (hfg : f * g = 0) {j₁ : ℕ} (hj₁ : χ (g.coeff j₁) ≠ 0) :
    ∀ i, c (f.coeff i) = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₁, hi₁⟩ := hcon
  set S := f.support.filter (fun i => c (f.coeff i) ≠ 0) with hSdef
  set T := g.support.filter (fun j => χ (g.coeff j) ≠ 0) with hTdef
  have hi₁S : i₁ ∈ S := by
    rw [hSdef, Finset.mem_filter]
    exact ⟨Polynomial.mem_support_iff.mpr (fun h => hi₁ (by rw [h, map_zero])), hi₁⟩
  have hj₁T : j₁ ∈ T := by
    rw [hTdef, Finset.mem_filter]
    exact ⟨Polynomial.mem_support_iff.mpr (fun h => hj₁ (by rw [h, map_zero])), hj₁⟩
  set i₀ := S.max' ⟨i₁, hi₁S⟩ with hi₀
  set j₀ := T.max' ⟨j₁, hj₁T⟩ with hj₀
  have hi₀S : i₀ ∈ S := S.max'_mem _
  have hj₀T : j₀ ∈ T := T.max'_mem _
  have hcS : ∀ i, i₀ < i → c (f.coeff i) = 0 := by
    intro i hlt
    by_contra hne
    have hmem : i ∈ S := by
      rw [hSdef, Finset.mem_filter]
      exact ⟨Polynomial.mem_support_iff.mpr (fun h => hne (by rw [h, map_zero])), hne⟩
    have := S.le_max' i hmem
    omega
  have hcT : ∀ j, j₀ < j → χ (g.coeff j) = 0 := by
    intro j hlt
    by_contra hne
    have hmem : j ∈ T := by
      rw [hTdef, Finset.mem_filter]
      exact ⟨Polynomial.mem_support_iff.mpr (fun h => hne (by rw [h, map_zero])), hne⟩
    have := T.le_max' j hmem
    omega
  have hzero : c ((f * g).coeff (i₀ + j₀)) = 0 := by rw [hfg]; simp
  rw [Polynomial.coeff_mul, map_sum] at hzero
  rw [Finset.sum_eq_single_of_mem ((i₀, j₀) : ℕ × ℕ) (Finset.mem_antidiagonal.mpr rfl)] at hzero
  · rw [hmul _ _ (hfN i₀).1 (hfN i₀).2] at hzero
    rcases mul_eq_zero.mp hzero with h | h
    · exact (Finset.mem_filter.mp hj₀T).2 h
    · exact (Finset.mem_filter.mp hi₀S).2 h
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rw [hmul _ _ (hfN i).1 (hfN i).2]
    rcases lt_trichotomy i i₀ with h | h | h
    · rw [hcT j (by omega), zero_mul]
    · exact absurd (Prod.ext h (by omega)) hne
    · rw [hcS i h, mul_zero]

/-- If `α` kills every coefficient of `g`, then `z · g = 0`. -/
theorem C_z_mul_eq_zero {g : Polynomial R_185}
    (hα : ∀ n, alphaHom (g.coeff n) = 0) : Polynomial.C z * g = 0 := by
  ext n
  rw [Polynomial.coeff_C_mul, z_mul, hα n, zero_smul, Polynomial.coeff_zero]

/-- If `δ` kills every coefficient of `g`, then `x · g = 0`. -/
theorem C_x_mul_eq_zero {g : Polynomial R_185}
    (hδ : ∀ n, deltaHom (g.coeff n) = 0) : Polynomial.C x * g = 0 := by
  ext n
  rw [Polynomial.coeff_C_mul, x_mul, hδ n, zero_smul, Polynomial.coeff_zero]

end R_185

/-- **DART's `PROP_000156` (McCoy) for `RING_000185`, left-hand cell.** -/
@[dart_ring_property]
theorem P_156_left_R_185 : P_156.left R_185 := by
  intro f g hf hg hfg
  classical
  by_cases hα : Polynomial.map (R_185.alphaHom : R_185 →+* ℚ) g = 0
  · refine ⟨R_185.z, R_185.z_ne_zero, R_185.C_z_mul_eq_zero fun n => ?_⟩
    have := congrArg (fun p : Polynomial ℚ => p.coeff n) hα
    simpa [Polynomial.coeff_map] using this
  by_cases hδ : Polynomial.map (R_185.deltaHom : R_185 →+* ℚ) g = 0
  · refine ⟨R_185.x, R_185.x_ne_zero, R_185.C_x_mul_eq_zero fun n => ?_⟩
    have := congrArg (fun p : Polynomial ℚ => p.coeff n) hδ
    simpa [Polynomial.coeff_map] using this
  exfalso
  -- both characters survive on `g`, so both kill `f`
  have hfa : Polynomial.map (R_185.alphaHom : R_185 →+* ℚ) f = 0 := by
    have h1 : Polynomial.map (R_185.alphaHom : R_185 →+* ℚ) f
        * Polynomial.map (R_185.alphaHom : R_185 →+* ℚ) g = 0 := by
      rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h hα
  have hfd : Polynomial.map (R_185.deltaHom : R_185 →+* ℚ) f = 0 := by
    have h1 : Polynomial.map (R_185.deltaHom : R_185 →+* ℚ) f
        * Polynomial.map (R_185.deltaHom : R_185 →+* ℚ) g = 0 := by
      rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h hδ
  have hfN : ∀ i, R_185.alphaHom (f.coeff i) = 0 ∧ R_185.deltaHom (f.coeff i) = 0 := by
    intro i
    constructor
    · have := congrArg (fun p : Polynomial ℚ => p.coeff i) hfa
      simpa [Polynomial.coeff_map] using this
    · have := congrArg (fun p : Polynomial ℚ => p.coeff i) hfd
      simpa [Polynomial.coeff_map] using this
  obtain ⟨ja, hja⟩ : ∃ j, R_185.alphaHom (g.coeff j) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hα (by ext n; simpa [Polynomial.coeff_map] using hc n)
  obtain ⟨jd, hjd⟩ : ∃ j, R_185.deltaHom (g.coeff j) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hδ (by ext n; simpa [Polynomial.coeff_map] using hc n)
  have hx := R_185.coeff_vanish R_185.cxHom (R_185.deltaHom : R_185 →+* ℚ)
    (fun u s h1 h2 => R_185.cxHom_N_mul h1 h2 s) hfN hfg hjd
  have hy := R_185.coeff_vanish R_185.cyHom (R_185.deltaHom : R_185 →+* ℚ)
    (fun u s h1 h2 => R_185.cyHom_N_mul h1 h2 s) hfN hfg hjd
  have hz := R_185.coeff_vanish R_185.czHom (R_185.alphaHom : R_185 →+* ℚ)
    (fun u s h1 h2 => R_185.czHom_N_mul h1 h2 s) hfN hfg hja
  refine hf ?_
  ext n
  rw [Polynomial.coeff_zero]
  exact R_185.eq_zero_of_coords (hfN n).1 (hfN n).2 (hx n) (hy n) (hz n)

/-- **DART's `PROP_000156` (McCoy) for `RING_000185`, right-hand cell.**  `R_185` is isomorphic
to its opposite (`R_185.opRingEquiv`, `Opposite.lean`), so the left-hand cell transports. -/
@[dart_ring_property]
theorem P_156_right_R_185 : P_156.right R_185 :=
  R_185.right_of_left P_156_left_R_185

end

section

open R_185

/-- **`RING_000185` is involutive (`PROP_000163`)**: the `ℚ`-linear anti-automorphism `ψ`
(`1 ↦ 1`, `e ↦ 1 - e`, `x ↦ x`, `y ↦ z`, `z ↦ y`) of `Opposite.lean` squares to the identity
(`psi_psi`), so it is a ring involution. -/
@[dart_ring_property]
theorem P_163_R_185 : P_163 R_185 := by
  have hmul : ∀ a b : R_185, psi (a * b) = psi b * psi a := fun a b => by
    rw [psi_apply, psi_apply, psi_apply, map_mul]; rfl
  let _ : Star R_185 := ⟨psi⟩
  exact ⟨{ star_involutive := psi_psi
           star_mul := hmul
           star_add := fun a b => map_add psi a b }⟩

end

end DartLean
