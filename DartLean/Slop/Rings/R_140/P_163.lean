module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_140.P_2
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000140` has **no** involution (`PROP_000163` is false)

DART records `PROP_000163` (*involutive*) as **false** for `RING_000140`, citing
Morandi–Sethuraman–Tignol.  Their own argument (§3.1) routes through

* Corollary 3.3 (a Galois-descent statement about involutions of the second kind), and
* "the exponent of a central division algebra over a number field equals its degree",

i.e. through the Albert–Brauer–Hasse–Noether theorem.  Neither is available in Mathlib.

**This file proves the statement without any of that.**  The observation that makes it
elementary is that MST's two black boxes are only used to produce
`D ≇_F Dᵒᵖ`, and for *this* algebra that non-isomorphism is a restatement of
`11 ∉ N_{K/F}(Kˣ)` — which is already proved in `P_2.lean` (`eleven_not_norm`).  Spelled out,
the proof is:

1. Let `ψ` be a ring anti-automorphism of `D` with `ψ ∘ ψ = id` and let `κ = ψ|_F`.
   Then `κ² = id`, and since `Gal(F/ℚ) ≅ ℤ/4`, **`κ` fixes `√5`** (`kappa_fixes_s140`);
   the two automorphisms moving `√5` are the two generators, of order `4`.
2. `u := ψ(θ)` is again a root of `x³ − 18x + 18`, and *every* root of that cubic in `D`
   is conjugate to `θ`, `σθ` or `σ²θ` (`exists_conj_of_cubic`).  This is Skolem–Noether for
   `K ↪ D`, but at degree `3` it is a three-line eigenvector argument: `(T−θ)(T−σθ)(T−σ²θ) = 0`
   for `T : d ↦ u·d`, so one of `1`, `(T−σ²θ)1`, `(T−σθ)(T−σ²θ)1` is an eigenvector, and in a
   division ring every nonzero element is invertible.
3. Replacing `ψ` by `d⁻¹ ψ(·) d` we may assume `ψ(θ) = σⁱθ`.  Because `κ` fixes `√5` — hence
   fixes the coefficients of `σθ = A + Bθ + Cθ²` — this forces `ψ(σθ) = σ(ψ(θ))`, and applying
   `ψ` to `x θ = (σθ) x` gives `ι(σⁱθ) · y = y · ι(σⁱ⁺¹θ)` for `y := ψ(x)`.
4. `x²` satisfies the same twisting relation, so `x⁻²y` centralises `K`, hence lies in `K`
   (`Cyclic3.eq_ι_of_commute`): `y = x²·ι w`.
5. `y³ = ψ(x³) = ψ(11) = 11`, while `(x²·ι w)³ = 11²·N(w)`.  So `N(w⁻¹) = 11`, contradicting
   `eleven_not_norm`.

Step 1 is where `ψ ∘ ψ = id` enters, and it is exactly what fails for MST's anti-automorphism
`f` of `P_162.lean`: `f|_F = ρ` moves `√5`, and then step 3 produces
`ι(σⁱθ)·y = y·ι(σⁱ⁻¹θ)`, `y = x·ι w` and `N(w) = 1` — satisfiable, as it must be.
-/

/-! ### `Gal(F₁₄₀/ℚ)` is cyclic of order `4`: an order-`≤ 2` automorphism fixes `√5` -/

/-- `1, α, α², α³` are `ℚ`-linearly independent in `F₁₄₀`: no nonzero rational polynomial of
degree `< 4` kills `α`. -/
theorem F140_aeval_ne_zero {p : ℚ[X]} (hp : p ≠ 0) (hdeg : p.degree < 4) :
    Polynomial.aeval α140 p ≠ 0 := by
  intro h
  have hzero : AdjoinRoot.mk q140 p = 0 := by
    rw [← AdjoinRoot.aeval_eq p]; exact h
  have hdvd : q140 ∣ p := AdjoinRoot.mk_eq_zero.mp hzero
  have hq : q140.degree = 4 := by
    rw [Polynomial.degree_eq_natDegree q140_irreducible.ne_zero, q140_natDegree]; rfl
  have := Polynomial.degree_le_of_dvd hdvd hp
  rw [hq] at this
  exact absurd this (not_le.mpr hdeg)

/-- `r₂ ≠ α`: otherwise `4α³ + 2α² + 12α + 15 = 0`, a cubic relation for a degree-`4` element. -/
theorem r2_140_ne_α140 : r2_140 ≠ α140 := by
  intro h
  set p : ℚ[X] := C 4 * X ^ 3 + C 2 * X ^ 2 + C 12 * X + C 15 with hp
  have hpne : p ≠ 0 := fun h0 => by
    have : p.coeff 3 = 4 := by simp [hp]
    rw [h0] at this; norm_num at this
  have hdeg : p.degree < 4 := by
    have : p.degree ≤ (3 : ℕ) := by rw [hp]; (compute_degree; norm_num)
    exact lt_of_le_of_lt this (by decide)
  refine F140_aeval_ne_zero hpne hdeg ?_
  simp only [hp, map_add, map_mul, map_pow, aeval_X, map_ofNat]
  rw [r2_140] at h
  linear_combination (-11 : F140) * h

/-! ### The three polynomial identities in `ℚ[α]/(α⁴+5α+5)` -/

/-- `ρ²(√5) = √5`, in the form used below: the "`√5`-formula" evaluated at `r₂`. -/
theorem s140_at_r2 :
    (-15 + 10 * r2_140 - 2 * r2_140 ^ 2 - 4 * r2_140 ^ 3) / 11 = s140 := by
  rw [r2_140, s140]
  linear_combination ((-1920/14641) + (-576/14641) * α140 + (1472/14641) * α140 ^ 2 + (384/14641) * α140 ^ 3 + (384/14641) * α140 ^ 4 + (256/14641) * α140 ^ 5) * α140_quartic

/-- `ρ(r₁) = r₂`, i.e. `ρ² ≠ id`: the generator `ρ` has order `4`, not `2`. -/
theorem r1_140_at_r1 :
    (8 / 11) * r1_140 ^ 3 - (7 / 11) * r1_140 ^ 2 + (2 / 11) * r1_140 + (30 / 11) = r2_140 := by
  rw [r1_140, r2_140]
  linear_combination ((42771/14641) + (-35616/14641) * α140 + (12552/14641) * α140 ^ 2 + (12480/14641) * α140 ^ 3 + (-10752/14641) * α140 ^ 4 + (4096/14641) * α140 ^ 5) * α140_quartic

/-- `ρ³(r₃) = r₂`: the other generator also has order `4`. -/
theorem r3_140_at_r3 :
    -(4 / 11) * r3_140 ^ 3 + (9 / 11) * r3_140 ^ 2 - (12 / 11) * r3_140 - (15 / 11) = r2_140 := by
  rw [r3_140, r2_140]
  linear_combination ((11511/14641) + (5848/14641) * α140 + (-10100/14641) * α140 ^ 2 + (6192/14641) * α140 ^ 3 + (-1728/14641) * α140 ^ 4 + (256/14641) * α140 ^ 5) * α140_quartic

/-- **`Gal(F₁₄₀/ℚ) ≅ ℤ/4`, in the only form needed here.**  Any endomorphism of `F₁₄₀` of order
dividing `2` fixes `√5`.  (The two automorphisms that move `√5` are the two generators of the
cyclic quartic Galois group, and they have order `4`.) -/
theorem kappa_fixes_s140 {κ : F140 →+* F140} (hκ : ∀ y, κ (κ y) = y) : κ s140 = s140 := by
  have hroot : (κ α140) ^ 4 + 5 * (κ α140) + 5 = 0 := by
    have h := congrArg κ α140_quartic
    simpa only [map_add, map_mul, map_pow, map_ofNat, map_zero] using h
  -- the four roots of `x⁴+5x+5` in `F₁₄₀`
  have hprod : (κ α140 - α140) * (κ α140 - r1_140) * (κ α140 - r2_140) * (κ α140 - r3_140) = 0 := by
    have h := congrArg (Polynomial.eval (κ α140)) q140_eq_prod
    simp only [Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, q140, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_ofNat] at h
    rw [← h]
    linear_combination hroot
  -- `κ √5` in terms of `κ α`
  have hs : κ s140 = (-15 + 10 * (κ α140) - 2 * (κ α140) ^ 2 - 4 * (κ α140) ^ 3) / 11 := by
    rw [s140]
    simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
  rcases mul_eq_zero.mp hprod with h | h3
  · rcases mul_eq_zero.mp h with h | h2
    · rcases mul_eq_zero.mp h with h0 | h1
      · -- `κ α = α`, so `κ` is the identity
        rw [sub_eq_zero] at h0
        rw [hs, h0, ← s140]
      · -- `κ α = r₁`: then `κ (κ α) = ρ(r₁) = r₂ ≠ α`
        rw [sub_eq_zero] at h1
        exfalso
        have hkr1 : κ r1_140 = r2_140 := by
          rw [r1_140]
          simp only [map_add, map_sub, map_mul, map_pow, map_div₀, map_ofNat]
          rw [h1]
          exact r1_140_at_r1
        have hcc : κ (κ α140) = r2_140 := by rw [h1]; exact hkr1
        exact r2_140_ne_α140 (by rw [← hcc, hκ α140])
    · -- `κ α = r₂`
      rw [sub_eq_zero] at h2
      rw [hs, h2, s140_at_r2]
  · -- `κ α = r₃`: then `κ (κ α) = ρ³(r₃) = r₂ ≠ α`
    rw [sub_eq_zero] at h3
    exfalso
    have hkr3 : κ r3_140 = r2_140 := by
      rw [r3_140]
      simp only [map_add, map_sub, map_mul, map_pow, map_div₀, map_neg, map_ofNat]
      rw [h3]
      exact r3_140_at_r3
    have hcc : κ (κ α140) = r2_140 := by rw [h3]; exact hkr3
    exact r2_140_ne_α140 (by rw [← hcc, hκ α140])

/-! ### The three roots `θ, σθ, σ²θ` of `x³ − 18x + 18` in `K₁₄₀` -/

theorem θgG_e1 : θ140 + g140 + G140 = 0 := by
  rw [g140_eq, G140]; ring

theorem θgG_e2 : θ140 * g140 + θ140 * G140 + g140 * G140 = -18 := by
  rw [g140_eq, G140]
  linear_combination ((3 / 20) * θ140 ^ 2 - (18 / 5)) * sK140_sq + (-(1 / 25) * sK140 ^ 2 * θ140 - (3 / 25) * sK140 ^ 2) * θ140_cubic

theorem θgG_e3 : θ140 * g140 * G140 = -18 := by
  rw [g140_eq, G140]
  linear_combination (-(9 / 10) * θ140 - (27 / 10)) * sK140_sq + (-(1 / 25) * sK140 ^ 2 * θ140 ^ 2 - (3 / 25) * sK140 ^ 2 * θ140 + (3 / 20) * sK140 ^ 2 + (1 / 4)) * θ140_cubic

@[simp] theorem σ140_G140 : σ140 G140 = θ140 := by
  rw [← σ140_g140, ← σ140_θ]
  exact IsCubeId.σ_cube (σ := σ140) θ140

theorem g140_ne_θ140 : g140 ≠ θ140 := fun h => σ140_ne_id (by rw [σ140_θ, h])

theorem G140_ne_θ140 : G140 ≠ θ140 := fun h => g140_ne_θ140 (by
  have := congrArg σ140 h
  rwa [σ140_G140, σ140_θ, eq_comm] at this)

theorem G140_ne_g140 : G140 ≠ g140 := fun h => G140_ne_θ140 (by
  have := congrArg σ140 h
  rw [σ140_G140, σ140_g140] at this
  exact this.symm)

/-- `σ` and `σ²` move each of the three roots of `x³ − 18x + 18`: they are permuted cyclically
without fixed points. -/
theorem σ140_moves_root {c : K140} (hc : c = θ140 ∨ c = g140 ∨ c = G140) :
    σ140 c ≠ c ∧ σ140 (σ140 c) ≠ c := by
  rcases hc with rfl | rfl | rfl
  · exact ⟨by rw [σ140_θ]; exact g140_ne_θ140, by rw [σ140_θ, σ140_g140]; exact G140_ne_θ140⟩
  · exact ⟨by rw [σ140_g140]; exact G140_ne_g140,
      by rw [σ140_g140, σ140_G140]; exact fun h => g140_ne_θ140 h.symm⟩
  · exact ⟨by rw [σ140_G140]; exact fun h => G140_ne_θ140 h.symm,
      by rw [σ140_G140, σ140_θ]; exact fun h => G140_ne_g140 h.symm⟩

/-! ### Skolem–Noether at degree `3`, by hand -/

/-- **Every root of `x³ − 18x + 18` in `R_140` is conjugate to `θ`, `σθ` or `σ²θ`.**

`T : d ↦ v · d` is right-`K₁₄₀`-linear, and `(T − θ)(T − σθ)(T − σ²θ) = 0` because
`x³ − 18x + 18 = (x − θ)(x − σθ)(x − σ²θ)` over `K₁₄₀`.  So starting from `1` one of the three
successive images is a nonzero eigenvector, and in a division ring it is invertible.  This is
exactly the content of Skolem–Noether for the embedding `K₁₄₀ ↪ R_140`, but it needs no
central-simple-algebra theory at all at degree `3`. -/
theorem exists_conj_of_cubic {v : Cyclic3 K140 σ140 11} (hv : v ^ 3 - 18 * v + 18 = 0) :
    ∃ (d : Cyclic3 K140 σ140 11) (l : K140), d ≠ 0 ∧ (l = θ140 ∨ l = g140 ∨ l = G140) ∧
      v * d = d * Cyclic3.ι l := by
  set a : Cyclic3 K140 σ140 11 := Cyclic3.ι θ140 with ha
  set b : Cyclic3 K140 σ140 11 := Cyclic3.ι g140 with hb
  set c : Cyclic3 K140 σ140 11 := Cyclic3.ι G140 with hc
  have hneg18 : (Cyclic3.ι (-18 : K140) : Cyclic3 K140 σ140 11) = -18 := by
    rw [map_neg, map_ofNat]
  have h1 : a + b + c = 0 := by
    rw [ha, hb, hc, ← map_add, ← map_add, θgG_e1, map_zero]
  have h2 : c * b + c * a + b * a = -18 := by
    rw [ha, hb, hc, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add,
      show G140 * g140 + G140 * θ140 + g140 * θ140 = -18 from by linear_combination θgG_e2,
      hneg18]
  have h3 : c * b * a = -18 := by
    rw [ha, hb, hc, ← map_mul, ← map_mul,
      show G140 * g140 * θ140 = -18 from by linear_combination θgG_e3, hneg18]
  by_cases hcv : v - c = 0
  · exact ⟨1, G140, one_ne_zero, Or.inr (Or.inr rfl), by
      rw [mul_one, one_mul, ← hc, ← sub_eq_zero]; exact hcv⟩
  set d1 : Cyclic3 K140 σ140 11 := v - c with hd1
  by_cases hd : v * d1 - d1 * b = 0
  · exact ⟨d1, g140, hcv, Or.inr (Or.inl rfl), by rw [← hb, ← sub_eq_zero]; exact hd⟩
  · refine ⟨v * d1 - d1 * b, θ140, hd, Or.inl rfl, ?_⟩
    rw [← ha, ← sub_eq_zero]
    have expand : v * (v * d1 - d1 * b) - (v * d1 - d1 * b) * a
        = v ^ 3 - v ^ 2 * (a + b + c) + v * (c * b + c * a + b * a) - c * b * a := by
      rw [hd1]; noncomm_ring
    rw [expand, h1, h2, h3,
      show v ^ 3 - v ^ 2 * (0 : Cyclic3 K140 σ140 11) + v * (-18) - (-18) = v ^ 3 - 18 * v + 18 from by
        noncomm_ring, hv]

/-! ### The centre of `R_140`, as a ring embedding of `F₁₄₀` -/

theorem σ140_moves' : ∃ c : K140, σ140 c ≠ c := ⟨θ140, (σ140_moves_root (Or.inl rfl)).1⟩

theorem σ140_sq_moves' : ∃ c : K140, σ140 (σ140 c) ≠ c :=
  ⟨θ140, (σ140_moves_root (Or.inl rfl)).2⟩

/-- The centre `F₁₄₀ ↪ R_140`. -/
noncomputable def cF140 : F140 →+* Cyclic3 K140 σ140 11 :=
  (Cyclic3.ι : K140 →+* Cyclic3 K140 σ140 11).comp (algebraMap F140 K140)

theorem cF140_apply (y : F140) :
    cF140 y = Cyclic3.ι (algebraMap F140 K140 y) := rfl

theorem cF140_injective : Function.Injective cF140 :=
  Cyclic3.ι_injective.comp (algebraMap F140 K140).injective

theorem cF140_mem_center (y : F140) :
    cF140 y ∈ Set.center (Cyclic3 K140 σ140 11) :=
  (Cyclic3.mem_center_iff' σ140_moves' σ140_sq_moves' _).mpr
    ⟨algebraMap F140 K140 y, σ140A_algebraMap y, rfl⟩

/-- `σθ = A + Bθ + Cθ²` with `A, B, C ∈ ℚ(√5)`, and the same quadratic sends each root of
`x³ − 18x + 18` to the next one. -/
theorem gPoly_eq_σ140 {l : K140} (hl : l = θ140 ∨ l = g140 ∨ l = G140) :
    algebraMap F140 K140 gA140 + algebraMap F140 K140 gB140 * l
      + algebraMap F140 K140 gC140 * l ^ 2 = σ140 l := by
  have hσG : σ140A G140 = θ140 := by
    rw [← σ140A_g140_eq, ← σ140A_θ]; exact σ140A_cube_θ
  rcases hl with rfl | rfl | rfl
  · rw [σ140_θ]; rfl
  · rw [σ140_g140, ← σ140A_g140]; exact σ140A_g140_eq
  · have h := σ140A_lin gA140 gB140 gC140 g140
    rw [σ140A_g140_eq, ← σ140A_g140, σ140A_g140_eq, hσG] at h
    rw [σ140_G140]
    exact h.symm

/-! ### `RING_000140` admits no involution -/

/-- **`PROP_000163` is false for `RING_000140`.**  See the header of this file for the shape of
the argument; the two inputs it needs are `kappa_fixes_s140` (`Gal(F/ℚ) ≅ ℤ/4`) and
`eleven_not_norm` (`11 ∉ N_{K/F}(Kˣ)`, from `P_2.lean`). -/
theorem R_140_no_star : ¬ Nonempty (StarRing (Cyclic3 K140 σ140 11)) := by
  rintro ⟨sr⟩
  let _ := sr
  ---- 1.  `star` restricts to a ring endomorphism `κ` of the centre `F₁₄₀`, with `κ² = id`.
  have hstar_center : ∀ z : Cyclic3 K140 σ140 11,
      z ∈ Set.center (Cyclic3 K140 σ140 11) → star z ∈ Set.center (Cyclic3 K140 σ140 11) := by
    intro z hz
    rw [Semigroup.mem_center_iff] at hz ⊢
    intro g
    calc g * star z = star (star g) * star z := by rw [star_star]
      _ = star (z * star g) := (star_mul _ _).symm
      _ = star (star g * z) := by rw [hz (star g)]
      _ = star z * star (star g) := star_mul _ _
      _ = star z * g := by rw [star_star]
  have hex : ∀ y : F140, ∃ y' : F140, star (cF140 y) = cF140 y' := by
    intro y
    obtain ⟨c, hc, hcc⟩ :=
      (Cyclic3.mem_center_iff' σ140_moves' σ140_sq_moves' (star (cF140 y))).mp
        (hstar_center _ (cF140_mem_center y))
    obtain ⟨y', rfl⟩ := (σ140_fixed_iff c).mp hc
    exact ⟨y', hcc⟩
  choose κf hκf using hex
  have hinj := cF140_injective
  let κ : F140 →+* F140 :=
    { toFun := κf
      map_one' := hinj (by rw [← hκf, map_one, star_one])
      map_mul' := fun p q => hinj (by
        rw [← hκf, map_mul, map_mul, star_mul, hκf, hκf]
        exact (Semigroup.mem_center_iff.mp (cF140_mem_center (κf p))) (cF140 (κf q)))
      map_zero' := hinj (by rw [← hκf, map_zero, star_zero])
      map_add' := fun p q => hinj (by rw [← hκf, map_add, map_add, star_add, hκf, hκf]) }
  have hκapp : ∀ y, κ y = κf y := fun _ => rfl
  have hκκ : ∀ y, κ (κ y) = y := fun y => hinj (by
    rw [hκapp, hκapp, ← hκf, ← hκf, star_star])
  have hs : κ s140 = s140 := kappa_fixes_s140 hκκ
  have hA : κ gA140 = gA140 := by rw [gA140, map_mul, map_div₀, map_ofNat, map_ofNat, hs]
  have hB : κ gB140 = gB140 := by
    rw [gB140, map_sub, map_neg, map_div₀, map_one, map_ofNat, map_mul, map_div₀,
      map_ofNat, map_ofNat, hs]
  have hC : κ gC140 = gC140 := by
    rw [gC140, map_mul, map_neg, map_div₀, map_one, map_ofNat, hs]
  ---- 2.  `star (ι θ)` is again a root of `x³ − 18x + 18`, hence conjugate to `θ`, `σθ` or `σ²θ`.
  have h18 : ∀ z : Cyclic3 K140 σ140 11, (18 : Cyclic3 K140 σ140 11) * z = z * 18 := by
    intro z; noncomm_ring
  have hθcube : (Cyclic3.ι θ140 : Cyclic3 K140 σ140 11) ^ 3
      - 18 * Cyclic3.ι θ140 + 18 = 0 := by
    rw [← map_pow, show (18 : Cyclic3 K140 σ140 11) = Cyclic3.ι (18 : K140) from
      (map_ofNat _ _).symm, ← map_mul, ← map_sub, ← map_add,
      show θ140 ^ 3 - 18 * θ140 + 18 = 0 from θ140_cubic, map_zero]
  have hv : (star (Cyclic3.ι θ140 : Cyclic3 K140 σ140 11)) ^ 3
      - 18 * star (Cyclic3.ι θ140 : Cyclic3 K140 σ140 11) + 18 = 0 := by
    have h := congrArg (star : Cyclic3 K140 σ140 11 → Cyclic3 K140 σ140 11) hθcube
    rw [star_zero, star_add, star_sub, star_pow, star_mul, star_ofNat] at h
    rw [h18]
    exact h
  obtain ⟨d, l, hd0, hl, hdl⟩ := exists_conj_of_cubic hv
  obtain ⟨du, hdu⟩ : ∃ du : (Cyclic3 K140 σ140 11)ˣ, (du : Cyclic3 K140 σ140 11) = d :=
    ⟨(Cyclic3.isUnit_of_ne_zero eleven_not_norm d hd0).unit, IsUnit.unit_spec _⟩
  ---- 3.  Conjugating, we may assume the anti-automorphism sends `θ` to `l = σⁱθ`.
  obtain ⟨ψ, hψmul, hψadd, hψcF, hψθ⟩ :
      ∃ ψ : Cyclic3 K140 σ140 11 → Cyclic3 K140 σ140 11,
        (∀ z w, ψ (z * w) = ψ w * ψ z) ∧ (∀ z w, ψ (z + w) = ψ z + ψ w) ∧
        (∀ y : F140, ψ (cF140 y) = cF140 (κ y)) ∧
        ψ (Cyclic3.ι θ140) = Cyclic3.ι l := by
    refine ⟨fun z => (↑du⁻¹ : Cyclic3 K140 σ140 11) * star z * ↑du, ?_, ?_, ?_, ?_⟩
    · intro z w
      change (↑du⁻¹ : Cyclic3 K140 σ140 11) * star (z * w) * ↑du = _
      rw [star_mul]
      calc (↑du⁻¹ : Cyclic3 K140 σ140 11) * (star w * star z) * ↑du
          = ↑du⁻¹ * star w * ((↑du : Cyclic3 K140 σ140 11) * ↑du⁻¹) * star z * ↑du := by
            rw [du.mul_inv]; noncomm_ring
        _ = (↑du⁻¹ * star w * ↑du) * (↑du⁻¹ * star z * ↑du) := by noncomm_ring
    · intro z w
      change (↑du⁻¹ : Cyclic3 K140 σ140 11) * star (z + w) * ↑du = _
      rw [star_add]; noncomm_ring
    · intro y
      change (↑du⁻¹ : Cyclic3 K140 σ140 11) * star (cF140 y) * ↑du = _
      rw [hκapp, hκf y]
      have hcen := (Semigroup.mem_center_iff (M := Cyclic3 K140 σ140 11)).mp
        (cF140_mem_center (κf y))
      rw [hcen ↑du⁻¹, mul_assoc, du.inv_mul, mul_one]
    · change ((du⁻¹ : (Cyclic3 K140 σ140 11)ˣ) : Cyclic3 K140 σ140 11)
          * star (Cyclic3.ι θ140) * ((du : (Cyclic3 K140 σ140 11)ˣ) : Cyclic3 K140 σ140 11)
        = Cyclic3.ι l
      rw [mul_assoc, hdu, hdl, ← hdu, ← mul_assoc, du.inv_mul, one_mul]
  ---- 4.  Because `κ` fixes `√5`, `ψ` intertwines `σ`: `ψ (ι σθ) = ι (σ l)`.
  have hψg : ψ (Cyclic3.ι g140) = Cyclic3.ι (σ140 l) := by
    have hg : (Cyclic3.ι g140 : Cyclic3 K140 σ140 11)
        = cF140 gA140 + cF140 gB140 * Cyclic3.ι θ140
          + cF140 gC140 * (Cyclic3.ι θ140) ^ 2 := by
      rw [g140, map_add, map_add, map_mul, map_mul, map_pow]; rfl
    have hψsq : ψ ((Cyclic3.ι θ140 : Cyclic3 K140 σ140 11) ^ 2)
        = (Cyclic3.ι l : Cyclic3 K140 σ140 11) ^ 2 := by
      rw [sq, hψmul, hψθ, ← sq]
    rw [hg, hψadd, hψadd, hψmul, hψmul, hψcF, hψcF, hψcF, hψθ, hψsq, hA, hB, hC]
    rw [cF140_apply, cF140_apply, cF140_apply, ← map_pow, ← map_mul, ← map_mul, ← map_add,
      ← map_add]
    congr 1
    rw [← gPoly_eq_σ140 hl]
    ring
  ---- 5.  Applying `ψ` to `x θ = (σθ) x` gives `ι l · y = y · ι (σ l)` for `y = ψ x`.
  have hkey : (Cyclic3.ι l : Cyclic3 K140 σ140 11) * ψ Cyclic3.x
      = ψ Cyclic3.x * Cyclic3.ι (σ140 l) := by
    have h := Cyclic3.x_mul_ι (σ := σ140) (u := (11 : K140)) θ140
    rw [σ140_θ] at h
    have h2 := congrArg ψ h
    rw [hψmul, hψmul, hψθ, hψg] at h2
    exact h2
  ---- 6.  `x²` obeys the same twisting relation, so `x⁻²·y` centralises `K₁₄₀`.
  have hxrel1 : ∀ c : K140, (Cyclic3.ι c : Cyclic3 K140 σ140 11) * Cyclic3.x
      = Cyclic3.x * Cyclic3.ι (σ140 (σ140 c)) := by
    intro c
    have h := Cyclic3.x_mul_ι (σ := σ140) (u := (11 : K140)) (σ140 (σ140 c))
    rw [IsCubeId.σ_cube] at h
    exact h.symm
  have hXrel : ∀ c : K140, (Cyclic3.ι c : Cyclic3 K140 σ140 11) * (Cyclic3.x * Cyclic3.x)
      = (Cyclic3.x * Cyclic3.x) * Cyclic3.ι (σ140 c) := by
    intro c
    calc (Cyclic3.ι c : Cyclic3 K140 σ140 11) * (Cyclic3.x * Cyclic3.x)
        = ((Cyclic3.ι c : Cyclic3 K140 σ140 11) * Cyclic3.x) * Cyclic3.x := by
          rw [mul_assoc]
      _ = (Cyclic3.x * Cyclic3.ι (σ140 (σ140 c))) * Cyclic3.x := by rw [hxrel1]
      _ = Cyclic3.x * ((Cyclic3.ι (σ140 (σ140 c)) : Cyclic3 K140 σ140 11) * Cyclic3.x) := by
          rw [mul_assoc]
      _ = Cyclic3.x * (Cyclic3.x * Cyclic3.ι (σ140 (σ140 (σ140 (σ140 c))))) := by rw [hxrel1]
      _ = (Cyclic3.x * Cyclic3.x) * Cyclic3.ι (σ140 c) := by
          rw [IsCubeId.σ_cube, mul_assoc]
  obtain ⟨xu, hxu⟩ : ∃ xu : (Cyclic3 K140 σ140 11)ˣ, (xu : Cyclic3 K140 σ140 11) = Cyclic3.x :=
    ⟨(Cyclic3.isUnit_x (σ := σ140) (u := (11 : K140)) (by norm_num)).unit, IsUnit.unit_spec _⟩
  have hXu : ((xu * xu : (Cyclic3 K140 σ140 11)ˣ) : Cyclic3 K140 σ140 11)
      = Cyclic3.x * Cyclic3.x := by rw [Units.val_mul, hxu]
  set W : Cyclic3 K140 σ140 11 := ((xu * xu)⁻¹ : (Cyclic3 K140 σ140 11)ˣ) * ψ Cyclic3.x with hWdef
  have hyW : ψ Cyclic3.x = (Cyclic3.x * Cyclic3.x) * W := by
    rw [hWdef, ← hXu, ← mul_assoc, Units.mul_inv, one_mul]
  have hl2 : σ140 l = θ140 ∨ σ140 l = g140 ∨ σ140 l = G140 := by
    rcases hl with rfl | rfl | rfl
    · exact Or.inr (Or.inl σ140_θ)
    · exact Or.inr (Or.inr σ140_g140)
    · exact Or.inl σ140_G140
  have hWcomm : W * Cyclic3.ι (σ140 l) = (Cyclic3.ι (σ140 l) : Cyclic3 K140 σ140 11) * W := by
    have h : (Cyclic3.x * Cyclic3.x : Cyclic3 K140 σ140 11)
        * ((Cyclic3.ι (σ140 l) : Cyclic3 K140 σ140 11) * W)
        = (Cyclic3.x * Cyclic3.x) * (W * Cyclic3.ι (σ140 l)) := by
      rw [← mul_assoc, ← hXrel, mul_assoc, ← hyW, hkey, hyW, mul_assoc]
    have hcancel := congrArg
      (fun z => (((xu * xu)⁻¹ : (Cyclic3 K140 σ140 11)ˣ) : Cyclic3 K140 σ140 11) * z) h
    simp only [← mul_assoc, ← hXu, Units.inv_mul, one_mul] at hcancel
    exact hcancel.symm
  have hW := Cyclic3.eq_ι_of_commute (σ := σ140) (u := (11 : K140))
    (σ140_moves_root hl2).1 (σ140_moves_root hl2).2 hWcomm
  ---- 7.  `y³ = ψ (x³) = 11`, while `(x²·ι w)³ = 11²·N(w)`.
  set w : K140 := W.coeff 0 with hwdef
  have hψ11 : ψ (11 : Cyclic3 K140 σ140 11) = 11 := by
    have h1 : (11 : Cyclic3 K140 σ140 11) = cF140 (11 : F140) := by
      rw [cF140_apply, map_ofNat, map_ofNat]
    rw [h1, hψcF, map_ofNat]
  have hy3 : ψ Cyclic3.x * (ψ Cyclic3.x * ψ Cyclic3.x) = 11 := by
    have h := congrArg ψ (Cyclic3.x_cube (σ := σ140) (u := (11 : K140)))
    rw [hψmul, hψmul, map_ofNat, hψ11] at h
    exact h
  have hx6 : (Cyclic3.x * Cyclic3.x : Cyclic3 K140 σ140 11) * (Cyclic3.x * Cyclic3.x)
      * (Cyclic3.x * Cyclic3.x) = Cyclic3.ι (121 : K140) := by
    calc (Cyclic3.x * Cyclic3.x : Cyclic3 K140 σ140 11) * (Cyclic3.x * Cyclic3.x)
          * (Cyclic3.x * Cyclic3.x)
        = (Cyclic3.x * Cyclic3.x * Cyclic3.x) * (Cyclic3.x * Cyclic3.x * Cyclic3.x) := by
          noncomm_ring
      _ = (Cyclic3.ι (11 : K140) : Cyclic3 K140 σ140 11) * Cyclic3.ι 11 := by
          rw [Cyclic3.x_cube]
      _ = Cyclic3.ι (121 : K140) := by rw [← map_mul]; norm_num
  have hcube : ψ Cyclic3.x * (ψ Cyclic3.x * ψ Cyclic3.x)
      = Cyclic3.ι (121 * (w * σ140 w * σ140 (σ140 w))) := by
    rw [hyW, hW]
    calc (Cyclic3.x * Cyclic3.x : Cyclic3 K140 σ140 11) * Cyclic3.ι w
          * ((Cyclic3.x * Cyclic3.x) * Cyclic3.ι w
            * ((Cyclic3.x * Cyclic3.x) * Cyclic3.ι w))
        = (Cyclic3.x * Cyclic3.x : Cyclic3 K140 σ140 11)
            * ((Cyclic3.ι w * (Cyclic3.x * Cyclic3.x))
              * (Cyclic3.ι w * (Cyclic3.x * Cyclic3.x)) * Cyclic3.ι w) := by noncomm_ring
      _ = (Cyclic3.x * Cyclic3.x : Cyclic3 K140 σ140 11)
            * (((Cyclic3.x * Cyclic3.x) * Cyclic3.ι (σ140 w))
              * ((Cyclic3.x * Cyclic3.x) * Cyclic3.ι (σ140 w)) * Cyclic3.ι w) := by
            rw [hXrel]
      _ = (Cyclic3.x * Cyclic3.x : Cyclic3 K140 σ140 11) * ((Cyclic3.x * Cyclic3.x)
            * ((Cyclic3.ι (σ140 w) * (Cyclic3.x * Cyclic3.x))
              * (Cyclic3.ι (σ140 w) * Cyclic3.ι w))) := by noncomm_ring
      _ = (Cyclic3.x * Cyclic3.x : Cyclic3 K140 σ140 11) * ((Cyclic3.x * Cyclic3.x)
            * (((Cyclic3.x * Cyclic3.x) * Cyclic3.ι (σ140 (σ140 w)))
              * (Cyclic3.ι (σ140 w) * Cyclic3.ι w))) := by rw [hXrel]
      _ = ((Cyclic3.x * Cyclic3.x : Cyclic3 K140 σ140 11) * (Cyclic3.x * Cyclic3.x)
            * (Cyclic3.x * Cyclic3.x))
            * (Cyclic3.ι (σ140 (σ140 w)) * (Cyclic3.ι (σ140 w) * Cyclic3.ι w)) := by
            noncomm_ring
      _ = Cyclic3.ι (121 : K140) * Cyclic3.ι (σ140 (σ140 w) * (σ140 w * w)) := by
            rw [hx6, ← map_mul, ← map_mul]
      _ = Cyclic3.ι (121 * (w * σ140 w * σ140 (σ140 w))) := by
            rw [← map_mul]; congr 1; ring
  ---- 8.  Hence `11 ∈ N_{K/F}(Kˣ)` — contradicting `eleven_not_norm`.
  have hnorm : (121 : K140) * (w * σ140 w * σ140 (σ140 w)) = 11 := by
    have h : (Cyclic3.ι (121 * (w * σ140 w * σ140 (σ140 w))) : Cyclic3 K140 σ140 11)
        = Cyclic3.ι (11 : K140) := by rw [← hcube, hy3, map_ofNat]
    exact Cyclic3.ι_injective h
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hnorm
    simp at hnorm
  have hw1 : σ140 w ≠ 0 := fun h => hw0 (σ140.injective (by rw [h, map_zero]))
  have hw2 : σ140 (σ140 w) ≠ 0 := fun h => hw1 (σ140.injective (by rw [h, map_zero]))
  refine eleven_not_norm w⁻¹ ?_
  rw [map_inv₀, map_inv₀, ← mul_inv, ← mul_inv, inv_eq_iff_eq_inv]
  field_simp
  linear_combination hnorm / 11

/-- **`PROP_000163` is false for `RING_000140`**, as DART records (citing
Morandi–Sethuraman–Tignol): the ring has an anti-automorphism (`P_162_R_140`) but no involution. -/
@[dart_ring_property]
theorem not_P_163_R_140 : ¬ P_163 R_140 := by
  dsimp [P_163]
  exact R_140_no_star

end DartLean
