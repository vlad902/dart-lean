module

public import DartLean.Slop.BaerStar.Comparability

@[expose] public section

/-! # `LP(x) ~* RP(x)` from GC and EP (Berberian 13.5, 14.28–14.29, 17.1–17.4, 18.7, 21.44)

Source: S. K. Berberian, *Baer Rings and Baer \*-Rings* (typescript, 1988): **§10 (EP), p. 50**;
**13.5, p. 59**; **14.28–14.29, pp. 71–72**; **17.1–17.4, pp. 85–86**; **18.3–18.7, pp. 87–88**;
**21.44, p. 122**.

* `EPAxiom A` — Berberian's **(EP)** literally: for `x ≠ 0` there is `r = r* ∈ {x*x}''` with
  `x*x r²` a nonzero projection.  `WeakEPAxiom A` asks only `r ∈ {x*x}'` (`r` commutes with
  `x*x`); `EPAxiom.weak`.  **Everything below uses only the weak form**: in 14.29 Berberian's
  one use of the bicommutant (`y ∈ {x*x(1-e)}'' ⊂ {x*x}''`) is replaced by compressing the
  witness, `t = (1-e) s (1-e)` (`exists_good_orthogonal`).
* `axiomE_of_weakEP` — **13.5**: (EP) ⇒ axiom E for `~*`.
* `NoAbelianProj A` — **continuity** (Berberian 8.18, 17.1): every nonzero projection `e` has a
  subprojection `g` with `g A (e - g) ≠ 0` (i.e. `eAe` has a non-central projection; by 8.11/8.13
  this is "no nonzero abelian projection").
* `exists_halving` — **17.4 (n = 2)**: in a continuous Baer \*-ring with axiom E, every projection
  is `e₁ + e₂` with `e₁ ~ e₂`, `e₁ e₂ = 0`.
* `sequiv_of_isPSup_of_hasGC` — **18.7**: in a continuous Baer \*-ring with GC (and axiom E),
  \*-equivalence is (completely) additive: orthogonal `eᵢ ~ fᵢ` give `sup eᵢ ~ sup fᵢ`.
* `exists_lp_rp_families` — **first part of 14.29** (with 14.28): for any `x`, orthogonal families
  `eᵢ ~ fᵢ` with `sup eᵢ = RP(x)`, `sup fᵢ = LP(x)`.
* `sequiv_lp_rp` — **21.44 (14.31 (ii))** for continuous rings: GC + (weak) EP ⇒
  `LP(x) ~* RP(x)`.  Berberian's 21.44 cites 18.14 (i) for the additivity, whose proof (18.1) needs
  the type decomposition; we only formalize the continuous case 18.7, which is what a type II
  algebra (e.g. `R_162`'s `S`) needs.
-/

namespace DartLean

namespace BaerStar

variable {A : Type*} [Ring A] [StarRing A]

/-- Berberian's **existence-of-projections axiom (EP)** (§10, p. 50): for `x ≠ 0` there is a
self-adjoint `r ∈ {x* x}''` with `x* x r²` a nonzero projection. -/
def EPAxiom (A : Type*) [Ring A] [StarRing A] : Prop :=
  ∀ x : A, x ≠ 0 → ∃ r : A, star r = r ∧ (∀ b : A, Commute b (star x * x) → Commute b r) ∧
    IsStarProjection (star x * x * (r * r)) ∧ star x * x * (r * r) ≠ 0

/-- The **weak (EP)**: as `EPAxiom`, with `r` only required to commute with `x* x`. -/
def WeakEPAxiom (A : Type*) [Ring A] [StarRing A] : Prop :=
  ∀ x : A, x ≠ 0 → ∃ r : A, star r = r ∧ Commute r (star x * x) ∧
    IsStarProjection (star x * x * (r * r)) ∧ star x * x * (r * r) ≠ 0

theorem EPAxiom.weak (h : EPAxiom A) : WeakEPAxiom A := fun x hx => by
  obtain ⟨r, hr, hc, hp, h0⟩ := h x hx
  exact ⟨r, hr, (hc _ (Commute.refl _)).symm, hp, h0⟩

/-- **Continuity** (Berberian 8.18, 17.1): no nonzero abelian projection, in the form "every
nonzero projection `e` has a subprojection `g` with `g A (e - g) ≠ 0`". -/
def NoAbelianProj (A : Type*) [Ring A] [StarRing A] : Prop :=
  ∀ e : A, IsStarProjection e → e ≠ 0 → ∃ g : A, IsStarProjection g ∧ g ≤ₚ e ∧
    ∃ a : A, g * a * (e - g) ≠ 0

variable (hB : IsBaerStarRing A)
include hB

/-- **Berberian 13.5**: (weak) EP implies axiom E for `~*`. -/
theorem axiomE_of_weakEP (hEP : WeakEPAxiom A) : AxiomE A := by
  intro e f he hf hU a
  by_contra hx
  set x := e * a * f with hxdef
  obtain ⟨s, hs, hsc, hg, hg0⟩ := hEP x hx
  set g := star x * x * (s * s) with hgdef
  have hex : e * x = x := by rw [hxdef, ← mul_assoc, ← mul_assoc, proj_mul_self he]
  have hxf : x * f = x := by rw [hxdef, mul_assoc, proj_mul_self hf]
  have hfsx : f * star x = star x := by
    simpa [star_mul, proj_star hf] using congrArg star hxf
  -- `w = x s`, `w* w = g`
  have hw2 : star (x * s) * (x * s) = g := by
    rw [star_mul, hs, hgdef]
    calc s * star x * (x * s) = s * (star x * x) * s := by simp only [mul_assoc]
      _ = star x * x * (s * s) := by rw [hsc.eq]; simp only [mul_assoc]
  have hh := hB.isStarProjection_mul_star hg hw2
  have hle1 : x * s * star (x * s) ≤ₚ e := by
    change e * (x * s * star (x * s)) = x * s * star (x * s)
    rw [← mul_assoc, ← mul_assoc, hex]
  have hle2 : g ≤ₚ f := by
    change f * g = g
    rw [hgdef]; simp only [← mul_assoc]; rw [hfsx]
  have := hU _ _ hh hg hle1 hle2 ⟨x * s, rfl, hw2⟩
  have h' : SEquiv (0 : A) g := by rw [← this]; exact ⟨x * s, rfl, hw2⟩
  exact hg0 (SEquiv.eq_zero_right hB h')

omit hB in
/-- Suprema of orthogonal split families: if `aᵢ bⱼ = 0` for all `i, j`, then
`sup (aᵢ + bᵢ) = sup aᵢ + sup bᵢ`. -/
theorem isPSup_add (hB : IsBaerStarRing A) {ι : Type*} {a b : ι → A}
    (ha : ∀ i, IsStarProjection (a i)) (hb : ∀ i, IsStarProjection (b i))
    (hab : ∀ i j, a i * b j = 0) {X Y : A} (hX : IsPSup (Set.range a) X)
    (hY : IsPSup (Set.range b) Y) : IsPSup (Set.range fun i => a i + b i) (X + Y) ∧ X * Y = 0 := by
  have haP : ∀ p ∈ Set.range a, IsStarProjection p := by rintro _ ⟨i, rfl⟩; exact ha i
  have hbP : ∀ p ∈ Set.range b, IsStarProjection p := by rintro _ ⟨i, rfl⟩; exact hb i
  have hXb : ∀ j, X * b j = 0 := fun j =>
    hX.mul_eq_zero hB haP (by rintro _ ⟨i, rfl⟩; exact hab i j)
  have hYa : ∀ j, Y * a j = 0 := fun j => hY.mul_eq_zero hB hbP (by
    rintro _ ⟨i, rfl⟩; exact (mul_eq_zero_comm (ha j) (hb i)).1 (hab j i))
  have hXY : X * Y = 0 := hY.mul_eq_zero_right hB hbP (by rintro _ ⟨j, rfl⟩; exact hXb j)
  have hXYp : IsStarProjection (X + Y) := hX.1.add hY.1 hXY
  refine ⟨⟨hXYp, ?_, fun q hq hub => ?_⟩, hXY⟩
  · rintro _ ⟨i, rfl⟩
    change (X + Y) * (a i + b i) = a i + b i
    rw [add_mul, mul_add, mul_add, hXb, hYa, hX.2.1 _ ⟨i, rfl⟩, hY.2.1 _ ⟨i, rfl⟩, add_zero,
      zero_add]
  · have hai : ∀ i, a i ≤ₚ q := fun i => by
      refine PLE.trans (f := a i + b i) ?_ (hub _ ⟨i, rfl⟩)
      change (a i + b i) * a i = a i
      rw [add_mul, proj_mul_self (ha i), (mul_eq_zero_comm (ha i) (hb i)).1 (hab i i), add_zero]
    have hbi : ∀ i, b i ≤ₚ q := fun i => by
      refine PLE.trans (f := a i + b i) ?_ (hub _ ⟨i, rfl⟩)
      change (a i + b i) * b i = b i
      rw [add_mul, proj_mul_self (hb i), hab i i, zero_add]
    exact add_ple (hX.2.2 q hq (by rintro _ ⟨i, rfl⟩; exact hai i))
      (hY.2.2 q hq (by rintro _ ⟨i, rfl⟩; exact hbi i))

/-- **Berberian 17.4 (n = 2)** (Kaplansky): in a continuous Baer \*-ring with axiom E, every
projection is the sum of two orthogonal \*-equivalent projections. -/
theorem exists_halving (hE : AxiomE A) (hC : NoAbelianProj A) {e : A} (he : IsStarProjection e) :
    ∃ e₁ e₂ : A, IsStarProjection e₁ ∧ IsStarProjection e₂ ∧ e₁ * e₂ = 0 ∧ e₁ + e₂ = e ∧
      SEquiv e₁ e₂ := by
  obtain ⟨M, hMG, hMR, hMmax⟩ := exists_maximal_pairwise
    (fun z : A × A => IsStarProjection z.1 ∧ IsStarProjection z.2 ∧ z.1 ≤ₚ e ∧ z.2 ≤ₚ e ∧
      z.1 * z.2 = 0 ∧ SEquiv z.1 z.2)
    (fun z y => z.1 * y.1 = 0 ∧ z.2 * y.2 = 0 ∧ z.1 * y.2 = 0 ∧ z.2 * y.1 = 0)
  let a : M → A := fun i => i.val.1
  let b : M → A := fun i => i.val.2
  have ha : ∀ i, IsStarProjection (a i) := fun i => (hMG i.val i.property).1
  have hb : ∀ i, IsStarProjection (b i) := fun i => (hMG i.val i.property).2.1
  have hne : ∀ i j : M, i ≠ j → (i : A × A) ≠ j := fun i j hij h => hij (Subtype.ext h)
  have hab : ∀ i j, a i * b j = 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; exact (hMG i.val i.property).2.2.2.2.1
    · exact (hMR i.property j.property (hne i j hij)).2.2.1
  have haP : ∀ p ∈ Set.range a, IsStarProjection p := by rintro _ ⟨i, rfl⟩; exact ha i
  have hbP : ∀ p ∈ Set.range b, IsStarProjection p := by rintro _ ⟨i, rfl⟩; exact hb i
  obtain ⟨X, hX⟩ := hB.exists_isPSup _ haP
  obtain ⟨Y, hY⟩ := hB.exists_isPSup _ hbP
  obtain ⟨-, hXY⟩ := isPSup_add hB ha hb hab hX hY
  have hequiv : SEquiv X Y := sequiv_of_isPSup_of_mul_eq_zero hB ha hb
    (fun i j hij => (hMR i.property j.property (hne i j hij)).1) (fun i j hij => (hMR i.property j.property (hne i j hij)).2.1)
    (fun i => (hMG i.val i.property).2.2.2.2.2) hX hY hXY
  have hXe : X ≤ₚ e := hX.2.2 e he (by rintro _ ⟨i, rfl⟩; exact (hMG i.val i.property).2.2.1)
  have hYe : Y ≤ₚ e := hY.2.2 e he (by rintro _ ⟨i, rfl⟩; exact (hMG i.val i.property).2.2.2.1)
  have hXYp : IsStarProjection (X + Y) := hX.1.add hY.1 hXY
  have hXYe : X + Y ≤ₚ e := add_ple hXe hYe
  refine ⟨X, Y, hX.1, hY.1, hXY, ?_, hequiv⟩
  by_contra hr
  have hrp := isStarProjection_sub hXYp he hXYe
  have hr0 : e - (X + Y) ≠ 0 := fun h => hr (sub_eq_zero.1 h).symm
  obtain ⟨g, hg, hgr, c, hc⟩ := hC _ hrp hr0
  have hgr' := isStarProjection_sub hg hrp hgr
  -- `g, r - g` are related: nonzero `e₀ ≤ g`, `f₀ ≤ r - g`, `e₀ ~ f₀`
  have hrel : ¬ Unrelated g (e - (X + Y) - g) := fun hU => hc (hE _ _ hg hgr' hU c)
  simp only [Unrelated, not_forall] at hrel
  obtain ⟨e₀, f₀, he₀, hf₀, he₀g, hf₀r, h₀, hne0⟩ := hrel
  have hrX : (e - (X + Y)) * X = 0 := by
    rw [sub_mul, hXe, add_mul, proj_mul_self hX.1, (mul_eq_zero_comm hX.1 hY.1).1 hXY, add_zero,
      sub_self]
  have hrY : (e - (X + Y)) * Y = 0 := by
    rw [sub_mul, hYe, add_mul, proj_mul_self hY.1, hXY, zero_add, sub_self]
  have he₀r : e₀ ≤ₚ e - (X + Y) := he₀g.trans hgr
  have hf₀r' : f₀ ≤ₚ e - (X + Y) := hf₀r.trans (sub_ple hrp hgr)
  have he₀X : e₀ * X = 0 := PLE.mul_eq_zero he₀ hrp he₀r hrX
  have he₀Y : e₀ * Y = 0 := PLE.mul_eq_zero he₀ hrp he₀r hrY
  have hf₀X : f₀ * X = 0 := PLE.mul_eq_zero hf₀ hrp hf₀r' hrX
  have hf₀Y : f₀ * Y = 0 := PLE.mul_eq_zero hf₀ hrp hf₀r' hrY
  have he₀f₀ : e₀ * f₀ = 0 := PLE.mul_eq_zero he₀ hg he₀g
    (PLE.mul_eq_zero' hf₀r (mul_sub_self_eq_zero hg hrp hgr))
  have hmem : (e₀, f₀) ∈ M := hMmax _ ⟨he₀, hf₀, he₀r.trans (sub_ple he hXYe),
      hf₀r'.trans (sub_ple he hXYe), he₀f₀, h₀⟩ fun y hy _ => by
    have hy1 : y.1 ≤ₚ X := hX.2.1 _ ⟨⟨y, hy⟩, rfl⟩
    have hy2 : y.2 ≤ₚ Y := hY.2.1 _ ⟨⟨y, hy⟩, rfl⟩
    have hy1p := (hMG y hy).1
    have hy2p := (hMG y hy).2.1
    have c1 : e₀ * y.1 = 0 := by rw [← hy1, ← mul_assoc, he₀X, zero_mul]
    have c2 : f₀ * y.2 = 0 := by rw [← hy2, ← mul_assoc, hf₀Y, zero_mul]
    have c3 : e₀ * y.2 = 0 := by rw [← hy2, ← mul_assoc, he₀Y, zero_mul]
    have c4 : f₀ * y.1 = 0 := by rw [← hy1, ← mul_assoc, hf₀X, zero_mul]
    exact ⟨⟨c1, c2, c3, c4⟩, (mul_eq_zero_comm he₀ hy1p).1 c1, (mul_eq_zero_comm hf₀ hy2p).1 c2,
      (mul_eq_zero_comm hf₀ hy1p).1 c4, (mul_eq_zero_comm he₀ hy2p).1 c3⟩
  have : e₀ ≤ₚ X := hX.2.1 _ ⟨⟨_, hmem⟩, rfl⟩
  exact hne0 (by rw [← PLE.mul_left he₀ hX.1 this, he₀X])

/-- The comparability step of **Berberian 18.7**: under GC, orthogonal families `xᵢ ~ yᵢ` with
sups `X`, `Y` are addable as soon as `X ~ X'` and `Y ~ Y'` with `X X' = 0 = Y Y'`. -/
theorem sequiv_of_isPSup_of_halves (hGC : HasGC A) {ι : Type*} {x y : ι → A}
    (hx : ∀ i, IsStarProjection (x i)) (hy : ∀ i, IsStarProjection (y i))
    (hxo : ∀ i j, i ≠ j → x i * x j = 0) (hyo : ∀ i j, i ≠ j → y i * y j = 0)
    (hxy : ∀ i, SEquiv (x i) (y i)) {X Y X' Y' : A} (hX : IsPSup (Set.range x) X)
    (hY : IsPSup (Set.range y) Y) (hXX' : SEquiv X X') (hX'o : X * X' = 0)
    (hYY' : SEquiv Y Y') (hY'o : Y * Y' = 0) : SEquiv X Y := by
  have hxP : ∀ p ∈ Set.range x, IsStarProjection p := by rintro _ ⟨i, rfl⟩; exact hx i
  have hyP : ∀ p ∈ Set.range y, IsStarProjection p := by rintro _ ⟨i, rfl⟩; exact hy i
  have hXp := hX.1
  have hYp := hY.1
  have hX'p := hXX'.isStarProjection_right hB hXp
  have hY'p := hYY'.isStarProjection_right hB hYp
  obtain ⟨u, hu, huc, h1, h2⟩ := hGC X Y hXp hYp
  have hv := hu.one_sub
  have hvc := huc.one_sub
  -- families multiplied by a central projection
  have hcen : ∀ {w : A}, IsStarProjection w → IsCentral w →
      (∀ {z : ι → A} {Z : A}, (∀ i, IsStarProjection (z i)) → IsPSup (Set.range z) Z →
        IsPSup (Set.range fun i => w * z i) (w * Z)) := fun {w} hw hwc {z Z} hz hZ => by
    have := hZ.central_mul hB (by rintro _ ⟨i, rfl⟩; exact hz i) hw hwc
    rwa [← Set.range_comp] at this
  have horth : ∀ {w : A}, IsCentral w → IsStarProjection w → ∀ {z : ι → A},
      (∀ i j, i ≠ j → z i * z j = 0) → ∀ i j, i ≠ j → w * z i * (w * z j) = 0 :=
    fun {w} hwc hw {z} hz i j hij => by
      rw [mul_assoc, ← mul_assoc (z i), ← hwc (z i), ← mul_assoc, ← mul_assoc,
        proj_mul_self hw, mul_assoc, hz i j hij, mul_zero]
  -- `w Z ≤ 1 - w Z'` when `Z Z' = 0`
  have hple : ∀ {w Z Z' : A}, IsStarProjection w → IsCentral w → IsStarProjection Z →
      IsStarProjection Z' → Z * Z' = 0 → w * Z' ≤ₚ 1 - w * Z := fun {w Z Z'} hw hwc hZ hZ' h => by
    rw [ple_iff_mul_one_sub_eq_zero (isStarProjection_central_mul hw hwc hZ')
      (isStarProjection_central_mul hw hwc hZ).one_sub, sub_sub_cancel]
    calc w * Z' * (w * Z) = w * (w * (Z' * Z)) := by
          rw [mul_assoc, (show Commute Z' w from (hwc Z').symm).left_comm]
      _ = 0 := by rw [(mul_eq_zero_comm hZ hZ').1 h, mul_zero, mul_zero]
  -- `u X ~ u Y`
  have huXY : SEquiv (u * X) (u * Y) := by
    refine sequiv_of_sle_one_sub hB (fun i => isStarProjection_central_mul hu huc (hx i))
      (fun i => isStarProjection_central_mul hu huc (hy i)) (horth huc hu hxo) (horth huc hu hyo)
      (fun i => (hxy i).mul_central hu huc) (hcen hu huc hx hX) (hcen hu huc hy hY) ?_
    exact (h1.trans_sequiv hB (isStarProjection_central_mul hu huc hXp)
      (isStarProjection_central_mul hu huc hYp) (hYY'.mul_central hu huc)).trans_ple hB
      (isStarProjection_central_mul hu huc hXp) (isStarProjection_central_mul hu huc hY'p)
      (hple hu huc hYp hY'p hY'o)
  -- `(1 - u) Y ~ (1 - u) X`
  have hvYX : SEquiv ((1 - u) * Y) ((1 - u) * X) := by
    refine sequiv_of_sle_one_sub hB (fun i => isStarProjection_central_mul hv hvc (hy i))
      (fun i => isStarProjection_central_mul hv hvc (hx i)) (horth hvc hv hyo) (horth hvc hv hxo)
      (fun i => (hxy i).symm.mul_central hv hvc) (hcen hv hvc hy hY) (hcen hv hvc hx hX) ?_
    exact (h2.trans_sequiv hB (isStarProjection_central_mul hv hvc hYp)
      (isStarProjection_central_mul hv hvc hXp) (hXX'.mul_central hv hvc)).trans_ple hB
      (isStarProjection_central_mul hv hvc hYp) (isStarProjection_central_mul hv hvc hX'p)
      (hple hv hvc hXp hX'p hX'o)
  have hsplit : ∀ Z : A, IsStarProjection Z → u * Z * ((1 - u) * Z) = 0 := fun Z hZ => by
    rw [mul_assoc, ← mul_assoc Z, ← huc.one_sub Z, mul_assoc, ← mul_assoc u,
      hu.mul_one_sub_self, zero_mul]
  have := huXY.add hB (isStarProjection_central_mul hu huc hXp) (isStarProjection_central_mul hv
    hvc hXp) hvYX.symm (hsplit X hXp) (hsplit Y hYp)
  rwa [central_mul_add_one_sub, central_mul_add_one_sub] at this

/-- **Berberian 18.7**: in a continuous Baer \*-ring with GC and axiom E for `~*`, \*-equivalence
is additive: orthogonal `eᵢ ~ fᵢ` give `sup eᵢ ~ sup fᵢ`. -/
theorem sequiv_of_isPSup_of_hasGC (hGC : HasGC A) (hE : AxiomE A) (hC : NoAbelianProj A)
    {ι : Type*} {e f : ι → A} (he : ∀ i, IsStarProjection (e i))
    (hf : ∀ i, IsStarProjection (f i)) (heo : ∀ i j, i ≠ j → e i * e j = 0)
    (hfo : ∀ i j, i ≠ j → f i * f j = 0) (hef : ∀ i, SEquiv (e i) (f i)) {E F : A}
    (hE' : IsPSup (Set.range e) E) (hF' : IsPSup (Set.range f) F) : SEquiv E F := by
  -- halve each `eᵢ` and transport the halves to `fᵢ`
  have hhalf : ∀ i, ∃ e₁ e₂ f₁ : A, IsStarProjection e₁ ∧ IsStarProjection e₂ ∧
      IsStarProjection f₁ ∧ e₁ * e₂ = 0 ∧ e₁ + e₂ = e i ∧ SEquiv e₁ e₂ ∧ f₁ ≤ₚ f i ∧
      SEquiv e₁ f₁ ∧ SEquiv e₂ (f i - f₁) := fun i => by
    obtain ⟨e₁, e₂, h₁, h₂, h12, hsum, heq⟩ := exists_halving hB hE hC (he i)
    have hle : e₁ ≤ₚ e i := by rw [← hsum]; exact ple_add_left h₁ h₂ h12
    obtain ⟨f₁, hf₁, hf₁le, hef₁, hrest⟩ := (hef i).exists_le hB (he i) h₁ hle
    have : e i - e₁ = e₂ := by rw [← hsum, add_sub_cancel_left]
    rw [this] at hrest
    exact ⟨e₁, e₂, f₁, h₁, h₂, hf₁, h12, hsum, heq, hf₁le, hef₁, hrest⟩
  choose e₁ e₂ f₁ h₁ h₂ hf₁ h12 hsum heq hf₁le hef₁ hrest using hhalf
  set f₂ : ι → A := fun i => f i - f₁ i with hf₂def
  have hf₂ : ∀ i, IsStarProjection (f₂ i) := fun i => isStarProjection_sub (hf₁ i) (hf i) (hf₁le i)
  have he₁le : ∀ i, e₁ i ≤ₚ e i := fun i => by
    rw [← hsum i]; exact ple_add_left (h₁ i) (h₂ i) (h12 i)
  have he₂le : ∀ i, e₂ i ≤ₚ e i := fun i => by rw [← hsum i]; exact ple_add_right (h₂ i) (h12 i)
  have hf₂le : ∀ i, f₂ i ≤ₚ f i := fun i => sub_ple (hf i) (hf₁le i)
  have hfsum : ∀ i, f₁ i + f₂ i = f i := fun i => by simp [hf₂def]
  -- orthogonality, from sub-projections of orthogonal projections
  have sub_o : ∀ {z z' w w' : ι → A}, (∀ i, IsStarProjection (z i)) → (∀ i, IsStarProjection (w i))
      → (∀ i, z' i ≤ₚ z i) → (∀ i, IsStarProjection (z' i)) → (∀ i, w' i ≤ₚ w i) →
      ∀ i j, z i * w j = 0 → z' i * w' j = 0 := fun {z z' w w'} hz hw hz' hz'p hw' i j h => by
    rw [← PLE.mul_left (hz'p i) (hz i) (hz' i), ← hw' j, mul_assoc, ← mul_assoc (z i), h,
      zero_mul, mul_zero]
  have he12 : ∀ i j, e₁ i * e₂ j = 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; exact h12 i
    · exact sub_o he he he₁le h₁ he₂le i j (heo i j hij)
  have hf12 : ∀ i j, f₁ i * f₂ j = 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; exact mul_sub_self_eq_zero (hf₁ i) (hf i) (hf₁le i)
    · exact sub_o hf hf hf₁le hf₁ hf₂le i j (hfo i j hij)
  have he11 : ∀ i j, i ≠ j → e₁ i * e₁ j = 0 := fun i j hij =>
    sub_o he he he₁le h₁ he₁le i j (heo i j hij)
  have he22 : ∀ i j, i ≠ j → e₂ i * e₂ j = 0 := fun i j hij =>
    sub_o he he he₂le h₂ he₂le i j (heo i j hij)
  have hf11 : ∀ i j, i ≠ j → f₁ i * f₁ j = 0 := fun i j hij =>
    sub_o hf hf hf₁le hf₁ hf₁le i j (hfo i j hij)
  have hf22 : ∀ i j, i ≠ j → f₂ i * f₂ j = 0 := fun i j hij =>
    sub_o hf hf hf₂le hf₂ hf₂le i j (hfo i j hij)
  have hP : ∀ {z : ι → A}, (∀ i, IsStarProjection (z i)) → ∀ p ∈ Set.range z,
      IsStarProjection p := fun hz => by rintro _ ⟨i, rfl⟩; exact hz i
  obtain ⟨E₁, hE₁⟩ := hB.exists_isPSup _ (hP h₁)
  obtain ⟨E₂, hE₂⟩ := hB.exists_isPSup _ (hP h₂)
  obtain ⟨F₁, hF₁⟩ := hB.exists_isPSup _ (hP hf₁)
  obtain ⟨F₂, hF₂⟩ := hB.exists_isPSup _ (hP hf₂)
  obtain ⟨hEsum, hE12⟩ := isPSup_add hB h₁ h₂ he12 hE₁ hE₂
  obtain ⟨hFsum, hF12⟩ := isPSup_add hB hf₁ hf₂ hf12 hF₁ hF₂
  have hEeq : E₁ + E₂ = E := hEsum.unique (by simpa only [hsum] using hE')
  have hFeq : F₁ + F₂ = F := hFsum.unique (by simpa only [hfsum] using hF')
  have hE1E2 : SEquiv E₁ E₂ :=
    sequiv_of_isPSup_of_mul_eq_zero hB h₁ h₂ he11 he22 heq hE₁ hE₂ hE12
  have hf12eq : ∀ i, SEquiv (f₁ i) (f₂ i) := fun i =>
    ((hef₁ i).symm.trans hB (hf₁ i) (heq i)).trans hB (hf₁ i) (hrest i)
  have hF1F2 : SEquiv F₁ F₂ :=
    sequiv_of_isPSup_of_mul_eq_zero hB hf₁ hf₂ hf11 hf22 hf12eq hF₁ hF₂ hF12
  have hE21 : E₂ * E₁ = 0 := (mul_eq_zero_comm hE₁.1 hE₂.1).1 hE12
  have hF21 : F₂ * F₁ = 0 := (mul_eq_zero_comm hF₁.1 hF₂.1).1 hF12
  have hA : SEquiv E₁ F₁ := sequiv_of_isPSup_of_halves hB hGC h₁ hf₁ he11 hf11 hef₁ hE₁ hF₁
    hE1E2 hE12 hF1F2 hF12
  have hB' : SEquiv E₂ F₂ := sequiv_of_isPSup_of_halves hB hGC h₂ hf₂ he22 hf22 hrest hE₂ hF₂
    hE1E2.symm hE21 hF1F2.symm hF21
  rw [← hEeq, ← hFeq]
  exact hA.add hB hE₁.1 hE₂.1 hB' hE12 hF12

/-- A "good" projection for `x` (Berberian 14.28): `p = x* x s²` with `s = s*` commuting with
`x* x` and `p s = s`. -/
def IsEPWitness (x p : A) : Prop :=
  IsStarProjection p ∧ ∃ s : A, star s = s ∧ Commute s (star x * x) ∧ star x * x * (s * s) = p ∧
    p * s = s

omit hB in
/-- **Berberian 14.28 / 14.29 (the use of EP)**, with only the weak EP: if `e` is a projection
commuting with `x* x` and `x (1 - e) ≠ 0`, there is a nonzero `EP`-witness projection `g` for `x`
with `g e = 0`.  (Compress Berberian's witness for `x (1 - e)` to `t = (1 - e) s (1 - e)`.) -/
theorem exists_good_orthogonal (hEP : WeakEPAxiom A) {x e : A} (he : IsStarProjection e)
    (hxe : Commute e (star x * x)) (hne : x * (1 - e) ≠ 0) :
    ∃ g : A, IsEPWitness x g ∧ g ≠ 0 ∧ g * e = 0 := by
  set c := 1 - e with hc
  have hcp : IsStarProjection c := he.one_sub
  have cc := proj_mul_self hcp
  set B := star x * x with hBdef
  have hcB : Commute c B := by
    change (1 - e) * B = B * (1 - e); rw [sub_mul, mul_sub, one_mul, mul_one, hxe.eq]
  obtain ⟨s, hs, hsc, hg, hg0⟩ := hEP _ hne
  set Y := star (x * c) * (x * c) with hY
  have hYB : Y = B * c := by
    rw [hY, star_mul, proj_star hcp, hBdef]
    calc c * star x * (x * c) = c * (star x * x) * c := by simp only [mul_assoc]
      _ = B * c := by rw [← hBdef, hcB.eq, mul_assoc, cc]
  have hcY : c * Y = Y := by rw [hYB, ← mul_assoc, hcB.eq, mul_assoc, cc]
  have hYc : Y * c = Y := by rw [hYB, mul_assoc, cc]
  have hsY : Commute s Y := hsc
  set g := Y * (s * s) with hgdef
  have hgc : g * c = g := by
    rw [hgdef, ← (hsY.mul_left hsY).eq, mul_assoc, hYc]
  set t := c * s * c with ht
  have hts : star t = t := by rw [ht, star_mul, star_mul, proj_star hcp, hs, mul_assoc]
  have htB : t * B = Y * s := by
    calc t * B = c * s * (c * B) := by rw [ht]; simp only [mul_assoc]
      _ = c * (s * Y) := by rw [hcB.eq, ← hYB]; simp only [mul_assoc]
      _ = Y * s := by rw [hsY.eq, ← mul_assoc, hcY]
  have hBt : B * t = Y * s := by
    calc B * t = B * c * s * c := by rw [ht]; simp only [mul_assoc]
      _ = s * Y := by rw [← hYB, ← hsY.eq, mul_assoc, hYc]
      _ = Y * s := hsY.eq
  have htc : Commute t B := htB.trans hBt.symm
  have hBtt : B * (t * t) = g := by
    calc B * (t * t) = Y * s * t := by rw [← mul_assoc, hBt]
      _ = Y * s * c * s * c := by rw [ht]; simp only [mul_assoc]
      _ = g * c := by
        rw [← hsY.eq, mul_assoc s, hYc, hsY.eq, hgdef]; simp only [mul_assoc]
      _ = g := hgc
  -- normalize: `s' = g t`
  have hgt : Commute g t := by
    rw [← hBtt]; exact htc.symm.mul_left ((Commute.refl t).mul_left (Commute.refl t))
  have hgB : Commute g B := by
    rw [← hBtt]; exact (Commute.refl B).mul_left (htc.mul_left htc)
  have hge : g * e = 0 := by
    rw [← hgc, mul_assoc, hc, sub_mul, one_mul, proj_mul_self he, sub_self, mul_zero]
  refine ⟨g, ⟨hg, g * t, ?_, hgB.mul_left htc, ?_, ?_⟩, hg0, hge⟩
  · rw [star_mul, hts, proj_star hg, hgt.eq]
  · calc B * (g * t * (g * t)) = B * (g * (t * t)) := by
          rw [hgt.symm.mul_mul_mul_comm, proj_mul_self hg]
      _ = g * (B * (t * t)) := hgB.symm.left_comm _
      _ = g := by rw [hBtt, proj_mul_self hg]
  · rw [← mul_assoc, proj_mul_self hg]

/-- **First part of Berberian 14.29** (with 14.28), under the weak EP: for any `x` there are
orthogonal families `eᵢ ~ fᵢ` (`eᵢ = x* x sᵢ²`, `fᵢ = x sᵢ² x*`) with `sup eᵢ = RP(x)` and
`sup fᵢ = LP(x)`. -/
theorem exists_lp_rp_families (hEP : WeakEPAxiom A) {x p q : A} (hp : IsLP x p)
    (hq : IsRP x q) :
    ∃ (M : Set A) (f : M → A), (∀ i : M, IsStarProjection (i : A)) ∧
      (∀ i, IsStarProjection (f i)) ∧ (∀ i j : M, i ≠ j → (i : A) * j = 0) ∧
      (∀ i j : M, i ≠ j → f i * f j = 0) ∧ (∀ i : M, SEquiv (i : A) (f i)) ∧
      IsPSup (Set.range fun i : M => (i : A)) q ∧ IsPSup (Set.range f) p := by
  set B := star x * x with hBdef
  have hBs : star B = B := by rw [hBdef, star_mul, star_star]
  obtain ⟨M, hMG, hMR, hMmax⟩ := exists_maximal_pairwise (IsEPWitness x) (fun a b => a * b = 0)
  have hMp : ∀ i : M, IsStarProjection (i : A) := fun i => (hMG i.val i.property).1
  have hMP : ∀ p ∈ Set.range fun i : M => (i : A), IsStarProjection p := by
    rintro _ ⟨i, rfl⟩; exact hMp i
  choose s hs hsc hsB hps using fun i : M => (hMG i.val i.property).2
  have hsp : ∀ i : M, s i * i = s i := fun i => by
    simpa [star_mul, proj_star (hMp i), hs i] using congrArg star (hps i)
  have hiB : ∀ i : M, (i : A) = s i * s i * B := fun i => by
    rw [← hsB i, ((hsc i).mul_left (hsc i)).eq]
  -- each witness commutes with `B`
  have hMB : ∀ i : M, Commute (i : A) B := fun i => by
    rw [hiB i]; exact ((hsc i).mul_left (hsc i)).mul_left (Commute.refl B)
  obtain ⟨e, he⟩ := hB.exists_isPSup _ hMP
  have hep := he.1
  have heB : Commute e B := by
    have := he.commute hB hMP (a := B) (by rintro _ ⟨i, rfl⟩; exact (hMB i).symm)
      (by rintro _ ⟨i, rfl⟩; rw [hBs]; exact (hMB i).symm)
    exact this.symm
  have hne : ∀ i j : M, i ≠ j → (i : A) ≠ j := fun i j hij h => hij (Subtype.ext h)
  -- `e = RP(x)`
  have hiq : ∀ i : M, (i : A) ≤ₚ q := fun i => by
    rw [ple_iff_mul_left (hMp i) hq.1]
    calc (i : A) * q = s i * s i * (star x * (x * q)) := by
          rw [hiB i, hBdef]; simp only [mul_assoc]
      _ = i := by rw [hq.2.1, hiB i, hBdef]
  have heq : e ≤ₚ q := he.2.2 q hq.1 (by rintro _ ⟨i, rfl⟩; exact hiq i)
  have hxe : x * (1 - e) = 0 := by
    by_contra h
    obtain ⟨g, hg, hg0, hge⟩ := exists_good_orthogonal hEP hep heB h
    have hgM : g ∈ M := hMmax g hg fun y hy _ => by
      have hy : y ≤ₚ e := he.2.1 _ ⟨⟨y, hy⟩, rfl⟩
      have h1 : g * y = 0 := by rw [← hy, ← mul_assoc, hge, zero_mul]
      exact ⟨h1, (mul_eq_zero_comm hg.1 (hMG y ‹_›).1).1 h1⟩
    exact hg0 (by rw [← PLE.mul_left hg.1 hep (he.2.1 _ ⟨⟨g, hgM⟩, rfl⟩), hge])
  have hxe' : x * e = x := by rw [mul_sub, mul_one, sub_eq_zero] at hxe; exact hxe.symm
  have hqe : q ≤ₚ e := hq.le_of_mul_eq hep hxe'
  have heqq : e = q := ple_antisymm hep hq.1 heq hqe
  -- the `f`-family
  set f : M → A := fun i => x * s i * star (x * s i) with hfdef
  have hf' : ∀ i : M, f i = x * (s i * s i) * star x := fun i => by
    rw [hfdef]; dsimp only; rw [star_mul, hs i]; simp only [mul_assoc]
  have hw : ∀ i : M, star (x * s i) * (x * s i) = i := fun i => by
    rw [star_mul, hs i]
    calc s i * star x * (x * s i) = s i * (B * s i) := by rw [hBdef]; simp only [mul_assoc]
      _ = i := by rw [← (hsc i).eq, ← mul_assoc, ← hiB i]
  have hf : ∀ i, IsStarProjection (f i) := fun i => hB.isStarProjection_mul_star (hMp i) (hw i)
  have hfeq : ∀ i : M, SEquiv (i : A) (f i) := fun i => ⟨star (x * s i), by rw [star_star, hw],
    by rw [star_star]⟩
  have hfo : ∀ i j : M, i ≠ j → f i * f j = 0 := fun i j hij => by
    have hij0 : (i : A) * j = 0 := hMR i.property j.property (hne i j hij)
    have key : ∀ z, s i * (star x * (x * (s j * (s j * z)))) = 0 := fun z => by
      have : star x * (x * (s j * (s j * z))) = j * z := by
        rw [← hsB j]; simp only [mul_assoc]
      rw [this, ← hsp i, mul_assoc, ← mul_assoc (i : A), hij0, zero_mul, mul_zero]
    rw [hf' i, hf' j]; simp only [mul_assoc, key, mul_zero]
  have hfP : ∀ p ∈ Set.range f, IsStarProjection p := by rintro _ ⟨i, rfl⟩; exact hf i
  obtain ⟨F, hF⟩ := hB.exists_isPSup _ hfP
  have hfp : ∀ i, f i ≤ₚ p := fun i => by
    change p * f i = f i
    rw [hfdef, ← mul_assoc, ← mul_assoc, hp.mul_eq]
  have hFp : F ≤ₚ p := hF.2.2 p hp.1 (by rintro _ ⟨i, rfl⟩; exact hfp i)
  have hh := isStarProjection_sub hF.1 hp.1 hFp
  -- `(p - F) x = 0`, so `p = F`
  have hfx : ∀ i : M, f i * x = x * i := fun i => by
    rw [hf' i, hiB i, hBdef]; simp only [mul_assoc]
  have hhx : (p - F) * x = 0 := by
    have : (p - F) * x * e = 0 := he.mul_eq_zero_right hB hMP (by
      rintro _ ⟨i, rfl⟩
      rw [mul_assoc, ← hfx, ← mul_assoc, sub_mul, hF.2.1 _ ⟨i, rfl⟩, hfp i, sub_self, zero_mul])
    rwa [mul_assoc, hxe'] at this
  have hpF : p = F := by
    have h0 : (p - F) * p = 0 := hp.mul_eq_zero hhx
    have : p - F = 0 := by
      rw [← PLE.mul_left hh hp.1 (sub_ple hp.1 hFp), h0]
    exact sub_eq_zero.1 this
  refine ⟨M, f, hMp, hf, fun i j hij => hMR i.property j.property (hne i j hij), hfo, hfeq, heqq ▸ he,
    hpF ▸ hF⟩

/-- **Berberian 21.44 / 14.31 (ii)**, continuous case: in a Baer \*-ring with no nonzero abelian
projection, satisfying GC for `~*` and the (weak) EP-axiom, `LP(x) ~* RP(x)` for every `x`. -/
theorem sequiv_lp_rp (hEP : WeakEPAxiom A) (hGC : HasGC A) (hC : NoAbelianProj A) {x p q : A}
    (hp : IsLP x p) (hq : IsRP x q) : SEquiv p q := by
  obtain ⟨M, f, hMp, hf, hMo, hfo, hfeq, hq', hp'⟩ := exists_lp_rp_families hB hEP hp hq
  exact (sequiv_of_isPSup_of_hasGC hB hGC (axiomE_of_weakEP hB hEP) hC hMp hf hMo hfo hfeq hq'
    hp').symm

end BaerStar

end DartLean
