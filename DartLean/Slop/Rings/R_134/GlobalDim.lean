module

public import DartLean.Slop.Rings.R_134.Coords
public import DartLean.Slop.Dimension.GlobalDimensionBounds

@[expose] public section

/-!
# The left global dimension of `RING_000134` is `3`

`R = R_134 = 𝔽₂[c] ⊕ N` with `N = 𝔽₂a ⊕ 𝔽₂b` square-zero, `R ⧸ N ≅ 𝔽₂[c]`, the left action of `R`
on `N` through `𝔽₂[c]` (`c` swaps `a, b`) and the right action through `c ↦ 0`.

**Upper bound.**  Right multiplication by `w = p(c)` with `p(0) = 1` is injective on `R`, and
`x ↦ x a`, `x ↦ x z` (`z = a + b`) give resolutions
`0 → R --·(c²+1)--> R --·a--> N → 0` and `0 → R --·(c+1)--> R --·z--> R z → 0`, so every left ideal
inside `N` (`0`, `R z`, `N`) has `pd ≤ 1` and `R ⧸ N` has `pd ≤ 2`.  For any left ideal `L`, either
`L ⊆ N`, or `toPoly L = (p)` with `p ≠ 0` and `0 → L ∩ N → L → R ⧸ N → 0` (`x ↦ [(toPoly x / p)(c)]`)
gives `pd L ≤ 2`.  Hence `l.gl.dim R ≤ 3`.

**Lower bound.**  `N` is not projective (a splitting `s` of `·a` would give `e = s(a)` with
`e a = a` and `(c² + 1) e = 0`, forcing `e ∈ N`, so `e a = 0`).  So `pd (R ⧸ N) = 2`.  The left
ideal `I₀ = ker (x ↦ (toPoly x)(0)) = R c + N` has `R ⧸ N` as a retract (`[x] ↦ x c`,
`x ↦ [(toPoly x / X)(c)]`), so `pd (R ⧸ I₀) = 3`.
-/

open CategoryTheory CategoryTheory.Limits Polynomial

namespace DartLean

namespace R_134

theorem pdlt_of_ge {C : Type*} [Category C] [Abelian C] {X : C} {n m : ℕ}
    (h : HasProjectiveDimensionLT X n) (hnm : n ≤ m) : HasProjectiveDimensionLT X m := by
  have := h
  exact hasProjectiveDimensionLT_of_ge X n m hnm

theorem pdlt_self (m : ℕ) (hm : 1 ≤ m) :
    HasProjectiveDimensionLT (ModuleCat.of R_134 R_134) m :=
  pdlt_of_ge (projective_iff_hasProjectiveDimensionLT_one.mp
    (inferInstanceAs (Projective (ModuleCat.of R_134 R_134)))) hm

/-! ### Polynomial bookkeeping over `𝔽₂` -/

theorem X_sq_add_one_ne_zero : (X ^ 2 + 1 : (ZMod 2)[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
  simp at this

theorem coeff_zero_X_sq_add_one : (X ^ 2 + 1 : (ZMod 2)[X]).coeff 0 = 1 := by simp

theorem X_add_one_ne_zero : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
  simp at this

theorem coeff_zero_X_add_one : (X + 1 : (ZMod 2)[X]).coeff 0 = 1 := by simp

theorem X_add_one_eq : (X + 1 : (ZMod 2)[X]) = X - C 1 := by
  rw [sub_eq_add_neg, ← C_neg, show (-1 : ZMod 2) = 1 from rfl, C_1]

/-! ### Right multiplication by `p(c)`, `p(0) = 1` -/

theorem mem_N_mul_evalc_of_coeff (p : (ZMod 2)[X]) (hp : p.coeff 0 = 1) {n : R_134}
    (hn : n ∈ N) : n * evalc p = n := by
  rw [mem_N_mul_evalc hn, hp, map_one, one_mul]

/-- Right multiplication by `p(c)` is injective when `p ≠ 0` and `p(0) = 1`. -/
theorem eq_zero_of_mul_evalc_eq_zero {p : (ZMod 2)[X]} (hp0 : p ≠ 0) (hp : p.coeff 0 = 1)
    {y : R_134} (h : y * evalc p = 0) : y = 0 := by
  have h1 : toPoly y * p = 0 := by
    have := congrArg toPoly h
    rwa [map_mul, toPoly_evalc, map_zero] at this
  have hy : toPoly y = 0 := (mul_eq_zero.mp h1).resolve_right hp0
  have hyN := mem_N_of_toPoly_eq_zero hy
  rw [← mem_N_mul_evalc_of_coeff p hp hyN, h]

/-- If `p(0) = 1` and `p ∣ toPoly x`, then `x ∈ R p(c)`. -/
theorem exists_eq_mul_evalc_of_dvd {p : (ZMod 2)[X]} (hp : p.coeff 0 = 1) {x : R_134}
    (h : p ∣ toPoly x) : ∃ y, x = y * evalc p := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨n, hn, hx⟩ := eq_evalc_add_of_mem_N x
  refine ⟨evalc q + n, ?_⟩
  rw [add_mul, mem_N_mul_evalc_of_coeff p hp hn, ← map_mul, mul_comm, ← hq, ← hx]

/-! ### The kernels of `x ↦ x z` and `x ↦ x a` -/

theorem mul_z_eq_zero_iff (x : R_134) : x * z = 0 ↔ (X + 1 : (ZMod 2)[X]) ∣ toPoly x := by
  rw [mul_z, X_add_one_eq, dvd_iff_isRoot, IsRoot, ← χ₁_apply]
  constructor
  · intro h
    rcases DartLean.SemiArtinianCompletion.zmod2_cases (χ₁ x) with h' | h'
    · exact h'
    · rw [h', map_one, one_mul] at h; exact absurd h z_ne_zero
  · intro h; rw [h, map_zero, zero_mul]

theorem evalc_X_sq_add_one_mul_a : evalc (X ^ 2 + 1) * a = 0 := by
  rw [map_add, map_pow, evalc_X, map_one, add_mul, one_mul, pow_two, mul_assoc, c_mul_a, c_mul_b,
    add_self]

theorem mul_a_eq_zero_iff (x : R_134) : x * a = 0 ↔ (X ^ 2 + 1 : (ZMod 2)[X]) ∣ toPoly x := by
  have hmon : (X ^ 2 + 1 : (ZMod 2)[X]).Monic := by
    simpa using (monic_X_pow_add_C (a := (1 : ZMod 2)) (n := 2) (by norm_num))
  rw [mul_N a_mem_N]
  set p := toPoly x
  have hsplit := modByMonic_add_div p (X ^ 2 + 1)
  have hev : evalc p * a = evalc (p %ₘ (X ^ 2 + 1)) * a := by
    conv_lhs => rw [← hsplit]
    rw [mul_comm (X ^ 2 + 1 : (ZMod 2)[X]), map_add, map_mul, add_mul, mul_assoc,
      evalc_X_sq_add_one_mul_a, mul_zero, add_zero]
  rw [hev, ← modByMonic_eq_zero_iff_dvd hmon]
  set r := p %ₘ (X ^ 2 + 1)
  have hdeg : r.degree ≤ 1 := by
    have h := degree_modByMonic_lt p hmon
    have h2 : (X ^ 2 + 1 : (ZMod 2)[X]).degree = 2 := by compute_degree!
    rw [h2] at h
    rcases h' : r.degree with _ | d
    · exact bot_le
    · rw [h'] at h
      have : d < 2 := WithBot.coe_lt_coe.mp h
      exact WithBot.coe_le_coe.mpr (by omega)
  have hr := eq_X_add_C_of_degree_le_one hdeg
  constructor
  · intro h
    rw [hr, map_add, map_mul, evalc_C, evalc_C, evalc_X, add_mul, mul_assoc, c_mul_a] at h
    have hA := congrArg coA h
    have hB := congrArg coB h
    simp only [map_add, coA_algebraMap_mul, coB_algebraMap_mul, coA_a, coA_b, coB_a, coB_b,
      map_zero] at hA hB
    simp only [mul_zero, mul_one, zero_add, add_zero] at hA hB
    rw [hr, hA, hB, C_0, zero_mul, zero_add]
  · intro h; rw [h, map_zero, zero_mul]

/-! ### The modules `N`, `R z` and the left ideals inside `N` -/

theorem z_mem_Nideal : z ∈ Nideal := z_mem_N

/-- `pd (R z) ≤ 1`: `0 → R --·(c+1)--> R --·z--> R z → 0`. -/
theorem hasPDLT_span_z : HasProjectiveDimensionLT (ModuleCat.of R_134 (Ideal.span {z})) 2 := by
  let w : R_134 := evalc (X + 1)
  let C : ShortComplex (ModuleCat.{0} R_134) :=
    { X₁ := ModuleCat.of R_134 R_134
      X₂ := ModuleCat.of R_134 R_134
      X₃ := ModuleCat.of R_134 (Ideal.span {z})
      f := ModuleCat.ofHom (LinearMap.toSpanSingleton R_134 R_134 w)
      g := ModuleCat.ofHom (LinearMap.toSpanSingleton R_134 (Ideal.span {z})
        ⟨z, Ideal.subset_span rfl⟩)
      zero := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
        change x * w * z = 0
        rw [mul_z_eq_zero_iff, map_mul, toPoly_evalc]
        exact dvd_mul_left _ _)) }
  have hC : C.ShortExact := by
    refine ModuleCat.shortComplex_shortExact C ?_ ?_ ?_
    · intro x
      constructor
      · intro hx
        have hx' : x * z = 0 := congrArg Subtype.val hx
        obtain ⟨y, hy⟩ := exists_eq_mul_evalc_of_dvd coeff_zero_X_add_one
          ((mul_z_eq_zero_iff x).mp hx')
        exact ⟨y, hy.symm⟩
      · rintro ⟨y, rfl⟩
        exact congrArg (fun h => h y) (congrArg (fun h => ConcreteCategory.hom h) C.zero)
    · intro x y h
      have h' : x * w = y * w := h
      have := eq_zero_of_mul_evalc_eq_zero X_add_one_ne_zero coeff_zero_X_add_one
        (show (x - y) * w = 0 by rw [sub_mul, h', sub_self])
      exact sub_eq_zero.mp this
    · rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      exact ⟨r, rfl⟩
  have h₁ : HasProjectiveDimensionLT C.X₁ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      (inferInstanceAs (Projective (ModuleCat.of R_134 R_134)))
  have h₂ : HasProjectiveDimensionLT C.X₂ 2 := pdlt_self 2 (by norm_num)
  exact hC.hasProjectiveDimensionLT_X₃ 1 h₁ h₂

theorem mem_Nideal_iff_exists_mul_a (n : R_134) : n ∈ Nideal ↔ ∃ x, x * a = n := by
  constructor
  · rintro ⟨α, β, rfl⟩
    refine ⟨algebraMap (ZMod 2) R_134 α + algebraMap (ZMod 2) R_134 β * c, ?_⟩
    rw [add_mul, mul_assoc, c_mul_a]
  · rintro ⟨x, rfl⟩
    exact mul_mem_N x a_mem_N

/-- The resolution `0 → R --·(c²+1)--> R --·a--> N → 0`. -/
noncomputable def NComplex : ShortComplex (ModuleCat.{0} R_134) where
  X₁ := ModuleCat.of R_134 R_134
  X₂ := ModuleCat.of R_134 R_134
  X₃ := ModuleCat.of R_134 Nideal
  f := ModuleCat.ofHom (LinearMap.toSpanSingleton R_134 R_134 (evalc (X ^ 2 + 1)))
  g := ModuleCat.ofHom (LinearMap.toSpanSingleton R_134 Nideal ⟨a, a_mem_N⟩)
  zero := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
    change x * evalc (X ^ 2 + 1) * a = 0
    rw [mul_a_eq_zero_iff, map_mul, toPoly_evalc]
    exact dvd_mul_left _ _))

theorem NComplex_shortExact : NComplex.ShortExact := by
  refine ModuleCat.shortComplex_shortExact NComplex ?_ ?_ ?_
  · intro (x : R_134)
    constructor
    · intro hx
      have hx' : x * a = 0 := congrArg Subtype.val hx
      obtain ⟨y, hy⟩ := exists_eq_mul_evalc_of_dvd coeff_zero_X_sq_add_one
        ((mul_a_eq_zero_iff x).mp hx')
      exact ⟨y, hy.symm⟩
    · rintro ⟨y, rfl⟩
      exact congrArg (fun h => h y) (congrArg (fun h => ConcreteCategory.hom h) NComplex.zero)
  · intro (x : R_134) (y : R_134) h
    have h' : x * evalc (X ^ 2 + 1) = y * evalc (X ^ 2 + 1) := h
    have := eq_zero_of_mul_evalc_eq_zero X_sq_add_one_ne_zero coeff_zero_X_sq_add_one
      (show (x - y) * evalc (X ^ 2 + 1) = 0 by rw [sub_mul, h', sub_self])
    exact sub_eq_zero.mp this
  · rintro ⟨n, hn⟩
    obtain ⟨x, rfl⟩ := (mem_Nideal_iff_exists_mul_a n).mp hn
    exact ⟨x, rfl⟩

/-- `pd N ≤ 1`. -/
theorem hasPDLT_Nideal : HasProjectiveDimensionLT (ModuleCat.of R_134 Nideal) 2 := by
  have h₁ : HasProjectiveDimensionLT NComplex.X₁ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      (inferInstanceAs (Projective (ModuleCat.of R_134 R_134)))
  have h₂ : HasProjectiveDimensionLT NComplex.X₂ 2 := pdlt_self 2 (by norm_num)
  exact NComplex_shortExact.hasProjectiveDimensionLT_X₃ 1 h₁ h₂

/-- The left ideals inside `N` are `0`, `R z` and `N`. -/
theorem eq_of_le_Nideal {L : Ideal R_134} (hL : L ≤ Nideal) :
    L = ⊥ ∨ L = Ideal.span {z} ∨ L = Nideal := by
  by_cases hab : a ∈ L ∨ b ∈ L
  · right; right
    have ha : a ∈ L := hab.elim id fun hb => by
      have := L.smul_mem c hb; rwa [smul_eq_mul, c_mul_b] at this
    have hb : b ∈ L := by
      have := L.smul_mem c ha; rwa [smul_eq_mul, c_mul_a] at this
    refine le_antisymm hL ?_
    rw [Nideal_eq_span, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact ha
    · exact hb
  · simp only [not_or] at hab
    have hsub : ∀ x ∈ L, x = 0 ∨ x = z := by
      intro x hx
      have := N_subset (hL hx)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with h | h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ hx) hab.1
      · exact absurd (h ▸ hx) hab.2
      · exact Or.inr h
    by_cases hz : z ∈ L
    · right; left
      refine le_antisymm (fun x hx => ?_) ((Ideal.span_le).mpr (by simpa using hz))
      rcases hsub x hx with rfl | rfl
      · exact zero_mem _
      · exact Ideal.subset_span rfl
    · left
      rw [eq_bot_iff]
      intro x hx
      rcases hsub x hx with rfl | rfl
      · exact (Submodule.mem_bot _).mpr rfl
      · exact absurd hx hz

theorem hasPDLT_of_le_Nideal {L : Ideal R_134} (hL : L ≤ Nideal) :
    HasProjectiveDimensionLT (ModuleCat.of R_134 L) 2 := by
  rcases eq_of_le_Nideal hL with rfl | rfl | rfl
  · have : IsZero (ModuleCat.of R_134 (⊥ : Ideal R_134)) :=
      ModuleCat.isZero_of_subsingleton _
    exact pdlt_of_ge this.hasProjectiveDimensionLT_zero (by norm_num)
  · exact hasPDLT_span_z
  · exact hasPDLT_Nideal

/-- `pd (R ⧸ N) ≤ 2`. -/
theorem hasPDLT_quot_Nideal :
    HasProjectiveDimensionLT (ModuleCat.of R_134 (R_134 ⧸ Nideal)) 3 := by
  have h₂ : HasProjectiveDimensionLT (idealShortComplex Nideal).X₂ 3 := pdlt_self 3 (by norm_num)
  exact (idealShortComplex_shortExact Nideal).hasProjectiveDimensionLT_X₃ 2 hasPDLT_Nideal h₂

/-! ### Dividing by a polynomial: `x ↦ [(toPoly x / p)(c)]` -/

theorem mk_evalc_toPoly (x : R_134) :
    (Submodule.Quotient.mk (evalc (toPoly x)) : R_134 ⧸ Nideal) = Submodule.Quotient.mk x := by
  rw [Submodule.Quotient.eq]
  have := Nideal.neg_mem (sub_evalc_mem_N x)
  rwa [neg_sub] at this

theorem mul_div_toPoly {p : (ZMod 2)[X]} (hp : p ≠ 0) {x : R_134} (h : p ∣ toPoly x) :
    p * (toPoly x / p) = toPoly x :=
  EuclideanDomain.mul_div_cancel' hp h

theorem toPoly_div_eq {p : (ZMod 2)[X]} (hp : p ≠ 0) {x : R_134} (h : p ∣ toPoly x)
    {s : (ZMod 2)[X]} (hs : toPoly x = p * s) : toPoly x / p = s :=
  mul_left_cancel₀ hp (by rw [mul_div_toPoly hp h, hs])

/-- For a left ideal `L` whose `toPoly`-image is divisible by `p ≠ 0`, the left-linear map
`L → R ⧸ N`, `x ↦ [(toPoly x / p)(c)]`. -/
noncomputable def divMap (p : (ZMod 2)[X]) (hp : p ≠ 0) (L : Ideal R_134)
    (hL : ∀ x ∈ L, p ∣ toPoly x) : L →ₗ[R_134] R_134 ⧸ Nideal where
  toFun x := Submodule.Quotient.mk (evalc (toPoly (x : R_134) / p))
  map_add' x y := by
    have hxy := hL _ (x + y).property
    rw [Submodule.coe_add] at hxy
    rw [← Submodule.Quotient.mk_add, ← map_add, Submodule.coe_add,
      toPoly_div_eq hp hxy (s := toPoly (x : R_134) / p + toPoly (y : R_134) / p)]
    rw [mul_add, mul_div_toPoly hp (hL _ x.property), mul_div_toPoly hp (hL _ y.property), map_add]
  map_smul' r x := by
    have hrx := hL _ (r • x).property
    rw [Submodule.coe_smul, smul_eq_mul] at hrx
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.coe_smul,
      smul_eq_mul, toPoly_div_eq hp hrx (s := toPoly r * (toPoly (x : R_134) / p))]
    · rw [map_mul, Submodule.Quotient.eq, ← sub_mul]
      have := Nideal.neg_mem (sub_evalc_mem_N r)
      rw [neg_sub] at this
      exact mem_N_mul this _
    · rw [map_mul]
      nth_rewrite 1 [← mul_div_toPoly hp (hL _ x.property)]
      ring

theorem divMap_apply {p : (ZMod 2)[X]} (hp : p ≠ 0) {L : Ideal R_134}
    (hL : ∀ x ∈ L, p ∣ toPoly x) (x : L) {s : (ZMod 2)[X]} (hs : toPoly (x : R_134) = p * s) :
    divMap p hp L hL x = Submodule.Quotient.mk (evalc s) := by
  change Submodule.Quotient.mk (evalc (toPoly (x : R_134) / p)) = _
  rw [toPoly_div_eq hp (hL _ x.property) hs]

/-! ### The upper bound -/

/-- **Every left ideal of `R_134` has projective dimension `≤ 2`.** -/
theorem hasPDLT_ideal (L : Ideal R_134) : HasProjectiveDimensionLT (ModuleCat.of R_134 L) 3 := by
  classical
  let P : Ideal (ZMod 2)[X] := L.map toPoly
  by_cases hP : Submodule.IsPrincipal.generator P = 0
  · have hLN : L ≤ Nideal := fun x hx => by
      have hx' : toPoly x ∈ P := Ideal.mem_map_of_mem _ hx
      rw [← Submodule.IsPrincipal.span_singleton_generator P, hP] at hx'
      exact mem_N_of_toPoly_eq_zero (by simpa using hx')
    exact pdlt_of_ge (hasPDLT_of_le_Nideal hLN) (by norm_num)
  set p := Submodule.IsPrincipal.generator P
  have hL : ∀ x ∈ L, p ∣ toPoly x := fun x hx =>
    (Submodule.IsPrincipal.mem_iff_generator_dvd P).mp (Ideal.mem_map_of_mem _ hx)
  obtain ⟨x₀, hx₀L, hx₀⟩ := (Ideal.mem_map_iff_of_surjective toPoly toPoly_surjective).mp
    (Submodule.IsPrincipal.generator_mem P)
  let C : ShortComplex (ModuleCat.{0} R_134) :=
    { X₁ := ModuleCat.of R_134 ↥(L ⊓ Nideal)
      X₂ := ModuleCat.of R_134 L
      X₃ := ModuleCat.of R_134 (R_134 ⧸ Nideal)
      f := ModuleCat.ofHom (Submodule.inclusion inf_le_left)
      g := ModuleCat.ofHom (divMap p hP L hL)
      zero := by
        ext x
        change divMap p hP L hL ⟨x.val, x.property.1⟩ = 0
        rw [divMap_apply hP hL _ (s := 0)]
        · simp
        · rw [mul_zero]; exact toPoly_eq_zero_of_mem_N x.property.2 }
  have hC : C.ShortExact := by
    refine ModuleCat.shortComplex_shortExact C ?_ ?_ ?_
    · intro x
      constructor
      · intro hx
        obtain ⟨s, hs⟩ := hL x.val x.property
        have h0 : divMap p hP L hL x = 0 := hx
        rw [divMap_apply hP hL x hs, Submodule.Quotient.mk_eq_zero] at h0
        have hs0 : s = 0 := by
          have := toPoly_eq_zero_of_mem_N h0
          rwa [toPoly_evalc] at this
        refine ⟨⟨x.val, x.property, mem_N_of_toPoly_eq_zero ?_⟩, rfl⟩
        rw [hs, hs0, mul_zero]
      · rintro ⟨y, rfl⟩
        exact congrArg (fun h => h y) (congrArg (fun h => ConcreteCategory.hom h) C.zero)
    · intro x y h
      exact Subtype.ext (congrArg Subtype.val h :)
    · intro q
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective Nideal q
      refine ⟨⟨r * x₀, L.mul_mem_left r hx₀L⟩, ?_⟩
      change divMap p hP L hL ⟨r * x₀, _⟩ = _
      rw [divMap_apply hP hL _ (s := toPoly r), mk_evalc_toPoly]
      change toPoly (r * x₀) = _
      rw [map_mul, hx₀, mul_comm]
  have h₁ : HasProjectiveDimensionLT C.X₁ 3 :=
    pdlt_of_ge (hasPDLT_of_le_Nideal (L := L ⊓ Nideal) inf_le_right) (by norm_num)
  exact hC.hasProjectiveDimensionLT_X₂ 3 h₁ hasPDLT_quot_Nideal

theorem globalDimension_le_three : globalDimension.{0} R_134 ≤ ((3 : ℕ) : WithBot ℕ∞) :=
  globalDimension_le_succ_of_forall_ideal R_134 2 hasPDLT_ideal

/-! ### The lower bound -/

/-- **`N` is not a projective left `R_134`-module.** -/
theorem not_projective_Nideal : ¬ Module.Projective R_134 Nideal := by
  intro hproj
  let g : R_134 →ₗ[R_134] Nideal := LinearMap.toSpanSingleton R_134 Nideal ⟨a, a_mem_N⟩
  have hg : Function.Surjective g := by
    rintro ⟨n, hn⟩
    obtain ⟨x, rfl⟩ := (mem_Nideal_iff_exists_mul_a n).mp hn
    exact ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  set e := s ⟨a, a_mem_N⟩
  have hea : e * a = a := congrArg Subtype.val (LinearMap.congr_fun hs ⟨a, a_mem_N⟩)
  have h0 : evalc (X ^ 2 + 1) * e = 0 := by
    have : (evalc (X ^ 2 + 1) • (⟨a, a_mem_N⟩ : Nideal)) = 0 := by
      apply Subtype.ext
      change evalc (X ^ 2 + 1) * a = 0
      exact evalc_X_sq_add_one_mul_a
    have := congrArg s this
    rwa [map_smul, map_zero, smul_eq_mul] at this
  have he : toPoly e = 0 := by
    have := congrArg toPoly h0
    rw [map_mul, toPoly_evalc, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left X_sq_add_one_ne_zero
  have := N_mul_N (mem_N_of_toPoly_eq_zero he) a_mem_N
  rw [hea] at this
  exact a_ne_zero this

/-- The left ideal `I₀ = R c + N` of elements with `(toPoly x)(0) = 0`. -/
noncomputable def I₀ : Ideal R_134 := RingHom.ker χ₀

theorem mem_I₀ {x : R_134} : x ∈ I₀ ↔ (toPoly x).coeff 0 = 0 := by
  rw [I₀, RingHom.mem_ker, χ₀_apply]

/-- `R ⧸ N` is a retract of `I₀`. -/
noncomputable def retractI₀ :
    Retract (ModuleCat.of R_134 (R_134 ⧸ Nideal)) (ModuleCat.of R_134 I₀) := by
  have hc : c ∈ I₀ := mem_I₀.mpr (by simp)
  have hker : Nideal ≤ LinearMap.ker (LinearMap.toSpanSingleton R_134 I₀ ⟨c, hc⟩) := by
    intro n hn
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change n * c = 0
    rw [N_mul' hn, χ₀_c, map_zero, zero_mul]
  have hL : ∀ x ∈ I₀, (X : (ZMod 2)[X]) ∣ toPoly x := fun x hx => X_dvd_iff.mpr (mem_I₀.mp hx)
  exact
    { i := ModuleCat.ofHom (Nideal.liftQ _ hker)
      r := ModuleCat.ofHom (divMap X X_ne_zero I₀ hL)
      retract := ModuleCat.hom_ext (LinearMap.ext fun q => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Nideal q
        change divMap X X_ne_zero I₀ hL ⟨x * c, _⟩ = Submodule.Quotient.mk x
        rw [divMap_apply X_ne_zero hL _ (s := toPoly x), mk_evalc_toPoly]
        change toPoly (x * c) = _
        rw [map_mul, toPoly_c, mul_comm]) }

theorem not_hasPDLT_quot_I₀ :
    ¬ HasProjectiveDimensionLT (ModuleCat.of R_134 (R_134 ⧸ I₀)) 3 := by
  intro h
  have h₂ : HasProjectiveDimensionLT (idealShortComplex I₀).X₂ 2 := pdlt_self 2 (by norm_num)
  have hI : HasProjectiveDimensionLT (ModuleCat.of R_134 I₀) 2 :=
    (idealShortComplex_shortExact I₀).hasProjectiveDimensionLT_X₁ 2 h₂ h
  have hQ : HasProjectiveDimensionLT (ModuleCat.of R_134 (R_134 ⧸ Nideal)) 2 :=
    retractI₀.hasProjectiveDimensionLT 2
  exact not_projective_Nideal (projective_of_hasProjectiveDimensionLE_quotient Nideal hQ)

theorem not_globalDimension_le_two : ¬ globalDimension.{0} R_134 ≤ ((2 : ℕ) : WithBot ℕ∞) :=
  fun h => not_hasPDLT_quot_I₀ ((globalDimension_le_iff R_134 2).mp h _)

end R_134

end DartLean
