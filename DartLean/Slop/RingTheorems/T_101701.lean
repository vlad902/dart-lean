module

public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingTheorems.T_200
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

universe u

namespace DartLean

/-! # `T_101701` — ACC annihilator ∧ CS ∧ McCoy (all on the left) ⟹ quasi-continuous (left)

**Citation:** none.  No published source is known; the proof is this project's own.
Mazurek–Nielsen–Ziembowski, *Commuting idempotents, square-free modules, and the exchange
property*, J. Algebra 444 (2015), Prop. 5.4, is the module-theoretic ancestor of step 3, but it
needs square-freeness of a module rather than the McCoy hypothesis.

**Proof.**  Left CS is `IsCSRing`; it remains to show that for idempotents `e, f` with
`Re ∩ Rf = 0` the left ideal `Re + Rf` is a summand of `R`.
1. *(McCoy, `eq_zero_of_mono`.)*  If `h` is idempotent and `x ↦ x a (1 - h)` is injective on `Rh`,
   then `h = 0`.  With `c = h a (1 - h)` (so `h c = c = c (1 - h)`, `c² = 0`) the polynomials
   `F = h - c t`, `G = (1 - h) + c t` satisfy `F G = 0`; a constant `r ≠ 0` with `r G = 0` has
   `r = r h` and `r c = 0`, hence `r = 0` by injectivity, unless `F = 0`, i.e. `h = 0`.
2. *(CS ∧ McCoy, `eq_bot_of_cs_mccoy`.)*  If `U` is a left ideal, `c ∈ R`, `x ↦ x c` is injective
   on `U` and `U ∩ Uc = 0`, then `U = 0` (the left regular module is "square free").  Take a
   summand `Ra` in which `U` is essential and put `w = a + c (1 - a)`.  The left ideal `G = U w`
   (the graph of `x ↦ x c (1 - a)` on `U`) meets both `Ra` and `R(1 - a)` trivially.  A CS hull
   `Rh` of `G` therefore also meets both trivially, so `x ↦ x a (1 - h)` is injective on `Rh`,
   and step 1 gives `h = 0`, so `G = 0`, so `U = 0`.
3. *(`exists_mem_ann_efe`.)*  If `Re ∩ Rf = 0` then every nonzero left ideal `J` contains a
   nonzero `j` with `j e f e = 0`: either `j e = 0` for some `j`, or `J e ≠ 0` and step 2 (with
   `U = J e`, `c = f`) gives `i = j e ≠ 0` with `i f = 0`.
4. *(ACC annihilator, `isNilpotent_of_forall_exists_mem_ann`.)*  So `z = e f e` is nilpotent:
   the chain `l.ann(zⁿ)` stabilises, and `R zⁿ ≠ 0` would contain `r zⁿ ≠ 0` with
   `r zⁿ⁺¹ = 0`.  Hence `e f` is nilpotent.
5. *(`exists_isCompl_of_isNilpotent`.)*  If `e f` is nilpotent then, with `s = (1 - e f)⁻¹`,
   the element `g = s e + f s - f s e - s e f` lies in `Re + Rf` and satisfies `e g = e`,
   `f g = f`; thus `x ↦ x g` is a projection of `R` onto `Re + Rf`. -/

namespace ACCCSMcCoyQC

open Polynomial

variable {R : Type u} [Ring R]

/-- **Step 1.**  In a left McCoy ring there is no nonzero idempotent `h` with a monomorphism
`Rh → R (1 - h)`, `x ↦ x a (1 - h)`. -/
theorem eq_zero_of_mono (hMc : P_156.left R) {h : R} (hh : h * h = h) (a : R)
    (hinj : ∀ x : R, x * h = x → x * a * (1 - h) = 0 → x = 0) : h = 0 := by
  by_contra h0
  set c : R := h * a * (1 - h) with hc
  have h1h : (1 - h) * (1 - h) = 1 - h := by noncomm_ring; rw [hh]; abel
  have hhc : h * c = c := by
    rw [hc, ← mul_assoc, ← mul_assoc, hh]
  have hch : c * (1 - h) = c := by
    rw [hc, mul_assoc, h1h]
  have hcc : c * c = 0 := by
    have : (1 - h) * h = 0 := by noncomm_ring; rw [hh]; abel
    calc c * c = h * a * ((1 - h) * h) * a * (1 - h) := by rw [hc]; noncomm_ring
      _ = 0 := by rw [this]; simp
  have hF : (C h - monomial 1 c : R[X]) ≠ 0 := by
    intro hF
    exact h0 (by simpa using congrArg (fun p : R[X] => p.coeff 0) hF)
  have hFG : (C h - monomial 1 c : R[X]) * (C (1 - h) + monomial 1 c) = 0 := by
    have e1 : (C h : R[X]) * C (1 - h) = 0 := by
      rw [← C_mul]
      have : h * (1 - h) = 0 := by rw [mul_sub, mul_one, hh, sub_self]
      rw [this, C_0]
    have e2 : (C h : R[X]) * monomial 1 c = monomial 1 c := by
      rw [C_mul_monomial, hhc]
    have e3 : (monomial 1 c : R[X]) * C (1 - h) = monomial 1 c := by
      rw [monomial_mul_C, hch]
    have e4 : (monomial 1 c : R[X]) * monomial 1 c = 0 := by
      rw [monomial_mul_monomial, hcc, monomial_zero_right]
    rw [sub_mul, mul_add, mul_add, e1, e2, e3, e4]
    abel
  by_cases h1 : (1 - h) = 0
  · exact h0 (hinj h hh (by rw [h1, mul_zero]))
  have hG : (C (1 - h) + monomial 1 c : R[X]) ≠ 0 := by
    intro hG
    exact h1 (by simpa using congrArg (fun p : R[X] => p.coeff 0) hG)
  obtain ⟨r, hr0, hrG⟩ := hMc _ _ hF hG hFG
  have hr0' : r * (1 - h) = 0 := by
    have := congrArg (fun p : R[X] => p.coeff 0) hrG
    simpa [coeff_C_mul, coeff_add, coeff_C, coeff_monomial] using this
  have hr1' : r * c = 0 := by
    have := congrArg (fun p : R[X] => p.coeff 1) hrG
    rw [coeff_C_mul, coeff_add, coeff_C, coeff_monomial] at this
    simpa using this
  have hrh : r * h = r := by
    rw [mul_sub, mul_one, sub_eq_zero] at hr0'
    exact hr0'.symm
  apply hr0
  refine hinj r hrh ?_
  calc r * a * (1 - h) = r * h * a * (1 - h) := by rw [hrh]
    _ = r * c := by rw [hc]; noncomm_ring
    _ = 0 := hr1'

/-- **Step 2.**  In a left CS, left McCoy ring, a left ideal `U` on which `x ↦ x c` is injective
and with `U ∩ Uc = 0` is zero. -/
theorem eq_bot_of_cs_mccoy (hCS : IsCSRing R) (hMc : P_156.left R) (U : Ideal R) (c : R)
    (hinj : ∀ u ∈ U, u * c = 0 → u = 0)
    (hdisj : ∀ u ∈ U, ∀ v ∈ U, u = v * c → u = 0) : U = ⊥ := by
  by_contra hU
  obtain ⟨A, ⟨A', hAA'⟩, hUA⟩ := hCS U
  obtain ⟨a, haA, ha⟩ := T_200.exists_idem_of_isCompl hAA'
  have haa : a * a = a := ha a haA
  have hAmem : ∀ x, x * a = x → x ∈ A := fun x hx => hx ▸ A.mul_mem_left x haA
  have hUa : ∀ u ∈ U, u * a = u := fun u hu => ha u (hUA.le hu)
  -- `Uc` meets `A` trivially.
  have hA1 : ∀ u ∈ U, u * c * a = u * c → u = 0 := by
    intro u hu hua
    by_contra hu0
    have huc : u * c ≠ 0 := fun h => hu0 (hinj u hu h)
    obtain ⟨r, hr0, hrU⟩ := exists_smul_mem_of_isEssentialIn hUA (hAmem _ hua) huc
    apply hr0
    exact hdisj _ hrU (r * u) (U.mul_mem_left r hu) (by simp [smul_eq_mul, mul_assoc])
  set w : R := a + c * (1 - a) with hw
  have hwa : w * a = a := by
    have : (1 - a) * a = 0 := by rw [sub_mul, one_mul, haa, sub_self]
    rw [hw, add_mul, mul_assoc, this, mul_zero, add_zero, haa]
  have huw : ∀ u ∈ U, u * w * a = u := fun u hu => by rw [mul_assoc, hwa, hUa u hu]
  let G : Ideal R := Submodule.map (LinearMap.toSpanSingleton R R w) U
  have hGmem : ∀ z, z ∈ G ↔ ∃ u ∈ U, u * w = z := by
    intro z
    simp [G, Submodule.mem_map]
  obtain ⟨H, ⟨H', hHH'⟩, hGH⟩ := hCS G
  obtain ⟨h, hhH, hh⟩ := T_200.exists_idem_of_isCompl hHH'
  have hhh : h * h = h := hh h hhH
  have hGA : ∀ u ∈ U, u * w * a = u * w → u = 0 := by
    intro u hu h1
    rw [huw u hu] at h1
    apply hA1 u hu
    have h2 : u * w = u + (u * c - u * c * a) := by
      rw [hw, mul_add, ← mul_assoc, hUa u hu, mul_sub, mul_one]
    have h3 : u * c - u * c * a = 0 := by
      have := h1.trans h2
      simpa using this
    exact (sub_eq_zero.mp h3).symm
  have hGC : ∀ u ∈ U, u * w * a = 0 → u = 0 := fun u hu h => by
    rw [huw u hu] at h; exact h
  have hH_A : ∀ y, y * h = y → y * a = y → y = 0 := by
    intro y hyh hya
    by_contra hy0
    have hyH : y ∈ H := hyh ▸ H.mul_mem_left y hhH
    obtain ⟨r, hr0, hrG⟩ := exists_smul_mem_of_isEssentialIn hGH hyH hy0
    obtain ⟨u, hu, hu'⟩ := (hGmem _).mp hrG
    apply hr0
    have hra : (r • y) * a = r • y := by simp [smul_eq_mul, mul_assoc, hya]
    rw [← hu'] at hra ⊢
    rw [hGA u hu hra, zero_mul]
  have hH_C : ∀ y, y * h = y → y * a = 0 → y = 0 := by
    intro y hyh hya
    by_contra hy0
    have hyH : y ∈ H := hyh ▸ H.mul_mem_left y hhH
    obtain ⟨r, hr0, hrG⟩ := exists_smul_mem_of_isEssentialIn hGH hyH hy0
    obtain ⟨u, hu, hu'⟩ := (hGmem _).mp hrG
    apply hr0
    have hra : (r • y) * a = 0 := by simp [smul_eq_mul, mul_assoc, hya]
    rw [← hu'] at hra ⊢
    rw [hGC u hu hra, zero_mul]
  have hmono : ∀ x, x * h = x → x * a * (1 - h) = 0 → x = 0 := by
    intro x hxh hxa
    have h1 : x * a * h = x * a := by
      rw [mul_sub, mul_one, sub_eq_zero] at hxa
      exact hxa.symm
    have h2 : x * a = 0 := hH_A (x * a) h1 (by rw [mul_assoc, haa])
    exact hH_C x hxh h2
  have h0 : h = 0 := eq_zero_of_mono hMc hhh a hmono
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).mp hU
  have hGu : u * w ∈ G := (hGmem _).mpr ⟨u, hu, rfl⟩
  have hHu : u * w ∈ H := hGH.le hGu
  have hne : u * w ≠ 0 := fun h' => hu0 (by rw [← huw u hu, h', zero_mul])
  apply hne
  have := hh _ hHu
  rw [h0, mul_zero] at this
  exact this.symm

/-- **Step 3.**  In a left CS, left McCoy ring, if `Re ∩ Rf = 0` then every nonzero left ideal
contains a nonzero `j` with `j (e f e) = 0`. -/
theorem exists_mem_ann_efe (hCS : IsCSRing R) (hMc : P_156.left R) {e f : R} (he : e * e = e)
    (hf : f * f = f) (hef : ∀ x, x * e = x → x * f = x → x = 0) (J : Ideal R) (hJ : J ≠ ⊥) :
    ∃ j ∈ J, j ≠ 0 ∧ j * (e * f * e) = 0 := by
  obtain ⟨j0, hj0, hj00⟩ := (Submodule.ne_bot_iff J).mp hJ
  by_cases hcase : ∃ j ∈ J, j ≠ 0 ∧ j * e = 0
  · obtain ⟨j, hj, hj0, hje⟩ := hcase
    exact ⟨j, hj, hj0, by rw [← mul_assoc, ← mul_assoc, hje, zero_mul, zero_mul]⟩
  · push Not at hcase
    by_contra hnone
    push Not at hnone
    let I : Ideal R := Submodule.map (LinearMap.toSpanSingleton R R e) J
    have hImem : ∀ z, z ∈ I ↔ ∃ j ∈ J, j * e = z := by
      intro z
      simp [I, Submodule.mem_map]
    have hIbot : I = ⊥ := by
      refine eq_bot_of_cs_mccoy hCS hMc I f ?_ ?_
      · intro i hi hif
        obtain ⟨j, hj, rfl⟩ := (hImem i).mp hi
        by_contra hne
        have hj0 : j ≠ 0 := fun h => hne (by rw [h, zero_mul])
        exact hnone j hj hj0 (by rw [← mul_assoc, ← mul_assoc, hif, zero_mul])
      · intro x hx y hy hxy
        obtain ⟨j, hj, rfl⟩ := (hImem x).mp hx
        refine hef _ (by rw [mul_assoc, he]) ?_
        rw [hxy, mul_assoc, hf]
    have : j0 * e ∈ I := (hImem _).mpr ⟨j0, hj0, rfl⟩
    rw [hIbot, Submodule.mem_bot] at this
    exact hcase j0 hj0 hj00 this

/-- **Step 4.**  Under ACC on left annihilators, an element `z` such that every nonzero left
ideal contains a nonzero left annihilator of `z` is nilpotent. -/
theorem isNilpotent_of_forall_exists_mem_ann (hACC : P_89.left R) (z : R)
    (hz : ∀ J : Ideal R, J ≠ ⊥ → ∃ j ∈ J, j ≠ 0 ∧ j * z = 0) : IsNilpotent z := by
  by_contra hn
  have hpow : ∀ n : ℕ, z ^ n ≠ 0 := fun n h => hn ⟨n, h⟩
  have hACC' : ∀ f : ℕ → Set R, (∀ n, ∃ X : Set R, f n = {a : R | ∀ x ∈ X, a * x = 0}) →
      (∀ n, f n ⊆ f (n + 1)) → ∃ n, f (n + 1) ⊆ f n := hACC
  obtain ⟨n, hn'⟩ := hACC' (fun n => {a : R | a * z ^ n = 0})
    (fun n => ⟨{z ^ n}, by ext a; simp⟩)
    (fun n a ha => by
      simp only [Set.mem_ofPred_eq] at ha ⊢
      rw [pow_succ, ← mul_assoc, ha, zero_mul])
  obtain ⟨j, hj, hj0, hjz⟩ := hz (Ideal.span {z ^ n}) (by
    intro h
    exact hpow n (by simpa using (Ideal.span_singleton_eq_bot.mp h)))
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hj
  apply hj0
  have : r ∈ {a : R | a * z ^ (n + 1) = 0} := by
    simp only [Set.mem_ofPred_eq]
    rw [pow_succ, ← mul_assoc]
    exact hjz
  exact hn' this

/-- `(e f e)ⁿ⁺¹ = (e f)ⁿ⁺¹ e` for an idempotent `e`. -/
theorem pow_efe {e f : R} (he : e * e = e) (n : ℕ) :
    (e * f * e) ^ (n + 1) = (e * f) ^ (n + 1) * e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ (e * f) (n + 1)]
    calc (e * f) ^ (n + 1) * e * (e * f * e)
        = (e * f) ^ (n + 1) * (e * e) * f * e := by noncomm_ring
      _ = (e * f) ^ (n + 1) * (e * f) * e := by rw [he]; noncomm_ring

/-- If `e f e` is nilpotent then so is `e f`. -/
theorem isNilpotent_mul_of_isNilpotent_efe {e f : R} (he : e * e = e)
    (hn : IsNilpotent (e * f * e)) : IsNilpotent (e * f) := by
  obtain ⟨n, hn⟩ := hn
  refine ⟨n + 2, ?_⟩
  have h1 : (e * f) ^ (n + 2) = (e * f * e) ^ (n + 1) * f := by
    rw [pow_succ (e * f) (n + 1), pow_efe he n]
    noncomm_ring
  rw [h1, pow_succ, hn, zero_mul, zero_mul]

/-- **Step 5.**  If `e f` is nilpotent, then `Re + Rf` is a direct summand of `R`. -/
theorem exists_isCompl_of_isNilpotent {e f : R} (he : e * e = e) (hf : f * f = f)
    (hn : IsNilpotent (e * f)) :
    ∃ p : Submodule R R, IsCompl (Ideal.span {e} ⊔ Ideal.span {f}) p := by
  obtain ⟨s, hs1, hs2⟩ : ∃ s : R, (1 - e * f) * s = 1 ∧ s * (1 - e * f) = 1 := by
    obtain ⟨u, hu⟩ := hn.isUnit_one_sub
    exact ⟨↑u⁻¹, by rw [← hu]; exact u.mul_inv, by rw [← hu]; exact u.inv_mul⟩
  have h1 : e * f * s = s - 1 := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add] at hs1
    rw [eq_sub_iff_add_eq, add_comm, ← hs1]
  have h2 : s * (e * f) = s - 1 := by
    rw [mul_sub, mul_one, sub_eq_iff_eq_add] at hs2
    rw [eq_sub_iff_add_eq, add_comm, ← hs2]
  have hsef : s * e * f = s - 1 := by rw [mul_assoc]; exact h2
  have hs : s = 1 + e * f * s := by rw [h1]; abel
  have hes : e * s = e + (s - 1) := by
    calc e * s = e * (1 + e * f * s) := by rw [← hs]
      _ = e + (e * e) * f * s := by noncomm_ring
      _ = e + (s - 1) := by rw [he, h1]
  have hfs : (1 + f * s * e) * f = f * s := by
    calc (1 + f * s * e) * f = f + f * (s * e * f) := by noncomm_ring
      _ = f * s := by rw [hsef]; noncomm_ring
  set g : R := s * e + f * s - f * s * e - s * e * f with hg
  have heg : e * g = e := by
    have h3 : (e + (s - 1)) * e * f = s - 1 := by
      calc (e + (s - 1)) * e * f = (e * e) * f + (s * e * f) - e * f := by noncomm_ring
        _ = s - 1 := by rw [he, hsef]; abel
    calc e * g = (e * s) * e + (e * f * s) - (e * f * s) * e - ((e * s) * e) * f := by
          rw [hg]; noncomm_ring
      _ = (e + (s - 1)) * e + (s - 1) - (s - 1) * e - (s - 1) := by rw [hes, h1, h3]
      _ = e := by rw [add_mul, he]; noncomm_ring
  have hfg : f * g = f := by
    calc f * g = f * s * e + (f * f) * s - (f * f) * s * e - f * (s * e * f) := by
          rw [hg]; noncomm_ring
      _ = f := by rw [hf, hsef]; noncomm_ring
  have hgN : g ∈ Ideal.span {e} ⊔ Ideal.span {f} := by
    have : g = (s - f * s) * e + (1 + f * s * e - s * e) * f := by
      rw [sub_mul (1 + f * s * e), hfs, hg]; noncomm_ring
    rw [this]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩)
      (Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩)
  set N : Ideal R := Ideal.span {e} ⊔ Ideal.span {f} with hNdef
  have hN : ∀ x ∈ N, x * g = x := by
    intro x hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    rw [add_mul, mul_assoc, mul_assoc, heg, hfg]
  have hgg : g * g = g := hN g hgN
  refine ⟨LinearMap.ker (LinearMap.toSpanSingleton R R g), ?_⟩
  have hker : ∀ x : R, x ∈ LinearMap.ker (LinearMap.toSpanSingleton R R g) ↔ x * g = 0 := by
    intro x; simp
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro x ⟨hxN, hxk⟩
    rw [Submodule.mem_bot]
    have := hN x hxN
    rw [(hker x).mp hxk] at this
    exact this.symm
  · rw [eq_top_iff]
    intro x _
    refine Submodule.mem_sup.mpr ⟨x * g, N.mul_mem_left x hgN, x - x * g, ?_, by abel⟩
    rw [hker, sub_mul, mul_assoc, hgg, sub_self]

/-- **Step 6.**  The quasi-continuity conclusion. -/
theorem P_109_left (h89 : P_89.left R) (h110 : P_110.left R) (h156 : P_156.left R) :
    P_109.left R := by
  have hCS : IsCSRing R := isCSRing_of_P_110 h110
  refine ⟨hCS, fun e f he hf hdisj => ?_⟩
  have hspan : ∀ x e : R, e * e = e → (x ∈ Ideal.span {e} ↔ x * e = x) := by
    intro x e he
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [mul_assoc, he]
    · exact Ideal.mem_span_singleton'.mpr ⟨x, hx⟩
  have hef : ∀ x, x * e = x → x * f = x → x = 0 := by
    intro x hxe hxf
    have : x ∈ Ideal.span {e} ⊓ Ideal.span {f} :=
      ⟨(hspan x e he).mpr hxe, (hspan x f hf).mpr hxf⟩
    rw [hdisj] at this
    exact this
  have hz := isNilpotent_of_forall_exists_mem_ann h89 (e * f * e)
    (exists_mem_ann_efe hCS h156 he hf hef)
  exact exists_isCompl_of_isNilpotent he hf (isNilpotent_mul_of_isNilpotent_efe he hz)

end ACCCSMcCoyQC

/-- **T_101701** (`T_101701/LOG.yaml`): left ACC annihilator ∧ left CS ∧ left McCoy ⟹ left
quasi-continuous. -/
@[dart_ring_theorem]
theorem T_101701 {R : Type u} [Ring R] :
    P_89.left R ∧ P_110.left R ∧ P_156.left R → P_109.left R :=
  fun ⟨h89, h110, h156⟩ => ACCCSMcCoyQC.P_109_left h89 h110 h156

/-- The mirror of `T_101701`, used by the rule engine for `symmetric: false`. -/
theorem T_101701_right {R : Type u} [Ring R] :
    P_89.right R ∧ P_110.right R ∧ P_156.right R → P_109.right R :=
  fun ⟨h89, h110, h156⟩ => ACCCSMcCoyQC.P_109_left (R := Rᵐᵒᵖ) h89 h110 h156

end DartLean
