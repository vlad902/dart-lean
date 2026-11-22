module

public import DartLean.Slop.Valuation.Prufer
public import DartLean.Slop.Modules.SoublinCoherence
public import DartLean.Slop.RingProperties.P_122.Meta
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

universe u

namespace DartLean

namespace CoherentNormal

/-! # An integrally closed finite-conductor domain of dimension `≤ 1` is Prüfer

The key fact behind T_100293 (Glaz, *Commutative Coherent Rings*, §5.3).  Glaz's own one-line reason
("an integrally closed one-dimensional domain is locally a valuation ring") is false in general;
the proof here uses that two principal ideals meet in a finitely generated ideal (true in a
coherent ring, `Soublin.fg_inf_of_coherent`):

* `exists_not_dvd_of_le_radical` / `exists_not_dvd_of_le_maximal`: in dimension `≤ 1`, a nonzero
  finitely generated ideal `L ⊆ m` has `L⁻¹ ≠ R`, written without fractions as
  `∃ p q, q ∤ p ∧ ∀ l ∈ L, q ∣ p l`;
* `mul_mem_sup_mul_inf`: for `I = (b, c)` and `J = bR ∩ cR` (so `I⁻¹ = J / bc`) one has
  `bc ∈ I J`, i.e. `I` is invertible.  Otherwise `L = (IJ : bc)` is a proper f.g. ideal, the
  element `z = p / q ∈ L⁻¹ ∖ R` stabilises the finitely generated `J`, hence is integral, hence
  in `R`;
* `valuationRing_localization_of_dvd_pair`: invertibility of all `(b, c)` makes every `R_P` a
  valuation ring.
-/

/-- **Local step.**  If `I` is finitely generated and `I ⊆ √(x)` for a non-unit `x`, then some
`y ∉ (x)` has `y I ⊆ (x)` (take `y ∈ I^{k-1} ∖ (x)` with `k` least such that `I^k ⊆ (x)`). -/
theorem exists_not_dvd_of_le_radical {A : Type*} [CommRing A] {I : Ideal A} (hfg : I.FG)
    {x : A} (hx : ¬ IsUnit x) (hrad : I ≤ (Ideal.span {x}).radical) :
    ∃ y, ¬ x ∣ y ∧ ∀ i ∈ I, x ∣ y * i := by
  classical
  have hex : ∃ n, I ^ n ≤ Ideal.span {x} := Ideal.exists_pow_le_of_le_radical_of_fg hrad hfg
  have hk : I ^ Nat.find hex ≤ Ideal.span {x} := Nat.find_spec hex
  have hk0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.span_singleton_eq_top] at hk
    exact hx hk
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hjmin : ¬ I ^ j ≤ Ideal.span {x} := Nat.find_min hex (by omega)
  obtain ⟨y, hy, hyx⟩ := Set.not_subset.mp hjmin
  refine ⟨y, fun h => hyx (Ideal.mem_span_singleton.mpr h), fun i hi => ?_⟩
  refine Ideal.mem_span_singleton.mp (hk ?_)
  rw [hj, pow_succ]
  exact Ideal.mul_mem_mul hy hi

variable {R : Type u} [CommRing R] [IsDomain R]

/-- **`L⁻¹ ≠ R`.**  In a domain of dimension `≤ 1`, a nonzero finitely generated ideal `L`
contained in a maximal ideal `m` admits `p, q` with `q ∤ p` but `q ∣ p l` for all `l ∈ L`
(i.e. `p / q ∈ L⁻¹ ∖ R`).  Proof in `R_m`, where `m R_m = √(x)` for any `0 ≠ x ∈ L`, then clear
the finitely many denominators. -/
theorem exists_not_dvd_of_le_maximal [Ring.KrullDimLE 1 R] {m : Ideal R} [hm : m.IsMaximal]
    {L : Ideal R} (hfg : L.FG) (hL0 : L ≠ ⊥) (hLm : L ≤ m) :
    ∃ p q : R, ¬ q ∣ p ∧ ∀ l ∈ L, q ∣ p * l := by
  classical
  set A := Localization.AtPrime m
  set g := algebraMap R A
  have : IsDomain A :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ m.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective g :=
    IsLocalization.injective A m.primeCompl_le_nonZeroDivisors
  obtain ⟨x0, hx0L, hx00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  have hxu : ¬ IsUnit (g x0) := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff A m]
    exact fun h => h (hLm hx0L)
  have hdim : Ring.KrullDimLE 1 A := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height m A]
    calc (m.height : WithBot ℕ∞) ≤ ringKrullDim R :=
          Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top
      _ ≤ (1 : ℕ) := Ring.krullDimLE_iff.mp inferInstance
  have hLmax : L.map g ≤ IsLocalRing.maximalIdeal A := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hLm
  have hrad : L.map g ≤ (Ideal.span {g x0}).radical := by
    intro a ha
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hxP, hP⟩
    have hP0 : P ≠ ⊥ := fun h => hx00 (hinj (by
      rw [map_zero, ← Ideal.mem_bot, ← h]
      exact hxP (Ideal.mem_span_singleton_self _)))
    rw [IsLocalRing.eq_maximalIdeal (hP.isMaximal_of_ne_bot hP0)]
    exact hLmax ha
  obtain ⟨y, hyx, hy⟩ := exists_not_dvd_of_le_radical (hfg.map _) hxu hrad
  obtain ⟨T, hT⟩ := hfg
  have hdl : ∀ l : T, ∃ a, y * g l = g x0 * a := fun l => hy (g l)
    (Ideal.mem_map_of_mem _ (hT ▸ Submodule.subset_span l.property))
  choose a ha using hdl
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples m.primeCompl
    (Finset.univ : Finset (Option T)) (fun o => o.elim y a)
  obtain ⟨y0, hy0⟩ := hb none (Finset.mem_univ _)
  choose r hr using fun l : T => hb (some l) (Finset.mem_univ _)
  simp only [Option.elim, Algebra.smul_def] at hy0 hr
  have hbu : IsUnit (g b) := IsLocalization.map_units A b
  have hy0' : g y0 = g b * y := hy0
  have hr' : ∀ l : T, g (r l) = g b * a l := hr
  refine ⟨y0, x0, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    apply hyx
    obtain ⟨u, hu⟩ := hbu
    refine ⟨g k * ↑u⁻¹, ?_⟩
    have h1 : (u : A) * y = g x0 * g k := by
      rw [hu, ← hy0', hk, map_mul]
    calc y = (↑u⁻¹ : A) * ((u : A) * y) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = g x0 * (g k * ↑u⁻¹) := by rw [h1]; ring
  · intro l hl
    have hsub : L ≤ P122.colon x0 y0 := by
      rw [← hT, Ideal.span_le]
      intro l' hl'
      refine ⟨r ⟨l', hl'⟩, hinj ?_⟩
      rw [map_mul, map_mul, hy0', hr' ⟨l', hl'⟩, mul_assoc, ha ⟨l', hl'⟩]
      ring
    exact hsub hl

/-- **Two-generated ideals are invertible.**  In an integrally closed domain of dimension `≤ 1`
in which any two principal ideals meet in a finitely generated ideal,
`bc ∈ (b, c) · (bR ∩ cR)` for all `b, c ≠ 0`. -/
theorem mul_mem_sup_mul_inf [IsIntegrallyClosed R] [Ring.KrullDimLE 1 R]
    (hfc : ∀ b c : R, (Ideal.span {b} ⊓ Ideal.span {c}).FG) {b c : R} (hb : b ≠ 0)
    (hc : c ≠ 0) :
    b * c ∈ (Ideal.span {b} ⊔ Ideal.span {c}) * (Ideal.span {b} ⊓ Ideal.span {c}) := by
  classical
  set I := Ideal.span {b} ⊔ Ideal.span {c} with hI
  set J := Ideal.span {b} ⊓ Ideal.span {c} with hJ
  set N := I * J with hN
  set L : Ideal R := Submodule.comap (LinearMap.mulLeft R (b * c)) N with hL
  have hmemL : ∀ r, r ∈ L ↔ b * c * r ∈ N := fun r => Iff.rfl
  have hbI : b ∈ I := Ideal.mem_sup_left (Ideal.mem_span_singleton_self b)
  have hcI : c ∈ I := Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)
  have hJmem : ∀ t, t ∈ J ↔ b ∣ t ∧ c ∣ t := fun t => by
    rw [hJ, Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  suffices h1 : (1 : R) ∈ L by simpa using (hmemL 1).mp h1
  by_contra h1
  have hLtop : L ≠ ⊤ := fun h => h1 (h ▸ Submodule.mem_top)
  obtain ⟨m, hm, hLm⟩ := Ideal.exists_le_maximal L hLtop
  have hbc : b * c ∈ J := (hJmem _).mpr ⟨dvd_mul_right b c, dvd_mul_left c b⟩
  have hbL : b ∈ L := (hmemL b).mpr (by
    rw [show b * c * b = b * (b * c) by ring]
    exact Ideal.mul_mem_mul hbI hbc)
  have hL0 : L ≠ ⊥ := fun h => hb (by rw [h] at hbL; exact hbL)
  have hinjm : Function.Injective (LinearMap.mulLeft R (b * c)) := fun x y hxy =>
    mul_left_cancel₀ (mul_ne_zero hb hc) hxy
  have hLfg : L.FG := by
    have hNfg : N.FG := Submodule.FG.mul
      ((Submodule.fg_span_singleton b).sup (Submodule.fg_span_singleton c)) (hfc b c)
    have hmap : Submodule.map (LinearMap.mulLeft R (b * c)) L = N := by
      refine le_antisymm (Submodule.map_comap_le _ _) fun n hn => ?_
      have hnJ : N ≤ Ideal.span {b * c} := by
        rw [hN, Ideal.mul_le]
        intro i hi t ht
        obtain ⟨⟨t1, rfl⟩, ⟨t2, ht2⟩⟩ := (hJmem t).mp ht
        rw [Ideal.mem_span_singleton]
        rcases Submodule.mem_sup.mp hi with ⟨u, hu, v, hv, rfl⟩
        obtain ⟨u', rfl⟩ := Ideal.mem_span_singleton'.mp hu
        obtain ⟨v', rfl⟩ := Ideal.mem_span_singleton'.mp hv
        refine ⟨u' * t2 + v' * t1, ?_⟩
        calc (u' * b + v' * c) * (b * t1) = u' * b * (b * t1) + v' * c * (b * t1) := by ring
          _ = u' * b * (c * t2) + v' * c * (b * t1) := by rw [ht2]
          _ = b * c * (u' * t2 + v' * t1) := by ring
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hnJ hn)
      refine ⟨r, (hmemL r).mpr ?_, ?_⟩
      · rw [mul_comm, hr]; exact hn
      · rw [LinearMap.mulLeft_apply, mul_comm, hr]
    exact Submodule.fg_of_fg_map_injective _ hinjm (hmap ▸ hNfg)
  obtain ⟨p, q, hpq, hLpq⟩ := exists_not_dvd_of_le_maximal hLfg hL0 hLm
  have hq0 : q ≠ 0 := by
    rintro rfl
    apply hpq
    obtain ⟨k, hk⟩ := hLpq b hbL
    rw [zero_mul] at hk
    rcases mul_eq_zero.mp hk with h | h
    · rw [h]
    · exact absurd h hb
  apply hpq
  set K := FractionRing R
  set f := algebraMap R K
  have hfinj : Function.Injective f := IsFractionRing.injective R K
  have hfq : f q ≠ 0 := (map_ne_zero_iff _ hfinj).mpr hq0
  set N' : Submodule R K := Submodule.map (Algebra.linearMap R K) J with hN'
  have hz : IsIntegral R (f p / f q) := by
    refine isIntegral_of_smul_mem_submodule N' ?_
      (Submodule.FG.map (Algebra.linearMap R K) (hfc b c)) _ ?_
    · intro h
      have : f (b * c) ∈ N' := Submodule.mem_map_of_mem hbc
      rw [h, Submodule.mem_bot, map_eq_zero_iff _ hfinj] at this
      exact mul_ne_zero hb hc this
    · rintro n ⟨t, ht, rfl⟩
      obtain ⟨⟨t1, rfl⟩, ⟨t2, ht2⟩⟩ := (hJmem _).mp ht
      have h1 : t1 ∈ L := (hmemL t1).mpr (by
        rw [show b * c * t1 = c * (b * t1) by ring]
        exact Ideal.mul_mem_mul hcI ht)
      have h2 : t2 ∈ L := (hmemL t2).mpr (by
        rw [show b * c * t2 = b * (c * t2) by ring, ← ht2]
        exact Ideal.mul_mem_mul hbI ht)
      obtain ⟨w1, hw1⟩ := hLpq t1 h1
      obtain ⟨w2, hw2⟩ := hLpq t2 h2
      have hw : b * w1 = c * w2 := by
        apply mul_left_cancel₀ hq0
        calc q * (b * w1) = b * (p * t1) := by rw [hw1]; ring
          _ = p * (b * t1) := by ring
          _ = p * (c * t2) := by rw [ht2]
          _ = c * (p * t2) := by ring
          _ = q * (c * w2) := by rw [hw2]; ring
      refine ⟨b * w1, (hJmem _).mpr ⟨dvd_mul_right b w1, hw ▸ dvd_mul_right c w2⟩, ?_⟩
      change f (b * w1) = (f p / f q) • f (b * t1)
      rw [smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hfq, ← map_mul, ← map_mul]
      congr 1
      rw [show p * (b * t1) = b * (p * t1) by ring, hw1]; ring
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz
  refine ⟨r, hfinj ?_⟩
  rw [eq_div_iff hfq] at hr
  rw [map_mul, ← hr, mul_comm]

/-- **Locally a valuation ring.**  If for all nonzero `x, y` there are `α + β = 1` with
`y α ∈ xR` and `x β ∈ yR` (the shape of an invertible ideal `(x, y)`), then every `R_P` is a
valuation ring. -/
theorem valuationRing_localization_of_dvd_pair
    (key : ∀ x y : R, x ≠ 0 → y ≠ 0 →
      ∃ α β α' β' : R, α + β = 1 ∧ y * α = x * α' ∧ x * β = y * β')
    (P : Ideal R) [hP : P.IsPrime] : ValuationRing (Localization.AtPrime P) := by
  have hdom : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  set S := Localization.AtPrime P
  have key' : ∀ x y : R,
      (algebraMap R S x ∣ algebraMap R S y) ∨ (algebraMap R S y ∣ algebraMap R S x) := by
    intro x y
    rcases eq_or_ne x 0 with rfl | hx
    · exact Or.inr ⟨0, by simp⟩
    rcases eq_or_ne y 0 with rfl | hy
    · exact Or.inl ⟨0, by simp⟩
    obtain ⟨α, β, α', β', hab, hα, hβ⟩ := key x y hx hy
    have hor : α ∉ P ∨ β ∉ P := by
      by_contra hcon
      push Not at hcon
      exact hP.ne_top (Ideal.eq_top_iff_one P |>.mpr (hab ▸ P.add_mem hcon.1 hcon.2))
    have hunit : ∀ r : R, r ∉ P → IsUnit (algebraMap R S r) := fun r hr =>
      (IsLocalization.AtPrime.isUnit_to_map_iff S P r).mpr hr
    have step : ∀ u v w z : R, u ∉ P → v * u = z * w →
        algebraMap R S z ∣ algebraMap R S v := by
      intro u v w z hu huv
      obtain ⟨U, hU⟩ := hunit u hu
      refine ⟨(↑U⁻¹ : S) * algebraMap R S w, ?_⟩
      have h' : (U : S) * algebraMap R S v = algebraMap R S z * algebraMap R S w := by
        rw [hU, ← map_mul, ← map_mul, mul_comm, huv]
      calc algebraMap R S v = (↑U⁻¹ : S) * ((U : S) * algebraMap R S v) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = algebraMap R S z * ((↑U⁻¹ : S) * algebraMap R S w) := by rw [h']; ring
    rcases hor with ha | hb
    · exact Or.inl (step α y α' x ha hα)
    · exact Or.inr (step β x β' y hb hβ)
  rw [ValuationRing.iff_dvd_total]
  constructor
  intro α β
  obtain ⟨⟨x, s⟩, hxs0⟩ := IsLocalization.mk'_surjective (S := S) P.primeCompl α
  obtain ⟨⟨y, t⟩, hyt0⟩ := IsLocalization.mk'_surjective (S := S) P.primeCompl β
  have hxs : IsLocalization.mk' S x s = α := hxs0
  have hyt : IsLocalization.mk' S y t = β := hyt0
  have hmk : ∀ (z : R) (w : P.primeCompl),
      IsLocalization.mk' S z w = IsLocalization.mk' S 1 w * algebraMap R S z := by
    intro z w; rw [IsLocalization.mk'_eq_mul_mk'_one]; ring
  have hone : ∀ w : P.primeCompl, IsUnit (IsLocalization.mk' S (1 : R) w) := fun w =>
    IsUnit.of_mul_eq_one (algebraMap R S w) (by rw [IsLocalization.mk'_spec]; exact map_one _)
  have hmul : ∀ (u v p q : S), IsUnit u → IsUnit v → p ∣ q → u * p ∣ v * q := by
    rintro u v p q ⟨U, rfl⟩ hv ⟨k, rfl⟩
    refine ⟨(↑U⁻¹ : S) * v * k, ?_⟩
    calc v * (p * k) = ((U : S) * (↑U⁻¹ : S)) * (v * (p * k)) := by
          rw [Units.mul_inv, one_mul]
      _ = (U : S) * p * ((↑U⁻¹ : S) * v * k) := by ring
  rw [← hxs, ← hyt, hmk x s, hmk y t]
  rcases key' x y with hk | hk
  · exact Or.inl (hmul _ _ _ _ (hone s) (hone t) hk)
  · exact Or.inr (hmul _ _ _ _ (hone t) (hone s) hk)

/-- **Glaz §5.3 (corrected proof).**  An integrally closed domain of Krull dimension `≤ 1` in
which any two principal ideals meet in a finitely generated ideal is a Prüfer domain. -/
theorem projective_of_fg_of_finiteConductor [IsIntegrallyClosed R] [Ring.KrullDimLE 1 R]
    (hfc : ∀ b c : R, (Ideal.span {b} ⊓ Ideal.span {c}).FG) (I : Ideal R) (hI : I.FG) :
    Module.Projective R I := by
  refine projective_of_fg_of_localization_valuationRing (fun m hm => ?_) I hI
  refine valuationRing_localization_of_dvd_pair (fun x y hx hy => ?_) m
  have h := mul_mem_sup_mul_inf hfc hx hy
  rw [Ideal.sup_mul, Submodule.mem_sup] at h
  obtain ⟨u, hu, v, hv, huv⟩ := h
  obtain ⟨j1, hj1, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
  obtain ⟨j2, hj2, rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
  rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hj1 hj2
  obtain ⟨⟨α', hα'⟩, ⟨α, hα⟩⟩ := hj1
  obtain ⟨⟨β, hβ⟩, ⟨β', hβ'⟩⟩ := hj2
  refine ⟨α, β, α', β', ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero hx hy)
    linear_combination huv - x * hα - y * hβ
  · rw [← hα, hα']
  · rw [← hβ, hβ']

omit [IsDomain R] in
/-- **Coherent ⟹ finite conductor**: in a coherent commutative ring two principal ideals meet in
a finitely generated ideal. -/
theorem fg_inf_span_singleton_of_coherent
    (h : ∀ I : Ideal R, I.FG → Module.FinitePresentation R I) (b c : R) :
    (Ideal.span {b} ⊓ Ideal.span {c}).FG := by
  simpa [Set.pair_eq_singleton] using Soublin.fg_inf_of_coherent h b c c

end CoherentNormal

end DartLean
