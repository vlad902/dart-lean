module

public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Rings.R_96.Properties

@[expose] public section

namespace DartLean

/-! # `RING_000096 = R(ℚ, ℤ)` is hereditary (`PROP_000070`)

For a field `D` and a PID `S ⊆ D`, every ideal `I` of
`R = R(D, S)` is projective.  Let `dS` be the ideal of eventual values of elements of `I`.

* If `d = 0`, every `x ∈ I` is finitely supported and `x = Σₙ x(n) eₙ` with `eₙ ∈ I` whenever
  some element of `I` is nonzero at `n`.
* If `d ≠ 0`, take `g ∈ I` with eventual value `d`, constant from `N` on, `U = 1_{[N, ∞)}` and
  `h = gU ∈ I`; then `Ux = c(x) h` with `c(x) = (U x)/d ∈ R` (its eventual value lies in `S`), and
  `(1 - U)x` is supported below `N`.

In both cases `x = c(x) h + Σₙ ((1 - U)x)(n) eₙ` is a dual-basis decomposition
(`projective_of_split_data`), so `I` is projective. -/

namespace R_96

variable {D : Type*} [Field D] (S : Subring D)

theorem ext {x y : EvConst S} (h : ∀ m, EvConst.eval S m x = EvConst.eval S m y) : x = y :=
  Subtype.ext (funext h)

theorem eval_coord (m n : ℕ) (q : D) :
    EvConst.eval S m (EvConst.coord S n q) = if m = n then q else 0 := rfl

theorem coord_zero (n : ℕ) : EvConst.coord S n (0 : D) = 0 :=
  ext S fun m => by rw [eval_coord]; simp

/-- `eₙ ∈ I` as soon as some element of `I` is nonzero at `n`. -/
theorem idem_mem {I : Ideal (EvConst S)} {n : ℕ} (h : ∃ x ∈ I, EvConst.eval S n x ≠ 0) :
    EvConst.coord S n 1 ∈ I := by
  obtain ⟨x, hx, hxn⟩ := h
  have : EvConst.coord S n 1 = EvConst.coord S n (EvConst.eval S n x)⁻¹ * x :=
    ext S fun m => by
      rw [map_mul, eval_coord, eval_coord]
      by_cases hm : m = n
      · subst hm; simp only [ite_true]; exact (inv_mul_cancel₀ hxn).symm
      · simp [hm]
  rw [this]
  exact I.mul_mem_left _ hx

/-- **Dual-basis criterion.**  If `U ∈ R`, `h ∈ I` and an `R`-linear `c : I → R` satisfy
`U x = c(x) h` and `(1 - U) x` is eventually zero for every `x ∈ I`, then `I` is projective. -/
theorem projective_of_split_data (I : Ideal (EvConst S)) (U h : EvConst S) (hh : h ∈ I)
    (c : I →ₗ[EvConst S] EvConst S) (hc : ∀ x : I, U * x = c x * h)
    (hev : ∀ x : I, ∃ M, ∀ k ≥ M, EvConst.eval S k ((1 - U) * x) = 0) :
    Module.Projective (EvConst S) I := by
  classical
  let φ : ℕ → I → EvConst S := fun n x => EvConst.coord S n (EvConst.eval S n ((1 - U) * x))
  have φ_eval : ∀ n x m, EvConst.eval S m (φ n x) =
      if m = n then EvConst.eval S n ((1 - U) * x) else 0 := fun _ _ _ => rfl
  have φ_tail : ∀ x : I, ∀ M, (∀ k ≥ M, EvConst.eval S k ((1 - U) * x) = 0) → ∀ n, M ≤ n →
      φ n x = 0 := fun x M hM n hn => by
    simp only [φ, hM n hn, coord_zero]
  let co : I → Option ℕ → EvConst S := fun x o => o.elim (c x) (fun n => φ n x)
  have hfin : ∀ x : I, (Function.support (co x)).Finite := by
    intro x
    obtain ⟨M, hM⟩ := hev x
    refine Set.Finite.subset
      ((insert none ((Finset.range M).image some) : Finset (Option ℕ)).finite_toSet) ?_
    intro o ho
    rcases o with _ | n
    · simp
    · by_cases hn : n < M
      · simp [hn]
      · exact absurd (φ_tail x M hM n (by omega)) ho
  let i : I →ₗ[EvConst S] (Option ℕ →₀ EvConst S) :=
    { toFun := fun x => Finsupp.ofSupportFinite (co x) (hfin x)
      map_add' := fun x y => by
        ext o : 1
        rcases o with _ | n
        · simp [co, Finsupp.ofSupportFinite_coe]
        · simp only [Finsupp.ofSupportFinite_coe, Finsupp.coe_add, Pi.add_apply, co,
            Option.elim_some]
          exact ext S fun m => by
            simp only [map_add, φ_eval, Submodule.coe_add, mul_add]
            split_ifs <;> simp
      map_smul' := fun r x => by
        ext o : 1
        rcases o with _ | n
        · simp [co, Finsupp.ofSupportFinite_coe]
        · simp only [Finsupp.ofSupportFinite_coe, Finsupp.coe_smul, Pi.smul_apply, co,
            Option.elim_some, RingHom.id_apply, smul_eq_mul]
          exact ext S fun m => by
            simp only [map_mul, φ_eval, Submodule.coe_smul, smul_eq_mul]
            split_ifs with hm
            · subst hm; ring
            · simp }
  let gen : Option ℕ → I := fun o => o.elim ⟨h, hh⟩ (fun n =>
    if hn : ∃ x ∈ I, EvConst.eval S n x ≠ 0 then ⟨EvConst.coord S n 1, idem_mem S hn⟩ else 0)
  refine Module.Projective.of_split i (Finsupp.linearCombination (EvConst S) gen)
    (LinearMap.ext fun x => ?_)
  obtain ⟨M, hM⟩ := hev x
  have hix : i x = Finsupp.single none (c x) +
      ∑ n ∈ Finset.range M, Finsupp.single (some n) (φ n x) := by
    ext o : 1
    rcases o with _ | k
    · simp [i, co, Finsupp.ofSupportFinite_coe]
    · simp only [i, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.ofSupportFinite_coe, co,
        Option.elim_some, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq,
        ite_false, zero_add, Finsupp.finsetSum_apply, Option.some.injEq]
      rw [Finset.sum_ite_eq']
      split_ifs with hk
      · rfl
      · exact φ_tail x M hM k (by simpa using hk)
  apply Subtype.ext
  rw [LinearMap.comp_apply, hix, map_add, map_sum]
  simp only [Finsupp.linearCombination_single, LinearMap.id_apply]
  refine ext S fun m => ?_
  simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, map_add,
    map_sum, map_mul]
  have hUx := congrArg (EvConst.eval S m) (hc x)
  simp only [map_mul] at hUx
  have hgen : ∀ n, EvConst.eval S m (φ n x) * EvConst.eval S m ((gen (some n) : I) : EvConst S) =
      if m = n then EvConst.eval S m ((1 - U) * x) else 0 := by
    intro n
    rw [φ_eval]
    by_cases hmn : m = n
    · subst hmn
      simp only [ite_true, gen, Option.elim_some]
      split_ifs with hn
      · simp
      · push Not at hn
        have hx0 : EvConst.eval S m (x : EvConst S) = 0 := hn x x.property
        simp [map_mul, hx0]
    · simp [hmn]
  simp only [gen, Option.elim_none] at hgen ⊢
  rw [Finset.sum_congr rfl fun n _ => hgen n, Finset.sum_ite_eq, ← hUx]
  split_ifs with hm
  · simp only [map_mul, map_sub, map_one]; ring
  · have := hM m (by simpa using hm)
    simp only [map_mul, map_sub, map_one] at this ⊢
    linear_combination -this

/-- **`R(D, S)` is hereditary when `S` is a PID.** -/
theorem projective_ideal [IsPrincipalIdealRing S] (I : Ideal (EvConst S)) :
    Module.Projective (EvConst S) I := by
  classical
  set J : Ideal S := I.map (EvConst.tail S) with hJ
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal J).principal
  have hdJ : d ∈ J := by rw [hd]; exact Submodule.mem_span_singleton_self d
  have htailJ : ∀ x ∈ I, EvConst.tail S x ∈ J := fun x hx => Ideal.mem_map_of_mem _ hx
  have htail_dvd : ∀ x ∈ I, ∃ a : S, a * d = EvConst.tail S x := fun x hx => by
    have := htailJ x hx
    rw [hd] at this
    exact Ideal.mem_span_singleton'.mp this
  by_cases hd0 : d = 0
  · -- every element of `I` is finitely supported
    refine projective_of_split_data S I 0 0 I.zero_mem 0 (fun x => by simp) fun x => ?_
    obtain ⟨a, ha⟩ := htail_dvd x x.property
    rw [hd0, mul_zero] at ha
    obtain ⟨M, hM⟩ := R_96.eventually_zero_of_mem_ker_tail S
      (x := (x : EvConst S)) (by rw [RingHom.mem_ker, ← ha])
    exact ⟨M, fun k hk => by simpa using hM k hk⟩
  · obtain ⟨g, hgI, hgd⟩ := (Ideal.mem_map_iff_of_surjective _ (EvConst.tail_surjective S)).mp hdJ
    obtain ⟨b, -, N, hN⟩ := mem_EvConst.mp g.property
    have hbd : b = (d : D) := by rw [← EvConst.tailFun_eq S hN]; exact congrArg Subtype.val hgd
    have hdD : (d : D) ≠ 0 := fun h => hd0 (Subtype.ext h)
    have hgN : ∀ k ≥ N, EvConst.eval S k g = d := fun k hk => (hN k hk).trans hbd
    let U : EvConst S := EvConst.glue S N (fun _ => 0) 1
    have hU : ∀ k, EvConst.eval S k U = if k < N then 0 else 1 := fun k => by
      change (if k < N then (0 : D) else ((1 : S) : D)) = _; simp
    -- `c(x) = U x / d`
    have hcmem : ∀ x : I, (fun k => if k < N then (0 : D) else EvConst.eval S k x / d) ∈
        EvConst S := fun x => by
      obtain ⟨a, ha⟩ := htail_dvd x x.property
      obtain ⟨b', -, M, hM⟩ := mem_EvConst.mp (x : EvConst S).property
      have hb' : b' = (a : D) * d := by
        rw [← EvConst.tailFun_eq S hM]; exact (congrArg Subtype.val ha).symm
      refine ⟨a, a.property, max N M, fun k hk => ?_⟩
      have hkN : ¬ k < N := by have := le_max_left N M; omega
      simp only [hkN, ite_false]
      change (x : ℕ → D) k / d = a
      rw [hM k (le_trans (le_max_right _ _) hk), hb', mul_div_assoc, div_self hdD, mul_one]
    let cf : I → EvConst S := fun x => ⟨_, hcmem x⟩
    have hcf : ∀ x k, EvConst.eval S k (cf x) = if k < N then 0 else EvConst.eval S k x / d :=
      fun _ _ => rfl
    let c : I →ₗ[EvConst S] EvConst S :=
      { toFun := cf
        map_add' := fun x y => ext S fun k => by
          simp only [hcf, map_add, Submodule.coe_add]
          split_ifs <;> simp [add_div]
        map_smul' := fun r x => ext S fun k => by
          simp only [hcf, map_mul, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp [mul_div_assoc] }
    refine projective_of_split_data S I U (g * U) (I.mul_mem_right _ hgI) c
      (fun x => ext S fun k => ?_) fun x => ⟨N, fun k hk => ?_⟩
    · change EvConst.eval S k (U * x) = EvConst.eval S k (cf x * (g * U))
      simp only [map_mul, hU, hcf]
      by_cases hk : k < N
      · simp [hk]
      · simp only [hk, ite_false, mul_one, one_mul]
        rw [hgN k (not_lt.mp hk), div_mul_cancel₀ _ hdD]
    · have hkN : ¬ k < N := not_lt.mpr hk
      rw [map_mul, map_sub, map_one, hU]
      simp [hkN]

end R_96

/-- `S_96 ≅ ℤ` is a PID. -/
instance isPrincipalIdealRing_S_96 : IsPrincipalIdealRing S_96 :=
  IsPrincipalIdealRing.of_surjective intToS96 intToS96_surjective

/-- `RING_000096` **has** `PROP_000070` (hereditary), left cell. -/
@[dart_ring_property]
theorem P_70_left_R_96 : P_70.left R_96 := R_96.projective_ideal S_96

/-- `RING_000096` **has** `PROP_000070` (hereditary), right cell (`R_96` is commutative). -/
@[dart_ring_property]
theorem P_70_right_R_96 : P_70.right R_96 := by
  have hcomm : IsMulCommutative R_96 := ⟨⟨mul_comm⟩⟩
  exact RingProperty.right_of_isMulCommutative hcomm P_70_left_R_96

end DartLean
