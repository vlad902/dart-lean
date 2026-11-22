module

public import DartLean.Slop.QuasiFrobenius.CogeneratorSemilocal
public import DartLean.Slop.Socle.OsofskySimpleClasses
public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents
public import Mathlib.Data.Nat.Nth

@[expose] public section

universe u

namespace DartLean

/-! # A left cogenerator ring of cardinality `< 2^ℵ₀` is a left max ring

Let `R` be a left cogenerator ring (`P_102.left`) with `|R| < 2^ℵ₀`.  For each maximal left ideal
`m`, the injective hull `E(R ⧸ m)` sits inside `R` as an injective left ideal `I = R f`
(`CogenSemilocal.HullData`, `exists_hullData`).  All the hulls are therefore *small*: any map out
of a left ideal into a hull is right multiplication by an element of `R` (Baer), so there are fewer
than `2^ℵ₀` such maps.

* `HullData.local`, `HullData.eq_of_ann_le`: a hull `R f` has local endomorphism ring, so exactly
  one maximal left ideal `p₀` contains `ann f`.
* `exists_top`: every nonzero map `R f → E` out of a hull hits the top `R ⧸ p₀`, hence is followed
  by a nonzero map into the fixed hull of `p₀`.
* `iSupIndep_hulls`: hulls of pairwise non-isomorphic simples are independent.
* `finite_classes` (Lemmas B + C): only finitely many simple classes `c` receive a nonzero map
  `R f → E(c)`; otherwise `MaxRingIND.exists_injective_set_of_baer` would put `2^ℵ₀` elements into
  a hull.
* `exists_injective_set_of_chain` (the counting step): a chain `G₀ ≤ G₁ ≤ ⋯` of left ideals with
  maps `tᵢ` killing `Gᵢ` but not `Gᵢ₊₁` gives `2^ℵ₀` different maps `⋃ Gᵢ → T`,
  `x ↦ Σ_{i ∈ S} x tᵢ`.
* `isNoetherian_hull`: each hull is a Noetherian module (pigeonhole the targets of the
  maps that witness a strictly increasing chain into one class, then count).
* `P_148_left_of_P_102_left_of_mk_lt`: a nonzero module maps nontrivially into some hull; the image
  is Noetherian, so it has a maximal submodule, which pulls back.
-/

namespace CountCogMax

open CogenSemilocal

variable {R : Type u} [Ring R]

/-! ## Generalities -/

/-- **Baer extension from a cyclic submodule**: if `ann q ⊆ ann t` and `T` is Baer-injective, some
`g : Q → T` sends `q ↦ t`. -/
theorem exists_linearMap_apply_eq {Q T : Type*} [AddCommGroup Q] [Module R Q] [AddCommGroup T]
    [Module R T] (hT : Module.Baer R T) (q : Q) (t : T) (h : ∀ r : R, r • q = 0 → r • t = 0) :
    ∃ g : Q →ₗ[R] T, g q = t := by
  let e := Ideal.quotTorsionOfEquivSpanSingleton R Q q
  have hle : Ideal.torsionOf R Q q ≤ LinearMap.ker (LinearMap.toSpanSingleton R T t) := by
    intro r hr
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    exact h r ((Ideal.mem_torsionOf_iff q r).1 hr)
  let g₀ : (R ∙ q) →ₗ[R] T := ((Ideal.torsionOf R Q q).liftQ _ hle) ∘ₗ e.symm.toLinearMap
  obtain ⟨g, hg⟩ := hT.extension_property (R ∙ q).subtype (Submodule.injective_subtype _) g₀
  refine ⟨g, ?_⟩
  have := LinearMap.congr_fun hg ⟨q, Submodule.mem_span_singleton_self q⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype] at this
  rw [this]
  have he : e.symm ⟨q, Submodule.mem_span_singleton_self q⟩ = Submodule.Quotient.mk 1 := by
    rw [LinearEquiv.symm_apply_eq, Ideal.quotTorsionOfEquivSpanSingleton_apply_mk, one_smul]
  simp [g₀, he]

/-- `Ideal.torsionOf` of an element of `R` with a prescribed left annihilator. -/
theorem torsionOf_eq {x : R} {n : Ideal R} (h : ∀ r, r * x = 0 ↔ r ∈ n) :
    Ideal.torsionOf R R x = n := by
  ext r
  rw [Ideal.mem_torsionOf_iff, smul_eq_mul, h]

/-- If `ann w = m`, `ann v = m'` are maximal and `w = a v`, then `R ⧸ m ≅ R ⧸ m'`. -/
theorem nonempty_equiv_of_mul_eq {m m' : Ideal R} (hm : m.IsMaximal) (hm' : m'.IsMaximal)
    {w v a : R} (hw : ∀ r, r * w = 0 ↔ r ∈ m) (hv : ∀ r, r * v = 0 ↔ r ∈ m')
    (hav : a * v = w) : Nonempty ((R ⧸ m) ≃ₗ[R] (R ⧸ m')) := by
  have hw0 : w ≠ 0 := fun h0 => hm.ne_top ((Ideal.eq_top_iff_one m).2 ((hw 1).1 (by rw [h0,
    mul_zero])))
  have ha : a ∉ m' := fun ha => hw0 (by rw [← hav]; exact (hv a).2 ha)
  have hspan : (R ∙ w) = (R ∙ v) := by
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨a, hav⟩
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      obtain ⟨p, q, hq, hpq⟩ := exists_eq_add_mul hm' ha 1
      refine ⟨p, ?_⟩
      have : v = q * v + p * (a * v) := by
        rw [← mul_assoc, ← add_mul, ← hpq, one_mul]
      rw [smul_eq_mul, ← hav]
      calc p * (a * v) = q * v + p * (a * v) := by rw [(hv q).2 hq, zero_add]
        _ = v := this.symm
  exact ⟨(Submodule.quotEquivOfEq _ _ (torsionOf_eq hw).symm) ≪≫ₗ
    Ideal.quotTorsionOfEquivSpanSingleton R R w ≪≫ₗ LinearEquiv.ofEq _ _ hspan ≪≫ₗ
    (Ideal.quotTorsionOfEquivSpanSingleton R R v).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (torsionOf_eq hv)⟩

end CountCogMax

/-! ## Facts about a hull `R f ⊆ R` -/

namespace CogenSemilocal

variable {R : Type u} [Ring R] {m : Ideal R} {I : Submodule R R} {f u : R}

theorem HullData.u_ne_zero (hD : HullData m I f u) (hm : m.IsMaximal) : u ≠ 0 := by
  intro h0
  exact hm.ne_top ((Ideal.eq_top_iff_one m).2 ((hD.ann 1).1 (by rw [h0, mul_zero])))

theorem HullData.f_ne_zero (hD : HullData m I f u) (hm : m.IsMaximal) : f ≠ 0 := by
  intro h0
  apply hD.u_ne_zero hm
  rw [← hD.mul_f u hD.u_mem, h0, mul_zero]

/-- Every nonzero element of the hull generates a submodule containing `u`. -/
theorem HullData.exists_mul_eq_u (hD : HullData m I f u) (hm : m.IsMaximal) {x : R} (hx : x ∈ I)
    (hx0 : x ≠ 0) : ∃ q : R, q * x = u := by
  obtain ⟨r, s, hr, hrs⟩ := hD.ess x hx hx0
  obtain ⟨p, hp⟩ := hD.exists_eq_mul hm (k := s) (hrs ▸ hr) 1
  exact ⟨p * r, by rw [mul_assoc, hrs, ← hp, one_mul]⟩

/-- An injective right multiplication `x ↦ x c` of the hull is onto: some `z c = f`. -/
theorem HullData.exists_mul_eq_f (hD : HullData m I f u) (hm : m.IsMaximal) {c : R} (hc : c ∈ I)
    (hinj : ∀ x ∈ I, x * c = 0 → x = 0) : ∃ z : R, z * c = f := by
  let φ : I →ₗ[R] R := LinearMap.toSpanSingleton R R c ∘ₗ I.subtype
  have hφ : ∀ x : I, φ x = (x : R) * c := fun x => rfl
  have hφinj : Function.Injective φ :=
    (injective_iff_map_eq_zero φ).2 fun x hx => Subtype.ext (hinj x x.property hx)
  have hrange : Module.Injective R (LinearMap.range φ) :=
    injective_of_linearEquiv (LinearEquiv.ofInjective φ hφinj) hD.injective
  obtain ⟨C, hC⟩ := exists_isCompl_of_injective hrange
  have hle : LinearMap.range φ ≤ I := by
    rintro _ ⟨x, rfl⟩
    rw [hφ]
    exact I.smul_mem (x : R) hc
  have hfc0 : f * c ≠ 0 := fun h0 => hD.f_ne_zero hm (hinj f hD.f_mem h0)
  obtain ⟨q, hq⟩ := hD.exists_mul_eq_u hm (I.smul_mem f hc) hfc0
  have hurange : ∀ s : R, s * u ∈ LinearMap.range φ := fun s =>
    ⟨⟨s * q * f, I.smul_mem _ hD.f_mem⟩, by
      change s * q * f * c = s * u
      rw [← hq, smul_eq_mul]; noncomm_ring⟩
  have hfmem : f ∈ LinearMap.range φ ⊔ C := hC.sup_eq_top ▸ trivial
  obtain ⟨a, ha, c', hc', hac⟩ := Submodule.mem_sup.1 hfmem
  have hc'0 : c' = 0 := by
    by_contra hne
    have hc'I : c' ∈ I := by
      have : c' = f - a := by rw [← hac]; abel
      rw [this]; exact I.sub_mem hD.f_mem (hle ha)
    obtain ⟨r, s, hr, hrs⟩ := hD.ess c' hc'I hne
    have h1 : r * c' ∈ LinearMap.range φ := by rw [hrs]; exact hurange s
    exact hr ((Submodule.disjoint_def.1 hC.disjoint) _ h1 (C.smul_mem r hc'))
  rw [hc'0, add_zero] at hac
  obtain ⟨z, rfl⟩ := ha
  exact ⟨z, by rw [← hac, hφ]⟩

/-- **The hull is local**: for every `s`, one of `s f`, `(1 - s) f` generates `R f`. -/
theorem HullData.local (hD : HullData m I f u) (hm : m.IsMaximal) (s : R) :
    (∃ z : R, z * s * f = f) ∨ ∃ z : R, z * (1 - s) * f = f := by
  have hu0 := hD.u_ne_zero hm
  have key : ∀ c : R, (∃ x ∈ I, x * c = 0 ∧ x ≠ 0) → u * c = 0 := by
    rintro c ⟨x, hx, hxc, hx0⟩
    obtain ⟨q, hq⟩ := hD.exists_mul_eq_u hm hx hx0
    rw [← hq, mul_assoc, hxc, mul_zero]
  have hc1 : f * s * f ∈ I := I.smul_mem _ hD.f_mem
  have hc2 : f * (1 - s) * f ∈ I := I.smul_mem _ hD.f_mem
  by_cases h1 : ∀ x ∈ I, x * (f * s * f) = 0 → x = 0
  · left
    obtain ⟨z, hz⟩ := hD.exists_mul_eq_f hm hc1 h1
    exact ⟨z * f, by rw [show z * f * s * f = z * (f * s * f) by noncomm_ring]; exact hz⟩
  · right
    have h2 : ∀ x ∈ I, x * (f * (1 - s) * f) = 0 → x = 0 := by
      by_contra h2
      push Not at h1 h2
      have e1 := key _ h1
      have e2 := key _ h2
      apply hu0
      have hsum : f * s * f + f * (1 - s) * f = f := by
        calc f * s * f + f * (1 - s) * f = f * f := by noncomm_ring
          _ = f := hD.idem
      rw [← hD.mul_f u hD.u_mem, ← hsum, mul_add, e1, e2, add_zero]
    obtain ⟨z, hz⟩ := hD.exists_mul_eq_f hm hc2 h2
    exact ⟨z * f, by
      rw [show z * f * (1 - s) * f = z * (f * (1 - s) * f) by noncomm_ring]; exact hz⟩

/-- **Exactly one maximal left ideal contains `ann f`.** -/
theorem HullData.eq_of_ann_le (hD : HullData m I f u) (hm : m.IsMaximal) {p p' : Ideal R}
    (hp : p.IsMaximal) (hp' : p'.IsMaximal) (hfp : ∀ r : R, r * f = 0 → r ∈ p)
    (hfp' : ∀ r : R, r * f = 0 → r ∈ p') : p = p' := by
  by_contra hne
  have htop : p ⊔ p' = ⊤ := by
    by_contra h
    exact hne ((hp.eq_of_le h le_sup_left).trans (hp'.eq_of_le h le_sup_right).symm)
  have h1 : (1 : R) ∈ p ⊔ p' := htop ▸ Submodule.mem_top
  obtain ⟨s, hs, s', hs', hss'⟩ := Submodule.mem_sup.1 h1
  have hs'eq : 1 - s = s' := by rw [← hss']; abel
  rcases hD.local hm s with ⟨z, hz⟩ | ⟨z, hz⟩
  · have : 1 - z * s ∈ p := hfp _ (by rw [sub_mul, one_mul, hz, sub_self])
    exact hp.ne_top ((Ideal.eq_top_iff_one p).2
      (by simpa using p.add_mem this (p.mul_mem_left z hs)))
  · rw [hs'eq] at hz
    have : 1 - z * s' ∈ p' := hfp' _ (by rw [sub_mul, one_mul, hz, sub_self])
    exact hp'.ne_top ((Ideal.eq_top_iff_one p').2
      (by simpa using p'.add_mem this (p'.mul_mem_left z hs')))

/-- Inside the hull of `m'`, the simple `R ⧸ m ≅ R ⧸ m'` is realised by an element with
annihilator exactly `m`. -/
theorem HullData.exists_elt {m' : Ideal R} (hD : HullData m' I f u) {m : Ideal R}
    (e : (R ⧸ m) ≃ₗ[R] (R ⧸ m')) : ∃ t ∈ I, ∀ r : R, r * t = 0 ↔ r ∈ m := by
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective m' (e (Submodule.Quotient.mk 1))
  refine ⟨b * u, I.smul_mem b hD.u_mem, fun r => ?_⟩
  rw [← mul_assoc, hD.ann, ← Submodule.Quotient.mk_eq_zero m' (x := r * b), ← smul_eq_mul,
    Submodule.Quotient.mk_smul, hb, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul,
    mul_one, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]

end CogenSemilocal

namespace CountCogMax

open CogenSemilocal

variable {R : Type u} [Ring R] {m : Ideal R} {I : Submodule R R} {f u : R}

/-! ## Independence of hulls of pairwise non-isomorphic simples (F4) -/

/-- **Hulls of pairwise non-isomorphic simple modules are independent.** -/
theorem iSupIndep_hulls {ι : Type*} {ms : ι → Ideal R} (hms : ∀ i, (ms i).IsMaximal)
    {I : ι → Submodule R R} {f u : ι → R} (hD : ∀ i, HullData (ms i) (I i) (f i) (u i))
    (hdist : ∀ i j, i ≠ j → IsEmpty ((R ⧸ ms i) ≃ₗ[R] (R ⧸ ms j))) : iSupIndep I := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    intro v hv hsum
    have hvk : v k = 0 := by
      by_contra hvk0
      obtain ⟨q, hq⟩ :=
        (hD k).exists_mul_eq_u (hms k) (hv k (Finset.mem_insert_self k s)) hvk0
      set w : ι → R := fun j => -(q * v j) with hw
      have hwI : ∀ j ∈ s, w j ∈ I j := fun j hj =>
        (I j).neg_mem ((I j).smul_mem q (hv j (Finset.mem_insert_of_mem hj)))
      have hwsum : ∑ j ∈ s, w j = u k := by
        rw [Finset.sum_insert hk] at hsum
        have h0 : q * v k + ∑ j ∈ s, q * v j = 0 := by
          rw [← Finset.mul_sum, ← mul_add, hsum, mul_zero]
        rw [← hq]
        simp only [hw, Finset.sum_neg_distrib]
        exact neg_eq_of_add_eq_zero_left h0
      -- every `r ∈ m_k` kills each `w j`
      have hann : ∀ r ∈ ms k, ∀ j ∈ s, r * w j = 0 := by
        intro r hr
        refine ih (fun j => r * w j) (fun j hj => (I j).smul_mem r (hwI j hj)) ?_
        rw [← Finset.mul_sum, hwsum]
        exact ((hD k).ann r).2 hr
      obtain ⟨j, hj, hwj⟩ : ∃ j ∈ s, w j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply (hD k).u_ne_zero (hms k)
        rw [← hwsum]
        exact Finset.sum_eq_zero hall
      have hannj : ∀ r, r * w j = 0 ↔ r ∈ ms k := by
        intro r
        refine ⟨fun h => ?_, fun hr => hann r hr j hj⟩
        by_contra hr
        obtain ⟨p, q', hq', hpq⟩ := exists_eq_add_mul (hms k) hr 1
        apply hwj
        have : w j = q' * w j + p * (r * w j) := by
          rw [← mul_assoc, ← add_mul, ← hpq, one_mul]
        rw [this, hann q' hq' j hj, h, mul_zero, zero_add]
      obtain ⟨q₂, hq₂⟩ := (hD j).exists_mul_eq_u (hms j) (hwI j hj) hwj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      obtain ⟨e⟩ := nonempty_equiv_of_mul_eq (hms j) (hms k) (hD j).ann hannj hq₂
      exact (hdist j k hjk).false e
    intro i hi
    rw [Finset.sum_insert hk, hvk, zero_add] at hsum
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hvk
    · exact ih v (fun j hj => hv j (Finset.mem_insert_of_mem hj)) hsum i hi

/-! ## Lemmas B and C: a hull maps into only finitely many classes of hulls -/

/-- **The top of a hull.**  For a hull `R f`, there is a fixed injective left ideal `T` such that
`f t w ≠ 0` for some `w ∈ T` whenever `f t ≠ 0`. -/
theorem exists_top (hcog : P_102.{u}.left R) (hD : HullData m I f u) (hm : m.IsMaximal) :
    ∃ T : Submodule R R, Module.Baer R T ∧ ∀ t : R, f * t ≠ 0 → ∃ w ∈ T, f * t * w ≠ 0 := by
  have hf0 := hD.f_ne_zero hm
  obtain ⟨p₀, hp₀, hle₀⟩ := Ideal.exists_le_maximal (Ideal.torsionOf R R f)
    (by rwa [Ne, Ideal.torsionOf_eq_top_iff])
  obtain ⟨T, f', u', hD'⟩ := exists_hullData hcog hp₀
  have hT : Module.Baer R T := Module.Baer.of_injective hD'.injective
  refine ⟨T, hT, fun t ht => ?_⟩
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal (Ideal.torsionOf R R (f * t))
    (by rwa [Ne, Ideal.torsionOf_eq_top_iff])
  have hpp : p = p₀ := by
    refine hD.eq_of_ann_le hm hp hp₀ (fun r hr => hle ?_) (fun r hr => hle₀ ?_)
    · rw [Ideal.mem_torsionOf_iff, smul_eq_mul, ← mul_assoc, hr, zero_mul]
    · rw [Ideal.mem_torsionOf_iff, smul_eq_mul, hr]
  obtain ⟨g, hg⟩ := exists_linearMap_apply_eq hT (f * t) (⟨u', hD'.u_mem⟩ : T) (fun r hr => by
    apply Subtype.ext
    have : r ∈ p₀ := hpp ▸ hle ((Ideal.mem_torsionOf_iff _ _).2 hr)
    exact ((hD'.ann r).2 this))
  refine ⟨g 1, (g 1).property, fun h0 => hD'.u_ne_zero hp₀ ?_⟩
  have h1 : g (f * t) = (f * t) • g 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have h2 : u' = f * t * (g 1 : R) := by
    have := congrArg Subtype.val (hg.symm.trans h1)
    simpa using this
  rw [h2]
  exact h0

omit [Ring R] in
/-- `#(Set ℕ) ≤ #R` is impossible when `#R < 2^ℵ₀`. -/
theorem false_of_injective {T : Type*} {F : Set ℕ → T} (hF : Function.Injective F) {g : T → R}
    (hg : Function.Injective g) (hcard : Cardinal.mk R < 2 ^ Cardinal.aleph0) : False := by
  have h1 := Cardinal.lift_mk_le_lift_mk_of_injective (hg.comp hF)
  have h2 : 2 ^ Cardinal.aleph0 ≤ Cardinal.mk R := by simpa [Cardinal.mk_set] using h1
  exact absurd hcard (not_lt.2 h2)

/-- **Lemmas B + C.**  Only finitely many simple classes `c` have `f₀ t ≠ 0` for some `t` in the
hull of `c`, i.e. receive a nonzero map out of the hull `R f₀`. -/
theorem finite_classes (hcog : P_102.{u}.left R) (hcard : Cardinal.mk R < 2 ^ Cardinal.aleph0)
    {I : SimpleClass R → Submodule R R} {f u : SimpleClass R → R}
    (hD : ∀ c, HullData c.rep (I c) (f c) (u c)) {I₀ : Submodule R R} {f₀ u₀ : R}
    (hD₀ : HullData m I₀ f₀ u₀) (hm : m.IsMaximal) :
    Set.Finite {c : SimpleClass R | ∃ t ∈ I c, f₀ * t ≠ 0} := by
  by_contra hinf
  let d := Set.Infinite.natEmbedding _ hinf
  obtain ⟨T, hT, htop⟩ := exists_top hcog hD₀ hm
  have hind : iSupIndep fun j => I (d j).val := by
    refine iSupIndep_hulls (ms := fun j => (d j).val.rep) (fun j => SimpleClass.rep_isMaximal _)
      (fun j => hD (d j).val) fun i j hij => ⟨fun e => hij (d.injective (Subtype.ext ?_))⟩
    rw [← SimpleClass.mk_rep (d i).val, ← SimpleClass.mk_rep (d j).val]
    exact SimpleClass.mk_eq_mk.2 ⟨e⟩
  have hwit : ∀ j, ∃ y ∈ I (d j).val, ∃ w : T, y • w ≠ 0 := by
    intro j
    obtain ⟨t, ht, hft⟩ := (d j).property
    obtain ⟨w, hw, hfw⟩ := htop t hft
    exact ⟨f₀ * t, (I _).smul_mem f₀ ht, ⟨w, hw⟩, fun h => hfw (congrArg Subtype.val h)⟩
  obtain ⟨F, hF⟩ := MaxRingIND.exists_injective_set_of_baer hT LinearMap.id
    Function.surjective_id (fun j => I (d j).val) hind hwit
  exact false_of_injective hF Subtype.val_injective hcard

/-! ## The counting step -/

/-- **Counting along a chain.**  Let `G₀ ≤ G₁ ≤ ⋯` be left ideals, `T` Baer-injective, and `tᵢ ∈ T`
with `Gᵢ tᵢ = 0` but `xᵢ tᵢ ≠ 0` for some `xᵢ ∈ Gᵢ₊₁`.  Then `|T| ≥ 2^ℵ₀`: for `S ⊆ ℕ`, the map
`x ↦ Σ_{i ∈ S} x tᵢ` on `⋃ Gᵢ` is a finite sum at each `x`, and its Baer extensions differ. -/
theorem exists_injective_set_of_chain {T : Type*} [AddCommGroup T] [Module R T]
    (hT : Module.Baer R T) (G : ℕ → Submodule R R) (hG : Monotone G) (t : ℕ → T) (x : ℕ → R)
    (hx : ∀ i, x i ∈ G (i + 1)) (ht : ∀ i, ∀ y ∈ G i, y • t i = 0) (hxt : ∀ i, x i • t i ≠ 0) :
    ∃ F : Set ℕ → T, Function.Injective F := by
  classical
  let s : Set ℕ → R → ℕ → T := fun S y M =>
    ∑ i ∈ Finset.range M, if i ∈ S then y • t i else 0
  have hs_stab : ∀ S y M, y ∈ G M → ∀ N, s S y (M + N) = s S y M := by
    intro S y M hy N
    induction N with
    | zero => rfl
    | succ N ih =>
      have e : s S y (M + (N + 1)) = s S y (M + N) +
          (if M + N ∈ S then y • t (M + N) else 0) := Finset.sum_range_succ _ _
      rw [e, ih, ht _ y (hG (Nat.le_add_right M N) hy)]
      simp
  have hs_eq : ∀ S y M M', y ∈ G M → y ∈ G M' → s S y M = s S y M' := by
    intro S y M M' hM hM'
    rcases le_total M M' with h | h
    · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hs_stab S y M hM N).symm
    · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hs_stab S y M' hM' N
  have hs_add : ∀ S y z M, s S (y + z) M = s S y M + s S z M := by
    intro S y z M
    simp only [s, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [add_smul]
  have hs_smul : ∀ S (r y : R) M, s S (r * y) M = r • s S y M := by
    intro S r y M
    simp only [s, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_smul]
  let L : Submodule R R := ⨆ i, G i
  have hmemL : ∀ y ∈ L, ∃ M, y ∈ G M := fun y hy =>
    (Submodule.mem_iSup_of_directed G hG.directed_le).1 hy
  choose! μ hμ using hmemL
  let h : Set ℕ → (L →ₗ[R] T) := fun S =>
    { toFun := fun y => s S y (μ y)
      map_add' := fun y z => by
        have hy := hμ y y.property
        have hz := hμ z z.property
        have hyz := hμ (y + z : L) (y + z : L).property
        set M := μ y + μ z + μ (y + z : L)
        have hyM : (y : R) ∈ G M := hG (by omega) hy
        have hzM : (z : R) ∈ G M := hG (by omega) hz
        have hyzM : ((y + z : L) : R) ∈ G M := hG (by omega) hyz
        rw [hs_eq S _ _ M hyz hyzM, hs_eq S _ _ M hy hyM, hs_eq S _ _ M hz hzM,
          Submodule.coe_add, hs_add]
      map_smul' := fun r y => by
        have hy := hμ y y.property
        have hry := hμ (r • y : L) (r • y : L).property
        set M := μ y + μ (r • y : L)
        have hyM : (y : R) ∈ G M := hG (by omega) hy
        have hryM : ((r • y : L) : R) ∈ G M := hG (by omega) hry
        rw [hs_eq S _ _ M hry hryM, hs_eq S _ _ M hy hyM, Submodule.coe_smul, smul_eq_mul,
          hs_smul, RingHom.id_apply] }
  choose g hg using fun S => hT L (h S)
  refine ⟨fun S => g S 1, fun S S' hSS' => ?_⟩
  simp only at hSS'
  have hxL : ∀ i, x i ∈ L := fun i => Submodule.mem_iSup_of_mem (i + 1) (hx i)
  have hval : ∀ S i, x i • g S 1 = s S (x i) (i + 1) := by
    intro S i
    rw [← map_smul, smul_eq_mul, mul_one, hg S _ (hxL i)]
    exact hs_eq S _ _ _ (hμ _ (hxL i)) (hx i)
  have key : ∀ i, (i ∈ S ↔ i ∈ S') := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      have e := hval S i
      rw [hSS', hval S' i] at e
      have hlow : s S (x i) i = s S' (x i) i := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ih j (Finset.mem_range.1 hj)]
      have e' : s S' (x i) (i + 1) = s S' (x i) i +
          (if i ∈ S' then x i • t i else 0) := Finset.sum_range_succ _ _
      have e'' : s S (x i) (i + 1) = s S (x i) i +
          (if i ∈ S then x i • t i else 0) := Finset.sum_range_succ _ _
      rw [e', e'', hlow, add_right_inj] at e
      by_cases hi : i ∈ S <;> by_cases hi' : i ∈ S'
      · exact iff_of_true hi hi'
      · simp only [hi, hi', ↓reduceIte] at e
        exact (hxt i e.symm).elim
      · simp only [hi, hi', ↓reduceIte] at e
        exact (hxt i e).elim
      · exact iff_of_false hi hi'
  exact Set.ext key

/-! ## Hulls are Noetherian -/

/-- No strictly increasing chain of left ideals lies inside a hull. -/
theorem not_strictMono (hcog : P_102.{u}.left R) (hcard : Cardinal.mk R < 2 ^ Cardinal.aleph0)
    {I : SimpleClass R → Submodule R R} {f u : SimpleClass R → R}
    (hD : ∀ c, HullData c.rep (I c) (f c) (u c)) {I₀ : Submodule R R} {f₀ u₀ : R}
    (hD₀ : HullData m I₀ f₀ u₀) (hm : m.IsMaximal) (F : ℕ → Submodule R R) (hF : StrictMono F)
    (hle : ∀ k, F k ≤ I₀) : False := by
  classical
  choose n hnF hnF' using fun k => IsConcreteLE.exists_of_lt (hF (Nat.lt_succ_self k))
  -- for each `k`, a map out of `R ⧸ F k` into a hull, nonzero at `n k`
  have hmap : ∀ k, ∃ c : SimpleClass R, ∃ t ∈ I c, (∀ y ∈ F k, y * t = 0) ∧ n k * t ≠ 0 := by
    intro k
    set q : R ⧸ F k := Submodule.Quotient.mk (n k)
    have hq : q ≠ 0 := by rw [Ne, Submodule.Quotient.mk_eq_zero]; exact hnF' k
    obtain ⟨p, hp, hle'⟩ := Ideal.exists_le_maximal (Ideal.torsionOf R _ q)
      (by rwa [Ne, Ideal.torsionOf_eq_top_iff])
    set c := SimpleClass.mk p hp
    obtain ⟨e⟩ := SimpleClass.mk_eq_mk.1 (SimpleClass.mk_rep c)
    obtain ⟨t₀, ht₀, hann⟩ := (hD c).exists_elt e.symm
    have hT : Module.Baer R (I c) := Module.Baer.of_injective (hD c).injective
    obtain ⟨g, hg⟩ := exists_linearMap_apply_eq hT q (⟨t₀, ht₀⟩ : I c) (fun r hr =>
      Subtype.ext ((hann r).2 (hle' ((Ideal.mem_torsionOf_iff _ _).2 hr))))
    have hgy : ∀ y : R, (g (Submodule.Quotient.mk y) : R) = y * (g (Submodule.Quotient.mk 1)) := by
      intro y
      rw [← smul_eq_mul, ← Submodule.coe_smul, ← map_smul, ← Submodule.Quotient.mk_smul,
        smul_eq_mul, mul_one]
    refine ⟨c, g (Submodule.Quotient.mk 1), (g _).property, fun y hy => ?_, ?_⟩
    · rw [← hgy, (Submodule.Quotient.mk_eq_zero _).2 hy, map_zero, Submodule.coe_zero]
    · rw [← hgy, hg]
      intro h0
      exact hp.ne_top ((Ideal.eq_top_iff_one p).2 ((hann 1).1 (by rw [one_mul]; exact h0)))
  choose c t ht htF htn using hmap
  set D := {c : SimpleClass R | ∃ t ∈ I c, f₀ * t ≠ 0}
  have hDfin := finite_classes hcog hcard hD hD₀ hm
  have hcD : ∀ k, c k ∈ D := by
    intro k
    refine ⟨t k, ht k, fun h0 => htn k ?_⟩
    rw [← hD₀.mul_f _ (hle (k + 1) (hnF k)), mul_assoc, h0, mul_zero]
  have : Finite D := hDfin.to_subtype
  obtain ⟨⟨cs, hcs⟩, hinf⟩ := Finite.exists_infinite_fiber (fun k => (⟨c k, hcD k⟩ : D))
  set K : Set ℕ := (fun k => (⟨c k, hcD k⟩ : D)) ⁻¹' {⟨cs, hcs⟩}
  have hK : K.Infinite := Set.infinite_coe_iff.1 hinf
  have hKp : (Set.ofPred fun k => k ∈ K).Infinite := hK
  let e : ℕ → ℕ := Nat.nth fun k => k ∈ K
  have he : StrictMono e := Nat.nth_strictMono hKp
  have heK : ∀ i, c (e i) = cs := fun i => by
    have h := Nat.nth_mem_of_infinite hKp i
    exact congrArg Subtype.val (Set.mem_singleton_iff.1 (Set.mem_preimage.1 h))
  have hT : Module.Baer R (I cs) := Module.Baer.of_injective (hD cs).injective
  obtain ⟨Φ, hΦ⟩ := exists_injective_set_of_chain hT (fun i => F (e i))
    (hF.monotone.comp he.monotone) (fun i => (⟨t (e i), heK i ▸ ht (e i)⟩ : I cs))
    (fun i => n (e i))
    (fun i => hF.monotone (Nat.succ_le_of_lt (he (Nat.lt_succ_self i))) (hnF (e i)))
    (fun i y hy => Subtype.ext (htF (e i) y hy))
    (fun i h0 => htn (e i) (congrArg Subtype.val h0))
  exact false_of_injective hΦ Subtype.val_injective hcard

/-- **Each hull is a Noetherian module.** -/
theorem isNoetherian_hull (hcog : P_102.{u}.left R) (hcard : Cardinal.mk R < 2 ^ Cardinal.aleph0)
    {I : SimpleClass R → Submodule R R} {f u : SimpleClass R → R}
    (hD : ∀ c, HullData c.rep (I c) (f c) (u c)) (c : SimpleClass R) : IsNoetherian R (I c) := by
  rw [isNoetherian_iff, WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun a => ?_⟩
  refine not_strictMono hcog hcard hD (hD c) c.rep_isMaximal (fun k => (a k).map (I c).subtype)
    (strictMono_nat_of_lt_succ fun k => Submodule.map_strictMono_of_injective
      (I c).injective_subtype ((a.map_rel_iff).2 (Nat.lt_succ_self k)))
    (fun k => Submodule.map_subtype_le _ _)

/-! ## The theorem -/

/-- **A left cogenerator ring with `|R| < 2^ℵ₀` is a left max ring.** -/
theorem P_148_left_of_P_102_left_of_mk_lt (hcog : P_102.{u}.left R)
    (hcard : Cardinal.mk R < 2 ^ Cardinal.aleph0) : P_148.left R := by
  intro M _ _ hM
  choose I f u hD using fun c : SimpleClass R => exists_hullData hcog c.rep_isMaximal
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal (Ideal.torsionOf R M x)
    (by rwa [Ne, Ideal.torsionOf_eq_top_iff])
  set c := SimpleClass.mk p hp
  obtain ⟨e⟩ := SimpleClass.mk_eq_mk.1 (SimpleClass.mk_rep c)
  obtain ⟨t₀, ht₀, hann⟩ := (hD c).exists_elt e.symm
  have hT : Module.Baer R (I c) := Module.Baer.of_injective (hD c).injective
  obtain ⟨g, hg⟩ := exists_linearMap_apply_eq hT x (⟨t₀, ht₀⟩ : I c) (fun r hr =>
    Subtype.ext ((hann r).2 (hle ((Ideal.mem_torsionOf_iff _ _).2 hr))))
  have hgx : g x ≠ 0 := by
    rw [hg]
    intro h0
    exact hp.ne_top ((Ideal.eq_top_iff_one p).2
      ((hann 1).1 (by rw [one_mul]; exact congrArg Subtype.val h0)))
  have : IsNoetherian R (I c) := isNoetherian_hull hcog hcard hD c
  have : Nontrivial (LinearMap.range g) :=
    ⟨⟨⟨g x, x, rfl⟩, 0, fun h => hgx (congrArg Subtype.val h)⟩⟩
  rcases IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule R (LinearMap.range g)) with
    h | ⟨K, hK, -⟩
  · exact absurd h bot_ne_top
  · exact ⟨K.comap g.rangeRestrict, (Submodule.isCoatom_comap_iff g.surjective_rangeRestrict).2 hK⟩

/-- **A countable left cogenerator ring is a left max ring.** -/
theorem P_148_left_of_P_102_left_of_countable [Countable R] (hcog : P_102.{u}.left R) :
    P_148.left R := by
  refine P_148_left_of_P_102_left_of_mk_lt hcog ?_
  calc Cardinal.mk R ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    _ < 2 ^ Cardinal.aleph0 := Cardinal.cantor _

end CountCogMax

end DartLean
