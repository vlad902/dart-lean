module

public import DartLean.Slop.CSContinuous.KaschCSSemiperfect
public import DartLean.Slop.Injectivity.FaithPage
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.Injectivity.BabaOshiro
public import DartLean.Slop.Socle.SocleSimpleCells
public import DartLean.Slop.CSContinuous.Continuous

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Semiperfect + left continuous + essential left socle ⟺ left CS + two-sided Kasch

Nicholson–Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts 158 (2003), Lemma 4.5, Lemma 4.11
and Corollary 4.13, with a self-contained elementwise argument.

**Elementwise vocabulary.**  `IsMinElt k` says `R k` is a minimal left ideal.  For a local
idempotent `e` its *type* `typ e` is the isotypic component of `R̄ ē` in `R̄ = R ⧸ J(R)`; there are
finitely many (`R̄` is semisimple), and `typ e = typ f ↔ e R f ⊄ J` (`typ_eq_iff`).  If
`g R f ⊄ J` with `f` local, then `R f` is a retract of `R g` (`exists_retract`).

**Counting.**  Both directions are a pigeonhole on the finite set of types (`pigeon`):

* (⟹, `exists_isMinElt_of_kasch`) left Kasch gives, for each local `e`, a minimal left ideal
  `R x` of type `e` inside some `R f_e`, `f_e` local; `R f_e` is *uniform* (left CS + C2,
  `exists_mul_eq_of_isMinElt`), so `typ f_e` determines `typ e`.  Hence every type is some
  `typ f_e`, and every `R g` (`g` local) contains a minimal left ideal: `soc(_R R)` is essential.
* (⟸, `exists_isMinElt_mul_ne_zero`) essential socle gives a minimal `R y_f ⊆ R f` for each local
  `f`; its type determines `typ f` (`typ_eq_of_rel`, a graph argument in the left CS + C2 ring,
  using `Sl · J = 0`, `socle_mul_jacobson`), so every type is the type of a minimal left ideal: left
  Kasch.  Right Kasch: a maximal right ideal `T ⊇ (1 - e) R` with `e T ⊆ J` is killed by
  `soc(_R R) ∩ R e ≠ 0`.
-/

namespace ContKasch

variable {R : Type u} [Ring R]

/-! ### Minimal elements -/

/-- `k` generates a minimal left ideal: `k ≠ 0` and `k ∈ R (t k)` whenever `t k ≠ 0`. -/
def IsMinElt (k : R) : Prop := k ≠ 0 ∧ ∀ t : R, t * k ≠ 0 → ∃ u : R, u * (t * k) = k

theorem IsMinElt.mul_left {k t : R} (hk : IsMinElt k) (h : t * k ≠ 0) : IsMinElt (t * k) := by
  refine ⟨h, fun s hs => ?_⟩
  obtain ⟨u, hu⟩ := hk.2 (s * t) (by rwa [mul_assoc])
  exact ⟨t * u, by rw [mul_assoc, ← mul_assoc s, hu]⟩

theorem IsMinElt.mul_right {k b : R} (hk : IsMinElt k) (h : k * b ≠ 0) : IsMinElt (k * b) := by
  refine ⟨h, fun t ht => ?_⟩
  have htk : t * k ≠ 0 := fun h0 => ht (by rw [← mul_assoc, h0, zero_mul])
  obtain ⟨u, hu⟩ := hk.2 t htk
  exact ⟨u, by rw [← mul_assoc t, ← mul_assoc, hu]⟩

theorem IsMinElt.isAtom {k : R} (hk : IsMinElt k) : IsAtom (Ideal.span {k}) := by
  refine ⟨fun h => hk.1 (Ideal.span_singleton_eq_bot.mp h), fun I hI => ?_⟩
  by_contra hne
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (hI.le hxI)
  obtain ⟨u, hu⟩ := hk.2 t hx0
  apply hI.not_ge
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hu]
  exact I.mul_mem_left u hxI

theorem IsMinElt.mem_socle {k : R} (hk : IsMinElt k) : k ∈ Ring.socle R :=
  le_socle_of_isAtom hk.isAtom (Ideal.mem_span_singleton_self k)

theorem IsMinElt.jac_mul {k j : R} (hk : IsMinElt k) (hj : j ∈ Ring.jacobson R) : j * k = 0 :=
  jacobson_mul_socle_eq_zero hj hk.mem_socle

theorem isMinElt_of_isAtom {I : Ideal R} (hI : IsAtom I) {x : R} (hx : x ∈ I) (hx0 : x ≠ 0) :
    IsMinElt x := by
  refine ⟨hx0, fun t ht => ?_⟩
  have hle : Ideal.span {t * x} ≤ I := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact I.mul_mem_left t hx
  have heq := (hI.le_iff.mp hle).resolve_left (fun h => ht (Ideal.span_singleton_eq_bot.mp h))
  have : x ∈ Ideal.span {t * x} := heq ▸ hx
  exact Ideal.mem_span_singleton'.mp this

/-! ### Local idempotents -/

/-- In a local corner `fRf` the only nonzero idempotent is `f`. -/
theorem eq_of_isIdempotentElem {f a : R} (hf : IsLocalIdempotent f) (ha : IsIdempotentElem a)
    (hfa : f * a = a) (haf : a * f = a) (ha0 : a ≠ 0) : a = f := by
  rcases hf.mem_jacobson_or_isUnit a hfa haf with hJ | ⟨b, -, -, hab, -⟩
  · exact absurd (eq_zero_of_isIdempotentElem_of_mem_jacobson ha hJ) ha0
  · calc a = a * (a * b) := by rw [hab, haf]
      _ = f := by rw [← mul_assoc, ha.eq, hab]

/-- `R f` (`f` local) is indecomposable: a nonzero summand of `R` inside it is all of it. -/
theorem span_eq_of_isCompl {f : R} (hf : IsLocalIdempotent f) {I I' : Ideal R}
    (hI : IsCompl I I') (hle : I ≤ Ideal.span {f}) (hne : I ≠ ⊥) : I = Ideal.span {f} := by
  obtain ⟨g, hg, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hI
  have hgf : g * f = g :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hf.isIdempotentElem).mp
      (hle (Ideal.mem_span_singleton_self g))
  have hg0 : g ≠ 0 := fun h => hne (Ideal.span_singleton_eq_bot.mpr h)
  have hidem : IsIdempotentElem (f * g) := by
    change f * g * (f * g) = f * g
    rw [mul_assoc, ← mul_assoc g, hgf, hg.eq]
  have hfg0 : f * g ≠ 0 := fun h => hg0 (by
    calc g = g * f * g := by rw [hgf, hg.eq]
      _ = 0 := by rw [mul_assoc, h, mul_zero])
  have hfg := eq_of_isIdempotentElem hf hidem (by rw [← mul_assoc, hf.isIdempotentElem.eq])
    (by rw [mul_assoc, hgf]) hfg0
  refine le_antisymm hle ?_
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hfg]
  exact Ideal.mul_mem_left _ f (Ideal.mem_span_singleton_self g)

/-- `J(R)` is semiprime: `x R x ⊆ J ⟹ x ∈ J`. -/
theorem mem_jacobson_of_forall_mul_mul {x : R} (h : ∀ r : R, x * r * x ∈ Ring.jacobson R) :
    x ∈ Ring.jacobson R := by
  refine mem_jacobson_iff_isUnit.mpr fun y z => ?_
  set w := y * x * z with hw
  have hww : w * w ∈ Ring.jacobson R := by
    have : w * w = y * (x * (z * y) * x) * z := by rw [hw]; noncomm_ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (h _))
  have hu : IsUnit ((1 + w) * (1 - w)) := by
    have := mem_jacobson_iff_isUnit.mp hww (-1) 1
    convert this using 1; noncomm_ring
  have hc : Commute (1 + w) (1 - w) := by
    simp only [Commute, SemiconjBy]; noncomm_ring
  exact ((hc.isUnit_mul_iff).mp hu).1

/-- **Local atom.**  If `e` is local and `x e ∉ J` then `ē ∈ R̄ x̄ ē`. -/
theorem exists_sub_mem_of_not_mem {e x : R} (he : IsLocalIdempotent e)
    (hx : x * e ∉ Ring.jacobson R) : ∃ s : R, e - s * (x * e) ∈ Ring.jacobson R := by
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have hle : (Ideal.span {π (x * e)} : Ideal (R ⧸ Ring.jacobson R)) ≤ Ideal.span {π e} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hne : (Ideal.span {π (x * e)} : Ideal (R ⧸ Ring.jacobson R)) ≠ ⊥ := fun h =>
    hx (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.span_singleton_eq_bot.mp h))
  have heq := (he.isAtom_span_quotient.le_iff.mp hle).resolve_left hne
  have hmem : π e ∈ Ideal.span {π (x * e)} := heq ▸ Ideal.mem_span_singleton_self _
  obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s'
  refine ⟨s, ?_⟩
  rw [← Ideal.Quotient.eq, map_mul]
  exact hs'.symm

/-- **Retract.**  If `f` is local, `g² = g` and `g c f ∉ J`, then `R f` is a retract of `R g`:
there are `a ∈ fRg`, `b ∈ gRf` with `a b = f`. -/
theorem exists_retract {f g c : R} (hf : IsLocalIdempotent f) (hg : IsIdempotentElem g)
    (hc : g * c * f ∉ Ring.jacobson R) :
    ∃ a b : R, f * a = a ∧ a * g = a ∧ g * b = b ∧ b * f = b ∧ a * b = f := by
  have hfi := hf.isIdempotentElem
  obtain ⟨s, hs⟩ := exists_sub_mem_of_not_mem hf hc
  set c₀ := g * c * f with hc₀
  have hgc₀ : g * c₀ = c₀ := by rw [hc₀, ← mul_assoc, ← mul_assoc, hg.eq]
  have hc₀f : c₀ * f = c₀ := by rw [hc₀, mul_assoc, hfi.eq]
  set w := f * s * g * c₀ with hw
  have hw' : w = f * (s * c₀) := by rw [hw, mul_assoc (f * s), hgc₀, mul_assoc]
  have hfw : f * w = w := by rw [hw', ← mul_assoc, hfi.eq]
  have hwf : w * f = w := by rw [hw', mul_assoc, mul_assoc, hc₀f]
  have hwJ : w ∉ Ring.jacobson R := by
    intro hJ
    apply hf.not_mem_jacobson
    have h1 : f * (f - s * c₀) ∈ Ring.jacobson R := Ideal.mul_mem_left _ f hs
    have h2 : f = f * (f - s * c₀) + w := by rw [hw', mul_sub, hfi.eq]; abel
    rw [h2]; exact Ideal.add_mem _ h1 hJ
  rcases hf.mem_jacobson_or_isUnit w hfw hwf with hJ | ⟨d, hfd, hdf, -, hdw⟩
  · exact absurd hJ hwJ
  refine ⟨d * (f * s * g), c₀, ?_, ?_, hgc₀, hc₀f, ?_⟩
  · rw [← mul_assoc, hfd]
  · simp only [mul_assoc, hg.eq]
  · calc d * (f * s * g) * c₀ = d * w := by rw [hw]; simp only [mul_assoc]
      _ = f := hdw

/-- If in `exists_retract` `g` is local too, the retraction is an isomorphism: `b a = g`. -/
theorem mul_eq_of_retract {f g a b : R} (hg : IsLocalIdempotent g) (hfa : f * a = a)
    (hag : a * g = a) (hgb : g * b = b) (hbf : b * f = b) (hab : a * b = f) (hf0 : f ≠ 0) :
    b * a = g := by
  refine eq_of_isIdempotentElem hg ?_ (by rw [← mul_assoc, hgb]) (by rw [mul_assoc, hag]) ?_
  · change b * a * (b * a) = b * a
    rw [mul_assoc, ← mul_assoc a, hab, ← mul_assoc, hbf]
  · intro h0
    apply hf0
    calc f = f * (a * b) := by rw [← mul_assoc, hfa, hab]
      _ = a * (b * a) * b := by rw [show a * (b * a) * b = (a * b) * (a * b) by
          simp only [mul_assoc], hab]
      _ = 0 := by rw [h0, mul_zero, zero_mul]

/-! ### Maximal left ideals of a semiperfect ring -/

/-- Every maximal left ideal `m` of a semiperfect ring has a local idempotent `e` with
`1 - e ∈ m` and `R e ∩ m ⊆ J`. -/
theorem exists_local_of_isMaximal (hR : IsSemiperfectRing R) {m : Ideal R} (hm : m.IsMaximal) :
    ∃ e : R, IsLocalIdempotent e ∧ 1 - e ∈ m ∧ ∀ x : R, x * e ∈ m → x * e ∈ Ring.jacobson R := by
  obtain ⟨e, he, he0, h1e, hJ⟩ := hR.exists_idempotent_of_isMaximal hm
  refine ⟨e, FaithPage.isLocalIdempotent_of_isAtom_span_quotient he ⟨?_, fun N hN => ?_⟩, h1e, hJ⟩
  · intro h
    have := Ideal.span_singleton_eq_bot.mp h
    exact eq_zero_of_isIdempotentElem_of_mem_jacobson he (Ideal.Quotient.eq_zero_iff_mem.mp this)
      |> he0
  · by_contra hne
    obtain ⟨x', hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp (hN.le hxN)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
    rw [← map_mul] at hr'
    subst hr'
    have hre : r * e ∉ m := fun h => hx0 (Ideal.Quotient.eq_zero_iff_mem.mpr (hJ r h))
    have htop : m ⊔ Ideal.span {r * e} = ⊤ :=
      hm.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hre (h ▸ Ideal.mem_sup_right
        (Ideal.mem_span_singleton_self _)))
    have h1 : (1 : R) ∈ m ⊔ Ideal.span {r * e} := htop ▸ Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hye : y * e ∈ m := by
      have : y * e = y - y * (1 - e) := by noncomm_ring
      rw [this]; exact m.sub_mem hy (m.mul_mem_left y h1e)
    have hyeJ := hJ y hye
    apply hN.not_ge
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have : Ideal.Quotient.mk (Ring.jacobson R) e =
        Ideal.Quotient.mk (Ring.jacobson R) s * Ideal.Quotient.mk (Ring.jacobson R) (r * e) := by
      rw [← map_mul, Ideal.Quotient.eq]
      have : e - s * (r * e) = y * e := by
        have hy' : y = 1 - s * (r * e) := by rw [← hyz]; abel
        rw [hy', sub_mul, one_mul, mul_assoc s, mul_assoc r, he.eq]
      rw [this]; exact hyeJ
    rw [this]
    exact N.mul_mem_left _ hxN

/-- In a semiperfect ring every nonzero `k` is moved by some local idempotent: `e k ≠ 0`. -/
theorem exists_local_mul_ne_zero (hR : IsSemiperfectRing R) {k : R} (hk : k ≠ 0) :
    ∃ e : R, IsLocalIdempotent e ∧ e * k ≠ 0 := by
  let A : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R k)
  have hA : A ≠ ⊤ := fun h => hk (by
    have : (1 : R) ∈ A := h ▸ Submodule.mem_top
    simpa [A] using this)
  obtain ⟨m, hm, hAm⟩ := Ideal.exists_le_maximal A hA
  obtain ⟨e, he, h1e, -⟩ := exists_local_of_isMaximal hR hm
  refine ⟨e, he, fun h => hm.ne_top ?_⟩
  have heA : e ∈ m := hAm (by simpa [A] using h)
  exact (Ideal.eq_top_iff_one _).mpr (by simpa using m.add_mem heA h1e)

/-- **Every nonzero summand `R g` of a semiperfect ring has a local retract `R f`.** -/
theorem exists_local_retract (hR : IsSemiperfectRing R) {g : R} (hg : IsIdempotentElem g)
    (hg0 : g ≠ 0) : ∃ f a b : R, IsLocalIdempotent f ∧
      f * a = a ∧ a * g = a ∧ g * b = b ∧ b * f = b ∧ a * b = f := by
  have hA : Ideal.span {1 - g} ≠ ⊤ := fun h => hg0 (by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one _).mp h)
    rw [← one_mul g, ← hr, mul_assoc, sub_mul, one_mul, hg.eq, sub_self, mul_zero])
  obtain ⟨m, hm, hAm⟩ := Ideal.exists_le_maximal _ hA
  obtain ⟨f, hf, h1f, -⟩ := exists_local_of_isMaximal hR hm
  have h1g : 1 - g ∈ m := hAm (Ideal.mem_span_singleton_self _)
  have hfg : f * g ∉ Ring.jacobson R := fun hJ => hm.ne_top <| (Ideal.eq_top_iff_one _).mpr <| by
    have hJm : Ring.jacobson R ≤ m := Ring.jacobson_le_of_isMaximal m
    have h2 : (1 - f) * g ∈ m := by
      rw [show (1 - f) * g = (1 - f) - (1 - f) * (1 - g) by noncomm_ring]
      exact m.sub_mem h1f (m.mul_mem_left _ h1g)
    have : (1 : R) = f * g + (1 - f) * g + (1 - g) := by noncomm_ring
    rw [this]
    exact m.add_mem (m.add_mem (hJm hJ) h2) h1g
  have : ∃ r, g * r * f ∉ Ring.jacobson R := by
    by_contra hcon
    push Not at hcon
    exact hfg (mem_jacobson_of_forall_mul_mul fun r => by
      have : f * g * r * (f * g) = f * (g * r * f) * g := by noncomm_ring
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hcon r)))
  obtain ⟨r, hr⟩ := this
  obtain ⟨a, b, h⟩ := exists_retract hf hg hr
  exact ⟨f, a, b, hf, h⟩

/-! ### Types of local idempotents -/

/-- The **type** of `e`: the isotypic component of `R̄ ē` in `R̄ = R ⧸ J(R)`. -/
noncomputable def typ (e : R) : Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) :=
  isotypicComponent (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R)
    (Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) e} : Ideal (R ⧸ Ring.jacobson R))

theorem typ_mem {e : R} (he : IsLocalIdempotent e) :
    typ e ∈ isotypicComponents (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) :=
  ⟨_, isSimpleModule_iff_isAtom.mpr he.isAtom_span_quotient, rfl⟩

/-- `e R f ⊄ J` forces equal types (distinct isotypic components are disjoint two-sided ideals). -/
theorem typ_eq_of_not_mem {e f r : R} (he : IsLocalIdempotent e) (hf : IsLocalIdempotent f)
    (h : e * r * f ∉ Ring.jacobson R) : typ e = typ f := by
  by_contra hne
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have hdisj : Disjoint (typ e) (typ f) :=
    (sSupIndep_isotypicComponents _ _).pairwiseDisjoint (typ_mem he) (typ_mem hf) hne
  have : Ideal.IsTwoSided (typ e) := isFullyInvariant_iff_isTwoSided.mp
    (Submodule.IsFullyInvariant.of_mem_isotypicComponents (typ_mem he))
  have h1 : π e ∈ typ e := Submodule.le_isotypicComponent _ (Ideal.mem_span_singleton_self _)
  have h2 : π f ∈ typ f := Submodule.le_isotypicComponent _ (Ideal.mem_span_singleton_self _)
  have hx1 : π (e * r * f) ∈ typ e := by
    rw [map_mul, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h1)
  have hx2 : π (e * r * f) ∈ typ f := by
    rw [map_mul]
    exact (typ f).smul_mem _ h2
  have h0 := hdisj.le_bot ⟨hx1, hx2⟩
  exact h (Ideal.Quotient.eq_zero_iff_mem.mp ((Submodule.mem_bot _).mp h0))

/-- Equal types force `e R f ⊄ J`. -/
theorem exists_not_mem_of_typ_eq {e f : R} (he : IsLocalIdempotent e) (hf : IsLocalIdempotent f)
    (h : typ e = typ f) : ∃ r : R, e * r * f ∉ Ring.jacobson R := by
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have : IsSimpleModule (R ⧸ Ring.jacobson R) (Ideal.span {π e}) :=
    isSimpleModule_iff_isAtom.mpr he.isAtom_span_quotient
  have : IsSimpleModule (R ⧸ Ring.jacobson R) (Ideal.span {π f}) :=
    isSimpleModule_iff_isAtom.mpr hf.isAtom_span_quotient
  have hle : Ideal.span {π f} ≤ typ e := h ▸ Submodule.le_isotypicComponent _
  obtain ⟨ψ⟩ := isIsotypicOfType_submodule_iff.mp (IsIsotypicOfType.isotypicComponent _ _ _) _ hle
  set E : Ideal.span {π e} := ⟨π e, Ideal.mem_span_singleton_self _⟩
  set x : R ⧸ Ring.jacobson R := ((ψ.symm E : Ideal.span {π f}) : R ⧸ Ring.jacobson R)
  have hEE : (π e) • E = E := Subtype.ext (by
    change π e * π e = π e
    rw [← map_mul, he.isIdempotentElem.eq])
  have hx : π e * x = x := by
    change ((π e • ψ.symm E : Ideal.span {π f}) : R ⧸ Ring.jacobson R) = x
    rw [← map_smul, hEE]
  have hx0 : x ≠ 0 := by
    intro h0
    have : ψ.symm E = 0 := Subtype.ext h0
    rw [LinearEquiv.map_eq_zero_iff] at this
    exact he.not_mem_jacobson (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val this))
  obtain ⟨y', hy'⟩ := Ideal.mem_span_singleton'.mp (ψ.symm E).property
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  refine ⟨y, fun hJ => hx0 ?_⟩
  rw [← hx]
  change π e * ((ψ.symm E : Ideal.span {π f}) : R ⧸ Ring.jacobson R) = 0
  rw [← hy', ← mul_assoc, ← map_mul, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hJ

theorem typ_eq_iff {e f : R} (he : IsLocalIdempotent e) (hf : IsLocalIdempotent f) :
    typ e = typ f ↔ ∃ r : R, e * r * f ∉ Ring.jacobson R :=
  ⟨exists_not_mem_of_typ_eq he hf, fun ⟨_, hr⟩ => typ_eq_of_not_mem he hf hr⟩

/-- **Pigeonhole**: a self-map that is injective on a finite set of labels is surjective on it. -/
theorem pigeon {α β : Type*} [Finite β] (τ : α → β) (σ : α → α)
    (hinj : ∀ a a', τ (σ a) = τ (σ a') → τ a = τ a') (a : α) : ∃ a', τ (σ a') = τ a := by
  classical
  let rep : Set.range τ → α := fun s => s.property.choose
  have hrep : ∀ s : Set.range τ, τ (rep s) = s := fun s => s.property.choose_spec
  let F : Set.range τ → Set.range τ := fun s => ⟨τ (σ (rep s)), σ (rep s), rfl⟩
  have hF : Function.Injective F := by
    intro s s' h
    have h' : τ (σ (rep s)) = τ (σ (rep s')) := congrArg Subtype.val h
    apply Subtype.ext
    rw [← hrep s, ← hrep s']
    exact hinj _ _ h'
  obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.mp hF) ⟨τ a, a, rfl⟩
  exact ⟨rep s, congrArg Subtype.val hs⟩

/-- `pigeon` for local idempotents labelled by their types. -/
theorem pigeon_local (hR : IsSemiperfectRing R) (σ : {e : R // IsLocalIdempotent e} →
    {e : R // IsLocalIdempotent e})
    (hinj : ∀ a a', typ (σ a).val = typ (σ a').val → typ a.val = typ a'.val)
    (a : {e : R // IsLocalIdempotent e}) : ∃ a', typ (σ a').val = typ a.val := by
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hR.1
  let τ : {e : R // IsLocalIdempotent e} →
      isotypicComponents (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) :=
    fun a => ⟨typ a.val, typ_mem a.property⟩
  obtain ⟨a', ha'⟩ := pigeon τ σ (fun a a' h => Subtype.ext (hinj a a' (congrArg Subtype.val h))) a
  exact ⟨a', congrArg Subtype.val ha'⟩

/-! ### Left CS + C2 -/

/-- **Utumi**: in a left CS, left C2 ring every `j ∈ J` has essential left annihilator. -/
theorem isEssential_ker_of_mem_jacobson (hcs : IsCSRing R) (hC2 : IsC2Ring R) {j : R}
    (hj : j ∈ Ring.jacobson R) :
    IsEssential (LinearMap.ker (LinearMap.toSpanSingleton R R j)) := by
  set L : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R j) with hL
  have hmemL : ∀ x, x ∈ L ↔ x * j = 0 := fun x => by
    rw [hL, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  obtain ⟨D, ⟨D', hD⟩, hLD⟩ := hcs L
  obtain ⟨g, hg, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have hinj : ∀ u ∈ Ideal.span {1 - g}, u * j = 0 → u = 0 := by
    intro u hu huj
    have hmem : u ∈ Ideal.span {g} ⊓ Ideal.span {1 - g} := ⟨hLD.1 ((hmemL u).mpr huj), hu⟩
    rwa [(IsIdempotentElem.isCompl_span_singleton_one_sub hg).inf_eq_bot, Submodule.mem_bot] at hmem
  obtain ⟨I', hI'⟩ := KaschCS.isCompl_of_inj hC2 hg.one_sub hinj
  obtain ⟨h, hh, hheq⟩ := exists_isIdempotentElem_span_eq_of_isCompl hI'
  have hhJ : h ∈ Ring.jacobson R := by
    have : h ∈ Ideal.span {(1 - g) * j} := hheq ▸ Ideal.mem_span_singleton_self h
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp this
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hj)
  have hh0 := eq_zero_of_isIdempotentElem_of_mem_jacobson hh hhJ
  have h1gj : (1 - g) * j = 0 := by
    have : (1 - g) * j ∈ Ideal.span {h} := hheq ▸ Ideal.mem_span_singleton_self _
    rwa [hh0, Ideal.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at this
  have hg1 : g = 1 := (sub_eq_zero.mp (hinj _ (Ideal.mem_span_singleton_self _) h1gj)).symm
  rw [hg1, Ideal.span_singleton_one] at hLD
  exact isEssentialIn_top_iff.mp hLD

/-- **`Sl · J = 0`** in a left CS, left C2 ring. -/
theorem socle_mul_jacobson (hcs : IsCSRing R) (hC2 : IsC2Ring R) {x j : R} (hx : x ∈ Ring.socle R)
    (hj : j ∈ Ring.jacobson R) : x * j = 0 := by
  have hess := isEssential_ker_of_mem_jacobson hcs hC2 hj
  have hle : Ring.socle R ≤ LinearMap.ker (LinearMap.toSpanSingleton R R j) := TauCeti.socle_le fun p hp => by
    have hat : IsAtom p := isSimpleModule_iff_isAtom.mp hp
    have hne := hess p hat.1
    have := (hat.le_iff.mp (inf_le_right : _ ⊓ p ≤ p)).resolve_left hne
    exact this ▸ inf_le_left
  have := hle hx
  rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] at this

/-- **`R f` is uniform** (left CS + C2, `f` local): a minimal `R x ⊆ R f` lies in `R y` for every
nonzero `y ∈ R f`. -/
theorem exists_mul_eq_of_isMinElt (hcs : IsCSRing R) (hC2 : IsC2Ring R) {f x y : R}
    (hf : IsLocalIdempotent f) (hx : IsMinElt x) (hxf : x * f = x) (hy0 : y ≠ 0)
    (hyf : y * f = y) : ∃ v : R, v * y = x := by
  obtain ⟨D, ⟨D', hD⟩, hxD⟩ := hcs (Ideal.span {x})
  obtain ⟨h, hh, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have hxh : x * h = x :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hh).mp (hxD.1 (Ideal.mem_span_singleton_self x))
  have hmeet : ∀ u ∈ Ideal.span {h}, u ≠ 0 → ∃ p q : R, p * x = q * u ∧ p * x ≠ 0 := by
    intro u hu hu0
    have hle : Ideal.span {u} ≤ Ideal.span {h} := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hu
    have hne := hxD.2 _ hle (fun h0 => hu0 (Ideal.span_singleton_eq_bot.mp h0))
    obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hz1
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hz2
    exact ⟨p, q, hq.symm, hz0⟩
  have hinj : ∀ u ∈ Ideal.span {h}, u * f = 0 → u = 0 := by
    intro u hu huf
    by_contra hu0
    obtain ⟨p, q, hpq, hp0⟩ := hmeet u hu hu0
    apply hp0
    calc p * x = p * x * f := by rw [mul_assoc, hxf]
      _ = q * u * f := by rw [hpq]
      _ = 0 := by rw [mul_assoc, huf, mul_zero]
  obtain ⟨I', hI'⟩ := KaschCS.isCompl_of_inj hC2 hh hinj
  have hle : Ideal.span {h * f} ≤ Ideal.span {f} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f)
  have hne : Ideal.span {h * f} ≠ ⊥ := fun h0 => hx.1 (by
    have : x = x * (h * f) := by rw [← mul_assoc, hxh, hxf]
    rw [this, Ideal.span_singleton_eq_bot.mp h0, mul_zero])
  have heq := span_eq_of_isCompl hf hI' hle hne
  have hy : y ∈ Ideal.span {h * f} :=
    heq ▸ (TauCeti.mem_span_singleton_iff_mul_eq_self hf.isIdempotentElem).mpr hyf
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hy
  have hsh0 : s * h ≠ 0 := fun h0 => hy0 (by rw [← hs, ← mul_assoc, h0, zero_mul])
  obtain ⟨p, q, hpq, hp0⟩ :=
    hmeet (s * h) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self h)) hsh0
  have hpx : p * x = q * y := by
    calc p * x = p * x * f := by rw [mul_assoc, hxf]
      _ = q * (s * h) * f := by rw [hpq]
      _ = q * y := by rw [← hs]; simp only [mul_assoc]
  obtain ⟨u, hu⟩ := hx.2 p hp0
  exact ⟨u * q, by rw [mul_assoc, ← hpx, hu]⟩

/-! ### Kasch, elementwise -/

theorem isMinElt_of_ann {m : Ideal R} (hm : m.IsMaximal) {a : R} (ha : a ≠ 0)
    (hann : ∀ x ∈ m, x * a = 0) : IsMinElt a := by
  refine ⟨ha, fun t ht => ?_⟩
  have htm : t ∉ m := fun h => ht (hann t h)
  have htop : m ⊔ Ideal.span {t} = ⊤ :=
    hm.out.2 _ (lt_of_le_of_ne le_sup_left fun h => htm (h ▸ Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self _)))
  have h1 : (1 : R) ∈ m ⊔ Ideal.span {t} := htop ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  refine ⟨u, ?_⟩
  calc u * (t * a) = y * a + u * t * a := by rw [hann y hy, zero_add, mul_assoc]
    _ = a := by rw [← add_mul, hyz, one_mul]

theorem span_one_sub_ne_top {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    Ideal.span {1 - e} ≠ ⊤ := fun h => he0 (by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one _).mp h)
  rw [← one_mul e, ← hr, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero])

/-! ### (⟹) left Kasch ⟹ essential left socle -/

section Forward

variable (hR : IsSemiperfectRing R) (hcs : IsCSRing R) (hC2 : IsC2Ring R)
  (hK : ∀ m : Ideal R, m.IsMaximal → ∃ a : R, a ≠ 0 ∧ ∀ x ∈ m, x * a = 0)
include hR hcs hK

/-- For a local `e`, a minimal left ideal `R x` of type `e` (`e x = x`) inside some local `R f`. -/
theorem exists_data_fwd {e : R} (he : IsLocalIdempotent e) :
    ∃ f x : R, IsLocalIdempotent f ∧ IsMinElt x ∧ x * f = x ∧ e * x = x := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _
    (span_one_sub_ne_top he.isIdempotentElem he.ne_zero)
  obtain ⟨a, ha0, hann⟩ := hK m hm
  have ha := isMinElt_of_ann hm ha0 hann
  have hea : e * a = a := by
    have := hann _ (hle (Ideal.mem_span_singleton_self _))
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  obtain ⟨D, ⟨D', hD⟩, haD⟩ := hcs (Ideal.span {a})
  obtain ⟨h, hh, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have hah : a * h = a :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hh).mp (haD.1 (Ideal.mem_span_singleton_self a))
  have hh0 : h ≠ 0 := fun h0 => ha0 (by rw [← hah, h0, mul_zero])
  obtain ⟨f, c, d, hf, hfc, hch, hhd, hdf, hcd⟩ := exists_local_retract hR hh hh0
  have hc0 : c ≠ 0 := fun h0 => hf.ne_zero (by rw [← hcd, h0, zero_mul])
  have hle' : Ideal.span {c} ≤ Ideal.span {h} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hch]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self h)
  have hne := haD.2 _ hle' (fun h0 => hc0 (Ideal.span_singleton_eq_bot.mp h0))
  obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hz1
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hz2
  obtain ⟨u, hu⟩ := ha.2 p hz0
  have hauq : a = u * q * c := by rw [← hu, ← hq, mul_assoc]
  have hxc : a * d * c = a := by
    calc a * d * c = u * q * ((c * d) * c) := by rw [hauq]; simp only [mul_assoc]
      _ = a := by rw [hcd, hfc, hauq]
  have hx0 : a * d ≠ 0 := fun h0 => ha0 (by rw [← hxc, h0, zero_mul])
  refine ⟨f, a * d, hf, ha.mul_right hx0, ?_, by rw [← mul_assoc, hea]⟩
  rw [mul_assoc, hdf]

include hC2 in
/-- **(⟹) of N–Y Lemma 4.5**: every local `R g` contains a minimal left ideal. -/
theorem exists_isMinElt_of_kasch {g : R} (hg : IsLocalIdempotent g) :
    ∃ y : R, IsMinElt y ∧ y * g = y := by
  classical
  choose F X hF hX hXF hEX using fun e : {e : R // IsLocalIdempotent e} =>
    exists_data_fwd hR hcs hK e.property
  let σ : {e : R // IsLocalIdempotent e} → {e : R // IsLocalIdempotent e} := fun e => ⟨F e, hF e⟩
  have hinj : ∀ a a', typ (σ a).val = typ (σ a').val → typ a.val = typ a'.val := by
    intro a a' h
    obtain ⟨r, hr⟩ := exists_not_mem_of_typ_eq (hF a') (hF a) h.symm
    obtain ⟨c, d, hfc, hcg, hgd, hdf, hcd⟩ := exists_retract (hF a) (hF a').isIdempotentElem hr
    have hxc0 : X a * c ≠ 0 := fun h0 => (hX a).1 (by
      rw [← hXF a, ← hcd, ← mul_assoc, h0, zero_mul])
    obtain ⟨v, hv⟩ := exists_mul_eq_of_isMinElt hcs hC2 (hF a') (hX a') (hXF a') hxc0
      (by rw [mul_assoc, hcg])
    have hne : a'.val * v * a.val * X a ≠ 0 := by
      intro h0
      apply (hX a').1
      calc X a' = a'.val * (v * (X a * c)) := by rw [hv, hEX a']
        _ = a'.val * v * (a.val * X a) * c := by rw [hEX a]; simp only [mul_assoc]
        _ = 0 := by rw [← mul_assoc (a'.val * v), h0, zero_mul]
    exact (typ_eq_of_not_mem a'.property a.property fun hJ => hne ((hX a).jac_mul hJ)).symm
  obtain ⟨a, ha⟩ := pigeon_local hR σ hinj ⟨g, hg⟩
  obtain ⟨r, hr⟩ := exists_not_mem_of_typ_eq hg (hF a) ha.symm
  obtain ⟨c, d, hfc, hcg, hgd, hdf, hcd⟩ := exists_retract (hF a) hg.isIdempotentElem hr
  have hxc0 : X a * c ≠ 0 := fun h0 => (hX a).1 (by
    rw [← hXF a, ← hcd, ← mul_assoc, h0, zero_mul])
  exact ⟨X a * c, (hX a).mul_right hxc0, by rw [mul_assoc, hcg]⟩

include hC2 in
/-- **(⟹) of N–Y Cor. 4.13, socle part**: `soc(_R R)` is essential. -/
theorem isEssential_socle_of_kasch : IsEssential (Ring.socle R) := by
  intro K hK0
  obtain ⟨D, ⟨D', hD⟩, hKD⟩ := hcs K
  obtain ⟨h, hh, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have hh0 : h ≠ 0 := fun h0 => hK0 (eq_bot_iff.mpr (hKD.1.trans (by
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl])))
  obtain ⟨f, c, d, hf, hfc, hch, hhd, hdf, hcd⟩ := exists_local_retract hR hh hh0
  obtain ⟨y, hy, hyf⟩ := exists_isMinElt_of_kasch hR hcs hC2 hK hf
  have hyc0 : y * c ≠ 0 := fun h0 => hy.1 (by rw [← hyf, ← hcd, ← mul_assoc, h0, zero_mul])
  have hle : Ideal.span {y * c} ≤ Ideal.span {h} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hch, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self h)
  have hne := hKD.2 _ hle (fun h0 => hyc0 (Ideal.span_singleton_eq_bot.mp h0))
  obtain ⟨z, ⟨hzK, hz⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  intro h0
  have hmem : p * (y * c) ∈ Ring.socle R ⊓ K := ⟨((hy.mul_right hyc0).mul_left hz0).mem_socle, hzK⟩
  rw [h0, Submodule.mem_bot] at hmem
  exact hz0 hmem

end Forward

/-! ### (⟸) essential left socle ⟹ two-sided Kasch -/

section Backward

variable (hcs : IsCSRing R) (hC2 : IsC2Ring R)
include hcs hC2

/-- **The graph argument.**  If minimal `R k ⊆ R f` and `R k' ⊆ R f'` (`f, f'` local) are both
moved by the same local `e`, then `typ f = typ f'`. -/
theorem typ_eq_of_rel {e f f' k k' : R} (he : IsLocalIdempotent e) (hf : IsLocalIdempotent f)
    (hf' : IsLocalIdempotent f') (hk : IsMinElt k) (hkf : k * f = k) (hk' : IsMinElt k')
    (hk'f : k' * f' = k') (hek : e * k ≠ 0) (hek' : e * k' ≠ 0) : typ f = typ f' := by
  by_contra hne
  have hJ1 : ∀ r, f * r * f' ∈ Ring.jacobson R := fun r => by
    by_contra h; exact hne (typ_eq_of_not_mem hf hf' h)
  have hJ2 : ∀ r, f' * r * f ∈ Ring.jacobson R := fun r => by
    by_contra h; exact hne (typ_eq_of_not_mem hf' hf h).symm
  set k₁ := e * k with hk₁
  set k₂ := e * k' with hk₂
  have hm1 : IsMinElt k₁ := hk.mul_left hek
  have hm2 : IsMinElt k₂ := hk'.mul_left hek'
  have hk₁f : k₁ * f = k₁ := by rw [hk₁, mul_assoc, hkf]
  have hk₂f : k₂ * f' = k₂ := by rw [hk₂, mul_assoc, hk'f]
  have hann : ∀ z : R, IsMinElt z → e * z = z → ∀ x : R, x * z = 0 ↔ x * e ∈ Ring.jacobson R := by
    intro z hz hez x
    constructor
    · intro hxz
      by_contra hxe
      obtain ⟨s, hs⟩ := exists_sub_mem_of_not_mem he hxe
      apply hz.1
      calc z = e * z := hez.symm
        _ = (e - s * (x * e)) * z + s * (x * (e * z)) := by noncomm_ring
        _ = 0 := by rw [hz.jac_mul hs, hez, hxz, mul_zero, add_zero]
    · intro hxe
      rw [← hez, ← mul_assoc]
      exact hz.jac_mul hxe
  have he1 : e * k₁ = k₁ := by rw [hk₁, ← mul_assoc, he.isIdempotentElem.eq]
  have he2 : e * k₂ = k₂ := by rw [hk₂, ← mul_assoc, he.isIdempotentElem.eq]
  have hsame : ∀ x, x * k₁ = 0 ↔ x * k₂ = 0 := fun x =>
    (hann _ hm1 he1 x).trans (hann _ hm2 he2 x).symm
  have hk₂f0 : k₂ * f = 0 := by
    have : k₂ * f = k₂ * (f' * 1 * f) := by rw [mul_one, ← mul_assoc, hk₂f]
    rw [this]
    exact socle_mul_jacobson hcs hC2 hm2.mem_socle (hJ2 1)
  have hk₁f'0 : k₁ * f' = 0 := by
    have : k₁ * f' = k₁ * (f * 1 * f') := by rw [mul_one, ← mul_assoc, hk₁f]
    rw [this]
    exact socle_mul_jacobson hcs hC2 hm1.mem_socle (hJ1 1)
  obtain ⟨D, ⟨D', hD⟩, hXD⟩ := hcs (Ideal.span {k₁ - k₂})
  obtain ⟨h, hh, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have hmemh : ∀ z, z ∈ Ideal.span {h} ↔ z * h = z :=
    fun z => TauCeti.mem_span_singleton_iff_mul_eq_self hh
  have hinj : ∀ φ : R, (∀ p : R, p * (k₁ - k₂) * φ = 0 → p * (k₁ - k₂) = 0) →
      ∀ u ∈ Ideal.span {h}, u * φ = 0 → u = 0 := by
    intro φ hφ u hu huφ
    by_contra hu0
    have hle : Ideal.span {u} ≤ Ideal.span {h} := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hu
    have hne' := hXD.2 _ hle (fun h0 => hu0 (Ideal.span_singleton_eq_bot.mp h0))
    obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hz1
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hz2
    apply hz0
    apply hφ
    rw [← hq, mul_assoc, huφ, mul_zero]
  have hφf : ∀ p : R, p * (k₁ - k₂) * f = 0 → p * (k₁ - k₂) = 0 := by
    intro p hp
    have e1 : p * (k₁ - k₂) * f = p * k₁ := by
      rw [mul_sub, sub_mul, mul_assoc p k₁, hk₁f, mul_assoc p k₂, hk₂f0, mul_zero, sub_zero]
    rw [e1] at hp
    rw [mul_sub, hp, (hsame p).mp hp, sub_zero]
  have hφf' : ∀ p : R, p * (k₁ - k₂) * f' = 0 → p * (k₁ - k₂) = 0 := by
    intro p hp
    have e1 : p * (k₁ - k₂) * f' = -(p * k₂) := by
      rw [mul_sub, sub_mul, mul_assoc p k₁, hk₁f'0, mul_assoc p k₂, hk₂f, mul_zero, zero_sub]
    rw [e1, neg_eq_zero] at hp
    rw [mul_sub, hp, (hsame p).mpr hp, sub_zero]
  have hinjf := hinj f hφf
  obtain ⟨I1, hI1⟩ := KaschCS.isCompl_of_inj hC2 hh hinjf
  obtain ⟨I2, hI2⟩ := KaschCS.isCompl_of_inj hC2 hh (hinj f' hφf')
  have hXh : (k₁ - k₂) * h = k₁ - k₂ := (hmemh _).mp (hXD.1 (Ideal.mem_span_singleton_self _))
  have hspan : ∀ φ : R, IsLocalIdempotent φ → (∃ I' : Ideal R, IsCompl (Ideal.span {h * φ}) I') →
      (k₁ - k₂) * φ ≠ 0 → Ideal.span {h * φ} = Ideal.span {φ} := by
    rintro φ hφ ⟨I', hI'⟩ h0
    refine span_eq_of_isCompl hφ hI' ?_ fun hb => h0 ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self φ)
    · rw [← hXh, mul_assoc, Ideal.span_singleton_eq_bot.mp hb, mul_zero]
  have heq1 := hspan f hf ⟨I1, hI1⟩ (by
    rw [sub_mul, hk₁f, hk₂f0, sub_zero]; exact hm1.1)
  have heq2 := hspan f' hf' ⟨I2, hI2⟩ (by
    rw [sub_mul, hk₂f, hk₁f'0, zero_sub, neg_ne_zero]; exact hm2.1)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp
    (heq1 ▸ Ideal.mem_span_singleton_self f : f ∈ Ideal.span {h * f})
  obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton'.mp
    (heq2 ▸ Ideal.mem_span_singleton_self f' : f' ∈ Ideal.span {h * f'})
  set y := f * s * h with hy
  set x := s' * h with hx
  set c := x * f with hc
  have hyh : y * h = y := by rw [hy, mul_assoc, hh.eq]
  have hyf : y * f = f := by
    rw [hy, mul_assoc, mul_assoc, hs, hf.isIdempotentElem.eq]
  have hxh : x * h = x := by rw [hx, mul_assoc, hh.eq]
  have hxeq : x = c * y := by
    have h1 : x - c * y ∈ Ideal.span {h} := by
      rw [hmemh, sub_mul, hxh, mul_assoc, hyh]
    have h2 : (x - c * y) * f = 0 := by
      have hcf : c * f = c := by rw [hc, mul_assoc, hf.isIdempotentElem.eq]
      rw [sub_mul, mul_assoc c, hyf, ← hc, hcf, sub_self]
    exact sub_eq_zero.mp (hinjf _ h1 h2)
  apply hf'.not_mem_jacobson
  have hf'eq : f' = c * (f * (s * h) * f') := by
    calc f' = x * f' := by rw [hx, mul_assoc, hs']
      _ = c * y * f' := by rw [← hxeq]
      _ = c * (f * (s * h) * f') := by rw [hy]; simp only [mul_assoc]
  rw [hf'eq]
  exact Ideal.mul_mem_left _ _ (hJ1 _)

omit hcs hC2 in
/-- Moving minimal left ideals along equal types. -/
theorem rel_of_typ_eq {e e' f z : R} (he : IsLocalIdempotent e) (he' : IsLocalIdempotent e')
    (h : typ e = typ e') (hz : IsMinElt z) (hzf : z * f = z) (hez : e' * z ≠ 0) :
    ∃ k : R, IsMinElt k ∧ k * f = k ∧ e * k ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_not_mem_of_typ_eq he he' h
  obtain ⟨a, b, hea, hae, heb, hbe, hab⟩ := exists_retract he' he.isIdempotentElem hr
  have hbz : b * z ≠ 0 := fun h0 => hez (by rw [← hab, mul_assoc, h0, mul_zero])
  refine ⟨b * z, hz.mul_left hbz, by rw [mul_assoc, hzf], ?_⟩
  rwa [← mul_assoc, heb]

variable (hR : IsSemiperfectRing R) (hsoc : IsEssential (Ring.socle R))
include hR hsoc

/-- **(⟸) of N–Y Lemma 4.11**: every local `e` moves some minimal left ideal. -/
theorem exists_isMinElt_mul_ne_zero {e : R} (he : IsLocalIdempotent e) :
    ∃ k : R, IsMinElt k ∧ e * k ≠ 0 := by
  classical
  have hdata : ∀ f : {f : R // IsLocalIdempotent f}, ∃ y : R, IsMinElt y ∧ y * f.val = y := by
    rintro ⟨f, hf⟩
    have hne := hsoc (Ideal.span {f}) (fun h0 => hf.ne_zero (Ideal.span_singleton_eq_bot.mp h0))
    have := isSemisimpleModule_of_le_socle (inf_le_left : Ring.socle R ⊓ Ideal.span {f} ≤ Ring.socle R)
    rcases IsSemisimpleModule.eq_bot_or_exists_simple_le (Ring.socle R ⊓ Ideal.span {f}) with
      h0 | ⟨m, hm, hms⟩
    · exact absurd h0 hne
    have hat := isSimpleModule_iff_isAtom.mp hms
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hat.1
    exact ⟨y, isMinElt_of_isAtom hat hy hy0,
      (TauCeti.mem_span_singleton_iff_mul_eq_self hf.isIdempotentElem).mp (hm hy).2⟩
  choose Y hY hYf using hdata
  have hψ : ∀ f : {f : R // IsLocalIdempotent f}, ∃ e : R, IsLocalIdempotent e ∧ e * Y f ≠ 0 :=
    fun f => exists_local_mul_ne_zero hR (hY f).1
  choose Ψ hΨ hΨY using hψ
  let σ : {e : R // IsLocalIdempotent e} → {e : R // IsLocalIdempotent e} := fun f => ⟨Ψ f, hΨ f⟩
  have hinj : ∀ a a', typ (σ a).val = typ (σ a').val → typ a.val = typ a'.val := by
    intro a a' h
    obtain ⟨k, hk, hkf, hek⟩ := rel_of_typ_eq (hΨ a) (hΨ a') h (hY a') (hYf a') (hΨY a')
    exact typ_eq_of_rel hcs hC2 (hΨ a) a.property a'.property (hY a) (hYf a) hk hkf (hΨY a) hek
  obtain ⟨a, ha⟩ := pigeon_local hR σ hinj ⟨e, he⟩
  obtain ⟨k, hk, -, hek⟩ := rel_of_typ_eq he (hΨ a) ha.symm (hY a) (hYf a) (hΨY a)
  exact ⟨k, hk, hek⟩

/-- **Left Kasch** from semiperfect + left continuous + essential left socle. -/
theorem P_81_left_of_isEssential_socle : P_81.left R := by
  refine p81_left_of_forall_isMaximal_ann fun m hm => ?_
  obtain ⟨e, he, h1e, hJ⟩ := exists_local_of_isMaximal hR hm
  obtain ⟨k, hk, hek⟩ := exists_isMinElt_mul_ne_zero hcs hC2 hR hsoc he
  refine ⟨e * k, hek, fun x hx => ?_⟩
  have hxe : x * e ∈ m := by
    rw [show x * e = x - x * (1 - e) by noncomm_ring]
    exact m.sub_mem hx (m.mul_mem_left x h1e)
  rw [← mul_assoc]
  exact hk.jac_mul (hJ x hxe)

/-- **Right Kasch** from semiperfect + left continuous + essential left socle. -/
theorem P_81_right_of_isEssential_socle : P_81.right R := by
  refine p81_left_of_forall_isMaximal_ann (R := Rᵐᵒᵖ) fun T hT => ?_
  obtain ⟨ε, hε, hε0, h1ε, hJ⟩ := (isSemiperfectRing_op hR).exists_idempotent_of_isMaximal hT
  set e := ε.unop with he
  have hei : IsIdempotentElem e := by
    change ε.unop * ε.unop = ε.unop
    rw [← unop_mul, hε.eq]
  have he0 : e ≠ 0 := fun h0 => hε0 (by rw [← op_unop ε, ← he, h0, op_zero])
  have hne := hsoc (Ideal.span {e}) (fun h0 => he0 (Ideal.span_singleton_eq_bot.mp h0))
  obtain ⟨x, ⟨hxs, hxe⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxe' : x * e = x := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp hxe
  refine ⟨op x, fun h0 => hx0 (op_injective (h0.trans op_zero.symm)), fun t ht => ?_⟩
  have htε : t * ε ∈ T := by
    rw [show t * ε = t - t * (1 - ε) by noncomm_ring]
    exact T.sub_mem ht (T.mul_mem_left t h1ε)
  have hJt : e * t.unop ∈ Ring.jacobson R :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by simpa [he] using hJ t htε)
  apply unop_injective
  rw [unop_mul, unop_op, unop_zero, ← hxe', mul_assoc]
  exact socle_mul_jacobson hcs hC2 hxs hJt

end Backward

/-- `P_25` (DaRT's semiperfect) gives the workhorse `IsSemiperfectRing`. -/
theorem isSemiperfectRing_of_P_25 (h : P_25 R) : IsSemiperfectRing R :=
  isSemiperfectRing_iff_isArtinianRing.mpr ⟨h.1, fun x hx => by
    obtain ⟨e, he, hex⟩ := (P25.liftRad_iff.mp h.2) x hx
    exact ⟨e, he, hex⟩⟩

end ContKasch

end DartLean
