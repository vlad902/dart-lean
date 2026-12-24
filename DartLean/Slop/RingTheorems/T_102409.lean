module

public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.CSContinuous.QuasiContinuousIC
public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.QuasiFrobenius.NakayamaKasch
public import DartLean.Slop.Regular.VonNeumannRegular

@[expose] public section

universe u

namespace DartLean

/-! # `T_102409` — semiperfect ∧ right quasi-continuous ∧ essential right socle ⟹ right Kasch

**Statement.** *"ring is semiperfect AND ring is quasi-continuous on the right AND ring is
essential socle on the right ===> ring is Kasch on the right"* (`T_102409/LOG.yaml`).

**Proof.**  No published source is known; the proof is this project's own.  The only standard
ingredient is Mohamed–Müller,
*Continuous and Discrete Modules* (LMS Lecture Note Series 147, 1990), Proposition 2.10 (a
summand disjoint from `A` in a quasi-continuous module is `A`-injective), packaged in this repo
as `QuasiContIC.relInj_of_isSummand` and `QuasiContIC.nonempty_equiv_of_essential`.

Work left-handedly (the right-handed statement is the left-handed one in `Rᵐᵒᵖ`).  Write
`1 = ∑ εᵢ` with pairwise orthogonal local idempotents
(`DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25`).  Each `R εᵢ` is a summand of the
quasi-continuous module `_R R`; since `R` is left CS and `εᵢ` is local, `R εᵢ` is uniform, and
essentiality of the socle supplies a simple essential submodule `Kᵢ ≤ R εᵢ`.

If `Kᵢ ≅ Kⱼ`, then the closures `R εᵢ` and `R εⱼ` of these isomorphic submodules in the
quasi-continuous module `_R R` are isomorphic (`QuasiContIC.nonempty_equiv_of_essential`).
Consequently the map sending `i` to a top `R ⧸ topKernel R (ε (φ i))` isomorphic to `Kᵢ` is
injective on isomorphism classes of tops, and hence — the index set being finite — surjective on
them (`exists_rel_of_finite`).  Every simple left module is one of these tops
(`exists_linearEquiv_quotient_topKernel`), so it is isomorphic to some `Kᵢ ≤ _R R`; that is left
Kasch.
-/

section Left

variable {R : Type u} [Ring R]

/-- In a local corner `fRf` the only nonzero idempotent is `f`. -/
private theorem eq_of_isIdempotentElem_of_local {f a : R} (hf : IsLocalIdempotent f)
    (ha : IsIdempotentElem a) (hfa : f * a = a) (haf : a * f = a) (ha0 : a ≠ 0) : a = f := by
  rcases hf.mem_jacobson_or_isUnit a hfa haf with hJ | ⟨b, -, -, hab, -⟩
  · exact absurd (eq_zero_of_isIdempotentElem_of_mem_jacobson ha hJ) ha0
  · calc a = a * (a * b) := by rw [hab, haf]
      _ = f := by rw [← mul_assoc, ha.eq, hab]

/-- `R f` (`f` local) is indecomposable: a nonzero summand inside `R f` is `R f`. -/
private theorem span_eq_of_isCompl_of_local {f : R} (hf : IsLocalIdempotent f) {I I' : Ideal R}
    (hI : IsCompl I I') (hle : I ≤ Ideal.span {f}) (hne : I ≠ ⊥) :
    I = Ideal.span {f} := by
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
  have hfg := eq_of_isIdempotentElem_of_local hf hidem (by rw [← mul_assoc, hf.isIdempotentElem.eq])
    (by rw [mul_assoc, hgf]) hfg0
  refine le_antisymm hle ?_
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hfg]
  exact Ideal.mul_mem_left _ f (Ideal.mem_span_singleton_self g)

/-- Orthogonality on one side makes the generated principal left ideals disjoint. -/
private theorem disjoint_span_of_mul_eq_zero {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (h : f * e = 0) :
    Disjoint (Ideal.span {e} : Ideal R) (Ideal.span {f}) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro x ⟨hxe, hxf⟩
  simp only [SetLike.mem_coe] at hxe hxf
  rw [TauCeti.mem_span_singleton_iff_mul_eq_self he] at hxe
  rw [TauCeti.mem_span_singleton_iff_mul_eq_self hf] at hxf
  rw [Submodule.mem_bot, ← hxe, ← hxf, mul_assoc, h, mul_zero]

/-- For a local idempotent `e` in a left CS ring with essential left socle, `R e` has a simple
essential submodule. -/
private theorem exists_simple_isEssentialIn_span (hcs : IsCSRing R)
    (h101 : IsEssential (Ring.socle R)) {e : R} (he : IsLocalIdempotent e) :
    ∃ K : Ideal R, IsSimpleModule R K ∧ IsEssentialIn K (Ideal.span {e}) := by
  have hspan_ne : (Ideal.span {e} : Ideal R) ≠ ⊥ := by
    intro h
    exact he.ne_zero (Ideal.span_singleton_eq_bot.mp h)
  have hinf : Ring.socle R ⊓ Ideal.span {e} ≠ ⊥ := h101 _ hspan_ne
  set N : Ideal R := Ring.socle R ⊓ Ideal.span {e} with hNdef
  have hNss : IsSemisimpleModule R N := by
    have : IsSemisimpleModule R (Submodule.comap (Ring.socle R).subtype N) := inferInstance
    exact IsSemisimpleModule.congr
      (Submodule.comapSubtypeEquivOfLe (p := N) (q := Ring.socle R) inf_le_left).symm
  rcases IsSemisimpleModule.eq_bot_or_exists_simple_le N with h0 | ⟨K, hKN, hKs⟩
  · exact absurd h0 hinf
  refine ⟨K, hKs, ?_⟩
  have hKne : K ≠ ⊥ := (isSimpleModule_iff_isAtom.mp hKs).1
  have hKle : K ≤ Ideal.span {e} := hKN.trans inf_le_right
  refine ⟨hKle, fun L hLle hLne => ?_⟩
  exact CSOrthFinite.inf_ne_bot_of_le_span_of_indecomposable hcs he.isIdempotentElem
    (fun hI hle hne => span_eq_of_isCompl_of_local he hI hle hne)
    hKle hLle hKne hLne

/-- **Left-handed core of `T_102409`.** -/
theorem T_102409_left :
    P_25 R ∧ P_109.left R ∧ P_101.left R → P_81.left R := by
  classical
  rintro ⟨h25, h109, h101⟩
  have hQC : QuasiContIC.IsQC R R := QuasiContIC.isQC_of_P_109 h109
  have hcs : IsCSRing R := h109.1
  obtain ⟨n, ε, hcoi, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  have hmax : ∀ i, (topKernel R (ε i)).IsMaximal := fun i =>
    NakayamaKasch.isMaximal_topKernel_of_isLocalIdempotent (hloc i)
  have hKex : ∀ i, ∃ K : Ideal R, IsSimpleModule R K ∧
      IsEssentialIn K (Ideal.span {ε i}) := fun i =>
    exists_simple_isEssentialIn_span hcs h101 (hloc i)
  choose K hKs hKess using hKex
  have hφex : ∀ i, ∃ k, Nonempty ((R ⧸ topKernel R (ε k)) ≃ₗ[R] ↥(K i)) := fun i =>
    exists_linearEquiv_quotient_topKernel hcoi hmax ↥(K i)
  choose φ hφ using hφex
  set r : Fin n → Fin n → Prop := fun i j =>
    Nonempty ((R ⧸ topKernel R (ε i)) ≃ₗ[R] (R ⧸ topKernel R (ε j))) with hrdef
  have hr : Equivalence r :=
    ⟨fun _ => ⟨LinearEquiv.refl _ _⟩, fun ⟨t⟩ => ⟨t.symm⟩, fun ⟨t⟩ ⟨t'⟩ => ⟨t.trans t'⟩⟩
  have hkey : ∀ i j, r (φ i) (φ j) → r i j := by
    intro i j hrij
    by_cases hij : i = j
    · subst hij; exact hr.refl i
    · obtain ⟨fi⟩ := hφ i
      obtain ⟨fj⟩ := hφ j
      obtain ⟨t⟩ := hrij
      let σ : ↥(K i) ≃ₗ[R] ↥(K j) := fi.symm.trans (t.trans fj)
      have hsum_i : QuasiContIC.IsSummand (Ideal.span {ε i} : Ideal R) :=
        ⟨Ideal.span {1 - ε i}, IsIdempotentElem.isCompl_span_singleton_one_sub (hcoi.idem i)⟩
      have hsum_j : QuasiContIC.IsSummand (Ideal.span {ε j} : Ideal R) :=
        ⟨Ideal.span {1 - ε j}, IsIdempotentElem.isCompl_span_singleton_one_sub (hcoi.idem j)⟩
      have hdisj : Disjoint (Ideal.span {ε i} : Ideal R) (Ideal.span {ε j}) :=
        disjoint_span_of_mul_eq_zero (hcoi.idem i) (hcoi.idem j) (hcoi.ortho (Ne.symm hij))
      obtain ⟨iso⟩ := QuasiContIC.nonempty_equiv_of_essential hQC hsum_i hsum_j hdisj
        (hKess i) (hKess j) σ
      obtain ⟨ui⟩ := nonempty_quotTopKernel_equiv (hcoi.idem i)
      obtain ⟨uj⟩ := nonempty_quotTopKernel_equiv (hcoi.idem j)
      obtain ⟨w⟩ := nonempty_quotSmulTop_equiv_of_linearEquiv iso
      exact ⟨ui.trans (w.trans uj.symm)⟩
  intro M _ _ hM
  obtain ⟨k, ⟨fk⟩⟩ := exists_linearEquiv_quotient_topKernel hcoi hmax M
  obtain ⟨i, ⟨g⟩⟩ := exists_rel_of_finite hr φ hkey k
  obtain ⟨fi⟩ := hφ i
  refine ⟨K i, hKs i, ⟨fk.symm.trans (g.symm.trans fi)⟩⟩

end Left

/-- **`T_102409`** (matching `T_102409/LOG.yaml`, side codes `0:25 ∧ 3:109 ∧ 3:101 ⟹ 3:81`):
*semiperfect ∧ right quasi-continuous ∧ essential right socle ⟹ right Kasch.* -/
@[dart_ring_theorem]
theorem T_102409 {R : Type u} [Ring R] :
    P_25 R ∧ P_109.right R ∧ P_101.right R → P_81.right R := by
  rintro ⟨h25, h109, h101⟩
  exact T_102409_left (R := Rᵐᵒᵖ) ⟨P_25.symmetric h25, h109, h101⟩

end DartLean
