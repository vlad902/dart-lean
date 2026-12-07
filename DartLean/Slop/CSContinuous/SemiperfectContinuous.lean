module

public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.RingProperties.P_83.Def
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

universe u

namespace DartLean

/-! # Semiperfect continuous rings (Nicholson–Yousif, Theorem 4.27)

Everything is left-handed.

* `isAnnSplitRing_of_p109` — **N&Y Theorem 6.31, (1) ⟹ (4)**: a left quasi-continuous ring has
  the annihilator-splitting property `IsAnnSplitRing` (the converse is `p109_of_annSplit`).
* `isC2Ring_of_isSemiregularRing` — **N&Y Lemma 4.25** in the form used: a semiregular ring in
  which every element of `J` has essential left annihilator (`J ⊆ Z`) satisfies C2.
* `p83_left_of_isC2Ring` — C2 + Dedekind-finite ⟹ monomorphisms `_R R → _R R` are onto.
-/

variable {R : Type u} [Ring R]

/-- **Nicholson–Yousif, Theorem 6.31 (1) ⟹ (4)** (left-handed): a left quasi-continuous ring is
an `IsAnnSplitRing`.  For disjoint `P`, `Q` take complements `C ⊇ P` of `Q` and `D ⊇ Q` of `C`;
by C1 both are summands (a complement that is essential in a summand equals it), by C3 `C ⊕ D` is
a summand, and being essential it is all of `R`; writing `1 = c + d` gives the splitting. -/
theorem isAnnSplitRing_of_p109 (h : P_109.left R) : IsAnnSplitRing R := by
  obtain ⟨hcs, hC3⟩ := h
  intro P Q hPQ
  obtain ⟨C, hPC, hCmax⟩ := exists_maximal_disjoint_of_le (a := P) (b := Q) hPQ.symm
  obtain ⟨D, hQD, hDmax⟩ := exists_maximal_disjoint_of_le (a := Q) (b := C) hCmax.1.symm
  have hCmax' : Maximal (fun X : Ideal R => Disjoint D X) C :=
    ⟨hDmax.1.symm, fun X hX hCX => hCmax.2 (hX.mono_left hQD) hCX⟩
  -- a complement is a direct summand
  have summand : ∀ X Y : Ideal R, Maximal (fun Z : Ideal R => Disjoint Y Z) X →
      ∃ e : R, IsIdempotentElem e ∧ X = Ideal.span {e} := by
    intro X Y hX
    obtain ⟨S, ⟨S', hSS'⟩, hess⟩ := hcs X
    have hYS : Disjoint Y S := by
      rw [disjoint_iff]
      by_contra hne
      refine hess.2 (Y ⊓ S) inf_le_right hne ?_
      rw [← inf_assoc, inf_comm X Y, hX.1.eq_bot, bot_inf_eq]
    have hXS : X = S := le_antisymm hess.1 (hX.2 hYS hess.1)
    exact exists_isIdempotentElem_span_eq_of_isCompl (hXS ▸ hSS')
  obtain ⟨e, he, hCe⟩ := summand C D hCmax'
  obtain ⟨f, hf, hDf⟩ := summand D C hDmax
  have hCD : Disjoint C D := hDmax.1
  obtain ⟨p, hp⟩ := hC3 e f he hf (by rw [← hCe, ← hDf]; exact hCD.eq_bot)
  rw [← hCe, ← hDf] at hp
  have hpbot : p = ⊥ := by
    by_contra hne
    exact isEssential_sup_of_maximal_disjoint hDmax p hne hp.inf_eq_bot
  have htop : C ⊔ D = ⊤ := by simpa [hpbot] using hp.sup_eq_top
  obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ C ⊔ D)
  refine ⟨d, c, fun x hx => ?_, fun y hy => ?_, by rw [← hcd, add_comm]⟩
  · refine Submodule.disjoint_def.mp hCD _ ?_ (D.smul_mem x hd)
    have : x * d = x - x * c := by
      rw [eq_sub_iff_add_eq, ← mul_add, add_comm, hcd, mul_one]
    rw [this]
    exact C.sub_mem (hPC hx) (C.smul_mem x hc)
  · refine Submodule.disjoint_def.mp hCD _ (C.smul_mem y hc) ?_
    have : y * c = y - y * d := by
      rw [eq_sub_iff_add_eq, ← mul_add, hcd, mul_one]
    rw [this]
    exact D.sub_mem (hQD hy) (D.smul_mem y hd)

/-- **Nicholson–Yousif, Lemma 4.25** (left-handed, in the form used for Theorem 4.27): a
semiregular ring in which every element of `J(R)` has essential left annihilator is a C2 ring.

If `I ≅ Re` then `I = Ra` with `l(a) = l(e)`.  Semiregularity gives an idempotent `f = c a ∈ Ra`
with `s := a(1 - f) ∈ J`.  Put `t := (1 - a c) e`; then `t s = s` and `l(s) ⊆ l(t)`, so `t` is an
idempotent with `l(s) = R(1 - t)`.  As `l(s)` is essential, `t = 0`, so `s = 0`, `a = a f` and
`I = Rf` is a summand. -/
theorem isC2Ring_of_isSemiregularRing (hsr : IsSemiregularRing R)
    (hJ : ∀ a ∈ Ring.jacobson R, IsEssential (leftAnnihilator {a})) : IsC2Ring R := by
  rintro I D ⟨D', hD⟩ ⟨φ⟩
  obtain ⟨e, he, hDe⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have heD : e ∈ D := hDe ▸ Ideal.mem_span_singleton_self e
  set a : R := (φ.symm ⟨e, heD⟩ : R) with ha
  have hIa : I = (Ideal.span {a} : Ideal R) := by
    refine le_antisymm (fun x hx => ?_) ?_
    · have hxD : ((φ ⟨x, hx⟩ : D) : R) ∈ (Ideal.span {e} : Ideal R) := hDe.le (φ ⟨x, hx⟩).property
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hxD
      have key : (⟨x, hx⟩ : I) = r • φ.symm ⟨e, heD⟩ := by
        apply φ.injective
        rw [map_smul, φ.apply_symm_apply]
        exact Subtype.ext hr.symm
      refine Ideal.mem_span_singleton'.mpr ⟨r, ?_⟩
      have := congrArg (fun z : I => (z : R)) key
      simpa [ha] using this.symm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (φ.symm ⟨e, heD⟩).property
  -- `y a = 0 ↔ y e = 0`
  have hae : ∀ y : R, y * a = 0 → y * e = 0 := by
    intro y hy
    have h1 : y • φ.symm ⟨e, heD⟩ = 0 := Subtype.ext (by simpa [ha] using hy)
    have h2 := congrArg (fun z => ((φ z : D) : R)) h1
    simpa using h2
  have hea : ∀ y : R, y * e = 0 → y * a = 0 := by
    intro y hy
    have h1 : y • (⟨e, heD⟩ : D) = 0 := Subtype.ext (by simpa using hy)
    have h2 : φ.symm (y • (⟨e, heD⟩ : D)) = 0 := by rw [h1, map_zero]
    rw [map_smul] at h2
    exact congrArg Subtype.val h2
  have hea' : e * a = a := by
    have := hea (1 - e) (by rw [sub_mul, one_mul, he.eq, sub_self])
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  obtain ⟨f, hf, hfa, hsJ⟩ := hsr a
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hfa
  set s := a * (1 - f) with hs
  set t := (1 - a * c) * e with ht
  have hs' : s = (1 - a * c) * a := by rw [hs, sub_mul, one_mul, mul_assoc, hc, mul_sub, mul_one]
  have hts : t * s = s := by
    rw [ht, hs, mul_assoc, ← mul_assoc e, hea', ← mul_assoc, ← hs', hs, mul_assoc,
      hf.one_sub.eq]
  have hst : ∀ y : R, y * s = 0 → y * t = 0 := by
    intro y hy
    rw [hs', ← mul_assoc] at hy
    rw [ht, ← mul_assoc]
    exact hae _ hy
  have htt : t * t = t := by
    have h1 : (1 - t) * s = 0 := by rw [sub_mul, one_mul, hts, sub_self]
    have h2 := hst _ h1
    rw [sub_mul, one_mul, sub_eq_zero] at h2
    exact h2.symm
  have ht0 : t = 0 := by
    by_contra hne
    have hspan : (Ideal.span ({t} : Set R)) ≠ ⊥ := by
      simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hne
    refine hJ s hsJ _ hspan (eq_bot_iff.mpr fun z ⟨hz1, hz2⟩ => ?_)
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz2
    have := hst _ (mem_leftAnnihilator_singleton.mp hz1)
    rw [mul_assoc, htt] at this
    exact (Submodule.mem_bot R).mpr this
  have hs0 : s = 0 := by rw [← hts, ht0, zero_mul]
  have haf : a = a * f := by
    rw [hs, mul_sub, mul_one, sub_eq_zero] at hs0
    exact hs0
  refine ⟨Ideal.span {1 - f}, ?_⟩
  have : I = Ideal.span {f} := by
    rw [hIa]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨a, haf.symm⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hfa
  rw [this]
  exact IsIdempotentElem.isCompl_span_singleton_one_sub hf

/-- **C2 + Dedekind-finite ⟹ `P_83.left`**: if `l(x) = 0` then `R x ≅ R` is a summand `R g`
with `g = z x`; `x = x g = x z x` and `l(x) = 0` give `x z = 1`, hence `z x = 1`. -/
theorem p83_left_of_isC2Ring (hC2 : IsC2Ring R) (hdf : IsDedekindFiniteMonoid R) :
    P_83.left R := by
  intro x hx
  set φ : R →ₗ[R] R := LinearMap.mulRight R x with hφ
  have hφapp : ∀ y : R, φ y = y * x := fun y => rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    exact (Submodule.mem_bot R).mpr (hx y (by rw [← hφapp y]; exact LinearMap.mem_ker.mp hy))
  obtain ⟨I', hI'⟩ := hC2 (LinearMap.range φ) ⊤ ⟨⊥, isCompl_top_bot⟩
    ⟨(LinearEquiv.ofInjective φ hinj).symm.trans Submodule.topEquiv.symm⟩
  obtain ⟨g, hg, hrg⟩ := exists_isIdempotentElem_span_eq_of_isCompl hI'
  have hgmem : g ∈ LinearMap.range φ := hrg ▸ Ideal.mem_span_singleton_self g
  obtain ⟨z, hz⟩ := hgmem
  rw [hφapp] at hz
  have hxmem : x ∈ (Ideal.span {g} : Ideal R) := hrg ▸ ⟨1, by rw [hφapp, one_mul]⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hxmem
  have hxg : x * g = x := by rw [← hw, mul_assoc, hg.eq]
  have hxz : x * z = 1 := by
    have h1 : (1 - x * z) * x = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hz, hxg, sub_self]
    have := hx _ h1
    rw [sub_eq_zero] at this
    exact this.symm
  exact ⟨⟨x, z, hxz, hdf.mul_eq_one_symm hxz⟩, rfl⟩

end DartLean
