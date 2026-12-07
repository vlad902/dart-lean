module

public import DartLean.Slop.Injectivity.OrthogonalFinite
public import DartLean.Slop.RingTheorems.T_460
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.RingProperties.P_85.Def

@[expose] public section

universe u

namespace DartLean

/-! # Orthogonally finite CS rings have finite uniform dimension

`OrthogonalFinite.lean` proves *orthogonally finite + left self-injective ⟹ finite left uniform
dimension*.  Injectivity is only used to make `R e` uniform for a primitive idempotent `e`; the
left CS condition alone already does that (an indecomposable direct summand of a CS module is
uniform), so here:

* `CSOrthFinite.inf_ne_bot_of_le_span` — left CS, `e` primitive: two nonzero left ideals inside
  `R e` meet; the closure argument is `inf_ne_bot_of_le_span_of_indecomposable`, for any `e` with
  `R e` indecomposable (also used for local idempotents in `NY422.inf_ne_bot_of_le_span`);
* `CSOrthFinite.P_85_left_of_isCSRing` — orthogonally finite + left CS ⟹ `P_85.left`.

Reference: Tuganbaev, *Semidistributive Modules and Rings* (1998), Corollary 4.22 (3) (stated for
continuous rings); the CS-only form is the standard "summands of CS modules are CS" (Dung–Huynh–
Smith–Wisbauer, *Extending Modules*, Lemma 7.3).
-/

namespace CSOrthFinite

open OrthogonalFinite

variable {R : Type u} [Ring R]

/-- A nonzero direct summand inside `R e`, `e` primitive, is all of `R e`. -/
theorem span_eq_of_isCompl {e : R} (he : TauCeti.IsPrimitiveIdempotent e) {I I' : Ideal R}
    (hI : IsCompl I I') (hle : I ≤ Ideal.span {e}) (hne : I ≠ ⊥) : I = Ideal.span {e} := by
  obtain ⟨g, hg, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hI
  have hge : g * e = g :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem).mp
      (hle (Ideal.mem_span_singleton_self g))
  have hg0 : g ≠ 0 := fun h => hne (Ideal.span_singleton_eq_bot.mpr h)
  have hidem : IsIdempotentElem (e * g) := by
    change e * g * (e * g) = e * g
    rw [mul_assoc, ← mul_assoc g, hge, hg.eq]
  have heg0 : e * g ≠ 0 := fun h => hg0 (by
    calc g = g * e * g := by rw [hge, hg.eq]
      _ = 0 := by rw [mul_assoc, h, mul_zero])
  have heg : e * g = e := (he.eq_zero_or_eq hidem (by rw [← mul_assoc, he.isIdempotentElem.eq])
    (by rw [mul_assoc, hge])).resolve_left heg0
  refine le_antisymm hle ?_
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← heg]
  exact Ideal.mul_mem_left _ e (Ideal.mem_span_singleton_self g)

/-- **An indecomposable summand of a left CS ring is uniform**: for an idempotent `f` such that
`R f` is indecomposable (every nonzero summand of `R` inside `R f` is all of `R f`), any two
nonzero left ideals inside `R f` meet.  Take `C ⊇ A` maximal inside `R f` with `C ⊓ B = 0`; CS
gives `C ≤ₑ R g`; then `R g f` is an essential extension of `C` inside `R f` avoiding `B`, so
`R g f = C`, and `R g ∩ R (1 - f) = 0` forces `R g = C`; a nonzero summand inside `R f` is all of
`R f`, contradicting `B ≠ 0`. -/
theorem inf_ne_bot_of_le_span_of_indecomposable (hcs : IsCSRing R) {f : R}
    (hfi : IsIdempotentElem f)
    (hind : ∀ {I I' : Ideal R}, IsCompl I I' → I ≤ Ideal.span {f} → I ≠ ⊥ → I = Ideal.span {f})
    {A B : Ideal R} (hA : A ≤ Ideal.span {f}) (hB : B ≤ Ideal.span {f}) (hA0 : A ≠ ⊥)
    (hB0 : B ≠ ⊥) : A ⊓ B ≠ ⊥ := by
  intro hAB
  set N : Ideal R := Ideal.span {f} with hN
  have hmemN : ∀ x, x ∈ N ↔ x * f = x := fun x => TauCeti.mem_span_singleton_iff_mul_eq_self hfi
  obtain ⟨C, hAC, hCmax⟩ :
      ∃ C, A ≤ C ∧ Maximal (· ∈ {c : Ideal R | c ≤ N ∧ Disjoint B c}) C := by
    refine zorn_le_nonempty₀ _ (fun ch hchsub hchain y hy => ?_) A
      ⟨hA, by rw [disjoint_iff, inf_comm]; exact hAB⟩
    refine ⟨sSup ch, ⟨sSup_le fun c hc => (hchsub hc).1, ?_⟩, fun z hz => le_sSup hz⟩
    rw [disjoint_iff_inf_le]
    rintro x ⟨hxb, hxS⟩
    obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).1 hxS
    exact (hchsub hJc).2.le_bot ⟨hxb, hxJ⟩
  obtain ⟨hCN, hBC⟩ := hCmax.1
  obtain ⟨D, ⟨D', hD⟩, hCD⟩ := hcs C
  obtain ⟨g, hg, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have hmemG : ∀ x, x ∈ (Ideal.span {g} : Ideal R) ↔ x * g = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self hg
  have hCf : ∀ c ∈ C, c * f = c := fun c hc => (hmemN c).mp (hCN hc)
  have h1 : ∀ d ∈ (Ideal.span {g} : Ideal R), d * f = 0 → d = 0 := by
    intro d hd hdf
    by_contra hd0
    obtain ⟨r, hr0, hrC⟩ := exists_smul_mem_of_isEssentialIn hCD hd hd0
    apply hr0
    rw [smul_eq_mul] at hrC ⊢
    rw [← hCf _ hrC, mul_assoc, hdf, mul_zero]
  set E : Ideal R := Ideal.span {g * f} with hE
  have hEN : E ≤ N := by
    rw [hE, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f)
  have hCE : C ≤ E := fun c hc => by
    have hcg : c * g = c := (hmemG c).mp (hCD.1 hc)
    exact Ideal.mem_span_singleton'.mpr ⟨c, by rw [← mul_assoc, hcg, hCf c hc]⟩
  have hBE : Disjoint B E := by
    rw [disjoint_iff_inf_le]
    rintro z ⟨hzB, hzE⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hzE
    by_contra hz0
    have hrg0 : r * g ≠ 0 := fun h0 => hz0 (by rw [← mul_assoc, h0, zero_mul]; exact zero_mem _)
    obtain ⟨s, hs0, hsC⟩ := exists_smul_mem_of_isEssentialIn hCD
      (Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self g)) hrg0
    rw [smul_eq_mul] at hs0 hsC
    have hsz : s * (r * (g * f)) = s * (r * g) := by
      have := hCf _ hsC
      simpa only [mul_assoc] using this
    have : s * (r * g) ∈ B ⊓ C := ⟨hsz ▸ B.mul_mem_left s hzB, hsC⟩
    rw [hBC.eq_bot, Submodule.mem_bot] at this
    exact hs0 this
  have hEC : E ≤ C := hCmax.2 ⟨hEN, hBE⟩ hCE
  have hGC : Ideal.span {g} ≤ C := fun d hd => by
    have hdg : d * g = d := (hmemG d).mp hd
    have hdfE : d * f ∈ C := hEC (Ideal.mem_span_singleton'.mpr ⟨d, by rw [← mul_assoc, hdg]⟩)
    have hsub : d - d * f = 0 := h1 _ (Submodule.sub_mem _ hd (hCD.1 hdfE))
      (by rw [sub_mul, mul_assoc, hfi.eq, sub_self])
    rw [sub_eq_zero] at hsub
    exact hsub ▸ hdfE
  have hCeq : C = Ideal.span {g} := le_antisymm hCD.1 hGC
  have hCne : C ≠ ⊥ := fun h0 => hA0 (le_bot_iff.mp (h0 ▸ hAC))
  have hCN' : C = N := by
    rw [hCeq] at hCN hCne ⊢
    exact hind (IsIdempotentElem.isCompl_span_singleton_one_sub hg) hCN hCne
  apply hB0
  rw [← le_bot_iff, ← hBC.eq_bot]
  exact le_inf le_rfl (hCN' ▸ hB)

/-- **An indecomposable summand of a left CS ring is uniform**: for a primitive idempotent `e`,
any two nonzero left ideals inside `R e` meet. -/
theorem inf_ne_bot_of_le_span (hcs : IsCSRing R) {f : R} (hf : TauCeti.IsPrimitiveIdempotent f)
    {A B : Ideal R} (hA : A ≤ Ideal.span {f}) (hB : B ≤ Ideal.span {f}) (hA0 : A ≠ ⊥)
    (hB0 : B ≠ ⊥) : A ⊓ B ≠ ⊥ :=
  inf_ne_bot_of_le_span_of_indecomposable hcs hf.isIdempotentElem
    (fun hI hle hne => span_eq_of_isCompl hf hI hle hne) hA hB hA0 hB0

/-- `R e` is a uniform left ideal when `R` is left CS and `e` is primitive. -/
theorem isUniformSubmodule_span (hcs : IsCSRing R) {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) :
    IsUniformSubmodule (Ideal.span {e} : Submodule R R) :=
  ⟨fun h => he.ne_zero (Ideal.span_singleton_eq_bot.mp h),
    fun _ _ hK hL hK0 hL0 => inf_ne_bot_of_le_span hcs he hK hL hK0 hL0⟩

/-- A finite orthogonal list of primitive idempotents of a left CS ring spans a finite direct sum
of uniform left ideals (the CS analogue of `OrthogonalFinite.isUniformSum_spanSup`). -/
theorem isUniformSum_spanSup (hcs : IsCSRing R) :
    ∀ {l : List R}, (∀ a ∈ l, TauCeti.IsPrimitiveIdempotent a) →
      l.Pairwise (fun a b => a * b = 0 ∧ b * a = 0) → IsUniformSum l.length (spanSup l)
  | [], _, _ => by rw [spanSup_nil]; rfl
  | a :: t, hp, hpw => by
      have hprim : TauCeti.IsPrimitiveIdempotent a := hp a (by simp)
      have hcons := List.pairwise_cons.mp hpw
      have ht : IsUniformSum t.length (spanSup t) :=
        isUniformSum_spanSup hcs (fun b hb => hp b (List.mem_cons_of_mem _ hb)) hcons.2
      have hd : Disjoint (Ideal.span {a} : Submodule R R) (spanSup t) :=
        disjoint_span_spanSup hprim.isIdempotentElem fun b hb => (hcons.1 b hb).2
      have h1 : IsUniformSum 1 (Ideal.span {a} : Submodule R R) :=
        ⟨Ideal.span {a}, ⊥, isUniformSubmodule_span hcs hprim, rfl,
          disjoint_bot_right, (sup_bot_eq _).symm⟩
      have hsum := IsUniformSum.sup h1 ht hd
      rw [spanSup_cons, List.length_cons, Nat.add_comm t.length 1]
      exact hsum

/-- **Orthogonally finite + left CS ⟹ finite left uniform dimension.** -/
theorem P_85_left_of_isCSRing (horth : P_39 R) (hcs : IsCSRing R) : P_85.left R := by
  obtain ⟨l, hprim, hpw, -, hsum⟩ := exists_splitsIntoPrimitives_one horth
  have hone : (1 : R) ∈ spanSup l := hsum ▸ sum_mem_spanSup l
  have htop : spanSup l = ⊤ := by
    rw [eq_top_iff]
    intro x _
    simpa using (spanSup l).smul_mem x hone
  exact hasFiniteUniformDimension_of_isUniformSum
    (htop ▸ isUniformSum_spanSup hcs hprim hpw) isEssential_top

/-- `P_110` form: orthogonally finite + left CS ⟹ `P_85.left`. -/
theorem P_85_left_of_P_110_left (horth : P_39 R) (hcs : P_110.left R) : P_85.left R :=
  P_85_left_of_isCSRing horth (isCSRing_of_P_110 hcs)

end CSOrthFinite

end DartLean
