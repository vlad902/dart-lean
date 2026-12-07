module

public import DartLean.Slop.CSContinuous.CSHalving

@[expose] public section

universe u

namespace DartLean

/-! # Comparability for a disjoint pair of summands

Goodearl, *Von Neumann Regular Rings*, **9.15** — general comparability for a regular right
self-injective ring — collapses, in a ring whose only central idempotents are `0` and `1`, to
plain **comparability**: of any two summands, one embeds in the other.  This file proves that for
a *disjoint* pair `R e`, `R f` of summands of a von Neumann regular, left CS, left nonsingular,
**prime** ring.  That is exactly the case `VNRR` **8.18**'s induction consumes, where the pair is
`R f` and `R (1 - f)`.

Goodearl's proof runs through the Boolean algebra `B(R)` of a regular right self-injective ring.
The proof here does not: it is a single Zorn argument over `CSHalving.lean`'s **matchings**
(`Good`), and primeness is the only extra input.

## The argument

* `exists_good_of_prime` — **primeness matches any two nonzero left ideals.**  For nonzero
  idempotents `κ ≤ K` and `lam ≤ L`, primeness gives `r` with `t = κ r lam ≠ 0`; regularity gives
  `s` with `t s t = t`; then `u = t s κ` is a nonzero idempotent under `κ`, right multiplication
  by `m = r lam` carries `R u` into `R lam`, and right multiplication by `n = s κ` undoes it
  (`u m n = u`), so the graph is a matching.
* `isEssentialIn_proj_of_maximal` — **the dichotomy.**  If neither projection of a maximal
  matching were essential, the two leftovers would be matched by the previous lemma and the union
  would be a strictly larger matching.  Disjointness of `R e` and `R f` is what makes the union's
  `sep` condition free.
* `comparable_of_disjoint` / `comparable_one_sub` — **comparability.**  An essential projection
  coincides with its own closure (`le_span_of_isEssentialIn`), so the matching's partial isometry
  is defined on all of `R e` (resp. `R f`).

`R e ≲ R f` is spelled elementwise as `∃ a b, e a = a ∧ a f = a ∧ b e = b ∧ a b = e`: then
`g = b a` is an idempotent with `g f = g`, and `x ↦ x a` is an isomorphism `R e ≅ R g ≤ R f`
with inverse `y ↦ y b`.
-/

variable {R : Type u} [Ring R]

/-- Unfolding of the elementwise `≲`: from `a`, `b` with `e a = a`, `a f = a`, `b e = b`,
`a b = e`, the element `g = b a` is an idempotent with `R g ≤ R f`, and right multiplication by
`a` and by `b` are mutually inverse isomorphisms `R e ≅ R g`. -/
theorem isIdempotentElem_mul_of_subiso {e f a b : R} (haf : a * f = a)
    (hbe : b * e = b) (hab : a * b = e) :
    IsIdempotentElem (b * a) ∧ (b * a) * f = b * a ∧
      (∀ x : R, x * e = x → x * a * b = x) ∧ (∀ y : R, y * (b * a) = y → y * b * a = y) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun y hy => ?_⟩
  · change b * a * (b * a) = b * a
    rw [show b * a * (b * a) = b * (a * b) * a by noncomm_ring, hab, hbe]
  · rw [mul_assoc, haf]
  · rw [mul_assoc, hab, hx]
  · rw [mul_assoc, hy]

/-! ### Primeness matches any two nonzero left ideals -/

/-- **Primeness matches any two nonzero left ideals.**

Given nonzero left ideals `K ≤ P` and `L ≤ Q` with `P`, `Q` disjoint, there is a nonzero matching
between a piece of `K` and a piece of `L`.  This is the step that Goodearl gets from general
comparability and that `CSHalving.lean` gets, in its own special case, from square-zero elements
(`exists_good_into_of_ne_bot`). -/
theorem exists_good_of_prime (hreg : IsVonNeumannRegular R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {P Q K L : Ideal R} (hdisj : Disjoint P Q) (hKP : K ≤ P) (hLQ : L ≤ Q)
    (hK : K ≠ ⊥) (hL : L ≠ ⊥) :
    ∃ H : Submodule R (R × R), Good P Q H ∧ H ≠ ⊥ ∧ proj1 H ≤ K ∧ proj2 H ≤ L := by
  obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨l, hlL, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  obtain ⟨κ, hκ, -, hκk, hspanκ⟩ := exists_isIdempotentElem_span_singleton_eq hreg k
  obtain ⟨lam, hlam, -, hlaml, hspanlam⟩ := exists_isIdempotentElem_span_singleton_eq hreg l
  have hκK : (Ideal.span {κ} : Ideal R) ≤ K := by
    rw [← hspanκ, Ideal.span_le, Set.singleton_subset_iff]; exact hkK
  have hlamL : (Ideal.span {lam} : Ideal R) ≤ L := by
    rw [← hspanlam, Ideal.span_le, Set.singleton_subset_iff]; exact hlL
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    exact hk0 (by simpa using (hspanκ ▸ Ideal.mem_span_singleton_self k : k ∈ Ideal.span {(0 : R)}))
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    exact hl0 (by
      simpa using (hspanlam ▸ Ideal.mem_span_singleton_self l : l ∈ Ideal.span {(0 : R)}))
  -- primeness: a nonzero `t = κ r lam`
  obtain ⟨r, hr⟩ : ∃ r : R, κ * r * lam ≠ 0 := by
    by_contra hcon
    rcases hprime κ lam (fun r => not_ne_iff.mp fun h => hcon ⟨r, h⟩) with h | h
    · exact hκ0 h
    · exact hlam0 h
  set m : R := r * lam with hmdef
  set t : R := κ * m with htdef
  have ht0 : t ≠ 0 := by rw [htdef, hmdef, ← mul_assoc]; exact hr
  obtain ⟨s, hs⟩ := hreg t
  have hsts : t * s * t = t := hs.symm
  have hκt : κ * t = t := by rw [htdef, ← mul_assoc, hκ.eq]
  set u : R := t * s * κ with hudef
  have hu : IsIdempotentElem u := by
    change u * u = u
    rw [hudef, show t * s * κ * (t * s * κ) = t * s * (κ * t) * s * κ by noncomm_ring, hκt,
      show t * s * t * s * κ = (t * s * t) * s * κ by noncomm_ring, hsts]
  have huκ : u * κ = u := by rw [hudef, mul_assoc, hκ.eq]
  have humn : u * m * (s * κ) = u := by
    rw [hudef, show t * s * κ * m * (s * κ) = t * s * (κ * m) * (s * κ) by noncomm_ring, ← htdef,
      show t * s * t * (s * κ) = (t * s * t) * s * κ by noncomm_ring, hsts]
  have hu0 : u ≠ 0 := by
    intro h0
    refine ht0 ?_
    have : u * m = t := by
      rw [hudef, show t * s * κ * m = t * s * (κ * m) by noncomm_ring, ← htdef, hsts]
    rw [← this, h0, zero_mul]
  have huspan : (Ideal.span {u} : Ideal R) ≤ Ideal.span {κ} :=
    DartLean.BezoutKasch.span_le_span_of_mul_eq huκ
  have hQmem : ∀ z : R, z * u = z → z * m ∈ (Ideal.span {lam} : Ideal R) := by
    intro z hz
    refine Ideal.mem_span_singleton'.mpr ⟨z * r, ?_⟩
    rw [hmdef, mul_assoc]
  refine ⟨mulGraph u m, ?_, mulGraph_ne_bot hu hu0, ?_, ?_⟩
  · refine good_mulGraph hu (fun z hz hzm => ?_) (huspan.trans (hκK.trans hKP))
      (fun z hz => hLQ (hlamL (hQmem z hz))) (fun z z' hz hz' hzz => ?_)
    · calc z = z * u := hz.symm
        _ = z * (u * m * (s * κ)) := by rw [humn]
        _ = z * u * m * (s * κ) := by noncomm_ring
        _ = z * m * (s * κ) := by rw [hz]
        _ = 0 := by rw [hzm, zero_mul]
    · refine (Submodule.mem_bot R).mp (hdisj.le_bot (Submodule.mem_inf.mpr ⟨?_, ?_⟩))
      · exact hKP (hκK (huspan ((TauCeti.mem_span_singleton_iff_mul_eq_self hu).mpr hz)))
      · rw [hzz]; exact hLQ (hlamL (hQmem z' hz'))
  · rw [proj1_mulGraph hu]; exact huspan.trans hκK
  · rintro z hz
    obtain ⟨x, hx, rfl⟩ := mem_proj2.mp hz
    rw [hx.2]
    exact hlamL (hQmem x.1 hx.1)

/-! ### The dichotomy -/

/-- **One of the two projections of a maximal matching is essential.**

If neither were, `exists_good_of_prime` would match the two leftovers and the union would be a
strictly larger matching.  The union is a matching because `sep` is free: the first components
lie in `P` and the second in `Q`, which are disjoint. -/
theorem isEssentialIn_proj_of_maximal (hreg : IsVonNeumannRegular R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {P Q : Ideal R} (hdisj : Disjoint P Q)
    {G : Submodule R (R × R)} (hGmax : Maximal (Good P Q) G) :
    IsEssentialIn (proj1 G) P ∨ IsEssentialIn (proj2 G) Q := by
  have hle1 : proj1 G ≤ P := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := mem_proj1.mp hz; exact hGmax.1.mem1 x hx
  have hle2 : proj2 G ≤ Q := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := mem_proj2.mp hz; exact hGmax.1.mem2 x hx
  by_contra hcon
  obtain ⟨K, hKP, hK0, hKG⟩ : ∃ K : Ideal R, K ≤ P ∧ K ≠ ⊥ ∧ proj1 G ⊓ K = ⊥ := by
    by_contra hno
    exact hcon (Or.inl ⟨hle1, fun K hK hK0 hc => hno ⟨K, hK, hK0, hc⟩⟩)
  obtain ⟨L, hLQ, hL0, hLG⟩ : ∃ L : Ideal R, L ≤ Q ∧ L ≠ ⊥ ∧ proj2 G ⊓ L = ⊥ := by
    by_contra hno
    exact hcon (Or.inr ⟨hle2, fun L hL hL0 hc => hno ⟨L, hL, hL0, hc⟩⟩)
  obtain ⟨H, hH, hH0, hH1, hH2⟩ := exists_good_of_prime hreg hprime hdisj hKP hLQ hK0 hL0
  -- the union is again a matching
  have hsplit : ∀ x ∈ G ⊔ H, ∃ g ∈ G, ∃ h ∈ H, g + h = x := fun x hx => Submodule.mem_sup.mp hx
  have hzero : ∀ g ∈ G, ∀ h ∈ H, (g + h).1 = 0 → g = 0 ∧ h = 0 := by
    intro g hg h hh h1
    have hg1 : g.1 ∈ proj1 G ⊓ K :=
      ⟨mem_proj1.mpr ⟨g, hg, rfl⟩, by
        have hsum : g.1 + h.1 = 0 := h1
        have : g.1 = -h.1 := eq_neg_iff_add_eq_zero.mpr hsum
        rw [this]
        exact K.neg_mem (hH1 (mem_proj1.mpr ⟨h, hh, rfl⟩))⟩
    have hg0 : g.1 = 0 := (Submodule.mem_bot R).mp (hKG ▸ hg1)
    have hgz : g = 0 := hGmax.1.inj1 g hg hg0
    refine ⟨hgz, hH.inj1 h hh ?_⟩
    have hh1 : g.1 + h.1 = 0 := h1
    rw [hgz] at hh1
    simpa using hh1
  have hzero2 : ∀ g ∈ G, ∀ h ∈ H, (g + h).2 = 0 → g = 0 ∧ h = 0 := by
    intro g hg h hh h2
    have hg2 : g.2 ∈ proj2 G ⊓ L :=
      ⟨mem_proj2.mpr ⟨g, hg, rfl⟩, by
        have hsum : g.2 + h.2 = 0 := h2
        have : g.2 = -h.2 := eq_neg_iff_add_eq_zero.mpr hsum
        rw [this]
        exact L.neg_mem (hH2 (mem_proj2.mpr ⟨h, hh, rfl⟩))⟩
    have hg0 : g.2 = 0 := (Submodule.mem_bot R).mp (hLG ▸ hg2)
    have hgz : g = 0 := hGmax.1.inj2 g hg hg0
    refine ⟨hgz, hH.inj2 h hh ?_⟩
    have hh2 : g.2 + h.2 = 0 := h2
    rw [hgz] at hh2
    simpa using hh2
  have hmem1 : ∀ x ∈ G ⊔ H, x.1 ∈ P := by
    intro x hx
    obtain ⟨g, hg, h, hh, rfl⟩ := hsplit x hx
    exact P.add_mem (hGmax.1.mem1 g hg) (hKP (hH1 (mem_proj1.mpr ⟨h, hh, rfl⟩)))
  have hmem2 : ∀ x ∈ G ⊔ H, x.2 ∈ Q := by
    intro x hx
    obtain ⟨g, hg, h, hh, rfl⟩ := hsplit x hx
    exact Q.add_mem (hGmax.1.mem2 g hg) (hLQ (hH2 (mem_proj2.mpr ⟨h, hh, rfl⟩)))
  have hgood : Good P Q (G ⊔ H) := by
    refine ⟨fun x hx hx1 => ?_, fun x hx hx2 => ?_, fun x hx y hy hxy => ?_, hmem1, hmem2⟩
    · obtain ⟨g, hg, h, hh, rfl⟩ := hsplit x hx
      obtain ⟨hg0, hh0⟩ := hzero g hg h hh hx1
      rw [hg0, hh0, add_zero]
    · obtain ⟨g, hg, h, hh, rfl⟩ := hsplit x hx
      obtain ⟨hg0, hh0⟩ := hzero2 g hg h hh hx2
      rw [hg0, hh0, add_zero]
    · refine (Submodule.mem_bot R).mp (hdisj.le_bot (Submodule.mem_inf.mpr ⟨hmem1 x hx, ?_⟩))
      rw [hxy]; exact hmem2 y hy
  -- ... and strictly larger, contradicting maximality
  have hHG : H ≤ G := le_trans le_sup_right (hGmax.2 hgood le_sup_left)
  refine hH0 (le_antisymm (fun x hx => ?_) bot_le)
  have hx1 : x.1 ∈ proj1 G ⊓ K := ⟨mem_proj1.mpr ⟨x, hHG hx, rfl⟩,
    hH1 (mem_proj1.mpr ⟨x, hx, rfl⟩)⟩
  exact (Submodule.mem_bot _).mpr (hH.inj1 x hx ((Submodule.mem_bot R).mp (hKG ▸ hx1)))

/-! ### Comparability -/

/-- **Comparability for a disjoint pair of summands.**

`R e ≲ R f` or `R f ≲ R e`, for `R` von Neumann regular, left CS, left nonsingular and prime, and
`R e`, `R f` disjoint.  This is `VNRR` **9.15** in the only form `VNRR` **8.18**'s induction
needs. -/
theorem comparable_of_disjoint (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hdisj : Disjoint (Ideal.span {e} : Ideal R) (Ideal.span {f})) :
    (∃ a b : R, e * a = a ∧ a * f = a ∧ b * e = b ∧ a * b = e) ∨
      (∃ a b : R, f * a = a ∧ a * e = a ∧ b * f = b ∧ a * b = f) := by
  obtain ⟨G, hGmax⟩ := exists_maximal_good (Ideal.span {e} : Ideal R) (Ideal.span {f})
  obtain ⟨e₁, e₂, he₁, he₂, h12, h21, he₁e, he₂f, hess1, hess2⟩ :=
    exists_closure_pair hreg hcs hns he hf hGmax.1
  obtain ⟨a, b, hea, hae₂, he₂b, hbe₁, hab, hba⟩ :=
    exists_partial_isometry_of_matching hreg hcs hns hGmax.1 he₁ he₂ h12 h21 hess1 hess2
  have haf : a * f = a := by rw [← hae₂, mul_assoc, he₂f, hae₂]
  have hbe : b * e = b := by rw [← hbe₁, mul_assoc, he₁e, hbe₁]
  rcases isEssentialIn_proj_of_maximal hreg hprime hdisj hGmax with hE | hE
  · -- `R e₁` is all of `R e`
    have hspan : (Ideal.span {e} : Ideal R) = Ideal.span {e₁} :=
      le_antisymm (le_span_of_isEssentialIn hns hE he₁ hess1.le)
        (DartLean.BezoutKasch.span_le_span_of_mul_eq he₁e)
    have hee₁ : e * e₁ = e :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mp (hspan ▸ Ideal.mem_span_singleton_self e)
    refine Or.inl ⟨e * a, b, ?_, ?_, hbe, ?_⟩
    · rw [← mul_assoc, he.eq]
    · rw [mul_assoc, haf]
    · rw [mul_assoc, hab, hee₁]
  · -- `R e₂` is all of `R f`
    have hspan : (Ideal.span {f} : Ideal R) = Ideal.span {e₂} :=
      le_antisymm (le_span_of_isEssentialIn hns hE he₂ hess2.le)
        (DartLean.BezoutKasch.span_le_span_of_mul_eq he₂f)
    have hfe₂ : f * e₂ = f :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self he₂).mp (hspan ▸ Ideal.mem_span_singleton_self f)
    refine Or.inr ⟨f * b, a, ?_, ?_, haf, ?_⟩
    · rw [← mul_assoc, hf.eq]
    · rw [mul_assoc, hbe]
    · rw [mul_assoc, hba, hfe₂]

/-- **Comparability for a complementary pair**: `R e ≲ R (1 - e)` or `R (1 - e) ≲ R e`.  This is
the form `VNRR` 8.18's induction uses. -/
theorem comparable_one_sub (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {e : R} (he : IsIdempotentElem e) :
    (∃ a b : R, e * a = a ∧ a * (1 - e) = a ∧ b * e = b ∧ a * b = e) ∨
      (∃ a b : R, (1 - e) * a = a ∧ a * e = a ∧ b * (1 - e) = b ∧ a * b = 1 - e) :=
  comparable_of_disjoint hreg hcs hns hprime he he.one_sub
    (IsIdempotentElem.isCompl_span_singleton_one_sub he).disjoint

end DartLean
