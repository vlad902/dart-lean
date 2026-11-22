module

public import DartLean.Slop.Socle.SemiArtinianVRing
public import DartLean.Slop.Regular.EquivalentIdempotents


@[expose] public section

universe u

namespace DartLean

/-! # Fully prime semi-Artinian rings: comparability, and Dedekind finite ⟹ unit regular

A short, elementwise route to Baccella's theorem (G. Baccella, *Semiartinian V-rings and
semiartinian von Neumann regular rings*, J. Algebra **173** (1995) 587–612, Thm 3.8) in the
special case of a **fully prime** ring (every proper two-sided ideal prime).

* `SemiArtinianComparability.Embeds e f` (`Re ≲ Rf`, Goodearl's elementwise form: `a ∈ eRf`,
  `b ∈ fRe`, `ab = e`; left–right symmetric).
* `Embeds.add` / `Embeds.of_split`: embeddings add over orthogonal decompositions.
* `exists_split_of_embeds_mod` (Goodearl, *Von Neumann Regular Rings*, 2.20): an embedding
  `ē ≲ f̄` modulo a two-sided ideal `I` of a regular ring lifts to `e = k + (e - k)` with
  `e - k ∈ I`, `f = h + (f - h)` and `Rk ≅ Rh`.
* `socle_step`: in a prime regular ring, for idempotents `e` in the socle and any `f`, either
  `Re ≲ Rf`, or `f` is in the socle and `Rf ≲ Re` (Artinian induction on `Re`, peeling off one
  minimal left ideal at a time; any two minimal left ideals are isomorphic by primeness).
* `comparable_of_fullyPrime`: **a left semi-Artinian regular ring whose proper two-sided ideals are
  all prime satisfies the comparability axiom** (Loewy induction `semiArtinian_induction`: the
  invariant is "comparable inside `I`, and everything inside `I` embeds into everything outside").
* `exists_unit_of_comparable`: comparability + Dedekind finite ⟹ unit regular.
* `unitRegular_of_fullyPrime`: left semi-Artinian + fully prime + Dedekind finite ⟹ unit regular
  (regularity comes for free: fully prime ⟹ every factor ring semiprime). -/

namespace SemiArtinianComparability

variable {R : Type u} [Ring R]

/-- `Re` embeds in `Rf`, elementwise: `a ∈ eRf`, `b ∈ fRe`, `a * b = e`. -/
def Embeds (e f : R) : Prop :=
  ∃ a b : R, e * a = a ∧ a * f = a ∧ f * b = b ∧ b * e = b ∧ a * b = e

theorem Embeds.zero (f : R) : Embeds 0 f := ⟨0, 0, by simp, by simp, by simp, by simp, by simp⟩

theorem Embeds.of_iso {k h : R} (hk : IsIdempotentElem k) (hh : IsIdempotentElem h)
    (hkh : IsoIdemElem k h) : Embeds k h ∧ Embeds h k := by
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := IsoIdemElem.exists_corner hk hh hkh
  exact ⟨⟨a, b, h1, h2, h3, h4, h5⟩, ⟨b, a, h3, h4, h1, h2, h6⟩⟩

/-- Embeddings add over orthogonal decompositions. -/
theorem Embeds.add {e₁ e₂ f₁ f₂ : R} (h₁ : Embeds e₁ f₁) (h₂ : Embeds e₂ f₂)
    (he₁₂ : e₁ * e₂ = 0) (he₂₁ : e₂ * e₁ = 0) (hf₁₂ : f₁ * f₂ = 0) (hf₂₁ : f₂ * f₁ = 0) :
    Embeds (e₁ + e₂) (f₁ + f₂) := by
  obtain ⟨a₁, b₁, ha₁, ha₁', hb₁, hb₁', hab₁⟩ := h₁
  obtain ⟨a₂, b₂, ha₂, ha₂', hb₂, hb₂', hab₂⟩ := h₂
  have x1 : e₁ * a₂ = 0 := by rw [← ha₂, ← mul_assoc, he₁₂, zero_mul]
  have x2 : e₂ * a₁ = 0 := by rw [← ha₁, ← mul_assoc, he₂₁, zero_mul]
  have x3 : a₁ * f₂ = 0 := by rw [← ha₁', mul_assoc, hf₁₂, mul_zero]
  have x4 : a₂ * f₁ = 0 := by rw [← ha₂', mul_assoc, hf₂₁, mul_zero]
  have x5 : f₁ * b₂ = 0 := by rw [← hb₂, ← mul_assoc, hf₁₂, zero_mul]
  have x6 : f₂ * b₁ = 0 := by rw [← hb₁, ← mul_assoc, hf₂₁, zero_mul]
  have x7 : b₁ * e₂ = 0 := by rw [← hb₁', mul_assoc, he₁₂, mul_zero]
  have x8 : b₂ * e₁ = 0 := by rw [← hb₂', mul_assoc, he₂₁, mul_zero]
  have x9 : a₁ * b₂ = 0 := by rw [← ha₁', mul_assoc, x5, mul_zero]
  have x10 : a₂ * b₁ = 0 := by rw [← ha₂', mul_assoc, x6, mul_zero]
  refine ⟨a₁ + a₂, b₁ + b₂, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_mul, mul_add, ha₁, ha₂, x1, x2]; abel
  · simp only [add_mul, mul_add, ha₁', ha₂', x3, x4]; abel
  · simp only [add_mul, mul_add, hb₁, hb₂, x5, x6]; abel
  · simp only [add_mul, mul_add, hb₁', hb₂', x7, x8]; abel
  · simp only [add_mul, mul_add, hab₁, hab₂, x9, x10]; abel

/-- Split form of `Embeds.add`: `k ∈ eRe`, `h ∈ fRf` idempotents with `Rk ≲ Rh` and
`R(e - k) ≲ R(f - h)` give `Re ≲ Rf`. -/
theorem Embeds.of_split {e f k h : R} (hk : IsIdempotentElem k) (hh : IsIdempotentElem h)
    (hek : e * k = k) (hke : k * e = k) (hfh : f * h = h) (hhf : h * f = h)
    (h₁ : Embeds k h) (h₂ : Embeds (e - k) (f - h)) : Embeds e f := by
  have := h₁.add h₂ (by rw [mul_sub, hke, hk.eq, sub_self]) (by rw [sub_mul, hek, hk.eq, sub_self])
    (by rw [mul_sub, hhf, hh.eq, sub_self]) (by rw [sub_mul, hfh, hh.eq, sub_self])
  simpa using this

/-- **Lifting an embedding modulo a two-sided ideal** (Goodearl `VNRR` 2.20).  If `a ∈ eRf`,
`b ∈ fRe` and `a * b ≡ e (mod I)` in a regular ring, then `e = k + (e - k)` with `k ∈ eRe`
idempotent, `e - k ∈ I`, and `Rk ≅ Rh` for an idempotent `h ∈ fRf`. -/
theorem exists_split_of_embeds_mod (hreg : IsVonNeumannRegular R) (I : Ideal R) [I.IsTwoSided]
    {e f a b : R} (he : IsIdempotentElem e)
    (ha : e * a = a) (ha' : a * f = a) (hb : f * b = b) (hb' : b * e = b) (hab : a * b - e ∈ I) :
    ∃ k h : R, IsIdempotentElem k ∧ IsIdempotentElem h ∧ e * k = k ∧ k * e = k ∧
      f * h = h ∧ h * f = h ∧ e - k ∈ I ∧ IsoIdemElem k h := by
  obtain ⟨c, hc⟩ : ∃ c, c = a * b := ⟨_, rfl⟩
  have hce : e * c = c := by rw [hc, ← mul_assoc, ha]
  have hce' : c * e = c := by rw [hc, mul_assoc, hb']
  obtain ⟨w, hw⟩ := hreg c
  obtain ⟨w', hw'⟩ : ∃ w', w' = e * w * e := ⟨_, rfl⟩
  have hw'e : e * w' = w' := by rw [hw', ← mul_assoc, ← mul_assoc, he.eq]
  have hw'e' : w' * e = w' := by rw [hw', mul_assoc, he.eq]
  have hcw : c * w' * c = c := by
    rw [hw']
    calc c * (e * w * e) * c = (c * e) * w * (e * c) := by noncomm_ring
      _ = c := by rw [hce, hce', ← hw]
  obtain ⟨k, hk⟩ : ∃ k, k = w' * c := ⟨_, rfl⟩
  have hkk : IsIdempotentElem k := by
    change k * k = k
    rw [hk]
    calc w' * c * (w' * c) = w' * (c * w' * c) := by noncomm_ring
      _ = w' * c := by rw [hcw]
  have hek : e * k = k := by rw [hk, ← mul_assoc, hw'e]
  have hke : k * e = k := by rw [hk, mul_assoc, hce']
  -- `e - k ∈ I`
  obtain ⟨d, hd⟩ : ∃ d, d = e - c := ⟨_, rfl⟩
  have hdI : d ∈ I := by
    have : d = -(a * b - e) := by rw [hd, hc]; abel
    rw [this]; exact I.neg_mem hab
  have hcd : c = e - d := by rw [hd]; abel
  have hekI : e - k ∈ I := by
    have h2 : (e - d) * w' * (e - d) = w' - d * w' - w' * d + d * w' * d := by
      calc (e - d) * w' * (e - d) = e * w' * e - d * (w' * e) - (e * w') * d + d * w' * d := by
            noncomm_ring
        _ = w' - d * w' - w' * d + d * w' * d := by rw [hw'e, hw'e']
    have h1 : c * w' * c = c := hcw
    rw [hcd, h2] at h1
    have key : e - k = d - d * w' - w' * d + d * w' * d + w' * d := by
      have h3 : k = w' * (e - d) := by rw [hk, hcd]
      rw [h3, mul_sub, hw'e']
      calc e - (w' - w' * d) = (e - d) - (w' - d * w' - w' * d + d * w' * d)
            + d - d * w' - w' * d + d * w' * d + w' * d := by noncomm_ring
        _ = d - d * w' - w' * d + d * w' * d + w' * d := by rw [h1]; noncomm_ring
    rw [key]
    refine I.add_mem (I.add_mem (I.sub_mem (I.sub_mem hdI ?_) ?_) ?_) ?_
    · exact Ideal.mul_mem_right _ I hdI
    · exact I.mul_mem_left _ hdI
    · exact Ideal.mul_mem_right _ I (Ideal.mul_mem_right _ I hdI)
    · exact I.mul_mem_left _ hdI
  -- the isomorphism `Rk ≅ Rh`
  obtain ⟨t, ht⟩ : ∃ t, t = b * k := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = k * w' * a := ⟨_, rfl⟩
  have hst : s * t = k := by
    rw [hs, ht]
    calc k * w' * a * (b * k) = k * (w' * (a * b)) * k := by noncomm_ring
      _ = k := by rw [← hc, ← hk, hkk.eq, hkk.eq]
  have htk : t * k = t := by rw [ht, mul_assoc, hkk.eq]
  have hhh : IsIdempotentElem (t * s) := by
    change t * s * (t * s) = t * s
    calc t * s * (t * s) = t * (s * t) * s := by noncomm_ring
      _ = t * s := by rw [hst, htk]
  refine ⟨k, t * s, hkk, hhh, hek, hke, ?_, ?_, hekI, s, t, hst, rfl⟩
  · rw [ht, ← mul_assoc, ← mul_assoc, hb]
  · rw [hs, mul_assoc, mul_assoc, ha']

section Socle

variable {Q : Type u} [Ring Q]

/-- In a prime ring, an atom `Qa` times any nonzero `x` contains a new atom `Q(a r x)`. -/
theorem exists_atom_mul (hprime : ∀ a b : Q, (∀ r : Q, a * r * b = 0) → a = 0 ∨ b = 0)
    {a x : Q} (ha : IsAtom (Submodule.span Q {a})) (hx : x ≠ 0) :
    ∃ r : Q, a * r * x ≠ 0 ∧ IsAtom (Submodule.span Q {a * r * x}) := by
  have ha0 : a ≠ 0 := by
    rintro rfl; exact ha.1 (by simp)
  obtain ⟨r, hr⟩ : ∃ r, a * r * x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rcases hprime a x hcon with h | h
    · exact ha0 h
    · exact hx h
  refine ⟨r, hr, ?_⟩
  have hmap : Submodule.map (LinearMap.toSpanSingleton Q Q (r * x)) (Submodule.span Q {a}) =
      Submodule.span Q {a * r * x} := by
    rw [Submodule.map_span, Set.image_singleton, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_assoc]
  rw [← hmap]
  refine IsAtom.map_of_ne_bot ha _ ?_
  rw [hmap]
  simpa using hr

/-- A nonzero idempotent `e` of a prime regular ring with nonzero socle contains a minimal
idempotent `e₁ ∈ eQe`. -/
theorem exists_atom_idem (hprime : ∀ a b : Q, (∀ r : Q, a * r * b = 0) → a = 0 ∨ b = 0)
    (hreg : IsVonNeumannRegular Q) {a e : Q} (ha : IsAtom (Submodule.span Q {a}))
    (he : IsIdempotentElem e) (hne : e ≠ 0) :
    ∃ e₁ : Q, IsIdempotentElem e₁ ∧ e * e₁ = e₁ ∧ e₁ * e = e₁ ∧
      IsAtom (Submodule.span Q {e₁}) := by
  obtain ⟨r, hr, hat⟩ := exists_atom_mul hprime ha hne
  set v := a * r * e with hv
  have hve : v * e = v := by rw [hv, mul_assoc, he.eq]
  obtain ⟨w, hw⟩ := hreg v
  set e₁ := e * (w * v) with he₁
  have h1 : IsIdempotentElem e₁ := by
    change e * (w * v) * (e * (w * v)) = e * (w * v)
    calc e * (w * v) * (e * (w * v)) = e * w * (v * e) * w * v := by noncomm_ring
      _ = e * (w * v) := by rw [hve]; rw [show e * w * v * w * v = e * w * (v * w * v) by
            noncomm_ring, ← hw]; noncomm_ring
  have h2 : e * e₁ = e₁ := by rw [he₁, ← mul_assoc, he.eq]
  have h3 : e₁ * e = e₁ := by rw [he₁, mul_assoc, mul_assoc, hve]
  refine ⟨e₁, h1, h2, h3, ?_⟩
  have heq : Submodule.span Q {e₁} = Submodule.span Q {v} := by
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, he₁, ← mul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · rw [Submodule.span_singleton_le_iff_mem]
      have : v = v * e₁ := by
        rw [he₁]
        calc v = v * w * v := hw
          _ = (v * e) * (w * v) := by rw [hve, mul_assoc]
          _ = v * (e * (w * v)) := by rw [mul_assoc]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₁)
  rw [heq]; exact hat

/-- A nonzero socle contains an atom `Qa`. -/
theorem exists_atom_span (h : Ring.socle Q ≠ ⊥) : ∃ a : Q, IsAtom (Submodule.span Q {a}) := by
  rw [socle_eq_sSup_atoms] at h
  obtain ⟨A, hA, hA0⟩ : ∃ A ∈ {p : Ideal Q | IsAtom p}, A ≠ ⊥ := by
    by_contra hcon
    push Not at hcon
    exact h (sSup_eq_bot.mpr hcon)
  obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA0
  refine ⟨a, ?_⟩
  have hle : Submodule.span Q {a} ≤ A := (Submodule.span_singleton_le_iff_mem _ _).mpr haA
  rcases (IsAtom.le_iff hA).mp hle with h' | h'
  · exact absurd h' (by simpa using ha0)
  · rw [h']; exact hA

/-- In a prime regular ring, two minimal idempotents are equivalent. -/
theorem isoIdemElem_of_atoms (hprime : ∀ a b : Q, (∀ r : Q, a * r * b = 0) → a = 0 ∨ b = 0)
    (hreg : IsVonNeumannRegular Q) {e₁ f₁ : Q} (he : IsIdempotentElem e₁)
    (hf : IsIdempotentElem f₁) (hea : IsAtom (Submodule.span Q {e₁}))
    (hfa : IsAtom (Submodule.span Q {f₁})) : IsoIdemElem e₁ f₁ := by
  have he0 : e₁ ≠ 0 := by rintro rfl; exact hea.1 (by simp)
  have hf0 : f₁ ≠ 0 := by rintro rfl; exact hfa.1 (by simp)
  obtain ⟨r, hr⟩ : ∃ r, e₁ * r * f₁ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rcases hprime e₁ f₁ hcon with h | h
    · exact he0 h
    · exact hf0 h
  obtain ⟨t, ht⟩ : ∃ t, t = e₁ * r * f₁ := ⟨_, rfl⟩
  rw [← ht] at hr
  have het : e₁ * t = t := by rw [ht, ← mul_assoc, ← mul_assoc, he.eq]
  have htf : t * f₁ = t := by rw [ht, mul_assoc, hf.eq]
  obtain ⟨w, hw⟩ := hreg t
  -- right multiplication by `t` is injective on `Q e₁`
  have hz : e₁ = t * w * e₁ := by
    have hzK : e₁ - t * w * e₁ ∈
        Submodule.span Q {e₁} ⊓ LinearMap.ker (LinearMap.toSpanSingleton Q Q t) := by
      refine ⟨?_, ?_⟩
      · rw [show e₁ - t * w * e₁ = (1 - t * w) • e₁ by rw [smul_eq_mul, sub_mul, one_mul]]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₁)
      · change (e₁ - t * w * e₁) • t = 0
        rw [smul_eq_mul, sub_mul, het, mul_assoc, het, ← hw, sub_self]
    rcases (IsAtom.le_iff hea).mp
      (inf_le_left : Submodule.span Q {e₁} ⊓ LinearMap.ker (LinearMap.toSpanSingleton Q Q t) ≤ _)
      with h | h
    · rw [h, Submodule.mem_bot, sub_eq_zero] at hzK; exact hzK
    · exfalso
      have : e₁ ∈ Submodule.span Q {e₁} ⊓ LinearMap.ker (LinearMap.toSpanSingleton Q Q t) := by
        rw [h]; exact Submodule.mem_span_singleton_self e₁
      have h2 : e₁ • t = 0 := this.2
      rw [smul_eq_mul, het] at h2
      exact hr h2
  obtain ⟨s, hs⟩ : ∃ s, s = f₁ * w * e₁ := ⟨_, rfl⟩
  have hts : t * s = e₁ := by
    rw [hs, ← mul_assoc, ← mul_assoc, htf, hz.symm]
  have hse : s * e₁ = s := by rw [hs, mul_assoc, he.eq]
  have hfs : f₁ * s = s := by rw [hs, ← mul_assoc, ← mul_assoc, hf.eq]
  refine ⟨t, s, hts, ?_⟩
  -- `g = s t` is a nonzero idempotent with `Q g ≤ Q f₁`, hence `g = f₁`
  have hg0 : s * t ≠ 0 := by
    intro h0
    apply hr
    rw [← het, ← hts, mul_assoc, h0, mul_zero]
  have hgg : s * t * (s * t) = s * t := by
    rw [show s * t * (s * t) = s * (t * s) * t by noncomm_ring, hts, hse]
  have hle : Submodule.span Q {s * t} ≤ Submodule.span Q {f₁} := by
    rw [Submodule.span_singleton_le_iff_mem]
    rw [show s * t = (s * t) • f₁ by rw [smul_eq_mul, mul_assoc, htf]]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f₁)
  rcases (IsAtom.le_iff hfa).mp hle with h | h
  · exact absurd h (by simpa using hg0)
  · have hmem : f₁ ∈ Submodule.span Q {s * t} := h ▸ Submodule.mem_span_singleton_self f₁
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hmem
    rw [smul_eq_mul] at hy
    have h1 : f₁ * (s * t) = f₁ := by rw [← hy, mul_assoc, hgg]
    rw [← mul_assoc, hfs] at h1
    exact h1

theorem comap_subtype_lt {M₀ A B : Submodule Q Q} (hB : B ≤ M₀) (hAB : A < B) :
    A.comap M₀.subtype < B.comap M₀.subtype := by
  refine lt_of_le_of_ne (Submodule.comap_mono hAB.le) fun h => hAB.ne ?_
  have := congrArg (Submodule.map M₀.subtype) h
  rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype] at this
  rw [← inf_eq_right.mpr (hAB.le.trans hB), ← inf_eq_right.mpr hB, this]

theorem isSemisimpleModule_socle : IsSemisimpleModule Q (Ring.socle Q) := by
  have h : IsSemisimpleModule Q ↥(⨆ i ∈ {p : Ideal Q | IsSimpleModule Q p}, i) :=
    isSemisimpleModule_biSup_of_isSemisimpleModule_submodule
      (s := {p : Ideal Q | IsSimpleModule Q p}) (p := id)
      fun i (hi : IsSimpleModule Q i) => (inferInstance : IsSemisimpleModule Q i)
  rw [← sSup_eq_iSup] at h
  rw [Ring.socle_def]
  exact h

/-- **The socle step.**  In a prime regular ring, for idempotents `e ∈ socle` and any `f`:
`Qe ≲ Qf`, or `f ∈ socle` and `Qf ≲ Qe`. -/
theorem socle_step (hprime : ∀ a b : Q, (∀ r : Q, a * r * b = 0) → a = 0 ∨ b = 0)
    (hreg : IsVonNeumannRegular Q) {e₀ : Q} (he₀ : e₀ ∈ Ring.socle Q) :
    ∀ e : Q, IsIdempotentElem e → Submodule.span Q {e} ≤ Submodule.span Q {e₀} →
      ∀ f : Q, IsIdempotentElem f → Embeds e f ∨ (f ∈ Ring.socle Q ∧ Embeds f e) := by
  have hle₀ : Submodule.span Q {e₀} ≤ Ring.socle Q :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr he₀
  have _ : IsSemisimpleModule Q (Ring.socle Q) := isSemisimpleModule_socle
  have _ : IsSemisimpleModule Q (Submodule.span Q {e₀}) :=
    IsSemisimpleModule.of_injective (Submodule.inclusion hle₀) (Submodule.inclusion_injective _)
  have _ : IsArtinian Q (Submodule.span Q {e₀}) := inferInstance
  set M₀ := Submodule.span Q {e₀}
  suffices H : ∀ W : Submodule Q M₀, ∀ e : Q, IsIdempotentElem e → Submodule.span Q {e} ≤ M₀ →
      (Submodule.span Q {e}).comap M₀.subtype = W →
      ∀ f : Q, IsIdempotentElem f → Embeds e f ∨ (f ∈ Ring.socle Q ∧ Embeds f e) from
    fun e he hle f hf => H _ e he hle rfl f hf
  intro W
  induction W using WellFoundedLT.induction with
  | _ W ih =>
  intro e he hle hW f hf
  by_cases he0 : e = 0
  · subst he0; exact Or.inl (Embeds.zero f)
  by_cases hf0 : f = 0
  · subst hf0; exact Or.inr ⟨zero_mem _, Embeds.zero e⟩
  have hsoc : Ring.socle Q ≠ ⊥ := by
    intro h
    have : e ∈ Ring.socle Q := hle.trans hle₀ (Submodule.mem_span_singleton_self e)
    rw [h, Submodule.mem_bot] at this
    exact he0 this
  obtain ⟨a, ha⟩ := exists_atom_span hsoc
  obtain ⟨e₁, he₁, hee₁, he₁e, hea⟩ := exists_atom_idem hprime hreg ha he he0
  obtain ⟨f₁, hf₁, hff₁, hf₁f, hfa⟩ := exists_atom_idem hprime hreg ha hf hf0
  obtain ⟨hEF, hFE⟩ := Embeds.of_iso he₁ hf₁ (isoIdemElem_of_atoms hprime hreg he₁ hf₁ hea hfa)
  have he' := IsIdempotentElem.sub he₁ he he₁e hee₁
  have hf' := IsIdempotentElem.sub hf₁ hf hf₁f hff₁
  have hlt : Submodule.span Q {e - e₁} < Submodule.span Q {e} := by
    have hle' : Submodule.span Q {e - e₁} ≤ Submodule.span Q {e} := by
      rw [Submodule.span_singleton_le_iff_mem]
      rw [show e - e₁ = (e - e₁) • e by rw [smul_eq_mul, sub_mul, he.eq, he₁e]]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
    refine lt_of_le_of_ne hle' fun heq => ?_
    have hmem : e₁ ∈ Submodule.span Q {e - e₁} := by
      rw [heq, show e₁ = e₁ • e by rw [smul_eq_mul, he₁e]]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hmem
    rw [smul_eq_mul] at hy
    have : e₁ = 0 := by
      rw [← he₁.eq]
      nth_rewrite 1 [← hy]
      rw [mul_assoc, sub_mul, hee₁, he₁.eq, sub_self, mul_zero]
    exact hea.1 (by rw [this]; simp)
  rcases ih _ (hW ▸ comap_subtype_lt hle hlt) (e - e₁) he' (hlt.le.trans hle) rfl (f - f₁) hf' with
    h | ⟨hsoc', h⟩
  · exact Or.inl (Embeds.of_split he₁ hf₁ hee₁ he₁e hff₁ hf₁f hEF h)
  · refine Or.inr ⟨?_, Embeds.of_split hf₁ he₁ hff₁ hf₁f hee₁ he₁e hFE h⟩
    have hf₁s : f₁ ∈ Ring.socle Q := by
      rw [socle_eq_sSup_atoms]
      exact (le_sSup hfa : Submodule.span Q {f₁} ≤ _) (Submodule.mem_span_singleton_self f₁)
    simpa using add_mem hsoc' hf₁s

end Socle

/-- **Comparability** (Goodearl's comparability axiom) for a left semi-Artinian regular ring all
of whose proper two-sided ideals are prime.  Loewy induction on the invariant "idempotents inside
`I` are comparable, and an idempotent inside `I` embeds in every idempotent outside `I`". -/
theorem comparable_of_fullyPrime (hreg : IsVonNeumannRegular R) (hsa : P_177.left R)
    (hfp : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊤ →
      ∀ a b : R, (∀ r : R, a * r * b ∈ I) → a ∈ I ∨ b ∈ I)
    {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : Embeds e f ∨ Embeds f e := by
  let C : Ideal R → Prop := fun I =>
    (∀ e f : R, IsIdempotentElem e → IsIdempotentElem f → e ∈ I → f ∈ I →
      Embeds e f ∨ Embeds f e) ∧
    (∀ e f : R, IsIdempotentElem e → IsIdempotentElem f → e ∈ I → f ∉ I → Embeds e f)
  have hC : C ⊤ := by
    refine semiArtinian_induction C ⟨fun e f _ _ he _ => ?_, fun e f _ _ he _ => ?_⟩ ?_ ?_
    · rw [Submodule.mem_bot] at he; subst he; exact Or.inl (Embeds.zero f)
    · rw [Submodule.mem_bot] at he; subst he; exact Embeds.zero f
    · intro c hne hdir hc
      refine ⟨fun e f he hf hec hfc => ?_, fun e f he hf hec hfc => ?_⟩
      · obtain ⟨J₁, hJ₁, h₁⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hec
        obtain ⟨J₂, hJ₂, h₂⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hfc
        obtain ⟨J, hJ, hJ₁J, hJ₂J⟩ := hdir J₁ hJ₁ J₂ hJ₂
        exact (hc J hJ).2.1 e f he hf (hJ₁J h₁) (hJ₂J h₂)
      · obtain ⟨J, hJ, h⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hec
        exact (hc J hJ).2.2 e f he hf h fun hfJ => hfc (le_sSup hJ hfJ)
    · intro I hI2 hCI hItop
      have _ : I.IsTwoSided := hI2
      have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
      have _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
      have hprimeQ : ∀ a b : R ⧸ I, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0 := by
        intro a b hab
        obtain ⟨a, rfl⟩ := hsurj a
        obtain ⟨b, rfl⟩ := hsurj b
        have := hfp I hI2 hItop a b fun r => by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          simpa [map_mul] using hab (Ideal.Quotient.mk I r)
        rcases this with h | h
        · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr h)
        · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mpr h)
      have hregQ : IsVonNeumannRegular (R ⧸ I) := fun x => by
        obtain ⟨x, rfl⟩ := hsurj x
        obtain ⟨y, hy⟩ := hreg x
        exact ⟨Ideal.Quotient.mk I y, by rw [← map_mul, ← map_mul, ← hy]⟩
      have hsaQ : P_177.left (R ⧸ I) := p177_quotient I hsa
      let K : Ideal R := Ideal.comap (Ideal.Quotient.mk I) (Ring.socle (R ⧸ I))
      have hK2 : K.IsTwoSided := ⟨fun b hx => by
        change Ideal.Quotient.mk I _ ∈ Ring.socle (R ⧸ I)
        rw [map_mul]
        exact Ideal.mul_mem_right _ _ hx⟩
      have hIK : I ≤ K := fun x hx => by
        change Ideal.Quotient.mk I x ∈ Ring.socle (R ⧸ I)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact zero_mem _
      -- lifting an embedding from `R ⧸ I`
      have lift : ∀ e f : R, IsIdempotentElem e → IsIdempotentElem f →
          Embeds (Ideal.Quotient.mk I e) (Ideal.Quotient.mk I f) →
          ∃ k h : R, IsIdempotentElem k ∧ IsIdempotentElem h ∧ e * k = k ∧ k * e = k ∧
            f * h = h ∧ h * f = h ∧ e - k ∈ I ∧ IsoIdemElem k h := by
        intro e f he hf ⟨a', b', ha, ha', hb, hb', hab⟩
        obtain ⟨a₀, rfl⟩ := hsurj a'
        obtain ⟨b₀, rfl⟩ := hsurj b'
        refine exists_split_of_embeds_mod hreg I (a := e * a₀ * f) (b := f * b₀ * e) he
          (by rw [← mul_assoc, ← mul_assoc, he.eq]) (by rw [mul_assoc, hf.eq])
          (by rw [← mul_assoc, ← mul_assoc, hf.eq]) (by rw [mul_assoc, he.eq]) ?_
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, map_mul, map_mul,
          map_mul, ha, ha', hb, hb', hab, sub_self]
      have hhK : ∀ k h : R, k ∈ K → IsoIdemElem k h → IsIdempotentElem h → h ∈ K := by
        intro k h hk ⟨x, y, hxy, hyx⟩ hh
        have : h = y * k * x := by
          rw [← hh.eq, ← hyx, ← hxy]; noncomm_ring
        rw [this]
        exact Ideal.mul_mem_right _ _ (K.mul_mem_left _ hk)
      have hmemK : ∀ e : R, e ∈ K → Ideal.Quotient.mk I e ∈ Ring.socle (R ⧸ I) := fun _ h => h
      refine ⟨K, lt_of_le_of_ne hIK fun hcon => socle_ne_bot_of_semiArtinian hsaQ ?_, hK2,
        ?_, ?_⟩
      · rw [← Ideal.map_comap_of_surjective _ hsurj (Ring.socle (R ⧸ I))]
        change Ideal.map (Ideal.Quotient.mk I) K = ⊥
        rw [← hcon, Ideal.map_quotient_self]
      · -- both inside `K`
        have step : ∀ e f : R, IsIdempotentElem e → IsIdempotentElem f →
            Embeds (Ideal.Quotient.mk I e) (Ideal.Quotient.mk I f) →
            Embeds e f ∨ Embeds f e := by
          intro e f he hf hEmb
          obtain ⟨k, h, hk, hh, hek, hke, hfh, hhf, hekI, hiso⟩ := lift e f he hf hEmb
          obtain ⟨hKH, hHK⟩ := Embeds.of_iso hk hh hiso
          have he' := IsIdempotentElem.sub hk he hke hek
          have hf' := IsIdempotentElem.sub hh hf hhf hfh
          by_cases hfhI : f - h ∈ I
          · rcases hCI.1 _ _ he' hf' hekI hfhI with h₁ | h₁
            · exact Or.inl (Embeds.of_split hk hh hek hke hfh hhf hKH h₁)
            · exact Or.inr (Embeds.of_split hh hk hfh hhf hek hke hHK h₁)
          · exact Or.inl (Embeds.of_split hk hh hek hke hfh hhf hKH (hCI.2 _ _ he' hf' hekI hfhI))
        intro e f he hf heK hfK
        rcases socle_step hprimeQ hregQ (hmemK e heK) _ (he.map (Ideal.Quotient.mk I)) le_rfl _
            (hf.map (Ideal.Quotient.mk I)) with
          h | ⟨-, h⟩
        · exact step e f he hf h
        · exact (step f e hf he h).symm
      · -- `e` inside, `f` outside
        intro e f he hf heK hfK
        rcases socle_step hprimeQ hregQ (hmemK e heK) _ (he.map (Ideal.Quotient.mk I)) le_rfl _
            (hf.map (Ideal.Quotient.mk I)) with
          hEmb | ⟨hfs, -⟩
        · obtain ⟨k, h, hk, hh, hek, hke, hfh, hhf, hekI, hiso⟩ := lift e f he hf hEmb
          obtain ⟨hKH, -⟩ := Embeds.of_iso hk hh hiso
          have he' := IsIdempotentElem.sub hk he hke hek
          have hf' := IsIdempotentElem.sub hh hf hhf hfh
          have hkK : k ∈ K := by rw [← hke]; exact K.mul_mem_left _ heK
          have hhK' := hhK k h hkK hiso hh
          have hfhI : f - h ∉ I := fun hcon => hfK (by
            simpa using K.add_mem (hIK hcon) hhK')
          exact Embeds.of_split hk hh hek hke hfh hhf hKH (hCI.2 _ _ he' hf' hekI hfhI)
        · exact absurd hfs hfK
  exact hC.1 e f he hf Submodule.mem_top Submodule.mem_top

/-- **Comparability + Dedekind finite ⟹ unit regular.** -/
theorem exists_unit_of_comparable [IsDedekindFiniteMonoid R] (hreg : IsVonNeumannRegular R)
    (hcomp : ∀ e f : R, IsIdempotentElem e → IsIdempotentElem f → Embeds e f ∨ Embeds f e)
    (x : R) : ∃ u : Rˣ, x = x * u * x := by
  obtain ⟨y, hy⟩ := hreg x
  obtain ⟨x', hx'⟩ : ∃ x', x' = y * x * y := ⟨_, rfl⟩
  have h1 : x * x' * x = x := by
    rw [hx']; calc x * (y * x * y) * x = (x * y * x) * y * x := by noncomm_ring
      _ = x := by rw [← hy, ← hy]
  have h2 : x' * x * x' = x' := by
    rw [hx']; calc y * x * y * x * (y * x * y) = y * (x * y * x) * y * x * y := by noncomm_ring
      _ = y * x * y := by
        rw [← hy, show y * x * y * x * y = y * (x * y * x) * y by noncomm_ring, ← hy]
  have hp : IsIdempotentElem (x' * x) := by
    change x' * x * (x' * x) = x' * x; rw [← mul_assoc, h2]
  have hq : IsIdempotentElem (x * x') := by
    change x * x' * (x * x') = x * x'; rw [← mul_assoc, h1]
  have hx'q : x' * (1 - x * x') = 0 := by rw [mul_sub, mul_one, ← mul_assoc, h2, sub_self]
  have hqx : (1 - x * x') * x = 0 := by rw [sub_mul, one_mul, h1, sub_self]
  have hxp : x * (1 - x' * x) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, h1, sub_self]
  have hpx' : (1 - x' * x) * x' = 0 := by rw [sub_mul, one_mul, h2, sub_self]
  rcases hcomp _ _ hp.one_sub hq.one_sub with ⟨a, b, -, ha', hb, -, hab⟩ |
    ⟨a, b, -, ha', hb, -, hab⟩
  · have hx'b : x' * b = 0 := by rw [← hb, ← mul_assoc, hx'q, zero_mul]
    have hax : a * x = 0 := by rw [← ha', mul_assoc, hqx, mul_zero]
    have huv : (x' + a) * (x + b) = 1 := by
      rw [add_mul, mul_add, mul_add, hx'b, hax, hab]; abel
    refine ⟨⟨x' + a, x + b, huv, mul_eq_one_comm.mp huv⟩, ?_⟩
    change x = x * (x' + a) * x
    rw [mul_add, add_mul, h1, mul_assoc x a x, hax, mul_zero, add_zero]
  · have hxb : x * b = 0 := by rw [← hb, ← mul_assoc, hxp, zero_mul]
    have hax' : a * x' = 0 := by rw [← ha', mul_assoc, hpx', mul_zero]
    have hvu : (x + a) * (x' + b) = 1 := by
      rw [add_mul, mul_add, mul_add, hxb, hax', hab]; abel
    refine ⟨⟨x' + b, x + a, mul_eq_one_comm.mp hvu, hvu⟩, ?_⟩
    change x = x * (x' + b) * x
    rw [mul_add, add_mul, h1, hxb, zero_mul, add_zero]

/-- **Left semi-Artinian + fully prime + Dedekind finite ⟹ unit regular** (Baccella 1995,
Thm 3.8, fully prime case; no V-ring hypothesis needed: a fully prime ring has all factor rings
semiprime, which with semi-Artinian already forces regularity). -/
theorem unitRegular_of_fullyPrime [IsDedekindFiniteMonoid R] (hsa : P_177.left R)
    (hfp : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊤ →
      ∀ a b : R, (∀ r : R, a * r * b ∈ I) → a ∈ I ∨ b ∈ I)
    (x : R) : ∃ u : Rˣ, x = x * u * x := by
  have hsp : FactorSemiprime R := by
    intro I hI a ha
    by_cases hItop : I = ⊤
    · rw [hItop]; exact Submodule.mem_top
    · exact (hfp I hI hItop a a ha).elim id id
  have hreg := isVonNeumannRegular_of_factorSemiprime_of_P_177_left hsp hsa
  exact exists_unit_of_comparable hreg
    (fun e f he hf => comparable_of_fullyPrime hreg hsa hfp he hf) x

end SemiArtinianComparability

end DartLean
