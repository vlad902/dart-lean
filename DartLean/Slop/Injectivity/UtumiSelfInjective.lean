module

public import DartLean.Slop.CSContinuous.CSHalving

@[expose] public section

universe u

namespace DartLean

/-! # Utumi's sufficient condition for self-injectivity

Y. Utumi, *On continuous rings and self injective rings*, Trans. Amer. Math. Soc. **118** (1965),
158–173, **§7**.  The target is

> **Theorem 7.1.** Let `S` be a left continuous ring, and suppose the unit element `1` is a sum of
> orthogonal idempotents `eᵢ`, `i = 1, …, n`, `n > 1`.  If each `S(1 - eᵢ)` contains an isomorphic
> image of `Seᵢ`, then `S` is left self injective.

Everything here is stated elementwise, in terms of idempotents and partial isometries, because
that is the form `DartLean/Slop/CSContinuous/CSHalving.lean` produces and the form the application needs.

## Contents

* `HasBaerAt u` — Utumi's *Property 7.3* for the summand `R u`: every homomorphism from a left
  ideal contained in `R u` into `R` is right multiplication by a single element.  For `u = 1`
  this is exactly Baer's criterion (`Module.Baer.of_hasBaerAt_one`).
* `hasBaerAt_add` — **Lemma 7.4**: Property 7.3 is stable under (internal) direct sums.
* `exists_mul_eq_of_isEssentialIn` — **Lemma 7.2**: over a regular left CS ring, a homomorphism
  from a left ideal `A` into a summand `R f` disjoint from the essential closure `R e` of `A`
  extends to `R e`, i.e. is right multiplication by an element.
* `hasBaerAt_of_embedding` — the heart of **Theorem 7.1**: if right multiplication by `p₀` embeds
  `R u` into `R (1 - u)`, then `R u` has Property 7.3.

The left-continuity hypotheses are spelled `IsVonNeumannRegular` + `IsCSRing` + `IsLeftNonsingular`
rather than Utumi's `(C1) + (C2)`: for a regular ring `C2` is automatic
(`isC2Ring_of_isVonNeumannRegular`) and nonsingularity is automatic
(`isLeftNonsingular_of_isVonNeumannRegular`), so this is the same hypothesis in the only case that
is used.
-/

variable {R : Type u} [Ring R]

/-- **Utumi's Property 7.3 for the summand `R u`**: every `R`-linear map from a left ideal
contained in `R u` into `R` is given by right multiplication by a single ring element.

For an idempotent `u` a homomorphism `R u → R` *is* right multiplication (by its value at `u`), so
this says exactly that every homomorphism from a submodule of `R u` into `R` extends to `R u`. -/
def HasBaerAt (u : R) : Prop :=
  ∀ A : Ideal R, A ≤ Ideal.span {u} → ∀ w : A →ₗ[R] R, ∃ t : R, ∀ a : A, w a = (a : R) * t

/-- Property 7.3 at `1` is Baer's criterion. -/
theorem Module.Baer.of_hasBaerAt_one (h : HasBaerAt (1 : R)) : Module.Baer R R := by
  intro I g
  obtain ⟨t, ht⟩ := h I (by rw [Ideal.span_singleton_one]; exact le_top) g
  exact ⟨LinearMap.mulRight R t, fun x hx => by simpa using (ht ⟨x, hx⟩).symm⟩

/-! ### Lemma 7.2 -/

/-- **Utumi 1965, Lemma 7.2** (orthogonal form).

Let `R` be a regular left CS ring, `e`, `f` orthogonal idempotents, `A` a left ideal which is
essential in `R e`, and `v : A → R` a homomorphism with values in `R f`.  Then `v` is right
multiplication by a single element.

The proof is Utumi's: close up the graph `{a + v a}` to a summand `R g`; right multiplication by
`e` is injective on `R g` and carries it onto the essential closure of `A` in `R e`, which is all
of `R e`; writing `e = x g e` and setting `t = x g f` makes `a + a t = a x g ∈ R g` while
`a + v a ∈ R g`, so `a t - v a` lies in `R g ⊓ R f = 0`. -/
theorem exists_mul_eq_of_isEssentialIn_orthogonal (hreg : IsVonNeumannRegular R)
    (hcs : IsCSRing R) (hns : IsLeftNonsingular R) {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hef : e * f = 0) (hfe : f * e = 0)
    {A : Ideal R} (hess : IsEssentialIn A (Ideal.span {e}))
    (v : A →ₗ[R] R) (hv : ∀ a : A, v a * f = v a) :
    ∃ t : R, ∀ a : A, v a = (a : R) * t := by
  have hAe : ∀ a : A, (a : R) * e = (a : R) := fun a =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hess.le a.property)
  have hAf : ∀ a : A, (a : R) * f = 0 := fun a => by rw [← hAe a, mul_assoc, hef, mul_zero]
  have hvf : ∀ a : A, v a * e = 0 := fun a => by rw [← hv a, mul_assoc, hfe, mul_zero]
  have hu : IsIdempotentElem (e + f) := IsIdempotentElem.add he hf (by rw [hef, hfe, add_zero])
  have hone : IsIdempotentElem (1 - e) := IsIdempotentElem.one_sub he
  -- the graph of `v`, as a left ideal
  set F : A →ₗ[R] R := v + A.subtype with hFdef
  have hFapp : ∀ a : A, F a = v a + (a : R) := fun a => rfl
  set G : Ideal R := LinearMap.range F with hGdef
  have hGmem : ∀ a : A, v a + (a : R) ∈ G := fun a => ⟨a, rfl⟩
  have hGu : G ≤ Ideal.span {e + f} := by
    rintro z ⟨a, rfl⟩
    rw [hFapp a, TauCeti.mem_span_singleton_iff_mul_eq_self hu,
      show (v a + (a : R)) * (e + f) = v a * e + v a * f + ((a : R) * e + (a : R) * f) by
        noncomm_ring, hvf a, hv a, hAe a, hAf a]
    abel
  obtain ⟨g, hg, hessG⟩ := exists_idem_isEssentialIn hcs G
  have hgu : g * (e + f) = g :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp
      (le_span_of_isEssentialIn hns hessG hu hGu (Ideal.mem_span_singleton_self _))
  -- the closure of the graph meets `R (1 - e)` in `0`
  have hdisjG : Disjoint G (Ideal.span {1 - e} : Ideal R) := by
    rw [disjoint_iff, eq_bot_iff]
    intro z hz
    obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.mp hz
    obtain ⟨a, rfl⟩ := hz1
    rw [hFapp a] at hz2 ⊢
    have h2 : (v a + (a : R)) * (1 - e) = v a + (a : R) :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hone).mp hz2
    rw [mul_sub, mul_one, sub_eq_self, add_mul, hvf a, hAe a, zero_add] at h2
    have ha0 : a = (0 : A) := Subtype.ext h2
    simp only [Submodule.mem_bot, ha0, map_zero, ZeroMemClass.coe_zero, add_zero]
  have hdisjg : Disjoint (Ideal.span {g} : Ideal R) (Ideal.span {1 - e}) :=
    disjoint_of_isEssentialIn hessG (isEssentialIn_self _) hdisjG
  have hginj : ∀ x : R, x * g = x → x * e = 0 → x = 0 := by
    intro x hxg hxe
    have h1 : x ∈ (Ideal.span {g} : Ideal R) := (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mpr hxg
    have h2 : x ∈ (Ideal.span {1 - e} : Ideal R) :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hone).mpr (by rw [mul_sub, mul_one, hxe, sub_zero])
    exact (Submodule.mem_bot R).mp (hdisjg.le_bot (Submodule.mem_inf.mpr ⟨h1, h2⟩))
  -- `A ≤ R (g e)`, and `R (g e)` is a summand inside `R e`, hence equal to `R e`
  have hAge : A ≤ Ideal.span {g * e} := by
    intro a ha
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (hessG.le (hGmem ⟨a, ha⟩))
    refine Ideal.mem_span_singleton'.mpr ⟨y, ?_⟩
    rw [← mul_assoc, hy, add_mul, hvf ⟨a, ha⟩, hAe ⟨a, ha⟩, zero_add]
  obtain ⟨h, hh, -, -, hspgeh⟩ := exists_isIdempotentElem_span_singleton_eq hreg (g * e)
  have hhe : (Ideal.span {h} : Ideal R) ≤ Ideal.span {e} := by
    rw [← hspgeh]
    rintro z hz
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by rw [mul_assoc, mul_assoc, he.eq])
  have hspan : (Ideal.span {h} : Ideal R) = Ideal.span {e} :=
    span_eq_of_isEssentialIn hns hess hh (hspgeh ▸ hAge) hhe
  obtain ⟨x, hx⟩ : ∃ x : R, x * (g * e) = e :=
    Ideal.mem_span_singleton'.mp (by rw [hspgeh, hspan]; exact Ideal.mem_span_singleton_self _)
  refine ⟨x * g * f, fun a => ?_⟩
  -- `a + a t = a x g` lies in `R g`, and so does `a + v a`
  have key : (a : R) + (a : R) * (x * g * f) = (a : R) * x * g := by
    calc (a : R) + (a : R) * (x * g * f)
        = (a : R) * e + (a : R) * (x * g * f) := by rw [hAe a]
      _ = (a : R) * (x * (g * e)) + (a : R) * (x * g * f) := by rw [hx]
      _ = (a : R) * x * (g * (e + f)) := by noncomm_ring
      _ = (a : R) * x * g := by rw [hgu]
  set z : R := (a : R) * (x * g * f) - v a with hzdef
  have hzg : z * g = z := by
    have h1 : (a : R) * x * g ∈ (Ideal.span {g} : Ideal R) :=
      Ideal.mem_span_singleton'.mpr ⟨(a : R) * x, rfl⟩
    have h2 : v a + (a : R) ∈ (Ideal.span {g} : Ideal R) := hessG.le (hGmem a)
    have h3 : z ∈ (Ideal.span {g} : Ideal R) := by
      have : z = (a : R) * x * g - (v a + (a : R)) := by rw [hzdef, ← key]; abel
      rw [this]
      exact Submodule.sub_mem _ h1 h2
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp h3
  have hze : z * e = 0 := by
    rw [hzdef, sub_mul, hvf a, sub_zero,
      show (a : R) * (x * g * f) * e = (a : R) * x * g * (f * e) by noncomm_ring, hfe, mul_zero]
  have := hginj z hzg hze
  rw [hzdef, sub_eq_zero] at this
  exact this.symm

/-- **Utumi 1965, Lemma 7.2**, with the two summands only assumed disjoint: a regular ring lets
them be replaced by an orthogonal pair generating the same left ideals. -/
theorem exists_mul_eq_of_isEssentialIn (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R) {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hdisj : Disjoint (Ideal.span {e} : Ideal R) (Ideal.span {f}))
    {A : Ideal R} (hess : IsEssentialIn A (Ideal.span {e}))
    (v : A →ₗ[R] R) (hv : ∀ a : A, v a * f = v a) :
    ∃ t : R, ∀ a : A, v a = (a : R) * t := by
  obtain ⟨e', f', he', hf', hef, hfe, hspe, hspf⟩ :=
    exists_orthogonal_of_disjoint hreg he hf hdisj
  refine exists_mul_eq_of_isEssentialIn_orthogonal hreg hcs hns he' hf' hef hfe
    (hspe ▸ hess) v fun a => ?_
  refine (TauCeti.mem_span_singleton_iff_mul_eq_self hf').mp ?_
  rw [hspf]
  exact (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mpr (hv a)

/-! ### Lemma 7.4 -/

/-- **Utumi 1965, Lemma 7.4**: Property 7.3 is stable under internal direct sums.

If `R e₁` and `R e₂` are orthogonal summands each having Property 7.3, so does
`R (e₁ + e₂) = R e₁ ⊕ R e₂`.  Given `w : A → R` with `A ≤ R (e₁ + e₂)`, first extend `w` on
`A ⊓ R e₂` using `HasBaerAt e₂`, subtract that off, and push the result down to the image
`A · e₁ ≤ R e₁`, where `HasBaerAt e₁` finishes the job. -/
theorem hasBaerAt_add {e₁ e₂ : R} (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0)
    (hb1 : HasBaerAt e₁) (hb2 : HasBaerAt e₂) : HasBaerAt (e₁ + e₂) := by
  intro A hA w
  have hu : IsIdempotentElem (e₁ + e₂) := IsIdempotentElem.add he₁ he₂ (by rw [h12, h21, add_zero])
  have hAu : ∀ a : A, (a : R) * (e₁ + e₂) = (a : R) := fun a =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp (hA a.property)
  obtain ⟨p, hp⟩ := hb2 (A ⊓ Ideal.span {e₂}) inf_le_right
    (w.comp (Submodule.inclusion (inf_le_left : A ⊓ Ideal.span {e₂} ≤ A)))
  set ψ : A →ₗ[R] R := w - (LinearMap.mulRight R (e₂ * p)).comp A.subtype with hψdef
  have hψapp : ∀ a : A, ψ a = w a - (a : R) * (e₂ * p) := fun _ => rfl
  set fA : A →ₗ[R] R := (LinearMap.mulRight R e₁).comp A.subtype with hfAdef
  have hfAapp : ∀ a : A, fA a = (a : R) * e₁ := fun _ => rfl
  have hker : LinearMap.ker fA ≤ LinearMap.ker ψ := by
    intro a ha
    have ha1 : (a : R) * e₁ = 0 := by
      have := LinearMap.mem_ker.mp ha
      rwa [hfAapp a] at this
    have ha2 : (a : R) * e₂ = (a : R) := by
      have h := hAu a
      rw [mul_add, ha1, zero_add] at h
      exact h
    have hmem : (a : R) ∈ A ⊓ Ideal.span {e₂} :=
      ⟨a.property, (TauCeti.mem_span_singleton_iff_mul_eq_self he₂).mpr ha2⟩
    have hwa : w a = (a : R) * p := hp ⟨(a : R), hmem⟩
    rw [LinearMap.mem_ker, hψapp a, hwa, ← mul_assoc, ha2, sub_self]
  have hB1 : LinearMap.range fA ≤ Ideal.span {e₁} := by
    rintro z ⟨a, rfl⟩
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mpr (by rw [hfAapp a, mul_assoc, he₁.eq])
  set q : ↥(LinearMap.range fA) →ₗ[R] R :=
    ((LinearMap.ker fA).liftQ ψ hker).comp fA.quotKerEquivRange.symm.toLinearMap with hqdef
  obtain ⟨r, hr⟩ := hb1 (LinearMap.range fA) hB1 q
  refine ⟨e₁ * r + e₂ * p, fun a => ?_⟩
  have hmemB : fA a ∈ LinearMap.range fA := LinearMap.mem_range_self fA a
  have hqval : q ⟨fA a, hmemB⟩ = ψ a := by
    rw [hqdef]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have h : ψ a = fA a * r := by
    have h0 := hr ⟨fA a, hmemB⟩
    rw [hqval] at h0
    exact h0
  rw [hψapp a, hfAapp a] at h
  have hw : w a = (a : R) * e₁ * r + (a : R) * (e₂ * p) := by
    rw [← h]; abel
  rw [hw]; noncomm_ring

/-! ### Theorem 7.1 -/

/-- **Utumi 1965, Theorem 7.1**, one summand at a time.

Suppose right multiplication by `p₀` embeds the summand `R u` into `R (1 - u)` — elementwise,
`p₀ q₀ = u` (so `x ↦ x p₀` is injective on `R u`, with `y ↦ y q₀` undoing it) and `p₀ u = 0` (so
its image misses `R u`).  Then `R u` has Property 7.3.

Utumi states the hypothesis as "`S(1 - u)` contains an isomorphic image of `S u`", i.e. with the
normalisations `u p₀ = p₀` and `q₀ u = q₀` as well; the proof below never uses those, so this is
recorded in the weaker form.

Utumi's proof: given `w : A → R` with `A ≤ R u`, close `A` up to a summand `R E` inside `R u`,
*normalised* so that `R (1 - u) ≤ R (1 - E)` (this is why `E = u d` rather than the closure
idempotent `d` itself); transport the embedding to `R E ≅ R f₀ ≤ R (1 - u)`; and split
`w a = w a (1 - E) + w a p q`, each summand of which is right multiplication by Lemma 7.2. -/
theorem hasBaerAt_of_embedding (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R) {u p₀ q₀ : R} (hu : IsIdempotentElem u)
    (hpq : p₀ * q₀ = u) (hpu : p₀ * u = 0) :
    HasBaerAt u := by
  intro A hA w
  obtain ⟨d, hd, hessd⟩ := exists_idem_isEssentialIn hcs A
  have hdu : d * u = d :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp
      (le_span_of_isEssentialIn hns hessd hu hA (Ideal.mem_span_singleton_self _))
  set E : R := u * d with hEdef
  have hE : IsIdempotentElem E := by
    change (u * d) * (u * d) = u * d
    rw [show (u * d) * (u * d) = u * (d * u) * d by noncomm_ring, hdu, mul_assoc, hd.eq]
  have hEd : E * d = E := by rw [hEdef, mul_assoc, hd.eq]
  have hdE : d * E = d := by rw [hEdef, ← mul_assoc, hdu, hd.eq]
  have hspanE : (Ideal.span {E} : Ideal R) = Ideal.span {d} :=
    le_antisymm (DartLean.BezoutKasch.span_le_span_of_mul_eq hEd) (DartLean.BezoutKasch.span_le_span_of_mul_eq hdE)
  have hEu : E * u = E := by rw [hEdef, mul_assoc, hdu]
  have hessE : IsEssentialIn A (Ideal.span {E}) := by rw [hspanE]; exact hessd
  set p : R := E * p₀ with hpdef
  set q : R := q₀ * E with hqdef
  set f₀ : R := q₀ * E * p₀ with hf₀def
  have hpq' : p * q = E := by
    rw [hpdef, hqdef, show E * p₀ * (q₀ * E) = E * (p₀ * q₀) * E by noncomm_ring, hpq, hEu, hE.eq]
  have hf₀ : IsIdempotentElem f₀ := by
    change f₀ * f₀ = f₀
    rw [hf₀def, show q₀ * E * p₀ * (q₀ * E * p₀) = q₀ * (E * (p₀ * q₀) * E) * p₀ by noncomm_ring,
      hpq, hEu, hE.eq]
  have hf₀u : f₀ * u = 0 := by
    rw [hf₀def, show q₀ * E * p₀ * u = q₀ * E * (p₀ * u) by noncomm_ring, hpu, mul_zero]
  have hpf₀ : p * f₀ = p := by
    rw [hpdef, hf₀def, show E * p₀ * (q₀ * E * p₀) = (E * (p₀ * q₀) * E) * p₀ by noncomm_ring,
      hpq, hEu, hE.eq]
  have hEdisj : Disjoint (Ideal.span {E} : Ideal R) (Ideal.span {f₀}) := by
    rw [disjoint_iff, eq_bot_iff]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
    have hxE : x * E = x := (TauCeti.mem_span_singleton_iff_mul_eq_self hE).mp hx1
    have hxf : x * f₀ = x := (TauCeti.mem_span_singleton_iff_mul_eq_self hf₀).mp hx2
    have h1 : x * u = x := by rw [← hxE, mul_assoc, hEu, hxE]
    have h2 : x * u = 0 := by rw [← hxf, mul_assoc, hf₀u, mul_zero]
    exact (Submodule.mem_bot R).mpr (by rw [← h1, h2])
  have hone : IsIdempotentElem (1 - E) := IsIdempotentElem.one_sub hE
  obtain ⟨xx, hxx⟩ := exists_mul_eq_of_isEssentialIn hreg hcs hns hE hone
    (IsIdempotentElem.isCompl_span_singleton_one_sub hE).disjoint hessE
    ((LinearMap.mulRight R (1 - E)).comp w) (fun a => by
      change w a * (1 - E) * (1 - E) = w a * (1 - E)
      rw [mul_assoc, hone.eq])
  obtain ⟨yy, hyy⟩ := exists_mul_eq_of_isEssentialIn hreg hcs hns hE hf₀ hEdisj hessE
    ((LinearMap.mulRight R p).comp w) (fun a => by
      change w a * p * f₀ = w a * p
      rw [mul_assoc, hpf₀])
  refine ⟨xx + yy * q, fun a => ?_⟩
  have h1 : w a * (1 - E) = (a : R) * xx := hxx a
  have h2 : w a * p = (a : R) * yy := hyy a
  calc w a = w a * (1 - E) + w a * p * q := by rw [mul_assoc, hpq']; noncomm_ring
    _ = (a : R) * xx + (a : R) * yy * q := by rw [h1, h2]
    _ = (a : R) * (xx + yy * q) := by noncomm_ring

/-! ### Goodearl's halving + Utumi 7.1: a regular left CS ring with no abelian part -/

/-- **A von Neumann regular left CS ring with no nonzero abelian central idempotent is left
self-injective.**

This is Goodearl, *Von Neumann Regular Rings*, **Corollary 13.18** ("a regular ring with no
nonzero abelian central idempotents is right continuous iff right self-injective"), proved here
without the maximal right quotient ring: `CSHalving.lean` supplies Goodearl's **13.15**
decomposition `R = R e₁ ⊕ R e₂ ⊕ R e₃` with `R e₁ ≅ R e₂` and `R e₃ ≲ R e₁` directly for a
regular left CS ring, and that is exactly the hypothesis of Utumi's **Theorem 7.1**.

(`hsemi` is semiprimeness, which `isSemiprime_of_isVonNeumannRegular` supplies, and `hns` is left
nonsingularity, which `isLeftNonsingular_of_isVonNeumannRegular` supplies; both are stated as
hypotheses because that is how `CSHalving.lean` takes them.) -/
theorem injective_of_isCSRing_of_no_abelian_central (hreg : IsVonNeumannRegular R)
    (hcs : IsCSRing R) (hns : IsLeftNonsingular R)
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hno : ∀ v : R, IsIdempotentElem v → v ∈ Set.center R → IsAbelianAt v → v = 0) :
    Module.Injective R R := by
  classical
  have hw : IsIdempotentElem (1 : R) := IsIdempotentElem.one
  have hwc : (1 : R) ∈ Set.center R := Set.one_mem_center
  have hno' : ∀ v : R, IsIdempotentElem v → v ∈ Set.center R → v * 1 = v →
      IsAbelianAt v → v = 0 := fun v hv hvc _ hab => hno v hv hvc hab
  -- **First exhaustion**: `R e₁ ≅ R e₂`.
  obtain ⟨G, hGmax⟩ := exists_maximal_good (Ideal.span {(1 : R)} : Ideal R) (Ideal.span {(1 : R)})
  obtain ⟨e₁, e₂, he₁, he₂, h12, h21, he₁w, he₂w, hess1, hess2⟩ :=
    exists_closure_pair hreg hcs hns hw hw hGmax.1
  obtain ⟨a, b, hea, haf, hfb, hbe, hab, hba⟩ :=
    exists_partial_isometry_of_matching hreg hcs hns hGmax.1 he₁ he₂ h12 h21 hess1 hess2
  set e₃ : R := 1 - e₁ - e₂ with he₃def
  have he₃ : IsIdempotentElem e₃ := by
    change (1 - e₁ - e₂) * (1 - e₁ - e₂) = 1 - e₁ - e₂
    rw [show (1 - e₁ - e₂) * (1 - e₁ - e₂)
        = 1 - e₁ - e₂ - e₁ + e₁ * e₁ + e₁ * e₂ - e₂ + e₂ * e₁ + e₂ * e₂ by noncomm_ring,
      he₁.eq, he₂.eq, h12, h21]
    abel
  have h31 : e₃ * e₁ = 0 := by
    rw [he₃def, show (1 - e₁ - e₂) * e₁ = e₁ - e₁ * e₁ - e₂ * e₁ by noncomm_ring, he₁.eq, h21]
    abel
  have h32 : e₃ * e₂ = 0 := by
    rw [he₃def, show (1 - e₁ - e₂) * e₂ = e₂ - e₁ * e₂ - e₂ * e₂ by noncomm_ring, he₂.eq, h12]
    abel
  have h13 : e₁ * e₃ = 0 := by
    rw [he₃def, show e₁ * (1 - e₁ - e₂) = e₁ - e₁ * e₁ - e₁ * e₂ by noncomm_ring, he₁.eq, h12]
    abel
  have h23 : e₂ * e₃ = 0 := by
    rw [he₃def, show e₂ * (1 - e₁ - e₂) = e₂ - e₂ * e₁ - e₂ * e₂ by noncomm_ring, he₂.eq, h21]
    abel
  have h3w : e₃ * 1 = e₃ := mul_one _
  have hsplit : ∀ z : R, z * 1 = z → z * e₁ + z * e₂ + z * e₃ = z := by
    intro z hz
    rw [he₃def, show z * e₁ + z * e₂ + z * (1 - e₁ - e₂) = z * 1 by noncomm_ring, hz]
  have hnogood : ∀ H : Submodule R (R × R),
      Good (Ideal.span {e₃}) (Ideal.span {e₃}) H → H = ⊥ :=
    no_good_inside hGmax hess1.le hess2.le he₁ he₂ he₃ h31 h32 h13 h23 h21 h3w
  -- **Second exhaustion**: `R e₃ ≲ R e₁`.
  have hstep : ∀ M : Ideal R, M ≤ Ideal.span {e₃} → M ≠ ⊥ →
      ∃ H' : Submodule R (R × R),
        Good (Ideal.span {e₃}) (Ideal.span {e₁}) H' ∧ H' ≠ ⊥ ∧ proj1 H' ≤ M :=
    fun M hM hM0 => exists_good_into_of_ne_bot hreg hsemi hw hwc hno' he₁ he₂ he₃ h13 h3w
      hsplit hbe hba hnogood hM hM0
  obtain ⟨H, hHmax⟩ := exists_maximal_good (Ideal.span {e₃} : Ideal R) (Ideal.span {e₁})
  have hessH : IsEssentialIn (proj1 H) (Ideal.span {e₃}) :=
    isEssentialIn_proj1_of_maximal hHmax he₁ he₃ h13 hstep hnogood
  obtain ⟨f₁, f₂, -, hf₂, -, -, -, hf₂e₁, -, hessf2⟩ :=
    exists_closure_pair hreg hcs hns he₃ he₁ hHmax.1
  have hf₂e₃ : f₂ * e₃ = 0 := by rw [← hf₂e₁, mul_assoc, h13, mul_zero]
  set f : R := (1 - e₃) * f₂ with hfdef
  have hff₂ : f * f₂ = f := by
    rw [hfdef, show (1 - e₃) * f₂ * f₂ = (1 - e₃) * (f₂ * f₂) by noncomm_ring, hf₂.eq]
  have hf₂f : f₂ * f = f₂ := by
    rw [hfdef, show f₂ * ((1 - e₃) * f₂) = f₂ * f₂ - f₂ * e₃ * f₂ by noncomm_ring, hf₂e₃,
      hf₂.eq, zero_mul, sub_zero]
  have hf : IsIdempotentElem f := by
    change f * f = f
    nth_rewrite 1 [hfdef]
    rw [show (1 - e₃) * f₂ * f = (1 - e₃) * (f₂ * f) by noncomm_ring, hf₂f, ← hfdef]
  have hspanf : (Ideal.span {f} : Ideal R) = Ideal.span {f₂} :=
    le_antisymm (DartLean.BezoutKasch.span_le_span_of_mul_eq hff₂) (DartLean.BezoutKasch.span_le_span_of_mul_eq hf₂f)
  have h3f : e₃ * f = 0 := by
    rw [hfdef, show e₃ * ((1 - e₃) * f₂) = (e₃ - e₃ * e₃) * f₂ by noncomm_ring, he₃.eq,
      sub_self, zero_mul]
  have hf3 : f * e₃ = 0 := by
    rw [hfdef, show (1 - e₃) * f₂ * e₃ = (1 - e₃) * (f₂ * e₃) by noncomm_ring, hf₂e₃, mul_zero]
  have hessf : IsEssentialIn (proj2 H) (Ideal.span {f}) := by rw [hspanf]; exact hessf2
  obtain ⟨a₃, b₃, h3a, h3af, -, -, h3ab, -⟩ :=
    exists_partial_isometry_of_matching hreg hcs hns hHmax.1 he₃ hf h3f hf3 hessH hessf
  -- **Utumi 7.1** on each of the three summands.
  have hb1 : HasBaerAt e₁ :=
    hasBaerAt_of_embedding hreg hcs hns he₁ hab (by rw [← haf, mul_assoc, h21, mul_zero])
  have hb2 : HasBaerAt e₂ :=
    hasBaerAt_of_embedding hreg hcs hns he₂ hba (by rw [← hbe, mul_assoc, h12, mul_zero])
  have hb3 : HasBaerAt e₃ :=
    hasBaerAt_of_embedding hreg hcs hns he₃ h3ab (by rw [← h3af, mul_assoc, hf3, mul_zero])
  have hb12 : HasBaerAt (e₁ + e₂) := hasBaerAt_add he₁ he₂ h12 h21 hb1 hb2
  have h12_3 : (e₁ + e₂) * e₃ = 0 := by rw [add_mul, h13, h23, add_zero]
  have h3_12 : e₃ * (e₁ + e₂) = 0 := by rw [mul_add, h31, h32, add_zero]
  have hb123 : HasBaerAt (e₁ + e₂ + e₃) :=
    hasBaerAt_add (IsIdempotentElem.add he₁ he₂ (by rw [h12, h21, add_zero])) he₃ h12_3 h3_12 hb12 hb3
  have hone : e₁ + e₂ + e₃ = 1 := by rw [he₃def]; abel
  rw [hone] at hb123
  exact Module.Baer.injective (Module.Baer.of_hasBaerAt_one hb123)

/-! ### Regular rings with only trivial idempotents -/

/-- **A von Neumann regular ring whose only idempotents are `0` and `1` is semisimple.**

Every principal left ideal is generated by an idempotent, hence is `⊥` or `⊤`; so the lattice of
left ideals is `{⊥, ⊤}`, which is complemented.  (Concretely `R` is a division ring, but the
statement is only needed in this form.) -/
theorem isSemisimpleRing_of_trivial_idempotents (hreg : IsVonNeumannRegular R)
    (htriv : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : IsSemisimpleRing R := by
  have key : ∀ I : Ideal R, I = ⊥ ∨ I = ⊤ := by
    intro I
    rcases eq_or_ne I ⊥ with h | h
    · exact Or.inl h
    refine Or.inr (eq_top_iff.mpr ?_)
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨e, he, -, -, hspan⟩ := exists_isIdempotentElem_span_singleton_eq hreg x
    rcases htriv e he with rfl | rfl
    · refine absurd ?_ hx0
      have hx := Ideal.mem_span_singleton_self x
      rw [hspan] at hx
      simpa using hx
    · rw [← Ideal.span_singleton_one, ← hspan, Ideal.span_le, Set.singleton_subset_iff]
      exact hxI
  have hcl : ComplementedLattice (Submodule R R) := by
    refine ⟨fun I => ?_⟩
    rcases key I with rfl | rfl
    · exact ⟨⊤, isCompl_bot_top⟩
    · exact ⟨⊥, isCompl_top_bot⟩
  exact ⟨⟩

end DartLean
