module

public import DartLean.Slop.Regular.ContinuousRegularUnitRegular
public import DartLean.Slop.Regular.OreIBN
public import DartLean.Slop.Socle.SemiArtinianComparability
public import DartLean.Slop.Regular.Vaserstein
public import DartLean.Slop.Distributive.SerialPInjectiveHelpers


@[expose] public section

universe u

namespace DartLean

/-! # A regular left CS ring without IBN has a Cuntz pair

Goodearl, *Von Neumann Regular Rings* (Pitman 1979), 13.17/13.18 and 10.16/10.21, mirrored to
left modules and stated elementwise (idempotents `e` and the left ideals `R e`), with no maximal
quotient rings, injective hulls or type theory.

* `CuntzRegular.PInf p` — `R p ⊕ R p ≲ R p`, as four elements of `p R p`; `Embeds e f`
  (`SemiArtinianComparability`) is `R e ≲ R f`.
* `exists_mul_eq_of_iSupIndep` — over a left self-injective ring, right multiplications
  prescribed on an independent family of left ideals are realised by one element.
* `embeds_of_family` — embeddings of an independent family extend to the essential closure
  (Goodearl 10.15(a)); `pInf_of_family` — two disjoint families of copies make the closure
  properly infinite.
* `exists_pInf_of_not_df` — Goodearl 5.5/5.7: `x y = d ≠ y x` in `d R d` gives a nonzero properly
  infinite idempotent under `d` (closure of the shift's diagonal matrix units).
* `exists_central_comparison` — Goodearl 9.14 for a disjoint pair: a central `u` with
  `R(1-u)e ≲ R(1-u)k` and `R u k ≲ R u e` (regular + left CS; maximal matching + central cover).
* `exists_central_pInf` — Goodearl 10.16 (a) ⟹ (b), relative to a central `d`: a directly
  infinite central corner contains a nonzero properly infinite central idempotent.
* `pInf_one` — Goodearl 10.21 gluing: if no nonzero central corner is directly finite, `1` is
  properly infinite.
* `exists_cuntz_of_isCSRing` — **regular + left CS + ¬IBN ⟹ Cuntz pair**: directly finite central
  corners are unit-regular (Goodearl 13.23 generalized) hence IBN, so they vanish; then there is no
  abelian central idempotent, `R` is left self-injective (Goodearl 13.18), and `pInf_one` applies.
-/

namespace CuntzRegular

open SemiArtinianComparability

variable {R : Type u} [Ring R]

/-! ### Proper infiniteness of an idempotent -/

/-- `R p ⊕ R p ≲ R p`, elementwise: `s₁, s₂, t₁, t₂ ∈ p R p` with `tᵢ sⱼ = δᵢⱼ p`.  For `p = 1`
this is a Cuntz pair. -/
def PInf (p : R) : Prop :=
  ∃ s₁ s₂ t₁ t₂ : R, p * s₁ = s₁ ∧ s₁ * p = s₁ ∧ p * s₂ = s₂ ∧ s₂ * p = s₂ ∧
    p * t₁ = t₁ ∧ t₁ * p = t₁ ∧ p * t₂ = t₂ ∧ t₂ * p = t₂ ∧
    t₁ * s₁ = p ∧ t₁ * s₂ = 0 ∧ t₂ * s₁ = 0 ∧ t₂ * s₂ = p

theorem Embeds.trans' {e f g : R} (h₁ : Embeds e f) (h₂ : Embeds f g) : Embeds e g := by
  obtain ⟨a₁, b₁, h1, h2, h3, h4, h5⟩ := h₁
  obtain ⟨a₂, b₂, k1, k2, k3, k4, k5⟩ := h₂
  refine ⟨a₁ * a₂, b₂ * b₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, h1]
  · rw [mul_assoc, k2]
  · rw [← mul_assoc, k3]
  · rw [mul_assoc, h4]
  · calc a₁ * a₂ * (b₂ * b₁) = a₁ * (a₂ * b₂) * b₁ := by noncomm_ring
      _ = e := by rw [k5, h2, h5]

/-- `R e ≤ R f` gives `R e ≲ R f`. -/
theorem Embeds.of_mul_eq {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = e) : Embeds e f :=
  ⟨e, f * e, he.eq, hef, by rw [← mul_assoc, hf.eq], by rw [mul_assoc, he.eq],
    by rw [← mul_assoc, hef, he.eq]⟩

theorem IsoE.embeds {g f : R} (h : DartLean.SerialPInj.Iso g f) : Embeds g f := by
  obtain ⟨α, β, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨α, β, h1, h2, h3, h4, h5⟩

/-- An embedding `R e ≲ R f` is an isomorphism onto `R (b a) ≤ R f`. -/
theorem Embeds.exists_isoE {e f : R} (h : Embeds e f) :
    ∃ g : R, IsIdempotentElem g ∧ g * f = g ∧ DartLean.SerialPInj.Iso e g := by
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h
  have hg : IsIdempotentElem (b * a) := by
    change b * a * (b * a) = b * a
    rw [show b * a * (b * a) = b * (a * b) * a by noncomm_ring, h5, h4]
  have k1 : a * (b * a) = a := by rw [← mul_assoc, h5, h1]
  have k2 : b * a * b = b := by rw [mul_assoc, h5, h4]
  exact ⟨b * a, hg, by rw [mul_assoc, h2], a, b, h1, k1, k2, h4, h5, rfl⟩

/-- A properly infinite idempotent contains two orthogonal copies of itself. -/
theorem PInf.exists_halves {w : R} (h : PInf w) :
    ∃ u v : R, IsIdempotentElem u ∧ IsIdempotentElem v ∧ u * v = 0 ∧ v * u = 0 ∧
      u * w = u ∧ w * u = u ∧ v * w = v ∧ w * v = v ∧ Embeds w u ∧ Embeds w v := by
  obtain ⟨s₁, s₂, t₁, t₂, a1, a2, a3, a4, b1, b2, b3, b4, c11, c12, c21, c22⟩ := h
  have hu : IsIdempotentElem (s₁ * t₁) := by
    change s₁ * t₁ * (s₁ * t₁) = s₁ * t₁
    rw [show s₁ * t₁ * (s₁ * t₁) = s₁ * (t₁ * s₁) * t₁ by noncomm_ring, c11, a2]
  have hv : IsIdempotentElem (s₂ * t₂) := by
    change s₂ * t₂ * (s₂ * t₂) = s₂ * t₂
    rw [show s₂ * t₂ * (s₂ * t₂) = s₂ * (t₂ * s₂) * t₂ by noncomm_ring, c22, a4]
  have huv : s₁ * t₁ * (s₂ * t₂) = 0 := by
    rw [show s₁ * t₁ * (s₂ * t₂) = s₁ * (t₁ * s₂) * t₂ by noncomm_ring, c12]; simp
  have hvu : s₂ * t₂ * (s₁ * t₁) = 0 := by
    rw [show s₂ * t₂ * (s₁ * t₁) = s₂ * (t₂ * s₁) * t₁ by noncomm_ring, c21]; simp
  have hE₁ : Embeds w (s₁ * t₁) :=
    ⟨t₁, s₁, b1, by rw [← mul_assoc, c11, b1], by rw [mul_assoc, c11, a2], a2, c11⟩
  have hE₂ : Embeds w (s₂ * t₂) :=
    ⟨t₂, s₂, b3, by rw [← mul_assoc, c22, b3], by rw [mul_assoc, c22, a4], a4, c22⟩
  exact ⟨s₁ * t₁, s₂ * t₂, hu, hv, huv, hvu, by rw [mul_assoc, b2], by rw [← mul_assoc, a1],
    by rw [mul_assoc, b4], by rw [← mul_assoc, a3], hE₁, hE₂⟩

/-- Two orthogonal copies of `R p` under `p` make `p` properly infinite. -/
theorem PInf.of_embeds {p p₁ p₂ : R} (h12 : p₁ * p₂ = 0) (h21 : p₂ * p₁ = 0)
    (hp₁ : p₁ * p = p₁) (hp₂ : p₂ * p = p₂) (e₁ : Embeds p p₁) (e₂ : Embeds p p₂) :
    PInf p := by
  obtain ⟨a₁, b₁, x1, x2, x3, x4, x5⟩ := e₁
  obtain ⟨a₂, b₂, y1, y2, y3, y4, y5⟩ := e₂
  have ha₁p : a₁ * p = a₁ := by rw [← x2, mul_assoc, hp₁]
  have ha₂p : a₂ * p = a₂ := by rw [← y2, mul_assoc, hp₂]
  have hpp : p * p = p := by
    calc p * p = a₁ * b₁ * p := by rw [x5]
      _ = p := by rw [mul_assoc, x4, x5]
  refine ⟨p * b₁, p * b₂, a₁, a₂, by rw [← mul_assoc, hpp], by rw [mul_assoc, x4],
    by rw [← mul_assoc, hpp], by rw [mul_assoc, y4], x1, ha₁p, y1, ha₂p, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ha₁p, x5]
  · rw [← mul_assoc, ha₁p, ← x2, ← y3, mul_assoc, ← mul_assoc p₁, h12]; simp
  · rw [← mul_assoc, ha₂p, ← y2, ← x3, mul_assoc, ← mul_assoc p₂, h21]; simp
  · rw [← mul_assoc, ha₂p, y5]

/-- Proper infiniteness transfers along an isomorphism `R g ≅ R f`. -/
theorem PInf.of_isoE {f g : R} (h : PInf f) (hiso : DartLean.SerialPInj.Iso g f) : PInf g := by
  obtain ⟨s₁, s₂, t₁, t₂, a1, a2, a3, a4, b1, b2, b3, b4, c11, c12, c21, c22⟩ := h
  obtain ⟨α, β, h1, h2, h3, h4, h5, h6⟩ := hiso
  have key : ∀ x y : R, f * y = y → α * x * β * (α * y * β) = α * (x * y) * β := by
    intro x y hy
    calc α * x * β * (α * y * β) = α * (x * (β * α) * y) * β := by noncomm_ring
      _ = α * (x * y) * β := by rw [h6, mul_assoc x f y, hy]
  have hfb : α * f * β = g := by rw [h2, h5]
  have L : ∀ x : R, g * (α * x * β) = α * x * β := fun x => by
    rw [← mul_assoc, ← mul_assoc, h1]
  have Rt : ∀ x : R, α * x * β * g = α * x * β := fun x => by rw [mul_assoc, h4]
  refine ⟨α * s₁ * β, α * s₂ * β, α * t₁ * β, α * t₂ * β, L _, Rt _, L _, Rt _, L _, Rt _,
    L _, Rt _, ?_, ?_, ?_, ?_⟩
  · rw [key _ _ a1, c11, hfb]
  · rw [key _ _ a3, c12]; simp
  · rw [key _ _ a1, c21]; simp
  · rw [key _ _ a3, c22, hfb]

/-- Proper infiniteness is preserved by cutting down with a central idempotent. -/
theorem PInf.mul_central {g h : R} (hg : PInf g) (hc : h ∈ Set.center R)
    (hh : IsIdempotentElem h) : PInf (h * g) := by
  obtain ⟨s₁, s₂, t₁, t₂, a1, a2, a3, a4, b1, b2, b3, b4, c11, c12, c21, c22⟩ := hg
  have hcomm : ∀ x : R, x * h = h * x := fun x => (Semigroup.mem_center_iff.mp hc x)
  have key : ∀ x y : R, h * x * (h * y) = h * (x * y) := by
    intro x y
    rw [show h * x * (h * y) = h * (x * h) * y by noncomm_ring, hcomm x,
      show h * (h * x) * y = (h * h) * (x * y) by noncomm_ring, hh.eq]
  refine ⟨h * s₁, h * s₂, h * t₁, h * t₂, by rw [key, a1], by rw [key, a2],
    by rw [key, a3], by rw [key, a4], by rw [key, b1], by rw [key, b2], by rw [key, b3],
    by rw [key, b4], by rw [key, c11], by rw [key, c12, mul_zero], by rw [key, c21, mul_zero],
    by rw [key, c22]⟩

/-! ### Independent families and Baer's criterion -/

/-- Right multiplication by `c`, as the kernel of a left-linear map: `y ∈ ker ↔ y * c = 0`. -/
theorem mem_ker_toSpanSingleton {c y : R} :
    y ∈ LinearMap.ker (LinearMap.toSpanSingleton R R c) ↔ y * c = 0 := by
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- If every generator `g i` is killed by right multiplication by `c`, so is their sum. -/
theorem iSup_span_le_ker {ι : Type*} {g : ι → R} {c : R} (h : ∀ i, g i * c = 0) :
    (⨆ i, (Ideal.span {g i} : Ideal R)) ≤ LinearMap.ker (LinearMap.toSpanSingleton R R c) :=
  iSup_le fun i => (Submodule.span_singleton_le_iff_mem _ _).mpr (mem_ker_toSpanSingleton.mpr (h i))

theorem mul_eq_zero_of_mem_iSup {ι : Type*} {g : ι → R} {c : R} (h : ∀ i, g i * c = 0) {y : R}
    (hy : y ∈ ⨆ i, (Ideal.span {g i} : Ideal R)) : y * c = 0 :=
  mem_ker_toSpanSingleton.mp (iSup_span_le_ker h hy)

theorem mul_eq_of_mem_iSup {ι : Type*} {g : ι → R} {m c : R} (h : ∀ i, g i * m = g i * c)
    {y : R} (hy : y ∈ ⨆ i, (Ideal.span {g i} : Ideal R)) : y * m = y * c := by
  have := mul_eq_zero_of_mem_iSup (c := m - c) (fun i => by rw [mul_sub, h i, sub_self]) hy
  rwa [mul_sub, sub_eq_zero] at this

/-- Pairwise orthogonal idempotents generate an independent family of left ideals. -/
theorem iSupIndep_span_of_orthogonal {ι : Type*} {e : ι → R} (he : ∀ i, IsIdempotentElem (e i))
    (horth : ∀ i j, i ≠ j → e i * e j = 0) :
    iSupIndep fun i => (Ideal.span {e i} : Ideal R) := by
  intro i
  rw [disjoint_iff, eq_bot_iff]
  rintro x ⟨hx1, hx2⟩
  have h1 : x * e i = x := (TauCeti.mem_span_singleton_iff_mul_eq_self (he i)).mp hx1
  have hle : (⨆ (j) (_ : j ≠ i), (Ideal.span {e j} : Ideal R)) ≤
      LinearMap.ker (LinearMap.toSpanSingleton R R (e i)) :=
    iSup₂_le fun j hj => (Submodule.span_singleton_le_iff_mem _ _).mpr
      (mem_ker_toSpanSingleton.mpr (horth j i hj))
  have h2 : x * e i = 0 := mem_ker_toSpanSingleton.mp (hle hx2)
  rw [Submodule.mem_bot, ← h1, h2]

/-- Two sums of left ideals separated by one element `m` (`uᵢ m = uᵢ`, `vⱼ m = 0`) are
disjoint. -/
theorem disjoint_iSup_span {ι κ : Type*} {u : ι → R} {v : κ → R} {m : R}
    (hu : ∀ i, u i * m = u i) (hv : ∀ j, v j * m = 0) :
    Disjoint (⨆ i, (Ideal.span {u i} : Ideal R)) (⨆ j, (Ideal.span {v j} : Ideal R)) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro x ⟨hx1, hx2⟩
  have h1 : x * m = x * 1 := mul_eq_of_mem_iSup (fun i => by rw [hu i, mul_one]) hx1
  have h2 : x * m = 0 := mul_eq_zero_of_mem_iSup hv hx2
  rw [Submodule.mem_bot, ← mul_one x, ← h1, h2]

/-- **Baer's criterion on an internal direct sum.**  Over a left self-injective ring, right
multiplications by `c i` prescribed on an independent family of left ideals `L i` are all
realised by a single element. -/
theorem exists_mul_eq_of_iSupIndep (hbaer : Module.Baer R R) {ι : Type*} (L : ι → Ideal R)
    (hL : iSupIndep L) (c : ι → R) : ∃ m : R, ∀ i, ∀ x ∈ L i, x * m = x * c i := by
  classical
  set Φ : (Π₀ i, L i) →ₗ[R] R := DFinsupp.lsum ℕ (fun i => (L i).subtype) with hΦ
  have hinj : Function.Injective Φ := hL.dfinsupp_lsum_injective
  set Ψ : (Π₀ i, L i) →ₗ[R] R :=
    DFinsupp.lsum ℕ (fun i => (LinearMap.toSpanSingleton R R (c i)).comp (L i).subtype) with hΨ
  let e := LinearEquiv.ofInjective Φ hinj
  obtain ⟨g, hg⟩ := hbaer (LinearMap.range Φ) (Ψ.comp e.symm.toLinearMap)
  refine ⟨g 1, fun i x hx => ?_⟩
  have h1 : g x = x * g 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hmem : x ∈ LinearMap.range Φ := ⟨DFinsupp.single i ⟨x, hx⟩, by simp [hΦ]⟩
  rw [← h1, hg x hmem]
  have : e.symm ⟨x, hmem⟩ = DFinsupp.single i ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]; ext; simp [e, hΦ]
  simp [this, hΨ]

/-- **Nonsingularity kills maps vanishing on an essential left ideal**: if `N` is essential in
`R q` and right multiplication by `x` kills `N`, then it kills `q`. -/
theorem mul_eq_zero_of_isEssentialIn (hns : IsLeftNonsingular R) {N : Ideal R} {q x : R}
    (hess : IsEssentialIn N (Ideal.span {q})) (hN : ∀ n ∈ N, n * x = 0) : q * x = 0 := by
  have hE : IsEssential (Submodule.comap (LinearMap.toSpanSingleton R R q) N) :=
    isEssential_comap_of_isEssentialIn (LinearMap.toSpanSingleton R R q) hess
      (fun r => (Ideal.span {q}).smul_mem r (Ideal.mem_span_singleton_self q))
  refine hns _ (IsEssential.mono (fun r hr => ?_) hE)
  rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hr
  simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
  rw [← mul_assoc]; exact hN _ hr

/-- **Embeddings of an independent family extend to the essential closure** (Goodearl `VNRR`
10.15(a) for one family, elementwise).  If `R wᵢ ≲ R uᵢ` for independent families `(R wᵢ)` and
`(R uᵢ)`, `⨁ R wᵢ` is essential in `R p` and every `uᵢ` lies in `R p'`, then `R p ≲ R p'`. -/
theorem embeds_of_family (hbaer : Module.Baer R R) (hns : IsLeftNonsingular R) {ι : Type*}
    {w u : ι → R} (hwind : iSupIndep fun i => (Ideal.span {w i} : Ideal R))
    (huind : iSupIndep fun i => (Ideal.span {u i} : Ideal R))
    (hemb : ∀ i, Embeds (w i) (u i)) {p p' : R} (hp : IsIdempotentElem p)
    (hp'i : IsIdempotentElem p')
    (hess : IsEssentialIn (⨆ i, (Ideal.span {w i} : Ideal R)) (Ideal.span {p}))
    (hp' : ∀ i, u i * p' = u i) : Embeds p p' := by
  choose a b ha using hemb
  have hwp : ∀ i, w i * p = w i := fun i =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self hp).mp (hess.le (Ideal.mem_iSup_of_mem i (Ideal.mem_span_singleton_self _)))
  obtain ⟨A, hA⟩ := exists_mul_eq_of_iSupIndep hbaer _ hwind a
  have haind : iSupIndep fun i => (Ideal.span {a i} : Ideal R) :=
    huind.mono fun i => (Submodule.span_singleton_le_iff_mem _ _).mpr
      (Ideal.mem_span_singleton'.mpr ⟨a i, (ha i).2.1⟩)
  obtain ⟨B, hB⟩ := exists_mul_eq_of_iSupIndep hbaer _ haind b
  have hwA : ∀ i, w i * A = a i := fun i => by
    rw [hA i _ (Ideal.mem_span_singleton_self _), (ha i).1]
  have haB : ∀ i, a i * B = w i := fun i => by
    rw [hB i _ (Ideal.mem_span_singleton_self _), (ha i).2.2.2.2]
  have hap' : ∀ i, a i * p' = a i := fun i => by
    rw [← (ha i).2.1, mul_assoc, hp' i]
  set x : R := p * A * p' * B * p - p with hx
  have hpx : p * x = x := by
    rw [hx, mul_sub, hp.eq,
      show p * (p * A * p' * B * p) = (p * p) * A * p' * B * p by noncomm_ring, hp.eq]
  have hwx : ∀ i, w i * x = 0 := fun i => by
    rw [hx, mul_sub, hwp i]
    rw [show w i * (p * A * p' * B * p) = (w i * p) * A * p' * B * p by noncomm_ring, hwp i,
      hwA i, hap' i, haB i, hwp i, sub_self]
  have h0 : p * x = 0 :=
    mul_eq_zero_of_isEssentialIn hns hess fun n hn => mul_eq_zero_of_mem_iSup hwx hn
  have hx0 : x = 0 := by rw [← hpx, h0]
  refine ⟨p * A * p', p' * B * p, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, hp.eq]
  · rw [mul_assoc, hp'i.eq]
  · rw [← mul_assoc, ← mul_assoc, hp'i.eq]
  · rw [mul_assoc, hp.eq]
  · rw [hx, sub_eq_zero] at hx0
    rw [show p * A * p' * (p' * B * p) = p * A * (p' * p') * B * p by noncomm_ring, hp'i.eq, hx0]

/-! ### Proper infiniteness from a pair of families -/

theorem mul_eq_of_isEssentialIn_le {N : Ideal R} {p y : R} (hp : IsIdempotentElem p)
    (hess : IsEssentialIn N (Ideal.span {p})) (hy : y ∈ N) : y * p = y :=
  (TauCeti.mem_span_singleton_iff_mul_eq_self hp).mp (hess.le hy)

theorem iSup_span_le_span {ι : Type*} {g : ι → R} {p : R} (hp : IsIdempotentElem p)
    (h : ∀ i, g i * p = g i) : (⨆ i, (Ideal.span {g i} : Ideal R)) ≤ Ideal.span {p} :=
  iSup_le fun i => (Submodule.span_singleton_le_iff_mem _ _).mpr
    ((TauCeti.mem_span_singleton_iff_mul_eq_self hp).mpr (h i))

/-- **Two disjoint families of copies make the closure properly infinite.**  If `R wᵢ ≲ R uᵢ`
and `R wᵢ ≲ R vᵢ`, where `(R wᵢ)`, `(R uᵢ)`, `(R vᵢ)` are independent, `⨁ R uᵢ` and `⨁ R vᵢ`
are disjoint and lie in `R p`, and `⨁ R wᵢ` is essential in `R p`, then `R p ⊕ R p ≲ R p`. -/
theorem pInf_of_family (hbaer : Module.Baer R R) (hreg : IsVonNeumannRegular R)
    (hcs : IsCSRing R) (hns : IsLeftNonsingular R) {ι : Type*} {w u v : ι → R}
    (hwind : iSupIndep fun i => (Ideal.span {w i} : Ideal R))
    (huind : iSupIndep fun i => (Ideal.span {u i} : Ideal R))
    (hvind : iSupIndep fun i => (Ideal.span {v i} : Ideal R))
    (huv : Disjoint (⨆ i, (Ideal.span {u i} : Ideal R)) (⨆ i, (Ideal.span {v i} : Ideal R)))
    (hu : ∀ i, Embeds (w i) (u i)) (hv : ∀ i, Embeds (w i) (v i)) {p : R}
    (hp : IsIdempotentElem p)
    (hess : IsEssentialIn (⨆ i, (Ideal.span {w i} : Ideal R)) (Ideal.span {p}))
    (hup : ∀ i, u i * p = u i) (hvp : ∀ i, v i * p = v i) : PInf p := by
  obtain ⟨p₁, hp₁, hess₁⟩ := exists_idem_isEssentialIn hcs (⨆ i, (Ideal.span {u i} : Ideal R))
  obtain ⟨p₂, hp₂, hess₂⟩ := exists_idem_isEssentialIn hcs (⨆ i, (Ideal.span {v i} : Ideal R))
  obtain ⟨q₁, q₂, hq₁, hq₂, h12, h21, hs₁, hs₂⟩ :=
    exists_orthogonal_of_disjoint hreg hp₁ hp₂ (disjoint_of_isEssentialIn hess₁ hess₂ huv)
  have hle₁ : (Ideal.span {p₁} : Ideal R) ≤ Ideal.span {p} :=
    le_span_of_isEssentialIn hns hess₁ hp (iSup_span_le_span hp hup)
  have hle₂ : (Ideal.span {p₂} : Ideal R) ≤ Ideal.span {p} :=
    le_span_of_isEssentialIn hns hess₂ hp (iSup_span_le_span hp hvp)
  have hq₁p : q₁ * p = q₁ := (TauCeti.mem_span_singleton_iff_mul_eq_self hp).mp
    (hle₁ (hs₁ ▸ Ideal.mem_span_singleton_self q₁))
  have hq₂p : q₂ * p = q₂ := (TauCeti.mem_span_singleton_iff_mul_eq_self hp).mp
    (hle₂ (hs₂ ▸ Ideal.mem_span_singleton_self q₂))
  have E₁ : Embeds p q₁ := embeds_of_family hbaer hns hwind huind hu hp hq₁ hess fun i =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self hq₁).mp (hs₁ ▸ hess₁.le
      (Ideal.mem_iSup_of_mem i (Ideal.mem_span_singleton_self _)))
  have E₂ : Embeds p q₂ := embeds_of_family hbaer hns hwind hvind hv hp hq₂ hess fun i =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self hq₂).mp (hs₂ ▸ hess₂.le
      (Ideal.mem_iSup_of_mem i (Ideal.mem_span_singleton_self _)))
  exact PInf.of_embeds h12 h21 hq₁p hq₂p E₁ E₂

/-! ### Goodearl 5.5/5.7: a directly infinite corner contains a properly infinite idempotent -/

section Shift

theorem shift_e0_idem {d x y : R} (hd : IsIdempotentElem d) (hx2 : x * d = x) (hy1 : d * y = y)
    (hy2 : y * d = y) (hxy : x * y = d) : IsIdempotentElem (d - y * x) := by
  change (d - y * x) * (d - y * x) = d - y * x
  have : (d - y * x) * (d - y * x) = d * d - d * y * x - y * (x * d) + y * (x * y) * x := by
    noncomm_ring
  rw [this, hd.eq, hy1, hx2, hxy, hy2]; abel

theorem shift_x_e0 {d x y : R} (hx1 : d * x = x) (hx2 : x * d = x) (hxy : x * y = d) :
    x * (d - y * x) = 0 := by
  rw [mul_sub, hx2, ← mul_assoc, hxy, hx1, sub_self]

theorem shift_e0_y {d x y : R} (hy1 : d * y = y) (hy2 : y * d = y) (hxy : x * y = d) :
    (d - y * x) * y = 0 := by
  rw [sub_mul, hy1, mul_assoc, hxy, hy2, sub_self]

theorem shift_e0_mul_pow_mul_d {d x y : R} (hd : IsIdempotentElem d) (hx2 : x * d = x)
    (m : ℕ) : (d - y * x) * x ^ m * d = (d - y * x) * x ^ m := by
  cases m with
  | zero => rw [pow_zero, mul_one, sub_mul, hd.eq, mul_assoc, hx2]
  | succ m => rw [mul_assoc, pow_succ, mul_assoc, hx2]

theorem shift_key {d x y : R} (hd : IsIdempotentElem d) (hx1 : d * x = x) (hx2 : x * d = x)
    (hy1 : d * y = y) (hy2 : y * d = y) (hxy : x * y = d) (n k : ℕ) :
    (d - y * x) * x ^ n * y ^ k * (d - y * x) = if n = k then d - y * x else 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [(shift_e0_idem hd hx2 hy1 hy2 hxy).eq]
    | succ k =>
      rw [pow_succ', pow_zero, mul_one, ← mul_assoc, shift_e0_y hy1 hy2 hxy]; simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [pow_zero, mul_one, pow_succ, mul_assoc, mul_assoc, shift_x_e0 hx1 hx2 hxy]; simp
    | succ k =>
      have h1 : (d - y * x) * x ^ (n + 1) * y ^ (k + 1) = (d - y * x) * x ^ n * y ^ k := by
        rw [pow_succ, pow_succ', show (d - y * x) * (x ^ n * x) * (y * y ^ k) =
          (d - y * x) * x ^ n * (x * y) * y ^ k by noncomm_ring, hxy,
          shift_e0_mul_pow_mul_d hd hx2]
      rw [h1, ih k]
      simp

theorem shift_mul {d x y : R} (hd : IsIdempotentElem d) (hx1 : d * x = x) (hx2 : x * d = x)
    (hy1 : d * y = y) (hy2 : y * d = y) (hxy : x * y = d) (n m k l : ℕ) :
    y ^ n * (d - y * x) * x ^ m * (y ^ k * (d - y * x) * x ^ l) =
      if m = k then y ^ n * (d - y * x) * x ^ l else 0 := by
  rw [show y ^ n * (d - y * x) * x ^ m * (y ^ k * (d - y * x) * x ^ l) =
    y ^ n * ((d - y * x) * x ^ m * y ^ k * (d - y * x)) * x ^ l by noncomm_ring,
    shift_key hd hx1 hx2 hy1 hy2 hxy]
  split_ifs <;> simp [mul_assoc]

theorem shift_mul_d {d x y : R} (hd : IsIdempotentElem d) (hx2 : x * d = x) (n m : ℕ) :
    y ^ n * (d - y * x) * x ^ m * d = y ^ n * (d - y * x) * x ^ m := by
  calc y ^ n * (d - y * x) * x ^ m * d = y ^ n * ((d - y * x) * x ^ m * d) := by noncomm_ring
    _ = y ^ n * ((d - y * x) * x ^ m) := by rw [shift_e0_mul_pow_mul_d hd hx2]
    _ = _ := by noncomm_ring

end Shift

/-- **Goodearl 5.5 + 5.7, elementwise.**  If `x, y ∈ d R d` with `x y = d ≠ y x`, then over a
regular left self-injective ring there is a nonzero properly infinite idempotent `f ∈ R d`: the
closure of `⨁ₙ R eₙₙ`, where `eₙₘ = yⁿ (d - y x) xᵐ` are the matrix units of the shift. -/
theorem exists_pInf_of_not_df (hbaer : Module.Baer R R) (hreg : IsVonNeumannRegular R)
    (hcs : IsCSRing R) (hns : IsLeftNonsingular R) {d x y : R} (hd : IsIdempotentElem d)
    (hx1 : d * x = x) (hx2 : x * d = x) (hy1 : d * y = y) (hy2 : y * d = y) (hxy : x * y = d)
    (hyx : y * x ≠ d) : ∃ f : R, IsIdempotentElem f ∧ f ≠ 0 ∧ f * d = f ∧ PInf f := by
  classical
  set E : ℕ → ℕ → R := fun n m => y ^ n * (d - y * x) * x ^ m with hE
  have hmul : ∀ n m k l, E n m * E k l = if m = k then E n l else 0 :=
    shift_mul hd hx1 hx2 hy1 hy2 hxy
  have hw : ∀ n, IsIdempotentElem (E n n) := fun n => by
    change E n n * E n n = E n n; rw [hmul]; simp
  have horth : ∀ n k, n ≠ k → E n n * E k k = 0 := fun n k h => by rw [hmul]; simp [h]
  have hwind : iSupIndep fun n => (Ideal.span {E n n} : Ideal R) :=
    iSupIndep_span_of_orthogonal hw horth
  have huind : iSupIndep fun n => (Ideal.span {E (2 * n) (2 * n)} : Ideal R) :=
    iSupIndep_span_of_orthogonal (fun n => hw _) fun n k h => horth _ _ (by omega)
  have hvind : iSupIndep fun n => (Ideal.span {E (2 * n + 1) (2 * n + 1)} : Ideal R) :=
    iSupIndep_span_of_orthogonal (fun n => hw _) fun n k h => horth _ _ (by omega)
  obtain ⟨m, hm⟩ := exists_mul_eq_of_iSupIndep hbaer _ hwind
    (fun n => if n % 2 = 0 then (1 : R) else 0)
  have huv : Disjoint (⨆ n, (Ideal.span {E (2 * n) (2 * n)} : Ideal R))
      (⨆ n, (Ideal.span {E (2 * n + 1) (2 * n + 1)} : Ideal R)) := by
    refine disjoint_iSup_span (m := m) (fun n => ?_) (fun n => ?_)
    · rw [hm _ _ (Ideal.mem_span_singleton_self _)]; simp
    · rw [hm _ _ (Ideal.mem_span_singleton_self _)]; simp [Nat.add_mod]
  have hemb : ∀ n k, Embeds (E n n) (E k k) := fun n k =>
    ⟨E n k, E k n, by rw [hmul]; simp, by rw [hmul]; simp, by rw [hmul]; simp,
      by rw [hmul]; simp, by rw [hmul]; simp⟩
  obtain ⟨F, hF, hessF⟩ := exists_idem_isEssentialIn hcs (⨆ n, (Ideal.span {E n n} : Ideal R))
  have hmemF : ∀ n, E n n * F = E n n := fun n =>
    mul_eq_of_isEssentialIn_le hF hessF (Ideal.mem_iSup_of_mem n (Ideal.mem_span_singleton_self _))
  refine ⟨F, hF, ?_, ?_, pInf_of_family hbaer hreg hcs hns hwind huind hvind huv
    (fun n => hemb n (2 * n)) (fun n => hemb n (2 * n + 1)) hF hessF (fun n => hmemF _)
    (fun n => hmemF _)⟩
  · rintro rfl
    have h0 := hmemF 0
    simp only [hE, pow_zero, one_mul, mul_one, mul_zero] at h0
    exact hyx (sub_eq_zero.mp h0.symm).symm
  · have hle : (Ideal.span {F} : Ideal R) ≤ Ideal.span {d} :=
      le_span_of_isEssentialIn hns hessF hd
        (iSup_span_le_span hd fun n => shift_mul_d hd hx2 n n)
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hd).mp (hle (Ideal.mem_span_singleton_self F))

/-! ### General comparability for a disjoint pair (Goodearl 9.14, elementwise) -/

theorem Embeds.mul_central {x y z : R} (h : Embeds x y) (hz : z ∈ Set.center R)
    (hzi : IsIdempotentElem z) : Embeds (z * x) (z * y) := by
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h
  have hcomm : ∀ t : R, t * z = z * t := fun t => Semigroup.mem_center_iff.mp hz t
  have key : ∀ p q : R, z * p * (z * q) = z * (p * q) := by
    intro p q
    rw [show z * p * (z * q) = z * (p * z) * q by noncomm_ring, hcomm p,
      show z * (z * p) * q = (z * z) * (p * q) by noncomm_ring, hzi.eq]
  exact ⟨z * a, z * b, by rw [key, h1], by rw [key, h2], by rw [key, h3], by rw [key, h4],
    by rw [key, h5]⟩

/-- A nonzero product `κ r lam` of idempotents in disjoint summands yields a nonzero matching
between `R κ` and `R lam` (the engine of `Comparability.exists_good_of_prime`, with the nonzero
product supplied instead of primeness). -/
theorem exists_good_of_mul_ne (hreg : IsVonNeumannRegular R) {P Q : Ideal R}
    (hdisj : Disjoint P Q) {κ lam r : R} (hκ : IsIdempotentElem κ)
    (hκP : (Ideal.span {κ} : Ideal R) ≤ P) (hlamQ : (Ideal.span {lam} : Ideal R) ≤ Q)
    (hr : κ * r * lam ≠ 0) :
    ∃ H : Submodule R (R × R), Good P Q H ∧ H ≠ ⊥ ∧ proj1 H ≤ Ideal.span {κ} ∧
      proj2 H ≤ Ideal.span {lam} := by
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
    intro z _
    refine Ideal.mem_span_singleton'.mpr ⟨z * r, ?_⟩
    rw [hmdef, mul_assoc]
  refine ⟨mulGraph u m, ?_, mulGraph_ne_bot hu hu0, ?_, ?_⟩
  · refine good_mulGraph hu (fun z hz hzm => ?_) (huspan.trans hκP)
      (fun z hz => hlamQ (hQmem z hz)) (fun z z' hz hz' hzz => ?_)
    · calc z = z * u := hz.symm
        _ = z * (u * m * (s * κ)) := by rw [humn]
        _ = z * u * m * (s * κ) := by noncomm_ring
        _ = z * m * (s * κ) := by rw [hz]
        _ = 0 := by rw [hzm, zero_mul]
    · refine (Submodule.mem_bot R).mp (hdisj.le_bot (Submodule.mem_inf.mpr ⟨?_, ?_⟩))
      · exact hκP (huspan ((TauCeti.mem_span_singleton_iff_mul_eq_self hu).mpr hz))
      · rw [hzz]; exact hlamQ (hQmem z' hz')
  · rw [proj1_mulGraph hu]; exact huspan
  · rintro z hz
    obtain ⟨x, hx, rfl⟩ := mem_proj2.mp hz
    rw [hx.2]
    exact hQmem x.1 hx.1

/-- A matching whose projections avoid those of a maximal matching is zero. -/
theorem eq_bot_of_maximal_good {P Q K L : Ideal R} (hdisj : Disjoint P Q)
    {G H : Submodule R (R × R)} (hGmax : Maximal (Good P Q) G) (hH : Good P Q H)
    (hH1 : proj1 H ≤ K) (hKG : proj1 G ⊓ K = ⊥) (hH2 : proj2 H ≤ L) (hLG : proj2 G ⊓ L = ⊥) :
    H = ⊥ := by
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
    exact P.add_mem (hGmax.1.mem1 g hg) (hH.mem1 h hh)
  have hmem2 : ∀ x ∈ G ⊔ H, x.2 ∈ Q := by
    intro x hx
    obtain ⟨g, hg, h, hh, rfl⟩ := hsplit x hx
    exact Q.add_mem (hGmax.1.mem2 g hg) (hH.mem2 h hh)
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
  have hHG : H ≤ G := le_trans le_sup_right (hGmax.2 hgood le_sup_left)
  refine le_antisymm (fun x hx => ?_) bot_le
  have hx1 : x.1 ∈ proj1 G ⊓ K := ⟨mem_proj1.mpr ⟨x, hHG hx, rfl⟩,
    hH1 (mem_proj1.mpr ⟨x, hx, rfl⟩)⟩
  exact (Submodule.mem_bot _).mpr (hH.inj1 x hx ((Submodule.mem_bot R).mp (hKG ▸ hx1)))

/-- **General comparability for a disjoint pair of summands** (Goodearl `VNRR` 9.14, for
`R e`, `R k` with `R e ∩ R k = 0`, over a regular left CS ring): there is a central idempotent
`u` with `R (1 - u) e ≲ R (1 - u) k` and `R u k ≲ R u e`.

A maximal matching between `R e` and `R k` closes up to `R e₁ ≅ R e₂`; `u` is the central cover
of the leftover `c` of `R e`.  On `1 - u` the leftover vanishes; on `u` the leftover `dd` of `R k`
vanishes, since otherwise `dd R c ≠ 0` (faithfulness of `c` in `uR`), hence `c R dd ≠ 0`
(semiprimeness), and the two leftovers would carry a nonzero matching extending the maximal one. -/
theorem exists_central_comparison (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R) {e k : R} (he : IsIdempotentElem e) (hk : IsIdempotentElem k)
    (hdisj : Disjoint (Ideal.span {e} : Ideal R) (Ideal.span {k})) :
    ∃ u : R, IsIdempotentElem u ∧ u ∈ Set.center R ∧
      Embeds ((1 - u) * e) ((1 - u) * k) ∧ Embeds (u * k) (u * e) := by
  have hsemi := isSemiprime_of_isVonNeumannRegular hreg
  obtain ⟨G, hGmax⟩ := exists_maximal_good (Ideal.span {e} : Ideal R) (Ideal.span {k})
  obtain ⟨e₁, e₂, he₁, he₂, h12, h21, he₁e, he₂k, hess1, hess2⟩ :=
    exists_closure_pair hreg hcs hns he hk hGmax.1
  obtain ⟨a, b, hea, hae₂, he₂b, hbe₁, hab, hba⟩ :=
    exists_partial_isometry_of_matching hreg hcs hns hGmax.1 he₁ he₂ h12 h21 hess1 hess2
  -- the two-sided versions `e₁' = e e₁ ≤ e`, `e₂' = k e₂ ≤ k` and the leftovers `c`, `dd`
  set e₁' := e * e₁ with he₁'def
  set e₂' := k * e₂ with he₂'def
  set c := e - e₁' with hcdef
  set dd := k - e₂' with hdddef
  have he₁'i : IsIdempotentElem e₁' := by
    change e * e₁ * (e * e₁) = e * e₁
    rw [show e * e₁ * (e * e₁) = e * (e₁ * e) * e₁ by noncomm_ring, he₁e, mul_assoc, he₁.eq]
  have he₂'i : IsIdempotentElem e₂' := by
    change k * e₂ * (k * e₂) = k * e₂
    rw [show k * e₂ * (k * e₂) = k * (e₂ * k) * e₂ by noncomm_ring, he₂k, mul_assoc, he₂.eq]
  have hee₁' : e * e₁' = e₁' := by rw [he₁'def, ← mul_assoc, he.eq]
  have he₁'e : e₁' * e = e₁' := by rw [he₁'def, mul_assoc, he₁e]
  have hke₂' : k * e₂' = e₂' := by rw [he₂'def, ← mul_assoc, hk.eq]
  have he₂'k : e₂' * k = e₂' := by rw [he₂'def, mul_assoc, he₂k]
  have hc : IsIdempotentElem c := by
    change (e - e₁') * (e - e₁') = e - e₁'
    rw [sub_mul, mul_sub, mul_sub, he.eq, hee₁', he₁'e, he₁'i.eq]; abel
  have hdd : IsIdempotentElem dd := by
    change (k - e₂') * (k - e₂') = k - e₂'
    rw [sub_mul, mul_sub, mul_sub, hk.eq, hke₂', he₂'k, he₂'i.eq]; abel
  have hce : c * e = c := by rw [hcdef, sub_mul, he.eq, he₁'e]
  have hddk : dd * k = dd := by rw [hdddef, sub_mul, hk.eq, he₂'k]
  have he₁c : e₁ * c = 0 := by
    rw [hcdef, mul_sub, he₁e, he₁'def, ← mul_assoc, he₁e, he₁.eq, sub_self]
  have he₂dd : e₂ * dd = 0 := by
    rw [hdddef, mul_sub, he₂k, he₂'def, ← mul_assoc, he₂k, he₂.eq, sub_self]
  -- the matching's projections avoid the leftovers
  have hKG : proj1 G ⊓ Ideal.span {c} = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hz1, hz2⟩
    have h1 : z * e₁ = z := (TauCeti.mem_span_singleton_iff_mul_eq_self he₁).mp (hess1.le hz1)
    have h2 : z * c = z := (TauCeti.mem_span_singleton_iff_mul_eq_self hc).mp hz2
    rw [Submodule.mem_bot, ← h2, ← h1, mul_assoc, he₁c, mul_zero]
  have hLG : proj2 G ⊓ Ideal.span {dd} = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hz1, hz2⟩
    have h1 : z * e₂ = z := (TauCeti.mem_span_singleton_iff_mul_eq_self he₂).mp (hess2.le hz1)
    have h2 : z * dd = z := (TauCeti.mem_span_singleton_iff_mul_eq_self hdd).mp hz2
    rw [Submodule.mem_bot, ← h2, ← h1, mul_assoc, he₂dd, mul_zero]
  -- the central cover of `c`
  obtain ⟨u, hu, huc, huc', -, hfaith⟩ := exists_centralCover hsemi hns hcs c
  have hcomm : ∀ t : R, t * u = u * t := fun t => Semigroup.mem_center_iff.mp huc t
  have hud : u * dd = 0 := by
    by_contra hne
    obtain ⟨a', b', hne'⟩ : ∃ a' b' : R, u * dd * (a' * c * b') ≠ 0 := by
      by_contra hall
      exact hne (hfaith _ (by rw [mul_assoc, hcomm dd, ← mul_assoc, hu.eq])
        fun a' b' => not_not.mp fun h => hall ⟨a', b', h⟩)
    set t := dd * (u * a') * c with htdef
    have ht0 : t ≠ 0 := by
      intro h0
      refine hne' ?_
      calc u * dd * (a' * c * b') = dd * (u * a') * c * b' := by
            rw [← hcomm dd]; noncomm_ring
        _ = 0 := by rw [← htdef, h0, zero_mul]
    obtain ⟨s, hs⟩ : ∃ s : R, t * s * t ≠ 0 := by
      by_contra hall
      exact ht0 (hsemi t fun s => not_not.mp fun h => hall ⟨s, h⟩)
    have hr : c * s * dd ≠ 0 := by
      intro h0
      refine hs ?_
      calc t * s * t = dd * (u * a') * (c * s * dd) * (u * a') * c := by
            rw [htdef]; noncomm_ring
        _ = 0 := by rw [h0]; simp
    obtain ⟨H, hH, hH0, hH1, hH2⟩ := exists_good_of_mul_ne hreg hdisj hc
      (DartLean.BezoutKasch.span_le_span_of_mul_eq hce) (DartLean.BezoutKasch.span_le_span_of_mul_eq hddk) hr
    exact hH0 (eq_bot_of_maximal_good hdisj hGmax hH hH1 hKG hH2 hLG)
  -- embeddings of the closures
  have E₁₂ : Embeds e₁' e₂' :=
    Embeds.trans' (Embeds.trans' (Embeds.of_mul_eq he₁'i he₁
      (by rw [he₁'def, mul_assoc e e₁ e₁, he₁.eq]))
      ⟨a, b, hea, hae₂, he₂b, hbe₁, hab⟩)
      (Embeds.of_mul_eq he₂ he₂'i (by rw [he₂'def, ← mul_assoc, he₂k, he₂.eq]))
  have E₂₁ : Embeds e₂' e₁' :=
    Embeds.trans' (Embeds.trans' (Embeds.of_mul_eq he₂'i he₂
      (by rw [he₂'def, mul_assoc k e₂ e₂, he₂.eq]))
      ⟨b, a, he₂b, hbe₁, hea, hae₂, hba⟩)
      (Embeds.of_mul_eq he₁ he₁'i (by rw [he₁'def, ← mul_assoc, he₁e, he₁.eq]))
  have hu' : IsIdempotentElem (1 - u) := hu.one_sub
  have huc1 : (1 - u) ∈ Set.center R := one_sub_mem_center huc
  have h1 : (1 - u) * e = (1 - u) * e₁' := by
    have : (1 - u) * c = 0 := by rw [sub_mul, one_mul, huc', sub_self]
    rw [hcdef, mul_sub, sub_eq_zero] at this
    exact this
  have h2 : u * k = u * e₂' := by
    rw [hdddef, mul_sub, sub_eq_zero] at hud
    exact hud
  refine ⟨u, hu, huc, ?_, ?_⟩
  · rw [h1]
    exact Embeds.trans' (Embeds.mul_central E₁₂ huc1 hu')
      (Embeds.mul_central (Embeds.of_mul_eq he₂'i hk he₂'k) huc1 hu')
  · rw [h2]
    exact Embeds.trans' (Embeds.mul_central E₂₁ huc hu)
      (Embeds.mul_central (Embeds.of_mul_eq he₁'i he he₁'e) huc hu)

/-! ### Goodearl 10.16 (a) ⟹ (b), relative to a central idempotent -/

theorem sSupIndep_insert_of_disjoint {α : Type*} [CompleteLattice α] [IsModularLattice α]
    {s : Set α} {a : α} (hs : sSupIndep s) (ha : Disjoint a (sSup s)) :
    sSupIndep (insert a s) := by
  intro b hb
  by_cases hba : b = a
  · subst hba
    refine ha.mono_right (sSup_le_sSup fun x hx => ?_)
    rcases hx.1 with rfl | hx'
    · exact absurd rfl hx.2
    · exact hx'
  · have hbs : b ∈ s := (Set.mem_insert_iff.mp hb).resolve_left hba
    have hle : sSup (insert a s \ {b}) ≤ sSup (s \ {b}) ⊔ a := by
      refine sSup_le fun x hx => ?_
      rcases hx.1 with rfl | hx'
      · exact le_sup_right
      · exact (le_sSup (show x ∈ s \ {b} from ⟨hx', hx.2⟩)).trans le_sup_left
    refine Disjoint.mono_right hle ((hs hbs).disjoint_sup_right_of_disjoint_sup_left ?_)
    exact ha.symm.mono_left (sup_le (le_sSup hbs) (sSup_le_sSup Set.sdiff_subset))

theorem central_mul_mul {h a b : R} (hc : h ∈ Set.center R) (hh : IsIdempotentElem h) :
    h * a * (h * b) = h * (a * b) := by
  rw [show h * a * (h * b) = h * (a * h) * b by noncomm_ring,
    (Semigroup.mem_center_iff.mp hc a), show h * (h * a) * b = (h * h) * (a * b) by noncomm_ring,
    hh.eq]

theorem isIdempotentElem_central_mul {h a : R} (hc : h ∈ Set.center R) (hh : IsIdempotentElem h)
    (ha : IsIdempotentElem a) : IsIdempotentElem (h * a) := by
  change h * a * (h * a) = h * a
  rw [central_mul_mul hc hh, ha.eq]

/-- Cutting an essential extension down by a central idempotent keeps it essential. -/
theorem isEssentialIn_mul_central {ι : Type*} {g : ι → R} {q h : R} (hq : IsIdempotentElem q)
    (hh : IsIdempotentElem h) (hc : h ∈ Set.center R)
    (hess : IsEssentialIn (⨆ i, (Ideal.span {g i} : Ideal R)) (Ideal.span {q})) :
    IsEssentialIn (⨆ i, (Ideal.span {h * g i} : Ideal R)) (Ideal.span {h * q}) := by
  have hcomm : ∀ t : R, t * h = h * t := fun t => Semigroup.mem_center_iff.mp hc t
  have hgq : ∀ i, g i * q = g i := fun i =>
    mul_eq_of_isEssentialIn_le hq hess (Ideal.mem_iSup_of_mem i (Ideal.mem_span_singleton_self _))
  have hp : IsIdempotentElem (h * q) := isIdempotentElem_central_mul hc hh hq
  refine ⟨iSup_span_le_span hp fun i => by rw [central_mul_mul hc hh, hgq i], fun K hK hK0 => ?_⟩
  have hKq : K ≤ Ideal.span {q} := fun x hx => by
    have hx' : x * (h * q) = x := (TauCeti.mem_span_singleton_iff_mul_eq_self hp).mp (hK hx)
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hq, ← hx', mul_assoc, mul_assoc, hq.eq]
  obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (hess.2 K hKq hK0)
  have hxh : x * h = x := by
    have hx' : x * (h * q) = x := (TauCeti.mem_span_singleton_iff_mul_eq_self hp).mp (hK hx2)
    calc x * h = x * (h * q) * h := by rw [hx']
      _ = x * (h * q) := by rw [mul_assoc x, mul_assoc h, hcomm q, ← mul_assoc h h, hh.eq]
      _ = x := hx'
  have hmap : (⨆ i, (Ideal.span {g i} : Ideal R)) ≤
      Submodule.comap (LinearMap.toSpanSingleton R R h) (⨆ i, (Ideal.span {h * g i} : Ideal R)) :=
    iSup_le fun i => (Submodule.span_singleton_le_iff_mem _ _).mpr (by
      rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul, hcomm]
      exact Ideal.mem_iSup_of_mem i (Ideal.mem_span_singleton_self _))
  have hxm : x ∈ ⨆ i, (Ideal.span {h * g i} : Ideal R) := by
    have := hmap hx1
    rwa [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul, hxh] at this
  exact (Submodule.ne_bot_iff _).mpr ⟨x, ⟨hxm, hx2⟩, hx0⟩

/-- **Goodearl `VNRR` 10.16 (a) ⟹ (b), relative form.**  Let `R` be regular and left
self-injective, `d` a central idempotent, and `x, y ∈ d R d` with `x y = d ≠ y x`.  Then some
nonzero central idempotent `c ≤ d` is properly infinite.

Otherwise: take a nonzero properly infinite `f ≤ d` (5.7), a maximal independent family of
copies `R gᵢ ≅ R f` inside `R d`, its closure `R q` and the complement `k = d - q`.  Maximality
forbids `R f ≲ R k`; comparability (9.14) gives a central `u` with `R (1-u) f ≲ R (1-u) k` and
`R u k ≲ R u f`, so `h = u d ≠ 0`; but then `R h q` absorbs `R h k` and is properly infinite
(each `R h gᵢ` is), so `h` is properly infinite. -/
theorem exists_central_pInf (hbaer : Module.Baer R R) (hreg : IsVonNeumannRegular R)
    (hcs : IsCSRing R) (hns : IsLeftNonsingular R) {d x y : R} (hd : IsIdempotentElem d)
    (hdc : d ∈ Set.center R) (hx1 : d * x = x) (hx2 : x * d = x) (hy1 : d * y = y)
    (hy2 : y * d = y) (hxy : x * y = d) (hyx : y * x ≠ d) :
    ∃ c : R, IsIdempotentElem c ∧ c ∈ Set.center R ∧ c ≠ 0 ∧ c * d = c ∧ PInf c := by
  classical
  by_contra H
  have H' : ∀ c : R, IsIdempotentElem c → c ∈ Set.center R → c * d = c → PInf c → c = 0 :=
    fun c hc hcc hcd hcP => not_not.mp fun h0 => H ⟨c, hc, hcc, h0, hcd, hcP⟩
  have hdcomm : ∀ t : R, t * d = d * t := fun t => Semigroup.mem_center_iff.mp hdc t
  obtain ⟨f, hf, hf0, hfd, hfP⟩ := exists_pInf_of_not_df hbaer hreg hcs hns hd hx1 hx2 hy1 hy2
    hxy hyx
  -- a maximal independent family of copies of `R f` inside `R d`
  set Cand : Ideal R → Prop := fun L =>
    ∃ g : R, IsIdempotentElem g ∧ g * d = g ∧ DartLean.SerialPInj.Iso g f ∧ L = Ideal.span {g} with hCand
  set S : Set (Set (Ideal R)) := {𝓛 | (∀ L ∈ 𝓛, Cand L) ∧ sSupIndep 𝓛} with hS
  have hfS : ({Ideal.span {f}} : Set (Ideal R)) ∈ S := by
    refine ⟨fun L hL => ⟨f, hf, hfd, ⟨f, f, hf.eq, hf.eq, hf.eq, hf.eq, hf.eq, hf.eq⟩, hL⟩,
      sSupIndep_singleton _⟩
  obtain ⟨𝓛, h𝓛f, h𝓛max⟩ := zorn_subset_nonempty S (fun c hcS hch _ =>
    ⟨⋃₀ c, ⟨fun L hL => by
      obtain ⟨M, hM, hLM⟩ := hL
      exact (hcS hM).1 L hLM, iSupIndep_sUnion_of_directed hch.directedOn
        fun a ha => (hcS ha).2⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩) _ hfS
  have h𝓛 : 𝓛 ∈ S := h𝓛max.prop
  set N : Ideal R := sSup 𝓛 with hN
  obtain ⟨q, hq, hessq⟩ := exists_idem_isEssentialIn hcs N
  have hNd : N ≤ Ideal.span {d} := sSup_le fun L hL => by
    obtain ⟨g, -, hgd, -, rfl⟩ := h𝓛.1 L hL
    exact DartLean.BezoutKasch.span_le_span_of_mul_eq hgd
  have hqd : q * d = q := (TauCeti.mem_span_singleton_iff_mul_eq_self hd).mp
    (le_span_of_isEssentialIn hns hessq hd hNd (Ideal.mem_span_singleton_self q))
  have hdq : d * q = q := by rw [← hdcomm, hqd]
  set k : R := d - q with hkdef
  have hk : IsIdempotentElem k := by
    change (d - q) * (d - q) = d - q
    rw [sub_mul, mul_sub, mul_sub, hd.eq, hdq, hqd, hq.eq]; abel
  have hqk : q * k = 0 := by rw [hkdef, mul_sub, hqd, hq.eq, sub_self]
  have hkq : k * q = 0 := by rw [hkdef, sub_mul, hdq, hq.eq, sub_self]
  have hkd : k * d = k := by rw [hkdef, sub_mul, hd.eq, hqd]
  have hdk : d * k = k := by rw [← hdcomm, hkd]
  have hfN : f ∈ N := le_sSup (h𝓛f rfl) (Ideal.mem_span_singleton_self f)
  have hfq : f * q = f := mul_eq_of_isEssentialIn_le hq hessq hfN
  have hdisjqk : Disjoint (Ideal.span {k} : Ideal R) (Ideal.span {q}) :=
    disjoint_span_of_mul_eq_zero hk hq hqk
  have hNq : N ≤ Ideal.span {q} := hessq.le
  -- maximality: `R f` does not embed in the complement
  have hnot : ¬ Embeds f k := by
    intro hE
    obtain ⟨g, hg, hgk, hiso⟩ := Embeds.exists_isoE hE
    have hgd : g * d = g := by rw [← hgk, mul_assoc, hkd]
    have hgS : insert (Ideal.span {g}) 𝓛 ∈ S := by
      refine ⟨fun L hL => ?_, sSupIndep_insert_of_disjoint h𝓛.2 ?_⟩
      · rcases hL with rfl | hL
        · exact ⟨g, hg, hgd, hiso.symm, rfl⟩
        · exact h𝓛.1 L hL
      · exact (hdisjqk.mono_left (DartLean.BezoutKasch.span_le_span_of_mul_eq hgk)).mono_right hNq
    have hgmem : Ideal.span {g} ∈ 𝓛 := h𝓛max.2 hgS (Set.subset_insert _ _) (Set.mem_insert _ _)
    have hgq : g * q = g := mul_eq_of_isEssentialIn_le hq hessq
      (le_sSup hgmem (Ideal.mem_span_singleton_self g))
    have hg0 : g = 0 := by rw [← hgq, ← hgk, mul_assoc, hkq, mul_zero]
    obtain ⟨α, β, -, hαg, -, -, hαβ, -⟩ := hiso
    exact hf0 (by rw [← hαβ, ← hαg, hg0]; simp)
  -- comparability between `R f` and `R k`
  obtain ⟨u, hu, huc, hE₁, hE₂⟩ := exists_central_comparison hreg hcs hns hf hk
    (hdisjqk.symm.mono_left (DartLean.BezoutKasch.span_le_span_of_mul_eq hfq))
  have hdf' : d * f = f := by rw [← hdcomm, hfd]
  by_cases hud : u * d = 0
  · refine hnot ?_
    have h1 : (1 - u) * f = f := by rw [sub_mul, one_mul, ← hdf', ← mul_assoc, hud, zero_mul,
      sub_zero]
    have h2 : (1 - u) * k = k := by rw [sub_mul, one_mul, ← hdk, ← mul_assoc, hud, zero_mul,
      sub_zero]
    rwa [h1, h2] at hE₁
  -- `h = u d` is nonzero, central, and properly infinite
  set h : R := u * d with hhdef
  have hhc : h ∈ Set.center R := Set.mul_mem_center huc hdc
  have hhi : IsIdempotentElem h := isIdempotentElem_central_mul huc hu hd
  have hhd : h * d = h := by rw [hhdef, mul_assoc, hd.eq]
  refine hud (H' h hhi hhc hhd ?_)
  -- the family `w L = h g_L`
  choose g hg using h𝓛.1
  set ι := ↥𝓛
  have hgind : iSupIndep fun L : ι => (Ideal.span {g L.val L.property} : Ideal R) := by
    have := (sSupIndep_iff 𝓛).mp h𝓛.2
    convert this using 1
    funext L
    exact (hg L.val L.property).2.2.2.symm
  have hNeq : N = ⨆ L : ι, (Ideal.span {g L.val L.property} : Ideal R) := by
    rw [hN, sSup_eq_iSup']
    exact iSup_congr fun L => (hg L.val L.property).2.2.2
  set w : ι → R := fun L => h * g L.val L.property with hwdef
  have hwind : iSupIndep fun L : ι => (Ideal.span {w L} : Ideal R) :=
    hgind.mono fun L => (Submodule.span_singleton_le_iff_mem _ _).mpr
      ((TauCeti.mem_span_singleton_iff_mul_eq_self (hg L.val L.property).1).mpr (by rw [hwdef, mul_assoc, (hg L.val L.property).1.eq]))
  have hwP : ∀ L : ι, PInf (w L) := fun L =>
    PInf.mul_central (PInf.of_isoE hfP (hg L.val L.property).2.2.1) hhc hhi
  choose u' v' hu' hv' huv' hvu' hu'w hwu' hv'w hwv' hEu hEv using fun L => (hwP L).exists_halves
  set p : R := h * q with hpdef
  have hp : IsIdempotentElem p := isIdempotentElem_central_mul hhc hhi hq
  have hessp : IsEssentialIn (⨆ L : ι, (Ideal.span {w L} : Ideal R)) (Ideal.span {p}) :=
    isEssentialIn_mul_central hq hhi hhc (hNeq ▸ hessq)
  have hwp : ∀ L, w L * p = w L := fun L =>
    mul_eq_of_isEssentialIn_le hp hessp (Ideal.mem_iSup_of_mem L (Ideal.mem_span_singleton_self _))
  have hmono : ∀ {a : ι → R}, (∀ L, a L * w L = a L) →
      iSupIndep fun L : ι => (Ideal.span {a L} : Ideal R) := fun {a} ha =>
    hwind.mono fun L => (Submodule.span_singleton_le_iff_mem _ _).mpr
      (Ideal.mem_span_singleton'.mpr ⟨a L, ha L⟩)
  obtain ⟨m, hm⟩ := exists_mul_eq_of_iSupIndep hbaer _ hwind u'
  have hdisj : Disjoint (⨆ L : ι, (Ideal.span {u' L} : Ideal R))
      (⨆ L : ι, (Ideal.span {v' L} : Ideal R)) := by
    refine disjoint_iSup_span (m := m) (fun L => ?_) (fun L => ?_)
    · rw [hm L _ (Ideal.mem_span_singleton'.mpr ⟨u' L, hu'w L⟩), (hu' L).eq]
    · rw [hm L _ (Ideal.mem_span_singleton'.mpr ⟨v' L, hv'w L⟩), hvu' L]
  have hpP : PInf p := pInf_of_family hbaer hreg hcs hns hwind (hmono hu'w) (hmono hv'w) hdisj
    hEu hEv hp hessp (fun L => by rw [← hu'w L, mul_assoc, hwp L])
    (fun L => by rw [← hv'w L, mul_assoc, hwp L])
  obtain ⟨P₁, P₂, hP₁, hP₂, h12, h21, hP₁p, -, hP₂p, -, hEP₁, hEP₂⟩ := hpP.exists_halves
  -- assemble `R h ≲ R P₁` and `R h ≲ R P₂`
  have hhk : Embeds (h * k) p := by
    have e1 : Embeds (h * k) (h * f) := by
      rwa [show u * k = h * k by rw [hhdef, mul_assoc, hdk],
        show u * f = h * f by rw [hhdef, mul_assoc, hdf']] at hE₂
    refine Embeds.trans' e1 (Embeds.of_mul_eq (isIdempotentElem_central_mul hhc hhi hf) hp ?_)
    rw [hpdef, central_mul_mul hhc hhi, hfq]
  have hsum : Embeds (p + h * k) (P₁ + P₂) := by
    refine Embeds.add hEP₁ (Embeds.trans' hhk hEP₂) ?_ ?_ h12 h21
    · rw [hpdef, central_mul_mul hhc hhi, hqk, mul_zero]
    · rw [hpdef, central_mul_mul hhc hhi, hkq, mul_zero]
  have hph : p + h * k = h := by
    rw [hpdef, ← mul_add, hkdef, add_sub_cancel, hhd]
  have hP12 : IsIdempotentElem (P₁ + P₂) := by
    change (P₁ + P₂) * (P₁ + P₂) = P₁ + P₂
    rw [add_mul, mul_add, mul_add, hP₁.eq, hP₂.eq, h12, h21]; abel
  have hEhp : Embeds h p := by
    rw [← hph]
    exact Embeds.trans' hsum (Embeds.of_mul_eq hP12 hp (by rw [add_mul, hP₁p, hP₂p]))
  have hph' : p * h = p := by rw [hpdef, ← (Semigroup.mem_center_iff.mp hhc q), mul_assoc,
    hhi.eq]
  exact PInf.of_embeds h12 h21 (by rw [← hP₁p, mul_assoc, hph'])
    (by rw [← hP₂p, mul_assoc, hph']) (Embeds.trans' hEhp hEP₁) (Embeds.trans' hEhp hEP₂)

/-! ### Goodearl 10.21: gluing over a maximal family of central idempotents -/

theorem glue_mul {c z T S t s : R} (hcz : c * z = c) (hz : IsIdempotentElem z)
    (hcT : c * T = t) (hcS : c * S = s) (htc : t * c = t) :
    c * (z * T * z * (z * S * z)) = t * s * z := by
  calc c * (z * T * z * (z * S * z)) = (c * z) * T * (z * z) * S * z := by noncomm_ring
    _ = t * z * S * z := by rw [hcz, hz.eq, hcT]
    _ = t * c * z * S * z := by rw [htc]
    _ = t * (c * S) * z := by rw [mul_assoc t c z, hcz]; noncomm_ring
    _ = t * s * z := by rw [hcS]

/-- **A regular left self-injective ring all of whose nonzero central corners are directly
infinite has a Cuntz pair** (Goodearl `VNRR` 10.21 + 10.16, elementwise).  A maximal orthogonal
family of nonzero properly infinite central idempotents glues (Baer interpolation) to a properly
infinite central idempotent `z`; its complement is `0` by `exists_central_pInf`. -/
theorem pInf_one (hbaer : Module.Baer R R) (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R)
    (hdf : ∀ d : R, IsIdempotentElem d → d ∈ Set.center R → d ≠ 0 →
      ∃ x y : R, d * x = x ∧ x * d = x ∧ d * y = y ∧ y * d = y ∧ x * y = d ∧ y * x ≠ d) :
    PInf (1 : R) := by
  classical
  have hsemi := isSemiprime_of_isVonNeumannRegular hreg
  set S : Set (Set R) := {Z | (∀ c ∈ Z, IsIdempotentElem c ∧ c ∈ Set.center R ∧ c ≠ 0 ∧ PInf c) ∧
    ∀ c ∈ Z, ∀ c' ∈ Z, c ≠ c' → c * c' = 0} with hS
  have h0S : (∅ : Set R) ∈ S := ⟨by simp, by simp⟩
  obtain ⟨Z, -, hZmax⟩ := zorn_subset_nonempty S (fun ch hchS hch _ => ⟨⋃₀ ch, ⟨fun c hc => by
      obtain ⟨M, hM, hcM⟩ := hc
      exact (hchS hM).1 c hcM, fun c hc c' hc' hne => by
      obtain ⟨M, hM, hcM⟩ := hc
      obtain ⟨M', hM', hcM'⟩ := hc'
      rcases hch.total hM hM' with hle | hle
      · exact (hchS hM').2 c (hle hcM) c' hcM' hne
      · exact (hchS hM).2 c hcM c' (hle hcM') hne⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩)
    ∅ h0S
  have hZ : Z ∈ S := hZmax.prop
  obtain ⟨e, he, hec, hiff⟩ := exists_central_isIdempotentElem_leftAnnihilator hsemi hns hcs
    (X := Z) (fun r hr s' => by
      rw [mem_leftAnnihilator] at hr ⊢
      intro c hc
      rw [mul_assoc, (Semigroup.mem_center_iff.mp (hZ.1 c hc).2.1 s'), ← mul_assoc, hr c hc,
        zero_mul])
  have hecZ : ∀ c ∈ Z, e * c = 0 := mem_leftAnnihilator.mp ((hiff e).mpr he.eq)
  have hecomm : ∀ t : R, t * e = e * t := fun t => Semigroup.mem_center_iff.mp hec t
  set z : R := 1 - e with hzdef
  have hz : IsIdempotentElem z := he.one_sub
  have hkill : ∀ X : R, (∀ c ∈ Z, c * X = 0) → X * z = X → X = 0 := by
    intro X hX hXz
    have hmem : X ∈ leftAnnihilator Z := mem_leftAnnihilator.mpr fun c hc => by
      rw [Semigroup.mem_center_iff.mp (hZ.1 c hc).2.1 X]; exact hX c hc
    have hXe : X * e = X := (hiff X).mp hmem
    rw [← hXz, hzdef, mul_sub, mul_one, hXe, sub_self]
  -- gluing the local Cuntz pairs
  set ι := ↥Z
  choose s₁ s₂ t₁ t₂ hst using fun c : ι => (hZ.1 c.val c.property).2.2.2
  have hind : iSupIndep fun c : ι => (Ideal.span {c.val} : Ideal R) :=
    iSupIndep_span_of_orthogonal (fun c => (hZ.1 _ c.property).1)
      (fun c c' hne => hZ.2 _ c.property _ c'.property fun h => hne (Subtype.ext h))
  have hglob : ∀ a : ι → R, (∀ c : ι, c.val * a c = a c) → ∃ A : R, ∀ c : ι, c.val * A = a c :=
    fun a ha => by
      obtain ⟨A, hA⟩ := exists_mul_eq_of_iSupIndep hbaer _ hind a
      exact ⟨A, fun c => by rw [hA c _ (Ideal.mem_span_singleton_self _), ha c]⟩
  obtain ⟨S₁, hS₁⟩ := hglob s₁ fun c => (hst c).1
  obtain ⟨S₂, hS₂⟩ := hglob s₂ fun c => (hst c).2.2.1
  obtain ⟨T₁, hT₁⟩ := hglob t₁ fun c => (hst c).2.2.2.2.1
  obtain ⟨T₂, hT₂⟩ := hglob t₂ fun c => (hst c).2.2.2.2.2.2.1
  have hcz : ∀ c : ι, c.val * z = c.val := fun c => by
    rw [hzdef, mul_sub, mul_one, hecomm, hecZ _ c.property, sub_zero]
  have hX : ∀ (T S : R), (z * T * z * (z * S * z)) * z = z * T * z * (z * S * z) := fun T S => by
    calc (z * T * z * (z * S * z)) * z = z * T * z * (z * S * (z * z)) := by noncomm_ring
      _ = _ := by rw [hz.eq]
  have hrel1 : ∀ (T S : R) (t s : ι → R), (∀ c : ι, c.val * T = t c) →
      (∀ c : ι, c.val * S = s c) → (∀ c : ι, t c * c.val = t c) →
      (∀ c : ι, t c * s c = c.val) → z * T * z * (z * S * z) = z := by
    intro T S t s hT hS ht hts
    rw [← sub_eq_zero]
    refine hkill _ (fun c hc => ?_) (by rw [sub_mul, hX, hz.eq])
    rw [mul_sub, glue_mul (hcz ⟨c, hc⟩) hz (hT ⟨c, hc⟩) (hS ⟨c, hc⟩) (ht ⟨c, hc⟩),
      hts ⟨c, hc⟩, hcz ⟨c, hc⟩, sub_self]
  have hrel0 : ∀ (T S : R) (t s : ι → R), (∀ c : ι, c.val * T = t c) →
      (∀ c : ι, c.val * S = s c) → (∀ c : ι, t c * c.val = t c) →
      (∀ c : ι, t c * s c = 0) → z * T * z * (z * S * z) = 0 := by
    intro T S t s hT hS ht hts
    refine hkill _ (fun c hc => ?_) (hX T S)
    rw [glue_mul (hcz ⟨c, hc⟩) hz (hT ⟨c, hc⟩) (hS ⟨c, hc⟩) (ht ⟨c, hc⟩), hts ⟨c, hc⟩,
      zero_mul]
  have hL : ∀ A : R, z * (z * A * z) = z * A * z := fun A => by
    rw [← mul_assoc, ← mul_assoc, hz.eq]
  have hR : ∀ A : R, z * A * z * z = z * A * z := fun A => by rw [mul_assoc, hz.eq]
  have ht₁ : ∀ c : ι, t₁ c * c.val = t₁ c := fun c => (hst c).2.2.2.2.2.1
  have ht₂ : ∀ c : ι, t₂ c * c.val = t₂ c := fun c => (hst c).2.2.2.2.2.2.2.1
  have hPz : PInf z := ⟨z * S₁ * z, z * S₂ * z, z * T₁ * z, z * T₂ * z, hL _, hR _, hL _, hR _,
    hL _, hR _, hL _, hR _,
    hrel1 T₁ S₁ t₁ s₁ hT₁ hS₁ ht₁ fun c => (hst c).2.2.2.2.2.2.2.2.1,
    hrel0 T₁ S₂ t₁ s₂ hT₁ hS₂ ht₁ fun c => (hst c).2.2.2.2.2.2.2.2.2.1,
    hrel0 T₂ S₁ t₂ s₁ hT₂ hS₁ ht₂ fun c => (hst c).2.2.2.2.2.2.2.2.2.2.1,
    hrel1 T₂ S₂ t₂ s₂ hT₂ hS₂ ht₂ fun c => (hst c).2.2.2.2.2.2.2.2.2.2.2⟩
  -- the complement `e` of the glued idempotent is `0`
  by_cases he0 : e = 0
  · rwa [hzdef, he0, sub_zero] at hPz
  exfalso
  obtain ⟨x, y, hx1, hx2, hy1, hy2, hxy, hyx⟩ := hdf e he hec he0
  obtain ⟨c, hc, hcc, hc0, hce, hcP⟩ :=
    exists_central_pInf hbaer hreg hcs hns he hec hx1 hx2 hy1 hy2 hxy hyx
  have hcomm_c : ∀ t : R, t * c = c * t := fun t => Semigroup.mem_center_iff.mp hcc t
  have hins : insert c Z ∈ S := by
    refine ⟨fun c' hc' => ?_, fun a ha b hb hab => ?_⟩
    · rcases hc' with rfl | hc'
      · exact ⟨hc, hcc, hc0, hcP⟩
      · exact hZ.1 c' hc'
    · rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · rw [ha, ← hce, mul_assoc, hecZ b hb, mul_zero]
      · rw [hb, hcomm_c a, ← hce, mul_assoc, hecZ a ha, mul_zero]
      · exact hZ.2 a ha b hb hab
  have hcZ : c ∈ Z := hZmax.2 hins (Set.subset_insert _ _) (Set.mem_insert _ _)
  exact hc0 (by rw [← hce, hecomm, hecZ c hcZ])

/-! ### The continuous case -/

/-- **Over a regular left CS ring without IBN, every nonzero central corner is directly
infinite**: a directly finite corner `dRd` would be unit-regular
(`isUnitRegular_of_isVonNeumannRegular_of_isCSRing`, Goodearl 13.23 generalized), hence of stable
range one, hence (being nontrivial) IBN; and IBN pulls back along `R → dR`, `x ↦ d x`. -/
theorem exists_not_df_corner (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hibn : ¬ InvariantBasisNumber R) {d : R} (hd : IsIdempotentElem d)
    (hdc : d ∈ Set.center R) (hd0 : d ≠ 0) :
    ∃ x y : R, d * x = x ∧ x * d = x ∧ d * y = y ∧ y * d = y ∧ x * y = d ∧ y * x ≠ d := by
  by_contra hall
  have hcomm : ∀ t : R, d * t = t * d := fun t => (Semigroup.mem_center_iff.mp hdc t).symm
  have hmem : ∀ t : R, d * t ∈ Subsemigroup.corner d := fun t =>
    (Subsemigroup.mem_corner_iff hd).mpr ⟨by rw [← mul_assoc, hd.eq], by
      rw [mul_assoc, ← hcomm t, ← mul_assoc, hd.eq]⟩
  let cp : R →+* hd.Corner :=
    { toFun := fun t => ⟨d * t, hmem t⟩
      map_one' := Subtype.ext (mul_one d)
      map_mul' := fun a b => Subtype.ext (show d * (a * b) = d * a * (d * b) by
        rw [show d * a * (d * b) = d * (a * d) * b by noncomm_ring, ← hcomm a,
          show d * (d * a) * b = (d * d) * (a * b) by noncomm_ring, hd.eq])
      map_zero' := Subtype.ext (mul_zero d)
      map_add' := fun a b => Subtype.ext (mul_add d a b) }
  have : Nontrivial hd.Corner := ⟨⟨0, 1, fun h => hd0 (congrArg Subtype.val h).symm⟩⟩
  have hdfC : IsDedekindFiniteMonoid hd.Corner := ⟨fun {a b} hab => by
    have hab' : a.val * b.val = d := congrArg Subtype.val hab
    refine Subtype.ext (not_not.mp fun hne => hall ⟨a.val, b.val, Corner.mul_val hd a,
      Corner.val_mul hd a, Corner.mul_val hd b, Corner.val_mul hd b, hab', hne⟩)⟩
  have hur := isUnitRegular_of_isVonNeumannRegular_of_isCSRing (Corner.isVonNeumannRegular hd hreg)
    (Corner.isCSRing_of_central hd hcomm hcs) hdfC
  have : IsStablyFiniteRing hd.Corner :=
    Vaserstein.isStablyFiniteRing_of_isStableRange1 (isStableRange1_of_isUnitRegular hur)
  exact hibn (invariantBasisNumber_of_ringHom cp)

/-- **A von Neumann regular left CS ring without IBN has a Cuntz pair** (`R ⊕ R ≲ R`).

Goodearl `VNRR` 13.17 + 10.21 + 10.16, elementwise.  No nonzero central corner is directly
finite (`exists_not_df_corner`); in particular there is no nonzero abelian central idempotent (an
abelian corner is directly finite), so `R` is left self-injective
(`injective_of_isCSRing_of_no_abelian_central`, Goodearl 13.18), and `pInf_one` applies. -/
theorem exists_cuntz_of_isCSRing (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hibn : ¬ InvariantBasisNumber R) :
    ∃ s₁ s₂ t₁ t₂ : R, t₁ * s₁ = 1 ∧ t₁ * s₂ = 0 ∧ t₂ * s₁ = 0 ∧ t₂ * s₂ = 1 := by
  have hns := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  have hsemi := isSemiprime_of_isVonNeumannRegular hreg
  have hdf : ∀ d : R, IsIdempotentElem d → d ∈ Set.center R → d ≠ 0 →
      ∃ x y : R, d * x = x ∧ x * d = x ∧ d * y = y ∧ y * d = y ∧ x * y = d ∧ y * x ≠ d :=
    fun d hd hdc hd0 => exists_not_df_corner hreg hcs hibn hd hdc hd0
  have hno : ∀ v : R, IsIdempotentElem v → v ∈ Set.center R → IsAbelianAt v → v = 0 := by
    intro v hv hvc hab
    by_contra hv0
    obtain ⟨x, y, hx1, hx2, hy1, hy2, hxy, hyx⟩ := hdf v hv hvc hv0
    have he : IsIdempotentElem (y * x) := by
      change y * x * (y * x) = y * x
      rw [show y * x * (y * x) = y * (x * y) * x by noncomm_ring, hxy, hy2]
    have hcen := hab (y * x) he (by rw [mul_assoc, hx2])
    have hx : x = y * x * x := by
      calc x = x * y * x := by rw [hxy, hx1]
        _ = x * (y * x) := mul_assoc ..
        _ = y * x * x := Semigroup.mem_center_iff.mp hcen x
    refine hyx ?_
    calc y * x = y * x * (x * y) := by rw [hxy, mul_assoc, hx2]
      _ = y * x * x * y := by noncomm_ring
      _ = v := by rw [← hx, hxy]
  have hinj := injective_of_isCSRing_of_no_abelian_central hreg hcs hns hsemi hno
  obtain ⟨s₁, s₂, t₁, t₂, -, -, -, -, -, -, -, -, h11, h12, h21, h22⟩ :=
    pInf_one (Module.Baer.of_injective hinj) hreg hcs hns hdf
  exact ⟨s₁, s₂, t₁, t₂, h11, h12, h21, h22⟩

end CuntzRegular

end DartLean
