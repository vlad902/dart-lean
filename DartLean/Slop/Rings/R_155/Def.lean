module

public import DartLean.Ring
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Socle.Socle
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Order.Filter.Germ.Basic

@[expose] public section

namespace DartLean

open Filter Topology
open scoped ContDiff

/-! # DART `RING_000155`: `C^∞_0(ℝ)`, the germs at `0` of smooth functions `ℝ → ℝ`

DART's description: *"The ring of germs of smooth functions (`C^∞` functions) `ℝ → ℝ` at the
point `0`."*  `is_commutative: true`, `krull_dim: null`, notes: *"Maximal ideal is idempotent"*.

The carrier is the germs at `0` of functions that are `C^∞` **on a neighbourhood of `0`**:
`SmoothNear0 f := ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f x`.  Mathlib's pointwise `ContDiffAt ℝ ∞ f 0`
alone would be too weak: it only asks for `C^m` on a neighbourhood depending on `m`, so e.g.
`f = ∑ₖ cₖ gₖ` with `gₖ` supported near `1/k`, exactly `C^k` at `1/k`, and `cₖ` small enough that
the tail is `C^m`-small near `0` for every `m`, is `ContDiffAt ℝ ∞ · 0` but is not `C^∞` on any
neighbourhood of `0` — its germ is not the germ of a smooth function.

Formalized by assembling two existing Mathlib pieces:

* `smoothNear0 : Subring (ℝ → ℝ)` — the functions satisfying `SmoothNear0`;
* `Filter.Germ (𝓝 (0 : ℝ)) ℝ` — the germ ring at `0`, already a `CommRing`, with the quotient map
  `Filter.Germ.coeRingHom : (ℝ → ℝ) →+* Germ (𝓝 0) ℝ`.

`R_155` is the image subring `germSmooth = smoothNear0.map (Germ.coeRingHom _)`.  (Taking the
*image* rather than a `LiftPred` carrier is what makes the `Subring` obligations free; the two
agree, since `SmoothNear0` is invariant under `=ᶠ[𝓝 0]` (`SmoothNear0.congr`) — recorded as
`mem_germSmooth_iff_liftPred`.)

### DART's recorded data

* Nilpotents `{0}` (`SUBSET_000003`) — derived by the closure from `R_155_isReduced`: a germ
  whose `n`-th power vanishes near `0` vanishes near `0`, because `ℝ` is reduced.
* Idempotents `{0,1}` (`SUBSET_000004`) — derived by the closure.  An idempotent germ takes
  only the values `0` and `1` near `0`; being continuous at `0` it must agree with its value at
  `0` on a whole neighbourhood.
* Left/right singular ideal `{0}` (`SUBSET_000006` / `SUBSET_000005`) —
  derived by the closure from reducedness.
* Left/right socle `{0}` (`SUBSET_000008` / `SUBSET_000007`) — derived by the closure; the property behind it is proved via
  `germSmooth_not_isSimpleModule`: there is no minimal ideal at all.  The germ `germX` of the
  identity function is a nonunit nonzerodivisor (`germX_mul_eq_zero`), so for an atom `I ∋ a ≠ 0`
  we get `I = span {germX · a} ∋ a`, i.e. `(1 - g·germX)·a = 0` with `1 - g·germX` a unit
  (`isUnit_gmk_of_ne_zero`), forcing `a = 0`.
-/

/-! ### Functions smooth near `0` -/

/-- `f` is `C^∞` on a neighbourhood of `0`. -/
def SmoothNear0 (f : ℝ → ℝ) : Prop := ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ f x

namespace SmoothNear0

variable {f g : ℝ → ℝ}

theorem contDiffAt (hf : SmoothNear0 f) : ContDiffAt ℝ ∞ f 0 := Eventually.self_of_nhds hf

theorem continuousAt (hf : SmoothNear0 f) : ContinuousAt f 0 := hf.contDiffAt.continuousAt

/-- A function smooth near `0` is continuous near `0`. -/
theorem eventually_continuousAt (hf : SmoothNear0 f) : ∀ᶠ x in 𝓝 (0 : ℝ), ContinuousAt f x :=
  Eventually.mono hf fun _ hx => hx.continuousAt

theorem of_contDiff (hf : ContDiff ℝ ∞ f) : SmoothNear0 f :=
  Eventually.of_forall fun _ => hf.contDiffAt

theorem const (c : ℝ) : SmoothNear0 fun _ => c := of_contDiff contDiff_const

theorem id : SmoothNear0 (id : ℝ → ℝ) := of_contDiff contDiff_id

theorem congr (hf : SmoothNear0 f) (h : f =ᶠ[𝓝 0] g) : SmoothNear0 g :=
  (Eventually.and hf h.eventuallyEq_nhds).mono fun _ hx => hx.1.congr_of_eventuallyEq hx.2.symm

theorem add (hf : SmoothNear0 f) (hg : SmoothNear0 g) : SmoothNear0 (f + g) :=
  (Eventually.and hf hg).mono fun _ hx => hx.1.add hx.2

theorem mul (hf : SmoothNear0 f) (hg : SmoothNear0 g) : SmoothNear0 (f * g) :=
  (Eventually.and hf hg).mono fun _ hx => hx.1.mul hx.2

theorem neg (hf : SmoothNear0 f) : SmoothNear0 (-f) :=
  Eventually.mono hf fun _ hx => hx.neg

theorem sub (hf : SmoothNear0 f) (hg : SmoothNear0 g) : SmoothNear0 (f - g) :=
  (Eventually.and hf hg).mono fun _ hx => hx.1.sub hx.2

theorem pow (hf : SmoothNear0 f) (n : ℕ) : SmoothNear0 (f ^ n) :=
  Eventually.mono hf fun _ hx => hx.pow n

/-- Post-composition with a globally smooth function. -/
theorem contDiff_comp {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) (hf : SmoothNear0 f) :
    SmoothNear0 (K ∘ f) :=
  Eventually.mono hf fun x hx => hK.contDiffAt.comp x hx

/-- `1 / f` is smooth near `0` when `f 0 ≠ 0`. -/
theorem inv (hf : SmoothNear0 f) (hf0 : f 0 ≠ 0) : SmoothNear0 fun t => (f t)⁻¹ :=
  (Eventually.and hf (hf.continuousAt.eventually_ne hf0)).mono fun _ hx => hx.1.inv hx.2

end SmoothNear0

/-! ### The subring of functions smooth near `0` -/

/-- The subring of `ℝ → ℝ` consisting of the functions that are `C^∞` near `0`. -/
noncomputable def smoothNear0 : Subring (ℝ → ℝ) where
  carrier := {f | SmoothNear0 f}
  one_mem' := SmoothNear0.const 1
  zero_mem' := SmoothNear0.const 0
  add_mem' ha hb := SmoothNear0.add ha hb
  mul_mem' ha hb := SmoothNear0.mul ha hb
  neg_mem' ha := SmoothNear0.neg ha

theorem mem_smoothNear0 {f : ℝ → ℝ} : f ∈ smoothNear0 ↔ SmoothNear0 f := Iff.rfl

/-! ### The germ ring -/

/-- The germs at `0` of the functions that are smooth near `0`. -/
noncomputable def germSmooth : Subring (Germ (𝓝 (0 : ℝ)) ℝ) :=
  smoothNear0.map (Germ.coeRingHom (𝓝 (0 : ℝ)))

theorem mem_germSmooth {g : Germ (𝓝 (0 : ℝ)) ℝ} :
    g ∈ germSmooth ↔ ∃ f : ℝ → ℝ, SmoothNear0 f ∧ (↑f : Germ (𝓝 (0 : ℝ)) ℝ) = g := by
  simp only [germSmooth, Subring.mem_map, mem_smoothNear0]
  rfl

/-- The image description agrees with the "lift the predicate to germs" description. -/
theorem mem_germSmooth_iff_liftPred {f : ℝ → ℝ} :
    (↑f : Germ (𝓝 (0 : ℝ)) ℝ) ∈ germSmooth ↔ SmoothNear0 f := by
  rw [mem_germSmooth]
  constructor
  · rintro ⟨f', hf', hgerm⟩
    exact hf'.congr (Germ.coe_eq.mp hgerm)
  · intro hf
    exact ⟨f, hf, rfl⟩

/-- Every element of `germSmooth` is the germ of an honest function smooth near `0`. -/
theorem germSmooth_exists_rep (x : ↥germSmooth) :
    ∃ f : ℝ → ℝ, SmoothNear0 f ∧ (x : Germ (𝓝 (0 : ℝ)) ℝ) = ↑f := by
  obtain ⟨f, hf, hx⟩ := mem_germSmooth.mp x.property
  exact ⟨f, hf, hx.symm⟩

/-- The germ of a function smooth near `0`, as an element of `germSmooth`. -/
noncomputable def gmk (f : ℝ → ℝ) (hf : SmoothNear0 f) : ↥germSmooth :=
  ⟨(↑f : Germ (𝓝 (0 : ℝ)) ℝ), mem_germSmooth.mpr ⟨f, hf, rfl⟩⟩

@[simp] theorem coe_gmk (f : ℝ → ℝ) (hf : SmoothNear0 f) :
    ((gmk f hf : ↥germSmooth) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑f := rfl

theorem germSmooth_zero_def : ((0 : ↥germSmooth) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(0 : ℝ → ℝ) := rfl

theorem germSmooth_one_def : ((1 : ↥germSmooth) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(1 : ℝ → ℝ) := rfl

/-! ### Reducedness -/

theorem germSmooth_isReduced : IsReduced ↥germSmooth := by
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  obtain ⟨f, _, hx⟩ := germSmooth_exists_rep x
  have hpow : ((x : Germ (𝓝 (0 : ℝ)) ℝ)) ^ n = 0 := by
    simpa using congrArg (Subring.subtype germSmooth) hn
  rw [hx] at hpow
  have hcoe : ((f ^ n : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(0 : ℝ → ℝ) := by
    rw [Germ.coe_pow]
    simpa using hpow
  have hev : (f ^ n : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] (0 : ℝ → ℝ) := Germ.coe_eq.mp hcoe
  refine Subtype.ext ?_
  rw [hx, germSmooth_zero_def]
  exact Germ.coe_eq.mpr (hev.mono fun t ht => pow_eq_zero_iff'.mp ht |>.1)

/-! ### Idempotents -/

/-- A real number with `a * a = a` is `0` or `1`. -/
theorem real_idem_dichotomy {a : ℝ} (h : a * a = a) : a = 0 ∨ a = 1 := by
  rcases mul_eq_zero.mp (show a * (a - 1) = 0 by nlinarith) with h' | h'
  · exact Or.inl h'
  · exact Or.inr (by linarith [sub_eq_zero.mp h'])

theorem germSmooth_idempotents_eq : idempotents ↥germSmooth = {0, 1} := by
  ext x
  simp only [idempotents, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    obtain ⟨f, hf, hxf⟩ := germSmooth_exists_rep x
    have hmul : ((x : Germ (𝓝 (0 : ℝ)) ℝ)) * (x : Germ (𝓝 (0 : ℝ)) ℝ) = (x : Germ (𝓝 (0 : ℝ)) ℝ) := by
      simpa using congrArg (Subring.subtype germSmooth) hx
    rw [hxf] at hmul
    have hev : (f * f : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] f := Germ.coe_eq.mp (by rw [Germ.coe_mul]; exact hmul)
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), |f t - f 0| < 1 / 2 := by
      have := Metric.tendsto_nhds.mp hf.continuousAt (1 / 2) (by norm_num)
      simpa [Real.dist_eq] using this
    rcases real_idem_dichotomy hev.self_of_nhds with h0 | h1
    · left
      refine Subtype.ext ?_
      rw [hxf, germSmooth_zero_def]
      refine Germ.coe_eq.mpr ?_
      filter_upwards [hev, hnear] with t ht htn
      rcases real_idem_dichotomy ht with h | h
      · simpa using h
      · rw [h0, sub_zero, h] at htn; norm_num at htn
    · right
      refine Subtype.ext ?_
      rw [hxf, germSmooth_one_def]
      refine Germ.coe_eq.mpr ?_
      filter_upwards [hev, hnear] with t ht htn
      rcases real_idem_dichotomy ht with h | h
      · rw [h1, h] at htn; norm_num at htn
      · simpa using h
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-! ### `germSmooth` has no minimal ideal

The two ingredients are the germ `germX` of the identity function — a nonunit *nonzerodivisor*
(`germX_mul_eq_zero`) — and the fact that a germ not vanishing at `0` is a unit
(`isUnit_gmk_of_ne_zero`). -/

/-- The germ at `0` of the identity function `t ↦ t`. -/
noncomputable def germX : ↥germSmooth := gmk id SmoothNear0.id

/-- `germX` is a nonzerodivisor: if `t · f t` vanishes near `0` then so does `f`.  (Away from `0`
this is immediate; at `0` itself it is continuity, since `ℝ` has no isolated points.) -/
theorem germX_mul_eq_zero {a : ↥germSmooth} (h : germX * a = 0) : a = 0 := by
  obtain ⟨f, hf, hxf⟩ := germSmooth_exists_rep a
  have hmul : ((id : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) * (a : Germ (𝓝 (0 : ℝ)) ℝ) = 0 := by
    simpa [germX, gmk] using congrArg (Subring.subtype germSmooth) h
  rw [hxf] at hmul
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t * f t = 0 := by
    have h2 : (((id : ℝ → ℝ) * f : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(0 : ℝ → ℝ) := by
      rw [Germ.coe_mul]; simpa using hmul
    exact (Germ.coe_eq.mp h2).mono fun t ht => ht
  -- Off `0`, `f` vanishes.
  have hpunct : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t = 0 := by
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htne
    rcases mul_eq_zero.mp ht with h' | h'
    · exact absurd h' htne
    · exact h'
  -- Hence at `0` too, by continuity.
  have hf0 : f 0 = 0 := by
    by_contra hne
    have hcont : ∀ᶠ t in 𝓝 (0 : ℝ), |f t - f 0| < |f 0| := by
      have := Metric.tendsto_nhds.mp hf.continuousAt |f 0| (abs_pos.mpr hne)
      simpa [Real.dist_eq] using this
    obtain ⟨t, ht0, htc⟩ :=
      (hpunct.and (hcont.filter_mono nhdsWithin_le_nhds)).exists
    rw [ht0, zero_sub, abs_neg] at htc
    exact lt_irrefl _ htc
  refine Subtype.ext ?_
  rw [hxf, germSmooth_zero_def]
  refine Germ.coe_eq.mpr ?_
  filter_upwards [hev] with t ht
  rcases eq_or_ne t 0 with rfl | htne
  · simpa using hf0
  · simpa using (mul_eq_zero.mp ht).resolve_left htne

/-- A germ whose representative does not vanish at `0` is a unit: `1/f` is again smooth near `0`
(`SmoothNear0.inv`) and `f · (1/f) = 1` on a neighbourhood of `0`. -/
theorem isUnit_gmk_of_ne_zero {f : ℝ → ℝ} (hf : SmoothNear0 f) (hf0 : f 0 ≠ 0) :
    IsUnit (gmk f hf) := by
  have hinv : SmoothNear0 (fun t => (f t)⁻¹) := hf.inv hf0
  have hmul : gmk f hf * gmk (fun t => (f t)⁻¹) hinv = 1 := by
    refine Subtype.ext ?_
    rw [germSmooth_one_def]
    change ((f : Germ (𝓝 (0 : ℝ)) ℝ)) * ((fun t => (f t)⁻¹ : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = _
    rw [← Germ.coe_mul]
    refine Germ.coe_eq.mpr ?_
    have hne : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≠ 0 := hf.continuousAt.eventually_ne hf0
    filter_upwards [hne] with t ht
    simpa using mul_inv_cancel₀ ht
  exact ⟨⟨_, _, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩

/-- **`germSmooth` has no simple left ideal**, so its socle is `⊥` (DART's `SUBSET_000007` /
`SUBSET_000008` for `RING_000155`).

If `I` were an atom and `0 ≠ a ∈ I`, then `germX * a ∈ I` is nonzero by `germX_mul_eq_zero`, so
`span {germX * a} = I ∋ a`, giving `a = g * germX * a`, i.e. `(1 - g * germX) * a = 0`.  But
`1 - g * germX` is represented by a function with value `1` at `0`, hence is a unit, so `a = 0`.
-/
theorem germSmooth_not_isSimpleModule (I : Ideal ↥germSmooth) :
    ¬ IsSimpleModule ↥germSmooth I := by
  rw [isSimpleModule_iff_isAtom]
  intro hI
  obtain ⟨a, haI, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI.1 (le_antisymm (fun x hx => by simpa using hcon x hx) bot_le)
  have hxa : germX * a ≠ 0 := fun h => ha0 (germX_mul_eq_zero h)
  have hle : Ideal.span {germX * a} ≤ I :=
    Ideal.span_le.mpr (by simpa using I.mul_mem_left germX haI)
  have hnb : Ideal.span {germX * a} ≠ ⊥ := by
    intro h
    refine hxa ?_
    have hmemb : germX * a ∈ (⊥ : Ideal ↥germSmooth) :=
      h ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using hmemb
  have hspan : Ideal.span {germX * a} = I := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd (hI.2 _ hlt) hnb
    · exact heq
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp (hspan ▸ haI)
  -- `(1 - g * germX) * a = 0`
  have hkey : (1 - g * germX) * a = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hg, sub_self]
  obtain ⟨G, hG, hGg⟩ := germSmooth_exists_rep g
  have hrep : (1 : ↥germSmooth) - g * germX = gmk (fun t => 1 - G t * t)
      ((SmoothNear0.const 1).sub (hG.mul SmoothNear0.id)) := by
    refine Subtype.ext ?_
    change ((1 : ↥germSmooth) : Germ (𝓝 (0 : ℝ)) ℝ) - (g : Germ (𝓝 (0 : ℝ)) ℝ) *
      ((id : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = _
    rw [germSmooth_one_def, hGg, coe_gmk, ← Germ.coe_mul, ← Germ.coe_sub]
    rfl
  have hunit : IsUnit ((1 : ↥germSmooth) - g * germX) := by
    rw [hrep]
    exact isUnit_gmk_of_ne_zero _ (by norm_num)
  refine ha0 ?_
  obtain ⟨u, hu⟩ := hunit
  have h2 : (↑u⁻¹ : ↥germSmooth) * ((1 - g * germX) * a) = 0 := by rw [hkey, mul_zero]
  rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h2

theorem germSmooth_socle_eq_bot : Ring.socle ↥germSmooth = ⊥ := by
  have h : {p : Ideal ↥germSmooth | IsSimpleModule ↥germSmooth p} = ∅ := by
    ext p; simpa using germSmooth_not_isSimpleModule p
  rw [Ring.socle_def, h, sSup_empty]

/-! ### The ring -/

/-- DART `RING_000155`. -/
@[implicit_reducible]
noncomputable def R_155 := ↥germSmooth

noncomputable instance : CommRing R_155 := inferInstanceAs (CommRing ↥germSmooth)

instance : Nontrivial R_155 := inferInstanceAs (Nontrivial ↥germSmooth)

theorem R_155_isCommutative : ∀ x y : R_155, x * y = y * x := mul_comm

theorem R_155_isReduced : IsReduced R_155 := germSmooth_isReduced

instance : IsReduced R_155 := R_155_isReduced

/-! ### The nilpotents (`SUBSET_000003`) -/

/-! ### The idempotents (`SUBSET_000004`) -/

/-! ### The singular ideals (`SUBSET_000005` / `SUBSET_000006`) -/

theorem R_155_isLeftNonsingular : IsLeftNonsingular R_155 :=
  isLeftNonsingular_of_isReduced R_155_isReduced

/-! ### The socles (`SUBSET_000007` / `SUBSET_000008`) -/

attribute [dart_ring] R_155

end DartLean
