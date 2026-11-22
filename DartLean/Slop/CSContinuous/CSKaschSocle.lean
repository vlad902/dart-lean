module

public import DartLean.Slop.Socle.BooleanCentralIdempotents
public import DartLean.Slop.Socle.OsofskySimpleClasses
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import TauCeti.Algebra.Module.Projective.Complement

@[expose] public section

/-!
# A left CS, left Kasch ring has finitely generated essential left socle

Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003, Corollary 7.32 (due to Gómez Pardo and
Guil Asensio), stated left-handedly: **if `R` is left CS and left Kasch then `soc(_R R)` is
finitely generated and essential**.  This generalizes Osofsky's theorem (self-injective ⟹ CS).

## The proof

N&Y derive it from Theorem 7.29 via the quasi-injective hull `E` of `P = R`, the ring
`S = End(E)`, Lemmas 7.22–7.24 (tensoring with `E`), Tarski's almost-disjoint family lemma and
Osofsky's Lemma 7.26.  Here the argument is reorganised so that none of the tensor products and
no Tarski lemma are needed.

Let `ι : R ↪ E` be an injective hull and `S = End_R(E)`.  `IsJ u` says `ker u` is essential;
these `u` form a two-sided ideal `𝒥` of `S`.  For a set `𝔐 ⊆ S` closed under `+` and right
multiplication write `𝔐E = ∑_{m ∈ 𝔐} m(E)` (`bigRange`).  Two elementary facts carry the whole
of N&Y's Lemma 7.27:

* `exists_mem_eqOn`: if a f.g. projective `P ≤ E` lies in `𝔐E`, some `m ∈ 𝔐` is the identity on
  `P` (lift `P → ∑ m_i(E)` through `E^n`, extend to `E` by injectivity).
* `eq_zero_of_mul_mem` (separation): if `f : P' ↠ V` kills `P' ∩ 𝔐E`, `S s ⊆ 𝔐`, and `P ≤ sE`
  is projective, every map `P → V` is zero (lift through `f`, extend to `τ ∈ S`, then
  `τ x = τ s x ∈ 𝔐E`).

**Finitely many simple classes** (`finite_simpleClass`).  For `Z ⊆ SimpleClass R` let `πZ` be a
projection of `E` onto an injective hull of the sum of the simple submodules of `E` with class in
`Z`.  Modulo `𝒥` the `πZ` form a Boolean algebra of central idempotents
(`IsBooleanCentralIdempotents`, `DartLean/Slop/Socle/BooleanCentralIdempotents.lean`), so every
ultrafilter `U` gives a proper right ideal `𝔐_U ⊇ 𝒥` containing `πZ` for `Z ∉ U` and `1 - πZ` for
`Z ∈ U`.  Let `V_U` be a simple quotient of `ι(R) / (ι(R) ∩ 𝔐_U E)`.  If `V_U ≅ V_W` with
`Z ∈ U \ W`, split `R = D ⊕ D'` by the CS condition so that `πZ ∘ ι` is injective on `D` and
`(1 - πZ) ∘ ι` on `D'`; the separation lemma kills the map to `V_U` on both summands.  So
`U ↦ [V_U]` is injective, and there are more ultrafilters than classes when the latter are
infinite (`Cardinal.mk_lt_mk_ultrafilter`).

**Finite case.**  With `c₁, …, cₙ` the classes, Kasch gives simple `Tᵢ ≤ ι(R)` of class `cᵢ`;
let `εᵢ` project onto a hull of `Tᵢ`.  The right ideals `(1 - εᵢ)S + 𝒥` together with the
two-sided ideal `I = 𝒥 + ∑ S εᵢ S` would give `n + 1` pairwise non-isomorphic simple modules
if `1 ∉ I`.  Hence `1 = j + ∑ aₖ ε_{c_k} bₖ`, so `x ↦ (ε_{c_k} bₖ x)ₖ` embeds `E` into a finite
product of hulls of simple modules, and `soc R` is essential and finitely generated.
-/

universe u

namespace DartLean

namespace CSKasch

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]

/-! ### Endomorphisms with essential kernel -/

/-- `u` has essential kernel.  These form the two-sided ideal `jIdeal` of `End_R(E)`. -/
def IsJ (u : Module.End R E) : Prop := IsEssential (LinearMap.ker u)

theorem isJ_zero : IsJ (0 : Module.End R E) := by
  intro K hK
  simpa [LinearMap.ker_zero] using hK

theorem IsJ.add {u v : Module.End R E} (hu : IsJ u) (hv : IsJ v) : IsJ (u + v) :=
  IsEssential.mono (fun x hx => by
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hx
    rw [LinearMap.mem_ker, LinearMap.add_apply, hx.1, hx.2, add_zero]) (essential_inf hu hv)

theorem IsJ.neg {u : Module.End R E} (hu : IsJ u) : IsJ (-u) :=
  IsEssential.mono (fun x hx => by
    rw [LinearMap.mem_ker] at hx
    rw [LinearMap.mem_ker, LinearMap.neg_apply, hx, neg_zero]) hu

theorem IsJ.sub {u v : Module.End R E} (hu : IsJ u) (hv : IsJ v) : IsJ (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem IsJ.mul_left {u : Module.End R E} (t : Module.End R E) (hu : IsJ u) : IsJ (t * u) :=
  IsEssential.mono (fun x hx => by
    rw [LinearMap.mem_ker] at hx
    rw [LinearMap.mem_ker, mul_apply_eq_comp, hx, map_zero]) hu

theorem IsJ.mul_right {u : Module.End R E} (t : Module.End R E) (hu : IsJ u) : IsJ (u * t) :=
  IsEssential.mono (fun x hx => by
    rw [Submodule.mem_comap, LinearMap.mem_ker] at hx
    rw [LinearMap.mem_ker, mul_apply_eq_comp, hx]) (essential_comap t hu)

/-- An endomorphism with essential kernel cannot fix a nonzero submodule pointwise. -/
theorem IsJ.eq_bot_of_eqOn {u : Module.End R E} (hu : IsJ u) {N : Submodule R E}
    (hN : ∀ x ∈ N, u x = x) : N = ⊥ := by
  by_contra hne
  refine hu N hne (eq_bot_iff.mpr fun x hx => ?_)
  rw [Submodule.mem_inf, LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot, ← hN x hx.2, hx.1]

/-- If `u` has essential kernel then `1 - u` is injective. -/
theorem IsJ.eq_zero_of_apply_eq {u : Module.End R E} (hu : IsJ u) {x : E} (hx : u x = x) :
    x = 0 := by
  have h := hu.eq_bot_of_eqOn (N := Submodule.span R {x}) (fun y hy => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, hx])
  simpa [Submodule.span_singleton_eq_bot] using h

variable (R E) in
/-- The two-sided ideal of endomorphisms of `E` with essential kernel. -/
def jIdeal : Ideal (Module.End R E) where
  carrier := {u | IsJ u}
  add_mem' := IsJ.add
  zero_mem' := isJ_zero
  smul_mem' t _ hu := IsJ.mul_left t hu

instance : (jIdeal R E).IsTwoSided := ⟨fun b ha => IsJ.mul_right b ha⟩

theorem mem_jIdeal {u : Module.End R E} : u ∈ jIdeal R E ↔ IsJ u := Iff.rfl

/-! ### Sums of ranges, and the two key lemmas -/

/-- `𝔐 E`: the sum of the ranges of the members of `𝔐 ⊆ End_R(E)`. -/
def bigRange (𝔐 : Set (Module.End R E)) : Submodule R E :=
  ⨆ m : 𝔐, LinearMap.range (m : Module.End R E)

theorem mem_bigRange {𝔐 : Set (Module.End R E)} {m : Module.End R E} (hm : m ∈ 𝔐) (x : E) :
    m x ∈ bigRange 𝔐 :=
  (le_iSup (fun m : 𝔐 => LinearMap.range (m : Module.End R E)) ⟨m, hm⟩)
    (LinearMap.mem_range_self m x)

/-- **N&Y, proof of Lemma 7.27, first half.**  If a finitely generated projective submodule `P`
of the injective module `E` lies in `𝔐 E`, where `𝔐` is closed under addition and right
multiplication, then some `m ∈ 𝔐` restricts to the identity on `P`. -/
theorem exists_mem_eqOn (hE : Module.Injective R E) {𝔐 : Set (Module.End R E)}
    (h0 : (0 : Module.End R E) ∈ 𝔐) (hadd : ∀ a ∈ 𝔐, ∀ b ∈ 𝔐, a + b ∈ 𝔐)
    (hmul : ∀ a ∈ 𝔐, ∀ t : Module.End R E, a * t ∈ 𝔐)
    {P : Submodule R E} [Module.Projective R P] (hPfg : P.FG) (hP : P ≤ bigRange 𝔐) :
    ∃ m ∈ 𝔐, ∀ x ∈ P, m x = x := by
  classical
  obtain ⟨s, hs⟩ := ((Submodule.fg_iff_compact P).mp hPfg).exists_finset_of_le_iSup
    (fun m : 𝔐 => LinearMap.range (m : Module.End R E)) hP
  let h : (s → E) →ₗ[R] E := ∑ i : s, i.val.val ∘ₗ LinearMap.proj i
  have happ : ∀ y : s → E, h y = ∑ i : s, i.val.val (y i) := fun y => by
    simp [h, LinearMap.sum_apply]
  have hrange : P ≤ LinearMap.range h := by
    refine hs.trans (iSup₂_le fun i hi => ?_)
    rintro _ ⟨x, rfl⟩
    refine ⟨Pi.single ⟨i, hi⟩ x, ?_⟩
    rw [happ, Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero]
    · simp
  obtain ⟨g, hg⟩ := Module.projective_lifting_property h.rangeRestrict
    (Submodule.inclusion hrange) (LinearMap.surjective_rangeRestrict h)
  have hext : ∀ i : s, ∃ t : Module.End R E, ∀ x : P, t x = g x i := fun i => by
    obtain ⟨t, ht⟩ := hE.out P.subtype P.injective_subtype
      (LinearMap.proj (R := R) (φ := fun _ : s => E) i ∘ₗ g)
    exact ⟨t, fun x => ht x⟩
  choose t ht using hext
  refine ⟨∑ i : s, i.val.val * t i, ?_, ?_⟩
  · exact Finset.sum_induction _ (· ∈ 𝔐) (fun a b ha hb => hadd a ha b hb) h0
      fun i _ => hmul _ i.val.property _
  · intro x hx
    have hx' : h (g ⟨x, hx⟩) = x := by
      have := congrArg Subtype.val (LinearMap.congr_fun hg ⟨x, hx⟩)
      simpa using this
    conv_rhs => rw [← hx']
    rw [happ, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, ht i ⟨x, hx⟩]

/-- **N&Y, proof of Lemma 7.27, separation step.**  Let `f : P' ↠ V` kill `P' ∩ 𝔐 E`, and let
`s ∈ End(E)` satisfy `S s ⊆ 𝔐`.  Then every map to `V` from a projective submodule `P` fixed
pointwise by `s` is zero. -/
theorem eq_zero_of_mul_mem (hE : Module.Injective R E) {𝔐 : Set (Module.End R E)}
    {P' : Submodule R E} {V : Type*} [AddCommGroup V] [Module R V] (f : P' →ₗ[R] V)
    (hf : Function.Surjective f) (hfk : ∀ x : P', (x : E) ∈ bigRange 𝔐 → f x = 0)
    {s : Module.End R E} (hs : ∀ t : Module.End R E, t * s ∈ 𝔐)
    {P : Submodule R E} [Module.Projective R P] (hP : ∀ x ∈ P, s x = x) (g : P →ₗ[R] V) :
    g = 0 := by
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property f g hf
  obtain ⟨τ, hτ⟩ := hE.out P.subtype P.injective_subtype (P'.subtype ∘ₗ ψ)
  ext x
  rw [← hψ, LinearMap.comp_apply, LinearMap.zero_apply]
  apply hfk
  have : ((ψ x : P') : E) = (τ * s) (x : E) := by
    rw [mul_apply_eq_comp, hP x x.property]
    exact (hτ x).symm
  rw [this]
  exact mem_bigRange (hs τ) _

/-- A finitely generated submodule not contained in `N` has a simple quotient killing `N`. -/
theorem exists_coatom {P' : Submodule R E} [Module.Finite R P'] (N : Submodule R E)
    (h : ¬ P' ≤ N) : ∃ M : Submodule R P', IsCoatom M ∧ ∀ x : P', (x : E) ∈ N → x ∈ M := by
  have hne : N.comap P'.subtype ≠ ⊤ := by
    intro htop
    refine h fun x hx => ?_
    have : (⟨x, hx⟩ : P') ∈ N.comap P'.subtype := htop ▸ Submodule.mem_top
    exact this
  obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom (N.comap P'.subtype)).resolve_left hne
  exact ⟨M, hM, fun x hx => hle hx⟩

/-- If a set closed under `+` and right multiplication contains `𝒥` but not `1`, then no
finitely generated projective *essential* submodule of `E` lies in `𝔐 E`. -/
theorem not_le_bigRange (hE : Module.Injective R E) {𝔐 : Set (Module.End R E)}
    (h0 : (0 : Module.End R E) ∈ 𝔐) (hadd : ∀ a ∈ 𝔐, ∀ b ∈ 𝔐, a + b ∈ 𝔐)
    (hmul : ∀ a ∈ 𝔐, ∀ t : Module.End R E, a * t ∈ 𝔐) (hJ : ∀ j, IsJ j → j ∈ 𝔐)
    (hone : (1 : Module.End R E) ∉ 𝔐)
    {P : Submodule R E} [Module.Projective R P] (hPfg : P.FG) (hess : IsEssential P) :
    ¬ P ≤ bigRange 𝔐 := by
  intro hle
  obtain ⟨m, hm, hmP⟩ := exists_mem_eqOn hE h0 hadd hmul hPfg hle
  have hJ1 : IsJ (1 - m) := hess.mono fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, hmP x hx, sub_self]
  have := hadd m hm _ (hJ _ hJ1)
  rw [add_sub_cancel] at this
  exact hone this

/-- A nonzero map out of a simple module stays nonzero after an isomorphism. -/
theorem comp_mkQ_ne_zero {X W : Type*} [AddCommGroup X] [Module R X] [AddCommGroup W]
    [Module R W] {M : Submodule R X} (φ : (X ⧸ M) ≃ₗ[R] W)
    [Nontrivial (X ⧸ M)] : φ.toLinearMap ∘ₗ M.mkQ ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : X ⧸ M)
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective M v
  refine hv (φ.injective ?_)
  rw [map_zero]
  exact LinearMap.congr_fun h x

/-! ### Direct summands of `R` and their images in `E` -/

theorem finite_of_isCompl {D D' : Submodule R R} (h : IsCompl D D') : Module.Finite R D :=
  Module.Finite.of_surjective (Submodule.projectionOnto D D' h)
    fun x => ⟨x, Submodule.projectionOnto_apply_left h x⟩

theorem eq_zero_of_isCompl {V : Type*} [AddCommGroup V] [Module R V] {D D' : Submodule R R}
    (h : IsCompl D D') (g : R →ₗ[R] V) (h1 : g ∘ₗ D.subtype = 0) (h2 : g ∘ₗ D'.subtype = 0) :
    g = 0 := by
  ext
  obtain ⟨d, hd, d', hd', hdd⟩ :=
    Submodule.mem_sup.mp (h.sup_eq_top ▸ Submodule.mem_top : (1 : R) ∈ D ⊔ D')
  rw [← hdd]
  have e1 := LinearMap.congr_fun h1 ⟨d, hd⟩
  have e2 := LinearMap.congr_fun h2 ⟨d', hd'⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply] at e1 e2
  rw [LinearMap.zero_apply, map_add, e1, e2, add_zero]

/-- The image of a summand `D` of `R` under an injective `s ∘ ι`: a finitely generated
projective submodule of `E`, fixed pointwise by the idempotent `s`, isomorphic to `D`. -/
theorem exists_piece {ι : R →ₗ[R] E} {s : Module.End R E} (hs : s * s = s)
    {D D' : Submodule R R} (hDD' : IsCompl D D') (hinj : Function.Injective (s ∘ₗ ι ∘ₗ D.subtype)) :
    ∃ P : Submodule R E, Module.Projective R P ∧ Module.Finite R P ∧ (∀ x ∈ P, s x = x) ∧
      Nonempty (D ≃ₗ[R] P) := by
  have := Module.Projective.of_isCompl hDD'
  have := finite_of_isCompl hDD'
  let e := LinearEquiv.ofInjective _ hinj
  refine ⟨_, Module.Projective.of_equiv e, Module.Finite.equiv e, ?_, ⟨e⟩⟩
  rintro _ ⟨d, rfl⟩
  simp only [LinearMap.comp_apply]
  rw [← mul_apply_eq_comp, hs]

/-- If `L` is essential in `D` and `s ∘ ι` fixes `ι L`, then `s ∘ ι` is injective on `D`. -/
theorem injective_of_isEssentialIn {ι : R →ₗ[R] E} (hι : Function.Injective ι)
    {s : Module.End R E} {L D : Submodule R R} (hLD : IsEssentialIn L D)
    (hL : ∀ w ∈ L, s (ι w) = ι w) : Function.Injective (s ∘ₗ ι ∘ₗ D.subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro d hd
  by_contra hne
  have hK : Submodule.span R {(d : R)} ≤ D :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr d.property
  have hKne : Submodule.span R {(d : R)} ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot]
    exact fun h => hne (Subtype.ext h)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hLD.2 _ hK hKne)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw.2
  have hsd : s (ι d) = 0 := by simpa using hd
  apply hw0
  apply hι
  rw [map_zero, ← hL _ hw.1, map_smul, map_smul, hsd, smul_zero]

theorem one_sub_mul_one_sub {s : Module.End R E} (hs : s * s = s) :
    (1 - s) * (1 - s) = 1 - s := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hs, sub_self, sub_zero]

/-- **The CS splitting.**  For any `s ∈ End(E)`, a left CS ring splits as `D ⊕ D'`
with `s ∘ ι` injective on `D` and `(1 - s) ∘ ι` injective on `D'`. -/
theorem exists_split (hcs : P_110.left R) {ι : R →ₗ[R] E} (hι : Function.Injective ι)
    (s : Module.End R E) :
    ∃ D D' : Submodule R R, IsCompl D D' ∧ Function.Injective (s ∘ₗ ι ∘ₗ D.subtype) ∧
      Function.Injective ((1 - s) ∘ₗ ι ∘ₗ D'.subtype) := by
  let L : Submodule R R := Submodule.comap ι (LinearMap.ker (1 - s))
  have hL : ∀ w ∈ L, s (ι w) = ι w := fun w hw => by
    have : (1 - s) (ι w) = 0 := hw
    rw [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at this
    exact this.symm
  have hD'inj : ∀ D D' : Submodule R R, IsCompl D D' → L ≤ D →
      Function.Injective ((1 - s) ∘ₗ ι ∘ₗ D'.subtype) := by
    intro D D' hc hLD
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    have hdL : (d : R) ∈ L := hd
    have : (d : R) ∈ D ⊓ D' := ⟨hLD hdL, d.property⟩
    rw [hc.inf_eq_bot] at this
    exact Subtype.ext ((Submodule.mem_bot R).mp this)
  by_cases hL0 : L = ⊥
  · refine ⟨⊥, ⊤, isCompl_bot_top, fun a b _ => ?_, hD'inj ⊥ ⊤ isCompl_bot_top hL0.le⟩
    exact Subtype.ext (by rw [(Submodule.mem_bot R).mp a.property, (Submodule.mem_bot R).mp b.property])
  · obtain ⟨D, ⟨D', hc⟩, hLD⟩ := hcs L hL0
    exact ⟨D, D', hc, injective_of_isEssentialIn hι hLD hL, hD'inj D D' hc hLD.le⟩

/-! ### Simple submodules and their classes -/

/-- `V` has isomorphism class `c`. -/
def IsOfClass (c : SimpleClass R) (V : Type*) [AddCommGroup V] [Module R V] : Prop :=
  Nonempty (V ≃ₗ[R] R ⧸ c.rep)

theorem exists_isOfClass {V : Type*} [AddCommGroup V] [Module R V] (hV : IsSimpleModule R V) :
    ∃ c : SimpleClass R, IsOfClass c V := by
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hV
  obtain ⟨f⟩ := SimpleClass.mk_eq_mk.mp (SimpleClass.mk_rep (SimpleClass.mk m hm))
  exact ⟨SimpleClass.mk m hm, ⟨e.trans f.symm⟩⟩

theorem IsOfClass.unique {V : Type*} [AddCommGroup V] [Module R V] {c c' : SimpleClass R}
    (h : IsOfClass c V) (h' : IsOfClass c' V) : c = c' := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  rw [← SimpleClass.mk_rep c, ← SimpleClass.mk_rep c']
  exact SimpleClass.mk_eq_mk.mpr ⟨e.symm.trans e'⟩

theorem IsOfClass.of_equiv {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] {c : SimpleClass R} (h : IsOfClass c V) (e : W ≃ₗ[R] V) : IsOfClass c W :=
  ⟨e.trans h.some⟩

/-- Left Kasch: every class is realized by a minimal left ideal. -/
theorem exists_ideal_of_class (hk : P_81.left R) (c : SimpleClass R) :
    ∃ I : Ideal R, IsSimpleModule R I ∧ IsOfClass c I := by
  have hs : IsSimpleModule R (R ⧸ c.rep) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp c.rep_isMaximal)
  obtain ⟨I, hI, ⟨e⟩⟩ := hk _ hs
  exact ⟨I, hI, ⟨e.symm⟩⟩

/-- The submodule `T` of `E` has a class lying in `Z`. -/
def ClassIn (Z : Set (SimpleClass R)) (T : Submodule R E) : Prop := ∃ c ∈ Z, IsOfClass c T

theorem ClassIn.of_equiv {Z : Set (SimpleClass R)} {T T' : Submodule R E} (h : ClassIn Z T)
    (e : T' ≃ₗ[R] T) : ClassIn Z T' :=
  let ⟨c, hc, hT⟩ := h
  ⟨c, hc, hT.of_equiv e⟩

theorem classIn_inter {X Y : Set (SimpleClass R)} {T : Submodule R E} :
    ClassIn (X ∩ Y) T ↔ ClassIn X T ∧ ClassIn Y T := by
  constructor
  · rintro ⟨c, ⟨hX, hY⟩, hc⟩
    exact ⟨⟨c, hX, hc⟩, ⟨c, hY, hc⟩⟩
  · rintro ⟨⟨c, hX, hc⟩, ⟨c', hY, hc'⟩⟩
    obtain rfl := hc.unique hc'
    exact ⟨c, ⟨hX, hY⟩, hc⟩

theorem classIn_union {X Y : Set (SimpleClass R)} {T : Submodule R E} :
    ClassIn (X ∪ Y) T ↔ ClassIn X T ∨ ClassIn Y T := by
  constructor
  · rintro ⟨c, hXY | hXY, hc⟩
    · exact Or.inl ⟨c, hXY, hc⟩
    · exact Or.inr ⟨c, hXY, hc⟩
  · rintro (⟨c, hX, hc⟩ | ⟨c, hY, hc⟩)
    · exact ⟨c, Or.inl hX, hc⟩
    · exact ⟨c, Or.inr hY, hc⟩

theorem not_classIn_of_disjoint {X Y : Set (SimpleClass R)} (hXY : Disjoint X Y)
    {T : Submodule R E} (hX : ClassIn X T) (hY : ClassIn Y T) : False := by
  obtain ⟨c, hcX, hc⟩ := hX
  obtain ⟨c', hcY, hc'⟩ := hY
  obtain rfl := hc.unique hc'
  exact Set.disjoint_left.mp hXY hcX hcY

/-- A simple submodule of a simple `T` of class `c` has class `c`. -/
theorem classIn_of_le_simple {c : SimpleClass R} {T T' : Submodule R E} (hT : IsSimpleModule R T)
    (hTc : IsOfClass c T) (hT' : IsSimpleModule R T') (hle : T' ≤ T) : ClassIn {c} T' := by
  have h := ((isSimpleModule_iff_isAtom.mp hT).le_iff_eq
    (isSimpleModule_iff_isAtom.mp hT').1).mp hle
  subst h
  exact ⟨c, rfl, hTc⟩

/-- The sum of the simple submodules of `E` whose class lies in `Z`. -/
def homSoc (Z : Set (SimpleClass R)) : Submodule R E :=
  sSup {T : Submodule R E | IsSimpleModule R T ∧ ClassIn Z T}

/-- A simple submodule of `homSoc Z` has class in `Z`. -/
theorem classIn_of_le_homSoc {Z : Set (SimpleClass R)} {T : Submodule R E}
    (hT : IsSimpleModule R T) (h : T ≤ homSoc Z) : ClassIn Z T := by
  have hs : ∀ m : ({T : Submodule R E | IsSimpleModule R T ∧ ClassIn Z T} : Set _),
      IsSimpleModule R m := fun m => m.property.1
  obtain ⟨S, hS, ⟨e⟩⟩ := Submodule.linearEquiv_of_le_sSup (simple := hs) T _ h
  exact hS.2.of_equiv e

/-- Every nonzero submodule of `H` contains a simple submodule. -/
def HES (H : Submodule R E) : Prop := ∀ X ≤ H, X ≠ ⊥ → ∃ T ≤ X, IsSimpleModule R T

theorem hes_of_isSimpleModule {T : Submodule R E} (hT : IsSimpleModule R T) : HES T := by
  intro X hX hne
  refine ⟨X, le_rfl, ?_⟩
  have h := ((isSimpleModule_iff_isAtom.mp hT).le_iff_eq hne).mp hX
  rw [h]
  exact hT

theorem hes_homSoc (Z : Set (SimpleClass R)) : HES (homSoc (E := E) Z) := by
  intro X hX hne
  have hss : IsSemisimpleModule R (homSoc (E := E) Z) := by
    have : ∀ i ∈ {T : Submodule R E | IsSimpleModule R T ∧ ClassIn Z T},
        IsSemisimpleModule R i := fun i hi => by
      have := hi.1
      infer_instance
    have h := isSemisimpleModule_biSup_of_isSemisimpleModule_submodule this
    rw [homSoc, sSup_eq_iSup]
    exact h
  let X' : Submodule R (homSoc (E := E) Z) := X.comap (homSoc Z).subtype
  have hX' : X' ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Ne, Submodule.eq_bot_iff]
    push Not
    exact ⟨⟨x, hX hx⟩, hx, fun h => hx0 (congrArg Subtype.val h)⟩
  obtain ⟨A, hA, hAX⟩ := (eq_bot_or_exists_atom_le X').resolve_left hX'
  have hAs : IsSimpleModule R A := isSimpleModule_iff_isAtom.mpr hA
  refine ⟨A.map (homSoc Z).subtype, ?_, ?_⟩
  · exact (Submodule.map_mono hAX).trans (Submodule.map_comap_le _ _)
  · exact IsSimpleModule.congr (A.equivMapOfInjective _ (homSoc Z).injective_subtype).symm

/-- The image of a simple submodule under an endomorphism which does not kill it is simple and
isomorphic to it. -/
theorem map_simple {T : Submodule R E} (hT : IsSimpleModule R T) (u : Module.End R E) {x : E}
    (hx : x ∈ T) (hux : u x ≠ 0) :
    IsSimpleModule R (T.map u) ∧ Nonempty (T.map u ≃ₗ[R] T) := by
  have hker : LinearMap.ker (u ∘ₗ T.subtype) = ⊥ := by
    rcases eq_bot_or_eq_top (LinearMap.ker (u ∘ₗ T.subtype)) with h | h
    · exact h
    · exfalso
      apply hux
      have : (⟨x, hx⟩ : T) ∈ LinearMap.ker (u ∘ₗ T.subtype) := h ▸ Submodule.mem_top
      simpa using this
  have hinj := LinearMap.ker_eq_bot.mp hker
  have hr : LinearMap.range (u ∘ₗ T.subtype) = T.map u := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  let e' : T ≃ₗ[R] T.map u := (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hr)
  exact ⟨IsSimpleModule.congr e'.symm, ⟨e'.symm⟩⟩

/-! ### Injective hulls inside `E` -/

/-- An injective hull of `N` inside the injective module `E`: a direct summand `H` (with
complement `H'`) in which `N` is essential. -/
structure Hull (N : Submodule R E) where
  /-- The hull. -/
  H : Submodule R E
  /-- A complement. -/
  H' : Submodule R E
  compl : IsCompl H H'
  ess : IsEssentialIn N H

theorem nonempty_hull (hE : Module.Injective R E) (N : Submodule R E) : Nonempty (Hull N) := by
  obtain ⟨H, hNH, -, ⟨H', hc⟩, -⟩ := exists_isCompl_isEssentialIn_of_injective hE N
  exact ⟨⟨H, H', hc, hNH⟩⟩

namespace Hull

variable {N : Submodule R E} (h : Hull N)

/-- The projection of `E` onto the hull along the chosen complement. -/
noncomputable def proj : Module.End R E :=
  h.H.subtype ∘ₗ Submodule.projectionOnto h.H h.H' h.compl

theorem proj_mem (x : E) : h.proj x ∈ h.H :=
  (Submodule.projectionOnto h.H h.H' h.compl x).property

theorem proj_eq_self {x : E} (hx : x ∈ h.H) : h.proj x = x := by
  simp [proj, Submodule.projectionOnto_apply_left h.compl ⟨x, hx⟩]

theorem proj_mul_self : h.proj * h.proj = h.proj :=
  LinearMap.ext fun x => h.proj_eq_self (h.proj_mem x)

theorem proj_mul_one_sub (t : Module.End R E) : h.proj * ((1 - h.proj) * t) = 0 := by
  rw [← mul_assoc, mul_sub, mul_one, h.proj_mul_self, sub_self, zero_mul]

/-- A simple submodule of the hull lies in `N`. -/
theorem le_of_simple {T : Submodule R E} (hT : IsSimpleModule R T) (hTH : T ≤ h.H) : T ≤ N := by
  have hat := isSimpleModule_iff_isAtom.mp hT
  have hne := h.ess.2 T hTH hat.1
  have heq := (hat.le_iff_eq hne).mp inf_le_right
  calc T = N ⊓ T := heq.symm
    _ ≤ N := inf_le_left

theorem hes (hN : HES N) : HES h.H := by
  intro X hX hne
  obtain ⟨T, hT, hTs⟩ := hN (N ⊓ X) inf_le_left (h.ess.2 X hX hne)
  exact ⟨T, hT.trans inf_le_right, hTs⟩

/-- If every simple submodule of `N` has class in `Z`, and the projection onto the hull of `N`
does not kill a simple `T`, then `T` has class in `Z`. -/
theorem classIn_of_proj_ne_zero {Z : Set (SimpleClass R)}
    (hN : ∀ T ≤ N, IsSimpleModule R T → ClassIn Z T) {T : Submodule R E}
    (hT : IsSimpleModule R T) {x : E} (hx : x ∈ T) (hne : h.proj x ≠ 0) : ClassIn Z T := by
  obtain ⟨hs, ⟨e⟩⟩ := map_simple hT h.proj hx hne
  have hle : T.map h.proj ≤ h.H := by
    rintro _ ⟨y, -, rfl⟩
    exact h.proj_mem y
  exact (hN _ (h.le_of_simple hs hle) hs).of_equiv e.symm

end Hull

/-! ### The essential-kernel test -/

/-- If `u` maps `N` injectively into a module all of whose nonzero submodules contain a simple
one, then `N` contains a simple submodule. -/
theorem exists_simple_of_inf_ker_eq_bot {H N : Submodule R E} (hH : HES H)
    (u : Module.End R E) (hu : ∀ y, u y ∈ H) (hN : N ≠ ⊥) (hker : N ⊓ LinearMap.ker u = ⊥) :
    ∃ T ≤ N, IsSimpleModule R T := by
  let f := u ∘ₗ N.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have : (y : E) ∈ N ⊓ LinearMap.ker u := ⟨y.property, hy⟩
    rw [hker] at this
    exact Subtype.ext ((Submodule.mem_bot R).mp this)
  have hX : N.map u ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    have hux : u x ≠ 0 := fun h0 => by
      have : x ∈ N ⊓ LinearMap.ker u := ⟨hx, h0⟩
      rw [hker] at this
      exact hx0 ((Submodule.mem_bot R).mp this)
    exact (Submodule.ne_bot_iff _).mpr ⟨u x, ⟨x, hx, rfl⟩, hux⟩
  obtain ⟨T, hT, hTs⟩ := hH (N.map u) (by rintro _ ⟨y, -, rfl⟩; exact hu y) hX
  have hTr : T ≤ LinearMap.range f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    exact hT
  let T₀ : Submodule R N := T.comap f
  have e₀ : T₀ ≃ₗ[R] T :=
    (T₀.equivMapOfInjective f hinj).trans (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_self hTr))
  refine ⟨T₀.map N.subtype, Submodule.map_subtype_le _ _, ?_⟩
  have := hTs
  exact IsSimpleModule.congr ((T₀.equivMapOfInjective _ N.injective_subtype).symm.trans e₀)

/-- In a nonzero submodule without simple submodules, finitely many endomorphisms with values in
`HES` modules have a common nonzero kernel part. -/
theorem exists_le_ker_list (fs : List (Module.End R E))
    (hfs : ∀ f ∈ fs, ∃ H : Submodule R E, HES H ∧ ∀ y, f y ∈ H)
    {N : Submodule R E} (hN : N ≠ ⊥) (hfree : ∀ T ≤ N, ¬ IsSimpleModule R T) :
    ∃ N' ≤ N, N' ≠ ⊥ ∧ ∀ f ∈ fs, ∀ x ∈ N', f x = 0 := by
  induction fs generalizing N with
  | nil => exact ⟨N, le_rfl, hN, by simp⟩
  | cons f fs ih =>
    obtain ⟨H, hH, hf⟩ := hfs f List.mem_cons_self
    have h1 : N ⊓ LinearMap.ker f ≠ ⊥ := fun hb => by
      obtain ⟨T, hT, hTs⟩ := exists_simple_of_inf_ker_eq_bot hH f hf hN hb
      exact hfree T hT hTs
    obtain ⟨N', hN', hne, hk⟩ := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) h1
      (fun T hT => hfree T (hT.trans inf_le_left))
    refine ⟨N', hN'.trans inf_le_left, hne, fun g hg x hx => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (hN' hx).2
    · exact hk g hg x hx

/-- If finitely many endomorphisms with values in `HES` modules have trivial common kernel,
every nonzero submodule of `E` contains a simple submodule. -/
theorem exists_simple_le_of_list (fs : List (Module.End R E))
    (hfs : ∀ f ∈ fs, ∃ H : Submodule R E, HES H ∧ ∀ y, f y ∈ H)
    (hker : ∀ x, (∀ f ∈ fs, f x = 0) → x = 0) {X : Submodule R E} (hX : X ≠ ⊥) :
    ∃ T ≤ X, IsSimpleModule R T := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N', hN', hne, hk⟩ := exists_le_ker_list fs hfs hX hcon
  refine hne (eq_bot_iff.mpr fun x hx => ?_)
  exact (Submodule.mem_bot R).mpr (hker x fun f hf => hk f hf x hx)

/-- **The essential-kernel test.**  `u` has essential kernel if it kills every simple submodule
and its kernel contains the common kernel of finitely many maps with values in `HES` modules. -/
theorem isJ_of_test (u : Module.End R E)
    (h1 : ∀ T : Submodule R E, IsSimpleModule R T → ∀ x ∈ T, u x = 0)
    (fs : List (Module.End R E)) (hfs : ∀ f ∈ fs, ∃ H : Submodule R E, HES H ∧ ∀ y, f y ∈ H)
    (h2 : ∀ x, (∀ f ∈ fs, f x = 0) → u x = 0) : IsJ u := by
  intro K hK
  by_cases hs : ∃ T ≤ K, IsSimpleModule R T
  · obtain ⟨T, hTK, hTs⟩ := hs
    have hT0 : T ≠ ⊥ := (isSimpleModule_iff_isAtom.mp hTs).1
    intro hb
    refine hT0 (eq_bot_iff.mpr fun x hx => ?_)
    rw [← hb]
    exact ⟨h1 T hTs x hx, hTK hx⟩
  · push Not at hs
    obtain ⟨N', hN', hne, hk⟩ := exists_le_ker_list fs hfs hK hs
    intro hb
    refine hne (eq_bot_iff.mpr fun x hx => ?_)
    rw [← hb]
    exact ⟨h2 x fun f hf => hk f hf x hx, hN' hx⟩

/-! ### Finitely many simple classes -/

section PartI

variable (hE : Module.Injective R E)

/-- A chosen hull of `homSoc Z`. -/
noncomputable def socHull (Z : Set (SimpleClass R)) : Hull (homSoc (E := E) Z) :=
  (nonempty_hull hE _).some

/-- The projection `πZ` of `E` onto the chosen hull of `homSoc Z`. -/
noncomputable def piZ (Z : Set (SimpleClass R)) : Module.End R E := (socHull hE Z).proj

variable {hE}

theorem piZ_mul_self (Z : Set (SimpleClass R)) : piZ hE Z * piZ hE Z = piZ hE Z :=
  (socHull hE Z).proj_mul_self

theorem piZ_range (Z : Set (SimpleClass R)) :
    ∃ H : Submodule R E, HES H ∧ ∀ y, piZ hE Z y ∈ H :=
  ⟨(socHull hE Z).H, (socHull hE Z).hes (hes_homSoc Z), (socHull hE Z).proj_mem⟩

theorem piZ_mul_range (Z : Set (SimpleClass R)) (t : Module.End R E) :
    ∃ H : Submodule R E, HES H ∧ ∀ y, (piZ hE Z * t) y ∈ H :=
  ⟨(socHull hE Z).H, (socHull hE Z).hes (hes_homSoc Z), fun y => (socHull hE Z).proj_mem (t y)⟩

theorem piZ_of_classIn {Z : Set (SimpleClass R)} {T : Submodule R E} (hT : IsSimpleModule R T)
    (hc : ClassIn Z T) {x : E} (hx : x ∈ T) : piZ hE Z x = x := by
  have hmem : T ∈ {T : Submodule R E | IsSimpleModule R T ∧ ClassIn Z T} := ⟨hT, hc⟩
  exact (socHull hE Z).proj_eq_self ((socHull hE Z).ess.le (le_sSup hmem hx))

theorem piZ_of_not_classIn {Z : Set (SimpleClass R)} {T : Submodule R E}
    (hT : IsSimpleModule R T) (hc : ¬ ClassIn Z T) {x : E} (hx : x ∈ T) : piZ hE Z x = 0 := by
  by_contra hne
  exact hc ((socHull hE Z).classIn_of_proj_ne_zero
    (fun _ hle hs => classIn_of_le_homSoc hs hle) hT hx hne)

theorem piZ_apply_comm (Z : Set (SimpleClass R)) (t : Module.End R E) {T : Submodule R E}
    (hT : IsSimpleModule R T) {x : E} (hx : x ∈ T) : piZ hE Z (t x) = t (piZ hE Z x) := by
  by_cases htx : t x = 0
  · by_cases hc : ClassIn Z T
    · rw [piZ_of_classIn hT hc hx, htx, map_zero]
    · rw [piZ_of_not_classIn hT hc hx, htx, map_zero, map_zero]
  · obtain ⟨hs, ⟨e⟩⟩ := map_simple hT t hx htx
    have hmem : t x ∈ T.map t := ⟨x, hx, rfl⟩
    by_cases hc : ClassIn Z T
    · rw [piZ_of_classIn hT hc hx, piZ_of_classIn hs (hc.of_equiv e) hmem]
    · rw [piZ_of_not_classIn hT hc hx, map_zero,
        piZ_of_not_classIn hs (fun h => hc (h.of_equiv e.symm)) hmem]

/-- `πZ` is central modulo `𝒥`. -/
theorem isJ_comm (Z : Set (SimpleClass R)) (t : Module.End R E) :
    IsJ (piZ hE Z * t - t * piZ hE Z) := by
  refine isJ_of_test _ (fun T hT x hx => ?_) [piZ hE Z, piZ hE Z * t] ?_ ?_
  · rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      piZ_apply_comm Z t hT hx, sub_self]
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact piZ_range Z
    · exact piZ_mul_range Z t
  · intro x hx
    have h1 := hx _ List.mem_cons_self
    have h2 := hx (piZ hE Z * t) (by simp)
    rw [LinearMap.sub_apply, h2, mul_apply_eq_comp, h1, map_zero, sub_zero]

/-- `π(X ∩ Y) ≡ πY πX` modulo `𝒥`. -/
theorem isJ_inter (X Y : Set (SimpleClass R)) :
    IsJ (piZ hE (X ∩ Y) - piZ hE Y * piZ hE X) := by
  refine isJ_of_test _ (fun T hT x hx => ?_) [piZ hE (X ∩ Y), piZ hE Y * piZ hE X] ?_ ?_
  · rw [LinearMap.sub_apply, mul_apply_eq_comp]
    by_cases hX : ClassIn X T
    · rw [piZ_of_classIn hT hX hx]
      by_cases hY : ClassIn Y T
      · rw [piZ_of_classIn hT hY hx, piZ_of_classIn hT (classIn_inter.mpr ⟨hX, hY⟩) hx, sub_self]
      · rw [piZ_of_not_classIn hT hY hx,
          piZ_of_not_classIn hT (fun h => hY (classIn_inter.mp h).2) hx, sub_self]
    · rw [piZ_of_not_classIn hT hX hx, map_zero,
        piZ_of_not_classIn hT (fun h => hX (classIn_inter.mp h).1) hx, sub_self]
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact piZ_range _
    · exact piZ_mul_range Y _
  · intro x hx
    rw [LinearMap.sub_apply, hx _ List.mem_cons_self, hx (piZ hE Y * piZ hE X) (by simp), sub_self]

/-- `π(X ∪ Y) ≡ πX + πY` modulo `𝒥` for disjoint `X`, `Y`. -/
theorem isJ_union (X Y : Set (SimpleClass R)) (hXY : Disjoint X Y) :
    IsJ (piZ hE (X ∪ Y) - piZ hE X - piZ hE Y) := by
  refine isJ_of_test _ (fun T hT x hx => ?_) [piZ hE (X ∪ Y), piZ hE X, piZ hE Y] ?_ ?_
  · rw [LinearMap.sub_apply, LinearMap.sub_apply]
    by_cases hX : ClassIn X T
    · have hY : ¬ ClassIn Y T := fun hY => not_classIn_of_disjoint hXY hX hY
      rw [piZ_of_classIn hT (classIn_union.mpr (Or.inl hX)) hx, piZ_of_classIn hT hX hx,
        piZ_of_not_classIn hT hY hx, sub_self, sub_zero]
    · by_cases hY : ClassIn Y T
      · rw [piZ_of_classIn hT (classIn_union.mpr (Or.inr hY)) hx, piZ_of_not_classIn hT hX hx,
          piZ_of_classIn hT hY hx, sub_zero, sub_self]
      · rw [piZ_of_not_classIn hT (fun h => (classIn_union.mp h).elim hX hY) hx,
          piZ_of_not_classIn hT hX hx, piZ_of_not_classIn hT hY hx, sub_zero, sub_zero]
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact piZ_range _
  · intro x hx
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hx _ List.mem_cons_self,
      hx (piZ hE X) (by simp), hx (piZ hE Y) (by simp), sub_zero, sub_zero]

/-- Left Kasch puts a simple submodule of every class inside `ι(R)`. -/
theorem exists_simple_map_of_class (hk : P_81.left R) {ι : R →ₗ[R] E}
    (hι : Function.Injective ι) (c : SimpleClass R) :
    ∃ I : Ideal R, IsSimpleModule R I ∧ IsSimpleModule R (Submodule.map ι I) ∧
      IsOfClass c (Submodule.map ι I) := by
  obtain ⟨I, hIs, hIc⟩ := exists_ideal_of_class hk c
  let e : I ≃ₗ[R] Submodule.map ι I := Submodule.equivMapOfInjective ι hι I
  exact ⟨I, hIs, IsSimpleModule.congr e.symm, hIc.of_equiv e.symm⟩

theorem not_isJ_piZ (hk : P_81.left R) {ι : R →ₗ[R] E} (hι : Function.Injective ι)
    {Z : Set (SimpleClass R)} (hZ : Z.Nonempty) : ¬ IsJ (piZ hE Z) := by
  intro hJ
  obtain ⟨c, hc⟩ := hZ
  obtain ⟨I, -, hTs, hTc⟩ := exists_simple_map_of_class hk hι c
  have := hJ.eq_bot_of_eqOn (fun x hx => piZ_of_classIn hTs ⟨c, hc, hTc⟩ hx)
  exact (isSimpleModule_iff_isAtom.mp hTs).1 this

end PartI

/-- **A left CS, left Kasch ring has only finitely many isomorphism classes of simple left
modules.**  This is N&Y Lemma 7.28, first half, with Tarski's lemma replaced by ultrafilters. -/
theorem finite_simpleClass (hE : Module.Injective R E) (hcs : P_110.left R) (hk : P_81.left R) {ι : R →ₗ[R] E}
    (hι : Function.Injective ι) (hess : IsEssential (LinearMap.range ι)) :
    Finite (SimpleClass R) := by
  classical
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  let mk := Ideal.Quotient.mk (jIdeal R E)
  have hmkeq : ∀ a b : Module.End R E, IsJ (a - b) → mk a = mk b := fun a b h =>
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem a b).mpr h
  have hcomm : ∀ Z t, mk (piZ hE Z) * mk t = mk t * mk (piZ hE Z) := fun Z t => by
    rw [← map_mul, ← map_mul]
    exact hmkeq _ _ (isJ_comm Z t)
  let e : Set (SimpleClass R) → (Module.End R E ⧸ jIdeal R E)ᵐᵒᵖ :=
    fun Z => MulOpposite.op (mk (piZ hE Z))
  have hcen : ∀ Z (x : (Module.End R E ⧸ jIdeal R E)ᵐᵒᵖ), e Z * x = x * e Z := by
    intro Z x
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (MulOpposite.unop x)
    rw [← MulOpposite.op_unop x, ← ht]
    change MulOpposite.op (mk (piZ hE Z)) * MulOpposite.op (mk t) =
      MulOpposite.op (mk t) * MulOpposite.op (mk (piZ hE Z))
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, hcomm]
  have he : IsBooleanCentralIdempotents e :=
    { idem := fun Z => by
        change MulOpposite.op (mk (piZ hE Z)) * MulOpposite.op (mk (piZ hE Z)) =
          MulOpposite.op (mk (piZ hE Z))
        rw [← MulOpposite.op_mul, ← map_mul, piZ_mul_self]
      central := hcen
      inter := fun X Y => by
        change MulOpposite.op (mk (piZ hE (X ∩ Y))) =
          MulOpposite.op (mk (piZ hE X)) * MulOpposite.op (mk (piZ hE Y))
        rw [← MulOpposite.op_mul, ← map_mul]
        exact congrArg MulOpposite.op (hmkeq _ _ (isJ_inter X Y))
      union := fun X Y hXY => by
        change MulOpposite.op (mk (piZ hE (X ∪ Y))) =
          MulOpposite.op (mk (piZ hE X)) + MulOpposite.op (mk (piZ hE Y))
        rw [← MulOpposite.op_add, ← map_add]
        exact congrArg MulOpposite.op (hmkeq _ _ (by rw [← sub_sub]; exact isJ_union X Y hXY))
      ne_zero := fun Z hZ h => by
        have h' : mk (piZ hE Z) = 0 := MulOpposite.op_injective (h.trans MulOpposite.op_zero.symm)
        exact not_isJ_piZ hk hι hZ (Ideal.Quotient.eq_zero_iff_mem.mp h') }
  let M := he.maximalOfUltrafilter
  let 𝔐 : Ultrafilter (SimpleClass R) → Set (Module.End R E) :=
    fun U => {s | MulOpposite.op (mk s) ∈ M U}
  have h0 : ∀ U, (0 : Module.End R E) ∈ 𝔐 U := fun U => by
    change MulOpposite.op (mk 0) ∈ M U
    rw [map_zero, MulOpposite.op_zero]
    exact (M U).zero_mem
  have hadd : ∀ U, ∀ a ∈ 𝔐 U, ∀ b ∈ 𝔐 U, a + b ∈ 𝔐 U := fun U a ha b hb => by
    change MulOpposite.op (mk (a + b)) ∈ M U
    rw [map_add, MulOpposite.op_add]
    exact (M U).add_mem ha hb
  have hmul : ∀ U, ∀ a ∈ 𝔐 U, ∀ t : Module.End R E, a * t ∈ 𝔐 U := fun U a ha t => by
    change MulOpposite.op (mk (a * t)) ∈ M U
    rw [map_mul, MulOpposite.op_mul]
    exact (M U).mul_mem_left _ ha
  have hJ : ∀ U j, IsJ j → j ∈ 𝔐 U := fun U j hj => by
    change MulOpposite.op (mk j) ∈ M U
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hj, MulOpposite.op_zero]
    exact (M U).zero_mem
  have hone : ∀ U, (1 : Module.End R E) ∉ 𝔐 U := fun U h => by
    have h' : MulOpposite.op (mk 1) ∈ M U := h
    rw [map_one, MulOpposite.op_one] at h'
    exact (he.maximalOfUltrafilter_isMaximal U).ne_top ((Ideal.eq_top_iff_one _).mpr h')
  have hnot : ∀ U Z, Z ∉ U → ∀ t, t * piZ hE Z ∈ 𝔐 U := fun U Z hZ t => by
    have hb := he.mem_maximalOfUltrafilter hZ
    have heZ : e Z ∈ M U := by
      have h1 := (M U).mul_mem_left (e Z) hb
      have h2 : e Z * he.boolIdem Z = e Z := by
        simp only [IsBooleanCentralIdempotents.boolIdem, mul_add, mul_sub, mul_one,
          (he.idem Z).eq, he.mul_univ, sub_self, add_zero]
      rwa [h2] at h1
    change MulOpposite.op (mk (t * piZ hE Z)) ∈ M U
    rw [map_mul, MulOpposite.op_mul]
    have h3 : MulOpposite.op (mk (piZ hE Z)) * MulOpposite.op (mk t) =
        MulOpposite.op (mk t) * e Z := hcen Z _
    rw [h3]
    exact (M U).mul_mem_left _ heZ
  have hin : ∀ U Z, Z ∈ U → ∀ t, t * (1 - piZ hE Z) ∈ 𝔐 U := fun U Z hZ t => by
    have hb := he.mem_maximalOfUltrafilter (Ultrafilter.compl_notMem_iff.mpr hZ)
    have h1 : 1 - e Z ∈ M U := by
      have h2 : he.boolIdem Zᶜ = 1 - e Z := by
        have h := he.add_compl Z
        simp only [IsBooleanCentralIdempotents.boolIdem]
        rw [← h]
        abel
      rwa [h2] at hb
    change MulOpposite.op (mk (t * (1 - piZ hE Z))) ∈ M U
    rw [map_mul, MulOpposite.op_mul, map_sub, map_one, MulOpposite.op_sub, MulOpposite.op_one]
    have hc : (1 - e Z) * MulOpposite.op (mk t) = MulOpposite.op (mk t) * (1 - e Z) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hcen]
    rw [hc]
    exact (M U).mul_mem_left _ h1
  -- the simple modules `V_U`
  have hfinι : Module.Finite R (LinearMap.range ι) :=
    Module.Finite.equiv (LinearEquiv.ofInjective ι hι)
  have hprojι : Module.Projective R (LinearMap.range ι) :=
    Module.Projective.of_equiv (LinearEquiv.ofInjective ι hι)
  have hcoat : ∀ U, ∃ Mq : Submodule R (LinearMap.range ι), IsCoatom Mq ∧
      ∀ x : LinearMap.range ι, (x : E) ∈ bigRange (𝔐 U) → x ∈ Mq := fun U =>
    exists_coatom _ (not_le_bigRange hE (h0 U) (hadd U) (hmul U) (hJ U) (hone U)
      (Module.Finite.iff_fg.mp hfinι) hess)
  choose Mq hMq hMqk using hcoat
  have hsimple : ∀ U, IsSimpleModule R (LinearMap.range ι ⧸ Mq U) := fun U =>
    isSimpleModule_iff_isCoatom.mpr (hMq U)
  have hcls : ∀ U, ∃ c, IsOfClass c (LinearMap.range ι ⧸ Mq U) := fun U =>
    exists_isOfClass (hsimple U)
  choose cls hcls using hcls
  have hkill : ∀ U (x : LinearMap.range ι), (x : E) ∈ bigRange (𝔐 U) → (Mq U).mkQ x = 0 :=
    fun U x hx => (Submodule.Quotient.mk_eq_zero _).mpr (hMqk U x hx)
  have hinj : Function.Injective cls := by
    intro U W hUW
    by_contra hne
    obtain ⟨Z, hZU, hZW⟩ : ∃ Z, Z ∈ U ∧ Z ∉ W := by
      by_contra hcon
      push Not at hcon
      apply hne
      refine Ultrafilter.ext fun Z => ⟨hcon Z, fun hW => ?_⟩
      by_contra hU
      exact (Ultrafilter.compl_mem_iff_notMem.mp
        (hcon _ (Ultrafilter.compl_mem_iff_notMem.mpr hU))) hW
    obtain ⟨eU⟩ := hcls U
    obtain ⟨eW⟩ := hcls W
    rw [hUW] at eU
    let φ : (LinearMap.range ι ⧸ Mq U) ≃ₗ[R] (LinearMap.range ι ⧸ Mq W) := eU.trans eW.symm
    obtain ⟨D, D', hDD', hDinj, hD'inj⟩ := exists_split hcs hι (piZ hE Z)
    let g₀ : R →ₗ[R] (LinearMap.range ι ⧸ Mq U) := (Mq U).mkQ ∘ₗ ι.rangeRestrict
    have hg₀ : g₀ ≠ 0 := by
      have := hsimple U
      have := IsSimpleModule.nontrivial R (LinearMap.range ι ⧸ Mq U)
      obtain ⟨v, hv⟩ := exists_ne (0 : LinearMap.range ι ⧸ Mq U)
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ v
      obtain ⟨r, rfl⟩ := LinearMap.surjective_rangeRestrict ι y
      exact fun h => hv (LinearMap.congr_fun h r)
    rcases not_and_or.mp (fun h => hg₀ (eq_zero_of_isCompl hDD' g₀ h.1 h.2)) with h | h
    · obtain ⟨P, hPp, -, hPfix, ⟨eP⟩⟩ := exists_piece (piZ_mul_self Z) hDD' hDinj
      have hz := eq_zero_of_mul_mem hE ((Mq W).mkQ) (Submodule.mkQ_surjective _) (hkill W)
        (hnot W Z hZW) hPfix (φ.toLinearMap ∘ₗ g₀ ∘ₗ D.subtype ∘ₗ eP.symm.toLinearMap)
      refine h (LinearMap.ext fun d => ?_)
      have := LinearMap.congr_fun hz (eP d)
      simpa using this
    · obtain ⟨P, hPp, -, hPfix, ⟨eP⟩⟩ :=
        exists_piece (one_sub_mul_one_sub (piZ_mul_self Z)) hDD'.symm hD'inj
      have hz := eq_zero_of_mul_mem hE ((Mq U).mkQ) (Submodule.mkQ_surjective _) (hkill U)
        (hin U Z hZU) hPfix (g₀ ∘ₗ D'.subtype ∘ₗ eP.symm.toLinearMap)
      refine h (LinearMap.ext fun d => ?_)
      have := LinearMap.congr_fun hz (eP d)
      simpa using this
  exact absurd (Cardinal.mk_le_of_injective hinj)
    (not_le_of_gt (Cardinal.mk_lt_mk_ultrafilter (SimpleClass R)))


/-! ### The finite case -/

theorem list_sum_apply {α : Type*} (l : List α) (F : α → Module.End R E) (x : E) :
    (l.map F).sum x = (l.map fun p => F p x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- **The finite case of N&Y Lemma 7.28.**  If `R` is left CS and left Kasch with only finitely
many simple classes, then `E = E(R)` embeds in a finite product of injective hulls of simple
modules, so `soc(_R R)` is finitely generated and essential. -/
theorem p99_p101_of_finite (hE : Module.Injective R E) (hcs : P_110.left R)
    (hk : P_81.left R) {ι : R →ₗ[R] E} (hι : Function.Injective ι)
    (hess : IsEssential (LinearMap.range ι)) [Finite (SimpleClass R)] :
    P_99.left R ∧ P_101.left R := by
  classical
  have := Fintype.ofFinite (SimpleClass R)
  have hIT : ∀ c : SimpleClass R, ∃ (I : Ideal R) (T : Submodule R E), IsSimpleModule R I ∧
      IsSimpleModule R T ∧ IsOfClass c T ∧ ∀ w ∈ I, ι w ∈ T := fun c => by
    obtain ⟨I, hIs, hTs, hTc⟩ := exists_simple_map_of_class hk hι c
    exact ⟨I, _, hIs, hTs, hTc, fun w hw => ⟨w, hw, rfl⟩⟩
  choose I T hIs hTs hTc hIT using hIT
  obtain ⟨hl⟩ : Nonempty (∀ c, Hull (T c)) := ⟨fun c => (nonempty_hull hE (T c)).some⟩
  have hTle : ∀ c, ∀ T' ≤ T c, IsSimpleModule R T' → ClassIn {c} T' := fun c _ hle hs =>
    classIn_of_le_simple (hTs c) (hTc c) hs hle
  have hεrange : ∀ c, ∃ H : Submodule R E, HES H ∧ ∀ y, (hl c).proj y ∈ H := fun c =>
    ⟨(hl c).H, (hl c).hes (hes_of_isSimpleModule (hTs c)), (hl c).proj_mem⟩
  -- CS closures of the minimal left ideals, and their images `P c ≤ hull (T c)`
  have hD : ∀ c, ∃ D D' : Ideal R, IsCompl D D' ∧ IsEssentialIn (I c) D := fun c => by
    obtain ⟨D, ⟨D', h⟩, h'⟩ := hcs (I c) (isSimpleModule_iff_isAtom.mp (hIs c)).1
    exact ⟨D, D', h, h'⟩
  choose D D' hDD' hID using hD
  have hDinj : ∀ c, Function.Injective ((hl c).proj ∘ₗ ι ∘ₗ (D c).subtype) := fun c =>
    injective_of_isEssentialIn hι (hID c) fun w hw => (hl c).proj_eq_self ((hl c).ess.le (hIT c w hw))
  have hpiece := fun c => exists_piece (hl c).proj_mul_self (hDD' c) (hDinj c)
  choose P hPp hPf hPfix hPe using hpiece
  have hPne : ∀ c, P c ≠ ⊥ := by
    intro c hc
    obtain ⟨e⟩ := hPe c
    obtain ⟨w, hw, hw0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (isSimpleModule_iff_isAtom.mp (hIs c)).1
    have h1 := (Submodule.eq_bot_iff _).mp hc _ (e ⟨w, (hID c).le hw⟩).property
    have h2 : e ⟨w, (hID c).le hw⟩ = 0 := Subtype.ext h1
    rw [LinearEquiv.map_eq_zero_iff] at h2
    exact hw0 (congrArg Subtype.val h2)
  -- the right ideals `(1 - ε c) S + 𝒥`
  let 𝔐 : SimpleClass R → Set (Module.End R E) :=
    fun c => {x | ∃ y j, IsJ j ∧ x = (1 - (hl c).proj) * y + j}
  have h0 : ∀ c, (0 : Module.End R E) ∈ 𝔐 c := fun c => ⟨0, 0, isJ_zero, by simp⟩
  have hadd : ∀ c, ∀ a ∈ 𝔐 c, ∀ b ∈ 𝔐 c, a + b ∈ 𝔐 c := by
    rintro c _ ⟨y, j, hj, rfl⟩ _ ⟨y', j', hj', rfl⟩
    exact ⟨y + y', j + j', hj.add hj', by rw [mul_add]; abel⟩
  have hmul : ∀ c, ∀ a ∈ 𝔐 c, ∀ t : Module.End R E, a * t ∈ 𝔐 c := by
    rintro c _ ⟨y, j, hj, rfl⟩ t
    exact ⟨y * t, j * t, hj.mul_right t, by rw [add_mul, mul_assoc]⟩
  have hPnot : ∀ c, ¬ P c ≤ bigRange (𝔐 c) := by
    intro c hle
    have := hPp c
    obtain ⟨m, ⟨y, j, hj, rfl⟩, hm⟩ := exists_mem_eqOn hE (h0 c) (hadd c) (hmul c)
      (Module.Finite.iff_fg.mp (hPf c)) hle
    refine hPne c ((hj.mul_left (hl c).proj).eq_bot_of_eqOn fun x hx => ?_)
    have h1 := hm x hx
    have h2 := hPfix c x hx
    have h3 : (hl c).proj ((1 - (hl c).proj) (y x)) = 0 := by
      rw [LinearMap.sub_apply, one_apply_eq_self, map_sub,
        (hl c).proj_eq_self ((hl c).proj_mem _), sub_self]
    calc ((hl c).proj * j) x = (hl c).proj (((1 - (hl c).proj) * y + j) x) := by
          rw [LinearMap.add_apply, map_add, mul_apply_eq_comp, mul_apply_eq_comp, h3,
            zero_add]
      _ = x := by rw [h1, h2]
  have hcross : ∀ c c', c ≠ c' → ∀ t : Module.End R E, t * (hl c').proj ∈ 𝔐 c := by
    intro c c' hcc' t
    refine ⟨t * (hl c').proj, (hl c).proj * t * (hl c').proj, ?_, by noncomm_ring⟩
    refine isJ_of_test _ (fun T' hT' x hx => ?_) [(hl c').proj] ?_ ?_
    · by_contra hne
      have h1 : (hl c').proj x ≠ 0 := fun h => hne (by rw [mul_apply_eq_comp, h, map_zero])
      have hc' : ClassIn {c'} T' := (hl c').classIn_of_proj_ne_zero (hTle c') hT' hx h1
      have hy : (t * (hl c').proj) x ≠ 0 := fun h =>
        hne (by rw [mul_assoc, mul_apply_eq_comp, h, map_zero])
      obtain ⟨hs2, ⟨e2⟩⟩ := map_simple hT' (t * (hl c').proj) hx hy
      have hne' : (hl c).proj ((t * (hl c').proj) x) ≠ 0 := by
        rwa [mul_assoc, mul_apply_eq_comp] at hne
      have hc := ((hl c).classIn_of_proj_ne_zero (hTle c) hs2 ⟨x, hx, rfl⟩ hne').of_equiv e2.symm
      obtain ⟨d, hd, hdT⟩ := hc
      obtain ⟨d', hd', hdT'⟩ := hc'
      exact hcc' ((Set.mem_singleton_iff.mp hd).symm.trans
        ((hdT.unique hdT').trans (Set.mem_singleton_iff.mp hd')))
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      exact hεrange c'
    · intro x hx
      rw [mul_apply_eq_comp, hx _ List.mem_cons_self, map_zero]
  -- the two-sided ideal `𝒥 + ∑ S ε_c S`
  let Inew : Set (Module.End R E) :=
    {x | ∃ (l : List (Module.End R E × SimpleClass R × Module.End R E)) (j : Module.End R E),
      IsJ j ∧ x = j + (l.map fun p => p.1 * (hl p.2.1).proj * p.2.2).sum}
  have hI0 : (0 : Module.End R E) ∈ Inew := ⟨[], 0, isJ_zero, by simp⟩
  have hIadd : ∀ a ∈ Inew, ∀ b ∈ Inew, a + b ∈ Inew := by
    rintro _ ⟨l, j, hj, rfl⟩ _ ⟨l', j', hj', rfl⟩
    exact ⟨l ++ l', j + j', hj.add hj', by rw [List.map_append, List.sum_append]; abel⟩
  have hImul : ∀ a ∈ Inew, ∀ t : Module.End R E, a * t ∈ Inew := by
    rintro _ ⟨l, j, hj, rfl⟩ t
    refine ⟨l.map fun p => (p.1, p.2.1, p.2.2 * t), j * t, hj.mul_right t, ?_⟩
    rw [add_mul, List.map_map, ← List.sum_map_mul_right]
    simp [Function.comp_def, mul_assoc]
  have hIJ : ∀ j, IsJ j → j ∈ Inew := fun j hj => ⟨[], j, hj, by simp⟩
  have hIε : ∀ c (t : Module.End R E), t * (hl c).proj ∈ Inew := fun c t =>
    ⟨[(t, c, 1)], 0, isJ_zero, by simp⟩
  have hfinι : Module.Finite R (LinearMap.range ι) :=
    Module.Finite.equiv (LinearEquiv.ofInjective ι hι)
  have hprojι : Module.Projective R (LinearMap.range ι) :=
    Module.Projective.of_equiv (LinearEquiv.ofInjective ι hι)
  -- `1 ∈ 𝒥 + ∑ S ε_c S`, else there would be `n + 1` pairwise non-isomorphic simple modules
  have h1 : (1 : Module.End R E) ∈ Inew := by
    by_contra h1
    obtain ⟨Mn, hMn, hMnk⟩ := exists_coatom _ (not_le_bigRange hE hI0 hIadd hImul hIJ h1
      (Module.Finite.iff_fg.mp hfinι) hess)
    have hcoat : ∀ c, ∃ Mc : Submodule R (P c), IsCoatom Mc ∧
        ∀ x : P c, (x : E) ∈ bigRange (𝔐 c) → x ∈ Mc := fun c => by
      have := hPf c
      exact exists_coatom _ (hPnot c)
    choose Mc hMc hMck using hcoat
    have hsN := isSimpleModule_iff_isCoatom.mpr hMn
    have hsC : ∀ c, IsSimpleModule R (P c ⧸ Mc c) := fun c =>
      isSimpleModule_iff_isCoatom.mpr (hMc c)
    obtain ⟨cN, hcN⟩ := exists_isOfClass hsN
    choose cC hcC using fun c => exists_isOfClass (hsC c)
    have hpair : ∀ c c', c ≠ c' → cC c ≠ cC c' := by
      intro c c' hne heq
      obtain ⟨e1⟩ := hcC c
      obtain ⟨e2⟩ := hcC c'
      rw [heq] at e1
      have := hPp c'
      have := IsSimpleModule.nontrivial R (P c' ⧸ Mc c')
      exact comp_mkQ_ne_zero (e2.trans e1.symm) (eq_zero_of_mul_mem hE (Mc c).mkQ
        (Submodule.mkQ_surjective _)
        (fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr (hMck c x hx))
        (hcross c c' hne) (hPfix c') _)
    have hnew : ∀ c, cC c ≠ cN := by
      intro c heq
      obtain ⟨e1⟩ := hcC c
      obtain ⟨e2⟩ := hcN
      rw [heq] at e1
      have := hPp c
      have := IsSimpleModule.nontrivial R (P c ⧸ Mc c)
      exact comp_mkQ_ne_zero (e1.trans e2.symm) (eq_zero_of_mul_mem hE Mn.mkQ
        (Submodule.mkQ_surjective _)
        (fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr (hMnk x hx)) (hIε c) (hPfix c) _)
    let F : Option (SimpleClass R) → SimpleClass R := fun o => o.elim cN cC
    have hFinj : Function.Injective F := by
      rintro (_ | c) (_ | c') h
      · rfl
      · exact absurd h.symm (hnew c')
      · exact absurd h (hnew c)
      · by_contra hne
        exact hpair c c' (fun hcc => hne (congrArg some hcc)) h
    have := Fintype.card_le_of_injective F hFinj
    rw [Fintype.card_option] at this
    omega
  -- so `E` embeds in a finite product of hulls of simple modules
  obtain ⟨l, j, hj, hl1⟩ := h1
  let ψ : Module.End R E × SimpleClass R × Module.End R E → Module.End R E :=
    fun p => (hl p.2.1).proj * p.2.2
  have hker : ∀ x, (∀ p ∈ l, ψ p x = 0) → x = 0 := by
    intro x hx
    apply hj.eq_zero_of_apply_eq
    have h2 := LinearMap.congr_fun hl1 x
    rw [one_apply_eq_self, LinearMap.add_apply, list_sum_apply] at h2
    have hz : (l.map fun p => (p.1 * (hl p.2.1).proj * p.2.2) x).sum = 0 := by
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      have := hx p hp
      rw [mul_assoc, mul_apply_eq_comp]
      exact (congrArg p.1 this).trans (map_zero p.1)
    rw [hz, add_zero] at h2
    exact h2.symm
  have hfs : ∀ f ∈ l.map ψ, ∃ H : Submodule R E, HES H ∧ ∀ y, f y ∈ H := by
    intro f hf
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hf
    exact ⟨(hl p.2.1).H, (hl p.2.1).hes (hes_of_isSimpleModule (hTs p.2.1)),
      fun y => (hl p.2.1).proj_mem _⟩
  have hker' : ∀ x, (∀ f ∈ l.map ψ, f x = 0) → x = 0 := fun x hx =>
    hker x fun p hp => hx _ (List.mem_map_of_mem hp)
  refine ⟨?_, ?_⟩
  · -- finitely generated socle
    have hsoc : ∀ p : Module.End R E × SimpleClass R × Module.End R E,
        Ring.socle R ≤ Submodule.comap (ψ p ∘ₗ ι) (T p.2.1) := by
      intro p
      refine TauCeti.socle_le fun J hJ x hx => ?_
      have : IsSimpleModule R J := hJ
      change ψ p (ι x) ∈ T p.2.1
      by_cases h0 : ψ p (ι x) = 0
      · rw [h0]
        exact zero_mem _
      · have hJs : IsSimpleModule R (Submodule.map ι J) :=
          IsSimpleModule.congr (Submodule.equivMapOfInjective ι hι J).symm
        obtain ⟨hs, -⟩ := map_simple hJs (ψ p) ⟨x, hx, rfl⟩ h0
        have hle : (Submodule.map ι J).map (ψ p) ≤ (hl p.2.1).H := by
          rintro _ ⟨y, -, rfl⟩
          exact (hl p.2.1).proj_mem _
        exact (hl p.2.1).le_of_simple hs hle ⟨ι x, ⟨x, hx, rfl⟩, rfl⟩
    let G : Ring.socle R →ₗ[R] ((i : Fin l.length) → T (l.get i).2.1) :=
      LinearMap.pi fun i => LinearMap.codRestrict (T (l.get i).2.1)
        (ψ (l.get i) ∘ₗ ι ∘ₗ (Ring.socle R).subtype) (fun x => hsoc (l.get i) x.property)
    have hG : Function.Injective G := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have h' : ι x = 0 := hker _ fun p hp => by
        obtain ⟨i, rfl⟩ := List.get_of_mem hp
        have := congrArg (fun f => ((f i : T _) : E)) hx
        simpa [G] using this
      exact Subtype.ext (hι (h'.trans (map_zero ι).symm))
    have : ∀ i : Fin l.length, IsNoetherian R (T (l.get i).2.1) := fun i => by
      have := hTs (l.get i).2.1
      infer_instance
    have := isNoetherian_of_injective G hG
    exact Module.Finite.iff_fg.mp inferInstance
  · -- essential socle
    intro K hK
    have hX : Submodule.map ι K ≠ ⊥ := by
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
      exact (Submodule.ne_bot_iff _).mpr ⟨ι x, ⟨x, hx, rfl⟩, fun h => hx0 (hι (h.trans (map_zero ι).symm))⟩
    obtain ⟨T₀, hT₀, hT₀s⟩ := exists_simple_le_of_list (l.map ψ) hfs hker' hX
    have hT₀r : T₀ ≤ LinearMap.range ι := hT₀.trans (by rintro _ ⟨z, -, rfl⟩; exact ⟨z, rfl⟩)
    let J₀ : Ideal R := Submodule.comap ι T₀
    have hJ₀K : J₀ ≤ K := by
      have := Submodule.comap_mono (f := ι) hT₀
      rwa [Submodule.comap_map_eq_of_injective hι] at this
    have hJ₀s : IsSimpleModule R J₀ := by
      have e : J₀ ≃ₗ[R] T₀ := (Submodule.equivMapOfInjective ι hι J₀).trans
        (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_self hT₀r))
      exact IsSimpleModule.congr e
    have hJ₀ne : J₀ ≠ ⊥ := (isSimpleModule_iff_isAtom.mp hJ₀s).1
    intro hb
    refine hJ₀ne (eq_bot_iff.mpr ?_)
    rw [← hb]
    exact le_inf (TauCeti.le_socle hJ₀s) hJ₀K

/-- **Gómez Pardo–Guil Asensio (N&Y, *Quasi-Frobenius Rings*, Corollary 7.32), left-handed:**
a left CS, left Kasch ring has finitely generated essential left socle. -/
theorem p99_p101_left_of_cs_kasch {R : Type u} [Ring R] (hcs : P_110.left R)
    (hk : P_81.left R) : P_99.left R ∧ P_101.left R := by
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  have := finite_simpleClass hhull.injective_module hcs hk hhull.injective_map
    hhull.essential_range
  exact p99_p101_of_finite hhull.injective_module hcs hk hhull.injective_map hhull.essential_range

end CSKasch

end DartLean
