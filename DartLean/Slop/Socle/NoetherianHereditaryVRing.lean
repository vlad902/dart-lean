module

public import DartLean.Slop.Localization.GoldieQuotient
public import DartLean.Slop.Socle.VRingLeftNonsingular
public import DartLean.Slop.Socle.VRingSimpleInjective
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.RingProperties.P_70.Def

@[expose] public section

/-! # Left–right symmetry of the V-property for two-sided Noetherian hereditary rings

**Boyle–Goodearl, Theorem 5 (with Theorem 3)**: A. K. Boyle and K. R. Goodearl, *Rings over which
certain modules are injective*, Pacific J. Math. **58** (1975), no. 1, 43–53.  For a left and right
Noetherian, left and right hereditary ring `R`: `R` is a right V-ring iff it is a left V-ring.

Boyle–Goodearl obtain this from an `Ext¹(-, R)`-duality between finitely generated singular right
and left modules (their Lemma 1, via Cartan–Eilenberg and Sandomierski).  This file replaces the
homological duality by an elementwise one, generalizing `DartLean/Slop/Injectivity/PCIDuality.lean` from
domains to rings with a classical quotient ring.

## The duality (`orderIso`)

Let `ι : R → Q` be injective with every regular element of `R` a unit of `Q`, and let `R` satisfy
the left and right Ore conditions for regular elements.  For a regular `a` with inverse `w` in `Q`,
`L ↦ {y | L w y ⊆ R}` is an order anti-isomorphism from the left ideals containing `R a` onto the
right ideals containing `a R`, provided all those one-sided ideals are projective (two-sided
hereditary).  Hence, for regular `a`, `R ⧸ R a` (left) and `R ⧸ a R` (right) have anti-isomorphic
submodule lattices: Noetherian on one side gives Artinian on the other, and semisimplicity
transfers.

## The argument (right V ⟹ left V)

* Right V ⟹ `J(R) = 0` ⟹ semiprime; Goldie (`GoldieQuotient`) gives the Ore conditions on both
  sides, `Q`, and "essential left ideals contain regular elements".
* For regular `a`: `R ⧸ R a` is left Noetherian, so `R ⧸ a R` is right Artinian, hence (right V,
  zero radical) right semisimple; by the duality `R ⧸ R a` is left semisimple.  So `R ⧸ K` is
  semisimple for every essential left ideal `K`.
* Let `J` be a maximal left ideal; check Baer's criterion for `R ⧸ J` on essential left ideals
  `E` only (`baer_of_forall_isEssential`, complements).
  - `J` essential (singular simple module): `ker f` is essential in `R` (left nonsingularity),
    `R ⧸ ker f` is semisimple, so `f` extends (`baer_quotient_of_isEssential`).
  - `J` not essential: `R = J ⊕ N` with `N ≅ R ⧸ J` a minimal left ideal.  Using semiprimeness,
    Schur and the right Ore condition, every `y ∈ N` lies in `c R` for each regular `c`, so `c·` is
    onto `N`; with the left Ore condition `f` on `E ∋ c` is right multiplication by some `z ∈ N`
    (`baer_quotient_of_not_isEssential`).

This avoids Faith's structure theorem (Noetherian V-rings are products of simple rings) used by
Boyle–Goodearl.
-/

namespace DartLean
namespace NoetherianHereditaryVRing

universe u v

open MulOpposite nonZeroDivisors

theorem op_mem_nonZeroDivisors {R : Type u} [Ring R] {a : R} : op a ∈ Rᵐᵒᵖ⁰ ↔ a ∈ R⁰ := by
  simp only [mem_nonZeroDivisors_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => op_injective (h2 (op x) ?_), fun x hx => op_injective (h1 (op x) ?_)⟩
    · rw [← op_mul, hx, op_zero]
    · rw [← op_mul, hx, op_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have : x.unop * a = 0 := by simpa using congrArg unop hx
      simpa using congrArg op (h2 _ this)
    · have : a * x.unop = 0 := by simpa using congrArg unop hx
      simpa using congrArg op (h1 _ this)

/-- The **left Ore condition for regular elements**: `R⁰ x ∩ R c ≠ ∅` for regular `c`. -/
def RegLeftOre (R : Type u) [Ring R] : Prop :=
  ∀ x c : R, c ∈ R⁰ → ∃ s ∈ R⁰, ∃ t : R, s * x = t * c

section Hom

variable {R : Type u} [Ring R] {Q : Type v} [Ring Q] (ι : R →+* Q)
  (hu : ∀ c ∈ R⁰, IsUnit (ι c))
include hu

/-- A left-linear map on a left ideal containing a regular element is right multiplication by an
element of `Q`. -/
theorem exists_mul_eq_of_linearMap (hore : RegLeftOre R) (L : Ideal R) {c : R} (hcL : c ∈ L)
    (hc : c ∈ R⁰) (f : L →ₗ[R] R) : ∃ q : Q, ∀ x : L, ι (f x) = ι x * q := by
  refine ⟨Ring.inverse (ι c) * ι (f ⟨c, hcL⟩), fun x => ?_⟩
  obtain ⟨s, hs, t, hst⟩ := hore x c hc
  have h1 : f (s • x) = f (t • ⟨c, hcL⟩) := by
    congr 1; ext; simpa using hst
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ι s * ι (f x) = ι t * ι (f ⟨c, hcL⟩) := by simpa [map_mul] using congrArg ι h1
  have h3 : ι s * ι x = ι t * ι c := by simpa [map_mul] using congrArg ι hst
  apply (hu s hs).mul_left_cancel
  rw [h2, ← mul_assoc, h3, mul_assoc, Ring.mul_inverse_cancel_left _ _ (hu c hc)]

/-- **Reflexivity of projective left ideals containing a regular element** (dual basis). -/
theorem exists_mem_eq_of_forall_mul_mem (hore : RegLeftOre R) {L : Ideal R}
    [Module.Projective R L] {a : R} (haL : a ∈ L) (ha : a ∈ R⁰) (p : Q)
    (hp : ∀ q : Q, (∀ x ∈ L, ι x * q ∈ ι.range) → p * q ∈ ι.range) :
    ∃ y ∈ L, ι y = p := by
  classical
  obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := L)
  have hq : ∀ i : L, ∃ q : Q, ∀ x : L, ι (s x i) = ι x * q := fun i =>
    exists_mul_eq_of_linearMap ι hu hore L haL ha ((Finsupp.lapply i).comp s)
  choose q hq using hq
  have hmem : ∀ i, ∃ r : R, ι r = p * q i := fun i =>
    hp (q i) fun x hx => ⟨s ⟨x, hx⟩ i, hq i ⟨x, hx⟩⟩
  choose r hr using hmem
  set c : L := ⟨a, haL⟩
  have hc : (c : R) = ∑ i ∈ (s c).support, s c i * (i : R) := by
    have := congrArg Subtype.val (hs c)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
    rw [← this]
    simp
  have hone : ∑ i ∈ (s c).support, q i * ι (i : R) = 1 := by
    have h1 : ι a = ι a * ∑ i ∈ (s c).support, q i * ι (i : R) := by
      conv_lhs => rw [show a = (c : R) from rfl, hc]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hq i c, mul_assoc]
    exact (hu a ha).mul_left_cancel (by rw [mul_one]; exact h1.symm)
  refine ⟨∑ i ∈ (s c).support, r i * (i : R),
    Submodule.sum_mem _ fun i _ => L.mul_mem_left _ i.property, ?_⟩
  rw [map_sum]
  calc ∑ i ∈ (s c).support, ι (r i * (i : R))
      = p * ∑ i ∈ (s c).support, q i * ι (i : R) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hr, mul_assoc]
    _ = p := by rw [hone, mul_one]

end Hom

section Pairing

variable {R : Type u} [Ring R] {Q : Type v} [Ring Q] (ι : R →+* Q) (w : Q)

/-- The right ideal `{y | L w y ⊆ R}` attached to a left ideal `L`. -/
def Φ (L : Ideal R) : Ideal Rᵐᵒᵖ where
  carrier := {y | ∀ x ∈ L, ι x * w * ι y.unop ∈ ι.range}
  add_mem' {y₁ y₂} h₁ h₂ x hx := by
    simpa [mul_add] using add_mem (h₁ x hx) (h₂ x hx)
  zero_mem' x _ := by simp
  smul_mem' r y hy x hx := by
    obtain ⟨z, hz⟩ := hy x hx
    refine ⟨z * r.unop, ?_⟩
    simp [smul_eq_mul, map_mul, hz, mul_assoc]

/-- The left ideal `{x | x w K ⊆ R}` attached to a right ideal `K`. -/
def Ψ (K : Ideal Rᵐᵒᵖ) : Ideal R where
  carrier := {x | ∀ y ∈ K, ι x * w * ι y.unop ∈ ι.range}
  add_mem' {x₁ x₂} h₁ h₂ y hy := by
    simpa [add_mul] using add_mem (h₁ y hy) (h₂ y hy)
  zero_mem' y _ := by simp
  smul_mem' r x hx y hy := by
    obtain ⟨z, hz⟩ := hx y hy
    refine ⟨r * z, ?_⟩
    simp [smul_eq_mul, map_mul, hz, mul_assoc]

variable {ι w}

theorem le_Ψ_iff {L : Ideal R} {K : Ideal Rᵐᵒᵖ} : L ≤ Ψ ι w K ↔ K ≤ Φ ι w L :=
  ⟨fun h _ hy _ hx => h hx _ hy, fun h _ hx _ hy => h hy _ hx⟩

theorem Φ_antitone : Antitone (Φ ι w) := fun _ _ h _ hy x hx => hy x (h hx)

theorem Ψ_antitone : Antitone (Ψ ι w) := fun _ _ h _ hx y hy => hx y (h hy)

theorem le_Ψ_Φ (L : Ideal R) : L ≤ Ψ ι w (Φ ι w L) := le_Ψ_iff.2 le_rfl

theorem le_Φ_Ψ (K : Ideal Rᵐᵒᵖ) : K ≤ Φ ι w (Ψ ι w K) := le_Ψ_iff.1 le_rfl

theorem op_mem_Φ {a : R} (hwa : w * ι a = 1) (L : Ideal R) : op a ∈ Φ ι w L := by
  intro x _
  exact ⟨x, by simp [mul_assoc, hwa]⟩

theorem mem_Ψ_self {a : R} (haw : ι a * w = 1) (K : Ideal Rᵐᵒᵖ) : a ∈ Ψ ι w K := by
  intro y _
  exact ⟨y.unop, by simp [haw]⟩

/-- Closure on the left: a projective left ideal containing the regular `a` is closed. -/
theorem Ψ_Φ_le (hι : Function.Injective ι) (hu : ∀ c ∈ R⁰, IsUnit (ι c)) (hore : RegLeftOre R)
    {a : R} (ha : a ∈ R⁰) (hwa : w * ι a = 1) {L : Ideal R} [Module.Projective R L]
    (haL : a ∈ L) : Ψ ι w (Φ ι w L) ≤ L := by
  intro x hx
  obtain ⟨y, hyL, hy⟩ := exists_mem_eq_of_forall_mul_mem ι hu hore haL ha (ι x) fun q hq => by
    obtain ⟨y₀, hy₀⟩ := hq a haL
    have key : ∀ z : R, ι z * w * ι y₀ = ι z * q := fun z => by
      rw [hy₀, mul_assoc (ι z), ← mul_assoc w, hwa, one_mul]
    have hmem : op y₀ ∈ Φ ι w L := fun ℓ hℓ => by
      change ι ℓ * w * ι y₀ ∈ ι.range
      rw [key]; exact hq ℓ hℓ
    have := hx _ hmem
    change ι x * w * ι y₀ ∈ ι.range at this
    rwa [key] at this
  rwa [hι hy] at hyL

/-- Closure on the right: a projective right ideal containing the regular `a` is closed. -/
theorem Φ_Ψ_le (hι : Function.Injective ι) (hu : ∀ c ∈ R⁰, IsUnit (ι c))
    (hore : RegLeftOre Rᵐᵒᵖ) {a : R} (ha : a ∈ R⁰) (haw : ι a * w = 1) {K : Ideal Rᵐᵒᵖ}
    [Module.Projective Rᵐᵒᵖ K] (haK : op a ∈ K) : Φ ι w (Ψ ι w K) ≤ K := by
  intro y hy
  have hι' : Function.Injective (RingHom.op ι) := fun u v h =>
    unop_injective (hι (by simpa using congrArg unop h))
  have hu' : ∀ c ∈ Rᵐᵒᵖ⁰, IsUnit (RingHom.op ι c) := fun c hc =>
    (hu c.unop (op_mem_nonZeroDivisors.1 hc)).op
  obtain ⟨z, hzK, hz⟩ := exists_mem_eq_of_forall_mul_mem (RingHom.op ι) hu' hore haK
    (op_mem_nonZeroDivisors.2 ha) (op (ι y.unop)) fun q hq => by
    obtain ⟨x₀, hx₀⟩ := hq (op a) haK
    have hx₀' : ι x₀.unop = q.unop * ι a := by simpa using congrArg unop hx₀
    have key : ∀ k : R, ι x₀.unop * w * ι k = q.unop * ι k := fun k => by
      rw [hx₀', mul_assoc q.unop (ι a) w, haw, mul_one]
    have hmem : x₀.unop ∈ Ψ ι w K := by
      intro k hk
      obtain ⟨v, hv⟩ := hq k hk
      refine ⟨v.unop, ?_⟩
      have hv' : ι v.unop = q.unop * ι k.unop := by simpa using congrArg unop hv
      rw [hv', key]
    obtain ⟨v, hv⟩ := hy _ hmem
    refine ⟨op v, ?_⟩
    rw [key] at hv
    apply unop_injective
    simpa using hv
  have : z = y := by
    apply unop_injective
    apply hι
    simpa using congrArg unop hz
  rwa [this] at hzK

end Pairing

section Iso

variable {R : Type u} [Ring R] {Q : Type v} [Ring Q] {ι : R →+* Q} {w : Q}
  (hι : Function.Injective ι) (hu : ∀ c ∈ R⁰, IsUnit (ι c)) (hoL : RegLeftOre R)
  (hoR : RegLeftOre Rᵐᵒᵖ) {a : R} (ha : a ∈ R⁰) (hwa : w * ι a = 1) (haw : ι a * w = 1)
  (hL : ∀ L : Ideal R, Module.Projective R L)
  (hK : ∀ K : Ideal Rᵐᵒᵖ, Module.Projective Rᵐᵒᵖ K)

/-- **The duality.**  `L ↦ {y | L a⁻¹ y ⊆ R}` is an order anti-isomorphism from the left ideals
`⊇ R a` onto the right ideals `⊇ a R`, for a regular `a`, over a two-sided hereditary ring with
the Ore conditions for regular elements on both sides. -/
noncomputable def orderIso : Set.Ici (Ideal.span {a}) ≃o (Set.Ici (Ideal.span {op a}))ᵒᵈ where
  toFun L := OrderDual.toDual
    ⟨Φ ι w L, (Submodule.span_singleton_le_iff_mem _ _).2 (op_mem_Φ hwa _)⟩
  invFun K := ⟨Ψ ι w (OrderDual.ofDual K).val,
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_Ψ_self haw _)⟩
  left_inv L := by
    have haL : a ∈ (L : Ideal R) := (Submodule.span_singleton_le_iff_mem _ _).1 L.property
    have := hL L
    exact Subtype.ext (le_antisymm (Ψ_Φ_le hι hu hoL ha hwa haL) (le_Ψ_Φ _))
  right_inv K := by
    have haK : op a ∈ (OrderDual.ofDual K).val :=
      (Submodule.span_singleton_le_iff_mem _ _).1 (OrderDual.ofDual K).property
    have := hK (OrderDual.ofDual K).val
    exact congrArg OrderDual.toDual
      (Subtype.ext (le_antisymm (Φ_Ψ_le hι hu hoR ha haw haK) (le_Φ_Ψ _)))
  map_rel_iff' {L₁ L₂} := by
    change Φ ι w L₂ ≤ Φ ι w L₁ ↔ (L₁ : Ideal R) ≤ L₂
    refine ⟨fun h => ?_, fun h => Φ_antitone h⟩
    have haL : a ∈ (L₂ : Ideal R) := (Submodule.span_singleton_le_iff_mem _ _).1 L₂.property
    have := hL L₂
    exact (le_Ψ_Φ (L₁ : Ideal R)).trans ((Ψ_antitone h).trans (Ψ_Φ_le hι hu hoL ha hwa haL))

include hι hu hoL hoR ha hwa haw hL hK

/-- `R ⧸ a R` semisimple (right) ⟹ `R ⧸ R a` semisimple (left). -/
theorem isSemisimpleModule_of_op
    [IsSemisimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span {op a})] :
    IsSemisimpleModule R (R ⧸ Ideal.span {a}) := by
  have h1 : ComplementedLattice (Set.Ici (Ideal.span {op a})) :=
    (Submodule.comapMkQRelIso _).complementedLattice_iff.1 inferInstance
  have h2 : ComplementedLattice (Set.Ici (Ideal.span {a})) :=
    (orderIso hι hu hoL hoR ha hwa haw hL hK).complementedLattice_iff.2 inferInstance
  exact { toComplementedLattice := (Submodule.comapMkQRelIso _).complementedLattice_iff.2 h2 }

/-- `R ⧸ R a` Noetherian (left) ⟹ `R ⧸ a R` Artinian (right). -/
theorem isArtinian_op_of_isNoetherian [IsNoetherian R (R ⧸ Ideal.span {a})] :
    IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span {op a}) := by
  have h1 : WellFoundedGT (Set.Ici (Ideal.span {a})) :=
    (Submodule.comapMkQRelIso _).symm.strictMono.wellFoundedGT
  have h2 : WellFoundedGT (Set.Ici (Ideal.span {op a}))ᵒᵈ :=
    (orderIso hι hu hoL hoR ha hwa haw hL hK).symm.strictMono.wellFoundedGT
  have h3 : WellFoundedLT (Set.Ici (Ideal.span {op a})) := inferInstanceAs
    (WellFoundedGT (Set.Ici (Ideal.span {op a}))ᵒᵈ)
  exact (Submodule.comapMkQRelIso _).strictMono.wellFoundedLT

end Iso

section Baer

variable {R : Type u} [Ring R]

/-- **Baer's criterion on essential left ideals suffices**: extend a map on `L` by zero on a
complement `C` (`L ⊕ C` essential). -/
theorem baer_of_forall_isEssential {S : Type v} [AddCommGroup S] [Module R S]
    (h : ∀ E : Ideal R, IsEssential E → ∀ f : E →ₗ[R] S,
      ∃ g : R →ₗ[R] S, ∀ (x : R) (hx : x ∈ E), g x = f ⟨x, hx⟩) : Module.Baer R S := by
  intro L f
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential L
  let F : R →ₗ.[R] S := ⟨L, f⟩
  let G : R →ₗ.[R] S := ⟨C, 0⟩
  have hFG : ∀ (x : F.domain) (y : G.domain), (x : R) = y → F x = G y := by
    intro x y hxy
    have hx0 : (x : R) = 0 := by
      have hm : (x : R) ∈ L ⊓ C := ⟨x.property, hxy ▸ y.property⟩
      rw [hdisj.eq_bot] at hm
      exact hm
    have : x = 0 := Subtype.ext hx0
    rw [this, LinearPMap.map_zero]
    rfl
  obtain ⟨g, hg⟩ := h (F.sup G hFG).domain (by rw [LinearPMap.domain_sup]; exact hess)
    (F.sup G hFG).toFun
  refine ⟨g, fun x hx => ?_⟩
  rw [hg x (by rw [LinearPMap.domain_sup]; exact Submodule.mem_sup_left hx)]
  exact ((LinearPMap.left_le_sup F G hFG).2 (x := ⟨x, hx⟩) rfl).symm

/-- **Singular simple modules are injective** when `R ⧸ K` is semisimple for every essential
`K`: Baer's criterion on an essential `E`, where `ker f` is again essential. -/
theorem baer_quotient_of_isEssential (hns : IsLeftNonsingular R)
    (hss : ∀ K : Ideal R, IsEssential K → IsSemisimpleModule R (R ⧸ K))
    {J : Ideal R} (hJ : IsEssential J) : Module.Baer R (R ⧸ J) := by
  refine baer_of_forall_isEssential fun E hE f => ?_
  set K : Ideal R := (LinearMap.ker f).map E.subtype with hKdef
  have hmemK : ∀ (x : R) (hx : x ∈ E), x ∈ K ↔ f ⟨x, hx⟩ = 0 := by
    intro x hx
    constructor
    · rintro ⟨y, hy, hyx⟩
      have : y = ⟨x, hx⟩ := Subtype.ext hyx
      subst this
      exact hy
    · intro h0
      exact ⟨⟨x, hx⟩, h0, rfl⟩
  have hKess : IsEssential K := by
    intro N hN hcon
    obtain ⟨x, ⟨hxE, hxN⟩, hx0⟩ := (Submodule.ne_bot_iff _).1 (hE N hN)
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective J (f ⟨x, hxE⟩)
    have hA : IsEssential (Submodule.comap (LinearMap.toSpanSingleton R R r) J) := essential_comap _ hJ
    by_cases hall : ∀ s ∈ Submodule.comap (LinearMap.toSpanSingleton R R r) J, s * x = 0
    · exact hx0 (hns x (IsEssential.mono (fun s hs => mem_leftAnnihilator_singleton.2
        (hall s hs)) hA))
    · push Not at hall
      obtain ⟨s, hs, hsx⟩ := hall
      have hsxE : s * x ∈ E := E.smul_mem s hxE
      have hmem : s * x ∈ K ⊓ N := by
        refine ⟨(hmemK _ hsxE).2 ?_, N.smul_mem s hxN⟩
        have h1 : (⟨s * x, hsxE⟩ : E) = s • ⟨x, hxE⟩ := rfl
        rw [h1, map_smul, ← hr, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        simpa using hs
      rw [hcon] at hmem
      exact hsx hmem
  have := hss K hKess
  let ψ : E →ₗ[R] R ⧸ K := K.mkQ ∘ₗ E.subtype
  have hker : LinearMap.ker ψ ≤ LinearMap.ker f := by
    intro x hx
    have : (x : R) ∈ K := by
      simpa [ψ, Submodule.Quotient.mk_eq_zero] using hx
    exact (hmemK x x.property).1 this
  let f' : LinearMap.range ψ →ₗ[R] R ⧸ J :=
    (LinearMap.ker ψ).liftQ f hker ∘ₗ ψ.quotKerEquivRange.symm.toLinearMap
  obtain ⟨h, hh⟩ := IsSemisimpleModule.extension_property (LinearMap.range ψ).subtype
    Subtype.val_injective f'
  refine ⟨h ∘ₗ K.mkQ, fun x hx => ?_⟩
  have h1 := congrArg (fun t => t ⟨ψ ⟨x, hx⟩, LinearMap.mem_range_self ψ _⟩) hh
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at h1
  change h (ψ ⟨x, hx⟩) = f ⟨x, hx⟩
  rw [h1]
  simp only [f', LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

/-- A minimal left ideal `N` complementing `J` (so `R = J ⊕ N`, `e ∈ N` the `N`-component of
`1`) has `n e = n` for all `n ∈ N`. -/
theorem mul_eq_self_of_isCompl {J N : Ideal R} (hc : IsCompl J N) {j e : R} (hj : j ∈ J)
    (he : e ∈ N) (h1 : j + e = 1) {n : R} (hn : n ∈ N) : n * e = n := by
  have hnj : n * j ∈ J := J.smul_mem n hj
  have hnj' : n * j ∈ N := by
    have : n * j = n - n * e := by
      have h2 := congrArg (n * ·) h1
      simp only [mul_add, mul_one] at h2
      exact eq_sub_of_add_eq h2
    rw [this]
    exact sub_mem hn (N.smul_mem n he)
  have : n * j = 0 := by
    have hm : n * j ∈ J ⊓ N := ⟨hnj, hnj'⟩
    rw [hc.inf_eq_bot] at hm
    exact hm
  calc n * e = n * j + n * e := by rw [this, zero_add]
    _ = n := by rw [← mul_add, h1, mul_one]

/-- **Semiprime + Schur**: in a minimal left ideal `N = R e` of a semiprime ring, `y ∈ (y s) R`
whenever `y s ≠ 0`. -/
theorem mem_mul_right_of_isSimple (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    {N : Ideal R} [IsSimpleModule R N] {e : R} (he : e ∈ N)
    (hNe : ∀ n ∈ N, n * e = n) {y s : R} (hy : y ∈ N) (hys : y * s ≠ 0) :
    ∃ u : R, y = y * s * u := by
  -- some `r` with `y s r e ≠ 0`
  obtain ⟨r, hr⟩ : ∃ r : R, y * s * r * e ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hys (hsemi _ fun r => ?_)
    calc y * s * r * (y * s) = y * s * r * (y * e * s) := by rw [hNe y hy]
      _ = y * s * (r * y) * e * s := by noncomm_ring
      _ = 0 := by rw [hcon, zero_mul]
  -- right multiplication by `s r e` is an endomorphism of `N`
  let ρ : N →ₗ[R] N :=
    { toFun := fun n => ⟨n * (s * r * e), by
        rw [← mul_assoc, ← mul_assoc]; exact N.smul_mem _ he⟩
      map_add' := fun x y => Subtype.ext (add_mul _ _ _)
      map_smul' := fun c x => Subtype.ext (by simp [smul_eq_mul, mul_assoc]) }
  have hρy : ρ ⟨y, hy⟩ ≠ 0 := fun h0 => hr (by
    have := congrArg Subtype.val h0
    simpa [ρ, mul_assoc] using this)
  have hρ : ρ ≠ 0 := fun h0 => hρy (by rw [h0]; rfl)
  let σ := (LinearEquiv.ofBijective ρ (LinearMap.bijective_of_ne_zero hρ)).symm
  set w : R := (σ ⟨e, he⟩ : R)
  have hσ : ∀ n : N, (σ n : R) = n * w := fun n => by
    have : n = (n : R) • (⟨e, he⟩ : N) := Subtype.ext (by simp [hNe n n.property])
    conv_lhs => rw [this, map_smul]
    rfl
  refine ⟨r * e * w, ?_⟩
  have := congrArg Subtype.val ((LinearEquiv.ofBijective ρ
    (LinearMap.bijective_of_ne_zero hρ)).symm_apply_apply ⟨y, hy⟩)
  change (σ (ρ ⟨y, hy⟩) : R) = y at this
  rw [hσ] at this
  nth_rewrite 1 [← this]
  simp [ρ, mul_assoc]

/-- **Nonsingular simple modules are injective.**  If the maximal left ideal `J` is not
essential, `R ⧸ J ≅ N` with `R = J ⊕ N`; every regular `c` acts surjectively on `N` (right Ore +
semiprime) and injectively, and the left Ore condition turns Baer's criterion on an essential
`E ∋ c` into right multiplication. -/
theorem baer_quotient_of_not_isEssential (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hoL : RegLeftOre R) (hoR : RegLeftOre Rᵐᵒᵖ)
    (hgoldie : ∀ E : Ideal R, IsEssential E → ∃ a ∈ E, a ∈ R⁰)
    {J : Ideal R} (hJmax : J.IsMaximal) (hJ : ¬ IsEssential J) : Module.Baer R (R ⧸ J) := by
  -- the complement `N`
  obtain ⟨N, hN0, hJN⟩ : ∃ N : Ideal R, N ≠ ⊥ ∧ J ⊓ N = ⊥ := by
    by_contra hcon
    push Not at hcon
    exact hJ fun N hN => hcon N hN
  have hsup : J ⊔ N = ⊤ := hJmax.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hN0 (by
      have hNJ : N ≤ J := h ▸ le_sup_right
      exact le_bot_iff.1 (hJN ▸ le_inf hNJ le_rfl)))
  have hc : IsCompl J N := ⟨disjoint_iff.2 hJN, codisjoint_iff.2 hsup⟩
  obtain ⟨j, hj, e, he, h1⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : (1 : R) ∈ J ⊔ N)
  have hNe : ∀ n ∈ N, n * e = n := fun n hn => mul_eq_self_of_isCompl hc hj he h1 hn
  let eqv : (R ⧸ J) ≃ₗ[R] N := Submodule.quotientEquivOfIsCompl J N hc
  have : IsSimpleModule R (R ⧸ J) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hJmax)
  have : IsSimpleModule R N := IsSimpleModule.congr eqv.symm
  -- every regular `c` acts surjectively on `N`
  have hdiv : ∀ c ∈ R⁰, ∀ y ∈ N, ∃ z ∈ N, c * z = y := by
    intro c hc y hy
    by_cases hy0 : y = 0
    · exact ⟨0, N.zero_mem, by simp [hy0]⟩
    obtain ⟨s, hs, t, hst⟩ := hoR (op y) (op c) (op_mem_nonZeroDivisors.2 hc)
    have hst' : y * s.unop = c * t.unop := by simpa using congrArg unop hst
    have hs' : s.unop ∈ R⁰ := op_mem_nonZeroDivisors.1 hs
    have hys : y * s.unop ≠ 0 := fun h0 => hy0 ((mem_nonZeroDivisors_iff.1 hs').2 y h0)
    obtain ⟨u, hu⟩ := mem_mul_right_of_isSimple hsemi he hNe hy hys
    refine ⟨t.unop * u * e, N.smul_mem _ he, ?_⟩
    calc c * (t.unop * u * e) = c * t.unop * u * e := by noncomm_ring
      _ = y * s.unop * u * e := by rw [hst']
      _ = y := by rw [← hu, hNe y hy]
  have hbN : Module.Baer R N := baer_of_forall_isEssential fun E hE f => by
    obtain ⟨c, hcE, hc⟩ := hgoldie E hE
    obtain ⟨z, hzN, hz⟩ := hdiv c hc _ (f ⟨c, hcE⟩).property
    refine ⟨LinearMap.toSpanSingleton R N ⟨z, hzN⟩, fun x hx => ?_⟩
    obtain ⟨s, hs, t, hst⟩ := hoL x c hc
    have h1 : f (s • ⟨x, hx⟩) = f (t • ⟨c, hcE⟩) := by
      congr 1; ext; simpa using hst
    rw [map_smul, map_smul] at h1
    have h2 : s * (f ⟨x, hx⟩ : R) = s * (x * z) := by
      have := congrArg Subtype.val h1
      simp only [Submodule.coe_smul, smul_eq_mul] at this
      rw [this, ← hz, ← mul_assoc, ← mul_assoc, hst]
    apply Subtype.ext
    simp only [LinearMap.toSpanSingleton_apply, Submodule.coe_smul, smul_eq_mul]
    exact (sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hs).1 _ (by rw [mul_sub, h2, sub_self]))).symm
  intro I g
  obtain ⟨h, hh⟩ := hbN I (eqv.toLinearMap ∘ₗ g)
  refine ⟨eqv.symm.toLinearMap ∘ₗ h, fun x hx => ?_⟩
  simp [hh x hx]

end Baer

section Main

variable {R : Type u} [Ring R]

/-- A right V-ring is semiprime (its Jacobson radical vanishes). -/
theorem semiprime_of_P_75_right (hV : P_75.right R) (a : R) (ha : ∀ r : R, a * r * a = 0) :
    a = 0 := by
  have hJ : Ring.jacobson Rᵐᵒᵖ = ⊥ := hV Rᵐᵒᵖ
  have := Goldie.semiprime_of_jacobson_eq_bot hJ (op a) fun r => by
    have : a * r.unop * a = 0 := ha _
    apply unop_injective
    simpa [mul_assoc] using this
  simpa using congrArg unop this

/-- **Boyle–Goodearl, Theorem 5 (a ⟹ b), with Theorem 3**: a left and right Noetherian, left and
right hereditary right V-ring is a left V-ring. -/
theorem P_75_left_of_P_75_right [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hHL : P_70.left R) (hHR : P_70.right R) (hV : P_75.right R) : P_75.left R := by
  have hsemi := semiprime_of_P_75_right hV
  have hsemiop : ∀ a : Rᵐᵒᵖ, (∀ r : Rᵐᵒᵖ, a * r * a = 0) → a = 0 := fun a ha => by
    have : a.unop = 0 := hsemi a.unop fun r => by
      have := congrArg unop (ha (op r))
      simpa [mul_assoc] using this
    simpa using congrArg op this
  let : OreLocalization.OreSet R⁰ := GoldieQuotient.oreSet hsemi
  have hoL : RegLeftOre R := fun x c hc => by
    obtain ⟨u, v, h⟩ := GoldieQuotient.exists_ore_of_isNoetherianRing hsemi x ⟨c, hc⟩
    exact ⟨u, u.property, v, h⟩
  have hoR : RegLeftOre Rᵐᵒᵖ := fun x c hc => by
    obtain ⟨u, v, h⟩ := GoldieQuotient.exists_ore_of_isNoetherianRing hsemiop x ⟨c, hc⟩
    exact ⟨u, u.property, v, h⟩
  have hgoldie : ∀ E : Ideal R, IsEssential E → ∃ a ∈ E, a ∈ R⁰ := fun E hE =>
    Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsemi inferInstance hE
  have hssa : ∀ a ∈ R⁰, IsSemisimpleModule R (R ⧸ Ideal.span {a}) := by
    intro a ha
    have hι := GoldieQuotient.ι_injective (B := R)
    have hu : ∀ c ∈ R⁰, IsUnit (GoldieQuotient.ι (B := R) c) := fun c hc =>
      GoldieQuotient.isUnit_ι ⟨c, hc⟩
    have hwa := Ring.inverse_mul_cancel _ (hu a ha)
    have haw := Ring.mul_inverse_cancel _ (hu a ha)
    have : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span {op a}) :=
      isArtinian_op_of_isNoetherian hι hu hoL hoR ha hwa haw hHL hHR
    have : IsSemisimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span {op a}) :=
      (IsArtinian.isSemisimpleModule_iff_jacobson _ _).2 (hV _)
    exact isSemisimpleModule_of_op hι hu hoL hoR ha hwa haw hHL hHR
  have hss : ∀ K : Ideal R, IsEssential K → IsSemisimpleModule R (R ⧸ K) := by
    intro K hK
    obtain ⟨a, haK, ha⟩ := hgoldie K hK
    have := hssa a ha
    refine IsSemisimpleModule.of_surjective
      (Submodule.factor ((Submodule.span_singleton_le_iff_mem _ _).2 haK)) fun y => ?_
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective K y
    exact ⟨Submodule.Quotient.mk r, rfl⟩
  have hns : IsLeftNonsingular R := isLeftNonsingular_of_P_75_right hV
  intro M _ _
  refine sInf_coatoms_eq_bot_of_baer_quotient (fun J hJ => ?_) M
  by_cases hess : IsEssential J
  · exact baer_quotient_of_isEssential hns hss hess
  · exact baer_quotient_of_not_isEssential hsemi hoL hoR hgoldie hJ hess

/-- **Boyle–Goodearl, Theorem 5**, for two-sided Noetherian, two-sided hereditary rings: right
V-ring ⟺ left V-ring. -/
theorem P_75_right_iff_left [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hHL : P_70.left R) (hHR : P_70.right R) : P_75.right R ↔ P_75.left R := by
  refine ⟨P_75_left_of_P_75_right hHL hHR, fun h => ?_⟩
  have : IsNoetherianRing Rᵐᵒᵖᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R)
  exact P_75_left_of_P_75_right (R := Rᵐᵒᵖ) hHR ((RingProperty.left_iff_right_op R).1 hHL)
    ((RingProperty.left_iff_right_op R).1 h)

end Main

end NoetherianHereditaryVRing
end DartLean
