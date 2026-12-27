module

public import DartLean.Slop.Injectivity.PCI
public import DartLean.Slop.Modules.Semihereditary
public import DartLean.Slop.Localization.GoldieQuotient
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.RingProperties.P_75.Def

@[expose] public section

/-! # Left–right duality of cyclic torsion modules over a hereditary Ore domain

For a domain `R` embedded in a division ring `D` and a nonzero `a : R`, the **pairing**
`(x, y) ↦ x a⁻¹ y` (`x ∈ L` a left ideal, `y ∈ K` a right ideal, product in `D`, required to lie
in `R`) is an antitone Galois connection between left ideals `L ⊇ R a` and right ideals
`K ⊇ a R` (`le_Ψ_iff`).  Its two closure operators are the identity on **projective** one-sided
ideals (`Ψ_Φ_le`, `Φ_Ψ_le`): this is the dual-basis argument "every `f : L → R` is right
multiplication by some `q ∈ D`" (`exists_mul_eq_of_linearMap`, needs the left Ore condition)
plus `∑ qᵢ xᵢ = 1` (`exists_mem_eq_of_forall_mul_mem`).

So over a left- and right-hereditary left- and right-Ore domain the lattice of submodules of the
left module `R ⧸ R a` is **anti-isomorphic** to that of the right module `R ⧸ a R`
(`orderIso`).  This is the elementwise content of the Ext-duality of Boyle 1974, Lemma 3 /
Cozzens–Faith 2.32 for *cyclic* torsion modules, without `Ext`, `Tor` or a quotient ring beyond an
arbitrary division ring `D ⊇ R`.  Consequences:

* `isSemisimpleModule_of_op` — `R ⧸ a R` semisimple ⟹ `R ⧸ R a` semisimple;
* `isArtinian_op_of_isNoetherian` — `R ⧸ R a` Noetherian ⟹ `R ⧸ a R` Artinian;
* `isLeftPCIRing_of_forall_isSemisimpleModule` — all `R ⧸ R a` semisimple ⟹ left PCI;
* `isNoetherianRing_of_isLeftPCIRing_op` — Cozzens–Faith 6.25 (left Ore + right PCI domain ⟹
  left Noetherian), via Small's theorem;
* `isLeftPCIRing_of_isLeftPCIRing_op` — **Boyle's theorem** in the strengthened form
  "left Ore + right PCI ⟹ left PCI";
* `isLeftPCIRing_op_iff` — two-sided Noetherian domain: right PCI ⟺ right hereditary ∧ right V
  (Boyle 1974 Thm 4 / Cor. 10; Cozzens–Faith 6.26; entry T_100198).
-/

namespace DartLean
namespace PCIDuality

universe u v

open MulOpposite

/-- The **left Ore condition** for a domain, elementwise: `R x ∩ R c ≠ 0` for `c ≠ 0`. -/
def LeftOre (R : Type u) [Ring R] : Prop :=
  ∀ x c : R, c ≠ 0 → ∃ s t : R, s ≠ 0 ∧ s * x = t * c

theorem leftOre_of_oreSet {R : Type u} [Ring R] [IsDomain R]
    (h : OreLocalization.OreSet (nonZeroDivisors R)) : LeftOre R := by
  intro x c hc
  let c' : nonZeroDivisors R := ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩
  refine ⟨OreLocalization.oreDenom x c', OreLocalization.oreNum x c', ?_,
    OreLocalization.ore_eq x c'⟩
  exact nonZeroDivisors.coe_ne_zero _

theorem leftOre_of_P_94_left {R : Type u} [Ring R] [IsDomain R] (h : P_94.left R) :
    LeftOre R :=
  let ⟨i⟩ := h; leftOre_of_oreSet i

theorem leftOre_of_isNoetherianRing {R : Type u} [Ring R] [IsDomain R] [IsNoetherianRing R] :
    LeftOre R := by
  intro x c hc
  obtain ⟨s, t, hst⟩ := GoldieQuotient.exists_ore_of_isNoetherianRing (B := R)
    (fun a ha => by simpa using (mul_self_eq_zero.mp (by simpa using ha 1))) x
    ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩
  exact ⟨s, t, nonZeroDivisors.coe_ne_zero _, hst⟩

section Hom

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] (ι : R →+* D)
  (hι : Function.Injective ι)
include hι

/-- Over a left Ore domain inside a division ring `D`, every left-linear `f : L → R` on a left
ideal is right multiplication by an element of `D`. -/
theorem exists_mul_eq_of_linearMap [NoZeroDivisors R] (hore : LeftOre R) (L : Ideal R)
    (f : L →ₗ[R] R) : ∃ q : D, ∀ x : L, ι (f x) = ι x * q := by
  by_cases hL : ∃ c : L, (c : R) ≠ 0
  · obtain ⟨c, hc⟩ := hL
    refine ⟨(ι c)⁻¹ * ι (f c), fun x => ?_⟩
    obtain ⟨s, t, hs, hst⟩ := hore x c hc
    have h1 : f (s • x) = f (t • c) := by
      congr 1; ext; simpa using hst
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    have hιs : ι s ≠ 0 := (map_ne_zero_iff ι hι).2 hs
    have hιc : ι (c : R) ≠ 0 := (map_ne_zero_iff ι hι).2 hc
    have h2 : ι s * ι (f x) = ι t * ι (f c) := by simpa [map_mul] using congrArg ι h1
    have h3 : ι s * ι x = ι t * ι c := by simpa [map_mul] using congrArg ι hst
    calc ι (f x) = (ι s)⁻¹ * (ι s * ι (f x)) := by rw [inv_mul_cancel_left₀ hιs]
      _ = (ι s)⁻¹ * (ι t * ι c * ((ι c)⁻¹ * ι (f c))) := by
          rw [h2, mul_assoc (ι t), mul_inv_cancel_left₀ hιc]
      _ = (ι s)⁻¹ * (ι s * ι x) * ((ι c)⁻¹ * ι (f c)) := by rw [h3]; simp only [mul_assoc]
      _ = ι x * ((ι c)⁻¹ * ι (f c)) := by rw [inv_mul_cancel_left₀ hιs]
  · push Not at hL
    refine ⟨0, fun x => ?_⟩
    have hx : x = 0 := Subtype.ext (hL x)
    simp [hx]

/-- **Reflexivity of projective left ideals.**  If `L ≠ 0` is a projective left ideal of a left
Ore domain `R ⊆ D` and `p ∈ D` satisfies `p q ∈ R` for every `q ∈ D` with `L q ⊆ R`, then
`p ∈ L`.  (Dual basis: `fᵢ = (· qᵢ)` and `∑ qᵢ xᵢ = 1`.) -/
theorem exists_mem_eq_of_forall_mul_mem [IsDomain R] (hore : LeftOre R) {L : Ideal R}
    [Module.Projective R L] {a : R} (haL : a ∈ L) (ha : a ≠ 0) (p : D)
    (hp : ∀ q : D, (∀ x ∈ L, ι x * q ∈ ι.range) → p * q ∈ ι.range) :
    ∃ y ∈ L, ι y = p := by
  classical
  obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := L)
  have hq : ∀ i : L, ∃ q : D, ∀ x : L, ι (s x i) = ι x * q := fun i =>
    exists_mul_eq_of_linearMap ι hι hore L ((FunLike.evalLinearMap R (L →₀ R) i).comp s)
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
    have hιa : ι a ≠ 0 := (map_ne_zero_iff ι hι).2 ha
    have := congrArg ((ι a)⁻¹ * ·) h1
    simp only [inv_mul_cancel_left₀ hιa, inv_mul_cancel₀ hιa] at this
    exact this.symm
  refine ⟨∑ i ∈ (s c).support, r i * (i : R),
    Ideal.sum_mem _ fun i _ => L.mul_mem_left _ i.property, ?_⟩
  rw [map_sum]
  calc ∑ i ∈ (s c).support, ι (r i * (i : R))
      = p * ∑ i ∈ (s c).support, q i * ι (i : R) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hr, mul_assoc]
    _ = p := by rw [hone, mul_one]

end Hom


section Pairing

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] (ι : R →+* D) (a : R)

/-- The right ideal `{y | L a⁻¹ y ⊆ R}` attached to a left ideal `L` (inside `D`). -/
def Φ (L : Ideal R) : Ideal Rᵐᵒᵖ where
  carrier := {y | ∀ x ∈ L, ι x * (ι a)⁻¹ * ι y.unop ∈ ι.range}
  add_mem' {y₁ y₂} h₁ h₂ x hx := by
    simpa [mul_add] using add_mem (h₁ x hx) (h₂ x hx)
  zero_mem' x _ := by simp
  smul_mem' r y hy x hx := by
    obtain ⟨z, hz⟩ := hy x hx
    refine ⟨z * r.unop, ?_⟩
    simp [smul_eq_mul, map_mul, hz, mul_assoc]

/-- The left ideal `{x | x a⁻¹ K ⊆ R}` attached to a right ideal `K` (inside `D`). -/
def Ψ (K : Ideal Rᵐᵒᵖ) : Ideal R where
  carrier := {x | ∀ y ∈ K, ι x * (ι a)⁻¹ * ι y.unop ∈ ι.range}
  add_mem' {x₁ x₂} h₁ h₂ y hy := by
    simpa [add_mul] using add_mem (h₁ y hy) (h₂ y hy)
  zero_mem' y _ := by simp
  smul_mem' r x hx y hy := by
    obtain ⟨z, hz⟩ := hx y hy
    refine ⟨r * z, ?_⟩
    simp [smul_eq_mul, map_mul, hz, mul_assoc]

variable {ι a}

theorem mem_Φ {L : Ideal R} {y : Rᵐᵒᵖ} :
    y ∈ Φ ι a L ↔ ∀ x ∈ L, ι x * (ι a)⁻¹ * ι y.unop ∈ ι.range := Iff.rfl

theorem mem_Ψ {K : Ideal Rᵐᵒᵖ} {x : R} :
    x ∈ Ψ ι a K ↔ ∀ y ∈ K, ι x * (ι a)⁻¹ * ι y.unop ∈ ι.range := Iff.rfl

/-- The pairing is an antitone Galois connection. -/
theorem le_Ψ_iff {L : Ideal R} {K : Ideal Rᵐᵒᵖ} : L ≤ Ψ ι a K ↔ K ≤ Φ ι a L :=
  ⟨fun h _ hy _ hx => h hx _ hy, fun h _ hx _ hy => h hy _ hx⟩

theorem Φ_antitone : Antitone (Φ ι a) := fun _ _ h _ hy x hx => hy x (h hx)

theorem Ψ_antitone : Antitone (Ψ ι a) := fun _ _ h _ hx y hy => hx y (h hy)

theorem le_Ψ_Φ (L : Ideal R) : L ≤ Ψ ι a (Φ ι a L) := le_Ψ_iff.2 le_rfl

theorem le_Φ_Ψ (K : Ideal Rᵐᵒᵖ) : K ≤ Φ ι a (Ψ ι a K) := le_Ψ_iff.1 le_rfl

theorem op_mem_Φ (hι : Function.Injective ι) (ha : a ≠ 0) (L : Ideal R) : op a ∈ Φ ι a L := by
  intro x _
  refine ⟨x, ?_⟩
  simp [inv_mul_cancel_right₀ ((map_ne_zero_iff ι hι).2 ha)]

theorem mem_Ψ_self (hι : Function.Injective ι) (ha : a ≠ 0) (K : Ideal Rᵐᵒᵖ) : a ∈ Ψ ι a K := by
  intro y _
  refine ⟨y.unop, ?_⟩
  simp [mul_inv_cancel₀ ((map_ne_zero_iff ι hι).2 ha)]

/-- Closure on the left: a projective left ideal `L ∋ a` is `Φ`-`Ψ`-closed. -/
theorem Ψ_Φ_le [IsDomain R] (hι : Function.Injective ι) (hore : LeftOre R) (ha : a ≠ 0)
    {L : Ideal R} [Module.Projective R L] (haL : a ∈ L) : Ψ ι a (Φ ι a L) ≤ L := by
  intro x hx
  obtain ⟨y, hyL, hy⟩ := exists_mem_eq_of_forall_mul_mem ι hι hore haL ha (ι x) fun q hq => by
    obtain ⟨y₀, hy₀⟩ := hq a haL
    have hmem : op y₀ ∈ Φ ι a L := by
      intro ℓ hℓ
      simpa [hy₀, ← mul_assoc, inv_mul_cancel_right₀ ((map_ne_zero_iff ι hι).2 ha)] using hq ℓ hℓ
    simpa [hy₀, ← mul_assoc, inv_mul_cancel_right₀ ((map_ne_zero_iff ι hι).2 ha)] using hx _ hmem
  rwa [hι hy] at hyL

/-- Closure on the right: a projective right ideal `K ∋ a` is `Ψ`-`Φ`-closed. -/
theorem Φ_Ψ_le [IsDomain R] (hι : Function.Injective ι) (hore : LeftOre Rᵐᵒᵖ) (ha : a ≠ 0)
    {K : Ideal Rᵐᵒᵖ} [Module.Projective Rᵐᵒᵖ K] (haK : op a ∈ K) : Φ ι a (Ψ ι a K) ≤ K := by
  intro y hy
  have hι' : Function.Injective (RingHom.op ι) := fun u v h =>
    unop_injective (hι (by simpa using congrArg unop h))
  have ha' : op a ≠ 0 := by simpa using ha
  obtain ⟨z, hzK, hz⟩ := exists_mem_eq_of_forall_mul_mem (RingHom.op ι) hι' hore haK ha'
    (op (ι y.unop)) fun q hq => by
    obtain ⟨x₀, hx₀⟩ := hq (op a) haK
    have hx₀' : ι x₀.unop = q.unop * ι a := by simpa using congrArg unop hx₀
    have hmem : x₀.unop ∈ Ψ ι a K := by
      intro k hk
      obtain ⟨w, hw⟩ := hq k hk
      refine ⟨w.unop, ?_⟩
      have hw' : ι w.unop = q.unop * ι k.unop := by simpa using congrArg unop hw
      rw [hw', hx₀', mul_inv_cancel_right₀ ((map_ne_zero_iff ι hι).2 ha)]
    obtain ⟨w, hw⟩ := hy _ hmem
    refine ⟨op w, ?_⟩
    rw [hx₀', mul_inv_cancel_right₀ ((map_ne_zero_iff ι hι).2 ha)] at hw
    apply unop_injective
    simpa using hw
  have : z = y := by
    apply unop_injective
    apply hι
    simpa using congrArg unop hz
  rwa [this] at hzK

end Pairing

section Iso

variable {R : Type u} [Ring R] [IsDomain R] {D : Type v} [DivisionRing D] {ι : R →+* D}
  (hι : Function.Injective ι) (hoL : LeftOre R) (hoR : LeftOre Rᵐᵒᵖ) {a : R} (ha : a ≠ 0)
  (hL : ∀ L : Ideal R, a ∈ L → Module.Projective R L)
  (hK : ∀ K : Ideal Rᵐᵒᵖ, op a ∈ K → Module.Projective Rᵐᵒᵖ K)

/-- **The duality.**  Over a domain `R ⊆ D`, left and right Ore, with all left ideals `⊇ R a`
and all right ideals `⊇ a R` projective, `L ↦ {y | L a⁻¹ y ⊆ R}` is an order anti-isomorphism
from left ideals `⊇ R a` onto right ideals `⊇ a R`. -/
noncomputable def orderIso : Set.Ici (Ideal.span {a}) ≃o (Set.Ici (Ideal.span {op a}))ᵒᵈ where
  toFun L := OrderDual.toDual
    ⟨Φ ι a L, (Submodule.span_singleton_le_iff_mem _ _).2 (op_mem_Φ hι ha _)⟩
  invFun K := ⟨Ψ ι a (OrderDual.ofDual K).val,
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_Ψ_self hι ha _)⟩
  left_inv L := by
    have haL : a ∈ (L : Ideal R) := (Submodule.span_singleton_le_iff_mem _ _).1 L.property
    have := hL L haL
    exact Subtype.ext (le_antisymm (Ψ_Φ_le hι hoL ha haL) (le_Ψ_Φ _))
  right_inv K := by
    have haK : op a ∈ (OrderDual.ofDual K).val :=
      (Submodule.span_singleton_le_iff_mem _ _).1 (OrderDual.ofDual K).property
    have := hK _ haK
    exact congrArg OrderDual.toDual
      (Subtype.ext (le_antisymm (Φ_Ψ_le hι hoR ha haK) (le_Φ_Ψ _)))
  map_rel_iff' {L₁ L₂} := by
    change Φ ι a L₂ ≤ Φ ι a L₁ ↔ (L₁ : Ideal R) ≤ L₂
    refine ⟨fun h => ?_, fun h => Φ_antitone h⟩
    have haL : a ∈ (L₂ : Ideal R) := (Submodule.span_singleton_le_iff_mem _ _).1 L₂.property
    have := hL L₂ haL
    exact (le_Ψ_Φ (L₁ : Ideal R)).trans ((Ψ_antitone h).trans (Ψ_Φ_le hι hoL ha haL))

include hι hoL hoR ha hL hK

/-- `R ⧸ a R` semisimple (right) ⟹ `R ⧸ R a` semisimple (left). -/
theorem isSemisimpleModule_of_op
    [IsSemisimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span {op a})] :
    IsSemisimpleModule R (R ⧸ Ideal.span {a}) := by
  have h1 : ComplementedLattice (Set.Ici (Ideal.span {op a})) :=
    (Submodule.comapMkQRelIso _).complementedLattice_iff.1 inferInstance
  have h2 : ComplementedLattice (Set.Ici (Ideal.span {a})) :=
    (orderIso hι hoL hoR ha hL hK).complementedLattice_iff.2 inferInstance
  exact { toComplementedLattice := (Submodule.comapMkQRelIso _).complementedLattice_iff.2 h2 }

/-- `R ⧸ R a` Noetherian (left) ⟹ `R ⧸ a R` Artinian (right). -/
theorem isArtinian_op_of_isNoetherian [IsNoetherian R (R ⧸ Ideal.span {a})] :
    IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span {op a}) := by
  have h1 : WellFoundedGT (Set.Ici (Ideal.span {a})) :=
    (Submodule.comapMkQRelIso _).symm.strictMono.wellFoundedGT
  have h2 : WellFoundedGT (Set.Ici (Ideal.span {op a}))ᵒᵈ :=
    (orderIso hι hoL hoR ha hL hK).symm.strictMono.wellFoundedGT
  have h3 : WellFoundedLT (Set.Ici (Ideal.span {op a})) := inferInstanceAs
    (WellFoundedGT (Set.Ici (Ideal.span {op a}))ᵒᵈ)
  exact (Submodule.comapMkQRelIso _).strictMono.wellFoundedLT

/-- `R ⧸ a R` Noetherian (right) ⟹ `R ⧸ R a` Artinian (left). -/
theorem isArtinian_of_isNoetherian_op [IsNoetherian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span {op a})] :
    IsArtinian R (R ⧸ Ideal.span {a}) := by
  have h1 : WellFoundedGT (Set.Ici (Ideal.span {op a})) :=
    (Submodule.comapMkQRelIso _).symm.strictMono.wellFoundedGT
  have h2 : WellFoundedLT (Set.Ici (Ideal.span {op a}))ᵒᵈ := inferInstanceAs
    (WellFoundedGT (Set.Ici (Ideal.span {op a})))
  have h3 : WellFoundedLT (Set.Ici (Ideal.span {a})) :=
    (orderIso hι hoL hoR ha hL hK).strictMono.wellFoundedLT
  exact (Submodule.comapMkQRelIso _).strictMono.wellFoundedLT

end Iso

section PCI

variable {R : Type u} [Ring R]

/-- **Torsion cyclics semisimple ⟹ PCI.**  Over a left Ore domain, if every `R ⧸ R a` (`a ≠ 0`)
is semisimple then `R` is left PCI.  Baer: for `g : I → R ⧸ J` the kernel `K` of `g` is a nonzero
left ideal (Ore), `R ⧸ K` is semisimple, so `I + L' = R`, `I ∩ L' ⊆ K` for some `L'`; writing
`1 = e + e'` gives the extension `r ↦ g (r e)`. -/
theorem isLeftPCIRing_of_forall_isSemisimpleModule [IsDomain R] (hore : LeftOre R)
    (h : ∀ a : R, a ≠ 0 → IsSemisimpleModule R (R ⧸ Ideal.span {a})) : IsLeftPCIRing R := by
  intro J hJ
  have hJ0 : J ≠ ⊥ := fun h0 => hJ ⟨Submodule.quotEquivOfEqBot J h0⟩
  obtain ⟨j, hjJ, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  refine Module.Baer.injective fun I g => ?_
  by_cases hI : I = ⊥
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by rw [hI] at hx; exact (Submodule.mem_bot R).1 hx
    subst hx0
    rw [LinearMap.zero_apply, show (⟨0, hx⟩ : I) = 0 from rfl, map_zero]
  obtain ⟨ℓ, hℓI, hℓ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let K : Ideal R := (LinearMap.ker g).map I.subtype
  have hmemK : ∀ y (hy : y ∈ I), g ⟨y, hy⟩ = 0 → y ∈ K := fun y hy hg =>
    ⟨⟨y, hy⟩, hg, rfl⟩
  have hKg : ∀ y (hy : y ∈ I), y ∈ K → g ⟨y, hy⟩ = 0 := by
    rintro y hy ⟨z, hz, rfl⟩
    exact hz
  -- a nonzero element of `K`
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective J (g ⟨ℓ, hℓI⟩)
  obtain ⟨s, t, hs, hst⟩ := hore x j hj0
  have hsℓ : s * ℓ ∈ K := by
    refine hmemK _ (I.mul_mem_left s hℓI) ?_
    have : g ⟨s * ℓ, I.mul_mem_left s hℓI⟩ = s • g ⟨ℓ, hℓI⟩ := by
      rw [← map_smul]; rfl
    rw [this, ← hx, ← Submodule.Quotient.mk_smul, smul_eq_mul, hst,
      Submodule.Quotient.mk_eq_zero]
    exact J.mul_mem_left t hjJ
  have hsℓ0 : s * ℓ ≠ 0 := mul_ne_zero hs hℓ0
  have hss : IsSemisimpleModule R (R ⧸ K) := by
    have := h _ hsℓ0
    exact IsSemisimpleModule.of_surjective
      (Submodule.factor ((Submodule.span_singleton_le_iff_mem _ _).2 hsℓ))
      (Submodule.factor_surjective _)
  obtain ⟨C, hC⟩ := exists_isCompl (Submodule.map K.mkQ I)
  -- `1 = e + e'` with `e ∈ I`, `e' ∈ L' := C.comap K.mkQ`
  have hsum : (Submodule.map K.mkQ I) ⊔ C = ⊤ := hC.sup_eq_top
  obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.1 (hsum ▸ Submodule.mem_top :
    K.mkQ 1 ∈ (Submodule.map K.mkQ I) ⊔ C)
  obtain ⟨e, he, rfl⟩ := Submodule.mem_map.1 hu
  have hcomp : ∀ x ∈ I, K.mkQ x ∈ C → x ∈ K := by
    intro x hxI hxC
    have : K.mkQ x ∈ (Submodule.map K.mkQ I) ⊓ C := ⟨Submodule.mem_map_of_mem hxI, hxC⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at this
    exact this
  refine ⟨g ∘ₗ LinearMap.toSpanSingleton R I ⟨e, he⟩, fun x hxI => ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply]
  have hxe : x - x * e ∈ I := I.sub_mem hxI (I.mul_mem_left x he)
  have hxeK : x - x * e ∈ K := by
    refine hcomp _ hxe ?_
    have : K.mkQ (x - x * e) = x • c := by
      have h1 : x • (K.mkQ e + c) = x • K.mkQ 1 := by rw [huc]
      rw [smul_add, ← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one] at h1
      rw [map_sub, ← h1, add_sub_cancel_left]
    rw [this]
    exact C.smul_mem x hc
  have := hKg _ hxe hxeK
  have h2 : g ⟨x - x * e, hxe⟩ = g ⟨x, hxI⟩ - g ⟨x * e, I.mul_mem_left x he⟩ := by
    rw [← map_sub]; rfl
  rw [h2, sub_eq_zero] at this
  exact this.symm

end PCI

section Boyle

variable {R : Type u} [Ring R]

/-- **The DCC step of Cozzens–Faith 6.25.**  If `R ⧸ a R` is right Artinian and every finitely
generated left ideal is projective, then every left ideal `L ∋ a` is finitely generated: a
finitely generated `J ⊆ L` with `Φ J` minimal is closed, so it absorbs every `x ∈ L`. -/
theorem fg_of_isArtinian_op [IsDomain R] {D : Type v} [DivisionRing D] {ι : R →+* D}
    (hι : Function.Injective ι) (hoL : LeftOre R) {a : R} (ha : a ≠ 0)
    (hsemi : ∀ L : Ideal R, L.FG → Module.Projective R L)
    [IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span {op a})] (L : Ideal R) (haL : a ∈ L) : L.FG := by
  have hwf : WellFoundedLT (Set.Ici (Ideal.span {op a})) :=
    (Submodule.comapMkQRelIso _).symm.strictMono.wellFoundedLT
  let S : Set (Set.Ici (Ideal.span {op a})) :=
    {K | ∃ J : Ideal R, J.FG ∧ a ∈ J ∧ J ≤ L ∧ K.val = Φ ι a J}
  have hmemS : ∀ J : Ideal R, J.FG → a ∈ J → J ≤ L →
      (⟨Φ ι a J, (Submodule.span_singleton_le_iff_mem _ _).2 (op_mem_Φ hι ha _)⟩ :
        Set.Ici (Ideal.span {op a})) ∈ S := fun J h1 h2 h3 => ⟨J, h1, h2, h3, rfl⟩
  obtain ⟨K₀, ⟨J₀, hJfg, haJ, hJL, hK₀⟩, hmin⟩ :=
    (@wellFounded_lt _ _ hwf).has_min S ⟨_, hmemS (Ideal.span {a}) ⟨{a}, by simp⟩
      (Ideal.subset_span rfl) ((Submodule.span_singleton_le_iff_mem _ _).2 haL)⟩
  suffices L ≤ J₀ from le_antisymm this hJL ▸ hJfg
  intro x hx
  let J' := J₀ ⊔ Ideal.span {x}
  have hJ'fg : J'.FG := Submodule.FG.sup hJfg ⟨{x}, by simp⟩
  have hJ'L : J' ≤ L := sup_le hJL ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
  have haJ' : a ∈ J' := Submodule.mem_sup_left haJ
  have hle : Φ ι a J' ≤ Φ ι a J₀ := Φ_antitone le_sup_left
  have heq : Φ ι a J' = Φ ι a J₀ := by
    by_contra hne
    exact hmin _ (hmemS J' hJ'fg haJ' hJ'L) (by
      change Φ ι a J' < K₀.val
      rw [hK₀]; exact lt_of_le_of_ne hle hne)
  have := hsemi J₀ hJfg
  have hx' : x ∈ J' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  exact Ψ_Φ_le hι hoL ha haJ (heq ▸ le_Ψ_Φ J' hx')

theorem isDomain_of_op (h : IsDomain Rᵐᵒᵖ) : IsDomain R := by
  have : Nontrivial R := unop_injective.nontrivial
  have : NoZeroDivisors R := ⟨fun {x y} hxy => by
    have : op y * op x = 0 := by rw [← op_mul, hxy, op_zero]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inr (op_injective (by simpa using h))
    · exact Or.inl (op_injective (by simpa using h))⟩
  exact NoZeroDivisors.to_isDomain R

theorem isSemisimpleRing_of_op [IsSemisimpleRing Rᵐᵒᵖ] : IsSemisimpleRing R :=
  (RingEquiv.opOp R).symm.isSemisimpleRing

/-- Small's theorem in the form used here: a right Noetherian ring all of whose right ideals are
projective has all finitely generated left ideals projective. -/
theorem projective_of_fg_of_op [IsNoetherianRing Rᵐᵒᵖ]
    (hproj : ∀ I : Ideal Rᵐᵒᵖ, Module.Projective Rᵐᵒᵖ I) (L : Ideal R) (hL : L.FG) :
    Module.Projective R L := by
  have hR : IsLeftSemihereditaryRing Rᵐᵒᵖ := fun I _ => hproj I
  have hdim : HasFiniteUniformDimension Rᵐᵒᵖ Rᵐᵒᵖ :=
    hasFiniteUniformDimension_of_wellFoundedGT inferInstance
  have horth : ∀ n : ℕ, OrthogonallyFinite (Matrix (Fin n) (Fin n) R) := fun n =>
    OrthogonallyFinite.congr (RingEquiv.opOp _).symm
      (OrthogonallyFinite.op (OrthogonallyFinite.congr RingEquiv.mopMatrix
        (orthogonallyFinite_matrix_of_hasFiniteUniformDimension hdim n)))
  exact isLeftSemihereditaryRing_of_op_of_orthogonallyFinite hR horth L hL

/-- **Cozzens–Faith 6.25**: a **left Ore** (`P_94.left`) ring that is **right PCI** is
**left Noetherian**.  If `R` is not semisimple it is a right Noetherian, right hereditary domain
(Damiano); Small's theorem makes finitely generated left ideals projective
(`projective_of_fg_of_op`); `R ⧸ a R` is semisimple of finite length (Damiano/Osofsky–Smith),
hence Artinian, and `fg_of_isArtinian_op` concludes. -/
theorem isNoetherianRing_of_isLeftPCIRing_op (hore : P_94.left R) (h : IsLeftPCIRing Rᵐᵒᵖ) :
    IsNoetherianRing R := by
  by_cases hss : IsSemisimpleRing Rᵐᵒᵖ
  · have := isSemisimpleRing_of_op (R := R)
    infer_instance
  rcases Damiano.thm1 h with hss' | ⟨hdom, hsimp, hnoeth, hproj⟩
  · exact absurd hss' hss
  have := isDomain_of_op hdom
  obtain ⟨inst⟩ := hore
  have hι : Function.Injective
      (OreLocalization.numeratorRingHom : R →+* OreLocalization (nonZeroDivisors R) R) :=
    OreLocalization.numeratorHom_inj (R := R) (S := nonZeroDivisors R) (fun x hx => by
      rw [mem_nonZeroDivisorsLeft_iff]; intro y hy; exact (mem_nonZeroDivisors_iff.mp hx).1 y hy)
  refine isNoetherianRing_iff.2 (isNoetherian_def.2 fun L => ?_)
  rcases eq_or_ne L ⊥ with rfl | hL
  · exact Submodule.fg_bot
  obtain ⟨a, haL, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  have ha' : op a ≠ 0 := by simpa using ha0
  have hss' : IsSemisimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span ({op a} : Set Rᵐᵒᵖ)) :=
    Damiano.isSemisimpleModule_quotient_span_of_isLeftPCIRing_of_isDomain h hsimp hdom hss ha'
  have hfin : Module.Finite Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span ({op a} : Set Rᵐᵒᵖ)) :=
    Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span ({op a} : Set Rᵐᵒᵖ)) :=
    (IsSemisimpleModule.finite_tfae (R := Rᵐᵒᵖ)
      (M := Rᵐᵒᵖ ⧸ Ideal.span ({op a} : Set Rᵐᵒᵖ))).out 1 3 |>.mp hfin
  exact fg_of_isArtinian_op hι (leftOre_of_oreSet inst) ha0 (projective_of_fg_of_op hproj) L haL

/-- **Boyle's theorem, strengthened** (Boyle 1974 Cor. 10 / Boyle–Goodearl 1975 Cor. 6 /
Cozzens–Faith 6.26 / Faith *Rings and Things* 3.18B, with "left and right Noetherian" weakened to
"left Ore"): a **left Ore, right PCI** ring is **left PCI**. -/
theorem isLeftPCIRing_of_isLeftPCIRing_op (hore : P_94.left R) (h : IsLeftPCIRing Rᵐᵒᵖ) :
    IsLeftPCIRing R := by
  by_cases hss : IsSemisimpleRing Rᵐᵒᵖ
  · have := isSemisimpleRing_of_op (R := R)
    exact isLeftPCIRing_of_isSemisimpleRing
  have hnoethL : IsNoetherianRing R := isNoetherianRing_of_isLeftPCIRing_op hore h
  rcases Damiano.thm1 h with hss' | ⟨hdom, hsimp, hnoeth, hproj⟩
  · exact absurd hss' hss
  have := isDomain_of_op hdom
  obtain ⟨inst⟩ := hore
  have hι : Function.Injective
      (OreLocalization.numeratorRingHom : R →+* OreLocalization (nonZeroDivisors R) R) :=
    OreLocalization.numeratorHom_inj (R := R) (S := nonZeroDivisors R) (fun x hx => by
      rw [mem_nonZeroDivisorsLeft_iff]; intro y hy; exact (mem_nonZeroDivisors_iff.mp hx).1 y hy)
  have hoL : LeftOre R := leftOre_of_oreSet inst
  have hoR : LeftOre Rᵐᵒᵖ := leftOre_of_isNoetherianRing
  refine isLeftPCIRing_of_forall_isSemisimpleModule hoL fun a ha0 => ?_
  have ha' : op a ≠ 0 := by simpa using ha0
  have : IsSemisimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span ({op a} : Set Rᵐᵒᵖ)) :=
    Damiano.isSemisimpleModule_quotient_span_of_isLeftPCIRing_of_isDomain h hsimp hdom hss ha'
  exact isSemisimpleModule_of_op hι hoL hoR ha0
    (fun L _ => projective_of_fg_of_op hproj L (IsNoetherian.noetherian L))
    (fun K _ => hproj K)

/-- **Boyle 1974, Theorem 4 + Cor. 10 (3)⟹(1)** (the hard direction of entry T_100198 / Cozzens–Faith
6.26): a two-sided Noetherian **domain** that is **right hereditary** and a **right V-ring** is
**right PCI**.  Left hereditary is Small's theorem; the duality makes `R ⧸ a R` Artinian (because
`R ⧸ R a` is Noetherian), hence semisimple (V-ring: zero radical), and semisimple torsion cyclics
give PCI. -/
theorem isLeftPCIRing_op_of_P_75_right [IsDomain R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hproj : ∀ I : Ideal Rᵐᵒᵖ, Module.Projective Rᵐᵒᵖ I) (hV : P_75.right R) :
    IsLeftPCIRing Rᵐᵒᵖ := by
  let inst : OreLocalization.OreSet (nonZeroDivisors R) := GoldieQuotient.oreSet fun a ha => by
    simpa using mul_self_eq_zero.mp (by simpa using ha 1)
  have hι : Function.Injective
      (OreLocalization.numeratorRingHom : R →+* OreLocalization (nonZeroDivisors R) R) :=
    OreLocalization.numeratorHom_inj (R := R) (S := nonZeroDivisors R) (fun x hx => by
      rw [mem_nonZeroDivisorsLeft_iff]; intro y hy; exact (mem_nonZeroDivisors_iff.mp hx).1 y hy)
  have hoL : LeftOre R := leftOre_of_isNoetherianRing
  have hoR : LeftOre Rᵐᵒᵖ := leftOre_of_isNoetherianRing
  refine isLeftPCIRing_of_forall_isSemisimpleModule hoR fun b hb => ?_
  have ha0 : b.unop ≠ 0 := by simpa using hb
  have : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span ({op b.unop} : Set Rᵐᵒᵖ)) :=
    isArtinian_op_of_isNoetherian hι hoL hoR ha0
      (fun L _ => projective_of_fg_of_op hproj L (IsNoetherian.noetherian L)) (fun K _ => hproj K)
  rw [show b = op b.unop from rfl]
  exact (IsArtinian.isSemisimpleModule_iff_jacobson _ _).2 (hV _)

/-- **Entry T_100198 / Cozzens–Faith 6.26 (Boyle)** in one statement: for a two-sided Noetherian
domain, right PCI ⟺ right hereditary ∧ right V-ring. -/
theorem isLeftPCIRing_op_iff [IsDomain R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] :
    IsLeftPCIRing Rᵐᵒᵖ ↔ (∀ I : Ideal Rᵐᵒᵖ, Module.Projective Rᵐᵒᵖ I) ∧ P_75.right R :=
  ⟨fun h => ⟨Damiano.projective_ideal_of_isLeftPCIRing h,
      fun M _ _ => sInf_coatoms_eq_bot_of_isLeftPCIRing h M⟩,
    fun ⟨hp, hV⟩ => isLeftPCIRing_op_of_P_75_right hp hV⟩

end Boyle

end PCIDuality
end DartLean
