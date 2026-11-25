module

public import DartLean.Slop.FPF.FPFNoetherianPrimeInvertible
public import Mathlib.RingTheory.SimpleRing.Congr
public import DartLean.Slop.Injectivity.FaithPage
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import DartLean.Slop.Localization.GoldieQuotient

/-! # Denominators and leading terms for adic filtrations -/

@[expose] public section

universe u v w

/-! ## Denominators in prime quotients of FPF rings -/


namespace DartLean.FPFOneSidedDenominators

open MulOpposite
open FPFNoetherianPrime

variable {R H A : Type*} [Ring R] [Ring H] [Ring A]
variable (ι : R →+* H) (σ : H →+* A)

/-- The right ideal of simultaneous denominators for a set in an overring. -/
def denominators (X : Set H) : Ideal Rᵐᵒᵖ :=
  rightIdealOf {r | ∀ x ∈ X, x * ι r ∈ Set.range ι}
    (by intro x _; exact ⟨0, by simp⟩)
    (by
      intro a b ha hb x hx
      obtain ⟨a', ea⟩ := ha x hx
      obtain ⟨b', eb⟩ := hb x hx
      exact ⟨a' + b', by rw [map_add, map_add, mul_add, ea, eb]⟩)
    (by
      intro a b ha x hx
      obtain ⟨a', ea⟩ := ha x hx
      exact ⟨a' * b, by rw [map_mul, map_mul, ← mul_assoc, ea]⟩)

@[simp] theorem mem_denominators {X : Set H} {r : R} :
    op r ∈ denominators ι X ↔ ∀ x ∈ X, x * ι r ∈ Set.range ι := Iff.rfl

theorem denominators_anti : Antitone (denominators ι) := by
  intro X Y hXY r hr x hx
  exact hr x (hXY hx)

/-- If every finite denominator ideal has nonzero image in a simple right Artinian residue,
then finite sets have a simultaneous denominator with residue one. -/
theorem exists_denominator_residue_one [IsSimpleRing Aᵐᵒᵖ] [IsArtinianRing Aᵐᵒᵖ]
    (hs : Function.Surjective (σ.comp ι))
    (hn : ∀ X : Set H, X.Finite →
      ∃ r : R, op r ∈ denominators ι X ∧ σ (ι r) ≠ 0)
    (X : Set H) (hX : X.Finite) :
    ∃ r : R, op r ∈ denominators ι X ∧ σ (ι r) = 1 := by
  classical
  let f : Rᵐᵒᵖ →+* Aᵐᵒᵖ := (σ.comp ι).op
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨r, hr⟩ := hs a.unop
    exact ⟨op r, unop_injective hr⟩
  let D (Y : Set H) : Ideal Aᵐᵒᵖ := (denominators ι Y).map f
  let family : Set (Ideal Aᵐᵒᵖ) := {I | ∃ Y : Set H, Y.Finite ∧ X ⊆ Y ∧ D Y = I}
  obtain ⟨J, ⟨Y, hY, hXY, rfl⟩, hmin⟩ :=
    wellFounded_lt.has_min family ⟨D X, X, hX, fun _ hx => hx, rfl⟩
  have hstable (a j : Aᵐᵒᵖ) (hj : j ∈ D Y) : j * a ∈ D Y := by
    obtain ⟨r, rfl⟩ := hf a
    let Z : Set H := Y ∪ (fun y : H => y * ι r.unop) '' Y
    have hZY : Y ⊆ Z := Set.subset_union_left
    have hDZ : D Z ≤ D Y := Ideal.map_mono (denominators_anti ι hZY)
    have heq : D Z = D Y := eq_of_le_of_not_lt hDZ (fun h =>
      hmin (D Z) ⟨Z, hY.union (hY.image _), hXY.trans hZY, rfl⟩ h)
    rw [← heq] at hj
    obtain ⟨q, hq, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hj
    rw [← map_mul]
    apply Ideal.mem_map_of_mem
    intro y hy
    have hh := hq (y * ι r.unop) (Or.inr ⟨y, hy, rfl⟩)
    simpa only [unop_mul, map_mul, ← mul_assoc] using hh
  let htwo : (D Y).IsTwoSided := ⟨fun b hj => hstable b _ hj⟩
  have hne : D Y ≠ ⊥ := by
    obtain ⟨r, hr, hnzero⟩ := hn Y hY
    intro h
    have hm : f (op r) ∈ D Y := Ideal.mem_map_of_mem _ hr
    rw [h, Ideal.mem_bot] at hm
    apply hnzero
    exact congrArg unop hm
  have htop : D Y = ⊤ :=
    ((isSimpleRing_iff_isTwoSided_imp (R := Aᵐᵒᵖ)).mp inferInstance).2 _ htwo
      |>.resolve_left hne
  have h1 : (1 : Aᵐᵒᵖ) ∈ D Y := htop ▸ Submodule.mem_top
  obtain ⟨r, hr, hfr⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp h1
  exact ⟨r.unop, denominators_anti ι hXY hr, congrArg unop hfr⟩

section FPF


variable {R₀ H₀ : Type u} {A₀ : Type v} [Ring R₀] [Ring H₀] [Ring A₀] [Nontrivial A₀]
variable (f : R₀ →+* H₀) (residue : H₀ →+* A₀)

/-- Left FPF supplies a nonzero residue in every finite denominator ideal if each overring
element has a left denominator that acts injectively. -/
theorem exists_denominator_nonzero (hfpf : P_79.{u}.left R₀)
    (hf : Function.Injective f)
    (hclear : ∀ x : H₀, ∃ c a : R₀, f c ∈ nonZeroDivisors H₀ ∧ f c * x = f a)
    (X : Set H₀) (hX : X.Finite) :
    ∃ r : R₀, op r ∈ denominators f X ∧ residue (f r) ≠ 0 := by
  let : Module R₀ H₀ := Module.compHom H₀ f
  let N : Submodule R₀ H₀ := Submodule.span R₀ (insert 1 X)
  let oneN : N := ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩
  have hfin : Module.Finite R₀ N := Module.Finite.of_fg (Submodule.fg_span (hX.insert 1))
  have hfaith : FaithfulSMul R₀ N := ⟨fun {a b} h => hf (by
    have he := congrArg Subtype.val (h oneN)
    change f a * 1 = f b * 1 at he
    simpa only [mul_one] using he)⟩
  obtain ⟨n, g, v, hsum⟩ := FaithPage.exists_trace_eq_one (hfpf N hfin hfaith)
  have hscalar (l : N →ₗ[R₀] R₀) (x : N) : f (l x) = (x : H₀) * f (l oneN) := by
    obtain ⟨c, a, hc, he⟩ := hclear (x : H₀)
    have hca : c • x = a • oneN := Subtype.ext (by
      change f c * (x : H₀) = f a * 1
      rwa [mul_one])
    have hl := congrArg (fun y => f (l y)) hca
    simp only [map_smul, smul_eq_mul, map_mul] at hl
    rw [← he, mul_assoc] at hl
    exact (mem_nonZeroDivisors_iff.mp hc).1 _ (by rw [mul_sub, hl, sub_self])
      |> sub_eq_zero.mp
  have hden (l : N →ₗ[R₀] R₀) : op (l oneN) ∈ denominators f X := by
    intro x hx
    let y : N := ⟨x, Submodule.subset_span (Set.mem_insert_of_mem _ hx)⟩
    exact ⟨l y, hscalar l y⟩
  by_contra h
  push Not at h
  have hsum' := congrArg (fun a => residue (f a)) hsum
  have hz (i : Fin n) : residue (f (g i (v i))) = 0 := by
    rw [hscalar (g i) (v i), map_mul, h _ (hden (g i)), mul_zero]
  simp only [map_sum, map_one, hz, Finset.sum_const_zero, zero_ne_one] at hsum'

end FPF

/-- A residue-one common denominator gives the positive right Ore equation for elements
whose invertible residue lifts to a unit in the overring. -/
theorem exists_right_ore_equation [IsSimpleRing Aᵐᵒᵖ] [IsArtinianRing Aᵐᵒᵖ]
    (hi : Function.Injective ι) (hs : Function.Surjective (σ.comp ι))
    (hlift : ∀ c : R, IsUnit (σ (ι c)) → IsUnit (ι c))
    (hn : ∀ X : Set H, X.Finite →
      ∃ r : R, op r ∈ denominators ι X ∧ σ (ι r) ≠ 0)
    (x c : R) (hc : IsUnit (σ (ι c))) :
    ∃ t u : R, σ (ι t) = 1 ∧ x * t = c * u := by
  let v := (hlift c hc).unit
  let z : H := (↑v⁻¹ : H) * ι x
  obtain ⟨t, ht, hres⟩ := exists_denominator_residue_one ι σ hs hn {z} (Set.finite_singleton _)
  obtain ⟨u, hu⟩ := ht z (Set.mem_singleton _)
  refine ⟨t, u, hres, hi ?_⟩
  rw [map_mul, map_mul, hu]
  change ι x * ι t = (↑v : H) * ((↑v⁻¹ : H) * ι x * ι t)
  simp [mul_assoc]

/-- A right Ore set avoiding zero in a prime left Noetherian ring has no right torsion.
The proof uses the two-sided ideal of torsion elements, so it applies to the image of the
denominator set in a prime factor before regularity of that image is known. -/
theorem eq_zero_of_mul_denominator_eq_zero {B : Type*} [Ring B] [IsNoetherianRing B]
    (hprime : ∀ a b : B, (∀ r : B, a * r * b = 0) → a = 0 ∨ b = 0)
    (S : Submonoid B) (hzero : (0 : B) ∉ S)
    (hore : ∀ (x c : B), c ∈ S → ∃ t ∈ S, ∃ u : B, x * t = c * u)
    {x c : B} (hc : c ∈ S) (hxc : x * c = 0) : x = 0 := by
  let T : Ideal B :=
    { carrier := {b | ∃ s ∈ S, b * s = 0}
      zero_mem' := ⟨1, S.one_mem, by simp⟩
      add_mem' := by
        rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
        obtain ⟨v, hv, u, he⟩ := hore s t ht
        refine ⟨s * v, S.mul_mem hs hv, ?_⟩
        rw [add_mul, ← mul_assoc a, ha, zero_mul, zero_add, he, ← mul_assoc, hb, zero_mul]
      smul_mem' := by
        rintro r b ⟨s, hs, hb⟩
        exact ⟨s, hs, by rw [smul_eq_mul, mul_assoc, hb, mul_zero]⟩ }
  have hT (b r : B) (hb : b ∈ T) : b * r ∈ T := by
    obtain ⟨s, hs, hbs⟩ := hb
    obtain ⟨t, ht, u, he⟩ := hore r s hs
    exact ⟨t, ht, by rw [mul_assoc, he, ← mul_assoc, hbs, zero_mul]⟩
  have hbot : T = ⊥ := by
    by_contra hn
    obtain ⟨d, hdT, hd⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
      (Goldie.semiprime_of_prime hprime) inferInstance (Goldie.isEssential_of_prime hprime (fun a ha r => hT a r ha) hn)
    obtain ⟨s, hs, hds⟩ := hdT
    have hz := (mem_nonZeroDivisors_iff.mp hd).1 s hds
    exact hzero (hz ▸ hs)
  have hx : x ∈ T := ⟨c, hc, hxc⟩
  rwa [hbot, Ideal.mem_bot] at hx

end DartLean.FPFOneSidedDenominators

/-! ## Filtered Ore localization from leading denominators -/


namespace DartLean.FPFFilteredLocalization

variable {R Q : Type*} [Ring R] [Ring Q]

/-- A filtration in which multiplication by the chosen left denominators shifts degree
exactly. A denominator also divides every leading term in its degree. -/
structure Data (ι : R →+* Q) (S : Submonoid R) where
  filtration : ℕ → Ideal R
  anti : Antitone filtration
  zero_eq : filtration 0 = ⊤
  mul_mem : ∀ {i j : ℕ} {a b : R}, a ∈ filtration i → b ∈ filtration j →
    a * b ∈ filtration (i + j)
  degree : S → ℕ
  degree_one : degree 1 = 0
  degree_mul : ∀ s t : S, degree (s * t) = degree s + degree t
  left_shift : ∀ (s : S) (n : ℕ) (a : R),
    (s : R) * a ∈ filtration (degree s + n) ↔ a ∈ filtration n
  right_shift : ∀ (s : S) (n : ℕ) (a : R),
    a * (s : R) ∈ filtration (degree s + n) ↔ a ∈ filtration n
  leading_division : ∀ (s : S) {a : R}, a ∈ filtration (degree s) →
    ∃ b : R, a - (s : R) * b ∈ filtration (degree s + 1)
  injective : Function.Injective ι
  unit : ∀ s : S, IsUnit (ι s)
  common : ∀ s t : S, ∃ u v : S, u * s = v * t
  ore : ∀ (a : R) (t : S), ∃ (u : S) (w : R), (u : R) * a = w * (t : R)

namespace Data

variable {ι : R →+* Q} {S : Submonoid R} (D : Data ι S)

/-- The fractions whose numerator is at least the requested degree above a left denominator. -/
def level (n : ℕ) : Set Q :=
  {q | ∃ (s : S) (a : R), a ∈ D.filtration (D.degree s + n) ∧ ι s * q = ι a}

theorem level_anti : Antitone D.level := by
  rintro i j hij q ⟨s, a, ha, he⟩
  exact ⟨s, a, D.anti (Nat.add_le_add_left hij _) ha, he⟩

theorem map_mem_level {a : R} {n : ℕ} (ha : a ∈ D.filtration n) : ι a ∈ D.level n := by
  refine ⟨1, a, ?_, by simp⟩
  simpa only [D.degree_one, zero_add] using ha

theorem map_mem_level_iff {a : R} {n : ℕ} :
    ι a ∈ D.level n ↔ a ∈ D.filtration n := by
  constructor
  · rintro ⟨s, b, hb, he⟩
    have hab : (s : R) * a = b := D.injective (by rwa [map_mul])
    exact (D.left_shift s n a).mp (hab.symm ▸ hb)
  · exact D.map_mem_level

theorem zero_mem_level (n : ℕ) : 0 ∈ D.level n := by
  simpa only [map_zero] using D.map_mem_level ((D.filtration n).zero_mem)

theorem neg_mem_level {n : ℕ} {x : Q} (hx : x ∈ D.level n) : -x ∈ D.level n := by
  obtain ⟨s, a, ha, hax⟩ := hx
  exact ⟨s, -a, (D.filtration _).neg_mem ha, by rwa [mul_neg, map_neg, neg_inj]⟩

theorem add_mem_level {n : ℕ} {x y : Q} (hx : x ∈ D.level n) (hy : y ∈ D.level n) :
    x + y ∈ D.level n := by
  obtain ⟨s, a, ha, hax⟩ := hx
  obtain ⟨t, b, hb, hby⟩ := hy
  obtain ⟨u, v, he⟩ := D.common s t
  have hleft := (D.left_shift u (D.degree s + n) a).mpr ha
  have hright := (D.left_shift v (D.degree t + n) b).mpr hb
  have hleft' : (u : R) * a ∈ D.filtration (D.degree (u * s) + n) := by
    simpa only [D.degree_mul, Nat.add_assoc] using hleft
  have hright' : (v : R) * b ∈ D.filtration (D.degree (u * s) + n) := by
    simpa only [he, D.degree_mul, Nat.add_assoc] using hright
  refine ⟨u * s, (u : R) * a + (v : R) * b,
    (D.filtration _).add_mem hleft' hright', ?_⟩
  simp only [mul_add, map_add]
  congr 1
  · change ι ((u : R) * (s : R)) * x = _
    rw [map_mul, mul_assoc, hax, map_mul]
  · rw [he]
    change ι ((v : R) * (t : R)) * y = _
    rw [map_mul, mul_assoc, hby, map_mul]

theorem sub_mem_level {n : ℕ} {x y : Q} (hx : x ∈ D.level n) (hy : y ∈ D.level n) :
    x - y ∈ D.level n := by
  rw [sub_eq_add_neg]
  exact D.add_mem_level hx (D.neg_mem_level hy)

theorem mul_mem_level {i j : ℕ} {x y : Q} (hx : x ∈ D.level i) (hy : y ∈ D.level j) :
    x * y ∈ D.level (i + j) := by
  obtain ⟨s, a, ha, hax⟩ := hx
  obtain ⟨t, b, hb, hby⟩ := hy
  obtain ⟨v, z, he⟩ := D.ore a t
  let u := t * v
  let w := (t : R) * z
  have he' : (u : R) * a = w * (t : R) := by
    change ((t : R) * (v : R)) * a = ((t : R) * z) * (t : R)
    rw [mul_assoc, he, mul_assoc]
  have hdeg : D.degree t ≤ D.degree u + D.degree s + i := by
    rw [show D.degree u = D.degree t + D.degree v from D.degree_mul t v]
    omega
  let n := D.degree u + D.degree s + i - D.degree t
  have hn : D.degree t + n = D.degree u + (D.degree s + i) := by
    dsimp [n]
    omega
  have hw : w ∈ D.filtration n := by
    apply (D.right_shift t n w).mp
    rw [← he', hn]
    exact (D.left_shift u _ a).mpr ha
  have hwb := D.mul_mem hw hb
  have hsum : n + (D.degree t + j) = D.degree (u * s) + (i + j) := by
    rw [D.degree_mul]
    omega
  refine ⟨u * s, w * b, hsum ▸ hwb, ?_⟩
  change ι ((u : R) * (s : R)) * (x * y) = ι (w * b)
  rw [map_mul, map_mul, ← mul_assoc, mul_assoc (ι u), hax, ← map_mul, he',
    map_mul, mul_assoc, hby]

/-- The overring of nonnegative-degree fractions. -/
def overring : Subring Q where
  carrier := D.level 0
  zero_mem' := D.zero_mem_level 0
  one_mem' := by
    rw [← map_one ι]
    exact D.map_mem_level (D.zero_eq ▸ Submodule.mem_top)
  add_mem' := D.add_mem_level
  neg_mem' := D.neg_mem_level
  mul_mem' := by
    intro a b ha hb
    exact D.mul_mem_level ha hb

/-- The original ring maps into the overring of nonnegative-degree fractions. -/
def lift : R →+* D.overring where
  toFun a := ⟨ι a, D.map_mem_level (D.zero_eq ▸ Submodule.mem_top)⟩
  map_zero' := Subtype.ext (map_zero ι)
  map_one' := Subtype.ext (map_one ι)
  map_add' a b := Subtype.ext (map_add ι a b)
  map_mul' a b := Subtype.ext (map_mul ι a b)

/-- The positive-degree fractions form a two-sided ideal of the overring. -/
def positive : Ideal D.overring where
  carrier := {q | (q : Q) ∈ D.level 1}
  zero_mem' := D.zero_mem_level 1
  add_mem' := D.add_mem_level
  smul_mem' a _ hb := D.mul_mem_level (i := 0) a.property hb

instance : (D.positive).IsTwoSided where
  mul_mem_of_left a hb := D.mul_mem_level (j := 0) hb a.property

/-- Each element of the overring differs from an element of the base ring by
a positive-degree fraction. -/
theorem exists_lift_mod_positive (q : D.overring) :
    ∃ a : R, q - D.lift a ∈ D.positive := by
  obtain ⟨s, b, hb, hq⟩ := q.property
  rw [add_zero] at hb
  obtain ⟨a, ha⟩ := D.leading_division s hb
  refine ⟨a, s, b - (s : R) * a, ha, ?_⟩
  change ι s * ((q : Q) - ι a) = _
  rw [mul_sub, hq, map_sub, map_mul]

/-- The residue homomorphism of the original ring is surjective onto the degree-zero
quotient of the overring. -/
theorem surjective_residue_lift :
    Function.Surjective ((Ideal.Quotient.mk D.positive).comp D.lift) := by
  intro a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, hb⟩ := D.exists_lift_mod_positive q
  refine ⟨b, ?_⟩
  exact (Ideal.Quotient.eq.mpr hb).symm

/-- The restriction of the positive-degree residue kernel to the base ring
is exactly the first filtration ideal. -/
theorem ker_residue_lift :
    RingHom.ker ((Ideal.Quotient.mk D.positive).comp D.lift) = D.filtration 1 := by
  ext a
  change Ideal.Quotient.mk D.positive (D.lift a) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact D.map_mem_level_iff

/-- Left division by a chosen denominator sends its filtration degree into the overring. -/
theorem exists_quotient {s : S} {a : R} (ha : a ∈ D.filtration (D.degree s)) :
    ∃ q : D.overring, ι s * (q : Q) = ι a := by
  let u := (D.unit s).unit
  let q : Q := ↑u⁻¹ * ι a
  have he : ι s * q = ι a := by
    change (u : Q) * (↑u⁻¹ * ι a) = ι a
    rw [← mul_assoc, Units.mul_inv, one_mul]
  exact ⟨⟨q, s, a, by simpa only [add_zero] using ha, he⟩, he⟩

/-- Dividing a denominator of degree zero into one produces its inverse in the overring. -/
theorem isUnit_lift_of_degree_zero {s : S} (hs : D.degree s = 0) :
    IsUnit (D.lift (s : R)) := by
  have h1 : (1 : R) ∈ D.filtration (D.degree s) := by
    rw [hs, D.zero_eq]
    exact Submodule.mem_top
  obtain ⟨q, hq⟩ := D.exists_quotient h1
  rw [map_one] at hq
  have hq' : (q : Q) * ι s = 1 := by
    apply (D.unit s).mul_left_cancel
    rw [← mul_assoc, hq, one_mul, mul_one]
  exact ⟨⟨D.lift s, q, Subtype.ext hq, Subtype.ext hq'⟩, rfl⟩

/-- Left denominators act injectively in the nonnegative-degree overring even
when they are not units there. -/
theorem exists_clear (q : D.overring) :
    ∃ s a : R, D.lift s ∈ nonZeroDivisors D.overring ∧ D.lift s * q = D.lift a := by
  obtain ⟨s, a, _, hq⟩ := q.property
  refine ⟨s, a, mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩, Subtype.ext hq⟩
  · intro y hy
    apply Subtype.ext
    change (y : Q) = 0
    apply (D.unit s).mul_left_cancel
    rw [mul_zero]
    exact congrArg Subtype.val hy
  · intro y hy
    apply Subtype.ext
    change (y : Q) = 0
    apply (D.unit s).mul_right_cancel
    rw [zero_mul]
    exact congrArg Subtype.val hy

/-- The composition from the base ring to the residue of its filtered overring. -/
def residue : R →+* (D.overring ⧸ D.positive) :=
  (Ideal.Quotient.mk D.positive).comp D.lift

/-- Positive Ore for the filtered overring, deduced from FPF and exact division
by the degree-zero denominators. -/
theorem residue_ore {R₁ Q₁ : Type u} [Ring R₁] [Ring Q₁] {f : R₁ →+* Q₁}
    {U : Submonoid R₁} (d : Data f U)
    [Nontrivial (d.overring ⧸ d.positive)]
    [IsSimpleRing (d.overring ⧸ d.positive)ᵐᵒᵖ]
    [IsArtinianRing (d.overring ⧸ d.positive)ᵐᵒᵖ]
    (hfpf : P_79.{u}.left R₁)
    (hlift : ∀ c : R₁, IsUnit (d.residue c) →
      ∃ t : U, (t : R₁) = c ∧ d.degree t = 0)
    {c : R₁} (hc : IsUnit (d.residue c)) (a : R₁) :
    ∃ t b : R₁, d.residue t = 1 ∧ a * t = c * b := by
  have hi : Function.Injective d.lift := fun _ _ h => d.injective (congrArg Subtype.val h)
  apply FPFOneSidedDenominators.exists_right_ore_equation
    d.lift (Ideal.Quotient.mk d.positive) hi d.surjective_residue_lift _ _ a c hc
  · intro x hx
    obtain ⟨s, rfl, hs⟩ := hlift x hx
    exact d.isUnit_lift_of_degree_zero hs
  · exact FPFOneSidedDenominators.exists_denominator_nonzero
      d.lift (Ideal.Quotient.mk d.positive) hfpf hi d.exists_clear

/-- Ore saturation of a prime factor under the filtered FPF hypotheses.
A good denominator in the prime kernel forces its whole filtration degree
into that kernel. -/
theorem filtration_le_ker {R₁ Q₁ : Type u} [Ring R₁] [Ring Q₁]
    {f : R₁ →+* Q₁} {U : Submonoid R₁} (d : Data f U)
    [Nontrivial (d.overring ⧸ d.positive)]
    [IsSimpleRing (d.overring ⧸ d.positive)ᵐᵒᵖ]
    [IsArtinianRing (d.overring ⧸ d.positive)ᵐᵒᵖ]
    (hfpf : P_79.{u}.left R₁)
    (hlift : ∀ c : R₁, IsUnit (d.residue c) →
      ∃ t : U, (t : R₁) = c ∧ d.degree t = 0)
    {B : Type*} [Ring B] [IsNoetherianRing B]
    (π : R₁ →+* B) (hπ : Function.Surjective π)
    (hprime : ∀ a b : B, (∀ r : B, a * r * b = 0) → a = 0 ∨ b = 0)
    (hk : RingHom.ker π ≤ RingHom.ker d.residue)
    {p : U} (hp : π p = 0) :
    d.filtration (d.degree p) ≤ RingHom.ker π := by
  let C : Submonoid R₁ :=
    { carrier := {c | IsUnit (d.residue c)}
      one_mem' := by change IsUnit (d.residue 1); rw [map_one]; exact isUnit_one
      mul_mem' := by
        intro a b ha hb
        change IsUnit (d.residue (a * b))
        rw [map_mul]
        exact ha.mul hb }
  let S := C.map π.toMonoidHom
  have hs0 : (0 : B) ∉ S := by
    rintro ⟨c, hc, hc0⟩
    have hh : d.residue c = 0 := hk (RingHom.mem_ker.mpr hc0)
    have hu : IsUnit (d.residue c) := hc
    rw [hh] at hu
    exact not_isUnit_zero hu
  have hsore (x c : B) (hc : c ∈ S) : ∃ t ∈ S, ∃ b : B, x * t = c * b := by
    obtain ⟨a, rfl⟩ := hπ x
    obtain ⟨s, hs, rfl⟩ := hc
    obtain ⟨t, b, ht, h⟩ := d.residue_ore hfpf hlift hs a
    have ht' : t ∈ C := show IsUnit (d.residue t) from ht.symm ▸ isUnit_one
    refine ⟨π t, ⟨t, ht', rfl⟩, π b, ?_⟩
    change π a * π t = π s * π b
    simpa only [map_mul] using congrArg π h
  intro a ha
  obtain ⟨x, hx⟩ := d.exists_quotient ha
  have hi : Function.Injective d.lift := fun _ _ h => d.injective (congrArg Subtype.val h)
  obtain ⟨c, hc, hc1⟩ := FPFOneSidedDenominators.exists_denominator_residue_one
    d.lift (Ideal.Quotient.mk d.positive) d.surjective_residue_lift
    (FPFOneSidedDenominators.exists_denominator_nonzero
        d.lift (Ideal.Quotient.mk d.positive) hfpf hi d.exists_clear)
    {x} (Set.finite_singleton _)
  obtain ⟨b, hb⟩ := hc x (Set.mem_singleton _)
  have hprod : a * c = (p : R₁) * b := by
    apply d.injective
    have hb' : f b = (x : Q₁) * f c := congrArg Subtype.val hb
    rw [map_mul, map_mul, hb', ← mul_assoc, hx]
  have hcunit : c ∈ C := show IsUnit (d.residue c) from hc1.symm ▸ isUnit_one
  apply FPFOneSidedDenominators.eq_zero_of_mul_denominator_eq_zero hprime S hs0 hsore
    (show π c ∈ S from ⟨c, hcunit, rfl⟩)
  rw [← map_mul, hprod, map_mul, hp, zero_mul]

end Data

end DartLean.FPFFilteredLocalization

/-! ## Leading denominators for the adic filtration

The Ore localization can be constructed in the ordinary Goldie quotient.
A good leading element gives bijections between the appropriate adic pieces
on each side. Such elements are multiplicative and cancel good factors.
-/

namespace DartLean.FPFAdicLeading

open OreLocalization

variable {R : Type*} [Ring R] (M : Ideal R) [M.IsTwoSided]

theorem mul_mem_pow_add {a b : R} {i j : ℕ} (ha : a ∈ M ^ i) (hb : b ∈ M ^ j) :
    a * b ∈ M ^ (i + j) := by
  rw [Ideal.IsTwoSided.pow_add]
  exact Ideal.mul_mem_mul ha hb

/-- Multiplication on either side by a good leading element shifts the adic
filtration and induces a surjection in every associated degree. -/
structure Good (d : ℕ) (s : R) : Prop where
  leftShift : ∀ n a, s * a ∈ M ^ (d + n) ↔ a ∈ M ^ n
  rightShift : ∀ n a, a * s ∈ M ^ (d + n) ↔ a ∈ M ^ n
  leftLead : ∀ n {a : R}, a ∈ M ^ (d + n) →
    ∃ b ∈ M ^ n, a - s * b ∈ M ^ (d + n + 1)
  rightLead : ∀ n {a : R}, a ∈ M ^ (d + n) →
    ∃ b ∈ M ^ n, a - b * s ∈ M ^ (d + n + 1)

namespace Good

variable {M} {d e : ℕ} {s t : R}

omit [M.IsTwoSided] in
theorem one : Good M 0 (1 : R) where
  leftShift := by simp
  rightShift := by simp
  leftLead := fun _ a ha => ⟨a, by simpa using ha, by simp⟩
  rightLead := fun _ a ha => ⟨a, by simpa using ha, by simp⟩

omit [M.IsTwoSided] in
theorem mem_pow (hs : Good M d s) : s ∈ M ^ d := by
  simpa only [mul_one, add_zero] using (hs.leftShift 0 1).mpr (by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)

omit [M.IsTwoSided] in
theorem notMem_pow_succ (hM : M ≠ ⊤) (hs : Good M d s) : s ∉ M ^ (d + 1) := by
  intro h
  have h' := (hs.leftShift 1 1).mp (by simpa only [mul_one] using h)
  exact hM ((Ideal.eq_top_iff_one M).mpr (by simpa only [Submodule.pow_one] using h'))

omit [M.IsTwoSided] in
theorem degree_unique (hM : M ≠ ⊤) (hs : Good M d s) (ht : Good M e s) : d = e := by
  apply le_antisymm
  · by_contra h
    exact ht.notMem_pow_succ hM (Ideal.pow_le_pow_right (by omega) hs.mem_pow)
  · by_contra h
    exact hs.notMem_pow_succ hM (Ideal.pow_le_pow_right (by omega) ht.mem_pow)

theorem mul (hs : Good M d s) (ht : Good M e t) : Good M (d + e) (s * t) where
  leftShift := fun n a => by
    rw [mul_assoc, Nat.add_assoc, hs.leftShift, ht.leftShift]
  rightShift := fun n a => by
    rw [← mul_assoc, Nat.add_comm d e, Nat.add_assoc, ht.rightShift, hs.rightShift]
  leftLead := by
    intro n a ha
    obtain ⟨b, hb, hab⟩ := hs.leftLead (e + n) (by simpa only [Nat.add_assoc] using ha)
    obtain ⟨c, hc, hbc⟩ := ht.leftLead n hb
    refine ⟨c, hc, ?_⟩
    have hsum := (M ^ (d + e + n + 1)).add_mem
      (by simpa only [Nat.add_assoc] using hab)
      (by simpa only [Nat.add_assoc] using mul_mem_pow_add M hs.mem_pow hbc)
    convert hsum using 1; noncomm_ring
  rightLead := by
    intro n a ha
    obtain ⟨b, hb, hab⟩ := ht.rightLead (d + n) (by
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ha)
    obtain ⟨c, hc, hbc⟩ := hs.rightLead n hb
    refine ⟨c, hc, ?_⟩
    have hsum := (M ^ (d + e + n + 1)).add_mem
      (by simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hab)
      (by simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        mul_mem_pow_add M hbc ht.mem_pow)
    convert hsum using 1; noncomm_ring

omit [M.IsTwoSided] in
theorem regular (hsep : (⨅ n : ℕ, M ^ n) = ⊥) (hs : Good M d s) :
    s ∈ nonZeroDivisors R := by
  refine mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩
  · intro a ha
    have h : a ∈ ⨅ n : ℕ, M ^ n := (Submodule.mem_iInf _).mpr fun n =>
      (hs.leftShift n a).mp (ha ▸ (M ^ (d + n)).zero_mem)
    simpa only [hsep, Submodule.mem_bot] using h
  · intro a ha
    have h : a ∈ ⨅ n : ℕ, M ^ n := (Submodule.mem_iInf _).mpr fun n =>
      (hs.rightShift n a).mp (ha ▸ (M ^ (d + n)).zero_mem)
    simpa only [hsep, Submodule.mem_bot] using h

/-- A perturbation by higher terms preserves the good leading coefficient. -/
theorem congr (hs : Good M d s) (h : t - s ∈ M ^ (d + 1)) : Good M d t := by
  have htl (n : ℕ) (a : R) (ha : a ∈ M ^ n) : (t - s) * a ∈ M ^ (d + n + 1) := by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using mul_mem_pow_add M h ha
  have htr (n : ℕ) (a : R) (ha : a ∈ M ^ n) : a * (t - s) ∈ M ^ (d + n + 1) := by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using mul_mem_pow_add M ha h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a
    induction n with
    | zero =>
      have ha : a ∈ M ^ 0 := by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      refine ⟨fun _ => ha, fun _ => ?_⟩
      have hdiff := Ideal.pow_le_pow_right (Nat.le_succ (d + 0)) (htl 0 a ha)
      convert (M ^ (d + 0)).add_mem ((hs.leftShift 0 a).mpr ha) hdiff using 1; noncomm_ring
    | succ n ih =>
      constructor
      · intro ht
        have ha := ih.mp (Ideal.pow_le_pow_right (by omega) ht)
        apply (hs.leftShift (n + 1) a).mp
        convert (M ^ (d + (n + 1))).sub_mem ht (htl n a ha) using 1; noncomm_ring
      · intro ha
        have hsa := (hs.leftShift (n + 1) a).mpr ha
        have hh := htl n a (Ideal.pow_le_pow_right (by omega) ha)
        convert (M ^ (d + (n + 1))).add_mem hsa hh using 1; noncomm_ring
  · intro n a
    induction n with
    | zero =>
      have ha : a ∈ M ^ 0 := by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      refine ⟨fun _ => ha, fun _ => ?_⟩
      have hdiff := Ideal.pow_le_pow_right (Nat.le_succ (d + 0)) (htr 0 a ha)
      convert (M ^ (d + 0)).add_mem ((hs.rightShift 0 a).mpr ha) hdiff using 1; noncomm_ring
    | succ n ih =>
      constructor
      · intro ht
        have ha := ih.mp (Ideal.pow_le_pow_right (by omega) ht)
        apply (hs.rightShift (n + 1) a).mp
        convert (M ^ (d + (n + 1))).sub_mem ht (htr n a ha) using 1; noncomm_ring
      · intro ha
        have hsa := (hs.rightShift (n + 1) a).mpr ha
        have hh := htr n a (Ideal.pow_le_pow_right (by omega) ha)
        convert (M ^ (d + (n + 1))).add_mem hsa hh using 1; noncomm_ring
  · intro n a ha
    obtain ⟨b, hb, hab⟩ := hs.leftLead n ha
    refine ⟨b, hb, ?_⟩
    convert (M ^ (d + n + 1)).sub_mem hab (htl n b hb) using 1; noncomm_ring
  · intro n a ha
    obtain ⟨b, hb, hab⟩ := hs.rightLead n ha
    refine ⟨b, hb, ?_⟩
    convert (M ^ (d + n + 1)).sub_mem hab (htr n b hb) using 1; noncomm_ring

/-- If both a product and its right factor have good leading terms, so does
its left factor. -/
theorem cancelRight (hM : M ≠ ⊤) (hst : Good M d (s * t)) (ht : Good M e t) :
    Good M (d - e) s := by
  have he : e ≤ d := by
    by_contra h
    apply hst.notMem_pow_succ hM
    have hmem : s * t ∈ M ^ e := by
      simpa only [add_zero] using (ht.rightShift 0 s).mpr
        (by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    exact Ideal.pow_le_pow_right (show d + 1 ≤ e by omega) hmem
  let k := d - e
  have hke : k + e = d := Nat.sub_add_cancel he
  have hs0 : s ∈ M ^ k :=
    (ht.rightShift k s).mp (by simpa only [Nat.add_comm e k, hke] using hst.mem_pow)
  have hshift (n : ℕ) (a : R) : a * s ∈ M ^ (k + n) ↔ a ∈ M ^ n := by
    have heq : d + n = e + (k + n) := by omega
    rw [← ht.rightShift (k+n), mul_assoc, ← heq, hst.rightShift]
  refine ⟨?_, hshift, ?_, ?_⟩
  · intro n a
    constructor
    · induction n with
      | zero =>
        intro
        rw [Submodule.pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
      | succ n ih =>
        intro hsa
        have ha : a ∈ M ^ n := ih (Ideal.pow_le_pow_right (by omega) hsa)
        have hat := (ht.rightShift n a).mpr ha
        obtain ⟨b, _, hb⟩ := ht.leftLead n hat
        have hsbt : s * (a * t - t * b) ∈ M ^ (d + (n + 1)) := by
          convert mul_mem_pow_add M hs0 hb using 1; congr 1; omega
        have hsat : s * a * t ∈ M ^ (d + (n + 1)) := by
          convert mul_mem_pow_add M hsa ht.mem_pow using 1; congr 1; omega
        have hstb : (s * t) * b ∈ M ^ (d + (n + 1)) := by
          convert (M ^ (d + (n + 1))).sub_mem hsat hsbt using 1; noncomm_ring
        have hbn : b ∈ M ^ (n + 1) := (hst.leftShift _ _).mp hstb
        have hat' : a * t ∈ M ^ (e + (n + 1)) := by
          convert (M ^ (e + (n + 1))).add_mem hb ((ht.leftShift _ _).mpr hbn) using 1;
            noncomm_ring
        exact (ht.rightShift _ _).mp hat'
    · exact mul_mem_pow_add M hs0
  · intro n a ha
    have hat : a * t ∈ M ^ (d + n) := by
      have e' : e + (k + n) = d + n := by omega
      rw [← e']
      exact (ht.rightShift _ _).mpr ha
    obtain ⟨b, hb, hab⟩ := hst.leftLead n hat
    obtain ⟨c, hc, hbc⟩ := ht.rightLead n ((ht.leftShift _ _).mpr hb)
    refine ⟨c, hc, (ht.rightShift _ _).mp ?_⟩
    have hsb : s * (t * b - c * t) ∈ M ^ (d + n + 1) := by
      convert mul_mem_pow_add M hs0 hbc using 1; congr 1; omega
    have hsab := (M ^ (d + n + 1)).add_mem hab hsb
    have e' : e + (k + n + 1) = d + n + 1 := by omega
    rw [e']
    convert hsab using 1; noncomm_ring
  · intro n a ha
    have hat : a * t ∈ M ^ (d + n) := by
      have e' : e + (k + n) = d + n := by omega
      rw [← e']
      exact (ht.rightShift _ _).mpr ha
    obtain ⟨b, hb, hab⟩ := hst.rightLead n hat
    refine ⟨b, hb, (ht.rightShift _ _).mp ?_⟩
    have e' : e + (k + n + 1) = d + n + 1 := by omega
    rw [e']
    convert hab using 1; noncomm_ring

end Good

/-- The denominators whose first nonzero homogeneous term acts invertibly in each degree. -/
def denominators : Submonoid R where
  carrier := {s | ∃ d, Good M d s}
  one_mem' := ⟨0, Good.one⟩
  mul_mem' := fun ⟨d, hd⟩ ⟨e, he⟩ => ⟨d + e, hd.mul he⟩

/-- The degree is unambiguous when the adic ideal is proper. -/
noncomputable def degree (s : denominators M) : ℕ :=
  s.property.choose

theorem degree_good (s : denominators M) : Good M (degree M s) (s : R) :=
  s.property.choose_spec

section Quotient

variable [OreSet (nonZeroDivisors R)]

local notation "Q" => OreLocalization (nonZeroDivisors R) R
local notation "ι" => (GoldieQuotient.ι : R →+* Q)

variable {M}
variable (hM : M ≠ ⊤) (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
variable (cover : ∀ r ∈ nonZeroDivisors R, ∃ a : R, a * r ∈ denominators M)

include hsep cover in
theorem oreGood (a : R) (t : denominators M) :
    ∃ (u : denominators M) (w : R), (u : R) * a = w * (t : R) := by
  obtain ⟨b, v, hb⟩ := OreLocalization.oreCondition a
    (⟨(t : R), (degree_good M t).regular hsep⟩ : nonZeroDivisors R)
  obtain ⟨p, hp⟩ := cover v v.property
  exact ⟨⟨p * (v : R), hp⟩, p * b, by simp only [mul_assoc, hb]⟩

/-- Build the completion-free filtered localization from the good leading denominators. -/
noncomputable def localizationData :
    FPFFilteredLocalization.Data ι (denominators M) where
  filtration := fun n => M ^ n
  anti := fun _ _ h => Ideal.pow_le_pow_right h
  zero_eq := Ideal.one_eq_top
  mul_mem := mul_mem_pow_add M
  degree := degree M
  degree_one := (degree_good M 1).degree_unique hM Good.one
  degree_mul := fun s t => (degree_good M (s * t)).degree_unique hM
    ((degree_good M s).mul (degree_good M t))
  left_shift := fun s => (degree_good M s).leftShift
  right_shift := fun s => (degree_good M s).rightShift
  leading_division := by
    intro s a h
    obtain ⟨b, _, hb⟩ := (degree_good M s).leftLead 0 (by simpa using h)
    exact ⟨b, by simpa using hb⟩
  injective := GoldieQuotient.ι_injective
  unit := fun s => GoldieQuotient.isUnit_ι ⟨(s : R), (degree_good M s).regular hsep⟩
  common := by
    intro s t
    obtain ⟨u, r, hr⟩ := oreGood hsep cover s t
    have hprod := (degree_good M u).mul (degree_good M s)
    rw [hr] at hprod
    let v : denominators M := ⟨r, ⟨_, hprod.cancelRight hM (degree_good M t)⟩⟩
    exact ⟨u, v, Subtype.ext hr⟩
  ore := oreGood hsep cover

end Quotient

variable {M}

/-- A good element of degree one supplies good powers in every degree. -/
theorem good_pow {x : R} (hx : Good M 1 x) (n : ℕ) : Good M n (x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Good.one : Good M 0 (1 : R))
  | succ n ih => simpa only [pow_succ] using ih.mul hx

/-- Simplicity of every graded piece ensures that each nonzero two-sided ideal
contains an element with a good leading coefficient. -/
theorem exists_mem_denominators_of_initial_simple
    (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
    (initial : ∀ (B : Ideal R), B.IsTwoSided → ∀ n : ℕ, B ≤ M ^ n →
      ¬ B ≤ M ^ (n + 1) → M ^ n ≤ B ⊔ M ^ (n + 1))
    {x : R} (hx : Good M 1 x) (B : Ideal R) (hB2 : B.IsTwoSided) (hB : B ≠ ⊥) :
    ∃ b ∈ B, b ∈ denominators M := by
  classical
  have hn : ∃ n, ¬ B ≤ M ^ n := by
    by_contra! h
    exact hB (by simpa only [hsep, le_bot_iff] using (le_iInf h : B ≤ ⨅ n, M ^ n))
  obtain ⟨n, hnpos⟩ : ∃ n, Nat.find hn = n + 1 := by
    cases e : Nat.find hn with
    | zero =>
      exact False.elim ((Nat.find_spec hn) (e.symm ▸ by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact le_top))
    | succ n => exact ⟨n, rfl⟩
  have hle : B ≤ M ^ n := by
    by_contra h
    have := Nat.find_min' hn h
    omega
  have hnext : ¬ B ≤ M ^ (n + 1) := hnpos ▸ Nat.find_spec hn
  obtain ⟨b, hb, r, hr, heq⟩ := Submodule.mem_sup.mp
    (initial B hB2 n hle hnext (good_pow hx n).mem_pow)
  refine ⟨b, hb, ⟨n, (good_pow hx n).congr ?_⟩⟩
  rw [← heq, sub_add_cancel_left]
  exact (M ^ (n + 1)).neg_mem hr

end DartLean.FPFAdicLeading
