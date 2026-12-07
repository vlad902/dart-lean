module

public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.Algebra.SkewMonoidAlgebra.Support
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.NoncommRing
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.RingProperties.P_40.Def

@[expose] public section

/-! # Skew monoid rings `F ∗ M` of a field over an admissible monoid

A monoid `M` acts on a field `F` by ring endomorphisms (`MulSemiringAction M F`; for a field
these are automatically injective) and `R(F) = SkewMonoidAlgebra F M = ⊕_{m ∈ M} F·m` with
`m · f = m(f) · m`. Write `S₀ = M ∖ {1}`.

The admissibility axioms on `M` are separate `Prop`-classes, so each lemma assumes only what it
uses:

* `S0Ideal M` — (M1) `S₀` is a two-sided ideal of `M` (`a * b = 1 → a = 1`);
* `LeftSimpleS0 M` — (M2) `S₀` is left simple: `m, m' ∈ S₀ ⟹ ∃ n, n * m = m'`;
* `CommonLeftIdentity M` — (M3) every finite subset of `S₀` has a common left identity in `S₀`;
* `IsLeftCancelMul M` (Mathlib) — left cancellation (`M` consists of injective maps);
* `FaithfulSMul M F` (Mathlib) — the action on `F` is faithful (used for the ideal lattice);
* `Admissible M` bundles the first four.

Contents: the augmentation `aug : R →+* F` (coefficient of `1`), the ideal `U = ker aug =
⊕_{m ∈ S₀} F m`, `R ⧸ U ≃+* F`, left local units (U2) for elements and for finite subsets of
`U`, the coefficient trick, the two-sided ideals `⊥, U, ⊤`, `P_9` (prime), `P_17` (fully prime),
`l(1 - w) = 0` for `w ∈ U`, idempotents `0, 1`, and `P_40` (Abelian).
-/

open SkewMonoidAlgebra

namespace DartLean

namespace SkewMonoidField

/-! ### Admissibility axioms on the monoid -/

/-- (M1) `S₀ = M ∖ {1}` is a two-sided ideal of `M`: a product equal to `1` has both factors `1`
(stated via the left factor; the right factor then follows). For a monoid of injective non-onto
self-maps plus the identity this holds because no element of `S₀` is onto. -/
class S0Ideal (M : Type*) [Monoid M] : Prop where
  eq_one_of_mul_eq_one_left : ∀ {a b : M}, a * b = 1 → a = 1

/-- (M2) `S₀` is left simple: for `m, m' ∈ S₀` there is `n ∈ M` with `n * m = m'`. (One may also require `n ∈ S₀`; nothing below needs that.) -/
class LeftSimpleS0 (M : Type*) [Monoid M] : Prop where
  exists_mul_eq : ∀ {m m' : M}, m ≠ 1 → m' ≠ 1 → ∃ n : M, n * m = m'

/-- (M3) Every finite subset `E ⊆ S₀` has a common left identity `e ∈ S₀`: `e * m = m` for
`m ∈ E`. (With `E = ∅` this says `S₀ ≠ ∅`.) -/
class CommonLeftIdentity (M : Type*) [Monoid M] : Prop where
  exists_common : ∀ E : Finset M, (∀ m ∈ E, m ≠ 1) → ∃ e : M, e ≠ 1 ∧ ∀ m ∈ E, e * m = m

/-- The bundled admissibility axioms (M1)–(M3) plus left cancellation. Faithfulness of the action on the field
and the colour families (`ColourFamilies`) are separate hypotheses. -/
class Admissible (M : Type*) [Monoid M] : Prop
    extends S0Ideal M, LeftSimpleS0 M, CommonLeftIdentity M, IsLeftCancelMul M

section Monoid

variable {M : Type*} [Monoid M]

theorem eq_one_of_mul_eq_one_left [S0Ideal M] {a b : M} (h : a * b = 1) : a = 1 :=
  S0Ideal.eq_one_of_mul_eq_one_left h

theorem eq_one_of_mul_eq_one_right [S0Ideal M] {a b : M} (h : a * b = 1) : b = 1 := by
  have ha := eq_one_of_mul_eq_one_left h
  rwa [ha, one_mul] at h

theorem mul_ne_one_of_left [S0Ideal M] {a : M} (b : M) (ha : a ≠ 1) : a * b ≠ 1 :=
  fun h => ha (eq_one_of_mul_eq_one_left h)

theorem mul_ne_one_of_right [S0Ideal M] (a : M) {b : M} (hb : b ≠ 1) : a * b ≠ 1 :=
  fun h => hb (eq_one_of_mul_eq_one_right h)

theorem mul_eq_one_iff' [S0Ideal M] {a b : M} : a * b = 1 ↔ a = 1 ∧ b = 1 :=
  ⟨fun h => ⟨eq_one_of_mul_eq_one_left h, eq_one_of_mul_eq_one_right h⟩,
    fun h => by rw [h.1, h.2, one_mul]⟩

/-- (M3) with `E = ∅`: `S₀` is nonempty. -/
theorem exists_ne_one [CommonLeftIdentity M] : ∃ m : M, m ≠ 1 := by
  obtain ⟨e, he, -⟩ := CommonLeftIdentity.exists_common (∅ : Finset M) (by simp)
  exact ⟨e, he⟩

end Monoid

/-! ### The skew monoid ring, augmentation and the ideal `U` -/

variable {F : Type*} [Field F] {M : Type*} [Monoid M] [MulSemiringAction M F]

/-- A field endomorphism is injective: `m • f = 0 ↔ f = 0`. -/
theorem smul_eq_zero_iff (m : M) {f : F} : m • f = 0 ↔ f = 0 := by
  constructor
  · intro h
    exact (MulSemiringAction.toRingHom M F m).injective (by simpa using h)
  · rintro rfl; exact smul_zero m

theorem smul_ne_zero' (m : M) {f : F} (hf : f ≠ 0) : m • f ≠ 0 :=
  fun h => hf ((smul_eq_zero_iff m).mp h)

/-- Coefficients of a product with a monomial on the left. -/
theorem coeff_single_mul_eq_sum [DecidableEq M] (b : M) (c : F) (x : SkewMonoidAlgebra F M)
    (y : M) :
    (single b c * x).coeff y =
      ∑ n ∈ x.support, if b * n = y then c * b • x.coeff n else 0 := by
  rw [coeff_mul, coeff_single, Finsupp.sum_single_index (by simp)]
  rfl

/-- The coefficient of `1` of a product, when `S₀` is an ideal: it is the product of the
coefficients of `1`. -/
theorem coeff_mul_one [S0Ideal M] (x y : SkewMonoidAlgebra F M) :
    (x * y).coeff 1 = x.coeff 1 * y.coeff 1 := by
  rw [coeff_mul_antidiagonal_of_finset x y 1 {(1, 1)}]
  · simp
  · intro p
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · intro h; exact Prod.ext (eq_one_of_mul_eq_one_left h) (eq_one_of_mul_eq_one_right h)

variable (F M) in
/-- The **augmentation** `ε : F ∗ M → F`, the coefficient of `1` (`R/U ≅ F`). It is
a ring homomorphism because `S₀` is an ideal of `M`. -/
noncomputable def aug [S0Ideal M] : SkewMonoidAlgebra F M →+* F where
  toFun x := x.coeff 1
  map_one' := by simp
  map_mul' x y := coeff_mul_one x y
  map_zero' := by simp
  map_add' x y := by simp [coeff_add]

@[simp] theorem aug_apply [S0Ideal M] (x : SkewMonoidAlgebra F M) : aug F M x = x.coeff 1 := rfl

theorem aug_single [S0Ideal M] (m : M) (f : F) [Decidable (m = 1)] :
    aug F M (single m f) = if m = 1 then f else 0 := by
  classical
  by_cases h : m = 1
  · subst h; simp
  · simp [h, coeff_single, Ne.symm h]

theorem aug_surjective [S0Ideal M] : Function.Surjective (aug F M) :=
  fun f => ⟨single 1 f, by simp [coeff_single]⟩

variable (F M) in
/-- The two-sided ideal `U = ⊕_{m ∈ S₀} F m`, the kernel of the augmentation. -/
noncomputable def U [S0Ideal M] : TwoSidedIdeal (SkewMonoidAlgebra F M) :=
  TwoSidedIdeal.ker (aug F M)

theorem mem_U [S0Ideal M] {x : SkewMonoidAlgebra F M} : x ∈ U F M ↔ x.coeff 1 = 0 := by
  rw [U, TwoSidedIdeal.mem_ker, aug_apply]

theorem mem_U_iff_support [S0Ideal M] {x : SkewMonoidAlgebra F M} :
    x ∈ U F M ↔ ∀ m ∈ x.support, m ≠ 1 := by
  rw [mem_U]
  constructor
  · rintro h m hm rfl
    exact (mem_support_iff.mp hm) h
  · intro h
    by_contra h'
    exact h 1 (mem_support_iff.mpr h') rfl

theorem single_mem_U [S0Ideal M] {m : M} (hm : m ≠ 1) (f : F) : single m f ∈ U F M := by
  classical
  simp [mem_U, coeff_single, hm]

theorem aug_eq_zero_of_mem_U [S0Ideal M] {x : SkewMonoidAlgebra F M} (hx : x ∈ U F M) :
    aug F M x = 0 := mem_U.mp hx

/-- `x - ε(x)` lies in `U`. -/
theorem sub_single_aug_mem_U [S0Ideal M] (x : SkewMonoidAlgebra F M) :
    x - single 1 (aug F M x) ∈ U F M := by
  rw [mem_U, coeff_sub]
  simp [coeff_single]

theorem U_asIdeal_eq_ker [S0Ideal M] : (U F M).asIdeal = RingHom.ker (aug F M) := by
  ext x
  rw [TwoSidedIdeal.mem_asIdeal, RingHom.mem_ker, U, TwoSidedIdeal.mem_ker]

/-- **`R ⧸ U ≃+* F`**. -/
noncomputable def quotientUEquiv [S0Ideal M] :
    (SkewMonoidAlgebra F M ⧸ (U F M).asIdeal) ≃+* F :=
  (Ideal.quotEquivOfEq U_asIdeal_eq_ker).trans
    (RingHom.quotientKerEquivOfSurjective aug_surjective)

/-- `U ≠ ⊤`. -/
theorem one_notMem_U [S0Ideal M] : (1 : SkewMonoidAlgebra F M) ∉ U F M := by
  rw [mem_U]; simp

theorem U_ne_top [S0Ideal M] : U F M ≠ ⊤ :=
  fun h => one_notMem_U (by rw [h]; trivial)

/-- `U ≠ ⊥` once `S₀ ≠ ∅`. -/
theorem U_ne_bot [S0Ideal M] [CommonLeftIdentity M] : U F M ≠ ⊥ := by
  obtain ⟨m, hm⟩ := exists_ne_one (M := M)
  intro h
  have := single_mem_U (F := F) hm 1
  rw [h, TwoSidedIdeal.mem_bot, single_eq_zero] at this
  exact one_ne_zero this

/-! ### Monomial calculus -/

/-- Left multiplication by `single 1 f` is the `F`-scalar action: left ideals are `F`-subspaces. -/
theorem single_one_mul_eq_smul (f : F) (x : SkewMonoidAlgebra F M) :
    single 1 f * x = f • x := by
  ext n
  rw [coeff_single_one_mul, coeff_smul, Finsupp.smul_apply, smul_eq_mul]

/-- If `e` fixes every monomial of `x` from the left, then `single e c * x` has coefficients
`c * e(x_n)`. -/
theorem coeff_single_mul_of_forall_mul_eq {e : M} (c : F) {x : SkewMonoidAlgebra F M}
    (he : ∀ n ∈ x.support, e * n = n) (y : M) :
    (single e c * x).coeff y = c * e • x.coeff y := by
  classical
  rw [coeff_single_mul_eq_sum,
    Finset.sum_congr rfl (g := fun n => if n = y then c * e • x.coeff n else 0)
      (fun n hn => by rw [he n hn]),
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, smul_zero, mul_zero]

/-- **Left cancellation gives `r(m) = 0`**: `single m c * x = 0` with `c ≠ 0`
forces `x = 0`. -/
theorem eq_zero_of_single_mul_eq_zero [IsLeftCancelMul M] {m : M} {c : F} (hc : c ≠ 0)
    {x : SkewMonoidAlgebra F M} (h : single m c * x = 0) : x = 0 := by
  ext n
  have := congrArg (fun z => z.coeff (m * n)) h
  simp only [coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  rw [coeff_single_mul_aux x (z := n) (fun a => ⟨fun h => mul_left_cancel h, fun h => h ▸ rfl⟩),
    mul_eq_zero] at this
  rcases this with h | h
  · exact absurd h hc
  · simpa using (smul_eq_zero_iff m).mp h

/-! ### (U2): left local units in `U` -/

/-- **(U2)** Every `x ∈ U` has a left unit `w ∈ U`: `w * x = x`. Induction on the number of
terms, using a common left identity `e` of the support (M3) and `w₁ = (f₁ / e(f₁)) · e`. -/
theorem exists_leftUnit [S0Ideal M] [CommonLeftIdentity M] (x : SkewMonoidAlgebra F M)
    (hx : x ∈ U F M) : ∃ w ∈ U F M, w * x = x := by
  classical
  induction hcard : x.support.card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases h0 : x = 0
  · exact ⟨0, zero_mem _, by simp [h0]⟩
  obtain ⟨m₁, hm₁⟩ : x.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, support_eq_empty]; exact h0
  obtain ⟨e, he1, he⟩ := CommonLeftIdentity.exists_common x.support (mem_U_iff_support.mp hx)
  have hxm₁ : x.coeff m₁ ≠ 0 := mem_support_iff.mp hm₁
  have hexm₁ : e • x.coeff m₁ ≠ 0 := smul_ne_zero' e hxm₁
  set c := x.coeff m₁ / (e • x.coeff m₁) with hc
  have hw₁ : ∀ y, (single e c * x).coeff y = c * e • x.coeff y :=
    coeff_single_mul_of_forall_mul_eq c he
  set x' := x - single e c * x with hx'
  have hx'U : x' ∈ U F M := sub_mem hx ((U F M).mul_mem_left _ _ hx)
  have hcoeff : ∀ y, x'.coeff y = x.coeff y - c * e • x.coeff y := fun y => by
    rw [hx', coeff_sub, Finsupp.sub_apply, hw₁]
  have hsub : x'.support ⊆ x.support.erase m₁ := by
    intro y hy
    rw [mem_support_iff, hcoeff] at hy
    rw [Finset.mem_erase, mem_support_iff]
    refine ⟨?_, fun h => hy (by rw [h]; simp)⟩
    rintro rfl
    apply hy
    rw [hc, div_mul_cancel₀ _ hexm₁, sub_self]
  have hlt : x'.support.card < n := by
    calc x'.support.card ≤ (x.support.erase m₁).card := Finset.card_le_card hsub
      _ < x.support.card := Finset.card_erase_lt_of_mem hm₁
      _ = n := hcard
  obtain ⟨w', hw'U, hw'⟩ := ih _ hlt x' hx'U rfl
  refine ⟨single e c + w' - w' * single e c, ?_, ?_⟩
  · have h1 := single_mem_U (F := F) he1 c
    exact sub_mem (add_mem h1 hw'U) ((U F M).mul_mem_left _ _ h1)
  · calc (single e c + w' - w' * single e c) * x
          = single e c * x + w' * (x - single e c * x) := by noncomm_ring
      _ = x := by rw [← hx', hw', hx']; abel

/-- **(U2), finite form**: every finite subset of `U` has a common left unit in `U`. -/
theorem exists_leftUnit_finset [S0Ideal M] [CommonLeftIdentity M]
    (s : Finset (SkewMonoidAlgebra F M)) (hs : ∀ x ∈ s, x ∈ U F M) :
    ∃ w ∈ U F M, ∀ x ∈ s, w * x = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert y s hy ih =>
    obtain ⟨w, hwU, hw⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    have hyU := hs y (Finset.mem_insert_self y s)
    obtain ⟨w', hw'U, hw'⟩ :=
      exists_leftUnit (y - w * y) (sub_mem hyU ((U F M).mul_mem_left _ _ hyU))
    refine ⟨w + w' - w' * w, sub_mem (add_mem hwU hw'U) ((U F M).mul_mem_left _ _ hwU), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · calc (w + w' - w' * w) * x = w * x + w' * (x - w * x) := by noncomm_ring
        _ = x := by rw [hw']; abel
    · have hwx := hw x hx
      calc (w + w' - w' * w) * x = w * x + w' * x - w' * (w * x) := by noncomm_ring
        _ = x := by rw [hwx]; abel

/-! ### The coefficient trick and the two-sided ideals -/

/-- **Coefficient trick**: `m₁(g) a - a g = Σ f_i (m₁(g) - m_i(g)) m_i`. -/
theorem coeff_trick (a : SkewMonoidAlgebra F M) (m₁ : M) (g : F) (n : M) :
    (single 1 (m₁ • g) * a - a * single 1 g).coeff n = a.coeff n * (m₁ • g - n • g) := by
  rw [coeff_sub, Finsupp.sub_apply, coeff_single_one_mul, coeff_mul_single_one]
  ring

/-- With a faithful action, every nonzero two-sided ideal contains a nonzero monomial
(fewest-terms argument plus the coefficient trick). -/
theorem exists_single_mem_of_ne_bot [FaithfulSMul M F]
    {I : TwoSidedIdeal (SkewMonoidAlgebra F M)} (hI : I ≠ ⊥) :
    ∃ m : M, ∃ f : F, f ≠ 0 ∧ single m f ∈ I := by
  classical
  have hex : ∃ n, ∃ x ∈ I, x ≠ 0 ∧ x.support.card = n := by
    by_contra h
    apply hI
    refine le_antisymm (fun x hx => (TwoSidedIdeal.mem_bot _).mpr ?_) bot_le
    by_contra hx0
    exact h ⟨_, x, hx, hx0, rfl⟩
  obtain ⟨x, hxI, hx0, hcard⟩ := Nat.find_spec hex
  have hmin := fun k (hk : k < Nat.find hex) => Nat.find_min hex hk
  obtain ⟨m₁, hm₁⟩ : x.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, support_eq_empty]; exact hx0
  have hone : ∀ n, n ≠ m₁ → x.coeff n = 0 := by
    intro m₂ hne
    by_contra hm₂
    obtain ⟨g, hg⟩ : ∃ g : F, m₁ • g ≠ m₂ • g := by
      by_contra hcon
      push Not at hcon
      exact hne (FaithfulSMul.eq_of_smul_eq_smul hcon).symm
    set y := single 1 (m₁ • g) * x - x * single 1 g with hy
    have hyI : y ∈ I := sub_mem (I.mul_mem_left _ _ hxI) (I.mul_mem_right _ _ hxI)
    have hy0 : y ≠ 0 := by
      intro h
      have := congrArg (fun z => z.coeff m₂) h
      simp only [hy, coeff_trick, coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_eq_zero,
        sub_eq_zero] at this
      rcases this with h | h
      · exact hm₂ h
      · exact hg h
    have hsub : y.support ⊆ x.support.erase m₁ := by
      intro n hn
      rw [mem_support_iff, hy, coeff_trick] at hn
      rw [Finset.mem_erase, mem_support_iff]
      refine ⟨?_, fun h => hn (by rw [h, zero_mul])⟩
      rintro rfl
      exact hn (by rw [sub_self, mul_zero])
    have hlt : y.support.card < Nat.find hex := by
      calc y.support.card ≤ (x.support.erase m₁).card := Finset.card_le_card hsub
        _ < x.support.card := Finset.card_erase_lt_of_mem hm₁
        _ = Nat.find hex := hcard
    exact hmin _ hlt ⟨y, hyI, hy0, rfl⟩
  refine ⟨m₁, x.coeff m₁, mem_support_iff.mp hm₁, ?_⟩
  have : x = single m₁ (x.coeff m₁) := by
    ext n
    rw [coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · exact hone n (Ne.symm h)
  rwa [← this]

/-- A monomial `single 1 f` with `f ≠ 0` is a unit. -/
theorem eq_top_of_single_one_mem {I : TwoSidedIdeal (SkewMonoidAlgebra F M)} {f : F}
    (hf : f ≠ 0) (h : single 1 f ∈ I) : I = ⊤ := by
  apply TwoSidedIdeal.eq_top
  have := I.mul_mem_left (single 1 f⁻¹) _ h
  rwa [single_mul_single, one_mul, one_smul, inv_mul_cancel₀ hf, single_one_one] at this

/-- `U = R m R` for every `m ∈ S₀`: a two-sided ideal containing a nonzero monomial contains
`U` (M2). -/
theorem U_le_of_single_mem [S0Ideal M] [LeftSimpleS0 M]
    {I : TwoSidedIdeal (SkewMonoidAlgebra F M)} {m : M} {f : F} (hf : f ≠ 0)
    (h : single m f ∈ I) : U F M ≤ I := by
  classical
  by_cases hm : m = 1
  · subst hm
    rw [eq_top_of_single_one_mem hf h]
    exact le_top
  intro x hx
  rw [← sum_coeff_single x, Finsupp.sum]
  refine sum_mem fun n hn => ?_
  have hn1 : n ≠ 1 := mem_U_iff_support.mp hx n (by rwa [support_coeff] at hn)
  obtain ⟨n', hn'⟩ := LeftSimpleS0.exists_mul_eq hm hn1
  have hmul := I.mul_mem_left (single n' (x.coeff n / (n' • f))) _ h
  rwa [single_mul_single, hn', div_mul_cancel₀ _ (smul_ne_zero' n' hf)] at hmul

/-- Every nonzero two-sided ideal contains `U`. -/
theorem U_le_of_ne_bot [S0Ideal M] [LeftSimpleS0 M] [FaithfulSMul M F]
    {I : TwoSidedIdeal (SkewMonoidAlgebra F M)} (hI : I ≠ ⊥) : U F M ≤ I := by
  obtain ⟨m, f, hf, h⟩ := exists_single_mem_of_ne_bot hI
  exact U_le_of_single_mem hf h

/-- A two-sided ideal not contained in `U` is everything. -/
theorem eq_top_of_not_le_U [S0Ideal M] {I : TwoSidedIdeal (SkewMonoidAlgebra F M)}
    (hUI : U F M ≤ I) (h : ¬ I ≤ U F M) : I = ⊤ := by
  obtain ⟨y, hyI, hyU⟩ := Set.not_subset.mp h
  have hy : aug F M y ≠ 0 := fun h' => hyU (mem_U.mpr h')
  have : single 1 (aug F M y) ∈ I := by
    have := sub_mem hyI (hUI (sub_single_aug_mem_U y))
    rwa [sub_sub_cancel] at this
  exact eq_top_of_single_one_mem hy this

/-- **The two-sided ideals of `F ∗ M` are exactly `⊥`, `U`, `⊤`**, for a faithful
action. -/
theorem twoSidedIdeal_eq_bot_or_U_or_top [S0Ideal M] [LeftSimpleS0 M] [FaithfulSMul M F]
    (I : TwoSidedIdeal (SkewMonoidAlgebra F M)) : I = ⊥ ∨ I = U F M ∨ I = ⊤ := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  have hUI := U_le_of_ne_bot hI
  by_cases h : I ≤ U F M
  · exact Or.inr (Or.inl (le_antisymm h hUI))
  · exact Or.inr (Or.inr (eq_top_of_not_le_U hUI h))

/-! ### Prime and fully prime -/

/-- `{x | ∀ r, x * r * c = 0}` as a two-sided ideal. -/
noncomputable def leftAnnIdeal (c : SkewMonoidAlgebra F M) :
    TwoSidedIdeal (SkewMonoidAlgebra F M) :=
  TwoSidedIdeal.mk' {x | ∀ r, x * r * c = 0} (by simp)
    (fun {x y} hx hy r => by rw [add_mul, add_mul, hx r, hy r, add_zero])
    (fun {x} hx r => by rw [neg_mul, neg_mul, hx r, neg_zero])
    (fun {x y} hy r => by rw [mul_assoc, mul_assoc, ← mul_assoc y, hy r, mul_zero])
    (fun {x y} hx r => by rw [mul_assoc x, hx (y * r)])

/-- `{y | ∀ r, c * r * y = 0}` as a two-sided ideal. -/
noncomputable def rightAnnIdeal (c : SkewMonoidAlgebra F M) :
    TwoSidedIdeal (SkewMonoidAlgebra F M) :=
  TwoSidedIdeal.mk' {y | ∀ r, c * r * y = 0} (by simp)
    (fun {x y} hx hy r => by rw [mul_add, hx r, hy r, add_zero])
    (fun {x} hx r => by rw [mul_neg, hx r, neg_zero])
    (fun {x y} hy r => by rw [← mul_assoc, mul_assoc c, hy (r * x)])
    (fun {x y} hx r => by rw [← mul_assoc, hx r, zero_mul])

theorem mem_leftAnnIdeal {c x : SkewMonoidAlgebra F M} :
    x ∈ leftAnnIdeal c ↔ ∀ r, x * r * c = 0 := by
  rw [leftAnnIdeal, TwoSidedIdeal.mem_mk']; rfl

theorem mem_rightAnnIdeal {c y : SkewMonoidAlgebra F M} :
    y ∈ rightAnnIdeal c ↔ ∀ r, c * r * y = 0 := by
  rw [rightAnnIdeal, TwoSidedIdeal.mem_mk']; rfl

/-- **`F ∗ M` is prime** (`P_9`), for a faithful action. -/
theorem P_9_skewMonoidAlgebra [S0Ideal M] [LeftSimpleS0 M] [FaithfulSMul M F] :
    P_9 (SkewMonoidAlgebra F M) := by
  intro a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have haK : a ∈ leftAnnIdeal b := mem_leftAnnIdeal.mpr hab
  have hK : leftAnnIdeal b ≠ ⊥ := fun h => ha (by rwa [h, TwoSidedIdeal.mem_bot] at haK)
  rcases twoSidedIdeal_eq_bot_or_U_or_top (leftAnnIdeal b) with h | h | h
  · exact hK h
  · -- some `m ≠ 1` occurs in `a ∈ U`
    rw [h] at haK
    obtain ⟨m, hm⟩ : a.support.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty, Ne, support_eq_empty]; exact ha
    have hm1 := mem_U_iff_support.mp haK m hm
    have hsK : single m (1 : F) ∈ leftAnnIdeal b := by rw [h]; exact single_mem_U hm1 1
    have hbL : b ∈ rightAnnIdeal (single m (1 : F)) :=
      mem_rightAnnIdeal.mpr (mem_leftAnnIdeal.mp hsK)
    have hL : rightAnnIdeal (single m (1 : F)) ≠ ⊥ :=
      fun h' => hb (by rwa [h', TwoSidedIdeal.mem_bot] at hbL)
    have hsL := U_le_of_ne_bot hL (single_mem_U (F := F) hm1 1)
    have := mem_rightAnnIdeal.mp hsL 1
    rw [mul_one, single_mul_single, smul_one, mul_one, single_eq_zero] at this
    exact one_ne_zero this
  · have h1 : (1 : SkewMonoidAlgebra F M) ∈ leftAnnIdeal b := by rw [h]; trivial
    have := mem_leftAnnIdeal.mp h1 1
    rw [one_mul, one_mul] at this
    exact hb this

/-- **`F ∗ M` is fully prime** (`P_17`): its proper ideals `⊥` and `U` are prime (`R/U ≅ F`). -/
theorem P_17_skewMonoidAlgebra [S0Ideal M] [LeftSimpleS0 M] [FaithfulSMul M F] :
    P_17 (SkewMonoidAlgebra F M) := by
  intro I hI
  rw [prime_quotient_iff]
  rcases twoSidedIdeal_eq_bot_or_U_or_top I with rfl | rfl | rfl
  · intro a b hab
    simp only [TwoSidedIdeal.mem_bot] at hab ⊢
    exact P_9_skewMonoidAlgebra a b hab
  · intro a b hab
    have := mem_U.mp (hab 1)
    rw [coeff_mul_one, coeff_mul_one] at this
    simp only [coeff_one, Finsupp.single_eq_same, mul_one, mul_eq_zero] at this
    rcases this with h | h
    · exact Or.inl (mem_U.mpr h)
    · exact Or.inr (mem_U.mpr h)
  · exact absurd rfl hI

/-! ### No right local units; idempotents -/

/-- **`l(1 - w) = 0` for `w ∈ U`**: `b = b * w` with `w ∈ U` forces `b = 0`. A
monomial of `b` that is maximal for "`x = y * s` with `s ∈ S₀`" (a strict order by left
cancellation and (M1)) cannot occur in `b * w`. -/
theorem eq_zero_of_eq_mul_of_mem_U [S0Ideal M] [IsLeftCancelMul M]
    {b w : SkewMonoidAlgebra F M} (hw : w ∈ U F M) (h : b = b * w) : b = 0 := by
  classical
  by_contra hb
  have key : ∀ x ∈ b.support, ∃ y ∈ b.support, ∃ s : M, s ≠ 1 ∧ x = y * s := by
    intro x hx
    have hx' : x ∈ (b * w).support := by rwa [← h]
    obtain ⟨y, hy, s, hs, rfl⟩ := Finset.mem_mul.mp (support_mul b w hx')
    exact ⟨y, hy, s, mem_U_iff_support.mp hw s hs, rfl⟩
  let r : b.support → b.support → Prop := fun y x => ∃ s : M, s ≠ 1 ∧ x.val = y.val * s
  have : IsTrans b.support r :=
    ⟨fun _ _ _ ⟨s, hs, hb'⟩ ⟨t, _, hc⟩ =>
      ⟨s * t, mul_ne_one_of_left t hs, by rw [hc, hb', mul_assoc]⟩⟩
  have : Std.Irrefl r :=
    ⟨fun a ⟨s, hs, ha⟩ => hs (mul_left_cancel (a := a.val) (by rw [mul_one]; exact ha.symm))⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨x₀, hx₀⟩ : b.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, support_eq_empty]; exact hb
  obtain ⟨x, -, hmin⟩ := wf.has_min Set.univ ⟨⟨x₀, hx₀⟩, trivial⟩
  obtain ⟨y, hy, s, hs, hxy⟩ := key x.val x.property
  exact hmin ⟨y, hy⟩ trivial ⟨s, hs, hxy⟩

/-- **The only idempotents of `F ∗ M` are `0` and `1`**. -/
theorem isIdempotentElem_iff [S0Ideal M] [IsLeftCancelMul M] {e : SkewMonoidAlgebra F M} :
    IsIdempotentElem e ↔ e = 0 ∨ e = 1 := by
  constructor
  · intro he
    have hε : aug F M e * aug F M e = aug F M e := by rw [← map_mul, he.eq]
    have : aug F M e = 0 ∨ aug F M e = 1 := by
      rcases mul_eq_zero.mp (show aug F M e * (aug F M e - 1) = 0 by
        rw [mul_sub, hε, mul_one, sub_self]) with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases this with h | h
    · exact Or.inl (eq_zero_of_eq_mul_of_mem_U (mem_U.mpr h) he.eq.symm)
    · right
      have hfU : 1 - e ∈ U F M := mem_U.mpr (by
        rw [coeff_sub, Finsupp.sub_apply, coeff_one, Finsupp.single_eq_same, ← aug_apply, h,
          sub_self])
      have hf : 1 - e = (1 - e) * (1 - e) := by
        rw [sub_mul, mul_sub, mul_sub, he.eq]; noncomm_ring
      exact (sub_eq_zero.mp (eq_zero_of_eq_mul_of_mem_U hfU hf)).symm
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-- **`F ∗ M` is Abelian** (`P_40`): its idempotents `0, 1` are central. -/
theorem P_40_skewMonoidAlgebra [S0Ideal M] [IsLeftCancelMul M] :
    P_40 (SkewMonoidAlgebra F M) := by
  intro e he x
  rcases isIdempotentElem_iff.mp he with rfl | rfl <;> simp

end SkewMonoidField

end DartLean
