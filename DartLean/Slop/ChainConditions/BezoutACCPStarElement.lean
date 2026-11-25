module

public import DartLean.Slop.ChainConditions.BassTheoremP
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.Radicals.TNilpotent
public import DartLean.Slop.Localization.OpNonZeroDivisors
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.RingProperties.P_24.Def
public import TauCeti.RingTheory.Jacobson.MulOpposite
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-! # (★)-elements in left Bezout rings with ACC on principal right ideals

Call `a ∈ R` a **(★)-element** (`IsStarElement a`) if every factorization `a = c d` has
`l(d) = 0` and `r(c) = 0`.  The condition is self-dual: `a` is a (★)-element of `R` iff `op a` is
one of `Rᵐᵒᵖ` (`IsStarElement.op_iff`).

## Perfect quotients

Let `R` be **left Bezout** with **ACC on principal right ideals** and `a` a (★)-element.

* `BezoutStar.exists_mem_span_pair` — for every chain `R y₀ ⊇ R y₁ ⊇ ⋯` given by `yₙ₊₁ = sₙ yₙ`
  there is `n` with `yₙ ∈ R yₘ + R a` for all `m ≥ n`.  (`Lₙ = R yₙ + R a = R dₙ` is principal and
  descending; writing `a = cₙ dₙ`, `l(dₙ) = 0` makes `Lₘ ⊆ Lₙ` give `cₙ R ⊆ cₘ R`, and `r(cₙ) = 0`
  makes `cₘ R = cₙ R` give `Lₙ ⊆ Lₘ`; right ACCP stops the `cₙ R`.)
* `BezoutStar.isDCCPrincipalRight_quotient` — hence for every two-sided ideal `T` of `Rᵐᵒᵖ`
  containing `op a` (i.e. every two-sided ideal of `R` containing `a`), `Rᵐᵒᵖ ⧸ T` has DCC on
  principal right ideals: `R ⧸ T` has DCC on principal *left* ideals, so (Bass's Theorem P,
  `IsDCCPrincipalRight.isLeftPerfectRing`) `R ⧸ T` is right perfect.
* `BezoutStar.exists_covBy_of_not_le_smul` — consequently, over `A = Rᵐᵒᵖ`, any submodule `N`
  with `N ≠ T • N` has a maximal submodule (a right perfect ring is a right max ring, and
  `N ⧸ T N` is a nonzero `R ⧸ T`-module).
* `BezoutStar.P_24_of_mem_jacobson` — if `J(R)` contains a (★)-element, `R` is
  semilocal (`R ⧸ J` is semiprimitive with DCC on principal left ideals).

## Where (★)-elements come from

* `BezoutStar.isStarElement_of_mem_nonZeroDivisors` — in a semiprime ring that is Goldie on
  either side every regular element is a (★)-element.  (Left side: for `a = c d`, `l(c) = 0` so
  `c` is regular (Lam (11.14)(a)); if `r d = 0`, the Ore condition `u r = v c` with `u` regular gives
  `v a = u r d = 0`, so `v = 0` and `r = 0`.  The right side is the mirror.)
* `BezoutStar.exists_regular_add_ann` — in a semiprime left Goldie ring, for a two-sided ideal
  `I` with annihilator `E`, the essential left ideal `I ⊕ E` contains a regular `c + e`.

Source: no published source is known for the main results; Bass's Theorem P (Lam, *A First Course
in Noncommutative Rings*, 2nd ed., (23.20)) and Goldie's theorem (Lam, *Lectures on Modules and
Rings*, (11.13), (11.14)) are the cited inputs.
-/

namespace DartLean

namespace BezoutStar

universe u

open MulOpposite

section Star

variable {R : Type*} [Ring R]

/-- `a` is a **(★)-element**: every factorization `a = c d` has `l(d) = 0` and `r(c) = 0`. -/
def IsStarElement (a : R) : Prop :=
  ∀ c d : R, a = c * d → (∀ r : R, r * d = 0 → r = 0) ∧ (∀ z : R, c * z = 0 → z = 0)

/-- The (★) condition is self-dual. -/
theorem IsStarElement.of_op {a : R} (h : IsStarElement (op a)) : IsStarElement a := by
  intro c d hcd
  obtain ⟨h1, h2⟩ := h (op d) (op c) (by rw [hcd, op_mul])
  refine ⟨fun r hr => op_injective (h2 (op r) (by rw [← op_mul, hr, op_zero])),
    fun z hz => op_injective (h1 (op z) (by rw [← op_mul, hz, op_zero]))⟩

theorem IsStarElement.op_iff {a : R} : IsStarElement (op a) ↔ IsStarElement a := by
  refine ⟨IsStarElement.of_op, fun h => IsStarElement.of_op (R := Rᵐᵒᵖ) ?_⟩
  intro c d hcd
  obtain ⟨h1, h2⟩ := h c.unop.unop d.unop.unop (by
    have := congrArg (fun x => x.unop.unop) hcd
    simpa using this)
  exact ⟨fun r hr => by
      simpa using h1 r.unop.unop (by simpa using congrArg (fun x => x.unop.unop) hr),
    fun z hz => by
      simpa using h2 z.unop.unop (by simpa using congrArg (fun x => x.unop.unop) hz)⟩

/-- **In a semiprime, left nonsingular ring of finite left uniform dimension, every regular
element is a (★)-element.** -/
theorem isStarElement_of_mem_nonZeroDivisors_left
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hns : IsLeftNonsingular R)
    (hdim : HasFiniteUniformDimension R R) {a : R} (ha : a ∈ nonZeroDivisors R) :
    IsStarElement a := by
  obtain ⟨har, hal⟩ := mem_nonZeroDivisors_iff.mp ha
  intro c d hcd
  have hc : c ∈ nonZeroDivisors R :=
    Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot hdim hns fun r hr =>
      hal r (by rw [hcd, ← mul_assoc, hr, zero_mul])
  refine ⟨fun r hr => ?_, (mem_nonZeroDivisors_iff.mp hc).1⟩
  obtain ⟨u, v, huv⟩ := Goldie.exists_ore_of_nonsingular hsemi hns hdim r ⟨c, hc⟩
  have hv : v = 0 := hal v (by rw [hcd, ← mul_assoc, ← huv, mul_assoc, hr, mul_zero])
  rw [hv, zero_mul] at huv
  exact (mem_nonZeroDivisors_iff.mp u.property).1 r huv

/-- **In a semiprime ring that is Goldie on either side, every regular element is a
(★)-element.** -/
theorem isStarElement_of_mem_nonZeroDivisors (h11 : P_11 R)
    (h86 : P_86.left R ∨ P_86.right R) {a : R} (ha : a ∈ nonZeroDivisors R) :
    IsStarElement a := by
  rcases h86 with ⟨hdim, hacc⟩ | ⟨hdim, hacc⟩
  · exact isStarElement_of_mem_nonZeroDivisors_left h11
      (Goldie.isLeftNonsingular_of_semiprime h11 hacc) hdim ha
  · have h11' : P_11 Rᵐᵒᵖ := P_11.symmetric h11
    exact IsStarElement.of_op (isStarElement_of_mem_nonZeroDivisors_left h11'
      (Goldie.isLeftNonsingular_of_semiprime h11' hacc) hdim
      (op_mem_nonZeroDivisors_iff.mpr ha))

end Star

section Annihilator

variable {R : Type*} [Ring R]

/-- **A regular element in `I ⊕ ann(I)`.**  In a semiprime, left nonsingular ring of finite left
uniform dimension, a two-sided ideal `I` and its (two-sided) annihilator `E` span an essential left
ideal, which therefore contains a regular element `c + e`. -/
theorem exists_regular_add_ann_left
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hns : IsLeftNonsingular R)
    (hdim : HasFiniteUniformDimension R R) (I : Ideal R) (hIr : ∀ i ∈ I, ∀ r : R, i * r ∈ I) :
    ∃ c ∈ I, ∃ e : R, (∀ i ∈ I, e * i = 0 ∧ i * e = 0) ∧ c + e ∈ nonZeroDivisors R := by
  set E : Ideal R := leftAnnihilator (I : Set R) with hEdef
  have hIE : ∀ i ∈ I, ∀ e ∈ E, i * e = 0 := by
    intro i hi e he
    apply hsemi
    intro r
    have : e * (r * i) = 0 := he _ (I.smul_mem r hi)
    rw [show i * e * r * (i * e) = i * (e * (r * i)) * e by simp only [mul_assoc], this,
      mul_zero, zero_mul]
  have hannr : ∀ z : R, (∀ i ∈ I, i * z = 0) → z ∈ E := by
    intro z hz i hi
    apply hsemi
    intro r
    have : i * r * z = 0 := hz _ (hIr i hi r)
    rw [show z * i * r * (z * i) = z * (i * r * z) * i by simp only [mul_assoc], this,
      mul_zero, zero_mul]
  have hess : IsEssential (I ⊔ E) := by
    intro L hL hLE
    apply hL
    rw [eq_bot_iff]
    intro l hl
    have h1 : ∀ i ∈ I, i * l = 0 := by
      intro i hi
      have hmem : i * l ∈ (I ⊔ E) ⊓ L :=
        ⟨Submodule.mem_sup_left (hIr i hi l), L.smul_mem i hl⟩
      rw [hLE] at hmem
      exact (Submodule.mem_bot R).mp hmem
    have hmem : l ∈ (I ⊔ E) ⊓ L := ⟨Submodule.mem_sup_right (hannr l h1), hl⟩
    rw [hLE] at hmem
    exact hmem
  obtain ⟨x, hxmem, hxreg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hsemi hns hdim hess
  obtain ⟨c, hcI, e, heE, rfl⟩ := Submodule.mem_sup.mp hxmem
  exact ⟨c, hcI, e, fun i hi => ⟨heE i hi, hIE i hi e heE⟩, hxreg⟩

/-- The version of `exists_regular_add_ann_left` for a semiprime ring that is Goldie on either
side, with the ideal given as a two-sided ideal of `Rᵐᵒᵖ` (a two-sided right ideal of `R`). -/
theorem exists_regular_add_ann (h11 : P_11 R) (h86 : P_86.left R ∨ P_86.right R)
    (I : Ideal Rᵐᵒᵖ) (hIr : ∀ i ∈ I, ∀ r : Rᵐᵒᵖ, i * r ∈ I) :
    ∃ c ∈ I, ∃ e : Rᵐᵒᵖ, (∀ i ∈ I, e * i = 0 ∧ i * e = 0) ∧ c + e ∈ nonZeroDivisors Rᵐᵒᵖ := by
  rcases h86 with ⟨hdim, hacc⟩ | ⟨hdim, hacc⟩
  · let I' : Ideal R :=
      { carrier := {x | op x ∈ I}
        add_mem' := fun {x y} hx hy => by simpa using I.add_mem hx hy
        zero_mem' := by simp
        smul_mem' := fun a x hx => by
          change op (a * x) ∈ I
          rw [op_mul]; exact hIr _ hx _ }
    have hI'r : ∀ i ∈ I', ∀ r : R, i * r ∈ I' := fun i hi r => by
      change op (i * r) ∈ I
      rw [op_mul]; exact I.smul_mem (op r) hi
    obtain ⟨c, hcI, e, he, hreg⟩ := exists_regular_add_ann_left h11
      (Goldie.isLeftNonsingular_of_semiprime h11 hacc) hdim I' hI'r
    refine ⟨op c, hcI, op e, fun i hi => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := he i.unop (by simpa [I'] using hi)
      refine ⟨?_, ?_⟩
      · rw [← op_unop i, ← op_mul, h2, op_zero]
      · rw [← op_unop i, ← op_mul, h1, op_zero]
    · rw [← op_add]; exact op_mem_nonZeroDivisors_iff.mpr hreg
  · have h11' : P_11 Rᵐᵒᵖ := P_11.symmetric h11
    exact exists_regular_add_ann_left h11' (Goldie.isLeftNonsingular_of_semiprime h11' hacc)
      hdim I hIr

end Annihilator

section LemmaSL

variable {R : Type u} [Ring R]

/-- **Chain form.**  In a left Bezout ring with ACC on principal right ideals, let `a` be
a (★)-element.  For every chain `yₙ₊₁ ∈ R yₙ` there is `n` with `yₙ ∈ R yₘ + R a` for all
`m ≥ n`. -/
theorem exists_mem_span_pair [IsBezout R] (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal})
    {a : R} (ha : IsStarElement a) (y : ℕ → R) (hy : ∀ n, ∃ s, y (n + 1) = s * y n) :
    ∃ n, ∀ m, n ≤ m → y n ∈ Ideal.span {y m, a} := by
  set L : ℕ → Ideal R := fun n => Ideal.span {y n, a} with hL
  have hanti : Antitone L := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [hL, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    obtain ⟨s, hs⟩ := hy n
    refine ⟨?_, Ideal.subset_span (by simp)⟩
    rw [SetLike.mem_coe, hs]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hprin : ∀ n, ∃ d : R, L n = Ideal.span {d} := fun n =>
    (IsBezout.span_pair_isPrincipal (y n) a).principal
  choose d hd using hprin
  have haL : ∀ n, a ∈ L n := fun n => Ideal.subset_span (by simp)
  have hcof : ∀ n, ∃ c : R, a = c * d n := fun n => by
    have := haL n
    rw [hd n] at this
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨c, hc.symm⟩
  choose c hc using hcof
  let P : ℕ → {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := fun n =>
    ⟨Ideal.span {op (c n)}, ⟨_, rfl⟩⟩
  -- `d m ∈ R d n` for `n ≤ m`.
  have hdd : ∀ n m, n ≤ m → ∃ t, d m = t * d n := by
    intro n m hnm
    have : d m ∈ L n := hanti hnm (by rw [hd m]; exact Ideal.mem_span_singleton_self _)
    rw [hd n] at this
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨t, ht.symm⟩
  have hmono : Monotone P := by
    intro n m hnm
    obtain ⟨t, ht⟩ := hdd n m hnm
    have hct : c n = c m * t := by
      have h0 : (c m * t - c n) * d n = 0 := by
        rw [sub_mul, mul_assoc, ← ht, ← hc m, ← hc n, sub_self]
      exact (sub_eq_zero.mp ((ha _ _ (hc n)).1 _ h0)).symm
    change Ideal.span _ ≤ Ideal.span _
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨op t, by rw [hct, op_mul]⟩
  have hwf : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := hacc
  obtain ⟨n, hn⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hwf ⟨P, hmono⟩
  refine ⟨n, fun m hnm => ?_⟩
  have hPeq : P m = P n := (hn m hnm).symm
  have hmem : op (c m) ∈ (P n).val := by
    rw [← hPeq]; exact Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  have hcu : c m = c n * u.unop := by simpa using congrArg unop hu.symm
  have hdn : d n = u.unop * d m := by
    have h0 : c n * (d n - u.unop * d m) = 0 := by
      rw [mul_sub, ← mul_assoc, ← hcu, ← hc m, ← hc n, sub_self]
    exact sub_eq_zero.mp ((ha _ _ (hc n)).2 _ h0)
  have hyn : y n ∈ L n := Ideal.subset_span (by simp)
  change y n ∈ L m
  rw [hd n] at hyn
  rw [hd m]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hyn
  rw [← hw, hdn, ← mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- In a left Bezout ring with ACC on principal right ideals, if a two-sided ideal
`T` of `Rᵐᵒᵖ` contains `op a` for a (★)-element `a`, then `Rᵐᵒᵖ ⧸ T` has DCC on principal right
ideals (i.e. `R ⧸ T` has DCC on principal left ideals, so it is right perfect). -/
theorem isDCCPrincipalRight_quotient [IsBezout R]
    (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}) {a : R} (ha : IsStarElement a)
    (T : Ideal Rᵐᵒᵖ) [T.IsTwoSided] (haT : op a ∈ T) :
    IsDCCPrincipalRight (Rᵐᵒᵖ ⧸ T) := by
  intro b hb
  choose r hr using hb
  have hlift : ∀ x : Rᵐᵒᵖ ⧸ T, ∃ z : R, Ideal.Quotient.mk T (op z) = x := fun x => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨z.unop, by rw [op_unop]⟩
  choose lift hlift using hlift
  let y : ℕ → R := fun n => Nat.rec (lift (b 0)) (fun k yk => lift (r k) * yk) n
  have hy : ∀ n, y (n + 1) = lift (r n) * y n := fun n => rfl
  have hyb : ∀ n, Ideal.Quotient.mk T (op (y n)) = b n := by
    intro n
    induction n with
    | zero => exact hlift (b 0)
    | succ k ih => rw [hy, op_mul, map_mul, ih, hlift, hr]
  obtain ⟨n, hn⟩ := exists_mem_span_pair hacc ha y fun n => ⟨_, hy n⟩
  refine ⟨n, fun m hnm => ?_⟩
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp (hn m hnm)
  have haT' : Ideal.Quotient.mk T (op a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr haT
  refine ⟨Ideal.Quotient.mk T (op u), ?_⟩
  rw [← hyb n, ← hyb m, ← huv, op_add, op_mul, op_mul, map_add, map_mul, map_mul, haT',
    zero_mul, add_zero]

/-- In a left Bezout ring with ACC on principal right ideals, if `J(R)`
contains a (★)-element then `R` is semilocal. -/
theorem P_24_of_mem_jacobson [IsBezout R]
    (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}) {a : R} (ha : IsStarElement a)
    (haJ : a ∈ Ring.jacobson R) : P_24 R := by
  have hdcc := isDCCPrincipalRight_quotient hacc ha (Ring.jacobson Rᵐᵒᵖ)
    (TauCeti.Ring.mem_jacobson_mulOpposite_iff.mpr haJ)
  set S := Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ
  have hss : IsSemisimpleRing (S ⧸ Ring.jacobson S) := hdcc.isSemisimpleRing_quotient_jacobson
  have hbot : Ring.jacobson S = ⊥ := Ring.jacobson_quotient_jacobson Rᵐᵒᵖ
  have e : S ⧸ Ring.jacobson S ≃+* S :=
    (Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot S)
  have : IsSemisimpleRing S := e.isSemisimpleRing
  have hart : IsArtinianRing S := inferInstance
  exact (SymmetricRingProperty.symmetric_iff' R P_24).mpr hart

end LemmaSL

section MaxSub

variable {A : Type u} [Ring A] {M : Type*} [AddCommGroup M] [Module A M]

/-- **Maximal submodules modulo a perfect quotient.**  If `T` is a two-sided ideal of `A` with
`A ⧸ T` having DCC on principal right ideals (so `A ⧸ T` is left perfect, hence a left max ring),
then every submodule `N` with `N ≰ T • N` has a maximal submodule. -/
theorem exists_covBy_of_not_le_smul (T : Ideal A) [T.IsTwoSided]
    (hT : IsDCCPrincipalRight (A ⧸ T)) (N : Submodule A M) (h : ¬ N ≤ T • N) :
    ∃ C : Submodule A M, C ⋖ N := by
  let L : Submodule A N := T • ⊤
  have hL : L ≠ ⊤ := by
    intro hL
    apply h
    have := congrArg (Submodule.map N.subtype) hL
    rw [Submodule.map_smul'', Submodule.map_subtype_top] at this
    exact this.ge
  have : Nontrivial (N ⧸ L) := Submodule.Quotient.nontrivial_iff.mpr hL
  have hTor : Module.IsTorsionBySet A (N ⧸ L) T := by
    rintro x ⟨t, ht⟩
    induction x using Submodule.Quotient.induction_on with
    | H n =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul ht Submodule.mem_top
  let _ := hTor.module
  obtain ⟨hss, hnil⟩ := hT.isLeftPerfectRing
  obtain ⟨C', hC'⟩ := exists_isCoatom_of_isArtinianQuotient_of_isLeftTNilpotent
    (R := A ⧸ T) inferInstance hnil (N ⧸ L)
  have h1 : IsCoatom (Submodule.comap hTor.semilinearMap C') :=
    (Submodule.isCoatom_comap_iff (f := hTor.semilinearMap) Function.surjective_id).mpr hC'
  have h2 : IsCoatom (Submodule.comap L.mkQ (Submodule.comap hTor.semilinearMap C')) :=
    (Submodule.isCoatom_comap_iff (Submodule.mkQ_surjective L)).mpr h1
  have := Submodule.map_covBy_of_injective N.injective_subtype h2.covBy_top
  rw [Submodule.map_subtype_top] at this
  exact ⟨_, this⟩

end MaxSub

end BezoutStar

end DartLean
