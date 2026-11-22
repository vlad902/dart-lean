module

public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Idempotents
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Regular.VonNeumannRegular

@[expose] public section

/-! # Finite reduced rings are commutative

* `isNilpotent_of_mem`: in a finite local ring every non-unit is nilpotent.
* `comm_of_isReduced` (Szabo, Lemma 2.4): a finite reduced ring is commutative, by splitting along
  central idempotents into corners (`comm_of_corners`) down to local rings, which are fields.
* `DartLean.IsIdempotentElem.mul_comm_of_isReduced`: in any reduced ring idempotents are central.
-/

universe u

namespace DartLean.FiniteLocalRing

variable {R : Type u} [Ring R]

section Local

variable [Finite R]

/-- A finite ring whose non-units are all zero is a field (little Wedderburn), so commutative. -/
theorem comm_of_forall_nonunit_eq_zero [Nontrivial R] (h0 : ∀ x : R, ¬ IsUnit x → x = 0)
    (a b : R) : a * b = b * a := by
  have : NoZeroDivisors R := ⟨fun {x y} hxy => by
    by_cases hx : IsUnit x
    · exact Or.inr (hx.mul_right_eq_zero.mp hxy)
    · exact Or.inl (h0 x hx)⟩
  have := NoZeroDivisors.to_isDomain R
  exact (Finite.isDomain_to_isField R).mul_comm a b

theorem nonunit_mul_left {x : R} (hx : ¬ IsUnit x) (r : R) : ¬ IsUnit (r * x) :=
  fun h => hx (isUnit_of_mul_isUnit_right h)

theorem nonunit_mul_right {x : R} (hx : ¬ IsUnit x) (r : R) : ¬ IsUnit (x * r) :=
  fun h => hx (isUnit_of_mul_isUnit_left h)

variable [IsLocalRing R]

variable (R) in
/-- The radical (= the non-units) of a finite local ring, as a `ℤ`-submodule. -/
def J : Submodule ℤ R where
  carrier := {x | ¬ IsUnit x}
  add_mem' ha hb := IsLocalRing.nonunits_add ha hb
  zero_mem' := not_isUnit_zero
  smul_mem' n x hx := by
    rw [zsmul_eq_mul]
    exact nonunit_mul_left hx _

theorem mem_J {x : R} : x ∈ J R ↔ ¬ IsUnit x := Iff.rfl

theorem mem_jacobson {x : R} (hx : x ∈ J R) : x ∈ (⊥ : Ideal R).jacobson := by
  rw [Ideal.mem_jacobson_iff]
  intro y
  have hu : IsUnit (y * x + 1) := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := y * x + 1) (b := -(y * x))
      (by abel) with h | h
    · exact h
    · exact absurd (by simpa using h.neg) (nonunit_mul_left hx y)
  obtain ⟨u, hu⟩ := hu
  refine ⟨↑u⁻¹, ?_⟩
  rw [Ideal.mem_bot, mul_assoc, ← mul_add_one (↑u⁻¹ : R), ← hu, Units.inv_mul, sub_self]

variable (R) in
theorem exists_pow_eq_bot : ∃ t, J R ^ t = ⊥ := by
  obtain ⟨t, ht⟩ := IsArtinianRing.isNilpotent_jacobson (R := R)
  refine ⟨t + 1, eq_bot_iff.mpr ?_⟩
  have key : ∀ k, ∀ x ∈ J R ^ (k + 1), x ∈ (⊥ : Ideal R).jacobson ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro x hx; rw [Submodule.pow_one] at hx ⊢; exact mem_jacobson hx
    | succ k ih =>
      intro x hx
      rw [Submodule.pow_succ] at hx
      rw [Submodule.pow_succ]
      have hle : J R ^ (k + 1) * J R ≤ ((⊥ : Ideal R).jacobson ^ (k + 1) *
          (⊥ : Ideal R).jacobson).restrictScalars ℤ :=
        Submodule.mul_le.mpr fun m hm n hn => Ideal.mul_mem_mul (ih m hm) (mem_jacobson hn)
      exact hle hx
  intro x hx
  have := key t x hx
  rw [Submodule.pow_succ, Ideal.jacobson_bot, ht] at this
  simpa using this

theorem isNilpotent_of_mem {x : R} (hx : x ∈ J R) : IsNilpotent x := by
  obtain ⟨t, ht⟩ := exists_pow_eq_bot R
  refine ⟨t, ?_⟩
  have := Submodule.pow_mem_pow (J R) hx t
  rw [ht] at this
  simpa using this

end Local

section Corner

/-- In a finite ring some positive power of every element is idempotent. -/
theorem exists_pow_isIdempotentElem [Finite R] (x : R) : ∃ n, 0 < n ∧ IsIdempotentElem (x ^ n) := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => x ^ (k + 1))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (by omega)
  set m := a + 1
  set k := b - a
  have hk : 0 < k := by omega
  have hmk : x ^ (m + k) = x ^ m := by
    rw [show m + k = b + 1 by omega]; exact he.symm
  have h1 : ∀ N, m ≤ N → x ^ (N + k) = x ^ N := fun N hN => by
    rw [show N + k = (N - m) + (m + k) by omega, pow_add, hmk, ← pow_add,
      show N - m + m = N by omega]
  have hi : ∀ i, x ^ (m * k + i * k) = x ^ (m * k) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show m * k + (i + 1) * k = (m * k + i * k) + k by ring,
        h1 _ (by nlinarith), ih]
  refine ⟨m * k, by positivity, ?_⟩
  rw [IsIdempotentElem, ← pow_add, hi m]

theorem isUnit_or_isNilpotent [Finite R] (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) (x : R) :
    IsUnit x ∨ IsNilpotent x := by
  obtain ⟨n, hn, he⟩ := exists_pow_isIdempotentElem x
  rcases h _ he with h0 | h1
  · exact Or.inr ⟨n, h0⟩
  · left
    refine IsUnit.of_mul_eq_one (x ^ (n - 1)) ?_
    rw [← pow_succ', Nat.sub_add_cancel hn, h1]

/-- A nontrivial finite ring whose only idempotents are `0, 1` is local. -/
theorem isLocalRing_of_forall_idempotent [Finite R] [Nontrivial R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a =>
    (isUnit_or_isNilpotent h a).imp id fun hn => hn.isUnit_one_sub

variable {e : R} (he : IsIdempotentElem e)

instance [Finite R] : Finite he.Corner := inferInstanceAs (Finite (Subsemigroup.corner e))

theorem corner_val_pow_succ (a : he.Corner) (n : ℕ) : (a ^ (n + 1)).val = a.val ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, DartLean.Corner.coe_mul, ih, ← pow_succ]

theorem corner_nontrivial (hne : e ≠ 0) : Nontrivial he.Corner :=
  ⟨⟨1, 0, fun h => hne (congrArg Subtype.val h)⟩⟩

variable (hc : ∀ x : R, e * x = x * e)
include hc

theorem one_sub_central (x : R) : (1 - e) * x = x * (1 - e) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, hc]

/-- `R ≃ eRe × (1-e)R(1-e)` for a central idempotent `e`. -/
def cornerEquiv : R ≃ he.Corner × he.one_sub.Corner where
  toFun r := (⟨e * r * e, r, rfl⟩, ⟨(1 - e) * r * (1 - e), r, rfl⟩)
  invFun p := p.1.val + p.2.val
  left_inv r := by
    simp only
    rw [mul_assoc, ← hc r, ← mul_assoc, he.eq, mul_assoc, ← one_sub_central hc r, ← mul_assoc,
      he.one_sub.eq, ← add_mul, add_sub_cancel, one_mul]
  right_inv p := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    have ha' := (Subsemigroup.mem_corner_iff he).mp ha
    have hb' := (Subsemigroup.mem_corner_iff he.one_sub).mp hb
    have heb : e * b = 0 := by
      rw [← hb'.1, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul]
    have hea : (1 - e) * a = 0 := by
      rw [sub_mul, one_mul, ha'.1, sub_self]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change e * (a + b) * e = a
      rw [mul_add, heb, add_zero, ha'.1, ha'.2]
    · change (1 - e) * (a + b) * (1 - e) = b
      rw [mul_add, hea, zero_add, hb'.1, hb'.2]

theorem card_eq_corner_mul [Finite R] : Nat.card R = Nat.card he.Corner * Nat.card he.one_sub.Corner := by
  rw [Nat.card_congr (cornerEquiv he hc), Nat.card_prod]

theorem corner_mul_comm_val (hA : ∀ a b : he.Corner, a * b = b * a) (x y : R) :
    e * (x * y) = e * (y * x) := by
  have ce : ∀ z, e * z * e = e * z := fun z => by rw [mul_assoc, ← hc z, ← mul_assoc, he.eq]
  have key : ∀ u v : R, e * u * e * (e * v * e) = e * (u * v) := fun u v => by
    rw [ce, ce, mul_assoc, ← mul_assoc u e v, ← hc u, mul_assoc e u v, ← mul_assoc, he.eq]
  have := congrArg Subtype.val (hA ⟨e * x * e, x, rfl⟩ ⟨e * y * e, y, rfl⟩)
  change e * x * e * (e * y * e) = e * y * e * (e * x * e) at this
  rwa [key, key] at this

/-- If both corners of a central idempotent are commutative, so is `R`. -/
theorem comm_of_corners (hA : ∀ a b : he.Corner, a * b = b * a)
    (hB : ∀ a b : he.one_sub.Corner, a * b = b * a) (x y : R) : x * y = y * x := by
  have h1 := corner_mul_comm_val he hc hA x y
  have h2 := corner_mul_comm_val he.one_sub (one_sub_central hc) hB x y
  calc x * y = e * (x * y) + (1 - e) * (x * y) := by rw [← add_mul, add_sub_cancel, one_mul]
    _ = e * (y * x) + (1 - e) * (y * x) := by rw [h1, h2]
    _ = y * x := by rw [← add_mul, add_sub_cancel, one_mul]

omit hc in
theorem corner_isReduced [IsReduced R] : IsReduced he.Corner := by
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  cases n with
  | zero =>
    have : Subsingleton he.Corner := subsingleton_of_zero_eq_one (by simpa using hn.symm)
    exact Subsingleton.elim _ _
  | succ n =>
    apply Subtype.ext
    have := congrArg Subtype.val hn
    rw [corner_val_pow_succ] at this
    exact IsReduced.eq_zero _ ⟨_, this⟩

end Corner

/-- **Szabo, Lemma 2.4**: a finite reduced ring is commutative. -/
theorem comm_of_isReduced [Finite R] [IsReduced R] (a b : R) : a * b = b * a := by
  suffices H : ∀ n, ∀ (S : Type u) [Ring S] [Finite S] [IsReduced S], Nat.card S = n →
      ∀ a b : S, a * b = b * a from H _ R rfl a b
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S _ _ _ hn x y
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  by_cases hid : ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1
  · have := isLocalRing_of_forall_idempotent hid
    exact comm_of_forall_nonunit_eq_zero
      (fun z hz => IsReduced.eq_zero _ (isNilpotent_of_mem (R := S) hz)) x y
  push Not at hid
  obtain ⟨e, he, he0, he1⟩ := hid
  have hc := DartLean.IsIdempotentElem.mul_comm_of_isReduced he
  have hcard := card_eq_corner_mul he hc
  have : Nontrivial he.Corner := corner_nontrivial he he0
  have : Nontrivial he.one_sub.Corner := corner_nontrivial he.one_sub (sub_ne_zero.mpr he1.symm)
  have hA := Finite.one_lt_card (α := he.Corner)
  have hB := Finite.one_lt_card (α := he.one_sub.Corner)
  have := corner_isReduced he
  have := corner_isReduced he.one_sub
  exact comm_of_corners he hc
    (ih _ (by rw [← hn, hcard]; nlinarith) he.Corner rfl)
    (ih _ (by rw [← hn, hcard]; nlinarith) he.one_sub.Corner rfl) x y

end DartLean.FiniteLocalRing
