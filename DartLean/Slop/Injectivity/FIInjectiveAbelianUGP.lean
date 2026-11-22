module

public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_26.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.RingTheorems.T_160

@[expose] public section

universe u

namespace DartLean

/-! # Abelian left FI-injective rings: the right-handed unique generator property

Engine of `T_101256` and `T_101257`.  Left-handed hypotheses (`P_108.left`: left ideals), and the
conclusion is about *principal right ideals*: `a R = b R ⟹ a = b u` for a unit `u`.

Let `a = b v`, `b = a w`.  Take a left ideal `K` maximal with `K ∩ R b = 0`, so `R b ⊕ K` is
essential.  FI applied to the projection `K ⊕ R b → R b` gives `c` with `K c = 0`, `b c = b`.

* **Core** (`exists_unit_of_idem`): if some *central* idempotent `e` has `b e = b` and `K e = 0`,
  then `z = e (1 - v w)` kills `R b ⊕ K`, so `z ∈ Z(_R R) = J(R)` (left P-injectivity), and
  `u = e v + (1 - e)`, `u' = e w + (1 - e)` have `u u' = 1 - z`, a unit.  An Abelian ring is
  Dedekind-finite, so `u` is a unit, and `b u = a`.
* **NI** (`idem_of_ni`): `l(c²) = l(c)` by maximality of `K`, so P-injectivity gives `c = c² y`;
  with `e = c y`, `x = (1 - e) c` squares to zero and `e - e² = x y` is nilpotent in an NI ring,
  so `e₁ = 1 - (1 - eⁿ)ⁿ` is an idempotent with `b e₁ = b`, `K e₁ = 0`.
* **lift/rad** (`idem_of_lift`): `c² - c` kills `R b ⊕ K`, so lies in `J`; lift `c̄` to an
  idempotent `e` (central by Abelian), `j = c - e ∈ J`.  Then `b (1 - e) (1 - j) = 0` and
  `k e (1 + j) = 0` for `k ∈ K`, so `b e = b` and `K e = 0`.
-/

namespace FIAbelianUGP

variable {R : Type u} [Ring R]

/-- An element killing `K` and `b` from the left, with `K` maximal disjoint from `R b`, lies in
`J(R)` when `R` is left P-injective. -/
theorem mem_jacobson_of_kills (hpi : P_95.left R) {b z : R} {K : Ideal R}
    (hmax : Maximal (fun K' : Ideal R => Disjoint (Ideal.span {b}) K') K)
    (hbz : b * z = 0) (hKz : ∀ k ∈ K, k * z = 0) : z ∈ Ring.jacobson R := by
  refine mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi ?_
  refine IsEssential.mono ?_ (isEssential_sup_of_maximal_disjoint hmax)
  intro x hx
  rw [mem_leftAnnihilator_singleton]
  obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hl
  rw [add_mul, smul_eq_mul, mul_assoc, hbz, mul_zero, hKz k hk, add_zero]

/-- **Core.**  A central idempotent `e` with `b e = b` and `K e = 0` produces the unit. -/
theorem exists_unit_of_idem (hpi : P_95.left R) (hab : P_40 R) {a b v w e : R} {K : Ideal R}
    (hmax : Maximal (fun K' : Ideal R => Disjoint (Ideal.span {b}) K') K)
    (hv : a = b * v) (hw : b = a * w) (he : IsIdempotentElem e) (hbe : b * e = b)
    (hKe : ∀ k ∈ K, k * e = 0) : ∃ u : R, IsUnit u ∧ a = b * u := by
  have hc : ∀ x, e * x = x * e := hab e he
  set z : R := e * (1 - v * w)
  have hzJ : z ∈ Ring.jacobson R := by
    refine mem_jacobson_of_kills hpi hmax ?_ fun k hk => ?_
    · simp only [z, ← mul_assoc, hbe, mul_sub, mul_one]
      rw [← hv, ← hw, sub_self]
    · simp only [z, ← mul_assoc, hKe k hk, zero_mul]
  set u : R := e * v + (1 - e)
  set u' : R := e * w + (1 - e)
  have huu' : u * u' = 1 - z := by
    have h1 : e * v * (1 - e) = 0 := by
      rw [hc v, mul_assoc, mul_sub, mul_one, he.eq, sub_self, mul_zero]
    have h2 : (1 - e) * (e * w) = 0 := by
      rw [← mul_assoc, sub_mul, one_mul, he.eq, sub_self, zero_mul]
    have h3 : e * v * (e * w) = e * (v * w) := by
      rw [mul_assoc, ← mul_assoc v, ← hc v, mul_assoc e v w, ← mul_assoc, he.eq]
    have h4 : (1 - e) * (1 - e) = 1 - e := by
      rw [sub_mul, one_mul, mul_sub, mul_one, he.eq, sub_self, sub_zero]
    have hexp : u * u' = e * v * (e * w) + e * v * (1 - e) + ((1 - e) * (e * w) +
        (1 - e) * (1 - e)) := by
      simp only [u, u']; noncomm_ring
    rw [hexp, h1, h2, h3, h4]
    simp only [z]; noncomm_ring
  obtain ⟨t', ht'⟩ := (huu' ▸ isUnit_one_sub_of_mem_jacobson hzJ :
    IsUnit (u * u')).exists_right_inv
  -- `u` is right invertible: `u * s = 1`
  obtain ⟨s, hus⟩ : ∃ s, u * s = 1 := ⟨u' * t', by rw [← mul_assoc, ht']⟩
  -- `s * u` is a central idempotent, hence `1` (Abelian ⟹ Dedekind-finite)
  have hsu : s * u = 1 := by
    have hid : IsIdempotentElem (s * u) := by
      change s * u * (s * u) = s * u
      rw [mul_assoc, ← mul_assoc u, hus, one_mul]
    calc s * u = u * (s * u) * s := by rw [← hab _ hid u, mul_assoc (s * u) u s, hus, mul_one]
      _ = 1 := by rw [← mul_assoc, hus, one_mul, hus]
  refine ⟨u, ⟨⟨u, s, hus, hsu⟩, rfl⟩, ?_⟩
  simp only [u, mul_add, mul_sub, mul_one, ← mul_assoc, hbe, sub_self, add_zero]
  exact hv

/-- The common setup: a left ideal `K` maximal disjoint from `R b` and `c` with `K c = 0`,
`b c = b`. -/
theorem exists_setup (h : P_108.left R) (b : R) :
    ∃ (K : Ideal R) (c : R), Maximal (fun K' : Ideal R => Disjoint (Ideal.span {b}) K') K ∧
      (∀ k ∈ K, k * c = 0) ∧ b * c = b := by
  obtain ⟨K, -, hmax⟩ :=
    exists_maximal_disjoint_of_le (a := (⊥ : Ideal R)) (b := Ideal.span {b}) (by simp)
  obtain ⟨c, hcK, hcL⟩ := FIInjective.exists_mul_of_disjoint h hmax.1.symm ⟨{b}, by simp⟩
  exact ⟨K, c, hmax, hcK, hcL b (Ideal.mem_span_singleton_self b)⟩

/-- **NI step**: from the setup, a (not yet central) idempotent `e₁` with `b e₁ = b`, `K e₁ = 0`.
Only "`t² = 0 ⟹ t r` nilpotent" is used. -/
theorem idem_of_sq_zero (h : P_108.left R)
    (hsq : ∀ t r : R, t * t = 0 → IsNilpotent (t * r)) {b c : R} {K : Ideal R}
    (hmax : Maximal (fun K' : Ideal R => Disjoint (Ideal.span {b}) K') K)
    (hcK : ∀ k ∈ K, k * c = 0) (hbc : b * c = b) :
    ∃ e : R, IsIdempotentElem e ∧ b * e = b ∧ ∀ k ∈ K, k * e = 0 := by
  -- `l(c²) ⊆ l(c)`
  have hcc : ∀ x : R, x * (c * c) = 0 → x * c = 0 := by
    set K' : Ideal R := LinearMap.ker (LinearMap.mulRight R (c * c))
    have hdisj : Disjoint (Ideal.span {b}) K' := by
      rw [Submodule.disjoint_def]
      intro x hxL hxK
      have hx : x * (c * c) = 0 := hxK
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hxL
      rwa [smul_eq_mul, ← mul_assoc, mul_assoc s b c, hbc, mul_assoc s b c, hbc] at hx
    have hKK' : K ≤ K' := by
      intro x hx
      change x * (c * c) = 0
      rw [← mul_assoc, hcK x hx, zero_mul]
    intro x hx
    exact hcK x (hmax.2 hdisj hKK' hx)
  obtain ⟨y, hy⟩ := (P_95_iff R).1 (T_160 h) (c * c) c hcc
  set e : R := c * y with he_def
  have hce : c * e = c := by rw [he_def, ← mul_assoc, ← hy]
  have hbe : b * e = b := by
    have hby : b * y = b := by
      calc b * y = b * c * c * y := by rw [hbc, hbc]
        _ = b * c := by rw [mul_assoc, mul_assoc, ← mul_assoc c c y, ← hy]
        _ = b := hbc
    rw [he_def, ← mul_assoc, hbc, hby]
  have hKe : ∀ k ∈ K, k * e = 0 := fun k hk => by rw [he_def, ← mul_assoc, hcK k hk, zero_mul]
  -- `x = (1 - e) c` squares to zero and `e - e² = x y`
  have hc1 : c * (1 - e) = 0 := by rw [mul_sub, mul_one, hce, sub_self]
  have hx : (1 - e) * c * ((1 - e) * c) = 0 := by
    rw [show (1 - e) * c * ((1 - e) * c) = (1 - e) * (c * (1 - e)) * c by
      simp only [mul_assoc], hc1, mul_zero, zero_mul]
  obtain ⟨n₀, hn₀⟩ : IsNilpotent (e - e ^ 2) := by
    convert hsq _ y hx using 1
    rw [he_def]; noncomm_ring
  set n := n₀ + 1
  have hn : (e - e ^ 2) ^ n = 0 := by rw [pow_succ, hn₀, zero_mul]
  refine ⟨1 - (1 - e ^ n) ^ n, isIdempotentElem_one_sub_one_sub_pow_pow _ _ hn, ?_, ?_⟩
  · have hbp : ∀ k : ℕ, b * e ^ k = b := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ih, hbe]
    have h1 : b * (1 - e ^ n) = 0 := by rw [mul_sub, mul_one, hbp, sub_self]
    have h2 : b * (1 - e ^ n) ^ n = 0 := by
      rw [pow_succ', ← mul_assoc, h1, zero_mul]
    rw [mul_sub, mul_one, h2, sub_zero]
  · intro k hk
    have hkp : ∀ j : ℕ, k * e ^ (j + 1) = 0 := fun j => by
      rw [pow_succ', ← mul_assoc, hKe k hk, zero_mul]
    have h1 : k * (1 - e ^ n) = k := by
      rw [mul_sub, mul_one, hkp, sub_zero]
    have h2 : ∀ j : ℕ, k * (1 - e ^ n) ^ j = k := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← mul_assoc, ih, h1]
    rw [mul_sub, mul_one, h2, sub_self]

/-- **lift/rad step**: from the setup, a central idempotent `e` with `b e = b`, `K e = 0`. -/
theorem idem_of_lift (hpi : P_95.left R) (hab : P_40 R) (hlift : P_26 R) {b c : R}
    {K : Ideal R} (hmax : Maximal (fun K' : Ideal R => Disjoint (Ideal.span {b}) K') K)
    (hcK : ∀ k ∈ K, k * c = 0) (hbc : b * c = b) :
    ∃ e : R, IsIdempotentElem e ∧ b * e = b ∧ ∀ k ∈ K, k * e = 0 := by
  have hJ : c * c - c ∈ Ring.jacobson R := by
    refine mem_jacobson_of_kills hpi hmax ?_ fun k hk => ?_
    · rw [mul_sub, ← mul_assoc, hbc, hbc, sub_self]
    · rw [mul_sub, ← mul_assoc, hcK k hk, zero_mul, sub_self]
  obtain ⟨e, he, hec⟩ := hlift (Ideal.Quotient.mk (Ring.jacobson R) c) (by
    rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hJ)
  have hc : ∀ x, e * x = x * e := hab e he
  rw [Ideal.Quotient.eq] at hec
  -- `j = c - e ∈ J`
  set j : R := c - e
  have hj : j ∈ Ring.jacobson R := by
    have := (Ring.jacobson R).neg_mem hec
    rwa [neg_sub] at this
  refine ⟨e, he, ?_, fun k hk => ?_⟩
  · -- `b (1 - e) = b j`, so `b (1 - e) (1 - j) = 0`
    have h1 : b * (1 - e) = b * j := by
      simp only [j, mul_sub, mul_one, hbc]
    have h2 : b * (1 - e) * (1 - j) = 0 := by
      have h4 : (1 - e) * (1 - e) = 1 - e := by
        rw [sub_mul, one_mul, mul_sub, mul_one, he.eq, sub_self, sub_zero]
      have hidem : b * (1 - e) * (1 - e) = b * (1 - e) := by rw [mul_assoc, h4]
      have hcj : (1 - e) * j = j * (1 - e) := ((Commute.one_left j).sub_left (hc j)).eq
      have : b * (1 - e) * j = b * (1 - e) := by
        calc b * (1 - e) * j = b * j * (1 - e) := by
              rw [mul_assoc, hcj, ← mul_assoc]
          _ = b * (1 - e) := by rw [← h1, hidem]
      rw [mul_sub, mul_one, this, sub_self]
    have h3 : b * (1 - e) = 0 := (isUnit_one_sub_of_mem_jacobson hj).mul_left_eq_zero.mp h2
    rw [mul_sub, mul_one, sub_eq_zero] at h3
    exact h3.symm
  · -- `k e = - k j`, so `k e (1 + j) = 0`
    have h1 : k * e = -(k * j) := by
      simp only [j, mul_sub, hcK k hk, zero_sub, neg_neg]
    have h2 : k * e * (1 - -j) = 0 := by
      have : k * e * j = -(k * e) := by
        calc k * e * j = k * j * e := by rw [mul_assoc, hc, ← mul_assoc]
          _ = -(k * e) * e := by rw [h1, neg_neg]
          _ = -(k * e) := by rw [neg_mul, mul_assoc, he.eq]
      rw [mul_sub, mul_one, mul_neg, this, sub_neg_eq_add, add_neg_cancel]
    exact (isUnit_one_sub_of_mem_jacobson ((Ring.jacobson R).neg_mem hj)).mul_left_eq_zero.mp h2

/-- From the right-ideal hypothesis on `Rᵐᵒᵖ` (i.e. `P_157.right R`'s antecedent), extract
`a = b v` and `b = a w` in `R`. -/
theorem exists_of_rightIdeal_eq (hgen : ∀ a b : R, (∃ v, a = b * v) → (∃ w, b = a * w) →
    ∃ u : R, IsUnit u ∧ a = b * u) : P_157.right R := by
  intro a b hab
  obtain ⟨v, hv⟩ : ∃ v : Rᵐᵒᵖ, a = v * b := by
    have : a ∈ {x : Rᵐᵒᵖ | ∃ r : Rᵐᵒᵖ, x = r * a} := ⟨1, (one_mul a).symm⟩
    rw [hab] at this
    exact this
  obtain ⟨w, hw⟩ : ∃ w : Rᵐᵒᵖ, b = w * a := by
    have : b ∈ {x : Rᵐᵒᵖ | ∃ r : Rᵐᵒᵖ, x = r * b} := ⟨1, (one_mul b).symm⟩
    rw [← hab] at this
    exact this
  obtain ⟨u, hu, hau⟩ := hgen a.unop b.unop ⟨v.unop, by rw [hv]; rfl⟩ ⟨w.unop, by rw [hw]; rfl⟩
  exact ⟨MulOpposite.op u, hu.op, MulOpposite.unop_injective (by rw [hau]; rfl)⟩

/-- **Abelian ∧ left FI-injective ∧ (square-zero elements generate nil right ideals) ⟹ UGP on
the right.** -/
theorem p157_right_of_sq_zero (hab : P_40 R) (h : P_108.left R)
    (hsq : ∀ t r : R, t * t = 0 → IsNilpotent (t * r)) : P_157.right R := by
  refine exists_of_rightIdeal_eq fun a b ⟨v, hv⟩ ⟨w, hw⟩ => ?_
  obtain ⟨K, c, hmax, hcK, hbc⟩ := exists_setup h b
  obtain ⟨e, he, hbe, hKe⟩ := idem_of_sq_zero h hsq hmax hcK hbc
  exact exists_unit_of_idem (T_160 h) hab hmax hv hw he hbe hKe

/-- **Abelian ∧ NI ∧ left FI-injective ⟹ UGP on the right.** -/
theorem p157_right_of_ni (hab : P_40 R) (h33 : P_33 R) (h : P_108.left R) : P_157.right R :=
  p157_right_of_sq_zero hab h fun t r ht => h33.2.2 t r ⟨2, by rw [pow_two, ht]⟩

/-- **Abelian ∧ left FI-injective ∧ lift/rad ⟹ UGP on the right.** -/
theorem p157_right_of_lift (hab : P_40 R) (h : P_108.left R) (hlift : P_26 R) :
    P_157.right R := by
  refine exists_of_rightIdeal_eq fun a b ⟨v, hv⟩ ⟨w, hw⟩ => ?_
  have hpi := T_160 h
  obtain ⟨K, c, hmax, hcK, hbc⟩ := exists_setup h b
  obtain ⟨e, he, hbe, hKe⟩ := idem_of_lift hpi hab hlift hmax hcK hbc
  exact exists_unit_of_idem hpi hab hmax hv hw he hbe hKe

end FIAbelianUGP

end DartLean
