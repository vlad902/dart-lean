module

public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Socle.MaxRingSemiArtinian
public import DartLean.Slop.Socle.SocleSimpleCells

@[expose] public section

universe u

namespace DartLean

/-! # `T_101228` — subdirectly irreducible ∧ right semi-Artinian ⟹ nonzero left socle

**Proof.**  Elementary; it needs neither the Jacobson radical nor Bass's T-nilpotency theorem.  Let `H` be the heart (least
nonzero two-sided ideal) of `R`.

1. *Annihilator test.*  For `a ∈ R` the set `{y | a R y = 0}` is a two-sided ideal.  If
   `a h₀ ≠ 0` for some `h₀ ∈ H`, it does not contain `H`, so it is zero: `a R y = 0 ⟹ y = 0`.
2. *Pass to `R' = R / ann_ℓ(H)`*, the quotient by the congruence `a ~ b ⟺ a h = b h ∀ h ∈ H`.
   `R'` is nontrivial (`H ≠ 0`) and right semi-Artinian, so it has a minimal right ideal `m R'`:
   `m ≠ 0` and `m t ≠ 0 ⟹ m t s = m` for some `s`.
3. *Dichotomy in `R'`* (Brauer).  Either `m R' m = 0`, or there is `e ≠ 0` such that `e R' e` is
   a division ring in the form `e r e ≠ 0 ⟹ d (e r e) = e` for some `d`.  (If `m t m ≠ 0`, put
   `u = m t`; then `m = u m s`, `e = m s t` satisfies `u e = u`, `u` is injective on `m R'`, so
   `e² = e`; every nonzero `e r e` has a right inverse of the form `e r' e`, hence a left one.)
4. *Case `m R' m = 0`.*  Lift `m` to `R`; then `m t m h = 0` for all `h ∈ H`, and `m h₀ ≠ 0` for
   some `h₀ ∈ H`.  `y = m h₀ ≠ 0` has `m R y = 0`, against step 1.
5. *Case `e`.*  Lift `e` and pick `h₀ ∈ H` with `x = e h₀ ≠ 0`.  Every nonzero `y = a x ∈ R x`
   has `e t y ≠ 0` for some `t` (step 1), so `e (t a) e ∉ ann_ℓ(H)` and some `d` has
   `d e t a e h = e h` on `H`; at `h = h₀` this is `(d e t) y = x`.  So `R x` is a minimal left
   ideal and the left socle is nonzero.

Only the right semi-Artinian hypothesis is used, through the quotient `R'`; the conclusion is
about left ideals, so there is no mirror step.  The heart contains the minimal left ideal `R x`.
"Nonzero" cannot become "essential" (DaRT-style witness: a subdirectly irreducible right
semi-Artinian ring with non-essential left socle).

Citation search: none found among DaRT's publications or the held texts; the argument above is
this project's own, so no citation.
-/

namespace T101228

variable {S : Type u} [Ring S]

/-- A nontrivial right semi-Artinian ring has a minimal right ideal `m S`, stated elementwise:
`m ≠ 0` and every nonzero `m t` generates `m` back on the right. -/
theorem exists_minimal_right [Nontrivial S] (hsa : P_177.right S) :
    ∃ m : S, m ≠ 0 ∧ ∀ t : S, m * t ≠ 0 → ∃ s : S, m * t * s = m := by
  obtain ⟨M, -, hMne, hmin⟩ := (hsa : P_177.toPred Sᵐᵒᵖ) ⊥ bot_ne_top
  obtain ⟨m', hm'M, hm'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMne
  refine ⟨m'.unop, fun h => hm'0 (MulOpposite.unop_injective (by simpa using h)), fun t ht => ?_⟩
  have hxM : MulOpposite.op t * m' ∈ M := M.mul_mem_left _ hm'M
  have hx0 : MulOpposite.op t * m' ≠ 0 := fun h => ht (MulOpposite.op_injective (by simpa using h))
  have hspan : Ideal.span {MulOpposite.op t * m'} = M := by
    rcases hmin _ bot_le ((Ideal.span_singleton_le_iff_mem _).mpr hxM) with h | h
    · exact absurd (h ▸ Ideal.mem_span_singleton_self _ : _ ∈ (⊥ : Ideal Sᵐᵒᵖ))
        (by simpa using hx0)
    · exact h
  have : m' ∈ Ideal.span {MulOpposite.op t * m'} := hspan ▸ hm'M
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp this
  refine ⟨c.unop, ?_⟩
  have := congrArg MulOpposite.unop hc
  simpa [mul_assoc] using this

/-- **Brauer-type dichotomy for a minimal right ideal `m S`**: either `m S m = 0`, or some
`e ≠ 0` makes `e S e` a division ring, in the form "every nonzero `e r e` has a left inverse
`d` with `d (e r e) = e`". -/
theorem dichotomy {m : S} (hm : ∀ t : S, m * t ≠ 0 → ∃ s : S, m * t * s = m) :
    (∀ t : S, m * t * m = 0) ∨
      ∃ e : S, e ≠ 0 ∧ ∀ r : S, e * r * e ≠ 0 → ∃ d : S, d * (e * r * e) = e := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨t, htm⟩, hno⟩ := hcon
  -- `u = m t`, `u m ≠ 0`, `m = u m s`
  obtain ⟨s, hs⟩ := hm (t * m) (by rwa [← mul_assoc])
  -- `u` is injective on `m S`
  have hinj : ∀ z : S, m * t * (m * z) = 0 → m * z = 0 := by
    intro z hz
    by_contra hz0
    obtain ⟨s', hs'⟩ := hm z hz0
    apply htm
    calc m * t * m = m * t * (m * z * s') := by rw [hs']
      _ = m * t * (m * z) * s' := by noncomm_ring
      _ = 0 := by rw [hz, zero_mul]
  set e := m * (s * t) with he
  clear_value e
  have hue : m * t * e = m * t := by
    calc m * t * e = (m * (t * m) * s) * t := by rw [he]; noncomm_ring
      _ = m * t := by rw [hs]
  have hidem : e * e = e := by
    have h0 : m * t * (m * (s * t * e - s * t)) = 0 := by
      have : m * t * (m * (s * t * e - s * t)) = m * t * e * e - m * t * e := by
        rw [he]; noncomm_ring
      rw [this, hue, hue, sub_self]
    have := hinj _ h0
    have h2 : e * e - e = m * (s * t * e - s * t) := by rw [he]; noncomm_ring
    rw [← h2] at this
    exact sub_eq_zero.mp this
  have he0 : e ≠ 0 := by
    intro h
    apply htm
    rw [← hue, h, mul_zero, zero_mul]
  -- every nonzero `e r e` has a right inverse `e r' e`
  have hright : ∀ r : S, e * r * e ≠ 0 → ∃ r' : S, e * r * e * (e * r' * e) = e := by
    intro r hr
    have hw : e * r * e = m * (s * t * r * e) := by rw [he]; noncomm_ring
    obtain ⟨s₁, hs₁⟩ := hm (s * t * r * e) (by rwa [← hw])
    refine ⟨s₁ * s * t, ?_⟩
    have hwe : e * r * e * e = e * r * e := by rw [mul_assoc, hidem]
    calc e * r * e * (e * (s₁ * s * t) * e) = (e * r * e * e) * (s₁ * s * t) * e := by
          noncomm_ring
      _ = (m * (s * t * r * e) * s₁) * s * t * e := by rw [hwe, hw]; noncomm_ring
      _ = e * e := by rw [hs₁, he]; noncomm_ring
      _ = e := hidem
  obtain ⟨r, hr, hd⟩ := hno e he0
  obtain ⟨r', hr'⟩ := hright r hr
  have hr'0 : e * r' * e ≠ 0 := fun h => he0 (by rw [← hr', h, mul_zero])
  obtain ⟨r'', hr''⟩ := hright r' hr'0
  have hwe : e * r * e = e * r'' * e := by
    calc e * r * e = e * r * e * e := by rw [mul_assoc _ e e, hidem]
      _ = e * r * e * (e * r' * e * (e * r'' * e)) := by rw [hr'']
      _ = (e * r * e * (e * r' * e)) * (e * r'' * e) := by noncomm_ring
      _ = e * (e * r'' * e) := by rw [hr']
      _ = e * r'' * e := by rw [← mul_assoc, ← mul_assoc, hidem]
  exact hd _ (by rw [hwe, hr''])

variable {R : Type u} [Ring R]

/-- The two-sided ideal `{y | a R y = 0}`. -/
def annMul (a : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {y : R | ∀ t : R, a * t * y = 0}
    (fun t => by rw [mul_zero])
    (fun {x y} (hx : ∀ t : R, a * t * x = 0) (hy : ∀ t : R, a * t * y = 0) t => by
      rw [mul_add, hx t, hy t, add_zero])
    (fun {x} (hx : ∀ t : R, a * t * x = 0) t => by rw [mul_neg, hx t, neg_zero])
    (fun {x y} (hy : ∀ t : R, a * t * y = 0) t => by simpa [mul_assoc] using hy (t * x))
    (fun {x y} (hx : ∀ t : R, a * t * x = 0) t => by rw [← mul_assoc, hx t, zero_mul])

theorem mem_annMul {a y : R} : y ∈ annMul a ↔ ∀ t : R, a * t * y = 0 := by
  rw [annMul, TwoSidedIdeal.mem_mk']
  rfl

/-- **Annihilator test in a subdirectly irreducible ring.**  If `a h₀ ≠ 0` for some `h₀` in the
heart `H`, then `a R y = 0` forces `y = 0`. -/
theorem eq_zero_of_mul_eq_zero {H : TwoSidedIdeal R} (hH : ∀ J : TwoSidedIdeal R, J ≠ ⊥ → H ≤ J)
    {a h₀ : R} (hh₀ : h₀ ∈ H) (ha : a * h₀ ≠ 0) {y : R} (hy : ∀ t : R, a * t * y = 0) : y = 0 := by
  by_contra hy0
  have hne : annMul a ≠ ⊥ := by
    intro hbot
    have : y ∈ annMul a := mem_annMul.mpr hy
    rw [hbot] at this
    exact hy0 ((TwoSidedIdeal.mem_bot R).mp this)
  have := mem_annMul.mp (hH _ hne hh₀) 1
  exact ha (by simpa using this)

/-- The congruence `a ~ b ⟺ a h = b h` for all `h ∈ H`; its quotient is `R / ann_ℓ(H)`. -/
def annCon (H : TwoSidedIdeal R) : RingCon R where
  r a b := ∀ h ∈ H, a * h = b * h
  iseqv := ⟨fun _ _ _ => rfl, fun hab h hh => (hab h hh).symm,
    fun hab hbc h hh => (hab h hh).trans (hbc h hh)⟩
  mul' {a b c d} hab hcd h hh := by
    rw [mul_assoc, mul_assoc, hcd h hh, hab _ (H.mul_mem_left d h hh)]
  add' {a b c d} hab hcd h hh := by rw [add_mul, add_mul, hab h hh, hcd h hh]

theorem annCon_mk_eq {H : TwoSidedIdeal R} {a b : R} :
    ((annCon H).mk' a = (annCon H).mk' b) ↔ ∀ h ∈ H, a * h = b * h :=
  RingCon.eq _

end T101228

open T101228

variable {R : Type u} [Ring R]

/-- **T_101228** (matching `T_101228/LOG.yaml`, side codes `0:178 ∧ 3:177 ⟹ 2:100`):
*subdirectly irreducible ∧ right semi-Artinian ⟹ nonzero left socle.*  In fact the heart
contains a minimal left ideal. -/
@[dart_ring_theorem]
theorem T_101228 : P_178 R ∧ P_177.right R → P_100.left R := by
  rintro ⟨⟨H, hH0, hH⟩, hsa⟩
  obtain ⟨h₁, hh₁, hh₁0⟩ : ∃ h ∈ H, h ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hH0 (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot R).mpr (hcon x hx))
  set c := annCon H with hc
  let π : R →+* c.Quotient := c.mk'
  have hπ : Function.Surjective π := RingCon.mk'_surjective c
  have hmk : ∀ a b : R, π a = π b ↔ ∀ h ∈ H, a * h = b * h := fun a b => annCon_mk_eq
  have : Nontrivial c.Quotient := ⟨⟨π 1, π 0, fun h => hh₁0 (by
    simpa using (hmk 1 0).mp h h₁ hh₁)⟩⟩
  have hsa' : P_177.right c.Quotient := MaxRingSA.P_177_right_of_surjective π hπ hsa
  obtain ⟨m', hm'0, hm'⟩ := exists_minimal_right hsa'
  -- a nonzero element of the quotient acts nontrivially on `H`
  have hne : ∀ a : R, π a ≠ 0 → ∃ h ∈ H, a * h ≠ 0 := by
    intro a ha
    by_contra hcon
    push Not at hcon
    exact ha (by rw [← map_zero π]; exact (hmk a 0).mpr fun h hh => by simpa using hcon h hh)
  rcases dichotomy hm' with hsq | ⟨e', he'0, hdiv⟩
  · obtain ⟨m, rfl⟩ := hπ m'
    obtain ⟨h₀, hh₀, hmh₀⟩ := hne m hm'0
    refine absurd (eq_zero_of_mul_eq_zero hH hh₀ hmh₀ (y := m * h₀) fun t => ?_) hmh₀
    have := (hmk (m * t * m) 0).mp (by rw [map_zero, map_mul, map_mul]; exact hsq (π t)) h₀ hh₀
    simpa [mul_assoc] using this
  · obtain ⟨e, rfl⟩ := hπ e'
    obtain ⟨h₀, hh₀, heh₀⟩ := hne e he'0
    refine P_100_of_isAtom (isAtom_span_singleton heh₀ fun y hy hy0 => ?_)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    -- some `t` has `e t (a e h₀) ≠ 0`
    obtain ⟨t, ht⟩ : ∃ t : R, e * t * (a * (e * h₀)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hy0 (eq_zero_of_mul_eq_zero hH hh₀ heh₀ hcon)
    have hq : π e * π (t * a) * π e ≠ 0 := by
      intro h0
      apply ht
      have := (hmk (e * (t * a) * e) 0).mp (by rw [map_zero, map_mul, map_mul]; exact h0) h₀ hh₀
      simpa [mul_assoc] using this
    obtain ⟨d', hd'⟩ := hdiv _ hq
    obtain ⟨d, rfl⟩ := hπ d'
    have := (hmk (d * (e * (t * a) * e)) e).mp (by simpa only [map_mul] using hd') h₀ hh₀
    have h2 : d * e * t * (a * (e * h₀)) = d * (e * (t * a) * e) * h₀ := by noncomm_ring
    exact Ideal.mem_span_singleton'.mpr ⟨d * e * t, h2.trans this⟩

/-- **T_101228, mirror** (side codes `0:178 ∧ 2:177 ⟹ 3:100`): `T_101228` at `Rᵐᵒᵖ`. -/
theorem T_101228_right : P_178 R ∧ P_177.left R → P_100.right R := fun ⟨h178, h177⟩ ↦
  T_101228 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_178).mp h178,
    P_177.well_defined (RingEquiv.opOp R) h177⟩

end DartLean
