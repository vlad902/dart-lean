module

public import DartLean.Slop.Completion.PIRGradedPrime

@[expose] public section

/-! # The rank trick for primary left PIRs

Let `A` be a prime left Noetherian ring with classical left quotient ring `Q` (simple Artinian,
`GoldieQuotient`).  Let `X` be a left ideal of `A` containing no regular element, and `τ : A → A`
a map that is a unital ring endomorphism **modulo `X`**, with `X τ(A) ⊆ X` and such that every
`τ(c)`, `c` regular, is left invertible modulo `X`.  Then `X = 0` (`eq_bot_of_rankTrick`).

* `Q ι(X) = Q e` with `m e = m` on it (`PIRGradedPrime.exists_mul_eq_self`); put `f = 1 - e`.
  Then `ι(X) f = 0` and `e ι(τ a) f = 0`.
* `Φ a = f ι(τ a) f` is a unital ring hom `A → f Q f` (`IsIdempotentElem.Corner`): the cross term
  `f ι(τ a) e ι(τ b) f` vanishes.  It sends regular elements to units (Dedekind finiteness of `Q`
  applied to `(u + e)(Φ c + e) = 1`), so it extends to `Q → f Q f`, which is injective as `Q` is
  simple and `f ≠ 0` (`1 ∉ Q ι(X)`).
* The resulting non-unital injective `φ : Q → Q` has `φ q = φ q f`.  Since
  `M ↦ Q φ(M)` is strictly monotone (`PIRGradedPrime.strictMono_span_image_of_nonUnital`),
  `height ⊤ ≤ height (Q f)`, so `Q f = Q`, `e = 0`, and `X = 0`.
-/

namespace DartLean.PIRPrimaryOre

universe u

open GoldieQuotient

/-- **The rank trick.**  In a prime left Noetherian ring `A`, a left ideal `X` without regular
elements is `0` as soon as there is a map `τ : A → A` that is a unital ring endomorphism modulo
`X`, satisfies `X τ(A) ⊆ X`, and makes every `τ(c)` (`c` regular) left invertible modulo `X`. -/
theorem eq_bot_of_rankTrick {A : Type u} [Ring A] [IsNoetherianRing A]
    (hprime : ∀ a b : A, (∀ r : A, a * r * b = 0) → a = 0 ∨ b = 0)
    (X : Ideal A) (hX : ∀ x ∈ X, x ∉ nonZeroDivisors A) (τ : A → A)
    (h1 : τ 1 - 1 ∈ X) (hadd : ∀ a b, τ (a + b) - (τ a + τ b) ∈ X)
    (hmul : ∀ a b, τ (a * b) - τ a * τ b ∈ X) (hXτ : ∀ x ∈ X, ∀ a, x * τ a ∈ X)
    (hunit : ∀ c ∈ nonZeroDivisors A, ∃ b, 1 - b * τ c ∈ X) : X = ⊥ := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have hsemi := Goldie.semiprime_of_prime hprime
  let := oreSet hsemi
  have := isSemisimpleRing hsemi
  have := isSimpleRing hprime
  have := isArtinianRing hsemi
  obtain ⟨e, heM, he⟩ := PIRGradedPrime.exists_mul_eq_self (extend X)
  have hee : IsIdempotentElem e := he e heM
  set f := 1 - e with hfdef
  have hf : IsIdempotentElem f := hee.one_sub
  have hfe : f * e = 0 := by rw [hfdef, sub_mul, one_mul, hee.eq, sub_self]
  have hef : e * f = 0 := by rw [hfdef, mul_sub, mul_one, hee.eq, sub_self]
  have hff : ∀ x, f * (f * x) = f * x := fun x => by rw [← mul_assoc, hf.eq]
  have hXf : ∀ x ∈ X, ι x * f = 0 := fun x hx => by
    rw [hfdef, mul_sub, mul_one, he _ (ι_mem_extend hx), sub_self]
  have heτf : ∀ a, e * ι (τ a) * f = 0 := fun a => by
    have hmem : e * ι (τ a) ∈ extend X := by
      obtain ⟨s, c, hc, hsc⟩ := mem_extend.mp heM
      exact ⟨s, c * τ a, hXτ c hc a, by rw [← mul_assoc, hsc, map_mul]⟩
    rw [hfdef, mul_sub, mul_one, he _ hmem, sub_self]
  have hτf : ∀ a, ι (τ a) * f = f * ι (τ a) * f := fun a => by
    calc ι (τ a) * f = (e + f) * ι (τ a) * f := by rw [hfdef, add_sub_cancel, one_mul]
      _ = _ := by rw [add_mul, add_mul, heτf, zero_add]
  have hτf' : ∀ a, f * (ι (τ a) * f) = ι (τ a) * f := fun a => by
    rw [← mul_assoc]; exact (hτf a).symm
  have hcong : ∀ a b, a - b ∈ X → f * ι a * f = f * ι b * f := fun a b h => by
    have := hXf _ h
    rw [map_sub, sub_mul, sub_eq_zero] at this
    rw [mul_assoc, this, ← mul_assoc]
  -- `f ≠ 0`: otherwise `1 ∈ Q ι(X)` and `X` contains a regular element
  have hf0 : f ≠ 0 := by
    intro h0
    have h1e : e = 1 := (sub_eq_zero.mp h0).symm
    obtain ⟨s, c, hc, hsc⟩ := mem_extend.mp (h1e ▸ heM)
    rw [mul_one] at hsc
    exact hX c hc (ι_injective hsc ▸ s.property)
  -- the corner hom `Φ a = f ι(τ a) f`
  let Φ : A →+* hf.Corner :=
    { toFun := fun a => ⟨f * ι (τ a) * f, ι (τ a), rfl⟩
      map_one' := Subtype.ext (by
        change f * ι (τ 1) * f = f
        rw [hcong _ 1 h1, map_one, mul_one, hf.eq])
      map_mul' := fun a b => Subtype.ext (by
        change f * ι (τ (a * b)) * f = f * ι (τ a) * f * (f * ι (τ b) * f)
        rw [hcong _ _ (hmul a b), map_mul]
        simp only [mul_assoc, hff]
        rw [hτf' b])
      map_zero' := Subtype.ext (by
        change f * ι (τ 0) * f = 0
        have h0 : τ 0 - 0 ∈ X := by
          simpa using X.neg_mem (by simpa using hadd 0 0)
        rw [hcong _ 0 h0, map_zero, mul_zero, zero_mul])
      map_add' := fun a b => Subtype.ext (by
        change f * ι (τ (a + b)) * f = f * ι (τ a) * f + f * ι (τ b) * f
        rw [hcong _ _ (hadd a b), map_add, mul_add, add_mul]) }
  -- `Φ` inverts regular elements
  have hΦunit : ∀ c ∈ nonZeroDivisors A, IsUnit (Φ c) := by
    intro c hc
    obtain ⟨b, hb⟩ := hunit c hc
    set u := f * ι b * f with hu
    have hu1 : u * (f * ι (τ c) * f) = f := by
      have := hcong _ _ hb
      rw [map_one, mul_one, hf.eq, map_mul] at this
      rw [hu]
      conv_rhs => rw [this]
      simp only [mul_assoc, hff]
      rw [hτf' c]
    have hue : u * e = 0 := by rw [hu, mul_assoc, hfe, mul_zero]
    have heΦ : e * (f * ι (τ c) * f) = 0 := by simp only [← mul_assoc, hef, zero_mul]
    have hΦe : f * ι (τ c) * f * e = 0 := by rw [mul_assoc, hfe, mul_zero]
    have heu : e * u = 0 := by rw [hu, ← mul_assoc, ← mul_assoc, hef, zero_mul, zero_mul]
    have h1 : (u + e) * (f * ι (τ c) * f + e) = 1 := by
      rw [add_mul, mul_add, mul_add, hu1, hue, heΦ, hee.eq, add_zero, zero_add, hfdef,
        sub_add_cancel]
    have h2 := IsDedekindFiniteMonoid.mul_eq_one_symm h1
    have hΦu : f * ι (τ c) * f * u = f := by
      rw [add_mul, mul_add, mul_add, hΦe, heu, hee.eq, add_zero, zero_add] at h2
      exact eq_sub_of_add_eq h2
    let u' : hf.Corner := ⟨u, ι b, rfl⟩
    exact ⟨⟨Φ c, u', Subtype.ext hΦu, Subtype.ext hu1⟩, rfl⟩
  have : Nontrivial hf.Corner := ⟨⟨0, 1, fun h => hf0 (congrArg Subtype.val h).symm⟩⟩
  set Φh := lift Φ hΦunit
  have hΦinj : Function.Injective Φh := RingHom.injective Φh
  -- the non-unital injective endomorphism `φ q = Φ̂ q` of `Q`
  let φ : OreLocalization (nonZeroDivisors A) A →ₙ+* OreLocalization (nonZeroDivisors A) A :=
    { toFun := fun q => (Φh q).val
      map_mul' := fun a b => by rw [map_mul]; rfl
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun a b => by rw [map_add]; rfl }
  have hφinj : Function.Injective φ := Subtype.val_injective.comp hΦinj
  have hφf : ∀ q, φ q * f = φ q := fun q =>
    ((Subsemigroup.mem_corner_iff hf).mp (Φh q).property).2
  -- `e = 0` by the rank count
  have he0 : e = 0 := by
    by_contra hne
    have hlt : Submodule.span (OreLocalization (nonZeroDivisors A) A) {f} < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun htop => hne ?_
      have h1 : (1 : OreLocalization (nonZeroDivisors A) A) ∈
          Submodule.span (OreLocalization (nonZeroDivisors A) A) {f} := by
        rw [htop]; trivial
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h1
      rw [smul_eq_mul] at hq
      rw [← one_mul e, ← hq, mul_assoc, hfe, mul_zero]
    have hle : Submodule.span (OreLocalization (nonZeroDivisors A) A) (φ '' ⊤) ≤
        Submodule.span (OreLocalization (nonZeroDivisors A) A) {f} := by
      rw [Submodule.span_le]
      rintro _ ⟨q, -, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨φ q, by rw [smul_eq_mul, hφf]⟩
    have hh := (Order.height_le_height_apply_of_strictMono _
      (PIRGradedPrime.strictMono_span_image_of_nonUnital φ hφinj) ⊤).trans
      (Order.height_mono hle)
    exact absurd hh (not_le.mpr (Order.height_strictMono hlt (PIRGradedPrime.height_lt_top _)))
  rw [eq_bot_iff]
  intro x hx
  have h0 : ι x = ι 0 := by rw [← he _ (ι_mem_extend hx), he0, mul_zero, map_zero]
  exact (Submodule.mem_bot A).mpr (ι_injective h0)

end DartLean.PIRPrimaryOre
