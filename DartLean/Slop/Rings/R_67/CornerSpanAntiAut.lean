module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Data.Set.Countable
public import Mathlib.Algebra.Group.Submonoid.Operations

@[expose] public section

namespace DartLean

/-! # Countable spanning of minimal one-sided ideals over their corners, and anti-automorphisms

For an idempotent `e` of a ring `R`:

* `LeftCS e`: the right ideal `e R` is spanned, as a left `e R e`-module, by a countable set
  (every `e x` is a finite sum of terms `(e a e) s` with `s` in a fixed countable set);
* `RightCS e`: the left ideal `R e` is countably spanned as a right `e R e`-module.

An anti-automorphism `ψ : R ≃+* Rᵐᵒᵖ` carries `R f` to `ε R` for `f = ψ ε` (`leftCS_of_antiAut`).
In a prime ring, an idempotent `f` whose corner is a division ring lies in `R ε R` for every
`ε ≠ 0` (`exists_eq_mul_mul_of_prime`), so if `R ε` is countably spanned over a central subset,
so is `R f` (`rightCS_of_eq`). Together (`isEmpty_antiAut`): if `ε R ε` is a division ring,
`R ε` is countably spanned and `ε R` is not, then `R` has no anti-automorphism.  (This is the
lemma of the `ster_bergman` sweep, S6, in the form needed for Šter's ring `RING_000067`.) -/

namespace R_67

variable {R : Type*} [Ring R]

/-- `e R` is countably spanned as a left `e R e`-module. -/
def LeftCS (e : R) : Prop :=
  ∃ S : Set R, S.Countable ∧
    ∀ x, e * x ∈ AddSubmonoid.closure {y | ∃ a, ∃ s ∈ S, y = e * a * e * s}

/-- `R f` is countably spanned as a right `f R f`-module. -/
def RightCS (f : R) : Prop :=
  ∃ S : Set R, S.Countable ∧
    ∀ x, x * f ∈ AddSubmonoid.closure {y | ∃ s ∈ S, ∃ a, y = s * (f * a * f)}

/-- The inverse of an anti-automorphism, as an additive map `R → R`. -/
def antiInv (ψ : R ≃+* Rᵐᵒᵖ) : R →+ R where
  toFun z := ψ.symm (MulOpposite.op z)
  map_zero' := by rw [MulOpposite.op_zero, map_zero]
  map_add' a b := by rw [MulOpposite.op_add, map_add]

theorem antiInv_apply (ψ : R ≃+* Rᵐᵒᵖ) (z : R) : antiInv ψ z = ψ.symm (MulOpposite.op z) := rfl

theorem antiInv_mul (ψ : R ≃+* Rᵐᵒᵖ) (a b : R) : antiInv ψ (a * b) = antiInv ψ b * antiInv ψ a := by
  rw [antiInv_apply, antiInv_apply, antiInv_apply, MulOpposite.op_mul, map_mul]

theorem antiInv_unop (ψ : R ≃+* Rᵐᵒᵖ) (z : R) : antiInv ψ (ψ z).unop = z := by
  rw [antiInv_apply, MulOpposite.op_unop, RingEquiv.symm_apply_apply]

theorem unop_antiInv (ψ : R ≃+* Rᵐᵒᵖ) (z : R) : (ψ (antiInv ψ z)).unop = z := by
  rw [antiInv_apply, RingEquiv.apply_symm_apply, MulOpposite.unop_op]

theorem unop_mul (ψ : R ≃+* Rᵐᵒᵖ) (a b : R) : (ψ (a * b)).unop = (ψ b).unop * (ψ a).unop := by
  rw [map_mul, MulOpposite.unop_mul]

/-- **An anti-automorphism carries countable spanning of `R f` to that of `ε R`**, `f = ψ ε`. -/
theorem leftCS_of_antiAut (ψ : R ≃+* Rᵐᵒᵖ) {e : R} (h : RightCS (ψ e).unop) : LeftCS e := by
  obtain ⟨S, hS, hspan⟩ := h
  refine ⟨antiInv ψ '' S, hS.image _, fun x => ?_⟩
  have hx := hspan (ψ x).unop
  rw [← unop_mul] at hx
  have hmap := AddSubmonoid.mem_map_of_mem (antiInv ψ) hx
  rw [antiInv_unop, AddMonoidHom.map_mclosure] at hmap
  refine AddSubmonoid.closure_mono ?_ hmap
  rintro _ ⟨y, ⟨s, hs, a, rfl⟩, rfl⟩
  refine ⟨antiInv ψ a, antiInv ψ s, ⟨s, hs, rfl⟩, ?_⟩
  rw [antiInv_mul, antiInv_mul, antiInv_mul, antiInv_unop]
  simp only [mul_assoc]

/-- **In a prime ring, an idempotent with division corner lies in `R ε R`** for any `ε ≠ 0`. -/
theorem exists_eq_mul_mul_of_prime (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    {f ε : R} (hf : f ≠ 0) (hε : ε ≠ 0)
    (hdiv : ∀ x, f * x * f ≠ 0 → ∃ y, f * x * f * (f * y * f) = f) :
    ∃ a b, f = a * ε * b := by
  obtain ⟨r, hr⟩ : ∃ r, f * r * ε ≠ 0 := by
    by_contra! h
    exact (hprime f ε h).elim hf hε
  obtain ⟨s, hs⟩ : ∃ s, f * r * ε * s * f ≠ 0 := by
    by_contra! h
    exact (hprime _ f h).elim hr hf
  have hx : f * (r * ε * s) * f = f * r * ε * s * f := by simp only [mul_assoc]
  obtain ⟨y, hy⟩ := hdiv (r * ε * s) (hx ▸ hs)
  refine ⟨f * r, s * f * (f * y * f), ?_⟩
  exact hy.symm.trans (by simp only [mul_assoc])

/-- **Countable spanning of `R ε` over a central set passes to `R f` for `f ∈ R ε R`.** -/
theorem rightCS_of_eq {Z S : Set R} (hZ : ∀ z ∈ Z, ∀ w : R, z * w = w * z) (hS : S.Countable)
    {ε : R} (hspan : ∀ x, x * ε ∈ AddSubmonoid.closure {y | ∃ s ∈ S, ∃ z ∈ Z, y = s * z})
    {f a b : R} (hf : f * f = f) (hfab : f = a * ε * b) : RightCS f := by
  refine ⟨(fun s => s * b * f) '' S, hS.image _, fun x => ?_⟩
  have hx : x * f = (x * a * ε) * (b * f) := by
    conv_lhs => rw [← hf]
    rw [hfab]
    simp only [mul_assoc]
  have hmem := AddSubmonoid.mem_map_of_mem (AddMonoidHom.mulRight (b * f)) (hspan (x * a))
  rw [AddMonoidHom.map_mclosure] at hmem
  rw [hx]
  refine AddSubmonoid.closure_mono ?_ hmem
  rintro _ ⟨y, ⟨s, hs, z, hz, rfl⟩, rfl⟩
  refine ⟨s * b * f, ⟨s, hs, rfl⟩, z, ?_⟩
  change s * z * (b * f) = s * b * f * (f * z * f)
  have h1 : f * z * f = z * f := by rw [← hZ z hz f, mul_assoc, hf]
  calc s * z * (b * f) = s * (z * b) * f := by simp only [mul_assoc]
    _ = s * b * (z * f) := by rw [hZ z hz b]; simp only [mul_assoc]
    _ = s * b * (z * (f * f)) := by rw [hf]
    _ = s * b * f * (f * z * f) := by
      rw [hf, h1, mul_assoc (s * b) f, ← mul_assoc f z f, h1]

/-- **No anti-automorphism.**  `R` prime, `ε` an idempotent with division corner, `R ε`
countably spanned over a central set, `ε R` not countably spanned over `ε R ε`. -/
theorem isEmpty_antiAut (hprime : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    {ε : R} (hidem : ε * ε = ε) (hε : ε ≠ 0)
    (hcorner : ∀ x, ε * x * ε ≠ 0 → ∃ y, ε * y * ε * (ε * x * ε) = ε)
    {Z S : Set R} (hZ : ∀ z ∈ Z, ∀ w : R, z * w = w * z) (hS : S.Countable)
    (hspan : ∀ x, x * ε ∈ AddSubmonoid.closure {y | ∃ s ∈ S, ∃ z ∈ Z, y = s * z})
    (hL : ¬ LeftCS ε) : IsEmpty (R ≃+* Rᵐᵒᵖ) := by
  refine ⟨fun ψ => hL (leftCS_of_antiAut ψ ?_)⟩
  set f := (ψ ε).unop with hfdef
  have hff : f * f = f := by rw [hfdef, ← unop_mul, hidem]
  have hf0 : f ≠ 0 := by
    intro h
    apply hε
    rw [← antiInv_unop ψ ε, ← hfdef, h, map_zero]
  have hφf : antiInv ψ f = ε := antiInv_unop ψ ε
  have hdiv : ∀ x, f * x * f ≠ 0 → ∃ y, f * x * f * (f * y * f) = f := by
    intro x hx
    have hx' : ε * antiInv ψ x * ε ≠ 0 := by
      intro h
      apply hx
      rw [← unop_antiInv ψ (f * x * f), antiInv_mul, antiInv_mul, hφf, ← mul_assoc, h, map_zero,
        MulOpposite.unop_zero]
    obtain ⟨y, hy⟩ := hcorner _ hx'
    refine ⟨(ψ y).unop, ?_⟩
    have := congrArg (fun z => (ψ z).unop) hy
    simp only [unop_mul] at this
    rw [unop_antiInv, ← hfdef] at this
    simpa only [mul_assoc] using this
  obtain ⟨a, b, hab⟩ := exists_eq_mul_mul_of_prime hprime hf0 hε hdiv
  exact rightCS_of_eq hZ hS hspan hff hab

end R_67

end DartLean
