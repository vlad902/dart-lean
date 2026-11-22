module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraConjAvoid
public import DartLean.Slop.Rings.R_188.MaxQuotient
public import DartLean.Slop.Rings.R_188.MaxRingFullIdempotents
public import DartLean.Slop.Socle.MarkovMaxPI
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraStar
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.Regular.ArtinianStronglyPiRegular
public import DartLean.Slop.RingProperties.P_45.Def
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # `R_188`: ring-property facts

Proofs of `P_m` facts about `R_188` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000188` is **prime** (`PROP_000009`)

DaRT's reason is Connell's theorem (`KG` is prime iff `G` has no nontrivial finite normal
subgroup).  We give a direct, elementary argument instead, specific to Domanov's `G = A ⋊ H`.

**Key group lemma** (`R_188.exists_uniqueMul3`).  For finite `s, t ⊆ G` and `a₀ ∈ s`, `b₀ ∈ t`
there is `x ∈ G` such that `a x b = a₀ x b₀` with `a ∈ s`, `b ∈ t` forces `a = a₀`, `b = b₀`.
Take a label `λ` not occurring in `s ∪ t` (`Λ` is infinite), `T` with every index occurring in
`s ∪ t` below `2^T`, and `x = a_{0λ} · h` with `h = h(a₀)⁻¹ · xorPerm(2^T)`.  Then

* the `λ`-coordinate of `a x b` is the single point `(h(a)(0), λ)`, so it pins down `h(a)`;
* the `H`-part `h(a) h h(b)` then pins down `h(b)`;
* the `A`-part becomes `u + φ_{xorPerm 2^T}(v)`, where `u` is supported on indices `< 2^T` and
  the shifted `v` on indices `≥ 2^T`, so it pins down `u` and `v`.

**Ring step.**  If `α r β = 0` for all `r`, take `r = x` for `a₀ ∈ supp α`, `b₀ ∈ supp β`: the
coefficient of `a₀ x b₀` in `α x β` is `α(a₀) β(b₀) ≠ 0` (`R_188.coeff_mul_single_mul`). -/

namespace R_188

open R_188 R_188

universe u

/-- The coefficient of `a₀ x b₀` in `α · x · β` when that element is reached only once. -/
theorem coeff_mul_single_mul {k G : Type*} [Semiring k] [Group G] (α β : MonoidAlgebra k G)
    (x a0 b0 : G)
    (h : ∀ a ∈ α.coeff.support, ∀ b ∈ β.coeff.support, a * x * b = a0 * x * b0 →
      a = a0 ∧ b = b0) :
    (α * MonoidAlgebra.single x 1 * β).coeff (a0 * x * b0) = α.coeff a0 * β.coeff b0 := by
  have key := MonoidAlgebra.coeff_mul_mul_of_uniqueMul (f := α * MonoidAlgebra.single x 1)
    (g := β) (a0 := a0 * x) (b0 := b0) ?_
  · simpa using key
  · intro c b hc hb e
    have hc' : c * x⁻¹ ∈ α.coeff.support := by
      rw [Finsupp.mem_support_iff] at hc ⊢
      simpa using hc
    have := h _ hc' b hb (by simpa [mul_assoc] using e)
    refine ⟨?_, this.2⟩
    rw [← this.1]; simp

theorem infinite_Lam (prm : R_188.Param.{u}) : Infinite (R_188.Lam prm) :=
  Cardinal.infinite_iff.mpr
    (le_of_lt (lt_of_le_of_lt Cardinal.aleph0_le_continuum (R_188.continuum_lt_card_Lam prm)))

/-- `(a x b).left` in coordinates. -/
theorem left_mul3 (prm : R_188.Param.{u}) (a x b : R_188.G prm) :
    (a * x * b).left.toAdd = a.left.toAdd + (R_188.phi prm a.right x.left).toAdd +
      (R_188.phi prm (a.right * x.right) b.left).toAdd := by
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    toAdd_mul, toAdd_mul]

/-- **The key group lemma**: some `x` makes `a₀ x b₀` uniquely reached from `s × t`. -/
theorem exists_uniqueMul3 (prm : R_188.Param.{u}) (s t : Finset (R_188.G prm))
    (a0 b0 : R_188.G prm) (ha0 : a0 ∈ s) (hb0 : b0 ∈ t) :
    ∃ x : R_188.G prm, ∀ a ∈ s, ∀ b ∈ t, a * x * b = a0 * x * b0 → a = a0 ∧ b = b0 := by
  classical
  have := infinite_Lam prm
  let P : Finset (ℕ × R_188.Lam prm) := (s ∪ t).biUnion fun g => g.left.toAdd.support
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (P.image Prod.snd)
  let T : ℕ := (P.image Prod.fst).sup id
  have hT : ∀ g ∈ s ∪ t, ∀ p ∈ g.left.toAdd.support, p.1 < 2 ^ T ∧ p.2 ≠ l := by
    intro g hg p hp
    have hpP : p ∈ P := Finset.mem_biUnion.mpr ⟨g, hg, hp⟩
    refine ⟨lt_of_lt_of_le p.1.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num)
      (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hpP))), ?_⟩
    rintro rfl
    exact hl (Finset.mem_image_of_mem _ hpP)
  -- no coordinate with label `l` occurs
  have hzl : ∀ g ∈ s ∪ t, ∀ i, g.left.toAdd (i, l) = 0 := by
    intro g hg i
    by_contra hne
    exact (hT g hg (i, l) (Finsupp.mem_support_iff.mpr hne)).2 rfl
  let k : R_188.H := hx (2 ^ T)
  let hX : R_188.H := a0.right⁻¹ * k
  let e : Multiplicative (R_188.A prm) := Multiplicative.ofAdd (Finsupp.single (0, l) 1)
  refine ⟨⟨e, hX⟩, fun a ha b hb hab => ?_⟩
  have has : a ∈ s ∪ t := Finset.mem_union_left _ ha
  have hbs : b ∈ s ∪ t := Finset.mem_union_right _ hb
  have ha0s : a0 ∈ s ∪ t := Finset.mem_union_left _ ha0
  have hb0s : b0 ∈ s ∪ t := Finset.mem_union_right _ hb0
  have hL := congrArg (fun g : R_188.G prm => g.left.toAdd) hab
  simp only [left_mul3] at hL
  -- Step 1: the `λ`-coordinate pins down `a.right`.
  have hr : a.right = a0.right := by
    have h1 := congrArg (fun f => f (((a0.right : R_188.H) : Equiv.Perm ℕ) 0, l)) hL
    simp only [Finsupp.add_apply, phi_toAdd_apply, hzl a has, hzl b hbs, hzl a0 ha0s,
      hzl b0 hb0s, add_zero, zero_add, e, toAdd_ofAdd, H_apply_apply] at h1
    rw [Finsupp.single_apply, Finsupp.single_apply] at h1
    simp only [Prod.mk.injEq, and_true, ite_true] at h1
    by_cases hc : 0 = ((a.right : R_188.H) : Equiv.Perm ℕ) (((a0.right : R_188.H) :
      Equiv.Perm ℕ) 0)
    · apply H_ext
      have := H_apply_apply a.right (((a0.right : R_188.H) : Equiv.Perm ℕ) 0)
      rw [← hc] at this
      exact this
    · simp [hc] at h1
  -- Step 2: the `H`-part pins down `b.right`.
  have hr' : b.right = b0.right := by
    have h2 := congrArg SemidirectProduct.right hab
    change a.right * hX * b.right = a0.right * hX * b0.right at h2
    rw [hr] at h2
    exact mul_left_cancel h2
  -- Step 3: the `A`-part.
  have hK : a0.right * hX = k := mul_inv_cancel_left _ _
  rw [hr, hK] at hL
  have hL' : a.left.toAdd + (R_188.phi prm k b.left).toAdd =
      a0.left.toAdd + (R_188.phi prm k b0.left).toAdd := by
    rw [add_right_comm, add_right_comm a0.left.toAdd] at hL
    exact add_right_cancel hL
  -- `φ_k` moves indices `< 2^T` to indices `≥ 2^T`
  have hshift : ∀ g ∈ s ∪ t, ∀ p : ℕ × R_188.Lam prm, p.1 < 2 ^ T →
      (R_188.phi prm k g.left).toAdd p = 0 := by
    intro g hg p hp
    rw [phi_toAdd_apply]
    by_contra hne
    have h := (hT g hg _ (Finsupp.mem_support_iff.mpr hne)).1
    have := Nat.xor_lt_two_pow h hp
    simp only [k, hx_apply] at this
    rw [Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
    exact lt_irrefl _ this
  have hU : a.left = a0.left := by
    apply Multiplicative.toAdd.injective
    ext p
    by_cases hp : p.1 < 2 ^ T
    · have := congrArg (fun f => f p) hL'
      simpa [hshift b hbs p hp, hshift b0 hb0s p hp] using this
    · have z1 : a.left.toAdd p = 0 := by
        by_contra hne
        exact hp (hT a has p (Finsupp.mem_support_iff.mpr hne)).1
      have z2 : a0.left.toAdd p = 0 := by
        by_contra hne
        exact hp (hT a0 ha0s p (Finsupp.mem_support_iff.mpr hne)).1
      rw [z1, z2]
  rw [hU, add_left_cancel_iff] at hL'
  have hV : b.left = b0.left :=
    (R_188.phi prm k).injective (Multiplicative.toAdd.injective hL')
  exact ⟨SemidirectProduct.ext hU hr, SemidirectProduct.ext hV hr'⟩

end R_188

/-- **`PROP_000009` holds for `RING_000188`**: Domanov's `ℚG` is prime. -/
@[dart_ring_property]
theorem P_9_R_188 (prm : R_188.Param.{u}) : P_9 (R_188 prm) := by
  classical
  intro α β h
  change MonoidAlgebra ℚ (R_188.G prm) at α β
  by_contra hne
  obtain ⟨hα, hβ⟩ := not_or.mp hne
  obtain ⟨a0, ha0⟩ : α.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => hα (MonoidAlgebra.coeff_injective (by simpa using h0))
  obtain ⟨b0, hb0⟩ : β.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => hβ (MonoidAlgebra.coeff_injective (by simpa using h0))
  obtain ⟨x, hx⟩ := R_188.exists_uniqueMul3 prm _ _ a0 b0 ha0 hb0
  have h0 : α * MonoidAlgebra.single x 1 * β = 0 := h (MonoidAlgebra.single x 1)
  have := R_188.coeff_mul_single_mul α β x a0 b0 hx
  rw [h0] at this
  have hc : α.coeff a0 * β.coeff b0 ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.mp ha0) (Finsupp.mem_support_iff.mp hb0)
  exact hc (by simpa using this.symm)

end

section

/-! ### `RING_000188` is **von Neumann regular** (`PROP_000014`)

`G = A ⋊ H` is locally finite (`R_188.locallyFinite`), so every element of `ℚG` lies in `ℚF` for
a finite subgroup `F`, which is semisimple by Maschke; hence `ℚG` is even unit-regular
(`R_188.isUnitRegular`), in particular regular. -/

/-- **`PROP_000014` holds for `RING_000188`.** -/
@[dart_ring_property]
theorem P_14_R_188 (prm : R_188.Param.{u}) : P_14 (R_188 prm) :=
  isVonNeumannRegular_of_isUnitRegular (R_188.isUnitRegular prm)

end

section

/-! ### `RING_000188` is not fully prime (`PROP_000017`)

`G → H → ⟨σ₀⟩ ≅ ℤ/2` (bit `0` of `h 0`) gives two characters `χ₊ = 1`, `χ₋` of `G`, hence a
surjection `f : ℚG → ℚ × ℚ`.  Its kernel is a proper two-sided ideal that is not prime:
`a = ½(1 + σ₀)` and `b = ½(1 - σ₀)` satisfy `f a = (1, 0)`, `f b = (0, 1)`, so `a r b ∈ ker f`
for all `r` while `a, b ∉ ker f`. -/

namespace R_188.P17

open R_188 R_188

universe u

variable (prm : R_188.Param.{u})

/-- The sign `Bool → ℚ`. -/
def bs (b : Bool) : ℚ := if b then -1 else 1

theorem bs_xor (a b : Bool) : bs (a ^^ b) = bs a * bs b := by
  cases a <;> cases b <;> norm_num [bs]

/-- The character `χ₋ : G → ℚ`, the sign of bit `0` of `h 0`. -/
noncomputable def chiM : R_188.G prm →* ℚ where
  toFun g := bs ((((g.right : R_188.H) : Equiv.Perm ℕ) 0).testBit 0)
  map_one' := by
    rw [SemidirectProduct.one_right]
    rfl
  map_mul' g₁ g₂ := by
    rw [SemidirectProduct.mul_right, H_mul_apply, H_apply g₁.right, Nat.testBit_xor, bs_xor,
      mul_comm]

/-- `f = (χ₊, χ₋) : ℚG → ℚ × ℚ`. -/
noncomputable def f : MonoidAlgebra ℚ (R_188.G prm) →+* ℚ × ℚ :=
  RingHom.prod (MonoidAlgebra.lift ℚ ℚ (R_188.G prm) 1).toRingHom
    (MonoidAlgebra.lift ℚ ℚ (R_188.G prm) (chiM prm)).toRingHom

/-- `σ₀ ∈ G`. -/
noncomputable def σ0 : R_188.G prm := SemidirectProduct.inr (hx 1)

theorem chiM_σ0 : chiM prm (σ0 prm) = -1 := by
  simp [chiM, σ0, bs]

theorem f_single (g : R_188.G prm) (c : ℚ) :
    f prm (MonoidAlgebra.single g c) = (c, c * chiM prm g) := by
  simp [f, MonoidAlgebra.lift_single]

/-- `½(1 + σ₀)`. -/
noncomputable def a : MonoidAlgebra ℚ (R_188.G prm) :=
  MonoidAlgebra.single 1 (1 / 2) + MonoidAlgebra.single (σ0 prm) (1 / 2)

/-- `½(1 - σ₀)`. -/
noncomputable def b : MonoidAlgebra ℚ (R_188.G prm) :=
  MonoidAlgebra.single 1 (1 / 2) - MonoidAlgebra.single (σ0 prm) (1 / 2)

theorem f_a : f prm (a prm) = (1, 0) := by
  rw [a, map_add, f_single, f_single, chiM_σ0, map_one]
  ext <;> norm_num

theorem f_b : f prm (b prm) = (0, 1) := by
  rw [b, map_sub, f_single, f_single, chiM_σ0, map_one]
  ext <;> norm_num

end R_188.P17

open R_188.P17 in
/-- **`RING_000188` is not fully prime.** -/
@[dart_ring_property]
theorem not_P_17_R_188 (prm : R_188.Param.{u}) : ¬ P_17 (R_188 prm) := by
  intro h
  let I : TwoSidedIdeal (MonoidAlgebra ℚ (R_188.G prm)) := TwoSidedIdeal.ker (f prm)
  have hI : I ≠ ⊤ := by
    intro hI
    have : (1 : MonoidAlgebra ℚ (R_188.G prm)) ∈ I := hI ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_ker, map_one] at this
    exact one_ne_zero this
  have hp := (prime_quotient_iff I).mp (h I hI) (a prm) (b prm) fun r => by
    rw [TwoSidedIdeal.mem_ker, map_mul, map_mul, f_a, f_b]
    ext <;> simp
  rcases hp with hp | hp <;> rw [TwoSidedIdeal.mem_ker] at hp
  · rw [f_a] at hp; simp at hp
  · rw [f_b] at hp; simp at hp

end

section

/-- **`RING_000188` is strongly π-regular** (`PROP_000045`): `G` is locally finite, so every
`x ∈ ℚG` lies in `ℚF` for a finite subgroup `F`, a finite-dimensional algebra, where Fitting's
lemma gives `xⁿ = xⁿ⁺¹ y`. -/
@[dart_ring_property]
theorem P_45_R_188 (prm : R_188.Param.{u}) : P_45 (R_188 prm) := by
  classical
  change ∀ x : MonoidAlgebra ℚ (R_188.G prm), ∃ (n : ℕ) (y : MonoidAlgebra ℚ (R_188.G prm)),
    0 < n ∧ x ^ n = x ^ (n + 1) * y
  intro x
  obtain ⟨F, hF, hs⟩ := R_188.locallyFinite prm x.coeff.support
  let ι : MonoidAlgebra ℚ F →+* MonoidAlgebra ℚ (R_188.G prm) :=
    MonoidAlgebra.mapDomainRingHom ℚ F.subtype
  let y : MonoidAlgebra ℚ F := MonoidAlgebra.comapDomain Subtype.val Subtype.val_injective x
  have hy : ι y = x := by
    refine MonoidAlgebra.mapDomain_comapDomain ?_ _
    intro g hg
    exact ⟨⟨g, hs hg⟩, rfl⟩
  obtain ⟨n, z, hn, hz⟩ := isStronglyPiRegular_of_isArtinian ℚ y
  refine ⟨n, ι z, hn, ?_⟩
  rw [← hy, ← map_pow, ← map_pow, ← map_mul, hz]

end

section

/-! ### `RING_000188` is compressible (`PROP_000144`)

By `GroupAlgebraICC.P_144_of_conjAvoid` it suffices that Domanov's `G = A ⋊ H` is
conjugation-avoiding: for finite `S ∌ 1` and `F` there is `x` with `s x ≠ x f`.  Take a label
`λ` not occurring in `S ∪ F`, `T` with all indices of `S ∪ F` below `2^T`, and
`x = (a_{0λ}, σ)` with `σ = xorPerm 2^T`.  If `s x = x f` with `s = (u, h)`, `f = (u', h')`, then
`h = h'` and `u + φ_h(a_{0λ}) = a_{0λ} + φ_σ(u')`:

* if `h ≠ 1`, the coordinate `(h 0, λ)` is `1` on the left and `0` on the right;
* if `h = 1`, then `u = φ_σ(u') ≠ 0`, but `u` lives on indices `< 2^T` and `φ_σ(u')` on
  indices `≥ 2^T`. -/

namespace R_188

open R_188 R_188 R_188

universe u

variable (prm : R_188.Param.{u})

theorem conjAvoid : GroupAlgebraICC.ConjAvoid (R_188.G prm) := by
  classical
  intro S F h1S
  have := infinite_Lam prm
  let P : Finset (ℕ × R_188.Lam prm) := (S ∪ F).biUnion fun g => g.left.toAdd.support
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (P.image Prod.snd)
  let T : ℕ := (P.image Prod.fst).sup id
  have hT : ∀ g ∈ S ∪ F, ∀ p ∈ g.left.toAdd.support, p.1 < 2 ^ T ∧ p.2 ≠ l := by
    intro g hg p hp
    have hpP : p ∈ P := Finset.mem_biUnion.mpr ⟨g, hg, hp⟩
    refine ⟨lt_of_lt_of_le p.1.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num)
      (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hpP))), ?_⟩
    rintro rfl
    exact hl (Finset.mem_image_of_mem _ hpP)
  have hzl : ∀ g ∈ S ∪ F, ∀ i, g.left.toAdd (i, l) = 0 := by
    intro g hg i
    by_contra hne
    exact (hT g hg (i, l) (Finsupp.mem_support_iff.mpr hne)).2 rfl
  have hzT : ∀ g ∈ S ∪ F, ∀ p : ℕ × R_188.Lam prm, ¬ p.1 < 2 ^ T → g.left.toAdd p = 0 := by
    intro g hg p hp
    by_contra hne
    exact hp (hT g hg p (Finsupp.mem_support_iff.mpr hne)).1
  let k : R_188.H := hx (2 ^ T)
  let v : Multiplicative (R_188.A prm) := Multiplicative.ofAdd (Finsupp.single (0, l) 1)
  refine ⟨⟨v, k⟩, fun s hs f hf hsf => ?_⟩
  have hsS : s ∈ S ∪ F := Finset.mem_union_left _ hs
  have hfS : f ∈ S ∪ F := Finset.mem_union_right _ hf
  have hR : s.right = f.right := by
    have h2 := congrArg SemidirectProduct.right hsf
    change s.right * k = k * f.right at h2
    rw [R_188.H_mul_comm k] at h2
    exact mul_right_cancel h2
  have hL : s.left.toAdd + (R_188.phi prm s.right v).toAdd =
      v.toAdd + (R_188.phi prm k f.left).toAdd :=
    congrArg (fun g : R_188.G prm => g.left.toAdd) hsf
  by_cases h1 : s.right = 1
  · -- `h = 1`
    have hs0 : s.left ≠ 1 := by
      intro h0
      exact h1S (by rwa [show s = 1 from SemidirectProduct.ext h0 h1] at hs)
    obtain ⟨p, hp⟩ : s.left.toAdd.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact hs0 (Multiplicative.toAdd.injective h0)
    have hp' := congrArg (fun w => w p) hL
    simp only [Finsupp.add_apply, phi_toAdd_apply, h1, OneMemClass.coe_one,
      Equiv.Perm.one_apply] at hp'
    have hpT := (hT s hsS p hp).1
    have hk : ¬ ((k : Equiv.Perm ℕ) p.1, p.2).1 < 2 ^ T := by
      intro hlt
      have := Nat.xor_lt_two_pow hlt hpT
      simp only [k, hx_apply] at this
      rw [Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
      exact lt_irrefl _ this
    rw [hzT f hfS _ hk, add_zero] at hp'
    have h' : s.left.toAdd p = 0 := by simpa using hp'
    exact Finsupp.mem_support_iff.mp hp h'
  · -- `h ≠ 1`
    have h0 : ((s.right : R_188.H) : Equiv.Perm ℕ) 0 ≠ 0 := by
      intro h0
      exact h1 (H_ext (by rw [h0]; rfl))
    have hp' := congrArg (fun w => w (((s.right : R_188.H) : Equiv.Perm ℕ) 0, l)) hL
    simp only [Finsupp.add_apply, phi_toAdd_apply, H_apply_apply, hzl s hsS, hzl f hfS,
      zero_add, add_zero, v, toAdd_ofAdd] at hp'
    have hne : ((0 : ℕ), l) ≠ (((s.right : R_188.H) : Equiv.Perm ℕ) 0, l) := fun h =>
      h0 (congrArg Prod.fst h).symm
    simp [hne] at hp'

end R_188

/-- **`RING_000188` is compressible** (every `Λ`): `G` is ICC in the strong
"conjugation-avoiding" form, so every corner `eℚGe` has centre `ℚe`. -/
@[dart_ring_property]
theorem P_144_R_188 (prm : R_188.Param.{u}) : P_144 (R_188 prm) :=
  GroupAlgebraICC.P_144_of_conjAvoid (k := ℚ) (R_188.conjAvoid prm)

end

section

/-! ### `RING_000188` is neither a left nor a right max ring (`PROP_000148`)

The image `T` of the representation
`R_188.M.rho : ℚG → End_ℚ(ℕ →₀ ℚ)` is a countable quotient ring of `ℚG` containing the
orthogonal idempotents `E_k` (`k ∈ ℕ`), each full in the sense that a finite product
`∏ (1 - τ_m E_k τ_m)` vanishes (`R_188.M.rho_prod_eq_zero`).  The max-ring criterion
(`MaxRingIND.not_P_148_left_of_orthogonalIdempotents_of_listFull`) then shows that `T` is not max
on either side (`|T| ≤ ℵ₀ < 2^ℵ₀`), and max rings pass to quotient rings. -/

namespace R_188.Max

open R_188 R_188.M

universe u

variable (prm : R_188.Param.{u})

/-- The countable quotient `T = ρ(ℚG)`, lifted to universe `u`. -/
abbrev T : Type u := ULift.{u} (rho prm).range

/-- The surjection `ℚG ↠ T`. -/
noncomputable def π : MonoidAlgebra ℚ (R_188.G prm) →+* T prm :=
  (ULift.ringEquiv.symm : (rho prm).range ≃+* ULift.{u} (rho prm).range).toRingHom.comp
    (rho prm).rangeRestrict

theorem π_surjective : Function.Surjective (π prm) :=
  ULift.ringEquiv.symm.surjective.comp (rho prm).rangeRestrict_surjective

theorem val_π (x : MonoidAlgebra ℚ (R_188.G prm)) :
    (((π prm x).down : (rho prm).range) : Module.End ℚ V) = rho prm x := rfl

theorem π_eq {x y : MonoidAlgebra ℚ (R_188.G prm)} (h : rho prm x = rho prm y) :
    π prm x = π prm y :=
  ULift.ext (Subtype.ext h)

instance : Nontrivial (T prm) :=
  ⟨⟨π prm 0, π prm 1, fun h => by
    have := congrArg (fun t : T prm => ((t.down : (rho prm).range) : Module.End ℚ V)) h
    simp only [map_zero, map_one] at this
    exact zero_ne_one this⟩⟩

instance : Countable (T prm) := by
  have : Countable (rho prm).range := by
    change Countable (Set.range (rho prm))
    exact (countable_range_rho prm).to_subtype
  exact Countable.of_equiv _ Equiv.ulift.symm

/-- The idempotents `E_k` in `T`. -/
noncomputable def e (i : ULift.{u} ℕ) : T prm := π prm (E prm i.down)

theorem orthogonalIdempotents_e : OrthogonalIdempotents (e prm) where
  idem i := by
    change π prm _ * π prm _ = π prm _
    rw [← map_mul]
    exact π_eq prm (rho_E_mul_E prm i.down)
  ortho i j hij := by
    change π prm _ * π prm _ = 0
    rw [← map_mul, ← map_zero (π prm)]
    refine π_eq prm ?_
    rw [map_zero]
    exact rho_E_mul_E_of_ne prm fun h => hij (ULift.ext h)

theorem full_e (i : ULift.{u} ℕ) :
    ∃ l : List (T prm × T prm), (l.map fun p => 1 - p.1 * e prm i * p.2).prod = 0 := by
  refine ⟨(List.range (2 ^ (2 * i.down + 2))).map fun m =>
    (π prm (tauA prm m), π prm (tauA prm m)), ?_⟩
  have h : ((List.range (2 ^ (2 * i.down + 2))).map fun m =>
      (π prm (tauA prm m), π prm (tauA prm m))).map (fun p => 1 - p.1 * e prm i * p.2) =
      ((List.range (2 ^ (2 * i.down + 2))).map fun m =>
        1 - tauA prm m * E prm i.down * tauA prm m).map (π prm) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun m _ => ?_
    simp only [Function.comp_apply, map_sub, map_one, map_mul, e]
  rw [h, ← map_list_prod, ← map_zero (π prm)]
  refine π_eq prm ?_
  rw [map_zero]
  exact rho_prod_eq_zero prm i.down

theorem card_lt : Cardinal.mk (T prm) < 2 ^ Cardinal.mk (ULift.{u} ℕ) := by
  rw [Cardinal.mk_eq_aleph0 (ULift.{u} ℕ)]
  exact (Cardinal.mk_le_aleph0).trans_lt (Cardinal.cantor _)

end R_188.Max

open R_188.Max in
/-- **`RING_000188` is not a left max ring** (every `Λ`). -/
@[dart_ring_property]
theorem not_P_148_left_R_188 (prm : R_188.Param.{u}) : ¬ P_148.left (R_188 prm) := fun h =>
  MaxRingIND.not_P_148_left_of_orthogonalIdempotents_of_listFull (orthogonalIdempotents_e prm)
    (full_e prm) (card_lt prm) (MarkovMaxPI.P_148_left_of_surjective (π prm) (π_surjective prm) h)

open R_188.Max in
/-- **`RING_000188` is not a right max ring** (every `Λ`). -/
@[dart_ring_property]
theorem not_P_148_right_R_188 (prm : R_188.Param.{u}) : ¬ P_148.right (R_188 prm) := fun h =>
  MaxRingIND.not_P_148_right_of_orthogonalIdempotents_of_listFull (orthogonalIdempotents_e prm)
    (full_e prm) (card_lt prm) (MarkovMaxPI.P_148_right_of_surjective (π prm) (π_surjective prm) h)

end

section

/-- **`RING_000188` is involutive** (`PROP_000163`): `g ↦ g⁻¹` extends to an involution of `ℚG`. -/
@[dart_ring_property]
theorem P_163_R_188 (prm : R_188.Param.{u}) : P_163 (R_188 prm) :=
  P_163_monoidAlgebra ℚ (R_188.G prm)

end

end DartLean
