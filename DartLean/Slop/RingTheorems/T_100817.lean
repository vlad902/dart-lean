module

public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.CSContinuous.QuasiContinuousIC


@[expose] public section

universe u

namespace DartLean

/-! # `T_100817` — quasi-continuous (L) ∧ ACC annihilator (L) ⟹ UGP (R)

**Citation.**  None: a search of DaRT's publications and the held texts (Khurana–Lam,
*Rings with internal cancellation*, J. Algebra 284 (2005), §6 on the unique generator property;
Mohamed–Müller, *Continuous and Discrete Modules*, 1990) found the ingredients but not the rule.
It is assembled from Mohamed–Müller Theorem 2.33 (`QuasiContIC.ic_of_P_109`) and the
Mewborn–Winton nilpotence argument.

**Proof.**  Everything is left-handed; `l(x)` is the left annihilator.
1. *Elements with essential left annihilator are nilpotent* (`isNilpotent_of_essential`): the
   chain `l(z) ⊆ l(z²) ⊆ ⋯` of left annihilators stops, `l(zⁿ⁺¹) = l(zⁿ)`; if `zⁿ ≠ 0`, some
   `r zⁿ ≠ 0` lies in `l(z)`, so `r ∈ l(zⁿ⁺¹) = l(zⁿ)`, a contradiction.
2. *Dedekind-finite* (`isDedekindFiniteMonoid`): if `x y = 1`, `1 - yⁿ⁺¹xⁿ⁺¹ ∈ l(yⁿ⁺¹)`, and
   `(1 - yⁿ⁺¹xⁿ⁺¹) yⁿ = yⁿ (1 - y x)`; stabilization gives `yⁿ (1 - y x) = 0`, and `xⁿ yⁿ = 1`.
3. Let `a = b s`, `b = a t`.  By C1, `R a ≤ₑ R e`, `R b ≤ₑ R f`.  Put `α = e t f`, `β = f s e`,
   `w = α β - e ∈ e R e`, `w' = β α - f ∈ f R f`.  Then `a w = 0`, `(1 - e) w = 0`, and
   `R a ≤ₑ R e` make `l(w)` essential, so `w` is nilpotent; likewise `w'`.  Hence `α β = e + w`
   and `β α = f + w'` are units of the corners, and `γ = β (e + w)⁻¹` satisfies `α γ = e`,
   `γ α = f`: `R e ≅ R f`.
4. Internal cancellation (Mohamed–Müller 2.33, `R` Dedekind-finite and left quasi-continuous)
   gives `R (1 - e) ≅ R (1 - f)`, realized by `a₂ ∈ (1 - e) R (1 - f)`, `b₂ ∈ (1 - f) R (1 - e)`
   with `a₂ b₂ = 1 - e`, `b₂ a₂ = 1 - f`.  Then `u = α + a₂` is a unit with inverse `v = γ + b₂`,
   and `a u = a e t f = b`, so `a = b v`.

The proof only uses C1, internal
cancellation, Dedekind-finiteness and the nilpotence of elements with essential left annihilator.
The same-side conclusion UGP (L) is not claimed (it is false in general), so the sides are as
stated.  The mirror
`T_100817_mirror` is `2:157` from `3:109 ∧ 3:89`.
-/

namespace T100817

variable {R : Type u} [Ring R]

/-- ACC on left annihilators stops the chain `l(z) ⊆ l(z²) ⊆ ⋯`. -/
theorem P_89_chain_pow (h89 : P_89.left R) (z : R) :
    ∃ n : ℕ, ∀ r : R, r * z ^ (n + 1) = 0 → r * z ^ n = 0 := by
  obtain ⟨n, hn⟩ := h89 (fun n => {a : R | a * z ^ n = 0})
    (fun n => ⟨{z ^ n}, by ext a; simp⟩)
    (fun n a (ha : a * z ^ n = 0) => show a * z ^ (n + 1) = 0 by rw [pow_succ, ← mul_assoc, ha,
      zero_mul])
  exact ⟨n, fun r hr => hn hr⟩

/-- **Mewborn–Winton, elementwise.**  Under ACC on left annihilators, an element whose left
annihilator is essential is nilpotent. -/
theorem isNilpotent_of_essential (h89 : P_89.left R) {z : R}
    (hz : ∀ x : R, x ≠ 0 → ∃ r : R, r * x ≠ 0 ∧ r * x * z = 0) : IsNilpotent z := by
  obtain ⟨n, hn⟩ := P_89_chain_pow h89 z
  refine ⟨n, ?_⟩
  by_contra h0
  obtain ⟨r, hr0, hrz⟩ := hz _ h0
  apply hr0
  apply hn
  rw [pow_succ, ← mul_assoc, hrz]

/-- ACC on left annihilators makes `R` Dedekind-finite. -/
theorem isDedekindFiniteMonoid (h89 : P_89.left R) : IsDedekindFiniteMonoid R where
  mul_eq_one_symm {x y} hxy := by
    have hpow : ∀ n : ℕ, x ^ n * y ^ n = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc x, hxy, one_mul, ih]
    obtain ⟨n, hn⟩ := P_89_chain_pow h89 y
    have key : (1 - y ^ (n + 1) * x ^ (n + 1)) * y ^ n = y ^ n * (1 - y * x) := by
      have hx : x ^ (n + 1) * y ^ n = x := by rw [pow_succ', mul_assoc, hpow, mul_one]
      calc (1 - y ^ (n + 1) * x ^ (n + 1)) * y ^ n
          = y ^ n - y ^ (n + 1) * (x ^ (n + 1) * y ^ n) := by noncomm_ring
        _ = y ^ n * (1 - y * x) := by rw [hx, pow_succ]; noncomm_ring
    have h1 : (1 - y ^ (n + 1) * x ^ (n + 1)) * y ^ (n + 1) = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hpow, mul_one, sub_self]
    have h2 := hn _ h1
    rw [key] at h2
    have : x ^ n * (y ^ n * (1 - y * x)) = 0 := by rw [h2, mul_zero]
    rw [← mul_assoc, hpow, one_mul, sub_eq_zero] at this
    exact this.symm

/-- A nilpotent `w ∈ e R e` makes `e + w` invertible in the corner `e R e`. -/
theorem exists_corner_inv {e w : R} (he : IsIdempotentElem e) (hew : e * w = w)
    (hwe : w * e = w) (hw : IsNilpotent w) :
    ∃ k : R, (e + w) * k = e ∧ k * (e + w) = e := by
  obtain ⟨U, hU⟩ := hw.isUnit_one_add
  have h1 : e + w = e * (1 + w) := by rw [mul_add, mul_one, hew]
  have h2 : e + w = (1 + w) * e := by rw [add_mul, one_mul, hwe]
  refine ⟨(U⁻¹ : Rˣ) * e, ?_, ?_⟩
  · rw [h1, mul_assoc, ← mul_assoc (1 + w), ← hU, Units.mul_inv, one_mul, he.eq]
  · have h3 : e * (e + w) = e + w := by rw [mul_add, he.eq, hew]
    rw [mul_assoc, h3, h2, ← mul_assoc, ← hU, Units.inv_mul, one_mul]

/-- If `R c ≤ₑ R e`, `c w = 0` and `w ∈ e R`, then `l(w)` is essential. -/
theorem essential_of_mul_eq_zero {e c w : R}
    (hc : IsEssentialIn (Ideal.span {c} : Ideal R) (Ideal.span {e})) (hew : e * w = w)
    (hcw : c * w = 0) : ∀ x : R, x ≠ 0 → ∃ r : R, r * x ≠ 0 ∧ r * x * w = 0 := by
  intro x hx
  by_cases hxe : x * e = 0
  · exact ⟨1, by rwa [one_mul], by rw [one_mul, ← hew, ← mul_assoc, hxe, zero_mul]⟩
  · obtain ⟨r, hr0, hrc⟩ := exists_smul_mem_of_isEssentialIn hc
      (Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩) hxe
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hrc
    simp only [smul_eq_mul] at hr0 hd
    refine ⟨r, fun h => hr0 (by rw [← mul_assoc, h, zero_mul]), ?_⟩
    calc r * x * w = r * (x * e) * w := by nth_rw 1 [← hew]; noncomm_ring
      _ = d * (c * w) := by rw [← hd, mul_assoc]
      _ = 0 := by rw [hcw, mul_zero]

/-- Elements `α ∈ e R f`, `γ ∈ f R e` with `α γ = e`, `γ α = f` give `R e ≅ R f`. -/
theorem nonempty_equiv_of_mul {e f α γ : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hαf : α * f = α) (hγe : γ * e = γ) (hαγ : α * γ = e) (hγα : γ * α = f) :
    Nonempty ((Ideal.span {e} : Ideal R) ≃ₗ[R] (Ideal.span {f} : Ideal R)) := by
  have hmemf : ∀ x : R, x * α ∈ (Ideal.span {f} : Ideal R) := fun x =>
    Ideal.mem_span_singleton'.mpr ⟨x * α, by rw [mul_assoc, hαf]⟩
  have hmeme : ∀ y : R, y * γ ∈ (Ideal.span {e} : Ideal R) := fun y =>
    Ideal.mem_span_singleton'.mpr ⟨y * γ, by rw [mul_assoc, hγe]⟩
  let F : (Ideal.span {e} : Ideal R) →ₗ[R] (Ideal.span {f} : Ideal R) :=
    { toFun := fun x => ⟨(x : R) * α, hmemf _⟩
      map_add' := fun x y => Subtype.ext (by simp [add_mul])
      map_smul' := fun r x => Subtype.ext (by simp [smul_eq_mul, mul_assoc]) }
  let G : (Ideal.span {f} : Ideal R) →ₗ[R] (Ideal.span {e} : Ideal R) :=
    { toFun := fun y => ⟨(y : R) * γ, hmeme _⟩
      map_add' := fun x y => Subtype.ext (by simp [add_mul])
      map_smul' := fun r x => Subtype.ext (by simp [smul_eq_mul, mul_assoc]) }
  refine ⟨LinearEquiv.ofLinearMap F G ?_ ?_⟩
  · ext y
    change (y : R) * γ * α = y
    rw [mul_assoc, hγα, (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp y.property]
  · ext x
    change (x : R) * α * γ = x
    rw [mul_assoc, hαγ, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp x.property]

/-- **Core of T_100817** in `R`: `a = b s`, `b = a t` give `a = b v` with `v` a unit. -/
theorem exists_unit (h109 : P_109.left R) (h89 : P_89.left R) {a b s t : R} (hs : a = b * s)
    (ht : b = a * t) : ∃ v : R, IsUnit v ∧ a = b * v := by
  -- closures `R a ≤ₑ R e`, `R b ≤ₑ R f`
  obtain ⟨Se, ⟨Se', hSe⟩, hae⟩ := h109.1 (Ideal.span {a})
  obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hSe
  obtain ⟨Sf, ⟨Sf', hSf⟩, hbf⟩ := h109.1 (Ideal.span {b})
  obtain ⟨f, hf, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hSf
  have hae' : a * e = a :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hae.le (Ideal.mem_span_singleton_self a))
  have hbf' : b * f = b :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp (hbf.le (Ideal.mem_span_singleton_self b))
  set α : R := e * t * f with hα
  set β : R := f * s * e with hβ
  have heα : e * α = α := by rw [hα, ← mul_assoc, ← mul_assoc, he.eq]
  have hαf : α * f = α := by rw [hα, mul_assoc, hf.eq]
  have hfβ : f * β = β := by rw [hβ, ← mul_assoc, ← mul_assoc, hf.eq]
  have hβe : β * e = β := by rw [hβ, mul_assoc, he.eq]
  have haα : a * α = b := by rw [hα, ← mul_assoc, ← mul_assoc, hae', ← ht, hbf']
  have hbβ : b * β = a := by rw [hβ, ← mul_assoc, ← mul_assoc, hbf', ← hs, hae']
  -- `w = α β - e`, `w' = β α - f`
  set w : R := α * β - e with hw
  set w' : R := β * α - f with hw'
  have hew : e * w = w := by rw [hw, mul_sub, ← mul_assoc, heα, he.eq]
  have hwe : w * e = w := by rw [hw, sub_mul, mul_assoc, hβe, he.eq]
  have hfw' : f * w' = w' := by rw [hw', mul_sub, ← mul_assoc, hfβ, hf.eq]
  have hw'f : w' * f = w' := by rw [hw', sub_mul, mul_assoc, hαf, hf.eq]
  have haw : a * w = 0 := by rw [hw, mul_sub, ← mul_assoc, haα, hbβ, hae', sub_self]
  have hbw' : b * w' = 0 := by rw [hw', mul_sub, ← mul_assoc, hbβ, haα, hbf', sub_self]
  have hwn : IsNilpotent w := isNilpotent_of_essential h89 (essential_of_mul_eq_zero hae hew haw)
  have hw'n : IsNilpotent w' :=
    isNilpotent_of_essential h89 (essential_of_mul_eq_zero hbf hfw' hbw')
  obtain ⟨k, hk1, -⟩ := exists_corner_inv he hew hwe hwn
  obtain ⟨k', -, hk'2⟩ := exists_corner_inv hf hfw' hw'f hw'n
  have hαβ : α * β = e + w := by rw [hw]; abel
  have hβα : β * α = f + w' := by rw [hw']; abel
  -- `γ = β k = k' β`
  set γ : R := β * k with hγ
  have hαγ : α * γ = e := by rw [hγ, ← mul_assoc, hαβ, hk1]
  have hγ' : γ = k' * β := by
    calc γ = f * γ := by rw [hγ, ← mul_assoc, hfβ]
      _ = k' * (β * α) * γ := by rw [hβα, hk'2]
      _ = k' * β * (α * γ) := by noncomm_ring
      _ = k' * β := by rw [hαγ, mul_assoc, hβe]
  have hγα : γ * α = f := by rw [hγ', mul_assoc, hβα, hk'2]
  have hγe : γ * e = γ := by
    rw [hγ', mul_assoc, hβe]
  have heγ : f * γ = γ := by rw [hγ, ← mul_assoc, hfβ]
  -- internal cancellation: `R (1 - e) ≅ R (1 - f)`
  have hdf := isDedekindFiniteMonoid h89
  obtain ⟨φ⟩ := nonempty_equiv_of_mul he hf hαf hγe hαγ hγα
  obtain ⟨χ⟩ := QuasiContIC.ic_of_P_109 h109 hdf _ _ _ _ (isCompl_span_singleton_idempotent he)
    (isCompl_span_singleton_idempotent hf) ⟨φ⟩
  obtain ⟨a', b', hab, hba⟩ :=
    InternalCancellation.exists_mul_eq_of_linearEquiv he.one_sub hf.one_sub χ
  set a₂ : R := (1 - e) * a' * (1 - f) with ha₂
  set b₂ : R := (1 - f) * b' * (1 - e) with hb₂
  have he0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have h0e : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have hf0 : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hf.eq, sub_self]
  have h0f : (1 - f) * f = 0 := by rw [sub_mul, one_mul, hf.eq, sub_self]
  have hab₂ : a₂ * b₂ = 1 - e := by
    have : a' * (1 - f) * b' = 1 - e := by
      rw [← hba, ← mul_assoc, hab, mul_assoc, hab, he.one_sub.eq]
    calc a₂ * b₂ = (1 - e) * a' * ((1 - f) * (1 - f)) * b' * (1 - e) := by
          rw [ha₂, hb₂]; noncomm_ring
      _ = (1 - e) * (a' * (1 - f) * b') * (1 - e) := by rw [hf.one_sub.eq]; noncomm_ring
      _ = 1 - e := by rw [this, he.one_sub.eq, he.one_sub.eq]
  have hba₂ : b₂ * a₂ = 1 - f := by
    have : b' * (1 - e) * a' = 1 - f := by
      rw [← hab, ← mul_assoc, hba, mul_assoc, hba, hf.one_sub.eq]
    calc b₂ * a₂ = (1 - f) * b' * ((1 - e) * (1 - e)) * a' * (1 - f) := by
          rw [ha₂, hb₂]; noncomm_ring
      _ = (1 - f) * (b' * (1 - e) * a') * (1 - f) := by rw [he.one_sub.eq]; noncomm_ring
      _ = 1 - f := by rw [this, hf.one_sub.eq, hf.one_sub.eq]
  -- orthogonality relations
  have hαb₂ : α * b₂ = 0 := by
    calc α * b₂ = α * (f * (1 - f)) * b' * (1 - e) := by
          rw [hb₂]; nth_rw 1 [← hαf]; noncomm_ring
      _ = 0 := by rw [hf0]; noncomm_ring
  have ha₂γ : a₂ * γ = 0 := by
    calc a₂ * γ = (1 - e) * a' * ((1 - f) * f) * γ := by
          rw [ha₂]; nth_rw 1 [← heγ]; noncomm_ring
      _ = 0 := by rw [h0f]; noncomm_ring
  have hγa₂ : γ * a₂ = 0 := by
    calc γ * a₂ = γ * (e * (1 - e)) * a' * (1 - f) := by
          rw [ha₂]; nth_rw 1 [← hγe]; noncomm_ring
      _ = 0 := by rw [he0]; noncomm_ring
  have hb₂α : b₂ * α = 0 := by
    calc b₂ * α = (1 - f) * b' * ((1 - e) * e) * α := by
          rw [hb₂]; nth_rw 1 [← heα]; noncomm_ring
      _ = 0 := by rw [h0e]; noncomm_ring
  have haa₂ : a * a₂ = 0 := by
    calc a * a₂ = a * (e * (1 - e)) * a' * (1 - f) := by
          rw [ha₂]; nth_rw 1 [← hae']; noncomm_ring
      _ = 0 := by rw [he0]; noncomm_ring
  refine ⟨γ + b₂, ⟨⟨γ + b₂, α + a₂, ?_, ?_⟩, rfl⟩, ?_⟩
  · rw [add_mul, mul_add, mul_add, hγα, hγa₂, hb₂α, hba₂]; abel
  · rw [add_mul, mul_add, mul_add, hαγ, hαb₂, ha₂γ, hab₂]; abel
  · have hau : a * (α + a₂) = b := by rw [mul_add, haα, haa₂, add_zero]
    have huv : (α + a₂) * (γ + b₂) = 1 := by
      rw [add_mul, mul_add, mul_add, hαγ, hαb₂, ha₂γ, hab₂]; abel
    rw [← hau, mul_assoc, huv, mul_one]

end T100817

variable {R : Type u} [Ring R]

/-- **T_100817** (matching `T_100817/LOG.yaml`, side codes `2:109 ∧ 2:89 ⟹ 3:157`): *left
quasi-continuous ∧ ACC on left annihilators ⟹ right UGP* (`a R = b R ⟹ a = b u`, `u` a unit). -/
@[dart_ring_theorem]
theorem T_100817 : P_109.left R ∧ P_89.left R → P_157.right R := by
  rintro ⟨h109, h89⟩ a b hab
  have ha : a ∈ {x : Rᵐᵒᵖ | ∃ r : Rᵐᵒᵖ, x = r * a} := ⟨1, (one_mul a).symm⟩
  have hb : b ∈ {x : Rᵐᵒᵖ | ∃ r : Rᵐᵒᵖ, x = r * b} := ⟨1, (one_mul b).symm⟩
  rw [hab] at ha
  rw [← hab] at hb
  obtain ⟨r, hr⟩ := ha
  obtain ⟨r', hr'⟩ := hb
  obtain ⟨v, hv, hav⟩ := T100817.exists_unit h109 h89 (a := a.unop) (b := b.unop) (s := r.unop)
    (t := r'.unop) (by rw [hr]; rfl) (by rw [hr']; rfl)
  refine ⟨MulOpposite.op v, hv.op, ?_⟩
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_mul, MulOpposite.unop_op, hav]

/-- The mirror of **T_100817**: *right quasi-continuous ∧ ACC on right annihilators ⟹ left UGP*. -/
theorem T_100817_mirror : P_109.right R ∧ P_89.right R → P_157.left R := fun h =>
  (RingProperty.left_iff_right_op R).mpr (T_100817 (R := Rᵐᵒᵖ) h)

end DartLean
