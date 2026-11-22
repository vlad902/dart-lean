module

public import DartLean.Slop.Rings.R_200.ExpLeibniz
public import DartLean.Slop.Rings.R_200.Twist
public import DartLean.Slop.Rings.R_200.Def

@[expose] public noncomputable section

/-! # `RING_000200`: anti-automorphisms `twist ∘ exp(-Δ)` of Makar-Limanov's `A`

Let `T = exp(-Δ)`,
`Δ = ∂/∂q₁ ∘ ∂/∂p₁`, and let `ε = twist σ θ` be a coefficient twist by a ring automorphism `σ`
of `F` and a character `θ : Γ → F` that is trivial on `p₂, q₂, …` and satisfies
`θ(p₁⁻¹) θ(q₁⁻¹) = -1`.  Then `ε ∂/∂p₁ = θ(p₁⁻¹) ∂/∂p₁ ε`, `ε ∂/∂q₁ = θ(q₁⁻¹) ∂/∂q₁ ε`, and by
the Leibniz rule `T(a ∗ b) = ∑ⱼ (-1)ʲ/j! (∂/∂p₁)ʲ(Ta) (∂/∂q₁)ʲ(Tb)` (`expDN_twN`)

  `ε T (a ∗ b) = ∑ⱼ 1/j! (∂/∂p₁)ʲ(εTa) (∂/∂q₁)ʲ(εTb) = εT(b) ∗ εT(a)`.

`φ = εT` is bijective with inverse `exp(Δ) ∘ ε⁻¹` (`expDN_expDN`), so it is a ring isomorphism
`A ≃+* Aᵐᵒᵖ` (`antiEquiv`).  `T` is defined globally through the literal derivations `D`
(`expD`), and equals the Euler-form `expDN m` on each `A_{m,n}` (`expD_eq_expDN`).
-/

namespace DartLean.R_200

open HahnSeries Finset SummableFamily

variable {F : Type*} [Field F] [CharZero F]

/-! ### At a fixed level -/

section Level

variable {σ : F →+* F} {θ : Γ → F}

theorem twist_negFam (hθ : ∀ g h, θ (g + h) = θ g * θ h) (hgen : ∀ j, 2 ≤ j → θ (-gen j) = 1)
    (htw : tw θ false * tw θ true = -1) (m : ℕ) (x y : F⟦Γ⟧) :
    twist σ θ (negFam m x y).hsum = twN m false (twist σ θ x) (twist σ θ y) := by
  rw [twist_hsum, twN]
  refine hsum_congr fun j => ?_
  change twist σ θ (negTerm F m x y j) = twTerm F m false (twist σ θ x) (twist σ θ y) j
  rw [negTerm, twTerm, twist_smul, twist_mul σ θ hθ, twist_DN_pow hθ hgen,
    twist_DN_pow hθ hgen, smul_mul_smul_comm, smul_smul]
  congr 1
  simp only [map_mul, map_pow, map_neg, map_one, map_inv₀, map_natCast]
  rw [mul_assoc, ← mul_pow, htw, mul_comm, mul_assoc, ← mul_pow]
  norm_num

/-- `εT(a ∗ b) = εT(b) ∗ εT(a)` on all of `F⟦Γ⟧`, at level `m`. -/
theorem twist_expDN_twN (hθ : ∀ g h, θ (g + h) = θ g * θ h)
    (hgen : ∀ j, 2 ≤ j → θ (-gen j) = 1) (htw : tw θ false * tw θ true = -1) (m : ℕ)
    (a b : F⟦Γ⟧) :
    twist σ θ (expDN m (-1) (twN m true a b)) =
      twN m true (twist σ θ (expDN m (-1) b)) (twist σ θ (expDN m (-1) a)) := by
  rw [expDN_twN, twist_negFam hθ hgen htw, twN_swap]
  rfl

end Level

theorem expDN_one (m : ℕ) (c : F) : expDN m c 1 = 1 := by
  rw [expDN, hsum_eq_sum _ {0}]
  · simp [expFam_apply, expTerm]
  · intro k hk
    simp only [Finset.mem_singleton] at hk
    rw [expFam_apply, expTerm, Dl_pow, mul_apply_eq_comp, DN_pow_one _ _ _ hk, map_zero,
      smul_zero]

/-! ### The global exponential -/

open Classical in
/-- `exp(c Δ) u = ∑ₖ cᵏ/k! (∂/∂q₁)ᵏ (∂/∂p₁)ᵏ u` with Makar-Limanov's derivations `D`, as the
sum of the family of its terms when that family is summable. -/
def expD (c : F) (u : F⟦Γ⟧) : F⟦Γ⟧ :=
  if h : ∃ s : SummableFamily Γ F ℕ,
      ∀ k, s k = (c ^ k * (k.factorial : F)⁻¹) • (D true)^[k] ((D false)^[k] u) then
    h.choose.hsum
  else 0

theorem expD_eq_expDN {u : F⟦Γ⟧} {m n : ℕ} (hn : n ≠ 0) (hu : u.support ⊆ G m n) (c : F) :
    expD c u = expDN m c u := by
  have hs : ∀ k, expFam m c u k =
      (c ^ k * (k.factorial : F)⁻¹) • (D true)^[k] ((D false)^[k] u) := fun k => by
    rw [expFam_apply, expTerm, D_pow_eq_DN false hn hu,
      D_pow_eq_DN true hn (DN_pow_support_le (G_mono le_rfl (one_dvd n) hn) false hu k), Dl_pow,
      mul_apply_eq_comp]
  have hex : ∃ s : SummableFamily Γ F ℕ,
      ∀ k, s k = (c ^ k * (k.factorial : F)⁻¹) • (D true)^[k] ((D false)^[k] u) := ⟨_, hs⟩
  rw [expD, dite_eq_left hex, expDN]
  exact hsum_congr fun k => (hex.choose_spec k).trans (hs k).symm

theorem expD_support {u : F⟦Γ⟧} {m n : ℕ} (hn : n ≠ 0) (hu : u.support ⊆ G m n) (c : F) :
    (expD c u).support ⊆ G m n := by
  rw [expD_eq_expDN hn hu]
  exact expDN_support_le (G_mono le_rfl (one_dvd n) hn) c hu

theorem expD_mem {u : F⟦Γ⟧} (hu : u ∈ Asub F) (c : F) : expD c u ∈ Asub F := by
  obtain ⟨m, n, hn, hu⟩ := hu
  exact mem_Asub_of hn.ne' (expD_support hn.ne' hu c)

/-! ### The anti-automorphism -/

section Phi

variable (σ : F →+* F) (θ : Γ → F)

/-- `φ = twist σ θ ∘ exp(-Δ)`. -/
def phi (u : F⟦Γ⟧) : F⟦Γ⟧ := twist σ θ (expD (-1) u)

variable {σ θ}

theorem phi_support {u : F⟦Γ⟧} {m n : ℕ} (hn : n ≠ 0) (hu : u.support ⊆ G m n) :
    (phi σ θ u).support ⊆ G m n :=
  (support_twist_subset σ θ _).trans (expD_support hn hu _)

theorem phi_mem {u : F⟦Γ⟧} (hu : u ∈ Asub F) : phi σ θ u ∈ Asub F := by
  obtain ⟨m, n, hn, hu⟩ := hu
  exact mem_Asub_of hn.ne' (phi_support hn.ne' hu)

theorem phi_star (hθ : ∀ g h, θ (g + h) = θ g * θ h) (hgen : ∀ j, 2 ≤ j → θ (-gen j) = 1)
    (htw : tw θ false * tw θ true = -1) {a b : F⟦Γ⟧} (ha : a ∈ Asub F) (hb : b ∈ Asub F) :
    phi σ θ (star a b) = star (phi σ θ b) (phi σ θ a) := by
  obtain ⟨m, n, hn, ha', hb'⟩ := common_bound ha hb
  rw [star_eq_twN hn ha' hb', star_eq_twN hn (phi_support hn hb') (phi_support hn ha'), phi, phi,
    phi, expD_eq_expDN hn (twN_support hn ha' hb'), expD_eq_expDN hn ha', expD_eq_expDN hn hb',
    twist_expDN_twN hθ hgen htw]

theorem phi_add {a b : F⟦Γ⟧} (ha : a ∈ Asub F) (hb : b ∈ Asub F) :
    phi σ θ (a + b) = phi σ θ a + phi σ θ b := by
  obtain ⟨m, n, hn, ha', hb'⟩ := common_bound ha hb
  have hab : (a + b).support ⊆ G m n := fun g hg =>
    (support_add_subset a b hg).elim (ha' ·) (hb' ·)
  rw [phi, phi, phi, expD_eq_expDN hn hab, expD_eq_expDN hn ha', expD_eq_expDN hn hb', expDN_add,
    twist_add]

theorem phi_one (hθ0 : θ 0 = 1) : phi σ θ 1 = 1 := by
  rw [phi, expD_eq_expDN one_ne_zero (one_support 0 1), expDN_one, twist_one σ θ hθ0]

end Phi

/-! ### Bijectivity -/

section Bij

variable {σ : F ≃+* F} {θ : Γ → F}

/-- The inverse twist. -/
def twistInv (σ : F ≃+* F) (θ : Γ → F) : F⟦Γ⟧ → F⟦Γ⟧ :=
  twist (σ.symm : F →+* F) fun g => σ.symm (θ g)⁻¹

omit [CharZero F] in
theorem twist_twistInv (hθ : ∀ g, θ g ≠ 0) (u : F⟦Γ⟧) :
    twist (σ : F →+* F) θ (twistInv σ θ u) = u := by
  ext g
  simp only [twistInv, coeff_twist, RingHom.coe_coe, map_mul, RingEquiv.apply_symm_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (hθ g), one_mul]

omit [CharZero F] in
theorem twistInv_twist (hθ : ∀ g, θ g ≠ 0) (u : F⟦Γ⟧) :
    twistInv σ θ (twist (σ : F →+* F) θ u) = u := by
  ext g
  simp only [twistInv, coeff_twist, RingHom.coe_coe, ← map_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (hθ g), one_mul, RingEquiv.symm_apply_apply]

omit [CharZero F] in
theorem support_twistInv_subset (u : F⟦Γ⟧) : (twistInv σ θ u).support ⊆ u.support :=
  support_twist_subset _ _ u

theorem phi_injective (hθ : ∀ g, θ g ≠ 0) {a b : F⟦Γ⟧} (ha : a ∈ Asub F) (hb : b ∈ Asub F)
    (h : phi (σ : F →+* F) θ a = phi (σ : F →+* F) θ b) : a = b := by
  obtain ⟨m, n, hn, ha', hb'⟩ := common_bound ha hb
  have h' := congrArg (twistInv σ θ) h
  rw [phi, phi, twistInv_twist hθ, twistInv_twist hθ, expD_eq_expDN hn ha',
    expD_eq_expDN hn hb'] at h'
  have h'' := congrArg (expDN m 1) h'
  rwa [expDN_expDN, expDN_expDN, add_neg_cancel, expDN_zero, expDN_zero] at h''

theorem phi_surjective (hθ : ∀ g, θ g ≠ 0) {y : F⟦Γ⟧} (hy : y ∈ Asub F) :
    ∃ x ∈ Asub F, phi (σ : F →+* F) θ x = y := by
  obtain ⟨m, n, hn, hy'⟩ := hy
  have hz : (twistInv σ θ y).support ⊆ G m n := (support_twistInv_subset y).trans hy'
  refine ⟨expD 1 (twistInv σ θ y), mem_Asub_of hn.ne' (expD_support hn.ne' hz 1), ?_⟩
  rw [phi, expD_eq_expDN hn.ne' (expD_support hn.ne' hz 1), expD_eq_expDN hn.ne' hz,
    expDN_expDN, neg_add_cancel, expDN_zero, twist_twistInv hθ]

end Bij

/-! ### The ring isomorphism `A ≃+* Aᵐᵒᵖ` -/

/-- Hypotheses on a twist `(σ, θ)` making `twist σ θ ∘ exp(-Δ)` an anti-automorphism of `A`:
`θ` is a character, trivial on `p₂, q₂, …`, with `θ(p₁⁻¹) θ(q₁⁻¹) = -1`. -/
structure TwistData (F : Type*) [Field F] where
  /-- The coefficient automorphism. -/
  σ : F ≃+* F
  /-- The character. -/
  θ : Γ → F
  map_add : ∀ g h, θ (g + h) = θ g * θ h
  map_zero : θ 0 = 1
  gen : ∀ j, 2 ≤ j → θ (-gen j) = 1
  tw_mul : tw θ false * tw θ true = -1

theorem TwistData.ne_zero (d : TwistData F) (g : Γ) : d.θ g ≠ 0 := fun h => by
  have := d.map_add g (-g)
  rw [add_neg_cancel, d.map_zero, h, zero_mul] at this
  exact one_ne_zero this

/-- `φ = twist ∘ exp(-Δ)` as a ring homomorphism `A → Aᵐᵒᵖ`. -/
def phiHom (d : TwistData F) : MLA F →+* (MLA F)ᵐᵒᵖ where
  toFun a := MulOpposite.op ⟨phi (d.σ : F →+* F) d.θ a.val, phi_mem a.property⟩
  map_one' := by
    congr 1
    exact Subtype.ext (phi_one d.map_zero)
  map_mul' a b := by
    rw [← MulOpposite.op_mul]
    congr 1
    exact Subtype.ext (phi_star d.map_add d.gen d.tw_mul a.property b.property)
  map_zero' := by
    congr 1
    apply Subtype.ext
    have h := phi_add (σ := (d.σ : F →+* F)) (θ := d.θ) (zero_mem (Asub F)) (zero_mem (Asub F))
    rw [add_zero, left_eq_add] at h
    exact h
  map_add' a b := by
    rw [← MulOpposite.op_add]
    congr 1
    exact Subtype.ext (phi_add a.property b.property)

/-- **Makar-Limanov's `A` is anti-isomorphic to itself**: `twist σ θ ∘ exp(-Δ)` is a ring
isomorphism `A ≃+* Aᵐᵒᵖ` for any `TwistData`. -/
def antiEquiv (d : TwistData F) : MLA F ≃+* (MLA F)ᵐᵒᵖ :=
  RingEquiv.ofBijective (phiHom d)
    ⟨fun a b h => Subtype.ext (phi_injective d.ne_zero a.property b.property
        (congrArg Subtype.val (MulOpposite.op_injective h))),
      fun y => by
        obtain ⟨x, hx, hxy⟩ := phi_surjective (σ := d.σ) d.ne_zero y.unop.property
        exact ⟨⟨x, hx⟩, MulOpposite.unop_injective (Subtype.ext hxy)⟩⟩

theorem antiEquiv_apply (d : TwistData F) (a : MLA F) :
    ((antiEquiv d a).unop : F⟦Γ⟧) = phi (d.σ : F →+* F) d.θ a := rfl

end DartLean.R_200
