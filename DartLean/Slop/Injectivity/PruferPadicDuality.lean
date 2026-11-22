module

public import DartLean.Slop.Socle.VDomainSymmetry
public import DartLean.Slop.Modules.PruferPadicModule
public import Mathlib.Logic.Equiv.PartialEquiv

@[expose] public section

namespace DartLean

/-! # Injectivity and homomorphisms of `ℤ(2^∞)` over `ℤ_(2)` and over `ℤ₂`

The module theory behind the Ikeda–Nakayama and simple-injectivity cells of Puninski's ring
`R_97 = [[ℤ_(2), ℤ(2^∞)], [0, ℤ₂]]`:

* `ℤ(2^∞)` is injective over the PIDs `ℤ_(2)` and `ℤ₂` (Baer, from divisibility):
  `baer_r69`, `baer_padic`, with the extension-from-a-submodule form `exists_extend_r69`,
  `exists_extend_padic`;
* every `ℤ_(2)`-endomorphism of `ℤ(2^∞)` is a `2`-adic scalar (`r69End_eq_smul`), so
  `Hom_{ℤ_(2)}(ℤ_(2) ⊕ ℤ(2^∞), ℤ(2^∞)) = ℤ(2^∞) ⊕ ℤ₂` (`r69Hom_eq`) and
  `Hom_{ℤ₂}(ℤ(2^∞) ⊕ ℤ₂, ℤ(2^∞)) = ℤ₂ ⊕ ℤ(2^∞)` (`padicHom_eq`);
* a `ℤ₂`-submodule of `ℤ(2^∞) ⊕ ℤ₂` either contains `ℤ(2^∞) ⊕ 0` or has bounded
  `ℤ(2^∞)`-projection (`top_or_bounded`), and on a bounded set a `2`-adic scalar acts as an integer
  (`exists_int_smul_eq_of_bounded`). -/

namespace Zpinf

/-- **Simultaneous integer approximation**: a `2`-adic scalar acts on any two given elements of
`ℤ(2^∞)` as one and the same integer. -/
theorem exists_intCast_smul_eq₂ (c : ℤ_[2]) (x y : Zpinf) :
    ∃ m : ℤ, ((m : ℤ_[2])) • x = c • x ∧ ((m : ℤ_[2])) • y = c • y := by
  rcases cyclic_comparable x y with ⟨e, he⟩ | ⟨e, he⟩
  · obtain ⟨m, hm⟩ := exists_intCast_smul_eq c x
    refine ⟨m, hm, ?_⟩
    rw [← he, smul_comm, hm, smul_comm]
  · obtain ⟨m, hm⟩ := exists_intCast_smul_eq c y
    refine ⟨m, ?_, hm⟩
    rw [← he, smul_comm, hm, smul_comm]

theorem baer_r69 : Module.Baer R_69 Zpinf :=
  baer_of_forall_exists_smul_eq fun _ ha x => exists_r69_smul_eq ha x

theorem baer_padic : Module.Baer ℤ_[2] Zpinf :=
  baer_of_forall_exists_smul_eq fun _ ha x => exists_smul_eq ha x

/-- Extension of a `ℤ_(2)`-linear map into `ℤ(2^∞)` from a submodule. -/
theorem exists_extend_r69 {P : Type*} [AddCommGroup P] [Module R_69 P] (U : Submodule R_69 P)
    (φ : U →ₗ[R_69] Zpinf) : ∃ Φ : P →ₗ[R_69] Zpinf, ∀ u : U, Φ u = φ u := by
  obtain ⟨Φ, hΦ⟩ := baer_r69.extension_property U.subtype Subtype.val_injective φ
  exact ⟨Φ, fun u => congrArg (fun g : U →ₗ[R_69] Zpinf => g u) hΦ⟩

/-- Extension of a `ℤ₂`-linear map into `ℤ(2^∞)` from a submodule. -/
theorem exists_extend_padic {P : Type*} [AddCommGroup P] [Module ℤ_[2] P] (U : Submodule ℤ_[2] P)
    (φ : U →ₗ[ℤ_[2]] Zpinf) : ∃ Φ : P →ₗ[ℤ_[2]] Zpinf, ∀ u : U, Φ u = φ u := by
  obtain ⟨Φ, hΦ⟩ := baer_padic.extension_property U.subtype Subtype.val_injective φ
  exact ⟨Φ, fun u => congrArg (fun g : U →ₗ[ℤ_[2]] Zpinf => g u) hΦ⟩

/-- **`End_{ℤ_(2)}(ℤ(2^∞)) = ℤ₂`**: an additive, `ℤ_(2)`-linear endomorphism commutes with every
`2`-adic scalar (which acts on two given elements as one integer), hence is a `2`-adic scalar. -/
theorem r69End_eq_smul (μ : Zpinf →ₗ[R_69] Zpinf) : ∃ h : ℤ_[2], ∀ x : Zpinf, μ x = h • x := by
  let μ' : Zpinf →ₗ[ℤ_[2]] Zpinf :=
    { toFun := μ
      map_add' := μ.map_add
      map_smul' := fun c x => by
        obtain ⟨m, hm1, hm2⟩ := exists_intCast_smul_eq₂ c x (μ x)
        rw [RingHom.id_apply, ← hm1, ← hm2, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
          map_zsmul] }
  obtain ⟨h, hh⟩ := end_eq_smul μ'
  exact ⟨h, hh⟩

/-- **`Hom_{ℤ_(2)}(ℤ_(2) ⊕ ℤ(2^∞), ℤ(2^∞)) = ℤ(2^∞) ⊕ ℤ₂`.** -/
theorem r69Hom_eq (Φ : (R_69 × Zpinf) →ₗ[R_69] Zpinf) :
    ∃ (n₀ : Zpinf) (h : ℤ_[2]), ∀ a n, Φ (a, n) = a • n₀ + h • n := by
  obtain ⟨h, hh⟩ := r69End_eq_smul (Φ ∘ₗ LinearMap.inr R_69 R_69 Zpinf)
  refine ⟨Φ (1, 0), h, fun a n => ?_⟩
  have : ((a, n) : R_69 × Zpinf) = a • ((1 : R_69), (0 : Zpinf)) + (0, n) := by
    simp [Prod.smul_mk]
  rw [this, map_add, map_smul, ← hh]
  rfl

/-- **`Hom_{ℤ₂}(ℤ(2^∞) ⊕ ℤ₂, ℤ(2^∞)) = ℤ₂ ⊕ ℤ(2^∞)`.** -/
theorem padicHom_eq (Φ : (Zpinf × ℤ_[2]) →ₗ[ℤ_[2]] Zpinf) :
    ∃ (β : ℤ_[2]) (n₀ : Zpinf), ∀ n b, Φ (n, b) = β • n + b • n₀ := by
  obtain ⟨β, hβ⟩ := end_eq_smul (Φ ∘ₗ LinearMap.inl ℤ_[2] Zpinf ℤ_[2])
  refine ⟨β, Φ (0, 1), fun n b => ?_⟩
  have : ((n, b) : Zpinf × ℤ_[2]) = (n, 0) + b • ((0 : Zpinf), (1 : ℤ_[2])) := by
    simp [Prod.smul_mk]
  rw [this, map_add, map_smul, ← hβ]
  rfl

/-- `d ∈ (2^J)` kills the `2^J`-torsion. -/
theorem smul_eq_zero_of_mem_span {d : ℤ_[2]} {J : ℕ}
    (hd : d ∈ (Ideal.span {(2 : ℤ_[2]) ^ J} : Ideal ℤ_[2])) {n : Zpinf}
    (hn : ((2 : ℤ_[2]) ^ J) • n = 0) : d • n = 0 := by
  obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.mp hd
  rw [mul_smul, hn, smul_zero]

/-- On the `2^J`-torsion a `2`-adic scalar acts as an integer. -/
theorem exists_int_smul_eq_of_bounded (β : ℤ_[2]) (J : ℕ) :
    ∃ m : ℤ, ∀ n : Zpinf, ((2 : ℤ_[2]) ^ J) • n = 0 → ((m : ℤ_[2])) • n = β • n := by
  refine ⟨PadicInt.appr β J, fun n hn => ?_⟩
  have hmem := PadicInt.appr_spec J β
  rw [show ((2 : ℕ) : ℤ_[2]) ^ J = (2 : ℤ_[2]) ^ J by norm_cast] at hmem
  have h0 := smul_eq_zero_of_mem_span hmem hn
  rw [sub_smul, sub_eq_zero] at h0
  rw [h0]
  norm_cast

/-- A proper `ℤ₂`-submodule of `ℤ(2^∞)` is killed by a power of `2`. -/
theorem exists_bound_of_ne_top {K : Submodule ℤ_[2] Zpinf} (hK : K ≠ ⊤) :
    ∃ J : ℕ, ∀ n ∈ K, ((2 : ℤ_[2]) ^ J) • n = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, m ∉ K := by
    by_contra h
    push Not at h
    exact hK (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨J, hJ⟩ := exists_two_pow_smul_eq_zero m
  refine ⟨J, fun n hn => ?_⟩
  rcases submodule_padic_le_total K (Submodule.span ℤ_[2] {m}) with h | h
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (h hn)
    rw [smul_comm, hJ, smul_zero]
  · exact absurd (h (Submodule.mem_span_singleton_self m)) hm

/-- **Dichotomy for `ℤ₂`-submodules of `ℤ(2^∞) ⊕ ℤ₂`**: either `ℤ(2^∞) ⊕ 0 ⊆ Z`, or the
`ℤ(2^∞)`-coordinates of `Z` are killed by a common power of `2`.  (`Z ∩ (ℤ(2^∞) ⊕ 0)` is proper,
hence bounded, and `Z` is that plus one element whose `ℤ₂`-coordinate generates the image of `Z`
in the PID `ℤ₂`.) -/
theorem top_or_bounded (Z : Submodule ℤ_[2] (Zpinf × ℤ_[2])) :
    (∀ n : Zpinf, (n, (0 : ℤ_[2])) ∈ Z) ∨
      ∃ J : ℕ, ∀ z ∈ Z, ((2 : ℤ_[2]) ^ J) • z.1 = 0 := by
  let K : Submodule ℤ_[2] Zpinf := Z.comap (LinearMap.inl ℤ_[2] Zpinf ℤ_[2])
  by_cases hK : K = ⊤
  · left
    intro n
    have : n ∈ K := hK ▸ Submodule.mem_top
    exact this
  right
  obtain ⟨J₁, hJ₁⟩ := exists_bound_of_ne_top hK
  let I : Ideal ℤ_[2] := Z.map (LinearMap.snd ℤ_[2] Zpinf ℤ_[2])
  obtain ⟨b₁, hb₁⟩ := Submodule.IsPrincipal.principal I
  have hb₁I : b₁ ∈ I := by rw [hb₁]; exact Submodule.mem_span_singleton_self b₁
  obtain ⟨z₁, hz₁Z, hz₁⟩ := Submodule.mem_map.mp hb₁I
  obtain ⟨J₂, hJ₂⟩ := exists_two_pow_smul_eq_zero z₁.1
  refine ⟨J₁ + J₂, fun z hz => ?_⟩
  have hzI : z.2 ∈ I := Submodule.mem_map.mpr ⟨z, hz, rfl⟩
  rw [hb₁] at hzI
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hzI
  have hdiff : z - c • z₁ ∈ Z := Z.sub_mem hz (Z.smul_mem c hz₁Z)
  have hKmem : (z - c • z₁).1 ∈ K := by
    change ((z - c • z₁).1, (0 : ℤ_[2])) ∈ Z
    convert hdiff using 1
    refine Prod.ext rfl ?_
    simp only [Prod.snd_sub, Prod.smul_snd]
    change (0 : ℤ_[2]) = z.2 - c • (LinearMap.snd ℤ_[2] Zpinf ℤ_[2] z₁)
    rw [hz₁, ← hc, sub_self]
  have h1 := hJ₁ _ hKmem
  have hz1 : z.1 = (z - c • z₁).1 + c • z₁.1 := by simp
  rw [hz1, smul_add, pow_add, mul_smul, smul_comm ((2 : ℤ_[2]) ^ J₁) ((2 : ℤ_[2]) ^ J₂), h1,
    smul_zero, zero_add, ← mul_smul, mul_comm, mul_smul, mul_smul, hJ₂, smul_zero, smul_zero]

/-- **Splitting a functional along two submodules** (the injectivity step of the Ikeda–Nakayama
property): if `p` vanishes on `U₁ ⊓ U₂` and `Q` is injective, then `p = Φ + (p - Φ)` with `Φ`
vanishing on `U₁` and `p - Φ` vanishing on `U₂`. -/
theorem exists_split_of_baer {R : Type*} [Ring R] {Q : Type*} [AddCommGroup Q] [Module R Q]
    (hB : Module.Baer R Q) {P : Type*} [AddCommGroup P] [Module R P] (U₁ U₂ : Submodule R P)
    (p : P →ₗ[R] Q) (h : ∀ u ∈ U₁ ⊓ U₂, p u = 0) :
    ∃ Φ : P →ₗ[R] Q, (∀ u ∈ U₁, Φ u = 0) ∧ ∀ u ∈ U₂, Φ u = p u := by
  let f₁ : P →ₗ.[R] Q := ⟨U₁, 0⟩
  let f₂ : P →ₗ.[R] Q := ⟨U₂, p ∘ₗ U₂.subtype⟩
  have H : ∀ (x : f₁.domain) (y : f₂.domain), (x : P) = y → f₁ x = f₂ y := fun x y hxy => by
    change (0 : Q) = p y
    exact (h y ⟨hxy ▸ x.property, y.property⟩).symm
  let g := f₁.sup f₂ H
  obtain ⟨Φ, hΦ⟩ := hB.extension_property (U₁ ⊔ U₂).subtype Subtype.val_injective g.toFun
  have hΦ' : ∀ z : ↥(U₁ ⊔ U₂), Φ z = g z := fun z =>
    congrArg (fun k : ↥(U₁ ⊔ U₂) →ₗ[R] Q => k z) hΦ
  refine ⟨Φ, fun u hu => ?_, fun u hu => ?_⟩
  · have := LinearPMap.sup_apply H (⟨u, hu⟩ : f₁.domain) (0 : f₂.domain)
      ⟨u, Submodule.mem_sup_left hu⟩ (by simp)
    rw [hΦ' ⟨u, Submodule.mem_sup_left hu⟩]
    change g _ = 0
    rw [this]
    change (0 : U₁ →ₗ[R] Q) _ + (p ∘ₗ U₂.subtype) 0 = 0
    simp
  · have := LinearPMap.sup_apply H (0 : f₁.domain) (⟨u, hu⟩ : f₂.domain)
      ⟨u, Submodule.mem_sup_right hu⟩ (by simp)
    rw [hΦ' ⟨u, Submodule.mem_sup_right hu⟩]
    change g _ = p u
    rw [this]
    change (0 : U₁ →ₗ[R] Q) 0 + (p ∘ₗ U₂.subtype) ⟨u, hu⟩ = p u
    simp

end Zpinf

end DartLean
