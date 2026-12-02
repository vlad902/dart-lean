module

public import DartLean.Slop.FPF.PageSemiperfectFPF
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.Slop.Radicals.JacobsonIdempotent

@[expose] public section

universe u

namespace DartLean

/-! # `T_101488` — semiperfect ∧ left FPF ∧ left Kasch ⟹ finite right uniform dimension

No published source is known.  Related: Faith–Page, *FPF Ring Theory: Faithful Modules
and Generators of Mod-R* (LMS Lecture Note Series 88, Cambridge Univ. Press, 1984) and
T. G. Faticoni, *Semi-perfect FPF rings and applications* (J. Algebra 107 (1987) 297–315).
Faith–Page 2.1A (used below) only gives the *same-side* statement (each `R εᵢ` uniform, i.e.
finite **left** uniform dimension).

**Proof** (left-handed hypotheses, conclusion about right ideals).  Write `1 = ∑ εᵢ` with the
`εᵢ` orthogonal local idempotents (`PageFPF.exists_decomposition`), and `ℓ(v) = {a | a v = 0}`.

1. *Graph comparison* (`comparable`; semiperfect + left FPF).  If `x = x εᵢ`, `t = t εⱼ` and
   `ℓ(x) ⊆ ℓ(t)`, then `t ∈ x R` or `x ∈ t R`.  The left module
   `Q = R² ⧸ (R(1 - εᵢ, 0) + R(0, 1 - εⱼ) + R(x, t))` (`≅ (R εᵢ ⊕ R εⱼ) ⧸ R(x, t)`) times `R f`
   (`f` the sum of the `ε_k` with `R ε_k ≇ R εⱼ`) is f.g. faithful (`ℓ(x) ⊆ ℓ(t)` makes `R εⱼ`
   embed in `Q`), so `R εⱼ` splits off it, and not off `R f`; so `R εⱼ` splits off `Q`.  The
   retraction `Q → R εⱼ` is right multiplication by `α ∈ εᵢ R εⱼ` and `β ∈ εⱼ R εⱼ` with
   `x α + t β = 0`, and `εⱼ = p α + q β` (`p ∈ εⱼ R εᵢ`, `q ∈ εⱼ R εⱼ`).  By locality one summand
   is a unit of `εⱼ R εⱼ`, and then `α` (resp. `β`) has a right inverse `εᵢ R εⱼ → εᵢ`
   (`mul_eq_of_unit`), giving `x ∈ t R` (resp. `t ∈ x R`).
2. *Annihilator sum* (`exists_add_eq_one`; + left Kasch).  If `x = x εᵢ`, `y = y ε_k` are nonzero
   with `x R ∩ y R = 0` then `ℓ(x) + ℓ(y) = R`: otherwise a maximal left ideal `T ⊇ ℓ(x) + ℓ(y)`
   is killed by some nonzero `s` (left Kasch), and some `t = s εⱼ ≠ 0` has `ℓ(x), ℓ(y) ⊆ ℓ(t)`.
   Comparing `x, y` with `t` by step 1, every case contradicts `x R ∩ y R = 0`.
3. *Uniform right summands* (`exists_mul_eq_mul`).  If `u, v ∈ e R` (`e = ε_h`) are nonzero with
   `u R ∩ v R = 0`, pick `x = u εᵢ ≠ 0`, `y = v ε_k ≠ 0`, write `1 = a + b` with `a x = b y = 0`
   (step 2); then `e = e a e + e b e`, and neither summand is a unit of the local ring `e R e`
   (a unit would act injectively on `e R`), a contradiction.  So every `ε_h R` is uniform and
   `R_R = ⊕ ε_h R` has finite uniform dimension.

Left Kasch cannot be dropped (the opposite of the one-slot profinite tower `R_101639` is
semiperfect and left FPF with infinite right uniform dimension).
-/

namespace FPFKaschRightUniform

open MulOpposite

variable {R : Type u} [Ring R]

/-- **Corner unit trick.**  If `α ∈ e R f`, `p ∈ R e` and `p α` is a unit of the corner `f R f`
(inverse `w`), then for a local idempotent `e` the element `α (w p)` is `e`: it is a nonzero
idempotent of `e R e`. -/
theorem mul_eq_of_unit {e f α p w : R} (he : IsLocalIdempotent e) (hf : IsIdempotentElem f)
    (hf0 : f ≠ 0) (hα1 : e * α = α) (hα2 : α * f = α) (hp : p * e = p) (h1 : p * α * w = f)
    (h2 : w * (p * α) = f) : α * (w * p) = e := by
  set g := α * (w * p) with hg
  have hgg : g * g = g := by
    calc g * g = α * (w * (p * α)) * (w * p) := by simp only [hg, mul_assoc]
      _ = g := by rw [h2, hα2]
  have heg : e * g = g := by rw [hg, ← mul_assoc, hα1]
  have hge : g * e = g := by rw [hg, mul_assoc, mul_assoc, hp]
  have hg0 : g ≠ 0 := by
    intro h0
    apply hf0
    calc f = (p * α * w) * (p * α * w) := by rw [h1, hf.eq]
      _ = p * g * α * w := by simp only [hg, mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul, zero_mul]
  rcases he.mem_jacobson_or_isUnit g heg hge with hJ | ⟨b, -, -, hgb, -⟩
  · exact absurd (eq_zero_of_isIdempotentElem_of_mem_jacobson hgg hJ) hg0
  · calc g = g * e := hge.symm
      _ = g * (g * b) := by rw [hgb]
      _ = g * b := by rw [← mul_assoc, hgg]
      _ = e := hgb

variable {n : ℕ} {ε : Fin n → R}

/-- **Graph comparison** (semiperfect, left FPF): for `x = x εᵢ`, `t = t εⱼ` with
`ℓ(x) ⊆ ℓ(t)`, one of `t ∈ x R`, `x ∈ t R` holds. -/
theorem comparable (hFPF : P_79.{u}.left R) (hc : CompleteOrthogonalIdempotents ε)
    (hloc : ∀ i, IsLocalIdempotent (ε i)) {i j : Fin n} {x t : R} (hx : x * ε i = x)
    (ht : t * ε j = t) (hℓ : ∀ a : R, a * x = 0 → a * t = 0) :
    (∃ r, t = x * r) ∨ (∃ r, x = t * r) := by
  classical
  set ei := ε i with hei_def
  set ej := ε j with hej_def
  have hei : IsIdempotentElem ei := (hloc i).isIdempotentElem
  have hej : IsIdempotentElem ej := (hloc j).isIdempotentElem
  -- the summand `R f` of the projectives not isomorphic to `R εⱼ`
  set S : Finset (Fin n) := Finset.univ.filter
    (fun k => IsEmpty (↥(Ideal.span ({ε k} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ej} : Set R)))) with hS
  set f : R := ∑ k ∈ S, ε k with hfdef
  have hf : IsIdempotentElem f := hc.toOrthogonalIdempotents.isIdempotentElem_sum
  have hfε : ∀ k ∈ S, f * ε k = ε k := fun k hk => by
    simp [hfdef, Finset.sum_mul, hc.toOrthogonalIdempotents.mul_eq, hk]
  have hεf : ∀ k ∈ S, ε k * f = ε k := fun k hk => hc.toOrthogonalIdempotents.mul_sum_of_mem hk
  -- the graph quotient
  set N : Submodule R (R × R) :=
    Submodule.span R {((1 : R) - ei, (0 : R)), ((0 : R), (1 : R) - ej), (x, t)} with hN
  have hN1 : ((1 : R) - ei, (0 : R)) ∈ N := Submodule.subset_span (by simp)
  have hN2 : ((0 : R), (1 : R) - ej) ∈ N := Submodule.subset_span (by simp)
  have hN3 : (x, t) ∈ N := Submodule.subset_span (by simp)
  set Q := (R × R) ⧸ N
  set M := Q × ↥(Ideal.span ({f} : Set R))
  have hmk : ∀ a b : R, (Submodule.Quotient.mk (a, b) : Q) =
      a • (Submodule.Quotient.mk ((1 : R), (0 : R)) : Q) +
        b • (Submodule.Quotient.mk ((0 : R), (1 : R)) : Q) := by
    intro a b
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    congr 1
    ext <;> simp
  -- `r R εⱼ = 0` for an annihilator `r` of `Q`
  have hsecond : ∀ r a : R, a * ej = a →
      (Submodule.Quotient.mk ((0 : R), r * a) : Q) = 0 → r * a = 0 := by
    intro r a ha h0
    rw [Submodule.Quotient.mk_eq_zero, hN, Submodule.mem_span_insert] at h0
    obtain ⟨c₁, z, hz, hzeq⟩ := h0
    obtain ⟨c₂, c₃, hc⟩ := Submodule.mem_span_pair.mp hz
    have e1 := congrArg Prod.fst hzeq
    have e2 := congrArg Prod.snd hzeq
    rw [← hc] at e1 e2
    simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero, zero_add] at e1 e2
    -- `0 = c₁ (1 - εᵢ) + c₃ x`; multiply by `εᵢ` on the right
    have hc3x : c₃ * x = 0 := by
      have := congrArg (· * ei) e1
      simp only [zero_mul, add_mul, mul_assoc, sub_mul, one_mul, hei.eq, sub_self, mul_zero,
        hx, zero_add] at this
      exact this.symm
    have hc3t : c₃ * t = 0 := hℓ _ hc3x
    rw [hc3t, add_zero] at e2
    calc r * a = r * (a * ej) := by rw [ha]
      _ = r * a * ej := (mul_assoc _ _ _).symm
      _ = c₂ * (1 - ej) * ej := by rw [e2]
      _ = 0 := by rw [mul_assoc, sub_mul, one_mul, hej.eq, sub_self, mul_zero]
  have hF : FaithfulSMul R M := by
    refine ⟨fun {r₁ r₂} hr => ?_⟩
    rw [← sub_eq_zero]
    set r := r₁ - r₂
    have hz : ∀ m : M, r • m = 0 := fun m => by rw [sub_smul, hr m, sub_self]
    have hre : ∀ a : R, a * ej = a → r * a = 0 := fun a ha => by
      refine hsecond r a ha ?_
      have := congrArg Prod.fst (hz (Submodule.Quotient.mk ((0 : R), a), 0))
      change r • (Submodule.Quotient.mk ((0 : R), a) : Q) = 0 at this
      rwa [← Submodule.Quotient.mk_smul, Prod.smul_mk, smul_zero, smul_eq_mul] at this
    have hrf : r * f = 0 := by
      have := congrArg (fun m : M => (m.2 : R)) (hz (0, ⟨f, Ideal.mem_span_singleton_self _⟩))
      exact this
    have hrk : ∀ k, r * ε k = 0 := by
      intro k
      by_cases hk : k ∈ S
      · rw [← hfε k hk, ← mul_assoc, hrf, zero_mul]
      · have hne : Nonempty
            (↥(Ideal.span ({ε k} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ej} : Set R))) := by
          by_contra hcon
          exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_nonempty_iff.mp hcon⟩)
        obtain ⟨φ⟩ := hne
        set a : R := (φ ⟨ε k, Ideal.mem_span_singleton_self _⟩ : R) with hadef
        have hae : a * ej = a := (TauCeti.mem_span_singleton_iff_mul_eq_self hej).mp (φ _).property
        have hab : ε k = a * (φ.symm ⟨ej, Ideal.mem_span_singleton_self _⟩ : R) := by
          have h0 : φ ⟨ε k, Ideal.mem_span_singleton_self _⟩ =
              a • ⟨ej, Ideal.mem_span_singleton_self _⟩ :=
            Subtype.ext (by change a = a * ej; exact hae.symm)
          have := congrArg Subtype.val (φ.symm_apply_apply ⟨ε k, Ideal.mem_span_singleton_self _⟩)
          rw [h0, map_smul] at this
          exact this.symm
        rw [hab, ← mul_assoc, hre a hae, zero_mul]
    calc r = r * ∑ k, ε k := by rw [hc.complete, mul_one]
      _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun k _ => hrk k
  have : Module.Finite R Q := Module.Finite.quotient R N
  obtain ⟨θ, ρ, hρθ⟩ := FaithPage.exists_split_of_trace (hloc j)
    (FaithPage.exists_trace_eq_one (hFPF M inferInstance hF))
  rcases FaithPage.exists_split_prod (hloc j) θ ρ hρθ with ⟨θ', ρ', h'⟩ | ⟨θ', ρ', h'⟩
  swap
  · exfalso
    obtain ⟨k, θ₃, ρ₃, h₃⟩ := FaithPage.exists_split_of_sum_idem (hloc j) hf
      (u := fun k : S => ε k) (fun k => hc.toOrthogonalIdempotents.idem k)
      (fun k => hεf k k.property) (by rw [Finset.sum_coe_sort S ε]) θ' ρ' h'
    obtain ⟨ψ⟩ := FaithPage.nonempty_linearEquiv_of_split (hloc j) (hloc k) θ₃ ρ₃ h₃
    exact (Finset.mem_filter.mp k.property).2.false ψ.symm
  -- `R εⱼ` splits off `Q`
  set α : R := (ρ' (Submodule.Quotient.mk ((1 : R), (0 : R))) : R) with hαdef
  set β : R := (ρ' (Submodule.Quotient.mk ((0 : R), (1 : R))) : R) with hβdef
  have hρ' : ∀ a b : R, (ρ' (Submodule.Quotient.mk (a, b)) : R) = a * α + b * β := by
    intro a b
    rw [hmk, map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_smul, smul_eq_mul, smul_eq_mul]
  have hα2 : α * ej = α := (TauCeti.mem_span_singleton_iff_mul_eq_self hej).mp (ρ' _).property
  have hβ2 : β * ej = β := (TauCeti.mem_span_singleton_iff_mul_eq_self hej).mp (ρ' _).property
  have hzero : ∀ a b : R, (a, b) ∈ N → a * α + b * β = 0 := by
    intro a b hab
    rw [← hρ', (Submodule.Quotient.mk_eq_zero N).mpr hab, map_zero, ZeroMemClass.coe_zero]
  have hα1 : ei * α = α := by
    have := hzero _ _ hN1
    rw [zero_mul, add_zero, sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  have hβ1 : ej * β = β := by
    have := hzero _ _ hN2
    rw [zero_mul, zero_add, sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  have hxt : x * α + t * β = 0 := hzero _ _ hN3
  obtain ⟨⟨p, q⟩, hpq⟩ := Submodule.Quotient.mk_surjective N (θ' ⟨ej, Ideal.mem_span_singleton_self _⟩)
  have hsum : ej = p * α + q * β := by
    have := congrArg Subtype.val (h' ⟨ej, Ideal.mem_span_singleton_self _⟩)
    rw [← hpq, hρ'] at this
    exact this.symm
  set p' := ej * p * ei with hp'
  set q' := ej * q * ej with hq'
  have hsum' : ej = p' * α + q' * β := by
    calc ej = ej * ej := hej.eq.symm
      _ = ej * (p * α + q * β) := by rw [← hsum]
      _ = p' * α + q' * β := by
        rw [hp', hq', mul_add, mul_assoc (ej * p) ei α, hα1, mul_assoc (ej * q) ej β, hβ1]
        simp only [mul_assoc]
  have hp'e : p' * ei = p' := by rw [hp', mul_assoc, hei.eq]
  have hq'e : q' * ej = q' := by rw [hq', mul_assoc, hej.eq]
  have hcorner : ∀ z : R, ej * z * ej = z → ej * z = z ∧ z * ej = z := fun z hz =>
    ⟨by rw [← hz, ← mul_assoc, ← mul_assoc, hej.eq], by rw [← hz, mul_assoc, hej.eq]⟩
  have hejz : ∀ z, ej * (ej * z) = ej * z := fun z => by rw [← mul_assoc, hej.eq]
  have hpα := hcorner (p' * α) (by simp only [hp', mul_assoc, hα2, hejz])
  have hqβ := hcorner (q' * β) (by simp only [hq', mul_assoc, hβ2, hejz])
  rcases (hloc j).mem_jacobson_or_isUnit (p' * α) hpα.1 hpα.2 with hJ₁ | ⟨w, -, hw, h1, h2⟩
  · rcases (hloc j).mem_jacobson_or_isUnit (q' * β) hqβ.1 hqβ.2 with hJ₂ | ⟨w, -, hw, h1, h2⟩
    · exact absurd (show ej ∈ Ring.jacobson R by rw [hsum']; exact Ideal.add_mem _ hJ₁ hJ₂)
        (hloc j).not_mem_jacobson
    · -- `β` has a right inverse in the corner: `t ∈ x R`
      have hinv := mul_eq_of_unit (hloc j) hej (hloc j).ne_zero hβ1 hβ2 hq'e h1 h2
      refine Or.inl ⟨-(α * (w * q')), ?_⟩
      calc t = t * ej := ht.symm
        _ = t * β * (w * q') := by rw [mul_assoc, hinv]
        _ = x * -(α * (w * q')) := by
          rw [eq_neg_of_add_eq_zero_right hxt, neg_mul, mul_neg, mul_assoc]
  · -- `α` has a right inverse `εᵢ`: `x ∈ t R`
    have hinv := mul_eq_of_unit (hloc i) hej (hloc j).ne_zero hα1 hα2 hp'e h1 h2
    refine Or.inr ⟨-(β * (w * p')), ?_⟩
    calc x = x * ei := hx.symm
      _ = x * α * (w * p') := by rw [mul_assoc, hinv]
      _ = t * -(β * (w * p')) := by
        rw [eq_neg_of_add_eq_zero_left hxt, neg_mul, mul_neg, mul_assoc]

/-- **Annihilator sum** (semiperfect, left FPF, left Kasch): nonzero `x = x εᵢ`, `y = y ε_k` with
`x R ∩ y R = 0` have `ℓ(x) + ℓ(y) = R`. -/
theorem exists_add_eq_one (hFPF : P_79.{u}.left R) (hK : P_81.{u}.left R)
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ i, IsLocalIdempotent (ε i)) {i k : Fin n}
    {x y : R} (hx : x * ε i = x) (hy : y * ε k = y) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxy : ∀ r s : R, x * r = y * s → x * r = 0) :
    ∃ a b : R, a + b = 1 ∧ a * x = 0 ∧ b * y = 0 := by
  by_contra hne
  set lx : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R x)
  set ly : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R y)
  have hmx : ∀ a, a ∈ lx ↔ a * x = 0 := fun a => by
    simp [lx, LinearMap.toSpanSingleton_apply]
  have hmy : ∀ a, a ∈ ly ↔ a * y = 0 := fun a => by
    simp [ly, LinearMap.toSpanSingleton_apply]
  have hL : lx ⊔ ly ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ lx ⊔ ly := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    exact hne ⟨a, b, hab, (hmx a).mp ha, (hmy b).mp hb⟩
  obtain ⟨T, hT, hLT⟩ := Ideal.exists_le_maximal _ hL
  obtain ⟨s, hs0, hs⟩ := KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch hK hT
  have : ∃ j, s * ε j ≠ 0 := by
    by_contra h
    push Not at h
    apply hs0
    calc s = s * ∑ j, ε j := by rw [hc.complete, mul_one]
      _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ => h j
  obtain ⟨j, ht0⟩ := this
  set t := s * ε j
  have ht : t * ε j = t := by rw [mul_assoc, (hc.idem j).eq]
  have hℓx : ∀ a : R, a * x = 0 → a * t = 0 := fun a ha => by
    rw [← mul_assoc, hs a (hLT (Submodule.mem_sup_left ((hmx a).mpr ha))), zero_mul]
  have hℓy : ∀ a : R, a * y = 0 → a * t = 0 := fun a ha => by
    rw [← mul_assoc, hs a (hLT (Submodule.mem_sup_right ((hmy a).mpr ha))), zero_mul]
  rcases comparable hFPF hc hloc hx ht hℓx with ⟨r₁, hr₁⟩ | ⟨r₁, hr₁⟩ <;>
    rcases comparable hFPF hc hloc hy ht hℓy with ⟨r₂, hr₂⟩ | ⟨r₂, hr₂⟩
  · exact ht0 (hr₁ ▸ hxy r₁ r₂ (hr₁ ▸ hr₂))
  · apply hy0
    have h := hxy (r₁ * r₂) 1 (by rw [mul_one, hr₂, hr₁, mul_assoc])
    rw [← mul_assoc, ← hr₁, ← hr₂] at h
    exact h
  · apply hx0
    have h := hxy 1 (r₂ * r₁) (by rw [mul_one, hr₁, hr₂, mul_assoc])
    rwa [mul_one] at h
  · -- `ℓ(x) = ℓ(t) = ℓ(y)`: compare `x` and `y` directly
    have hℓ : ∀ a : R, a * x = 0 → a * y = 0 := fun a ha => by
      rw [hr₂, ← mul_assoc, hℓx a ha, zero_mul]
    rcases comparable hFPF hc hloc hx hy hℓ with ⟨r, hr⟩ | ⟨r, hr⟩
    · apply hy0
      have h := hxy r 1 (by rw [mul_one, hr])
      rwa [← hr] at h
    · apply hx0
      have h := hxy 1 r (by rw [mul_one, hr])
      rwa [mul_one] at h

/-- **Uniform right summands**: for `u, v ∈ ε_h R` nonzero, `u R ∩ v R ≠ 0`. -/
theorem exists_mul_eq_mul (hFPF : P_79.{u}.left R) (hK : P_81.{u}.left R)
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ i, IsLocalIdempotent (ε i)) (h : Fin n)
    {u v : R} (hu : ε h * u = u) (hv : ε h * v = v) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    ∃ r s : R, u * r = v * s ∧ u * r ≠ 0 := by
  have hnz : ∀ w : R, w ≠ 0 → ∃ i, w * ε i ≠ 0 := by
    intro w hw
    by_contra hcon
    push Not at hcon
    apply hw
    calc w = w * ∑ j, ε j := by rw [hc.complete, mul_one]
      _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ => hcon j
  obtain ⟨i, hi⟩ := hnz u hu0
  obtain ⟨k, hk⟩ := hnz v hv0
  by_contra hcon
  push Not at hcon
  set e := ε h with he_def
  have hxy : ∀ r s : R, u * ε i * r = v * ε k * s → u * ε i * r = 0 := fun r s hrs => by
    rw [mul_assoc, mul_assoc] at hrs
    rw [mul_assoc]
    exact hcon _ _ hrs
  obtain ⟨a, b, hab, ha, hb⟩ := exists_add_eq_one hFPF hK hc hloc
    (by rw [mul_assoc, (hc.idem i).eq]) (by rw [mul_assoc, (hc.idem k).eq]) hi hk hxy
  have hee := (hloc h).isIdempotentElem
  have hsum : e = e * a * e + e * b * e := by
    rw [← add_mul, ← mul_add, hab, mul_one, hee.eq]
  -- a corner element killing a nonzero `w ∈ e R` is not a unit
  have hJ : ∀ c w : R, e * w = w → w ≠ 0 → c * w = 0 → e * c * e ∈ Ring.jacobson R := by
    intro c w hw hw0 hcw
    rcases (hloc h).mem_jacobson_or_isUnit (e * c * e)
      (by rw [← mul_assoc, ← mul_assoc, hee.eq]) (by rw [mul_assoc, hee.eq])
      with hJ | ⟨z, -, -, -, hz⟩
    · exact hJ
    · exfalso
      apply hw0
      calc w = e * w := hw.symm
        _ = z * (e * c * e) * w := by rw [hz]
        _ = z * e * (c * (e * w)) := by simp only [mul_assoc]
        _ = 0 := by rw [hw, hcw, mul_zero]
  have hx : e * (u * ε i) = u * ε i := by rw [← mul_assoc, hu]
  have hy : e * (v * ε k) = v * ε k := by rw [← mul_assoc, hv]
  exact (hloc h).not_mem_jacobson (show e ∈ Ring.jacobson R by
    rw [hsum]; exact Ideal.add_mem _ (hJ a _ hx hi ha) (hJ b _ hy hk hb))

/-- **Core**: a semiperfect, left FPF, left Kasch ring has finite right uniform dimension. -/
theorem P_85_right (h25 : P_25 R) (hFPF : P_79.{u}.left R) (hK : P_81.{u}.left R) :
    P_85.right R := by
  obtain ⟨n, ε, hc, hloc, -⟩ := PageFPF.exists_decomposition h25 hFPF
  set l : List Rᵐᵒᵖ := List.ofFn (fun h => op (ε h)) with hl
  have hidem : ∀ a ∈ l, IsIdempotentElem a := by
    intro a ha
    obtain ⟨h, rfl⟩ := List.mem_ofFn.mp ha
    exact congrArg op (hc.idem h)
  have hu : ∀ a ∈ l, IsUniformSubmodule (Ideal.span {a} : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) := by
    intro a ha
    obtain ⟨h, rfl⟩ := List.mem_ofFn.mp ha
    have hei : IsIdempotentElem (op (ε h)) := congrArg op (hc.idem h)
    have hmem : ∀ z : Rᵐᵒᵖ, z ∈ (Ideal.span {op (ε h)} : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) →
        ε h * z.unop = z.unop := fun z hz => by
      have := congrArg unop ((TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp hz)
      rwa [unop_mul, unop_op] at this
    refine ⟨fun h0 => (hloc h).ne_zero (op_injective (Ideal.span_singleton_eq_bot.mp h0)),
      fun K L hKs hLs hK0 hL0 hKL => ?_⟩
    obtain ⟨k, hkK, hk0⟩ := Submodule.ne_bot_iff _ |>.mp hK0
    obtain ⟨m, hmL, hm0⟩ := Submodule.ne_bot_iff _ |>.mp hL0
    obtain ⟨r, s, hrs, hr0⟩ := exists_mul_eq_mul hFPF hK hc hloc h (hmem k (hKs hkK))
      (hmem m (hLs hmL)) (by simpa using hk0) (by simpa using hm0)
    have h1 : op r * k ∈ K := K.smul_mem (op r) hkK
    have h2 : op r * k = op s * m := by
      apply unop_injective
      simpa using hrs
    have h3 : op r * k ∈ L := h2 ▸ L.smul_mem (op s) hmL
    have : op r * k ∈ K ⊓ L := Submodule.mem_inf.mpr ⟨h1, h3⟩
    rw [hKL, Submodule.mem_bot] at this
    exact hr0 (by simpa using congrArg unop this)
  have hpair : l.Pairwise (fun a b => a * b = 0 ∧ b * a = 0) := by
    rw [hl, List.pairwise_ofFn]
    intro i j hij
    refine ⟨?_, ?_⟩
    · rw [← op_mul, hc.ortho (Fin.ne_of_lt hij).symm, op_zero]
    · rw [← op_mul, hc.ortho (Fin.ne_of_lt hij), op_zero]
  have hone : (1 : Rᵐᵒᵖ) ∈ OrthogonalFinite.spanSup l := by
    have h1 : l.sum = 1 := by
      rw [hl, List.sum_ofFn, ← Finset.op_sum, hc.complete, op_one]
    exact h1 ▸ OrthogonalFinite.sum_mem_spanSup l
  have htop : OrthogonalFinite.spanSup l = ⊤ := by
    rw [eq_top_iff]
    intro x _
    simpa using (OrthogonalFinite.spanSup l).smul_mem x hone
  exact hasFiniteUniformDimension_of_isUniformSum
    (htop ▸ InjectivityRules.isUniformSum_spanSup_of_uniform hidem hu hpair) isEssential_top

end FPFKaschRightUniform

variable {R : Type u} [Ring R]

/-- **T_101488** (`0:25 ∧ 2:79 ∧ 2:81 ⟹ 3:85`): *a semiperfect, left FPF, left Kasch ring has
finite right uniform dimension*. -/
@[dart_ring_theorem]
theorem T_101488 : P_25 R ∧ P_79.{u}.left R ∧ P_81.{u}.left R → P_85.right R :=
  fun ⟨h25, h79, h81⟩ => FPFKaschRightUniform.P_85_right h25 h79 h81

/-- **T_101488, mirror** (`0:25 ∧ 3:79 ∧ 3:81 ⟹ 2:85`): *a semiperfect, right FPF, right Kasch
ring has finite left uniform dimension*. -/
theorem T_101488_right : P_25 R ∧ P_79.{u}.right R ∧ P_81.{u}.right R → P_85.left R :=
  fun ⟨h25, h79, h81⟩ => P_85.well_defined (RingEquiv.opOp R).symm
    (FPFKaschRightUniform.P_85_right (R := Rᵐᵒᵖ) (P_25.symmetric h25) h79 h81)

end DartLean
