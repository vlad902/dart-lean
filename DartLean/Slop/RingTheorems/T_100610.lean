module

public import DartLean.Slop.Injectivity.FIInjective
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100610` — P-injective ∧ Ikeda–Nakayama ⟹ FI-injective (same side)

**Proof** (stated on the left, as the Lean definitions are).  Let `R` be left P-injective (every
left-linear `Ra → R` is right multiplication by an element) and left IN
(`r(A ∩ B) = r(A) + r(B)` for left ideals `A`, `B`), and let `α : L → R` be left-linear with
finitely generated image `Rc₁ + ⋯ + Rcₙ`.

1. *Gluing.*  If `α = ·z₁` on `A ⊆ L` and `α = ·z₂` on `B`, then `z₁ - z₂ ∈ r(A ∩ B) = r(A) + r(B)`;
   writing `z₁ - z₂ = y₁ + y₂` with `yᵢ ∈ r(·)`, `α = ·(z₁ - y₁)` on `A + B`.
2. Pick `xᵢ ∈ L` with `α xᵢ = cᵢ`; then `L = ker α + Rx₁ + ⋯ + Rxₙ`.  `α = ·0` on `ker α` and
   `α = ·zᵢ` on `Rxᵢ` (P-injectivity); glue `n` times.

This is the gluing argument of Hajarnavis–Norton (*On dual rings and their modules*, J. Algebra
93 (1985), Prop. 5.2, stated for dual rings) and of the Ikeda–Nakayama lemma (Nicholson–Yousif,
*Quasi-Frobenius Rings*, Lemma 1.37, which concludes only F-injectivity — maps from finitely
generated ideals — not FI-injectivity — maps with finitely generated image).  No statement of this
exact implication is known (cf. Hajarnavis–Norton 1985, Nicholson–Yousif 2003, Camillo–
Nicholson–Yousif 2000, Sumioka–Tokashiki 2004), so the row carries no citation.  The machinery is `FIInjective.lean`'s dual-ring proof
(`FIInjective.p108_left_of_dual`) with the two dual-ring inputs replaced by `P_95` and `P_106`.
-/

namespace PInjINFI

open IdealHomExtension FIInjective

variable {R : Type u} [Ring R]

/-- Left P-injectivity, applied to a map defined on a left ideal `L` containing `a`: `α` agrees
with right multiplication by some `c` on all of `R a`. -/
theorem exists_mul_on_span (hp : P_95.left R) {L : Ideal R} (α : L →ₗ[R] R) {a : R}
    (ha : a ∈ L) : ∃ c : R, ∀ (x : R) (hx : x ∈ L), x ∈ Ideal.span {a} → α ⟨x, hx⟩ = x * c := by
  have hann : ∀ x : R, x * a = 0 → x * α ⟨a, ha⟩ = 0 := by
    intro x hxa
    have hz : x • (⟨a, ha⟩ : L) = 0 := Subtype.ext (by simpa using hxa)
    have := congrArg α hz
    rw [map_smul, map_zero] at this
    simpa using this
  obtain ⟨c, hc⟩ := (P_95_iff R).mp hp a _ hann
  refine ⟨c, fun x hx hxs => ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxs
  have hsm : α ⟨r • a, hx⟩ = r • α ⟨a, ha⟩ := by
    rw [← map_smul]; congr 1
  rw [hsm, hc]
  simp [mul_assoc]

/-- **Gluing** over a left IN ring: if `α` is right multiplication by `c₁` on `A ⊆ L` and by `c₂`
on `B`, it is right multiplication by a single element on `A ⊔ B`. -/
theorem exists_mul_on_sup (hin : P_106.left R) {L : Ideal R}
    (α : L →ₗ[R] R) {A B : Ideal R} (hA : A ≤ L) {c₁ c₂ : R}
    (h₁ : ∀ (x : R) (hx : x ∈ L), x ∈ A → α ⟨x, hx⟩ = x * c₁)
    (h₂ : ∀ (x : R) (hx : x ∈ L), x ∈ B → α ⟨x, hx⟩ = x * c₂) :
    ∃ c : R, ∀ (x : R) (hx : x ∈ L), x ∈ A ⊔ B → α ⟨x, hx⟩ = x * c := by
  have hdiff : ∀ x ∈ A ⊓ B, x * (c₁ - c₂) = 0 := by
    intro x hx
    obtain ⟨hxA, hxB⟩ := Submodule.mem_inf.mp hx
    rw [mul_sub, ← h₁ x (hA hxA) hxA, ← h₂ x (hA hxA) hxB, sub_self]
  obtain ⟨u, v, hu, hv, huv⟩ := (hin A B (c₁ - c₂)).mp hdiff
  refine ⟨c₁ - u, fun x hx hxAB => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxAB
  have hyL : y ∈ L := hA hy
  have hzL : z ∈ L := by
    have : y + z - y ∈ L := L.sub_mem hx hyL
    simpa using this
  have hsplit : (⟨y + z, hx⟩ : L) = ⟨y, hyL⟩ + ⟨z, hzL⟩ := rfl
  rw [hsplit, map_add, h₁ y hyL hy, h₂ z hzL hz, add_mul]
  have hc₂ : c₁ - u = c₂ + v := by rw [sub_eq_iff_eq_add, add_assoc, add_comm v, ← huv]; abel
  have e1 : y * (c₁ - u) = y * c₁ := by rw [mul_sub, hu y hy, sub_zero]
  have e2 : z * (c₁ - u) = z * c₂ := by rw [hc₂, mul_add, hv z hz, add_zero]
  rw [e1, e2]

/-- Peel one generator of the image off at a time and glue. -/
theorem exists_ideal_mul (hp : P_95.left R) (hin : P_106.left R) {L : Ideal R}
    (α : L →ₗ[R] R) :
    ∀ s : Finset R, ↑s ⊆ (LinearMap.range α : Set R) →
      ∃ (A : Ideal R) (c : R), A ≤ L ∧ kerIdeal α ≤ A ∧ ↑s ⊆ (rangeOn α A : Set R) ∧
        ∀ (x : R) (hx : x ∈ L), x ∈ A → α ⟨x, hx⟩ = x * c := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨kerIdeal α, 0, kerIdeal_le α, le_rfl, by simp, fun x hx hxk => ?_⟩
    obtain ⟨hx', h0⟩ := mem_kerIdeal.mp hxk
    rw [mul_zero]
    convert h0
  | insert t s hts ih =>
    intro hsub
    have hts' : ↑s ⊆ (LinearMap.range α : Set R) :=
      fun x hx => hsub (by simp [hx])
    obtain ⟨A, c₁, hAL, hkA, hsA, hc₁⟩ := ih hts'
    obtain ⟨a, ha⟩ : ∃ a : L, α a = t := hsub (by simp)
    obtain ⟨c₂, hc₂⟩ := exists_mul_on_span hp α a.property
    obtain ⟨c, hc⟩ := exists_mul_on_sup hin α hAL hc₁ hc₂
    refine ⟨A ⊔ Ideal.span {(a : R)}, c, sup_le hAL ?_, hkA.trans le_sup_left, ?_, hc⟩
    · rw [Ideal.span_le]
      simp
    · intro x hx
      rcases Finset.mem_insert.mp (by simpa using hx) with rfl | hxs
      · have : (⟨(a : R), a.property⟩ : L) = a := rfl
        rw [← ha, ← this]
        exact mem_rangeOn a.property (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
      · exact rangeOn_mono α le_sup_left (hsA hxs)

/-- **Left P-injective ∧ left IN ⟹ left FI-injective.** -/
theorem P_108_left_of_P_95_of_P_106 (hp : P_95.left R) (hin : P_106.left R) : P_108.left R := by
  classical
  intro L α hfg
  rw [extends_iff_exists_mul]
  obtain ⟨s, hs⟩ := hfg
  have hsub : ↑s ⊆ (LinearMap.range α : Set R) := by
    rw [← hs]; exact Submodule.subset_span
  obtain ⟨A, c, hAL, hkA, hsA, hc⟩ := exists_ideal_mul hp hin α s hsub
  have hrange : LinearMap.range α ≤ rangeOn α A := by
    rw [← hs]; exact Submodule.span_le.mpr hsA
  refine ⟨c, fun x hx => hc x hx ?_⟩
  obtain ⟨y, hyA, hy⟩ := hrange (LinearMap.mem_range_self α ⟨x, hx⟩)
  have hdiff : x - (y : R) ∈ kerIdeal α := by
    refine mem_kerIdeal.mpr ⟨L.sub_mem hx y.property, ?_⟩
    have : (⟨x - (y : R), L.sub_mem hx y.property⟩ : L) = ⟨x, hx⟩ - y := rfl
    rw [this, map_sub, hy, sub_self]
  have : x = (x - (y : R)) + (y : R) := by abel
  rw [this]
  exact A.add_mem (hkA hdiff) hyA

end PInjINFI

variable {R : Type u} [Ring R]

/-- **T_100610, mirror** (side codes `2 ∧ 2 ⟹ 2`): *left P-injective ∧ left Ikeda–Nakayama ⟹ left
FI-injective*. -/
theorem T_100610_left : P_95.left R ∧ P_106.left R → P_108.left R :=
  fun ⟨hp, hin⟩ => PInjINFI.P_108_left_of_P_95_of_P_106 hp hin

/-- **T_100610** (matching `T_100610/LOG.yaml`, side codes `3 ∧ 3 ⟹ 3`). -/
@[dart_ring_theorem]
theorem T_100610 : P_95.right R ∧ P_106.right R → P_108.right R :=
  fun ⟨hp, hin⟩ => PInjINFI.P_108_left_of_P_95_of_P_106 (R := Rᵐᵒᵖ) hp hin

end DartLean
