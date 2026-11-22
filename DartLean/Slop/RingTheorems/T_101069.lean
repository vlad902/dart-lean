module

public import DartLean.Slop.Annihilators.Singular
public import DartLean.RingProperties.P_32.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.FPF.FPFNoetherianOre


@[expose] public section

universe u

namespace DartLean

/-! # `T_101069` — semicommutative ∧ right FPF ∧ right co-Hopfian ⟹ right self-injective

**Citation.** None: this project's own proof.

Ingredients: G. F. Birkenmeier, *A generalization of FPF rings*, Comm. Algebra 17
(1989) 855–884, Lemma 1.1; C. Faith, S. Page, *FPF Ring Theory*, LMS LN 88 (1984), Note 1.3D; the
commutative template is Faith–Pillay 2.16–2.21 (`CommFPFQuotientInjective`).

**Proof** (left-handed engine `SemicommFPFCoHopf.injective`: `B` semicommutative, left FPF, and
`l(x) = 0 ⟹ x` a unit; then applied to `Rᵐᵒᵖ`).  Write `Z` for the left singular ideal and
`core I = {z | B z B ⊆ I}` for the largest two-sided ideal inside a left ideal `I`.

1. *Strongly left bounded* (`exists_mul_mem_core`).  If `core X = 0` then `B ⧸ X` is cyclic and
   faithful, so `1 = ∑ xₖ yₖ` with `X yₖ = 0`; semicommutativity gives `X xₖ yₖ = 0`, so `X = 0`.
   Hence `core I` is essential in `I`.
2. *Lemma V* (`exists_unit_decomp`).  For `a ∈ B` let `I = l(a)` and `K` a complement.  The FPF
   test on `B ⧸ I ⊕ B ⧸ K` gives `1 = u + v` with `core I · u = 0`, `core K · v = 0`.  Then
   `x = a + v` has `l(x) = 0`, so it is a unit, and `a v`, `v² - v`, `v r - r v` kill
   `core I ⊕ core K` (essential), hence lie in `Z`.
3. *Baer* (`injective`).  Let `f : I → B`, `K` a complement of `I`.  The pushout
   `(B × B) ⧸ {(f i, -(i + k))}` is faithful and 2-generated: `1 = ∑ (rⱼ dⱼ + sⱼ wⱼ)` with
   `f(i) dⱼ = i wⱼ`, `K wⱼ = 0`.  If `dⱼ c ∈ Z` for all `j` then `wⱼ c ∈ Z`, so `c ∈ Z` (G2).
   Inductively (Lemma V on each `dⱼ`) find `P` in the right ideal `D = {d | ∃ w, f(i) d = i w,
   K w = 0}` and `c` with `P + c - 1 ∈ Z` and all `dⱼ c ∈ Z`.  Then `c ∈ Z`, `1 - P ∈ Z`, so
   `l(P) = 0`, `P` is a unit, and `f` is right multiplication by `w P⁻¹`.

Semicommutativity is used only in step 1, and FPF only for 2-generated modules.
-/

namespace SemicommFPFCoHopf

variable {B : Type u} [Ring B]

/-- The largest two-sided ideal inside a left ideal `I`: `{z | B z B ⊆ I}`. -/
def core (I : Ideal B) : TwoSidedIdeal B :=
  TwoSidedIdeal.mk' {z | ∀ r s : B, r * z * s ∈ I}
    (fun r s => by simp)
    (fun ha hb r s => by simpa [mul_add, add_mul] using I.add_mem (ha r s) (hb r s))
    (fun ha r s => by simpa [mul_neg, neg_mul] using I.neg_mem (ha r s))
    (fun {x y} hy r s => by simpa [mul_assoc] using hy (r * x) s)
    (fun {x y} hx r s => by simpa [mul_assoc] using hx r (y * s))

theorem mem_core {I : Ideal B} {z : B} : z ∈ core I ↔ ∀ r s : B, r * z * s ∈ I := by
  rw [core, TwoSidedIdeal.mem_mk']; rfl

theorem mem_of_mem_core {I : Ideal B} {z : B} (h : z ∈ core I) : z ∈ I := by
  simpa using mem_core.1 h 1 1

theorem add_ne_zero_of_disjoint {I K : Ideal B} (hd : Disjoint I K) {i k : B} (hi : i ∈ I)
    (hk : k ∈ K) (h : i ≠ 0 ∨ k ≠ 0) : i + k ≠ 0 := by
  intro h0
  have hi0 : i = 0 := Submodule.disjoint_def.mp hd i hi
    (by rw [eq_neg_of_add_eq_zero_left h0]; exact K.neg_mem hk)
  rw [hi0, zero_add] at h0
  rcases h with h | h <;> contradiction

section Semicomm

variable (hsc : ∀ a b : B, a * b = 0 → ∀ x, a * x * b = 0) (hfpf : P_79.{u}.left B)
include hsc hfpf

/-- **Step 1** (Faith–Page 1.3D, Birkenmeier 1.1, left-handed): in a semicommutative left FPF
ring a left ideal with zero core is zero. -/
theorem eq_zero_of_core (X : Ideal B) (hX : ∀ z, (∀ r s, r * z * s ∈ X) → z = 0) :
    ∀ l ∈ X, l = 0 := by
  obtain ⟨n, s₁, z₁, s₂, z₂, h₁, h₂, hsum⟩ := FPFRegular.exists_sum_eq_one_of_faithful hfpf X ⊤
    (fun r hr _ => hX r fun a b => by simpa [mul_assoc] using X.mul_mem_left a (hr b))
  intro l hl
  have hz₂ : ∀ i, z₂ i = 0 := fun i => by simpa using h₂ i 1 Submodule.mem_top
  calc l = l * ∑ i, (s₁ i * z₁ i + s₂ i * z₂ i) := by rw [hsum, mul_one]
    _ = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hz₂, mul_zero, add_zero, ← mul_assoc]
      exact hsc _ _ (h₁ i l hl) _

/-- **Step 1**: the core of a left ideal is essential in it. -/
theorem exists_mul_mem_core (I : Ideal B) {x : B} (hx : x ∈ I) (hx0 : x ≠ 0) :
    ∃ r : B, r * x ≠ 0 ∧ r * x ∈ core I := by
  by_contra hcon
  push Not at hcon
  have hle : Ideal.span {x} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  refine hx0 (eq_zero_of_core hsc hfpf (Ideal.span {x}) (fun z hz => ?_) x
    (Ideal.mem_span_singleton_self x))
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (by simpa using hz 1 1)
  by_contra hne
  exact hcon a hne (mem_core.2 fun r s => hle (hz r s))

/-- Elements of an essential `I ⊕ K` can be pushed into `core I ⊕ core K`. -/
theorem exists_core_decomp {I K : Ideal B} (hd : Disjoint I K) (he : IsEssential (I ⊔ K))
    {y : B} (hy : y ≠ 0) :
    ∃ t : B, t * y ≠ 0 ∧ ∃ i ∈ core I, ∃ k ∈ core K, t * y = i + k := by
  obtain ⟨t₁, ht₁, hmem⟩ := DartLean.FPFNoeth.exists_mul_mem_of_isEssential he hy
  obtain ⟨i, hi, k, hk, hik⟩ := Submodule.mem_sup.mp hmem
  have hne : i + k ≠ 0 := hik ▸ ht₁
  -- push the `I`-part into `core I`
  obtain ⟨r₁, hr₁, hne₁⟩ : ∃ r₁ : B, r₁ * i ∈ core I ∧ r₁ * i + r₁ * k ≠ 0 := by
    by_cases hi0 : i = 0
    · exact ⟨1, by rw [hi0, mul_zero]; exact (core I).zero_mem, by simpa using hne⟩
    · obtain ⟨r₁, h0, hc⟩ := exists_mul_mem_core hsc hfpf I hi hi0
      exact ⟨r₁, hc, add_ne_zero_of_disjoint hd (I.mul_mem_left _ hi) (K.mul_mem_left _ hk)
        (Or.inl h0)⟩
  -- push the `K`-part into `core K`
  obtain ⟨r₂, hr₂, hne₂⟩ : ∃ r₂ : B, r₂ * (r₁ * k) ∈ core K ∧
      r₂ * (r₁ * i) + r₂ * (r₁ * k) ≠ 0 := by
    by_cases hk0 : r₁ * k = 0
    · exact ⟨1, by rw [hk0, mul_zero]; exact (core K).zero_mem, by simpa using hne₁⟩
    · obtain ⟨r₂, h0, hc⟩ := exists_mul_mem_core hsc hfpf K (K.mul_mem_left _ hk) hk0
      exact ⟨r₂, hc, add_ne_zero_of_disjoint hd
        (I.mul_mem_left _ (I.mul_mem_left _ hi)) (K.mul_mem_left _ (K.mul_mem_left _ hk))
        (Or.inr h0)⟩
  refine ⟨r₂ * r₁ * t₁, ?_, r₂ * (r₁ * i), (core I).mul_mem_left _ _ hr₁, r₂ * (r₁ * k), hr₂, ?_⟩
  · rwa [mul_assoc, mul_assoc, ← hik, mul_add, mul_add]
  · rw [mul_assoc, mul_assoc, ← hik, mul_add, mul_add]

/-- Anything killing `core I` and `core K` (for an essential `I ⊕ K`) is left singular. -/
theorem mem_singularIdeal_of_core {I K : Ideal B} (hd : Disjoint I K) (he : IsEssential (I ⊔ K))
    {w : B} (h₁ : ∀ i ∈ core I, i * w = 0) (h₂ : ∀ k ∈ core K, k * w = 0) :
    w ∈ singularIdeal B :=
  mem_singularIdeal.mpr (isEssential_of_forall_exists_mul fun y hy => by
    obtain ⟨t, ht, i, hi, k, hk, he'⟩ := exists_core_decomp hsc hfpf hd he hy
    exact ⟨t, ht, by rw [mem_leftAnnihilator_singleton, he', add_mul, h₁ i hi, h₂ k hk,
      add_zero]⟩)

/-- Left-handed: in a semicommutative left FPF left co-Hopfian ring, every `a` has
a `v` with `a + v` a unit, `v` a central idempotent modulo `Z`, and `a v ∈ Z`. -/
theorem exists_unit_decomp (hch : ∀ x : B, (∀ y, y * x = 0 → y = 0) → IsUnit x) (a : B) :
    ∃ v : B, IsUnit (a + v) ∧ a * v ∈ singularIdeal B ∧ v * v - v ∈ singularIdeal B ∧
      ∀ r, v * r - r * v ∈ singularIdeal B := by
  set I := leftAnnihilator ({a} : Set B)
  obtain ⟨K, hd, he⟩ : ∃ K : Ideal B, Disjoint I K ∧ IsEssential (I ⊔ K) :=
    exists_disjoint_sup_essential I
  obtain ⟨n, s₁, z₁, s₂, z₂, h₁, h₂, hsum⟩ := FPFRegular.exists_sum_eq_one_of_faithful hfpf I K
    (fun r hr hr' => Submodule.disjoint_def.mp hd r (by simpa using hr 1) (by simpa using hr' 1))
  set v := ∑ i, s₂ i * z₂ i
  have hsplit : ∀ h : B, h * ∑ i, s₁ i * z₁ i + h * v = h := fun h => by
    rw [← mul_add, ← Finset.sum_add_distrib, hsum, mul_one]
  have hIv : ∀ h ∈ core I, h * v = h := fun h hh => by
    have h0 : h * ∑ i, s₁ i * z₁ i = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← mul_assoc]
      exact h₁ i _ (by simpa using mem_core.1 hh 1 (s₁ i))
    simpa [h0] using hsplit h
  have hKv : ∀ k ∈ core K, k * v = 0 := fun k hk => by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← mul_assoc]
    exact h₂ i _ (by simpa using mem_core.1 hk 1 (s₂ i))
  have hIa : ∀ h ∈ core I, h * a = 0 := fun h hh =>
    mem_leftAnnihilator_singleton.mp (mem_of_mem_core hh)
  have hKa : ∀ k ∈ core K, k * a ∈ core K := fun k hk => (core K).mul_mem_right _ _ hk
  have hZ : ∀ {w : B}, (∀ i ∈ core I, i * w = 0) → (∀ k ∈ core K, k * w = 0) →
      w ∈ singularIdeal B := fun h₁ h₂ => mem_singularIdeal_of_core hsc hfpf hd he h₁ h₂
  refine ⟨v, hch _ fun y hy => ?_, hZ (fun h hh => ?_) (fun k hk => ?_),
    hZ (fun h hh => ?_) (fun k hk => ?_), fun r => hZ (fun h hh => ?_) (fun k hk => ?_)⟩
  · by_contra hy0
    obtain ⟨t, ht, i, hi, k, hk, he'⟩ := exists_core_decomp hsc hfpf hd he hy0
    have h0 : (i + k) * (a + v) = 0 := by rw [← he', mul_assoc, hy, mul_zero]
    rw [add_mul, mul_add, mul_add, hIa i hi, hIv i hi, hKv k hk, zero_add, add_zero] at h0
    -- `i + k a = 0` with `i ∈ I`, `k a ∈ K`
    have hi0 : i = 0 := Submodule.disjoint_def.mp hd i (mem_of_mem_core hi)
      (by rw [eq_neg_of_add_eq_zero_left h0]; exact K.neg_mem (mem_of_mem_core (hKa k hk)))
    rw [hi0, zero_add] at h0
    have hk0 : k = 0 := Submodule.disjoint_def.mp hd k
      (mem_leftAnnihilator_singleton.mpr h0) (mem_of_mem_core hk)
    exact ht (by rw [he', hi0, hk0, add_zero])
  · rw [← mul_assoc, hIa h hh, zero_mul]
  · rw [← mul_assoc, hKv _ (hKa k hk)]
  · rw [mul_sub, ← mul_assoc, hIv h hh, hIv h hh, sub_self]
  · rw [mul_sub, ← mul_assoc, hKv k hk, zero_mul, sub_zero]
  · rw [mul_sub, ← mul_assoc, ← mul_assoc, hIv h hh, hIv _ ((core I).mul_mem_right _ _ hh),
      sub_self]
  · rw [mul_sub, ← mul_assoc, ← mul_assoc, hKv k hk, hKv _ ((core K).mul_mem_right _ _ hk),
      zero_mul, sub_zero]

end Semicomm

/-- **The pushout FPF test.**  For a left ideal `I`, a left ideal `K` disjoint from it and
`f : I → B`, the module `(B × B) ⧸ {(f i, -(i + k))}` is faithful and 2-generated, so a left FPF
ring writes `1 = ∑ (rⱼ dⱼ + sⱼ wⱼ)` with `f(i) dⱼ = i wⱼ` and `K wⱼ = 0`. -/
theorem exists_pushout_sum (hfpf : P_79.{u}.left B) (I K : Ideal B) (hd : Disjoint I K)
    (f : I →ₗ[B] B) :
    ∃ (n : ℕ) (r s d w : Fin n → B), (∀ j (i : I), f i * d j = (i : B) * w j) ∧
      (∀ j, ∀ k ∈ K, k * w j = 0) ∧ ∑ j, (r j * d j + s j * w j) = 1 := by
  classical
  let U : Submodule B (B × B) :=
    { carrier := {p | ∃ i : I, ∃ k ∈ K, p = (f i, -((i : B) + k))}
      add_mem' := by
        rintro _ _ ⟨i, k, hk, rfl⟩ ⟨i', k', hk', rfl⟩
        exact ⟨i + i', k + k', K.add_mem hk hk', by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, neg_add]
          abel⟩
      zero_mem' := ⟨0, 0, K.zero_mem, by ext <;> simp⟩
      smul_mem' := by
        rintro c _ ⟨i, k, hk, rfl⟩
        exact ⟨c • i, c * k, K.mul_mem_left c hk, by ext <;> simp [mul_add]⟩ }
  have hmemU : ∀ (i : I), ∀ k ∈ K, ((f i, -((i : B) + k)) : B × B) ∈ U :=
    fun i k hk => ⟨i, k, hk, rfl⟩
  let W := (B × B) ⧸ U
  have hfa : FaithfulSMul B W := by
    refine ⟨fun {r₁ r₂} h => ?_⟩
    have h1 := h (Submodule.Quotient.mk (1, 0))
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
      ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨i, k, hk, hik⟩ := h1
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_sub_mk, sub_zero,
      Prod.mk.injEq] at hik
    have hsum0 : (i : B) + k = 0 := neg_eq_zero.mp hik.2.symm
    have hi0 : (i : B) = 0 := Submodule.disjoint_def.mp hd i i.property
      (by rw [eq_neg_of_add_eq_zero_left hsum0]; exact K.neg_mem hk)
    have : i = 0 := Subtype.ext hi0
    rw [← sub_eq_zero, hik.1, this, map_zero]
  have : Module.Finite B W := Module.Finite.of_surjective U.mkQ U.mkQ_surjective
  obtain ⟨n, F, hF⟩ := hfpf W inferInstance hfa
  obtain ⟨v, hv⟩ := hF 1
  let h : Fin n → (B × B) →ₗ[B] B := fun j => F ∘ₗ LinearMap.single B (fun _ => W) j ∘ₗ U.mkQ
  have hU : ∀ j, ∀ p ∈ U, h j p = 0 := fun j p hp => by
    change F (Pi.single j (Submodule.Quotient.mk p)) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr hp, Pi.single_zero, map_zero]
  have hval : ∀ j (p : B × B), h j p = p.1 * h j (1, 0) + p.2 * h j (0, 1) := by
    intro j p
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1; ext <;> simp
  choose p hp using fun j => Submodule.Quotient.mk_surjective U (v j)
  have hFv : F v = ∑ j, h j (p j) := by
    rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = F (Pi.single j (Submodule.Quotient.mk (p j)))
    rw [hp]
  refine ⟨n, fun j => (p j).1, fun j => (p j).2, fun j => h j (1, 0), fun j => h j (0, 1),
    fun j i => ?_, fun j k hk => ?_, ?_⟩
  · have := hU j _ (hmemU i 0 K.zero_mem)
    rw [hval, add_zero, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at this
    exact this
  · have := hU j _ (hmemU 0 k hk)
    rw [hval, map_zero, zero_mul, zero_add, ZeroMemClass.coe_zero, zero_add, neg_mul,
      neg_eq_zero] at this
    exact this
  · exact (Finset.sum_congr rfl fun j _ => (hval j (p j)).symm).trans (hFv.symm.trans hv)

/-- **Engine** (left-handed T_101069): a semicommutative left FPF ring in which every element with
zero left annihilator is a unit is left self-injective. -/
theorem injective (hsc : ∀ a b : B, a * b = 0 → ∀ x, a * x * b = 0) (hfpf : P_79.{u}.left B)
    (hch : ∀ x : B, (∀ y, y * x = 0 → y = 0) → IsUnit x) : Module.Injective B B := by
  refine Module.Baer.injective fun I f => ?_
  obtain ⟨K, hd, he⟩ : ∃ K : Ideal B, Disjoint I K ∧ IsEssential (I ⊔ K) :=
    exists_disjoint_sup_essential I
  obtain ⟨n, r, s, d, w, hcomp, hK, hsum⟩ := exists_pushout_sum hfpf I K hd f
  set Z := singularIdeal B
  -- **G2**: if every `dⱼ c` is singular then so is `c`.
  have G2 : ∀ c, (∀ j, d j * c ∈ Z) → c ∈ Z := by
    intro c hc
    have hw : ∀ j, w j * c ∈ Z := by
      intro j
      refine mem_singularIdeal.mpr (isEssential_of_forall_exists_mul fun y hy => ?_)
      obtain ⟨t₁, ht₁, hmem⟩ := DartLean.FPFNoeth.exists_mul_mem_of_isEssential he hy
      obtain ⟨i, hi, k, hk, hik⟩ := Submodule.mem_sup.mp hmem
      have key : ∀ (i₀ : I) (k₀ : B), k₀ ∈ K → f i₀ * (d j * c) = 0 →
          ((i₀ : B) + k₀) * (w j * c) = 0 := by
        intro i₀ k₀ hk₀ h0
        rw [add_mul, ← mul_assoc, ← hcomp, mul_assoc, h0, ← mul_assoc, hK j k₀ hk₀, zero_mul,
          add_zero]
      by_cases h0 : f ⟨i, hi⟩ * (d j * c) = 0
      · exact ⟨t₁, ht₁, by rw [mem_leftAnnihilator_singleton, ← hik]; exact key ⟨i, hi⟩ k hk h0⟩
      · have hf0 : f ⟨i, hi⟩ ≠ 0 := fun h => h0 (by rw [h, zero_mul])
        obtain ⟨t₂, ht₂, ht₂m⟩ := DartLean.FPFNoeth.exists_mul_mem_of_isEssential (mem_singularIdeal.mp (hc j)) hf0
        have hti : t₂ * i ≠ 0 := fun h => ht₂ (by
          have h' : t₂ • (⟨i, hi⟩ : I) = 0 := Subtype.ext (by simpa using h)
          have := congrArg f h'
          rwa [map_smul, map_zero, smul_eq_mul] at this)
        refine ⟨t₂ * t₁, ?_, ?_⟩
        · rw [mul_assoc, ← hik, mul_add]
          exact add_ne_zero_of_disjoint hd (I.mul_mem_left t₂ hi) (K.mul_mem_left t₂ hk)
            (Or.inl hti)
        · rw [mem_leftAnnihilator_singleton, mul_assoc t₂ t₁ y, ← hik, mul_add]
          have := key (t₂ • ⟨i, hi⟩) (t₂ * k) (K.mul_mem_left _ hk)
            (by rw [map_smul, smul_eq_mul]
                exact mem_leftAnnihilator_singleton.mp ht₂m)
          simpa using this
    have hc' : c = ∑ j, (r j * (d j * c) + s j * (w j * c)) := by
      calc c = (∑ j, (r j * d j + s j * w j)) * c := by rw [hsum, one_mul]
        _ = _ := by rw [Finset.sum_mul]; simp only [add_mul, mul_assoc]
    rw [hc']
    exact sum_mem fun j _ => Z.add_mem (Z.mul_mem_left _ _ (hc j)) (Z.mul_mem_left _ _ (hw j))
  -- the right ideal `D` of admissible denominators
  let Dp : B → Prop := fun P => ∃ W : B, (∀ i : I, f i * P = (i : B) * W) ∧ ∀ k ∈ K, k * W = 0
  have step : ∀ S : Finset (Fin n), ∃ P c : B, Dp P ∧ P + c - 1 ∈ Z ∧ ∀ j ∈ S, d j * c ∈ Z := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, 1, ⟨0, by simp, by simp⟩, by simp, by simp⟩
    | insert m S _ ih =>
      obtain ⟨P, c, ⟨W, hW₁, hW₂⟩, hPc, hS⟩ := ih
      obtain ⟨v, ⟨x, hxe⟩, hav, hvv, hvc⟩ := exists_unit_decomp hsc hfpf hch (d m)
      set y : B := ↑x⁻¹
      have hyx : y * ↑x = 1 := Units.inv_mul x
      have hp : d m * y - 1 + v ∈ Z := by
        have hq : (d m * y - 1 + v) * ↑x = (v * d m - d m * v) + d m * v + (v * v - v) := by
          calc (d m * y - 1 + v) * ↑x = d m * (y * ↑x) - ↑x + v * ↑x := by noncomm_ring
            _ = _ := by rw [hyx, hxe]; noncomm_ring
        have hmem : (d m * y - 1 + v) * ↑x ∈ Z := by
          rw [hq]; exact Z.add_mem (Z.add_mem (hvc (d m)) hav) hvv
        have := Z.mul_mem_right _ y hmem
        rwa [mul_assoc, Units.mul_inv, mul_one] at this
      refine ⟨P + d m * y * c, c * v, ⟨W + w m * y * c, fun i => ?_, fun k hk => ?_⟩, ?_,
        fun j hj => ?_⟩
      · have := hcomp m i
        rw [mul_add, mul_add, hW₁]
        simp only [← mul_assoc, this]
      · rw [mul_add, hW₂ k hk, zero_add, ← mul_assoc, ← mul_assoc, hK m k hk, zero_mul, zero_mul]
      · have : P + d m * y * c + c * v - 1 =
            (P + c - 1) + (d m * y - 1 + v) * c - (v * c - c * v) := by noncomm_ring
        rw [this]
        exact Z.sub_mem (Z.add_mem hPc (Z.mul_mem_right _ _ hp)) (hvc c)
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · have : d j * (c * v) = d j * v * c - d j * (v * c - c * v) := by noncomm_ring
          rw [this]
          exact Z.sub_mem (Z.mul_mem_right _ _ hav) (Z.mul_mem_left _ _ (hvc c))
        · rw [← mul_assoc]
          exact Z.mul_mem_right _ _ (hS j hj)
  obtain ⟨P, c, ⟨W, hW₁, -⟩, hPc, hS⟩ := step Finset.univ
  have hcZ := G2 c fun j => hS j (Finset.mem_univ j)
  have hP1 : 1 - P ∈ Z := by
    have : 1 - P = c - (P + c - 1) := by abel
    rw [this]; exact Z.sub_mem hcZ hPc
  have hPu : IsUnit P := hch P fun y hy => by
    by_contra hy0
    obtain ⟨t, ht, htm⟩ := DartLean.FPFNoeth.exists_mul_mem_of_isEssential (mem_singularIdeal.mp hP1) hy0
    refine ht ?_
    have := mem_leftAnnihilator_singleton.mp htm
    rwa [mul_sub, mul_one, mul_assoc, hy, mul_zero, sub_zero] at this
  obtain ⟨P', rfl⟩ := hPu
  refine ⟨LinearMap.mulRight B (W * ↑P'⁻¹), fun x hx => ?_⟩
  have := hW₁ ⟨x, hx⟩
  rw [LinearMap.mulRight_apply, ← mul_assoc]
  change x * W * _ = _ at *
  rw [← this, mul_assoc, Units.mul_inv, mul_one]

end SemicommFPFCoHopf

variable {R : Type u} [Ring R]

/-- **T_101069** (`0:32 ∧ 3:79 ∧ 3:83 ⟹ 3:80`): a semicommutative right FPF right co-Hopfian ring is
right self-injective. -/
@[dart_ring_theorem]
theorem T_101069 : P_32 R ∧ P_79.{u}.right R ∧ P_83.right R → P_80.right R :=
  fun ⟨h32, h79, h83⟩ => SemicommFPFCoHopf.injective (B := Rᵐᵒᵖ)
    ((SymmetricRingProperty.symmetric_iff' R P_32).1 h32) h79 h83

/-- **T_101069, mirror** (`0:32 ∧ 2:79 ∧ 2:83 ⟹ 2:80`). -/
theorem T_101069_left : P_32 R ∧ P_79.{u}.left R ∧ P_83.left R → P_80.left R :=
  fun ⟨h32, h79, h83⟩ => SemicommFPFCoHopf.injective h32 h79 h83

end DartLean
