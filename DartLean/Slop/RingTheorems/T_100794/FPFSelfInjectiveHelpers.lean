module

public import DartLean.Slop.FPF.FPFSocleDefectHelpers
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.FPF.FPFNoetherianOre

@[expose] public section

universe u

namespace DartLean

/-! # Left self-injective left FPF rings are Dedekind finite

Left-handed throughout ("FPF" is `P_79.left`, "self-injective" is `Module.Injective R R`).  Fix
`x y` with `x * y = 1` and the defect idempotent `e = 1 - y x`; write `Z(t)` for "the left
annihilator of `t` is an essential left ideal" (left singular elements).

* `FPFSelfInj.false_of_rank` — **counting**: in a ring `T` with a "singular" two-sided ideal `P`
  (`1 ∉ P`) outside which every element is right invertible, `A B ≡ 1 (mod P)` is impossible for
  an `(n+1) × n` matrix `A` and an `n × (n+1)` matrix `B` (pass to the division ring `T ⧸ P`).
* `FPFSelfInj.eq_zero_of_spread` — **key lemma** (spreading criterion): in a left FPF ring,
  an idempotent `g` for which some essential left ideal `E'` misses a right multiple `z c` of
  every nonzero `z ∈ R g` is zero.
* `FPFSelfInj.mul_eq_one_comm` — **main theorem**: a left self-injective left FPF ring is
  Dedekind finite.  If `R e` contains a uniform left ideal: counting in the local corner of its
  hull (`no_uniform`).  Otherwise: spreading (`mul_eq_one_comm_of_no_uniform`, via
  `eq_zero_of_spread` with `E' = ⨁_{i ≥ 1} R eᵢ ⊕ (complement)`).
-/

namespace FPFSelfInj

open FPFDefect

/-! ### Counting over a ring that is local modulo a singular ideal -/

section Rank

variable {T : Type*} [Ring T]

/-- **Counting.**  Let `P` be a two-sided ideal of `T` (given as a predicate) with `1 ∉ P`, such
that every element outside `P` has a right inverse.  Then there are no matrices `A : (n+1) × n`
and `B : n × (n+1)` with `A B ≡ 1 (mod P)`. -/
theorem false_of_rank (P : T → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hL : ∀ a b, P b → P (a * b)) (hR : ∀ a b, P a → P (a * b)) (h1 : ¬ P 1)
    (hloc : ∀ t, P t ∨ ∃ s, t * s = 1) {n : ℕ} (A : Fin (n + 1) → Fin n → T)
    (B : Fin n → Fin (n + 1) → T)
    (hAB : ∀ j j', P (∑ i, A j i * B i j' - if j = j' then 1 else 0)) : False := by
  classical
  let I : TwoSidedIdeal T := TwoSidedIdeal.mk' {t | P t} h0 (fun ha hb => hadd _ _ ha hb)
    (fun {x} hx => by simpa using hL (-1) x hx) (fun {x y} hy => hL x y hy)
    (fun {x y} hx => hR x y hx)
  have hmem : ∀ t, t ∈ I ↔ P t := fun t => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ t
  let Q := I.ringCon.Quotient
  let mk : T →+* Q := I.ringCon.mk'
  have hmk : ∀ a b : T, mk a = mk b ↔ P (a - b) := by
    intro a b
    rw [← hmem, TwoSidedIdeal.mem_iff]
    constructor
    · intro h
      have : I.ringCon a b := (RingCon.eq I.ringCon).mp h
      have h2 := I.ringCon.sub this (I.ringCon.refl b)
      simpa using h2
    · intro h
      apply (RingCon.eq I.ringCon).mpr
      have h2 := I.ringCon.add h (I.ringCon.refl b)
      simpa using h2
  have hsurj : Function.Surjective mk := RingCon.mk'_surjective _
  have hnt : Nontrivial Q := ⟨⟨1, 0, fun h => h1 (by
    have := (hmk 1 0).mp (by simpa using h); simpa using this)⟩⟩
  have hunit : ∀ q : Q, IsUnit q ∨ q = 0 := by
    intro q
    obtain ⟨t, rfl⟩ := hsurj q
    rcases hloc t with ht | ⟨s, hs⟩
    · right; rw [← map_zero mk, hmk]; simpa using ht
    · left
      have hs0 : ¬ P s := fun hP => h1 (by rw [← hs]; exact hL t s hP)
      rcases hloc s with hP | ⟨s', hs'⟩
      · exact absurd hP hs0
      · have hts : mk t * mk s = 1 := by rw [← map_mul, hs, map_one]
        have hss : mk s * mk s' = 1 := by rw [← map_mul, hs', map_one]
        have : mk t = mk s' := by
          calc mk t = mk t * (mk s * mk s') := by rw [hss, mul_one]
            _ = mk s' := by rw [← mul_assoc, hts, one_mul]
        refine isUnit_iff_exists.mpr ⟨mk s, hts, ?_⟩
        rw [this, hss]
  let _ : DivisionRing Q := DivisionRing.ofIsUnitOrEqZero hunit
  let A' : Matrix (Fin (n + 1)) (Fin n) Q := Matrix.of fun j i => mk (A j i)
  let B' : Matrix (Fin n) (Fin (n + 1)) Q := Matrix.of fun i j => mk (B i j)
  have hA'B' : A' * B' = 1 := by
    ext j j'
    have := (hmk (∑ i, A j i * B i j') (if j = j' then 1 else 0)).mpr (hAB j j')
    rw [map_sum] at this
    simp only [map_mul] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [A', B', Matrix.of_apply, this]
    split_ifs <;> simp
  have hinj : Function.Injective (Matrix.vecMulLinear A') := by
    intro v w hvw
    have h : Matrix.vecMul (Matrix.vecMul v A') B' = Matrix.vecMul (Matrix.vecMul w A') B' := by
      change Matrix.vecMul (Matrix.vecMulLinear A' v) B' = Matrix.vecMul (Matrix.vecMulLinear A' w) B'
      rw [hvw]
    simpa [Matrix.vecMul_vecMul, hA'B'] using h
  have := le_of_fin_injective Q _ hinj
  omega

end Rank

/-! ### Singular elements, extensions of maps, and the spreading criterion -/

section Basic

variable {R : Type u} [Ring R]

/-- A nonzero idempotent is not left singular. -/
theorem eq_zero_of_isEssential_lann {g : R} (hg : IsIdempotentElem g)
    (h : IsEssential (lann g)) : g = 0 := by
  by_contra h0
  refine h (Submodule.span R {g}) (by simpa using h0) (eq_bot_iff.mpr fun r hr => ?_)
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hr2
  have := mem_lann.mp hr1
  rw [smul_eq_mul, mul_assoc, hg.eq] at this
  simp [smul_eq_mul, this]

/-- Elementwise essentiality along an idempotent `g`: a left ideal containing `R (1 - g)` and
meeting every nonzero cyclic submodule of `R g` is essential. -/
theorem isEssential_of_idem {g : R} (hg : IsIdempotentElem g) {L : Ideal R}
    (h1 : ∀ t, t * g = 0 → t ∈ L)
    (h2 : ∀ w, w * g = w → w ≠ 0 → ∃ r, r * w ≠ 0 ∧ r * w ∈ L) : IsEssential L := by
  refine isEssential_of_forall_exists_mul fun x hx => ?_
  by_cases hxg : x * g = 0
  · exact ⟨1, by simpa using hx, by simpa using h1 x hxg⟩
  · obtain ⟨r, hr0, hrL⟩ := h2 (x * g) (by rw [mul_assoc, hg.eq]) hxg
    refine ⟨r, fun h => hr0 (by rw [← mul_assoc, h, zero_mul]), ?_⟩
    have : r * x = r * (x * g) + r * x * (1 - g) := by noncomm_ring
    rw [this]
    refine L.add_mem hrL (h1 _ ?_)
    rw [mul_assoc, sub_mul, one_mul, hg.eq, sub_self, mul_zero]

variable (hinj : Module.Injective R R)
include hinj

/-- Over a left self-injective ring every map from a left ideal to `R` is a right
multiplication. -/
theorem exists_mul_extend (L : Ideal R) (φ : L →ₗ[R] R) :
    ∃ c : R, ∀ w : L, φ w = (w : R) * c := by
  obtain ⟨φ', hφ'⟩ := Module.Baer.of_injective hinj L φ
  refine ⟨φ' 1, fun w => ?_⟩
  rw [← hφ' w w.property, ← smul_eq_mul, ← φ'.map_smul, smul_eq_mul, mul_one]

/-- An injective right multiplication on a left ideal `E` has a left inverse right
multiplication. -/
theorem exists_mul_inverse (E : Ideal R) (t : R) (h : ∀ w ∈ E, w * t = 0 → w = 0) :
    ∃ s : R, ∀ w ∈ E, w * t * s = w := by
  let f : E →ₗ[R] R := LinearMap.toSpanSingleton R R t ∘ₗ E.subtype
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun w hw => Subtype.ext ?_
    exact h w w.property (by simpa [f] using hw)
  let ψ : LinearMap.range f →ₗ[R] R :=
    E.subtype ∘ₗ (LinearEquiv.ofInjective f hf).symm.toLinearMap
  obtain ⟨s, hs⟩ := exists_mul_extend hinj _ ψ
  refine ⟨s, fun w hw => ?_⟩
  have := hs (LinearEquiv.ofInjective f hf ⟨w, hw⟩)
  simp only [ψ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, Submodule.subtype_apply, LinearEquiv.ofInjective_apply] at this
  rw [show w * t = f ⟨w, hw⟩ by simp [f]]
  exact this.symm

/-- **Spreading maps.**  Right multiplications by `a k` on an independent family of left ideals
`Z k` are realised by one right multiplication. -/
theorem exists_mul_of_iSupIndep (Z : ℕ → Ideal R) (hZ : iSupIndep Z) (a : ℕ → R) :
    ∃ c : R, ∀ k, ∀ w ∈ Z k, w * c = w * a k := by
  classical
  let G := DFinsupp.lsum ℕ (M := fun k => Z k) fun k => (Z k).subtype
  have hG : Function.Injective G := hZ.dfinsupp_lsum_injective
  let F := DFinsupp.lsum ℕ (M := fun k => Z k) fun k =>
    LinearMap.toSpanSingleton R R (a k) ∘ₗ (Z k).subtype
  let ψ : LinearMap.range G →ₗ[R] R := F ∘ₗ (LinearEquiv.ofInjective G hG).symm.toLinearMap
  obtain ⟨c, hc⟩ := exists_mul_extend hinj _ ψ
  refine ⟨c, fun k w hw => ?_⟩
  have := hc (LinearEquiv.ofInjective G hG (DFinsupp.single k ⟨w, hw⟩))
  simp only [ψ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearEquiv.ofInjective_apply] at this
  simpa [F, G, DFinsupp.lsum_single] using this.symm

end Basic

section KeyLemma

variable {R : Type u} [Ring R]

/-- **The spreading criterion** (left-handed; no self-injectivity).  In a left FPF ring
let `g` be an idempotent and `E'` an essential left ideal such that every nonzero `z ∈ R g` has
a right multiple `z c ∉ E'`.  Then `g = 0`.

With `C` a complement of `l(R g R)`, the cyclic `R ⧸ E' ⊕ R ⧸ C` is faithful (a two-sided ideal
inside `E'` kills `g`), so `1 = ∑ s z₁ + s z₂` with `E' z₁ = 0`, `C z₂ = 0`; every `s z g` is left
singular, hence so is `g`. -/
theorem eq_zero_of_spread (hfpf : P_79.left R) {g : R} (hg : IsIdempotentElem g) {E' : Ideal R}
    (hE' : IsEssential E') (hsp : ∀ z, z * g = z → z ≠ 0 → ∃ c, z * c ∉ E') : g = 0 := by
  classical
  obtain ⟨C, hAC, hACess⟩ := exists_disjoint_sup_essential (annDefect g)
  obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hfpf E' C (by
      intro r h1 h2
      have hrA : r ∈ annDefect g := by
        intro t
        by_contra hne
        obtain ⟨c, hc⟩ := hsp (r * t * g) (by rw [mul_assoc, hg.eq]) hne
        exact hc (by rw [show r * t * g * c = r * (t * g * c) by noncomm_ring]; exact h1 _)
      have := hAC.le_bot ⟨hrA, by simpa using h2 1⟩
      simpa using this)
  have hsumE : ∑ i, (s₁ i * (z₁ i * g) + s₂ i * (z₂ i * g)) = g := by
    calc ∑ i, (s₁ i * (z₁ i * g) + s₂ i * (z₂ i * g))
        = (∑ i, (s₁ i * z₁ i + s₂ i * z₂ i)) * g := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [add_mul, mul_assoc]
      _ = g := by rw [hsum, one_mul]
  have hess : IsEssential (lann g) := by
    rw [← hsumE]
    refine isEssential_lann_sum _ _ fun i _ => isEssential_lann_add
      (isEssential_lann_mul (IsEssential.mono (fun r hr => ?_) hE'))
      (isEssential_lann_mul (IsEssential.mono (sup_le (fun a ha => ?_) (fun c hc => ?_)) hACess))
    · rw [mem_lann, ← mul_assoc, hz₁ i r hr, zero_mul]
    · rw [mem_lann, ← mul_assoc]; exact ha (z₂ i)
    · rw [mem_lann, ← mul_assoc, hz₂ i c hc, zero_mul]
  exact eq_zero_of_isEssential_lann hg hess

end KeyLemma

/-! ### No uniform left ideal in `R e`: spreading -/

section Spread

variable {R : Type u} [Ring R]

/-- A nonzero left ideal with no uniform left ideal inside contains an infinite independent family
of nonzero left ideals (the recursion of `exists_isUniformSubmodule`, kept inside `A`). -/
theorem exists_iSupIndep_of_no_uniform {A : Ideal R} (hA : A ≠ ⊥)
    (hcon : ∀ U : Ideal R, U ≤ A → ¬ IsUniformSubmodule U) :
    ∃ f : ℕ → Ideal R, (∀ n, f n ≠ ⊥) ∧ (∀ n, f n ≤ A) ∧ iSupIndep f := by
  classical
  have key : ∀ S : Ideal R, ∃ KL : Ideal R × Ideal R,
      S ≤ A → S ≠ ⊥ → KL.1 ≤ S ∧ KL.2 ≤ S ∧ KL.1 ≠ ⊥ ∧ KL.2 ≠ ⊥ ∧ Disjoint KL.1 KL.2 := by
    intro S
    by_cases hS : S ≤ A ∧ S ≠ ⊥
    · have h' : ¬ ∀ K L : Ideal R, K ≤ S → L ≤ S → K ≠ ⊥ → L ≠ ⊥ → K ⊓ L ≠ ⊥ :=
        fun hall => hcon S hS.1 ⟨hS.2, hall⟩
      push Not at h'
      obtain ⟨K, L, hKS, hLS, hK0, hL0, hKL⟩ := h'
      exact ⟨(K, L), fun _ _ => ⟨hKS, hLS, hK0, hL0, disjoint_iff.mpr hKL⟩⟩
    · exact ⟨(⊥, ⊥), fun h1 h2 => absurd ⟨h1, h2⟩ hS⟩
  choose KL hKL using key
  set B : ℕ → Ideal R := fun n => Nat.rec A (fun _ S => (KL S).2) n with hB
  set f : ℕ → Ideal R := fun n => (KL (B n)).1 with hfdef
  have hgood : ∀ n, B n ≤ A ∧ B n ≠ ⊥ := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hA⟩
    | succ n ih =>
        obtain ⟨-, h2, -, h4, -⟩ := hKL (B n) ih.1 ih.2
        exact ⟨h2.trans ih.1, h4⟩
  have hstep : ∀ n, f n ≤ B n ∧ B (n + 1) ≤ B n ∧ f n ≠ ⊥ ∧ Disjoint (f n) (B (n + 1)) := by
    intro n
    obtain ⟨h1, h2, h3, -, h5⟩ := hKL (B n) (hgood n).1 (hgood n).2
    exact ⟨h1, h2, h3, h5⟩
  have hinv : ∀ n, Disjoint (B n) ((Finset.range n).sup f) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.range_add_one, Finset.sup_insert, disjoint_iff, ← le_bot_iff]
        have hmod : (f n ⊔ (Finset.range n).sup f) ⊓ B n = f n := by
          rw [sup_inf_assoc_of_le _ (hstep n).1, disjoint_iff.mp ih.symm, sup_bot_eq]
        have h1 : B (n + 1) ⊓ (f n ⊔ (Finset.range n).sup f) ≤ f n := by
          calc B (n + 1) ⊓ (f n ⊔ (Finset.range n).sup f)
                ≤ B n ⊓ (f n ⊔ (Finset.range n).sup f) := inf_le_inf_right _ (hstep n).2.1
            _ = (f n ⊔ (Finset.range n).sup f) ⊓ B n := inf_comm ..
            _ = f n := hmod
        calc B (n + 1) ⊓ (f n ⊔ (Finset.range n).sup f) ≤ f n ⊓ B (n + 1) :=
              le_inf h1 inf_le_left
          _ = ⊥ := disjoint_iff.mp (hstep n).2.2.2
  exact ⟨f, fun n => (hstep n).2.2.1, fun n => (hstep n).1.trans (hgood n).1,
    iSupIndep_nat_of_disjoint_sup_range f fun n => (hinv n).mono_left (hstep n).1⟩

variable {x y : R}

/-- In a left self-injective left
FPF ring, if `R (1 - y x)` contains no uniform left ideal then `y x = 1`.

`eᵢ = yⁱ e xⁱ` are orthogonal; take `E' = (⨆ᵢ R eᵢ₊₁) ⊕ C₁` (`C₁` a complement), an essential left
ideal.  For `0 ≠ z ∈ R e`, `R z` contains an independent family `Z₀, Z₁, …`; one right
multiplication `c` acts as `x^(k+1)` on `Z_k` (self-injectivity), and `z c ∉ E'`: a component of
`z c` in finitely many `R eᵢ₊₁` cannot reach `Z_N x^(N+1) ⊆ R e_(N+1)` for large `N`.  The spreading
criterion `eq_zero_of_spread` then gives `e = 0`. -/
theorem mul_eq_one_comm_of_no_uniform (hfpf : P_79.left R) (hinj : Module.Injective R R)
    (hxy : x * y = 1)
    (hnu : ∀ V : Ideal R, V ≤ Submodule.span R {1 - y * x} → ¬ IsUniformSubmodule V) :
    y * x = 1 := by
  classical
  set e := 1 - y * x with he_def
  have he : IsIdempotentElem e := FPFRegular.one_sub_mul_idem hxy
  let ε : ℕ → R := fun i => FPFRegular.shiftIdem x y (i + 1)
  set L : Ideal R := ⨆ i, Submodule.span R {ε i} with hL
  obtain ⟨C₁, hLC, hLCess⟩ := exists_disjoint_sup_essential L
  suffices e = 0 by rw [he_def, sub_eq_zero] at this; exact this.symm
  refine eq_zero_of_spread hfpf he hLCess fun z hz hz0 => ?_
  have hAe : Submodule.span R {z} ≤ Submodule.span R {e} := by
    rw [Submodule.span_singleton_le_iff_mem, ← hz]
    exact Submodule.smul_mem _ z (Submodule.mem_span_singleton_self e)
  obtain ⟨Z, hZ0, hZz, hZind⟩ := exists_iSupIndep_of_no_uniform (A := Submodule.span R {z})
    (by simpa using hz0) fun U hU => hnu U (hU.trans hAe)
  obtain ⟨c, hc⟩ := exists_mul_of_iSupIndep hinj Z hZind fun k => x ^ (k + 1)
  refine ⟨c, fun hmem => ?_⟩
  obtain ⟨a, ha, c₁, hc₁, hsum⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp ha
  set N := s.sup id + 1 with hN
  have hsN : ⨆ i ∈ s, Submodule.span R {ε i} ≤ lann (ε N) := by
    refine iSup₂_le fun i hi => (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
    rw [mem_lann]
    refine FPFRegular.shiftIdem_mul_shiftIdem hxy ?_
    have : i ≤ s.sup id := Finset.le_sup (f := id) hi
    omega
  obtain ⟨w, hwZ, hw0⟩ := (Submodule.ne_bot_iff _).mp (hZ0 N)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hZz N hwZ)
  rw [smul_eq_mul] at hw0 hwZ
  have hwc := hc N _ hwZ
  set u := b * z * x ^ (N + 1) with hu
  have hue : u * ε N = u := by
    simp only [hu, ε, FPFRegular.shiftIdem]
    rw [show b * z * x ^ (N + 1) * (y ^ (N + 1) * (1 - y * x) * x ^ (N + 1)) =
        b * z * (x ^ (N + 1) * y ^ (N + 1)) * (1 - y * x) * x ^ (N + 1) by noncomm_ring,
      _root_.pow_mul_pow_eq_one _ hxy, mul_one, mul_assoc b z, ← he_def, hz]
  have huL : u ∈ L := by
    rw [← hue]
    exact (le_iSup (fun i => Submodule.span R {ε i}) N)
      (Submodule.smul_mem _ u (Submodule.mem_span_singleton_self _))
  have hbaL : b * a ∈ L :=
    L.smul_mem b ha
  have hbc₁ : b * c₁ = 0 := by
    have h1 : b * c₁ = u - b * a := by
      rw [← hwc, mul_assoc, ← hsum, mul_add]; abel
    have h2 : b * c₁ ∈ L := by rw [h1]; exact L.sub_mem huL hbaL
    exact (Submodule.disjoint_def.mp hLC) _ h2 (C₁.smul_mem b hc₁)
  have hu0 : u = 0 := by
    have h1 : u = b * a := by
      rw [← hwc, mul_assoc, ← hsum, mul_add, hbc₁, add_zero]
    have h2 : b * a ∈ lann (ε N) := hsN (Submodule.smul_mem _ b hs)
    rw [← hue, h1, mem_lann.mp h2]
  apply hw0
  calc b * z = b * z * (x ^ (N + 1) * y ^ (N + 1)) := by
        rw [_root_.pow_mul_pow_eq_one _ hxy, mul_one]
    _ = u * y ^ (N + 1) := by rw [hu, mul_assoc (b * z)]
    _ = 0 := by rw [hu0, zero_mul]

end Spread

/-! ### A uniform left ideal in `R e`: counting in the local corner -/

section Uniform

variable {R : Type u} [Ring R]

/-- **The corner of a uniform summand is local modulo singular elements.**  If `R g` is uniform
(`g` idempotent, `R` left self-injective), every `t ∈ g R g` is left singular or has a right
inverse in `g R g`. -/
theorem corner_local (hinj : Module.Injective R R) {g : R} (hg : IsIdempotentElem g)
    {E : Ideal R} (hE : ∀ r, r ∈ E ↔ r * g = r) (hU : IsUniformSubmodule E) {t : R}
    (htl : g * t = t) (htr : t * g = t) :
    IsEssential (lann t) ∨ ∃ s, g * s = s ∧ s * g = s ∧ t * s = g := by
  have hgE : g ∈ E := (hE g).mpr hg.eq
  by_cases hinjt : ∀ w ∈ E, w * t = 0 → w = 0
  · right
    obtain ⟨s₀, hs₀⟩ := exists_mul_inverse hinj E t hinjt
    refine ⟨g * s₀ * g, by simp only [← mul_assoc, hg.eq], by rw [mul_assoc, hg.eq], ?_⟩
    have := hs₀ g hgE
    rw [htl] at this
    rw [← mul_assoc, ← mul_assoc, htr, this, hg.eq]
  · left
    push Not at hinjt
    obtain ⟨w, hwE, hwt, hw0⟩ := hinjt
    refine isEssential_of_idem hg (fun t' ht' => ?_) fun w' hw' hw'0 => ?_
    · rw [mem_lann, ← htl, ← mul_assoc, ht', zero_mul]
    · have hw'E : w' ∈ E := (hE w').mpr hw'
      have hspan : ∀ v ∈ E, v ≠ 0 → Submodule.span R {v} ≤ E ∧ Submodule.span R {v} ≠ ⊥ :=
        fun v hv hv0 => ⟨(Submodule.span_singleton_le_iff_mem _ _).mpr hv, by simpa using hv0⟩
      obtain ⟨h1, h2⟩ := hspan w' hw'E hw'0
      obtain ⟨h3, h4⟩ := hspan w hwE hw0
      obtain ⟨v, ⟨hv1, hv2⟩, hv0⟩ := (Submodule.ne_bot_iff _).mp (hU.2 _ _ h1 h3 h2 h4)
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv1
      obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.mp hv2
      refine ⟨r, by simpa using hv0, ?_⟩
      rw [mem_lann, ← smul_eq_mul r w', ← hr', smul_eq_mul, mul_assoc, hwt, mul_zero]

variable {x y : R}

/-- In a left
self-injective left FPF ring, `R (1 - y x)` contains no uniform left ideal.

Let `V ≤ R e` be uniform, `R g ⊇ V` an essential summand (`g` idempotent; `R g` is uniform and
`g R g` is local modulo singular elements, `corner_local`).  Right multiplication by `e` is
injective on `R g`, so `g e f = g` for some `f`, and `uⱼ = g e xʲ`, `vⱼ = yʲ e f g` satisfy
`uⱼ vⱼ' = δ g`.  With `F₀ = l(R g R)` and `C` a complement of `F₀ ⊕ R g`, the left ideal
`K = C (1 - g)` is core-free, so FPF gives `1 = ∑ sᵢ zᵢ`, `K zᵢ = 0`.  Every `(1 - g) zᵢ v`
(`v ∈ R g`) is singular, so `Aⱼᵢ = uⱼ sᵢ g`, `Bᵢⱼ = g zᵢ vⱼ` give `A B ≡ 1` in `g R g` modulo
singular elements, with `A` of size `(n+1) × n`: impossible (`false_of_rank`). -/
theorem no_uniform (hfpf : P_79.left R) (hinj : Module.Injective R R) (hxy : x * y = 1)
    {V : Ideal R} (hVe : V ≤ Submodule.span R {1 - y * x}) (hV : IsUniformSubmodule V) : False := by
  classical
  set e := 1 - y * x with he_def
  have he : IsIdempotentElem e := FPFRegular.one_sub_mul_idem hxy
  -- the hull `E = R g` of `V`
  obtain ⟨E, hVE, -, ⟨E', hEE'⟩, -⟩ := exists_isCompl_isEssentialIn_of_injective hinj V
  obtain ⟨g, hg, hEg⟩ := exists_isIdempotentElem_span_eq_of_isCompl hEE'
  have hE : ∀ r, r ∈ E ↔ r * g = r := fun r => by
    rw [hEg]
    refine ⟨fun hr => ?_, fun hr => Ideal.mem_span_singleton'.mpr ⟨r, hr⟩⟩
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hr
    rw [← hs, mul_assoc, hg.eq]
  have hU : IsUniformSubmodule E := hV.of_isEssentialIn hVE
  have hgE : g ∈ E := (hE g).mpr hg.eq
  have hg0 : g ≠ 0 := fun h => hU.1 (eq_bot_iff.mpr fun r hr => by
    rw [(Submodule.mem_bot R), ← (hE r).mp hr, h, mul_zero])
  -- right multiplication by `e` is injective on `E`
  have hVee : ∀ v ∈ V, v * e = v := fun v hv => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hVe hv)
    rw [smul_eq_mul, mul_assoc, he.eq]
  obtain ⟨f, hf⟩ := exists_mul_inverse hinj E e fun w hwE hwe => by
    by_contra hw0
    obtain ⟨r, hr0, hrV⟩ := exists_smul_mem_of_isEssentialIn hVE hwE hw0
    rw [smul_eq_mul] at hr0 hrV
    apply hr0
    rw [← hVee _ hrV, mul_assoc, hwe, mul_zero]
  -- the copies
  let u : ℕ → R := fun j => g * e * x ^ j
  let v : ℕ → R := fun j => y ^ j * e * f * g
  have hexy : ∀ j j' : ℕ, e * (x ^ j * y ^ j') * e = if j = j' then e else 0 := by
    intro j j'
    rw [FPFCuntz.pow_mul_pow_of_mul_eq_one hxy j j']
    split_ifs with h1 h2 h2
    · subst h2; simp [he.eq]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_ne h1 h2)
      rw [show j' - j = k + 1 by omega, FPFRegular.one_sub_mul_pow_succ hxy, zero_mul]
    · exact absurd (h2 ▸ le_rfl) h1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (not_le.mp h1)
      rw [show j - j' = k + 1 by omega, mul_assoc, FPFRegular.pow_succ_mul_one_sub hxy, mul_zero]
  have huv : ∀ j j', u j * v j' = if j = j' then g else 0 := by
    intro j j'
    have hgef : g * e * f * g = g := by rw [hf g hgE, hg.eq]
    calc u j * v j' = g * (e * (x ^ j * y ^ j') * e) * f * g := by simp only [u, v]; noncomm_ring
      _ = if j = j' then g else 0 := by
        rw [hexy]; split_ifs
        · simp only [mul_assoc] at hgef ⊢; exact hgef
        · simp
  have hgu : ∀ j, g * u j = u j := fun j => by simp only [u, ← mul_assoc, hg.eq]
  have hvg : ∀ j, v j * g = v j := fun j => by simp only [v, mul_assoc, hg.eq]
  -- the test left ideal `K = C (1 - g)`
  obtain ⟨C, hFC, hFCess⟩ := exists_disjoint_sup_essential (annDefect g ⊔ E)
  set K : Ideal R := C.map (LinearMap.toSpanSingleton R R (1 - g)) with hK
  have hmemK : ∀ k, k ∈ K ↔ ∃ c ∈ C, c * (1 - g) = k := fun k => by simp [hK]
  have hKg : ∀ k ∈ K, k * g = 0 := fun k hk => by
    obtain ⟨c, -, rfl⟩ := (hmemK k).mp hk
    rw [mul_assoc, sub_mul, one_mul, hg.eq, sub_self, mul_zero]
  obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hfpf K ⊤ (by
      intro r h1 _
      have hrF : r ∈ annDefect g := fun s => by
        have := hKg _ (h1 (s * g))
        rwa [mul_assoc, mul_assoc, hg.eq, ← mul_assoc] at this
      obtain ⟨c, hcC, hc⟩ := (hmemK r).mp (by simpa using h1 1)
      have hc' : c ∈ annDefect g ⊔ E := by
        have : c = r + c * g := by rw [← hc]; noncomm_ring
        rw [this]
        exact add_mem (Submodule.mem_sup_left hrF)
          (Submodule.mem_sup_right ((hE _).mpr (by rw [mul_assoc, hg.eq])))
      have hc0 : c = 0 := (Submodule.disjoint_def.mp hFC) c hc' hcC
      rw [← hc, hc0, zero_mul])
  have hz₂0 : ∀ i, z₂ i = 0 := fun i => by simpa using hz₂ i 1 trivial
  have hsum' : ∑ i, s₁ i * z₁ i = 1 := by simpa [hz₂0] using hsum
  -- the singular parts
  have hsing : ∀ i w, w * g = w → IsEssential (lann ((1 - g) * z₁ i * w)) := by
    intro i w hw
    have hg' : IsIdempotentElem (1 - g) := hg.one_sub
    refine isEssential_of_idem hg' (fun t ht => ?_) fun a ha ha0 => ?_
    · rw [mem_lann, ← mul_assoc, ← mul_assoc, ht, zero_mul, zero_mul]
    · obtain ⟨r, hr0, hrmem⟩ := DartLean.FPFNoeth.exists_mul_mem_of_isEssential hFCess ha0
      obtain ⟨p, hp, c, hc, hpc⟩ := Submodule.mem_sup.mp hrmem
      obtain ⟨f₀, hf₀, q, hq, rfl⟩ := Submodule.mem_sup.mp hp
      refine ⟨r, hr0, ?_⟩
      have hf₀g : f₀ * g = 0 := by simpa using hf₀ 1
      have hqg : q * (1 - g) = 0 := by
        rw [mul_sub, mul_one, (hE q).mp hq, sub_self]
      have hra : r * a * (1 - g) = r * a := by rw [mul_assoc, ha]
      have hkey : r * a = f₀ + c * (1 - g) := by
        rw [← hra, ← hpc, add_mul, add_mul, hqg, add_zero, mul_sub, mul_one, hf₀g, sub_zero]
      have hcz : c * (1 - g) * z₁ i = 0 := hz₁ i _ ((hmemK _).mpr ⟨c, hc, rfl⟩)
      rw [mem_lann, show r * a * ((1 - g) * z₁ i * w) = r * a * (1 - g) * z₁ i * w by
        noncomm_ring, hra, hkey, add_mul, add_mul, hcz, zero_mul, add_zero]
      have := hf₀ (z₁ i * w)
      rw [← hw, show f₀ * z₁ i * (w * g) = f₀ * (z₁ i * w) * g by noncomm_ring, this]
  -- counting in the corner
  let T := hg.Corner
  have hmemc : ∀ r : R, g * r = r → r * g = r → r ∈ Subsemigroup.corner g :=
    fun r h1 h2 => (Subsemigroup.mem_corner_iff hg).mpr ⟨h1, h2⟩
  let A : Fin (n + 1) → Fin n → T := fun j i =>
    ⟨u j * s₁ i * g, hmemc _ (by rw [← mul_assoc, ← mul_assoc, hgu]) (by rw [mul_assoc, hg.eq])⟩
  let B : Fin n → Fin (n + 1) → T := fun i j =>
    ⟨g * z₁ i * v j, hmemc _ (by simp only [← mul_assoc, hg.eq])
      (by rw [mul_assoc, hvg])⟩
  have hval : ∀ t : T, (Subtype.val t * g = Subtype.val t) ∧ (g * Subtype.val t = Subtype.val t) :=
    fun t =>
    ⟨((Subsemigroup.mem_corner_iff hg).mp t.property).2, ((Subsemigroup.mem_corner_iff hg).mp t.property).1⟩
  refine false_of_rank (fun t : T => IsEssential (lann (Subtype.val t))) ?_ ?_ ?_ ?_ ?_ ?_ A B ?_
  · change IsEssential (lann (0 : R))
    rw [show lann (0 : R) = ⊤ from eq_top_iff.mpr fun r _ => by simp [mem_lann]]
    exact isEssential_top
  · intro a b ha hb
    exact isEssential_lann_add ha hb
  · intro a b hb
    exact isEssential_lann_mul (s := Subtype.val a) hb
  · intro a b ha
    exact IsEssential.mono (fun r hr => by
      change r * (Subtype.val a * Subtype.val b) = 0
      rw [← mul_assoc, mem_lann.mp hr, zero_mul]) ha
  · exact fun h => hg0 (eq_zero_of_isEssential_lann hg h)
  · intro t
    rcases corner_local hinj hg hE hU (hval t).2 (hval t).1 with h | ⟨s, hs1, hs2, hts⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨s, hmemc s hs1 hs2⟩, Subtype.ext hts⟩
  · intro j j'
    change IsEssential (lann (Subtype.val (∑ i, A j i * B i j' - if j = j' then 1 else 0 : T)))
    have hsub : Subtype.val (∑ i, A j i * B i j' - if j = j' then 1 else 0 : T) =
        ∑ i, (u j * s₁ i * g * (g * z₁ i * v j')) - (if j = j' then g else 0) := by
      rw [show Subtype.val (∑ i, A j i * B i j' - if j = j' then 1 else 0 : T) =
          Subtype.val (∑ i, A j i * B i j' : T) - Subtype.val (if j = j' then 1 else 0 : T)
          from rfl,
        DartLean.SerialSemiprimeSI.val_sum]
      congr 1
      split_ifs <;> rfl
    have hrw : ∑ i, (u j * s₁ i * g * (g * z₁ i * v j')) - (if j = j' then g else 0) =
        ∑ i, -(u j * s₁ i) * ((1 - g) * z₁ i * v j') := by
      rw [show (if j = j' then g else 0) = u j * v j' by rw [huv]; simp [Fin.val_inj],
        show u j * v j' = u j * (∑ i, s₁ i * z₁ i) * v j' by rw [hsum', mul_one],
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show u j * s₁ i * g * (g * z₁ i * v j') = u j * s₁ i * (g * g) * z₁ i * v j' by
        noncomm_ring, hg.eq]
      noncomm_ring
    rw [hsub, hrw]
    exact isEssential_lann_sum _ _ fun i _ => isEssential_lann_mul (hsing i _ (hvg j'))

end Uniform

/-! ### Main theorem -/

section Main

variable {R : Type u} [Ring R]

/-- **A left self-injective left FPF ring is Dedekind finite** (left-handed). If `R (1 - y x)`
contains a uniform left ideal, `no_uniform`; otherwise `mul_eq_one_comm_of_no_uniform`. -/
theorem mul_eq_one_comm (hfpf : P_79.left R) (hinj : Module.Injective R R) {x y : R}
    (hxy : x * y = 1) : y * x = 1 := by
  by_cases h : ∃ V : Ideal R, V ≤ Submodule.span R {1 - y * x} ∧ IsUniformSubmodule V
  · obtain ⟨V, hV1, hV2⟩ := h
    exact (no_uniform hfpf hinj hxy hV1 hV2).elim
  · exact mul_eq_one_comm_of_no_uniform hfpf hinj hxy fun V hV hU => h ⟨V, hV, hU⟩

end Main

end FPFSelfInj

end DartLean
