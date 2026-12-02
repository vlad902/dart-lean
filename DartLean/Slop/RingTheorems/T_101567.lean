module

public import DartLean.Slop.RingTheorems.T_101305
public import DartLean.Slop.RingTheorems.T_180
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_101567` — a semicommutative left FPF ring is right CS

**Statement.**  *"ring is semicommutative AND ring is finitely pseudo-Frobenius on the left ===>
ring is CS on the right"* (`T_101567/LOG.yaml`).  Write `r(c)` for the right annihilator.
Semicommutativity (`ab = 0 ⟹ aRb = 0`) makes each `r(c)` a two-sided ideal.

**Lemma A** (`T101567.disjoint_left_of_disjoint_right`).  If `xR ∩ yR = 0` then `Rx ∩ Ry = 0`.
Let `z = ax = by` and `X = R³ ⧸ (R(x, −y, 0) + R(x, 0, −z))`.  The class of `e₃` has zero
annihilator: from `s e₃ = s₁(x, −y, 0) + s₂(x, 0, −z)` one gets `s₁ y = 0` and `(s₁ + s₂) x = 0`,
so `s = −s₂ z = s₁ b y − (s₁ + s₂) a x = 0` by semicommutativity.  So `X` is faithful, and left
FPF writes `1` as a sum of values of maps `X → R`.  Such a map sends the three generators to
`w₁, w₂, w₃` with `x w₁ = y w₂ = z w₃`.  This common value lies in `xR ∩ yR = 0`, so `z` kills
every value of the map, and `z = z · 1 = 0`.

**Lemma B** (`T101567.exists_rightAnn_split`).  If `Rx ∩ Ry = 0`, then `R/Rx ⊕ R/Ry` is faithful,
and left FPF gives `U` with `xU = 0` and `yU = y` (i.e. `r(x) + r(y) = R`).

**Proof.**  Let `A ≠ 0` be a right ideal and `J = RA`.  `R` is left CS (`T_101305` gives left
quasi-continuous) and Abelian (`T_180`), so `J` is essential in `Re` with `e` central, and
`A ⊆ Re = eR`.  Let `C ⊆ eR` be a right ideal with `A ∩ C = 0` and `y ∈ C`.  Each `x ∈ A`
has `xR ∩ yR ⊆ A ∩ C = 0`, so Lemmas A and B give `U` with `xU = 0`, `yU = y`.  The set of `z`
admitting such a `U` is a left ideal (`U₁U₂` works for a sum), so it contains `J`.  If `y ≠ 0`,
then `Ry ⊆ Re` meets `J` in some `z = by ≠ 0`, but `z = byU = zU = 0`.  So `C = 0`, and `A` is
essential in the summand `eR`.

No published source is known beyond the left-sided criterion used in `T_101305`.  Semicommutativity
cannot be weakened to Abelian, NI or 2-primal here.  This rule subsumes the specialization
"semiperfect ∧ semicommutative ∧ left FPF ⟹ right CS".
-/

namespace T101567

open MulOpposite

variable {R : Type u} [Ring R]

/-- **The FPF trace decomposition.**  If `(Fin m → R) ⧸ K` is faithful, a left FPF ring writes
`1 = ∑ᵢ gᵢ(pᵢ)` with each `gᵢ : Rᵐ → R` linear and vanishing on `K`. -/
theorem exists_sum_eq_one (h79 : P_79.{u}.left R) {m : ℕ} (K : Submodule R (Fin m → R))
    (hf : FaithfulSMul R ((Fin m → R) ⧸ K)) :
    ∃ (n : ℕ) (g : Fin n → (Fin m → R) →ₗ[R] R) (p : Fin n → Fin m → R),
      (∀ i, ∀ k ∈ K, g i k = 0) ∧ ∑ i, g i (p i) = 1 := by
  obtain ⟨n, f, hfs⟩ := h79 ((Fin m → R) ⧸ K) (Module.Finite.quotient R K) hf
  obtain ⟨v, hv⟩ := hfs 1
  choose p hp using fun i => Submodule.Quotient.mk_surjective K (v i)
  refine ⟨n, fun i => f ∘ₗ LinearMap.single R (fun _ => (Fin m → R) ⧸ K) i ∘ₗ K.mkQ, p,
    fun i k hk => ?_, ?_⟩
  · simp [(Submodule.Quotient.mk_eq_zero K).mpr hk]
  · rw [← hv]
    conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
    simp [hp]

variable (h32 : P_32 R)
include h32

/-- In a semicommutative left FPF ring, `xR ∩ yR = 0` implies `Rx ∩ Ry = 0`. -/
theorem disjoint_left_of_disjoint_right (h79 : P_79.{u}.left R) {x y : R}
    (hxy : ∀ r s : R, x * r = y * s → x * r = 0) {a b : R} (hab : a * x = b * y) :
    a * x = 0 := by
  have hsc : ∀ c d : R, c * d = 0 → ∀ t, c * t * d = 0 := h32
  set z := a * x with hz
  set K : Submodule R (Fin 3 → R) := Submodule.span R {![x, -y, 0], ![x, 0, -z]} with hK
  have hfaith : FaithfulSMul R ((Fin 3 → R) ⧸ K) := by
    refine ⟨fun {r₁ r₂} h => ?_⟩
    have h0 : (r₁ - r₂) • (Submodule.Quotient.mk (Pi.single 2 1) : (Fin 3 → R) ⧸ K) = 0 := by
      rw [sub_smul, h, sub_self]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hK,
      Submodule.mem_span_pair] at h0
    obtain ⟨s₁, s₂, hs⟩ := h0
    have e0 : s₁ * x + s₂ * x = 0 := by simpa using congrFun hs 0
    have e1 : s₁ * y = 0 := by simpa using congrFun hs 1
    have e2 : -(s₂ * z) = r₁ - r₂ := by simpa using congrFun hs 2
    have h1 : (s₁ + s₂) * a * x = 0 := hsc _ _ (by rw [add_mul]; exact e0) a
    have h2 : s₁ * b * y = 0 := hsc _ _ e1 b
    rw [← sub_eq_zero, ← e2, hz]
    have : s₂ * (a * x) = (s₁ + s₂) * a * x - s₁ * (b * y) := by
      rw [← hab]; noncomm_ring
    rw [this, h1, ← mul_assoc, h2]; simp
  obtain ⟨n, g, p, hg, hsum⟩ := exists_sum_eq_one h79 K hfaith
  have key : ∀ i q, z * g i q = 0 := by
    intro i q
    have hv1 := hg i _ (Submodule.subset_span (Set.mem_insert _ _))
    have hv2 := hg i _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    rw [LinearMap.pi_apply_eq_sum_univ] at hv1 hv2 ⊢
    simp only [Fin.sum_univ_three, smul_eq_mul] at hv1 hv2 ⊢
    generalize (g i fun j => if (0 : Fin 3) = j then 1 else 0) = w0 at hv1 hv2 ⊢
    generalize (g i fun j => if (1 : Fin 3) = j then 1 else 0) = w1 at hv1 hv2 ⊢
    generalize (g i fun j => if (2 : Fin 3) = j then 1 else 0) = w2 at hv1 hv2 ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, neg_mul, zero_mul, add_zero] at hv1 hv2
    have hx0 : x * w0 = 0 := hxy w0 w1 (by rw [← sub_eq_zero, sub_eq_add_neg]; exact hv1)
    have hy0 : y * w1 = 0 := by rw [hx0, zero_add, neg_eq_zero] at hv1; exact hv1
    have hz0 : z * w2 = 0 := by rw [hx0, zero_add, neg_eq_zero] at hv2; exact hv2
    have t0 : z * (q 0 * w0) = 0 := by rw [hz, mul_assoc, ← mul_assoc x, hsc _ _ hx0, mul_zero]
    have t1 : z * (q 1 * w1) = 0 := by
      rw [hab, mul_assoc, ← mul_assoc y, hsc _ _ hy0, mul_zero]
    have t2 : z * (q 2 * w2) = 0 := by rw [← mul_assoc, hsc _ _ hz0]
    rw [mul_add, mul_add, t0, t1, t2, add_zero, add_zero]
  calc z = z * ∑ i, g i (p i) := by rw [hsum, mul_one]
    _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ => key i (p i)

/-- In a semicommutative left FPF ring, `Rx ∩ Ry = 0` gives `U` with `xU = 0` and
`yU = y`, i.e. `r(x) + r(y) = R`. -/
theorem exists_rightAnn_split (h79 : P_79.{u}.left R) {x y : R}
    (hxy : ∀ a b : R, a * x = b * y → a * x = 0) : ∃ U : R, x * U = 0 ∧ y * U = y := by
  have hsc : ∀ c d : R, c * d = 0 → ∀ t, c * t * d = 0 := h32
  obtain ⟨n, s₁, z₁, s₂, z₂, h1, h2, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful h79 (Ideal.span {x}) (Ideal.span {y})
      (fun r hr1 hr2 => by
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (by simpa using hr1 1)
        obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (by simpa using hr2 1)
        rw [← hc]; exact hxy c d (hc.trans hd.symm))
  have hx1 : ∀ i, x * z₁ i = 0 := fun i => h1 i x (Ideal.mem_span_singleton_self x)
  have hy2 : ∀ i, y * z₂ i = 0 := fun i => h2 i y (Ideal.mem_span_singleton_self y)
  refine ⟨∑ i, s₁ i * z₁ i, ?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc]; exact hsc _ _ (hx1 i) _
  · have h0 : y * ∑ i, s₂ i * z₂ i = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc]; exact hsc _ _ (hy2 i) _
    calc y * ∑ i, s₁ i * z₁ i = y * ∑ i, s₁ i * z₁ i + y * ∑ i, s₂ i * z₂ i := by
          rw [h0, add_zero]
      _ = y := by rw [← mul_add, ← Finset.sum_add_distrib, hsum, mul_one]

/-- In a semicommutative ring, the elements `z` admitting `U` with `zU = 0` and `yU = y` form a
left ideal: a set of generators with this property passes it to their left span. -/
theorem span_split {A : Set R} {y : R} (hA : ∀ x ∈ A, ∃ U : R, x * U = 0 ∧ y * U = y) :
    ∀ z ∈ Submodule.span R A, ∃ U : R, z * U = 0 ∧ y * U = y := by
  have hsc : ∀ c d : R, c * d = 0 → ∀ t, c * t * d = 0 := h32
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => exact ⟨1, zero_mul _, mul_one _⟩
  | add z₁ z₂ _ _ ih₁ ih₂ =>
    obtain ⟨U₁, h₁, k₁⟩ := ih₁
    obtain ⟨U₂, h₂, k₂⟩ := ih₂
    refine ⟨U₁ * U₂, ?_, by rw [← mul_assoc, k₁, k₂]⟩
    rw [add_mul, ← mul_assoc, h₁, zero_mul, zero_add, ← mul_assoc]
    exact hsc _ _ h₂ U₁
  | smul r z _ ih =>
    obtain ⟨U, h, k⟩ := ih
    exact ⟨U, by rw [smul_eq_mul, mul_assoc, h, mul_zero], k⟩

end T101567

open MulOpposite T101567

variable {R : Type u} [Ring R]

/-- **T_101567**: *a semicommutative left FPF ring is right CS.* -/
@[dart_ring_theorem]
theorem T_101567 : P_32 R ∧ P_79.{u}.left R → P_110.right R := by
  rintro ⟨h32, h79⟩
  have h40 : P_40 R := T_180 h32
  have hcs : IsCSRing R := (T_101305 ⟨h79, h32⟩).1
  change ∀ I : Ideal Rᵐᵒᵖ, I ≠ ⊥ →
    ∃ D : Ideal Rᵐᵒᵖ, (∃ D' : Ideal Rᵐᵒᵖ, IsCompl D D') ∧ IsEssentialIn I D
  intro I _
  set A : Set R := {a | op a ∈ I} with hA
  obtain ⟨D₀, hD₀c, hJ⟩ := hcs (Submodule.span R A)
  obtain ⟨e, he, rfl⟩ := (P7.isCompl_iff_eq_span D₀).mp hD₀c
  have hcen : ∀ r, e * r = r * e := h40 e he
  have heo : IsIdempotentElem (op e) := by
    change op e * op e = op e; rw [← op_mul, he.eq]
  have hmemo : ∀ y' : Rᵐᵒᵖ, y' ∈ Ideal.span {op e} ↔ unop y' * e = unop y' := by
    intro y'
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self heo, ← op_unop y', ← op_mul, op_inj,
      unop_op, hcen]
  refine ⟨Ideal.span {op e}, (P7.isCompl_iff_eq_span _).mpr ⟨op e, heo, rfl⟩, ?_, ?_⟩
  · intro i hi
    rw [hmemo]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
      (hJ.le (Submodule.subset_span (show op (unop i) ∈ I by simpa using hi)))
  intro K hKD hK0 hIK
  apply hK0
  rw [eq_bot_iff]
  intro y' hy'
  rw [Submodule.mem_bot]
  set y := unop y' with hy
  have hye : y * e = y := (hmemo y').mp (hKD hy')
  have hsplit : ∀ x ∈ A, ∃ U : R, x * U = 0 ∧ y * U = y := by
    intro x hx
    have hxy : ∀ r s : R, x * r = y * s → x * r = 0 := by
      intro r s hrs
      have hI : op (x * r) ∈ I := by rw [op_mul]; exact I.mul_mem_left _ hx
      have hK : op (x * r) ∈ K := by
        rw [hrs, op_mul, hy, op_unop]; exact Ideal.mul_mem_left K _ hy'
      have : op (x * r) ∈ I ⊓ K := ⟨hI, hK⟩
      rw [hIK, Submodule.mem_bot] at this
      exact op_injective (by simpa using this)
    exact exists_rightAnn_split h32 h79 fun a b hab =>
      disjoint_left_of_disjoint_right h32 h79 hxy hab
  by_contra hy0
  have hy0' : y ≠ 0 := fun h => hy0 (by rw [← op_unop y', ← hy, h, op_zero])
  refine hJ.2 (Ideal.span {y})
    ((Ideal.span_singleton_le_iff_mem _).mpr
      ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr hye))
    (by simpa using hy0') ?_
  rw [eq_bot_iff]
  rintro z ⟨hzJ, hzy⟩
  rw [Submodule.mem_bot]
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hzy
  obtain ⟨U, hU, hyU⟩ := span_split h32 hsplit _ hzJ
  rw [← hyU, ← mul_assoc, hU]

/-- The mirror: *a semicommutative right FPF ring is left CS.* -/
theorem T_101567_mirror : P_32 R ∧ P_79.{u}.right R → P_110.left R := fun ⟨h32, h79⟩ =>
  (RingProperty.left_iff_right_op R).mpr (T_101567 (R := Rᵐᵒᵖ) ⟨P_32.symmetric h32, h79⟩)

end DartLean
