module

public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.Injectivity.FIInjective
public import DartLean.Slop.Injectivity.FIInjectiveSemilocal
public import DartLean.Slop.RingTheorems.T_100747
public import DartLean.Slop.RingTheorems.T_100002
public import DartLean.Slop.RingTheorems.T_118

@[expose] public section

universe u

namespace DartLean

/-! # `T_101321` — right FI-injective ∧ ACC on left annihilators ⟹ finitely generated left socle

Write `S = Soc(_R R)`, `l(-)`, `r(-)` for left and right annihilators.

1. *Semilocal.* `T_100747` (`I₀`), `T_118` (orthogonally finite) and `T_100002` make `R`
   semiperfect, so `R/J` is left Artinian. Since `J S = 0`, every `l(X)` with `X ⊆ S` contains
   `J`, so these left ideals satisfy DCC.
2. *Finite FI.* Right FI-injectivity, applied to the right ideal `Σ xᵢ R` and the map
   `Σ xᵢ bᵢ ↦ Σ yᵢ bᵢ` (finitely generated image), gives: if every relation of the `xᵢ` is a
   relation of the `yᵢ`, then `yᵢ = c xᵢ` for one `c`.
3. *Local multipliers glue.* Let `s ∈ S`, `K` a right ideal with `t a = 0` whenever `a ∈ K` and
   `s a = 0`. Take a finite `X = {s aᵢ}` (`aᵢ ∈ K`) with `l(X)` minimal (step 1). For each
   `a ∈ K`, step 2 on `(s aᵢ, s a) ↦ (t aᵢ, t a)` gives `c_a`; then `c_a - c_0 ∈ l(X) ⊆ l(s a)`,
   so `t a = c_0 s a` for all `a ∈ K`.
4. *Induction.* If `s₁, …, sₘ ∈ S`, `t ∈ S` and `⋂ r(sᵢ) ⊆ r(t)`, then `t ∈ Σ R sᵢ`: with
   `K = ⋂_{i ≥ 2} r(sᵢ)`, step 3 gives `c` with `t - c s₁` killing `K`; induct.
5. *ACC.* ACC on the left annihilators `l(r(X))` (`X ⊆ S` finite) gives a finite `X₀ ⊆ S` with
   `r(X₀) ⊆ r(t)` for all `t ∈ S`; by step 4, `S = Σ_{x ∈ X₀} R x`.

No published source is known.
-/

namespace FISocleFG

variable {A : Type u} [Ring A]

/-- **Finite FI.** In a left FI-injective ring, if every left relation of the finite family `x`
is a relation of `y`, then `y i = x i * c` for a single `c`. -/
theorem exists_mul_of_rel (hL : P_108.left A) {ι : Type*} [Fintype ι] (x y : ι → A)
    (h : ∀ b : ι → A, ∑ i, b i * x i = 0 → ∑ i, b i * y i = 0) :
    ∃ c : A, ∀ i, x i * c = y i := by
  classical
  let lc : (ι → A) →ₗ[A] A := Fintype.linearCombination A x
  let Γ : (ι → A) →ₗ[A] A := Fintype.linearCombination A y
  have hker : LinearMap.ker lc ≤ LinearMap.ker Γ := by
    intro b hb
    rw [LinearMap.mem_ker] at hb ⊢
    simp only [lc, Γ, Fintype.linearCombination_apply, smul_eq_mul] at hb ⊢
    exact h b hb
  let K : Ideal A := LinearMap.range lc
  let G : K →ₗ[A] A :=
    (LinearMap.ker lc).liftQ Γ hker ∘ₗ lc.quotKerEquivRange.symm.toLinearMap
  have hG : ∀ (z : K) (b : ι → A), z.val = lc b → G z = Γ b := by
    intro z b hz
    have : lc.quotKerEquivRange.symm z = Submodule.Quotient.mk b :=
      lc.quotKerEquivRange.symm_apply_eq.mpr (Subtype.ext hz)
    simp only [G, LinearMap.comp_apply, LinearEquiv.coe_coe, this, Submodule.liftQ_apply]
  have hKfg : K.FG := by
    change (LinearMap.range lc).FG
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map lc
  have hfg : (LinearMap.range G).FG := by
    rw [LinearMap.range_eq_map]
    exact ((Submodule.fg_top K).mpr hKfg).map G
  obtain ⟨c, hc⟩ := (FIInjective.extends_iff_exists_mul G).mp (hL K G hfg)
  refine ⟨c, fun i => ?_⟩
  have hmem : lc (Pi.single i 1) = x i := by
    simp [lc, Fintype.linearCombination_apply, Pi.single_apply]
  have h1 := hc (x i) (hmem ▸ LinearMap.mem_range_self lc _)
  rw [hG _ (Pi.single i 1) hmem.symm] at h1
  rw [← h1]
  simp [Γ, Fintype.linearCombination_apply, Pi.single_apply]

end FISocleFG

namespace FISocleFG

variable {R : Type u} [Ring R]

/-- **Finite FI, right-handed.** In a right FI-injective ring, if every right relation of the
finite family `x` is a relation of `y`, then `y i = c * x i` for a single `c`. -/
theorem exists_mul_of_rel_right (hR : P_108.right R) {ι : Type*} [Fintype ι] (x y : ι → R)
    (h : ∀ b : ι → R, ∑ i, x i * b i = 0 → ∑ i, y i * b i = 0) :
    ∃ c : R, ∀ i, c * x i = y i := by
  have hL : P_108.left Rᵐᵒᵖ := (RingProperty.right_iff_left_op R).mp hR
  obtain ⟨c, hc⟩ := exists_mul_of_rel hL (fun i => MulOpposite.op (x i))
    (fun i => MulOpposite.op (y i)) (fun b hb => by
      have h0 : ∑ i, x i * (b i).unop = 0 := by
        apply MulOpposite.op_injective
        simpa using hb
      have h1 := h (fun i => (b i).unop) h0
      apply MulOpposite.unop_injective
      simpa using h1)
  exact ⟨c.unop, fun i => by simpa using congrArg MulOpposite.unop (hc i)⟩

omit [Ring R] in
/-- Build a sequence of finite subsets of `P`, each obtained from the previous one by inserting a
"bad" witness. -/
theorem exists_seq (P : Set R) (bad : Finset R → R → Prop)
    (h : ∀ X : Finset R, ↑X ⊆ P → ∃ p ∈ P, bad X p) :
    ∃ (X : ℕ → Finset R) (p : ℕ → R), ∀ n, ↑(X n) ⊆ P ∧ p n ∈ P ∧ bad (X n) (p n) ∧
      X n ⊆ X (n + 1) ∧ p n ∈ X (n + 1) := by
  classical
  choose F hFP hFb using h
  let seq : ℕ → {X : Finset R // ↑X ⊆ P} := fun n =>
    Nat.rec ⟨∅, by simp⟩ (fun _ X => ⟨insert (F X.val X.property) X.val, by
      rw [Finset.coe_insert]; exact Set.insert_subset (hFP _ _) X.property⟩) n
  exact ⟨fun n => (seq n).val, fun n => F (seq n).val (seq n).property, fun n =>
    ⟨(seq n).property, hFP _ _, hFb _ _, Finset.subset_insert _ _, Finset.mem_insert_self _ _⟩⟩

/-- **Minimal left annihilators** of finite subsets of a set `P` killed by `J`, in a semilocal
ring: some finite `X ⊆ P` has `l(X) ⊆ l(p)` for every `p ∈ P`. -/
theorem exists_min_lAnn (hart : IsArtinianRing (R ⧸ Ring.jacobson R)) (P : Set R)
    (hP : ∀ p ∈ P, ∀ j ∈ Ring.jacobson R, j * p = 0) :
    ∃ X : Finset R, ↑X ⊆ P ∧ ∀ p ∈ P, ∀ c : R, (∀ x ∈ X, c * x = 0) → c * p = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨X, p, hX⟩ := exists_seq P (fun X p => ∃ c : R, (∀ x ∈ X, c * x = 0) ∧ c * p ≠ 0)
    (fun X hX => by
      obtain ⟨p, hp, c, hc, hcp⟩ := hcon X hX
      exact ⟨p, hp, c, hc, hcp⟩)
  let A : ℕ → Ideal R := fun n =>
    { carrier := {c | ∀ x ∈ X n, c * x = 0}
      zero_mem' := fun x _ => zero_mul x
      add_mem' := fun ha hb x hx => by rw [add_mul, ha x hx, hb x hx, add_zero]
      smul_mem' := fun r c hc x hx => by rw [smul_eq_mul, mul_assoc, hc x hx, mul_zero] }
  refine FISemilocal.false_of_strictAnti hart A (fun n j hj x hx => hP x ((hX n).1 hx) j hj)
    (fun n c hc x hx => hc x ((hX n).2.2.2.1 hx))
    (fun n => ?_)
  obtain ⟨c, hc, hcp⟩ := (hX n).2.2.1
  exact ⟨c, hc, fun h => hcp (h _ (hX n).2.2.2.2)⟩

/-- **Gluing local multipliers.** Let `s` lie in the left socle and `K = r(X)` for a finite `X`.
If `t a = 0` whenever `a ∈ K` and `s a = 0`, then `t a = c s a` on `K` for one `c`. -/
theorem exists_mul_on_rAnn (hR : P_108.right R) (hart : IsArtinianRing (R ⧸ Ring.jacobson R))
    {s : R} (hs : s ∈ Ring.socle R) (t : R) (X : Finset R)
    (h : ∀ a, (∀ x ∈ X, x * a = 0) → s * a = 0 → t * a = 0) :
    ∃ c : R, ∀ a, (∀ x ∈ X, x * a = 0) → t * a = c * (s * a) := by
  classical
  set K : Set R := {a | ∀ x ∈ X, x * a = 0} with hK
  have hKsum : ∀ {ι : Type u} [Fintype ι] (a : ι → R) (b : ι → R), (∀ i, a i ∈ K) →
      ∑ i, a i * b i ∈ K := by
    intro ι _ a b ha x hx
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, ha i x hx, zero_mul]
  obtain ⟨X₀, hX₀P, hmin⟩ := exists_min_lAnn hart {q | ∃ a ∈ K, q = s * a} (by
    rintro _ ⟨a, -, rfl⟩ j hj
    rw [← mul_assoc, jacobson_mul_socle_eq_zero hj hs, zero_mul])
  choose! g hgK hg using fun q (hq : q ∈ (X₀ : Set R)) => hX₀P hq
  -- the family `(s g(q))_{q ∈ X₀}` with one extra entry `s a`
  have key : ∀ a ∈ K, ∃ c : R, (∀ q ∈ X₀, c * q = t * g q) ∧ c * (s * a) = t * a := by
    intro a ha
    let ι := Option {q // q ∈ X₀}
    let α : ι → R := fun i => i.elim a (fun q => g q.val)
    have hα : ∀ i, α i ∈ K := by
      rintro (_ | q)
      · exact ha
      · exact hgK q.val q.property
    obtain ⟨c, hc⟩ := exists_mul_of_rel_right hR (fun i => s * α i) (fun i => t * α i)
      (fun b hb => by
        have hmem := hKsum α b hα
        have h0 : s * ∑ i, α i * b i = 0 := by
          rw [Finset.mul_sum]; simpa only [mul_assoc] using hb
        have := h _ hmem h0
        rw [Finset.mul_sum] at this
        simpa only [mul_assoc] using this)
    refine ⟨c, fun q hq => ?_, hc none⟩
    have := hc (some ⟨q, hq⟩)
    simp only [α, Option.elim] at this
    calc c * q = c * (s * g q) := by rw [← hg q hq]
      _ = t * g q := this
  obtain ⟨c₀, hc₀, -⟩ := key 0 (fun x _ => mul_zero x)
  refine ⟨c₀, fun a ha => ?_⟩
  obtain ⟨c, hc, hca⟩ := key a ha
  have hd : (c - c₀) * (s * a) = 0 :=
    hmin _ ⟨a, ha, rfl⟩ _ fun q hq => by rw [sub_mul, hc q hq, hc₀ q hq, sub_self]
  rw [← hca, ← sub_eq_zero, ← sub_mul, hd]

/-- **Induction.** If `X` is a finite subset of the left socle and `t` is in the left socle with
`r(X) ⊆ r(t)`, then `t ∈ Σ_{x ∈ X} R x`. -/
theorem mem_span_of_rAnn (hR : P_108.right R) (hart : IsArtinianRing (R ⧸ Ring.jacobson R))
    (X : Finset R) (hX : ↑X ⊆ (Ring.socle R : Set R)) :
    ∀ t ∈ Ring.socle R, (∀ a, (∀ x ∈ X, x * a = 0) → t * a = 0) →
      t ∈ Submodule.span R (X : Set R) := by
  classical
  induction X using Finset.induction_on with
  | empty =>
    intro t _ ht
    have := ht 1 (by simp)
    rw [mul_one] at this
    rw [this]; exact Submodule.zero_mem _
  | insert s X hsX ih =>
    intro t ht hann
    rw [Finset.coe_insert] at hX
    have hs : s ∈ Ring.socle R := hX (Set.mem_insert _ _)
    obtain ⟨c, hc⟩ := exists_mul_on_rAnn hR hart hs t X fun a ha hsa =>
      hann a fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hsa
        · exact ha x hx
    have ht' : t - c * s ∈ Submodule.span R (X : Set R) := by
      refine ih (fun x hx => hX (Set.mem_insert_of_mem _ hx)) _
        (Submodule.sub_mem _ ht (Submodule.smul_mem _ c hs)) fun a ha => ?_
      rw [sub_mul, hc a ha, mul_assoc, sub_self]
    have hsub : Submodule.span R (X : Set R) ≤ Submodule.span R (insert s X : Finset R) :=
      Submodule.span_mono (by simp)
    have hs' : s ∈ Submodule.span R ((insert s X : Finset R) : Set R) :=
      Submodule.subset_span (by simp)
    have := Submodule.add_mem _ (hsub ht') (Submodule.smul_mem _ c hs')
    rwa [smul_eq_mul, sub_add_cancel] at this

/-- **ACC.** With ACC on left annihilators, some finite `X₀` in a set `P` has `r(X₀) ⊆ r(t)` for
every `t ∈ P`. -/
theorem exists_finite_rAnn (h89 : P_89.left R) (P : Set R) :
    ∃ X : Finset R, ↑X ⊆ P ∧ ∀ t ∈ P, ∀ a, (∀ x ∈ X, x * a = 0) → t * a = 0 := by
  have h89' : ∀ f : ℕ → Set R, (∀ n, ∃ X : Set R, f n = {a : R | ∀ x ∈ X, a * x = 0}) →
      (∀ n, f n ⊆ f (n + 1)) → ∃ n, f (n + 1) ⊆ f n := h89
  by_contra hcon
  push Not at hcon
  obtain ⟨X, p, hX⟩ := exists_seq P (fun X p => ∃ a : R, (∀ x ∈ X, x * a = 0) ∧ p * a ≠ 0)
    (fun X hX => by
      obtain ⟨p, hp, a, ha, hpa⟩ := hcon X hX
      exact ⟨p, hp, a, ha, hpa⟩)
  obtain ⟨n, hn⟩ := h89' (fun n => {c : R | ∀ a, (∀ x ∈ X n, x * a = 0) → c * a = 0})
    (fun n => ⟨{a | ∀ x ∈ X n, x * a = 0}, rfl⟩)
    (fun n c hc a ha => hc a fun x hx => ha x ((hX n).2.2.2.1 hx))
  obtain ⟨a, ha, hpa⟩ := (hX n).2.2.1
  exact hpa (hn (fun b hb => hb (p n) (hX n).2.2.2.2) a ha)

/-- Right FI-injective ∧ ACC on left annihilators ∧ `R/J` left Artinian ⟹ finitely generated
left socle. -/
theorem socle_fg (hR : P_108.right R) (h89 : P_89.left R)
    (hart : IsArtinianRing (R ⧸ Ring.jacobson R)) : (Ring.socle R).FG := by
  obtain ⟨X, hX, hXt⟩ := exists_finite_rAnn h89 (Ring.socle R : Set R)
  refine ⟨X, le_antisymm (Submodule.span_le.mpr hX) fun t ht => ?_⟩
  exact mem_span_of_rAnn hR hart X hX t ht (hXt t ht)

end FISocleFG

variable {R : Type u} [Ring R]

/-- **T_101321** (matching `T_101321/LOG.yaml`, side codes `3:108 ∧ 2:89 ⟹ 2:99`):
*right FI-injective ∧ ACC on left annihilators ⟹ finitely generated left socle.* -/
@[dart_ring_theorem]
theorem T_101321 : P_108.right R ∧ P_89.left R → P_99.left R := by
  rintro ⟨hR, h89⟩
  have h25 : P_25 R := T_100002.mp ⟨T_100747 ⟨hR, h89⟩, T_118 (Or.inl h89)⟩
  exact FISocleFG.socle_fg hR h89 h25.1

/-- **T_101321, mirrored** (`2:108 ∧ 3:89 ⟹ 3:99`). -/
theorem T_101321_left : P_108.left R ∧ P_89.right R → P_99.right R := by
  rintro ⟨hL, h89⟩
  exact T_101321 (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R hL,
    (RingProperty.right_iff_left_op R).mp h89⟩

end DartLean
