module

public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Regular.EquivalentIdempotents
public import DartLean.Slop.Regular.InternalCancellation

@[expose] public section

universe u

namespace DartLean

/-! # A von Neumann regular ring that is FI-injective on both sides is unit-regular

Engine of `T_100525` (a rule DaRT does not state).  Left-handed
throughout (`Ideal R` = left ideals, left-linear maps are right multiplications).

1. **(N1)** `eq_zero_of_orthogonal_family`: in a ring FI-injective on both sides there is no
   sequence `e₀, e₁, …` of pairwise orthogonal elements with `e₀ ≠ 0` and `R e₀ ≲ R eₙ` for all
   `n ≥ 1` (witnessed by `bₙ ∈ eₙ R e₀`, `aₙ bₙ = e₀`).  The argument of `T_100518`
   (Dedekind finiteness) with the shift replaced by arbitrary embeddings.
2. **Iteration** `eq_zero_of_strongly_orthogonal`: if `c`, `d` are idempotents with
   `c R d = 0 = d R c` and `1 - c ~ 1 - d`, then `c = 0`.  Put `K = P - c - d`; then
   `P - c = K + d ~ K + c = P - d`, and the image `c'` of `c` under this equivalence is a copy of
   `c` inside `P' = P - c`, with `(P', c', d)` satisfying the same hypotheses.  Iterating gives an
   infinite orthogonal family of copies of `c`, which (N1) forbids
   (Mohamed–Müller, *Continuous and Discrete Modules*, proof of Prop. 1.28, in idempotent form).
3. **Comparability** `isoIdemElem_one_sub_of_disjoint`: for equivalent idempotents `e ~ f` with
   `R(1-e) ∩ R(1-f) = 0`, take a maximal partial isomorphism `G` from `R(1-e)` to `R(1-f)`
   (Zorn, `InternalCancellation.exists_maximal_isPartialIso`).  Left FI-injectivity extends `G`
   and `G⁻¹` to right multiplications by `t`, `u`; in a regular ring the fixed space
   `{x ∈ R(1-e) | x t u = x}` is `R k` for an idempotent `k`, and maximality forces
   `dom G = R k`.  The leftovers `p₀ = 1 - e - k`, `q₀ = 1 - f - k'` have no nonzero isomorphic
   cyclic submodules (`eq_bot_of_maximal`), so `p₀ R q₀ = 0 = q₀ R p₀` by regularity, and (2)
   kills them.
4. **Internal cancellation** `isoIdemElem_one_sub`: reduce to (3) by splitting off
   `R(1-e) ∩ R(1-f)`; then Ehrlich's criterion (`exists_unit_of_isoIdemElem_one_sub`) gives unit
   regularity. -/

namespace FIRegularUnitRegular

variable {R : Type u} [Ring R]

/-! ## (N1) No infinite orthogonal family of copies -/

section N1

/-- The left ideal `{t | t eₘ = 0 for all large m}`. -/
def T (e : ℕ → R) : Ideal R where
  carrier := {t | ∃ N : ℕ, ∀ m, N ≤ m → t * e m = 0}
  zero_mem' := ⟨0, fun _ _ => zero_mul _⟩
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun m hm => by
      rw [add_mul, hN m (le_of_max_le_left hm), hM m (le_of_max_le_right hm), add_zero]⟩
  smul_mem' := by
    rintro r x ⟨N, hN⟩
    exact ⟨N, fun m hm => by rw [smul_eq_mul, mul_assoc, hN m hm, mul_zero]⟩

/-- The right ideal `{s | eₘ s = 0 for all large m}`, as a left ideal of `Rᵐᵒᵖ`. -/
def K (e : ℕ → R) : Ideal Rᵐᵒᵖ where
  carrier := {s | ∃ N : ℕ, ∀ m, N ≤ m → e m * s.unop = 0}
  zero_mem' := ⟨0, fun _ _ => by simp⟩
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun m hm => by
      rw [MulOpposite.unop_add, mul_add, hN m (le_of_max_le_left hm),
        hM m (le_of_max_le_right hm), add_zero]⟩
  smul_mem' := by
    rintro r x ⟨N, hN⟩
    exact ⟨N, fun m hm => by
      rw [smul_eq_mul, MulOpposite.unop_mul, ← mul_assoc, hN m hm, zero_mul]⟩

variable {e b : ℕ → R}

theorem support_finite (hb1 : ∀ n, e (n + 1) * b n = b n) {t : R} (ht : t ∈ T e) :
    (Function.support fun n => t * b n).Finite := by
  obtain ⟨N, hN⟩ := ht
  refine (Set.finite_Iio N).subset fun n hn => ?_
  by_contra h
  rw [Function.mem_support] at hn
  exact hn (by rw [← hb1 n, ← mul_assoc, hN (n + 1) (by simp at h; omega), zero_mul])

/-- `f t = ∑ₙ t bₙ`, a finite sum on `T`. -/
noncomputable def f (hb1 : ∀ n, e (n + 1) * b n = b n) : T e →ₗ[R] R where
  toFun t := ∑ᶠ n, (t : R) * b n
  map_add' x y := by
    simp only [Submodule.coe_add, add_mul]
    exact finsum_add_distrib (support_finite hb1 x.property) (support_finite hb1 y.property)
  map_smul' r x := by
    simp only [Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact (mul_finsum' _ r (support_finite hb1 x.property)).symm

theorem f_apply (hb1 : ∀ n, e (n + 1) * b n = b n) (t : T e) :
    f hb1 t = ∑ᶠ n, (t : R) * b n := rfl

theorem mem_T (horth : ∀ m n, m ≠ n → e m * e n = 0) (n : ℕ) : e n ∈ T e :=
  ⟨n + 1, fun m hm => horth n m (by omega)⟩

theorem f_e (horth : ∀ m n, m ≠ n → e m * e n = 0) (hb1 : ∀ n, e (n + 1) * b n = b n)
    (m : ℕ) : f hb1 ⟨e (m + 1), mem_T horth (m + 1)⟩ = b m := by
  rw [f_apply, finsum_eq_single _ m (fun n hn => by
    rw [← hb1 n, ← mul_assoc, horth _ _ (by omega), zero_mul])]
  exact hb1 m

theorem f_mul (hb1 : ∀ n, e (n + 1) * b n = b n) (hb2 : ∀ n, b n * e 0 = b n) (t : T e) :
    f hb1 t * e 0 = f hb1 t := by
  rw [f_apply, finsum_mul' _ _ (support_finite hb1 t.property)]
  congr 1
  funext n
  rw [mul_assoc, hb2]

/-- **(N1)** In a ring that is FI-injective on both sides, if `e₀, e₁, …` are pairwise
orthogonal and `R e₀` embeds in every `R eₙ₊₁` (via `bₙ ∈ eₙ₊₁ R e₀` with `aₙ bₙ = e₀`), then
`e₀ = 0`. -/
theorem eq_zero_of_orthogonal_family (hL : P_108.left R) (hR : P_108.right R) {a : ℕ → R}
    (horth : ∀ m n, m ≠ n → e m * e n = 0) (hb1 : ∀ n, e (n + 1) * b n = b n)
    (hb2 : ∀ n, b n * e 0 = b n) (hab : ∀ n, a n * b n = e 0) : e 0 = 0 := by
  -- Step 1: extend `f` (left FI-injectivity).
  have hrange : LinearMap.range (f hb1) = Ideal.span {e 0} := by
    apply le_antisymm
    · rintro _ ⟨t, rfl⟩
      exact Ideal.mem_span_singleton'.mpr ⟨f hb1 t, f_mul hb1 hb2 t⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      refine ⟨a 0 • ⟨e 1, mem_T horth 1⟩, ?_⟩
      rw [map_smul, f_e horth hb1 0, smul_eq_mul, hab]
  have hfg : (LinearMap.range (f hb1)).FG := by
    rw [hrange]
    exact Submodule.fg_span_singleton _
  obtain ⟨c, hc⟩ := (FIInjective.extends_iff_exists_mul (f hb1)).mp (hL (T e) (f hb1) hfg)
  set p' := c * e 0 with hp'
  have ht : ∀ (t : R) (ht : t ∈ T e), t * p' = f hb1 ⟨t, ht⟩ := by
    intro t ht
    rw [hp', ← mul_assoc, ← hc t ht, f_mul hb1 hb2]
  have hep' : ∀ m, e (m + 1) * p' = b m := fun m => by
    rw [ht _ (mem_T horth (m + 1)), f_e horth hb1]
  -- Step 2: the projection `K ⊕ p'R → p'R` extends (right FI-injectivity).
  have hdisj : Disjoint (K e) (Ideal.span {MulOpposite.op p'}) := by
    rw [Submodule.disjoint_def]
    intro z hzK hzL
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hzL
    obtain ⟨N, hN⟩ := hzK
    have h1 := hN (N + 1) (Nat.le_succ N)
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, ← mul_assoc, hep'] at h1
    have h2 : e 0 * r.unop = 0 := by
      rw [← hab N, mul_assoc, h1, mul_zero]
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero, hp', mul_assoc, h2,
      mul_zero]
  obtain ⟨c', hc'K, hc'L⟩ := FIInjective.exists_mul_of_disjoint (R := Rᵐᵒᵖ) hR hdisj
    (Submodule.fg_span_singleton _)
  set q := c'.unop
  have hq1 : q * p' = p' := by
    have := congrArg MulOpposite.unop (hc'L _ (Ideal.mem_span_singleton_self (MulOpposite.op p')))
    rwa [MulOpposite.unop_mul, MulOpposite.unop_op] at this
  have hq2 : ∀ n, q * e n = 0 := by
    intro n
    have hK : MulOpposite.op (e n) ∈ K e :=
      ⟨n + 1, fun m hm => by rw [MulOpposite.unop_op]; exact horth m n (by omega)⟩
    have := congrArg MulOpposite.unop (hc'K _ hK)
    rwa [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero] at this
  -- Step 3: `q ∈ T` and `f q = 0`, so `p' = 0`.
  have hqT : q ∈ T e := ⟨0, fun m _ => hq2 m⟩
  have hfq : f hb1 ⟨q, hqT⟩ = 0 := by
    rw [f_apply]
    have : ∀ n, q * b n = 0 := fun n => by rw [← hb1 n, ← mul_assoc, hq2, zero_mul]
    simp only [this, finsum_zero]
  have hp'0 : p' = 0 := by rw [← hq1, ht q hqT, hfq]
  have hb0 : b 0 = 0 := by rw [← hep' 0, hp'0, mul_zero]
  rw [← hab 0, hb0, mul_zero]

end N1

/-! ## Idempotent bookkeeping -/

section Idem

/-- **The kernel lemma in a regular ring.**  For an idempotent `p` and `w ∈ pR`, the left ideal
`{x ∈ R p | x w = 0}` is `R k` for an idempotent `k ∈ pRp`: take `k = p - w v p` with
`w v w = w`. -/
theorem exists_idem_ker (hreg : IsVonNeumannRegular R) {p w : R} (hp : IsIdempotentElem p)
    (hpw : p * w = w) :
    ∃ k : R, IsIdempotentElem k ∧ p * k = k ∧ k * p = k ∧ k * w = 0 ∧
      ∀ x : R, x * p = x → x * w = 0 → x * k = x := by
  obtain ⟨v, hv⟩ := hreg w
  have hX1 : p * (w * v * p) = w * v * p := by rw [← mul_assoc, ← mul_assoc, hpw]
  have hX2 : w * v * p * p = w * v * p := by rw [mul_assoc, hp.eq]
  have hX3 : w * v * p * (w * v * p) = w * v * p := by
    rw [show w * v * p * (w * v * p) = w * v * (p * w) * v * p by noncomm_ring, hpw, ← hv]
  refine ⟨p - w * v * p, ?_, ?_, ?_, ?_, ?_⟩
  · change (p - w * v * p) * (p - w * v * p) = p - w * v * p
    rw [sub_mul, mul_sub, mul_sub, hp.eq, hX1, hX2, hX3]; abel
  · rw [mul_sub, hp.eq, hX1]
  · rw [sub_mul, hp.eq, hX2]
  · rw [sub_mul, hpw, mul_assoc (w * v), hpw, ← hv, sub_self]
  · intro x hxp hxw
    rw [mul_sub, hxp, ← mul_assoc, ← mul_assoc, hxw, zero_mul, zero_mul, sub_zero]

end Idem

/-! ## The iteration -/

section Iteration

/-- The invariant of the iteration: `c'` (a copy of `c`) and `d` are idempotents in `PRP` with
`c' R d = 0 = d R c'` and `P - c' ~ P - d`. -/
def Inv (c d P c' : R) : Prop :=
  IsIdempotentElem P ∧ IsIdempotentElem c' ∧ P * c' = c' ∧ c' * P = c' ∧ P * d = d ∧
    d * P = d ∧ (∀ r, c' * r * d = 0) ∧ (∀ r, d * r * c' = 0) ∧
    IsoIdemElem (P - c') (P - d) ∧ IsoIdemElem c' c

theorem Inv.step {c d P c' : R} (hc : IsIdempotentElem c) (hd : IsIdempotentElem d)
    (h : Inv c d P c') : ∃ c'' : R, Inv c d (P - c') c'' := by
  obtain ⟨hP, hc', hPc, hcP, hPd, hdP, hcd, hdc, hiso, hcc⟩ := h
  have hcd1 : c' * d = 0 := by simpa using hcd 1
  have hdc1 : d * c' = 0 := by simpa using hdc 1
  have hPc' : IsIdempotentElem (P - c') := IsIdempotentElem.sub hc' hP hcP hPc
  have hPd' : IsIdempotentElem (P - d) := IsIdempotentElem.sub hd hP hdP hPd
  have h1 : (P - c') * d = d := by rw [sub_mul, hPd, hcd1, sub_zero]
  have h2 : d * (P - c') = d := by rw [mul_sub, hdP, hdc1, sub_zero]
  have hK : IsIdempotentElem (P - c' - d) := IsIdempotentElem.sub hd hPc' h2 h1
  obtain ⟨a, b, ha1, ha2, hb1, hb2, hab, hba⟩ := IsoIdemElem.exists_corner hPc' hPd' hiso
  have hcPdc : c' * (P - d) * c' = c' := by
    rw [mul_sub, sub_mul, hcP, hc'.eq, hcd1, zero_mul, sub_zero]
  have hKPd : (P - c' - d) * (P - d) = P - c' - d := by
    rw [mul_sub, sub_mul, sub_mul, hP.eq, hcP, hdP, sub_mul, sub_mul, hPd, hcd1, hd.eq]
    abel
  refine ⟨a * c' * b, hPc', ?_, ?_, ?_, h1, h2, ?_, ?_, ?_, ?_⟩
  · change a * c' * b * (a * c' * b) = a * c' * b
    rw [show a * c' * b * (a * c' * b) = a * (c' * (b * a) * c') * b by noncomm_ring, hba,
      hcPdc]
  · rw [← mul_assoc, ← mul_assoc, ha1]
  · rw [mul_assoc, hb2]
  · intro r
    rw [show a * c' * b * r * d = a * (c' * (b * r) * d) by noncomm_ring, hcd, mul_zero]
  · intro r
    rw [show d * r * (a * c' * b) = d * (r * a) * c' * b by noncomm_ring, hdc, zero_mul]
  · refine ⟨a * (P - c' - d), (P - c' - d) * b, ?_, ?_⟩
    · rw [show a * (P - c' - d) * ((P - c' - d) * b) = a * ((P - c' - d) * (P - c' - d)) * b
          by noncomm_ring, hK.eq]
      rw [show a * (P - c' - d) * b = a * (P - d) * b - a * c' * b by noncomm_ring, ha2, hab]
    · rw [show (P - c' - d) * b * (a * (P - c' - d)) = (P - c' - d) * (b * a) * (P - c' - d)
          by noncomm_ring, hba, hKPd, hK.eq]
  · refine IsoIdemElem.trans ?_ hc ⟨a * c', c' * b, ?_, ?_⟩ hcc
    · change a * c' * b * (a * c' * b) = a * c' * b
      rw [show a * c' * b * (a * c' * b) = a * (c' * (b * a) * c') * b by noncomm_ring, hba,
        hcPdc]
    · rw [show a * c' * (c' * b) = a * (c' * c') * b by noncomm_ring, hc'.eq]
    · rw [show c' * b * (a * c') = c' * (b * a) * c' by noncomm_ring, hba, hcPdc]

/-- The iteration: `(P₀, c₀) = (1, c)`, `Pₙ₊₁ = Pₙ - cₙ`, `cₙ₊₁` a copy of `c` in `Pₙ₊₁ R Pₙ₊₁`. -/
noncomputable def seq {c d : R} (hc : IsIdempotentElem c) (hd : IsIdempotentElem d)
    (h0 : Inv c d 1 c) : ℕ → {x : R × R // Inv c d x.1 x.2}
  | 0 => ⟨(1, c), h0⟩
  | n + 1 =>
    ⟨((seq hc hd h0 n).val.1 - (seq hc hd h0 n).val.2,
      Classical.choose (Inv.step hc hd (seq hc hd h0 n).property)),
      Classical.choose_spec (Inv.step hc hd (seq hc hd h0 n).property)⟩

theorem seq_below {c d : R} (hc : IsIdempotentElem c) (hd : IsIdempotentElem d)
    (h0 : Inv c d 1 c) (n k : ℕ) :
    (seq hc hd h0 (n + 1)).val.1 * (seq hc hd h0 (n + 1 + k)).val.1 = (seq hc hd h0 (n + 1 + k)).val.1 ∧
    (seq hc hd h0 (n + 1 + k)).val.1 * (seq hc hd h0 (n + 1)).val.1 = (seq hc hd h0 (n + 1 + k)).val.1 := by
  induction k with
  | zero => exact ⟨(seq hc hd h0 (n + 1)).property.1.eq, (seq hc hd h0 (n + 1)).property.1.eq⟩
  | succ k ih =>
    obtain ⟨-, -, hPc, hcP, -⟩ := (seq hc hd h0 (n + 1 + k)).property
    rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega]
    change _ * ((seq hc hd h0 (n + 1 + k)).val.1 - (seq hc hd h0 (n + 1 + k)).val.2) = _ ∧
      ((seq hc hd h0 (n + 1 + k)).val.1 - (seq hc hd h0 (n + 1 + k)).val.2) * _ = _
    have e1 : (seq hc hd h0 (n + 1)).val.1 * (seq hc hd h0 (n + 1 + k)).val.2 =
        (seq hc hd h0 (n + 1 + k)).val.2 := by
      conv_lhs => rw [← hPc, ← mul_assoc, ih.1]
      exact hPc
    have e2 : (seq hc hd h0 (n + 1 + k)).val.2 * (seq hc hd h0 (n + 1)).val.1 =
        (seq hc hd h0 (n + 1 + k)).val.2 := by
      conv_lhs => rw [← hcP, mul_assoc, ih.2]
      exact hcP
    exact ⟨by rw [mul_sub, ih.1, e1]; rfl, by rw [sub_mul, ih.2, e2]; rfl⟩

theorem seq_orth {c d : R} (hc : IsIdempotentElem c) (hd : IsIdempotentElem d)
    (h0 : Inv c d 1 c) {m n : ℕ} (hmn : m ≠ n) :
    (seq hc hd h0 m).val.2 * (seq hc hd h0 n).val.2 = 0 := by
  -- the later one lies under `P (earlier + 1)`, which the earlier one annihilates
  have key : ∀ i k, (seq hc hd h0 i).val.2 * (seq hc hd h0 (i + 1 + k)).val.2 = 0 ∧
      (seq hc hd h0 (i + 1 + k)).val.2 * (seq hc hd h0 i).val.2 = 0 := by
    intro i k
    obtain ⟨hPi, hci, hPci, hcPi, -⟩ := (seq hc hd h0 i).property
    obtain ⟨-, -, hPcm, hcPm, -⟩ := (seq hc hd h0 (i + 1 + k)).property
    have hb := seq_below hc hd h0 i k
    have hsucc : (seq hc hd h0 (i + 1)).val.1 = (seq hc hd h0 i).val.1 - (seq hc hd h0 i).val.2 := rfl
    have z1 : (seq hc hd h0 i).val.2 * (seq hc hd h0 (i + 1)).val.1 = 0 := by
      rw [hsucc, mul_sub, hcPi, hci.eq, sub_self]
    have z2 : (seq hc hd h0 (i + 1)).val.1 * (seq hc hd h0 i).val.2 = 0 := by
      rw [hsucc, sub_mul, hPci, hci.eq, sub_self]
    constructor
    · rw [← hPcm, ← hb.1, ← mul_assoc, ← mul_assoc, z1, zero_mul, zero_mul]
    · rw [← hcPm, ← hb.2, mul_assoc, mul_assoc, z2, mul_zero, mul_zero]
  rcases lt_or_gt_of_ne hmn with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = m + 1 + k := ⟨n - m - 1, by omega⟩
    exact (key m k).1
  · obtain ⟨k, rfl⟩ : ∃ k, m = n + 1 + k := ⟨m - n - 1, by omega⟩
    exact (key n k).2

/-- **The iteration lemma.**  In a ring FI-injective on both sides, idempotents `c`, `d` with
`c R d = 0 = d R c` and `1 - c ~ 1 - d` force `c = 0`. -/
theorem eq_zero_of_strongly_orthogonal (hL : P_108.left R) (hR : P_108.right R) {c d : R}
    (hc : IsIdempotentElem c) (hd : IsIdempotentElem d) (hcd : ∀ r, c * r * d = 0)
    (hdc : ∀ r, d * r * c = 0) (hiso : IsoIdemElem (1 - c) (1 - d)) : c = 0 := by
  have h0 : Inv c d 1 c := ⟨IsIdempotentElem.one, hc, one_mul c, mul_one c, one_mul d,
    mul_one d, hcd, hdc, hiso, IsoIdemElem.refl hc⟩
  set e : ℕ → R := fun n => (seq hc hd h0 n).val.2 with he
  have hcorner : ∀ n, ∃ x y : R, e (n + 1) * x = x ∧ x * c = x ∧ y * x = c := by
    intro n
    obtain ⟨x, y, h1, h2, -, -, -, h6⟩ :=
      IsoIdemElem.exists_corner (seq hc hd h0 (n + 1)).property.2.1 hc (seq hc hd h0 (n + 1)).property.2.2.2.2.2.2.2.2.2
    exact ⟨x, y, h1, h2, h6⟩
  choose b a hb1 hb2 hab using hcorner
  exact eq_zero_of_orthogonal_family (e := e) hL hR (fun m n hmn => seq_orth hc hd h0 hmn) hb1
    hb2 hab

end Iteration

/-! ## Comparability inside `R(1-e) ⊕ R(1-f)` -/

section Comparability

open InternalCancellation

/-- A pair of mutually-generated cyclic left ideals `R z₁ ≅ R z₂` (via `z₁ w₁ = z₂`,
`z₂ w₂ = z₁`) lying outside a maximal partial isomorphism is zero (`eq_bot_of_maximal`). -/
theorem eq_zero_of_mutual {B₁ B₂ : Submodule R R} {G : Submodule R (R × R)}
    (hmax : Maximal (fun G' => IsPartialIso B₁ B₂ G') G) {z₁ z₂ w₁ w₂ : R}
    (h1 : z₁ * w₁ = z₂) (h2 : z₂ * w₂ = z₁)
    (hU : (Ideal.span {z₁} : Ideal R) ≤ B₁) (hV : (Ideal.span {z₂} : Ideal R) ≤ B₂)
    (hUd : Disjoint (Ideal.span {z₁} : Ideal R) (dom G))
    (hVc : Disjoint (Ideal.span {z₂} : Ideal R) (cod G)) : z₁ = 0 := by
  have hmap1 : ∀ x ∈ (Ideal.span {z₁} : Ideal R), x * w₁ ∈ (Ideal.span {z₂} : Ideal R) := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact Ideal.mem_span_singleton'.mpr ⟨r, by rw [mul_assoc, h1]⟩
  have hmap2 : ∀ x ∈ (Ideal.span {z₂} : Ideal R), x * w₂ ∈ (Ideal.span {z₁} : Ideal R) := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact Ideal.mem_span_singleton'.mpr ⟨r, by rw [mul_assoc, h2]⟩
  have hinv1 : ∀ x ∈ (Ideal.span {z₁} : Ideal R), x * w₁ * w₂ = x := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [mul_assoc, mul_assoc, ← mul_assoc z₁, h1, h2]
  have hinv2 : ∀ x ∈ (Ideal.span {z₂} : Ideal R), x * w₂ * w₁ = x := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [mul_assoc, mul_assoc, ← mul_assoc z₂, h2, h1]
  let ψ : (Ideal.span {z₁} : Ideal R) ≃ₗ[R] (Ideal.span {z₂} : Ideal R) :=
    { toFun := fun x => ⟨x * w₁, hmap1 x x.property⟩
      map_add' := fun x y => Subtype.ext (add_mul _ _ _)
      map_smul' := fun r x => Subtype.ext (by simp [smul_eq_mul, mul_assoc])
      invFun := fun y => ⟨y * w₂, hmap2 y y.property⟩
      left_inv := fun x => Subtype.ext (hinv1 x x.property)
      right_inv := fun y => Subtype.ext (hinv2 y y.property) }
  exact Ideal.span_singleton_eq_bot.mp (eq_bot_of_maximal hmax hU hV hUd hVc ψ)

/-- **Comparability + iteration.**  In a regular ring FI-injective on both sides, equivalent
idempotents `e ~ f` with `R(1-e) ∩ R(1-f) = 0` have equivalent complements. -/
theorem isoIdemElem_one_sub_of_disjoint (hreg : IsVonNeumannRegular R) (hL : P_108.left R)
    (hR : P_108.right R) {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : IsoIdemElem e f) (hdisj : ∀ x : R, x * (1 - e) = x → x * (1 - f) = x → x = 0) :
    IsoIdemElem (1 - e) (1 - f) := by
  set p := 1 - e with hpdef
  set q := 1 - f with hqdef
  have hp : IsIdempotentElem p := he.one_sub
  have hq : IsIdempotentElem q := hf.one_sub
  have memp : ∀ x, x ∈ (Ideal.span {p} : Ideal R) ↔ x * p = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self hp
  have memq : ∀ x, x ∈ (Ideal.span {q} : Ideal R) ↔ x * q = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self hq
  obtain ⟨G, hmax⟩ :=
    exists_maximal_isPartialIso (Ideal.span {p} : Submodule R R) (Ideal.span {q})
  have hGp : ∀ z ∈ G, z.1 * p = z.1 := fun z hz => (memp _).1 (hmax.1.le_prod hz).1
  have hGq : ∀ z ∈ G, z.2 * q = z.2 := fun z hz => (memq _).1 (hmax.1.le_prod hz).2
  -- extend `G` to right multiplication by `t ∈ pRq`
  have hΓ : Disjoint (G.map (LinearMap.fst R R R - LinearMap.snd R R R))
      (Ideal.span {q} : Ideal R) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨z, hz, rfl⟩ hzq
    simp only [LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hzq ⊢
    have h1 : (z.1 - z.2) * q = z.1 - z.2 := (memq _).1 hzq
    have h2 : z.1 * q = z.1 := by
      rw [sub_mul, hGq z hz] at h1
      simpa using h1
    have h3 : z.1 = 0 := hdisj _ (hGp z hz) h2
    rw [h3, hmax.1.fst z hz h3, sub_zero]
  obtain ⟨c₁, hc₁Γ, hc₁q⟩ :=
    FIInjective.exists_mul_of_disjoint hL hΓ (Submodule.fg_span_singleton q)
  have hΓ' : Disjoint (G.map (LinearMap.snd R R R - LinearMap.fst R R R))
      (Ideal.span {p} : Ideal R) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨z, hz, rfl⟩ hzp
    simp only [LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hzp ⊢
    have h1 : (z.2 - z.1) * p = z.2 - z.1 := (memp _).1 hzp
    have h2 : z.2 * p = z.2 := by
      rw [sub_mul, hGp z hz] at h1
      simpa using h1
    have h3 : z.2 = 0 := hdisj _ h2 (hGq z hz)
    rw [h3, hmax.1.snd z hz h3, sub_zero]
  obtain ⟨c₂, hc₂Γ, hc₂p⟩ :=
    FIInjective.exists_mul_of_disjoint hL hΓ' (Submodule.fg_span_singleton p)
  set t := p * c₁ * q with htdef
  set u := q * c₂ * p with hudef
  have ht : ∀ z ∈ G, z.1 * t = z.2 := by
    intro z hz
    have h1 : (z.1 - z.2) * c₁ = 0 := hc₁Γ _ ⟨z, hz, rfl⟩
    have h2 : z.2 * c₁ = z.2 := hc₁q _ ((memq _).2 (hGq z hz))
    have h3 : z.1 * c₁ = z.2 := by rw [sub_mul, h2, sub_eq_zero] at h1; exact h1
    rw [htdef, ← mul_assoc, ← mul_assoc, hGp z hz, h3, hGq z hz]
  have hu : ∀ z ∈ G, z.2 * u = z.1 := by
    intro z hz
    have h1 : (z.2 - z.1) * c₂ = 0 := hc₂Γ _ ⟨z, hz, rfl⟩
    have h2 : z.1 * c₂ = z.1 := hc₂p _ ((memp _).2 (hGp z hz))
    have h3 : z.2 * c₂ = z.1 := by rw [sub_mul, h2, sub_eq_zero] at h1; exact h1
    rw [hudef, ← mul_assoc, ← mul_assoc, hGq z hz, h3, hGp z hz]
  have hpt : p * t = t := by rw [htdef, ← mul_assoc, ← mul_assoc, hp.eq]
  have htq : t * q = t := by rw [htdef, mul_assoc, hq.eq]
  have hqu : q * u = u := by rw [hudef, ← mul_assoc, ← mul_assoc, hq.eq]
  have hup : u * p = u := by rw [hudef, mul_assoc, hp.eq]
  -- the fixed spaces are `R k` and `R k'`
  obtain ⟨k, hk, hpk, hkp, hkw, hkmax⟩ := exists_idem_ker hreg hp (w := p - t * u)
    (by rw [mul_sub, hp.eq, ← mul_assoc, hpt])
  obtain ⟨k', hk', hqk', hk'q, hk'w, hk'max⟩ := exists_idem_ker hreg hq (w := q - u * t)
    (by rw [mul_sub, hq.eq, ← mul_assoc, hqu])
  have hA : ∀ z ∈ G, z.1 * k = z.1 := fun z hz => hkmax _ (hGp z hz)
    (by rw [mul_sub, hGp z hz, ← mul_assoc, ht z hz, hu z hz, sub_self])
  have hA' : ∀ z ∈ G, z.2 * k' = z.2 := fun z hz => hk'max _ (hGq z hz)
    (by rw [mul_sub, hGq z hz, ← mul_assoc, hu z hz, ht z hz, sub_self])
  have hktu : k * t * u = k := by
    rw [mul_sub, hkp, sub_eq_zero, ← mul_assoc] at hkw; exact hkw.symm
  have hk'ut : k' * u * t = k' := by
    rw [mul_sub, hk'q, sub_eq_zero, ← mul_assoc] at hk'w; exact hk'w.symm
  have memk : ∀ x, x ∈ (Ideal.span {k} : Ideal R) ↔ x * k = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self hk
  have memk' : ∀ x, x ∈ (Ideal.span {k'} : Ideal R) ↔ x * k' = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self hk'
  -- maximality: `(k, k t) ∈ G` and `(k' u, k') ∈ G`
  have hkG : (k, k * t) ∈ G := by
    let G' : Submodule R (R × R) :=
      Submodule.map (LinearMap.prod LinearMap.id (LinearMap.mulRight R t))
        (Ideal.span {k} : Submodule R R)
    have hpi : IsPartialIso (Ideal.span {p} : Submodule R R) (Ideal.span {q}) G' := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        have hxk : x * k = x := (memk x).1 hx
        refine ⟨(memp x).2 ?_, (memq _).2 ?_⟩
        · rw [← hxk, mul_assoc, hkp]
        · change x * t * q = x * t
          rw [mul_assoc, htq]
      · rintro _ ⟨x, hx, rfl⟩ (h : x = 0)
        change x * t = 0
        rw [h, zero_mul]
      · rintro _ ⟨x, hx, rfl⟩ (h : x * t = 0)
        change x = 0
        have hxk : x * k = x := (memk x).1 hx
        calc x = x * k := hxk.symm
          _ = x * (k * t * u) := by rw [hktu]
          _ = (x * k) * t * u := by simp only [mul_assoc]
          _ = 0 := by rw [hxk, h, zero_mul]
    have hGG' : G ≤ G' := by
      intro z hz
      refine ⟨z.1, (memk _).2 (hA z hz), ?_⟩
      change (z.1, z.1 * t) = z
      rw [ht z hz]
    exact hmax.2 hpi hGG' ⟨k, Ideal.mem_span_singleton_self k, rfl⟩
  have hk'G : (k' * u, k') ∈ G := by
    let G' : Submodule R (R × R) :=
      Submodule.map (LinearMap.prod (LinearMap.mulRight R u) LinearMap.id)
        (Ideal.span {k'} : Submodule R R)
    have hpi : IsPartialIso (Ideal.span {p} : Submodule R R) (Ideal.span {q}) G' := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        have hyk : y * k' = y := (memk' y).1 hy
        refine ⟨(memp _).2 ?_, (memq y).2 ?_⟩
        · change y * u * p = y * u
          rw [mul_assoc, hup]
        · rw [← hyk, mul_assoc, hk'q]
      · rintro _ ⟨y, hy, rfl⟩ (h : y * u = 0)
        change y = 0
        have hyk : y * k' = y := (memk' y).1 hy
        calc y = y * k' := hyk.symm
          _ = y * (k' * u * t) := by rw [hk'ut]
          _ = (y * k') * u * t := by simp only [mul_assoc]
          _ = 0 := by rw [hyk, h, zero_mul]
      · rintro _ ⟨y, hy, rfl⟩ (h : y = 0)
        change y * u = 0
        rw [h, zero_mul]
    have hGG' : G ≤ G' := by
      intro z hz
      refine ⟨z.2, (memk' _).2 (hA' z hz), ?_⟩
      change (z.2 * u, z.2) = z
      rw [hu z hz]
    exact hmax.2 hpi hGG' ⟨k', Ideal.mem_span_singleton_self k', rfl⟩
  -- `k ~ k'`
  have hkk' : IsoIdemElem k k' := by
    have e1 : k * t * k' = k * t := hA' _ hkG
    have e2 : k' * u * k = k' * u := hA _ hk'G
    refine ⟨k * t, k' * u, ?_, ?_⟩
    · rw [← mul_assoc, e1, hktu]
    · rw [← mul_assoc, e2, hk'ut]
  -- the leftovers
  set p₀ := p - k with hp₀def
  set q₀ := q - k' with hq₀def
  have hp₀ : IsIdempotentElem p₀ := IsIdempotentElem.sub hk hp hkp hpk
  have hq₀ : IsIdempotentElem q₀ := IsIdempotentElem.sub hk' hq hk'q hqk'
  have hp₀p : p₀ * p = p₀ := by rw [hp₀def, sub_mul, hp.eq, hkp]
  have hq₀q : q₀ * q = q₀ := by rw [hq₀def, sub_mul, hq.eq, hk'q]
  have hdomG : ∀ x, x * p₀ = x → x ∈ dom G → x = 0 := by
    intro x hx hxG
    obtain ⟨y, hy⟩ := mem_dom.mp hxG
    have hxk : x * k = x := hA _ hy
    have hxp : x * p = x := by rw [← hx, mul_assoc, hp₀p]
    rw [← hx, hp₀def, mul_sub, hxp, hxk, sub_self]
  have hcodG : ∀ y, y * q₀ = y → y ∈ cod G → y = 0 := by
    intro y hy hyG
    obtain ⟨x, hx⟩ := mem_cod.mp hyG
    have hyk : y * k' = y := hA' _ hx
    have hyq : y * q = y := by rw [← hy, mul_assoc, hq₀q]
    rw [← hy, hq₀def, mul_sub, hyq, hyk, sub_self]
  have hdisjp : ∀ z : R, z * p₀ = z →
      Disjoint (Ideal.span {z} : Ideal R) (dom G) ∧ (Ideal.span {z} : Ideal R) ≤ Ideal.span {p} := by
    intro z hz
    have hle : (Ideal.span {z} : Ideal R) ≤ Ideal.span {p₀} :=
      (Ideal.span_singleton_le_iff_mem _).2 ((TauCeti.mem_span_singleton_iff_mul_eq_self hp₀).2 hz)
    refine ⟨Submodule.disjoint_def.2 fun x hx hxG => hdomG x
      ((TauCeti.mem_span_singleton_iff_mul_eq_self hp₀).1 (hle hx)) hxG, ?_⟩
    refine (Ideal.span_singleton_le_iff_mem _).2 ((memp z).2 ?_)
    rw [← hz, mul_assoc, hp₀p]
  have hdisjq : ∀ z : R, z * q₀ = z →
      Disjoint (Ideal.span {z} : Ideal R) (cod G) ∧ (Ideal.span {z} : Ideal R) ≤ Ideal.span {q} := by
    intro z hz
    have hle : (Ideal.span {z} : Ideal R) ≤ Ideal.span {q₀} :=
      (Ideal.span_singleton_le_iff_mem _).2 ((TauCeti.mem_span_singleton_iff_mul_eq_self hq₀).2 hz)
    refine ⟨Submodule.disjoint_def.2 fun x hx hxG => hcodG x
      ((TauCeti.mem_span_singleton_iff_mul_eq_self hq₀).1 (hle hx)) hxG, ?_⟩
    refine (Ideal.span_singleton_le_iff_mem _).2 ((memq z).2 ?_)
    rw [← hz, mul_assoc, hq₀q]
  -- `p₀ R q₀ = 0 = q₀ R p₀`
  have hcd : ∀ r, p₀ * r * q₀ = 0 := by
    intro r
    set x := p₀ * r * q₀ with hx
    have hxq : x * q₀ = x := by rw [hx, mul_assoc, hq₀.eq]
    have hpx : p₀ * x = x := by rw [hx, ← mul_assoc, ← mul_assoc, hp₀.eq]
    obtain ⟨v, hv⟩ := hreg x
    have hxv : x * (q₀ * v * p₀) * x = x := by
      rw [show x * (q₀ * v * p₀) * x = (x * q₀) * v * (p₀ * x) by noncomm_ring, hxq, hpx, ← hv]
    have h1 := hdisjp (x * (q₀ * v * p₀)) (by rw [mul_assoc x, mul_assoc (q₀ * v), hp₀.eq])
    have h2 := hdisjq x hxq
    have := eq_zero_of_mutual hmax (z₁ := x * (q₀ * v * p₀)) (z₂ := x) (w₁ := x)
      (w₂ := q₀ * v * p₀) hxv rfl h1.2 h2.2 h1.1 h2.1
    rw [← hxv, this, zero_mul]
  have hdc : ∀ r, q₀ * r * p₀ = 0 := by
    intro r
    set x := q₀ * r * p₀ with hx
    have hxp : x * p₀ = x := by rw [hx, mul_assoc, hp₀.eq]
    have hqx : q₀ * x = x := by rw [hx, ← mul_assoc, ← mul_assoc, hq₀.eq]
    obtain ⟨v, hv⟩ := hreg x
    have hxv : x * (p₀ * v * q₀) * x = x := by
      rw [show x * (p₀ * v * q₀) * x = (x * p₀) * v * (q₀ * x) by noncomm_ring, hxp, hqx, ← hv]
    have h1 := hdisjp x hxp
    have h2 := hdisjq (x * (p₀ * v * q₀)) (by rw [mul_assoc x, mul_assoc (p₀ * v), hq₀.eq])
    exact eq_zero_of_mutual hmax (z₁ := x) (z₂ := x * (p₀ * v * q₀)) (w₁ := p₀ * v * q₀)
      (w₂ := x) rfl hxv h1.2 h2.2 h1.1 h2.1
  -- `1 - p₀ = e + k ~ f + k' = 1 - q₀`
  have hep : e * p = 0 := by rw [hpdef, mul_sub, mul_one, he.eq, sub_self]
  have hpe : p * e = 0 := by rw [hpdef, sub_mul, one_mul, he.eq, sub_self]
  have hfq : f * q = 0 := by rw [hqdef, mul_sub, mul_one, hf.eq, sub_self]
  have hqf : q * f = 0 := by rw [hqdef, sub_mul, one_mul, hf.eq, sub_self]
  have hiso : IsoIdemElem (1 - p₀) (1 - q₀) := by
    have e1 : 1 - p₀ = e + k := by rw [hp₀def, hpdef]; abel
    have e2 : 1 - q₀ = f + k' := by rw [hq₀def, hqdef]; abel
    rw [e1, e2]
    refine IsoIdemElem.add he hk hf hk' ?_ ?_ ?_ ?_ hef hkk'
    · rw [← hpk, ← mul_assoc, hep, zero_mul]
    · rw [← hkp, mul_assoc, hpe, mul_zero]
    · rw [← hqk', ← mul_assoc, hfq, zero_mul]
    · rw [← hk'q, mul_assoc, hqf, mul_zero]
  have hp00 : p₀ = 0 := eq_zero_of_strongly_orthogonal hL hR hp₀ hq₀ hcd hdc hiso
  have hq00 : q₀ = 0 := eq_zero_of_strongly_orthogonal hL hR hq₀ hp₀ hdc hcd hiso.symm
  have hpk' : p = k := sub_eq_zero.mp hp00
  have hqk'' : q = k' := sub_eq_zero.mp hq00
  rw [hpk', hqk'']
  exact hkk'

end Comparability

/-! ## Internal cancellation and unit regularity -/

section Cancellation

/-- **Internal cancellation**: in a regular ring FI-injective on both sides, equivalent
idempotents have equivalent complements.  Split off `R(1-e) ∩ R(1-f) = R g` and apply
`isoIdemElem_one_sub_of_disjoint` to the rest. -/
theorem isoIdemElem_one_sub (hreg : IsVonNeumannRegular R) (hL : P_108.left R)
    (hR : P_108.right R) {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : IsoIdemElem e f) : IsoIdemElem (1 - e) (1 - f) := by
  set p := 1 - e with hpdef
  set q := 1 - f with hqdef
  have hp : IsIdempotentElem p := he.one_sub
  have hq : IsIdempotentElem q := hf.one_sub
  obtain ⟨g, hg, hpg, hgp, hgw, hgmax⟩ := exists_idem_ker hreg hp (w := p * (1 - q))
    (by rw [← mul_assoc, hp.eq])
  have hgq : g * q = g := by
    rw [← mul_assoc, hgp, mul_sub, mul_one, sub_eq_zero] at hgw
    exact hgw.symm
  set g₂ := q * g with hg₂def
  have hg₂ : IsIdempotentElem g₂ := by
    change q * g * (q * g) = q * g
    rw [show q * g * (q * g) = q * (g * q) * g by noncomm_ring, hgq, mul_assoc, hg.eq]
  have hqg₂ : q * g₂ = g₂ := by rw [hg₂def, ← mul_assoc, hq.eq]
  have hg₂q : g₂ * q = g₂ := by rw [hg₂def, mul_assoc, hgq]
  have hgg₂ : IsoIdemElem g g₂ := ⟨g, q * g, by rw [← mul_assoc, hgq, hg.eq], by
    rw [mul_assoc, hg.eq]⟩
  have hep : e * p = 0 := by rw [hpdef, mul_sub, mul_one, he.eq, sub_self]
  have hpe : p * e = 0 := by rw [hpdef, sub_mul, one_mul, he.eq, sub_self]
  have hfq : f * q = 0 := by rw [hqdef, mul_sub, mul_one, hf.eq, sub_self]
  have hqf : q * f = 0 := by rw [hqdef, sub_mul, one_mul, hf.eq, sub_self]
  have heg : e * g = 0 := by rw [← hpg, ← mul_assoc, hep, zero_mul]
  have hge : g * e = 0 := by rw [← hgp, mul_assoc, hpe, mul_zero]
  have hfg₂ : f * g₂ = 0 := by rw [← hqg₂, ← mul_assoc, hfq, zero_mul]
  have hg₂f : g₂ * f = 0 := by rw [← hg₂q, mul_assoc, hqf, mul_zero]
  have he' : IsIdempotentElem (e + g) := by
    change (e + g) * (e + g) = e + g
    rw [add_mul, mul_add, mul_add, he.eq, hg.eq, heg, hge]; abel
  have hf' : IsIdempotentElem (f + g₂) := by
    change (f + g₂) * (f + g₂) = f + g₂
    rw [add_mul, mul_add, mul_add, hf.eq, hg₂.eq, hfg₂, hg₂f]; abel
  have hiso' : IsoIdemElem (e + g) (f + g₂) :=
    IsoIdemElem.add he hg hf hg₂ heg hge hfg₂ hg₂f hef hgg₂
  have e1 : 1 - (e + g) = p - g := by rw [hpdef]; abel
  have e2 : 1 - (f + g₂) = q - g₂ := by rw [hqdef]; abel
  have hrest : IsoIdemElem (p - g) (q - g₂) := by
    rw [← e1, ← e2]
    refine isoIdemElem_one_sub_of_disjoint hreg hL hR he' hf' hiso' fun x hx1 hx2 => ?_
    rw [e1] at hx1
    rw [e2] at hx2
    have hxp : x * p = x := by
      rw [← hx1, mul_assoc, sub_mul, hp.eq, hgp]
    have hxq : x * q = x := by
      rw [← hx2, mul_assoc, sub_mul, hq.eq, hg₂q]
    have hxg : x * g = 0 := by
      rw [← hx1, mul_assoc, sub_mul, hpg, hg.eq, sub_self, mul_zero]
    have hxg' : x * g = x := hgmax x hxp (by rw [← mul_assoc, hxp, mul_sub, mul_one, hxq,
      sub_self])
    rw [← hxg', hxg]
  have hpg' : IsIdempotentElem (p - g) := IsIdempotentElem.sub hg hp hgp hpg
  have hqg' : IsIdempotentElem (q - g₂) := IsIdempotentElem.sub hg₂ hq hg₂q hqg₂
  have := IsoIdemElem.add hg hpg' hg₂ hqg'
    (by rw [mul_sub, hgp, hg.eq, sub_self]) (by rw [sub_mul, hpg, hg.eq, sub_self])
    (by rw [mul_sub, hg₂q, hg₂.eq, sub_self]) (by rw [sub_mul, hqg₂, hg₂.eq, sub_self])
    hgg₂ hrest
  simpa using this

/-- **A von Neumann regular ring that is FI-injective on both sides is unit-regular.** -/
theorem isUnitRegular (hreg : IsVonNeumannRegular R) (hL : P_108.left R) (hR : P_108.right R)
    (x : R) : ∃ u : Rˣ, x = x * u * x := by
  obtain ⟨y, hy⟩ := hreg x
  set x' := y * x * y with hx'
  have h1 : x * x' * x = x := by
    rw [hx']
    calc x * (y * x * y) * x = (x * y * x) * y * x := by noncomm_ring
      _ = x := by rw [← hy, ← hy]
  have h2 : x' * x * x' = x' := by
    rw [hx']
    calc y * x * y * x * (y * x * y) = y * (x * y * x) * y * x * y := by noncomm_ring
      _ = y * x * y := by
        rw [← hy, show y * x * y * x * y = y * (x * y * x) * y by noncomm_ring, ← hy]
  have hp : IsIdempotentElem (x * x') := by
    change x * x' * (x * x') = x * x'
    rw [← mul_assoc, h1]
  have hq : IsIdempotentElem (x' * x) := by
    change x' * x * (x' * x) = x' * x
    rw [← mul_assoc, h2]
  obtain ⟨u, hu⟩ := exists_unit_of_isoIdemElem_one_sub h1 h2
    (isoIdemElem_one_sub hreg hL hR hp hq ⟨x, x', rfl, rfl⟩)
  exact ⟨u, hu.symm⟩

end Cancellation

end FIRegularUnitRegular

end DartLean
