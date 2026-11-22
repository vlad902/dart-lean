module

public import DartLean.RingProperties.P_40.Def
public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.Regular.StablyFiniteLifting

@[expose] public section

universe u

namespace DartLean

/-! # `T_100855` — Abelian ∧ I₀ ⟹ stably finite

**Proof.**  Let `R` be Abelian and `I₀`, `T = R ⧸ J(R)`.
1. *`T` has no nonzero square-zero elements.*  If `w² ∈ J`, `w ∉ J`, then `I₀` gives a nonzero
   idempotent `e = r w`, central since `R` is Abelian; `e w = r w² ∈ J`, so `e = e² = r (e w) ∈ J`,
   impossible for a nonzero idempotent.  Hence idempotents of `T` are central
   (`(ex - exe)² = 0`).
2. *`T` is "pointwise locally invertible"* (property `Q` below): every idempotent is central, and
   every `x ≠ 0` has `r` with `r x` a nonzero idempotent (`I₀` applied to `R x ⊄ J`).
   `Q` passes to the factor ring `T ⧸ (1 - e)T ≅ eT` of a central idempotent `e`, and there
   `x̄` becomes a unit when `e = r x` (`r̄ x̄ = 1`, and a ring with central idempotents is
   Dedekind-finite).
3. *Rings with `Q` are stably finite*, by induction on `n`.  Let `A B = 1` in `Mₙ₊₁(T)` and suppose
   an entry `d` of `B A - 1` is nonzero.  Pass to `T₁ = T ⧸ (1 - e)T` where `d` is a unit.  Some
   entry `a` of the last row of `A` is nonzero in `T₁` (the last row of `A B = 1` is nonzero);
   pass to `T₂ = T₁ ⧸ (1 - e')T₁` where `a` is a unit.  After a column swap `a` is a pivot, and the
   Schur complement reduction (`L A U = diag(S, a)`, induction hypothesis on `S`) gives `B A = 1`
   over `T₂`, contradicting that the image of `d` is a unit of the nonzero ring `T₂`.
4. Stable finiteness lifts from `R ⧸ J(R)` to `R` (`isStablyFiniteRing_of_forall_isMaximal`).

The proof uses only "`R ⧸ J(R)` has no nonzero square-zero elements ∧ `I₀`" from Abelian.  The
finite pivoting argument replaces a Pierce-sheaf/Baire-category argument (embedding countable
subrings of `R ⧸ J(R)` in products of division rings).  Our own argument: no statement was found
in DaRT's publications or the held `I₀`/semipotent papers.
-/

namespace T100855

open Matrix

/-- Every idempotent is central, and every nonzero `x` has `r` with `r * x` a nonzero idempotent. -/
def Q (T : Type*) [Ring T] : Prop :=
  (∀ e : T, IsIdempotentElem e → ∀ x : T, e * x = x * e) ∧
    ∀ x : T, x ≠ 0 → ∃ r : T, IsIdempotentElem (r * x) ∧ r * x ≠ 0

section Generic

variable {T : Type u} [Ring T]

/-- A ring whose idempotents are central is Dedekind-finite. -/
theorem mul_eq_one_of_mul_eq_one (hQ : Q T) {a b : T} (h : b * a = 1) : a * b = 1 := by
  have hf : IsIdempotentElem (a * b) := by
    change a * b * (a * b) = a * b
    rw [mul_assoc, ← mul_assoc b, h, one_mul]
  have hg := hf.one_sub
  have h1 : (1 - a * b) * a = 0 := by rw [sub_mul, one_mul, mul_assoc, h, mul_one, sub_self]
  have h2 : 1 - a * b = 0 := by
    calc 1 - a * b = (1 - a * b) * (b * a) := by rw [h, mul_one]
      _ = b * ((1 - a * b) * a) := by rw [← mul_assoc, hQ.1 _ hg b, mul_assoc]
      _ = 0 := by rw [h1, mul_zero]
  exact (sub_eq_zero.mp h2).symm

theorem mem_span_iff (hQ : Q T) {e : T} (he : IsIdempotentElem e) (x : T) :
    x ∈ Ideal.span {1 - e} ↔ e * x = 0 := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    rw [← mul_assoc, hQ.1 e he a, mul_assoc, mul_sub, mul_one, he.eq, sub_self, mul_zero]
  · intro h
    refine ⟨x, ?_⟩
    rw [mul_sub, mul_one, ← hQ.1 e he x, h, sub_zero]

theorem isTwoSided_span (hQ : Q T) {e : T} (he : IsIdempotentElem e) :
    (Ideal.span {1 - e}).IsTwoSided := by
  refine ⟨fun b ha => ?_⟩
  rw [mem_span_iff hQ he] at ha ⊢
  rw [← mul_assoc, ha, zero_mul]

theorem mk_eq_zero_iff (hQ : Q T) {e : T} (he : IsIdempotentElem e)
    [(Ideal.span {1 - e}).IsTwoSided] (x : T) :
    Ideal.Quotient.mk (Ideal.span {1 - e}) x = 0 ↔ e * x = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_iff hQ he]

theorem mk_self (hQ : Q T) {e : T} (he : IsIdempotentElem e)
    [(Ideal.span {1 - e}).IsTwoSided] :
    Ideal.Quotient.mk (Ideal.span {1 - e}) e = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {1 - e})), ← map_sub,
    mk_eq_zero_iff hQ he, mul_sub, mul_one, he.eq, sub_self]

/-- `Q` passes to `T ⧸ (1 - e)T` for an idempotent `e`. -/
theorem Q_quotient (hQ : Q T) {e : T} (he : IsIdempotentElem e)
    [(Ideal.span {1 - e}).IsTwoSided] : Q (T ⧸ Ideal.span {1 - e}) := by
  set π := Ideal.Quotient.mk (Ideal.span {1 - e})
  have hπe : π e = 1 := mk_self hQ he
  have hlift : ∀ y : T ⧸ Ideal.span {1 - e}, ∃ z : T, π z = y ∧ e * z = z := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨e * z, by rw [map_mul, hπe, one_mul], by rw [← mul_assoc, he.eq]⟩
  constructor
  · intro y hy x
    obtain ⟨z, rfl, hz⟩ := hlift y
    -- `e * z` is idempotent in `T`
    have hzz : π (z * z - z) = 0 := by rw [map_sub, map_mul, hy.eq, sub_self]
    rw [mk_eq_zero_iff hQ he, mul_sub, ← mul_assoc, hz, sub_eq_zero] at hzz
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, ← map_mul, hQ.1 z hzz w]
  · intro y hy
    obtain ⟨z, rfl, hz⟩ := hlift y
    have hz0 : z ≠ 0 := by rintro rfl; exact hy (map_zero _)
    obtain ⟨r, hr, hr0⟩ := hQ.2 z hz0
    refine ⟨π r, by rw [← map_mul]; exact hr.map π, ?_⟩
    rw [← map_mul, Ne, mk_eq_zero_iff hQ he, ← mul_assoc, hQ.1 e he r, mul_assoc, hz]
    exact hr0

/-- **Making a nonzero element a unit.**  For `x ≠ 0` there is an idempotent `e` with
`T ⧸ (1 - e)T` nontrivial, satisfying `Q`, and `x` a unit there. -/
theorem exists_quotient_isUnit (hQ : Q T) {x : T} (hx : x ≠ 0) :
    ∃ (e : T) (_ : IsIdempotentElem e) (_ : (Ideal.span {1 - e}).IsTwoSided),
      Nontrivial (T ⧸ Ideal.span {1 - e}) ∧ Q (T ⧸ Ideal.span {1 - e}) ∧
      IsUnit (Ideal.Quotient.mk (Ideal.span {1 - e}) x) := by
  obtain ⟨r, hr, hr0⟩ := hQ.2 x hx
  have := isTwoSided_span hQ hr
  refine ⟨r * x, hr, this, ?_, Q_quotient hQ hr, ?_⟩
  · refine ⟨⟨0, 1, fun h => hr0 ?_⟩⟩
    have h' : Ideal.Quotient.mk (Ideal.span {1 - r * x}) 1 = 0 := by rw [map_one]; exact h.symm
    rwa [mk_eq_zero_iff hQ hr, mul_one] at h'
  · have hQ' := Q_quotient hQ hr
    have hl : Ideal.Quotient.mk (Ideal.span {1 - r * x}) r *
        Ideal.Quotient.mk (Ideal.span {1 - r * x}) x = 1 := by
      rw [← map_mul, mk_self hQ hr]
    exact ⟨⟨_, _, mul_eq_one_of_mul_eq_one hQ' hl, hl⟩, rfl⟩

/-- **Pivot step.**  If `Mₙ(T)` is Dedekind-finite and `A B = 1` in `M_{n+1}(T)` (indexed by
`Fin n ⊕ Fin 1`) with a unit in the corner, then `B A = 1`. -/
theorem pivot {n : ℕ} (ih : ∀ A B : Matrix (Fin n) (Fin n) T, A * B = 1 → B * A = 1)
    (A B : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) T) (hAB : A * B = 1)
    (hu : IsUnit (A (Sum.inr 0) (Sum.inr 0))) : B * A = 1 := by
  obtain ⟨u, hu⟩ := hu
  set a := A.toBlocks₁₁
  set b := A.toBlocks₁₂
  set c := A.toBlocks₂₁
  set d := A.toBlocks₂₂
  let d' : Matrix (Fin 1) (Fin 1) T := fun _ _ => ↑u⁻¹
  have hd : ∀ i j, d i j = ↑u := by
    intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact hu.symm
  have hdd' : d * d' = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [Matrix.mul_apply, Fin.sum_univ_one, hd, Matrix.one_apply_eq]; exact u.mul_inv
  have hd'd : d' * d = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [Matrix.mul_apply, Fin.sum_univ_one, hd, Matrix.one_apply_eq]; exact u.inv_mul
  have hA : A = fromBlocks a b c d := (fromBlocks_toBlocks A).symm
  let L : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) T := fromBlocks 1 (-(b * d')) 0 1
  let L' : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) T := fromBlocks 1 (b * d') 0 1
  let U : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) T := fromBlocks 1 0 (-(d' * c)) 1
  let U' : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) T := fromBlocks 1 0 (d' * c) 1
  have hLL' : L * L' = 1 := by
    simp only [L, L', fromBlocks_multiply, ← fromBlocks_one]; simp
  have hL'L : L' * L = 1 := by
    simp only [L, L', fromBlocks_multiply, ← fromBlocks_one]; simp
  have hUU' : U * U' = 1 := by
    simp only [U, U', fromBlocks_multiply, ← fromBlocks_one]; simp
  have hU'U : U' * U = 1 := by
    simp only [U, U', fromBlocks_multiply, ← fromBlocks_one]; simp
  set S := a - b * d' * c
  have hΔ : L * A * U = fromBlocks S 0 0 d := by
    rw [hA]
    simp only [L, U, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, add_zero,
      zero_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hd'd, ← Matrix.mul_assoc d d',
      hdd', S, add_neg_cancel, Matrix.zero_mul, neg_zero, add_zero, sub_eq_add_neg]
  set C := U' * B * L'
  have hΔC : fromBlocks S 0 0 d * C = 1 := by
    rw [← hΔ]
    calc L * A * U * (U' * B * L') = L * A * (U * U') * B * L' := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU', Matrix.mul_one, Matrix.mul_assoc L, hAB, Matrix.mul_one, hLL']
  rw [← fromBlocks_toBlocks C, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hΔC
  simp only [Matrix.zero_mul, add_zero, zero_add] at hΔC
  obtain ⟨hp, hq, hr, hs⟩ := hΔC
  have hpS : C.toBlocks₁₁ * S = 1 := ih _ _ hp
  have hq0 : C.toBlocks₁₂ = 0 := by
    rw [← Matrix.one_mul C.toBlocks₁₂, ← hpS, Matrix.mul_assoc, hq, Matrix.mul_zero]
  have hr0 : C.toBlocks₂₁ = 0 := by
    rw [← Matrix.one_mul C.toBlocks₂₁, ← hd'd, Matrix.mul_assoc, hr, Matrix.mul_zero]
  have hsd : C.toBlocks₂₂ * d = 1 := by
    have : C.toBlocks₂₂ = d' := by
      rw [← Matrix.one_mul C.toBlocks₂₂, ← hd'd, Matrix.mul_assoc, hs, Matrix.mul_one]
    rw [this, hd'd]
  have hCΔ : C * fromBlocks S 0 0 d = 1 := by
    rw [← fromBlocks_toBlocks C, fromBlocks_multiply, hq0, hr0, hpS, hsd, ← fromBlocks_one]
    simp
  have hB : B = U * C * L := by
    simp only [C, Matrix.mul_assoc, hL'L, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hA' : A = L' * fromBlocks S 0 0 d * U' := by
    rw [← hΔ]
    simp only [Matrix.mul_assoc, hUU', Matrix.mul_one]
    rw [← Matrix.mul_assoc, hL'L, Matrix.one_mul]
  rw [hB, hA']
  calc U * C * L * (L' * fromBlocks S 0 0 d * U')
      = U * C * (L * L') * fromBlocks S 0 0 d * U' := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hLL', Matrix.mul_one, Matrix.mul_assoc U C, hCΔ, Matrix.mul_one, hUU']

/-- **Rings with `Q` have Dedekind-finite `n × n` matrix rings**, by induction on `n`. -/
theorem mul_eq_one_comm (n : ℕ) : ∀ (T : Type u) [Ring T], Q T →
    ∀ A B : Matrix (Fin n) (Fin n) T, A * B = 1 → B * A = 1 := by
  induction n with
  | zero => intro T _ _ A B _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro T _ hQ A₀ B₀ hAB₀
    -- reindex to `Fin n ⊕ Fin 1`
    let σ : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    suffices key : ∀ A B : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) T, A * B = 1 → B * A = 1 by
      have h := key (A₀.submatrix σ σ) (B₀.submatrix σ σ)
        (by rw [submatrix_mul_equiv, hAB₀, submatrix_one_equiv])
      rw [submatrix_mul_equiv] at h
      have h' := congrArg (fun M => M.submatrix σ.symm σ.symm) h
      simpa [submatrix_submatrix] using h'
    intro A B hAB
    by_contra hne
    obtain ⟨i, j, hij⟩ : ∃ i j, (B * A) i j - (1 : Matrix _ _ T) i j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (Matrix.ext fun i j => sub_eq_zero.mp (hc i j))
    -- make the defect entry a unit
    obtain ⟨e₁, he₁, _, hnt₁, hQ₁, hu₁⟩ := exists_quotient_isUnit hQ hij
    set f₁ := Ideal.Quotient.mk (Ideal.span {1 - e₁})
    have hAB₁ : f₁.mapMatrix A * f₁.mapMatrix B = 1 := by rw [← map_mul, hAB, map_one]
    -- some entry of the last row of `A` is nonzero
    obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ,
        f₁.mapMatrix A (Sum.inr 0) k * f₁.mapMatrix B k (Sum.inr 0) ≠ 0 := by
      apply Finset.exists_ne_zero_of_sum_ne_zero
      have := congrFun (congrFun hAB₁ (Sum.inr 0)) (Sum.inr 0)
      rw [Matrix.mul_apply] at this
      rw [this, Matrix.one_apply_eq]
      exact one_ne_zero
    have hk' : f₁.mapMatrix A (Sum.inr 0) k ≠ 0 := left_ne_zero_of_mul hk
    obtain ⟨e₂, he₂, _, hnt₂, hQ₂, hu₂⟩ := exists_quotient_isUnit hQ₁ hk'
    set f₂ := Ideal.Quotient.mk (Ideal.span {1 - e₂})
    set F := f₂.comp f₁
    have hAB₂ : F.mapMatrix A * F.mapMatrix B = 1 := by rw [← map_mul, hAB, map_one]
    -- swap column `k` into the corner
    let τ := Equiv.swap k (Sum.inr (0 : Fin 1) : Fin n ⊕ Fin 1)
    have hAB₃ : (F.mapMatrix A).submatrix id τ * (F.mapMatrix B).submatrix τ id = 1 := by
      rw [submatrix_mul_equiv, submatrix_id_id, hAB₂]
    have hcorner : IsUnit ((F.mapMatrix A).submatrix id τ (Sum.inr 0) (Sum.inr 0)) := by
      simp only [submatrix_apply, id, τ, Equiv.swap_apply_right]
      exact hu₂
    have hBA₃ := pivot (ih _ hQ₂) _ _ hAB₃ hcorner
    rw [show (F.mapMatrix B).submatrix τ id * (F.mapMatrix A).submatrix id τ =
      (F.mapMatrix B * F.mapMatrix A).submatrix τ τ from
        submatrix_mul_equiv _ _ _ (Equiv.refl _) _] at hBA₃
    have hBA₂ : F.mapMatrix B * F.mapMatrix A = 1 := by
      have h' := congrArg (fun M => M.submatrix τ.symm τ.symm) hBA₃
      simpa [submatrix_submatrix] using h'
    have hzero : F ((B * A) i j - (1 : Matrix _ _ T) i j) = 0 := by
      have h1 := congrFun (congrFun hBA₂ i) j
      rw [← map_mul] at h1
      rw [map_sub]
      have h2 : F ((B * A) i j) = (F.mapMatrix (B * A)) i j := rfl
      have h3 : F ((1 : Matrix _ _ T) i j) = (F.mapMatrix (1 : Matrix _ _ T)) i j := rfl
      rw [h2, h3, h1, map_one, sub_self]
    have hunit : IsUnit (F ((B * A) i j - (1 : Matrix _ _ T) i j)) := hu₁.map f₂
    exact hunit.ne_zero hzero

end Generic

section Jacobson

variable {R : Type u} [Ring R]

/-- A nonzero idempotent is not in the Jacobson radical. -/
theorem eq_zero_of_mem_jacobson {e : R} (he : IsIdempotentElem e) (hJ : e ∈ Ring.jacobson R) :
    e = 0 := by
  have h := eq_one_of_isIdempotentElem_of_sub_one_mem_jacobson he.one_sub (by
    rw [sub_sub_cancel_left]; exact (Ring.jacobson R).neg_mem hJ)
  rwa [sub_eq_self] at h

/-- `I₀`: every `x ∉ J(R)` has `r` with `r * x` a nonzero idempotent. -/
theorem exists_idempotent (h48 : P_48 R) {x : R} (hx : x ∉ Ring.jacobson R) :
    ∃ r : R, IsIdempotentElem (r * x) ∧ r * x ≠ 0 := by
  obtain ⟨e, he, hidem, hne⟩ := h48 (Ideal.span {x}) (fun h => hx (h (Ideal.mem_span_singleton_self x)))
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp he
  exact ⟨r, hidem, hne⟩

/-- **Abelian ∧ `I₀`: `R ⧸ J(R)` has no nonzero square-zero elements.** -/
theorem eq_zero_of_sq (h40 : P_40 R) (h48 : P_48 R) (w : R ⧸ Ring.jacobson R) (hw : w * w = 0) :
    w = 0 := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hw
  rw [Ideal.Quotient.eq_zero_iff_mem]
  by_contra hwJ
  obtain ⟨r, hr, hr0⟩ := exists_idempotent h48 hwJ
  apply hr0
  apply eq_zero_of_mem_jacobson hr
  have hew : r * w * w ∈ Ring.jacobson R := by
    rw [mul_assoc]; exact (Ring.jacobson R).mul_mem_left r hw
  have : r * w = r * (r * w * w) := by
    calc r * w = (r * w) * (r * w) := hr.eq.symm
      _ = r * ((r * w) * w) := by rw [← mul_assoc (r * w) r w, h40 _ hr r, mul_assoc]
  rw [this]
  exact (Ring.jacobson R).mul_mem_left r hew

/-- **Abelian ∧ `I₀` ⟹ `R ⧸ J(R)` has property `Q`.** -/
theorem Q_quotient_jacobson (h40 : P_40 R) (h48 : P_48 R) : Q (R ⧸ Ring.jacobson R) := by
  have hsq := eq_zero_of_sq h40 h48
  constructor
  · intro e he x
    have hze : (e * x - e * x * e) * e = 0 := by
      rw [sub_mul, mul_assoc (e * x) e e, he.eq, sub_self]
    have hew : e * (x * e - e * x * e) = 0 := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, he.eq, sub_self]
    have h1 : e * x - e * x * e = 0 := by
      apply hsq
      calc (e * x - e * x * e) * (e * x - e * x * e)
          = (e * x - e * x * e) * e * x - (e * x - e * x * e) * e * x * e := by noncomm_ring
        _ = 0 := by rw [hze]; simp
    have h2 : x * e - e * x * e = 0 := by
      apply hsq
      calc (x * e - e * x * e) * (x * e - e * x * e)
          = (x - e * x) * (e * (x * e - e * x * e)) := by noncomm_ring
        _ = 0 := by rw [hew, mul_zero]
    rw [sub_eq_zero] at h1 h2
    rw [h1, h2]
  · intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hxJ : x ∉ Ring.jacobson R := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    obtain ⟨r, hr, hr0⟩ := exists_idempotent h48 hxJ
    refine ⟨Ideal.Quotient.mk _ r, by rw [← map_mul]; exact hr.map _, ?_⟩
    rw [← map_mul, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact fun h => hr0 (eq_zero_of_mem_jacobson hr h)

end Jacobson

end T100855

open T100855

variable {R : Type u} [Ring R]

/-- **T_100855** (`T_100855/LOG.yaml`, `0:40 ∧ 0:48 ⟹ 0:42`): *Abelian ∧ `I₀` ⟹ stably finite.* -/
@[dart_ring_theorem]
theorem T_100855 : P_40 R ∧ P_48 R → P_42 R := by
  rintro ⟨h40, h48⟩
  have hQ := Q_quotient_jacobson h40 h48
  refine isStablyFiniteRing_of_forall_isMaximal fun M hM => ⟨Ring.jacobson R, inferInstance,
    Ring.jacobson_le_of_isMaximal M, ⟨fun n => ⟨fun {A B} h => ?_⟩⟩⟩
  exact mul_eq_one_comm n _ hQ A B h

end DartLean
