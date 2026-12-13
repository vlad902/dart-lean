module

public import DartLean.Slop.Matrix.JacobsonMatrixUnits
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Regular.ExchangeMaximalBadIdeal
public import DartLean.Slop.RingProperties.P_47.Meta
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # Exchange rings of bounded index

A quotient matrix-unit system gives a nilpotent shift upstairs by lifting only its
orthogonal diagonal and the entries on one superdiagonal. This supplies the bounded
matrix-unit hypothesis in the existing semisimplicity criterion.
-/

namespace DartLean.ExchangeBoundedIndex

variable {R S : Type*} [Ring R] [Ring S]

private theorem lift_in_corner (hex : IsExchange R) (φ : R →+* S) (hφ : Function.Surjective φ)
    {u : R} (hu : IsIdempotentElem u) {d : S} (hd : IsIdempotentElem d)
    (hdu : d * φ u = d) (hud : φ u * d = d) :
    ∃ e : R, IsIdempotentElem e ∧ u * e = e ∧ e * u = e ∧ φ e = d := by
  obtain ⟨a, ha⟩ := hφ d
  let x : hu.Corner := Corner.projAddHom hu a
  obtain ⟨f, hf, y, hy⟩ := ExchangeElem.isSuitableElem_of_isExchange (MP_7_P_47 hu hex) x
  have hx : φ x.val = d := by
    change φ (u * a * u) = d
    rw [map_mul, map_mul, ha, hud, hdu]
  have hy' : f.val - x.val = y.val * (x.val - x.val * x.val) := congrArg Subtype.val hy
  have hm := congrArg φ hy'
  simp only [map_sub, map_mul, hx, hd.eq, sub_self, mul_zero] at hm
  exact ⟨f.val, congrArg Subtype.val hf.eq, Corner.mul_val hu f, Corner.val_mul hu f,
    sub_eq_zero.mp hm⟩

private theorem lift_orthogonal (hex : IsExchange R) (φ : R →+* S)
    (hφ : Function.Surjective φ) {n : ℕ} (d : Fin n → S) (hd : OrthogonalIdempotents d)
    {u : R} (hu : IsIdempotentElem u)
    (hdu : ∀ i, d i * φ u = d i) (hud : ∀ i, φ u * d i = d i) :
    ∃ e : Fin n → R, OrthogonalIdempotents e ∧ (∀ i, φ (e i) = d i) ∧
      (∀ i, u * e i = e i) ∧ ∀ i, e i * u = e i := by
  induction n generalizing u with
  | zero => exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩,
      (fun i => i.elim0), (fun i => i.elim0), (fun i => i.elim0)⟩
  | succ n ih =>
    obtain ⟨f, hf, huf, hfu, hfm⟩ := lift_in_corner hex φ hφ hu (hd.idem 0) (hdu 0) (hud 0)
    have huf' : IsIdempotentElem (u - f) := by
      change (u - f) * (u - f) = u - f
      simp only [sub_mul, mul_sub, hu.eq, hf.eq, huf, hfu, sub_self, sub_zero]
    obtain ⟨g, hg, hgm, hlg, hrg⟩ := ih (fun i => d i.succ)
      ⟨fun i => hd.idem _, fun _ _ h => hd.ortho (Fin.succ_injective _ |>.ne h)⟩ huf'
      (fun i => by rw [map_sub, mul_sub, hdu, hfm, hd.ortho (Fin.succ_ne_zero i), sub_zero])
      (fun i => by rw [map_sub, sub_mul, hud, hfm, hd.ortho (Fin.succ_ne_zero i).symm, sub_zero])
    have hfg (i : Fin n) : f * g i = 0 := by
      rw [← hlg i, ← mul_assoc, mul_sub, hfu, hf.eq, sub_self, zero_mul]
    have hgf (i : Fin n) : g i * f = 0 := by
      rw [← hrg i, mul_assoc, sub_mul, huf, hf.eq, sub_self, mul_zero]
    refine ⟨Fin.cons f g, ⟨Fin.cases hf hg.idem, ?_⟩, Fin.cases hfm hgm,
      Fin.cases huf (fun i => ?_), Fin.cases hfu (fun i => ?_)⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · exact Fin.cases (fun h => (h rfl).elim) (fun j' _ => hfg j') j
      · exact Fin.cases (fun _ => hgf i') (fun j' h => hg.ortho (fun h' => h (congrArg Fin.succ h'))) j
    · change u * g i = g i
      rw [← hlg i, ← mul_assoc, mul_sub, hu.eq, huf]
    · change g i * u = g i
      rw [← hrg i, mul_assoc, sub_mul, hu.eq, hfu]

private theorem forbid_system (hex : IsExchange R) (φ : R →+* S)
    (hφ : Function.Surjective φ) {n : ℕ} (hbound : ∀ a : R, IsNilpotent a → a ^ n = 0)
    (σ : JacobsonMU.Sys S (Fin (n + 1))) : False := by
  classical
  let d : Fin (n + 1) → S := fun i => σ.c i * σ.r i
  have hd : OrthogonalIdempotents d := by
    constructor
    · intro i
      change d i * d i = d i
      dsimp [d]
      rw [mul_assoc, ← mul_assoc (σ.r i), σ.r_c_self, σ.h_r]
    · intro i j hij
      dsimp [d]
      rw [mul_assoc, ← mul_assoc (σ.r i), σ.r_c_ne hij, zero_mul, mul_zero]
  obtain ⟨e, he, hem, -, -⟩ := lift_orthogonal hex φ hφ d hd IsIdempotentElem.one
    (by simp) (by simp)
  choose a ha using fun i : Fin n => hφ (σ.c i.castSucc * σ.r i.succ)
  let t (i : Fin n) : R := e i.castSucc * a i * e i.succ
  let z : R := ∑ i, t i
  have htm (i : Fin n) : φ (t i) = σ.c i.castSucc * σ.r i.succ := by
    simp only [t, map_mul, hem, ha, d]
    rw [mul_assoc (σ.c i.castSucc), ← mul_assoc (σ.r i.castSucc), σ.r_c_self, σ.h_r,
      mul_assoc, ← mul_assoc (σ.r i.succ), σ.r_c_self, σ.h_r]
  have hzero : ∀ k (i : Fin n), i.val < k → z ^ k * e i.castSucc = 0 := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rw [pow_succ, mul_assoc]
      have hterm (j : Fin n) : t j * e i.castSucc =
          if j.succ = i.castSucc then t j else 0 := by
        by_cases h : j.succ = i.castSucc
        · rw [ite_eq_left h, ← h]
          dsimp [t]
          rw [mul_assoc, (he.idem _).eq]
        · rw [ite_eq_right h]
          dsimp [t]
          rw [mul_assoc, he.ortho h, mul_zero]
      rw [show z * e i.castSucc = ∑ j : Fin n, t j * e i.castSucc by simp only [z, Finset.sum_mul],
        Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [hterm]
      split
      · rename_i h
        have hji := congrArg Fin.val h
        have hj : j.val < k := by simp at hji; omega
        dsimp [t]
        rw [← mul_assoc, ← mul_assoc, ih j hj, zero_mul, zero_mul]
      · rw [mul_zero]
  have hn : IsNilpotent z := by
    refine ⟨n + 1, ?_⟩
    rw [pow_succ, show z = ∑ i, t i from rfl, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    dsimp [t]
    rw [← mul_assoc, ← mul_assoc, hzero n i i.isLt, zero_mul, zero_mul]
  have hz : φ z = ∑ i : Fin n, σ.c i.castSucc * σ.r i.succ := by
    rw [show z = ∑ i, t i from rfl, map_sum]
    exact Finset.sum_congr rfl fun i _ => htm i
  have hstep (i : Fin n) : φ z * σ.c i.succ = σ.c i.castSucc := by
    rw [hz, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [mul_assoc, σ.r_c_self, σ.c_h]
    · intro j _ hij
      rw [mul_assoc, σ.r_c_ne (Fin.succ_injective _ |>.ne hij), mul_zero]
    · simp
  let j (k : ℕ) (hk : k ≤ n) : Fin (n + 1) := ⟨n - k, by omega⟩
  have hpower : ∀ k (hk : k ≤ n), (φ z) ^ k * σ.c (Fin.last n) = σ.c (j k hk) := by
    intro k
    induction k with
    | zero => intro hk; rw [pow_zero, one_mul]; rfl
    | succ k ih =>
      intro hk
      let i : Fin n := ⟨n - (k + 1), by omega⟩
      have hi₀ : i.castSucc = j (k + 1) hk := Fin.ext rfl
      have hi₁ : i.succ = j k (by omega) := Fin.ext (by dsimp [i, j]; omega)
      rw [pow_succ', mul_assoc, ih (Nat.le_succ k |>.trans hk), ← hi₁, hstep, hi₀]
  have hφz : (φ z) ^ n = 0 := by rw [← map_pow, hbound z hn, map_zero]
  have hc : σ.c (j n le_rfl) = 0 := by rw [← hpower n le_rfl, hφz, zero_mul]
  exact σ.h_ne (by rw [← σ.r_c_self (j n le_rfl), hc, mul_zero])

/-- An exchange ring with nilpotence bound `n` has the same bound on the size of
matrix-unit systems in every homomorphic image. -/
theorem card_le_of_sys (hex : IsExchange R) (φ : R →+* S) (hφ : Function.Surjective φ)
    {n : ℕ} (hbound : ∀ a : R, IsNilpotent a → a ^ n = 0)
    {ι : Type} [Fintype ι] [DecidableEq ι] (σ : JacobsonMU.Sys S ι) :
    Fintype.card ι ≤ n := by
  by_contra! h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (n + 1)) (β := ι) (by simpa using h)
  exact forbid_system hex φ hφ hbound
    ⟨σ.h, σ.c ∘ f, σ.r ∘ f, σ.h_idem, σ.h_ne, fun i => σ.c_h (f i), fun i => σ.h_r (f i),
      fun i j => by simpa only [Function.comp_apply, f.injective.eq_iff] using σ.r_c (f i) (f j)⟩

/-- Indecomposable semiprimitive quotients of an exchange ring of bounded index
are semisimple. -/
theorem isSemisimpleRing_quotient (hex : IsExchange R)
    {n : ℕ} (hbound : ∀ a : R, IsNilpotent a → a ^ n = 0)
    (Q : TwoSidedIdeal R) (hnt : Nontrivial (R ⧸ Q.asIdeal))
    (hJ : Ring.jacobson (R ⧸ Q.asIdeal) = ⊥)
    (hind : ∀ e : R ⧸ Q.asIdeal, IsIdempotentElem e →
      (∀ s, e * s = s * e) → e = 0 ∨ e = 1) :
    IsSemisimpleRing (R ⧸ Q.asIdeal) :=
  JacobsonMU.isSemisimpleRing_of_bound
    (ChenExchange.exists_idem_of_jacobson_eq_bot
      (IsExchange.surjective hex _ Ideal.Quotient.mk_surjective) hJ)
    hind ⟨n, fun _ _ _ σ => card_le_of_sys hex _ Ideal.Quotient.mk_surjective hbound σ⟩

/-- Yu's bounded-index case of stable range one for exchange rings. -/
theorem stableRange (hex : IsExchange R)
    {n : ℕ} (hbound : ∀ a : R, IsNilpotent a → a ^ n = 0) : IsStableRange1 R :=
  ChenExchange.isStableRange1_of_quotients fun Q hnt hJ hind =>
    have := isSemisimpleRing_quotient hex hbound Q hnt hJ hind
    isStableRange1_of_isSemisimpleRing _

end DartLean.ExchangeBoundedIndex
