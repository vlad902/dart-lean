module

public import DartLean.Slop.Rings.R_133.CleanBalance
public import DartLean.Slop.Rings.R_133.CleanMarkedFrame
public import DartLean.Slop.Rings.R_133.CleanMoments
public import DartLean.Slop.Rings.R_133.CleanSplit
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # Cleanness of the algebra of the infinite rose -/

namespace DartLean.R_133

section Reduction

variable {prm : R_133.Param} {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module prm.K V] [FiniteDimensional prm.K V]
variable {a : R_133 prm} {basis : Module.Basis ι prm.K V} {H J : Module.End prm.K V}

private theorem supported_sandwich {R : Type*} [Ring R] {q : R}
    (hq : IsIdempotentElem q) (x : R) : Supported q (q * x * q) := by
  constructor
  · rw [← mul_assoc q, ← mul_assoc q, hq.eq]
  · rw [mul_assoc (q * x), hq.eq]

private theorem supported_sub {R : Type*} [Ring R] {q x y : R}
    (hx : Supported q x) (hy : Supported q y) : Supported q (x - y) := by
  constructor
  · rw [mul_sub, hx.1, hy.1]
  · rw [sub_mul, hx.2, hy.2]

private theorem clean_balanced_moments (B : BalancedShell prm (a := a) basis H J)
    (u : V) (w : V →ₗ[prm.K] prm.K)
    (hw0 : w u = 0) (hw1 : w (H u) = 1)
    (hw2 : w (H (H u)) = 1) (hw3 : w (H (H (H u))) = 0)
    (hpair : w ((J - H ^ 2) u) = 1) : CleanIn 1 a := by
  obtain ⟨F, G, g, v, hF, hFv, hFg, hgv, hgu, hwv, hGv, hGg, hHu, hGH, hHG⟩ :=
    exists_clean_moment_inverse H u w hw0 hw1 hw2 hw3
  let X := B.frame
  let A := B.adjusted
  let e := X.idempotent
  let φ := X.scalarEnd basis
  let p := B.outsideIn * B.outsideOut
  let K := B.outsideIn
  let L := B.outsideOut
  let U := X.column basis u
  let vR := X.column basis v
  let W := X.row basis w
  let γ := X.row basis (-g)
  let G' := (φ G).val
  let F' := (φ F).val
  have hLK : L * K = 1 := B.split
  have hp : IsIdempotentElem p := by
    change K * L * (K * L) = K * L
    rw [mul_assoc K, ← mul_assoc L, hLK, one_mul]
  have he : IsIdempotentElem e := X.isIdempotent
  have hpe : p * e = 0 := B.disjoint_left
  have hep : e * p = 0 := B.disjoint_right
  have heG : Supported e G' := ⟨Corner.mul_val he _, Corner.val_mul he _⟩
  have heF : Supported e F' := ⟨Corner.mul_val he _, Corner.val_mul he _⟩
  have hF' : IsIdempotentElem F' := by
    exact congrArg Subtype.val (hF.map φ)
  have hUv : e * U = U := X.column_support basis u
  have hVv : e * vR = vR := X.column_support basis v
  have hγe : γ * e = γ := X.row_support basis _
  have hγV : γ * vR = 1 := by
    change X.row basis (-g) * X.column basis v = 1
    rw [X.row_mul_column]
    simp [hgv]
  let q := vR * γ
  let h := e - q
  have hq : IsIdempotentElem q := by
    change vR * γ * (vR * γ) = vR * γ
    rw [mul_assoc vR, ← mul_assoc γ, hγV, one_mul]
  have heq : e * q = q := by change e * (vR * γ) = _; rw [← mul_assoc, hVv]
  have hqe : q * e = q := by change vR * γ * e = _; rw [mul_assoc, hγe]
  have hpq : p * q = 0 := by rw [← heq, ← mul_assoc, hpe, zero_mul]
  have hqp : q * p = 0 := by rw [← hqe, mul_assoc, hep, mul_zero]
  have hh : IsIdempotentElem h := by
    change (e - q) * (e - q) = e - q
    rw [sub_mul, mul_sub e, mul_sub q, he.eq, heq, hqe, hq.eq, sub_self, sub_zero]
  have hqh : q * h = 0 := by change q * (e - q) = _; rw [mul_sub, hqe, hq.eq, sub_self]
  have hhq : h * q = 0 := by change (e - q) * q = _; rw [sub_mul, heq, hq.eq, sub_self]
  have hph : p * h = 0 := by change p * (e - q) = _; rw [mul_sub, hpe, hpq, sub_self]
  have hhp : h * p = 0 := by change (e - q) * p = _; rw [sub_mul, hep, hqp, sub_self]
  have hhe : h * e = h := by change (e - q) * e = _; rw [sub_mul, he.eq, hqe]
  have heh : e * h = h := by change e * (e - q) = _; rw [mul_sub, he.eq, heq]
  have hl (T : Module.End prm.K V) (t : V) :
      (φ T).val * X.column basis t = X.column basis (T t) := X.scalarEnd_mul_column basis T t
  have hr (T : Module.End prm.K V) (b : V →ₗ[prm.K] prm.K) :
      X.row basis b * (φ T).val = X.row basis (b.comp T) := X.row_mul_scalarEnd basis b T
  have hF'vR : F' * vR = 0 := by
    change (φ F).val * X.column basis v = 0
    rw [hl, hFv]
    simp [SplitFrame.column]
  have hG'vR : G' * vR = 0 := by
    change (φ G).val * X.column basis v = 0
    rw [hl, hGv]
    simp [SplitFrame.column]
  have hγF' : γ * F' = 0 := by
    change X.row basis (-g) * (φ F).val = 0
    have hh₀ : (-g).comp F = 0 := LinearMap.ext fun x => by simp [hFg]
    rw [hr, hh₀]
    simp [SplitFrame.row]
  have hγG' : γ * G' = 0 := by
    change X.row basis (-g) * (φ G).val = 0
    have hh₀ : (-g).comp G = 0 := LinearMap.ext fun x => by simp [hGg]
    rw [hr, hh₀]
    simp [SplitFrame.row]
  have hsupp {x : R_133 prm} (hx : Supported e x) (hu : x * vR = 0)
      (hv : γ * x = 0) : Supported h x := by
    constructor
    · change (e - vR * γ) * x = _
      rw [sub_mul, hx.1, mul_assoc, hv, mul_zero, sub_zero]
    · change x * (e - vR * γ) = _
      rw [mul_sub, hx.2, ← mul_assoc, hu, zero_mul, sub_zero]
  have hhF := hsupp heF hF'vR hγF'
  have hhG := hsupp heG hG'vR hγG'
  have hcomp : e * A * e = (φ H).val := B.compression
  have hδ : e * A * e - F' = (φ (H - F)).val := by
    rw [hcomp, map_sub]
    rfl
  have hGH' : G' * (e * A * e - F') = e - U * γ := by
    have ht : G * (H - F) = 1 - (-g).smulRight u := by
      apply LinearMap.ext
      intro x
      change G ((H - F) x) = x - (-g x) • u
      rw [hGH, neg_smul, sub_neg_eq_add]
    rw [hδ, ← show (φ (G * (H - F))).val = G' * (φ (H - F)).val
      from congrArg Subtype.val (map_mul φ _ _), ht, map_sub, map_one]
    change e - (φ ((-g).smulRight u)).val = e - U * γ
    rw [X.column_mul_row]
  have hHG' : (e * A * e - F') * G' = e + vR * W := by
    have ht : (H - F) * G = 1 + w.smulRight v := LinearMap.ext hHG
    rw [hδ, ← show (φ ((H - F) * G)).val = (φ (H - F)).val * G'
      from congrArg Subtype.val (map_mul φ _ _), ht, map_add, map_one]
    change e + (φ (w.smulRight v)).val = e + vR * W
    rw [X.column_mul_row]
  have hGV : G' * A * vR = vR - U := by
    calc
      _ = (G' * e) * A * (e * vR) - G' * (F' * vR) := by
        rw [heG.2, hVv, hF'vR, mul_zero, sub_zero]
      _ = (G' * (e * A * e - F')) * vR := by noncomm_ring
      _ = _ := by rw [hGH', sub_mul, hVv, mul_assoc, hγV, mul_one]
  have hΓG : γ * A * G' = γ + W := by
    calc
      _ = (γ * e) * A * (e * G') - (γ * F') * G' := by
        rw [hγe, heG.1, hγF', zero_mul, sub_zero]
      _ = γ * ((e * A * e - F') * G') := by noncomm_ring
      _ = _ := by rw [hHG', mul_add, hγe, ← mul_assoc, hγV, one_mul]
  have hΓU : γ * A * U = 0 := by
    have hzero : (e * A * e - F') * U = 0 := by
      rw [hδ]
      change (φ (H - F)).val * X.column basis u = 0
      rw [hl, hHu]
      simp [SplitFrame.column]
    calc
      _ = (γ * e) * A * (e * U) - (γ * F') * U := by
        rw [hγe, hUv, hγF', zero_mul, sub_zero]
      _ = γ * ((e * A * e - F') * U) := by noncomm_ring
      _ = _ := by rw [hzero, mul_zero]
  let D := h * A * h - F'
  have hD : D = h * (e * A * e - F') * h := by
    change h * A * h - F' = _
    calc
      _ = (h * e) * A * (e * h) - (h * F') * h := by rw [hhe, heh, hhF.1, hhF.2]
      _ = _ := by noncomm_ring
  have hDh : Supported h D := supported_sub (supported_sandwich hh A) hhF
  have hGD : G' * D = h := by
    rw [hD, ← mul_assoc, ← mul_assoc, hhG.2, hGH', sub_mul, heh]
    have hz : γ * h = 0 := by
      change γ * (e - vR * γ) = _
      rw [mul_sub, hγe, ← mul_assoc, hγV, one_mul, sub_self]
    rw [mul_assoc, hz, mul_zero, sub_zero]
  have hDG : D * G' = h := by
    rw [hD, mul_assoc (h * _), hhG.1, mul_assoc h, hHG', mul_add, hhe]
    have hz : h * vR = 0 := by
      change (e - vR * γ) * vR = _
      rw [sub_mul, hVv, mul_assoc, hγV, mul_one, sub_self]
    rw [← mul_assoc, hz, zero_mul, add_zero]
  have hLKp : L * p = L := by change L * (K * L) = L; rw [← mul_assoc, hLK, one_mul]
  have hpK : p * K = K := by change K * L * K = K; rw [mul_assoc, hLK, mul_one]
  let R₂ := p + q
  have h₂ : IsIdempotentElem R₂ := by
    change (p + q) * (p + q) = p + q
    rw [add_mul, mul_add p, mul_add q, hp.eq, hpq, hqp, hq.eq, add_zero, zero_add]
  have hR₂h : R₂ * h = 0 := by change (p + q) * h = _; rw [add_mul, hph, hqh, add_zero]
  have hhR₂ : h * R₂ = 0 := by change h * (p + q) = _; rw [mul_add, hhp, hhq, add_zero]
  have hsum : R₂ + h = p + e := by dsimp [R₂, h]; abel
  have hLV : L * vR = 0 := by
    rw [← hLKp, ← hVv, mul_assoc L p, ← mul_assoc p, hpe, zero_mul, mul_zero]
  have hΓK : γ * K = 0 := by
    rw [← hγe, ← hpK, mul_assoc γ e, ← mul_assoc e, hep, zero_mul, mul_zero]
  let M₂ : SplitFrame (R := R_133 prm) (ι := Fin 2) :=
    ⟨![K, vR], ![L, γ], by
      intro i j
      fin_cases i <;> fin_cases j
      · exact hLK
      · exact hLV
      · exact hΓK
      · exact hγV⟩
  have hM : M₂.idempotent = R₂ := by
    change (∑ i : Fin 2, M₂.incl i * M₂.proj i) = R₂
    rw [Fin.sum_univ_two]
    rfl
  let S₂ := R₂ * A * R₂ - R₂ * A * G' * A * R₂
  have hS₂ : Supported R₂ S₂ := by
    have hs : R₂ * (A * G' * A) * R₂ = R₂ * A * G' * A * R₂ := by noncomm_ring
    change Supported R₂ (R₂ * A * R₂ - R₂ * A * G' * A * R₂)
    rw [← hs]
    exact supported_sub (supported_sandwich h₂ A) (supported_sandwich h₂ _)
  let a₂ := L * S₂ * K
  let b₂ := L * A * U
  let c₂ := -(W * A * K)
  have hpR₂ : p * R₂ = p ∧ R₂ * p = p := by
    constructor
    · change p * (p + q) = p
      rw [mul_add, hp.eq, hpq, add_zero]
    · change (p + q) * p = p
      rw [add_mul, hp.eq, hqp, add_zero]
  have hR₂K : R₂ * K = K := by rw [← hpK, ← mul_assoc, hpR₂.2, hpK]
  have hLR₂ : L * R₂ = L := by rw [← hLKp, mul_assoc, hpR₂.1, hLKp]
  have hR₂V : R₂ * vR = vR := by
    have hqV : q * vR = vR := by change vR * γ * vR = _; rw [mul_assoc, hγV, mul_one]
    change (p + q) * vR = vR
    have hpV : p * vR = 0 := by rw [← hVv, ← mul_assoc, hpe, zero_mul]
    rw [add_mul, hpV, hqV, zero_add]
  have hΓR₂ : γ * R₂ = γ := by
    have hΓq : γ * q = γ := by change γ * (vR * γ) = _; rw [← mul_assoc, hγV, one_mul]
    change γ * (p + q) = γ
    have hΓp : γ * p = 0 := by rw [← hγe, mul_assoc, hep, mul_zero]
    rw [mul_add, hΓp, hΓq, zero_add]
  have hschur (r s : R_133 prm) (hr : r * R₂ = r) (hs : R₂ * s = s) :
      r * S₂ * s = r * A * s - r * A * G' * A * s := by
    change r * (R₂ * A * R₂ - R₂ * A * G' * A * R₂) * s = _
    simp only [mul_sub, sub_mul, ← mul_assoc r, hr, mul_assoc _ R₂ s, hs]
  have hb₂ : L * S₂ * vR = b₂ := by
    rw [hschur _ _ hLR₂ hR₂V]
    have heq : L * A * G' * A * vR = L * A * (G' * A * vR) := by noncomm_ring
    rw [heq, hGV, mul_sub]
    dsimp [b₂]
    abel
  have hc₂ : γ * S₂ * K = c₂ := by
    rw [hschur _ _ hΓR₂ hR₂K]
    have heq : γ * A * G' * A * K = (γ * A * G') * A * K := rfl
    rw [heq, hΓG, add_mul, add_mul]
    dsimp [c₂]
    abel
  have hd₂ : γ * S₂ * vR = 0 := by
    rw [hschur _ _ hΓR₂ hR₂V]
    have heq : γ * A * G' * A * vR = γ * A * (G' * A * vR) := by noncomm_ring
    rw [heq, hGV, mul_sub, hΓU, sub_zero, sub_self]
  have hunit : IsUnit (c₂ * b₂) := by
    have hcb : c₂ * b₂ = -(W * A * p * A * U) := by
      dsimp only [c₂, b₂, p]
      noncomm_ring
    rw [hcb]
    change IsUnit (-(X.row basis w * A * (K * L) * A * X.column basis u))
    rw [B.pairing, hpair, map_one]
    exact isUnit_neg_one
  let C₂ : M₂.isIdempotent.Corner :=
    ⟨S₂, (Subsemigroup.mem_corner_iff M₂.isIdempotent).mpr (by rwa [hM])⟩
  have hmatrix : M₂.cornerMatrixEquiv C₂ = !![a₂, b₂; c₂, 0] := by
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hb₂
    · exact hc₂
    · exact hd₂
  have hclean₂ : CleanIn R₂ S₂ := by
    rw [← hM]
    change CleanIn M₂.idempotent C₂.val
    apply cleanIn_ofCorner M₂.isIdempotent C₂
    obtain ⟨f₂, u₂, hf₂, hu₂, hs₂⟩ := clean_split_matrix prm a₂ b₂ c₂ hunit
    rw [← hmatrix] at hs₂
    refine ⟨M₂.cornerMatrixEquiv.symm f₂, M₂.cornerMatrixEquiv.symm u₂,
      hf₂.map M₂.cornerMatrixEquiv.symm, hu₂.map M₂.cornerMatrixEquiv.symm, ?_⟩
    rw [← map_add, ← hs₂, RingEquiv.symm_apply_apply]
  have hred := cleanIn_ofSchur A R₂ h F' D G' h₂ hh hR₂h hhR₂ hF' hhF
      (show D = h * A * h - F' from rfl) hDh hhG hDG hGD hclean₂
  apply B.reduce
  rw [hsum] at hred
  rwa [B.adjusted_supported.1, B.adjusted_supported.2] at hred

end Reduction

/-- The Leavitt path algebra of an infinite bouquet of loops is clean. -/
theorem clean (prm : R_133.Param) : P_52 (R_133 prm) := by
  classical
  intro a
  by_cases ha : IsAlgebraic prm.K a
  · exact clean_of_isAlgebraic ha
  obtain ⟨d⟩ := nonempty_momentWordData prm a ha
  let : Fintype d.Index := Fintype.ofFinite _
  have : FiniteDimensional prm.K d.V := Module.Finite.of_basis d.basis
  obtain ⟨frame, hH, hJ⟩ := d.exists_marked_frame
  let H := taggedCompression d.words (rep prm a)
  let J := taggedCompression d.words (rep prm a ^ 2)
  obtain ⟨B⟩ := nonempty_balancedShell prm d.basis H J frame hH (by simpa only [sq, J] using hJ)
  have hm (n : Fin 4) : d.row ((H ^ (n : ℕ)) d.vector) =
      if n = 1 ∨ n = 2 then 1 else 0 := d.moments n
  have h0 : d.row d.vector = 0 := by simpa using hm 0
  have h1 : d.row (H d.vector) = 1 := by simpa using hm 1
  have h2 : d.row (H (H d.vector)) = 1 := by simpa [pow_succ', mul_apply_eq_comp] using hm 2
  have h3 : d.row (H (H (H d.vector))) = 0 := by simpa [pow_succ', mul_apply_eq_comp] using hm 3
  obtain ⟨e, he, _, _, v, _, hev, hve⟩ :=
    clean_balanced_moments B d.vector d.row h0 h1 h2 h3 d.nonzero_pairing
  refine ⟨e, a - e, he, ⟨⟨a - e, v, hev, hve⟩, rfl⟩, ?_⟩
  abel

end DartLean.R_133

namespace DartLean

@[dart_ring_property]
theorem P_52_R_133 (prm : R_133.Param) : P_52 (R_133 prm) :=
  R_133.clean prm

end DartLean
