module

public import DartLean.Slop.Rings.R_133.CleanFrame
public import DartLean.Slop.Rings.R_133.CleanMoments
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # A balanced pair of word shells with a freely split complement -/

namespace DartLean.R_133

variable (prm : R_133.Param)

/-- The two selected shell projections together are the defect of a
split injection. One projection is itself split free. -/
theorem exists_balance_pair :
    ∃ z zs d k l : R_133 prm,
      zs * z = 1 ∧ IsIdempotentElem d ∧ d * z = 0 ∧ zs * d = 0 ∧
      l * k = 1 ∧ 1 - k * l = z * zs + d := by
  classical
  let ν := Infinite.natEmbedding prm.X
  let X (i : Fin 2) := gE prm (ν (i : ℕ))
  let Y (i : Fin 2) := gS prm (ν (i : ℕ))
  let U (i : Fin 2) := gE prm (ν ((i : ℕ) + 2))
  let V (i : Fin 2) := gS prm (ν ((i : ℕ) + 2))
  have hxy (i j : Fin 2) : Y i * X j = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      simp only [ite_true, X, Y, gS_mul_gE_self]
    · rw [ite_eq_right h]
      exact gS_mul_gE_of_ne prm (fun h' => h (Fin.val_injective (ν.injective h')))
  have huv (i j : Fin 2) : V i * U j = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      simp only [ite_true, U, V, gS_mul_gE_self]
    · rw [ite_eq_right h]
      exact gS_mul_gE_of_ne prm (fun h' => h (Fin.val_injective
        (Nat.add_right_cancel (ν.injective h'))))
  obtain ⟨k, l, hlk, hkl⟩ := pack_split_pairs X Y U V hxy huv 0
  let z := X 1
  let zs := Y 1
  let q := U 0 * V 0 + U 1 * V 1
  let r := 1 - q
  let d := X 0 * r * Y 0
  have hz : zs * z = 1 := by simpa only [z, zs, ite_true] using hxy 1 1
  have h0 : Y 0 * X 0 = 1 := by simpa only [ite_true] using hxy 0 0
  have h01 : Y 0 * z = 0 := by
    simpa only [z, ite_eq_right (by decide : (0 : Fin 2) ≠ 1)] using hxy 0 1
  have h10 : zs * X 0 = 0 := by
    simpa only [zs, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using hxy 1 0
  have hVu : V 0 * U 0 = 1 := by simpa only [ite_true] using huv 0 0
  have hVu' : V 1 * U 1 = 1 := by simpa only [ite_true] using huv 1 1
  have hVu01 : V 0 * U 1 = 0 := by
    simpa only [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)] using huv 0 1
  have hVu10 : V 1 * U 0 = 0 := by
    simpa only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using huv 1 0
  have hq : q * q = q := by
    dsimp only [q]
    rw [add_mul, mul_add (U 0 * V 0), mul_add (U 1 * V 1)]
    simp only [mul_assoc, ← mul_assoc (V 0), ← mul_assoc (V 1),
      hVu, hVu', hVu01, hVu10, one_mul, zero_mul, mul_zero, add_zero, zero_add]
  have hr : IsIdempotentElem r := (show IsIdempotentElem q from hq).one_sub
  refine ⟨z, zs, d, k, l, hz, ?_, ?_, ?_, hlk, ?_⟩
  · change d * d = d
    dsimp only [d]
    rw [mul_assoc (X 0 * r), ← mul_assoc (Y 0), ← mul_assoc (Y 0), h0, one_mul,
      mul_assoc (X 0) r, ← mul_assoc r, hr.eq, ← mul_assoc]
  · change X 0 * r * Y 0 * z = 0
    rw [mul_assoc, h01, mul_zero]
  · change zs * (X 0 * r * Y 0) = 0
    rw [← mul_assoc, ← mul_assoc, h10, zero_mul, zero_mul]
  · rw [hkl, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [z, zs, d, r, q]
    noncomm_ring


section Shell

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module prm.K V]
variable {a : R_133 prm} (basis : Module.Basis ι prm.K V) (H J : Module.End prm.K V)

structure BalancedShell where
  frame : SplitFrame (R := R_133 prm) (ι := ι)
  outsideIn : R_133 prm
  outsideOut : R_133 prm
  adjusted : R_133 prm
  split : outsideOut * outsideIn = 1
  disjoint_left : (outsideIn * outsideOut) * frame.idempotent = 0
  disjoint_right : frame.idempotent * (outsideIn * outsideOut) = 0
  adjusted_supported : Supported (outsideIn * outsideOut + frame.idempotent) adjusted
  compression : frame.idempotent * adjusted * frame.idempotent =
    (frame.scalarEnd basis H).val
  pairing : ∀ u w, frame.row basis w * adjusted * (outsideIn * outsideOut) *
      adjusted * frame.column basis u = algebraMap prm.K (R_133 prm) (w ((J - H ^ 2) u))
  reduce : CleanIn (outsideIn * outsideOut + frame.idempotent) adjusted → CleanIn 1 a

/-- Duplicate the scalar compression on a balanced second shell. Remove that
shell by a scalar clean pivot, leaving the freely split outside summand. -/
theorem nonempty_balancedShell [FiniteDimensional prm.K V]
    (F : SplitFrame (R := R_133 prm) (ι := ι))
    (hH : F.idempotent * a * F.idempotent = (F.scalarEnd basis H).val)
    (hJ : F.idempotent * (a * a) * F.idempotent = (F.scalarEnd basis J).val) :
    Nonempty (BalancedShell prm (a := a) basis H J) := by
  obtain ⟨z, zs, d, k, l, hz, hd, hdz, hzsd, hlk, hbal⟩ := exists_balance_pair prm
  let Fz : SplitFrame (R := R_133 prm) (ι := ι) :=
    ⟨fun i => F.incl i * z, fun i => zs * F.proj i, fun i j => by
      rw [mul_assoc, ← mul_assoc (F.proj i), F.pair]
      split_ifs <;> simp [hz]⟩
  let lift := F.scalarPart basis
  let e := z * zs
  let qz := lift e (1 : Module.End prm.K V)
  let qd := lift d (1 : Module.End prm.K V)
  have he : IsIdempotentElem e := by
    change z * zs * (z * zs) = z * zs
    rw [mul_assoc z, ← mul_assoc zs, hz, one_mul]
  have hed : e * d = 0 := by change z * zs * d = 0; rw [mul_assoc, hzsd, mul_zero]
  have hde : d * e = 0 := by change d * (z * zs) = 0; rw [← mul_assoc, hdz, zero_mul]
  have hqz : IsIdempotentElem qz := by
    change lift e 1 * lift e 1 = lift e 1
    rw [F.scalarPart_mul, he.eq, one_mul]
  have hqd : IsIdempotentElem qd := by
    change lift d 1 * lift d 1 = lift d 1
    rw [F.scalarPart_mul, hd.eq, one_mul]
  have hqzd : qz * qd = 0 := by
    change lift e 1 * lift d 1 = 0
    rw [F.scalarPart_mul, hed, F.scalarPart_zero_coeff]
  have hqdz : qd * qz = 0 := by
    change lift d 1 * lift e 1 = 0
    rw [F.scalarPart_mul, hde, F.scalarPart_zero_coeff]
  have hFz : Fz.idempotent = qz := by
    change (∑ i, (F.incl i * z) * (zs * F.proj i)) = F.scalarPart basis e 1
    rw [F.scalarPart_one]
    simp [e, mul_assoc]
  obtain ⟨K, L, hLK, hKL⟩ := extend_split_pair F.incl F.proj F.pair k l hlk
  let p := K * L
  let r := 1 - qd
  have hp : p = r - qz := by
    change K * L = _
    rw [hKL, hbal]
    dsimp only [r, qd, qz, lift]
    rw [F.scalarPart_one, F.scalarPart_one]
    simp only [mul_add, add_mul, Finset.sum_add_distrib, e]
    abel
  have hr : IsIdempotentElem r := hqd.one_sub
  have hrz : r * qz = qz := by
    change (1 - qd) * qz = qz
    rw [sub_mul, one_mul, hqdz, sub_zero]
  have hzr : qz * r = qz := by
    change qz * (1 - qd) = qz
    rw [mul_sub, mul_one, hqzd, sub_zero]
  have hpz : p * qz = 0 := by rw [hp, sub_mul, hrz, hqz.eq, sub_self]
  have hzp : qz * p = 0 := by rw [hp, mul_sub, hzr, hqz.eq, sub_self]
  have hbound : p + qz = r := by rw [hp, sub_add_cancel]
  have hpr : p * r = p := by rw [hp, sub_mul, hr.eq, hzr]
  have hrp : r * p = p := by rw [hp, mul_sub, hr.eq, hrz]
  have hcross (A₀ : R_133 prm) (X : Module.End prm.K V)
      (hX : F.idempotent * A₀ * F.idempotent = (F.scalarEnd basis X).val)
      (s t : R_133 prm) :
      lift s 1 * A₀ * lift t 1 = lift (s * t) X := by
    have hls := (F.scalarPart_supported_total basis s (1 : Module.End prm.K V)).2
    have hrt := (F.scalarPart_supported_total basis t (1 : Module.End prm.K V)).1
    calc
      _ = lift s 1 * (F.idempotent * A₀ * F.idempotent) * lift t 1 := by
        calc
          _ = (lift s 1 * F.idempotent) * A₀ * (F.idempotent * lift t 1) := by rw [hls, hrt]
          _ = _ := by noncomm_ring
      _ = _ := by
        rw [hX, ← F.scalarPart_eq_scalarEnd, F.scalarPart_mul, F.scalarPart_mul,
          mul_one, one_mul, mul_one]
  have hZaD : qz * a * qd = 0 := by
    rw [hcross a H hH, hed]
    exact F.scalarPart_zero_coeff basis H
  have hDaZ : qd * a * qz = 0 := by
    rw [hcross a H hH, hde]
    exact F.scalarPart_zero_coeff basis H
  have hZscalar (X : Module.End prm.K V) : lift e X = (Fz.scalarEnd basis X).val := by
    change F.ofMatrix (((LinearMap.toMatrixAlgEquiv basis) X).map (fun c => c • (z * zs))) =
      Fz.ofMatrix (((LinearMap.toMatrixAlgEquiv basis) X).map (algebraMap prm.K (R_133 prm)))
    simp only [SplitFrame.ofMatrix, Matrix.map_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change F.incl i * (((LinearMap.toMatrixAlgEquiv basis) X) i j • (z * zs)) * F.proj j =
      (F.incl i * z) *
        algebraMap prm.K (R_133 prm) (((LinearMap.toMatrixAlgEquiv basis) X) i j) *
        (zs * F.proj j)
    rw [Algebra.smul_def]
    let c := ((LinearMap.toMatrixAlgEquiv basis) X) i j
    change F.incl i * (algebraMap prm.K (R_133 prm) c * (z * zs)) * F.proj j =
      (F.incl i * z) * algebraMap prm.K (R_133 prm) c * (zs * F.proj j)
    calc
      _ = F.incl i * (algebraMap prm.K (R_133 prm) c * z) * (zs * F.proj j) := by noncomm_ring
      _ = _ := by rw [Algebra.commutes]; noncomm_ring
  have hZ₁ : qz * a * qz = (Fz.scalarEnd basis H).val := by
    rw [hcross a H hH, he.eq, hZscalar]
  have hZ₂ : qz * (a * a) * qz = (Fz.scalarEnd basis J).val := by
    rw [hcross _ J hJ, he.eq, hZscalar]
  obtain ⟨f, v, hf, hv, hclean⟩ := clean_of_isAlgebraic (IsAlgebraic.of_finite (R := prm.K) H)
  obtain ⟨U, hU⟩ := hv
  let fD := lift d f
  let dD := lift d v
  let gD := lift d (↑U⁻¹ : Module.End prm.K V)
  have hDq (Q : Module.End prm.K V) : Supported qd (lift d Q) := by
    constructor
    · change lift d 1 * lift d Q = lift d Q
      rw [F.scalarPart_mul, hd.eq, one_mul]
    · change lift d Q * lift d 1 = lift d Q
      rw [F.scalarPart_mul, hd.eq, mul_one]
  have hfD : IsIdempotentElem fD := by
    change lift d f * lift d f = lift d f
    rw [F.scalarPart_mul, hd.eq, hf.eq]
  have hdD : dD = qd * a * qd - fD := by
    rw [hcross a H hH, hd.eq, ← F.scalarPart_sub, hclean, add_comm, add_sub_cancel_right]
  have hDg : dD * gD = qd := by
    change lift d v * lift d (↑U⁻¹ : Module.End prm.K V) = lift d 1
    rw [F.scalarPart_mul, hd.eq, ← hU, U.mul_inv]
  have hgD : gD * dD = qd := by
    change lift d (↑U⁻¹ : Module.End prm.K V) * lift d v = lift d 1
    rw [F.scalarPart_mul, hd.eq, ← hU, U.inv_mul]
  let A := r * a * r - r * a * gD * a * r
  have hAs : Supported r A := by
    constructor
    · change r * (r * a * r - r * a * gD * a * r) = _
      calc
        _ = r * r * a * r - r * r * a * gD * a * r := by noncomm_ring
        _ = _ := by rw [hr.eq]
    · change (r * a * r - r * a * gD * a * r) * r = _
      rw [sub_mul, mul_assoc _ r r, mul_assoc _ r r, hr.eq]
  have hZaG : qz * a * gD = 0 := by
    have hqs : qd * gD = gD := (hDq _).1
    rw [← hqs, ← mul_assoc, hZaD, zero_mul]
  have hGaZ : gD * a * qz = 0 := by
    have hqs : gD * qd = gD := (hDq _).2
    rw [← hqs, mul_assoc gD qd a, mul_assoc gD (qd * a) qz, hDaZ, mul_zero]
  have hrow (w : V →ₗ[prm.K] prm.K) :
      Fz.row basis w * A = Fz.row basis w * a * r := by
    have hzW : Fz.row basis w * qz = Fz.row basis w := by rw [← hFz, Fz.row_support]
    have hrW : Fz.row basis w * r = Fz.row basis w := by
      rw [← hzW, mul_assoc, hzr]
    have haG : Fz.row basis w * a * gD = 0 := by
      rw [← hzW, mul_assoc (Fz.row basis w), mul_assoc (Fz.row basis w), hZaG, mul_zero]
    change Fz.row basis w * (r * a * r - r * a * gD * a * r) = _
    simp only [mul_sub, ← mul_assoc (Fz.row basis w), hrW, haG, zero_mul, sub_zero]
  have hcol (u : V) :
      A * Fz.column basis u = r * a * Fz.column basis u := by
    have hzU : qz * Fz.column basis u = Fz.column basis u := by rw [← hFz, Fz.column_support]
    have hrU : r * Fz.column basis u = Fz.column basis u := by
      rw [← hzU, ← mul_assoc, hrz]
    have hGa : gD * a * Fz.column basis u = 0 := by
      rw [← hzU, ← mul_assoc, hGaZ, zero_mul]
    change (r * a * r - r * a * gD * a * r) * Fz.column basis u = _
    simp only [sub_mul, mul_assoc _ r (Fz.column basis u), hrU]
    have ht : r * a * gD * a * Fz.column basis u = r * a * (gD * a * Fz.column basis u) := by
      noncomm_ring
    rw [ht, hGa, mul_zero, sub_zero]
  have hQZA : qz * A * qz = qz * a * qz := by
    change qz * (r * a * r - r * a * gD * a * r) * qz = _
    simp only [mul_sub, ← mul_assoc qz, hzr,
      mul_assoc _ r qz, hrz, hZaG, zero_mul, sub_zero]
  refine ⟨⟨Fz, K, L, A, hLK, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rwa [hFz]
  · rwa [hFz]
  · rwa [hFz, hbound]
  · calc
      _ = qz * A * qz := by rw [hFz]
      _ = _ := hQZA.trans hZ₁
  · intro u w
    rw [hrow, mul_assoc (Fz.row basis w * a) r p, hrp]
    rw [mul_assoc (Fz.row basis w * a * p), hcol,
      ← mul_assoc (Fz.row basis w * a * p), ← mul_assoc (Fz.row basis w * a * p) r a,
      mul_assoc (Fz.row basis w * a) p r, hpr]
    have hWaD : Fz.row basis w * a * qd = 0 := by
      have hzW : Fz.row basis w * qz = Fz.row basis w := by rw [← hFz, Fz.row_support]
      rw [← hzW, mul_assoc (Fz.row basis w), mul_assoc (Fz.row basis w), hZaD, mul_zero]
    have hWaP : Fz.row basis w * a * p = Fz.row basis w * a * (1 - Fz.idempotent) := by
      rw [hFz, hp]
      dsimp only [r]
      rw [mul_sub, mul_sub, hWaD, sub_zero, mul_sub]
    rw [hWaP]
    have h1 : Fz.idempotent * a * Fz.idempotent = (Fz.scalarEnd basis H).val :=
      (by rw [hFz] : Fz.idempotent * a * Fz.idempotent = qz * a * qz).trans hZ₁
    have h2 : Fz.idempotent * (a * a) * Fz.idempotent = (Fz.scalarEnd basis J).val :=
      (by rw [hFz] : Fz.idempotent * (a * a) * Fz.idempotent = qz * (a * a) * qz).trans hZ₂
    exact Fz.scalarEnd_squared_compression basis a h1 h2 u w
  · intro h
    rw [hFz, hbound] at h
    have hh := cleanIn_ofSchur a r qd fD dD gD hr hqd
      hqd.one_sub_mul_self hqd.mul_one_sub_self hfD (hDq _) hdD (hDq _) (hDq _) hDg hgD h
    simpa [r] using hh

end Shell

end DartLean.R_133
