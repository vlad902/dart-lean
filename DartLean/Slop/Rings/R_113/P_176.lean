module

public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.Rings.R_113.CoordAPI
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

namespace DartLean

/-! # `RING_000113` is right semi-Noetherian

`R_113` is graded by total degree (its relations are homogeneous quadratic), with
`deg 1 = 0`, `deg b₁ = 1`, `deg a₂ᵏa_j = deg a₂ᵏ⁺¹ = deg a₂ᵏb₀ = k + 1`,
`deg a₂ᵏa₁b₀ = deg a₂ᵏa₃b₀ = k + 2`.  `Fil d` is the set of elements all of whose homogeneous
components have degree `≥ d`; `Fil d · R₊ ⊆ Fil (d+1)`.  For a nonzero right ideal `N` let `m`
be least with `N ⊄ Fil (m+1)`; then `N ⊆ Fil m`, so `R` acts on `N / (N ∩ Fil (m+1))` through
`f₀`, and the kernel in `N` of a nonzero degree-`m` coefficient functional is a maximal
subideal of `N`. -/

namespace R_113

open Polynomial Coord MulOpposite

/-- Elements whose homogeneous components all have degree `≥ d`. -/
def Fil (d : ℕ) (x : Coord) : Prop :=
  (1 ≤ d → x.f0 = 0) ∧ (2 ≤ d → x.s0 = 0) ∧ (X : (ZMod 2)[X]) ^ (d - 1) ∣ x.g ∧
    (X : (ZMod 2)[X]) ^ (d - 1) ∣ x.f1 ∧ (X : (ZMod 2)[X]) ^ (d - 1) ∣ x.f2 ∧
    (X : (ZMod 2)[X]) ^ (d - 1) ∣ x.h ∧ (X : (ZMod 2)[X]) ^ (d - 1) ∣ x.n0 ∧
    (X : (ZMod 2)[X]) ^ (d - 2) ∣ x.n1 ∧ (X : (ZMod 2)[X]) ^ (d - 2) ∣ x.n3

theorem Fil_zero (x : Coord) : Fil 0 x :=
  ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), by simp, by simp, by simp,
    by simp, by simp, by simp, by simp⟩

theorem X_pow_dvd_qq {d : ℕ} {x : Coord} (hx : Fil d x) : (X : (ZMod 2)[X]) ^ d ∣ qq x := by
  rcases d with _ | k
  · simp
  · obtain ⟨h0, -, -, h1, h2, -⟩ := hx
    have h0' := h0 (by omega)
    simp only [Nat.add_sub_cancel] at h1 h2
    rw [qq, h0', map_zero, zero_add, pow_succ']
    exact mul_dvd_mul_left X (dvd_add h1 h2)

theorem X_pow_dvd_X_mul {d : ℕ} {p : (ZMod 2)[X]} (h : (X : (ZMod 2)[X]) ^ (d - 1) ∣ p) :
    (X : (ZMod 2)[X]) ^ d ∣ X * p := by
  rcases d with _ | k
  · simp
  · rw [pow_succ']
    exact mul_dvd_mul_left X (by simpa using h)

theorem X_pow_pred_dvd {d : ℕ} {p : (ZMod 2)[X]} (h : (X : (ZMod 2)[X]) ^ d ∣ p) :
    (X : (ZMod 2)[X]) ^ (d - 1) ∣ p :=
  (pow_dvd_pow X (Nat.sub_le d 1)).trans h

theorem Fil_mul_aug {d : ℕ} {x r : Coord} (hx : Fil d x) (hr : r.f0 = 0) :
    Fil (d + 1) (x * r) := by
  have hq := X_pow_dvd_qq hx
  have hq' := X_pow_pred_dvd hq
  obtain ⟨h0, -, hg, h1, h2, hh, -, -, -⟩ := hx
  have e1 : d + 1 - 1 = d := by omega
  have e2 : d + 1 - 2 = d - 1 := by omega
  refine ⟨fun _ => by simp [hr], fun h => by simp [hr, h0 (by omega)], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [e1, e2, mul_g, mul_f1, mul_f2, mul_h, mul_n0, mul_n1, mul_n3, hr,
    map_zero, zero_mul, add_zero]
  · exact dvd_mul_of_dvd_left hq _
  · exact dvd_mul_of_dvd_left hq _
  · exact dvd_mul_of_dvd_left hq _
  · exact dvd_mul_of_dvd_left hq _
  · exact dvd_add (dvd_mul_of_dvd_left hq _) (dvd_mul_of_dvd_left (X_pow_dvd_X_mul h1) _)
  · exact dvd_add (dvd_add (dvd_mul_of_dvd_left hq' _) (dvd_mul_of_dvd_left h1 _))
      (dvd_mul_of_dvd_left hg _)
  · exact dvd_add (dvd_add (dvd_mul_of_dvd_left hq' _) (dvd_mul_of_dvd_left hh _))
      (dvd_mul_of_dvd_left h2 _)

/-- The nine degree-`m` coefficients. -/
noncomputable def lam (m : ℕ) (x : Coord) : Fin 9 → ZMod 2 :=
  ![if m = 0 then x.f0 else 0, if m = 1 then x.s0 else 0,
    if 1 ≤ m then x.g.coeff (m - 1) else 0, if 1 ≤ m then x.f1.coeff (m - 1) else 0,
    if 1 ≤ m then x.f2.coeff (m - 1) else 0, if 1 ≤ m then x.h.coeff (m - 1) else 0,
    if 1 ≤ m then x.n0.coeff (m - 1) else 0, if 2 ≤ m then x.n1.coeff (m - 2) else 0,
    if 2 ≤ m then x.n3.coeff (m - 2) else 0]

theorem lam_add (m : ℕ) (x y : Coord) : lam m (x + y) = lam m x + lam m y := by
  funext i
  fin_cases i <;> simp [lam] <;> split_ifs <;> simp

theorem lam_smul (m : ℕ) (c : ZMod 2) (x : Coord) : lam m (c • x) = c • lam m x := by
  funext i
  fin_cases i <;> simp [lam]

theorem lam_zero (m : ℕ) : lam m 0 = 0 := by
  have h := lam_add m 0 0
  rw [add_zero] at h
  simpa using h

theorem lam_sub (m : ℕ) (x y : Coord) : lam m (x - y) = lam m x - lam m y := by
  have h := lam_add m (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem coeff_eq_zero_of_dvd {p : (ZMod 2)[X]} {k e : ℕ} (h : (X : (ZMod 2)[X]) ^ k ∣ p)
    (he : e < k) : p.coeff e = 0 :=
  (X_pow_dvd_iff.mp h) e he

theorem lam_eq_zero_of_Fil {m : ℕ} {x : Coord} (hx : Fil (m + 1) x) : lam m x = 0 := by
  obtain ⟨h0, hs, hg, h1, h2, hh, hn0, hn1, hn3⟩ := hx
  rcases m with _ | _ | k
  · have a := h0 le_rfl
    funext i
    fin_cases i <;> simp [lam, a]
  · simp only [show 0 + 1 + 1 - 1 = 1 by omega] at hg h1 h2 hh hn0
    have a := hs le_rfl
    have b := coeff_eq_zero_of_dvd hg (e := 0) (by omega)
    have c := coeff_eq_zero_of_dvd h1 (e := 0) (by omega)
    have d := coeff_eq_zero_of_dvd h2 (e := 0) (by omega)
    have e := coeff_eq_zero_of_dvd hh (e := 0) (by omega)
    have f := coeff_eq_zero_of_dvd hn0 (e := 0) (by omega)
    funext i
    fin_cases i <;> simp [lam, a, b, c, d, e, f]
  · simp only [show k + 1 + 1 + 1 - 1 = k + 2 by omega] at hg h1 h2 hh hn0
    simp only [show k + 1 + 1 + 1 - 2 = k + 1 by omega] at hn1 hn3
    have b := coeff_eq_zero_of_dvd hg (e := k + 1) (by omega)
    have c := coeff_eq_zero_of_dvd h1 (e := k + 1) (by omega)
    have d := coeff_eq_zero_of_dvd h2 (e := k + 1) (by omega)
    have e := coeff_eq_zero_of_dvd hh (e := k + 1) (by omega)
    have f := coeff_eq_zero_of_dvd hn0 (e := k + 1) (by omega)
    have g := coeff_eq_zero_of_dvd hn1 (e := k) (by omega)
    have g' := coeff_eq_zero_of_dvd hn3 (e := k) (by omega)
    funext i
    fin_cases i <;> simp [lam, b, c, d, e, f, g, g']

theorem dvd_step {p : (ZMod 2)[X]} {k : ℕ} (h : (X : (ZMod 2)[X]) ^ k ∣ p)
    (hc : p.coeff k = 0) : (X : (ZMod 2)[X]) ^ (k + 1) ∣ p := by
  rw [X_pow_dvd_iff] at h ⊢
  intro e he
  rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
  · exact h e he
  · exact hc

theorem Fil_succ_of_lam {m : ℕ} {x : Coord} (hx : Fil m x) (hl : lam m x = 0) :
    Fil (m + 1) x := by
  have l : ∀ i, lam m x i = 0 := fun i => congrFun hl i
  obtain ⟨h0, hs, hg, h1, h2, hh, hn0, hn1, hn3⟩ := hx
  rcases m with _ | _ | k
  · have this : x.f0 = 0 := by simpa [lam] using l 0
    exact ⟨fun _ => this, fun h => absurd h (by omega), by simp, by simp, by simp, by simp,
      by simp, by simp, by simp⟩
  · have a : x.s0 = 0 := by simpa [lam] using l 1
    have b : x.g.coeff 0 = 0 := by simpa [lam] using l 2
    have c : x.f1.coeff 0 = 0 := by simpa [lam] using l 3
    have d : x.f2.coeff 0 = 0 := by simpa [lam] using l 4
    have e : x.h.coeff 0 = 0 := by simpa [lam] using l 5
    have f : x.n0.coeff 0 = 0 := by simpa [lam] using l 6
    refine ⟨fun _ => h0 le_rfl, fun _ => a, ?_, ?_, ?_, ?_, ?_, by simp, by simp⟩ <;>
      simp only [Nat.add_sub_cancel, zero_add] <;> rw [show (1 : ℕ) = 0 + 1 from rfl] <;>
      apply dvd_step (by simp) <;> assumption
  · have a : x.g.coeff (k + 1) = 0 := by simpa [lam] using l 2
    have b : x.f1.coeff (k + 1) = 0 := by simpa [lam] using l 3
    have c : x.f2.coeff (k + 1) = 0 := by simpa [lam] using l 4
    have d : x.h.coeff (k + 1) = 0 := by simpa [lam] using l 5
    have e : x.n0.coeff (k + 1) = 0 := by simpa [lam] using l 6
    have f : x.n1.coeff k = 0 := by simpa [lam] using l 7
    have g : x.n3.coeff k = 0 := by simpa [lam] using l 8
    simp only [show k + 1 + 1 - 1 = k + 1 by omega] at hg h1 h2 hh hn0
    simp only [show k + 1 + 1 - 2 = k by omega] at hn1 hn3
    refine ⟨fun _ => h0 (by omega), fun _ => hs (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [show k + 1 + 1 + 1 - 1 = k + 1 + 1 by omega,
        show k + 1 + 1 + 1 - 2 = k + 1 by omega]
    · exact dvd_step hg a
    · exact dvd_step h1 b
    · exact dvd_step h2 c
    · exact dvd_step hh d
    · exact dvd_step hn0 e
    · exact dvd_step hn1 f
    · exact dvd_step hn3 g

theorem lam_mul {m : ℕ} {y : Coord} (hy : Fil m y) (r : Coord) :
    lam m (y * r) = r.f0 • lam m y := by
  set c := r.f0
  set r' := r - algebraMap (ZMod 2) Coord c
  have hr' : r'.f0 = 0 := by simp [r', c, sub_eq_add_neg, CharTwo.add_self_eq_zero]
  have hsplit : y * r = y * r' + c • y := by
    rw [Algebra.smul_def, Algebra.commutes, ← mul_add, sub_add_cancel]
  rw [hsplit, lam_add, lam_eq_zero_of_Fil (Fil_mul_aug hy hr'), lam_smul, zero_add]

theorem eq_zero_of_Fil_large {y : Coord}
    (h : Fil (y.g.natDegree + y.f1.natDegree + y.f2.natDegree + y.h.natDegree +
      y.n0.natDegree + y.n1.natDegree + y.n3.natDegree + 3) y) : y = 0 := by
  obtain ⟨h0, hs, hg, h1, h2, hh, hn0, hn1, hn3⟩ := h
  have z : ∀ (p : (ZMod 2)[X]) (k : ℕ), p.natDegree < k → (X : (ZMod 2)[X]) ^ k ∣ p → p = 0 :=
    fun p k hp hd => eq_zero_of_dvd_of_natDegree_lt hd (by simpa using hp)
  exact eq_zero_of_coords (h0 (by omega)) (hs (by omega)) (z _ _ (by omega) hg)
    (z _ _ (by omega) h1) (z _ _ (by omega) h2) (z _ _ (by omega) hh) (z _ _ (by omega) hn0)
    (z _ _ (by omega) hn1) (z _ _ (by omega) hn3)

theorem coord_op_semiNoetherian : P_176.toPred Coordᵐᵒᵖ := by
  classical
  intro N hN
  have hex : ∃ m, ∃ Y ∈ N, ¬ Fil (m + 1) (unop Y) := by
    obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff _).mp hN
    refine ⟨(unop Y).g.natDegree + (unop Y).f1.natDegree + (unop Y).f2.natDegree +
      (unop Y).h.natDegree + (unop Y).n0.natDegree + (unop Y).n1.natDegree +
      (unop Y).n3.natDegree + 2, Y, hY, fun hF => hY0 ?_⟩
    have := eq_zero_of_Fil_large hF
    rw [← op_unop Y, this, op_zero]
  set m := Nat.find hex with hmdef
  obtain ⟨y, hyN, hyF⟩ := Nat.find_spec hex
  have hNF : ∀ Y ∈ N, Fil m (unop Y) := by
    intro Y hY
    rcases hm : m with _ | k
    · exact Fil_zero _
    · have := Nat.find_min hex (show k < m by omega)
      push Not at this
      exact this Y hY
  have hlam : lam m (unop y) ≠ 0 := fun h => hyF (Fil_succ_of_lam (hNF y hyN) h)
  obtain ⟨i, hi⟩ : ∃ i, lam m (unop y) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hlam (funext h)
  set μ : Coordᵐᵒᵖ → ZMod 2 := fun Y => lam m (unop Y) i with hμ
  have hμmul : ∀ Y ∈ N, ∀ R : Coordᵐᵒᵖ, μ (R * Y) = (unop R).f0 * μ Y := by
    intro Y hY R
    simp only [hμ, unop_mul, lam_mul (hNF Y hY), Pi.smul_apply, smul_eq_mul]
  have hμadd : ∀ Y Z, μ (Y + Z) = μ Y + μ Z := by
    intro Y Z
    simp only [hμ, unop_add, lam_add, Pi.add_apply]
  have hμsub : ∀ Y Z, μ (Y - Z) = μ Y - μ Z := by
    intro Y Z
    simp only [hμ, unop_sub, lam_sub, Pi.sub_apply]
  have hμ0 : μ 0 = 0 := by simp only [hμ, unop_zero, lam_zero, Pi.zero_apply]
  let M : Ideal Coordᵐᵒᵖ :=
    { carrier := {Y | Y ∈ N ∧ μ Y = 0}
      add_mem' := fun {Y Z} hY hZ => ⟨N.add_mem hY.1 hZ.1, by rw [hμadd, hY.2, hZ.2, add_zero]⟩
      zero_mem' := ⟨N.zero_mem, hμ0⟩
      smul_mem' := fun R Y hY => ⟨N.smul_mem R hY.1, by
        rw [smul_eq_mul, hμmul Y hY.1, hY.2, mul_zero]⟩ }
  refine ⟨M, fun Y hY => hY.1, fun h => ?_, fun M' h1 h2 => ?_⟩
  · have : y ∈ M := h ▸ hyN
    exact hi this.2
  · by_cases hle : M' ≤ M
    · exact Or.inl (le_antisymm hle h1)
    · right
      obtain ⟨Z, hZ, hZM⟩ := Set.not_subset.mp hle
      have hZN := h2 hZ
      have hμZ : μ Z = 1 := (DartLean.SemiArtinianCompletion.zmod2_cases (μ Z)).resolve_left fun h => hZM ⟨hZN, h⟩
      refine le_antisymm h2 fun Y hY => ?_
      rcases DartLean.SemiArtinianCompletion.zmod2_cases (μ Y) with h | h
      · exact h1 ⟨hY, h⟩
      · have : Y - Z ∈ M' := h1 ⟨N.sub_mem hY hZN, by rw [hμsub, h, hμZ, sub_self]⟩
        simpa using M'.add_mem this hZ

end R_113

/-- `RING_000113` is right semi-Noetherian (`PROP_000176`). -/
@[dart_ring_property]
theorem P_176_right_R_113 : P_176.right R_113 :=
  R_113.right_of_coord P_176 R_113.coord_op_semiNoetherian

end DartLean
