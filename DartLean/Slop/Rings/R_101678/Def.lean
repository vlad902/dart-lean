module

public import DartLean.Slop.Rings.R_101678.Detector
public import DartLean.Slop.Rings.R_101678.LowerModule
public import DartLean.Slop.Rings.R_101678.TriangularOre

@[expose] public section

/-! # The triangular ring whose full matrix corner fails Ore

The upper diagonal is the opposite endomorphism ring of a Weyl ideal.
Its action on the localized dual detects saturation. The polynomial
variable acts through a square presentation on the main off-diagonal
summand, and as an invertible map on the detector and residue summands.
-/

namespace DartLean.R_101678

noncomputable section

open WeylIdeal MulOpposite Polynomial Triangular
open scoped _root_.Matrix

abbrev M := LowerModule B P Detector

/-- The non-Ore triangular ring used as the full corner. -/
abbrev RingType := Triangular B ℚ[X] M

private theorem detector_x_injective :
    Function.Injective (fun f : Detector ↦ op (X : ℚ[X]) • f) := by
  intro f g h
  simpa only [Detector.x_smul] using h

private theorem module_x_injective :
    Function.Injective (fun f : M ↦ op (X : ℚ[X]) • f) :=
  LowerModule.x_injective (A := B) x_smul_injective detector_x_injective

theorem not_ore : ¬ P_94.left RingType := by
  obtain ⟨f, hf⟩ := not_forall.mp x_not_surjective
  apply not_ore_of_off_diagonal (t := X) (x := (f, 0, 0))
  · exact regular_mk 0 (isRegular_one.mem_nonZeroDivisors)
      (mem_nonZeroDivisors_iff_ne_zero.mpr X_ne_zero) (by intro x y h; simpa only [one_smul] using h) module_x_injective
  · intro ⟨r, hr⟩
    apply isUnit_of_saturated
    apply (Detector.injective_iff r.fst.1).mp
    intro d e he
    have hinj : Function.Injective (fun x : M ↦ r.fst.1 • x) :=
      upper_injective_of_regular (a := r.fst.1) (b := r.fst.2) (m := r.snd.val)
        (by simpa only [mk_fst_snd] using hr)
    exact congrArg (fun x : M ↦ x.2.1)
      (hinj (show r.fst.1 • ((0, d, 0) : M) = r.fst.1 • ((0, e, 0) : M) by
        change ((r.fst.1 • 0 : P), (r.fst.1 • d), (r.fst.1 • 0)) =
          ((r.fst.1 • 0 : P), (r.fst.1 • e), (r.fst.1 • 0))
        change r.fst.1 • d = r.fst.1 • e at he
        rw [he]))
  · intro y h
    exact hf ⟨y.1, congrArg (fun z : M ↦ z.1) h⟩

abbrev Upper := Matrix (Fin 2) (Fin 2) B
abbrev Lower := Matrix (Fin 2) (Fin 2) ℚ[X]
abbrev Off := MatrixBimodule (Fin 2) B ℚ[X] M

private def goodDenom : Submonoid Upper where
  carrier := {G | Good (matrixEndEquiv G).unop}
  one_mem' := matrix_good_one
  mul_mem' := matrix_good_mul

private theorem good_of_upper_action {G : Upper}
    (h : Function.Injective (fun w : Off ↦ G • w)) :
    Good (matrixEndEquiv G).unop := by
  apply (Detector.column_injective_iff G).mp
  intro v w hvw
  let embed (u : Fin 2 → Detector) : Off := fun i _ ↦ (0, u i, 0)
  have hlift (u : Fin 2 → Detector) : G • embed u = embed (fun i ↦ ∑ k, G i k • u k) := by
    funext i j
    change (∑ k, G i k • ((0, u k, 0) : M)) = ((0, ∑ k, G i k • u k, 0) : M)
    simp [Fin.sum_univ_two]
  have heq : embed v = embed w := h (by
    change G • embed v = G • embed w
    rw [hlift, hlift]
    exact congrArg embed hvw)
  funext i
  exact congrArg (fun z : Off ↦ (z i 0).2.1) heq

private theorem good_column_regular {G : Upper} (hG : Good (matrixEndEquiv G).unop) :
    Function.Injective (fun v : Fin 2 → B ↦ fun i ↦ ∑ k, G i k * v k) := by
  intro v w h
  let embed (z : Fin 2 → B) : Upper := fun i _ ↦ z i
  have h' : G * embed v = G * embed w := by
    ext i j
    exact congrFun h i
  have he := (matrix_regular hG).left h'
  funext i
  exact congrArg (fun z : Upper ↦ z i 0) he

private theorem good_upper_action {G : Upper} (hG : Good (matrixEndEquiv G).unop) :
    Function.Injective (fun w : Off ↦ G • w) := by
  intro v w h
  have hp (j : Fin 2) : (fun i ↦ (v i j).1) = fun i ↦ (w i j).1 := by
    apply presentation_column_action_injective hG
    funext i
    simpa [matrixBimodule_smul_apply, Fin.sum_univ_two] using congrArg (fun z : Off ↦ (z i j).1) h
  have hd (j : Fin 2) : (fun i ↦ (v i j).2.1) = fun i ↦ (w i j).2.1 := by
    apply (Detector.column_injective_iff G).mpr hG
    funext i
    simpa [matrixBimodule_smul_apply, Fin.sum_univ_two] using congrArg (fun z : Off ↦ (z i j).2.1) h
  have hs (j : Fin 2) (p : SpectatorIndex) (x : AdjoinRoot p.val) :
      (fun i ↦ (v i j).2.2 p x) = fun i ↦ (w i j).2.2 p x := by
    apply good_column_regular hG
    funext i
    simpa [matrixBimodule_smul_apply, Fin.sum_univ_two] using congrArg (fun z : Off ↦ (z i j).2.2 p x) h
  funext i j
  apply Prod.ext (congrFun (hp j) i)
  apply Prod.ext (congrFun (hd j) i)
  funext p
  exact LinearMap.ext fun x ↦ congrFun (hs j p x) i

private theorem spectator_x_surjective (p : SpectatorIndex) :
    Function.Surjective (fun f : Spectator p.val B ↦ op (X : ℚ[X]) • f) := by
  let : Fact (Irreducible p.val) := ⟨p.property.2.1⟩
  have hx : AdjoinRoot.mk p.val X ≠ 0 := by
    intro h
    have hd := AdjoinRoot.mk_eq_zero.mp h
    have ha := p.property.2.1.associated_of_dvd (irreducible_X (R := ℚ)) hd
    exact p.property.2.2 (by
      simpa only [p.property.1.normalize_eq_self, monic_X.normalize_eq_self] using
        normalize_eq_normalize_iff_associated.mpr ha)
  intro f
  refine ⟨Spectator.pre (AdjoinRoot.mk p.val X)⁻¹ f, LinearMap.ext fun x ↦ ?_⟩
  change f ((AdjoinRoot.mk p.val X)⁻¹ * (AdjoinRoot.mk p.val X * x)) = f x
  rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]

private theorem spectator_pow_surjective (p : SpectatorIndex) (m : ℕ) :
    Function.Surjective (fun f : Spectator p.val B ↦ op ((X : ℚ[X]) ^ m) • f) := by
  induction m with
  | zero => intro f; exact ⟨f, by simp⟩
  | succ m ih =>
    intro f
    obtain ⟨g, hg⟩ := ih f
    obtain ⟨h, hh⟩ := spectator_x_surjective p g
    refine ⟨h, ?_⟩
    change op ((X : ℚ[X]) ^ (m + 1)) • h = f
    change op (X : ℚ[X]) • h = g at hh
    change op ((X : ℚ[X]) ^ m) • g = f at hg
    rw [pow_succ', op_mul, mul_smul, hh, hg]

private theorem detector_pow (m : ℕ) (d : Detector) :
    op ((X : ℚ[X]) ^ m) • d = d := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', op_mul, mul_smul, Detector.x_smul, ih]

private theorem clear_off (T : Lower) {c : ℚ} {m : ℕ}
    (hc : c ≠ 0) (ht : T.det = C c * X ^ m) (w : Off) :
    ∃ G ∈ goodDenom, ∃ w' : Off, G • w = op T • w' := by
  obtain ⟨G, hG, b, hb⟩ := presentation_matrix_clear m (fun i j ↦ (w i j).1)
  let z : Off := G • w
  choose u hu using fun (i j : Fin 2) (p : SpectatorIndex) ↦
    spectator_pow_surjective p m ((z i j).2.2 p)
  let v : Off := fun i j ↦ (b i j, (z i j).2.1, u i j)
  obtain ⟨w', hw'⟩ := LowerModule.matrix_smul_clear T hc ht v
  refine ⟨G, hG, w', ?_⟩
  rw [hw']
  funext i j
  apply Prod.ext
  · simpa [z, v, matrixBimodule_smul_apply, Fin.sum_univ_two] using hb i j
  apply Prod.ext
  · exact (detector_pow m _).symm
  funext p
  exact (hu i j p).symm

private theorem lower_regular (t : ℚ[X]) (ht : t ≠ 0) :
    (t • (1 : Lower)) ∈ nonZeroDivisors Lower := by
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro b hb
    rw [Matrix.smul_mul, one_mul] at hb
    funext i j
    have h := congrFun (congrFun hb i) j
    exact (mul_eq_zero.mp h).resolve_left ht
  · intro b hb
    rw [Matrix.mul_smul, mul_one] at hb
    funext i j
    have h := congrFun (congrFun hb i) j
    exact (mul_eq_zero.mp h).resolve_left ht

local instance : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr i_ne_bot

theorem matrix_ore : P_94.left (Matrix (Fin 2) (Fin 2) RingType) := by
  apply P_94_transfer (Triangular.matrixEquiv (A := B) (B := ℚ[X]) (M := M)).symm
  apply ore_of_diagonal_clearing goodDenom
  · intro G hG
    exact ⟨(matrix_regular hG).mem_nonZeroDivisors, good_upper_action hG⟩
  · intro G T u h
    exact good_of_upper_action (upper_injective_of_regular h)
  · intro A G hG
    obtain ⟨d, b, hd, h⟩ := matrix_good_transporter hG A
    exact ⟨d, hd, b, h⟩
  · intro G T u h
    obtain ⟨c, hc, m, hm⟩ := LowerModule.det_eq_C_mul_X_pow T (lower_injective_of_regular h)
    have hdet : T.det ≠ 0 := by rw [hm]; exact mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero)
    refine ⟨T.det • (1 : Lower), lower_regular T.det hdet, ?_, ?_⟩
    · apply LowerModule.matrix_smul_injective (A := B) _ (pow_ne_zero 2 hc)
        (m := m * 2) _ x_smul_injective detector_x_injective
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hm, mul_pow, ← map_pow, ← pow_mul]
    · intro b
      refine ⟨b * T.adjugate, ?_⟩
      rw [mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  · intro G T u h w
    obtain ⟨c, hc, m, hm⟩ := LowerModule.det_eq_C_mul_X_pow T (lower_injective_of_regular h)
    exact clear_off T hc hm w

end
end DartLean.R_101678
