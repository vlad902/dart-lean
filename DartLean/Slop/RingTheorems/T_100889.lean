module

public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.Annihilators.McCoyKaschQuasiDuo
public import DartLean.Slop.PI.PITNilpotent
public import DartLean.Slop.RingTheorems.T_106
public import DartLean.Slop.RingTheorems.T_94
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingProperties.P_156.Def


@[expose] public section

universe u

open MulOpposite Polynomial

namespace DartLean

/-! # `T_100889` — perfect ∧ DCC on annihilators ∧ McCoy ⟹ Kasch (opposite side)

**Strengthening.**  The natural hypothesis *semiprimary* (`0:20`) is weakened: the proof only
uses that `R` is semiperfect and that `J` is T-nilpotent on the appropriate side, i.e. that `R` is
*left perfect* (`P_82.left`).  Semiprimary rings are perfect on both sides, so the semiprimary row
follows.

**Proof** (stated natively for the mirror `T_100889_right`: right perfect ∧ DCC on right
annihilators ∧ right McCoy ⟹ left Kasch; `T_100889` is this for `Rᵐᵒᵖ`).  Our own argument; no
statement was found in DaRT's publications.
1. *(PEIRCE-right, `peirce`.)*  For an idempotent `ε` and `q ∈ R[X]` with coefficients in
   `ε R (1 - ε)`, `f = ε + X q` and `g = (1 - ε) - X q` satisfy `f g = 0`; right McCoy gives
   `r ≠ 0` with `ε r = 0` and `q_i r = 0` for all `i`.
2. *(`exists_ann`.)*  Let `e ≠ 0` be idempotent, `ε = 1 - e`.  Every right annihilator
   `r({ε} ∪ U)`, `U ⊆ εRe` finite, is nonzero by step 1.  If `W = r(εR)` were `0`, each such
   annihilator would contain some `w` with `ε s w ≠ 0`, and adding `u = ε s e` to `U` shrinks it
   strictly; dependent choice then builds a strictly descending chain of right annihilators,
   contradicting DCC.  So `W ≠ 0`.
3. *(`exists_ann_jacobson`.)*  `W` is a left ideal; right T-nilpotence of `J` (products
   `j_n ⋯ j_0` eventually vanish) gives `0 ≠ y ∈ W` with `J y = 0`.
4. *(Kasch.)*  For a maximal left ideal `m`, semiperfectness gives a local idempotent `e` with
   `1 - e ∈ m` and `m ∩ R e ⊆ J` (`ContKasch.exists_local_of_isMaximal`).  With `y` from step 3,
   `y = e y`, and for `x ∈ m`, `x e ∈ m ∩ R e ⊆ J`, so `x y = x e y = 0`.  Every maximal left
   ideal has a nonzero right annihilator: `R` is left Kasch (`p81_left_of_forall_isMaximal_ann`).
-/

namespace T100889

variable {R : Type u} [Ring R]

/-- DCC on right annihilators, elementwise. -/
def DCCRightAnn (R : Type u) [Ring R] : Prop :=
  ∀ c : ℕ → Set R, (∀ n, ∃ X : Set R, c n = {a | ∀ x ∈ X, x * a = 0}) →
    (∀ n, c (n + 1) ⊆ c n) → ∃ n, c n ⊆ c (n + 1)

/-- `P_90.right` is DCC on right annihilators. -/
theorem dccRightAnn_of_P_90_right (h : P_90.right R) : DCCRightAnn R := by
  intro c hc hmono
  have hc' : ∀ n, ∃ X : Set Rᵐᵒᵖ, unop ⁻¹' c n = {a : Rᵐᵒᵖ | ∀ x ∈ X, a * x = 0} := by
    intro n
    obtain ⟨X, hX⟩ := hc n
    refine ⟨unop ⁻¹' X, ?_⟩
    ext a
    simp only [Set.mem_preimage, hX, Set.mem_ofPred_eq]
    constructor
    · intro ha x hx
      apply unop_injective
      simpa using ha _ hx
    · intro ha x hx
      have := congrArg unop (ha (op x) hx)
      simpa using this
  obtain ⟨n, hn⟩ := h (fun n => unop ⁻¹' c n) hc' (fun n => Set.preimage_mono (hmono n))
  exact ⟨n, fun a ha => hn (show op a ∈ unop ⁻¹' c n from ha)⟩

/-- **PEIRCE-right.** -/
theorem peirce (h156 : P_156.right R) {ε : R} (hε : IsIdempotentElem ε) (hε0 : ε ≠ 0)
    (hε1 : 1 - ε ≠ 0) (q : R[X])
    (hq : ∀ i, ε * q.coeff i = q.coeff i ∧ q.coeff i * ε = 0) :
    ∃ r : R, r ≠ 0 ∧ ε * r = 0 ∧ ∀ i, q.coeff i * r = 0 := by
  have hXc : ∀ p : R[X], p * X = X * p := fun p => (commute_X p).eq.symm
  have h1 : C ε * q = q := by
    ext i; rw [coeff_C_mul, (hq i).1]
  have h2 : q * C (1 - ε) = q := by
    ext i; rw [coeff_mul_C, mul_sub, mul_one, (hq i).2, sub_zero]
  have h3 : q * q = 0 := by
    ext n
    rw [coeff_mul, coeff_zero]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← (hq p.2).1, ← mul_assoc, (hq p.1).2, zero_mul]
  have h4 : C ε * C (1 - ε) = 0 := by
    rw [← C_mul, mul_sub, mul_one, hε.eq, sub_self, C_0]
  set f : R[X] := C ε + X * q with hf
  set g : R[X] := C (1 - ε) - X * q with hg
  have hfg : f * g = 0 := by
    have e1 : C ε * (X * q) = X * q := by rw [← mul_assoc, hXc (C ε), mul_assoc, h1]
    have e2 : X * q * C (1 - ε) = X * q := by rw [mul_assoc, h2]
    have e3 : X * q * (X * q) = 0 := by rw [mul_assoc, ← mul_assoc q, hXc, mul_assoc, h3,
      mul_zero, mul_zero]
    rw [hf, hg, add_mul, mul_sub, mul_sub, h4, e1, e2, e3]
    abel
  have hf0 : f.coeff 0 = ε := by simp [hf]
  have hfs : ∀ i, f.coeff (i + 1) = q.coeff i := by intro i; simp [hf, coeff_C_succ]
  have hg0 : g.coeff 0 = 1 - ε := by simp [hg]
  obtain ⟨r, hr, hfr⟩ := McCoyKaschQD.exists_mul_coeff_eq_zero_of_P_156_right h156
    (fun h => hε0 (by rw [← hf0, h, coeff_zero]))
    (fun h => hε1 (by rw [← hg0, h, coeff_zero])) hfg
  refine ⟨r, hr, by rw [← hf0]; exact hfr 0, fun i => by rw [← hfs]; exact hfr (i + 1)⟩

/-- The polynomial `x₀ + x₁ X + ⋯` of a list. -/
noncomputable def lpoly : List R → R[X]
  | [] => 0
  | x :: L => C x + X * lpoly L

theorem coeff_lpoly (P : R → Prop) (h0 : P 0) :
    ∀ L : List R, (∀ x ∈ L, P x) → ∀ i, P ((lpoly L).coeff i)
  | [], _, i => by simpa [lpoly] using h0
  | x :: L, hL, 0 => by simpa [lpoly] using hL x (List.mem_cons_self ..)
  | x :: L, hL, i + 1 => by
    simpa [lpoly, coeff_C_succ] using
      coeff_lpoly P h0 L (fun y hy => hL y (List.mem_cons_of_mem _ hy)) i

theorem exists_coeff_lpoly : ∀ L : List R, ∀ x ∈ L, ∃ i, (lpoly L).coeff i = x
  | [], x, hx => absurd hx (List.not_mem_nil)
  | y :: L, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨0, by simp [lpoly]⟩
    · obtain ⟨i, hi⟩ := exists_coeff_lpoly L x hx
      exact ⟨i + 1, by simpa [lpoly, coeff_C_succ] using hi⟩

/-- **Step 2.**  DCC on right annihilators ∧ right McCoy: `r((1 - e) R) ≠ 0` for every nonzero
idempotent `e`. -/
theorem exists_ann (h90 : DCCRightAnn R) (h156 : P_156.right R) {e : R}
    (he : IsIdempotentElem e) (he0 : e ≠ 0) : ∃ w : R, w ≠ 0 ∧ ∀ r, (1 - e) * r * w = 0 := by
  by_cases h1 : 1 - e = 0
  · exact ⟨e, he0, fun r => by rw [h1, zero_mul, zero_mul]⟩
  by_contra hW
  push Not at hW
  set ε := 1 - e with hεdef
  have hε : IsIdempotentElem ε := he.one_sub
  have hε1 : 1 - ε ≠ 0 := by rw [hεdef, sub_sub_cancel]; exact he0
  let S : R → Prop := fun x => ε * x = x ∧ x * ε = 0
  have stage : ∀ L : List R, (∀ x ∈ L, S x) → ∃ u, S u ∧ ∃ w : R, ε * w = 0 ∧
      (∀ x ∈ L, x * w = 0) ∧ u * w ≠ 0 := by
    intro L hL
    obtain ⟨r, hr0, hεr, hqr⟩ := peirce h156 hε h1 hε1 (lpoly L)
      (coeff_lpoly S ⟨mul_zero ε, zero_mul ε⟩ L hL)
    obtain ⟨s, hs⟩ := hW r hr0
    have her : e * r = r := by
      have : (1 - e) * r = 0 := hεr
      rw [sub_mul, one_mul, sub_eq_zero] at this; exact this.symm
    refine ⟨ε * s * e, ⟨?_, ?_⟩, r, hεr, fun x hx => ?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, hε.eq]
    · rw [mul_assoc, hεdef, mul_sub, mul_one, he.eq, sub_self, mul_zero]
    · obtain ⟨i, rfl⟩ := exists_coeff_lpoly L x hx; exact hqr i
    · rw [mul_assoc, her]; exact hs
  let T := {L : List R // ∀ x ∈ L, S x}
  choose nxt hnS w hw1 hwL hnw using fun L : T => stage L.val L.property
  let seq : ℕ → T := fun n => Nat.rec ⟨[], by simp⟩
    (fun _ L => (⟨nxt L :: L.val, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hnS L
      · exact L.property x hx⟩ : T)) n
  have hseq : ∀ n, (seq (n + 1)).val = nxt (seq n) :: (seq n).val := fun n => rfl
  let c : ℕ → Set R := fun n => {a | ∀ x ∈ {x | x = ε ∨ x ∈ (seq n).val}, x * a = 0}
  obtain ⟨n, hn⟩ := h90 c (fun n => ⟨_, rfl⟩) (by
    intro n a ha x hx
    rcases hx with hx | hx
    · exact ha x (Or.inl hx)
    · exact ha x (Or.inr (by rw [hseq]; exact List.mem_cons_of_mem _ hx)))
  have hwc : w (seq n) ∈ c n := by
    rintro x (rfl | hx)
    · exact hw1 _
    · exact hwL _ x hx
  exact hnw (seq n) (hn hwc _ (Or.inr (by rw [hseq]; exact List.mem_cons_self ..)))

/-- **Step 3.**  Right T-nilpotence of `J`: the left ideal `r((1 - e) R)` contains a nonzero `y`
with `J y = 0`. -/
theorem exists_ann_jacobson (h97 : P_97.right R) {e w : R} (hw0 : w ≠ 0)
    (hw : ∀ r, (1 - e) * r * w = 0) :
    ∃ y : R, y ≠ 0 ∧ (∀ r, (1 - e) * r * y = 0) ∧ ∀ j ∈ Ring.jacobson R, j * y = 0 := by
  by_contra hno
  push Not at hno
  let P : R → Prop := fun z => z ≠ 0 ∧ ∀ r, (1 - e) * r * z = 0
  have step : ∀ z, P z → ∃ j ∈ (Ring.jacobson R : Set R), P (j * z) := by
    rintro z ⟨hz0, hz⟩
    obtain ⟨j, hj, hjz⟩ := hno z hz0 hz
    exact ⟨j, hj, hjz, fun r => by rw [← mul_assoc, mul_assoc _ r j]; exact hz _⟩
  obtain ⟨a, ha, hP⟩ := PITNil.exists_seq_left _ P step ⟨hw0, hw⟩
  obtain ⟨n, hn⟩ := h97 (fun i => op (a i))
    (fun i => TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (ha i))
  have h1 := PITNil.op_lChain a 1 (n + 1)
  rw [op_one, PITNil.rChain_one_eq_prod, hn] at h1
  have h2 : PITNil.lChain a 1 (n + 1) = 0 := by simpa using congrArg unop h1
  apply (hP (n + 1)).1
  rw [← one_mul w, PITNil.lChain_mul, h2, zero_mul]

/-- **Core**: semiperfect ∧ `J` right T-nilpotent ∧ DCC on right annihilators ∧ right McCoy ⟹
left Kasch. -/
theorem P_81_left (hR : IsSemiperfectRing R) (h97 : P_97.right R) (h90 : DCCRightAnn R)
    (h156 : P_156.right R) : P_81.left R := by
  apply p81_left_of_forall_isMaximal_ann
  intro m hm
  obtain ⟨e, he, h1e, hJ⟩ := ContKasch.exists_local_of_isMaximal hR hm
  obtain ⟨w, hw0, hw⟩ := exists_ann h90 h156 he.isIdempotentElem he.ne_zero
  obtain ⟨y, hy0, hy, hJy⟩ := exists_ann_jacobson h97 hw0 hw
  refine ⟨y, hy0, fun x hx => ?_⟩
  have hey : e * y = y := by
    have := hy 1
    rw [mul_one, sub_mul, one_mul, sub_eq_zero] at this; exact this.symm
  have hxe : x * e ∈ m := by
    have : x * e = x - x * (1 - e) := by noncomm_ring
    rw [this]; exact m.sub_mem hx (m.mul_mem_left x h1e)
  rw [← hey, ← mul_assoc]
  exact hJy _ (hJ x hxe)

end T100889

/-- **T_100889, mirror** (native form): right perfect ∧ DCC on right annihilators ∧ right McCoy ⟹
left Kasch. -/
theorem T_100889_right {R : Type u} [Ring R] :
    P_82.right R ∧ P_90.right R ∧ P_156.right R → P_81.left R := by
  rintro ⟨h82, h90, h156⟩
  exact T100889.P_81_left (ContKasch.isSemiperfectRing_of_P_25 (T_106 (Or.inr h82))) h82.2
    (T100889.dccRightAnn_of_P_90_right h90) h156

/-- **T_100889** (`T_100889/LOG.yaml`, `2:82 ∧ 2:90 ∧ 2:156 ⟹ 3:81`): *a left perfect ring with DCC on
left annihilators that is left McCoy is right Kasch.*  (Strengthens the semiprimary
hypothesis to left perfect.) -/
@[dart_ring_theorem]
theorem T_100889 {R : Type u} [Ring R] :
    P_82.left R ∧ P_90.left R ∧ P_156.left R → P_81.right R := by
  rintro ⟨h82, h90, h156⟩
  exact T_100889_right (R := Rᵐᵒᵖ) ⟨P_82.well_defined (RingEquiv.opOp R) h82,
    P_90.well_defined (RingEquiv.opOp R) h90, P_156.well_defined (RingEquiv.opOp R) h156⟩

/-- The version with semiprimary in place of left perfect. -/
theorem T_100889_of_P_20 {R : Type u} [Ring R] :
    P_20 R ∧ P_90.left R ∧ P_156.left R → P_81.right R := by
  rintro ⟨h20, h90, h156⟩
  exact T_100889 ⟨(T_94 h20).1, h90, h156⟩

end DartLean
