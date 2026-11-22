module

public import DartLean.Slop.QuasiFrobenius.UtumiArtinianQF
public import DartLean.Slop.CSContinuous.SemiperfectContinuous
public import DartLean.Slop.RingTheorems.T_138
public import DartLean.Slop.RingTheorems.T_151
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.CSContinuous.QuasiContinuousSemiperfect
public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Nicholson–Yousif, Theorem 4.22: left continuous + right CS + ACC on left annihilators ⟹ QF

Nicholson–Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts 158 (2003), Theorem 4.22 (3) ⟹ (1)
(with right CS for N–Y's right min-CS).  The proof avoids N–Y's Lemma 4.21 / Thm 3.38 / 3.31
(quotient-ring induction, min-PF rings) and reuses Utumi's duality count
(`DartLean/Slop/QuasiFrobenius/UtumiArtinianQF.lean`).  `l`/`r` are one-sided annihilators, `Sl = r(J)`,
`Sr = l(J)`.

* `inf_ne_bot_of_le_span` / `exists_mul_eq_of_mem_socle` — CS alone (no C2) makes `R f` uniform
  for a local idempotent `f` (Zorn inside `R f`); `exists_mul_eq_right` is the right-CS mirror.
* `isSemiprimaryRing` — left continuous + ACC on left annihilators ⟹ semiprimary (I-finite,
  N–Y Thm 4.27, Mewborn–Winton); `isEssential_socle` — semiprimary ⟹ `Sl` essential.
* `jac_mul_eq_zero` — `Sr ⊆ Sl` (N–Y Lemma 4.5 (2) mirrored, via the left Kasch elements of
  `ContKasch.exists_isMinElt_mul_ne_zero`); `Sl ⊆ Sr` is `ContKasch.socle_mul_jacobson`.
* `rAnn_wcovBy_of` / `lAnn_wcovBy_of` — `UtumiQF.rAnn_wcovBy`/`lAnn_wcovBy` abstracted over the
  elementwise "dual of a simple is 0 or simple"; supplied by `hEM_right` (left continuous + right
  CS) and `hEM_left` (left CS + `Sr ⊆ Sl`), so right C2 is never needed.
* `isNoetherian_rAnn_jacobson` (`Sl` is a finite sum of simple right ideals) and
  `isNoetherian_op` (`r(Jᵐ) = r(F)`, `F` finite by `exists_finset_rightAnn`, and
  `x ↦ (f x)_{f ∈ F}` embeds `r(Jᵐ⁺¹)/r(Jᵐ)` in `Slᶠ`) ⟹ right Noetherian ⟹ right Artinian
  (Hopkins–Levitzki); `isArtinianRing_of_lAnn_wcovBy` then gives left Artinian.
* `P_19_of_continuous_of_cs` — `IkedaDuality.galois_eq` both ways ⟹ dual ⟹ QF.
-/

namespace NY422

open IkedaDuality ContKasch

variable {R : Type u} [Ring R]

/-! ### CS alone: `R f` is uniform for a local idempotent `f` -/

/-- **An indecomposable summand of a CS ring is uniform** (left CS only, no C2): for a local
idempotent `f`, any two nonzero left ideals inside `R f` meet
(`CSOrthFinite.inf_ne_bot_of_le_span_of_indecomposable`). -/
theorem inf_ne_bot_of_le_span (hcs : IsCSRing R) {f : R} (hf : IsLocalIdempotent f)
    {A B : Ideal R} (hA : A ≤ Ideal.span {f}) (hB : B ≤ Ideal.span {f}) (hA0 : A ≠ ⊥)
    (hB0 : B ≠ ⊥) : A ⊓ B ≠ ⊥ :=
  CSOrthFinite.inf_ne_bot_of_le_span_of_indecomposable hcs hf.isIdempotentElem
    (fun hI hle hne => ContKasch.span_eq_of_isCompl hf hI hle hne) hA hB hA0 hB0

/-- **`R f` is uniform, socle form** (left CS only, `f` local): for nonzero `y ∈ R f` and any `z`
in the left socle, `z f ∈ R y`. -/
theorem exists_mul_eq_of_mem_socle (hcs : IsCSRing R) {f y z : R} (hf : IsLocalIdempotent f)
    (hy0 : y ≠ 0) (hyf : y * f = y) (hz : z ∈ Ring.socle R) : ∃ s : R, z * f = s * y := by
  have hfi := hf.isIdempotentElem
  have hle : Ring.socle R ≤ Submodule.comap (LinearMap.toSpanSingleton R R f) (Ideal.span {y}) := by
    refine TauCeti.socle_le fun p hp => fun k hk => ?_
    have hat : IsAtom p := isSimpleModule_iff_isAtom.mp hp
    simp only [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    by_cases hkf : k * f = 0
    · rw [hkf]; exact zero_mem _
    have hk0 : k ≠ 0 := fun h0 => hkf (by rw [h0, zero_mul])
    have hmin : IsMinElt (k * f) := (isMinElt_of_isAtom hat hk hk0).mul_right hkf
    have hspan : ∀ x, x * f = x → Ideal.span {x} ≤ Ideal.span {f} := fun x hx => by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self hfi).mpr hx
    have hne := inf_ne_bot_of_le_span hcs hf (hspan _ (by rw [mul_assoc, hfi.eq]))
      (hspan y hyf) (fun h0 => hkf (Ideal.span_singleton_eq_bot.mp h0))
      (fun h0 => hy0 (Ideal.span_singleton_eq_bot.mp h0))
    obtain ⟨w, ⟨hw1, hw2⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hw1
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hw2
    obtain ⟨u, hu⟩ := hmin.2 p hw0
    exact Ideal.mem_span_singleton'.mpr ⟨u * q, by rw [mul_assoc, hq, hu]⟩
  have := hle hz
  simp only [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul] at this
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp this
  exact ⟨s, hs.symm⟩

/-- A local idempotent of `Rᵐᵒᵖ` is a local idempotent of `R`. -/
theorem isLocalIdempotent_unop {e : Rᵐᵒᵖ} (he : IsLocalIdempotent e) :
    IsLocalIdempotent e.unop := by
  refine ⟨?_, fun h => he.ne_zero (unop_injective (h.trans unop_zero.symm)), fun a hea hae => ?_⟩
  · change e.unop * e.unop = e.unop
    rw [← unop_mul, he.isIdempotentElem.eq]
  have hea' : op a * e = op a := by rw [← op_unop e, ← op_mul, hea]
  have hae' : e * op a = op a := by rw [← op_unop e, ← op_mul, hae]
  rcases he.mem_jacobson_or_isUnit (op a) hae' hea' with hJ | ⟨b, heb, hbe, hab, hba⟩
  · exact Or.inl (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp hJ)
  · refine Or.inr ⟨b.unop, ?_, ?_, ?_, ?_⟩
    · rw [← unop_mul, hbe]
    · rw [← unop_mul, heb]
    · rw [← unop_op a, ← unop_mul, hba]
    · rw [← unop_op a, ← unop_mul, hab]

/-! ### Semiprimary: left continuous + ACC on left annihilators -/

/-- **The ACC on left annihilators makes `R` orthogonally finite** (mirror of
`IkedaNakayama.orthogonallyFinite_of_p89_right`). -/
theorem orthogonallyFinite_of_p89_left (h : P_89.left R) : OrthogonallyFinite R := by
  rintro ⟨g, hg, hne⟩
  set X : ℕ → Set R := fun n => {x : R | ∃ m, n ≤ m ∧ x = g m} with hX
  set f : ℕ → Set R := fun n => {a : R | ∀ x ∈ X n, a * x = 0} with hf
  have hmono : ∀ n, f n ⊆ f (n + 1) := by
    intro n a ha x hx
    obtain ⟨m, hm, rfl⟩ := hx
    exact ha _ ⟨m, Nat.le_of_succ_le hm, rfl⟩
  have hmem : ∀ n, g n ∈ f (n + 1) := by
    intro n x hx
    obtain ⟨m, hm, rfl⟩ := hx
    exact hg.ortho (show n ≠ m by omega)
  have hnot : ∀ n, g n ∉ f n := fun n hc => hne n (by
    have := hc _ ⟨n, le_rfl, rfl⟩
    rwa [(hg.idem n).eq] at this)
  obtain ⟨n, hn⟩ := h f (fun n => ⟨X n, rfl⟩) hmono
  exact hnot n (hn (hmem n))

/-- **Left continuous + ACC on left annihilators ⟹ semiprimary** (part of N–Y Lemma 4.21):
I-finite (`orthogonallyFinite_of_p89_left`) + left continuous ⟹ semiperfect with `J ⊆ Z_l`
(N–Y Thm 4.27), and Mewborn–Winton makes `J` nilpotent. -/
theorem isSemiprimaryRing (hl : P_92.left R) (h89 : P_89.left R) : IsSemiprimaryRing R := by
  have h39 : OrthogonallyFinite R := orthogonallyFinite_of_p89_left h89
  obtain ⟨hsp, -, hJZ⟩ := QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular
    (isAnnSplitRing_of_p109 (T_138 hl)) h39 (p83_left_of_isC2Ring hl.2 (T_151 h39))
  exact ⟨hsp.1, isNilpotent_of_wellFoundedGT_leftAnnihilator
    (wellFoundedGT_leftAnnihilatorPoset h89) (fun _ ha r => Ideal.mul_mem_right r _ ha) hJZ⟩

/-- **The left socle of a semiprimary ring is essential**: for `x ≠ 0` pick `a ∈ Jᵏ` with
`a x ≠ 0`, `k` maximal; then `J a x = 0`. -/
theorem isEssential_socle [IsSemiprimaryRing R] : IsEssential (Ring.socle R) := by
  classical
  intro L hL hcon
  obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  have hex : ∃ m, ∀ a ∈ Ring.jacobson R ^ m, a * x = 0 :=
    ⟨n, fun a ha => by
      rw [hn, Ideal.zero_eq_bot, Submodule.mem_bot] at ha
      rw [ha, zero_mul]⟩
  have hm0 : Nat.find hex ≠ 0 := fun h => hx0 (by
    have := Nat.find_spec hex 1 (by rw [h, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    rwa [one_mul] at this)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hnot := Nat.find_min hex (show k < Nat.find hex by omega)
  push Not at hnot
  obtain ⟨a, ha, hax⟩ := hnot
  apply hax
  have hmem : a * x ∈ Ring.socle R ⊓ L := by
    refine ⟨rightAnnihilatorIdeal_jacobson_le_socle R (mem_rightAnnihilatorIdeal.mpr
      fun j hj => ?_), Ideal.mul_mem_left L a hxL⟩
    rw [← mul_assoc]
    refine Nat.find_spec hex _ ?_
    rw [hk, Nat.succ_eq_add_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [zero_add, Submodule.pow_one]
      exact Ideal.mul_mem_right _ _ hj
    · rw [Submodule.pow_succ' _ hk0.ne']
      exact Submodule.mul_mem_mul hj ha
  rwa [hcon, Submodule.mem_bot] at hmem

/-! ### Uniformity and the socles -/

section Socles

variable (hR : IsSemiperfectRing R)
include hR

/-- `J b = 0 ⟹ b ∈ Sl` in a semiperfect ring. -/
theorem mem_socle_of_jac_mul {b : R} (hb : ∀ j ∈ Ring.jacobson R, j * b = 0) : b ∈ Ring.socle R :=
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hR.1
  rightAnnihilatorIdeal_jacobson_le_socle R (mem_rightAnnihilatorIdeal.mpr hb)

/-- **`e R` is uniform, socle form** (right CS only, `e` local): for nonzero `k ∈ e R` and any `z`
with `z J = 0`, `e z ∈ k R`. -/
theorem exists_mul_eq_right (hrcs : IsCSRing Rᵐᵒᵖ) {e k z : R} (he : IsLocalIdempotent e)
    (hk0 : k ≠ 0) (hek : e * k = k) (hz : ∀ j ∈ Ring.jacobson R, z * j = 0) :
    ∃ c : R, e * z = k * c := by
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hR.1
  have hzop : op z ∈ Ring.socle Rᵐᵒᵖ := Dieudonne.op_mem_socle_op_iff_mem_socleRight.mpr hz
  obtain ⟨s, hs⟩ := exists_mul_eq_of_mem_socle hrcs (KaschCS.isLocalIdempotent_op he)
    (y := op k) (fun h0 => hk0 (op_injective (h0.trans op_zero.symm)))
    (by rw [← op_mul, hek]) hzop
  exact ⟨s.unop, op_injective (by rw [op_mul, op_mul, op_unop]; exact hs)⟩

/-- **`Sr ⊆ Sl`** (N–Y Lemma 4.5 (2), mirrored): semiperfect, left continuous with essential left
socle (so every local `e` has `e R ∩ Sl ≠ 0`, the left Kasch condition), right CS. -/
theorem jac_mul_eq_zero (hl : P_92.toPred R) (hrcs : IsCSRing Rᵐᵒᵖ)
    (hsoc : IsEssential (Ring.socle R)) {n : ℕ} {e : Fin n → R} (hsum : ∑ i, e i = 1)
    (hloc : ∀ i, IsLocalIdempotent (e i)) {b : R} (hb : ∀ j ∈ Ring.jacobson R, b * j = 0) :
    ∀ j ∈ Ring.jacobson R, j * b = 0 := by
  have key : ∀ i, ∀ j ∈ Ring.jacobson R, j * (e i * b) = 0 := by
    intro i j hj
    obtain ⟨k, hk, hek⟩ := exists_isMinElt_mul_ne_zero hl.1 hl.2 hR hsoc (hloc i)
    obtain ⟨c, hc⟩ := exists_mul_eq_right hR hrcs (hloc i) hek
      (by rw [← mul_assoc, (hloc i).isIdempotentElem.eq]) hb
    rw [hc, ← mul_assoc, ← mul_assoc, hk.jac_mul (Ideal.mul_mem_right _ _ hj), zero_mul]
  intro j hj
  calc j * b = j * ((∑ i, e i) * b) := by rw [hsum, one_mul]
    _ = ∑ i, j * (e i * b) := by rw [Finset.sum_mul, Finset.mul_sum]
    _ = 0 := Finset.sum_eq_zero fun i _ => key i j hj

end Socles


/-! ### Annihilators send covers to weak covers (right CS + `Sr ⊆ Sl` instead of right C2) -/

/-- **Right annihilators turn covers of left ideals into weak covers**, given the elementwise
"dual of a simple right module is zero or simple" (`UtumiQF.rAnn_wcovBy`, abstracted). -/
theorem rAnn_wcovBy_of (hR : IsSemiperfectRing R)
    (hEM : ∀ e a b : R, IsLocalIdempotent e → a ≠ 0 → e * a = a →
      (∀ j ∈ Ring.jacobson R, j * b = 0) → ∃ c : R, e * b = a * c)
    {K L : Ideal R} (h : K ⋖ L) : rAnn L ⩿ rAnn K := by
  refine ⟨rAnn_antitone h.le, fun N hLN hNK => ?_⟩
  obtain ⟨t, htL, htK⟩ := IsConcreteLE.exists_of_lt h.lt
  -- the annihilator of `t + K` is a maximal left ideal
  let m : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R R t) K
  have hmem : ∀ r, r ∈ m ↔ r * t ∈ K := fun r => by
    simp [m, LinearMap.toSpanSingleton_apply]
  have hm : m.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => htK (by simpa using (hmem 1).mp h1), fun I r hmI hrm hrI => ?_⟩
    obtain ⟨k, hk, s, hs⟩ := mem_sup_span_of_covBy h (L.mul_mem_left r htL)
      ((hmem r).not.mp hrm) htL
    have h1 : 1 - s * r ∈ m := (hmem _).mpr (by
      rw [sub_mul, one_mul, mul_assoc, sub_eq_iff_eq_add.mpr hs]; exact hk)
    simpa using I.add_mem (hmI h1) (I.mul_mem_left s hrI)
  obtain ⟨e, he, h1e, -⟩ := exists_local_of_isMaximal hR hm
  have h1et : (1 - e) * t ∈ K := (hmem _).mp h1e
  set t' := e * t with ht'
  have ht'L : t' ∈ L := L.mul_mem_left e htL
  have ht'K : t' ∉ K := fun h0 => htK (by
    simpa [sub_mul, ht'] using K.add_mem h1et h0)
  have hJt : ∀ j ∈ Ring.jacobson R, j * t' ∈ K := by
    intro j hj
    by_contra hjt
    obtain ⟨k, hk, s, hs⟩ := mem_sup_span_of_covBy h (L.mul_mem_left j ht'L) hjt ht'L
    obtain ⟨u, hu⟩ := UtumiQF.isUnit_one_sub_mul (s := s) hj
    have hut : (u : R) * t' = k := by
      rw [hu, sub_mul, one_mul, mul_assoc]; exact sub_eq_iff_eq_add.mpr hs
    exact ht'K (by
      have := K.mul_mem_left (↑u⁻¹ : R) (hut ▸ hk : (u : R) * t' ∈ K)
      rwa [← mul_assoc, Units.inv_mul, one_mul] at this)
  have key : ∀ w ∈ rAnn K, t' * w = 0 → w ∈ rAnn L := fun w hw htw x hx => by
    obtain ⟨k, hk, a, rfl⟩ := mem_sup_span_of_covBy h ht'L ht'K hx
    rw [add_mul, hw k hk, mul_assoc, htw, mul_zero, add_zero]
  obtain ⟨y, hyN, hyL⟩ := IsConcreteLE.exists_of_lt hLN
  have hyK : y ∈ rAnn K := hNK.le hyN
  have hty : t' * y ≠ 0 := fun h0 => hyL (key y hyK h0)
  refine hNK.not_ge fun z hz => ?_
  obtain ⟨c, hc⟩ := hEM e (t' * y) (t' * z) he hty
    (by rw [ht', ← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq])
    fun j hj => by rw [← mul_assoc, hz _ (hJt j hj)]
  have hc' : t' * z = t' * y * c := by
    rw [← hc, ht', ← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq]
  have hyc : y * c ∈ N := by
    have := N.smul_mem (op c) hyN
    rwa [MulOpposite.smul_eq_mul_unop, unop_op] at this
  have hzyc : z - y * c ∈ rAnn L := key _ (Submodule.sub_mem _ hz (hNK.le hyc))
    (by rw [mul_sub, hc', mul_assoc, sub_self])
  have := N.add_mem (hLN.le hzyc) hyc
  rwa [sub_add_cancel] at this

/-- **Left annihilators turn covers of right ideals into weak covers**, given the elementwise
"dual of a simple left module is zero or simple" (`UtumiQF.lAnn_wcovBy`, abstracted). -/
theorem lAnn_wcovBy_of (hR : IsSemiperfectRing R)
    (hEM : ∀ e a b : R, IsLocalIdempotent e → a ≠ 0 → a * e = a →
      (∀ j ∈ Ring.jacobson R, b * j = 0) → ∃ c : R, b * e = c * a)
    {T T' : Submodule Rᵐᵒᵖ R} (h : T ⋖ T') : lAnn T' ⩿ lAnn T := by
  refine ⟨lAnn_antitone h.le, fun N hLN hNK => ?_⟩
  obtain ⟨t, htT, htK⟩ := IsConcreteLE.exists_of_lt h.lt
  have hsmul : ∀ {x : R} (r : R), x ∈ T' → x * r ∈ T' := fun r hx => by
    have := T'.smul_mem (op r) hx
    rwa [MulOpposite.smul_eq_mul_unop, unop_op] at this
  -- the annihilator of `t + T` is a maximal right ideal, i.e. a maximal ideal of `Rᵐᵒᵖ`
  let m : Ideal Rᵐᵒᵖ := Submodule.comap (LinearMap.toSpanSingleton Rᵐᵒᵖ R t) T
  have hmem : ∀ r : Rᵐᵒᵖ, r ∈ m ↔ t * r.unop ∈ T := fun r => by
    simp [m, LinearMap.toSpanSingleton_apply, MulOpposite.smul_eq_mul_unop]
  have hm : m.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => htK (by simpa using (hmem 1).mp h1), fun I r hmI hrm hrI => ?_⟩
    obtain ⟨k, hk, s, hs⟩ := mem_sup_span_of_covBy_op h (hsmul r.unop htT)
      ((hmem r).not.mp hrm) htT
    have h1 : 1 - op s * r ∈ m := (hmem _).mpr (by
      simp only [unop_sub, unop_one, unop_mul, unop_op]
      rw [mul_sub, mul_one, ← mul_assoc, sub_eq_iff_eq_add.mpr hs]; exact hk)
    simpa using I.add_mem (hmI h1) (I.mul_mem_left (op s) hrI)
  obtain ⟨ε, he, h1e, -⟩ := exists_local_of_isMaximal (isSemiperfectRing_op hR) hm
  set e := ε.unop with hedef
  have hee : e * e = e := by
    rw [hedef, ← unop_mul, he.isIdempotentElem.eq]
  have h1et : t * (1 - e) ∈ T := by simpa using (hmem _).mp h1e
  set t' := t * e with ht'
  have ht'T : t' ∈ T' := hsmul e htT
  have ht'K : t' ∉ T := fun h0 => htK (by
    simpa [mul_sub, ht'] using T.add_mem h1et h0)
  have hJt : ∀ j ∈ Ring.jacobson R, t' * j ∈ T := by
    intro j hj
    by_contra hjt
    obtain ⟨k, hk, s, hs⟩ := mem_sup_span_of_covBy_op h (hsmul j ht'T) hjt ht'T
    obtain ⟨u, hu⟩ := UtumiQF.isUnit_one_sub_mul' (s := s) hj
    have hut : t' * (u : R) = k := by
      rw [hu, mul_sub, mul_one, ← mul_assoc]; exact sub_eq_iff_eq_add.mpr hs
    exact ht'K (by
      have := T.smul_mem (op (↑u⁻¹ : R)) (hut ▸ hk : t' * (u : R) ∈ T)
      rwa [MulOpposite.smul_eq_mul_unop, unop_op, mul_assoc, Units.mul_inv, mul_one] at this)
  have key : ∀ w ∈ lAnn T, w * t' = 0 → w ∈ lAnn T' := fun w hw htw x hx => by
    obtain ⟨k, hk, a, rfl⟩ := mem_sup_span_of_covBy_op h ht'T ht'K hx
    rw [mul_add, hw k hk, ← mul_assoc, htw, zero_mul, zero_add]
  obtain ⟨y, hyN, hyL⟩ := IsConcreteLE.exists_of_lt hLN
  have hyK : y ∈ lAnn T := hNK.le hyN
  have hty : y * t' ≠ 0 := fun h0 => hyL (key y hyK h0)
  refine hNK.not_ge fun z hz => ?_
  obtain ⟨c, hc⟩ := hEM e (y * t') (z * t') (isLocalIdempotent_unop he) hty
    (by simp only [ht', mul_assoc, hee]) fun j hj => by rw [mul_assoc, hz _ (hJt j hj)]
  have hc' : z * t' = c * (y * t') := by
    rw [← hc]; simp only [ht', mul_assoc, hee]
  have hyc : c * y ∈ N := N.smul_mem _ hyN
  have hzyc : z - c * y ∈ lAnn T' := key _ (Submodule.sub_mem _ hz (hNK.le hyc))
    (by rw [sub_mul, hc', mul_assoc, sub_self])
  have := N.add_mem (hLN.le hzyc) hyc
  rwa [sub_add_cancel] at this

/-- Hypothesis of `rAnn_wcovBy_of` from left continuity (`Sl ⊆ Sr`) + right CS. -/
theorem hEM_right (hR : IsSemiperfectRing R) (hl : P_92.toPred R) (hrcs : IsCSRing Rᵐᵒᵖ) :
    ∀ e a b : R, IsLocalIdempotent e → a ≠ 0 → e * a = a →
      (∀ j ∈ Ring.jacobson R, j * b = 0) → ∃ c : R, e * b = a * c :=
  fun _ _ _ he ha0 hea hbJ => exists_mul_eq_right hR hrcs he ha0 hea
    fun _ hj => socle_mul_jacobson hl.1 hl.2 (mem_socle_of_jac_mul hR hbJ) hj

/-- Hypothesis of `lAnn_wcovBy_of` from left CS + `Sr ⊆ Sl`. -/
theorem hEM_left (hR : IsSemiperfectRing R) (hlcs : IsCSRing R)
    (hSr : ∀ b : R, (∀ j ∈ Ring.jacobson R, b * j = 0) → ∀ j ∈ Ring.jacobson R, j * b = 0) :
    ∀ e a b : R, IsLocalIdempotent e → a ≠ 0 → a * e = a →
      (∀ j ∈ Ring.jacobson R, b * j = 0) → ∃ c : R, b * e = c * a :=
  fun _ _ b he ha0 hae hbJ =>
    exists_mul_eq_of_mem_socle hlcs he ha0 hae (mem_socle_of_jac_mul hR (hSr b hbJ))

/-! ### Right Noetherian -/

/-- `j a ∈ Iᵐ⁺¹` for `j ∈ I`, `a ∈ Iᵐ`. -/
theorem mul_mem_pow_succ {I : Ideal R} [I.IsTwoSided] {j a : R} (hj : j ∈ I) {m : ℕ}
    (ha : a ∈ I ^ m) : j * a ∈ I ^ (m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [zero_add, Submodule.pow_one]
    exact Ideal.mul_mem_right _ _ hj
  · rw [Submodule.pow_succ' _ hm0.ne']
    exact Submodule.mul_mem_mul hj ha

/-- **ACC on left annihilators ⟹ every right annihilator is cut out by a finite set**
(the DCC on right annihilators, used once). -/
theorem exists_finset_rightAnn (h : P_89.left R) (X : Set R) :
    ∃ F : Finset R, ↑F ⊆ X ∧ ∀ y : R, (∀ f ∈ F, f * y = 0) → ∀ x ∈ X, x * y = 0 := by
  classical
  have hwf := wellFoundedGT_leftAnnihilatorPoset h
  let φ : Finset R → LeftAnnihilatorPoset R := fun F =>
    ⟨leftAnnihilator {y : R | ∀ f ∈ F, f * y = 0}, _, rfl⟩
  obtain ⟨m, ⟨F, hFX, rfl⟩, hmax⟩ :=
    (wellFounded_gt (α := LeftAnnihilatorPoset R)).has_min (φ '' {F | ↑F ⊆ X})
      ⟨φ ∅, ∅, by simp, rfl⟩
  refine ⟨F, hFX, fun y hy x hx => ?_⟩
  have hle : φ F ≤ φ (insert x F) := by
    change (φ F).val ≤ (φ (insert x F)).val
    intro w hw z hz
    exact hw z fun f hf => hz f (Finset.mem_insert_of_mem hf)
  have heq : φ (insert x F) ≤ φ F := by
    by_contra hne
    exact hmax _ ⟨insert x F, by simpa [Set.insert_subset_iff, hx] using hFX, rfl⟩
      (lt_of_le_not_ge hle hne)
  have hxmem : x ∈ (φ (insert x F)).val := fun z hz => hz x (Finset.mem_insert_self x F)
  exact (show (φ (insert x F)).val ≤ (φ F).val from heq) hxmem y hy

/-- **`Sl` is a Noetherian right module**: `Sl ⊆ Sr`, and for a complete set of local
idempotents `eᵢ`, each `eᵢ Sl` is zero or a simple right ideal `kᵢ R` (`eR` is uniform by right
CS). -/
theorem isNoetherian_rAnn_jacobson (hR : IsSemiperfectRing R) (hl : P_92.toPred R)
    (hrcs : IsCSRing Rᵐᵒᵖ) {n : ℕ} {e : Fin n → R} (hsum : ∑ i, e i = 1)
    (hloc : ∀ i, IsLocalIdempotent (e i)) : IsNoetherian Rᵐᵒᵖ (rAnn (Ring.jacobson R)) := by
  classical
  set S := rAnn (Ring.jacobson R) with hSdef
  have hSmul : ∀ x ∈ S, ∀ a : R, a * x ∈ S := fun x hx a j hj => by
    rw [← mul_assoc]; exact hx _ (Ideal.mul_mem_right _ _ hj)
  have hS : ∀ x ∈ S, ∀ j ∈ Ring.jacobson R, x * j = 0 := fun x hx _ hj =>
    socle_mul_jacobson hl.1 hl.2 (mem_socle_of_jac_mul hR hx) hj
  have hk : ∀ i, ∃ k : R, k ∈ S ∧ e i * k = k ∧ (k = 0 → ∀ x ∈ S, e i * x = 0) := by
    intro i
    by_cases h : ∃ x ∈ S, e i * x ≠ 0
    · obtain ⟨x, hx, hx0⟩ := h
      exact ⟨e i * x, hSmul x hx _, by rw [← mul_assoc, (hloc i).isIdempotentElem.eq],
        fun h0 => absurd h0 hx0⟩
    · push Not at h
      exact ⟨0, zero_mem _, mul_zero _, fun _ => h⟩
  choose k hkS hek hk0 using hk
  have hsimple : ∀ i, IsNoetherian Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ {k i}) := by
    intro i
    by_cases h0 : k i = 0
    · rw [h0, Submodule.span_singleton_eq_bot.mpr rfl]; infer_instance
    · have : IsSimpleModule Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ {k i}) := by
        rw [isSimpleModule_iff_isAtom]
        refine ⟨by simpa using h0, fun N hN => ?_⟩
        by_contra hN0
        obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
        apply hN.not_ge
        rw [Submodule.span_le, Set.singleton_subset_iff]
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hN.le hxN)
        obtain ⟨c, hc⟩ := exists_mul_eq_right hR hrcs (hloc i) hx0
          (by rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, hek i]) (hS _ (hkS i))
        rw [hek i] at hc
        rw [SetLike.mem_coe, hc]
        have := N.smul_mem (op c) hxN
        rwa [op_smul_eq_mul] at this
      infer_instance
  have hle : S ≤ ⨆ i, Submodule.span Rᵐᵒᵖ {k i} := by
    intro x hx
    have hx' : x = ∑ i, e i * x := by rw [← Finset.sum_mul, hsum, one_mul]
    rw [hx']
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h0 : k i = 0
    · rw [hk0 i h0 x hx]; exact zero_mem _
    · obtain ⟨c, hc⟩ := exists_mul_eq_right hR hrcs (hloc i) h0 (hek i) (hS x hx)
      rw [hc]
      exact Submodule.mem_iSup_of_mem i
        (Submodule.mem_span_singleton.mpr ⟨op c, op_smul_eq_mul _ _⟩)
  exact isNoetherian_of_le hle

/-- **Right Noetherian** from a nilpotent `J`, ACC on left annihilators and Noetherian `r(J)`:
for `r(Jᵐ) = r(F)`, `F ⊆ Jᵐ` finite, `x ↦ (f x)_{f ∈ F}` embeds `r(Jᵐ⁺¹)/r(Jᵐ)` into
`r(J)^F` (replaces N–Y Lemma 3.30). -/
theorem isNoetherian_op (hJ : IsNilpotent (Ring.jacobson R)) (h89 : P_89.left R)
    (hSN : IsNoetherian Rᵐᵒᵖ (rAnn (Ring.jacobson R))) : IsNoetherian Rᵐᵒᵖ R := by
  classical
  have step : ∀ m : ℕ, IsNoetherian Rᵐᵒᵖ (rAnn (Ring.jacobson R ^ m)) := by
    intro m
    induction m with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, rAnn_top]; infer_instance
    | succ m ih =>
      obtain ⟨F, hFX, hF⟩ := exists_finset_rightAnn h89 ((Ring.jacobson R ^ m : Ideal R) : Set R)
      have hle : rAnn (Ring.jacobson R ^ m) ≤ rAnn (Ring.jacobson R ^ (m + 1)) :=
        rAnn_antitone (Ideal.pow_le_pow_right (Nat.le_succ m))
      have hmapS : ∀ f ∈ F, ∀ x ∈ rAnn (Ring.jacobson R ^ (m + 1)),
          f * x ∈ rAnn (Ring.jacobson R) := fun f hf x hx j hj => by
        rw [← mul_assoc]; exact hx _ (mul_mem_pow_succ hj (hFX hf))
      let φ : rAnn (Ring.jacobson R ^ (m + 1)) →ₗ[Rᵐᵒᵖ] (F → rAnn (Ring.jacobson R)) :=
        { toFun := fun x f => ⟨f.val * x.val, hmapS f.val f.property x.val x.property⟩
          map_add' := fun x y => by funext f; ext; simp [mul_add]
          map_smul' := fun r x => by
            funext f; ext; simp [MulOpposite.smul_eq_mul_unop, mul_assoc] }
      refine isNoetherian_of_range_eq_ker (Submodule.inclusion hle) φ ?_
      ext x
      rw [Submodule.range_inclusion, Submodule.mem_comap, LinearMap.mem_ker]
      constructor
      · intro hx
        funext f
        ext
        exact hx f.val (hFX f.property)
      · intro hx a ha
        refine hF x.val (fun f hf => ?_) a ha
        have := congrArg (fun g => ((g ⟨f, hf⟩ : rAnn (Ring.jacobson R)) : R)) hx
        simpa [φ] using this
  obtain ⟨n, hn⟩ := hJ
  have := step n
  rw [hn, Ideal.zero_eq_bot, rAnn_bot] at this
  exact isNoetherian_top_iff.mp this

/-- **Mirror chain transfer.**  If `R` is right Artinian and left annihilators send covers of
right ideals to weak covers, then `R` is left Artinian. -/
theorem isArtinianRing_of_lAnn_wcovBy [IsArtinianRing Rᵐᵒᵖ]
    (h : ∀ T T' : Submodule Rᵐᵒᵖ R, T ⋖ T' → lAnn T' ⩿ lAnn T) : IsArtinianRing R := by
  have : IsArtinian Rᵐᵒᵖ R := Dieudonne.isArtinian_op_self
  have : IsNoetherian Rᵐᵒᵖ R := Dieudonne.isNoetherian_op_self
  have hmono := height_add_height_mono (α := Submodule Rᵐᵒᵖ R) (β := Ideal R)
    (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
    lAnn h ⊥ ⊤ bot_le
  simp only [lAnn_bot, lAnn_top, Order.height_bot, zero_add, add_zero] at hmono
  have hfin : Module.length R R ≠ ⊤ := by
    rw [Module.length_eq_height]
    exact ne_top_of_le_ne_top (by rw [← Module.length_eq_height]; exact Module.length_ne_top)
      hmono
  exact (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hfin)).2

/-! ### Nicholson–Yousif Theorem 4.22, (3) ⟹ (1) -/

/-- **Nicholson–Yousif, Theorem 4.22 (3) ⟹ (1)**: a left continuous, right CS ring with the ACC
on left annihilators is quasi-Frobenius. -/
theorem P_19_of_continuous_of_cs (hl : P_92.left R) (hr : P_110.right R) (h89 : P_89.left R) :
    P_19 R := by
  have hsp : IsSemiprimaryRing R := isSemiprimaryRing hl h89
  have hR : IsSemiperfectRing R := IsSemiprimaryRing.isSemiperfectRing
  have hrcs : IsCSRing Rᵐᵒᵖ := isCSRing_of_P_110 (R := Rᵐᵒᵖ) hr
  have hsoc : IsEssential (Ring.socle R) := isEssential_socle
  obtain ⟨n, e, hsum, hloc⟩ := exists_local_idempotents hsp.isSemisimpleRing fun y hy => by
    obtain ⟨m, hm⟩ := hsp.isNilpotent
    refine ⟨m, ?_⟩
    have := Submodule.pow_mem_pow (Ring.jacobson R) hy m
    rwa [hm, Ideal.zero_eq_bot, Submodule.mem_bot] at this
  have hSr := fun b => @jac_mul_eq_zero R _ hR hl hrcs hsoc n e hsum hloc b
  have hEMr := hEM_right hR hl hrcs
  have hEMl := hEM_left hR hl.1 hSr
  have hN : IsNoetherian Rᵐᵒᵖ R :=
    isNoetherian_op hsp.isNilpotent h89 (isNoetherian_rAnn_jacobson hR hl hrcs hsum hloc)
  have : IsNoetherianRing Rᵐᵒᵖ := isNoetherian_of_linearEquiv (unopLinearEquiv R).symm
  have : IsArtinianRing Rᵐᵒᵖ :=
    (IsSemiprimaryRing.isNoetherian_iff_isArtinian (R := Rᵐᵒᵖ) (M := Rᵐᵒᵖ)).mp this
  have : IsArtinianRing R := isArtinianRing_of_lAnn_wcovBy fun _ _ h => lAnn_wcovBy_of hR hEMl h
  have : IsArtinian Rᵐᵒᵖ R := Dieudonne.isArtinian_op_self
  have : IsNoetherian Rᵐᵒᵖ R := Dieudonne.isNoetherian_op_self
  have hL : IsLeftDualRing R := fun L =>
    galois_eq (α := Ideal R) (β := Submodule Rᵐᵒᵖ R)
      (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
      (fun a => (Submodule.height_lt_top a).ne) (fun b => (Submodule.height_lt_top b).ne)
      rAnn lAnn (fun _ _ h => rAnn_wcovBy_of hR hEMr h) (fun _ _ h => lAnn_wcovBy_of hR hEMl h)
      rAnn_bot rAnn_top lAnn_bot lAnn_top le_lAnn_rAnn L
  have hRd : IsRightDualRing R := fun T =>
    galois_eq (α := Submodule Rᵐᵒᵖ R) (β := Ideal R)
      (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
      (fun a => (Submodule.height_lt_top a).ne) (fun b => (Submodule.height_lt_top b).ne)
      lAnn rAnn (fun _ _ h => lAnn_wcovBy_of hR hEMl h) (fun _ _ h => rAnn_wcovBy_of hR hEMr h)
      lAnn_bot lAnn_top rAnn_bot rAnn_top le_rAnn_lAnn T
  exact P_19_of_isNoetherianRing_of_dual inferInstance (isLeftDualRing_iff.mpr hL)
    (isRightDualRing_iff.mpr hRd)

end NY422

end DartLean
