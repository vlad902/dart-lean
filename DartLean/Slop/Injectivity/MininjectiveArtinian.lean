module

public import DartLean.Slop.Injectivity.IkedaDuality
public import DartLean.Slop.Injectivity.PInjectiveArtinian
public import DartLean.Slop.Injectivity.MininjectiveSemiprimary
public import DartLean.Slop.Injectivity.NYTheorem422
public import DartLean.Slop.QuasiFrobenius.MininjectiveSemilocalSocle
public import DartLean.Slop.Distributive.DistributiveNoetherianDuo
public import DartLean.Slop.RingTheorems.T_80

@[expose] public section

universe u

namespace DartLean

/-! # Mininjective rings with ACC on annihilators and essential socle

* `MinInjArtinian.isArtinianRing_op_of_P_179` — a **left mininjective** ring with ACC on left
  annihilators and essential left socle is **right Artinian**.  This is Liang Shen and Jianlong
  Chen, *A Note on Quasi-Frobenius Rings*, arXiv:math/0504068 (2005), Lemma 2.11 (semiprimary,
  `MinInjSemiprimary.isSemiprimaryRing`), followed by Nicholson–Yousif, *Quasi-Frobenius Rings*
  (2003), Proposition 5.50 / Theorem 5.52 mirrored (`r(J)` lies in a finite sum of minimal right
  ideals, `MinInjKasch.exists_finset_rightAnn_jacobson_of_P_179`) and the annihilator filtration
  replacing N–Y Lemma 3.30 (`isArtinian_of_isArtinian_rightAnnihilator_jacobson`).  Unlike N–Y
  Lemma 3.30 / Theorem 3.35 (right min-PF rings) no socle equality `Sr = Sl` and no condition on
  local idempotents is needed.
* `MinInjArtinian.rAnn_wcovBy_of_P_179`, `lAnn_wcovBy_of_P_179` — the Claim in the proof of
  Nicholson–Yousif Theorem 2.30 (Ikeda): for mininjective rings, annihilators turn covers into
  weak covers (the P-injective versions are in `IkedaDuality.lean`).
* `MinInjArtinian.P_19_of_P_179_of_isArtinianRing` — **Ikeda's theorem** (N–Y Theorem 2.30): a
  two-sided Artinian, two-sided mininjective ring is quasi-Frobenius.
* `MinInjArtinian.P_19_of_P_179_left` — **Shen–Chen Theorem 2.13** (mirrored): a two-sided
  mininjective ring with ACC on left annihilators and essential left socle is quasi-Frobenius.
-/

namespace MinInjArtinian

open MulOpposite IkedaDuality

variable {R : Type u} [Ring R]

/-! ### Right Artinian -/

/-- In a semilocal, left mininjective ring, `r(J)` is an Artinian right module (it lies in a finite
sum of minimal right ideals, N–Y Proposition 5.50 / Theorem 5.52 mirrored). -/
theorem isArtinian_rightAnnihilator_jacobson_of_P_179 (hmi : P_179.left R) (h24 : P_24 R) :
    IsArtinian Rᵐᵒᵖ ↥(rightAnnihilator ((Ring.jacobson R : Ideal R) : Set R)) := by
  obtain ⟨s, hs, hmem⟩ := MinInjKasch.exists_finset_rightAnn_jacobson_of_P_179 hmi h24
  have hA : ∀ A : s, IsArtinian Rᵐᵒᵖ ↥(A : Ideal Rᵐᵒᵖ) := fun A => by
    rcases hs A A.property with h | h
    · have : IsSimpleModule Rᵐᵒᵖ ↥(A : Ideal Rᵐᵒᵖ) := isSimpleModule_iff_isAtom.2 h
      infer_instance
    · rw [h]; infer_instance
  have hS : IsArtinian Rᵐᵒᵖ ↥(⨆ A : s, (A : Ideal Rᵐᵒᵖ)) := isArtinian_iSup
  have hsup : (⨆ A ∈ s, A) = ⨆ A : s, (A : Ideal Rᵐᵒᵖ) := by
    rw [iSup_subtype']
  let f : ↥(rightAnnihilator ((Ring.jacobson R : Ideal R) : Set R)) →ₗ[Rᵐᵒᵖ]
      ↥(⨆ A : s, (A : Ideal Rᵐᵒᵖ)) :=
    { toFun := fun x => ⟨op (x : R), hsup ▸ hmem x fun j hj => x.property j hj⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun a x => by
        ext
        simp [MulOpposite.smul_eq_mul_unop] }
  refine isArtinian_of_injective f fun x y hxy => ?_
  have := congrArg (fun z : ↥(⨆ A : s, (A : Ideal Rᵐᵒᵖ)) => unop (z : Rᵐᵒᵖ)) hxy
  exact Subtype.ext (by simpa [f] using this)

/-- **A left mininjective ring with ACC on left annihilators and essential left socle is right
Artinian.** -/
theorem isArtinianRing_op_of_P_179 (hmi : P_179.left R) (h89 : P_89.left R)
    (h101 : P_101.left R) : IsArtinianRing Rᵐᵒᵖ := by
  have hsp := MinInjSemiprimary.isSemiprimaryRing hmi h89 h101
  have h24 : P_24 R := by
    change IsArtinianRing (R ⧸ Ring.jacobson R)
    infer_instance
  obtain ⟨N, hN⟩ := hsp.isNilpotent
  refine isArtinianRing_op_of_isArtinian
    (isArtinian_of_isArtinian_rightAnnihilator_jacobson h89 (N := N) ?_
      (isArtinian_rightAnnihilator_jacobson_of_P_179 hmi h24))
  rwa [Submodule.zero_eq_bot] at hN

/-! ### Ikeda's theorem for mininjective rings -/

/-- **Right mininjective, elementwise**: if `kR` is a minimal right ideal and `r(k) ⊆ r(b)`, then
`b ∈ Rk`. -/
theorem exists_eq_mul_of_P_179_right (hmi : P_179.right R) (k b : R)
    (hk : IsAtom (Ideal.span ({op k} : Set Rᵐᵒᵖ))) (hb : ∀ x : R, k * x = 0 → b * x = 0) :
    ∃ c : R, b = c * k := by
  obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 (R := Rᵐᵒᵖ) hmi (op k) (op b) hk fun x hx => by
    have : k * x.unop = 0 := by simpa using congrArg unop hx
    simpa using congrArg op (hb _ this)
  exact ⟨c.unop, by simpa using congrArg unop hc⟩

/-- If `K ⋖ L` are left ideals and `t ∈ L \ K`, then `t ∈ K + R x t` whenever `x t ∉ K`. -/
theorem exists_add_mul_eq_of_covBy {K L : Ideal R} (h : K ⋖ L) {t : R} (htL : t ∈ L) {x : R}
    (hxt : x * t ∉ K) : ∃ k ∈ K, ∃ b : R, k + b * (x * t) = t := by
  have hcov : t ∈ K ⊔ Ideal.span {x * t} := by
    have hle : K ⊔ Ideal.span {x * t} ≤ L :=
      sup_le h.le ((Ideal.span_singleton_le_iff_mem _).mpr (L.mul_mem_left x htL))
    rcases h.eq_or_eq le_sup_left hle with h1 | h1
    · exact absurd (h1 ▸ (le_sup_right : Ideal.span {x * t} ≤ K ⊔ _)
        (Ideal.mem_span_singleton_self _)) hxt
    · rw [h1]; exact htL
  obtain ⟨k, hk, s, hs, hks⟩ := Submodule.mem_sup.mp hcov
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hs
  exact ⟨k, hk, b, hks⟩

/-- If `T ⋖ T'` are right ideals and `t ∈ T' \ T`, then `t ∈ T + t x R` whenever `t x ∉ T`. -/
theorem exists_add_mul_eq_of_covBy_op {T T' : Submodule Rᵐᵒᵖ R} (h : T ⋖ T') {t : R}
    (htT : t ∈ T') {x : R} (hxt : t * x ∉ T) : ∃ k ∈ T, ∃ b : R, k + t * x * b = t := by
  have hmem : t * x ∈ T' := by
    have := T'.smul_mem (op x) htT
    rwa [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at this
  have hcov : t ∈ T ⊔ Submodule.span Rᵐᵒᵖ {t * x} := by
    have hle : T ⊔ Submodule.span Rᵐᵒᵖ {t * x} ≤ T' :=
      sup_le h.le ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
    rcases h.eq_or_eq le_sup_left hle with h1 | h1
    · exact absurd (h1 ▸ (le_sup_right : Submodule.span Rᵐᵒᵖ {t * x} ≤ T ⊔ _)
        (Submodule.mem_span_singleton_self _)) hxt
    · rw [h1]; exact htT
  obtain ⟨k, hk, s, hs, hks⟩ := Submodule.mem_sup.mp hcov
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hs
  rw [MulOpposite.smul_eq_mul_unop] at hks
  exact ⟨k, hk, b.unop, hks⟩

/-- **Left mininjective: right annihilators turn covers of left ideals into weak covers**
(N–Y Theorem 2.30, Claim, mirrored). -/
theorem rAnn_wcovBy_of_P_179 (hmi : P_179.left R) {K L : Ideal R} (h : K ⋖ L) :
    rAnn L ⩿ rAnn K := by
  refine ⟨rAnn_antitone h.le, fun N hLN hNK => ?_⟩
  obtain ⟨t, htL, htK⟩ := exists_mem_notMem_of_lt h.lt
  have key : ∀ w ∈ rAnn K, t * w = 0 → w ∈ rAnn L := fun w hw htw x hx => by
    obtain ⟨k, hk, a, rfl⟩ := mem_sup_span_of_covBy h htL htK hx
    rw [add_mul, hw k hk, mul_assoc, htw, mul_zero, add_zero]
  obtain ⟨y, hyN, hyL⟩ := exists_mem_notMem_of_lt hLN
  have hyK : y ∈ rAnn K := hNK.le hyN
  have hty : t * y ≠ 0 := fun h0 => hyL (key y hyK h0)
  -- `x t ∉ K` gives `t y = b x t y`
  have hgen : ∀ x : R, x * t ∉ K → ∃ b : R, b * (x * (t * y)) = t * y := fun x hxt => by
    obtain ⟨k, hk, b, hkb⟩ := exists_add_mul_eq_of_covBy h htL hxt
    refine ⟨b, ?_⟩
    conv_rhs => rw [← hkb]
    rw [add_mul, hyK k hk, zero_add]
    simp only [mul_assoc]
  have hatom : IsAtom (Ideal.span ({t * y} : Set R)) :=
    MinInjKasch.isAtom_span_of_forall hty fun x hx => by
      have hxt : x * t ∉ K := fun hk => hx (by rw [← mul_assoc, hyK _ hk])
      exact hgen x hxt
  refine hNK.not_ge fun z hz => ?_
  obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 hmi (t * y) (t * z) hatom fun x hx => by
    by_cases hxt : x * t ∈ K
    · rw [← mul_assoc, hz _ hxt]
    · exfalso
      obtain ⟨b, hb⟩ := hgen x hxt
      rw [hx, mul_zero] at hb
      exact hty hb.symm
  have hyc : y * c ∈ N := by
    have := N.smul_mem (MulOpposite.op c) hyN
    rwa [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at this
  have hzyc : z - y * c ∈ rAnn L := key _ (Submodule.sub_mem _ hz (hNK.le hyc))
    (by rw [mul_sub, hc, mul_assoc, sub_self])
  have := N.add_mem (hLN.le hzyc) hyc
  rwa [sub_add_cancel] at this

/-- **Right mininjective: left annihilators turn covers of right ideals into weak covers**
(N–Y Theorem 2.30, Claim). -/
theorem lAnn_wcovBy_of_P_179 (hmi : P_179.right R) {T T' : Submodule Rᵐᵒᵖ R} (h : T ⋖ T') :
    lAnn T' ⩿ lAnn T := by
  refine ⟨lAnn_antitone h.le, fun N hLN hNK => ?_⟩
  obtain ⟨t, htT, htK⟩ := exists_mem_notMem_of_lt h.lt
  have key : ∀ w ∈ lAnn T, w * t = 0 → w ∈ lAnn T' := fun w hw htw x hx => by
    obtain ⟨k, hk, a, rfl⟩ := mem_sup_span_of_covBy_op h htT htK hx
    rw [mul_add, hw k hk, ← mul_assoc, htw, zero_mul, zero_add]
  obtain ⟨y, hyN, hyL⟩ := exists_mem_notMem_of_lt hLN
  have hyK : y ∈ lAnn T := hNK.le hyN
  have hty : y * t ≠ 0 := fun h0 => hyL (key y hyK h0)
  -- `t x ∉ T` gives `y t = y t x b`
  have hgen : ∀ x : R, t * x ∉ T → ∃ b : R, y * t * x * b = y * t := fun x hxt => by
    obtain ⟨k, hk, b, hkb⟩ := exists_add_mul_eq_of_covBy_op h htT hxt
    refine ⟨b, ?_⟩
    conv_rhs => rw [← hkb]
    rw [mul_add, hyK k hk, zero_add]
    simp only [mul_assoc]
  have hatom : IsAtom (Ideal.span ({op (y * t)} : Set Rᵐᵒᵖ)) := by
    refine MinInjKasch.isAtom_span_of_forall (by rw [Ne, op_eq_zero_iff]; exact hty) fun x' hx' => ?_
    have hx : y * t * x'.unop ≠ 0 := fun h0 => hx' (by
      rw [← op_unop x', ← op_mul, h0, op_zero])
    have hxt : t * x'.unop ∉ T := fun hk => hx (by rw [mul_assoc, hyK _ hk])
    obtain ⟨b, hb⟩ := hgen _ hxt
    refine ⟨op b, ?_⟩
    rw [← op_unop x', ← op_mul, ← op_mul, hb]
  refine hNK.not_ge fun z hz => ?_
  obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179_right hmi (y * t) (z * t) hatom fun x hx => by
    by_cases hxt : t * x ∈ T
    · rw [mul_assoc, hz _ hxt]
    · exfalso
      obtain ⟨b, hb⟩ := hgen x hxt
      rw [hx, zero_mul] at hb
      exact hty hb.symm
  have hyc : c * y ∈ N := N.smul_mem c hyN
  have hzyc : z - c * y ∈ lAnn T' := key _ (Submodule.sub_mem _ hz (hNK.le hyc))
    (by rw [sub_mul, hc, mul_assoc, sub_self])
  have := N.add_mem (hLN.le hzyc) hyc
  rwa [sub_add_cancel] at this

/-- **Ikeda's theorem** (Nicholson–Yousif, Theorem 2.30): a left and right Artinian ring that is
left and right mininjective is quasi-Frobenius. -/
theorem P_19_of_P_179_of_isArtinianRing [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ]
    (hL : P_179.left R) (hR : P_179.right R) : P_19 R := by
  have : IsArtinian Rᵐᵒᵖ R := Dieudonne.isArtinian_op_self
  have : IsNoetherian Rᵐᵒᵖ R := Dieudonne.isNoetherian_op_self
  have hl : IsLeftDualRing R := fun L =>
    galois_eq (α := Ideal R) (β := Submodule Rᵐᵒᵖ R)
      (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
      (fun a => (Submodule.height_lt_top a).ne) (fun b => (Submodule.height_lt_top b).ne)
      rAnn lAnn (fun _ _ h => rAnn_wcovBy_of_P_179 hL h) (fun _ _ h => lAnn_wcovBy_of_P_179 hR h)
      rAnn_bot rAnn_top lAnn_bot lAnn_top le_lAnn_rAnn L
  have hr : IsRightDualRing R := fun T =>
    galois_eq (α := Submodule Rᵐᵒᵖ R) (β := Ideal R)
      (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
      (fun a => (Submodule.height_lt_top a).ne) (fun b => (Submodule.height_lt_top b).ne)
      lAnn rAnn (fun _ _ h => lAnn_wcovBy_of_P_179 hR h) (fun _ _ h => rAnn_wcovBy_of_P_179 hL h)
      lAnn_bot lAnn_top rAnn_bot rAnn_top le_rAnn_lAnn T
  exact T_80.mpr ⟨⟨(inferInstance : IsArtinianRing R), (inferInstance : IsArtinianRing Rᵐᵒᵖ)⟩, isLeftDualRing_iff.mpr hl,
    isRightDualRing_iff.mpr hr⟩

/-! ### Shen–Chen Theorem 2.13 -/

/-- A right Artinian ring has ACC on right annihilators and essential right socle. -/
theorem P_89_right_P_101_right_of_isArtinianRing_op [IsArtinianRing Rᵐᵒᵖ] :
    P_89.right R ∧ P_101.right R :=
  ⟨DistributiveNoetherianDuo.P_89_left_of_noetherian (R := Rᵐᵒᵖ) inferInstance,
    NY422.isEssential_socle (R := Rᵐᵒᵖ)⟩

/-- **Shen–Chen Theorem 2.13 (mirrored)**: a left and right mininjective ring with ACC on left
annihilators and essential left socle is quasi-Frobenius.  The ring is right Artinian
(`isArtinianRing_op_of_P_179`), hence has ACC on right annihilators and essential right socle, so
it is also left Artinian, and Ikeda's theorem applies. -/
theorem P_19_of_P_179_left (hL : P_179.left R) (hR : P_179.right R) (h89 : P_89.left R)
    (h101 : P_101.left R) : P_19 R := by
  have : IsArtinianRing Rᵐᵒᵖ := isArtinianRing_op_of_P_179 hL h89 h101
  obtain ⟨h89r, h101r⟩ := P_89_right_P_101_right_of_isArtinianRing_op (R := R)
  have : IsArtinianRing Rᵐᵒᵖᵐᵒᵖ := isArtinianRing_op_of_P_179 (R := Rᵐᵒᵖ) hR h89r h101r
  have : IsArtinianRing R := RingEquiv.isArtinianRing (RingEquiv.opOp R).symm
  exact P_19_of_P_179_of_isArtinianRing hL hR

end MinInjArtinian

end DartLean
