module

public import DartLean.Slop.QuasiFrobenius.FinitePInjQF
public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingProperties.P_80.Meta
public import DartLean.Slop.RingProperties.P_92.Meta
public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.RingTheorems.T_100443
public import TauCeti.RingTheory.Idempotents.Corner.Basic

@[expose] public section

universe u

/-! # `T_100844` — finite ∧ left continuous ⟹ quasi-Frobenius

**Proof.**  Let `R` be finite and left continuous (left CS + left C2).

1. *Reduction to a basic ring.*  `R` has a full idempotent `e` such that every
   commutator of `B = eRe` lies in `J(B)` (`FinitePInjQF.exists_basic_idempotent`).  `B` is left
   continuous (`MP_8_P_92`, Mohamed–Müller Prop. 2.7) and Morita equivalent to `R`, and left
   self-injectivity is Morita invariant (`MP_1_P_80`).
2. *The socle count in `B`.*  Let `𝔪` be a maximal left ideal and `r(𝔪) = {y | 𝔪 y = 0}`.  Every
   nonzero `x ∈ r(𝔪)` has `l(x) = 𝔪`, so `B x ≅ B/𝔪` is a minimal left ideal.  Fix a complete
   orthogonal family of local idempotents `εᵢ`.  If `x εᵢ ≠ 0` and `y εⱼ ≠ 0` for nonzero
   `x, y ∈ r(𝔪)`, then a local idempotent `e ∉ 𝔪` moves both minimal left ideals `B x εᵢ ⊆ B εᵢ`
   and `B y εⱼ ⊆ B εⱼ`, so `εᵢ` and `εⱼ` have the same type (`ContKasch.typ_eq_of_rel`, the
   "distinct socles" consequence of CS + C2), i.e. `εᵢ B εⱼ ⊄ J`.  As `B/J` is commutative this
   forces `i = j`.  Hence `x = x εᵢ`, `y = y εᵢ` for a single `i`, and uniformity of `B εᵢ`
   (`ContKasch.exists_mul_eq_of_isMinElt`) gives `y ∈ B x`.  So `r(𝔪) = 0` or `r(𝔪) = B x ≅ B/𝔪`;
   either way `|r(𝔪)| ≤ |B/𝔪|`.
3. *Injectivity by counting* (`FinitePInjQF.baer`): `|Hom(X, B)| ≤ |X|` for every finite left
   module `X`, so every map from a left ideal extends (Baer).  A finite ring is Noetherian, so
   `R` is quasi-Frobenius.

Finiteness is essential: with "left and right Artinian" in place of "finite" the statement is
false (Björk's example, `RING_38`).  No literature source states this rule; the
nearest is Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003), Thm 1.50 (right Noetherian +
right self-injective ⟹ QF), which is only the last step.
-/

namespace DartLean

namespace FiniteContQF

open ContKasch
open FinitePInjQF (mul_mem_rAnn lAnn_eq_of_mem_rAnn baer exists_basic_idempotent)

variable {B : Type u} [Ring B]

/-- A nonzero element of `r(𝔪)` generates a minimal left ideal. -/
theorem isMinElt_of_mem_rAnn {I : Ideal B} (hI : I.IsMaximal) {x : B}
    (hx : x ∈ FinitePInjQF.rAnn I) (hx0 : x ≠ 0) : IsMinElt x := by
  refine ⟨hx0, fun t ht => ?_⟩
  have htI : t ∉ I := fun h => ht (hx t h)
  obtain ⟨u, m, hm, hum⟩ := hI.exists_inv htI
  refine ⟨u, ?_⟩
  calc u * (t * x) = (u * t + m) * x := by rw [add_mul, hx m hm, add_zero, mul_assoc]
    _ = x := by rw [hum, one_mul]

/-- **The socle count** in a finite basic left continuous ring: `|r(𝔪)| ≤ |B/𝔪|`. -/
theorem card_rAnn_le [Finite B] (hcomm : ∀ a b : B, a * b - b * a ∈ Ring.jacobson B)
    (h92 : P_92.left B) {I : Ideal B} (hI : I.IsMaximal) :
    Nat.card (FinitePInjQF.rAnn I) ≤ I.toAddSubgroup.index := by
  have hcs : IsCSRing B := h92.1
  have hC2 : IsC2Ring B := h92.2
  have hR : IsSemiperfectRing B := IsSemiprimaryRing.isSemiperfectRing
  have h25 : P_25 B := ⟨by
      have := hR.1
      change IsArtinianRing (B ⧸ Ring.jacobson B)
      infer_instance, P25.liftRad_iff.mpr fun x hx => by
    obtain ⟨e, he, hex⟩ := hR.2 x hx
    exact ⟨e, he, hex⟩⟩
  obtain ⟨n, ε, hc, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  obtain ⟨e, he, h1e, -⟩ := exists_local_of_isMaximal hR hI
  have heI : e ∉ I := fun h => hI.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    have := I.add_mem h1e h
    rwa [sub_add_cancel] at this))
  -- two nonzero components of elements of `r(𝔪)` sit at the same index
  have hsame : ∀ {z z' : B} {i j : Fin n}, z ∈ FinitePInjQF.rAnn I →
      z' ∈ FinitePInjQF.rAnn I → z * ε i ≠ 0 → z' * ε j ≠ 0 → i = j := by
    intro z z' i j hz hz' hzi hzj
    have hmem : ∀ {w : B} (k : Fin n), w ∈ FinitePInjQF.rAnn I → w * ε k ≠ 0 →
        IsMinElt (w * ε k) ∧ w * ε k * ε k = w * ε k ∧ e * (w * ε k) ≠ 0 := by
      intro w k hw hwk
      have hwk' : w * ε k ∈ FinitePInjQF.rAnn I := mul_mem_rAnn hw _
      refine ⟨isMinElt_of_mem_rAnn hI hwk' hwk, by rw [mul_assoc, (hc.idem k).eq], fun h0 => ?_⟩
      have : e ∈ FinitePInjQF.lAnn (w * ε k) := h0
      rw [lAnn_eq_of_mem_rAnn hI hwk' hwk] at this
      exact heI this
    obtain ⟨hm1, hf1, he1⟩ := hmem i hz hzi
    obtain ⟨hm2, hf2, he2⟩ := hmem j hz' hzj
    have htyp := typ_eq_of_rel hcs hC2 he (hloc i) (hloc j) hm1 hf1 hm2 hf2 he1 he2
    by_contra hij
    obtain ⟨r, hr⟩ := (typ_eq_iff (hloc i) (hloc j)).mp htyp
    apply hr
    have : ε i * r * ε j = ε i * (r * ε j - ε j * r) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, hc.ortho hij, zero_mul, sub_zero]
    rw [this]
    exact Ideal.mul_mem_left _ _ (hcomm r (ε j))
  -- every nonzero element of `r(𝔪)` lives in a single `B εᵢ`
  have hsingle : ∀ {z : B} (i : Fin n), z ∈ FinitePInjQF.rAnn I → z * ε i ≠ 0 →
      z * ε i = z := by
    intro z i hz hzi
    have hsum : z = ∑ j, z * ε j := by rw [← Finset.mul_sum, hc.complete, mul_one]
    conv_rhs => rw [hsum]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      by_contra h
      exact hji (hsame hz hz h hzi)
    · simp
  have hidx : ∀ {z : B}, z ∈ FinitePInjQF.rAnn I → z ≠ 0 → ∃ i, z * ε i ≠ 0 := by
    intro z hz hz0
    by_contra h
    push Not at h
    apply hz0
    rw [← mul_one z, ← hc.complete, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => h i
  by_cases hex : ∃ x ∈ FinitePInjQF.rAnn I, x ≠ 0
  · obtain ⟨x, hx, hx0⟩ := hex
    obtain ⟨i, hxi⟩ := hidx hx hx0
    have hxi' := hsingle i hx hxi
    let g : B →+ B := AddMonoidHom.mulRight x
    have hker : g.ker = I.toAddSubgroup := by
      ext b
      rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← lAnn_eq_of_mem_rAnn hI hx hx0]
      rfl
    have hle : FinitePInjQF.rAnn I ≤ g.range := by
      intro y hy
      by_cases hy0 : y = 0
      · rw [hy0]; exact zero_mem _
      obtain ⟨j, hyj⟩ := hidx hy hy0
      have hji : j = i := hsame hy hx hyj hxi
      subst hji
      have hyj' := hsingle j hy hyj
      obtain ⟨v, hv⟩ := exists_mul_eq_of_isMinElt hcs hC2 (hloc j)
        (isMinElt_of_mem_rAnn hI hy hy0) hyj' hx0 hxi'
      exact ⟨v, hv⟩
    rw [← hker, AddSubgroup.index_ker]
    exact AddSubgroup.card_le_of_le hle
  · push Not at hex
    have : FinitePInjQF.rAnn I = ⊥ := (AddSubgroup.eq_bot_iff_forall _).mpr hex
    rw [this, AddSubgroup.card_bot]
    exact Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite

variable {R : Type u} [Ring R]

attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- **Finite ∧ left continuous ⟹ quasi-Frobenius.** -/
theorem P_19_of_finite_of_P_92 [Finite R] (h92 : P_92.left R) : P_19 R := by
  obtain ⟨e, he, hfull, hcomm⟩ := exists_basic_idempotent (R := R)
  have h92B : P_92.left he.Corner := MP_8_P_92 he hfull h92
  have : Finite he.Corner := inferInstanceAs (Finite (Subsemigroup.corner e))
  have hinjB : Module.Injective he.Corner he.Corner :=
    Module.Baer.injective (baer fun I hI => card_rAnn_le hcomm h92B hI)
  have hinjR : P_80.left R :=
    MP_1_P_80 (IsMoritaEquivalent.symm ℤ (Corner.corner_isMoritaEquivalent he hfull)) hinjB
  exact ⟨(inferInstance : IsNoetherianRing R), hinjR⟩

end FiniteContQF

variable {R : Type u} [Ring R]

/-- **T_100844** (matching `T_100844/LOG.yaml`, side codes `0:43 ∧ 2:92 ⟹ 0:19`):
*finite ∧ left continuous ⟹ quasi-Frobenius.* -/
@[dart_ring_theorem]
theorem T_100844 : P_43 R ∧ P_92.left R → P_19 R := fun ⟨h43, h92⟩ =>
  haveI : Finite R := h43
  FiniteContQF.P_19_of_finite_of_P_92 h92

/-- **T_100844, mirror** (`0:43 ∧ 3:92 ⟹ 0:19`). -/
theorem T_100844_right : P_43 R ∧ P_92.right R → P_19 R := fun ⟨h43, h92⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_19).mpr
    (T_100844 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_43).mp h43, h92⟩)

end DartLean
