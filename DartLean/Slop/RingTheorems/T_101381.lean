module

public import DartLean.Slop.AbelianSITNilHelpers
public import DartLean.Slop.PerfectSelfInjective.Basic
public import DartLean.Slop.RingTheorems.T_105
public import DartLean.Slop.Injectivity.LocalSimpleInjectiveSocle
public import DartLean.Slop.PI.PIRegularSelfInjective
public import DartLean.Slop.QuasiFrobenius.CogeneratorIndecomposable
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_97.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_101381` — Abelian ∧ one-sided self-injective ∧ T-nilpotent radical ⟹ nilpotent radical

*Abelian ∧ self-injective (left or right) ∧ T-nilpotent radical (left or right) ⟹ nilpotent
radical.*

**Proof.**  By passing to `Rᵐᵒᵖ` (Abelian and nilpotent radical are symmetric) we may assume `R`
is left self-injective; the T-nilpotence side stays free.  Call an idempotent `f` *good* if
`f J ^ n = 0` for some `n` (helpers in `DartLean.Slop.AbelianSITNilHelpers`).
1. *Core* (`core'`): no sequence of pairwise orthogonal idempotents `f k` has `f k J ^ (k + 1) ≠ 0`
   for all `k`.  For left T-nilpotence this is `AbelianSITNil.core`.  For right T-nilpotence pick
   `a k 0, …, a k k ∈ J` with `f k · a k 0 ⋯ a k k ≠ 0` and realise, by Baer and Utumi
   (`AbelianSITNil.exists_mem_jacobson_mul_eq`), `y i ∈ J` with `f n y i = f n a n (n - i)`; then
   `f n · y n ⋯ y 0 = f n · a n 0 ⋯ a n n ≠ 0` for every `n`, against right T-nilpotence.
2. *Good idempotents are dense* (`exists_good_le'`).  If `e ≠ 0` had no good idempotent below it,
   either the corner `eRe` (`e` central) has only trivial idempotents — then it is local (Osofsky),
   left self-injective, and its radical `eJ` is T-nilpotent on the given side, so it is perfect on
   that side (Bass, `T_105`), and `PerfectSelfInjective.semiprimary_of_perfect` (one-sided self-injective ∧ one-sided perfect ⟹
   semiprimary) makes `eJ` nilpotent (`exists_split'`) — or `e` splits into two nonzero orthogonal
   idempotents with no good idempotent below; iterating yields a sequence contradicting step 1.
3. *Gluing* (`isNilpotent_jacobson'`).  Take a maximal orthogonal family `M` of good idempotents
   (Zorn).  Step 1 bounds their indices by one `N`.  Let `J ^ N ≤ₑ R h`, `h` a central idempotent
   (left CS).  For `f ∈ M`, `h f = 0` because `f J ^ N = 0`; if `h ≠ 0`, step 2 gives a good
   `f' ≤ h` orthogonal to `M`, contradicting maximality.  Hence `h = 0` and `J ^ N = 0`.

**Citation.**  No published source is known.  The ingredients are Utumi's `Z(_R R) = J(R)`, Osofsky's "self-injective with
trivial idempotents ⟹ local", Bass's perfectness criterion and `PerfectSelfInjective.semiprimary_of_perfect`.
-/

namespace AbelianSITNil

open MulOpposite

variable {R : Type u} [Ring R]

omit [Ring R] in
/-- Reversing `List.ofFn`. -/
theorem reverse_ofFn {α : Type*} : ∀ (n : ℕ) (g : Fin n → α),
    (List.ofFn g).reverse = List.ofFn (fun j => g j.rev)
  | 0, _ => rfl
  | n + 1, g => by
    rw [List.ofFn_succ, List.reverse_cons, reverse_ofFn n, List.ofFn_succ']
    simp only [List.concat_eq_append]
    congr 1
    · congr 1
      funext j
      congr 1
      ext
      simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
      omega
    · congr 2
      ext
      simp

variable (hab : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e)
include hab

/-- **Core lemma, right T-nilpotent form.** -/
theorem core_right (hinj : Module.Injective R R) (htn : P_97.right R) {f : ℕ → R}
    (hf : ∀ i, IsIdempotentElem (f i)) (horth : ∀ i j, i ≠ j → f i * f j = 0)
    (hbad : ∀ k, ¬ GoodAt (k + 1) (f k)) : False := by
  classical
  have hex : ∀ k, ∃ a : Fin (k + 1) → R, (∀ j, a j ∈ Ring.jacobson R) ∧
      f k * (List.ofFn a).prod ≠ 0 := by
    intro k
    by_contra hcon
    push Not at hcon
    exact hbad k (mul_eq_zero_of_mem_pow (k + 1) (f k) hcon)
  choose a haJ ha0 using hex
  let c : ℕ → ℕ → R := fun i n => if h : i < n + 1 then f n * a n ⟨n - i, by omega⟩ else 0
  have hy : ∀ i, ∃ y ∈ Ring.jacobson R, ∀ n, f n * y = c i n := fun i =>
    exists_mem_jacobson_mul_eq hab hinj horth (c := c i)
      (fun n => by
        simp only [c]
        split_ifs
        · rw [← mul_assoc, (hf n).eq]
        · rw [mul_zero])
      (fun n => by
        simp only [c]
        split_ifs
        · exact Ideal.mul_mem_left _ _ (haJ n _)
        · exact zero_mem _)
  choose y hyJ hyc using hy
  have htn' : ∀ g : ℕ → Rᵐᵒᵖ, (∀ i, g i ∈ Ring.jacobson Rᵐᵒᵖ) →
      ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => g i)).prod = 0 := htn
  obtain ⟨n, hn⟩ := htn' (fun i => op (y i)) fun i =>
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hyJ i)
  have hn' : (List.ofFn (fun j : Fin (n + 1) => y (j.rev : ℕ))).prod = 0 := by
    have h := congrArg unop hn
    rw [MulOpposite.unop_list_prod, List.map_ofFn, reverse_ofFn] at h
    simpa using h
  apply ha0 n
  rw [← mul_ofFn_prod_congr hab (hf n) (n + 1) (fun j : Fin (n + 1) => y (j.rev : ℕ)) (a n)
    fun j => by
      have hj : ((j.rev : ℕ)) < n + 1 := j.rev.isLt
      rw [hyc]
      simp only [c, hj, ↓reduceDIte]
      congr 2
      ext
      simp only [Fin.val_rev]
      omega, hn', mul_zero]

/-- **Core lemma**, T-nilpotence on either side. -/
theorem core' (hinj : Module.Injective R R) (htn : P_97.left R ∨ P_97.right R) {f : ℕ → R}
    (hf : ∀ i, IsIdempotentElem (f i)) (horth : ∀ i j, i ≠ j → f i * f j = 0)
    (hbad : ∀ k, ¬ GoodAt (k + 1) (f k)) : False :=
  htn.elim (fun h => core hab hinj h hf horth hbad) fun h => core_right hab hinj h hf horth hbad

/-- An idempotent with no good idempotent below it splits (left self-injectivity only). -/
theorem exists_split' (hinjL : Module.Injective R R) (htn : P_97.left R ∨ P_97.right R)
    {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) (hng : NoGoodBelow e) :
    ∃ a : R, IsIdempotentElem a ∧ a ≠ 0 ∧ a ≠ e ∧ a * e = a := by
  by_contra hcon
  push Not at hcon
  have hcen : e ∈ Set.center R := Semigroup.mem_center_iff.mpr fun g => (hab e he g).symm
  have htriv : ∀ q : he.Corner, IsIdempotentElem q → q = 0 ∨ q = 1 := by
    intro q hq
    have hq' : IsIdempotentElem q.val := congrArg Subtype.val hq
    by_cases h0 : q.val = 0
    · exact Or.inl (Subtype.ext h0)
    · by_cases h1 : q.val = e
      · exact Or.inr (Subtype.ext h1)
      · exact absurd (Corner.val_mul he q) (hcon q.val hq' h0 h1)
  have : Nontrivial he.Corner := ⟨⟨1, 0, fun h => he0 (congrArg Subtype.val h)⟩⟩
  have hSL : Module.Injective he.Corner he.Corner := PIRegularSI.injective_corner he hcen hinjL
  have hloc : IsLocalRing he.Corner := isLocalRing_of_injective_of_trivial_idempotents hSL htriv
  have hss : IsSemisimpleRing (he.Corner ⧸ Ring.jacobson he.Corner) :=
    isSemisimpleRing_quotient_of_sum_local (l := [1])
      (by simp [LocalSimpleInjectiveSocle.isLocalIdempotent_one]) (by simp)
  have h24 : P_24 he.Corner := (inferInstance : IsArtinianRing (he.Corner ⧸ Ring.jacobson he.Corner))
  have h20 : P_20 he.Corner := by
    rcases htn with hl | hr
    · exact PerfectSelfInjective.semiprimary_of_perfect hSL (Or.inl (T_105.mpr ⟨MP_7_P_97 he hl, h24⟩))
    · have h97 : P_97.left (RingRelationMeta.idemOp he).Corner :=
        MP_7_P_97 (R := Rᵐᵒᵖ) (RingRelationMeta.idemOp he) hr
      have h97c : P_97.right he.Corner :=
        P_97.well_defined (RingRelationMeta.cornerOp he).symm h97
      exact PerfectSelfInjective.semiprimary_of_perfect hSL (Or.inr (T_105_right.mpr ⟨h97c, h24⟩))
  have : IsSemiprimaryRing he.Corner := h20
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := he.Corner)
  rw [Submodule.zero_eq_bot] at hn
  exact hng e he he0 he.eq n (goodAt_of_corner hab he n hn)

/-- Below every nonzero idempotent there is a nonzero good idempotent. -/
theorem exists_good_le' (hinjL : Module.Injective R R) (htn : P_97.left R ∨ P_97.right R)
    {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    ∃ f : R, IsIdempotentElem f ∧ f ≠ 0 ∧ f * e = f ∧ ∃ n, GoodAt n f := by
  by_contra hcon
  have hng : NoGoodBelow e := fun f hf hf0 hfe n hn => hcon ⟨f, hf, hf0, hfe, n, hn⟩
  let T := {b : R // IsIdempotentElem b ∧ b ≠ 0 ∧ NoGoodBelow b}
  have hstep : ∀ t : T, ∃ p : R × T, IsIdempotentElem p.1 ∧ p.1 ≠ 0 ∧ p.1 * t.val = p.1 ∧
      p.2.val * t.val = p.2.val ∧ p.1 * p.2.val = 0 := by
    rintro ⟨b, hb, hb0, hbng⟩
    obtain ⟨a, ha, ha0, hab', hae⟩ := exists_split' hab hinjL htn hb hb0 hbng
    have hba : b * a = a := by rw [hab a ha b] at hae; exact hae
    have hb' : IsIdempotentElem (b - a) := by
      change (b - a) * (b - a) = b - a
      rw [sub_mul, mul_sub, mul_sub, hb.eq, ha.eq, hae, hba]; abel
    have hb'b : (b - a) * b = b - a := by rw [sub_mul, hb.eq, hae]
    have hb'0 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab')
    have hb'ng : NoGoodBelow (b - a) := fun f hf hf0 hfe =>
      hbng f hf hf0 (by rw [← hfe, mul_assoc, hb'b])
    refine ⟨(a, ⟨b - a, hb', hb'0, hb'ng⟩), ha, ha0, hae, hb'b, ?_⟩
    change a * (b - a) = 0
    rw [mul_sub, hae, ha.eq, sub_self]
  choose step hstep using hstep
  let s : ℕ → T := fun n => Nat.rec ⟨e, he, he0, hng⟩ (fun _ t => (step t).2) n
  have hs_succ : ∀ k, s (k + 1) = (step (s k)).2 := fun k => rfl
  let a : ℕ → R := fun k => (step (s k)).1
  have ha : ∀ k, IsIdempotentElem (a k) := fun k => (hstep (s k)).1
  have hle : ∀ k j, k ≤ j → (s j).val * (s k).val = (s j).val := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact (s k).property.1.eq
    | succ j _ ih =>
      have h1 : (s (j + 1)).val * (s j).val = (s (j + 1)).val := by
        rw [hs_succ]; exact (hstep (s j)).2.2.2.1
      rw [← h1, mul_assoc, ih]
  have horth' : ∀ k j, k < j → a j * a k = 0 := by
    intro k j hkj
    have h1 : a j * (s (k + 1)).val = a j := by
      have := (hstep (s j)).2.2.1
      change a j * (s j).val = a j at this
      rw [← this, mul_assoc, hle (k + 1) j hkj]
    have h2 : a k * (s (k + 1)).val = 0 := by rw [hs_succ]; exact (hstep (s k)).2.2.2.2
    rw [← h1, mul_assoc, hab _ (s (k + 1)).property.1, h2, mul_zero]
  refine core' hab hinjL htn (f := a) ha (fun i j hij => ?_) (fun k => ?_)
  · rcases lt_or_gt_of_ne hij with h | h
    · rw [hab _ (ha i)]; exact horth' i j h
    · exact horth' j i h
  · exact (s k).property.2.2 (a k) (ha k) (hstep (s k)).2.1 (hstep (s k)).2.2.1 (k + 1)

/-- **Abelian ∧ left self-injective ∧ T-nilpotent radical (either side) ⟹ nilpotent radical.** -/
theorem isNilpotent_jacobson' (hinjL : Module.Injective R R)
    (htn : P_97.left R ∨ P_97.right R) : IsNilpotent (Ring.jacobson R) := by
  classical
  let 𝒮 : Set (Set R) := {M | (∀ f ∈ M, IsIdempotentElem f ∧ f ≠ 0 ∧ ∃ n, GoodAt n f) ∧
    M.Pairwise fun a b => a * b = 0}
  obtain ⟨M, hM⟩ : ∃ M, Maximal (· ∈ 𝒮) M := by
    refine zorn_subset 𝒮 fun c hc hchain => ⟨⋃₀ c, ⟨fun f hf => ?_, ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨t, ht, hft⟩ := Set.mem_sUnion.mp hf
      exact (hc ht).1 f hft
    · rintro x hx y hy hxy
      obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp hx
      obtain ⟨t', ht', hyt'⟩ := Set.mem_sUnion.mp hy
      rcases hchain.total ht ht' with h | h
      · exact (hc ht').2 (h hxt) hyt' hxy
      · exact (hc ht).2 hxt (h hyt') hxy
  have hbound : ∃ N, ∀ f ∈ M, GoodAt N f := by
    by_contra hcon
    push Not at hcon
    choose F hFM hFbad using hcon
    choose! ind hind using fun f (hf : f ∈ M) => (hM.1.1 f hf).2.2
    have hlt : ∀ N, N < ind (F N) := fun N => by
      by_contra h
      push Not at h
      exact hFbad N ((hind _ (hFM N)).mono h)
    let n : ℕ → ℕ := fun k => Nat.rec 1 (fun _ m => ind (F m)) k
    have hn_succ : ∀ k, n (k + 1) = ind (F (n k)) := fun k => rfl
    have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun k => by
      rw [hn_succ]; exact hlt _
    have hn_ge : ∀ k, k + 1 ≤ n k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hn_mono (Nat.lt_succ_self k)))
    have hne : ∀ j k, j < k → F (n j) ≠ F (n k) := by
      intro j k hjk heq
      have h1 : GoodAt (n (j + 1)) (F (n j)) := by rw [hn_succ]; exact hind _ (hFM _)
      have h2 : GoodAt (n k) (F (n j)) := h1.mono (hn_mono.monotone (Nat.succ_le_of_lt hjk))
      exact hFbad (n k) (heq ▸ h2)
    refine core' hab hinjL htn (f := fun k => F (n k)) (fun k => (hM.1.1 _ (hFM _)).1)
      (fun i j hij => ?_) (fun k h => hFbad (n k) (h.mono (hn_ge k)))
    rcases lt_or_gt_of_ne hij with h | h
    · exact hM.1.2 (hFM _) (hFM _) (hne _ _ h)
    · exact hM.1.2 (hFM _) (hFM _) (hne _ _ h).symm
  obtain ⟨N, hN⟩ := hbound
  refine ⟨N, ?_⟩
  rw [Submodule.zero_eq_bot]
  obtain ⟨D, ⟨D', hDD'⟩, hKD⟩ := isCSRing_of_injective hinjL (Ring.jacobson R ^ N)
  obtain ⟨h, hh, hhD⟩ := exists_isIdempotentElem_mem_iff_of_isCompl hDD'
  by_cases hh0 : h = 0
  · rw [eq_bot_iff]
    intro x hx
    have := (hhD x).mp (hKD.le hx)
    rw [hh0, mul_zero] at this
    exact (Ideal.mem_bot).mpr this.symm
  exfalso
  have horth : ∀ f ∈ M, h * f = 0 := by
    intro f hf
    by_contra hx
    have hfi := (hM.1.1 f hf).1
    have hxD : h * f ∈ D := (hhD _).mpr (by rw [mul_assoc, ← hab h hh f, ← mul_assoc, hh.eq])
    obtain ⟨r, hr0, hrK⟩ := exists_smul_mem_of_isEssentialIn hKD hxD hx
    rw [smul_eq_mul] at hr0 hrK
    apply hr0
    calc r * (h * f) = r * (h * f) * f := by rw [mul_assoc r, mul_assoc h, hfi.eq]
      _ = f * (r * (h * f)) := (hab f hfi _).symm
      _ = 0 := hN f hf _ hrK
  obtain ⟨f', hf', hf'0, hf'h, hgood⟩ := exists_good_le' hab hinjL htn hh hh0
  have hf'b : ∀ b ∈ M, f' * b = 0 := fun b hb => by
    rw [← hf'h, mul_assoc, horth b hb, mul_zero]
  have hf'M : f' ∉ M := fun hm => hf'0 (by rw [← hf'b f' hm, hf'.eq])
  have hins : insert f' M ∈ 𝒮 := by
    refine ⟨fun f hf => ?_, ?_⟩
    · rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact ⟨hf', hf'0, hgood⟩
      · exact hM.1.1 f hf
    · refine Set.pairwise_insert.mpr ⟨hM.1.2, fun b hb _ => ⟨hf'b b hb, ?_⟩⟩
      rw [hab b (hM.1.1 b hb).1 f']
      exact hf'b b hb
  exact hf'M (hM.2 hins (Set.subset_insert _ _) (Set.mem_insert _ _))

end AbelianSITNil

variable {R : Type u} [Ring R]

/-- **T_101381** (matching `T_101381/LOG.yaml`, side codes `0:40 ∧ 4:80 ∧ 4:97 ⟹ 0:21`):
*Abelian ∧ self-injective on the left or right ∧ T-nilpotent radical on the left or right ⟹
nilpotent radical.* -/
@[dart_ring_theorem]
theorem T_101381 : P_40 R ∧ (P_80.left R ∨ P_80.right R) ∧ (P_97.left R ∨ P_97.right R) →
    P_21 R := by
  rintro ⟨h40, hL | hR, htn⟩
  · exact AbelianSITNil.isNilpotent_jacobson' h40 hL htn
  · refine (SymmetricRingProperty.symmetric_iff' R P_21).mpr
      (AbelianSITNil.isNilpotent_jacobson' (R := Rᵐᵒᵖ)
        ((SymmetricRingProperty.symmetric_iff' R P_40).mp h40) hR ?_)
    exact htn.symm.imp id (RingProperty.right_op_of_left R)

end DartLean
