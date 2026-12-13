module

public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.RingTheorems.T_75
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.Slop.Distributive.NoetherianSerial

@[expose] public section

universe u v

namespace DartLean

/-! # `T_100664` — left serial ∧ left Kasch ⟹ essential left socle

**Proof** (left modules; this project's own argument, no published source is known).
Write `1 = ∑ aᵢ` with idempotents `aᵢ` and each `R aᵢ` uniserial (`P_77`); the nonzero `aᵢ` are
local (`isLocalIdempotent_of_chain`) and `R` is semiperfect (`T_75_of_left`).
1. For a local `e`, left Kasch gives a minimal left ideal `R x` with `e x = x` (the right
   annihilator of a maximal left ideal `⊇ R (1 - e)`); one component `x aᵢ ≠ 0` is again minimal
   and lies in the uniserial `R aᵢ` (`exists_data`).
2. Uniserial `R aᵢ` is uniform: a minimal `R x ⊆ R aᵢ` lies in every nonzero `R y ⊆ R aᵢ`
   (`exists_mul_eq_of_chain`).  With this in place of left CS + C2, N–Y's type-counting argument
   (`ContKasch.exists_isMinElt_of_kasch`; the types of local idempotents are the isotypic
   components of `R ⧸ J`, a finite set) shows that every local `R g` contains a minimal left
   ideal (`exists_isMinElt`).
3. Each nonzero `R aᵢ` therefore has a simple essential socle, and `soc(_R R)` is essential in
   `⨁ R aᵢ = R`: for `0 ≠ w ∈ K`, left-multiplying moves the components `w aᵢ` into the socle one
   at a time without killing `w` (`isEssential_socle`).
-/

namespace SerialKaschSocle

open ContKasch

variable {R : Type u} [Ring R]

theorem chain_of_le {e : R} {F : Ideal R} (heF : e ∈ F)
    (hch : ∀ J K : Ideal R, J ≤ F → K ≤ F → J ≤ K ∨ K ≤ J) : DartLean.NoethSerial.CU e := by
  intro y z hy hz
  have hyF : Ideal.span {y} ≤ F := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hy]
    exact F.mul_mem_left y heF
  have hzF : Ideal.span {z} ≤ F := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hz]
    exact F.mul_mem_left z heF
  rcases hch _ _ hyF hzF with h | h
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self y))
    exact Or.inl ⟨r, hr.symm⟩
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self z))
    exact Or.inr ⟨r, hr.symm⟩

/-- **Uniserial ⟹ uniform**: a minimal `R x ⊆ R e` lies in every nonzero `R y ⊆ R e`. -/
theorem exists_mul_eq_of_chain {e x y : R} (hch : DartLean.NoethSerial.CU e) (hx : IsMinElt x) (hxe : x * e = x)
    (hy0 : y ≠ 0) (hye : y * e = y) : ∃ v : R, v * y = x := by
  rcases hch x y hxe hye with ⟨r, hr⟩ | ⟨t, ht⟩
  · exact ⟨r, hr.symm⟩
  · obtain ⟨u, hu⟩ := hx.2 t (ht ▸ hy0)
    exact ⟨u, by rw [ht, hu]⟩

section Main

variable {ι : Type v} (s : Finset ι) (a : ι → R) (hidem : ∀ i ∈ s, IsIdempotentElem (a i))
  (hsum : ∑ i ∈ s, a i = 1)
  (hch : ∀ i ∈ s, ∀ J K : Ideal R, J ≤ Ideal.span {a i} → K ≤ Ideal.span {a i} →
    J ≤ K ∨ K ≤ J)
  (hK : ∀ m : Ideal R, m.IsMaximal → ∃ x : R, x ≠ 0 ∧ ∀ y ∈ m, y * x = 0)

include hch in
theorem chain_a {i : ι} (hi : i ∈ s) : DartLean.NoethSerial.CU (a i) :=
  chain_of_le (Ideal.mem_span_singleton_self _) (hch i hi)

include hidem hch in
theorem local_a {i : ι} (hi : i ∈ s) (h0 : a i ≠ 0) : IsLocalIdempotent (a i) :=
  isLocalIdempotent_of_chain (hidem i hi) h0 (hch i hi)

include hidem hsum hch hK in
/-- **Step 1.** For a local `e`, a minimal `x` with `e x = x` inside some local uniserial `R aᵢ`. -/
theorem exists_data {e : R} (he : IsLocalIdempotent e) :
    ∃ i ∈ s, IsLocalIdempotent (a i) ∧ ∃ x : R, IsMinElt x ∧ x * a i = x ∧ e * x = x := by
  classical
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _
    (span_one_sub_ne_top he.isIdempotentElem he.ne_zero)
  obtain ⟨b, hb0, hann⟩ := hK m hm
  have hb := isMinElt_of_ann hm hb0 hann
  have heb : e * b = b := by
    have := hann _ (hle (Ideal.mem_span_singleton_self _))
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  have hbsum : ∑ i ∈ s, b * a i = b := by rw [← Finset.mul_sum, hsum, mul_one]
  obtain ⟨i, hi, hbi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hbsum.symm ▸ hb0)
  have hai0 : a i ≠ 0 := fun h0 => hbi (by rw [h0, mul_zero])
  refine ⟨i, hi, local_a s a hidem hch hi hai0, b * a i, hb.mul_right hbi, ?_,
    by rw [← mul_assoc, heb]⟩
  rw [mul_assoc, (hidem i hi).eq]

include hidem hsum hch hK in
/-- **Step 2.** Every local `R g` contains a minimal left ideal (N–Y's type count, with
uniseriality of the `R aᵢ` in place of left CS + C2). -/
theorem exists_isMinElt (hR : IsSemiperfectRing R) {g : R} (hg : IsLocalIdempotent g) :
    ∃ y : R, IsMinElt y ∧ y * g = y := by
  classical
  choose I hI hF X hX hXF hEX using fun e : {e : R // IsLocalIdempotent e} =>
    exists_data s a hidem hsum hch hK e.property
  let σ : {e : R // IsLocalIdempotent e} → {e : R // IsLocalIdempotent e} :=
    fun e => ⟨a (I e), hF e⟩
  have hinj : ∀ b b', typ (σ b).val = typ (σ b').val → typ b.val = typ b'.val := by
    intro b b' h
    obtain ⟨r, hr⟩ := exists_not_mem_of_typ_eq (hF b') (hF b) h.symm
    obtain ⟨c, d, hfc, hcg, hgd, hdf, hcd⟩ := exists_retract (hF b) (hF b').isIdempotentElem hr
    have hxc0 : X b * c ≠ 0 := fun h0 => (hX b).1 (by
      rw [← hXF b, ← hcd, ← mul_assoc, h0, zero_mul])
    obtain ⟨w, hw⟩ := exists_mul_eq_of_chain (chain_a s a hch (hI b')) (hX b') (hXF b')
      hxc0 (by rw [mul_assoc, hcg])
    have hne : b'.val * w * b.val * X b ≠ 0 := by
      intro h0
      apply (hX b').1
      calc X b' = b'.val * (w * (X b * c)) := by rw [hw, hEX b']
        _ = b'.val * w * (b.val * X b) * c := by rw [hEX b]; simp only [mul_assoc]
        _ = 0 := by rw [← mul_assoc (b'.val * w), h0, zero_mul]
    exact (typ_eq_of_not_mem b'.property b.property fun hJ => hne ((hX b).jac_mul hJ)).symm
  obtain ⟨b, hb⟩ := pigeon_local hR σ hinj ⟨g, hg⟩
  obtain ⟨r, hr⟩ := exists_not_mem_of_typ_eq hg (hF b) hb.symm
  obtain ⟨c, d, hfc, hcg, hgd, hdf, hcd⟩ := exists_retract (hF b) hg.isIdempotentElem hr
  have hxc0 : X b * c ≠ 0 := fun h0 => (hX b).1 (by
    rw [← hXF b, ← hcd, ← mul_assoc, h0, zero_mul])
  exact ⟨X b * c, (hX b).mul_right hxc0, by rw [mul_assoc, hcg]⟩

include hidem hsum hch hK in
/-- **Step 3.** The left socle is essential. -/
theorem isEssential_socle (hR : IsSemiperfectRing R) : IsEssential (Ring.socle R) := by
  classical
  intro K hK0
  have key : ∀ B : Finset ι, ∀ w ∈ K, w ≠ 0 →
      (∀ i ∈ s, i ∉ B → w * a i ∈ Ring.socle R) → Ring.socle R ⊓ K ≠ ⊥ := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      intro w hwK hw0 hw
      have hws : w ∈ Ring.socle R := by
        rw [← mul_one w, ← hsum, Finset.mul_sum]
        exact Submodule.sum_mem _ fun i hi => hw i hi (Finset.notMem_empty i)
      intro h0
      have : w ∈ Ring.socle R ⊓ K := ⟨hws, hwK⟩
      rw [h0, Submodule.mem_bot] at this
      exact hw0 this
    | insert i B hiB ih =>
      intro w hwK hw0 hw
      by_cases hwi : i ∈ s → w * a i ∈ Ring.socle R
      · refine ih w hwK hw0 fun j hj hjB => ?_
        by_cases hji : j = i
        · subst hji; exact hwi hj
        · exact hw j hj (by simp [hji, hjB])
      · push Not at hwi
        obtain ⟨his, hwi⟩ := hwi
        have hwi0 : w * a i ≠ 0 := fun h0 => hwi (h0 ▸ Submodule.zero_mem _)
        have hai0 : a i ≠ 0 := fun h0 => hwi0 (by rw [h0, mul_zero])
        obtain ⟨y, hy, hyi⟩ :=
          exists_isMinElt s a hidem hsum hch hK hR (local_a s a hidem hch his hai0)
        obtain ⟨v, hv⟩ := exists_mul_eq_of_chain (chain_a s a hch his) hy hyi hwi0
          (by rw [mul_assoc, (hidem i his).eq])
        refine ih (v * w) (Ideal.mul_mem_left K v hwK) ?_ fun j hj hjB => ?_
        · intro h0; apply hy.1; rw [← hv, ← mul_assoc, h0, zero_mul]
        · by_cases hji : j = i
          · subst hji; rw [mul_assoc, hv]; exact hy.mem_socle
          · rw [mul_assoc]
            exact (Ring.socle R).mul_mem_left v (hw j hj (by simp [hji, hjB]))
  obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  exact key s w hwK hw0 fun i hi his => absurd hi his

end Main

end SerialKaschSocle

variable {R : Type u} [Ring R]

/-- **T_100664** (matching `T_100664/LOG.yaml`, side codes `2:77 ∧ 2:81 ⟹ 2:101`):
*left serial ∧ left Kasch ⟹ essential left socle.* -/
@[dart_ring_theorem]
theorem T_100664 : P_77.left R ∧ P_81.left R → P_101.left R := by
  rintro ⟨h77, h81⟩
  have hR := ContKasch.isSemiperfectRing_of_P_25 (T_75_of_left h77)
  obtain ⟨ι, f, hindep, hsup, hchain⟩ := h77
  obtain ⟨s, a, hmem, hidem, hsum⟩ := exists_idempotents_of_iSupIndep hindep hsup
  have hch : ∀ i ∈ s, ∀ J K : Ideal R, J ≤ Ideal.span {a i} → K ≤ Ideal.span {a i} →
      J ≤ K ∨ K ≤ J := by
    intro i _ J K hJ hK
    have hle : Ideal.span {a i} ≤ f i :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hmem i))
    exact hchain i J K (hJ.trans hle) (hK.trans hle)
  exact SerialKaschSocle.isEssential_socle s a hidem hsum hch
    (fun m hm => DartLean.KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch h81 hm) hR

/-- **T_100664, right-handed mirror** (`3:77 ∧ 3:81 ⟹ 3:101`). -/
theorem T_100664_right : P_77.right R ∧ P_81.right R → P_101.right R :=
  T_100664 (R := Rᵐᵒᵖ)

end DartLean
