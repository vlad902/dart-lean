module

public import DartLean.Slop.RingTheorems.T_101424.OrthogonalAction
public import DartLean.Slop.RingTheorems.T_101424.PushoutTrace
public import DartLean.Slop.Annihilators.Rickart
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.ChainConditions.LocalIdempotents
public import DartLean.Slop.RingProperties.P_48.Def

@[expose] public section

namespace DartLean.ZornFPFSimpleInjective

/-! # Local support of the homogeneous socle ideal -/

universe u

variable {R : Type u} [Ring R]

theorem exists_orthogonal_maximal (Q : R → Prop) (s₀ : Set R)
    (hs₀ : ∀ e ∈ s₀, Q e ∧ IsIdempotentElem e ∧ e ≠ 0)
    (h₀orth : s₀.Pairwise fun e f => e * f = 0)
    (hfinite : ∀ e : ℕ → R, (∀ i, Q (e i)) → (∀ i, IsIdempotentElem (e i)) →
      (∀ i j, i ≠ j → e i * e j = 0) → False) :
    ∃ s : Finset R, s₀ ⊆ (s : Set R) ∧
      (∀ e ∈ s, Q e ∧ IsIdempotentElem e ∧ e ≠ 0) ∧
      (s : Set R).Pairwise (fun e f => e * f = 0) ∧
      ∀ e, Q e → IsIdempotentElem e → e ≠ 0 →
        (∀ f ∈ s, e * f = 0 ∧ f * e = 0) → False := by
  classical
  let Good (s : Set R) := (∀ e ∈ s, Q e ∧ IsIdempotentElem e ∧ e ≠ 0) ∧
    s.Pairwise (fun e f => e * f = 0)
  have hchainBound (c : Set (Set R)) (hc : c ⊆ {s : Set R | Good s})
      (hchain : IsChain (· ⊆ ·) c) (_ : c.Nonempty) :
      ∃ ub ∈ {s : Set R | Good s}, ∀ z ∈ c, z ⊆ ub := by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    · rintro e ⟨A, hA, he⟩
      exact (hc hA).1 e he
    · rintro e ⟨A, hA, he⟩ f ⟨C, hC, hf⟩ hne
      rcases hchain.total hA hC with hs | hs
      · exact (hc hC).2 (hs he) hf hne
      · exact (hc hA).2 he (hs hf) hne
  obtain ⟨B, hstart, hB⟩ := zorn_subset_nonempty {s : Set R | Good s} hchainBound
    s₀ ⟨hs₀, h₀orth⟩
  have hb : Good B := hB.1
  have hBF : B.Finite := by
    by_contra! hInf
    let v := Set.Infinite.natEmbedding B hInf
    exact hfinite (fun n => (v n).val)
      (fun n => (hb.1 _ (v n).property).1)
      (fun n => (hb.1 _ (v n).property).2.1)
      (fun i j hij => hb.2 (v i).property (v j).property
        (fun he => hij (v.injective (Subtype.ext he))))
  refine ⟨hBF.toFinset, by simpa using hstart, ?_, ?_, ?_⟩
  · simpa [Set.Finite.mem_toFinset] using hb.1
  · simpa using hb.2
  · intro e hQ he he0 horth
    have heB : e ∉ B := by
      intro hm
      exact he0 (he.eq.symm.trans (horth e (hBF.mem_toFinset.mpr hm)).1)
    have hgood : Good (insert e B) := by
      constructor
      · intro f hf
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact ⟨hQ, he, he0⟩
        · exact hb.1 f hf
      · intro x hx y hy hne
        by_cases hxe : x = e
        · subst x
          exact (horth y (hBF.mem_toFinset.mpr ((Set.mem_insert_iff.mp hy).resolve_left
            hne.symm))).1
        · have hxB := (Set.mem_insert_iff.mp hx).resolve_left hxe
          rcases Set.mem_insert_iff.mp hy with hyE | hyB
          · rw [hyE]
            exact (horth x (hBF.mem_toFinset.mpr hxB)).2
          · exact hb.2 hxB hyB hne
    exact heB (hB.2 hgood (Set.subset_insert e B) (Set.mem_insert _ _))

theorem sum_orthogonal_idempotent {s : Finset R}
    (hi : ∀ e ∈ s, IsIdempotentElem e)
    (ho : (s : Set R).Pairwise fun e f => e * f = 0) :
    IsIdempotentElem (∑ e ∈ s, e) ∧
      ∀ e ∈ s, (∑ f ∈ s, f) * e = e ∧ e * (∑ f ∈ s, f) = e := by
  classical
  have h (e : R) (he : e ∈ s) : (∑ f ∈ s, f) * e = e ∧ e * (∑ f ∈ s, f) = e := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact ⟨(Finset.sum_eq_single_of_mem e he (fun f hf hne => ho hf he hne)).trans (hi _ he).eq,
      (Finset.sum_eq_single_of_mem e he (fun f hf hne => ho he hf hne.symm)).trans (hi _ he).eq⟩
  have hsum : IsIdempotentElem (∑ e ∈ s, e) := by
    change (∑ e ∈ s, e) * (∑ e ∈ s, e) = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e he => (h e he).1)
  exact ⟨hsum, h⟩

theorem right_ann_detects {W L : Ideal R} (hL : Maximal (fun L => Disjoint W L) L)
    {g : R} (hg : IsIdempotentElem g) (hg0 : g ≠ 0)
    (hgb : ∀ l ∈ L, l * g = 0) : ∃ w ∈ W, w * g ≠ 0 := by
  classical
  by_contra! hW
  let G := Ideal.span {g}
  have hdisj : Disjoint W (L ⊔ G) := by
    refine Submodule.disjoint_def.mpr fun x hxW hx => ?_
    obtain ⟨l, hl, y, hy, hlx⟩ := Submodule.mem_sup.mp hx
    have hy' := (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp hy
    have hz : y = 0 := by
      have h := hW x hxW
      rwa [← hlx, add_mul, hgb l hl, hy', zero_add] at h
    rw [hz, add_zero] at hlx
    exact Submodule.disjoint_def.mp hL.1 x hxW (hlx ▸ hl)
  have hle := hL.2 hdisj (show L ≤ L ⊔ G from le_sup_left)
  have hgm : g ∈ L := hle ((le_sup_right : G ≤ L ⊔ G) (Submodule.mem_span_singleton_self g))
  exact hg0 (hg.eq.symm.trans (hgb g hgm))

private theorem exists_primitive_below {g : R} (hg : IsIdempotentElem g) (hg0 : g ≠ 0)
    (horth : OrthogonallyFinite hg.Corner) :
    ∃ q : R, TauCeti.IsPrimitiveIdempotent q ∧ g * q = q ∧ q * g = q := by
  obtain ⟨l, hprim, _, _, hsum⟩ := exists_splitsIntoPrimitives_one horth
  cases l with
  | nil =>
    have h := congrArg Subtype.val hsum
    exact (hg0 (by simpa using h.symm)).elim
  | cons a l =>
    have ha := hprim a (List.mem_cons_self)
    refine ⟨a.val, TauCeti.isPrimitiveIdempotent_iff_eq_zero_or_eq.mpr ⟨?_, ?_, ?_⟩,
      Corner.e_mul_coe hg a, Corner.coe_mul_e hg a⟩
    · exact congrArg Subtype.val ha.isIdempotentElem.eq
    · exact fun h => ha.ne_zero (Subtype.ext h)
    · intro b hb hab hba
      let b' : hg.Corner := ⟨b, (Subsemigroup.mem_corner_iff hg).mpr
        ⟨by rw [← hab, ← mul_assoc, Corner.e_mul_coe],
         by rw [← hba, mul_assoc, Corner.coe_mul_e]⟩⟩
      have hb' : IsIdempotentElem b' := Subtype.ext hb.eq
      have hab' : a * b' = b' := Subtype.ext hab
      have hba' : b' * a = b' := Subtype.ext hba
      exact (ha.eq_zero_or_eq hb' hab' hba').imp (congrArg Subtype.val) (congrArg Subtype.val)

private theorem exists_local_below {W L : Ideal R} (h0 : P_48 R)
    (hL : Maximal (fun L => Disjoint W L) L)
    (hfinite : ∀ e : ℕ → R, (∀ i, IsIdempotentElem (e i)) →
      (∀ i j, i ≠ j → e i * e j = 0) → (∀ i, ∃ w ∈ W, w * e i ≠ 0) → False)
    {g : R} (hg : IsIdempotentElem g) (hg0 : g ≠ 0) (hgL : ∀ l ∈ L, l * g = 0) :
    ∃ h : R, IsLocalIdempotent h ∧ g * h = h ∧ h * g = h ∧ ∀ l ∈ L, l * h = 0 := by
  have hcorner : OrthogonallyFinite hg.Corner := by
    rintro ⟨f, hf, hf0⟩
    have hid (i : ℕ) : IsIdempotentElem (f i).val := by
      change (f i).val * (f i).val = (f i).val
      exact congrArg Subtype.val (hf.idem i).eq
    refine hfinite (fun i => (f i).val) hid
      (fun i j hij => congrArg Subtype.val (hf.ortho hij)) (fun i => ?_)
    refine right_ann_detects hL (hid i)
      (fun he => hf0 i (Subtype.ext he)) fun l hl => ?_
    rw [← Corner.e_mul_coe hg (f i), ← mul_assoc, hgL l hl, zero_mul]
  obtain ⟨h, hp, hgh, hhg⟩ := exists_primitive_below hg hg0 hcorner
  refine ⟨h, isLocalIdempotent_of_isPrimitiveIdempotent ?_ hp, hgh, hhg, fun l hl => ?_⟩
  · intro a ha
    obtain ⟨f, hf, hfe, hf0⟩ := h0 (Ideal.span {a})
      (fun hle => ha (hle (Submodule.mem_span_singleton_self a)))
    exact ⟨f, hfe, hf, hf0⟩
  · rw [← hgh, ← mul_assoc, hgL l hl, zero_mul]

private theorem exists_idempotent_mul_of_P48 (h0 : P_48 R) {a : R}
    (ha : a ∉ Ring.jacobson R) : ∃ b : R, IsIdempotentElem (a * b) ∧ a * b ≠ 0 := by
  have ha' : MulOpposite.op a ∉ Ring.jacobson Rᵐᵒᵖ :=
    fun h => ha (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp h)
  obtain ⟨e, he, hid, he0⟩ := P_48.symmetric h0 (Ideal.span {MulOpposite.op a})
    (fun hle => ha' (hle (Submodule.mem_span_singleton_self _)))
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp he
  have hbe : a * b.unop = e.unop := congrArg MulOpposite.unop hb
  refine ⟨b.unop, ?_, ?_⟩
  · rw [hbe]
    exact congrArg MulOpposite.unop hid.eq
  · rw [hbe]
    exact fun h => he0 (MulOpposite.unop_injective h)

/-- Sufficiently many local idempotents act on the homogeneous simple type. The trace
through this finite family acts as the identity on the entire homogeneous ideal. -/
theorem exists_local_trace_cover (hF : P_79.left R) (h0 : P_48 R)
    (W : Ideal R) [W.IsTwoSided] {V : Type u} [AddCommGroup V] [Module R V]
    [IsSimpleModule R V] [IsSemisimpleModule R W] (hiso : IsIsotypicOfType R W V) :
    ∃ (s : Finset R) (a : R),
      (∀ h ∈ s, IsLocalIdempotent h ∧ ∃ w ∈ W, w * h ≠ 0) ∧
      a ∈ TwoSidedIdeal.span (s : Set R) ∧ ∀ w ∈ W, w * a = w := by
  classical
  obtain ⟨L, hL⟩ := exists_maximal_disjoint W
  let Q (e : R) := IsLocalIdempotent e ∧ ∀ l ∈ L, l * e = 0
  have hfinite := no_infinite_action hF W V hiso
  obtain ⟨s, _, hs, horth, hmax⟩ := exists_orthogonal_maximal Q ∅ (by simp)
    (by simp) (fun f hQ hid ho =>
      hfinite f hid ho (fun i => right_ann_detects hL (hid i) (hQ i).1.ne_zero (hQ i).2))
  let e := ∑ h ∈ s, h
  let p := 1 - e
  have he := sum_orthogonal_idempotent (fun h hs' => (hs h hs').2.1) horth
  have hp : IsIdempotentElem p := he.1.one_sub
  have heB (l : R) (hl : l ∈ L) : l * e = 0 := by
    rw [show e = ∑ h ∈ s, h from rfl, Finset.mul_sum]
    exact Finset.sum_eq_zero fun h hh => (hs h hh).1.2 l hl
  have hcomp {b : R} (hb : ∀ l ∈ L, l * b = 0) : p * b * p ∈ Ring.jacobson R := by
    by_contra hJ
    obtain ⟨r, hf, hf0⟩ := exists_idempotent_mul_of_P48 h0 hJ
    let f := p * b * p * r
    have hpf : p * f = f := by dsimp [f]; simp only [← mul_assoc, hp.eq]
    have hfB (l : R) (hl : l ∈ L) : l * f = 0 := by
      have hlp : l * p = l := by simp [p, mul_sub, heB l hl]
      change l * (p * b * p * r) = 0
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hlp, hb l hl, zero_mul, zero_mul]
    let g := f * p
    have hg : IsIdempotentElem g := by
      change f * p * (f * p) = f * p
      rw [mul_assoc, ← mul_assoc p f p, hpf, ← mul_assoc, hf.eq]
    have hgf : g * f = f := by rw [show g = f * p from rfl, mul_assoc, hpf, hf.eq]
    have hg0 : g ≠ 0 := fun hz => hf0 (show f = 0 from by rw [← hgf, hz, zero_mul])
    have hpg : p * g = g := by rw [show g = f * p from rfl, ← mul_assoc, hpf]
    have hgp : g * p = g := by rw [show g = f * p from rfl, mul_assoc, hp.eq]
    have hgB (l : R) (hl : l ∈ L) : l * g = 0 := by
      rw [show g = f * p from rfl, ← mul_assoc, hfB l hl, zero_mul]
    obtain ⟨h, hh, hgh, hhg, hhB⟩ := exists_local_below h0 hL hfinite hg hg0 hgB
    apply hmax h ⟨hh, hhB⟩ hh.isIdempotentElem hh.ne_zero
    intro k hk
    have hpk : p * k = 0 := by
      change (1 - e) * k = 0
      rw [sub_mul, one_mul, show e * k = k from (he.2 k hk).1, sub_self]
    have hkp : k * p = 0 := by
      change k * (1 - e) = 0
      rw [mul_sub, mul_one, show k * e = k from (he.2 k hk).2, sub_self]
    have hhp : h * p = h := by rw [← hhg, mul_assoc, hgp]
    have hph : p * h = h := by rw [← hgh, ← mul_assoc, hpg]
    exact ⟨by rw [← hhp, mul_assoc, hpk, mul_zero],
      by rw [← hph, ← mul_assoc, hkp, zero_mul]⟩
  obtain ⟨n, c, d, r, t, hsum, hd, hc⟩ := graph_trace hF W L hL.1
  let i : R := ∑ k, (r k + t k) * (e * d k + p * d k * e)
  let j : R := ∑ k, (r k + t k) * (p * d k * p)
  have hJ : j ∈ Ring.jacobson R := (Ring.jacobson R).sum_mem fun k _ =>
    (Ring.jacobson R).mul_mem_left _ (hcomp (hd k))
  let A := TwoSidedIdeal.span (s : Set R)
  have heA : e ∈ A := A.asIdeal.sum_mem fun h hh => TwoSidedIdeal.subset_span hh
  have hiA : i ∈ A := A.asIdeal.sum_mem fun k _ =>
    A.mul_mem_left _ _ (A.asIdeal.add_mem (A.mul_mem_right _ _ heA) (A.mul_mem_left _ _ heA))
  have hsplit (b : R) : e * b + p * b * e + p * b * p = b := by
    dsimp [p]; noncomm_ring
  have hij : i + j = ∑ k, (r k + t k) * d k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_add, hsplit]
  have hWsum (w : R) (hw : w ∈ W) : w * (i + j) = w := by
    calc
      w * (i + j) = w * (∑ k, (r k * c k + t k * d k)) := by
        rw [hij, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mul_add, ← mul_assoc, add_mul]
        rw [hc k (w * r k) (Ideal.mul_mem_right _ _ hw)]
      _ = w := by rw [hsum, mul_one]
  obtain ⟨u, hu⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hJ).exists_right_inv
  refine ⟨s, i * u, fun h hh => ⟨(hs h hh).1.1,
    right_ann_detects hL (hs h hh).2.1 (hs h hh).2.2 (hs h hh).1.2⟩,
    A.mul_mem_right _ _ hiA, fun w hw => ?_⟩
  have hwi : w * i = w * (1 - j) := by
    have hs := hWsum w hw
    rw [mul_add] at hs
    rw [mul_sub, mul_one]
    exact (eq_sub_iff_add_eq).mpr hs
  rw [← mul_assoc, hwi, mul_assoc, hu, mul_one]

end DartLean.ZornFPFSimpleInjective
