module

public import DartLean.Slop.FPF.BiregularTop
public import DartLean.Slop.FPF.CoherentDefect
public import DartLean.Slop.FPF.FPFRegularSelfInjective
public import DartLean.Slop.Framework.ProdRingProperty
public import DartLean.Slop.Regular.CuntzRegularHelpers
public import DartLean.Slop.Regular.MatrixSemiregular
public import DartLean.Slop.RingProperties.P_79.Meta
public import DartLean.Slop.RingProperties.P_87.Meta

/-! # Stable finiteness of semiregular FPF rings with opposite coherence

The orthogonal shifts of a nonzero defect are kept in a direct sum with an essential
complement in the regular top. No nonzero central idempotent supported on the defect
can belong to this sum. The lifting and coherent annihilator lemmas then exclude the defect.
-/

@[expose] public section

namespace DartLean.FPFSemiregularCoherent

open MulOpposite

universe u

variable {R : Type u} [Ring R]

local notation "B" => R ⧸ Ring.jacobson R
local notation "π" => Ideal.Quotient.mk (Ring.jacobson R)

private theorem fixers_sup (hreg : IsVonNeumannRegular B) {A D : Ideal R}
    (hA : ∀ x ∈ A, ∃ e ∈ A, IsIdempotentElem e ∧ x * e = x)
    (hD : ∀ x ∈ D, ∃ e ∈ D, IsIdempotentElem e ∧ x * e = x)
    (hdisj : Disjoint (A.map π) (D.map π)) :
    ∀ x ∈ A ⊔ D, ∃ e ∈ A ⊔ D, IsIdempotentElem e ∧ x * e = x := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a, ha, haidem, hxa⟩ := hA x hx
  obtain ⟨d, hd, hdidem, hyd⟩ := hD y hy
  obtain ⟨f, hf, haf, hdf, hfmem⟩ := FPFBireg.exists_idem_step haidem hdidem hreg
    (fun b c hbc => by
      rw [← Ideal.Quotient.eq, map_mul, map_mul] at hbc
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact Ideal.mem_bot.mp (hdisj.le_bot
        ⟨hbc ▸ (A.map π).mul_mem_left (π b) (Ideal.mem_map_of_mem π ha),
         (D.map π).mul_mem_left (π c) (Ideal.mem_map_of_mem π hd)⟩))
  refine ⟨f, sup_le_sup ((Ideal.span_singleton_le_iff_mem _).mpr ha)
    ((Ideal.span_singleton_le_iff_mem _).mpr hd) hfmem, hf, ?_⟩
  rw [add_mul, ← hxa, mul_assoc x a f, haf, ← hyd, mul_assoc y d f, hdf]

open FPFBireg FPFRegular in
/-- An infinite defect in the regular top yields an essential image of a left ideal
with local idempotent right fixers. This image avoids right ideals on the defect support. -/
private theorem exists_avoiding_image (h50 : P_50 R) (hfpf : P_79.left R ∨ P_79.right R)
    {x y : B} (hxy : x * y = 1) (hyx : y * x ≠ 1) :
    ∃ c : B, IsIdempotentElem c ∧ c ≠ 0 ∧ (∀ b : B, Commute c b) ∧
      ∃ A : Ideal R, IsEssential (A.map π) ∧
        (∀ z ∈ A, ∃ f ∈ A, IsIdempotentElem f ∧ z * f = z) ∧
        ∀ v : B, v ≠ 0 → v * c = v → ∃ b : B, v * b ∉ A.map π := by
  classical
  let g := 1 - y * x
  have hg0 : g ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
  obtain ⟨c, hc, hci, hcomm, hgc⟩ :=
    FPFBiregularTop.exists_central_support h50 hfpf (one_sub_mul_idem hxy)
  change g * c = g at hgc
  change c ∈ Igen g at hc
  have hc0 : c ≠ 0 := fun h => hg0 (by rw [← hgc, h, mul_zero])
  let E := shiftIdem x y
  have hEc (n : ℕ) : c * E n = E n :=
    central_mul_shiftIdem (Semigroup.mem_center_iff.mpr fun b => (hcomm b).eq.symm)
      ((hcomm g).eq.trans hgc) n
  let q : Option ℕ → B := fun i => i.elim (1 - c) E
  have hq (i : Option ℕ) : IsIdempotentElem (q i) := by
    cases i with
    | none => exact hci.one_sub
    | some n => exact shiftIdem_idem hxy n
  have horth (i j : Option ℕ) (hij : i ≠ j) : q i * q j = 0 := by
    cases i <;> cases j
    · exact (hij rfl).elim
    · change (1 - c) * E _ = 0
      rw [sub_mul, one_mul, hEc, sub_self]
    · change E _ * (1 - c) = 0
      rw [mul_sub, mul_one, ← (hcomm _).eq, hEc, sub_self]
    · apply shiftIdem_mul_shiftIdem hxy
      exact fun h => hij (congrArg some h)
  have hlift (i : Option ℕ) : ∃ e : R, IsIdempotentElem e ∧ π e = q i := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (q i)
    obtain ⟨e, he, heπ⟩ := h50.1 r (hr ▸ hq i)
    exact ⟨e, he, heπ.trans hr⟩
  choose e he heπ using hlift
  let K : Ideal B := ⨆ i, Ideal.span {q i}
  let L : Ideal R := ⨆ i, Ideal.span {e i}
  have hL : L.map π = K := by
    simp only [L, K, Ideal.map_iSup, Ideal.map_span, Set.image_singleton, heπ]
  obtain ⟨C, hKC, hess⟩ := exists_disjoint_sup_essential K
  obtain ⟨D, hDC, hDfix, hDess⟩ := FPFBiregularTop.exists_essential_image h50 C
  have hDCess : IsEssentialIn (D.map π) C :=
    ⟨hDC, fun I hIC hI hmeet => hI (hDess I hIC (disjoint_iff.mpr hmeet))⟩
  have hsumess : IsEssentialIn (D.map π ⊔ K) (C ⊔ K) := hDCess.sup_right hKC.symm
  have hsum : (L ⊔ D).map π = K ⊔ D.map π := by rw [Ideal.map_sup, hL]
  refine ⟨c, hci, hc0, hcomm, L ⊔ D, ?_, ?_, ?_⟩
  · rw [hsum, sup_comm]
    exact fun I hI => ((hsumess.trans ⟨le_top, fun J _ => by
      rw [sup_comm C K]; exact hess J⟩).2 I le_top hI)
  · apply fixers_sup h50.2 (fun z hz => ?_) hDfix (hL ▸ hKC.mono_right hDC)
    have hind : iSupIndep fun i => Submodule.span B {π (e i)} := by
      simpa only [heπ] using CuntzRegular.iSupIndep_span_of_orthogonal hq horth
    obtain ⟨f, hf, hfidem, hzf⟩ :=
      FPFCoherentDefect.exists_right_fixer_of_iSup e he h50.2 hind hz
    exact ⟨f, hf, hfidem, hzf⟩
  · intro v hv hvc
    by_contra h
    push Not at h
    obtain ⟨d, hd, hdc, hdspan⟩ := FPFBiregularTop.exists_central_idempotent_span h50 hfpf v
    have hdmem : d ∈ FPFBireg.Igen v := hdspan ▸ Submodule.mem_span_singleton_self d
    have hd0 : d ≠ 0 := by
      intro h0
      have hv' : v ∈ (Submodule.span B {d}) := hdspan ▸
        (show v ∈ FPFBireg.Igen v by simpa using mul_mem_Igen_left v (1 : B))
      exact hv (by simpa [h0] using hv')
    have hdc' : d * c = d := by
      have hle : FPFBireg.Igen v ≤ Ideal.span {c} := by
        apply Submodule.span_le.mpr
        rintro _ ⟨b, rfl⟩
        exact Ideal.mem_span_singleton'.mpr ⟨v * b, by
          rw [mul_assoc, ← (hcomm b).eq, ← mul_assoc, hvc]⟩
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hle hdmem)
      rw [← hb, mul_assoc, hci.eq]
    have hdA : d ∈ (L ⊔ D).map π := by
      exact (Submodule.span_le.mpr (Set.range_subset_iff.mpr h)) hdmem
    rw [hsum] at hdA
    obtain ⟨a, ha, t, ht, hat⟩ := Submodule.mem_sup.mp hdA
    obtain ⟨s, hs⟩ := Submodule.exists_finset_of_mem_iSup
      (fun i => (Ideal.span {q i} : Ideal B)) ha
    obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset (s.image fun i => i.getD 0)
    have hsN : some N ∉ s := by
      intro hm
      exact hN (Finset.mem_image.mpr ⟨some N, hm, rfl⟩)
    have hkill : a * E N = 0 :=
      CuntzRegular.mem_ker_toSpanSingleton.mp ((iSup₂_le fun i hi =>
        (Ideal.span_singleton_le_iff_mem _).mpr (CuntzRegular.mem_ker_toSpanSingleton.mpr
          (horth i (some N) (fun h => hsN (h ▸ hi))))) hs)
    have hEN : E N ∈ K := (le_iSup (fun i => (Ideal.span {q i} : Ideal B)) (some N))
      (Ideal.mem_span_singleton_self (E N))
    have hpK : E N * d ∈ K := (hdc (E N)).eq ▸ K.mul_mem_left d hEN
    have ht0 : E N * t = 0 := by
      apply (Submodule.disjoint_def.mp hKC) _ _ (C.smul_mem (E N) (hDC ht))
      rw [← hat, mul_add] at hpK
      change E N * t ∈ K
      simpa only [add_sub_cancel_left] using K.sub_mem hpK (K.mul_mem_left (E N) ha)
    have hp0 : E N * d = 0 := by
      calc
        E N * d = E N * a := by rw [← hat, mul_add, ht0, add_zero]
        _ = E N * a * E N := by
          have hP : E N * a = E N * d := by rw [← hat, mul_add, ht0, add_zero]
          rw [hP, (hdc (E N)).eq.symm, mul_assoc, (shiftIdem_idem hxy N).eq]
        _ = 0 := by rw [mul_assoc, hkill, mul_zero]
    have hdg : d * g = 0 := by
      change d * (1 - y * x) = 0
      rw [← pow_mul_shiftIdem_mul_pow hxy N]
      calc d * (x ^ N * E N * y ^ N) = x ^ N * (E N * d) * y ^ N := by
            rw [← mul_assoc, ← mul_assoc, (hdc (x ^ N)).eq, mul_assoc (x ^ N),
              mul_assoc (x ^ N), mul_assoc (x ^ N), (hdc (E N)).eq]
        _ = 0 := by rw [hp0, mul_zero, zero_mul]
    have hdc0 : d * c = 0 := by
      revert hc
      apply Submodule.span_induction
      · rintro z ⟨b, rfl⟩
        rw [← mul_assoc, hdg, zero_mul]
      · exact mul_zero _
      · intro z w _ _ hz hw
        rw [mul_add, hz, hw, add_zero]
      · intro b z _ hz
        rw [smul_eq_mul, ← mul_assoc, (hdc b).eq, mul_assoc, hz, mul_zero]
    exact hd0 (hdc'.symm.trans hdc0)

/-- With right FPF and left coherence, the regular top is directly finite. -/
theorem isDedekindFiniteMonoid_quotient (h50 : P_50 R) (hfpf : P_79.right R)
    (hcoh : P_87.left R) : IsDedekindFiniteMonoid B := by
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra hyx
  let φ := P50.opQuotJacobsonEquiv R
  have hφ (a : R) : φ (op (π a)) = Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ) (op a) :=
    TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv_symm_op_mk R a
  have hmul (a b : B) : φ (op (a * b)) = φ (op b) * φ (op a) := by
    rw [op_mul, map_mul]
  have hxy' : φ (op y) * φ (op x) = 1 := by rw [← hmul, hxy, op_one, map_one]
  have hyx' : φ (op x) * φ (op y) ≠ 1 := by
    rw [← hmul, ← map_one φ]
    exact fun h => hyx (op_injective (φ.injective h))
  obtain ⟨d, hd, hd0, hdcomm, A, hess, hfix, havoid⟩ :=
    exists_avoiding_image (P_50.symmetric h50) (Or.inl hfpf) hxy' hyx'
  let c := (φ.symm d).unop
  have hcφ : φ (op c) = d := φ.apply_symm_apply d
  have hc : IsIdempotentElem c := by
    change c * c = c
    apply op_injective
    apply φ.injective
    rw [hmul, hcφ, hd.eq]
  have hc0 : c ≠ 0 := by
    intro h
    exact hd0 (by rw [← hcφ, h, op_zero, map_zero])
  have hccomm (b : B) : Commute c b := by
    change c * b = b * c
    apply op_injective
    apply φ.injective
    rw [hmul, hmul, hcφ, (hdcomm _).eq]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (1 - c)
  obtain ⟨e, he, heπ⟩ := h50.1 r (hr ▸ hc.one_sub)
  refine FPFCoherentDefect.false_of_coherent_local_lifts h50.2 hfpf hcoh A hc hc0
    hccomm he (heπ.trans hr) ?_ ?_ ?_
  · intro a ha
    obtain ⟨f, hf, -, hfa⟩ := hfix (op a) ha
    exact ⟨f.unop, hf, congrArg unop hfa⟩
  · intro v hv
    have hv' : φ (op v) ≠ 0 := by
      rw [← map_zero φ]
      exact fun h => hv (op_injective (φ.injective h))
    obtain ⟨b, hb0, hb⟩ := exists_smul_mem_of_isEssentialIn
      ⟨le_top, fun I _ => hess I⟩ (show φ (op v) ∈ ⊤ from Submodule.mem_top) hv'
    obtain ⟨a, ha, haπ⟩ := (Ideal.mem_map_iff_of_surjective
      (Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ)) Ideal.Quotient.mk_surjective).mp hb
    refine ⟨(φ.symm b).unop, a.unop, ha, ?_, ?_⟩
    · apply op_injective
      apply φ.injective
      rw [hφ, op_unop, haπ, hmul, op_unop, φ.apply_symm_apply]
      rfl
    · intro h
      apply hb0
      change b * φ (op v) = 0
      have hz := congrArg (fun z : B => φ (op z)) h
      rwa [hmul, op_unop, φ.apply_symm_apply, op_zero, map_zero] at hz
  · intro v hv hcv
    have hv' : φ (op v) ≠ 0 := by
      rw [← map_zero φ]
      exact fun h => hv (op_injective (φ.injective h))
    have hcv' : φ (op v) * d = φ (op v) := by rw [← hcφ, ← hmul, hcv]
    obtain ⟨b, hb⟩ := havoid _ hv' hcv'
    refine ⟨(φ.symm b).unop, fun a ha haeq => hb ?_⟩
    have h := congrArg (fun z : B => φ (op z)) haeq
    rw [hφ, hmul, op_unop, φ.apply_symm_apply] at h
    exact h ▸ Ideal.mem_map_of_mem _ ha

/-- A semiregular right FPF ring with left coherence is directly finite. -/
theorem isDedekindFiniteMonoid (h50 : P_50 R) (hfpf : P_79.right R)
    (hcoh : P_87.left R) : IsDedekindFiniteMonoid R := by
  have := isDedekindFiniteMonoid_quotient h50 hfpf hcoh
  refine ⟨fun {x y} hxy => eq_one_of_isIdempotentElem_of_sub_one_mem_jacobson ?_ ?_⟩
  · change y * x * (y * x) = y * x
    rw [mul_assoc, ← mul_assoc x, hxy, one_mul]
  · have h : π x * π y = 1 := by rw [← map_mul, hxy, map_one]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, mul_eq_one_comm.mp h, sub_self]

/-- A semiregular right FPF ring with left coherence is stably finite. -/
theorem isStablyFiniteRing (h50 : P_50 R) (hfpf : P_79.right R)
    (hcoh : P_87.left R) : IsStablyFiniteRing R := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero => exact ⟨fun _ => Subsingleton.elim _ _⟩
  | succ n =>
    have hn : 0 < n + 1 := Nat.succ_pos n
    exact isDedekindFiniteMonoid (P_50.matrix h50 _ hn)
      (RingProperty.right_matrix_of_MP_2 MP_2_P_79 _ hn hfpf) (MP_2_P_87 _ hn hcoh)

/-- The left-FPF orientation of stable finiteness with opposite coherence. -/
theorem isStablyFiniteRing_of_left (h50 : P_50 R) (hfpf : P_79.left R)
    (hcoh : P_87.right R) : P_42 R :=
  (P_42.symmetric_iff (R := R)).mpr <|
    isStablyFiniteRing (P_50.symmetric h50) (RingProperty.right_op_of_left R hfpf) hcoh

end DartLean.FPFSemiregularCoherent
