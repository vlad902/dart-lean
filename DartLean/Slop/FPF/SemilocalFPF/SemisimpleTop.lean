module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_79.Def

@[expose] public section

/-! # Finite annihilator tests over semilocal rings -/

namespace DartLean.SemilocalFPF

open MulOpposite

variable {R : Type*} [Ring R]

/-- A single finite set of right multipliers suffices to constrain the right
annihilator of any expanded nonzero left ideal to one simple block kernel. -/
private theorem exists_block_test (h : P_24 R) :
    ∃ (n : ℕ) (T : Finset R) (P : Fin n → Ideal R),
      (∀ j, P j ≠ ⊤) ∧
      ∀ I : Ideal R, I ≠ ⊥ →
        ∃ j, ∀ z : R, (∀ t ∈ T, ∀ x ∈ I, (x * t) * z = 0) → z ∈ P j := by
  classical
  let S := R ⧸ Ring.jacobson R
  let π : R →+* S := Ideal.Quotient.mk _
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let : IsArtinianRing S := h
  let : IsSemisimpleRing S :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  obtain ⟨n, D, d, hD, hd, ⟨φ⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing S
  let := hD
  let B (j : Fin n) := Matrix (Fin (d j)) (Fin (d j)) (D j)
  let ψ (j : Fin n) : R →+* B j := (Pi.evalRingHom B j).comp (φ.toRingHom.comp π)
  let πop : Rᵐᵒᵖ →+* Sᵐᵒᵖ := RingHom.op π
  have hπop : Function.Surjective πop := fun y => by
    obtain ⟨r, hr⟩ := hπ (unop y)
    exact ⟨op r, by change op (π r) = y; rw [hr, op_unop]⟩
  let lift (w : Σ j : Fin n, Fin (d j) × Fin (d j)) : R :=
    Function.surjInv hπ (φ.symm (Pi.single w.1 (Matrix.single w.2.1 w.2.2 1)))
  let T := Finset.univ.image lift
  refine ⟨n, T, fun j => RingHom.ker (ψ j), ?_, ?_⟩
  · intro j hj
    let : Nonempty (Fin (d j)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (hd j).out)
    have hm : (1 : R) ∈ RingHom.ker (ψ j) := by
      change RingHom.ker (ψ j) = ⊤ at hj
      rw [hj]
      exact Submodule.mem_top
    have hzero : ψ j 1 = 0 := RingHom.mem_ker.mp hm
    exact one_ne_zero (by simpa only [map_one] using hzero)
  intro I hI
  let A : Ideal Rᵐᵒᵖ := leftAnnihilator (op '' (I : Set R))
  let L := A.map πop
  have hL : L ≠ ⊤ := by
    intro heq
    obtain ⟨w, hwA, hw⟩ := (Ideal.mem_map_iff_of_surjective πop hπop).mp
      (show 1 ∈ L from heq ▸ Submodule.mem_top)
    have hw' : π (unop w) = 1 := congrArg unop hw
    have hJ : 1 - unop w ∈ Ring.jacobson R := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change π (1 - unop w) = 0
      rw [map_sub, map_one, hw', sub_self])
    obtain ⟨u, hu⟩ := (by simpa using TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hJ : IsUnit (unop w))
    apply hI
    rw [eq_bot_iff]
    intro x hx
    apply (Submodule.mem_bot R).mpr
    have hxw : x * unop w = 0 := op_mem_leftAnnihilator_op_image.mp
      (show op (unop w) ∈ A by simpa only [op_unop] using hwA) x hx
    rw [← hu] at hxw
    simpa [mul_assoc] using congrArg (· * ((u⁻¹ : Rˣ) : R)) hxw
  obtain ⟨e, he, hLe⟩ := IsSemisimpleRing.ideal_eq_span_idempotent L
  have he' : unop e * unop e = unop e := congrArg unop he.eq
  have hf : 1 - unop e ≠ 0 := by
    intro hz
    have h1 : (1 : Sᵐᵒᵖ) = e := by rw [← op_unop e, ← sub_eq_zero.mp hz, op_one]
    exact hL ((Ideal.eq_top_iff_one _).mpr (h1 ▸ (hLe ▸ Ideal.mem_span_singleton_self e : e ∈ L)))
  obtain ⟨j, hj⟩ : ∃ j, φ (1 - unop e) j ≠ 0 := by
    by_contra! hn
    exact hf (φ.injective (by rw [map_zero]; exact funext hn))
  refine ⟨j, fun z hz => RingHom.mem_ker.mpr ?_⟩
  have hkill : ∀ y : S, op y ∈ L → (1 - unop e) * y = 0 := by
    intro y hy
    rw [hLe, Ideal.mem_span_singleton'] at hy
    obtain ⟨a, ha⟩ := hy
    have hy' : unop e * unop a = y := congrArg unop ha
    rw [← hy', ← mul_assoc, sub_mul, one_mul, he', sub_self, zero_mul]
  have hmat : ∀ a b, φ (1 - unop e) j * Matrix.single a b 1 * ψ j z = 0 := by
    intro a b
    let w : Σ j : Fin n, Fin (d j) × Fin (d j) := ⟨j, a, b⟩
    have hwT : lift w ∈ T := Finset.mem_image_of_mem lift (Finset.mem_univ w)
    have hAz : op (lift w * z) ∈ A :=
      op_mem_leftAnnihilator_op_image.mpr fun x hx => by rw [← mul_assoc]; exact hz _ hwT x hx
    have hLz : op (π (lift w * z)) ∈ L := Ideal.mem_map_of_mem πop hAz
    have hv := congrFun (congrArg φ (hkill _ hLz)) j
    rw [map_zero] at hv
    change _ = (0 : B j) at hv
    change φ (1 - unop e) j * Matrix.single a b 1 * φ (π z) j = 0
    have hw : π (lift w) = φ.symm (Pi.single j (Matrix.single a b 1)) :=
      Function.surjInv_eq hπ _
    rw [map_mul, map_mul, map_mul, hw, RingEquiv.apply_symm_apply] at hv
    simpa only [Pi.mul_apply, Pi.single_eq_same, mul_assoc] using hv
  by_contra hzne
  obtain ⟨p, a, hpa⟩ : ∃ p a, φ (1 - unop e) j p a ≠ 0 := by
    by_contra! hn
    exact hj (Matrix.ext hn)
  obtain ⟨b, q, hbq⟩ : ∃ b q, ψ j z b q ≠ 0 := by
    by_contra! hn
    exact hzne (Matrix.ext hn)
  have hzentry := congrFun (congrFun (hmat a b) p) q
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single a
    (fun c _ hc => by simp [hc]) (by simp)] at hzentry
  exact (mul_ne_zero hpa hbq) (by simpa using hzentry)

/-- Disjoint left ideals containing the finite expansions of sufficiently many
nonzero ideals contradict left FPF. -/
theorem exists_expansion_test (hFPF : P_79.left R) (h : P_24 R) :
    ∃ (n : ℕ) (T : Finset R), ∀ (I Y : Fin n → Ideal R),
      (∀ i, I i ≠ ⊥) → (∀ i, ∀ t ∈ T, ∀ x ∈ I i, x * t ∈ Y i) →
      Pairwise (fun i k => Disjoint (Y i) (Y k)) → False := by
  classical
  obtain ⟨n, T, P, hPproper, htest⟩ := exists_block_test h
  refine ⟨n + 1, T, fun I Y hI hY hdis => ?_⟩
  choose j hj using fun i => htest (I i) (hI i)
  obtain ⟨i, k, hik, hjik⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simp)
  have hfaith (r : R) (hi : ∀ s, r * s ∈ Y i) (hk : ∀ s, r * s ∈ Y k) : r = 0 :=
    Submodule.disjoint_def.mp (hdis hik) r (by simpa using hi 1) (by simpa using hk 1)
  obtain ⟨m, a, b, c, d, hb, hd, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hFPF (Y i) (Y k) hfaith
  refine hPproper (j i) ((Ideal.eq_top_iff_one _).mpr ?_)
  rw [← hsum]
  apply (P (j i)).sum_mem
  intro l _
  refine (P (j i)).add_mem ((P (j i)).mul_mem_left _ ?_) ((P (j i)).mul_mem_left _ ?_)
  · exact hj i _ fun t ht x hx => hb l _ (hY i t ht x hx)
  · rw [hjik]
    exact hj k _ fun t ht x hx => hd l _ (hY k t ht x hx)

end DartLean.SemilocalFPF
