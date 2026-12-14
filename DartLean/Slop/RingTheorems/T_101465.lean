module

public import DartLean.Slop.Completion.LinearCompactSemiperfect
public import DartLean.Slop.RingTheorems.T_520
public import DartLean.Slop.RingTheorems.T_189
public import DartLean.Slop.Radicals.ArmendarizPrimeRadical

@[expose] public section

namespace DartLean

/-! # Nil one-sided ideals of linearly compact rings

Finite annihilator cuts in the singular ideal permit the nested-coset argument
below. On a nonsingular left ideal finite uniform dimension bounds the length
of the chain of kernels of powers of a nilpotent right multiplication.

Both arguments use the bounded-index lemma of Klein, as stated in Rowen,
*Ring Theory* I, Proposition 2.6.26(i). In the related result of Xue and
Herstein (*A nil-implies-nilpotent result in linearly compact rings*, 1994),
the assumptions include a finitely generated ambient ideal and an Artinian
quotient. The proof below gives the semiprime case directly.
-/

namespace LinearCompactNil

variable {R : Type*} [Ring R]

private theorem essential_ann_finset (F : Finset R)
    (hF : ∀ f ∈ F, f ∈ singularIdeal R) :
    IsEssential (leftAnnihilator (↑F : Set R)) := by
  classical
  induction F using Finset.induction with
  | empty =>
    convert isEssential_top (R := R) (M := R) using 1
    ext x
    simp
  | insert f F hf ih =>
    have h₁ := mem_singularIdeal.mp (hF f (Finset.mem_insert_self _ _))
    have h₂ := ih fun x hx => hF x (Finset.mem_insert_of_mem hx)
    refine IsEssential.mono ?_ (essential_inf h₁ h₂)
    intro x hx y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact mem_leftAnnihilator_singleton.mp hx.1
    · exact hx.2 y hy

private theorem pow_congr_cut (x z : R) (hz : z ∈ singularIdeal R) (n : ℕ) :
    ∃ F : Finset R, (∀ f ∈ F, f ∈ singularIdeal R) ∧
      ∀ y : R, y - x ∈ leftAnnihilator (↑F : Set R) →
        (y ^ n - x ^ n) * z = 0 := by
  classical
  induction n generalizing z with
  | zero => exact ⟨∅, by simp, fun _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨F, hF, h⟩ := ih (x * z) ((singularIdeal R).mul_mem_left x z hz)
    refine ⟨insert z F, ?_, ?_⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hz
      · exact hF f hf
    · intro y hy
      have h₁ : (y - x) * z = 0 := hy z (Finset.mem_insert_self _ _)
      have h₂ := h y fun f hf => hy f (Finset.mem_insert_of_mem hf)
      rw [pow_succ, pow_succ]
      calc (y ^ n * y - x ^ n * x) * z =
          y ^ n * ((y - x) * z) + (y ^ n - x ^ n) * (x * z) := by
            simp only [sub_mul, mul_sub, mul_assoc]
            abel
        _ = 0 := by rw [h₁, h₂, mul_zero, add_zero]

private theorem singular_inter_eq_bot (hLC : IsLinearlyCompact R R) (hR : P_11 R)
    (I : Ideal R) (hI : ∀ x ∈ I, IsNilpotent x) :
    I ⊓ singularSubmodule R R = ⊥ := by
  classical
  let U : Ideal R := I ⊓ singularSubmodule R R
  suffices U = ⊥ by exact this
  by_contra hU
  let D := {F : Finset R // ∀ f ∈ F, f ∈ singularIdeal R}
  let cut (F : D) : Ideal R := U ⊓ leftAnnihilator (↑F.val : Set R)
  have cut_ne (F : D) : cut F ≠ ⊥ := by
    simpa [cut, inf_comm] using essential_ann_finset F.val F.property U hU
  let C := U × D
  let within (c : C) (x : R) : Prop := x - c.1.val ∈ cut c.2
  -- An entire coset of elements killed by one power would bound the index
  -- on its nonzero refinement by the annihilator of the center.
  have exists_outside (c : C) (n : ℕ) : ∃ x, within c x ∧ x ^ (n + 1) ≠ 0 := by
    by_contra! h
    let W : Ideal R := cut c.2 ⊓ leftAnnihilator {c.1.val}
    have hcz : c.1.val ∈ singularIdeal R :=
      mem_singularIdeal.mpr (mem_singularSubmodule_self.mp c.1.property.2)
    have hW : W ≠ ⊥ := by
      simpa [W, inf_comm] using mem_singularIdeal.mp hcz _ (cut_ne c.2)
    have heq (w : R) (hw : w ∈ W) : w ^ (n + 1 + 1) = 0 := by
      have hwc : w * c.1.val = 0 := mem_leftAnnihilator_singleton.mp hw.2
      have hp : (c.1.val + w) ^ (n + 1) = 0 := h _ (by simpa [within] using hw.1)
      have hid (k : ℕ) : w * (c.1.val + w) ^ k = w ^ (k + 1) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ← mul_assoc, ih, mul_add, pow_succ w (k + 1)]
          have hz : w ^ (k + 1) * c.1.val = 0 := by
            rw [pow_succ, mul_assoc, hwc, mul_zero]
          rw [hz, zero_add]
      rw [← hid, hp, mul_zero]
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact hw0 (P_11.eq_zero_of_forall_pow_eq_zero hR W (n + 1) heq w hw)
  have separate (x : R) (hx : x ∈ U) (n : ℕ) (hn : x ^ (n + 1) ≠ 0) :
      ∃ F : D, ∀ y, y - x ∈ cut F → y ^ (n + 1) ≠ 0 := by
    have hxz : x ^ (n + 1) ∈ singularIdeal R := by
      rw [pow_succ]
      exact (singularIdeal R).mul_mem_left (x ^ n) x
        (mem_singularIdeal.mpr (mem_singularSubmodule_self.mp hx.2))
    obtain ⟨z, hz⟩ : ∃ z ∈ singularIdeal R, x ^ (n + 1) * z ≠ 0 := by
      by_contra! h
      apply hn
      exact hR _ fun r =>
        by simpa only [mul_assoc] using h _ ((singularIdeal R).mul_mem_left r _ hxz)
    obtain ⟨F, hF, h⟩ := pow_congr_cut x z hz.1 (n + 1)
    refine ⟨⟨F, hF⟩, fun y hy hz' => hz.2 ?_⟩
    have hh := h y hy.2
    simpa [hz'] using hh
  have step (n : ℕ) (c : C) :
      ∃ d : C, within c d.1.val ∧ cut d.2 ≤ cut c.2 ∧
        ∀ y, within d y → y ^ (n + 1) ≠ 0 := by
    obtain ⟨x, hx, hxn⟩ := exists_outside c n
    have hxU := U.add_mem hx.1 c.1.property
    have hxU' : x ∈ U := by simpa using hxU
    obtain ⟨F, hF⟩ := separate x hxU' n hxn
    let G : D := ⟨c.2.val ∪ F.val, fun f hf => by
      rcases Finset.mem_union.mp hf with hf | hf
      · exact c.2.property f hf
      · exact F.property f hf⟩
    have hle₁ : cut G ≤ cut c.2 :=
      inf_le_inf_left U (leftAnnihilator_antitone (by simp [G]))
    have hle₂ : cut G ≤ cut F :=
      inf_le_inf_left U (leftAnnihilator_antitone (by simp [G]))
    exact ⟨⟨⟨x, hxU'⟩, G⟩, hx, hle₁, fun y hy => hF y (hle₂ hy)⟩
  choose next hnext using step
  let c : ℕ → C := fun n => Nat.rec ⟨0, ⟨∅, by simp⟩⟩ next n
  have hc (n : ℕ) := hnext n (c n)
  have hnested (i j : ℕ) (hij : i ≤ j) :
      within (c i) (c j).1.val ∧ cut (c j).2 ≤ cut (c i).2 := by
    induction j, hij using Nat.le_induction with
    | base => exact ⟨by simp [within], le_rfl⟩
    | succ j _ ih =>
      refine ⟨?_, (hc j).2.1.trans ih.2⟩
      have h := (cut (c i).2).add_mem (ih.2 (hc j).1) ih.1
      simpa [within, sub_add_sub_cancel] using h
  obtain ⟨x, hx⟩ := hLC.of_directed (fun n => cut (c n).2) (fun n => (c n).1.val)
    (fun i j => ⟨max i j, hnested i _ (le_max_left ..), hnested j _ (le_max_right ..)⟩)
  have hxI : x ∈ I := by
    simpa using I.add_mem (hx 0).1.1 (c 0).1.property.1
  obtain ⟨n, hn⟩ := hI x hxI
  exact (hc n).2.2 x (hx (n + 1)) (by rw [pow_succ, hn, zero_mul])

private theorem pow_eq_zero_of_nonsingular_nil (I : Ideal R)
    (hnonsing : I ⊓ singularSubmodule R R = ⊥) (d : ℕ) (hd : udim R R = d)
    {a : R} (ha : a ∈ I) (hnil : IsNilpotent a) :
    a ^ (d + 1) = 0 := by
  let K (n : ℕ) : Ideal R := I ⊓ leftAnnihilator {a ^ n}
  have memK {n : ℕ} {x : R} : x ∈ K n ↔ x ∈ I ∧ x * a ^ n = 0 :=
    and_congr_right (fun _ => mem_leftAnnihilator_singleton)
  have hstep (n : ℕ) : K n ≤ K (n + 1) := by
    intro x hx
    obtain ⟨hxI, hx⟩ := memK.mp hx
    exact memK.mpr ⟨hxI, by rw [pow_succ, ← mul_assoc, hx, zero_mul]⟩
  -- An element in a proper essential extension of the kernel would have
  -- nonzero singular image in the ideal.
  have closed (n : ℕ) (h : IsEssentialIn (K n) (K (n + 1))) :
      K (n + 1) ≤ K n := by
    intro x hx
    have hxI := (memK.mp hx).1
    have he := isEssential_comap_of_isEssentialIn (LinearMap.mulRight R x) h
      (fun r => (K (n + 1)).mul_mem_left r hx)
    have he' : IsEssential (leftAnnihilator {x * a ^ n}) := by
      refine IsEssential.mono ?_ he
      intro r hr
      rw [mem_leftAnnihilator_singleton, ← mul_assoc]
      exact (memK.mp (Submodule.mem_comap.mp hr)).2
    have hmem : x * a ^ n ∈ I := by
      cases n with
      | zero => simpa using hxI
      | succ n =>
        rw [pow_succ, ← mul_assoc]
        exact I.mul_mem_left _ ha
    have hh : x * a ^ n ∈ I ⊓ singularSubmodule R R :=
      ⟨hmem, mem_singularSubmodule_self.mpr he'⟩
    rw [hnonsing, Submodule.mem_bot] at hh
    exact memK.mpr ⟨hxI, hh⟩
  have stabilize {n : ℕ} (heq : K (n + 1) ≤ K n) (k : ℕ) :
      K (n + k) ≤ K n := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      have hxI := (memK.mp hx).1
      have hxa : x * a ∈ K (n + k) := memK.mpr ⟨I.mul_mem_left _ ha, by
        rw [mul_assoc, ← pow_succ']
        exact (memK.mp hx).2⟩
      apply heq
      exact memK.mpr ⟨hxI, by
        rw [pow_succ', ← mul_assoc]
        exact (memK.mp (ih hxa)).2⟩
  by_contra hpow
  have hnle (n : ℕ) (hn : n ≤ d) : ¬ K (n + 1) ≤ K n := by
    intro heq
    obtain ⟨k, hk⟩ := hnil
    have hm : a ∈ K (n + k) := memK.mpr ⟨ha, by
      rw [← pow_succ']
      exact pow_eq_zero_of_le (by omega) hk⟩
    have hz := (memK.mp (stabilize heq k hm)).2
    rw [← pow_succ'] at hz
    exact hpow (pow_eq_zero_of_le (by omega) hz)
  have hchain (m : ℕ) (hm : m ≤ d + 1) : HasIndepChain m (K m) := by
    induction m with
    | zero => trivial
    | succ m ih =>
      have hne : ¬ IsEssentialIn (K m) (K (m + 1)) :=
        fun h => hnle m (by omega) (closed m h)
      obtain ⟨V, hV, hV0, hdis⟩ :
          ∃ V : Ideal R, V ≤ K (m + 1) ∧ V ≠ ⊥ ∧ Disjoint (K m) V := by
        have ht : ¬ ∀ V : Ideal R, V ≤ K (m + 1) → V ≠ ⊥ → K m ⊓ V ≠ ⊥ :=
          fun h => hne ⟨hstep m, h⟩
        push Not at ht
        obtain ⟨V, hV, hV0, hdis⟩ := ht
        exact ⟨V, hV, hV0, disjoint_iff.mpr hdis⟩
      exact ⟨V, K m, hV0, hV, hstep m, hdis.symm, ih (by omega)⟩
  have hbound := hasIndepChain_le_udim ((hchain (d + 1) le_rfl).mono le_top)
  rw [hd, Nat.cast_le] at hbound
  omega

/-- Every nil left ideal of a semiprime left linearly compact ring vanishes. -/
theorem eq_bot_of_nil_leftIdeal (hLC : IsLinearlyCompact R R) (hR : P_11 R)
    (I : Ideal R) (hI : ∀ x ∈ I, IsNilpotent x) : I = ⊥ := by
  have hZ := singular_inter_eq_bot hLC hR I hI
  obtain ⟨d, _, hd, _, _⟩ := exists_isUniformSum_udim (T_520 hLC)
  have hbound : ∀ a ∈ I, a ^ (d + 1) = 0 :=
    fun a ha => pow_eq_zero_of_nonsingular_nil I hZ d hd ha (hI a ha)
  exact eq_bot_iff.mpr fun a ha =>
    (Submodule.mem_bot R).mpr (P_11.eq_zero_of_forall_pow_eq_zero hR I d hbound a ha)

/-- A semiprime left linearly compact ring with nil Jacobson radical is semisimple. -/
theorem isSemisimpleRing_of_nil_jacobson (hR : P_11 R) (hLC : IsLinearlyCompact R R)
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) : IsSemisimpleRing R := by
  have hJ := eq_bot_of_nil_leftIdeal hLC hR (Ring.jacobson R) hnil
  exact T_189.mpr ⟨p24_of_isLinearlyCompact hLC, hJ⟩

end LinearCompactNil

universe u

variable {R : Type u} [Ring R]

/-- A left linearly compact NI ring is 2-primal: the ideal of nilpotents has zero image
in the semiprime quotient by the prime radical. -/
theorem T_101465_left : P_170.left R ∧ P_33 R → P_34 R := by
  rintro ⟨hLC, hNI⟩
  let N : Ideal R :=
    { carrier := {a | IsNilpotent a}
      zero_mem' := ⟨1, by simp⟩
      add_mem' := hNI.1 _ _
      smul_mem' := fun r a ha => hNI.2.1 a r ha }
  let Q := R ⧸ (primeRadical R).asIdeal
  let π : R →+* Q := Ideal.Quotient.mk (primeRadical R).asIdeal
  have hQLC : IsLinearlyCompact Q Q := IsLinearlyCompact.quotient hLC _
  have hnil : ∀ a ∈ N.map π, IsNilpotent a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp ha
    exact (show IsNilpotent b from hb).map π
  have hzero := LinearCompactNil.eq_bot_of_nil_leftIdeal hQLC MarkovMaxPICore.P_11_quotient_primeRadical
    (N.map π) hnil
  refine ArmendarizPrimeRadical.P_34_of_isNilpotent_mem fun a ha => ?_
  have hπ : π a ∈ N.map π := Ideal.mem_map_of_mem π (show a ∈ N from ha)
  rw [hzero, Submodule.mem_bot] at hπ
  exact Ideal.Quotient.eq_zero_iff_mem.mp hπ

/-- An NI ring that is right linearly compact is 2-primal. -/
@[dart_ring_theorem]
theorem T_101465 : P_170.right R ∧ P_33 R → P_34 R :=
  fun ⟨hLC, hNI⟩ => (P_34.symmetric_iff' R).mpr (T_101465_left (R := Rᵐᵒᵖ) ⟨hLC, P_33.symmetric hNI⟩)

end DartLean
