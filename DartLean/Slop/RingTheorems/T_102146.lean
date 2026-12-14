module

public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingTheorems.T_120
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Order.OrderIsoNat
public import Mathlib.RingTheory.Finiteness.Basic

@[expose] public section

/-! # Left Kasch rings with ACC on left annihilators are stably finite

In a finite free left module, choose nested complements to a descending chain of
direct summands. The right annihilators of their images in the last coordinate stabilize.
After adding the first complement at the stationarity index, the chain is detected in
the free module with that coordinate deleted. Otherwise a simple quotient of the
obstruction embeds into the regular module by the Kasch hypothesis and contradicts
stationarity. Induction excludes a strictly descending chain, in particular the one
that would arise from a split surjection with nonzero kernel.

For the general connection between chains of direct summands and one-sided inverses,
see F. Kasch, *Modules and Rings* (1982), §6.6, Exercise 7. No published source for the
exact implication is known.
-/

namespace DartLean

open LinearMap
open T_120 (rann rann_anti)

universe u

variable {R : Type u} [Ring R]

private theorem rann_stabilizes (hacc : P_89.left R) (I : ℕ → Set R)
    (hI : Monotone I) : ∃ n, ∀ j, n ≤ j → rann (I n) = rann (I j) := by
  let Annihilators := {s : Set R // ∃ X : Set R, s = rann X}
  have hdcc := T_120.accLann_iff_dccRann.mp (T_120.accLann_iff.mp hacc)
  let : WellFoundedLT Annihilators := wellFounded_iff_isEmpty_descending_chain.mpr
    ⟨fun ⟨f, hf⟩ => by
      obtain ⟨n, hn⟩ := hdcc (fun n => (f n).val) (fun n => (f n).property)
        (fun n => (hf n).le)
      exact (hf n).not_ge hn⟩
  let a : ℕ → Annihilators := fun n => ⟨rann (I n), I n, rfl⟩
  have ha : Antitone a := fun _ _ h => rann_anti (hI h)
  obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition ha
  exact ⟨n, fun j hj => congrArg Subtype.val (hn j hj)⟩

private theorem isCompl_sup_inf {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    {A B U V : L} (hAB : A ≤ B) (hAU : IsCompl A U) (hBV : IsCompl B V) :
    IsCompl (A ⊔ V) (B ⊓ U) := by
  have h₁ : (A ⊔ V) ⊓ B = A := by rw [sup_inf_assoc_of_le V hAB, hBV.symm.inf_eq_bot, sup_bot_eq]
  have h₂ : A ⊔ (B ⊓ U) = B := by rw [inf_comm B U, ← sup_inf_assoc_of_le U hAB,
    hAU.sup_eq_top, top_inf_eq]
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rw [← inf_assoc, h₁, hAU.inf_eq_bot]
  · rw [sup_right_comm, h₂, hBV.sup_eq_top]

private theorem nested_complements {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    (U : ℕ → L) (hU : Antitone U) (hex : ∀ j, ∃ A, IsCompl A (U j)) :
    ∃ A : ℕ → L, Monotone A ∧ ∀ j, IsCompl (A j) (U j) := by
  choose B hB using hex
  let A : ℕ → L := Nat.rec (B 0) fun j a => a ⊔ (U j ⊓ B (j + 1))
  have hcomplement (j : ℕ) : IsCompl (A j) (U j) := by
    induction j with
    | zero => exact hB 0
    | succ j ih =>
      change IsCompl (A j ⊔ (U j ⊓ B (j + 1))) (U (j + 1))
      have hsplit : U (j + 1) ⊔ (U j ⊓ B (j + 1)) = U j := by
        rw [inf_comm (U j), ← sup_inf_assoc_of_le _ (hU (Nat.le_succ j)),
          (hB (j + 1)).symm.sup_eq_top, top_inf_eq]
      refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
      · have hinter : (A j ⊔ (U j ⊓ B (j + 1))) ⊓ U j = U j ⊓ B (j + 1) := by
          rw [sup_comm, sup_inf_assoc_of_le _ inf_le_left, ih.inf_eq_bot, sup_bot_eq]
        rw [← inf_eq_right.mpr (hU (Nat.le_succ j)), ← inf_assoc, hinter, inf_assoc,
          (hB (j + 1)).inf_eq_bot, inf_bot_eq]
      · rw [sup_assoc, sup_comm (U j ⊓ B (j + 1)), hsplit, ih.sup_eq_top]
  exact ⟨A, monotone_nat_of_le_succ (fun _ => le_sup_left), hcomplement⟩

private theorem isCompl_range_ker_of_section {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.comp g = LinearMap.id) : IsCompl (range g) (ker f) := by
  have hg := LinearMap.injective_of_comp_eq_id _ _ h
  have hgr : Function.Injective g.rangeRestrict := fun x y hxy =>
    hg (congrArg Subtype.val hxy)
  rw [← LinearMap.ker_comp_of_ker_eq_bot f (LinearMap.ker_eq_bot.mpr hgr)]
  apply LinearMap.isCompl_of_proj
  rintro ⟨_, y, rfl⟩
  apply Subtype.ext
  change g (f (g y)) = g y
  rw [show f (g y) = y from LinearMap.congr_fun h y]

private theorem deletion_sup_eq_top {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R (M × R)] (hKasch : P_81.left R)
    {A B K : Submodule R (M × R)} (hAK : A ≤ K) (hBK : B ⊔ K = ⊤)
    (hAnn : rann (A.map (LinearMap.snd R M R) : Set R) =
      rann (B.map (LinearMap.snd R M R) : Set R)) :
    range (LinearMap.inl R M R) ⊔ K = ⊤ := by
  let H := range (LinearMap.inl R M R)
  by_contra htop
  obtain ⟨C, hC, hHC⟩ := (eq_top_or_exists_le_coatom (H ⊔ K)).resolve_left htop
  have hS : IsSimpleModule R ((M × R) ⧸ C) := isSimpleModule_iff_isCoatom.mpr hC
  obtain ⟨J, -, ⟨e⟩⟩ := hKasch ((M × R) ⧸ C) hS
  let g : (M × R) →ₗ[R] R := J.subtype.comp (e.toLinearMap.comp C.mkQ)
  have hg : ker g = C := by
    change ker ((J.subtype.comp e.toLinearMap).comp C.mkQ) = C
    have he : Function.Injective (J.subtype.comp e.toLinearMap) :=
      J.injective_subtype.comp (f := e.toLinearMap) e.injective
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr he), Submodule.ker_mkQ]
  have killsC {x : M × R} (hx : x ∈ C) : g x = 0 :=
    (LinearMap.mem_ker.mp (hg.symm ▸ hx))
  have hH : H ≤ C := le_sup_left.trans hHC
  have hK : K ≤ C := le_sup_right.trans hHC
  have g_scalar (x : M × R) : g x = x.2 * g (0, 1) := by
    have hx : (x.1, 0) + x.2 • ((0, 1) : M × R) = x := by simp
    have hzero : g (x.1, 0) = 0 := killsC (hH ⟨x.1, rfl⟩)
    calc
      g x = g ((x.1, 0) + x.2 • (0, 1)) := congrArg g hx.symm
      _ = x.2 * g (0, 1) := by rw [map_add, map_smul, hzero, zero_add, smul_eq_mul]
  have hs : g (0, 1) ∈ rann (A.map (LinearMap.snd R M R) : Set R) := by
    rintro a ⟨x, hx, rfl⟩
    exact (g_scalar x).symm.trans (killsC (hK (hAK hx)))
  rw [hAnn] at hs
  have hBg : B ≤ ker g := fun x hx =>
    LinearMap.mem_ker.mpr ((g_scalar x).trans (hs _ ⟨x, hx, rfl⟩))
  exact hC.ne_top (top_unique (hBK ▸ sup_le (hg ▸ hBg) hK))

private def NoDescendingSummands (R : Type u) (M : Type u) [Ring R] [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ U : ℕ → Submodule R M, (∀ j, U (j + 1) < U j) → (∀ j, ∃ A, IsCompl A (U j)) → False

private theorem noDescendingSummands_succ {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R (M × R)] [Module.Projective R (M × R)]
    (hKasch : P_81.left R) (hacc : P_89.left R) (ih : NoDescendingSummands R M) :
    NoDescendingSummands R (M × R) := by
  classical
  intro U hU hsplit
  have hUanti : Antitone U := antitone_nat_of_succ_le (fun j => (hU j).le)
  obtain ⟨A, hAmono, hA⟩ := nested_complements U hUanti hsplit
  obtain ⟨N, hN⟩ := rann_stabilizes hacc (fun j => ↑((A j).map (LinearMap.snd R M R)))
    (fun _ _ h => Submodule.map_mono (hAmono h))
  -- Adding the fixed complement removes the part of the module preceding stage N.
  let K : ℕ → Submodule R (M × R) := fun j => A N ⊔ U (N + j)
  have hKsplit (j : ℕ) : IsCompl (K j) (A (N + j) ⊓ U N) :=
    isCompl_sup_inf (hAmono (Nat.le_add_right N j)) (hA N) (hA (N + j))
  have hKstrict (j : ℕ) : K (j + 1) < K j := by
    refine lt_of_le_not_ge (sup_le_sup_left (hU (N + j)).le _) ?_
    intro h
    have hinter (k : ℕ) : K k ⊓ U N = U (N + k) := by
      change (A N ⊔ U (N + k)) ⊓ U N = U (N + k)
      rw [sup_comm, sup_inf_assoc_of_le _ (hUanti (Nat.le_add_right N k)),
        (hA N).inf_eq_bot, sup_bot_eq]
    exact (hU (N + j)).not_ge (by
      simpa only [hinter, Nat.add_assoc] using inf_le_inf_right (U N) h)
  let i := LinearMap.inl R M R
  let q (j : ℕ) : M →ₗ[R] ((M × R) ⧸ K j) := (K j).mkQ.comp i
  have hq (j : ℕ) : Function.Surjective (q j) := by
    have htop : range i ⊔ K j = ⊤ :=
      deletion_sup_eq_top hKasch le_sup_left
        (top_unique (by rw [← (hA (N + j)).sup_eq_top]; exact
          sup_le_sup_left le_sup_right _))
        (hN (N + j) (Nat.le_add_right N j))
    intro y
    obtain ⟨x, rfl⟩ := (K j).mkQ_surjective y
    obtain ⟨_, ⟨z, rfl⟩, w, hw, rfl⟩ :=
      Submodule.mem_sup.mp (show x ∈ range i ⊔ K j from htop ▸ Submodule.mem_top)
    refine ⟨z, ?_⟩
    simp [q, (Submodule.Quotient.mk_eq_zero _).mpr hw]
  -- The restricted quotient map is onto a direct summand of a projective module.
  have hLsplit (j : ℕ) : ∃ C, IsCompl C (ker (q j)) := by
    let V := A (N + j) ⊓ U N
    let e := (K j).quotientEquivOfIsCompl V (hKsplit j)
    let : Module.Projective R V := Module.Projective.of_split V.subtype
      (V.projectionOnto (K j) (hKsplit j).symm) (V.projectionOnto_comp_subtype (hKsplit j).symm)
    let : Module.Projective R ((M × R) ⧸ K j) := Module.Projective.of_equiv' e.symm
    obtain ⟨g, hg⟩ := Module.projective_lifting_property (q j) LinearMap.id (hq j)
    exact ⟨range g, isCompl_range_ker_of_section hg⟩
  -- Surjectivity onto the smaller quotient makes each kernel inclusion strict.
  refine ih (fun j => ker (q j)) (fun j => ?_) hLsplit
  have hmem {j : ℕ} {x : M} : x ∈ ker (q j) ↔ i x ∈ K j := by
    simp [q, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
  refine lt_of_le_not_ge (fun x hx => hmem.mpr ((hKstrict j).le (hmem.mp hx))) ?_
  intro hle
  apply (hKstrict j).not_ge
  intro x hx
  obtain ⟨y, hy⟩ := hq (j + 1) ((K (j + 1)).mkQ x)
  have hdiff : i y - x ∈ K (j + 1) := (Submodule.Quotient.mk_eq_zero _).mp
    (by
      change (K (j + 1)).mkQ (i y - x) = 0
      rw [map_sub, ← hy]
      exact sub_self _)
  have hyK : i y ∈ K j := by
    simpa using (K j).add_mem ((hKstrict j).le hdiff) hx
  have hyK' := hmem.mp (hle (hmem.mpr hyK))
  simpa using (K (j + 1)).sub_mem hyK' hdiff

private theorem noDescendingSummands_pi (hKasch : P_81.left R) (hacc : P_89.left R) :
    ∀ n : ℕ, NoDescendingSummands R (Fin n → R) := by
  intro n
  induction n with
  | zero =>
    intro U hU _
    exact (hU 0).ne (Subsingleton.elim _ _)
  | succ n ih =>
    let e : (Fin (n + 1) → R) ≃ₗ[R] (Fin n → R) × R :=
      LinearEquiv.piCongrLeft R (fun _ : Option (Fin n) => R) (finSuccEquiv n) ≪≫ₗ
      LinearEquiv.piOptionEquivProd R (M := fun _ => R) ≪≫ₗ LinearEquiv.prodComm _ _ _
    let o := Submodule.orderIsoMapComap e
    let : Module.Finite R ((Fin n → R) × R) := Module.Finite.of_surjective e.toLinearMap e.surjective
    let : Module.Projective R ((Fin n → R) × R) := Module.Projective.of_equiv' e
    have hprod := noDescendingSummands_succ hKasch hacc ih
    intro U hU hsplit
    exact hprod (fun j => o (U j)) (fun j => o.strictMono (hU j))
      (fun j => by
        obtain ⟨A, hA⟩ := hsplit j
        exact ⟨o A, hA.map o⟩)

private theorem injective_of_surjective_of_noDescendingSummands
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Projective R M]
    (hDCC : NoDescendingSummands R M) (f : Module.End R M) (hf : Function.Surjective f) :
    Function.Injective f := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  by_contra hfinj
  have hfg : Function.LeftInverse f g := LinearMap.congr_fun hg
  have hng : ¬ Function.Surjective g := fun hgs =>
    hfinj (hfg.rightInverse_of_surjective hgs).injective
  have hp (j : ℕ) : (f ^ j).comp (g ^ j) = LinearMap.id := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change f ^ (j + 1) * g ^ (j + 1) = 1
      change f ^ j * g ^ j = 1 at ih
      rw [pow_succ f, pow_succ' g, mul_assoc, ← mul_assoc f g,
        (show f * g = 1 from hg), one_mul, ih]
  let U (j : ℕ) := range (g ^ j)
  refine hDCC U (fun j => ?_) (fun j => ⟨ker (f ^ j), (isCompl_range_ker_of_section (hp j)).symm⟩)
  have hgpow : Function.Injective (g ^ j) := LinearMap.injective_of_comp_eq_id _ _ (hp j)
  refine lt_of_le_not_ge ?_ ?_
  · change range (g ^ (j + 1)) ≤ range (g ^ j)
    rw [pow_succ, Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  · intro h
    apply hng
    intro z
    obtain ⟨w, hw⟩ := h (show (g ^ j) z ∈ U j from ⟨z, rfl⟩)
    refine ⟨w, hgpow ?_⟩
    change (g ^ (j + 1)) w = (g ^ j) z at hw
    rwa [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply] at hw

/-- Left Kasch and ACC on left annihilators imply stable finiteness. -/
@[dart_ring_theorem]
theorem T_102146 : P_81.left R ∧ P_89.left R → P_42 R := by
  rintro ⟨hKasch, hacc⟩
  exact isStablyFiniteRing_iff_injective_of_surjective.mpr fun n =>
    injective_of_surjective_of_noDescendingSummands (noDescendingSummands_pi hKasch hacc n)

/-- Right Kasch and ACC on right annihilators imply stable finiteness. -/
theorem T_102146_right : P_81.right R ∧ P_89.right R → P_42 R := fun h =>
  (SymmetricRingProperty.symmetric_iff' R P_42).mpr (T_102146 (R := Rᵐᵒᵖ) h)

end DartLean
