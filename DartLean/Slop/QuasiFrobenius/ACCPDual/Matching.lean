module

public import DartLean.Slop.QuasiFrobenius.ACCPDual.Idempotent
public import DartLean.Slop.QuasiFrobenius.ACCPDual.MinimalBimodule
public import Mathlib.Tactic.NoncommRing
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

/-! # Left ACCP and right duality: matching primitive ideals (part D of `T_102089`)

For a maximal left ideal `T`, the annihilator `Q = coreL T` of the simple left module `R/T` is
shown to be `annL x` for a good element `x`:

* D0 `coreR_eq_of_rIsoMax`: isomorphic simple right modules have the same annihilator;
* D1 `exists_le_coreL_of_finset`: `Q` is prime (finite-intersection form);
* D2 `mem_coreL_of_forall`: a Jacobson-radical-type intersection over `F ≤ Q` lies in `Q`;
* D3 `finite_primR_and_good`: the right primitive ideals form a finite set, each of which is
  `annL x` for a good `x`;
* D4 `exists_good_of_coreL`: a maximal right primitive ideal below `Q` equals `Q`.
-/

universe u

namespace DartLean

namespace ACCPDual

open MulOpposite

variable {R : Type u} [Ring R]

theorem op_mul_mem_of_op_mem {N : Ideal Rᵐᵒᵖ} {a : R} (h : op a ∈ N) (b : R) :
    op (a * b) ∈ N := by
  rw [op_mul]; exact N.mul_mem_left _ h

/-! ### D0 -/

theorem coreR_le_of_rIsoMax {N₁ N₂ : Ideal Rᵐᵒᵖ} (h₁ : N₁ ≠ ⊤) (h₂ : N₂.IsMaximal)
    (h : RIsoMax N₁ N₂) : coreR N₁ ≤ coreR N₂ := by
  obtain ⟨k, hk⟩ := h
  have hk1 : op k ∉ N₂ := by
    intro hm
    apply h₁
    rw [Ideal.eq_top_iff_one]
    simpa using (hk 1).2 (by simpa using hm)
  obtain ⟨y, i, hi, hyi⟩ := h₂.exists_inv hk1
  have e : k * y.unop + i.unop = 1 := by simpa using congrArg unop hyi
  intro p hp
  rw [mem_coreR] at hp ⊢
  intro t
  have : t * p = k * (y.unop * t * p) + i.unop * (t * p) := by
    calc t * p = (k * y.unop + i.unop) * t * p := by rw [e, one_mul]
      _ = _ := by noncomm_ring
  rw [this, op_add]
  exact N₂.add_mem ((hk _).1 (hp _)) (op_mul_mem_of_op_mem (by simpa using hi) _)

theorem coreR_le_of_rIsoMax' {N₁ N₂ : Ideal Rᵐᵒᵖ} (h : RIsoMax N₁ N₂) :
    coreR N₂ ≤ coreR N₁ := by
  obtain ⟨k, hk⟩ := h
  intro p hp
  rw [mem_coreR] at hp ⊢
  intro t
  rw [hk, ← mul_assoc]
  exact hp _

/-- **D0.** Isomorphic simple right modules `R/N₁ ≅ R/N₂` have the same annihilator. -/
theorem coreR_eq_of_rIsoMax {N₁ N₂ : Ideal Rᵐᵒᵖ} (h₁ : N₁ ≠ ⊤) (h₂ : N₂.IsMaximal)
    (h : RIsoMax N₁ N₂) : coreR N₁ = coreR N₂ :=
  le_antisymm (coreR_le_of_rIsoMax h₁ h₂ h) (coreR_le_of_rIsoMax' h)

/-! ### D1 -/

theorem coreL_aux {T : Ideal R} (hT : T.IsMaximal) {j : R} (hj : j ∉ coreL T) :
    ∃ r s : R, ∀ i : R, (∀ u : R, i * u * (r * j * s) ∈ T) → i ∈ coreL T := by
  rw [mem_coreL] at hj
  push Not at hj
  obtain ⟨s, hs⟩ := hj
  obtain ⟨r, t, ht, hrt⟩ := hT.exists_inv hs
  refine ⟨r, s, fun i hi => mem_coreL.2 fun u => ?_⟩
  have : i * u = i * u * (r * j * s) + i * u * t := by
    rw [← mul_add, mul_assoc r, hrt, mul_one]
  rw [this]
  exact T.add_mem (hi u) (T.mul_mem_left _ ht)

/-- **D1.** `coreL T` is prime: if a finite intersection of two-sided ideals lies in it, one of
them does. -/
theorem exists_le_coreL_of_finset {T : Ideal R} (hT : T.IsMaximal)
    (S : Finset (TwoSidedIdeal R)) (hS : ∀ w : R, (∀ P ∈ S, w ∈ P) → w ∈ coreL T) :
    ∃ P ∈ S, P ≤ coreL T := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exfalso
    apply hT.ne_top
    rw [Ideal.eq_top_iff_one]
    simpa using mem_coreL.1 (hS 1 (by simp)) 1
  | insert P S _ ih =>
    by_cases hP : P ≤ coreL T
    · exact ⟨P, Finset.mem_insert_self _ _, hP⟩
    obtain ⟨j, hjP, hjQ⟩ := not_le_iff_exists_mem_notMem.1 hP
    obtain ⟨r, s, hm⟩ := coreL_aux hT hjQ
    obtain ⟨P', hP', hle⟩ := ih fun w hw => hm w fun u => by
      have h1 : w * u * (r * j * s) ∈ coreL T := by
        refine hS _ fun P'' hP'' => ?_
        rcases Finset.mem_insert.1 hP'' with rfl | hP''
        · exact P''.mul_mem_left _ _
            (P''.mul_mem_right _ _ (P''.mul_mem_left _ _ hjP))
        · exact P''.mul_mem_right _ _ (P''.mul_mem_right _ _ (hw _ hP''))
      simpa using mem_coreL.1 h1 1
    exact ⟨P', Finset.mem_insert_of_mem hP', hle⟩

/-! ### D2 -/

theorem exists_inv_mod (F : TwoSidedIdeal R) {w : R}
    (hw : ∀ N : Ideal Rᵐᵒᵖ, N.IsMaximal → F ≤ coreR N → w ∈ coreR N) :
    ∃ u f : R, f ∈ F ∧ (1 - w) * u + f = 1 := by
  by_contra hne
  push Not at hne
  have hA : Ideal.span {op (1 - w)} ⊔ F.asIdealOpposite ≠ ⊤ := by
    intro htop
    have h1 : (1 : Rᵐᵒᵖ) ∈ Ideal.span {op (1 - w)} ⊔ F.asIdealOpposite :=
      htop ▸ Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    exact hne c.unop z.unop (TwoSidedIdeal.mem_asIdealOpposite.1 hz)
      (by simpa using congrArg unop hyz)
  obtain ⟨N, hN, hAN⟩ := Ideal.exists_le_maximal _ hA
  have hFN : F ≤ coreR N := fun f hf => mem_coreR.2 fun s =>
    hAN (Submodule.mem_sup_right
      (TwoSidedIdeal.mem_asIdealOpposite.2 (by simpa using F.mul_mem_left s f hf)))
  have h1 : op (1 - w) ∈ N := hAN (Submodule.mem_sup_left (Ideal.subset_span rfl))
  have h2 : op w ∈ N := by simpa using mem_coreR.1 (hw N hN hFN) 1
  apply hN.ne_top
  rw [Ideal.eq_top_iff_one]
  simpa using N.add_mem h1 h2

/-- **D2.** If `F ≤ coreL T` is two-sided, every element lying in all right primitive ideals
`coreR N` above `F` lies in `coreL T`. -/
theorem mem_coreL_of_forall {T : Ideal R} (hT : T.IsMaximal) {F : TwoSidedIdeal R}
    (hF : F ≤ coreL T) {w : R}
    (hw : ∀ N : Ideal Rᵐᵒᵖ, N.IsMaximal → F ≤ coreR N → w ∈ coreR N) : w ∈ coreL T := by
  have hFT : ∀ f ∈ F, f ∈ T := fun f hf => by simpa using mem_coreL.1 (hF hf) 1
  have key : ∀ w : R, (∀ N : Ideal Rᵐᵒᵖ, N.IsMaximal → F ≤ coreR N → w ∈ coreR N) →
      ∃ u f : R, f ∈ F ∧ u * (1 - w) = 1 + f := by
    intro w hw
    obtain ⟨u, f, hf, e⟩ := exists_inv_mod F hw
    have hw' : ∀ N : Ideal Rᵐᵒᵖ, N.IsMaximal → F ≤ coreR N → 1 - u ∈ coreR N := by
      intro N hN hFN
      have : 1 - u = f - w * u := by
        calc 1 - u = ((1 - w) * u + f) - u := by rw [e]
          _ = _ := by noncomm_ring
      rw [this]
      exact sub_mem (hFN hf) ((coreR N).mul_mem_right _ _ (hw N hN hFN))
    obtain ⟨u', f', hf', e'⟩ := exists_inv_mod F hw'
    have e'' : u * u' + f' = 1 := by simpa using e'
    have hdiff : (1 - w) - u' = (1 - w) * f' - f * u' := by
      calc (1 - w) - u' = (1 - w) * (u * u' + f') - ((1 - w) * u + f) * u' := by
            rw [e, e'', mul_one, one_mul]
        _ = _ := by noncomm_ring
    refine ⟨u, u * ((1 - w) - u') - f', sub_mem (F.mul_mem_left _ _ ?_) hf', ?_⟩
    · rw [hdiff]
      exact sub_mem (F.mul_mem_left _ _ hf') (F.mul_mem_right _ _ hf)
    · calc u * (1 - w) = u * (1 - w) + (1 - (u * u' + f')) := by
            rw [e'', sub_self, add_zero]
        _ = _ := by noncomm_ring
  by_contra hwQ
  rw [mem_coreL] at hwQ
  push Not at hwQ
  obtain ⟨y, hy⟩ := hwQ
  obtain ⟨r, t, ht, hrt⟩ := hT.exists_inv hy
  obtain ⟨u, f, hf, e⟩ := key (r * (w * y)) fun N hN hFN =>
    (coreR N).mul_mem_left _ _ ((coreR N).mul_mem_right _ _ (hw N hN hFN))
  rw [← eq_sub_of_add_eq' hrt] at e
  apply hT.ne_top
  rw [Ideal.eq_top_iff_one, eq_sub_of_add_eq e.symm]
  exact T.sub_mem (T.mul_mem_left _ ht) (hFT f hf)

/-! ### D3 -/

/-- The right primitive ideals `coreR N`, `N` a maximal right ideal. -/
def primR (R : Type u) [Ring R] : Set (TwoSidedIdeal R) :=
  {P | ∃ N : Ideal Rᵐᵒᵖ, N.IsMaximal ∧ coreR N = P}

/-- **D3.** Under left ACCP and right duality there are finitely many right primitive ideals,
and each is `annL x` for a good element `x`. -/
theorem finite_primR_and_good (hacc : P_88.left R) (hd : RightDual R) :
    (primR R).Finite ∧ ∀ P ∈ primR R, ∃ (N : Ideal Rᵐᵒᵖ) (x a : R), Good N x a ∧ annL x = P := by
  have h : ∀ P : primR R, ∃ (N : Ideal Rᵐᵒᵖ) (x a : R),
      N.IsMaximal ∧ coreR N = P ∧ Good N x a := by
    rintro ⟨P, N, hN, rfl⟩
    obtain ⟨x, a, hg⟩ := exists_good hacc hd hN
    exact ⟨N, x, a, hN, rfl, hg⟩
  choose N x a hN hNP hg using h
  have hinj : ∀ P Q : primR R, LIso (x P) (x Q) → P = Q := fun P Q hl =>
    Subtype.ext (by
      rw [← hNP P, ← hNP Q]
      exact coreR_eq_of_rIsoMax (hN P).ne_top (hN Q) (rIsoMax_of_lIso hd (hg P) (hg Q) hl))
  have : Finite (primR R) := finite_of_lmin hacc x (fun P => (hg P).lmin hacc) hinj
  refine ⟨Set.toFinite _, ?_⟩
  let φ : primR R → primR R := fun P => ⟨annL (x P), by
    obtain ⟨N', hN', h'⟩ := (hg P).exists_coreR_eq hacc
    exact ⟨N', hN', h'⟩⟩
  have hφ : Function.Injective φ := fun P Q h =>
    hinj P Q ((hg P).lIso_of_annL_eq hacc (congrArg Subtype.val h))
  intro P hP
  obtain ⟨Q, hQ⟩ := Finite.surjective_of_injective hφ ⟨P, hP⟩
  exact ⟨N Q, x Q, a Q, hg Q, congrArg Subtype.val hQ⟩

/-! ### D4 -/

/-- **Matching.** Under left ACCP and right duality, the annihilator of every simple left
module `R/T` is `annL x` for a good element `x`. -/
theorem exists_good_of_coreL (hacc : P_88.left R) (hd : RightDual R) {T : Ideal R}
    (hT : T.IsMaximal) : ∃ (N : Ideal Rᵐᵒᵖ) (x a : R), Good N x a ∧ coreL T = annL x := by
  obtain ⟨hfin, hgood⟩ := finite_primR_and_good hacc hd
  have hcover : ∀ F : TwoSidedIdeal R, F ≤ coreL T →
      ∃ P ∈ primR R, F ≤ P ∧ P ≤ coreL T := by
    intro F hF
    have hfin' : {P | P ∈ primR R ∧ F ≤ P}.Finite := hfin.subset fun P hP => hP.1
    obtain ⟨P, hP, hPQ⟩ := exists_le_coreL_of_finset hT hfin'.toFinset fun w hw =>
      mem_coreL_of_forall hT hF fun N hN hFN =>
        hw _ (by rw [Set.Finite.mem_toFinset]; exact ⟨⟨N, hN, rfl⟩, hFN⟩)
    rw [Set.Finite.mem_toFinset] at hP
    exact ⟨P, hP.1, hP.2, hPQ⟩
  have hne : {P | P ∈ primR R ∧ P ≤ coreL T}.Nonempty := by
    obtain ⟨P, hP, -, hPQ⟩ := hcover ⊥ bot_le
    exact ⟨P, hP, hPQ⟩
  have hfinQ : {P | P ∈ primR R ∧ P ≤ coreL T}.Finite := hfin.subset fun P hP => hP.1
  obtain ⟨P, ⟨hP, hPQ⟩, hmax⟩ := hfinQ.exists_maximal hne
  obtain ⟨N, x, a, hg, rfl⟩ := hgood P hP
  refine ⟨N, x, a, hg, ?_⟩
  by_contra hne'
  obtain ⟨g, hgP, hgI⟩ := hg.exists_gen hacc
  have hgQ : g ∈ coreL T := hgI _ hPQ fun h => hne' (le_antisymm h hPQ)
  obtain ⟨P', hP', hle, hP'Q⟩ := hcover (annL x ⊔ TwoSidedIdeal.span {g})
    (sup_le hPQ (TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 hgQ)))
  have h2 := hmax ⟨hP', hP'Q⟩ (le_trans le_sup_left hle)
  exact hgP (h2 (hle (TwoSidedIdeal.mem_sup_right (TwoSidedIdeal.subset_span rfl))))

end ACCPDual

end DartLean
