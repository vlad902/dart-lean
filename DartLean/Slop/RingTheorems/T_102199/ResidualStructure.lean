module

public import DartLean.Slop.Completion.LinearCompactCyclic
public import DartLean.Slop.Modules.SemisimpleSections
public import DartLean.Slop.RingTheorems.T_100907
public import DartLean.Slop.RingTheorems.T_102199.CommutatorIdeals

@[expose] public section

/-! # Closure, hollow summands, and compactness of the residual -/

/-! ## Closed cosets in the idempotent residual

The closed ideals in a residual quotient are inherited from annihilators in the ambient
self-injective ring. The compactness and closure properties are stated explicitly so the
arguments over the quotient do not require its regular module to be injective.
-/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

/-- Closure and compactness of the annihilator cosets inherited by the residual ring. -/
structure ResidualClosure (R : Type u) [Ring R] where
  closed : Ideal R → Prop
  closed_span (x : R) : closed (Ideal.span {x})
  closed_sup {I J : Ideal R} : closed I → closed J → closed (I ⊔ J)
  closed_iInf {ι : Type u} (I : ι → Ideal R) : (∀ i, closed (I i)) → closed (⨅ i, I i)
  closed_colon {I : Ideal R} (x : R) : closed I → closed (I.colon {x})
  solve {ι : Type u} (I : ι → Ideal R) (a : ι → R) :
    (∀ i, closed (I i)) →
    (∀ F : Finset ι, ∃ x : R, ∀ i ∈ F, x - a i ∈ I i) →
    ∃ x : R, ∀ i, x - a i ∈ I i

namespace ResidualClosure

variable (C : ResidualClosure R)

theorem closed_bot : C.closed ⊥ := by simpa using C.closed_span 0

theorem closed_finset_sup {ι : Type*} (s : Finset ι) (I : ι → Ideal R)
    (hI : ∀ i ∈ s, C.closed (I i)) : C.closed (s.sup I) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using C.closed_bot
  | insert i s hi ih =>
    rw [Finset.sup_insert]
    exact C.closed_sup (hI _ (Finset.mem_insert_self _ _))
      (ih fun j hj => hI j (Finset.mem_insert_of_mem hj))

theorem closed_iSup_finite {ι : Type*} [Finite ι] (I : ι → Ideal R)
    (hI : ∀ i, C.closed (I i)) : C.closed (⨆ i, I i) := by
  let _ := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  exact C.closed_finset_sup _ _ fun i _ => hI i

/-- Smallest closed ideal containing a given ideal. -/
def cl (I : Ideal R) : Ideal R := ⨅ J : {J : Ideal R // I ≤ J ∧ C.closed J}, J.val

theorem le_cl (I : Ideal R) : I ≤ C.cl I := le_iInf fun J => J.property.1

theorem cl_le {I J : Ideal R} (hIJ : I ≤ J) (hJ : C.closed J) : C.cl I ≤ J := by
  unfold cl
  exact iInf_le (fun K : {K : Ideal R // I ≤ K ∧ C.closed K} => K.val) ⟨J, hIJ, hJ⟩

theorem closed_cl (I : Ideal R) : C.closed (C.cl I) :=
  C.closed_iInf _ fun J => J.property.2

private theorem finite_refinement (S : Set (Ideal R)) (hNe : S.Nonempty)
    (hDir : DirectedOn (· ≥ ·) S) (F : Finset (Ideal R)) (hF : ∀ J ∈ F, J ∈ S) :
    ∃ J ∈ S, ∀ K ∈ F, J ≤ K := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨J, hJ⟩ := hNe
    exact ⟨J, hJ, by simp⟩
  | insert K F hKF ih =>
    obtain ⟨J, hJ, hJF⟩ := ih fun L hL => hF L (Finset.mem_insert_of_mem hL)
    obtain ⟨L, hL, hKL, hJL⟩ := hDir K (hF K (Finset.mem_insert_self _ _)) J hJ
    exact ⟨L, hL, fun M hM => (Finset.mem_insert.mp hM).elim (fun h => h ▸ hKL)
      (fun h => hJL.trans (hJF _ h))⟩

private theorem iSup_fin_succ {n : ℕ} (I : Fin (n + 1) → Ideal R) :
    (⨆ i, I i) = I 0 ⊔ ⨆ j : Fin n, I j.succ := by
  refine le_antisymm (iSup_le ?_) ?_
  · intro j
    refine Fin.cases le_sup_left (fun k => ?_) j
    exact (le_iSup (fun k : Fin n => I k.succ) k).trans le_sup_right
  · exact sup_le (le_iSup I 0) (iSup_le fun j => le_iSup I j.succ)

/-- A finite sum commutes with taking one directed intersection of closed ideals in each
coordinate. Compatibility of the first component suffices to continue by induction. -/
theorem mem_iSup_iInf_of_finite_directed (n : ℕ) (S : Fin n → Set (Ideal R))
    (hNe : ∀ i, (S i).Nonempty) (hDir : ∀ i, DirectedOn (· ≥ ·) (S i))
    (hClosed : ∀ i J, J ∈ S i → C.closed J) (x : R)
    (hx : ∀ J : Fin n → Ideal R, (∀ i, J i ∈ S i) → x ∈ ⨆ i, J i) :
    x ∈ ⨆ i, ⨅ J : {J // J ∈ S i}, J.val := by
  classical
  induction n generalizing x with
  | zero =>
    simpa using hx Fin.elim0 (fun i => Fin.elim0 i)
  | succ n ih =>
    let α := {J // J ∈ S 0}
    let β := {J : Fin n → Ideal R // ∀ i, J i ∈ S i.succ}
    let A : α ⊕ β → Ideal R := Sum.elim Subtype.val fun J => ⨆ i, J.val i
    let a : α ⊕ β → R := Sum.elim (fun _ => 0) fun _ => x
    have hA (i : α ⊕ β) : C.closed (A i) := by
      cases i with
      | inl J => exact hClosed _ _ J.property
      | inr J => exact C.closed_iSup_finite _ fun i => hClosed _ _ (J.property i)
    obtain ⟨y, hy⟩ := C.solve A a hA (by
      intro F
      choose backup hbackup using hNe
      let head : α ⊕ β → Ideal R := Sum.elim Subtype.val (fun _ => backup 0)
      let F₀ := F.image head
      have hF₀ : ∀ K ∈ F₀, K ∈ S 0 := by
        intro K hK
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hK
        cases i with
        | inr J => exact hbackup 0
        | inl J => exact J.property
      obtain ⟨B, hB, hB₀⟩ := finite_refinement _ ⟨backup 0, hbackup 0⟩ (hDir 0) F₀ hF₀
      let tail (i : Fin n) : α ⊕ β → Ideal R := Sum.elim (fun _ => backup i.succ) fun J => J.val i
      let Tail (i : Fin n) := F.image (tail i)
      have hTail (i : Fin n) : ∀ K ∈ Tail i, K ∈ S i.succ := by
        intro K hK
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hK
        cases j with
        | inl J => exact hbackup i.succ
        | inr J => exact J.property i
      choose J hJ hJTail using fun i =>
        finite_refinement _ ⟨backup i.succ, hbackup i.succ⟩ (hDir i.succ) _ (hTail i)
      have hh := hx (Fin.cons B J) (Fin.cases hB hJ)
      rw [iSup_fin_succ] at hh
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hh
      refine ⟨y, fun i hi => ?_⟩
      cases i with
      | inl K =>
        simpa [A, a] using hB₀ K.val (Finset.mem_image_of_mem head hi) hy
      | inr K =>
        have hzK : z ∈ ⨆ j, K.val j := by
          have hle : (⨆ j, J j) ≤ ⨆ j, K.val j := iSup_le fun j =>
            (hJTail j (K.val j) (Finset.mem_image_of_mem (tail j) hi)).trans (le_iSup K.val j)
          exact hle hz
        change y - (y + z) ∈ ⨆ j, K.val j
        rw [show y - (y + z) = -z by abel]
        exact neg_mem hzK)
    have hy₀ : y ∈ ⨅ J : α, J.val := Submodule.mem_iInf _ |>.mpr fun J => by
      simpa [A, a] using hy (Sum.inl J)
    have hy' := ih (fun i => S i.succ) (fun i => hNe i.succ) (fun i => hDir i.succ)
      (fun i => hClosed i.succ) (x - y) (fun J hJ => by
        have hmem : y - x ∈ ⨆ i, J i := hy (Sum.inr ⟨J, hJ⟩)
        simpa only [neg_sub] using neg_mem hmem)
    rw [iSup_fin_succ]
    exact Submodule.mem_sup.mpr ⟨y, hy₀, x - y, hy', by abel⟩

end ResidualClosure

end DartLean.T102199

/-! ## Hollow summands of the idempotent residual

Finitely many maximal families missing the idempotent ideal yield a finite, irredundant
sum of hollow idempotent ideals. All compactness arguments use closed cosets inherited
from the ambient ring.
-/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

/-- An irredundant hollow decomposition of an ideal into idempotent ideals. -/
structure HollowDecomposition (D : Ideal R) where
  ι : Type u
  finite : Finite ι
  ideal : ι → Ideal R
  sup_eq : (⨆ i, ideal i) = D
  idem : ∀ i, ideal i * ideal i = ideal i
  hollow : ∀ i A B, A ⊔ B = ideal i → A = ideal i ∨ B = ideal i
  irredundant : ∀ i, ¬ ideal i ≤ ⨆ j : {j // j ≠ i}, ideal j.val

private theorem cover_of_outside {D : Ideal R} (M : AvoidingIdealFamily ⊥ D) (A : Ideal R)
    (hA : A ∉ M.val) : ∃ B ∈ M.val, D ≤ A ⊔ B := by
  have hd : D ∈ M.val ⊔ Order.Ideal.principal A := by
    by_contra ht
    exact (not_le_of_gt (Order.Ideal.lt_sup_principal_of_notMem hA))
      (M.property.2.2 ht le_sup_left)
  obtain ⟨B, hB, A', hA', h⟩ := Order.Ideal.mem_sup.mp hd
  refine ⟨B, hB, ?_⟩
  rw [sup_comm]
  exact h.trans (sup_le_sup le_rfl (Order.Ideal.mem_principal.mp hA'))

private theorem outside_mul (hduo : P_84.left R) {D : Ideal R} (hD : D * D = D)
    (M : AvoidingIdealFamily ⊥ D) {A B : Ideal R} (ha : A ∉ M.val) (hb : B ∉ M.val) :
    A * B ∉ M.val := by
  obtain ⟨X, hX, hAX⟩ := cover_of_outside M A ha
  obtain ⟨Y, hY, hBY⟩ := cover_of_outside M B hb
  intro hAB
  apply M.property.2.1
  refine M.val.lower ?_ (M.val.sup_mem hAB (M.val.sup_mem hX hY))
  rw [← hD]
  refine (Ideal.mul_mono hAX hBY).trans ?_
  let _ : X.IsTwoSided := hduo X
  rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans (le_sup_right.trans le_sup_right)))
    (sup_le (Ideal.mul_le_left.trans (le_sup_left.trans le_sup_right))
      (Ideal.mul_le_right.trans (le_sup_right.trans le_sup_right)))

private theorem sup_cover_of_avoiding (C : ResidualClosure R) (hduo : P_84.left R)
    {D : Ideal R} (hD : D * D = D) [Finite (AvoidingIdealFamily ⊥ D)] :
    D ≤ ⨆ M : AvoidingIdealFamily ⊥ D, ⨅ A : {A : Ideal R // C.closed A ∧ A ∉ M.val}, A.val := by
  classical
  let M := AvoidingIdealFamily (⊥ : Ideal R) D
  let _ := Fintype.ofFinite M
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  let S (i : Fin (Fintype.card M)) : Set (Ideal R) := {A | C.closed A ∧ A ∉ (e.symm i).val}
  have hNe (i : Fin (Fintype.card M)) : (S i).Nonempty := by
    refine ⟨⊤, ?_, ?_⟩
    · have h := C.closed_span (1 : R)
      rwa [Ideal.span_singleton_one] at h
    · exact fun h => (e.symm i).property.2.1 ((e.symm i).val.lower le_top h)
  have hDir (i : Fin (Fintype.card M)) : DirectedOn (· ≥ ·) (S i) := by
    rintro A ⟨hAc, ha⟩ B ⟨hBc, hb⟩
    refine ⟨A ⊓ B, ⟨?_, ?_⟩, inf_le_left, inf_le_right⟩
    · have h := C.closed_iInf (fun i : ULift.{u} Bool => if i.down then A else B) (fun i => by
        cases i.down <;> simp [hAc, hBc])
      convert h using 1
      refine le_antisymm (le_iInf fun i => ?_) (le_inf ?_ ?_)
      · cases i.down <;> simp
      · simpa using iInf_le (fun i : ULift.{u} Bool => if i.down then A else B) (ULift.up true)
      · simpa using iInf_le (fun i : ULift.{u} Bool => if i.down then A else B) (ULift.up false)
    · let _ : A.IsTwoSided := hduo A
      exact fun h => outside_mul hduo hD (e.symm i) ha hb ((e.symm i).val.lower Ideal.mul_le_inf h)
  have hall (J : Fin (Fintype.card M) → Ideal R) (hJ : ∀ i, J i ∈ S i) :
      D ≤ ⨆ i, J i := by
    by_contra h
    obtain ⟨I, hI, hmax⟩ := exists_maximal_avoiding h
    let N : M := ⟨I, I.bot_mem, hmax⟩
    have hmem : J (e N) ∈ I := I.lower (le_iSup J (e N)) hI
    have hn := (hJ (e N)).2
    exact hn (show J (e N) ∈ (e.symm (e N)).val by rw [e.symm_apply_apply]; exact hmem)
  intro x hx
  have h := C.mem_iSup_iInf_of_finite_directed _ S hNe hDir (fun i J hj => hj.1) x
      (fun J hJ => hall J hJ hx)
  have hle : (⨆ i, ⨅ A : {A // A ∈ S i}, A.val) ≤
      ⨆ M : M, ⨅ A : {A : Ideal R // C.closed A ∧ A ∉ M.val}, A.val :=
    iSup_le fun i => le_iSup_of_le (e.symm i) le_rfl
  exact hle h

/-- Finite maximal families suffice for splitting the residual into hollow idempotent ideals. -/
theorem hollowDecomposition_of_finite_avoiding (C : ResidualClosure R) (hduo : P_84.left R)
    (hduo' : P_84.right R) {D : Ideal R} (hD : D * D = D)
    (hDH : D ≤ commutatorIdeal R) (hDJ : D ≤ Ring.jacobson R)
    [Finite (AvoidingIdealFamily ⊥ D)] : Nonempty (HollowDecomposition D) := by
  classical
  let M := AvoidingIdealFamily (⊥ : Ideal R) D
  let _ := Fintype.ofFinite M
  let L (i : M) := ⨅ A : {A : Ideal R // C.closed A ∧ A ∉ i.val}, A.val
  have hLClosed (i : M) : C.closed (L i) := C.closed_iInf _ fun A => A.property.1
  have hL_le (i : M) {A : Ideal R} (hAc : C.closed A) (ha : A ∉ i.val) : L i ≤ A :=
    iInf_le (fun B : {B : Ideal R // C.closed B ∧ B ∉ i.val} => B.val) ⟨A, hAc, ha⟩
  let covers := (Finset.univ : Finset M).powerset.filter fun F => D ≤ F.sup L
  have hcoverne : covers.Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    simp only [covers, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.sup_univ_eq_iSup]
    exact sup_cover_of_avoiding C hduo hD
  obtain ⟨F, hF, hMin⟩ := covers.exists_min_image Finset.card hcoverne
  have hCover : D ≤ F.sup L := (Finset.mem_filter.mp hF).2
  have hMinimal (i : M) (hi : i ∈ F) : ¬ D ≤ (F.erase i).sup L := by
    intro h
    have hER : F.erase i ∈ covers := by
      simp only [covers, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact h
    exact (Finset.card_erase_lt_of_mem hi).not_ge (hMin _ hER)
  let X := {i : M // i ∈ F}
  have hLi (i j : X) (hij : i ≠ j) : L j.val ∈ i.val.val := by
    by_contra hn
    have hh := hL_le i.val (hLClosed j.val) hn
    apply hMinimal i.val i.property
    refine hCover.trans (Finset.sup_le fun k hk => ?_)
    by_cases hki : k = i.val
    · subst k
      exact hh.trans (Finset.le_sup (f := L) (Finset.mem_erase.mpr
        ⟨fun h => hij (Subtype.ext h.symm), j.property⟩))
    · exact Finset.le_sup (f := L) (Finset.mem_erase.mpr ⟨hki, hk⟩)
  have hLnot (i : X) : L i.val ∉ i.val.val := by
    intro h
    apply i.val.property.2.1
    refine i.val.val.lower hCover ?_
    have hf : ∀ j ∈ F, L j ∈ i.val.val := fun j hj => by
      by_cases hji : j = i.val
      · simpa only [hji] using h
      · exact hLi i ⟨j, hj⟩ (fun he => hji (congrArg Subtype.val he).symm)
    have hG (G : Finset M) (hG' : ∀ j ∈ G, L j ∈ i.val.val) : G.sup L ∈ i.val.val := by
      induction G using Finset.induction_on with
      | empty => simp
      | insert j G hj ih =>
        rw [Finset.sup_insert]
        exact i.val.val.sup_mem (hG' j (Finset.mem_insert_self _ _))
          (ih fun k hk => hG' k (Finset.mem_insert_of_mem hk))
    exact hG F hf
  let E (i : X) := L i.val * D
  have hEiD (i : X) : E i ≤ D := Ideal.mul_le_right
  have hEiL (i : X) : E i ≤ L i.val :=
    @Ideal.mul_le_left _ _ _ _ (hduo _)
  have hEsup : (⨆ i, E i) = D := by
    refine le_antisymm (iSup_le hEiD) ?_
    have hs : F.sup L = ⨆ i : X, L i.val := by
      rw [Finset.sup_eq_iSup, iSup_subtype]
    rw [hs] at hCover
    rw [show (⨆ i, E i) = (⨆ i : X, L i.val) * D from (Ideal.iSup_mul _ _).symm]
    exact hD.ge.trans (Ideal.mul_mono hCover le_rfl)
  have hEnot (i : X) : E i ∉ i.val.val :=
    outside_mul hduo hD i.val (hLnot i) i.val.property.2.1
  have hforce (i : X) {A : Ideal R} (hA : A ∈ i.val.val) :
      ∃ b ∈ E i * E i, L i.val * A ≤ Ideal.span {b} := by
    have hP := outside_mul hduo hD i.val (hLnot i)
      (outside_mul hduo hD i.val (hEnot i) (hEnot i))
    have hn : ¬ L i.val * (E i * E i) ≤ A := fun h => hP (i.val.val.lower h hA)
    have hh : ¬ ∀ x ∈ L i.val, ∀ b ∈ E i * E i, x * b ∈ A :=
      fun h => hn (Ideal.mul_le.mpr h)
    push Not at hh
    obtain ⟨x, hx, b, hb, hxb⟩ := hh
    refine ⟨b, hb, Ideal.mul_le.mpr fun t ht a ha => ?_⟩
    let Ba : Ideal R := (Ideal.span {a}).colon ({b} : Set R)
    let Bb : Ideal R := (Ideal.span {b}).colon ({a} : Set R)
    have hBaClosed : C.closed Ba := C.closed_colon b (C.closed_span a)
    have hBbClosed : C.closed Bb := C.closed_colon a (C.closed_span b)
    have hBa : Ba ∈ i.val.val := by
      by_contra hba
      exact hxb ((Ideal.span_singleton_le_iff_mem A).mpr ha
        (Submodule.mem_colon_singleton.mp (hL_le i.val hBaClosed hba hx)))
    have hBb : Bb ∉ i.val.val := fun hbb => i.val.property.2.1
      (i.val.val.lower (hDH.trans (commutatorIdeal_le_sup_colon hduo hduo' a b))
        (i.val.val.sup_mem hbb hBa))
    exact Submodule.mem_colon_singleton.mp (hL_le i.val hBbClosed hBb ht)
  have hIdem (i : X) : E i * E i = E i := by
    let _ : (E i).IsTwoSided := hduo _
    refine le_antisymm Ideal.mul_le_left ?_
    have hprod : E i * D = E i := by
      change L i.val * D * D = L i.val * D
      rw [mul_assoc, hD]
    calc
      E i = E i * D := hprod.symm
      _ = ⨆ j : X, E i * E j := by rw [← hEsup, Ideal.mul_iSup]
      _ ≤ E i * E i := by
        refine iSup_le fun j => ?_
        by_cases hij : i = j
        · rw [← hij]
        · obtain ⟨b, hb, hh⟩ := hforce i (hLi i j hij)
          exact ((Ideal.mul_mono (hEiL i) (hEiL j)).trans hh).trans
            ((Ideal.span_singleton_le_iff_mem _).mpr hb)
  have hchar (i : X) (U : Ideal R) : U ∉ i.val.val ↔ E i ≤ U := by
    refine ⟨fun hU => ?_, fun h hmem => hEnot i (i.val.val.lower h hmem)⟩
    obtain ⟨A, hA, hUA⟩ := cover_of_outside i.val U hU
    obtain ⟨b, hb, hLA⟩ := hforce i hA
    have hE : E i ≤ U ⊔ Ideal.span {b} := by
      let _ : (L i.val).IsTwoSided := hduo _
      refine (Ideal.mul_mono le_rfl hUA).trans ?_
      rw [Ideal.mul_sup]
      exact sup_le (Ideal.mul_le_right.trans le_sup_left) (hLA.trans le_sup_right)
    have hEb : b ∈ E i := hIdem i ▸ hb
    have hh : E i ≤ U ⊔ Ring.jacobson R * Ideal.span {b} := by
      rw [← hIdem i]
      refine (Ideal.mul_mono le_rfl hE).trans ?_
      rw [Ideal.mul_sup]
      exact sup_le (Ideal.mul_le_right.trans le_sup_left)
        ((Ideal.mul_mono ((hEiD i).trans hDJ) le_rfl).trans le_sup_right)
    obtain ⟨t, ht, v, hv, htv⟩ := Submodule.mem_sup.mp (hh hEb)
    obtain ⟨j, hj, hjv⟩ := Ideal.mem_mul_span_singleton.mp hv
    have ht' : (1 - j) * b = t := by rw [sub_mul, one_mul, hjv, ← htv, add_sub_cancel_right]
    obtain ⟨q, hq⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hj).exists_left_inv
    have hbU : b ∈ U := by simpa only [← ht', ← mul_assoc, hq, one_mul] using U.mul_mem_left q ht
    exact hE.trans (sup_le le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr hbU))
  refine ⟨⟨X, inferInstance, E, hEsup, hIdem, ?_, ?_⟩⟩
  · intro i A B h
    have hnot : A ∉ i.val.val ∨ B ∉ i.val.val := by
      by_contra hn
      push Not at hn
      exact hEnot i (h ▸ i.val.val.sup_mem hn.1 hn.2)
    exact hnot.imp (fun ha => le_antisymm (h ▸ le_sup_left) ((hchar i A).mp ha))
      (fun hb => le_antisymm (h ▸ le_sup_right) ((hchar i B).mp hb))
  · intro i h
    apply hEnot i
    refine i.val.val.lower h ?_
    have hAll (s : Finset {j : X // j ≠ i}) : s.sup (fun j => E j.val) ∈ i.val.val := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sup_insert]
        exact i.val.val.sup_mem (i.val.val.lower (hEiL j.val) (hLi i j.val j.property.symm)) ih
    change (⨆ j : {j : X // j ≠ i}, E j.val) ∈ i.val.val
    simpa only [Finset.sup_univ_eq_iSup] using hAll Finset.univ

end DartLean.T102199

/-! ## Comparisons of the principal cuts of a hollow ideal

Mixed colons order the cuts inside every hollow summand. A strict comparison puts the
lower element in the higher cut modulo the annihilator of that summand.
-/

namespace DartLean.T102199

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- Pull a left ideal back under left multiplication in a left duo ring. -/
def leftMulPreimage (hduo : P_84.left R) (I : Ideal R) (x : R) : Ideal R where
  carrier := {r | x * r ∈ I}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change x * (a + b) ∈ I
    rw [mul_add]
    exact I.add_mem ha hb
  smul_mem' a r hr := by
    obtain ⟨b, hb⟩ := (P_84_iff R).mp hduo x a
    change x * (a * r) ∈ I
    rw [← mul_assoc, hb, mul_assoc]
    exact I.mul_mem_left b hr

private theorem unop_mem_span_of_mem (hduo : P_84.left R) {x : R} {z : Rᵐᵒᵖ}
    (h : z ∈ Ideal.span {op x}) : z.unop ∈ Ideal.span {x} := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h
  have ha' : x * a.unop = z.unop := congrArg unop ha
  have _ : (Ideal.span {x} : Ideal R).IsTwoSided := hduo _
  exact ha' ▸ Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x)

private theorem commutatorIdeal_le_sup_leftMulPreimage (hduo : P_84.left R)
    (hduo' : P_84.right R) (x y : R) :
    commutatorIdeal R ≤ leftMulPreimage hduo (Ideal.span {y}) x ⊔
      leftMulPreimage hduo (Ideal.span {x}) y := by
  apply Ideal.span_le.mpr
  rintro _ ⟨a, b, rfl⟩
  have hduo'' : P_84.right Rᵐᵒᵖ := (RingProperty.left_iff_right_op R).mp hduo
  have h := commutatorIdeal_le_sup_colon hduo' hduo'' (op x) (op y)
    (sub_mul_comm_mem_commutatorIdeal (op b) (op a))
  obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp h
  exact Submodule.mem_sup.mpr ⟨r.unop, unop_mem_span_of_mem hduo (Submodule.mem_colon_singleton.mp hr),
    s.unop, unop_mem_span_of_mem hduo (Submodule.mem_colon_singleton.mp hs), congrArg unop hrs⟩

/-- The cut `xE` generated by left multiplication on a hollow summand. -/
def principalCut (E : Ideal R) (x : R) : Ideal R := Ideal.span {x} * E

theorem mem_principalCut (hduo' : P_84.right R) {E : Ideal R} {x y : R} :
    y ∈ principalCut E x ↔ ∃ z ∈ E, x * z = y := by
  let M : Ideal R :=
    { carrier := {r | ∃ z ∈ E, x * z = r}
      zero_mem' := ⟨0, E.zero_mem, mul_zero _⟩
      add_mem' := by
        rintro a b ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩
        exact ⟨a' + b', E.add_mem ha' hb', mul_add _ _ _⟩
      smul_mem' := by
        rintro a r ⟨z, hz, rfl⟩
        obtain ⟨b, hb⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hduo' a x
        exact ⟨b * z, E.mul_mem_left b hz, by rw [← mul_assoc, ← hb, mul_assoc]; rfl⟩ }
  refine ⟨fun h => ?_, ?_⟩
  · have hle : principalCut E x ≤ M := by
      apply Ideal.mul_le.mpr
      intro a ha z hz
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [mul_assoc]
      exact M.mul_mem_left r ⟨z, hz, rfl⟩
    exact hle h
  · rintro ⟨z, hz, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hz

theorem principalCut_mono (E : Ideal R) {x y : R} (h : x ∈ Ideal.span {y}) :
    principalCut E x ≤ principalCut E y :=
  Ideal.mul_mono ((Ideal.span_singleton_le_iff_mem _).mpr h) le_rfl

theorem principalCut_le_span (hduo : P_84.left R) (E : Ideal R) (x : R) :
    principalCut E x ≤ Ideal.span {x} :=
  @Ideal.mul_le_left _ _ _ _ (hduo _)

theorem principalCut_le (E : Ideal R) (x : R) : principalCut E x ≤ E :=
  Ideal.mul_le_right

/-- Mixed colons force comparison with one of the two principal ideals. -/
theorem principalCut_le_span_or (hduo : P_84.left R) (hduo' : P_84.right R) {E : Ideal R}
    (hEH : E ≤ commutatorIdeal R) (hE : E * E = E)
    (hHollow : ∀ A B, A ⊔ B = E → A = E ∨ B = E) (x y : R) :
    principalCut E x ≤ Ideal.span {y} ∨ principalCut E y ≤ Ideal.span {x} := by
  let A := leftMulPreimage hduo (Ideal.span {y}) x
  let B := leftMulPreimage hduo (Ideal.span {x}) y
  have hab : E ≤ A ⊔ B := hEH.trans (commutatorIdeal_le_sup_leftMulPreimage hduo hduo' x y)
  have heq : A * E ⊔ B * E = E := by
    refine le_antisymm (sup_le Ideal.mul_le_right Ideal.mul_le_right) ?_
    rw [← Ideal.sup_mul]
    exact hE.ge.trans (Ideal.mul_mono hab le_rfl)
  rcases hHollow _ _ heq with he | he
  · left
    let _ : A.IsTwoSided := hduo A
    have hle : E ≤ A := he.ge.trans Ideal.mul_le_left
    intro r hr
    obtain ⟨z, hz, rfl⟩ := (mem_principalCut hduo').mp hr
    exact hle hz
  · right
    let _ : B.IsTwoSided := hduo B
    have hle : E ≤ B := he.ge.trans Ideal.mul_le_left
    intro r hr
    obtain ⟨z, hz, rfl⟩ := (mem_principalCut hduo').mp hr
    exact hle hz

/-- The principal cuts in a hollow idempotent ideal are linearly ordered. -/
theorem principalCut_le_or (hduo : P_84.left R) (hduo' : P_84.right R) {E : Ideal R}
    (hEH : E ≤ commutatorIdeal R) (hE : E * E = E)
    (hHollow : ∀ A B, A ⊔ B = E → A = E ∨ B = E) (x y : R) :
    principalCut E x ≤ principalCut E y ∨ principalCut E y ≤ principalCut E x := by
  rcases principalCut_le_span_or hduo hduo' hEH hE hHollow x y with h | h
  · left
    exact (show principalCut E x * E = principalCut E x by rw [principalCut, mul_assoc, hE]).ge.trans
      (Ideal.mul_mono h le_rfl)
  · right
    exact (show principalCut E y * E = principalCut E y by rw [principalCut, mul_assoc, hE]).ge.trans
      (Ideal.mul_mono h le_rfl)

private theorem exists_mul_mem_of_mem_of_comparable_cuts (hduo' : P_84.right R)
    {E : Ideal R} (hE : E * E = E)
    (hChain : ∀ x y, principalCut E x ≤ principalCut E y ∨ principalCut E y ≤ principalCut E x)
    {w : R} (hw : w ∈ E) : ∃ t ∈ E, ∃ d ∈ E, w = t * d := by
  have hh : E ≤ ⨆ t : E, principalCut E t.val := by
    refine hE.ge.trans (Ideal.mul_le.mpr fun x hx y hy => ?_)
    exact le_iSup (fun t : E => principalCut E t.val) ⟨x, hx⟩
      ((mem_principalCut hduo').mpr ⟨y, hy, rfl⟩)
  let _ : Nonempty E := ⟨0⟩
  have hd : Directed (· ≤ ·) (fun t : E => principalCut E t.val) := fun x y =>
    (hChain x y).elim (fun h => ⟨y, h, le_rfl⟩) (fun h => ⟨x, le_rfl, h⟩)
  obtain ⟨t, ht⟩ := (Submodule.mem_iSup_of_directed _ hd).mp (hh hw)
  obtain ⟨d, hd, heq⟩ := (mem_principalCut hduo').mp ht
  exact ⟨t.val, t.property, d, hd, heq.symm⟩

/-- A strict cut comparison puts the lower representative in the upper cut modulo the
left annihilator. The compactness step only uses preimages by right multiplication. -/
theorem mem_principalCut_sup_leftAnnihilator_of_lt (C : ResidualClosure R)
    (hduo : P_84.left R) (hduo' : P_84.right R) {E : Ideal R}
    (hEH : E ≤ commutatorIdeal R) (hE : E * E = E)
    (hHollow : ∀ A B, A ⊔ B = E → A = E ∨ B = E) {x y : R}
    (h : principalCut E x < principalCut E y) :
    x ∈ principalCut E y ⊔ leftAnnihilator (E : Set R) := by
  classical
  have hchain := principalCut_le_or hduo hduo' hEH hE hHollow
  have hfactor {w : R} := exists_mul_mem_of_mem_of_comparable_cuts hduo' hE hchain (w := w)
  have hspan (t : R) : principalCut E t * E = principalCut E t := by rw [principalCut, mul_assoc, hE]
  have hsome : ∃ u ∈ E, ¬ principalCut E (y * u) ≤ principalCut E x := by
    by_contra hn
    push Not at hn
    apply h.not_ge
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (mem_principalCut hduo').mp hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hfactor hw
    exact hn u hu ((mem_principalCut hduo').mpr ⟨v, hv, mul_assoc _ _ _⟩)
  obtain ⟨u, hu, hu'⟩ := hsome
  obtain ⟨t, ht, d, hd, rfl⟩ := hfactor hu
  have hxy : principalCut E x ≤ Ideal.span {y * (t * d)} := by
    refine (principalCut_le_span_or hduo hduo' hEH hE hHollow x _).resolve_right fun hn => hu' ?_
    exact (hspan _).ge.trans (Ideal.mul_mono hn le_rfl)
  have hdir (a b : E) : ∃ g : E, a.val ∈ Ideal.span {g.val} ∧ b.val ∈ Ideal.span {g.val} := by
    obtain ⟨u, hu, v, hv, ha⟩ := hfactor a.property
    obtain ⟨s, hs, t, ht, hb⟩ := hfactor b.property
    have ha' := (mem_principalCut hduo').mpr ⟨v, hv, ha.symm⟩
    have hb' := (mem_principalCut hduo').mpr ⟨t, ht, hb.symm⟩
    rcases hchain u s with hes | hes
    · exact ⟨⟨s, hs⟩, principalCut_le_span hduo _ _ (hes ha'), principalCut_le_span hduo _ _ hb'⟩
    · exact ⟨⟨u, hu⟩, principalCut_le_span hduo _ _ ha', principalCut_le_span hduo _ _ (hes hb')⟩
  have hfin (F : Finset E) : ∃ g : E, d ∈ Ideal.span {g.val} ∧
      ∀ a ∈ F, a.val ∈ Ideal.span {g.val} := by
    induction F using Finset.induction_on with
    | empty => exact ⟨⟨d, hd⟩, Ideal.mem_span_singleton_self _, by simp⟩
    | insert a F ha ih =>
      obtain ⟨g, hgd, hgF⟩ := ih
      obtain ⟨k, hka, hkg⟩ := hdir a g
      have hle := (Ideal.span_singleton_le_iff_mem _).mpr hkg
      exact ⟨k, hle hgd, fun w hw => (Finset.mem_insert.mp hw).elim
        (fun h => h ▸ hka) (fun h => hle (hgF w h))⟩
  have htest (g : E) (hgd : d ∈ Ideal.span {g.val}) :
      ∃ v ∈ Ideal.span {y * t}, v * g.val = x * g.val := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
      (hxy ((mem_principalCut hduo').mpr ⟨g.val, g.property, rfl⟩))
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hgd
    have _ : (Ideal.span {y * t} : Ideal R).IsTwoSided := hduo _
    exact ⟨a * (y * t) * b, Ideal.mul_mem_right b _
      (Ideal.mul_mem_left _ a (Ideal.mem_span_singleton_self _)), by rw [← ha, ← hb]; noncomm_ring⟩
  let α := ULift.{u} Unit ⊕ E
  let I : α → Ideal R := Sum.elim (fun _ => Ideal.span {y * t}) (fun a => (⊥ : Ideal R).colon {a.val})
  let a : α → R := Sum.elim (fun _ => 0) (fun _ => x)
  have hclosed (i : α) : C.closed (I i) := by
    cases i with
    | inl v => exact C.closed_span _
    | inr v => exact C.closed_colon v.val C.closed_bot
  obtain ⟨v, hv⟩ := C.solve I a hclosed (by
    intro F
    let f : α → E := Sum.elim (fun _ => ⟨d, hd⟩) id
    obtain ⟨g, hg, hgF⟩ := hfin (F.image f)
    obtain ⟨v, hv, hvg⟩ := htest g hg
    refine ⟨v, fun i hi => ?_⟩
    cases i with
    | inl u => simpa [I, a] using hv
    | inr b =>
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hgF (f (Sum.inr b)) (Finset.mem_image_of_mem f hi))
      change r * g.val = b.val at hr
      obtain ⟨s, hs⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hduo' r g.val
      change v - x ∈ (⊥ : Ideal R).colon {b.val}
      rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_bot, sub_mul, ← hr, hs,
        ← mul_assoc, ← mul_assoc, hvg, sub_self])
  refine Submodule.mem_sup.mpr ⟨v, ?_, x - v, ?_, by abel⟩
  · have hv' : v ∈ Ideal.span {y * t} := by simpa [I, a] using hv (Sum.inl (ULift.up ()))
    exact (Ideal.span_singleton_le_iff_mem _).mpr ((mem_principalCut hduo').mpr ⟨t, ht, rfl⟩) hv'
  · refine mem_leftAnnihilator.mpr fun b hb => ?_
    have hb' : (v - x) * b = 0 := Submodule.mem_bot R |>.mp
      (Submodule.mem_colon_singleton.mp (hv (Sum.inr (⟨b, hb⟩ : E))))
    rwa [sub_mul, sub_eq_zero, eq_comm, ← sub_eq_zero, ← sub_mul] at hb'

end DartLean.T102199

/-! ## Multiplication by the residual and its closure

Multiplication by the idempotent residual sends the closure of an ideal into the ideal.
The closure of the residual itself is nilpotent modulo the residual, with a bound given
by the number of hollow summands.
-/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

namespace HollowDecomposition

variable {D : Ideal R} (G : HollowDecomposition D)

theorem ideal_le (i : G.ι) : G.ideal i ≤ D := (le_iSup G.ideal i).trans G.sup_eq.le

/-- Multiplication by the residual sends every closure back into the original ideal. -/
theorem cl_mul_le (G : HollowDecomposition D) (C : ResidualClosure R)
    (hduo : P_84.left R) (hduo' : P_84.right R) (hDH : D ≤ commutatorIdeal R)
    [IsLocalRing R] (hcJ : ∀ x : R, C.closed (Ideal.span {x} * Ring.jacobson R)) (A : Ideal R) :
    C.cl A * D ≤ A := by
  classical
  let _ := G.finite
  let _ := Fintype.ofFinite G.ι
  let Bad (x : R) := (Finset.univ : Finset G.ι).filter fun i => ¬ principalCut (G.ideal i) x ≤ A
  by_contra h
  have hex : ∃ n : ℕ, ∃ x ∈ C.cl A, ¬ principalCut D x ≤ A ∧ (Bad x).card = n := by
    have hh : ¬ ∀ x ∈ C.cl A, ∀ y ∈ D, x * y ∈ A := fun hn => h (Ideal.mul_le.mpr hn)
    push Not at hh
    obtain ⟨x, hx, y, hy, hxy⟩ := hh
    exact ⟨_, x, hx, fun h => hxy (h ((mem_principalCut hduo').mpr ⟨y, hy, rfl⟩)), rfl⟩
  obtain ⟨x, hx, hxd, hcard⟩ := Nat.find_spec hex
  have hsome : ∃ i : G.ι, i ∈ Bad x := by
    by_contra hn
    push Not at hn
    apply hxd
    rw [principalCut, ← G.sup_eq, Ideal.mul_iSup]
    exact iSup_le fun i => by
      by_contra hb
      exact hn i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
  obtain ⟨i, hi⟩ := hsome
  have hxi : ¬ principalCut (G.ideal i) x ≤ A := (Finset.mem_filter.mp hi).2
  have hEiD : G.ideal i * D = G.ideal i := by
    let _ : (G.ideal i).IsTwoSided := hduo _
    exact le_antisymm Ideal.mul_le_left ((G.idem i).ge.trans (Ideal.mul_mono le_rfl (G.ideal_le i)))
  have hz : ∃ c ∈ G.ideal i, ¬ principalCut D (x * c) ≤ A := by
    by_contra hn
    push Not at hn
    apply hxi
    have hcut : (principalCut (G.ideal i) x) * D = principalCut (G.ideal i) x := by
      rw [principalCut, mul_assoc, hEiD]
    rw [← hcut]
    refine Ideal.mul_le.mpr fun r hr s hs => ?_
    obtain ⟨c, hc, rfl⟩ := (mem_principalCut hduo').mp hr
    exact hn c hc ((mem_principalCut hduo').mpr ⟨s, hs, rfl⟩)
  obtain ⟨c, hc, hz⟩ := hz
  let z := x * c
  have _ : (C.cl A).IsTwoSided := hduo _
  have hzcl : z ∈ C.cl A := Ideal.mul_mem_right _ _ hx
  have hsub : Bad z ⊆ Bad x := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hj' => (Finset.mem_filter.mp hj).2 ?_⟩
    let _ : (Ideal.span {x} : Ideal R).IsTwoSided := hduo _
    exact (principalCut_mono _ (Ideal.mul_mem_right c _ (Ideal.mem_span_singleton_self x))).trans hj'
  have hrev : Bad x ⊆ Bad z := by
    rw [Finset.eq_of_subset_of_card_le hsub
      (hcard.trans_le (Nat.find_min' hex ⟨z, hzcl, hz, rfl⟩))]
  have hzi : ¬ principalCut (G.ideal i) z ≤ A := (Finset.mem_filter.mp (hrev hi)).2
  have hzna : z ∉ A := by
    intro hzA
    have _ : (Ideal.span {z} : Ideal R).IsTwoSided := hduo _
    exact hz (Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem _).mpr hzA))
  have hAc : A ≤ (Ideal.span {z} * Ring.jacobson R).colon ({c} : Set R) := by
    intro y hy
    refine Submodule.mem_colon_singleton.mpr ?_
    change y * c ∈ Ideal.span {z} * Ring.jacobson R
    have hhy := principalCut_le_span_or hduo hduo' ((G.ideal_le i).trans hDH) (G.idem i)
      (G.hollow i) y z
    have hys : y * c ∈ Ideal.span {z} := by
      have hle := hhy.resolve_right fun hh =>
        hzi (hh.trans ((Ideal.span_singleton_le_iff_mem _).mpr hy))
      exact hle ((mem_principalCut hduo').mpr ⟨c, hc, rfl⟩)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hys
    obtain ⟨b, hb⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hduo' r z
    refine (mem_principalCut hduo').mpr ⟨b, ?_, hb.symm.trans hr⟩
    refine IsLocalRing.mem_jacobson_of_not_isUnit fun hbu => hzna ?_
    obtain ⟨v, hv⟩ := hbu.exists_right_inv
    let _ : A.IsTwoSided := hduo A
    have hm := A.mul_mem_right v (A.mul_mem_right c hy)
    rwa [← hr, hb, mul_assoc, hv, mul_one] at hm
  have hcl := C.cl_le hAc (C.closed_colon c (hcJ z)) hx
  obtain ⟨b, hb, heq⟩ := (mem_principalCut hduo').mp (Submodule.mem_colon_singleton.mp hcl)
  have heq' : z * (1 - b) = 0 := by
    change z * b = z at heq
    rw [mul_sub, mul_one, heq, sub_self]
  exact hzna ((TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hb).mul_left_eq_zero.mp heq' ▸ A.zero_mem)

/-- The closure of the residual lies in the sum of the residual and each directional
annihilator. -/
theorem cl_le_sup_leftAnnihilator (C : ResidualClosure R)
    (hduo : P_84.left R) (hduo' : P_84.right R) (hDH : D ≤ commutatorIdeal R)
    (hDJ : D ≤ Ring.jacobson R) [IsLocalRing R] (hJ : C.closed (Ring.jacobson R))
    (hcJ : ∀ x : R, C.closed (Ideal.span {x} * Ring.jacobson R)) (j : G.ι) :
    C.cl D ≤ D ⊔ leftAnnihilator (G.ideal j : Set R) := by
  let _ := G.finite
  have hle (i : G.ι) : C.cl (G.ideal i) ≤ D ⊔ leftAnnihilator (G.ideal j : Set R) := by
    intro x hx
    have hlt : principalCut (G.ideal j) x < G.ideal j := by
      refine lt_of_le_of_ne (principalCut_le _ _) ?_
      intro hEq
      by_cases h : i = j
      · subst j
        have hI : G.ideal i ≤ Ideal.span {x * x} := by
          intro y hy
          have hy' : y ∈ principalCut (G.ideal i) x := by rwa [hEq]
          obtain ⟨a, ha, rfl⟩ := (mem_principalCut hduo').mp hy'
          have ha' : a ∈ principalCut (G.ideal i) x := by rwa [hEq]
          obtain ⟨b, hb, rfl⟩ := (mem_principalCut hduo').mp ha'
          have _ : (Ideal.span {x * x} : Ideal R).IsTwoSided := hduo _
          rw [← mul_assoc]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
        have hxx := C.cl_le hI (C.closed_span (x * x)) hx
        have hxJ := C.cl_le ((G.ideal_le i).trans hDJ) hJ hx
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hxx
        have hzr : (1 - r * x) * x = 0 := by rw [sub_mul, one_mul, mul_assoc, hr, sub_self]
        have hx0 := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson
          ((Ring.jacobson R).mul_mem_left r hxJ)).mul_right_eq_zero.mp hzr
        apply G.irredundant i
        rw [← hEq, hx0]
        simp [principalCut]
      · have hcl := G.cl_mul_le C hduo hduo' hDH hcJ (G.ideal i)
        have hm : G.ideal j ≤ G.ideal i := by
          rw [← hEq]
          exact (Ideal.mul_mono ((Ideal.span_singleton_le_iff_mem _).mpr hx) (G.ideal_le j)).trans hcl
        exact G.irredundant j (hm.trans (le_iSup_of_le ⟨i, h⟩ le_rfl))
    have htop : principalCut (G.ideal j) 1 = G.ideal j := by
      rw [principalCut, Ideal.span_singleton_one, Ideal.top_mul]
    have hlt' : principalCut (G.ideal j) x < principalCut (G.ideal j) 1 := by rwa [htop]
    have hm := mem_principalCut_sup_leftAnnihilator_of_lt C hduo hduo'
      ((G.ideal_le j).trans hDH) (G.idem j) (G.hollow j) hlt'
    have hcut : principalCut (G.ideal j) 1 ≤ D := (principalCut_le _ _).trans (G.ideal_le j)
    exact sup_le_sup hcut le_rfl hm
  refine (C.cl_le ?_ (C.closed_iSup_finite _ (fun i => C.closed_cl (G.ideal i)))).trans (iSup_le hle)
  exact G.sup_eq.ge.trans (iSup_mono fun i => C.le_cl (G.ideal i))

private theorem leftAnnihilator_iSup_ideals (hduo : P_84.left R) {ι : Type u} (I : ι → Ideal R) :
    leftAnnihilator ((⨆ i, I i : Ideal R) : Set R) = ⨅ i, leftAnnihilator (I i : Set R) := by
  ext x
  constructor
  · intro hx
    exact (Submodule.mem_iInf _).mpr fun i => mem_leftAnnihilator.mpr fun z hz =>
      mem_leftAnnihilator.mp hx z (le_iSup I i hz)
  · intro hx
    have hx' (i : ι) : x ∈ leftAnnihilator (I i : Set R) := (Submodule.mem_iInf _).mp hx i
    refine mem_leftAnnihilator.mpr fun y hy => ?_
    have hle : (⨆ i, I i) ≤ leftMulPreimage hduo (⊥ : Ideal R) x :=
      iSup_le fun i y hy => (Submodule.mem_bot R).mpr (mem_leftAnnihilator.mp (hx' i) y hy)
    exact (Submodule.mem_bot R).mp (hle hy)

/-- The closure of the residual is nilpotent modulo the residual, provided its two
annihilators agree. -/
theorem exists_cl_pow_le (G : HollowDecomposition D) (C : ResidualClosure R)
    (hduo : P_84.left R) (hduo' : P_84.right R)
    (hDH : D ≤ commutatorIdeal R) (hDJ : D ≤ Ring.jacobson R) [IsLocalRing R]
    (hJ : C.closed (Ring.jacobson R))
    (hcJ : ∀ x : R, C.closed (Ideal.span {x} * Ring.jacobson R))
    (hAnn : ∀ x : R, (∀ y ∈ D, x * y = 0) → (∀ y ∈ D, y * x = 0)) :
    ∃ n : ℕ, C.cl D ^ n ≤ D := by
  classical
  let _ := G.finite
  let _ := Fintype.ofFinite G.ι
  let W (i : G.ι) := leftAnnihilator (G.ideal i : Set R)
  let K := C.cl D
  let _ : K.IsTwoSided := hduo K
  let _ : D.IsTwoSided := hduo D
  have hdir (i : G.ι) : K ≤ D ⊔ W i := G.cl_le_sup_leftAnnihilator C hduo hduo' hDH hDJ hJ hcJ i
  have hpow (F : Finset G.ι) : K ^ F.card ≤ D ⊔ ⨅ i ∈ F, W i := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih =>
      rw [Finset.card_insert_of_notMem hi, Ideal.IsTwoSided.pow_succ, Finset.iInf_insert]
      refine (Ideal.mul_mono (hdir i) ih).trans ?_
      rw [Ideal.sup_mul, Ideal.mul_sup (I := D), Ideal.mul_sup (I := W i)]
      let _ : (W i).IsTwoSided := hduo _
      exact sup_le (sup_le (Ideal.mul_le_right.trans le_sup_left) (Ideal.mul_le_left.trans le_sup_left))
        (sup_le (Ideal.mul_le_right.trans le_sup_left) (Ideal.mul_le_inf.trans le_sup_right))
  have hinf : (⨅ i ∈ (Finset.univ : Finset G.ι), W i) = leftAnnihilator (D : Set R) := by
    simp only [Finset.mem_univ, iInf_true]
    rw [← leftAnnihilator_iSup_ideals hduo G.ideal]
    exact congrArg (fun I : Ideal R => leftAnnihilator (I : Set R)) G.sup_eq
  have hkill : K * leftAnnihilator (D : Set R) ≤ ⊥ := by
    refine Ideal.mul_le.mpr fun x hx y hy => ?_
    have hd : D ≤ (⊥ : Ideal R).colon ({y} : Set R) := fun z hz =>
      Submodule.mem_colon_singleton.mpr ((Ideal.mem_bot).mpr (hAnn y (mem_leftAnnihilator.mp hy) z hz))
    exact Submodule.mem_colon_singleton.mp (C.cl_le hd (C.closed_colon y C.closed_bot) hx)
  refine ⟨(Finset.univ : Finset G.ι).card + 1, ?_⟩
  change K ^ ((Finset.univ : Finset G.ι).card + 1) ≤ D
  rw [Ideal.IsTwoSided.pow_succ]
  have hh := hpow Finset.univ
  rw [hinf] at hh
  refine (Ideal.mul_mono le_rfl hh).trans ?_
  rw [Ideal.mul_sup]
  exact sup_le Ideal.mul_le_right (hkill.trans bot_le)

end HollowDecomposition

end DartLean.T102199

/-! ## The finite-direction compactness criterion

Closed envelopes first solve the congruence system modulo closures. Comparison in the
finitely many hollow directions reduces the remaining conditions to sections killed by
the residual, where relative linear compactness supplies a solution.
-/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

namespace HollowDecomposition

variable {D : Ideal R} (G : HollowDecomposition D)

/-- Relative compactness of the sections killed by the residual gives compactness of
the whole regular module. -/
theorem linearlyCompact_of_compact_sections (G : HollowDecomposition D) (C : ResidualClosure R)
    (hduo : P_84.left R) (hduo' : P_84.right R) (hDH : D ≤ commutatorIdeal R)
    (hclD : ∀ A : Ideal R, C.cl A * D ≤ A)
    (hLC : ∀ B A : Ideal R, B ≤ A → A * D ≤ B → SerialInjectiveLC.RelLC B A) :
    P_170.left R := by
  classical
  let _ := G.finite
  let _ := Fintype.ofFinite G.ι
  intro ι I c hfin
  choose xs hxs using hfin
  let P (s : Finset ι) : Ideal R := ⨅ i ∈ s, I i
  have hP (s : Finset ι) (w : R) : w ∈ P s ↔ ∀ i ∈ s, w ∈ I i := by
    simp [P, Submodule.mem_iInf]
  have hsub {s t : Finset ι} (hst : s ⊆ t) : P t ≤ P s := fun w hw =>
    (hP s w).mpr fun i hi => (hP t w).mp hw i (hst hi)
  have hcsub {s t : Finset ι} (hst : s ⊆ t) : xs t - xs s ∈ P s := by
    refine (hP s _).mpr fun i hi => ?_
    have : xs t - xs s = (xs t - c i) - (xs s - c i) := by abel
    rw [this]
    exact sub_mem (hxs t i (hst hi)) (hxs s i hi)
  let K (s : Finset ι) := C.cl (P s)
  have hKsub {s t : Finset ι} (hst : s ⊆ t) : K t ≤ K s :=
    C.cl_le ((hsub hst).trans (C.le_cl _)) (C.closed_cl _)
  obtain ⟨a, ha⟩ := C.solve K xs (fun _ => C.closed_cl _) (fun F =>
    ⟨xs (F.sup id), fun s hs => C.le_cl _ (hcsub (Finset.le_sup (f := id) hs))⟩)
  let b (s : Finset ι) := xs s - a
  have hb (s : Finset ι) : b s ∈ K s := by
    simpa only [neg_sub] using (K s).neg_mem (ha s)
  have hbsub {s t : Finset ι} (hst : s ⊆ t) : b t - b s ∈ P s := by
    simpa only [b, sub_sub_sub_cancel_right] using hcsub hst
  let T : Ideal R := ⨅ s, K s
  have hTc : C.closed T := C.closed_iInf _ fun _ => C.closed_cl _
  have hT (s : Finset ι) : T ≤ K s := iInf_le K s
  have hbT (s : Finset ι) : b s ∈ P s ⊔ T := by
    let B := {i : G.ι // ¬ P s * G.ideal i ≤ T}
    have hchoose (i : B) : ∃ y ∈ P s, ∃ d ∈ G.ideal i.val, ∃ n, y * d ∉ K n := by
      have hh : ¬ ∀ x ∈ P s, ∀ y ∈ G.ideal i.val, x * y ∈ T := fun h =>
        i.property (Ideal.mul_le.mpr h)
      push Not at hh
      obtain ⟨y, hy, d, hd, hn⟩ := hh
      have hn' : ¬ ∀ n, y * d ∈ K n := fun h => hn ((Submodule.mem_iInf _).mpr h)
      push Not at hn'
      obtain ⟨n, hn⟩ := hn'
      exact ⟨y, hy, d, hd, n, hn⟩
    choose y hy d hd n hn using hchoose
    let m := s ∪ (Finset.univ : Finset B).sup n
    have hsm : s ⊆ m := Finset.subset_union_left
    have hnm (i : B) : n i ⊆ m :=
      (Finset.le_sup (f := n) (Finset.mem_univ i)).trans Finset.subset_union_right
    let F : Ideal R := ⨆ i : B, Ideal.span {y i}
    have hFs : F ≤ P s := iSup_le fun i => (Ideal.span_singleton_le_iff_mem _).mpr (hy i)
    let L := F ⊔ T
    have hLc : C.closed L := C.closed_sup
      (C.closed_iSup_finite _ fun i => C.closed_span (y i)) hTc
    have hKm : K m * D ≤ L := by
      rw [← G.sup_eq, Ideal.mul_iSup]
      refine iSup_le fun i => Ideal.mul_le.mpr fun x hx e he => ?_
      by_cases hbad : ¬ P s * G.ideal i ≤ T
      · let j : B := ⟨i, hbad⟩
        have hxy := principalCut_le_span_or hduo hduo' ((G.ideal_le i).trans hDH) (G.idem i)
          (G.hollow i) x (y j)
        have hle : principalCut (G.ideal i) x ≤ Ideal.span {y j} := by
          refine hxy.resolve_right fun h => hn j ?_
          have hsp : Ideal.span {x} ≤ K (n j) :=
            (Ideal.span_singleton_le_iff_mem _).mpr (hKsub (hnm j) hx)
          exact hsp (h ((mem_principalCut hduo').mpr ⟨d j, hd j, rfl⟩))
        exact Submodule.mem_sup_left (le_iSup (fun i : B => Ideal.span {y i}) j
          (hle ((mem_principalCut hduo').mpr ⟨e, he, rfl⟩)))
      · have hpre : P s ≤ T.colon ({e} : Set R) := fun r hr =>
          Submodule.mem_colon_singleton.mpr (not_not.mp hbad (Ideal.mul_mem_mul hr he))
        exact Submodule.mem_sup_right
          (Submodule.mem_colon_singleton.mp (C.cl_le hpre (C.closed_colon e hTc) (hKsub hsm hx)))
    let _ : L.IsTwoSided := hduo _
    have hMod : (K m ⊔ L) * D ≤ L := by
      rw [Ideal.sup_mul]
      exact sup_le hKm Ideal.mul_le_left
    let J := {t : Finset ι // m ⊆ t}
    let N (t : J) := P t.val ⊔ L
    have hNJ (t : J) : N t ≤ K m ⊔ L :=
      sup_le_sup ((C.le_cl _).trans (hKsub t.property)) le_rfl
    obtain ⟨w, hw⟩ := hLC L (K m ⊔ L) le_sup_right hMod J N (fun t => b t.val)
      (fun _ => le_sup_right) hNJ (fun F => by
        let t := m ∪ F.sup Subtype.val
        refine ⟨b t, fun j hj => Submodule.mem_sup_left (hbsub ?_)⟩
        exact (Finset.le_sup (f := Subtype.val) hj).trans Finset.subset_union_right)
    have hwK (t : J) : w ∈ K t.val ⊔ L := by
      have h := add_mem (sup_le_sup (C.le_cl _) le_rfl (hw t)) (Submodule.mem_sup_left (hb t.val))
      rwa [sub_add_cancel] at h
    let env : Option (Finset ι) → Ideal R := fun o => o.elim L K
    let ctr : Option (Finset ι) → R := fun o => o.elim w (fun _ => 0)
    have hEnv (o : Option (Finset ι)) : C.closed (env o) := by
      cases o with
      | none => exact hLc
      | some t => exact C.closed_cl _
    obtain ⟨z, hz⟩ := C.solve env ctr hEnv (by
      intro A
      let f : Option (Finset ι) → Finset ι := fun o => o.elim ∅ id
      let t := m ∪ A.sup f
      have ht : m ⊆ t := Finset.subset_union_left
      obtain ⟨z, hzK, l, hl, hzl⟩ := Submodule.mem_sup.mp (hwK ⟨t, ht⟩)
      refine ⟨z, fun o ho => ?_⟩
      cases o with
      | none =>
        change z - w ∈ L
        rw [← hzl, sub_add_cancel_left]
        exact L.neg_mem hl
      | some f₀ =>
        change z - 0 ∈ K f₀
        rw [sub_zero]
        exact hKsub ((Finset.le_sup (f := f) ho).trans Finset.subset_union_right) hzK)
    have hzT : z ∈ T := (Submodule.mem_iInf _).mpr fun j => by simpa [env, ctr] using hz (some j)
    have hwL : w ∈ L := by
      have hzw : z - w ∈ L := hz none
      exact (by simpa only [sub_sub_cancel] using L.sub_mem (Submodule.mem_sup_right hzT) hzw)
    have hbM : b m ∈ P m ⊔ L := by
      have hm := (P m ⊔ L).sub_mem (Submodule.mem_sup_right hwL) (hw ⟨m, le_rfl⟩)
      rwa [sub_sub_cancel] at hm
    have hMs : P m ⊔ L ≤ P s ⊔ T :=
      sup_le (hsub hsm |>.trans le_sup_left) (sup_le_sup hFs le_rfl)
    exact (by simpa only [sub_sub_cancel] using
      (P s ⊔ T).sub_mem (hMs hbM) (Submodule.mem_sup_left (hbsub hsm)))
  have hbS (s : Finset ι) : ∃ k ∈ T, b s - k ∈ P s := by
    obtain ⟨p, hp, t, ht, hpt⟩ := Submodule.mem_sup.mp (hbT s)
    exact ⟨t, ht, by rwa [← hpt, add_sub_cancel_right]⟩
  choose k hkT hkP using hbS
  have hTD (s : Finset ι) : T * D ≤ P s := (Ideal.mul_mono (hT s) le_rfl).trans (hclD (P s))
  let _ : T.IsTwoSided := hduo _
  obtain ⟨z, hz⟩ := hLC (T * D) T Ideal.mul_le_left le_rfl (Finset ι) (fun s => P s ⊓ T) k
    (fun s => le_inf (hTD s) Ideal.mul_le_left) (fun _ => inf_le_right) (fun F =>
      ⟨k (F.sup id), fun s hs => by
        have hst : s ⊆ F.sup id := Finset.le_sup (f := id) hs
        refine ⟨?_, T.sub_mem (hkT _) (hkT _)⟩
        have he : k (F.sup id) - k s =
            (b (F.sup id) - b s) - (b (F.sup id) - k (F.sup id)) + (b s - k s) := by abel
        rw [he]
        exact add_mem (sub_mem (hbsub hst) (hsub hst (hkP _))) (hkP s)⟩)
  refine ⟨a + z, fun i => ?_⟩
  have h₁ := (hP {i} _).mp (hkP {i}) i (Finset.mem_singleton_self i)
  have h₂ := (hP {i} _).mp (Submodule.mem_inf.mp (hz {i})).1 i (Finset.mem_singleton_self i)
  have h₃ := hxs {i} i (Finset.mem_singleton_self i)
  have he : a + z - c i = (xs {i} - c i) - (b {i} - k {i}) + (z - k {i}) := by
    dsimp [b]
    abel
  rw [he]
  exact add_mem (sub_mem h₃ h₁) h₂

end HollowDecomposition

end DartLean.T102199

/-! ## Compactness of sections via the closure filtration

Sections killed by the residual are filtered by powers of its closure. Each successive
section is killed by the closure and is compact when its semisimple subquotients are
finite and the coefficient quotient is compact.
-/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

/-- Relative congruence compactness follows from compactness of the quotient of one ideal by
a smaller one. -/
theorem relLC_of_quotient {A B : Ideal R}
    (hQ : IsLinearlyCompact R (A ⧸ Submodule.comap A.subtype B)) : SerialInjectiveLC.RelLC B A := by
  classical
  intro ι I c hBI hIA hfin
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  let Q : Submodule R A := Submodule.comap A.subtype B
  let J (i : ι) : Submodule R A := Submodule.comap A.subtype (I i)
  have hc (i : ι) : c i - c i₀ ∈ A := by
    obtain ⟨x, hx⟩ := hfin {i₀, i}
    have h₀ := hIA i₀ (hx i₀ (by simp))
    have hi := hIA i (hx i (by simp))
    have hh := A.sub_mem h₀ hi
    rwa [sub_sub_sub_cancel_left] at hh
  let b (i : ι) : A := ⟨c i - c i₀, hc i⟩
  obtain ⟨z, hz⟩ := hQ.system (fun i => (J i).map Q.mkQ) (fun i => Q.mkQ (b i)) (by
    intro F
    obtain ⟨x, hx⟩ := hfin (insert i₀ F)
    let y : A := ⟨x - c i₀, hIA _ (hx _ (Finset.mem_insert_self _ _))⟩
    refine ⟨Q.mkQ y, fun i hi => ?_⟩
    rw [← map_sub]
    refine Submodule.mem_map_of_mem ?_
    change (x - c i₀) - (c i - c i₀) ∈ I i
    rw [sub_sub_sub_cancel_right]
    exact hx i (Finset.mem_insert_of_mem hi))
  obtain ⟨y, rfl⟩ := Q.mkQ_surjective z
  refine ⟨c i₀ + y.val, fun i => ?_⟩
  have hh := hz i
  rw [← map_sub] at hh
  obtain ⟨v, hv, heq⟩ := Submodule.mem_map.mp hh
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at heq
  have hk : (v : R) - ((y : R) - (c i - c i₀)) ∈ B := heq
  have hmem := (I i).sub_mem (show (v : R) ∈ I i from hv) (hBI i hk)
  convert hmem using 1
  abel

/-- A section killed by a power of an ideal is relatively compact if every section killed
by the ideal is relatively compact. -/
theorem relLC_of_pow_mul_le {K A B : Ideal R}
    (hLayer : ∀ B' A' : Ideal R, B' ≤ A' → K * A' ≤ B' → SerialInjectiveLC.RelLC B' A')
    (n : ℕ) (hBA : B ≤ A) (hK : K ^ n * A ≤ B) :
    SerialInjectiveLC.RelLC B A := by
  induction n generalizing A with
  | zero =>
    have hEq : A = B := by
      refine le_antisymm ?_ hBA
      simpa only [Submodule.pow_zero, Ideal.one_eq_top, Ideal.top_mul] using hK
    subst A
    exact hLayer B B le_rfl Ideal.mul_le_right
  | succ n ih =>
    let L := B ⊔ K * A
    have hLA : L ≤ A := sup_le hBA Ideal.mul_le_right
    have hBL : B ≤ L := le_sup_left
    have hKL : K ^ n * L ≤ B := by
      change K ^ n * (B ⊔ K * A) ≤ B
      rw [Ideal.mul_sup]
      refine sup_le Ideal.mul_le_right ?_
      rwa [← mul_assoc, ← Submodule.pow_succ]
    exact SerialInjectiveLC.RelLC.trans hBL hLA (ih hBL hKL) (hLayer L A hLA le_sup_right)

private theorem cyclic_compact_of_quotient {M : Type u} [AddCommGroup M] [Module R M]
    {K : Ideal R} (hK : IsLinearlyCompact R (R ⧸ K))
    (hKill : ∀ k ∈ K, ∀ x : M, k • x = 0) (x : M) :
    IsLinearlyCompact R (Submodule.span R {x}) := by
  let φ : R →ₗ[R] M := LinearMap.toSpanSingleton R M x
  have hle : K ≤ LinearMap.ker φ := fun k hk => LinearMap.mem_ker.mpr (hKill k hk x)
  let ψ := K.liftQ φ.rangeRestrict (fun k hk =>
    LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp (hle hk))))
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨r, hr⟩ := φ.surjective_rangeRestrict y
    exact ⟨K.mkQ r, hr⟩
  have hy : IsLinearlyCompact R (LinearMap.range φ) := hK.of_surjective ψ hψ
  rwa [← LinearMap.span_singleton_eq_range] at hy

/-- A coefficient quotient with compact cyclic modules gives relative compactness of each
section it acts on, provided all semisimple subquotients of that section are finite. -/
theorem relLC_of_mul_le_of_compact_quotient
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] {K A B : Ideal R} (hK : IsLinearlyCompact R (R ⧸ K))
    (hKill : K * A ≤ B)
    (hSF : ∀ (T : Submodule R (A ⧸ Submodule.comap A.subtype B)) (S : Submodule R T),
      IsSemisimpleModule R (T ⧸ S) → Module.Finite R (T ⧸ S)) :
    SerialInjectiveLC.RelLC B A := by
  apply relLC_of_quotient
  apply linearlyCompact_of_cyclic_of_finite_semisimple_sections _ hSF
  intro x
  refine cyclic_compact_of_quotient hK ?_ x
  intro k hk z
  induction z using Submodule.Quotient.induction_on with
  | H y =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hKill (Ideal.mul_mem_mul hk y.property)

/-- Compactness of the coefficient quotient and finiteness of semisimple sections finish the
residual argument after the finite hollow decomposition. -/
theorem linearlyCompact_of_hollowDecomposition [IsLocalRing R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] {D : Ideal R} (G : HollowDecomposition D)
    (C : ResidualClosure R) (hduo : P_84.left R) (hduo' : P_84.right R)
    (hDH : D ≤ commutatorIdeal R) (hDJ : D ≤ Ring.jacobson R)
    (hJ : C.closed (Ring.jacobson R))
    (hcJ : ∀ x : R, C.closed (Ideal.span {x} * Ring.jacobson R))
    (hAnn : ∀ x : R, (∀ y ∈ D, x * y = 0) → (∀ y ∈ D, y * x = 0))
    (hNormal : ∀ A : Ideal R, D * A = A * D)
    (hK : IsLinearlyCompact R (R ⧸ C.cl D)) (hSF : FiniteSemisimpleSections R R) :
    P_170.left R := by
  obtain ⟨n, hn⟩ := G.exists_cl_pow_le C hduo hduo' hDH hDJ hJ hcJ hAnn
  refine G.linearlyCompact_of_compact_sections C hduo hduo' hDH
    (G.cl_mul_le C hduo hduo' hDH hcJ) ?_
  intro B A hBA hAD
  refine relLC_of_pow_mul_le (K := C.cl D) ?_ n hBA
    ((Ideal.mul_mono hn le_rfl).trans ((hNormal A).le.trans hAD))
  intro B' A' _ h
  exact relLC_of_mul_le_of_compact_quotient hK h
    ((hSF.of_injective A'.subtype A'.subtype_injective).of_surjective _
      (Submodule.mkQ_surjective _))

end DartLean.T102199
