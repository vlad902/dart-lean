module

public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Pairing
public import DartLean.Slop.Regular.MatrixSemiregular
public import Mathlib.Algebra.Ring.Subring.Basic

@[expose] public section

/-! # Small subrings closed under finite witness requests -/

open Cardinal

namespace DartLean

universe u

variable {R : Type u} [Ring R]

private theorem mk_subring_closure_le (S : Set R) :
    #(Subring.closure S) ≤ max #S ℵ₀ := by
  let f : FreeRing S →+* R := FreeRing.lift Subtype.val
  have hle : Subring.closure S ≤ f.range := Subring.closure_le.mpr fun x hx =>
    ⟨FreeRing.of ⟨x, hx⟩, FreeRing.lift_of _ _⟩
  exact ((mk_le_mk_of_subset hle).trans (mk_range_le (f := f))).trans_eq (mk_freeRing S)

/-- Adjoining countably many specified witnesses for each finite list of coefficients
preserves the cardinal bound given by the larger of the initial cardinal and ℵ₀. -/
theorem exists_small_subring_closed (S : Set R) (F : ℕ → List R → R) :
    ∃ A : Subring R, S ⊆ A ∧ #A ≤ max #S ℵ₀ ∧
      ∀ n l, (∀ x ∈ l, x ∈ A) → F n l ∈ A := by
  classical
  let next (A : Subring R) : Subring R := Subring.closure
    ((A : Set R) ∪ Set.range (fun p : ULift.{u} ℕ × List A => F p.1.down (p.2.map Subtype.val)))
  have hnext (A : Subring R) : A ≤ next A := fun _ hx =>
    Subring.subset_closure (Set.mem_union_left _ hx)
  let stage : ℕ → Subring R := Nat.rec (Subring.closure S) fun _ A => next A
  have hmono : Monotone stage := monotone_nat_of_le_succ (fun n => hnext (stage n))
  let κ := max #S ℵ₀
  have hκ : ℵ₀ ≤ κ := le_max_right _ _
  have hbound (n : ℕ) : #↥(stage n) ≤ κ := by
    induction n with
    | zero => exact mk_subring_closure_le S
    | succ n ih =>
      apply (mk_subring_closure_le _).trans
      refine max_le ((mk_union_le _ _).trans ?_) hκ
      have hlist : #(List ↥(stage n)) ≤ κ := by
        let : Nonempty ↥(stage n) := ⟨⟨1, (stage n).one_mem⟩⟩
        rw [mk_list_eq_max_mk_aleph0]
        exact max_le ih hκ
      have hr : #(ULift.{u} ℕ × List ↥(stage n)) ≤ κ := by
        rw [mk_prod, mk_uLift, mk_nat, lift_aleph0, lift_id, lift_id, ← mul_eq_self hκ]
        exact mul_le_mul' hκ hlist
      exact ((add_le_add ih (mk_range_le.trans hr)).trans_eq (add_eq_self hκ))
  let A : Subring R := ⨆ n, stage n
  have hA : (A : Set R) = ⋃ n : ℕ, (SetLike.coe (stage n) : Set R) :=
    Subring.coe_iSup_of_directed hmono.directed_le
  have hmem {x : R} : x ∈ A ↔ ∃ n, x ∈ stage n := by
    change x ∈ (A : Set R) ↔ _
    rw [hA, Set.mem_iUnion]
    rfl
  refine ⟨A, fun x hx => hmem.mpr ⟨0, Subring.subset_closure hx⟩, ?_, ?_⟩
  · change #(A : Set R) ≤ κ
    rw [hA]
    have h := mk_iUnion_le_lift fun n => (SetLike.coe (stage n) : Set R)
    simp only [lift_uzero, mk_nat, lift_aleph0] at h
    exact h.trans ((mul_le_mul' hκ (ciSup_le' hbound)).trans_eq (mul_eq_self hκ))
  · intro j l hl
    have common (l : List R) (hl : ∀ x ∈ l, x ∈ A) :
        ∃ n, ∀ x ∈ l, x ∈ stage n := by
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons x l ih =>
        obtain ⟨i, hi⟩ := hmem.mp (hl x (List.mem_cons_self ..))
        obtain ⟨k, hk⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        refine ⟨max i k, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hmono (le_max_left _ _) hi
        · exact hmono (le_max_right _ _) (hk y hy)
    obtain ⟨n, hn⟩ := common l hl
    refine hmem.mpr ⟨n + 1, Subring.subset_closure (Set.mem_union_right _ ?_)⟩
    exact ⟨(⟨j⟩, l.attachWith (· ∈ stage n) hn), by
      change F j ((l.attachWith (· ∈ stage n) hn).map (fun x => x.val)) = F j l
      exact congrArg (F j) ((List.attachWith_map_val (f := id) hn).trans (List.map_id _))⟩

private def matrixCoefficients {m : ℕ} (X : Matrix (Fin m) (Fin m) R) : List R :=
  List.ofFn fun i => X (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

omit [Ring R] in
private theorem matrixCoefficients_injective (m : ℕ) :
    Function.Injective (matrixCoefficients (R := R) (m := m)) := by
  intro X Y h
  have he := List.ofFn_injective h
  ext i j
  simpa only [Equiv.symm_apply_apply] using congrFun he (finProdFinEquiv (i, j))

/-- The subring can be chosen to contain inner inverses of all its finite square matrices,
while also satisfying the prescribed finite witness requests. -/
theorem exists_small_subring_with_matrix_inverses (hreg : IsVonNeumannRegular R)
    (S : Set R) (F : ℕ → List R → R) :
    ∃ A : Subring R, S ⊆ A ∧ #A ≤ max #S ℵ₀ ∧
      (∀ n l, (∀ x ∈ l, x ∈ A) → F n l ∈ A) ∧
      ∀ m (X : Matrix (Fin m) (Fin m) R), (∀ i j, X i j ∈ A) →
        ∃ Y : Matrix (Fin m) (Fin m) R, (∀ i j, Y i j ∈ A) ∧ X * Y * X = X := by
  classical
  have inv (m : ℕ) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : ∃ Y, X * Y * X = X := by
    obtain ⟨Y, hY⟩ := isVonNeumannRegular_matrix hreg X
    exact ⟨Y, hY.symm⟩
  choose Y hY using inv
  let G (m : ℕ) (l : List R) (k : ℕ) : R :=
    if h : ∃ X : Matrix (Fin (m + 1)) (Fin (m + 1)) R, matrixCoefficients X = l then
      (matrixCoefficients (Y m h.choose)).getD k 0
    else 0
  let W (n : ℕ) (l : List R) : R :=
    if n.unpair.1 = 0 then F n.unpair.2 l else G (n.unpair.1 - 1) l n.unpair.2
  obtain ⟨A, hS, hcard, hW⟩ := exists_small_subring_closed S W
  refine ⟨A, hS, hcard, ?_, ?_⟩
  · intro j l hl
    simpa [W, Nat.unpair_pair] using hW (Nat.pair 0 j) l hl
  · intro m X hX
    cases m with
    | zero =>
      exact ⟨0, fun i => i.elim0, Subsingleton.elim _ _⟩
    | succ m =>
      refine ⟨Y m X, fun i j => ?_, hY m X⟩
      have hl (x : R) (hx : x ∈ matrixCoefficients X) : x ∈ A := by
        obtain ⟨k, rfl⟩ := (List.mem_ofFn' (f := _) x).mp hx
        exact hX _ _
      let k := finProdFinEquiv (i, j)
      have h := hW (Nat.pair (m + 1) k.val) _ hl
      have hex : ∃ Z : Matrix (Fin (m + 1)) (Fin (m + 1)) R,
          matrixCoefficients Z = matrixCoefficients X := ⟨X, rfl⟩
      have he := matrixCoefficients_injective _ hex.choose_spec
      simp only [W, Nat.unpair_pair, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h
      dsimp only [G] at h
      rw [dite_eq_left hex, he] at h
      change (List.ofFn _).getD k.val 0 ∈ A at h
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left k.isLt] at h
      have hk : (⟨k.val, k.isLt⟩ : Fin ((m + 1) * (m + 1))) = k := Fin.eta _ _
      simpa only [hk, k, Option.getD_some, Equiv.symm_apply_apply] using h

omit [Ring R] in
/-- Well-founded choice of columns with arbitrarily many bundles per column. At each choice
the available coefficients include every earlier column and every earlier bundle in the
current column. Countably many bundles per earlier column preserve the strict bound. -/
theorem exists_column_bundles {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) {s : ℕ}
    (P : Set R → (Fin s → R) → Prop)
    (hex : ∀ S : Set R, max #S ℵ₀ < μ → ∃ U, P S U) :
    let ι := μ.ord.ToType
    ∃ U : ι → ℕ → Fin s → R, ∀ a n,
      P {x | ∃ b m j, (b < a ∨ (b = a ∧ m < n)) ∧ U b m j = x} (U a n) := by
  classical
  let ι := μ.ord.ToType
  let lex := Prod.Lex (fun a b : ι => a < b) (fun n m : ℕ => n < m)
  have wf : WellFounded lex := wellFounded_lt.prod_lex wellFounded_lt
  let Prev (p : ι × ℕ) := {q // lex q p}
  have before (a : ι) : #(Set.Iio a) < μ := by
    have hc : #ι = μ := mk_ord_toType _
    have h := mk_Iio_lt a (by rw [hc, Ordinal.type_toType])
    rwa [hc] at h
  have bound (p : ι × ℕ) : #(Prev p × ULift.{u} (Fin s)) ≤ max #(Set.Iio p.1) ℵ₀ := by
    let κ := max #(Set.Iio p.1) ℵ₀
    have hκ : ℵ₀ ≤ κ := le_max_right _ _
    let F (i : Prev p × ULift.{u} (Fin s)) :
        Option (Set.Iio p.1) × ULift.{u} ℕ × ULift.{u} (Fin s) :=
      (if h : i.1.val.1 < p.1 then some ⟨i.1.val.1, h⟩ else none, ⟨i.1.val.2⟩, i.2)
    have hle (q : Prev p) : q.val.1 ≤ p.1 := by
      obtain ⟨q, hq⟩ := q
      cases hq with
      | left m n h => exact h.le
      | right => exact le_rfl
    have hF : Function.Injective F := by
      intro x y he
      have hfst := congrArg Prod.fst he
      have hsnd := congrArg Prod.snd he
      have h₁ : x.1.val.1 = y.1.val.1 := by
        change (if h : x.1.val.1 < p.1 then some (⟨x.1.val.1, h⟩ : Set.Iio p.1) else none) =
          (if h : y.1.val.1 < p.1 then some (⟨y.1.val.1, h⟩ : Set.Iio p.1) else none) at hfst
        by_cases hx : x.1.val.1 < p.1 <;> by_cases hy : y.1.val.1 < p.1
        · rw [dite_eq_left hx, dite_eq_left hy] at hfst
          exact congrArg Subtype.val (Option.some_inj.mp hfst)
        · simp [hx, hy] at hfst
        · simp [hx, hy] at hfst
        · exact ((hle x.1).antisymm (not_lt.mp hx)).trans ((hle y.1).antisymm (not_lt.mp hy)).symm
      exact Prod.ext (Subtype.ext (Prod.ext h₁ (congrArg (fun z => z.1.down) hsnd)))
        (congrArg (fun z : ULift.{u} ℕ × ULift.{u} (Fin s) => z.2) hsnd)
    apply (mk_le_of_injective hF).trans
    have ho : #(Option (Set.Iio p.1)) ≤ κ := by
      rw [mk_option, ← add_eq_self hκ]
      exact add_le_add (le_max_left _ _) (one_le_aleph0.trans hκ)
    have hn : #(ULift.{u} ℕ) ≤ κ := by simpa using hκ
    have hs' : #(ULift.{u} (Fin s)) ≤ κ := by
      rw [mk_uLift, mk_fintype, Fintype.card_fin, lift_natCast]
      exact natCast_le_aleph0.trans hκ
    calc
      _ = #(Option (Set.Iio p.1)) * (#(ULift.{u} ℕ) * #(ULift.{u} (Fin s))) := by simp
      _ ≤ κ * (κ * κ) := mul_le_mul' ho (mul_le_mul' hn hs')
      _ = κ := by simp only [mul_eq_self hκ]
  let coefficients (p : ι × ℕ) (previous : (q : ι × ℕ) → lex q p → Fin s → R) : Set R :=
    Set.range (fun i : Prev p × ULift.{u} (Fin s) => previous i.1.val i.1.property i.2.down)
  have hsmall (p : ι × ℕ) (previous : (q : ι × ℕ) → lex q p → Fin s → R) :
      max #(coefficients p previous) ℵ₀ < μ :=
    max_lt ((mk_range_le.trans (bound p)).trans_lt (max_lt (before _) hμ)) hμ
  let step (p : ι × ℕ) (previous : (q : ι × ℕ) → lex q p → Fin s → R) : Fin s → R :=
    (hex (coefficients p previous) (hsmall p previous)).choose
  let U := wf.fix step
  refine ⟨fun a n => U (a, n), fun a n => ?_⟩
  have hp := (hex (coefficients (a, n) (fun q _ => U q)) (hsmall (a, n) (fun q _ => U q))).choose_spec
  change P (coefficients (a, n) (fun q _ => U q)) (step (a, n) (fun q _ => U q)) at hp
  have hcoeff : coefficients (a, n) (fun q _ => U q) =
      {x | ∃ b m j, (b < a ∨ (b = a ∧ m < n)) ∧ U (b, m) j = x} := by
    ext x
    constructor
    · rintro ⟨⟨⟨⟨b, m⟩, hb⟩, j⟩, rfl⟩
      refine ⟨b, m, j.down, ?_, rfl⟩
      cases hb with
      | left m n h => exact Or.inl h
      | right _ h => exact Or.inr ⟨rfl, h⟩
    · rintro ⟨b, m, j, h, rfl⟩
      rcases h with h | ⟨heq, h⟩
      · have hb : Prod.Lex (fun x y : ι => x < y) (fun x y : ℕ => x < y) (b, m) (a, n) :=
          Prod.Lex.left m n h
        exact ⟨⟨⟨(b, m), hb⟩, ⟨j⟩⟩, rfl⟩
      · subst b
        have hb : Prod.Lex (fun x y : ι => x < y) (fun x y : ℕ => x < y) (a, m) (a, n) :=
          Prod.Lex.right a h
        exact ⟨⟨⟨(a, m), hb⟩, ⟨j⟩⟩, rfl⟩
  rw [hcoeff, ← wf.fix_eq step (a, n)] at hp
  exact hp

end DartLean
