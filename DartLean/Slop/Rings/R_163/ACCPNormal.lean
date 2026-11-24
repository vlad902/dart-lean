module

public import DartLean.Slop.Rings.R_163.Words
public import Mathlib.Algebra.Ring.GeomSum
public import DartLean.Slop.ChainConditions.FirPanACC
public import DartLean.Slop.FreeAlgebra.FreeAlgebraFir
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace DartLean.R163ACCP

/-! # Word length and tower positions in the McCoy ring

The normal-form action preserves both length and the positions of tower letters.
We record this through the list of letters after forgetting all base labels.
-/

/-- A label invariant under the nonmonomial relations. -/
def positionLabel (mark : Let163 → Bool) : Let163 → Bool
  | .g _ => false
  | .x n S => mark (.x n S)
  | .y n S => mark (.y n S)

/-- The positions of marked towers in a word. -/
def positions (mark : Let163 → Bool) (w : List Let163) : List Bool :=
  w.map (positionLabel mark)

@[simp] lemma positionLabel_g (mark : Let163 → Bool) (g : Gen163) :
    positionLabel mark (.g g) = false := rfl

@[simp] lemma positions_length (mark : Let163 → Bool) (w : List Let163) :
    (positions mark w).length = w.length := by simp [positions]

lemma rho_rep (u : Let163) : rho163 (rep163 u) = actL163 u := by
  cases u with
  | g g => exact rho163_v163 ⟨0, g⟩
  | x n S => exact rho163_v163 (vx S)
  | y n S => exact rho163_v163 (vy S)

lemma act_mem_positions (mark : Let163 → Bool) (u : Let163) (w : List Let163) :
    act163 u w ∈ wordsSat163 (fun w' => positions mark w' = positions mark (u :: w)) := by
  cases w with
  | nil => exact e163_mem_wordsSat163 rfl
  | cons h t =>
    by_cases hk : kill163 u h
    · rw [act163_cons_of_kill _ hk]
      exact zero_mem _
    · rw [act163_cons_of_not_kill _ hk]
      refine add_mem (e163_mem_wordsSat163 rfl) ?_
      unfold corr163
      split
      · exact Submodule.sum_mem _ fun _ _ => e163_mem_wordsSat163 rfl
      · exact add_mem (Submodule.sum_mem _ fun _ _ => e163_mem_wordsSat163 rfl)
          (Submodule.sum_mem _ fun _ _ => e163_mem_wordsSat163 rfl)
      · exact Submodule.sum_mem _ fun _ _ => e163_mem_wordsSat163 rfl
      · exact zero_mem _

lemma rho_word_mem_positions (mark : Let163 → Bool) (u : List Let163)
    {s : List Bool} {v : V163}
    (hv : v ∈ wordsSat163 (fun w => positions mark w = s)) :
    rho163 (word163 u) v ∈ wordsSat163 (fun w => positions mark w = positions mark u ++ s) := by
  induction u with
  | nil => simpa [positions] using hv
  | cons a u ih =>
    rw [word163_cons, map_mul, mul_apply_eq_comp, rho_rep]
    refine wordsSat163_induction (C := fun v =>
      actL163 a v ∈ wordsSat163 (fun w => positions mark w = positions mark (a :: u) ++ s))
      (by simp) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) ?_ ih
    intro w hw
    rw [actL163_e163]
    refine wordsSat163_mono (fun w' hw' => ?_) (act_mem_positions mark a w)
    rw [hw']
    simpa [positions] using congrArg (positionLabel mark a :: ·) hw

lemma rho_word_basis_mem_positions (mark : Let163 → Bool) (u v : List Let163) :
    rho163 (word163 u) (e163 v) ∈
      wordsSat163 (fun w => positions mark w = positions mark u ++ positions mark v) :=
  rho_word_mem_positions mark u (e163_mem_wordsSat163 rfl)

lemma rho_word_basis_positions_of_ne_zero (mark : Let163 → Bool)
    (u v w : List Let163) (h : rho163 (word163 u) (e163 v) w ≠ 0) :
    positions mark w = positions mark u ++ positions mark v :=
  (Finsupp.mem_supported _ _).1 (rho_word_basis_mem_positions mark u v)
    (Finsupp.mem_support_iff.2 h)

/-- Left action of the ring element represented by a vector. -/
noncomputable def product : V163 →ₗ[ZMod 2] V163 →ₗ[ZMod 2] V163 :=
  rho163.toLinearMap.comp sec163

@[simp] lemma product_basis (u v : List Let163) :
    product (e163 u) (e163 v) = rho163 (word163 u) (e163 v) := by
  simp [product]

lemma product_mem_words {P Q T : List Let163 → Prop}
    (hT : ∀ u v w, P u → Q v → rho163 (word163 u) (e163 v) w ≠ 0 → T w)
    {x y : V163} (hx : x ∈ wordsSat163 P) (hy : y ∈ wordsSat163 Q) :
    product x y ∈ wordsSat163 T := by
  refine wordsSat163_induction (C := fun x => product x y ∈ wordsSat163 T) (by simp)
    (fun x x' h h' => by simpa only [map_add, LinearMap.add_apply] using add_mem h h')
    (fun c x h => by simpa only [map_smul, LinearMap.smul_apply] using Submodule.smul_mem _ c h)
    ?_ hx
  intro u hu
  refine wordsSat163_induction (C := fun y => product (e163 u) y ∈ wordsSat163 T) (by simp)
    (fun y y' h h' => by simpa only [map_add] using add_mem h h')
    (fun c y h => by simpa only [map_smul] using Submodule.smul_mem _ c h)
    ?_ hy
  intro v hv
  rw [product_basis]
  exact (Finsupp.mem_supported _ _).2 fun w hw =>
    hT u v w hu hv (Finsupp.mem_support_iff.1 hw)

/-- The word-length filtration is multiplicative. -/
theorem product_length_ge {p q : ℕ} {x y : V163}
    (hx : x ∈ wordsSat163 (fun w => p ≤ w.length))
    (hy : y ∈ wordsSat163 (fun w => q ≤ w.length)) :
    product x y ∈ wordsSat163 (fun w => p + q ≤ w.length) := by
  refine product_mem_words (fun u v w hu hv h => ?_) hx hy
  have he := congrArg List.length (rho_word_basis_positions_of_ne_zero (fun _ => false) u v w h)
  simp only [positions_length, List.length_append] at he
  rw [he]
  exact Nat.add_le_add hu hv

@[simp] lemma product_Phi (r s : R_163) : product (Phi163 r) (Phi163 s) = Phi163 (r * s) := by
  change rho163 (sec163 (Phi163 r)) (Phi163 s) = Phi163 (r * s)
  rw [sec163_Phi163]
  simp only [Phi163, map_mul, mul_apply_eq_comp]

/-- A coefficient projection on words. -/
noncomputable def select (P : List Let163 → Prop) : V163 →ₗ[ZMod 2] V163 := by
  classical
  refine { toFun := Finsupp.filter P, map_add' := fun _ _ => Finsupp.filter_add, map_smul' := ?_ }
  intro c v
  ext w
  by_cases hw : P w <;> simp [hw]

lemma select_apply (P : List Let163 → Prop) (v : V163) (w : List Let163) :
    select P v w = @ite _ (P w) (Classical.propDecidable _) (v w) 0 := by
  classical
  rfl

lemma select_mem (P : List Let163 → Prop) (v : V163) : select P v ∈ wordsSat163 P := by
  classical
  rw [Finsupp.mem_supported']
  intro w hw
  change ¬ P w at hw
  simp [select_apply, hw]

lemma select_eq_self {P : List Let163 → Prop} {v : V163} (hv : v ∈ wordsSat163 P) :
    select P v = v := by
  classical
  ext w
  by_cases hw : P w
  · simp [select_apply, hw]
  · simp [select_apply, hw, (Finsupp.mem_supported' _ _).1 hv _ hw]

lemma select_eq_zero {P : List Let163 → Prop} {v : V163}
    (hv : v ∈ wordsSat163 (fun w => ¬ P w)) : select P v = 0 := by
  classical
  ext w
  by_cases hw : P w
  · simp [select_apply, hw, (Finsupp.mem_supported' _ _).1 hv _ (not_not_intro hw)]
  · simp [select_apply, hw]

lemma select_mem_of_mem {P Q : List Let163 → Prop} {v : V163} (hv : v ∈ wordsSat163 Q) :
    select P v ∈ wordsSat163 (fun w => P w ∧ Q w) := by
  classical
  rw [Finsupp.mem_supported']
  intro w hw
  by_cases hp : P w
  · simp [select_apply, hp, (Finsupp.mem_supported' _ _).1 hv _ (fun hq => hw ⟨hp, hq⟩)]
  · simp [select_apply, hp]

/-- A cut in the output of a product can be moved to either input whenever
the product's position data makes those two cuts agree. -/
lemma select_product {P Q P' Q' T : List Let163 → Prop}
    (hT : ∀ u v w, P u → Q v → rho163 (word163 u) (e163 v) w ≠ 0 →
      (T w ↔ P' u ∧ Q' v)) {x y : V163}
    (hx : x ∈ wordsSat163 P) (hy : y ∈ wordsSat163 Q) :
    select T (product x y) = product (select P' x) (select Q' y) := by
  classical
  refine wordsSat163_induction (C := fun x =>
    select T (product x y) = product (select P' x) (select Q' y))
    (by simp) (fun x x' h h' => by simp only [map_add, LinearMap.add_apply, h, h'])
    (fun c x h => by simp only [map_smul, LinearMap.smul_apply, h]) ?_ hx
  intro u hu
  refine wordsSat163_induction (C := fun y =>
    select T (product (e163 u) y) = product (select P' (e163 u)) (select Q' y))
    (by simp) (fun y y' h h' => by simp only [map_add, h, h'])
    (fun c y h => by simp only [map_smul, h]) ?_ hy
  intro v hv
  have hcut (A : List Let163 → Prop) (a : List Let163) :
      select A (e163 a) = if A a then e163 a else 0 := by
    change Finsupp.filter A (Finsupp.single a 1) = _
    by_cases ha : A a
    · rw [Finsupp.filter_single_of_pos A ha, ite_eq_left ha]
    · rw [Finsupp.filter_single_of_neg A ha, ite_eq_right ha]
  rw [hcut, hcut, product_basis]
  ext w
  by_cases hw : rho163 (word163 u) (e163 v) w = 0
  · by_cases hp : P' u <;> by_cases hq : Q' v <;> simp [select_apply, hp, hq, hw]
  · rw [select_apply, hT u v w hu hv hw]
    by_cases hp : P' u <;> by_cases hq : Q' v <;> simp [hp, hq]

lemma select_product_left {P Q P' T : List Let163 → Prop}
    (hT : ∀ u v w, P u → Q v → rho163 (word163 u) (e163 v) w ≠ 0 →
      (T w ↔ P' u)) {x y : V163}
    (hx : x ∈ wordsSat163 P) (hy : y ∈ wordsSat163 Q) :
    select T (product x y) = product (select P' x) y := by
  rw [select_product (P' := P') (Q' := fun _ => True)
    (fun u v w hu hv hw => by simp [hT u v w hu hv hw]) hx hy,
    select_eq_self (wordsSat163_mono (fun _ _ => trivial) hy)]

lemma select_product_right {P Q Q' T : List Let163 → Prop}
    (hT : ∀ u v w, P u → Q v → rho163 (word163 u) (e163 v) w ≠ 0 →
      (T w ↔ Q' v)) {x y : V163}
    (hx : x ∈ wordsSat163 P) (hy : y ∈ wordsSat163 Q) :
    select T (product x y) = product x (select Q' y) := by
  rw [select_product (P' := fun _ => True) (Q' := Q')
    (fun u v w hu hv hw => by simp [hT u v w hu hv hw]) hx hy,
    select_eq_self (wordsSat163_mono (fun _ _ => trivial) hx)]

lemma all_words (v : V163) : v ∈ wordsSat163 (fun _ => True) := by
  rw [Finsupp.mem_supported]
  exact fun _ _ => trivial

lemma Phi_act (x : V163) : Phi163 (sec163 x) = product x (e163 []) := rfl

lemma Phi_select (P : List Bool → Prop) (mark : Let163 → Bool) (r : R_163) :
    Phi163 (sec163 (select (fun w => P (positions mark w)) (Phi163 r))) =
      select (fun w => P (positions mark w)) (Phi163 r) := by
  have he := select_product_left (P := fun _ => True) (Q := fun w => w = [])
    (P' := fun w => P (positions mark w)) (T := fun w => P (positions mark w))
    (fun u v w _ hv h => by
      subst v
      rw [rho_word_basis_positions_of_ne_zero mark _ _ _ h]
      simp [positions])
    (all_words (Phi163 r)) (e163_mem_wordsSat163 rfl)
  rw [← Phi_act, sec163_Phi163, ← Phi_act] at he
  exact he.symm

end DartLean.R163ACCP

end

@[expose] public section

namespace DartLean.R163ACCP

/-! # Finite tower reduction for principal ideal chains

The tower retraction preserves the principal ideals in a chain once its
cofactors have constant term one. Both descent calculations use finite
geometric sums and coefficient cuts, so no completion is needed.
-/

variable (mark : Let163 → Bool)

/-- Restrict the word coefficients according to their tower positions. -/
noncomputable def cut (P : List Bool → Prop) (x : R_163) : R_163 :=
  sec163 (select (fun w => P (positions mark w)) (Phi163 x))

lemma Phi_cut (P : List Bool → Prop) (x : R_163) :
    Phi163 (cut mark P x) = select (fun w => P (positions mark w)) (Phi163 x) :=
  Phi_select P mark x

def InPositions (P : List Bool → Prop) (x : R_163) : Prop :=
  Phi163 x ∈ wordsSat163 (fun w => P (positions mark w))

lemma Phi_add (x y : R_163) : Phi163 (x + y) = Phi163 x + Phi163 y := by
  simp [Phi163]

lemma Phi_sub (x y : R_163) : Phi163 (x - y) = Phi163 x - Phi163 y := by
  simp [Phi163]

lemma Phi_one : Phi163 1 = e163 [] := by simp [Phi163]

lemma Phi_inj : Function.Injective Phi163 :=
  Function.LeftInverse.injective sec163_Phi163

lemma cut_sub (P : List Bool → Prop) (x y : R_163) :
    cut mark P (x - y) = cut mark P x - cut mark P y := by
  simp [cut, Phi_sub]

lemma cut_has (P : List Bool → Prop) (x : R_163) :
    InPositions mark P (cut mark P x) := by
  rw [InPositions, Phi_cut]
  exact select_mem _ _

lemma cut_of_has {P : List Bool → Prop} {x : R_163} (h : InPositions mark P x) :
    cut mark P x = x := by
  apply Phi_inj
  rw [Phi_cut, select_eq_self h]

lemma cut_of_excludes {P : List Bool → Prop} {x : R_163}
    (h : InPositions mark (fun l => ¬ P l) x) : cut mark P x = 0 := by
  apply Phi_inj
  rw [Phi_cut, Phi163_zero, select_eq_zero h]

lemma positions_of_cut_sub (P : List Bool → Prop) (x : R_163) :
    InPositions mark (fun l => ¬ P l) (x - cut mark P x) := by
  classical
  rw [InPositions, Finsupp.mem_supported', Phi_sub, Phi_cut]
  intro w hw
  have hp : P (positions mark w) := not_not.mp hw
  simp [select_apply, hp]

lemma positions_mono {P Q : List Bool → Prop} (h : ∀ l, P l → Q l) {x : R_163}
    (hx : InPositions mark P x) : InPositions mark Q x :=
  wordsSat163_mono (fun _ hw => h _ hw) hx

lemma positions_mul {P Q T : List Bool → Prop} {x y : R_163}
    (h : ∀ u v, P u → Q v → T (u ++ v))
    (hx : InPositions mark P x) (hy : InPositions mark Q y) :
    InPositions mark T (x * y) := by
  rw [InPositions, ← product_Phi]
  refine product_mem_words (fun u v w hu hv hw => ?_) hx hy
  rw [rho_word_basis_positions_of_ne_zero mark _ _ _ hw]
  exact h _ _ hu hv

lemma cut_mul {P Q P' Q' T : List Bool → Prop} {x y : R_163}
    (h : ∀ u v, P u → Q v → (T (u ++ v) ↔ P' u ∧ Q' v))
    (hx : InPositions mark P x) (hy : InPositions mark Q y) :
    cut mark T (x * y) = cut mark P' x * cut mark Q' y := by
  apply Phi_inj
  rw [Phi_cut, ← product_Phi, ← product_Phi, Phi_cut, Phi_cut]
  refine select_product (P := fun w => P (positions mark w)) (Q := fun w => Q (positions mark w))
    (fun u v w hu hv hw => ?_) hx hy
  rw [rho_word_basis_positions_of_ne_zero mark _ _ _ hw]
  exact h _ _ hu hv

lemma positions_all (x : R_163) : InPositions mark (fun _ => True) x :=
  all_words _

lemma positions_and {P Q : List Bool → Prop} {x : R_163}
    (hP : InPositions mark P x) (hQ : InPositions mark Q x) :
    InPositions mark (fun l => P l ∧ Q l) x := by
  rw [InPositions, Finsupp.mem_supported] at *
  exact fun w hw => ⟨hP hw, hQ hw⟩

lemma positions_zero (P : List Bool → Prop) : InPositions mark P 0 := by
  rw [InPositions, Phi163_zero]
  exact zero_mem _

lemma positions_add {P : List Bool → Prop} {x y : R_163}
    (hx : InPositions mark P x) (hy : InPositions mark P y) : InPositions mark P (x + y) := by
  rw [InPositions, Phi_add]
  exact add_mem hx hy

lemma positions_sub {P : List Bool → Prop} {x y : R_163}
    (hx : InPositions mark P x) (hy : InPositions mark P y) : InPositions mark P (x - y) := by
  rw [InPositions, Phi_sub]
  exact sub_mem hx hy

lemma positions_neg {P : List Bool → Prop} {x : R_163}
    (hx : InPositions mark P x) : InPositions mark P (-x) := by
  rw [← zero_sub]
  exact positions_sub mark (positions_zero mark _) hx

lemma positions_one {P : List Bool → Prop} (h : P []) : InPositions mark P 1 := by
  rw [InPositions, Phi_one]
  exact e163_mem_wordsSat163 h

lemma positions_sum {ι : Type*} (s : Finset ι) {P : List Bool → Prop} (f : ι → R_163)
    (h : ∀ i ∈ s, InPositions mark P (f i)) : InPositions mark P (∑ i ∈ s, f i) := by
  rw [InPositions, Phi163_sum]
  exact Submodule.sum_mem _ h

/-- The words with no marked tower. -/
def Clear (l : List Bool) : Prop := true ∉ l

/-- The initial window meets a marker. -/
def First (n : ℕ) (l : List Bool) : Prop := true ∈ l.take n

/-- The word has a marker and its last marker lies in the initial window. -/
def Last (n : ℕ) (l : List Bool) : Prop := true ∈ l ∧ true ∉ l.drop n

noncomputable def retract (x : R_163) : R_163 := cut mark Clear x

lemma retract_mul (x y : R_163) : retract mark (x * y) = retract mark x * retract mark y := by
  exact cut_mul mark (by simp [Clear]) (positions_all mark x) (positions_all mark y)

lemma retract_one : retract mark 1 = 1 :=
  cut_of_has mark (positions_one mark (by simp [Clear]))

lemma retract_clear (x : R_163) : InPositions mark Clear (retract mark x) :=
  cut_has mark Clear x

lemma retract_of_clear {x : R_163} (hx : InPositions mark Clear x) : retract mark x = x :=
  cut_of_has mark hx

lemma cut_same_constant (P : List Bool → Prop) (h : P []) (x : R_163) :
    Phi163 (cut mark P x) [] = Phi163 x [] := by
  rw [Phi_cut]
  simp [select_apply, positions, h]

lemma positive_length_of_constant_zero {x : R_163} (h : Phi163 x [] = 0) :
    InPositions mark (fun l => 1 ≤ l.length) x := by
  rw [InPositions, Finsupp.mem_supported']
  intro w hw
  change ¬ 1 ≤ (positions mark w).length at hw
  simp only [positions_length] at hw
  cases w with
  | nil => exact h
  | cons a w => simp at hw

lemma positions_pow_length {x : R_163}
    (h : InPositions mark (fun l => 1 ≤ l.length) x) (n : ℕ) :
    InPositions mark (fun l => n ≤ l.length) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact positions_one mark (by simp)
  | succ n ih =>
    rw [pow_succ]
    apply positions_mul mark _ ih h
    intro u v hu hv
    simpa using Nat.add_le_add hu hv

lemma positions_pow_clear {x : R_163} (h : InPositions mark Clear x) (n : ℕ) :
    InPositions mark Clear (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact positions_one mark (by simp [Clear])
  | succ n ih =>
    rw [pow_succ]
    exact positions_mul mark (by simp only [Clear, List.mem_append, not_or]; exact fun _ _ hu hv => ⟨hu, hv⟩) ih h

lemma first_append_of_marked (n : ℕ) {u v : List Bool} (hu : ¬ Clear u) :
    First n (u ++ v) ↔ First n u := by
  by_cases h : n ≤ u.length
  · rw [First, First, List.take_append_of_le_length h]
  · simp only [Clear, not_not] at hu
    have hn : u.length ≤ n := by omega
    unfold First
    rw [List.take_append, List.take_of_length_le hn]
    simp [hu]

lemma last_append_of_clear (n : ℕ) (u : List Bool) {v : List Bool} (hv : Clear v) :
    Last n (u ++ v) ↔ Last n u := by
  unfold Last
  rw [List.mem_append, or_iff_left hv, List.drop_append, List.mem_append,
    or_iff_left (fun h => hv (List.drop_subset _ _ h))]

lemma first_excludes_clear_prefix (n : ℕ) {u v : List Bool}
    (hu : n ≤ u.length) (hc : Clear u) : ¬ First n (u ++ v) := by
  rw [First, List.take_append_of_le_length hu]
  exact fun h => hc (List.take_subset _ _ h)

lemma last_excludes_long_prefix (n : ℕ) {u v : List Bool}
    (hu : n ≤ u.length) (hv : ¬ Clear v) : ¬ Last n (u ++ v) := by
  simp only [Clear, not_not] at hv
  intro h
  apply h.2
  rw [List.drop_append_of_le_length hu]
  exact List.mem_append_right _ hv

lemma exists_length_bound (x : R_163) :
    ∃ n, InPositions mark (fun l => l.length ≤ n) x := by
  classical
  refine ⟨(Phi163 x).support.sup List.length, ?_⟩
  rw [InPositions, Finsupp.mem_supported]
  intro w hw
  change (positions mark w).length ≤ _
  rw [positions_length]
  exact Finset.le_sup (f := List.length) hw

/-- A normalized divisor of an element without marked towers generates the
same left principal ideal as its projection. -/
theorem exists_mul_retract_eq_and_eq_mul {f r g : R_163}
    (hfg : f = r * g) (hf : InPositions mark Clear f)
    (hr : Phi163 r [] = 1) :
    (∃ a, a * g = retract mark g) ∧ ∃ a, a * retract mark g = g := by
  classical
  let s := retract mark r
  let h := retract mark g
  have hsh : f = s * h := by
    rw [← retract_of_clear mark hf, hfg, retract_mul]
  have hsc : InPositions mark Clear s := retract_clear mark _
  have hhc : InPositions mark Clear h := retract_clear mark _
  have hrs : InPositions mark (fun l => ¬ Clear l) (r - s) := positions_of_cut_sub mark Clear r
  have hgh : InPositions mark (fun l => ¬ Clear l) (g - h) := positions_of_cut_sub mark Clear g
  have hhg := positions_neg mark hgh
  rw [neg_sub] at hhg
  obtain ⟨k, hk⟩ := exists_length_bound mark g
  have hhb : InPositions mark (fun l => l.length ≤ k) h := by
    unfold h retract cut InPositions at *
    rw [Phi_select]
    exact wordsSat163_mono (fun _ hw => hw.2) (select_mem_of_mem hk)
  have hb := positions_sub mark hhb hk
  have hb' := positions_sub mark hk hhb
  let n := k + 1
  have hfirst : InPositions mark (First n) (h - g) := positions_mono mark (P := fun l =>
    ¬ Clear l ∧ l.length ≤ k) (fun l hl => by
    have hn : l.length ≤ n := by dsimp [n]; omega
    simpa only [First, List.take_of_length_le hn, Clear, not_not] using hl.1) (positions_and mark hhg hb)
  have hlast : InPositions mark (Last n) (g - h) := positions_mono mark (P := fun l =>
    ¬ Clear l ∧ l.length ≤ k) (fun l hl => by
    have hn : l.length ≤ n := by dsimp [n]; omega
    simpa only [Last, List.drop_of_length_le hn, List.not_mem_nil, not_false_eq_true, and_true, Clear, not_not]
      using hl.1) (positions_and mark hgh hb')
  constructor
  · let e := 1 - s
    let G := ∑ i ∈ Finset.range n, e ^ i
    have he₀ : Phi163 e [] = 0 := by
      simp [e, s, retract, Phi_sub, Phi_one, cut_same_constant mark Clear (by simp [Clear]), hr]
    have hec : InPositions mark Clear e := positions_sub mark (positions_one mark (by simp [Clear])) hsc
    have hGc : InPositions mark Clear G :=
      positions_sum mark _ _ fun i _ => positions_pow_clear mark hec i
    have hm : InPositions mark (fun l => ¬ Clear l) (G * (r - s)) :=
      positions_mul mark (by intro u v _ hv; exact fun h => hv (fun hv' => h (List.mem_append_right u hv'))) hGc hrs
    have hGs : G * s = 1 - e ^ n := by
      convert geom_sum_mul_neg e n using 1; simp [G, e]
    have heN : InPositions mark (fun l => ¬ First n l) (e ^ n * (h - g)) :=
      positions_mul mark (fun _ _ hu _ => first_excludes_clear_prefix n hu.1 hu.2)
        (positions_and mark (positions_pow_length mark (positive_length_of_constant_zero mark he₀) n)
          (positions_pow_clear mark hec n)) (positions_all mark _)
    have heq : (G * (r - s)) * g = (h - g) - e ^ n * (h - g) := by
      rw [mul_assoc, sub_mul, ← hfg, hsh, ← mul_sub, ← mul_assoc, hGs, sub_mul, one_mul]
    have hh := congrArg (cut mark (First n)) heq
    rw [cut_mul mark (P' := First n) (Q' := fun _ => True)
      (fun _ _ hu _ => by simp [first_append_of_marked n hu]) hm (positions_all mark _),
      cut_of_has mark (positions_all mark _), cut_sub, cut_of_has mark hfirst,
      cut_of_excludes mark heN, sub_zero] at hh
    exact ⟨1 + cut mark (First n) (G * (r - s)), by rw [add_mul, one_mul, hh]; abel⟩
  · let d := 1 - r
    let G := ∑ i ∈ Finset.range n, d ^ i
    have hd₀ : Phi163 d [] = 0 := by simp [d, Phi_sub, Phi_one, hr]
    have hGr : G * r = 1 - d ^ n := by
      convert geom_sum_mul_neg d n using 1; simp [G, d]
    have hdN : InPositions mark (fun l => ¬ Last n l) (d ^ n * (g - h)) :=
      positions_mul mark (fun _ _ => last_excludes_long_prefix n)
        (positions_pow_length mark (positive_length_of_constant_zero mark hd₀) n) hgh
    have heq : (G * (s - r)) * h = (g - h) - d ^ n * (g - h) := by
      rw [mul_assoc, sub_mul, ← hsh, hfg, ← mul_sub, ← mul_assoc, hGr, sub_mul, one_mul]
    have hh := congrArg (cut mark (Last n)) heq
    rw [cut_mul mark (P' := Last n) (Q' := fun _ => True)
      (fun _ _ _ hv => by simp [last_append_of_clear n _ hv]) (positions_all mark _) hhc,
      cut_of_has mark (positions_all mark _), cut_sub, cut_of_has mark hlast,
      cut_of_excludes mark hdN, sub_zero] at hh
    exact ⟨1 + cut mark (Last n) (G * (s - r)), by rw [add_mul, one_mul, hh]; abel⟩

/-- Finite set of letters visible in the word coordinates of an element. -/
noncomputable def visibleLetters (x : R_163) : Finset Let163 := by
  classical
  exact (Phi163 x).support.biUnion List.toFinset

noncomputable def discard (S : Finset Let163) (a : Let163) : Bool := by
  classical
  exact decide (a ∉ S)

lemma initial_clear (x : R_163) : InPositions (discard (visibleLetters x)) Clear x := by
  classical
  rw [InPositions, Finsupp.mem_supported]
  intro w hw
  change true ∉ positions (discard (visibleLetters x)) w
  rintro hm
  obtain ⟨a, ha, hae⟩ := List.mem_map.1 hm
  have hVisible : a ∈ visibleLetters x := by
    rw [visibleLetters, Finset.mem_biUnion]
    exact ⟨w, hw, List.mem_toFinset.2 ha⟩
  cases a <;> simp [positionLabel, discard, hVisible] at hae

end DartLean.R163ACCP

end

@[expose] public section

namespace DartLean.R163ACCP

/-! # Irreducible words in the McCoy ring

The faithful regular representation has support precisely on the words
avoiding the leading quadratic pairs.
-/

def leading : Let163 → Let163 → Prop
  | .g (.a 0), .g (.c _) => True
  | .g (.a 0), .g (.d _) => True
  | .g (.b 0), .g (.d _) => True
  | _, _ => False

def Allowed (u v : Let163) : Prop := ¬ kill163 u v ∧ ¬ leading u v

abbrev Normal (w : List Let163) : Prop := w.IsChain Allowed

lemma corr_zero_of_not_leading {u h : Let163} (t : List Let163) (hn : ¬ leading u h) :
    corr163 u h t = 0 := by
  unfold corr163
  split <;> simp_all [leading]

lemma act_of_allowed {u h : Let163} (t : List Let163) (ha : Allowed u h) :
    act163 u (h :: t) = e163 (u :: h :: t) := by
  rw [act163_cons_of_not_kill t ha.1, corr_zero_of_not_leading t ha.2, add_zero]

lemma left_remove_summand (n : ℕ) (F : ℕ × ℕ → V163) :
    F (0, n) + ∑ p ∈ Finset.antidiagonal n, F p =
      ∑ p ∈ (Finset.antidiagonal n).erase (0, n), F p := by
  have he := Finset.sum_erase_add (Finset.antidiagonal n) F (by simp : (0, n) ∈ Finset.antidiagonal n)
  rw [← he, ← add_assoc, add_comm (F (0, n)) _, add_assoc, add_self163, add_zero]

lemma left_nonzero_of_mem_erase {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (Finset.antidiagonal n).erase (0, n)) : p.1 ≠ 0 := by
  rcases p with ⟨i,j⟩
  simp only [Finset.mem_erase, Finset.mem_antidiagonal] at hp
  exact fun hi => hp.1 (Prod.ext hi (by omega))

lemma act_ac (n : ℕ) (t : List Let163) :
    act163 (LA163 0) (LC163 n :: t) =
      ∑ p ∈ (Finset.antidiagonal n).erase (0, n), e163 (LA163 p.1 :: LC163 p.2 :: t) := by
  simp only [act163_g_g, corr163]
  exact left_remove_summand n _

lemma act_ad (n : ℕ) (t : List Let163) :
    act163 (LA163 0) (LD163 n :: t) =
      (∑ p ∈ (Finset.antidiagonal n).erase (0, n), e163 (LA163 p.1 :: LD163 p.2 :: t)) +
        ∑ p ∈ Finset.antidiagonal n, e163 (LB163 p.1 :: LC163 p.2 :: t) := by
  simp only [act163_g_g, corr163, ← add_assoc]
  exact congrArg (· + _) (left_remove_summand n (fun p => e163 (LA163 p.1 :: LD163 p.2 :: t)))

lemma act_bd (n : ℕ) (t : List Let163) :
    act163 (LB163 0) (LD163 n :: t) =
      ∑ p ∈ (Finset.antidiagonal n).erase (0, n), e163 (LB163 p.1 :: LD163 p.2 :: t) := by
  simp only [act163_g_g, corr163]
  exact left_remove_summand n _

inductive IsH : Let163 → Prop
  | c (n : ℕ) : IsH (LC163 n)
  | d (n : ℕ) : IsH (LD163 n)

lemma normal_cons_of_H {u v : Let163} (hu : IsH u) (hv : IsH v) {t : List Let163}
    (hn : Normal (u :: t)) : Normal (v :: t) := by
  cases t with
  | nil => simp
  | cons a t =>
    simp only [List.isChain_cons_cons] at hn ⊢
    refine ⟨?_, hn.2⟩
    rcases hu <;> rcases hv <;> cases a <;> simp_all [Allowed, kill163, leading]

lemma act_mem_normal (u : Let163) {w : List Let163} (hn : Normal w) :
    act163 u w ∈ wordsSat163 Normal := by
  cases w with
  | nil => exact e163_mem_wordsSat163 (by simp)
  | cons h t =>
    by_cases hk : kill163 u h
    · rw [act163_cons_of_kill t hk]
      exact zero_mem _
    by_cases hl : leading u h
    · have hcases : (∃ j, u = LA163 0 ∧ h = LC163 j) ∨
          (∃ j, u = LA163 0 ∧ h = LD163 j) ∨ (∃ j, u = LB163 0 ∧ h = LD163 j) := by
        unfold leading at hl
        split at hl <;> simp_all
      rcases hcases with ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
      · rw [act_ac]
        refine Submodule.sum_mem _ fun p hp => e163_mem_wordsSat163 ?_
        refine List.isChain_cons_cons.2 ⟨⟨not_kill163_g_g _ _, ?_⟩,
          normal_cons_of_H (.c j) (.c _) hn⟩
        have hpos := left_nonzero_of_mem_erase hp
        rcases p with ⟨_ | i, k⟩ <;> simp_all [leading]
      · rw [act_ad]
        refine add_mem (Submodule.sum_mem _ fun p hp => e163_mem_wordsSat163 ?_)
          (Submodule.sum_mem _ fun p _ => e163_mem_wordsSat163 ?_)
        · refine List.isChain_cons_cons.2 ⟨⟨not_kill163_g_g _ _, ?_⟩,
            normal_cons_of_H (.d j) (.d _) hn⟩
          have hpos := left_nonzero_of_mem_erase hp
          rcases p with ⟨_ | i, k⟩ <;> simp_all [leading]
        · exact List.isChain_cons_cons.2 ⟨⟨not_kill163_g_g _ _, by rcases p with ⟨_ | i, k⟩ <;> simp [leading]⟩,
            normal_cons_of_H (.d j) (.c _) hn⟩
      · rw [act_bd]
        refine Submodule.sum_mem _ fun p hp => e163_mem_wordsSat163 ?_
        refine List.isChain_cons_cons.2 ⟨⟨not_kill163_g_g _ _, ?_⟩,
          normal_cons_of_H (.d j) (.d _) hn⟩
        have hpos := left_nonzero_of_mem_erase hp
        rcases p with ⟨_ | i, k⟩ <;> simp_all [leading]
    · rw [act_of_allowed _ ⟨hk,hl⟩]
      exact e163_mem_wordsSat163 (List.isChain_cons_cons.2 ⟨⟨hk,hl⟩,hn⟩)

lemma Phi_mem_normal (r : R_163) : Phi163 r ∈ wordsSat163 Normal :=
  rho163_mem_wordsSat163_of_forall (fun u _ hn => act_mem_normal u hn) r
    (e163_mem_wordsSat163 List.IsChain.nil)

lemma Phi_word_of_normal {w : List Let163} (hn : Normal w) :
    Phi163 (word163 w) = e163 w := by
  induction w with
  | nil => simp [Phi163]
  | cons a w ih =>
    have hi := ih (List.isChain_cons.1 hn).2
    change rho163 (rep163 a * word163 w) (e163 []) = _
    rw [map_mul, mul_apply_eq_comp, ← Phi163, hi, rho_rep, actL163_e163]
    cases w with
    | nil => simp
    | cons b w => exact act_of_allowed _ (List.isChain_cons_cons.1 hn).1

lemma word_append (u v : List Let163) : word163 (u ++ v) = word163 u * word163 v := by
  simp [word163, List.map_append, List.prod_append]

lemma Normal.tail {u : Let163} {l : List Let163} (hn : Normal (u :: l)) : Normal l :=
  (List.isChain_cons.1 hn).2

/-- In front of a left base letter, all left base letters are interchangeable
for purposes of legality. -/
lemma allowed_left_replace (q : Let163) (i j : ℕ) :
    (Allowed q (LA163 i) ↔ Allowed q (LA163 j)) ∧
    (Allowed q (LA163 i) ↔ Allowed q (LB163 j)) ∧
    (Allowed q (LB163 i) ↔ Allowed q (LB163 j)) ∧
    (Allowed q (LB163 i) ↔ Allowed q (LA163 j)) := by
  cases q with
  | g q =>
    cases q <;> simp [Allowed, leading, kill163]
  | x n S => simp [Allowed, leading, kill163]
  | y n S => simp [Allowed, leading, kill163]

/-- The normal-form value of appending a letter at a known final literal. -/
lemma word_append_literal (u : List Let163) (a b : Let163) :
    word163 (u ++ [a, b]) = word163 u * sec163 (act163 a [b]) := by
  rw [word_append, sec163_act, word163_cons]

/-- An algebraic rewrite at the final junction of a word. -/
lemma Phi_append_literal (u : List Let163) (a b : Let163) :
    Phi163 (word163 (u ++ [a, b])) = product (e163 u) (Phi163 (sec163 (act163 a [b]))) := by
  rw [word_append_literal]
  change Phi163 (word163 u * sec163 (act163 a [b])) =
    rho163 (sec163 (e163 u)) (Phi163 (sec163 (act163 a [b])))
  rw [sec163_e163]
  simp only [Phi163, map_mul, mul_apply_eq_comp]

lemma sec_filter_normal {v : V163} (hv : v ∈ wordsSat163 Normal) :
    Phi163 (sec163 v) = v := by
  refine wordsSat163_induction (C := fun v => Phi163 (sec163 v) = v)
    (by simp [Phi163_zero])
    (fun x y hx hy => by rw [map_add, Phi_add, hx, hy])
    (fun c x hx => ?_) (fun w hw => by simp [Phi_word_of_normal hw]) hv
  rw [map_smul]
  change rho163 (c • sec163 x) (e163 []) = c • x
  rw [map_smul, LinearMap.smul_apply]
  exact congrArg (c • ·) hx

lemma Phi_act_normal (u : Let163) (w : List Let163) (hw : Normal w) :
    Phi163 (sec163 (act163 u w)) = act163 u w :=
  sec_filter_normal (act_mem_normal u hw)

/-- A normal prefix may be restored termwise after a local rewrite. -/
lemma product_prefix_of_normal_append {u v : List Let163} (hn : Normal (u ++ v)) :
    product (e163 u) (e163 v) = e163 (u ++ v) := by
  rw [← Phi_word_of_normal hn.right_of_append, ← Phi_word_of_normal hn.left_of_append,
    product_Phi, ← word_append, Phi_word_of_normal hn]

noncomputable def prependWords (u : List Let163) : V163 →ₗ[ZMod 2] V163 :=
  Finsupp.linearCombination (ZMod 2) fun v => e163 (u ++ v)

lemma prependWords_basis (u v : List Let163) : prependWords u (e163 v) = e163 (u ++ v) := by
  simp [prependWords]

lemma product_prefix_of_normal_support (u : List Let163) {v : V163}
    (hv : v ∈ wordsSat163 (fun w => Normal (u ++ w))) :
    product (e163 u) v = prependWords u v := by
  refine wordsSat163_induction (C := fun v => product (e163 u) v = prependWords u v)
    (by simp) (fun x y hx hy => by rw [map_add, map_add, hx, hy])
    (fun c x hx => by rw [map_smul, map_smul, hx]) ?_ hv
  intro w hw
  rw [prependWords_basis, product_prefix_of_normal_append hw]

/-- Under the local normality criterion the right multiplication formula
is obtained by restoring the unchanged prefix. -/
lemma Phi_append_literal_of_normal_support (u : List Let163) (a b : Let163)
    (h : act163 a [b] ∈ wordsSat163 (fun w => Normal (u ++ w))) :
    Phi163 (word163 (u ++ [a, b])) = prependWords u (act163 a [b]) := by
  rw [Phi_append_literal, Phi_act_normal _ _ (List.IsChain.singleton _),
    product_prefix_of_normal_support u h]

end DartLean.R163ACCP

end

@[expose] public section

namespace DartLean.R163ACCP

open _root_.Matrix
open scoped Matrix

/-! # Finite matrix models for principal ideal chains

A finite row model which reflects principal ideal membership reduces the
chain condition to Cohn's pan-ACC theorem for free algebras.
-/

lemma all_submodules_free {F M M' : Type*} [Ring F] [AddCommGroup M] [Module F M]
    [AddCommGroup M'] [Module F M'] (e : M ≃ₗ[F] M')
    (h : ∀ N : Submodule F M, Module.Free F N) (N : Submodule F M') :
    Module.Free F N := by
  have := h (N.comap e.toLinearMap)
  exact Module.Free.of_equiv
    (e.ofSubmodules _ _ (Submodule.map_comap_eq_of_surjective e.surjective N))

lemma free_Fin_rows {F : Type*} [Ring F] (h : ∀ I : Ideal F, Module.Free F I)
    (n : ℕ) (N : Submodule F (Fin n → F)) : Module.Free F N := by
  induction n with
  | zero => infer_instance
  | succ n ih =>
    let e := LinearEquiv.piCongrLeft F (fun _ => F) (finSuccEquiv n) ≪≫ₗ
      LinearEquiv.piOptionEquivProd F ≪≫ₗ LinearEquiv.prodComm F F _
    exact all_submodules_free e.symm (fun P => free_submodule_prod
      (fun Q => ih Q) h P) N

/-- Right matrix multiplication as a left-linear map of row vectors. -/
noncomputable def multiplyRows {F : Type*} [Ring F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : (Fin n → F) →ₗ[F] Fin n → F where
  toFun v := v ᵥ* A
  map_add' _ _ := add_vecMul _ _ _
  map_smul' _ _ := smul_vecMul _ _ _

lemma multiplyRows_apply {F : Type*} [Ring F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F) :
    multiplyRows A v = v ᵥ* A := rfl

noncomputable def rowSpace {F : Type*} [Ring F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : Submodule F (Fin n → F) :=
  LinearMap.range (multiplyRows A)

lemma rowSpace_eq_span {F : Type*} [Ring F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    rowSpace A = Submodule.span F (Set.range A) := by
  classical
  have hs : Submodule.span F (Set.range (Pi.basisFun F (Fin n))) = ⊤ :=
    (Pi.basisFun F (Fin n)).span_eq
  rw [rowSpace, ← Submodule.map_top, ← hs, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i j
  simp [multiplyRows_apply, Matrix.vecMul, dotProduct, Pi.basisFun_apply, Pi.single_apply, ite_mul]

lemma rowSpace_mul_le {F : Type*} [Ring F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) : rowSpace (A * B) ≤ rowSpace B := by
  rintro v ⟨w, rfl⟩
  refine ⟨w ᵥ* A, ?_⟩
  change (w ᵥ* A) ᵥ* B = w ᵥ* (A * B)
  exact Matrix.vecMul_vecMul w A B

lemma rowSpace_contains_row {F : Type*} [Ring F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (i : Fin n) : A i ∈ rowSpace A := by
  rw [rowSpace_eq_span]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Data needed from the finite buffered automaton. The distinguished row encodes ring
elements and reflects membership in a principal left ideal. -/
structure RowModel (S : Type) [Ring S] where
  Edge : Type
  dimension : ℕ
  start : Fin dimension
  rho : S →+* Matrix (Fin dimension) (Fin dimension) (FA (ZMod 2) Edge)
  reflect : ∀ a b, (rho b) start ∈ rowSpace (rho a) → ∃ c : S, c * a = b

/-- Construct a reflected row model from a projection onto the distinguished rows.
The projection is only additive, so no compatibility with free-algebra scalar
multiplication is assumed. -/
def RowModel.ofProjection {S Edge : Type} [Ring S] {n : ℕ} (start : Fin n)
    (rho : S →+* Matrix (Fin n) (Fin n) (FA (ZMod 2) Edge))
    (p : (Fin n → FA (ZMod 2) Edge) →+ (Fin n → FA (ZMod 2) Edge))
    (hinj : Function.Injective (fun s => rho s start))
    (hfix : ∀ s, p (rho s start) = rho s start)
    (hrange : ∀ v, ∃ s, p v = rho s start)
    (hcomm : ∀ v s, p (v ᵥ* rho s) = p v ᵥ* rho s) : RowModel S where
  Edge := Edge
  dimension := n
  start := start
  rho := rho
  reflect := by
    intro a b hb
    obtain ⟨v, hv⟩ := hb
    obtain ⟨s, hs⟩ := hrange v
    refine ⟨s, hinj ?_⟩
    change v ᵥ* rho a = rho b start at hv
    calc
      rho (s * a) start = (rho s start) ᵥ* rho a := by
        rw [map_mul]
        rfl
      _ = p v ᵥ* rho a := by rw [hs]
      _ = rho b start := by rw [← hcomm, hv, hfix]

lemma RowModel.chain_stationary {S : Type} [Ring S] (M : RowModel S)
    (g : ℕ → S) (hg : ∀ i j : ℕ, i ≤ j → ∃ r, g i = r * g j) :
    ∃ n : ℕ, ∀ j : ℕ, n ≤ j → ∃ c : S, c * g n = g j := by
  let F := FA (ZMod 2) M.Edge
  let N : ℕ →o Submodule F (Fin M.dimension → F) :=
    ⟨fun i => rowSpace (M.rho (g i)), by
      intro i j hij
      obtain ⟨r, hr⟩ := hg i j hij
      change rowSpace (M.rho (g i)) ≤ rowSpace (M.rho (g j))
      rw [hr, map_mul]
      exact rowSpace_mul_le _ _⟩
  let : RankCondition F := FA.rankCondition_fa
  obtain ⟨n, hn⟩ := exists_eq_of_monotone_of_forall_free
    (free_Fin_rows FA.free_of_ideal M.dimension) M.dimension N
    (fun i => ⟨_, rowSpace_eq_span (M.rho (g i))⟩)
  refine ⟨n, fun j hnj => M.reflect (g n) (g j) ?_⟩
  change (M.rho (g j)) M.start ∈ N n
  rw [hn j hnj]
  exact rowSpace_contains_row _ _

/-- The subring on a finite tower alphabet and every base letter. -/
noncomputable def retainedSubring (T : Finset Let163) : Subring R_163 where
  carrier := { x | InPositions (discard T) Clear x }
  zero_mem' := positions_zero _ _
  one_mem' := positions_one _ (by simp [Clear])
  add_mem' := positions_add _
  neg_mem' := positions_neg _
  mul_mem' := positions_mul _ (fun _ _ hu hv => by
    simpa only [Clear, List.mem_append, not_or] using And.intro hu hv)

end DartLean.R163ACCP

end
