module

public import DartLean.Slop.Rings.R_189.Basis
public import Mathlib.Data.Stream.Init
public import Mathlib.Algebra.FreeAlgebra.Cardinality
public import Mathlib.Data.Rat.Encodable

@[expose] public section

namespace DartLean

/-! # The comb module over `RING_000189`

A left `R_189`-module of functions on **infinite** paths of `E_{F(ℝ)}` (a left-module
transpose).  An infinite path is an edge stream `π` with `r(πᵢ) = s(πᵢ₊₁)` all
of whose vertices lie in the countable window `Y = ℕ ⊆ ℝ`.  The module `M` consists of the
functions `F` on edge streams vanishing off such paths and whose support has, at every depth `n`,
only finitely many `n`-th edges (`Mset`).  The generators act by

* `v · F (π) = [s(π) = v] F(π)`,
* `e · F (π) = [π₀ = e] F(tail π)` (prepend `e`),
* `e* · F (π) = [s(π) = r(e)] F(e π)` (strip `e`),

which satisfy `(V)`, `(E1)`, `(E2)`, `(CK1)`, giving `ρ : R_189 →ₐ[ℚ] End_ℚ M`.  A path monomial
`p` with `p p*` acts as restriction to the cone of paths with prefix `p` (`ρ_pth_mul_pths`), and
generators outside `Y` act as `0`, so the image of `ρ` is countable (`countable_range_ρ`).
-/

namespace R_189

open CohnPath R_189

/-- Edge streams of `E_{F(ℝ)}`. -/
abbrev Str := Stream' Edge189

/-- The source vertex of an edge stream. -/
def start (π : Str) : Vert189 := src189 (π.get 0)

/-- The countable window `Y = ℕ ⊆ ℝ`. -/
def InY (v : Vert189) : Prop := ((v.val : Finset ℝ) : Set ℝ) ⊆ Set.range ((↑) : ℕ → ℝ)

/-- An infinite path of `E_{F(Y)}`. -/
def Valid (π : Str) : Prop :=
  (∀ i, rng189 (π.get i) = src189 (π.get (i + 1))) ∧ ∀ i, InY (rng189 (π.get i))

theorem InY.mono {v w : Vert189} (h : (v.val : Finset ℝ) ⊆ w.val) (hw : InY w) : InY v :=
  fun _ hx => hw (h hx)

theorem src_inY {e : Edge189} (h : InY (rng189 e)) : InY (src189 e) := InY.mono e.property.subset h

/-- The comb module, as a `ℚ`-subspace of all functions on edge streams. -/
def Mset : Submodule ℚ (Str → ℚ) where
  carrier := {F | (∀ π, F π ≠ 0 → Valid π) ∧
    ∀ n, ((fun π : Str => π.get n) '' Function.support F).Finite}
  zero_mem' := ⟨fun _ h => absurd rfl h, fun n => by simp⟩
  add_mem' := by
    rintro F G ⟨hF1, hF2⟩ ⟨hG1, hG2⟩
    refine ⟨fun π h => ?_, fun n => ((hF2 n).union (hG2 n)).subset ?_⟩
    · by_cases hF : F π = 0
      · exact hG1 π (by simpa [hF] using h)
      · exact hF1 π hF
    · rintro _ ⟨π, hπ, rfl⟩
      by_cases hF : F π = 0
      · right; exact ⟨π, by simpa [hF] using hπ, rfl⟩
      · left; exact ⟨π, hF, rfl⟩
  smul_mem' := by
    rintro c F ⟨hF1, hF2⟩
    refine ⟨fun π h => hF1 π fun h0 => h (by simp [h0]), fun n => (hF2 n).subset ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    exact ⟨π, fun h0 => hπ (by simp [h0]), rfl⟩

/-- The comb module. -/
abbrev M := ↥Mset

theorem M_eq_zero_of_not_valid (F : M) {π : Str} (h : ¬ Valid π) : F.val π = 0 :=
  by_contra fun h' => h (F.property.1 π h')

theorem M_ext {F G : M} (h : ∀ π, Valid π → F.val π = G.val π) : F = G := by
  refine Subtype.ext (funext fun π => ?_)
  by_cases hv : Valid π
  · exact h π hv
  · rw [M_eq_zero_of_not_valid F hv, M_eq_zero_of_not_valid G hv]

/-! ### Gated shifts -/

open Classical in
/-- `F ↦ (π ↦ [P π] F(g π))`. -/
noncomputable def gate (P : Str → Prop) (g : Str → Str) : (Str → ℚ) →ₗ[ℚ] (Str → ℚ) where
  toFun F π := if P π then F (g π) else 0
  map_add' F G := by
    funext π
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c F := by
    funext π
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem gate_apply_of {P : Str → Prop} {g : Str → Str} (F : Str → ℚ) {π : Str} (h : P π) :
    gate P g F π = F (g π) := by
  simp [gate, h]

theorem gate_apply_of_not {P : Str → Prop} {g : Str → Str} (F : Str → ℚ) {π : Str}
    (h : ¬ P π) : gate P g F π = 0 := by
  simp [gate, h]

theorem gate_ne_zero {P : Str → Prop} {g : Str → Str} {F : Str → ℚ} {π : Str}
    (h : gate P g F π ≠ 0) : P π ∧ F (g π) ≠ 0 := by
  by_cases hP : P π
  · exact ⟨hP, by rwa [gate_apply_of F hP] at h⟩
  · exact absurd (gate_apply_of_not F hP) h

/-- Gate of a vertex `v`. -/
def PV (v : Vert189) (π : Str) : Prop := start π = v

/-- Gate of an edge `e`. -/
def PE (e : Edge189) (π : Str) : Prop := π.get 0 = e ∧ rng189 e = src189 (π.get 1)

/-- Gate of a ghost edge `e*`. -/
def PS (e : Edge189) (π : Str) : Prop := start π = rng189 e

@[simp] theorem start_tail (π : Str) : start π.tail = src189 (π.get 1) := rfl

@[simp] theorem start_cons (e : Edge189) (π : Str) : start (Stream'.cons e π) = src189 e := rfl

theorem valid_tail {π : Str} (h : Valid π) : Valid π.tail :=
  ⟨fun i => h.1 (i + 1), fun i => h.2 (i + 1)⟩

theorem valid_of_cons {e : Edge189} {π : Str} (h : Valid (Stream'.cons e π)) : Valid π :=
  ⟨fun i => h.1 (i + 1), fun i => h.2 (i + 1)⟩

theorem fV_mem (v : Vert189) {F : Str → ℚ} (hF : F ∈ Mset) : gate (PV v) id F ∈ Mset := by
  refine ⟨fun π h => hF.1 π (gate_ne_zero h).2, fun n => (hF.2 n).subset ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact ⟨π, (gate_ne_zero hπ).2, rfl⟩

theorem fE_mem (e : Edge189) {F : Str → ℚ} (hF : F ∈ Mset) : gate (PE e) Stream'.tail F ∈ Mset := by
  refine ⟨fun π h => ?_, fun n => ?_⟩
  · obtain ⟨⟨h0, h1⟩, hF'⟩ := gate_ne_zero h
    have hv := hF.1 _ hF'
    refine ⟨fun i => ?_, fun i => ?_⟩
    · cases i with
      | zero => rw [h0]; exact h1
      | succ i => exact hv.1 i
    · cases i with
      | zero =>
          rw [h0, h1]
          exact src_inY (hv.2 0)
      | succ i => exact hv.2 i
  · cases n with
    | zero =>
        refine (Set.finite_singleton e).subset ?_
        rintro _ ⟨π, hπ, rfl⟩
        exact (gate_ne_zero hπ).1.1
    | succ n =>
        refine (hF.2 n).subset ?_
        rintro _ ⟨π, hπ, rfl⟩
        exact ⟨π.tail, (gate_ne_zero hπ).2, rfl⟩

theorem fS_mem (e : Edge189) {F : Str → ℚ} (hF : F ∈ Mset) :
    gate (PS e) (Stream'.cons e) F ∈ Mset := by
  refine ⟨fun π h => valid_of_cons (hF.1 _ (gate_ne_zero h).2), fun n => ?_⟩
  refine (hF.2 (n + 1)).subset ?_
  rintro _ ⟨π, hπ, rfl⟩
  exact ⟨Stream'.cons e π, (gate_ne_zero hπ).2, rfl⟩

/-- The vertex operator. -/
noncomputable def opV (v : Vert189) : Module.End ℚ M :=
  (gate (PV v) id).restrict fun _ hF => fV_mem v hF

/-- The edge operator (prepend `e`). -/
noncomputable def opE (e : Edge189) : Module.End ℚ M :=
  (gate (PE e) Stream'.tail).restrict fun _ hF => fE_mem e hF

/-- The ghost-edge operator (strip a leading `e`). -/
noncomputable def opS (e : Edge189) : Module.End ℚ M :=
  (gate (PS e) (Stream'.cons e)).restrict fun _ hF => fS_mem e hF

@[simp] theorem opV_val (v : Vert189) (F : M) : (opV v F).val = gate (PV v) id F.val := rfl
@[simp] theorem opE_val (e : Edge189) (F : M) : (opE e F).val = gate (PE e) Stream'.tail F.val := rfl
@[simp] theorem opS_val (e : Edge189) (F : M) :
    (opS e F).val = gate (PS e) (Stream'.cons e) F.val := rfl

/-! ### The relations -/

theorem end_ext {A B : Module.End ℚ M} (h : ∀ (F : M) (π : Str), (A F).val π = (B F).val π) :
    A = B :=
  LinearMap.ext fun F => Subtype.ext (funext (h F))

theorem opV_same (v : Vert189) : opV v * opV v = opV v := by
  refine end_ext fun F π => ?_
  simp only [mul_apply_eq_comp, opV_val]
  by_cases h : PV v π
  · rw [gate_apply_of _ h, id_eq, gate_apply_of _ h]
  · rw [gate_apply_of_not _ h, gate_apply_of_not _ h]

theorem opV_diff (v w : Vert189) (hvw : v ≠ w) : opV v * opV w = 0 := by
  refine end_ext fun F π => ?_
  simp only [mul_apply_eq_comp, opV_val, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    Pi.zero_apply]
  by_cases h : PV v π
  · rw [gate_apply_of _ h, id, gate_apply_of_not]
    intro h'
    exact hvw (h.symm.trans h')
  · rw [gate_apply_of_not _ h]

theorem opE_src (e : Edge189) : opV (src189 e) * opE e = opE e := by
  refine end_ext fun F π => ?_
  simp only [mul_apply_eq_comp, opV_val, opE_val]
  by_cases h : PE e π
  · rw [gate_apply_of _ (show PV (src189 e) π by simp only [PV, start, h.1]), id]
  · rw [gate_apply_of_not _ h]
    by_cases h' : PV (src189 e) π
    · rw [gate_apply_of _ h', id, gate_apply_of_not _ h]
    · rw [gate_apply_of_not _ h']

theorem opE_rng (e : Edge189) : opE e * opV (rng189 e) = opE e := by
  refine end_ext fun F π => ?_
  simp only [mul_apply_eq_comp, opV_val, opE_val]
  by_cases h : PE e π
  · rw [gate_apply_of _ h, gate_apply_of _ h,
      gate_apply_of _ (show PV (rng189 e) π.tail by simp only [PV, start_tail, h.2])]; rfl
  · rw [gate_apply_of_not _ h, gate_apply_of_not _ h]

theorem opS_rng (e : Edge189) : opV (rng189 e) * opS e = opS e := by
  refine end_ext fun F π => ?_
  simp only [mul_apply_eq_comp, opV_val, opS_val]
  by_cases h : PS e π
  · rw [gate_apply_of _ (show PV (rng189 e) π from h), id]
  · rw [gate_apply_of_not _ h, gate_apply_of_not _ (show ¬ PV (rng189 e) π from h)]

theorem opS_src (e : Edge189) : opS e * opV (src189 e) = opS e := by
  refine end_ext fun F π => ?_
  simp only [mul_apply_eq_comp, opV_val, opS_val]
  by_cases h : PS e π
  · rw [gate_apply_of _ h, gate_apply_of _ h,
      gate_apply_of _ (show PV (src189 e) (Stream'.cons e π) from start_cons e π)]; rfl
  · rw [gate_apply_of_not _ h, gate_apply_of_not _ h]

theorem opCK_same (e : Edge189) : opS e * opE e = opV (rng189 e) := by
  refine end_ext fun F π => ?_
  simp only [mul_apply_eq_comp, opV_val, opS_val, opE_val]
  by_cases h : PS e π
  · rw [gate_apply_of _ h, gate_apply_of _ (show PV (rng189 e) π from h),
      gate_apply_of _ (show PE e (Stream'.cons e π) from ⟨rfl, h.symm⟩)]
    rfl
  · rw [gate_apply_of_not _ h, gate_apply_of_not _ (show ¬ PV (rng189 e) π from h)]

theorem opCK_diff (e f : Edge189) (hef : e ≠ f) : opS e * opE f = 0 := by
  refine end_ext fun F π => ?_
  simp only [mul_apply_eq_comp, opS_val, opE_val, LinearMap.zero_apply,
    ZeroMemClass.coe_zero, Pi.zero_apply]
  by_cases h : PS e π
  · rw [gate_apply_of _ h, gate_apply_of_not]
    exact fun h' => hef h'.1
  · rw [gate_apply_of_not _ h]

/-- The generators, as operators on the comb module. -/
noncomputable def genOp : Gen189 → Module.End ℚ M
  | .vert v => opV v
  | .edge e => opE e
  | .star e => opS e

/-- The comb representation of `R_189`. -/
noncomputable def ρ : R_189 →ₐ[ℚ] Module.End ℚ M :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ genOp, by
    intro a b h
    induction h with
    | V_same v => simpa [genOp] using opV_same v
    | V_diff v w hvw => simpa [genOp] using opV_diff v w hvw
    | E1_src e => simpa [genOp] using opE_src e
    | E1_rng e => simpa [genOp] using opE_rng e
    | E2_rng e => simpa [genOp] using opS_rng e
    | E2_src e => simpa [genOp] using opS_src e
    | CK1_same e => simpa [genOp] using opCK_same e
    | CK1_diff e f hef => simpa [genOp] using opCK_diff e f hef⟩

theorem ρ_mk (a : FreeAlgebra ℚ Gen189) : ρ (mk189 a) = FreeAlgebra.lift ℚ genOp a :=
  RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ a

@[simp] theorem ρ_pv (v : Vert189) : ρ (S189.pv v) = opV v := by simp [ρ_mk, genOp]
@[simp] theorem ρ_pe (e : Edge189) : ρ (S189.pe e) = opE e := by simp [ρ_mk, genOp]
@[simp] theorem ρ_ps (e : Edge189) : ρ (S189.ps e) = opS e := by simp [ρ_mk, genOp]

/-! ### How path monomials act -/

theorem endp_take {π : Str} (h : Valid π) (k : ℕ) :
    endp rng189 (start π) (π.take k) = src189 (π.get k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Stream'.take_succ', endp_append, ih, endp_cons, endp_nil]
      exact h.1 k

theorem isPath_take {π : Str} (h : Valid π) (k : ℕ) :
    IsPath src189 rng189 (start π) (π.take k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
      rw [Stream'.take_succ']
      exact ih.append ⟨(endp_take h k).symm, trivial⟩

theorem start_drop (π : Str) (k : ℕ) : start (π.drop k) = src189 (π.get k) := by
  simp [start, Stream'.get_drop]

theorem start_append {w : Vert189} {l : List Edge189} (hl : IsPath src189 rng189 w l)
    {π : Str} (h : start π = endp rng189 w l) : start (l ++ₛ π) = w := by
  cases l with
  | nil => simpa using h
  | cons f l =>
      rw [Stream'.cons_append_stream, start_cons]
      exact hl.1

/-- A path monomial `p` acts on an infinite path by "strip the prefix `p`". -/
theorem ρ_pth_apply {l : List Edge189} : ∀ {v : Vert189}, IsPath src189 rng189 v l →
    ∀ (F : M) {π : Str}, Valid π →
      (ρ (S189.pth v l) F).val π =
        if start π = v ∧ π.take l.length = l then F.val (π.drop l.length) else 0 := by
  induction l with
  | nil =>
      intro v _ F π _
      rw [CKSys.pth_nil, ρ_pv, opV_val]
      by_cases h : PV v π
      · rw [gate_apply_of _ h, ite_eq_left ⟨h, rfl⟩]; rfl
      · rw [gate_apply_of_not _ h, ite_eq_right (fun h' => h h'.1)]
  | cons e l ih =>
      intro v hl F π hπ
      obtain ⟨rfl, hl⟩ := hl
      rw [CKSys.pth_cons, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ρ_pv,
        ρ_pe, opV_val, opE_val]
      by_cases h0 : π.get 0 = e
      · have hPE : PE e π := ⟨h0, by rw [← h0]; exact hπ.1 0⟩
        have hPV : PV (src189 e) π := by simp only [PV, start, h0]
        rw [gate_apply_of _ hPV, id_eq, gate_apply_of _ hPE, ih hl F (valid_tail hπ)]
        have hst : start π.tail = rng189 e := by rw [start_tail, ← hPE.2]
        have hsv : start π = src189 e := hPV
        simp only [hst, hsv, true_and, List.length_cons, Stream'.take_succ, Stream'.drop_succ,
          Stream'.head, h0, List.cons.injEq]
      · have hPE : ¬ PE e π := fun h => h0 h.1
        have hinner : gate (PE e) Stream'.tail (ρ (S189.pth (rng189 e) l) F).val π = 0 :=
          gate_apply_of_not _ hPE
        have hlhs : gate (PV (src189 e)) id
            (gate (PE e) Stream'.tail (ρ (S189.pth (rng189 e) l) F).val) π = 0 := by
          by_cases hPV : PV (src189 e) π
          · rw [gate_apply_of _ hPV, id_eq, hinner]
          · rw [gate_apply_of_not _ hPV]
        rw [hlhs, ite_eq_right]
        rintro ⟨-, ht⟩
        rw [List.length_cons, Stream'.take_succ] at ht
        exact h0 (List.cons.inj ht).1

/-- A ghost monomial `p*` acts on an infinite path by "prepend `p`". -/
theorem ρ_pths_apply {l : List Edge189} : ∀ {v : Vert189}, IsPath src189 rng189 v l →
    ∀ (F : M) (π : Str),
      (ρ (S189.pths v l) F).val π = if start π = endp rng189 v l then F.val (l ++ₛ π) else 0 := by
  induction l with
  | nil =>
      intro v _ F π
      rw [CKSys.pths_nil, ρ_pv, opV_val]
      by_cases h : PV v π
      · rw [gate_apply_of _ h, ite_eq_left (show start π = endp rng189 v [] from h)]; rfl
      · rw [gate_apply_of_not _ h, ite_eq_right (show ¬ start π = endp rng189 v [] from h)]
  | cons e l ih =>
      intro v hl F π
      obtain ⟨rfl, hl'⟩ := hl
      rw [CKSys.pths_cons, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        ρ_pv, ρ_ps, ih hl', endp_cons]
      by_cases hs : start π = endp rng189 (rng189 e) l
      · rw [ite_eq_left hs, ite_eq_left hs, opS_val,
          gate_apply_of _ (show PS e (l ++ₛ π) from start_append hl' hs), opV_val,
          gate_apply_of _ (show PV (src189 e) (Stream'.cons e (l ++ₛ π)) from rfl), id_eq,
          Stream'.cons_append_stream]
      · rw [ite_eq_right hs, ite_eq_right hs]

/-- `p p*` acts as restriction to the cone of infinite paths with prefix `p`. -/
theorem ρ_pth_mul_pths {v : Vert189} {l : List Edge189} (hl : IsPath src189 rng189 v l)
    (F : M) {π : Str} (hπ : Valid π) :
    (ρ (S189.pth v l * S189.pths v l) F).val π =
      if start π = v ∧ π.take l.length = l then F.val π else 0 := by
  rw [map_mul, mul_apply_eq_comp, ρ_pth_apply hl _ hπ]
  by_cases h : start π = v ∧ π.take l.length = l
  · rw [ite_eq_left h, ite_eq_left h, ρ_pths_apply hl]
    obtain ⟨rfl, ht⟩ := h
    have hs : start (π.drop l.length) = endp rng189 (start π) l := by
      rw [start_drop, ← endp_take hπ, ht]
    rw [ite_eq_left hs]
    have e := Stream'.append_take_drop l.length π
    rw [ht] at e
    rw [e]
  · rw [ite_eq_right h, ite_eq_right h]

/-! ### Generators outside `Y` act as zero; the image of `ρ` is countable -/

theorem opV_eq_zero {v : Vert189} (hv : ¬ InY v) : opV v = 0 := by
  refine end_ext fun F π => ?_
  simp only [opV_val, LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  by_cases h : PV v π
  · rw [gate_apply_of _ h, id_eq]
    by_contra hne
    exact hv (h ▸ src_inY ((F.property.1 π hne).2 0))
  · rw [gate_apply_of_not _ h]

theorem opE_eq_zero {e : Edge189} (he : ¬ InY (rng189 e)) : opE e = 0 := by
  refine end_ext fun F π => ?_
  simp only [opE_val, LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  by_cases h : PE e π
  · rw [gate_apply_of _ h]
    by_contra hne
    exact he (h.2 ▸ src_inY ((F.property.1 _ hne).2 0))
  · rw [gate_apply_of_not _ h]

theorem opS_eq_zero {e : Edge189} (he : ¬ InY (rng189 e)) : opS e = 0 := by
  refine end_ext fun F π => ?_
  simp only [opS_val, LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  by_cases h : PS e π
  · rw [gate_apply_of _ h]
    by_contra hne
    exact he ((F.property.1 _ hne).2 0)
  · rw [gate_apply_of_not _ h]

theorem countable_inY : {v : Vert189 | InY v}.Countable := by
  have hS := Set.countable_ofPred_finite_subset (Set.countable_range ((↑) : ℕ → ℝ))
  have hinj : Function.Injective (fun v : Vert189 => ((v.val : Finset ℝ) : Set ℝ)) :=
    Finset.coe_injective.comp Subtype.val_injective
  exact (hS.preimage hinj).mono fun v hv =>
    show ((v.val : Finset ℝ) : Set ℝ).Finite ∧ ((v.val : Finset ℝ) : Set ℝ) ⊆ Set.range ((↑) : ℕ → ℝ)
      from ⟨Finset.finite_toSet _, hv⟩

theorem countable_edgeY : {e : Edge189 | InY (rng189 e)}.Countable := by
  have hinj : Function.Injective (fun e : Edge189 => (e.val : Vert189 × Vert189)) :=
    Subtype.val_injective
  exact ((countable_inY.prod countable_inY).preimage hinj).mono fun e he =>
    show InY (src189 e) ∧ InY (rng189 e) from ⟨src_inY he, he⟩

theorem countable_image_gens :
    (ρ '' (Set.range S189.pv ∪ Set.range S189.pe ∪ Set.range S189.ps)).Countable := by
  refine ((((Set.countable_singleton (0 : Module.End ℚ M)).union
    (countable_inY.image opV)).union (countable_edgeY.image opE)).union
      (countable_edgeY.image opS)).mono ?_
  rintro _ ⟨x, ((⟨v, rfl⟩ | ⟨e, rfl⟩) | ⟨e, rfl⟩), rfl⟩
  · by_cases hv : InY v
    · exact Or.inl (Or.inl (Or.inr ⟨v, hv, (ρ_pv v).symm⟩))
    · exact Or.inl (Or.inl (Or.inl (by rw [ρ_pv, opV_eq_zero hv]; rfl)))
  · by_cases he : InY (rng189 e)
    · exact Or.inl (Or.inr ⟨e, he, (ρ_pe e).symm⟩)
    · exact Or.inl (Or.inl (Or.inl (by rw [ρ_pe, opE_eq_zero he]; rfl)))
  · by_cases he : InY (rng189 e)
    · exact Or.inr ⟨e, he, (ρ_ps e).symm⟩
    · exact Or.inl (Or.inl (Or.inl (by rw [ρ_ps, opS_eq_zero he]; rfl)))

/-- The image of the comb representation is countable. -/
theorem countable_range_ρ : Countable ρ.range := by
  have h1 : ρ.range = Algebra.adjoin ℚ
      (ρ '' (Set.range S189.pv ∪ Set.range S189.pe ∪ Set.range S189.ps)) := by
    rw [← Algebra.map_top, ← adjoin_gens_eq_top, AlgHom.map_adjoin]
  have h2 : Cardinal.mk (Algebra.adjoin ℚ
      (ρ '' (Set.range S189.pv ∪ Set.range S189.pe ∪ Set.range S189.ps))) ≤ Cardinal.aleph0 :=
    (Algebra.cardinalMk_adjoin_le _ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 countable_image_gens.le_aleph0) le_rfl)
  rw [h1]
  exact Cardinal.mk_le_aleph0_iff.1 h2

end R_189

end DartLean
