module

public import DartLean.Slop.FPF.FPFUniformComponents
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import DartLean.Slop.FPF.FPFRightSocleFinite
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.CSContinuous.QuasiContinuousIC
public import DartLean.Slop.QuasiFrobenius.DualRing

@[expose] public section

/-! # Finite socles from left FPF and the right annihilator ACC

For a simple right ideal, evaluating homomorphisms at the elements of a basis over its
endomorphism division ring gives independent left ideals. The FPF condition makes each
evaluation ideal uniform and guarantees that it meets every nonzero two-sided subideal of
the isotypic component. A faithful pair of cyclic modules bounds the left uniform dimension
of the component, making the basis finite. Finite separation then bounds its multiplicity
on the right, and the annihilator condition also bounds the number of types.

No published source for the exact result is known; compare the related finite-dimensional
FPF results in Faticoni (1988).
-/

/-! ## Evaluation on a basis of a simple right ideal -/

namespace DartLean.FPFRightSocle

open MulOpposite FPFSocle

universe u

variable {R : Type u} [Ring R]
variable (S : Ideal Rᵐᵒᵖ) [hsS : IsSimpleModule Rᵐᵒᵖ S]

abbrev H := S →ₗ[Rᵐᵒᵖ] R

def eval (s : S) : H S →ₗ[R] R where
  toFun f := f s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {ι : Type*} (B : Module.Basis ι (Module.End Rᵐᵒᵖ S) S)

theorem exists_basis_selector (F : Finset ι) (i : ι) (t : S) [DecidableEq ι] :
    ∃ r : Rᵐᵒᵖ, ∀ j ∈ F, r • B j = if j = i then t else 0 := by
  classical
  let g : Module.End (Module.End Rᵐᵒᵖ S) S := B.constr ℕ fun j => if j = i then t else 0
  obtain ⟨r, hr⟩ := jacobson_density g (F.image B)
  exact ⟨r, fun j hj => (hr _ (Finset.mem_image_of_mem _ hj)).symm.trans (B.constr_basis _ _ _)⟩

private noncomputable abbrev evaluations (W : Submodule R (H S)) : Ideal R :=
  ⨆ j, W.map (eval S (B j))

private theorem sum_eval_injective (F : Finset ι) (v w : ι → H S)
    (h : ∑ j ∈ F, v j (B j) = ∑ j ∈ F, w j (B j)) :
    ∀ j ∈ F, v j = w j := by
  classical
  intro i hi
  ext t
  obtain ⟨r, hr⟩ := exists_basis_selector S B F i t
  have eq (z : ι → H S) : (∑ j ∈ F, z j (B j)) * r.unop = z i t := by
    rw [Finset.sum_mul]
    -- Only one coordinate survives under the selector.
    calc
      ∑ j ∈ F, z j (B j) * r.unop = ∑ j ∈ F, z j (r • B j) := by
        exact Finset.sum_congr rfl fun j _ => (map_smul (z j) r (B j)).symm
      _ = ∑ j ∈ F, if j = i then z j t else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hr j hj]
        split_ifs <;> simp
      _ = z i t := by simp [hi]
  rw [← eq v, ← eq w, h]

private theorem disjoint_evaluations {U V : Submodule R (H S)} (hd : Disjoint U V) :
    Disjoint (evaluations S B U) (evaluations S B V) := by
  classical
  rw [disjoint_iff_inf_le]
  intro z hz
  obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.mp hz.1
  obtain ⟨G, hG⟩ := Submodule.mem_iSup_iff_exists_finset.mp hz.2
  have get (W : Submodule R (H S)) (E : Finset ι)
      (hm : z ∈ ⨆ j ∈ E, W.map (eval S (B j))) (hE : E ⊆ F ∪ G) :
      ∃ v : ι → H S, (∀ j, v j ∈ W) ∧ (∑ j ∈ F ∪ G, v j (B j)) = z := by
    have hle : (⨆ j ∈ E, W.map (eval S (B j))) ≤ ⨆ j ∈ F ∪ G, W.map (eval S (B j)) :=
      iSup₂_le fun j hj => le_iSup₂ (f := fun j (_ : j ∈ F ∪ G) => W.map (eval S (B j))) j (hE hj)
    have hh := hle hm
    obtain ⟨a, ha⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ z).mp hh
    choose v hv using fun j => (a j).property
    exact ⟨v, fun j => (hv j).1, (Finset.sum_congr rfl fun j _ => (hv j).2).trans ha⟩
  obtain ⟨v, hv, hvz⟩ := get U F hF Finset.subset_union_left
  obtain ⟨w, hw, hwz⟩ := get V G hG Finset.subset_union_right
  have he := sum_eval_injective S B (F ∪ G) v w (hvz.trans hwz.symm)
  rw [← hvz, Submodule.mem_bot]
  exact Finset.sum_eq_zero fun j hj => by
    have hzero : v j = 0 := hd.le_bot ⟨hv j, he j hj ▸ hw j⟩
    rw [hzero, LinearMap.zero_apply]

include hsS in
/-- The left module of homomorphisms from a simple right ideal to the ring is uniform. -/
theorem hom_uniform (hf : P_79.left R) :
    ∀ U V : Submodule R (H S), U ≠ ⊥ → V ≠ ⊥ → U ⊓ V ≠ ⊥ := by
  classical
  let : Nontrivial S := IsSimpleModule.nontrivial Rᵐᵒᵖ S
  let : DivisionRing (Module.End Rᵐᵒᵖ S) := Module.End.instDivisionRing
  let B := Module.Free.chooseBasis (Module.End Rᵐᵒᵖ S) S
  intro U V hU hV hcon
  have hd := disjoint_evaluations S B (disjoint_iff.mpr hcon)
  have get (W : Submodule R (H S)) (hW : W ≠ ⊥) {b : R}
      (hb : ∀ x ∈ evaluations S B W, x * b = 0) : ∀ t : S, op b • t = 0 := by
    obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hfi := (f.injective_or_eq_zero).resolve_right hf0
    intro t
    induction B.span_eq.ge (show t ∈ (⊤ : Submodule (Module.End Rᵐᵒᵖ S) S) by trivial) using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      apply hfi
      rw [map_smul, map_zero]
      exact hb _ (Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hfW))
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, hx, hy, zero_add]
    | smul d x _ hx => rw [smul_comm, hx, smul_zero]
  obtain ⟨n, x, a, y, b, ha, hb, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hf (evaluations S B U) (evaluations S B V) (fun r hr hs =>
      hd.le_bot ⟨by simpa using hr 1, by simpa using hs 1⟩)
  obtain ⟨t, ht⟩ := exists_ne (0 : S)
  have eq (c d : R) (hcd : ∀ z : S, op d • z = 0) : op (c*d) • t = 0 := by
    rw [op_mul, mul_smul, hcd]
  have h0 : op (∑ i, (x i * a i + y i * b i)) • t = 0 := by
    rw [Finset.op_sum, Finset.sum_smul]
    exact Finset.sum_eq_zero fun i _ => by
      rw [op_add, add_smul, eq _ _ (get U hU (ha i)), eq _ _ (get V hV (hb i)), zero_add]
  rw [hsum, op_one, one_smul] at h0
  exact ht h0

end DartLean.FPFRightSocle

namespace DartLean

open MulOpposite FPFSocle FPFFiniteComponents

universe u

variable {R : Type u} [Ring R]

namespace FPFRightSocle

private def flip {A : Ideal Rᵐᵒᵖ} (hA : RightClosed A) : Ideal R where
  carrier := op ⁻¹' (A : Set Rᵐᵒᵖ)
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact A.add_mem hx hy
  smul_mem' := by
    intro r x hx
    exact hA _ hx (op r)

private theorem rightClosed_flip {A : Ideal Rᵐᵒᵖ} (hA : RightClosed A) : RightClosed (flip hA) :=
  fun _x hx r => A.mul_mem_left (op r) hx

private theorem flip_iSup {ι : Type*} (A : ι → Ideal Rᵐᵒᵖ) (hA : ∀ i, RightClosed (A i)) :
    flip (rightClosed_iSup hA) = ⨆ i, flip (hA i) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨f, hf, he⟩ := (Submodule.mem_iSup_iff_exists_finsupp A (op x)).mp hx
    have hu := congrArg unop he
    rw [Finsupp.sum, Finset.unop_sum, unop_op] at hu
    rw [← hu]
    exact Submodule.sum_mem _ (fun i _ => Submodule.mem_iSup_of_mem i (hf i))
  · exact iSup_le fun i x hx => Submodule.mem_iSup_of_mem i hx

private theorem flip_indep {ι : Type*} {A : ι → Ideal Rᵐᵒᵖ} (hA : ∀ i, RightClosed (A i))
    (hind : iSupIndep A) : iSupIndep (fun i => flip (hA i)) := by
  intro i
  have hinner (j : ι) :
      (⨆ (_ : j ≠ i), flip (hA j)) =
        flip (rightClosed_iSup (fun _ : j ≠ i => hA j)) :=
    by
      by_cases hj : j ≠ i
      · simp only [iSup_pos hj]
      · simp only [iSup_neg hj]
        ext x
        change x = 0 ↔ op x = 0
        exact ⟨fun h => h ▸ op_zero, fun h => op_injective h⟩
  simp_rw [hinner]
  rw [← flip_iSup (fun j => ⨆ (_ : j ≠ i), A j)
    (fun j => rightClosed_iSup (fun _ : j ≠ i => hA j))]
  rw [disjoint_iff_inf_le]
  intro x hx
  have hh := (hind i).le_bot ⟨hx.1, hx.2⟩
  exact op_injective hh

private theorem finite_types (hf : P_79.left R) (hacc : P_89.right R) :
    Finite (isotypicComponents Rᵐᵒᵖ Rᵐᵒᵖ) := by
  classical
  by_contra hn
  let : Infinite (isotypicComponents Rᵐᵒᵖ Rᵐᵒᵖ) := not_finite_iff_infinite.mp hn
  let e := Infinite.natEmbedding (isotypicComponents Rᵐᵒᵖ Rᵐᵒᵖ)
  let A : ℕ → Ideal Rᵐᵒᵖ := fun n => (e n).val
  have hA (n : ℕ) : RightClosed (A n) := fun x hx r =>
    Submodule.IsFullyInvariant.of_mem_isotypicComponents (e n).property
      (LinearMap.toSpanSingleton _ _ r) hx
  have hi : iSupIndep A :=
    ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents Rᵐᵒᵖ Rᵐᵒᵖ)).comp e.injective
  apply not_P_89_right_of_indep hf (fun n => rightClosed_flip (hA n)) _ (flip_indep hA hi) hacc
  intro n hn
  apply (bot_lt_isotypicComponents (e n).property).ne'
  apply le_bot_iff.mp
  intro x hx
  have hz : x.unop ∈ flip (hA n) := hx
  rw [hn] at hz
  exact unop_injective hz

private theorem eval_inj {S : Ideal Rᵐᵒᵖ} [IsSimpleModule Rᵐᵒᵖ S] {s : S} (hs : s ≠ 0) :
    Function.Injective (eval S s) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f h
  rcases f.injective_or_eq_zero with hi | h0
  · exact False.elim (hs (hi (h.trans (map_zero f).symm)))
  · exact h0

private theorem component_finite_left (hf : P_79.left R) (S : Ideal Rᵐᵒᵖ)
    [IsSimpleModule Rᵐᵒᵖ S] :
    ∃ (hA : RightClosed (isotypicComponent Rᵐᵒᵖ Rᵐᵒᵖ S)), HasFiniteUniformDimension R (flip hA) := by
  have hA : RightClosed (isotypicComponent Rᵐᵒᵖ Rᵐᵒᵖ S) := fun x hx r =>
    LinearMap.le_comap_isotypicComponent S (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ r) hx
  let : Nontrivial S := IsSimpleModule.nontrivial Rᵐᵒᵖ S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  let U := LinearMap.range (eval S s)
  have hU0 : U ≠ ⊥ := by
    intro hcon
    let j : H S := ((unopLinearEquiv R).toLinearMap : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] R) ∘ₗ S.subtype
    have hz : eval S s j ∈ U := LinearMap.mem_range_self _ _
    rw [hcon, Submodule.mem_bot] at hz
    exact hs (Subtype.ext (unop_injective hz))
  have hU : IsUniformSubmodule U := by
    refine ⟨hU0, fun L K hL hK hL0 hK0 hLK => ?_⟩
    let C := LinearMap.range (eval S s)
    have hC (W : Ideal R) (hW : W ≤ C) (hW0 : W ≠ ⊥) :
        Submodule.comap (eval S s) W ≠ ⊥ := by
      intro hbot
      apply hW0
      rw [← Submodule.map_comap_eq_self hW, hbot, Submodule.map_bot]
    have hn := hom_uniform S hf _ _ (hC L hL hL0) (hC K hK hK0)
    apply hn
    rw [← Submodule.comap_inf, hLK, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr (eval_inj hs)]
  refine ⟨hA, finite_dim_component hf (rightClosed_flip hA) hU ?_⟩
  intro K hK hKr hK0
  let K' : Ideal Rᵐᵒᵖ :=
    { carrier := unop ⁻¹' (K : Set R)
      zero_mem' := K.zero_mem
      add_mem' := fun hx hy => K.add_mem hx hy
      smul_mem' := fun r _ hx => hKr _ hx r.unop }
  have hK' : K' ≤ isotypicComponent Rᵐᵒᵖ Rᵐᵒᵖ S := fun x hx => hK hx
  have hK'0 : K' ≠ ⊥ := fun hz => hK0 (le_bot_iff.mp fun x hx =>
    op_injective (show op x ∈ (⊥ : Ideal Rᵐᵒᵖ) from hz ▸ (show op x ∈ K' from hx)))
  have : IsSemisimpleModule Rᵐᵒᵖ K' :=
    IsSemisimpleModule.of_injective _ (Submodule.inclusion_injective hK')
  obtain ⟨T, hT, hTsimple⟩ := (IsSemisimpleModule.eq_bot_or_exists_simple_le K').resolve_left hK'0
  obtain ⟨e⟩ := isIsotypicOfType_submodule_iff.mp (.isotypicComponent Rᵐᵒᵖ Rᵐᵒᵖ S) T
    (hT.trans hK')
  let f : H S := ((unopLinearEquiv R).toLinearMap : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] R) ∘ₗ T.subtype ∘ₗ e.symm.toLinearMap
  have hKf : eval S s f ∈ K := hT (e.symm s).property
  have hne : eval S s f ≠ 0 := by
    intro h
    apply hs
    apply e.symm.injective
    rw [map_zero]
    exact Subtype.ext (unop_injective h)
  exact (Submodule.ne_bot_iff _).mpr ⟨eval S s f, ⟨LinearMap.mem_range_self _ _, hKf⟩, hne⟩

private theorem dual_of_finite_left (hf : P_79.left R) (S : Ideal Rᵐᵒᵖ)
    [IsSimpleModule Rᵐᵒᵖ S] {s : S} (hs : s ≠ 0) :
    ∃ (m : ℕ) (a e : Fin m → R),
      (∀ j l, s.val.unop * a j * e l = if j = l then s.val.unop else 0) ∧
      ∀ x, (∀ j, s.val.unop * a j * x = 0) → ∀ y, s.val.unop * y * x = 0 := by
  classical
  obtain ⟨hA, hdim⟩ := component_finite_left hf S
  let : DivisionRing (Module.End Rᵐᵒᵖ S) := Module.End.instDivisionRing
  let B := Module.Free.chooseBasis (Module.End Rᵐᵒᵖ S) S
  let I := Module.Free.ChooseBasisIndex (Module.End Rᵐᵒᵖ S) S
  let q : I → Ideal R := fun i => LinearMap.range (eval S (B i))
  have hle (i : I) : q i ≤ flip hA := by
    intro x hx
    obtain ⟨φ, rfl⟩ := hx
    let φ' : S →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
      ((unopLinearEquiv R).symm.toLinearMap : R →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) ∘ₗ φ
    have hm : LinearMap.range φ' ≤ isotypicComponent Rᵐᵒᵖ Rᵐᵒᵖ S := by
      rcases φ'.injective_or_eq_zero with hh | hh
      · exact le_sSup ⟨(LinearEquiv.ofInjective φ' hh).symm⟩
      · rw [hh, LinearMap.range_zero]
        exact bot_le
    exact hm (LinearMap.mem_range_self φ' (B i))
  have hin : iSupIndep q := by
    intro i
    rw [disjoint_iff_inf_le]
    intro x hx
    obtain ⟨φ, rfl⟩ := hx.1
    obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.mp hx.2
    obtain ⟨r, hr⟩ := exists_basis_selector S B (insert i F) i (B i)
    have hkill : (⨆ j ∈ F, ⨆ (_ : j ≠ i), q j) ≤ leftAnnihilator {r.unop} := by
      refine iSup₂_le fun j hj => iSup_le fun hji => ?_
      rintro _ ⟨g, rfl⟩
      apply mem_leftAnnihilator_singleton.mpr
      change g (B j) * r.unop = 0
      rw [← show r • g (B j) = g (B j) * r.unop from rfl, ← map_smul, hr j (Finset.mem_insert_of_mem hj),
        ite_eq_right hji, map_zero]
    have hx0 := mem_leftAnnihilator_singleton.mp (hkill hF)
    change φ (B i) * r.unop = 0 at hx0
    change φ (B i) = 0
    rw [← show r • φ (B i) = φ (B i) * r.unop from rfl, ← map_smul, hr i (Finset.mem_insert_self _ _),
      ite_eq_left rfl] at hx0
    exact hx0
  have hfini : Finite I := by
    by_contra hn
    let : Infinite I := not_finite_iff_infinite.mp hn
    let emb := Infinite.natEmbedding I
    let Q : ℕ → Submodule R (flip hA) := fun n => Submodule.comap (flip hA).subtype (q (emb n))
    refine hdim ⟨Q, fun n hn => ?_, QuasiContIC.iSupIndep_comap _ Subtype.val_injective (hin.comp emb.injective)⟩
    let j : H S := (unopLinearEquiv R).toLinearMap ∘ₗ S.subtype
    let t : flip hA := ⟨eval S (B (emb n)) j, hle _ (LinearMap.mem_range_self _ _)⟩
    have ht : t ∈ Q n := LinearMap.mem_range_self (eval S (B (emb n))) j
    rw [hn, Submodule.mem_bot] at ht
    exact B.ne_zero (emb n) (Subtype.ext (unop_injective (congrArg Subtype.val ht)))
  let : Fintype I := Fintype.ofFinite I
  let B' := B.reindex (Fintype.equivFin I)
  have ex (j : Fin (Fintype.card I)) : ∃ a : R, (B' j : S) = op a • s := by
    have hspan : Submodule.span Rᵐᵒᵖ {s} = ⊤ := IsSimpleModule.span_singleton_eq_top Rᵐᵒᵖ hs
    have : B' j ∈ Submodule.span Rᵐᵒᵖ {s} := hspan ▸ trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨a.unop, ha.symm⟩
  choose a ha using ex
  have he (l : Fin (Fintype.card I)) : ∃ e : R, ∀ j, op e • B' j = if j = l then s else 0 := by
    obtain ⟨r, hr⟩ := exists_basis_selector S B' Finset.univ l s
    exact ⟨r.unop, fun j => hr j (Finset.mem_univ _)⟩
  choose e he using he
  refine ⟨_, a, e, ?_, ?_⟩
  · intro j l
    have h := congrArg (fun x : S => x.val.unop) (he l j)
    rw [ha] at h
    simpa [apply_ite] using h
  · intro x hx y
    have ht : ∀ j, op x • B' j = 0 := fun j => Subtype.ext (unop_injective (by
      rw [ha]
      exact hx j))
    have hall : ∀ z : S, op x • z = 0 := by
      intro z
      induction B'.span_eq.ge (show z ∈ (⊤ : Submodule (Module.End Rᵐᵒᵖ S) S) by trivial)
          using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; exact ht i
      | zero => simp
      | add z w _ _ hz hw => rw [smul_add, hz, hw, zero_add]
      | smul d z _ hz => rw [smul_comm, hz, smul_zero]
    exact congrArg (fun z : S => z.val.unop) (hall (op y • s))

private theorem fg_component (hf : P_79.left R) (hacc : P_89.right R)
    (J : isotypicComponents Rᵐᵒᵖ Rᵐᵒᵖ) : J.val.FG := by
  classical
  obtain ⟨S, hS, hJ⟩ := J.property
  let : IsSimpleModule Rᵐᵒᵖ S := hS
  let : Nontrivial S := IsSimpleModule.nontrivial Rᵐᵒᵖ S
  let A := isotypicComponent Rᵐᵒᵖ Rᵐᵒᵖ S
  have ht : IsIsotypicOfType Rᵐᵒᵖ A S := IsIsotypicOfType.isotypicComponent Rᵐᵒᵖ Rᵐᵒᵖ S
  obtain ⟨ι, ⟨p⟩⟩ := ht.linearEquiv_finsupp
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨m, a, e, hae, hspan⟩ := dual_of_finite_left hf S hs
  have hfini : Finite ι := by
    by_contra hn
    let : Infinite ι := not_finite_iff_infinite.mp hn
    let z := Infinite.natEmbedding ι
    let v : ℕ → R := fun n => (p.symm (Finsupp.single (z n) s)).val.unop
    have hv (n : ℕ) (x : R) : v n * x = 0 ↔ s.val.unop * x = 0 := by
      have hh : p (op x • p.symm (Finsupp.single (z n) s)) = Finsupp.single (z n) (op x • s) := by
        rw [map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_single]
      constructor
      · intro h
        have h0 : op x • p.symm (Finsupp.single (z n) s) = 0 := Subtype.ext (unop_injective h)
        rw [h0, map_zero] at hh
        exact congrArg (fun x : S => x.val.unop) (by simpa using congrArg (fun f : ι →₀ S => f (z n)) hh.symm)
      · intro h
        have h0 : op x • s = 0 := Subtype.ext (unop_injective h)
        rw [h0, Finsupp.single_zero] at hh
        exact congrArg (fun x : A => x.val.unop) (p.injective (hh.trans (map_zero p).symm))
    refine not_indep_of_type hf hacc (fun h => hs (Subtype.ext (unop_injective h)))
      a e hae hspan v hv ?_
    intro T c hsum i hi
    have hh : ∑ j ∈ T, (op (c j)) • p.symm (Finsupp.single (z j) s) = 0 := by
      apply Subtype.ext
      apply unop_injective
      convert hsum using 1
      · rw [Submodule.coe_sum, Finset.unop_sum]
        rfl
      · rfl
    have hh' := congrArg (fun x : A => p x (z i)) hh
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, map_zero, Finsupp.zero_apply] at hh'
    have hsingle : (∑ j ∈ T, op (c j) • (if z j = z i then s else 0)) = op (c i) • s := by
      simp only [z.injective.eq_iff, smul_ite, smul_zero, Finset.sum_ite_eq', hi, ite_true]
    exact (hv i (c i)).mpr (congrArg (fun x : S => x.val.unop) (hsingle.symm.trans hh'))
  have hfin : Module.Finite Rᵐᵒᵖ A := Module.Finite.equiv p.symm
  rw [hJ]
  exact Module.Finite.iff_fg.mp hfin

private theorem right_socle_fg (hf : P_79.left R) (hacc : P_89.right R) :
    (Ring.socle Rᵐᵒᵖ).FG := by
  let : Finite (isotypicComponents Rᵐᵒᵖ Rᵐᵒᵖ) := finite_types hf hacc
  have he : Ring.socle Rᵐᵒᵖ = ⨆ J : isotypicComponents Rᵐᵒᵖ Rᵐᵒᵖ, J.val := by
    rw [Ring.socle_def]
    apply le_antisymm
    · refine sSup_le fun S hS => ?_
      let J : isotypicComponents Rᵐᵒᵖ Rᵐᵒᵖ := ⟨_, S, hS, rfl⟩
      exact S.le_isotypicComponent.trans (le_iSup (fun J : isotypicComponents Rᵐᵒᵖ Rᵐᵒᵖ => J.val) J)
    · apply iSup_le
      intro J
      obtain ⟨S, hS, hJ⟩ := J.property
      rw [hJ, isotypicComponent]
      exact sSup_le fun T ⟨e⟩ => le_sSup (IsSimpleModule.congr e)
  rw [he]
  exact Submodule.fg_iSup _ (fg_component hf hacc)

end FPFRightSocle

/-- Left FPF and ACC on right annihilators imply finite socle on both sides. -/
@[dart_ring_theorem]
theorem T_101687 : P_79.left R ∧ P_89.right R → P_99.left R ∧ P_99.right R :=
  fun ⟨hf, hacc⟩ => ⟨fg_socle_of_P_89_right hf hacc, FPFRightSocle.right_socle_fg hf hacc⟩

theorem T_101687_mirror : P_79.right R ∧ P_89.left R → P_99.right R ∧ P_99.left R := by
  rintro ⟨hf, hacc⟩
  have hop : P_89.right Rᵐᵒᵖ := RingProperty.right_op_of_left R hacc
  obtain ⟨hl, hr⟩ := T_101687 (R := Rᵐᵒᵖ) ⟨hf, hop⟩
  exact ⟨hl, (RingProperty.left_iff_right_op R).mpr hr⟩

end DartLean
