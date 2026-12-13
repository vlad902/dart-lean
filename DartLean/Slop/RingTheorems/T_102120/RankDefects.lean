module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # Rank and defect bounds for multiplication pairings

Finite defects of a family of singular linear maps, rank bounds from strict
restrictions and from compatible families, represented functionals on a
division-ring bimodule, and the comparison of defects for consecutive
multiplication pairings around the finite cycle of radical blocks.
-/

-- (merged from DartLean/Slop/RingTheorems/T_102120/FiniteDefect.lean)

section

/-! # Finite defects of a family of singular linear maps

For a family of linear maps closed under addition, if every map has a nonzero kernel
and evaluation at each nonzero vector is surjective, the codomain is
finite-dimensional. The rank bound is reduced by quotienting
by the images of two family members. This is the finite-defect step for projective
interpolation in the radical layers of a left dual ring.
-/

namespace DartLean.SemilocalDualRadical

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Module.Finite K V]

omit [Module.Finite K V] in
private theorem ker_add_of_disjoint_range {f g : V →ₗ[K] W}
    (h : Disjoint (LinearMap.range f) (LinearMap.range g)) :
    LinearMap.ker (f + g) = LinearMap.ker f ⊓ LinearMap.ker g := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.add_apply, Submodule.mem_inf]
  constructor
  · intro hx
    have hfx : f x = 0 := (Submodule.disjoint_def.mp h) _ ⟨x, rfl⟩
      ⟨-x, by rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]; exact hx⟩
    exact ⟨hfx, by simpa [hfx] using hx⟩
  · rintro ⟨hf, hg⟩
    rw [hf, hg, add_zero]

private theorem ker_le_of_disjoint_range_of_rank_bound {g t : V →ₗ[K] W}
    (h : Disjoint (LinearMap.range g) (LinearMap.range t))
    (hr : Module.finrank K (LinearMap.range (g + t)) ≤ Module.finrank K (LinearMap.range g)) :
    LinearMap.ker g ≤ LinearMap.ker t := by
  have hg := g.finrank_range_add_finrank_ker
  have hgt := (g + t).finrank_range_add_finrank_ker
  have hfin : Module.finrank K (LinearMap.ker g) ≤ Module.finrank K (LinearMap.ker (g + t)) := by
    omega
  rw [ker_add_of_disjoint_range h] at hfin
  have hEq := Submodule.eq_of_le_of_finrank_le inf_le_left hfin
  exact hEq ▸ inf_le_right

private theorem range_finrank_quotient_le (L : Submodule K W) (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range (L.mkQ.comp f)) ≤ Module.finrank K (LinearMap.range f) := by
  let g := L.mkQ.comp (LinearMap.range f).subtype
  have he : LinearMap.range g = LinearMap.range (L.mkQ.comp f) := by
    change LinearMap.range (L.mkQ.comp (LinearMap.range f).subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.range_comp]
  rw [← he]
  exact g.finrank_range_le

private theorem range_finrank_quotient_lt (L : Submodule K W) (f : V →ₗ[K] W)
    (h : ¬ Disjoint (LinearMap.range f) L) :
    Module.finrank K (LinearMap.range (L.mkQ.comp f)) < Module.finrank K (LinearMap.range f) := by
  let g := L.mkQ.comp (LinearMap.range f).subtype
  have he : LinearMap.range g = LinearMap.range (L.mkQ.comp f) := by
    change LinearMap.range (L.mkQ.comp (LinearMap.range f).subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.range_comp]
  have hne : LinearMap.ker g ≠ ⊥ := by
    rw [disjoint_iff] at h
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    intro hz
    have hh : (⟨w, hw.1⟩ : LinearMap.range f) ∈ g.ker :=
      LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero L).2 hw.2)
    rw [hz, Submodule.mem_bot] at hh
    exact hw0 (congrArg Subtype.val hh)
  have hpos : 0 < Module.finrank K g.ker :=
    Nat.pos_of_ne_zero (fun hzero => hne (Submodule.finrank_eq_zero.mp hzero))
  have hfin := g.finrank_range_add_finrank_ker
  rw [← he]
  omega

/-- If every member has rank strictly less than the dimension of its source, surjective
evaluation at every nonzero vector forces a finite-dimensional target. -/
theorem finite_of_addSubgroup_rank_bound [Nontrivial V] (H : AddSubgroup (V →ₗ[K] W))
    (he : ∀ v : V, v ≠ 0 → ∀ w : W, ∃ f ∈ H, f v = w)
    (r : ℕ) (hr : r < Module.finrank K V)
    (hb : ∀ f ∈ H, Module.finrank K (LinearMap.range f) ≤ r) : Module.Finite K W := by
  classical
  induction r generalizing W with
  | zero =>
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have : Subsingleton W := subsingleton_of_forall_eq 0 (fun w => by
      obtain ⟨f, hf, rfl⟩ := he v hv w
      exact LinearMap.congr_fun
        (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hb f hf)))) v)
    infer_instance
  | succ r ih =>
    by_cases hmax : ∃ f ∈ H, Module.finrank K (LinearMap.range f) = r + 1
    swap
    · exact ih H he (by omega) fun f hf =>
        Nat.le_of_lt_succ (lt_of_le_of_ne (hb f hf) (fun h => hmax ⟨f, hf, h⟩))
    obtain ⟨f, hf, hfr⟩ := hmax
    rcases subsingleton_or_nontrivial W with hW | hW
    · infer_instance
    have hker : LinearMap.ker f ≠ ⊥ := by
      intro hzero
      have hh := f.finrank_range_add_finrank_ker
      rw [hzero, finrank_bot, Nat.add_zero, hfr] at hh
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨t, ht, htv⟩ := he v hv0 w
    let L := LinearMap.range f ⊔ LinearMap.range t
    have hdrop (g : V →ₗ[K] W) (hg : g ∈ H) (hgr : Module.finrank K (LinearMap.range g) = r + 1) :
        ¬ Disjoint (LinearMap.range g) L := by
      intro hd
      have hgf := Disjoint.mono_right le_sup_left hd
      have hgt := Disjoint.mono_right le_sup_right hd
      have hfg := ker_le_of_disjoint_range_of_rank_bound hgf.symm
        (by rw [hfr]; exact hb (f + g) (H.add_mem hf hg))
      have hgt' := ker_le_of_disjoint_range_of_rank_bound hgt
        (by rw [hgr]; exact hb (g + t) (H.add_mem hg ht))
      exact hw (htv ▸ LinearMap.mem_ker.mp (hgt' (hfg hv)))
    let postcompose : (V →ₗ[K] W) →+ (V →ₗ[K] (W ⧸ L)) :=
      { toFun := fun g => L.mkQ.comp g
        map_zero' := by ext; simp
        map_add' := by intro f g; ext; simp }
    let H' := H.map postcompose
    have he' (v : V) (hv : v ≠ 0) (z : W ⧸ L) : ∃ g ∈ H', g v = z := by
      obtain ⟨y, rfl⟩ := L.mkQ_surjective z
      obtain ⟨g, hg, hgy⟩ := he v hv y
      exact ⟨postcompose g, ⟨g, hg, rfl⟩, congrArg L.mkQ hgy⟩
    have hb' (g : V →ₗ[K] (W ⧸ L)) (hg : g ∈ H') :
        Module.finrank K (LinearMap.range g) ≤ r := by
      obtain ⟨g, hg, rfl⟩ := hg
      change Module.finrank K (LinearMap.range (L.mkQ.comp g)) ≤ r
      by_cases hgr : Module.finrank K (LinearMap.range g) = r + 1
      · have hlt := range_finrank_quotient_lt L g (hdrop g hg hgr)
        rw [hgr] at hlt
        exact Nat.le_of_lt_succ hlt
      · exact (range_finrank_quotient_le L g).trans
          (Nat.le_of_lt_succ (lt_of_le_of_ne (hb g hg) hgr))
    have := ih H' he' (by omega) hb'
    have : Module.Finite K L := Module.Finite.iff_fg.mpr
      ((Module.Finite.iff_fg.mp (inferInstance : Module.Finite K (LinearMap.range f))).sup
        (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K (LinearMap.range t))))
    exact Module.Finite.of_submodule_quotient L

section Projective

variable {D E : Type*} [DivisionRing D] [Module K D]
  [Module.Finite K D] [AddCommGroup E] [Module D E] [Module K E] [IsScalarTower K D E]

/-- If a subspace meets all lines over a finite division-ring extension, its quotient over the
smaller division ring has finite dimension. Opposite division rings give the right-sided form. -/
theorem finite_quotient_of_meets_lines (P : Submodule K E)
    (hP : ∀ x : E, ∃ d : D, d ≠ 0 ∧ d • x ∈ P) : Module.Finite K (E ⧸ P) := by
  let act : E →+ (D →ₗ[K] E ⧸ P) :=
    { toFun := fun x => P.mkQ.comp
        ({ toFun := fun d => d • x
           map_add' := fun a b => add_smul a b x
           map_smul' := fun k d => smul_assoc k d x } : D →ₗ[K] E)
      map_zero' := by ext; simp
      map_add' := by intro x y; ext d; simp [smul_add] }
  have he (d : D) (hd : d ≠ 0) (v : E ⧸ P) : ∃ f ∈ act.range, f d = v := by
    obtain ⟨x, rfl⟩ := P.mkQ_surjective v
    refine ⟨act (d⁻¹ • x), ⟨_, rfl⟩, ?_⟩
    change P.mkQ (d • (d⁻¹ • x)) = P.mkQ x
    rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
  have hb (f : D →ₗ[K] E ⧸ P) (hf : f ∈ act.range) :
      Module.finrank K (LinearMap.range f) ≤ Module.finrank K D - 1 := by
    obtain ⟨x, rfl⟩ := hf
    obtain ⟨d, hd, hx⟩ := hP x
    have hk : (act x).ker ≠ ⊥ := by
      intro hzero
      have hh : d ∈ (act x).ker :=
        LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero P).2 hx)
      exact hd ((Submodule.mem_bot _).mp (hzero ▸ hh))
    have hr : 0 < Module.finrank K (act x).ker :=
      Nat.pos_of_ne_zero (fun h => hk (Submodule.finrank_eq_zero.mp h))
    have hf := (act x).finrank_range_add_finrank_ker
    omega
  have hp : 0 < Module.finrank K D := Module.finrank_pos
  exact finite_of_addSubgroup_rank_bound act.range he _ (by omega) hb

end Projective

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/LayerRanks.lean)

section

/-! # Rank growth for consecutive multiplication pairings

If a space of functionals meets every line over the output division ring, its
cardinality controls the cardinality of the full dual. When the input rank is
infinite and at least the two division-ring cardinalities, the rank of the space
of representing functionals is consequently at least the exponential of the
input rank. This is the growth obstruction along the finite cycle of blocks.
-/

namespace DartLean.SemilocalDualRadical

open Cardinal

universe u

variable {B D M W : Type u} [DivisionRing B] [DivisionRing D]
  [AddCommGroup M] [Module D M] [AddCommGroup W] [Module B W]

private theorem two_le_card_divisionRing (D : Type u) [DivisionRing D] : 2 ≤ #D := by
  have h : #(ULift.{u} Bool) ≤ #D :=
    mk_le_of_injective (f := fun b : ULift.{u} Bool => if b.down then (1 : D) else 0) (by
      rintro ⟨x⟩ ⟨y⟩ he
      cases x <;> cases y <;> simp_all)
  simpa using h

omit [DivisionRing D] [AddCommGroup M] [Module D M] in
private theorem rank_eq_card_of_large
    (hinf : ℵ₀ ≤ #W) (hB : #B < #W) : Module.rank B W = #W := by
  classical
  let b := Module.Free.chooseBasis B W
  let ι := Module.Free.ChooseBasisIndex B W
  have he : #W = #(ι →₀ B) := mk_congr b.repr.toEquiv
  have hι : #ι = Module.rank B W := b.mk_eq_rank''
  by_cases h : Infinite ι
  · rw [he, mk_finsupp_of_infinite] at hB
    rw [← hι, he, mk_finsupp_of_infinite, max_eq_left
      ((lt_max_iff.mp hB).resolve_right (lt_irrefl _)).le]
  · have : Finite ι := not_infinite_iff_finite.mp h
    by_cases h' : Infinite B
    · have hN : Nontrivial W := by
        have : Infinite W := infinite_iff.mpr hinf
        infer_instance
      have : Nonempty ι := b.index_nonempty
      rw [he, mk_finsupp_of_infinite'] at hB
      exact False.elim <| ((lt_max_iff.mp hB).resolve_right (lt_irrefl _)).not_ge
        ((lt_aleph0_of_finite ι).le.trans (aleph0_le_mk B))
    · have : Finite B := not_infinite_iff_finite.mp h'
      have : Fintype ι := Fintype.ofFinite ι
      have : Finite (ι →₀ B) := Finite.of_injective _ DFunLike.coe_injective
      exact False.elim ((lt_aleph0_of_finite (ι →₀ B)).not_ge (he ▸ hinf))

private theorem card_functionals :
    #(M →ₗ[D] D) = #D ^ Module.rank D M := by
  let b := Module.Free.chooseBasis D M
  rw [← mk_congr (b.constr Dᵐᵒᵖ).toEquiv, mk_arrow, lift_id, lift_id, b.mk_eq_rank'']

/-- Projective interpolation forces exponential rank growth when the source rank
is infinite and at least the two scalar cardinalities. -/
theorem power_rank_le_rank_of_meets_lines (j : W → (M →ₗ[D] D))
    (hJ : ∀ f, ∃ d : D, d ≠ 0 ∧ ∃ w, MulOpposite.op d • f = j w)
    (hinf : ℵ₀ ≤ Module.rank D M)
    (hD : #D ≤ Module.rank D M) (hB : #B ≤ Module.rank D M) :
    2 ^ Module.rank D M ≤ Module.rank B W := by
  let E := M →ₗ[D] D
  let κ := Module.rank D M
  let ψ : D × W → E := fun (d, w) => MulOpposite.op d • j w
  have hψ : Function.Surjective ψ := by
    intro f
    obtain ⟨d, hd, w, hw⟩ := hJ f
    refine ⟨(d⁻¹, w), ?_⟩
    change MulOpposite.op d⁻¹ • j w = f
    rw [← hw, smul_smul, ← MulOpposite.op_mul, mul_inv_cancel₀ hd]
    exact one_smul _ _
  have hpow : 2 ^ κ ≤ #E := card_functionals (D := D) (M := M) ▸
    power_le_power_right (two_le_card_divisionRing D)
  have hprod : 2 ^ κ ≤ #D * #W := by
    have := hpow.trans (mk_le_of_surjective hψ)
    rwa [mk_prod, lift_id, lift_id] at this
  have hmax := mul_eq_max' ((hinf.trans (cantor κ).le).trans hprod)
  have hW : 2 ^ κ ≤ #W :=
    (le_max_iff.mp (hmax ▸ hprod)).resolve_left ((hD.trans_lt (cantor κ)).not_ge)
  rw [rank_eq_card_of_large ((hinf.trans (cantor κ).le).trans hW)
    ((hB.trans_lt (cantor κ)).trans_le hW)]
  exact hW

/-- A nonzero space with two division-ring actions has large rank over the
smaller scalar ring if the larger scalar ring is infinite. -/
theorem rank_lower_of_larger_scalar {A C Z : Type u} [DivisionRing A] [DivisionRing C]
    [AddCommGroup Z] [Module A Z] [Module C Z] [Nontrivial Z]
    (hinf : ℵ₀ ≤ #C) (hAC : #A < #C) : #C ≤ Module.rank A Z := by
  obtain ⟨z, hz⟩ := exists_ne (0 : Z)
  have hc : #C ≤ #Z := mk_le_of_injective (f := fun c : C => c • z) (by
    intro x y he
    apply sub_eq_zero.mp
    change x • z = y • z at he
    have hh : (x - y) • z = 0 := by rw [sub_smul, he, sub_self]
    exact (smul_eq_zero.mp hh).resolve_right hz)
  rw [rank_eq_card_of_large (hinf.trans hc) (hAC.trans_le hc)]
  exact hc

/-- A strict rank increase at or above a threshold cannot persist along a
self-map of a finite index type. -/
theorem rank_lt_of_finite_transition {ι : Type*} [Finite ι]
    (r : ι → Cardinal.{u}) (next : ι → ι) (c : Cardinal.{u})
    (hg : ∀ i, c ≤ r i → r i < r (next i)) (i : ι) : r i < c := by
  by_contra! hi
  let f : ℕ → ι := fun n => next^[n] i
  have hc (n : ℕ) : c ≤ r (f n) := by
    induction n with
    | zero => exact hi
    | succ n ih =>
      change c ≤ r (next^[n + 1] i)
      rw [Function.iterate_succ_apply']
      exact ih.trans (hg (f n) ih).le
  have hf : StrictMono (r ∘ f) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change r (f n) < r (next^[n + 1] i)
    rw [Function.iterate_succ_apply']
    exact hg (f n) (hc n)
  have : Finite ℕ := Finite.of_injective f fun _ _ h => hf.injective (congrArg r h)
  exact (not_finite ℕ).elim

/-- If a subspace meets all output lines, right translates by a left basis of
the output division ring over the smaller ring generate the whole space. -/
theorem rank_le_leftDegree_mul_rank_of_meets_lines {A C E : Type u}
    [DivisionRing A] [DivisionRing C] [AddCommGroup E] [Module B E]
    [Module Cᵐᵒᵖ E] [SMulCommClass Cᵐᵒᵖ B E]
    (τ : A →+* C) (P : Submodule B E)
    (hclosed : ∀ a : A, ∀ e ∈ P, MulOpposite.op (τ a) • e ∈ P)
    (hmeets : ∀ e : E, ∃ d : C, d ≠ 0 ∧ MulOpposite.op d • e ∈ P) :
    letI : Module A C := Module.compHom C τ
    Module.rank B E ≤ Module.rank A C * Module.rank B P := by
  let : Module A C := Module.compHom C τ
  let b := Module.Free.chooseBasis A C
  let ι := Module.Free.ChooseBasisIndex A C
  let φ (i : ι) : P →ₗ[B] E :=
    { toFun := fun e => MulOpposite.op (b i) • e.val
      map_add' _ _ := smul_add _ _ _
      map_smul' _ _ := smul_comm _ _ _ }
  let f : (ι →₀ P) →ₗ[B] E := Finsupp.lsum ℕ φ
  have hf : Function.Surjective f := by
    intro e
    obtain ⟨d, hd, he⟩ := hmeets e
    let w : P := ⟨MulOpposite.op d • e, he⟩
    let a := b.repr d⁻¹
    let v (i : ι) : P := ⟨MulOpposite.op (τ (a i)) • w.val, hclosed _ _ w.property⟩
    have hv (i : ι) (hi : i ∉ a.support) : v i = 0 := by
      apply Subtype.ext
      change MulOpposite.op (τ (a i)) • w.val = 0
      rw [Finsupp.notMem_support_iff.mp hi, map_zero]
      exact zero_smul _ _
    let g : ι →₀ P := Finsupp.onFinset a.support v (fun i hi => by
      by_contra hn
      exact hi (hv i hn))
    refine ⟨g, ?_⟩
    have hd' : d⁻¹ = ∑ i ∈ a.support, τ (a i) * b i := by
      change d⁻¹ = a.sum fun i x => x • b i
      exact (b.linearCombination_repr d⁻¹).symm
    have hsum : ∑ i ∈ a.support, φ i (v i) = e := by
      calc
        _ = ∑ i ∈ a.support, MulOpposite.op (τ (a i) * b i) • w.val := by
          apply Finset.sum_congr rfl
          intro i _
          change MulOpposite.op (b i) • (MulOpposite.op (τ (a i)) • w.val) = _
          rw [smul_smul, MulOpposite.op_mul]
        _ = MulOpposite.op d⁻¹ • w.val := by
          rw [hd', ← Finset.sum_smul]
          congr 1
          exact (map_sum (MulOpposite.opAddEquiv : C ≃+ Cᵐᵒᵖ) _ _).symm
        _ = e := by
          change MulOpposite.op d⁻¹ • (MulOpposite.op d • e) = e
          rw [smul_smul, ← MulOpposite.op_mul, mul_inv_cancel₀ hd]
          exact one_smul _ _
    change Finsupp.lsum ℕ φ g = e
    rw [Finsupp.lsum_apply]
    rw [Finsupp.sum_onFinset _ _ _ _ (fun i _ => map_zero (φ i))]
    exact hsum
  have he := f.rank_le_of_surjective hf
  rw [rank_finsupp', b.mk_eq_rank''] at he
  exact he

/-- If the full functional space has large rank and the representing subspace has
small rank, the left degree of the scalar embedding must be large. -/
theorem leftDegree_ge_of_rank_gap {A C E : Type u}
    [DivisionRing A] [DivisionRing C] [AddCommGroup E] [Module B E]
    [Module Cᵐᵒᵖ E] [SMulCommClass Cᵐᵒᵖ B E]
    (τ : A →+* C) (P : Submodule B E)
    (hclosed : ∀ a : A, ∀ e ∈ P, MulOpposite.op (τ a) • e ∈ P)
    (hmeets : ∀ e : E, ∃ d : C, d ≠ 0 ∧ MulOpposite.op d • e ∈ P)
    {c : Cardinal.{u}} (hinf : ℵ₀ ≤ c) (hE : c ≤ Module.rank B E) (hP : Module.rank B P < c) :
    letI : Module A C := Module.compHom C τ
    c ≤ Module.rank A C := by
  let : Module A C := Module.compHom C τ
  have h := hE.trans (rank_le_leftDegree_mul_rank_of_meets_lines τ P hclosed hmeets)
  rw [mul_eq_max' (hinf.trans h)] at h
  exact (le_max_iff.mp h).resolve_right hP.not_ge

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/CompatibleFunctionals.lean)

section

/-! # A rank bound from a sequence of strict restrictions

A sequence of surjective linear restriction maps with nonzero kernels yields
a subspace of its inverse limit isomorphic to a countable product of copies of
the scalar division ring. This gives the required rank lower bound for full
functional spaces on increasing sequences of sub-bimodules.
-/

namespace DartLean.SemilocalDualRadical

open Cardinal

universe u

variable {B : Type u} [DivisionRing B]
  {V : ℕ → Type u} [∀ n, AddCommGroup (V n)] [∀ n, Module B (V n)]

/-- Families compatible with the adjacent restriction maps. -/
def compatibleFamilies (p : ∀ n : ℕ, V (n + 1) →ₗ[B] V n) :
    Submodule B (∀ n, V n) where
  carrier := {x | ∀ n, p n (x (n + 1)) = x n}
  zero_mem' n := map_zero (p n)
  add_mem' hx hy n := by simp only [Pi.add_apply, map_add, hx n, hy n]
  smul_mem' a _ hx n := by simp only [Pi.smul_apply, map_smul, hx n]

/-- A simultaneous extension of all compatible choices has rank at least that
of a countable product, provided every restriction has nonzero kernel. -/
theorem rank_lower_of_compatibleFamilies {F : Type u} [AddCommGroup F] [Module B F]
    (p : ∀ n : ℕ, V (n + 1) →ₗ[B] V n) (hp : ∀ n, Function.Surjective (p n))
    (hk : ∀ n, (p n).ker ≠ ⊥)
    (restrict : F →ₗ[B] compatibleFamilies p) (hr : Function.Surjective restrict) :
    max ℵ₀ #B ≤ Module.rank B F := by
  classical
  choose q hq using fun n =>
    (p n).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hp n))
  choose z hz hz0 using fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hk n)
  have hqr (n : ℕ) (x : V n) : p n (q n x) = x := LinearMap.congr_fun (hq n) x
  let seq (a : ℕ → B) : ∀ n, V n :=
    Nat.rec 0 fun n x => q n x + a n • z n
  have hseq (a : ℕ → B) (n : ℕ) :
      seq a (n + 1) = q n (seq a n) + a n • z n := rfl
  have hcompat (a : ℕ → B) : seq a ∈ compatibleFamilies p := by
    intro n
    rw [hseq, map_add, hqr, map_smul, LinearMap.mem_ker.mp (hz n), smul_zero, add_zero]
  let e : (ℕ → B) →ₗ[B] compatibleFamilies p :=
    { toFun := fun a => ⟨seq a, hcompat a⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext n
        change seq (a + b) n = seq a n + seq b n
        induction n with
        | zero => change (0 : V 0) = 0 + 0; simp
        | succ n ih =>
          simp only [hseq, ih, map_add, Pi.add_apply, add_smul]
          abel
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext n
        change seq (c • a) n = c • seq a n
        induction n with
        | zero => change (0 : V 0) = c • 0; simp
        | succ n ih =>
          simp only [hseq, ih, map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add] }
  have he : Function.Injective e := by
    intro a b hab
    funext n
    have hs (m : ℕ) : seq a m = seq b m :=
      congrFun (congrArg Subtype.val hab) m
    have h := hs (n + 1)
    rw [hseq, hseq, hs n, add_right_inj] at h
    exact smul_left_injective B (hz0 n) h
  exact (max_aleph0_card_le_rank_fun_nat B).trans
    ((e.rank_le_of_injective he).trans (restrict.rank_le_of_surjective hr))

section Restrictions

variable {D M : Type u} [DivisionRing D] [AddCommGroup M] [Module D M]

/-- A compatible family on an increasing sequence of subspaces is the restriction
of a global functional. -/
theorem exists_extend_of_compatible_restrictions (X : ℕ → Submodule D M) (hX : Monotone X)
    (g : ∀ n, X n →ₗ[D] D)
    (hg : ∀ n (x : X n), g (n + 1) ⟨x, hX n.le_succ x.property⟩ = g n x) :
    ∃ G : M →ₗ[D] D, ∀ n (x : X n), G x = g n x := by
  classical
  have hc : ∀ (i j : ℕ) (h : i ≤ j) (x : X i), g j ⟨x, hX h x.property⟩ = g i x := by
    intro i j h x
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact (hg j ⟨x, hX h x.property⟩).trans ih
  let U := ⨆ n, X n
  choose i hi using fun x : U =>
    (Submodule.mem_iSup_of_directed X hX.directed_le).mp x.property
  let val (x : U) : D := g (i x) ⟨x, hi x⟩
  have hval (x : U) (n : ℕ) (hx : (x : M) ∈ X n) :
      val x = g n ⟨x, hx⟩ :=
    (hc (i x) (max (i x) n) (le_max_left _ _) ⟨x, hi x⟩).symm.trans
      (hc n (max (i x) n) (le_max_right _ _) ⟨x, hx⟩)
  let G₀ : U →ₗ[D] D :=
    { toFun := val
      map_add' := by
        intro x y
        let n := max (i x) (i y)
        have hx := hX (le_max_left (i x) (i y)) (hi x)
        have hy := hX (le_max_right (i x) (i y)) (hi y)
        rw [hval (x + y) n ((X n).add_mem hx hy), hval x n hx, hval y n hy]
        exact map_add (g n) ⟨x, hx⟩ ⟨y, hy⟩
      map_smul' := by
        intro a x
        rw [hval (a • x) (i x) ((X (i x)).smul_mem a (hi x))]
        exact map_smul (g (i x)) a ⟨x, hi x⟩ }
  obtain ⟨G, hG⟩ := LinearMap.exists_extend G₀
  refine ⟨G, fun n x => ?_⟩
  let y : U := ⟨x, le_iSup X n x.property⟩
  exact (LinearMap.congr_fun hG y).trans (hval y n x.property)

/-- A strict sequence of subspaces whose restrictions are linear for a second
scalar action forces the full dual to have large rank for that second action. -/
theorem rank_lower_of_strict_restrictions (X : ℕ → Submodule D M) (hX : StrictMono X)
    [Module B (M →ₗ[D] D)] [∀ n, Module B (X n →ₗ[D] D)]
    (p : ∀ n : ℕ, (X (n + 1) →ₗ[D] D) →ₗ[B] (X n →ₗ[D] D))
    (q : ∀ n : ℕ, (M →ₗ[D] D) →ₗ[B] (X n →ₗ[D] D))
    (hp : ∀ n f (x : X n), p n f x = f ⟨x, hX.monotone n.le_succ x.property⟩)
    (hq : ∀ n f (x : X n), q n f x = f x) :
    max ℵ₀ #B ≤ Module.rank B (M →ₗ[D] D) := by
  let restrict : (M →ₗ[D] D) →ₗ[B] compatibleFamilies p :=
    { toFun f := ⟨fun n => q n f, fun n => by ext x; rw [hp, hq, hq]⟩
      map_add' f g := by apply Subtype.ext; funext n; exact map_add (q n) f g
      map_smul' a f := by apply Subtype.ext; funext n; exact map_smul (q n) a f }
  refine rank_lower_of_compatibleFamilies (V := fun n => X n →ₗ[D] D) p ?_ ?_ restrict ?_
  · intro n f
    let j := Submodule.inclusion (hX.monotone n.le_succ)
    have hker : LinearMap.ker j = ⊥ := LinearMap.ker_eq_bot.mpr fun x y he => by
      have h : (j x).val = (j y).val := congrArg Subtype.val he
      exact Subtype.ext h
    obtain ⟨l, hl⟩ := j.exists_leftInverse_of_injective hker
    refine ⟨f.comp l, ?_⟩
    ext x
    exact (hp n _ x).trans (congrArg f (LinearMap.congr_fun hl x))
  · intro n hzero
    let j := Submodule.inclusion (hX.monotone n.le_succ)
    obtain ⟨x, hx', hx⟩ := exists_mem_notMem_of_lt (hX n.lt_succ_self)
    let y : X (n + 1) := ⟨x, hx'⟩
    have hy : y ∉ j.range := by
      rintro ⟨z, hz⟩
      have he : z.val = x := congrArg Subtype.val hz
      exact hx (he ▸ z.property)
    obtain ⟨f, hf, hfy⟩ := LinearMap.exists_extend_of_notMem
      (0 : (LinearMap.range j) →ₗ[D] D) hy (1 : D)
    have hfker : f ∈ (p n).ker := by
      apply LinearMap.mem_ker.mpr
      ext z
      exact (hp n f z).trans (LinearMap.congr_fun hf ⟨j z, ⟨z, rfl⟩⟩)
    have hf0 : f = 0 := (Submodule.mem_bot _).mp (hzero ▸ hfker)
    rw [hf0] at hfy
    exact zero_ne_one hfy
  · intro g
    have hg (n : ℕ) (x : X n) : g.val (n + 1) ⟨x, hX.monotone n.le_succ x.property⟩ =
        g.val n x :=
      (hp n _ x).symm.trans (LinearMap.congr_fun (g.property n) x)
    obtain ⟨f, hf⟩ := exists_extend_of_compatible_restrictions X hX.monotone g.val hg
    refine ⟨f, Subtype.ext (funext fun n => ?_)⟩
    exact LinearMap.ext fun x => (hq n f x).trans (hf n x)

end Restrictions

section BimoduleRestrictions

open MulOpposite

variable {D M : Type u} [DivisionRing D] [AddCommGroup M] [Module D M]
  [Module Bᵐᵒᵖ M] [SMulCommClass D Bᵐᵒᵖ M]

/-- The right scalar action is linear for the original left action. -/
def rightScalarOperator (b : Bᵐᵒᵖ) : M →ₗ[D] M where
  toFun x := b • x
  map_add' := smul_add b
  map_smul' a x := (smul_comm a b x).symm

/-- View the functional space as a left module by precomposing with the right
scalar action on the input. -/
abbrev precompositionModule : Module B (M →ₗ[D] D) where
  smul b f := f.comp (rightScalarOperator (op b))
  one_smul f := LinearMap.ext fun x => by change f (op (1 : B) • x) = f x; rw [op_one, one_smul]
  mul_smul b c f := LinearMap.ext fun x => by
    change f (op (b * c) • x) = f (op c • op b • x)
    rw [op_mul, mul_smul]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul b c f := LinearMap.ext fun x => by
    change f (op (b + c) • x) = f (op b • x) + f (op c • x)
    rw [op_add, add_smul, map_add]
  zero_smul f := by
    change f.comp (rightScalarOperator (op (0 : B))) = 0
    apply LinearMap.ext
    intro x
    change f (op (0 : B) • x) = 0
    rw [op_zero, zero_smul, map_zero]

variable (X : Submodule D M) (hX : ∀ b : Bᵐᵒᵖ, ∀ x ∈ X, b • x ∈ X)

/-- The same subgroup, viewed as a submodule for the right scalar action. -/
def rightSubspace : Submodule Bᵐᵒᵖ M where
  carrier := X
  zero_mem' := X.zero_mem
  add_mem' := X.add_mem
  smul_mem' := hX

abbrev rightSubspaceModule : Module Bᵐᵒᵖ X :=
  inferInstanceAs (Module Bᵐᵒᵖ (rightSubspace X hX))

theorem rightSubspaceComm :
    letI := rightSubspaceModule X hX
    SMulCommClass D Bᵐᵒᵖ X :=
  let := rightSubspaceModule X hX
  ⟨fun a b x => Subtype.ext (smul_comm a b x.val)⟩

/-- A strictly ascending chain of sub-bimodules yields the countable-product rank
bound for the full functional space with its precomposition action. -/
theorem rank_lower_of_strict_bimodule_chain (Xs : ℕ → Submodule D M) (hs : StrictMono Xs)
    (hstable : ∀ n (b : Bᵐᵒᵖ) (x : M), x ∈ Xs n → b • x ∈ Xs n) :
    letI : Module B (M →ₗ[D] D) := precompositionModule
    max ℵ₀ #B ≤ Module.rank B (M →ₗ[D] D) := by
  let : Module B (M →ₗ[D] D) := precompositionModule
  let (n : ℕ) : Module Bᵐᵒᵖ (Xs n) := rightSubspaceModule (Xs n) (hstable n)
  let (n : ℕ) : SMulCommClass D Bᵐᵒᵖ (Xs n) := rightSubspaceComm (Xs n) (hstable n)
  let (n : ℕ) : Module B (Xs n →ₗ[D] D) := precompositionModule
  let p (n : ℕ) : (Xs (n + 1) →ₗ[D] D) →ₗ[B] (Xs n →ₗ[D] D) :=
    { toFun f := f.comp (Submodule.inclusion (hs.monotone n.le_succ))
      map_add' _ _ := rfl
      map_smul' a f := by
        ext x
        change f (op a • (Submodule.inclusion (hs.monotone n.le_succ) x)) =
          f (Submodule.inclusion (hs.monotone n.le_succ) (op a • x))
        exact congrArg f (Subtype.ext rfl) }
  let q (n : ℕ) : (M →ₗ[D] D) →ₗ[B] (Xs n →ₗ[D] D) :=
    { toFun f := f.comp (Xs n).subtype
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact rank_lower_of_strict_restrictions Xs hs p q (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end BimoduleRestrictions

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/DefectChains.lean)

section

/-! # Finite defects along chains of annihilators

A subspace of division-ring-valued functionals gives a defect space by quotienting
the full space of functionals. An ascending chain in the domain induces a descending
chain in that defect space. When adjacent terms in the defect space coincide,
every functional on the intervening quotient is represented by a functional from
the given subspace that vanishes on the smaller term.
-/

namespace DartLean.SemilocalDualRadical

section Functionals

variable {D K M : Type*} [DivisionRing D] [DivisionRing K] [AddCommGroup M]
  [Module D M] [Module K D] [SMulCommClass D K D]

/-- Restriction of functionals to a left subspace is linear for the output scalar action. -/
def restrictFunctional (X : Submodule D M) :
    (M →ₗ[D] D) →ₗ[K] (X →ₗ[D] D) where
  toFun f := f.comp X.subtype
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp] theorem restrictFunctional_apply (X : Submodule D M) (f : M →ₗ[D] D) (x : X) :
    restrictFunctional (K := K) X f x = f x := rfl

/-- Functionals vanishing on a given term of a chain in the domain. -/
def vanishingOn (X : Submodule D M) : Submodule K (M →ₗ[D] D) :=
  (restrictFunctional (K := K) X).ker

@[simp] theorem mem_vanishingOn {X : Submodule D M} {f : M →ₗ[D] D} :
    f ∈ vanishingOn (K := K) X ↔ ∀ x ∈ X, f x = 0 := by
  rw [vanishingOn, LinearMap.mem_ker, LinearMap.ext_iff]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.property⟩

theorem vanishingOn_antitone : Antitone (vanishingOn (K := K) (D := D) (M := M)) := by
  intro X Y h f hf
  exact mem_vanishingOn.mpr fun x hx => mem_vanishingOn.mp hf x (h hx)

/-- The image in the fixed defect quotient of the functionals vanishing on `X`. -/
def defectImage (W : Submodule K (M →ₗ[D] D)) (X : Submodule D M) :
    Submodule K ((M →ₗ[D] D) ⧸ W) :=
  (vanishingOn X).map W.mkQ

theorem defectImage_antitone (W : Submodule K (M →ₗ[D] D)) :
    Antitone (defectImage W) := fun _ _ h => Submodule.map_mono (vanishingOn_antitone h)

/-- Equality of defect images gives a representing functional vanishing on the smaller
term, with any prescribed values on the larger term that are zero on the smaller one. -/
theorem exists_representative_of_defectImage_eq (W : Submodule K (M →ₗ[D] D))
    {X Y : Submodule D M} (hXY : X ≤ Y) (h : defectImage W X = defectImage W Y)
    (g : Y →ₗ[D] D) (hg : ∀ x : Y, (x : M) ∈ X → g x = 0) :
    ∃ f ∈ W ⊓ vanishingOn X, restrictFunctional (K := K) Y f = g := by
  obtain ⟨F, hF⟩ := LinearMap.exists_extend g
  have hFY (x : Y) : F x = g x := LinearMap.congr_fun hF x
  have hFX : F ∈ vanishingOn (K := K) X :=
    mem_vanishingOn.mpr fun x hx => (hFY ⟨x, hXY hx⟩).trans (hg ⟨x, hXY hx⟩ hx)
  have hq : W.mkQ F ∈ defectImage W Y :=
    h ▸ Submodule.mem_map_of_mem hFX
  obtain ⟨G, hGY, hG⟩ := Submodule.mem_map.mp hq
  have hW : F - G ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ (F - G) = 0
    rw [map_sub, hG, sub_self]
  refine ⟨F - G, ⟨hW, (vanishingOn X).sub_mem hFX (vanishingOn_antitone hXY hGY)⟩, ?_⟩
  ext x
  change F x - G x = g x
  rw [hFY, mem_vanishingOn.mp hGY _ x.property, sub_zero]

/-- If the given space of functionals meets every scalar line over the output division
ring, every proper inclusion in the domain gives a strict decrease among the given
functionals that vanish on the chain terms. -/
theorem strictAnti_inf_vanishingOn_of_meets_lines (W : Submodule K (M →ₗ[D] D))
    (hW : ∀ f : M →ₗ[D] D, ∃ d : D, d ≠ 0 ∧ MulOpposite.op d • f ∈ W) :
    StrictAnti (fun X : Submodule D M => W ⊓ vanishingOn (K := K) X) := by
  intro X Y hXY
  refine lt_of_le_of_ne (inf_le_inf_left W (vanishingOn_antitone hXY.le)) ?_
  intro heq
  change W ⊓ vanishingOn (K := K) Y = W ⊓ vanishingOn (K := K) X at heq
  obtain ⟨y, hyY, hyX⟩ := exists_mem_notMem_of_lt hXY
  obtain ⟨g, hg, hgy⟩ := LinearMap.exists_extend_of_notMem
    (0 : X →ₗ[D] D) hyX (1 : D)
  obtain ⟨d, hd, hdW⟩ := hW g
  have hvan : MulOpposite.op d • g ∈ vanishingOn (K := K) X := by
    rw [mem_vanishingOn]
    intro x hx
    have hgx : g x = 0 := LinearMap.congr_fun hg ⟨x, hx⟩
    change g x * d = 0
    rw [hgx, zero_mul]
  have hvanY := (show MulOpposite.op d • g ∈ W ⊓ vanishingOn Y from heq ▸ ⟨hdW, hvan⟩).2
  have hd0 := mem_vanishingOn.mp hvanY y hyY
  change g y * d = 0 at hd0
  rw [hgy, one_mul] at hd0
  exact hd hd0

omit [DivisionRing K] [Module K D] [SMulCommClass D K D] in
/-- Two nonzero functionals over a division ring with the same kernel differ
by an invertible right scalar. -/
theorem exists_op_smul_eq_of_ker_eq {f g : M →ₗ[D] D}
    (hf : f ≠ 0) (hg : g ≠ 0) (hker : f.ker = g.ker) :
    ∃ d : D, d ≠ 0 ∧ MulOpposite.op d • f = g := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  let w := (f v)⁻¹ • v
  have hw : f w = 1 := by
    change f ((f v)⁻¹ • v) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  have h (x : M) : g x = f x * g w := by
    have hx : x - f x • w ∈ f.ker := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]
    have hzero := LinearMap.mem_ker.mp (hker ▸ hx)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hzero
    exact hzero
  refine ⟨g w, fun hz => hg (LinearMap.ext fun x => ?_), LinearMap.ext fun x => (h x).symm⟩
  simp only [h x, hz, mul_zero, LinearMap.zero_apply]

end Functionals

section Stabilization

variable {K L X U V : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup U] [Module K U] [Module.Finite K U]
  [AddCommGroup V] [Module L V] [Module.Finite L V]

/-- Two finite-dimensional defect spaces rule out an infinite ascending chain if
each strict step is detected by one of the two sequences of defect subspaces. -/
theorem stabilizes_of_reciprocal_defects (f : ℕ → X)
    (A : ℕ → Submodule K U) (B : ℕ → Submodule L V) (hA : Antitone A) (hB : Monotone B)
    (hstep : ∀ n : ℕ, A (n + 1) = A n → B (n + 1) = B n → f (n + 1) = f n) :
    ∃ m, ∀ n ≥ m, f n = f m := by
  let a : ℕ → ℕ := fun n => Module.finrank K (A n)
  obtain ⟨p, hp⟩ : ∃ p, ∀ n, a p ≤ a n := by
    obtain ⟨k, ⟨p, rfl⟩, hmin⟩ := (wellFounded_lt : WellFounded ((· < ·) : ℕ → ℕ → Prop)).has_min
      (Set.range a) ⟨a 0, 0, rfl⟩
    exact ⟨p, fun n => le_of_not_gt (hmin _ ⟨n, rfl⟩)⟩
  obtain ⟨q, hq⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian L V) ⟨B, hB⟩
  change ∀ n ≥ q, B q = B n at hq
  let m := max p q
  refine ⟨m, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hp' : p ≤ n := (le_max_left _ _).trans hn
    have hq' : q ≤ n := (le_max_right _ _).trans hn
    have heA : A (n + 1) = A n := by
      refine Submodule.eq_of_le_of_finrank_le (hA n.le_succ) ?_
      exact (Submodule.finrank_mono (hA hp')).trans (hp (n + 1))
    have heB : B (n + 1) = B n := (hq _ (hq'.trans n.le_succ)).symm.trans (hq _ hq')
    exact (hstep n heA heB).trans ih

end Stabilization

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/Cutter.lean)

section

/-! # Represented functionals on a division-ring bimodule

The output functionals of a compressed pairing have two actions. The left
action precomposes with right multiplication on the source. The right
action multiplies their values through the embedding on the target line.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite Cardinal

universe u

variable {D B C M V : Type u} [DivisionRing D] [DivisionRing B] [DivisionRing C]
  [AddCommGroup M] [Module D M] [Module Bᵐᵒᵖ M] [SMulCommClass D Bᵐᵒᵖ M]
  [AddCommGroup V] [Module B V] [Module Cᵐᵒᵖ V]

/-- A projectively surjective space of functionals with its two scalar actions. -/
structure Cutter (τ : C →+* D) (M V : Type u)
    [AddCommGroup M] [Module D M] [Module Bᵐᵒᵖ M]
    [AddCommGroup V] [Module B V] [Module Cᵐᵒᵖ V] where
  map : V →+ (M →ₗ[D] D)
  injective : Function.Injective map
  precomp : ∀ b : B, ∀ v x, map (b • v) x = map v (op b • x)
  output : ∀ c : C, ∀ v x, map (op c • v) x = map v x * τ c
  meets : ∀ f : M →ₗ[D] D, ∃ d : D, d ≠ 0 ∧ ∃ v, op d • f = map v

namespace Cutter

variable {τ : C →+* D} (p : Cutter (B := B) τ M V)

/-- The right action on the output division ring through the scalar embedding. -/
abbrev outputScalar : Module Cᵐᵒᵖ (M →ₗ[D] D) :=
  Module.compHom _ τ.op

/-- The subspace represented by the pairing for the precomposition action. -/
def leftLinear :
    letI : Module B (M →ₗ[D] D) := precompositionModule
    V →ₗ[B] (M →ₗ[D] D) :=
  letI : Module B (M →ₗ[D] D) := precompositionModule
  { p.map with
    map_smul' b v := LinearMap.ext (p.precomp b v) }

/-- The subspace represented by the pairing for the right output action. -/
def rightLinear :
    letI : Module Cᵐᵒᵖ (M →ₗ[D] D) := outputScalar (M := M) (τ := τ)
    V →ₗ[Cᵐᵒᵖ] (M →ₗ[D] D) :=
  letI : Module Cᵐᵒᵖ (M →ₗ[D] D) := outputScalar (M := M) (τ := τ)
  { p.map with
    map_smul' c v := by
      ext (x : M)
      exact p.output c.unop v x }

omit [SMulCommClass D Bᵐᵒᵖ M] in
theorem rightLinear_meets :
    letI : Module Cᵐᵒᵖ (M →ₗ[D] D) := outputScalar (M := M) (τ := τ)
    ∀ f : M →ₗ[D] D, ∃ d : D, d ≠ 0 ∧ op d • f ∈ p.rightLinear.range := by
  let : Module Cᵐᵒᵖ (M →ₗ[D] D) := outputScalar (M := M) (τ := τ)
  intro f
  obtain ⟨d, hd, v, hv⟩ := p.meets f
  exact ⟨d, hd, v, hv.symm⟩

omit [SMulCommClass D Bᵐᵒᵖ M] in
include p in
theorem rank_growth (hinf : ℵ₀ ≤ Module.rank D M)
    (hD : #D ≤ Module.rank D M) (hB : #B ≤ Module.rank D M) :
    2 ^ Module.rank D M ≤ Module.rank B V :=
  power_rank_le_rank_of_meets_lines p.map p.meets hinf hD hB

omit [SMulCommClass D Bᵐᵒᵖ M] in
include p in
/-- If the source block is nonzero then its cutter block is nonzero. -/
theorem nontrivial_target (hM : Nontrivial M) : Nontrivial V := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨f, -, hfx⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule D M) →ₗ[D] D) (by rwa [Submodule.mem_bot]) (1 : D)
  obtain ⟨d, hd, v, hv⟩ := p.meets f
  refine ⟨⟨v, 0, fun he => hd ?_⟩⟩
  have hh := DFunLike.congr_fun hv x
  change f x * d = p.map v x at hh
  rwa [hfx, one_mul, he, map_zero, LinearMap.zero_apply] at hh

omit [Module Bᵐᵒᵖ M] [SMulCommClass D Bᵐᵒᵖ M] in
/-- In a finite-dimensional source, interpolation is not needed to bound chains. -/
theorem stabilizes_of_rank_lt_aleph0 (h : Module.rank D M < ℵ₀)
    (f : ℕ → Submodule D M) (hf : Monotone f) :
    ∃ m, ∀ n ≥ m, f n = f m := by
  let : Module.Finite D M := Module.rank_lt_aleph0_iff.mp h
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian D M) ⟨f, hf⟩
  exact ⟨m, fun n hn => (hm n hn).symm⟩

end Cutter

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/ReciprocalDefects.lean)

section

/-! # Comparison of defects for two consecutive pairings

If the first defect does not change along a strict inclusion, then the
restricted cutters represent the entire space of functionals on the
intervening quotient. The larger output field acts on that full space.
Precomposing by its action forces a large rank for the next space of
cutters if its defect also stays constant.
-/

namespace DartLean.SemilocalDualRadical.Cutter

open MulOpposite Cardinal

universe u

variable {D B C L M V W : Type u}
  [DivisionRing D] [DivisionRing B] [DivisionRing C] [DivisionRing L]
  [AddCommGroup M] [Module D M] [Module Bᵐᵒᵖ M] [SMulCommClass D Bᵐᵒᵖ M]
  [AddCommGroup V] [Module B V] [Module Cᵐᵒᵖ V] [SMulCommClass B Cᵐᵒᵖ V]
  [AddCommGroup W] [Module C W] [Module Lᵐᵒᵖ W]
  {τ : C →+* D} {σ : L →+* B}
  (p : Cutter (B := B) τ M V) (q : Cutter (B := C) σ V W)

omit [SMulCommClass D Bᵐᵒᵖ M] [SMulCommClass B Cᵐᵒᵖ V] in
/-- The sub-bimodule of representing functionals vanishing on a right-stable subspace. -/
def annihilating (X : Submodule D M)
    (hx : ∀ b : Bᵐᵒᵖ, ∀ x ∈ X, b • x ∈ X) : Submodule B V where
  carrier := {v | ∀ x ∈ X, p.map v x = 0}
  zero_mem' := fun _ _ => DFunLike.congr_fun (map_zero p.map) _
  add_mem' hv hw x hX := by
    change p.map (_ + _) x = 0
    rw [map_add, LinearMap.add_apply, hv x hX, hw x hX, add_zero]
  smul_mem' b v hv x hX := (p.precomp b v x).trans (hv _ (hx _ _ hX))

omit [SMulCommClass D Bᵐᵒᵖ M] [SMulCommClass B Cᵐᵒᵖ V] in
@[simp] theorem mem_annihilating {X : Submodule D M} {hx} {v : V} :
    v ∈ p.annihilating X hx ↔ ∀ x ∈ X, p.map v x = 0 := Iff.rfl

omit [SMulCommClass D Bᵐᵒᵖ M] [SMulCommClass B Cᵐᵒᵖ V] in
theorem annihilating_stable (X : Submodule D M) (hx) (c : Cᵐᵒᵖ)
    (v : V) (hv : v ∈ p.annihilating X hx) : c • v ∈ p.annihilating X hx := by
  intro x hX
  rw [← op_unop c, p.output, hv x hX, zero_mul]

omit [SMulCommClass D Bᵐᵒᵖ M] [SMulCommClass B Cᵐᵒᵖ V] in
theorem annihilating_antitone {X Y : Submodule D M} (h : X ≤ Y) (hx) (hy) :
    p.annihilating Y hy ≤ p.annihilating X hx := fun _ hv x hX => hv x (h hX)

omit [SMulCommClass D Bᵐᵒᵖ M] [SMulCommClass B Cᵐᵒᵖ V] in
/-- The defect quotient for the pairing, with the right output scalar action. -/
abbrev Defect :=
  letI : Module Cᵐᵒᵖ (M →ₗ[D] D) := outputScalar (M := M) (τ := τ)
  (M →ₗ[D] D) ⧸ p.rightLinear.range

omit [SMulCommClass D Bᵐᵒᵖ M] [SMulCommClass B Cᵐᵒᵖ V] in
/-- The defects of the cutters vanishing on a given term of the chain. -/
def defectAt (X : Submodule D M) : Submodule Cᵐᵒᵖ p.Defect :=
  let : Module Cᵐᵒᵖ D := Module.compHom D τ.op
  let : SMulCommClass D Cᵐᵒᵖ D := ⟨fun d c x => (mul_assoc d x (τ c.unop)).symm⟩
  defectImage p.rightLinear.range X

omit [SMulCommClass D Bᵐᵒᵖ M] [SMulCommClass B Cᵐᵒᵖ V] in
theorem defectAt_antitone : Antitone p.defectAt := by
  let : Module Cᵐᵒᵖ D := Module.compHom D τ.op
  let : SMulCommClass D Cᵐᵒᵖ D := ⟨fun d c x => (mul_assoc d x (τ c.unop)).symm⟩
  exact defectImage_antitone p.rightLinear.range

omit [SMulCommClass D Bᵐᵒᵖ M] [SMulCommClass B Cᵐᵒᵖ V] in
theorem exists_cut_of_defectAt_eq {X Y : Submodule D M} (hXY : X ≤ Y)
    (h : p.defectAt X = p.defectAt Y) (g : Y →ₗ[D] D) (hg : ∀ x : Y, (x : M) ∈ X → g x = 0) :
    ∃ v : V, (∀ x ∈ X, p.map v x = 0) ∧ ∀ x : Y, p.map v x = g x := by
  let : Module Cᵐᵒᵖ D := Module.compHom D τ.op
  let : SMulCommClass D Cᵐᵒᵖ D := ⟨fun d c x => (mul_assoc d x (τ c.unop)).symm⟩
  obtain ⟨F, ⟨⟨v, rfl⟩, hF⟩, he⟩ :=
    exists_representative_of_defectImage_eq p.rightLinear.range hXY h g hg
  exact ⟨v, mem_vanishingOn.mp hF, fun x => DFunLike.congr_fun he x⟩

omit [SMulCommClass D Bᵐᵒᵖ M] [SMulCommClass B Cᵐᵒᵖ V] in
theorem finite_defect (hf : letI : Module Cᵐᵒᵖ D := Module.compHom D τ.op
      Module.Finite Cᵐᵒᵖ D) : Module.Finite Cᵐᵒᵖ p.Defect := by
  let : Module Cᵐᵒᵖ D := Module.compHom D τ.op
  let : Module.Finite Cᵐᵒᵖ D := hf
  let : Module Cᵐᵒᵖ Dᵐᵒᵖ := Module.compHom Dᵐᵒᵖ τ.op
  let f : D →ₗ[Cᵐᵒᵖ] Dᵐᵒᵖ :=
    { toFun := op
      map_add' := op_add
      map_smul' _ _ := rfl }
  let : Module.Finite Cᵐᵒᵖ Dᵐᵒᵖ := Module.Finite.of_surjective f op_surjective
  let : Module Cᵐᵒᵖ (M →ₗ[D] D) := outputScalar (M := M) (τ := τ)
  let : IsScalarTower Cᵐᵒᵖ Dᵐᵒᵖ (M →ₗ[D] D) :=
    ⟨fun c d f => mul_smul (τ.op c) d f⟩
  apply finite_quotient_of_meets_lines (D := Dᵐᵒᵖ) p.rightLinear.range
  intro f
  obtain ⟨d, hd, h⟩ := p.rightLinear_meets f
  exact ⟨op d, fun hz => hd (op_injective (hz.trans op_zero.symm)), h⟩

/-- Constancy of both defects across a strict step forces at least the left
degree of the first scalar embedding in the next cutter space. -/
theorem rank_of_equal_defects {X Y : Submodule D M} (hXY : X < Y)
    (hx : ∀ b : Bᵐᵒᵖ, ∀ x ∈ X, b • x ∈ X)
    (hy : ∀ b : Bᵐᵒᵖ, ∀ x ∈ Y, b • x ∈ Y)
    (hfirst : p.defectAt X = p.defectAt Y)
    (hsecond : q.defectAt (p.annihilating Y hy) = q.defectAt (p.annihilating X hx)) :
    letI : Module C D := Module.compHom D τ
    Module.rank C D ≤ Module.rank C W := by
  let : Module C D := Module.compHom D τ
  let : Module Bᵐᵒᵖ Y := rightSubspaceModule Y hy
  let : SMulCommClass D Bᵐᵒᵖ Y := rightSubspaceComm Y hy
  let F := Y →ₗ[D] D
  let : Module B F := precompositionModule
  let : SMulCommClass B Dᵐᵒᵖ F := ⟨fun b d f => LinearMap.ext fun x => rfl⟩
  let H : Submodule B F :=
    { carrier := {f | ∀ x : Y, (x : M) ∈ X → f x = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {f g} hf hg x hx' => by
        change f x + g x = 0
        rw [hf x hx', hg x hx', add_zero]
      smul_mem' := fun b f hf x hx' => by
        change f (op b • x) = 0
        exact hf _ (hx _ x.val hx') }
  have hHD : ∀ d : Dᵐᵒᵖ, ∀ f ∈ H, d • f ∈ H := by
    intro d f hf x hx'
    change f x * d.unop = 0
    rw [show f x = 0 from hf x hx', zero_mul]
  let : Module Dᵐᵒᵖ H := rightSubspaceModule H hHD
  let : SMulCommClass B Dᵐᵒᵖ H := rightSubspaceComm H hHD
  let VX := p.annihilating X hx
  let VY := p.annihilating Y hy
  have hv : VY ≤ VX := p.annihilating_antitone hXY.le hx hy
  let : Module Cᵐᵒᵖ VX := rightSubspaceModule VX (p.annihilating_stable X hx)
  let : SMulCommClass B Cᵐᵒᵖ VX := rightSubspaceComm VX (p.annihilating_stable X hx)
  let φ : VX →ₗ[B] H :=
    { toFun := fun v =>
        ⟨(p.map v.val).comp Y.subtype, fun x hx' => v.property x.val hx'⟩
      map_add' v w := Subtype.ext (LinearMap.ext fun x => by
        change p.map (v.val + w.val) x = p.map v.val x + p.map w.val x
        rw [map_add, LinearMap.add_apply])
      map_smul' b v := Subtype.ext (LinearMap.ext fun x => p.precomp b v.val x.val) }
  have hφ : Function.Surjective φ := by
    intro f
    obtain ⟨v, hv, he⟩ := p.exists_cut_of_defectAt_eq hXY.le hfirst f.val f.property
    exact ⟨⟨v, hv⟩, Subtype.ext (LinearMap.ext he)⟩
  have hφop (c : C) (v : VX) : φ (op c • v) = op (τ c) • φ v :=
    Subtype.ext (LinearMap.ext fun x => p.output c v.val x.val)
  obtain ⟨y, hyY, hyX⟩ := exists_mem_notMem_of_lt hXY
  obtain ⟨g, hg, hgy⟩ := LinearMap.exists_extend_of_notMem
    (0 : X →ₗ[D] D) hyX (1 : D)
  let z : H := ⟨g.comp Y.subtype, fun x hx' => LinearMap.congr_fun hg ⟨x.val, hx'⟩⟩
  have hz : z ≠ 0 := by
    intro h
    have hh := DFunLike.congr_fun (congrArg Subtype.val h) (⟨y, hyY⟩ : Y)
    change g y = 0 at hh
    exact one_ne_zero (hgy.symm.trans hh)
  obtain ⟨ψ, -, hψ⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule B H) →ₗ[B] B) (by rwa [Submodule.mem_bot]) (1 : B)
    (v := z)
  let F' := VX →ₗ[B] B
  let : Module C F' := precompositionModule
  let Ψ : D →ₗ[C] F' :=
    { toFun := fun d => ψ.comp ((rightScalarOperator (D := B) (M := H) (op d)).comp φ)
      map_add' a b := LinearMap.ext fun v => by
        change ψ (op (a + b) • φ v) = ψ (op a • φ v) + ψ (op b • φ v)
        rw [op_add, add_smul, map_add]
      map_smul' c d := LinearMap.ext fun v => by
        change ψ (op (τ c * d) • φ v) = ψ (op d • φ (op c • v))
        rw [hφop, op_mul, mul_smul] }
  have hΨ : Function.Injective Ψ := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro d hd
    rw [Submodule.mem_bot]
    by_contra hn
    obtain ⟨v, hv'⟩ := hφ (op d⁻¹ • z)
    have hh := LinearMap.congr_fun (LinearMap.mem_ker.mp hd) v
    change ψ (op d • φ v) = 0 at hh
    rw [hv', smul_smul, ← op_mul, inv_mul_cancel₀ hn, op_one, one_smul, hψ] at hh
    exact one_ne_zero hh
  have hVY := p.annihilating_stable Y hy
  let WY := q.annihilating VY hVY
  let ρ : WY →ₗ[C] F' :=
    { toFun := fun w => (q.map w.val).comp VX.subtype
      map_add' w w' := LinearMap.ext fun v => by
        change q.map (w.val + w'.val) v.val = q.map w.val v.val + q.map w'.val v.val
        rw [map_add, LinearMap.add_apply]
      map_smul' c w := LinearMap.ext fun v => q.precomp c w.val v.val }
  have hΨ_le : Ψ.range ≤ ρ.range := by
    rintro _ ⟨d, rfl⟩
    have hg' (v : VX) (hv' : (v : V) ∈ VY) : Ψ d v = 0 := by
      have hh : φ v = 0 := Subtype.ext (LinearMap.ext fun x => hv' x.val x.property)
      change ψ (op d • φ v) = 0
      rw [hh, smul_zero, map_zero]
    obtain ⟨w, hw, he⟩ := q.exists_cut_of_defectAt_eq hv hsecond (Ψ d) hg'
    refine ⟨⟨w, hw⟩, LinearMap.ext he⟩
  let ψ' := Ψ.codRestrict ρ.range fun d => hΨ_le ⟨d, rfl⟩
  have hψ' : Function.Injective ψ' := fun _ _ h => hΨ (congrArg Subtype.val h)
  exact (ψ'.rank_le_of_injective hψ').trans ((rank_range_le ρ).trans WY.rank_le)

include p q in
/-- The two small cutter ranks and the finite right degrees imply stabilization
of an ascending chain of right-stable subspaces of the source. -/
theorem stabilizes_of_reciprocal_pair
    (hτ : letI : Module Cᵐᵒᵖ D := Module.compHom D τ.op
        Module.Finite Cᵐᵒᵖ D)
    (hσ : letI : Module Lᵐᵒᵖ B := Module.compHom B σ.op
        Module.Finite Lᵐᵒᵖ B)
    (hB : ℵ₀ ≤ #B) (hV : Module.rank B V < #B) (hW : Module.rank C W < #B)
    (f : ℕ → Submodule D M) (hf : Monotone f)
    (hr : ∀ n (b : Bᵐᵒᵖ) x, x ∈ f n → b • x ∈ f n) :
    ∃ m, ∀ n ≥ m, f n = f m := by
  let F := M →ₗ[D] D
  let : Module B F := precompositionModule
  let : SMulCommClass Dᵐᵒᵖ B F := ⟨fun d b f => LinearMap.ext fun x => rfl⟩
  by_cases hF : #B ≤ Module.rank B F
  · have hinj : Function.Injective p.leftLinear := p.injective
    have hrank := rank_range_of_injective p.leftLinear hinj
    have hsub : Module.rank B p.leftLinear.range < #B := hrank.trans_lt hV
    have hτ' : letI : Module C D := Module.compHom D τ
        #B ≤ Module.rank C D := by
      apply leftDegree_ge_of_rank_gap τ p.leftLinear.range ?_ ?_ hB hF hsub
      · intro c f' hf'
        obtain ⟨v, rfl⟩ := hf'
        exact ⟨op c • v, LinearMap.ext fun x => p.output c v x⟩
      · intro f'
        obtain ⟨d, hd, v, hv⟩ := p.meets f'
        exact ⟨d, hd, v, hv.symm⟩
    let : Module Cᵐᵒᵖ p.Defect := inferInstance
    let : Module Lᵐᵒᵖ q.Defect := inferInstance
    let : Module.Finite Cᵐᵒᵖ p.Defect := p.finite_defect hτ
    let : Module.Finite Lᵐᵒᵖ q.Defect := q.finite_defect hσ
    let X (n : ℕ) := p.annihilating (f n) (hr n)
    have hX : Antitone X := fun a b hab => p.annihilating_antitone (hf hab) (hr a) (hr b)
    refine stabilizes_of_reciprocal_defects f (fun n => p.defectAt (f n))
      (fun n => q.defectAt (X n)) (p.defectAt_antitone.comp_monotone hf)
      (q.defectAt_antitone.comp hX) fun n hfirst hsecond => ?_
    apply le_antisymm ?_ (hf n.le_succ)
    by_contra hn
    have hlt : f n < f (n + 1) := lt_of_le_not_ge (hf n.le_succ) hn
    let : Module C D := Module.compHom D τ
    exact hW.not_ge (hτ'.trans
      (p.rank_of_equal_defects q hlt (hr n) (hr (n + 1)) hfirst.symm hsecond))
  · by_contra! h
    choose N hN hne using h
    let g : ℕ → ℕ := fun n => N^[n] 0
    have hg : StrictMono (f ∘ g) := by
      apply strictMono_nat_of_lt_succ
      intro n
      change f (N^[n] 0) < f (N^[n + 1] 0)
      rw [Function.iterate_succ_apply']
      exact lt_of_le_of_ne (hf (hN _)) (hne _).symm
    exact hF ((le_max_right ℵ₀ #B).trans
      (rank_lower_of_strict_bimodule_chain (B := B) (f ∘ g) hg fun n => hr (g n)))

end DartLean.SemilocalDualRadical.Cutter

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/RadicalCycle.lean)

section

/-! # Stabilization along the finite cycle of radical blocks

Two consecutive compressed multiplication pairings take the block at `(i,j)`
to the block at `(ν i,ν j)`, where the latter is a quotient of the
corresponding first-layer block. A rank above both division-ring cardinalities
would strictly grow around this finite cycle. The remaining small ranks allow
the comparison of reciprocal defects.
-/

namespace DartLean.SemilocalDualRadical

open Cardinal MulOpposite

universe u

variable {ι : Type*} [Finite ι] {D : ι → Type u} [∀ i, DivisionRing (D i)]

private theorem scalar_card_eq (ν : Equiv.Perm ι) (τ : ∀ i, D (ν i) →+* D i) (i : ι) :
    #(D (ν i)) = #(D i) := by
  have hle (j : ι) : #(D (ν j)) ≤ #(D j) :=
    mk_le_of_injective (τ j).injective
  apply le_antisymm (hle i)
  have hc : Antitone (fun n : ℕ => #(D ((ν ^ n) i))) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hle ((ν ^ n) i)
  have h := hc (show 1 ≤ orderOf ν from orderOf_pos ν)
  simpa only [pow_orderOf_eq_one, Equiv.Perm.one_apply, pow_one] using h

private noncomputable def blockThreshold (D : ι → Type u) (i j : ι) : Cardinal.{u} :=
  max ℵ₀ (max #(D i) #(D j))

section Cycle

variable {G V Q : ι → ι → Type u}
  [∀ i j, AddCommGroup (G i j)] [∀ i j, Module (D i) (G i j)]
  [∀ i j, Module (D j)ᵐᵒᵖ (G i j)]
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module (D i) (V i j)]
  [∀ i j, Module (D j)ᵐᵒᵖ (V i j)]
  [∀ i j, AddCommGroup (Q i j)] [∀ i j, Module (D i) (Q i j)]
  [∀ i j, Module (D j)ᵐᵒᵖ (Q i j)]
  (ν : Equiv.Perm ι) (τ : ∀ i, D (ν i) →+* D i)
  (p : ∀ i j, Cutter (B := D j) (τ i) (G i j) (V j (ν i)))
  (q : ∀ j k, Cutter (B := D k) (τ j) (V j k) (Q k (ν j)))
  (hquot : ∀ i j, Module.rank (D i) (Q i j) ≤ Module.rank (D i) (G i j))

include p q hquot in
private theorem radical_rank_lt (i j : ι) :
    Module.rank (D i) (G i j) < blockThreshold D i j := by
  let c := blockThreshold D i j
  let P := {x : ι × ι // blockThreshold D x.1 x.2 = c}
  let next (x : P) : P :=
    ⟨(ν x.val.1, ν x.val.2), by
      simpa only [blockThreshold, scalar_card_eq ν τ] using x.property⟩
  let r (x : P) := Module.rank (D x.val.1) (G x.val.1 x.val.2)
  change r (⟨(i, j), rfl⟩ : P) < c
  apply rank_lt_of_finite_transition r next c
  rintro ⟨⟨a, b⟩, hab⟩ h
  change blockThreshold D a b = c at hab
  change c ≤ Module.rank (D a) (G a b) at h
  change Module.rank (D a) (G a b) < Module.rank (D (ν a)) (G (ν a) (ν b))
  rw [← hab] at h
  obtain ⟨h0, ha, hb⟩ := max_le_iff.mp h |>.imp_right max_le_iff.mp
  have hp := (cantor (Module.rank (D a) (G a b))).trans_le ((p a b).rank_growth h0 ha hb)
  have hq := (q b (ν a)).rank_growth (h0.trans hp.le) (hb.trans hp.le)
    ((scalar_card_eq ν τ a ▸ ha : #(D (ν a)) ≤ Module.rank (D a) (G a b)).trans hp.le)
  exact hp.trans_le ((cantor (Module.rank (D b) (V b (ν a)))).le.trans
    (hq.trans (hquot (ν a) (ν b))))

include p q hquot in
private theorem cutter_rank_lt (j k : ι) :
    Module.rank (D j) (V j k) < blockThreshold D j k := by
  by_contra! h
  obtain ⟨h0, hj, hk⟩ := max_le_iff.mp h |>.imp_right max_le_iff.mp
  have hg := radical_rank_lt ν τ p q hquot k (ν j)
  have hc : blockThreshold D k (ν j) = blockThreshold D j k := by
    simp only [blockThreshold, scalar_card_eq ν τ, max_comm #(D k) #(D j)]
  rw [hc] at hg
  exact hg.not_ge (h.trans ((cantor (Module.rank (D j) (V j k))).le.trans
    (((q j k).rank_growth h0 hj hk).trans (hquot k (ν j)))))

variable [∀ i j, SMulCommClass (D i) (D j)ᵐᵒᵖ (G i j)]
  [∀ i j, SMulCommClass (D i) (D j)ᵐᵒᵖ (V i j)]

/-- A right-stable ascending chain in any radical block stabilizes when its
two successive cutter blocks admit the cyclic rank bounds. -/
theorem radicalCycle_stabilizes
    (hτ : ∀ i, letI := Module.compHom (D i) (τ i).op
      Module.Finite (D (ν i))ᵐᵒᵖ (D i))
    (p : ∀ i j, Cutter (B := D j) (τ i) (G i j) (V j (ν i)))
    (q : ∀ j k, Cutter (B := D k) (τ j) (V j k) (Q k (ν j)))
    (hquot : ∀ i j, Module.rank (D i) (Q i j) ≤ Module.rank (D i) (G i j))
    (i j : ι) (f : ℕ → Submodule (D i) (G i j)) (hf : Monotone f)
    (hr : ∀ n (b : (D j)ᵐᵒᵖ) x, x ∈ f n → b • x ∈ f n) :
    ∃ m, ∀ n ≥ m, f n = f m := by
  by_cases hfin : Module.rank (D i) (G i j) < ℵ₀
  · exact Cutter.stabilizes_of_rank_lt_aleph0 hfin f hf
  have h0 := le_of_not_gt hfin
  have hG := radical_rank_lt ν τ p q hquot i j
  have hV := cutter_rank_lt ν τ p q hquot j (ν i)
  have hτi := scalar_card_eq ν τ i
  have hτj := scalar_card_eq ν τ j
  have hmax : ℵ₀ < max #(D i) #(D j) := by
    apply (lt_max_iff.mp (h0.trans_lt hG)).resolve_left (lt_irrefl _)
  let : Nontrivial (G i j) :=
    rank_pos_iff_nontrivial.mp (aleph0_pos.trans_le h0)
  have heq : #(D i) = #(D j) := by
    rcases lt_trichotomy #(D i) #(D j) with hlt | heq | hlt
    · have hJ : ℵ₀ ≤ #(D j) := by simpa only [max_eq_right hlt.le] using hmax.le
      have hop : #((D j)ᵐᵒᵖ) = #(D j) := mk_congr MulOpposite.opEquiv.symm
      have hrank := rank_lower_of_larger_scalar (A := D i) (C := (D j)ᵐᵒᵖ) (Z := G i j)
        (hop ▸ hJ) (hop ▸ hlt)
      rw [hop] at hrank
      exact False.elim <| hG.not_ge (by rwa [blockThreshold, max_eq_right hlt.le,
        max_eq_right hJ])
    · exact heq
    · have hI : ℵ₀ ≤ #(D i) := by simpa only [max_eq_left hlt.le] using hmax.le
      let : Nontrivial (V j (ν i)) := (p i j).nontrivial_target inferInstance
      have hop : #((D (ν i))ᵐᵒᵖ) = #(D i) :=
        (mk_congr MulOpposite.opEquiv.symm).trans hτi
      have hrank := rank_lower_of_larger_scalar (A := D j) (C := (D (ν i))ᵐᵒᵖ)
        (Z := V j (ν i)) (hop ▸ hI) (hop ▸ hlt)
      rw [hop] at hrank
      exact False.elim <| hV.not_ge (by rwa [blockThreshold, hτi, max_eq_right hlt.le,
        max_eq_right hI])
  have hJ : ℵ₀ ≤ #(D j) := by simpa only [heq, max_self] using hmax.le
  have hV' : Module.rank (D j) (V j (ν i)) < #(D j) := by
    simpa only [blockThreshold, hτi, heq, max_self, max_eq_right hJ] using hV
  have hW : Module.rank (D (ν i)) (Q (ν i) (ν j)) < #(D j) := by
    apply (hquot (ν i) (ν j)).trans_lt
    simpa only [blockThreshold, hτi, hτj, heq, max_self, max_eq_right hJ] using
      radical_rank_lt ν τ p q hquot (ν i) (ν j)
  exact (p i j).stabilizes_of_reciprocal_pair (q j (ν i)) (hτ i) (hτ j) hJ hV' hW f hf hr

end Cycle

end DartLean.SemilocalDualRadical

end
