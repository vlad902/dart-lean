module

public import DartLean.Slop.FPF.FPFOreGraph
public import DartLean.Slop.Framework.ProdRingProperty
public import DartLean.Slop.RingProperties.P_79.Meta
public import DartLean.Slop.Matrix.SkewMatrixSubsets
public import DartLean.Slop.ChainConditions.GoldieSemiprime

@[expose] public section

/-! # Liftable tests of a right FPF ring are left orders

Let `R` be right FPF with right hull `H` and right singular ideal `Z`, and let `π` be a test with
`π(Z) = 0` or `π(Z) = π(R)`.

* Elements of `π(R)` with zero left annihilator lift to right-monic elements
  (`exists_lift_of_one`, `exists_lift_of_le`), so they act invertibly
  (`isUnit_of_leftRegular_of_hull`). When `π(Z) = 0` the lift uses a simple quotient of the hull
  whose kernel lies below `π` (`exists_coatom_ker_le_test`).
* Applied to `Mₙ(R)`, which is right FPF (Faith–Page, *FPF Ring Theory*, LMS LN 88, 1984, Thm 1.10),
  this gives the matrix statement `isUnit_matrix_of_leftRegular`.
* The matrix statement at size `dim V + 1` bounds the left uniform dimension of `π(R)`
  (`hasFiniteUniformDimension_range`): independent left ideals `I₀, …, I_N` would give a matrix with
  zero left annihilator and a zero column.
* So `π(R)` is prime left Goldie and `R → π(R)` is a left order (`exists_leftOrder`). -/

namespace DartLean.CrossedFPFOre

open MulOpposite BilateralFPF

universe u

variable {R : Type u} [Ring R]

section Hull

variable (H : OreHull R)

/-- **Central selectors are `0` or `1` in a test killing the hull kernel.** `π(t)` is an
idempotent commuting with `π(R)` (the defects lie in `ker H.hom ≤ ker π`), so its range is an
invariant subspace, hence `⊥` or `⊤`. -/
theorem test_selector (t : Test R) (hker : TwoSidedIdeal.ker H.hom ≤ t.ker) {x : R}
    (hx : IsIdempotentElem (H.hom x)) (hxc : H.hom x ∈ Set.center H.B) :
    t.π x = 0 ∨ t.π x = 1 := by
  have heq {a b : R} (h : H.hom a = H.hom b) : t.π a = t.π b :=
    sub_eq_zero.mp (by
      rw [← map_sub, ← TwoSidedIdeal.mem_ker]
      exact hker ((TwoSidedIdeal.mem_ker _).mpr (by rw [map_sub, h, sub_self])))
  have hidem : t.π x * t.π x = t.π x := (map_mul t.π x x).symm.trans (heq (by rw [map_mul, hx.eq]))
  have hcomm (r : R) : t.π x * t.π r = t.π r * t.π x := by
    rw [← map_mul, ← map_mul]
    exact heq (by simp only [map_mul, Semigroup.mem_center_iff.mp hxc (H.hom r)])
  have hinv : ∀ r : R, ∀ v ∈ LinearMap.range (t.π x), t.π r v ∈ LinearMap.range (t.π x) := by
    rintro r _ ⟨w, rfl⟩
    exact ⟨t.π r w, by rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp]⟩
  rcases t.irreducible _ hinv with h | h
  · exact Or.inl (LinearMap.range_eq_bot.mp h)
  · refine Or.inr (LinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.mp h v
    rw [← mul_apply_eq_comp, hidem]
    rfl

/-- **A distinguished simple quotient below a test that kills the hull kernel.** The proof of
`OreHull.exists_coatom_ker_le` with `test_selector` for the central selectors: otherwise every
coatom `I` has `b ∈ ker(stalk I) \ ker π`; its central support lifts to a selector `t` with
`π t = 1`, and patching the complements `1 - t` gives `r` with `π r = 0` and `H.hom r = 1`. -/
theorem exists_coatom_ker_le_test (t : Test R) (hker : TwoSidedIdeal.ker H.hom ≤ t.ker) :
    ∃ I : TwoSidedIdeal H.B, IsCoatom I ∧ TwoSidedIdeal.ker (H.stalk I) ≤ t.ker := by
  have eq_zero_iff (I : TwoSidedIdeal H.B) (x : H.B) : I.ringCon.mk' x = 0 ↔ x ∈ I := by
    rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']
  by_contra! h
  have hloc (I : TwoSidedIdeal H.B) (hI : IsCoatom I) :
      ∃ e r, IsIdempotentElem e ∧ e ∈ Set.center H.B ∧ e ∉ I ∧ t.π r = 0 ∧
        ∀ J : TwoSidedIdeal H.B, IsCoatom J → e ∉ J → H.stalk J r = 1 := by
    obtain ⟨b, hb, hb'⟩ := not_le_iff_exists_mem_notMem.mp (h I hI)
    have hbI := (eq_zero_iff I _).mp ((TwoSidedIdeal.mem_ker (H.stalk I)).mp hb)
    obtain ⟨e, he, hec, heb, heI⟩ := H.supports (H.hom b)
    have heI' : e ∈ I := (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hbI)) heI
    obtain ⟨s, hs⟩ := H.lift_idem e he hec
    have hs1 : t.π s = 1 := (test_selector H t hker
      (hs.symm ▸ he) (hs.symm ▸ hec)).resolve_left (fun hs0 => hb' (by
        have hzero : (s * b - b) ∈ TwoSidedIdeal.ker H.hom :=
          (TwoSidedIdeal.mem_ker _).mpr (by rw [map_sub, map_mul, hs, heb, sub_self])
        have heq := (TwoSidedIdeal.mem_ker _).mp (hker hzero)
        rw [map_sub, map_mul, hs0, zero_mul, zero_sub, neg_eq_zero] at heq
        exact (TwoSidedIdeal.mem_ker _).mpr heq))
    refine ⟨1 - e, 1 - s, he.one_sub, one_sub_mem_center hec, ?_, by simp [hs1], ?_⟩
    · intro he'
      exact hI.1 (I.eq_top (by simpa using I.add_mem he' heI'))
    · intro J hJ hnot
      have h := H.eq_zero_or_one_of_coatom hJ he.one_sub (one_sub_mem_center hec)
      change J.ringCon.mk' (H.hom (1 - s)) = 1
      rw [map_sub, map_one, hs]
      simpa only [map_sub, map_one] using h.resolve_left (fun hz => hnot ((eq_zero_iff J _).mp hz))
  obtain ⟨r, hr, h1⟩ := H.patch (fun r => t.π r = 0) ⟨0, map_zero _⟩
    (fun s a b _ _ ha hb => by simp [ha, hb]) (fun _ x => x = 1) hloc
  have heq : H.hom r = 1 := sub_eq_zero.mp (H.eq_zero_of_mem_coatoms _ (fun I hI =>
    (eq_zero_iff I _).mp (by
      rw [map_sub, map_one]
      exact sub_eq_zero.mpr (h1 I hI))))
  have hz : r - 1 ∈ TwoSidedIdeal.ker H.hom := (TwoSidedIdeal.mem_ker _).mpr (by simp [heq])
  have := (TwoSidedIdeal.mem_ker _).mp (hker hz)
  simp [hr] at this

end Hull

section Lift

variable {S : Type u} [Ring S] (H : OreHull S)

/-- **Lifts when `π(Z) = π(S)`.** With `π z = 1`, `z ∈ Z`, the element `1 + (x - 1) z` maps to
`1` in the hull and to `π x` in the test. -/
theorem exists_lift_of_one (t : Test S) (hz : ∃ z ∈ TwoSidedIdeal.ker H.hom, t.π z = 1) (x : S) :
    ∃ s : S, IsUnit (H.hom s) ∧ t.π s = t.π x := by
  obtain ⟨z, hz, hz1⟩ := hz
  have hz0 : H.hom z = 0 := (TwoSidedIdeal.mem_ker _).mp hz
  refine ⟨1 + (x - 1) * z, ?_, ?_⟩
  · rw [map_add, map_mul, hz0, mul_zero, add_zero, map_one]
    exact isUnit_one
  · rw [map_add, map_mul, hz1, mul_one, map_sub, map_one, add_sub_cancel]

/-- **Lifts when `π(Z) = 0`.** By `exists_coatom_ker_le_test` choose a coatom `I` with
`ker(stalk I) ≤ ker π`. Find `p ∈ ker π` with `stalk_I(x + p)` a unit: if the kernels agree,
`p = 0` and `LeftOrder.isUnit_of_leftRegular` applies to `stalkOrder` (zero left annihilator
modulo the common kernel); otherwise `stalk_I(ker π) ≠ 0` contains a unit
(`exists_unit_in_ideal`) and `exists_unit_add` with the left ideal `ker π` gives `p`.
`unit_cut` gives a central idempotent `e ∉ I` on whose support `x + p` is a unit; lift it to
`t` (`H.lift_idem`). Then `s = t (x + p) + (1 - t)` is a unit at every coatom, hence in the hull
(`isUnit_of_stalk_units`). `π t ∈ {0, 1}` by `test_selector`, and `π t = 0` is impossible:
`1 - t ∈ ker(stalk I) ≤ ker π`. So `π s = π x`. -/
theorem exists_lift_of_le (hcl : ClearsLeft H.hom) (t : Test S)
    (hker : TwoSidedIdeal.ker H.hom ≤ t.ker) {x : S} (hx : t.LeftRegular x) :
    ∃ s : S, IsUnit (H.hom s) ∧ t.π s = t.π x := by
  classical
  have hmk (J : TwoSidedIdeal H.B) (y : H.B) : J.ringCon.mk' y = 0 ↔ y ∈ J := by
    rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']
  have htk (y : S) : y ∈ t.ker ↔ t.π y = 0 := TwoSidedIdeal.mem_ker _
  obtain ⟨I, hI, hIle⟩ := exists_coatom_ker_le_test H t hker
  let o := stalkOrder H hcl I hI
  have hof (y : S) : o.f y = I.ringCon.mk' (H.hom y) := rfl
  have hok (y : S) : o.f y = 0 → t.π y = 0 := fun h =>
    (htk y).mp (hIle ((TwoSidedIdeal.mem_ker _).mpr h))
  -- Step 1: correct `x` by `p ∈ ker π` to a unit at the stalk `I`.
  obtain ⟨p, hp, hpu⟩ : ∃ p ∈ t.ker, IsUnit (o.f (x + p)) := by
    by_cases heq : ∀ y : S, t.π y = 0 → o.f y = 0
    · refine ⟨0, t.ker.zero_mem, ?_⟩
      rw [add_zero]
      exact o.isUnit_of_leftRegular fun y hy => heq y (hx y (hok _ hy))
    · push Not at heq
      obtain ⟨q, hq, hq0⟩ := heq
      obtain ⟨q', hq', hq'u⟩ := exists_unit_in_ideal o.f (Or.inl o.clears) t.ker
        ⟨q, (htk q).mpr hq, hq0⟩
      obtain ⟨p, hp, hpu⟩ := exists_unit_add o.f (Or.inl o.clears) t.ker.asIdeal
        (fun y hy => hq'u.mul_right_eq_zero.mp
          (hy q' (TwoSidedIdeal.mem_asIdeal.mpr hq'))) x
      exact ⟨p, TwoSidedIdeal.mem_asIdeal.mp hp, hpu⟩
  -- Step 2: cut out a central clopen neighbourhood of `I` on which `x + p` is a unit.
  obtain ⟨e, he, hec, heI, heU⟩ := H.unit_cut hI (a := H.hom (x + p)) hpu
  obtain ⟨τ, hτ⟩ := H.lift_idem e he hec
  have hτ' : H.hom τ = e := hτ
  have hcases (J : TwoSidedIdeal H.B) (hJ : IsCoatom J) :
      (e ∈ J ∧ J.ringCon.mk' e = 0) ∨ (e ∉ J ∧ J.ringCon.mk' e = 1) := by
    by_cases heJ : e ∈ J
    · exact Or.inl ⟨heJ, (hmk J e).mpr heJ⟩
    · refine Or.inr ⟨heJ, ?_⟩
      rcases H.eq_zero_or_one_of_coatom hJ he hec with h | h
      · exact absurd ((hmk J e).mp h) heJ
      · exact h
  refine ⟨τ * (x + p) + (1 - τ), ?_, ?_⟩
  · refine H.isUnit_of_stalk_units _ fun J hJ => ?_
    simp only [map_add, map_mul, map_sub, map_one, hτ']
    rcases hcases J hJ with ⟨-, h⟩ | ⟨heJ, h⟩
    · rw [h, zero_mul, sub_zero, zero_add]
      exact isUnit_one
    · rw [h, one_mul, sub_self, add_zero]
      simpa only [map_add] using heU J hJ heJ
  · have hτ1 : t.π τ = 1 := by
      rcases test_selector H t hker (hτ'.symm ▸ he) (hτ'.symm ▸ hec) with h | h
      · exfalso
        have hI1 : (1 : H.B) - e ∈ I := by
          rcases hcases I hI with ⟨h', -⟩ | ⟨-, h'⟩
          · exact absurd h' heI
          · exact (hmk I _).mp (by rw [map_sub, map_one, h', sub_self])
        have h1 : t.π (1 - τ) = 0 := hok _ (by
          rw [hof]
          refine (hmk I _).mpr ?_
          rwa [map_sub, map_one, hτ'])
        rw [map_sub, map_one, h, sub_zero] at h1
        exact one_ne_zero h1
      · exact h
    rw [map_add, map_mul, hτ1, one_mul, map_sub, map_one, hτ1, sub_self, add_zero, map_add,
      (htk p).mp hp, add_zero]

/-- **The graph in a liftable test.** A right-monic lift `s` of `x` has the same left-regular
image, so `isUnit_of_leftRegular` applies. -/
theorem isUnit_of_leftRegular_of_hull (h79 : P_79.right S) (hcl : ClearsLeft H.hom)
    (hH : ∀ r : S, IsUnit (H.hom r) ↔ ∀ x : S, r * x = 0 → x = 0) (t : Test S)
    (hZ : TwoSidedIdeal.ker H.hom ≤ t.ker ∨ ∃ z ∈ TwoSidedIdeal.ker H.hom, t.π z = 1)
    {x : S} (hx : t.LeftRegular x) : IsUnit (t.π x) := by
  obtain ⟨s, hs, hsx⟩ : ∃ s : S, IsUnit (H.hom s) ∧ t.π s = t.π x := by
    rcases hZ with hZ | hZ
    · exact exists_lift_of_le H hcl t hZ hx
    · exact exists_lift_of_one H t hZ x
  have hℓ : t.LeftRegular s := fun y hy => hx y (by rw [map_mul] at hy ⊢; rwa [← hsx])
  rw [← hsx]
  exact isUnit_of_leftRegular h79 t ((hH s).mp hs) hℓ

end Lift

/-- **The matrix graph.** Let `π(Z_r) = 0` or `π(z) = 1` for some `z ∈ Z_r`. Then every
`X ∈ Mₙ(R)` whose image has zero left annihilator in `Mₙ(π(R))` acts invertibly on `Vⁿ`.
Proof: `exists_rightHull_ker` for `S = Mₙ(R)` (`MP_2_P_79`); its kernel is
`Z_r(S) = Mₙ(Z_r(R))` (`MatrixRows.op_mem_singularIdeal_iff`), so `hZ` transfers to the test
`t.matrix n` (use the scalar matrix `diagonal z` in the second case); conclude by
`isUnit_of_leftRegular_of_hull`. -/
theorem isUnit_matrix_of_leftRegular (h79 : P_79.right R) (t : Test R)
    (hZ : (∀ r : R, op r ∈ singularIdeal Rᵐᵒᵖ → t.π r = 0) ∨
      ∃ z : R, op z ∈ singularIdeal Rᵐᵒᵖ ∧ t.π z = 1)
    (n : ℕ) [NeZero n] (X : Matrix (Fin n) (Fin n) R) (hX : (t.matrix n).LeftRegular X) :
    IsUnit ((t.matrix n).π X) := by
  obtain ⟨H, hcl, hH, hHker⟩ := exists_rightHull_ker (RingProperty.right_matrix_of_MP_2 MP_2_P_79 n (NeZero.pos n) h79)
  have hmem (M : Matrix (Fin n) (Fin n) R) :
      M ∈ TwoSidedIdeal.ker H.hom ↔ ∀ i j, op (M i j) ∈ singularIdeal Rᵐᵒᵖ := by
    rw [TwoSidedIdeal.mem_ker, hHker, MatrixRows.op_mem_singularIdeal_iff]
    rfl
  refine isUnit_of_leftRegular_of_hull H (RingProperty.right_matrix_of_MP_2 MP_2_P_79 n (NeZero.pos n) h79) hcl hH (t.matrix n) ?_ hX
  rcases hZ with hZ | ⟨z, hz, hz1⟩
  · refine Or.inl fun M hM => (TwoSidedIdeal.mem_ker _).mpr ?_
    have h0 : M.map t.π = 0 := Matrix.ext fun i j => hZ _ ((hmem M).mp hM i j)
    rw [Test.matrix_π_apply, h0]
    exact map_zero _
  · refine Or.inr ⟨Matrix.diagonal fun _ => z, (hmem _).mpr fun i j => ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        simpa using hz
      · rw [Matrix.diagonal_apply_ne _ hij, op_zero]
        exact zero_mem _
    · rw [Test.matrix_π_apply, Matrix.diagonal_map (map_zero _), hz1, Matrix.diagonal_one]
      exact map_one _

/-- Elements of an independent family of submodules summing to zero are zero. -/
private theorem eq_zero_of_iSupIndep {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    {f : ℕ → Submodule A M} (hind : iSupIndep f) {m : ℕ} (a : Fin m → M)
    (ha : ∀ i : Fin m, a i ∈ f i) (hs : ∑ i, a i = 0) (i : Fin m) : a i = 0 := by
  classical
  have hrest : ∑ j ∈ Finset.univ.erase i, a j ∈ ⨆ (k : ℕ) (_ : k ≠ (i : ℕ)), f k :=
    Submodule.sum_mem _ fun j hj => (le_iSup₂ (f := fun (k : ℕ) (_ : k ≠ (i : ℕ)) => f k) (j : ℕ)
      (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj))) (ha j)
  have heq : a i = -∑ j ∈ Finset.univ.erase i, a j := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ i), hs]
  exact (Submodule.disjoint_def.mp (hind (i : ℕ))) _ (ha i) (heq ▸ Submodule.neg_mem _ hrest)

/-- **A spanning row in a nonzero left ideal.** If `I ≠ 0` is a left ideal of `T = π(R)`, then
`∑_{z ∈ I} im z` is a nonzero invariant subspace, hence `V`; a basis inside `⋃_{z ∈ I} im z`
gives `z₀, …, z_{N-1} ∈ I` (`N = dim V`) such that `y zₖ = 0` for all `k` forces `y = 0`. -/
private theorem exists_spanning_row (t : Test R) (I : Submodule t.π.range t.π.range)
    (hI : I ≠ ⊥) :
    ∃ z : Fin (Module.finrank t.D t.V) → t.π.range, (∀ k, z k ∈ I) ∧
      ∀ y : Module.End t.D t.V, (∀ k, y * (z k : Module.End t.D t.V) = 0) → y = 0 := by
  classical
  let S : Set t.V := {w | ∃ z ∈ I, ∃ u, (z : Module.End t.D t.V) u = w}
  have hS : Submodule.span t.D S = ⊤ := by
    refine (t.irreducible _ fun r w hw => ?_).resolve_left ?_
    · have hle : Submodule.span t.D S ≤ (Submodule.span t.D S).comap (t.π r) :=
        Submodule.span_le.mpr (by
          rintro _ ⟨z, hz, u, rfl⟩
          exact Submodule.subset_span ⟨⟨t.π r, r, rfl⟩ * z, I.smul_mem _ hz, u, rfl⟩)
      exact hle hw
    · intro h
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨u, hu⟩ : ∃ u, (z : Module.End t.D t.V) u ≠ 0 := by
        by_contra! h0
        exact hz0 (Subtype.ext (LinearMap.ext h0))
      have : (z : Module.End t.D t.V) u ∈ Submodule.span t.D S :=
        Submodule.subset_span ⟨z, hz, u, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact hu this
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent t.D S
  rw [hS] at hbspan
  let B : Module.Basis b t.D t.V := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan])
  have : Finite b := Module.Finite.finite_basis B
  have hcard : Nat.card b = Module.finrank t.D t.V := (Module.finrank_eq_nat_card_basis B).symm
  let e : Fin (Module.finrank t.D t.V) ≃ b := (finCongr hcard.symm).trans (Finite.equivFin b).symm
  have hch (k : Fin (Module.finrank t.D t.V)) :
      ∃ z ∈ I, ∃ u, (z : Module.End t.D t.V) u = (e k : t.V) := hbS (e k).property
  choose z hz u hu using hch
  refine ⟨z, hz, fun y hy => ?_⟩
  refine LinearMap.ext_on_range (v := fun k => (e k : t.V)) ?_ fun k => ?_
  · have hr : Set.range (fun k => (e k : t.V)) = b := by
      rw [show (fun k => (e k : t.V)) = Subtype.val ∘ e from rfl, e.surjective.range_comp,
        Subtype.range_coe]
    rw [hr, hbspan]
  · rw [← hu k]
    have := congrArg (fun f : Module.End t.D t.V => f (u k)) (hy k)
    simpa using this

/-- **Finite left uniform dimension from the matrix graph** (argument in the module docstring).
Lift the `T`-matrix `X` to `R` entrywise (`t.π.rangeRestrict` is surjective); its left-regularity
over `R` follows from that over `T`. Use `iSupIndep` for the finite-sum independence and
`exists_linearIndependent` for the basis inside `⋃ im z`. -/
theorem hasFiniteUniformDimension_range (t : Test R)
    (hG : ∀ X : Matrix (Fin (Module.finrank t.D t.V + 1)) (Fin (Module.finrank t.D t.V + 1)) R,
      (t.matrix _).LeftRegular X → IsUnit ((t.matrix _).π X)) :
    HasFiniteUniformDimension t.π.range t.π.range := by
  classical
  rintro ⟨f, hne, hind⟩
  set N := Module.finrank t.D t.V with hN
  have hrow (i : Fin (N + 1)) := exists_spanning_row t (f i) (hne i)
  choose z hzI hzk using hrow
  have hlift (i : Fin (N + 1)) (k : Fin N) : ∃ r : R, t.π r = z i k := (z i k).property
  choose ρ hρ using hlift
  -- rows `(z_{i0}, …, z_{i,N-1}, 0)`, lifted to `R`
  let X : Matrix (Fin (N + 1)) (Fin (N + 1)) R := fun i j =>
    if h : (j : ℕ) < N then ρ i ⟨j, h⟩ else 0
  have hXπ (i : Fin (N + 1)) (k : Fin N) : t.π (X i k.castSucc) = z i k := by
    simp [X, hρ]
  have hXlast (i : Fin (N + 1)) : X i (Fin.last N) = 0 := by simp [X]
  -- zero left annihilator, by independence
  have hreg : (t.matrix (N + 1)).LeftRegular X := by
    intro Y hY
    have hY' : Test.endVec t.D t.V (N + 1) (Y.map t.π * X.map t.π) = 0 := by
      rw [← Matrix.map_mul]
      exact hY
    replace hY' := (EmbeddingLike.map_eq_zero_iff).mp hY'
    change Test.endVec t.D t.V (N + 1) (Y.map t.π) = 0
    convert map_zero (Test.endVec t.D t.V (N + 1))
    ext l i : 1
    have hent (k : Fin N) : ∑ i, t.π (Y l i) * (z i k : Module.End t.D t.V) = 0 := by
      have := congrFun (congrFun hY' l) k.castSucc
      simpa [Matrix.mul_apply, hXπ] using this
    have hT (k : Fin N) (i : Fin (N + 1)) :
        (⟨t.π (Y l i), Y l i, rfl⟩ : t.π.range) * z i k = 0 :=
      eq_zero_of_iSupIndep hind (fun i => (⟨t.π (Y l i), Y l i, rfl⟩ : t.π.range) * z i k)
        (fun i => (f i).smul_mem _ (hzI i k)) (Subtype.ext (by simpa using hent k)) i
    exact hzk i _ fun k => congrArg Subtype.val (hT k i)
  -- but `X` kills `V` in the last coordinate
  have hu := hG X hreg
  obtain ⟨v0, hv0⟩ := exists_ne (0 : t.V)
  have hinj : Function.Injective (Test.endVec t.D t.V (N + 1) (X.map t.π)) :=
    ((Module.End.isUnit_iff _).mp hu).1
  have hw : Test.endVec t.D t.V (N + 1) (X.map t.π) (Pi.single (Fin.last N) v0) = 0 := by
    funext i
    rw [Test.endVec_apply, Fintype.sum_eq_single (Fin.last N)]
    · simp [hXlast]
    · intro j hj
      simp [hj]
  have := congrFun (hinj (hw.trans (map_zero _).symm)) (Fin.last N)
  rw [Pi.single_eq_same, Pi.zero_apply] at this
  exact hv0 this

/-- **The classical left quotient ring of a test image.** With `T = t.π.range` prime and left
Goldie, use the Ore set `GoldieSemiprime.oreSet` (semiprime from prime), `A = OreLocalization
(nonZeroDivisors T) T`, simple by `GoldieQuotient.isSimpleRing_of_goldie` and semisimple by
`GoldieSemiprime.isSemisimpleRing_oreLocalization`; `f = GoldieQuotient.ι ∘ t.π.rangeRestrict`
clears on the left by `GoldieQuotient.exists_mul_eq` (lift the numerator and denominator to
`R`), and `ker f = ker π` by `GoldieQuotient.ι_injective`. -/
theorem exists_leftOrder_of_matrix (t : Test R)
    (hG : ∀ X : Matrix (Fin (Module.finrank t.D t.V + 1)) (Fin (Module.finrank t.D t.V + 1)) R,
      (t.matrix _).LeftRegular X → IsUnit ((t.matrix _).π X)) :
    ∃ o : LeftOrder R, o.ker = t.ker := by
  have hprime : ∀ a b : t.π.range, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0 := prime_range t
  have hsemi : ∀ a : t.π.range, (∀ r, a * r * a = 0) → a = 0 := fun a ha =>
    (hprime a a ha).elim id id
  have hacc := wellFoundedGT_leftAnnihilator t.π.range
  have hdim := hasFiniteUniformDimension_range t hG
  let _ := GoldieSemiprime.oreSet (R := t.π.range) hsemi ⟨hdim, hacc⟩
  have := GoldieQuotient.isSimpleRing_of_goldie hprime hacc hdim
  have := GoldieQuotient.isSemisimpleRing_of_goldie hsemi hacc hdim
  refine ⟨{ A := OreLocalization (nonZeroDivisors t.π.range) t.π.range,
             f := GoldieQuotient.ι.comp t.π.rangeRestrict,
             clears := fun q => ?_ }, ?_⟩
  · obtain ⟨r, s, h⟩ := GoldieQuotient.exists_mul_eq q
    obtain ⟨d, hd⟩ := t.π.rangeRestrict_surjective (s : t.π.range)
    obtain ⟨b, hb⟩ := t.π.rangeRestrict_surjective r
    refine ⟨d, b, ?_, ?_⟩
    · rw [RingHom.comp_apply, hd]
      exact GoldieQuotient.isUnit_ι s
    · rw [RingHom.comp_apply, RingHom.comp_apply, hd, hb, h]
  · ext x
    rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker, RingHom.comp_apply,
      map_eq_zero_iff _ GoldieQuotient.ι_injective]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- **Liftable tests are left orders.** If `π(Z_r) = 0` or `π(Z_r) = π(R)`, the test kernel is
the kernel of a classical left order in a simple Artinian ring. -/
theorem exists_leftOrder (h79 : P_79.right R) (t : Test R)
    (hZ : (∀ r : R, op r ∈ singularIdeal Rᵐᵒᵖ → t.π r = 0) ∨
      ∃ z : R, op z ∈ singularIdeal Rᵐᵒᵖ ∧ t.π z = 1) :
    ∃ o : LeftOrder R, o.ker = t.ker :=
  exists_leftOrder_of_matrix t fun X hX => isUnit_matrix_of_leftRegular h79 t hZ _ X hX

end DartLean.CrossedFPFOre
