module

public import DartLean.Slop.Rings.R_100102.Def
public import DartLean.Slop.RingProperties.P_81.Meta
public import DartLean.Slop.Endomorphism.EndFreeInfinite

@[expose] public section

/-! # `R_100102 = S ⋉ Hom_{𝔽₂}(S, 𝔽₂)`: properties

Fix a field `k` and a commutative `k`-algebra `C` that is **not** Kasch — here `k = 𝔽₂` and
`C = ∏_ℕ 𝔽₂`, whose maximal ideals coming from non-principal ultrafilters are not annihilators.

* `F := ℕ → C`, a free `C`-module of countably infinite rank, and `S := End_C F` (the ring of
  column-finite `ℕ × ℕ` matrices over `C`).  Then `Z(S) = C` (`center_end_scalar`).
* `M := BiDual k S = Hom_k(S, k)`, the `k`-linear dual, an `S`-**bimodule** with the two actions
  `(a • f) x = f (x * a)` and `(f • a) x = f (a * x)` — *different* actions, which is the whole
  point.
* `R := S ⋉ M`, the trivial (square-zero) extension.

**`R` is left Kasch.**  For a proper left ideal `L ⊆ R`, the set `N` of first components of `L` is
a proper `k`-subspace of `S` (an element of `L` with first component `1` would be a unit), so some
nonzero `g ∈ Hom_k(S,k)` kills `N`; then `L · (0, g) = 0` because `(a, f)·(0, g) = (0, a • g)` and
`(a • g) x = g (x a) = 0` for `a ∈ N`.  (This is the standard fact that `S ⋉ S^∨` is Kasch for
*every* `S`: `S^∨` is an injective cogenerator, so it has a nonzero annihilator for each maximal
left ideal.)

**`Z(R) = C`.**  Testing centrality of `(a, f)` against `(b, 0)` gives `a ∈ Z(S) = C` and
`f (b x) = f (x b)` for all `b, x`, i.e. `f` is a *trace form* on `S`.  And `S` carries **no**
nonzero trace form: `S = End_C(F)` with `F ≅ F^{(ℕ)}` is a properly infinite endomorphism ring, so
the **Eilenberg swindle** makes every element a sum of additive commutators (`trace_eq_zero`).
Concretely, with `u v = 1` (`u`, `v` the inclusion/projection of one copy of `F` in `F^{(ℕ)}`) and
`P_b = ⊕_ℕ b` on `F^{(ℕ)}`, one has `u b v = [P_b τ, σ]` for the shift pair `τ σ = 1`, and
`b = v (u b v u)`, `(u b v u) v = u b v`, so any trace form kills `b`.

So the `MP_10` obstruction behind `not_MP_10_P_81` (`DartLean/Slop/RingProperties/P_81/MetaRefutations.lean`)
— "`l_R(𝔪)` is nonzero but need not meet the centre" — is realized exactly: for a maximal ideal `𝔪 ⊆ C = Z(R)`, `r.ann_R(𝔪) = 0 ⋉ M[𝔪]` is nonzero but
meets `Z(R)` only in `0`.

The construction is not a prescribed-centre construction in Bergman's sense (`R` is very far from
hereditary; the general lemma "left Rickart + left Kasch ⟹ semisimple" is what killed every
Bergman-engine candidate, and `R` here is not Rickart: `M` is a square-zero ideal). -/

universe u

namespace DartLean

namespace R_100102

open TrivSqZeroExt

/-- `Fw ≅ Fw^{(ℕ)}`, via a pairing bijection `ℕ × ℕ ≃ ℕ`. -/
def swindleEquiv : (ℕ → Fw.{u}) ≃ₗ[Cw.{u}] Fw.{u} where
  toFun f := fun n => f n.unpair.1 n.unpair.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := fun i j => g (Nat.pair i j)
  left_inv f := by funext i j; simp
  right_inv g := by funext n; simp

/-- **No nonzero trace form on `Sw`**: the Eilenberg swindle applied to `Fw ≅ Fw^{(ℕ)}`. -/
theorem trace_form_eq_zero (f : Mw.{u}) (h : ∀ x y : Sw.{u}, f (x * y) = f (y * x)) : f = 0 :=
  BiDual.ext fun b =>
    trace_eq_zero swindleEquiv.{u} ((f : Sw.{u} →ₗ[Kw.{u}] Kw.{u}).toAddMonoidHom) h b

/-- An element of `R_100102` whose first component is `1` is a unit (inverse `(1, -m)`). -/
theorem isUnit_of_fst_eq_one {x : R_100102.{u}} (hx : x.fst = 1) : IsUnit x := by
  refine ⟨⟨x, TrivSqZeroExt.inl 1 - TrivSqZeroExt.inr x.snd, ?_, ?_⟩, rfl⟩
  · ext <;> simp [hx]
  · ext <;> simp [hx]

/-- Scalars are central in `R_100102`. -/
theorem inl_algebraMap_mem_center (c : Cw.{u}) :
    TrivSqZeroExt.inl (algebraMap Cw.{u} Sw.{u} c) ∈ Subring.center R_100102.{u} := by
  rw [Subring.mem_center_iff]
  intro y
  refine TrivSqZeroExt.ext ?_ ?_
  · simpa using (Algebra.commutes c y.fst).symm
  · have : (algebraMap Cw.{u} Sw.{u} c) • y.snd
        = (MulOpposite.op (algebraMap Cw.{u} Sw.{u} c)) • y.snd :=
      BiDual.ext fun x => by rw [BiDual.smul_apply, BiDual.opSMul_apply,
        MulOpposite.unop_op, Algebra.commutes]
    simpa using this.symm

/-- **`Z(R_100102) = Cw`**: a central element has first component a scalar (`center_end_scalar`) and
second component a trace form, hence zero (`trace_form_eq_zero`). -/
theorem exists_eq_inl_algebraMap_of_mem_center {z : R_100102.{u}} (hz : z ∈ Subring.center R_100102.{u}) :
    ∃ c : Cw.{u}, z = TrivSqZeroExt.inl (algebraMap Cw.{u} Sw.{u} c) := by
  have hcomm : ∀ y : R_100102.{u}, z * y = y * z := fun y =>
    (Subring.mem_center_iff.mp hz y).symm
  -- first components: `z.fst` is central in `Sw`
  have hfst : z.fst ∈ Subring.center Sw.{u} := by
    rw [Subring.mem_center_iff]
    intro b
    have := congrArg TrivSqZeroExt.fst (hcomm (TrivSqZeroExt.inl b))
    simpa using this.symm
  obtain ⟨c, hc⟩ := center_end_scalar z.fst hfst
  -- second components: `z.snd` is a trace form, hence zero
  have hsnd : z.snd = 0 := by
    refine trace_form_eq_zero z.snd fun x y => ?_
    have := congrArg TrivSqZeroExt.snd (hcomm (TrivSqZeroExt.inl x))
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      smul_zero, zero_add, add_zero] at this
    have h2 := congrFun (congrArg (fun (m : Mw.{u}) => (m : Sw.{u} → Kw.{u})) this) y
    simpa using h2
  refine ⟨c, TrivSqZeroExt.ext ?_ ?_⟩
  · simpa using hc
  · simpa using hsnd

/-- The ring isomorphism `Cw ≃+* Z(R_100102)`. -/
noncomputable def centerEquiv : Cw.{u} ≃+* Subring.center R_100102.{u} := by
  refine RingEquiv.ofBijective
    (RingHom.codRestrict ((TrivSqZeroExt.inlHom Sw.{u} Mw.{u}).comp
      (algebraMap Cw.{u} Sw.{u})) (Subring.center R_100102.{u}) inl_algebraMap_mem_center) ⟨?_, ?_⟩
  · intro c c' hcc
    have h1 : TrivSqZeroExt.inl (algebraMap Cw.{u} Sw.{u} c)
        = TrivSqZeroExt.inl (algebraMap Cw.{u} Sw.{u} c') := congrArg Subtype.val hcc
    have h2 : algebraMap Cw.{u} Sw.{u} c = algebraMap Cw.{u} Sw.{u} c' :=
      congrArg TrivSqZeroExt.fst h1
    have h3 := congrFun (congrArg (fun (m : Sw.{u}) => (m : Fw.{u} → Fw.{u}))
      (congrArg id h2)) (Pi.single 0 1)
    have h4 := congrFun h3 0
    simpa [Module.algebraMap_end_apply] using h4
  · rintro ⟨z, hz⟩
    obtain ⟨c, hc⟩ := exists_eq_inl_algebraMap_of_mem_center hz
    exact ⟨c, Subtype.ext hc.symm⟩

/-- The centre of the Kasch ring `R_100102` is `∏_ℕ 𝔽₂`, which is not Kasch. -/
theorem not_center_kasch : ¬ P_81.left (Subring.center R_100102.{u}) := fun h =>
  not_P_81_piBooleanWitness.{u} (P_81.well_defined centerEquiv.{u}.symm h)

end R_100102

open R_100102 TrivSqZeroExt in
/-- **`R_100102` is left Kasch.**  For a proper left ideal `L`, the `𝔽₂`-subspace `N` of first components
of `L` is proper, so a nonzero functional `g` kills it, and `(0, g)` is a nonzero right annihilator
of `L`. -/
theorem P_81_left_R_100102 : P_81.left R_100102.{u} := by
  classical
  refine p81_left_of_forall_isMaximal_ann fun L hL => ?_
  set N : Submodule Kw.{u} Sw.{u} :=
    { carrier := {a : Sw.{u} | ∃ x : R_100102.{u}, x ∈ L ∧ x.fst = a}
      add_mem' := by
        rintro a b ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, L.add_mem hx hy, rfl⟩
      zero_mem' := ⟨0, L.zero_mem, rfl⟩
      smul_mem' := by
        rintro c a ⟨x, hx, rfl⟩
        exact ⟨TrivSqZeroExt.inl (algebraMap Kw.{u} Sw.{u} c) * x, L.mul_mem_left _ hx, by
          simp [Algebra.smul_def]⟩ } with hN
  have hmemN : ∀ {a : Sw.{u}}, a ∈ N ↔ ∃ x : R_100102.{u}, x ∈ L ∧ x.fst = a := Iff.rfl
  have hone : (1 : Sw.{u}) ∉ N := by
    rintro ⟨x, hxL, hx1⟩
    exact hL.ne_top (L.eq_top_of_isUnit_mem hxL (isUnit_of_fst_eq_one hx1))
  have hNlt : N < ⊤ := lt_top_iff_ne_top.mpr fun h => hone (h ▸ Submodule.mem_top)
  obtain ⟨g, hg0, hgN⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hNlt inferInstance
  have hgzero : ∀ a ∈ N, g a = 0 := by
    intro a ha
    have : g a ∈ Submodule.map g N := Submodule.mem_map_of_mem ha
    rw [hgN] at this
    simpa using this
  refine ⟨TrivSqZeroExt.inr (BiDual.of g), ?_, ?_⟩
  · intro hcon
    exact hg0 (congrArg TrivSqZeroExt.snd hcon)
  · intro x hx
    have hxN : ∀ s : Sw.{u}, g (s * x.fst) = 0 := fun s =>
      hgzero _ (hmemN.mpr ⟨TrivSqZeroExt.inl s * x, L.mul_mem_left _ hx, by simp⟩)
    refine TrivSqZeroExt.ext (by simp) ?_
    have hfst : x.fst • (BiDual.of g) = (0 : Mw.{u}) :=
      BiDual.ext fun y => by simpa using hxN y
    simp [hfst]

end DartLean
