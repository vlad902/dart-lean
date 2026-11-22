module

public import DartLean.Slop.FreeAlgebra.CohnPathAlgebra
public import DartLean.Slop.Rings.R_189.Def

@[expose] public section

namespace DartLean

/-! # The Cohn path algebra basis for `RING_000189`

`R_189` is presented (see `Def.lean`) as `FreeAlgebra ℚ Gen189` modulo the Cuntz–Krieger
relations `(V)`, `(E1)`, `(E2)`, `(CK1)` of the graph `E_{F(ℝ)}`.  There is **no** `(CK2)`
relation, because no vertex of `E_{F(ℝ)}` is a regular vertex (every vertex emits `|ℝ|` edges),
so `R_189` is simultaneously the Leavitt path algebra's unitization *and* a **Cohn** path algebra
presentation.  This file feeds that presentation into `DartLean.Slop.FreeAlgebra.CohnPathAlgebra` and reads
off the **basis theorem**:

`1` together with the monomials `p q*`, for `p`, `q` paths of `E_{F(ℝ)}` with a common range
vertex, is a `ℚ`-basis of `R_189`.

The two halves are `R_189.span_basisFam_eq_top` (spanning, from the presentation) and
`R_189.rep189_injective` (independence, via the faithful representation on the free `ℚ`-module on
paths).  In particular every monomial `p q*` is **nonzero**, which is what all the DART facts
about this ring ultimately need.
-/

namespace R_189

open CohnPath

/-- Classical decidable equality on the vertices.  `scoped`, so that it does not pollute the
global instance graph: the Cohn path algebra development needs `DecidableEq` only to index
`Finset`s and `if`s inside the canonical representation. -/
noncomputable scoped instance : DecidableEq Vert189 := Classical.decEq _

/-- Classical decidable equality on the edges. -/
noncomputable scoped instance : DecidableEq Edge189 := Classical.decEq _

/-- `F(ℝ)` is infinite: the singletons `{n}`, `n : ℕ`, are distinct vertices. -/
instance : Infinite Vert189 := by
  refine Infinite.of_injective (fun n : ℕ => (⟨{(n : ℝ)}, ⟨(n : ℝ), by simp⟩⟩ : Vert189)) ?_
  intro a b hab
  have : ({(a : ℝ)} : Finset ℝ) = {(b : ℝ)} := congrArg Subtype.val hab
  have ha : (a : ℝ) = (b : ℝ) := by
    have := Finset.mem_singleton.1 (this ▸ Finset.mem_singleton_self ((a : ℝ)))
    exact this
  exact_mod_cast ha

/-- The Cuntz–Krieger system of `R_189`: the images of the generators under `mk189`. -/
noncomputable def S189 : CKSys R_189 src189 rng189 where
  pv v := mk189 (g189 (.vert v))
  pe e := mk189 (g189 (.edge e))
  ps e := mk189 (g189 (.star e))
  v_same v := by rw [← map_mul]; exact RingQuot.mkAlgHom_rel ℚ (Rel189.V_same v)
  v_diff v w h := by
    rw [← map_mul]
    exact (RingQuot.mkAlgHom_rel ℚ (Rel189.V_diff v w h)).trans (map_zero mk189)
  e1_src e := by rw [← map_mul]; exact RingQuot.mkAlgHom_rel ℚ (Rel189.E1_src e)
  e1_rng e := by rw [← map_mul]; exact RingQuot.mkAlgHom_rel ℚ (Rel189.E1_rng e)
  e2_rng e := by rw [← map_mul]; exact RingQuot.mkAlgHom_rel ℚ (Rel189.E2_rng e)
  e2_src e := by rw [← map_mul]; exact RingQuot.mkAlgHom_rel ℚ (Rel189.E2_src e)
  ck1_same e := by rw [← map_mul]; exact RingQuot.mkAlgHom_rel ℚ (Rel189.CK1_same e)
  ck1_diff e f h := by
    rw [← map_mul]
    exact (RingQuot.mkAlgHom_rel ℚ (Rel189.CK1_diff e f h)).trans (map_zero mk189)

@[simp] theorem S189_pv (v : Vert189) : S189.pv v = mk189 (g189 (.vert v)) := rfl
@[simp] theorem S189_pe (e : Edge189) : S189.pe e = mk189 (g189 (.edge e)) := rfl
@[simp] theorem S189_ps (e : Edge189) : S189.ps e = mk189 (g189 (.star e)) := rfl

/-- The generators of the free algebra, sent to the canonical representation on paths. -/
noncomputable def genRep : Gen189 → Module.End ℚ (PMod ℚ Vert189 Edge189)
  | .vert v => stdV ℚ v
  | .edge e => stdE ℚ src189 rng189 e
  | .star e => stdS ℚ src189 rng189 e

/-- The canonical representation of `R_189` on the free `ℚ`-module on `Vert189 × List Edge189`,
i.e. the representation "on finite paths". -/
noncomputable def rep189 : R_189 →ₐ[ℚ] Module.End ℚ (PMod ℚ Vert189 Edge189) :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ genRep, by
    intro a b h
    induction h with
    | V_same v => simpa [genRep] using (stdCK (K := ℚ) (sr := src189) (rg := rng189)).v_same v
    | V_diff v w hvw =>
        simpa [genRep] using (stdCK (K := ℚ) (sr := src189) (rg := rng189)).v_diff v w hvw
    | E1_src e => simpa [genRep] using (stdCK (K := ℚ) (sr := src189) (rg := rng189)).e1_src e
    | E1_rng e => simpa [genRep] using (stdCK (K := ℚ) (sr := src189) (rg := rng189)).e1_rng e
    | E2_rng e => simpa [genRep] using (stdCK (K := ℚ) (sr := src189) (rg := rng189)).e2_rng e
    | E2_src e => simpa [genRep] using (stdCK (K := ℚ) (sr := src189) (rg := rng189)).e2_src e
    | CK1_same e =>
        simpa [genRep] using (stdCK (K := ℚ) (sr := src189) (rg := rng189)).ck1_same e
    | CK1_diff e f hef =>
        simpa [genRep] using (stdCK (K := ℚ) (sr := src189) (rg := rng189)).ck1_diff e f hef⟩

@[simp] theorem rep189_mk (a : FreeAlgebra ℚ Gen189) :
    rep189 (mk189 a) = FreeAlgebra.lift ℚ genRep a :=
  RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ a

theorem rep189_pv (v : Vert189) : rep189 (S189.pv v) = stdV ℚ v := by
  simp [g189, genRep]

theorem rep189_pe (e : Edge189) : rep189 (S189.pe e) = stdE ℚ src189 rng189 e := by
  simp [g189, genRep]

theorem rep189_ps (e : Edge189) : rep189 (S189.ps e) = stdS ℚ src189 rng189 e := by
  simp [g189, genRep]

/-- The Cuntz–Krieger system generates `R_189` as a unital `ℚ`-algebra. -/
theorem adjoin_gens_eq_top :
    Algebra.adjoin ℚ (Set.range S189.pv ∪ Set.range S189.pe ∪ Set.range S189.ps) = ⊤ := by
  have hset : Set.range S189.pv ∪ Set.range S189.pe ∪ Set.range S189.ps
      = ⇑mk189 '' Set.range (FreeAlgebra.ι ℚ (X := Gen189)) := by
    ext a
    constructor
    · rintro ((⟨v, rfl⟩ | ⟨e, rfl⟩) | ⟨e, rfl⟩)
      exacts [⟨_, ⟨Gen189.vert v, rfl⟩, rfl⟩, ⟨_, ⟨Gen189.edge e, rfl⟩, rfl⟩,
        ⟨_, ⟨Gen189.star e, rfl⟩, rfl⟩]
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      cases g with
      | vert v => exact Or.inl (Or.inl ⟨v, rfl⟩)
      | edge e => exact Or.inl (Or.inr ⟨e, rfl⟩)
      | star e => exact Or.inr ⟨e, rfl⟩
  rw [hset, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top]
  exact (AlgHom.range_eq_top mk189).2 (RingQuot.mkAlgHom_surjective ℚ Rel189)

/-- **Spanning half of the basis theorem**: `R_189` is spanned over `ℚ` by `1` together with the
monomials `p q*`. -/
theorem span_basisFam_eq_top :
    Submodule.span ℚ (Set.range S189.basisFam) = ⊤ :=
  S189.span_basisFam_eq_top adjoin_gens_eq_top

/-- **Independence half of the basis theorem**: the canonical representation of `R_189` on the
free `ℚ`-module on paths is faithful. -/
theorem rep189_injective : Function.Injective rep189 :=
  CohnPath.injective_of_ckHom S189 rep189 rep189_pv rep189_pe rep189_ps adjoin_gens_eq_top

/-- The monomials `p q*` (and `1`) are `ℚ`-linearly independent in `R_189`. -/
theorem linearIndependent_basisFam : LinearIndependent ℚ S189.basisFam :=
  LinearIndependent.of_comp rep189.toLinearMap
    (by rw [CohnPath.ckHom_comp_basisFam S189 rep189 rep189_pv rep189_pe rep189_ps]
        exact CohnPath.stdCK_linearIndependent)

/-- Every monomial `p q*` is nonzero in `R_189`. -/
theorem basisFam_ne_zero (i : Option (PairIdx src189 rng189)) : S189.basisFam i ≠ 0 :=
  linearIndependent_basisFam.ne_zero i

/-- `p q* ≠ 0` for any two paths with a common range: the basis theorem in the form the DART
facts about this ring use it. -/
theorem pth_mul_pths_ne_zero {v u : Vert189} {l k : List Edge189}
    (hl : IsPath src189 rng189 v l) (hk : IsPath src189 rng189 u k)
    (h : endp rng189 v l = endp rng189 u k) : S189.pth v l * S189.pths u k ≠ 0 :=
  basisFam_ne_zero (some ⟨v, l, u, k, hl, hk, h⟩)

/-- Each vertex idempotent of `R_189` is nonzero — the smallest nonvacuity check on the
presentation. -/
theorem pv_ne_zero (v : Vert189) : S189.pv v ≠ 0 := by
  have h := pth_mul_pths_ne_zero (v := v) (u := v) (l := []) (k := []) trivial trivial rfl
  rw [CohnPath.CKSys.pth_nil, CohnPath.CKSys.pths_nil, S189.v_same] at h
  exact h

end R_189

end DartLean
