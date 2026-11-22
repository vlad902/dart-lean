module

public import DartLean.Slop.RingProperties.P_148.Def
public import Mathlib.Algebra.SkewMonoidAlgebra.Basic

@[expose] public section

/-! # Left max rings descend from skew group rings over finite groups

If `S ∗ G` (`G` a finite group acting on `S` by ring automorphisms) is a left max ring
(`PROP_000148`), then so is `S`.

Given a nonzero `S`-module `V`, the induced module `W = (G → V)`, with
`(s·w)(g) = (g • s)·w(g)` and `(a·w)(g) = w(g a)`, is an `S ∗ G`-module.  A maximal submodule
`P` of `W` gives a simple module `Q = W/P`, which is generated over `S` by the finitely many
`a·q₀` (`a ∈ G`), hence has a maximal `S`-submodule `Q'`.  The maps `ι_g : v ↦ [δ_g v]` are
semilinear (`ι_g (s v) = (g⁻¹ • s)·ι_g v`) and jointly generate `Q`, so some `ι_g⁻¹(Q')` is a
proper, hence (by simplicity of `Q/Q'`) maximal, `S`-submodule of `V`. -/

namespace DartLean

namespace SkewGroupMax

universe u

variable {S : Type u} [Ring S] {G : Type} [Group G] [MulSemiringAction G S]

/-- The coefficient embedding `S → S ∗ G`. -/
noncomputable def ofS : S →+* SkewMonoidAlgebra S G where
  toFun t := SkewMonoidAlgebra.single 1 t
  map_one' := SkewMonoidAlgebra.single_one_one
  map_mul' a b := by rw [SkewMonoidAlgebra.single_mul_single, one_mul, one_smul]
  map_zero' := by simp
  map_add' a b := by simp

variable (G) (V : Type u) [AddCommGroup V] [Module S V]

/-- The induced module `G → V` (a type synonym). -/
def Ind : Type u := G → V

instance : AddCommGroup (Ind G V) := inferInstanceAs (AddCommGroup (G → V))

/-- `s` acts on `G → V` by `(s·w)(g) = (g • s)·w(g)`. -/
noncomputable def sAct : S →+* AddMonoid.End (Ind G V) where
  toFun s := AddMonoidHom.mk' (fun (w : G → V) g => (g • s) • w g)
    (fun w w' => funext fun g => smul_add _ (w g) (w' g))
  map_one' := by
    refine AddMonoidHom.ext fun (w : G → V) => funext fun g => ?_
    change (g • (1 : S)) • w g = w g
    rw [smul_one, one_smul]
  map_mul' s t := by
    refine AddMonoidHom.ext fun (w : G → V) => funext fun g => ?_
    change (g • (s * t)) • w g = (g • s) • (g • t) • w g
    rw [smul_mul', mul_smul]
  map_zero' := by
    refine AddMonoidHom.ext fun (w : G → V) => funext fun g => ?_
    change (g • (0 : S)) • w g = 0
    rw [smul_zero, zero_smul]
  map_add' s t := by
    refine AddMonoidHom.ext fun (w : G → V) => funext fun g => ?_
    change (g • (s + t)) • w g = (g • s) • w g + (g • t) • w g
    rw [smul_add, add_smul]

/-- `a ∈ G` acts on `G → V` by right translation `(a·w)(g) = w(g a)`. -/
noncomputable def gAct : G →* AddMonoid.End (Ind G V) where
  toFun a := AddMonoidHom.mk' (fun (w : G → V) g => w (g * a)) (fun _ _ => rfl)
  map_one' := by
    refine AddMonoidHom.ext fun (w : G → V) => funext fun g => ?_
    change w (g * 1) = w g
    rw [mul_one]
  map_mul' a b := by
    refine AddMonoidHom.ext fun (w : G → V) => funext fun g => ?_
    change w (g * (a * b)) = w (g * a * b)
    rw [mul_assoc]

/-- The representation of `S ∗ G` on the induced module. -/
noncomputable def rep : SkewMonoidAlgebra S G →+* AddMonoid.End (Ind G V) :=
  SkewMonoidAlgebra.liftNCRingHom (sAct G V) (gAct G V) (by
    intro x y
    refine AddMonoidHom.ext fun (w : G → V) => funext fun g => ?_
    change (g • y • x) • w (g * y) = ((g * y) • x) • w (g * y)
    rw [mul_smul])

noncomputable instance : Module (SkewMonoidAlgebra S G) (Ind G V) :=
  Module.compHom (Ind G V) (rep G V)

lemma smul_def (r : SkewMonoidAlgebra S G) (w : Ind G V) : r • w = rep G V r w := rfl

lemma ofS_smul (s : S) (w : Ind G V) (g : G) :
    ((ofS s : SkewMonoidAlgebra S G) • w) g = (g • s) • w g := by
  have h1 : rep G V (ofS s) = sAct G V s * gAct G V 1 := SkewMonoidAlgebra.liftNC_single _ _ _ _
  rw [smul_def, h1, map_one, mul_one]
  rfl

/-- `δ_g v`. -/
def sing [DecidableEq G] (g : G) (v : V) : Ind G V := Pi.single g v

omit [Group G] in
lemma sing_add [DecidableEq G] (g : G) (v v' : V) :
    sing G V g (v + v') = sing G V g v + sing G V g v' := Pi.single_add (f := fun _ : G => V) g v v'

omit [Group G] in
lemma sing_zero [DecidableEq G] (g : G) : sing G V g 0 = 0 := Pi.single_zero g

omit [Group G] in
lemma sing_sub [DecidableEq G] (g : G) (v v' : V) :
    sing G V g (v - v') = sing G V g v - sing G V g v' := Pi.single_sub (f := fun _ : G => V) g v v'

omit [Group G] in
lemma sum_sing [DecidableEq G] [Fintype G] (w : Ind G V) : ∑ g, sing G V g (w g) = w :=
  Finset.univ_sum_single (show G → V from w)

lemma ofS_smul_single [DecidableEq G] (s : S) (g : G) (v : V) :
    (ofS s : SkewMonoidAlgebra S G) • sing G V g v = sing G V g ((g • s) • v) := by
  funext g'
  rw [ofS_smul]
  by_cases h : g' = g
  · subst h; simp [sing]
  · simp [sing, h]

lemma single_smul (a : G) (s : S) :
    (SkewMonoidAlgebra.single a s : SkewMonoidAlgebra S G)
      = ofS s * SkewMonoidAlgebra.single a 1 := by
  change _ = SkewMonoidAlgebra.single 1 s * _
  rw [SkewMonoidAlgebra.single_mul_single, one_mul, smul_one, mul_one]

variable {G V}

/-- **Max rings descend from skew group rings over finite groups.** -/
theorem P_148_left_of_skewMonoidAlgebra [Finite G]
    (h : P_148.left (SkewMonoidAlgebra S G)) : P_148.left S := by
  classical
  have : Fintype G := Fintype.ofFinite G
  intro V _ _ hV
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hW : Nontrivial (Ind G V) := ⟨⟨fun _ => v₀, 0, fun h0 => hv₀ (congrFun h0 1)⟩⟩
  obtain ⟨P, hP⟩ := h (Ind G V) hW
  set R := SkewMonoidAlgebra S G
  have hQ : IsSimpleModule R (Ind G V ⧸ P) := isSimpleModule_iff_isCoatom.mpr hP
  let Q := Ind G V ⧸ P
  have : Nontrivial Q := IsSimpleModule.nontrivial R _
  let _ : Module S Q := Module.compHom Q (ofS : S →+* R)
  have hsQ : ∀ (s : S) (q : Q), s • q = (ofS s : R) • q := fun _ _ => rfl
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : Q)
  have htop : Submodule.span R {q₀} = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left
      (fun hb => hq₀ (Submodule.span_singleton_eq_bot.mp hb))
  -- `Q` is finitely generated over `S`
  have hfin : Module.Finite S Q := by
    refine ⟨⟨Finset.univ.image fun a : G => (SkewMonoidAlgebra.single a 1 : R) • q₀, ?_⟩⟩
    rw [eq_top_iff]
    rintro q -
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : q ∈ _)
    induction r using SkewMonoidAlgebra.induction_on with
    | zero => rw [zero_smul]; exact Submodule.zero_mem _
    | add f f' hf hf' => rw [add_smul]; exact Submodule.add_mem _ hf hf'
    | single a s =>
      rw [single_smul, mul_smul, ← hsQ]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp
  have hQnt : (⊥ : Submodule S Q) ≠ ⊤ := by
    intro hb
    have : q₀ ∈ (⊥ : Submodule S Q) := hb ▸ Submodule.mem_top
    exact hq₀ ((Submodule.mem_bot S).mp this)
  obtain ⟨Q', hQ', -⟩ := (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule S Q)).resolve_left
    hQnt
  -- some `ι_g` escapes `Q'`
  have hι : ∀ (g : G) (s : S) (v : V), s • (Submodule.Quotient.mk (sing G V g v) : Q)
      = Submodule.Quotient.mk (sing G V g ((g • s) • v)) := by
    intro g s v
    rw [hsQ, ← Submodule.Quotient.mk_smul, ofS_smul_single]
  obtain ⟨g, v, hv⟩ : ∃ g v,
      (Submodule.Quotient.mk (sing G V g v) : Q) ∉ Q' := by
    by_contra hall
    push Not at hall
    refine hQ'.1 (eq_top_iff.mpr fun q _ => ?_)
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective P q
    change (Submodule.Quotient.mk w : Q) ∈ Q'
    rw [← sum_sing G V w]
    rw [show (Submodule.Quotient.mk (∑ g, sing G V g (w g)) : Q)
        = ∑ g, (Submodule.Quotient.mk (sing G V g (w g)) : Q) from
      map_sum (P.mkQ.toAddMonoidHom) _ _]
    exact Submodule.sum_mem _ fun g _ => hall g (w g)
  -- the kernel of `ι_g` modulo `Q'`
  let K : Submodule S V :=
    { carrier := {u | (Submodule.Quotient.mk (sing G V g u) : Q) ∈ Q'}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at *
        rw [sing_add]
        exact Q'.add_mem ha hb
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, sing_zero]
        exact Q'.zero_mem
      smul_mem' := by
        intro s u hu
        simp only [Set.mem_ofPred_eq] at *
        have := Q'.smul_mem (g⁻¹ • s) hu
        rwa [hι, smul_inv_smul] at this }
  refine ⟨K, fun hK => hv (hK ▸ Submodule.mem_top : v ∈ K), fun L hKL => ?_⟩
  obtain ⟨l, hlL, hlK⟩ := IsConcreteLE.exists_of_lt hKL
  have hsup : Q' ⊔ Submodule.span S {(Submodule.Quotient.mk (sing G V g l) : Q)} = ⊤ :=
    hQ'.2 _ (lt_of_le_of_ne le_sup_left fun he => hlK (by
      change _ ∈ Q'
      rw [he]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  rw [eq_top_iff]
  intro u _
  have hu : (Submodule.Quotient.mk (sing G V g u) : Q) ∈
      Q' ⊔ Submodule.span S {(Submodule.Quotient.mk (sing G V g l) : Q)} :=
    hsup ▸ Submodule.mem_top
  obtain ⟨q', hq', z, hz, hsum⟩ := Submodule.mem_sup.mp hu
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [hι] at hsum
  have hdiff : u - (g • s) • l ∈ K := by
    change (Submodule.Quotient.mk (sing G V g (u - (g • s) • l)) : Q) ∈ Q'
    rw [sing_sub, Submodule.Quotient.mk_sub, ← hsum, add_sub_cancel_right]
    exact hq'
  have := L.add_mem (hKL.le hdiff) (L.smul_mem (g • s) hlL)
  rwa [sub_add_cancel] at this

end SkewGroupMax

end DartLean
