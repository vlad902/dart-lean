module

public import DartLean.Slop.Modules.NCColonCoherence
public import DartLean.Slop.Rings.R_113.Properties
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

namespace DartLean

/-! # `RING_000113` is right coherent

Right ideals of `Coord` are left ideals of `Coordᵐᵒᵖ`; we verify the (noncommutative) colon
criterion `NCColonCoherence.coherent_of_fg_lcolon`: for a finitely generated right ideal `I` and
`a ∈ Coord`, the right ideal `{r | a r ∈ I}` is finitely generated.

* A right ideal containing some `y` with `Q y = q ≠ 0` is finitely generated: `y R ⊇ y R''`, and
  every `x` is `y w` (`w ∈ R'' = {f₀ = s₀ = r₀ = 0}`) plus an element of the finite set of
  "low" elements (all polynomial coordinates reduced mod `q`, `n₀` mod `xq`).
* A finitely generated right ideal all of whose generators have `Q = 0` is finite.
* If `Q a = 0` the colon contains `a₁` (`Q a₁ = x`); if `Q a ≠ 0` and `I ∋ y` with `Q y ≠ 0` it
  contains `q(a₂)a₁`; otherwise `I` is finite and `r ↦ a r` is injective, so the colon is
  finite. -/

namespace R_113

open Polynomial Coord MulOpposite NCColonCoherence

/-- `R'' = {f₀ = s₀ = r₀ = 0}`. -/
def Rpp (w : Coord) : Prop := w.f0 = 0 ∧ w.s0 = 0 ∧ r0 w = 0

theorem mul_Rpp (x : Coord) {w : Coord} (hw : Rpp w) :
    x * w = ⟨0, 0, qq x * w.g, qq x * w.f1, qq x * w.f2, qq x * w.h, qq x * w.n0,
      qq x * w.n1, qq x * w.n3⟩ := by
  obtain ⟨h0, hs, hr⟩ := hw
  have ht : tau w = 0 := by rw [tau, hr, hs, add_zero]
  ext : 1 <;> simp [h0, hs, hr, ht]

theorem monic_of_ne_zero {q : (ZMod 2)[X]} (hq : q ≠ 0) : q.Monic := by
  have h := leadingCoeff_ne_zero.mpr hq
  rcases DartLean.SemiArtinianCompletion.zmod2_cases q.leadingCoeff with h' | h'
  · exact absurd h' h
  · exact h'

theorem finite_degree_lt (n : ℕ) : {p : (ZMod 2)[X] | p.degree < n}.Finite := by
  refine Set.Finite.of_finite_image (f := fun p : (ZMod 2)[X] => fun i : Fin n => p.coeff i)
    (Set.toFinite _) ?_
  intro p hp q hq hpq
  ext k
  by_cases hk : k < n
  · exact congrFun hpq ⟨k, hk⟩
  · have hk' : (n : WithBot ℕ) ≤ k := by exact_mod_cast not_lt.mp hk
    rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp hk'),
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (show q.degree < n from hq) hk')]

/-- Elements with all polynomial coordinates of degree `< m` (`n₀` of degree `< m + 1`). -/
def LowSet (m : ℕ) : Set Coord :=
  {z | z.g.degree < m ∧ z.f1.degree < m ∧ z.f2.degree < m ∧ z.h.degree < m ∧
    z.n0.degree < (m + 1 : ℕ) ∧ z.n1.degree < m ∧ z.n3.degree < m}

theorem finite_lowSet (m : ℕ) : (LowSet m).Finite := by
  let f : Coord → ZMod 2 × ZMod 2 × (ZMod 2)[X] × (ZMod 2)[X] × (ZMod 2)[X] × (ZMod 2)[X] ×
      (ZMod 2)[X] × (ZMod 2)[X] × (ZMod 2)[X] := fun u =>
    (u.f0, u.s0, u.g, u.f1, u.f2, u.h, u.n0, u.n1, u.n3)
  have hf : Function.Injective f := by
    intro u v h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact Coord.ext h0 h1 h2 h3 h4 h5 h6 h7 h8
  have P := finite_degree_lt m
  have P1 := finite_degree_lt (m + 1)
  refine Set.Finite.of_finite_image (f := f) ?_ hf.injOn
  refine ((Set.finite_univ (α := ZMod 2)).prod ((Set.finite_univ (α := ZMod 2)).prod
    (P.prod (P.prod (P.prod (P.prod (P1.prod (P.prod P)))))))).subset ?_
  rintro _ ⟨z, ⟨a, b, c, d, e, g, h⟩, rfl⟩
  exact ⟨trivial, trivial, a, b, c, d, e, g, h⟩

/-- Division with remainder by `y` with `Q y ≠ 0`. -/
theorem exists_low {y : Coord} (hq : qq y ≠ 0) (x : Coord) :
    ∃ w, Rpp w ∧ x - y * w ∈ LowSet (qq y).natDegree := by
  set q := qq y with hqdef
  have hm : q.Monic := monic_of_ne_zero hq
  have hXm : (X * q).Monic := monic_X.mul hm
  have hdq : q.degree = q.natDegree := degree_eq_natDegree hq
  have hdXq : (X * q).degree = ((q.natDegree + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hXm.ne_zero, natDegree_mul X_ne_zero hq, natDegree_X, add_comm]
  have key : ∀ p, p - q * (p /ₘ q) = p %ₘ q := fun p => by
    rw [sub_eq_iff_eq_add]
    exact (modByMonic_add_div p q).symm
  have keyX : ∀ p, p - q * (X * (p /ₘ (X * q))) = p %ₘ (X * q) := fun p => by
    rw [sub_eq_iff_eq_add, ← mul_assoc, mul_comm q X]
    exact (modByMonic_add_div p (X * q)).symm
  have hw : Rpp ⟨0, 0, x.g /ₘ q, x.f1 /ₘ q, x.f2 /ₘ q, x.h /ₘ q, X * (x.n0 /ₘ (X * q)),
      x.n1 /ₘ q, x.n3 /ₘ q⟩ := ⟨rfl, rfl, by simp [r0]⟩
  refine ⟨_, hw, ?_⟩
  rw [mul_Rpp y hw, ← hqdef]
  rw [sub_eq_add_neg]
  simp only [LowSet, Set.mem_ofPred_eq, add_g, add_f1, add_f2, add_h, add_n0,
    add_n1, add_n3, neg_g, neg_f1, neg_f2, neg_h, neg_n0, neg_n1, neg_n3]
  simp only [← sub_eq_add_neg, key, keyX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [← hdXq]; exact degree_modByMonic_lt _ hXm)
    | (rw [← hdq]; exact degree_modByMonic_lt _ hm)

/-- **Lemma A.** A right ideal containing an element `y` with `Q y ≠ 0` is finitely generated. -/
theorem fg_of_mem_qq_ne {J : Ideal Coordᵐᵒᵖ} {y : Coord} (hy : op y ∈ J) (hq : qq y ≠ 0) :
    J.FG := by
  set T : Set Coordᵐᵒᵖ := {Z | Z ∈ J ∧ unop Z ∈ LowSet (qq y).natDegree} with hT
  have hTfin : T.Finite :=
    ((finite_lowSet _).image op).subset fun Z hZ => ⟨unop Z, hZ.2, op_unop Z⟩
  refine Submodule.fg_def.mpr ⟨insert (op y) T, hTfin.insert _, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro Z (rfl | hZ)
    · exact hy
    · exact hZ.1
  · intro Z hZ
    obtain ⟨w, -, hlow⟩ := exists_low hq (unop Z)
    have hyw : op (y * w) ∈ J := by
      rw [op_mul]; exact J.smul_mem (op w) hy
    have hmem : op (unop Z - y * w) ∈ T := ⟨by rw [op_sub, op_unop]; exact J.sub_mem hZ hyw, by
      rw [unop_op]; exact hlow⟩
    have hZ' : Z = op (unop Z - y * w) + op w • op y := by
      rw [smul_eq_mul, ← op_mul, op_sub, op_unop, sub_add_cancel]
    rw [hZ']
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ hmem))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))

/-- **Lemma B.** A finitely generated right ideal whose generators all have `Q = 0` is finite. -/
theorem finite_of_fg_qq_zero {J : Ideal Coordᵐᵒᵖ} (hJ : J.FG)
    (hq : ∀ Z ∈ J, qq (unop Z) = 0) : (J : Set Coordᵐᵒᵖ).Finite := by
  obtain ⟨S, hS⟩ := hJ
  set S3 : Set Coord := (fun s : Coordᵐᵒᵖ => unop s) '' S ∪
    (fun s : Coordᵐᵒᵖ => unop s * gen 4) '' S ∪ (fun s : Coordᵐᵒᵖ => unop s * gen 5) '' S
    with hS3
  have hS3fin : S3.Finite :=
    (((S.finite_toSet.image _).union (S.finite_toSet.image _)).union (S.finite_toSet.image _))
  set V := Submodule.span (ZMod 2) S3
  have hVfin : (V : Set Coord).Finite := by
    have : Module.Finite (ZMod 2) V := Module.Finite.span_of_finite (ZMod 2) hS3fin
    have : Finite V := Module.finite_of_finite (ZMod 2)
    exact Set.toFinite _
  have hSJ : ∀ s ∈ S, qq (unop s) = 0 := fun s hs =>
    hq s (hS ▸ Submodule.subset_span hs)
  have hmulV : ∀ x ∈ V, ∀ r : Coord, x * r ∈ V := by
    intro x hx r
    induction hx using Submodule.span_induction with
    | mem x hx =>
        rcases hx with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩
        · rw [mul_eq_of_qq_eq_zero (hSJ s hs) r]
          refine V.add_mem (V.add_mem (V.smul_mem _ ?_) (V.smul_mem _ ?_)) (V.smul_mem _ ?_)
          · exact Submodule.subset_span (Or.inl (Or.inl ⟨s, hs, rfl⟩))
          · exact Submodule.subset_span (Or.inl (Or.inr ⟨s, hs, rfl⟩))
          · exact Submodule.subset_span (Or.inr ⟨s, hs, rfl⟩)
        · rw [(isW_mul_gen4 (unop s)).mul r]
          exact V.smul_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨s, hs, rfl⟩)))
        · rw [(isW_mul_gen5 (unop s)).mul r]
          exact V.smul_mem _ (Submodule.subset_span (Or.inr ⟨s, hs, rfl⟩))
    | zero => rw [zero_mul]; exact V.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact V.add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact V.smul_mem c hx
  have hJV : ∀ Z ∈ J, unop Z ∈ V := by
    intro Z hZ
    rw [← hS] at hZ
    induction hZ using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Or.inl (Or.inl ⟨x, hx, rfl⟩))
    | zero => rw [unop_zero]; exact V.zero_mem
    | add x y _ _ hx hy => rw [unop_add]; exact V.add_mem hx hy
    | smul R x _ hx => rw [smul_eq_mul, unop_mul]; exact hmulV _ hx _
  exact (hVfin.image op).subset fun Z hZ => ⟨unop Z, hJV Z hZ, op_unop Z⟩

theorem mul_left_injective_of_qq_ne {a : Coord} (ha : qq a ≠ 0) :
    Function.Injective (fun z : Coord => a * z) := by
  intro z z' h
  have h' : a * (z - z') = 0 := by
    simp only at h
    rw [mul_sub, h, sub_self]
  rw [← sub_eq_zero]
  rcases DartLean.SemiArtinianCompletion.zmod2_cases a.f0 with h0 | h0
  · rcases DartLean.SemiArtinianCompletion.zmod2_cases (z - z').f0 with h1 | h1
    · exact right_eq_zero_of_qq_ne h' h0 h1 ha
    · exact absurd (by rw [left_eq_zero_of_f0_right h' h1, qq_zero]) ha
  · exact right_eq_zero_of_f0_left h' h0

/-- The colon criterion for `Coordᵐᵒᵖ`. -/
theorem fg_lcolon (I : Ideal Coordᵐᵒᵖ) (hI : I.FG) (A : Coordᵐᵒᵖ) : (lcolon I A).FG := by
  set a := unop A with ha
  have hA : A = op a := (op_unop A).symm
  have hmem : ∀ r : Coord, op r ∈ lcolon I A ↔ op (a * r) ∈ I := by
    intro r
    rw [mem_lcolon, hA, ← op_mul]
  by_cases hqa : qq a = 0
  · refine fg_of_mem_qq_ne (y := gen 1) ((hmem _).mpr ?_) (by simp [gen, qq])
    rw [mul_eq_of_qq_eq_zero hqa]
    simp [gen, r0]
  · by_cases hI0 : ∃ Y ∈ I, qq (unop Y) ≠ 0
    · obtain ⟨Y, hY, hqY⟩ := hI0
      set q := qq (unop Y)
      have hw : Rpp (⟨0, 0, 0, q, 0, 0, 0, 0, 0⟩ : Coord) := ⟨rfl, rfl, by simp [r0]⟩
      have hw' : Rpp (⟨0, 0, 0, qq a, 0, 0, 0, 0, 0⟩ : Coord) := ⟨rfl, rfl, by simp [r0]⟩
      refine fg_of_mem_qq_ne (y := ⟨0, 0, 0, q, 0, 0, 0, 0, 0⟩) ((hmem _).mpr ?_) ?_
      · have e : a * ⟨0, 0, 0, q, 0, 0, 0, 0, 0⟩ = unop Y * ⟨0, 0, 0, qq a, 0, 0, 0, 0, 0⟩ := by
          rw [mul_Rpp _ hw, mul_Rpp _ hw']
          ext : 1 <;> simp [q, mul_comm]
        rw [e, op_mul, op_unop]
        exact I.smul_mem _ hY
      · change C 0 + X * (q + 0) ≠ 0
        rw [map_zero, zero_add, add_zero]
        exact mul_ne_zero X_ne_zero hqY
    · push Not at hI0
      have hIfin := finite_of_fg_qq_zero hI hI0
      have hCfin : (lcolon I A : Set Coordᵐᵒᵖ).Finite := by
        have hinj := mul_left_injective_of_qq_ne hqa
        have : (unop '' (lcolon I A : Set Coordᵐᵒᵖ)) ⊆
            (fun z : Coord => a * z) ⁻¹' (unop '' (I : Set Coordᵐᵒᵖ)) := by
          rintro _ ⟨R, hR, rfl⟩
          refine ⟨op (a * unop R), ?_, by simp⟩
          rw [← op_unop R] at hR
          exact (hmem _).mp hR
        have h2 := ((hIfin.image unop).preimage hinj.injOn).subset this
        refine (h2.image op).subset fun Z hZ => ⟨unop Z, ⟨Z, hZ, rfl⟩, op_unop Z⟩
      exact Submodule.fg_def.mpr ⟨_, hCfin, Submodule.span_eq _⟩

theorem coord_op_coherent : P_87.toPred Coordᵐᵒᵖ :=
  coherent_of_fg_lcolon fun I hI A => fg_lcolon I hI A

end R_113

/-- `RING_000113` is right coherent (`PROP_000087`). -/
@[dart_ring_property]
theorem P_87_right_R_113 : P_87.right R_113 :=
  R_113.right_of_coord P_87 R_113.coord_op_coherent

end DartLean
