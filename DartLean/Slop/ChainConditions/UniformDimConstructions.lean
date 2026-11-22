module

public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.ChainConditions.UdimRingEquiv
public import DartLean.Slop.ChainConditions.PolynomialUniform
public import DartLean.Slop.ChainConditions.UniformDimensionSimple
public import DartLean.Slop.ChainConditions.ProdUniform
public import Mathlib.RingTheory.Polynomial.Opposites
public import DartLean.Slop.Localization.NonOreDomain
public import DartLean.Slop.OreExtension.OrePolyDegree
public import DartLean.Slop.RingTheorems.T_100032
public import DartLean.Slop.Triangular.TriangularSerial
public import Mathlib.RingTheory.LocalRing.Basic

@[expose] public section

namespace DartLean

/-! # Elementwise tools for computing uniform dimension

* `UDC.isUniformSubmodule_of_forall`: a nonzero submodule `U` is uniform as soon as any two
  nonzero elements of `U` have a common nonzero multiple-combination `r • x = s • y ≠ 0`;
* `DartLean.isEssential_of_forall_exists_smul`: `E` is essential as soon as every nonzero element has a nonzero
  multiple in `E`;
* `UDC.isUniformSum_two` / `UDC.isUniformSum_three`: assembling short uniform direct sums;
* `UDC.udim_eq_two_of_comm`: a commutative ring `R` with a map `F : R → D` to a domain whose
  kernel is a uniform principal ideal `Rg`, and an element `z` with `zg = 0` and `F z ≠ 0`, has
  uniform dimension `2` (`Rz ⊕ Rg` is essential).  This covers the "domain plus a nilpotent or
  extra component" rings `ℚ[x,y]/(x²,xy)`, `k[[x,y]]/(x²,xy)`, `ℚ[x,y,z]/(xz,yz)`, Kerr's ring. -/

universe u

namespace UDC

section General

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A nonzero submodule in which any two nonzero elements have a common nonzero "multiple"
`r • x = s • y` is uniform. -/
theorem isUniformSubmodule_of_forall {U : Submodule R M} (hU : U ≠ ⊥)
    (h : ∀ x ∈ U, ∀ y ∈ U, x ≠ 0 → y ≠ 0 → ∃ r s : R, r • x = s • y ∧ r • x ≠ 0) :
    IsUniformSubmodule U := by
  refine ⟨hU, fun K L hK hL hK0 hL0 => ?_⟩
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  obtain ⟨r, s, hrs, hne⟩ := h x (hK hxK) y (hL hyL) hx0 hy0
  intro hbot
  have hmem : r • x ∈ K ⊓ L := ⟨K.smul_mem r hxK, hrs ▸ L.smul_mem s hyL⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hne hmem

theorem isUniformSum_one {U : Submodule R M} (hU : IsUniformSubmodule U) : IsUniformSum 1 U :=
  ⟨U, ⊥, hU, rfl, disjoint_bot_right, (sup_bot_eq _).symm⟩

theorem isUniformSum_two {U V : Submodule R M} (hU : IsUniformSubmodule U)
    (hV : IsUniformSubmodule V) (hUV : Disjoint U V) : IsUniformSum 2 (U ⊔ V) :=
  ⟨U, V, hU, isUniformSum_one hV, hUV, rfl⟩

theorem isUniformSum_three {U V W : Submodule R M} (hU : IsUniformSubmodule U)
    (hV : IsUniformSubmodule V) (hW : IsUniformSubmodule W) (hVW : Disjoint V W)
    (hUVW : Disjoint U (V ⊔ W)) : IsUniformSum 3 (U ⊔ (V ⊔ W)) :=
  ⟨U, V ⊔ W, hU, isUniformSum_two hV hW hVW, hUVW, rfl⟩

/-- `udim = 1` from uniformity of the whole module. -/
theorem udim_eq_one_of_isUniform (h : IsUniformSubmodule (⊤ : Submodule R M)) : udim R M = 1 :=
  udim_eq_of_isUniformSum (isUniformSum_one h) isEssential_top

end General

section Comm

variable {R : Type*} [CommRing R] {D : Type*} [CommRing D] [IsDomain D]

/-- A principal ideal `Rz` of a commutative ring is uniform if some map `G` to a domain does not
kill `z` and kills `s` only when `s z = 0`. -/
theorem isUniform_span_of_map (G : R →+* D) {z : R} (hG : ∀ s, G s = 0 → s * z = 0)
    (hz : G z ≠ 0) : IsUniformSubmodule (Ideal.span ({z} : Set R) : Submodule R R) := by
  have hinj : ∀ u ∈ (Ideal.span ({z} : Set R) : Submodule R R), G u = 0 → u = 0 := by
    intro u hu hGu
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    rw [map_mul] at hGu
    exact hG s ((mul_eq_zero.mp hGu).resolve_right hz)
  have hz0 : z ≠ 0 := fun h => hz (by rw [h, map_zero])
  refine isUniformSubmodule_of_forall ?_ fun x hx y hy hx0 hy0 => ⟨y, x, mul_comm y x, ?_⟩
  · rw [Ne, Submodule.eq_bot_iff]
    exact fun h => hz0 (h z (Ideal.mem_span_singleton_self z))
  · have hxy : y • x ∈ (Ideal.span ({z} : Set R) : Submodule R R) :=
      Submodule.smul_mem _ y hx
    intro h0
    have hGx : G x ≠ 0 := fun h => hx0 (hinj x hx h)
    have hGy : G y ≠ 0 := fun h => hy0 (hinj y hy h)
    have : G (y • x) = 0 := by rw [h0, map_zero]
    rw [smul_eq_mul, map_mul] at this
    exact mul_ne_zero hGy hGx this

/-- **Uniform dimension `2` for "domain plus a uniform kernel".**  If `F : R → D` is a map to a
domain whose kernel lies in a uniform principal ideal `Rg`, and `z` satisfies `z g = 0` and
`F z ≠ 0`, then `Rz ⊕ Rg` is an essential direct sum of two uniform ideals. -/
theorem isUniformSum_two_of_comm (F : R →+* D) {g z : R}
    (hker : ∀ r, F r = 0 → r ∈ Ideal.span ({g} : Set R))
    (hgU : IsUniformSubmodule (Ideal.span ({g} : Set R) : Submodule R R))
    (hzg : z * g = 0) (hz : F z ≠ 0) :
    IsUniformSum 2 ((Ideal.span ({z} : Set R) : Submodule R R) ⊔ Ideal.span ({g} : Set R)) ∧
      IsEssential ((Ideal.span ({z} : Set R) : Submodule R R) ⊔ Ideal.span ({g} : Set R)) := by
  have hFg : F g = 0 := by
    have := congrArg F hzg
    rw [map_mul, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hz
  have hG : ∀ s, F s = 0 → s * z = 0 := by
    intro s hs
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (hker s hs)
    rw [mul_assoc, mul_comm g z, hzg, mul_zero]
  have hzU := isUniform_span_of_map F hG hz
  have hdisj : Disjoint (Ideal.span ({z} : Set R) : Submodule R R)
      (Ideal.span ({g} : Set R) : Submodule R R) := by
    rw [Submodule.disjoint_def]
    intro x hxz hxg
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hxz
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hxg
    apply hG s
    have := congrArg F ht
    rw [map_mul, map_mul, hFg, mul_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hz
  refine ⟨isUniformSum_two hzU hgU hdisj, ?_⟩
  refine DartLean.isEssential_of_forall_exists_smul fun x hx0 => ?_
  by_cases hFx : F x = 0
  · exact ⟨1, by rwa [one_smul], by rw [one_smul]; exact Submodule.mem_sup_right (hker x hFx)⟩
  · refine ⟨z, ?_, Submodule.mem_sup_left ?_⟩
    · intro h
      have := congrArg F h
      rw [smul_eq_mul, map_mul, map_zero] at this
      exact mul_ne_zero hz hFx this
    · rw [smul_eq_mul, mul_comm]
      exact Ideal.mul_mem_left _ x (Ideal.mem_span_singleton_self z)

/-- **Uniform dimension `2` for "domain plus a uniform kernel"** (see
`isUniformSum_two_of_comm`). -/
theorem udim_eq_two_of_comm (F : R →+* D) {g z : R}
    (hker : ∀ r, F r = 0 → r ∈ Ideal.span ({g} : Set R))
    (hgU : IsUniformSubmodule (Ideal.span ({g} : Set R) : Submodule R R))
    (hzg : z * g = 0) (hz : F z ≠ 0) : udim R R = 2 :=
  let h := isUniformSum_two_of_comm F hker hgU hzg hz
  udim_eq_of_isUniformSum h.1 h.2

end Comm


section Matrix

variable {R : Type*} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The left ideal of `Mₙ(R)` of matrices whose column `q` has all entries in the left ideal
`I q`. -/
def matIdeal (I : n → Submodule R R) : Submodule (Matrix n n R) (Matrix n n R) where
  carrier := {A | ∀ p q, A p q ∈ I q}
  add_mem' ha hb p q := (I q).add_mem (ha p q) (hb p q)
  zero_mem' p q := (I q).zero_mem
  smul_mem' B A hA p q := by
    change (B * A) p q ∈ I q
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem _ fun r _ => (I q).smul_mem (B p r) (hA r q)

theorem mem_matIdeal {I : n → Submodule R R} {A : Matrix n n R} :
    A ∈ matIdeal I ↔ ∀ p q, A p q ∈ I q := Iff.rfl

theorem matIdeal_inf (I J : n → Submodule R R) :
    matIdeal I ⊓ matIdeal J = matIdeal (I ⊓ J) := by
  ext A
  simp only [Submodule.mem_inf, mem_matIdeal, Pi.inf_apply]
  exact ⟨fun h p q => ⟨h.1 p q, h.2 p q⟩, fun h => ⟨fun p q => (h p q).1, fun p q => (h p q).2⟩⟩

theorem matIdeal_sup (I J : n → Submodule R R) :
    matIdeal I ⊔ matIdeal J = matIdeal (I ⊔ J) := by
  refine le_antisymm (sup_le (fun A hA p q => ?_) (fun A hA p q => ?_)) (fun A hA => ?_)
  · exact Submodule.mem_sup_left (hA p q)
  · exact Submodule.mem_sup_right (hA p q)
  · have h : ∀ p q, ∃ b ∈ I q, ∃ c ∈ J q, b + c = A p q := fun p q =>
      Submodule.mem_sup.mp (hA p q)
    choose b hb c hc hbc using h
    have hA' : A = Matrix.of b + Matrix.of c := by
      ext p q; simp [hbc]
    rw [hA']
    exact Submodule.add_mem_sup (fun p q => hb p q) (fun p q => hc p q)

theorem matIdeal_bot : matIdeal (fun _ : n => (⊥ : Submodule R R)) = ⊥ := by
  ext A
  simp only [mem_matIdeal, Submodule.mem_bot]
  exact ⟨fun h => by ext p q; exact h p q, fun h p q => by simp [h]⟩

/-- The left ideal of matrices supported on column `j`, with entries in `U`. -/
def colIdeal (j : n) (U : Submodule R R) : Submodule (Matrix n n R) (Matrix n n R) :=
  matIdeal (Function.update (fun _ => ⊥) j U)

theorem colIdeal_sup (j : n) (U V : Submodule R R) :
    colIdeal j U ⊔ colIdeal j V = colIdeal j (U ⊔ V) := by
  rw [colIdeal, colIdeal, colIdeal, matIdeal_sup]
  congr 1
  funext q
  by_cases hq : q = j
  · subst hq; simp
  · simp [Function.update_of_ne hq]

theorem colIdeal_inf (j : n) (U V : Submodule R R) :
    colIdeal j U ⊓ colIdeal j V = colIdeal j (U ⊓ V) := by
  rw [colIdeal, colIdeal, colIdeal, matIdeal_inf]
  congr 1
  funext q
  by_cases hq : q = j
  · subst hq; simp
  · simp [Function.update_of_ne hq]

theorem colIdeal_bot (j : n) : colIdeal j (⊥ : Submodule R R) = ⊥ := by
  rw [colIdeal, Function.update_eq_self_iff.mpr rfl, matIdeal_bot]

theorem mem_colIdeal {j : n} {U : Submodule R R} {A : Matrix n n R} :
    A ∈ colIdeal j U ↔ (∀ p q, q ≠ j → A p q = 0) ∧ ∀ p, A p j ∈ U := by
  rw [colIdeal, mem_matIdeal]
  constructor
  · intro h
    refine ⟨fun p q hq => ?_, fun p => by simpa using h p j⟩
    have := h p q
    rwa [Function.update_of_ne hq, Submodule.mem_bot] at this
  · rintro ⟨h0, hU⟩ p q
    by_cases hq : q = j
    · subst hq; simpa using hU p
    · rw [Function.update_of_ne hq, Submodule.mem_bot]; exact h0 p q hq

/-- A column ideal over a uniform left ideal is uniform. -/
theorem isUniform_colIdeal (j : n) {U : Submodule R R} (hU : IsUniformSubmodule U) :
    IsUniformSubmodule (colIdeal j U) := by
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.ne_bot
  refine isUniformSubmodule_of_forall ?_ fun X hX Y hY hX0 hY0 => ?_
  · rw [Ne, Submodule.eq_bot_iff]
    intro h
    have hmem : Matrix.single j j u ∈ colIdeal j U := by
      rw [mem_colIdeal]
      refine ⟨fun p q hq => ?_, fun p => ?_⟩
      · simp [Ne.symm hq]
      · by_cases hp : p = j
        · subst hp; simpa using huU
        · simp [Ne.symm hp]
    have := congrFun (congrFun (h _ hmem) j) j
    exact hu0 (by simpa using this)
  · rw [mem_colIdeal] at hX hY
    have hXc : ∃ p, X p j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hX0 (by ext p q; by_cases hq : q = j
                    · subst hq; simpa using hc p
                    · simpa using hX.1 p q hq)
    have hYc : ∃ p, Y p j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hY0 (by ext p q; by_cases hq : q = j
                    · subst hq; simpa using hc p
                    · simpa using hY.1 p q hq)
    obtain ⟨p, hp⟩ := hXc
    obtain ⟨p', hp'⟩ := hYc
    have hspan := hU.2 (Submodule.span R {X p j}) (Submodule.span R {Y p' j})
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (hX.2 p))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (hY.2 p'))
      (by simpa using hp) (by simpa using hp')
    obtain ⟨c, ⟨hc1, hc2⟩, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hspan
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hc1
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hc2
    refine ⟨Matrix.single p p r, Matrix.single p p' s, ?_, ?_⟩
    · ext i k
      change (Matrix.single p p r * X) i k = (Matrix.single p p' s * Y) i k
      by_cases hi : i = p
      · subst hi
        rw [Matrix.single_mul_apply_same, Matrix.single_mul_apply_same]
        by_cases hk : k = j
        · subst hk
          rw [← smul_eq_mul, ← smul_eq_mul, hr, hs]
        · rw [hX.1 _ _ hk, hY.1 _ _ hk, mul_zero, mul_zero]
      · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi, Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]
    · intro h
      have := congrFun (congrFun h p) j
      change (Matrix.single p p r * X) p j = 0 at this
      rw [Matrix.single_mul_apply_same, ← smul_eq_mul, hr] at this
      exact hc0 this

/-- A uniform decomposition of `R` gives one of each column ideal. -/
theorem isUniformSum_colIdeal (j : n) : ∀ {k : ℕ} {E : Submodule R R}, IsUniformSum k E →
    IsUniformSum k (colIdeal j E) := by
  intro k
  induction k with
  | zero =>
      intro E hE
      rw [isUniformSum_zero_iff] at hE ⊢
      rw [hE, colIdeal_bot]
  | succ k ih =>
      rintro E ⟨U, A, hU, hA, hUA, rfl⟩
      refine ⟨colIdeal j U, colIdeal j A, isUniform_colIdeal j hU, ih hA, ?_, ?_⟩
      · rw [disjoint_iff, colIdeal_inf, disjoint_iff.mp hUA, colIdeal_bot]
      · rw [colIdeal_sup]

/-- The column ideals over the columns in `s`. -/
theorem isUniformSum_matIdeal_finset {k : ℕ} {E : Submodule R R} (hE : IsUniformSum k E)
    (s : Finset n) :
    IsUniformSum (s.card * k) (matIdeal (fun q => if q ∈ s then E else ⊥)) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.card_empty, zero_mul, Finset.notMem_empty, ite_false]
      rw [isUniformSum_zero_iff, matIdeal_bot]
  | insert j s hj ih =>
      have heq : matIdeal (fun q => if q ∈ insert j s then E else ⊥)
          = matIdeal (fun q => if q ∈ s then E else ⊥) ⊔ colIdeal j E := by
        rw [colIdeal, matIdeal_sup]
        congr 1
        funext q
        by_cases hq : q = j
        · subst hq; simp [hj]
        · simp [Finset.mem_insert, hq]
      rw [heq, Finset.card_insert_of_notMem hj, add_mul, one_mul]
      refine ih.sup (isUniformSum_colIdeal j hE) ?_
      rw [disjoint_iff, colIdeal, matIdeal_inf, ← matIdeal_bot]
      congr 1
      funext q
      by_cases hq : q = j
      · subst hq; simp [hj]
      · simp [Function.update_of_ne hq]

omit [Fintype n] [DecidableEq n] in
/-- If `E` is essential in `R`, then the vectors with all entries in `E` form an essential
submodule of `Rⁿ`: every nonzero row has a nonzero multiple with all entries in `E`. -/
theorem exists_smul_row_mem [Finite n] {E : Submodule R R} (hE : IsEssential E) (a : n → R)
    (ha : a ≠ 0) : ∃ r : R, r • a ≠ 0 ∧ ∀ q, r * a q ∈ E := by
  classical
  have := Fintype.ofFinite n
  let P : Finset n → Submodule R (n → R) := fun s =>
    { carrier := {v | ∀ q ∈ s, v q ∈ E}
      add_mem' := fun hv hw q hq => E.add_mem (hv q hq) (hw q hq)
      zero_mem' := fun q _ => E.zero_mem
      smul_mem' := fun c v hv q hq => E.smul_mem c (hv q hq) }
  have hP : ∀ s, IsEssential (P s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have : P ∅ = ⊤ := by ext v; simp [P]
        rw [this]; exact isEssential_top
    | insert j s hj ih =>
        have : P (insert j s) = P s ⊓ E.comap (LinearMap.proj j) := by
          ext v
          simp only [P, Submodule.mem_inf, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.mem_insert, Submodule.mem_comap,
            LinearMap.coe_proj, Function.eval]
          constructor
          · intro h; exact ⟨fun q hq => h q (Or.inr hq), h j (Or.inl rfl)⟩
          · rintro ⟨h1, h2⟩ q (rfl | hq)
            · exact h2
            · exact h1 q hq
        rw [this]
        exact essential_inf ih (essential_comap _ hE)
  have hspan : Submodule.span R {a} ≠ ⊥ := by simpa using ha
  obtain ⟨v, ⟨hvP, hva⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hP Finset.univ _ hspan)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hva
  exact ⟨r, hv0, fun q => hvP q (Finset.mem_univ q)⟩

theorem isEssential_matIdeal {E : Submodule R R} (hE : IsEssential E) :
    IsEssential (matIdeal (fun _ : n => E)) := by
  refine DartLean.isEssential_of_forall_exists_smul fun A hA0 => ?_
  have : ∃ p, A p ≠ 0 := by
    by_contra h
    push Not at h
    exact hA0 (by ext p q; simp [h p])
  obtain ⟨p, hp⟩ := this
  obtain ⟨r, hr0, hrE⟩ := exists_smul_row_mem hE (A p) hp
  refine ⟨Matrix.single p p r, ?_, fun i q => ?_⟩
  · intro h
    apply hr0
    funext q
    have := congrFun (congrFun h p) q
    change (Matrix.single p p r * A) p q = 0 at this
    rw [Matrix.single_mul_apply_same] at this
    simpa using this
  · change (Matrix.single p p r * A) i q ∈ E
    by_cases hi : i = p
    · subst hi; rw [Matrix.single_mul_apply_same]; exact hrE q
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]; exact E.zero_mem

/-- **`udim Mₙ(R) = n · udim R`**, computed from an essential uniform decomposition of `R`. -/
theorem udim_matrix_of_isUniformSum {k : ℕ} {E : Submodule R R} (hE : IsUniformSum k E)
    (hess : IsEssential E) :
    udim (Matrix n n R) (Matrix n n R) = Fintype.card n * k := by
  have h := isUniformSum_matIdeal_finset (n := n) hE Finset.univ
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at h
  exact udim_eq_of_isUniformSum h (isEssential_matIdeal hess)

/-- `udim Mₙ(R) = n` for a left uniform ring `R`. -/
theorem udim_matrix_of_isUniform (h : IsUniformSubmodule (⊤ : Submodule R R)) :
    udim (Matrix n n R) (Matrix n n R) = Fintype.card n := by
  rw [udim_matrix_of_isUniformSum (isUniformSum_one h) isEssential_top, Nat.cast_one, mul_one]

/-- The right-hand version: `udim Mₙ(R)ᵐᵒᵖ = n · udim Rᵐᵒᵖ`, through `Mₙ(Rᵐᵒᵖ) ≅ Mₙ(R)ᵐᵒᵖ`. -/
theorem udim_op_matrix_of_isUniformSum {k : ℕ} {E : Submodule Rᵐᵒᵖ Rᵐᵒᵖ}
    (hE : IsUniformSum k E) (hess : IsEssential E) :
    udim (Matrix n n R)ᵐᵒᵖ (Matrix n n R)ᵐᵒᵖ = Fintype.card n * k := by
  rw [← udim_ringEquiv (RingEquiv.mopMatrix (m := n) (α := R))]
  exact udim_matrix_of_isUniformSum hE hess

end Matrix

section Transfer

/-- Left uniformity of a ring is invariant under ring isomorphism. -/
theorem isUniform_top_of_ringEquiv {R S : Type u} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsUniformSubmodule (⊤ : Submodule R R)) : IsUniformSubmodule (⊤ : Submodule S S) :=
  (p_105_iff_isUniformSubmodule_top (R := S)).mp
    (P_105.well_defined φ (((p_105_iff_isUniformSubmodule_top (R := R)).mpr h : P_105.left R)))

/-- **A left Noetherian domain is left uniform** (Goldie): if `Ka ∩ Lb = 0` then the `b aⁱ`
are left linearly independent (`linearIndependent_of_ne_common_left_multiple`), contradicting
Noetherianity. -/
theorem isUniform_top_of_isNoetherian_domain (T : Type*) [Ring T] [IsDomain T]
    [IsNoetherianRing T] : IsUniformSubmodule (⊤ : Submodule T T) := by
  refine ⟨top_ne_bot, fun K L _ _ hK hL h => ?_⟩
  obtain ⟨b, hbK, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨a, haL, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  have hz : ∀ p q : T, p * a = q * b → q * b = 0 := fun p q hpq => by
    have hmem : q * b ∈ K ⊓ L := ⟨K.smul_mem q hbK, hpq ▸ L.smul_mem p haL⟩
    rw [h] at hmem
    exact (Submodule.mem_bot _).mp hmem
  have := (linearIndependent_of_ne_common_left_multiple ha0 hb0 hz).finite_of_isNoetherian
  exact not_finite ℕ

/-- A division ring is uniform over itself. -/
theorem isUniform_top_of_divisionRing (K : Type*) [DivisionRing K] :
    IsUniformSubmodule (⊤ : Submodule K K) :=
  isUniformSubmodule_top_of_isSimpleModule

/-- A field is uniform as a right module over itself (`Kᵐᵒᵖ` acting by right multiplication). -/
theorem isUniform_top_op_self (K : Type*) [Field K] :
    IsUniformSubmodule (⊤ : Submodule Kᵐᵒᵖ K) := by
  refine isUniformSubmodule_of_forall top_ne_bot fun x _ y _ hx hy =>
    ⟨MulOpposite.op y, MulOpposite.op x, ?_, ?_⟩
  · rw [op_smul_eq_mul, op_smul_eq_mul, mul_comm]
  · rw [op_smul_eq_mul]; exact mul_ne_zero hx hy

/-- `R` uniform ⟹ `R[X]` uniform (Shock). -/
theorem isUniform_top_polynomial {R : Type*} [Ring R]
    (h : IsUniformSubmodule (⊤ : Submodule R R)) :
    IsUniformSubmodule (⊤ : Submodule (Polynomial R) (Polynomial R)) := by
  have := Shock.isUniformSubmodule_polyIdeal h
  rwa [Shock.polyIdeal_top] at this

/-- `R` uniform ⟹ `R[X]ᵐᵒᵖ` uniform, from `Rᵐᵒᵖ` uniform (`R[X]ᵐᵒᵖ ≅ Rᵐᵒᵖ[X]`). -/
theorem isUniform_top_op_polynomial {R : Type u} [Ring R]
    (h : IsUniformSubmodule (⊤ : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) :
    IsUniformSubmodule (⊤ : Submodule (Polynomial R)ᵐᵒᵖ (Polynomial R)ᵐᵒᵖ) :=
  isUniform_top_of_ringEquiv (Polynomial.opRingEquiv R).symm (isUniform_top_polynomial h)

end Transfer

section MatrixMore

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The right uniform dimension of `Mₙ(R)` for a right uniform ring `R` (`Rᵐᵒᵖ` uniform):
`udim Mₙ(R)ᵐᵒᵖ = n`. -/
theorem udim_op_matrix_of_isUniform {R : Type*} [Ring R]
    (h : IsUniformSubmodule (⊤ : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)) :
    udim (Matrix n n R)ᵐᵒᵖ (Matrix n n R)ᵐᵒᵖ = Fintype.card n := by
  rw [udim_op_matrix_of_isUniformSum (isUniformSum_one h) isEssential_top, Nat.cast_one, mul_one]

/-- For a commutative ring, `Mₙ(R)ᵐᵒᵖ ≅ Mₙ(R)` (transpose), so both uniform dimensions agree. -/
theorem udim_op_matrix_eq_of_comm {R : Type*} [CommRing R] :
    udim (Matrix n n R)ᵐᵒᵖ (Matrix n n R)ᵐᵒᵖ = udim (Matrix n n R) (Matrix n n R) := by
  rw [udim_ringEquiv ((Matrix.transposeRingEquiv n R).symm)]

/-- `udim Mₙ(R) = n` on both sides for a commutative domain `R`. -/
theorem udim_matrix_of_isDomain {R : Type*} [CommRing R] [IsDomain R] :
    udim (Matrix n n R) (Matrix n n R) = Fintype.card n :=
  udim_matrix_of_isUniform (ProdUniform.isUniform_top_of_isDomain R)

theorem udim_op_matrix_of_isDomain {R : Type*} [CommRing R] [IsDomain R] :
    udim (Matrix n n R)ᵐᵒᵖ (Matrix n n R)ᵐᵒᵖ = Fintype.card n := by
  rw [udim_op_matrix_eq_of_comm, udim_matrix_of_isDomain]

/-- `udim Mₙ(S)[X] = n` for a left uniform ring `S` (Shock + the matrix count). -/
theorem udim_polynomial_matrix_of_isUniform {S : Type*} [Ring S]
    (h : IsUniformSubmodule (⊤ : Submodule S S)) :
    udim (Polynomial (Matrix n n S)) (Polynomial (Matrix n n S)) = Fintype.card n := by
  have hE := isUniformSum_matIdeal_finset (n := n) (isUniformSum_one h) Finset.univ
  simp only [Finset.mem_univ, ite_true, Finset.card_univ, mul_one] at hE
  exact udim_eq_of_isUniformSum (Shock.isUniformSum_polyIdeal hE)
    (Shock.isEssential_polyIdeal (isEssential_matIdeal isEssential_top))

end MatrixMore

section Common

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Two nonzero elements of a uniform submodule have a common nonzero multiple-combination. -/
theorem exists_common_of_isUniform {U : Submodule R M} (hU : IsUniformSubmodule U)
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ r s : R, r • x = s • y ∧ r • x ≠ 0 := by
  have h := hU.2 (Submodule.span R {x}) (Submodule.span R {y})
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hy) (by simpa using hx0) (by simpa using hy0)
  obtain ⟨c, ⟨hc1, hc2⟩, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hc1
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hc2
  exact ⟨r, s, hs.symm, hc0⟩

/-- A submodule with a nonzero element `t` that every nonzero element generates is uniform (its
socle is the simple submodule `R t`, and it is essential). -/
theorem isUniform_of_forall_eq_target {U : Submodule R M} {t : M} (ht : t ∈ U) (ht0 : t ≠ 0)
    (h : ∀ x ∈ U, x ≠ 0 → ∃ r : R, r • x = t) : IsUniformSubmodule U := by
  refine isUniformSubmodule_of_forall ((Submodule.ne_bot_iff _).mpr ⟨t, ht, ht0⟩)
    fun x hx y hy hx0 hy0 => ?_
  obtain ⟨r, hr⟩ := h x hx hx0
  obtain ⟨s, hs⟩ := h y hy hy0
  exact ⟨r, s, hr.trans hs.symm, hr ▸ ht0⟩

/-- An extension `V ⊇ U` of a uniform submodule in which every nonzero element has a nonzero
multiple in `U` is uniform. -/
theorem isUniform_of_le_of_forall {U V : Submodule R M} (hU : IsUniformSubmodule U) (hUV : U ≤ V)
    (h : ∀ x ∈ V, x ≠ 0 → ∃ r : R, r • x ≠ 0 ∧ r • x ∈ U) : IsUniformSubmodule V := by
  have hess : ∀ K : Submodule R M, K ≤ V → K ≠ ⊥ → K ⊓ U ≠ ⊥ := by
    intro K hK hK0 hbot
    obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    obtain ⟨r, hr0, hrU⟩ := h x (hK hxK) hx0
    have : r • x ∈ K ⊓ U := ⟨K.smul_mem r hxK, hrU⟩
    rw [hbot, Submodule.mem_bot] at this
    exact hr0 this
  refine ⟨ne_bot_of_le_ne_bot hU.ne_bot hUV, fun K L hK hL hK0 hL0 => ?_⟩
  have := hU.2 (K ⊓ U) (L ⊓ U) inf_le_right inf_le_right (hess K hK hK0) (hess L hL hL0)
  exact fun hbot => this (eq_bot_iff.mpr fun z hz => by
    rw [← hbot]; exact ⟨hz.1.1, hz.2.1⟩)

end Common

namespace Tri

open Triangular MulOpposite

variable {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-! ### Left ideals of `[[A, N], [0, B]]` cut out entrywise -/

/-- `{[[a, n], [0, b]] | a ∈ I, b ∈ J, n ∈ S}`, a left ideal when `N J ⊆ S`. -/
def lTri (I : Submodule A A) (J : Submodule B B) (S : Submodule A N)
    (h : ∀ b ∈ J, ∀ n : N, (op b : Bᵐᵒᵖ) • n ∈ S) : Ideal (Triangular A B N) where
  carrier := {x | entA x ∈ I ∧ entB x ∈ J ∧ entN x ∈ S}
  zero_mem' := by simp
  add_mem' hx hy := by
    simp only [Set.mem_ofPred_eq, entA_add, entB_add, entN_add] at *
    exact ⟨I.add_mem hx.1 hy.1, J.add_mem hx.2.1 hy.2.1, S.add_mem hx.2.2 hy.2.2⟩
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, entA_mul, entB_mul, entN_mul] at *
    exact ⟨I.smul_mem _ hx.1, J.smul_mem _ hx.2.1, S.add_mem (S.smul_mem _ hx.2.2) (h _ hx.2.1 _)⟩

theorem mem_lTri {I : Submodule A A} {J : Submodule B B} {S : Submodule A N} {h}
    {x : Triangular A B N} : x ∈ lTri I J S h ↔ entA x ∈ I ∧ entB x ∈ J ∧ entN x ∈ S := Iff.rfl

omit [SMulCommClass A Bᵐᵒᵖ N] in
theorem bot_cond_left (S : Submodule A N) :
    ∀ b ∈ (⊥ : Submodule B B), ∀ n : N, (op b : Bᵐᵒᵖ) • n ∈ S := by
  intro b hb n
  rw [Submodule.mem_bot] at hb
  rw [hb, op_zero, zero_smul]; exact S.zero_mem

omit [SMulCommClass A Bᵐᵒᵖ N] in
theorem top_cond_left : ∀ b ∈ (⊤ : Submodule B B), ∀ n : N,
    (op b : Bᵐᵒᵖ) • n ∈ (⊤ : Submodule A N) := fun _ _ _ => trivial

/-- `[[I, 0], [0, 0]]` is uniform when `I` is. -/
theorem isUniform_lA {I : Submodule A A} (hI : IsUniformSubmodule I) :
    IsUniformSubmodule (lTri I ⊥ ⊥ (bot_cond_left ⊥) : Ideal (Triangular A B N)) := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI.ne_bot
  refine isUniformSubmodule_of_forall ?_ fun x hx y hy hx0 hy0 => ?_
  · refine (Submodule.ne_bot_iff _).mpr ⟨mk a 0 0, ⟨by simpa using ha, by simp, by simp⟩, ?_⟩
    rw [Ne, mk_eq_zero_iff]; exact fun h => ha0 h.1
  · obtain ⟨hxa, hxb, hxn⟩ := hx
    obtain ⟨hya, hyb, hyn⟩ := hy
    rw [Submodule.mem_bot] at hxb hxn hyb hyn
    have hxa0 : entA x ≠ 0 := fun h => hx0 (eq_zero_iff.mpr ⟨h, hxb, hxn⟩)
    have hya0 : entA y ≠ 0 := fun h => hy0 (eq_zero_iff.mpr ⟨h, hyb, hyn⟩)
    obtain ⟨r, s, hrs, hne⟩ := exists_common_of_isUniform hI hxa hya hxa0 hya0
    refine ⟨mk r 0 0, mk s 0 0, ext' ?_ ?_ ?_, ?_⟩
    · simpa [smul_eq_mul] using hrs
    · simp [smul_eq_mul, hxb, hyb]
    · simp [smul_eq_mul, hxb, hyb, hxn, hyn]
    · intro h
      have := congrArg entA h
      simp only [smul_eq_mul, entA_mul, entA_mk, entA_zero] at this
      exact hne this

/-- `[[0, S], [0, 0]]` is uniform when `S` is. -/
theorem isUniform_lN {S : Submodule A N} (hS : IsUniformSubmodule S) :
    IsUniformSubmodule (lTri ⊥ ⊥ S (bot_cond_left S) : Ideal (Triangular A B N)) := by
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.ne_bot
  refine isUniformSubmodule_of_forall ?_ fun x hx y hy hx0 hy0 => ?_
  · refine (Submodule.ne_bot_iff _).mpr ⟨mk 0 0 m, ⟨by simp, by simp, by simpa using hm⟩, ?_⟩
    rw [Ne, mk_eq_zero_iff]; exact fun h => hm0 h.2.2
  · obtain ⟨hxa, hxb, hxn⟩ := hx
    obtain ⟨hya, hyb, hyn⟩ := hy
    rw [Submodule.mem_bot] at hxa hxb hya hyb
    have hxn0 : entN x ≠ 0 := fun h => hx0 (eq_zero_iff.mpr ⟨hxa, hxb, h⟩)
    have hyn0 : entN y ≠ 0 := fun h => hy0 (eq_zero_iff.mpr ⟨hya, hyb, h⟩)
    obtain ⟨r, s, hrs, hne⟩ := exists_common_of_isUniform hS hxn hyn hxn0 hyn0
    refine ⟨mk r 0 0, mk s 0 0, ext' ?_ ?_ ?_, ?_⟩
    · simp [smul_eq_mul, hxa, hya]
    · simp [smul_eq_mul, hxb, hyb]
    · simpa [smul_eq_mul, hxb, hyb] using hrs
    · intro h
      have := congrArg entN h
      exact hne (by simpa [smul_eq_mul, hxb] using this)

/-- `[[0, 0], [0, J]]` (a left ideal when `N J = 0`) is uniform when `J` is. -/
theorem isUniform_lB {J : Submodule B B} (hJN : ∀ b ∈ J, ∀ n : N, (op b : Bᵐᵒᵖ) • n ∈ (⊥ : Submodule A N))
    (hJ : IsUniformSubmodule J) :
    IsUniformSubmodule (lTri ⊥ J ⊥ hJN : Ideal (Triangular A B N)) := by
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ.ne_bot
  refine isUniformSubmodule_of_forall ?_ fun x hx y hy hx0 hy0 => ?_
  · refine (Submodule.ne_bot_iff _).mpr ⟨mk 0 b 0, ⟨by simp, by simpa using hb, by simp⟩, ?_⟩
    rw [Ne, mk_eq_zero_iff]; exact fun h => hb0 h.2.1
  · obtain ⟨hxa, hxb, hxn⟩ := hx
    obtain ⟨hya, hyb, hyn⟩ := hy
    rw [Submodule.mem_bot] at hxa hxn hya hyn
    have hxb0 : entB x ≠ 0 := fun h => hx0 (eq_zero_iff.mpr ⟨hxa, h, hxn⟩)
    have hyb0 : entB y ≠ 0 := fun h => hy0 (eq_zero_iff.mpr ⟨hya, h, hyn⟩)
    obtain ⟨r, s, hrs, hne⟩ := exists_common_of_isUniform hJ hxb hyb hxb0 hyb0
    refine ⟨mk 0 r 0, mk 0 s 0, ext' ?_ ?_ ?_, ?_⟩
    · simp [smul_eq_mul, hxa, hya]
    · simpa [smul_eq_mul] using hrs
    · simp [smul_eq_mul, hxn, hyn]
    · intro h
      have := congrArg entB h
      simp only [smul_eq_mul, entB_mul, entB_mk, entB_zero] at this
      exact hne this

/-- **The second column is uniform** when `N` is a uniform `A`-module and no nonzero `b ∈ B`
kills all of `N` from the right. -/
theorem isUniform_colTwo' (hN : IsUniformSubmodule (⊤ : Submodule A N))
    (hBN : ∀ b : B, b ≠ 0 → ∃ n : N, (op b : Bᵐᵒᵖ) • n ≠ 0) :
    IsUniformSubmodule (colTwo : Ideal (Triangular A B N)) := by
  have hlN := isUniform_lN (B := B) hN
  refine isUniform_of_le_of_forall hlN (fun x hx => ?_) fun x hx hx0 => ?_
  · exact (Submodule.mem_bot _).mp hx.1
  · have hxa : entA x = 0 := hx
    by_cases hb : entB x = 0
    · exact ⟨1, by rwa [one_smul], by rw [one_smul]; exact ⟨by simp [hxa], by simp [hb], trivial⟩⟩
    · obtain ⟨n, hn⟩ := hBN _ hb
      refine ⟨mk 0 0 n, ?_, ?_⟩
      · intro h
        have := congrArg entN h
        exact hn (by simpa [smul_eq_mul] using this)
      · refine ⟨by simp [smul_eq_mul], by simp [smul_eq_mul], trivial⟩

/-! ### Right ideals of `[[A, N], [0, B]]` (left ideals of the opposite ring) -/

/-- `{[[a, n], [0, b]] | a ∈ I, b ∈ J, n ∈ S}` as a right ideal, when `I N ⊆ S`. -/
def rTri (I : Submodule Aᵐᵒᵖ Aᵐᵒᵖ) (J : Submodule Bᵐᵒᵖ Bᵐᵒᵖ) (S : Submodule Bᵐᵒᵖ N)
    (h : ∀ a : A, op a ∈ I → ∀ n : N, a • n ∈ S) : Ideal (Triangular A B N)ᵐᵒᵖ where
  carrier := {z | op (entA z.unop) ∈ I ∧ op (entB z.unop) ∈ J ∧ entN z.unop ∈ S}
  zero_mem' := by simp
  add_mem' hx hy := by
    simp only [Set.mem_ofPred_eq, unop_add, entA_add, entB_add, entN_add, op_add] at *
    exact ⟨I.add_mem hx.1 hy.1, J.add_mem hx.2.1 hy.2.1, S.add_mem hx.2.2 hy.2.2⟩
  smul_mem' c z hz := by
    simp only [Set.mem_ofPred_eq, unop_smul_op, entA_mul, entB_mul, entN_mul, op_mul] at *
    refine ⟨?_, ?_, S.add_mem (h _ hz.1 _) (S.smul_mem _ hz.2.2)⟩
    · rw [← smul_eq_mul]; exact I.smul_mem _ hz.1
    · rw [← smul_eq_mul]; exact J.smul_mem _ hz.2.1

theorem mem_rTri {I : Submodule Aᵐᵒᵖ Aᵐᵒᵖ} {J : Submodule Bᵐᵒᵖ Bᵐᵒᵖ} {S : Submodule Bᵐᵒᵖ N} {h}
    {z : (Triangular A B N)ᵐᵒᵖ} :
    z ∈ rTri I J S h ↔ op (entA z.unop) ∈ I ∧ op (entB z.unop) ∈ J ∧ entN z.unop ∈ S := Iff.rfl

omit [SMulCommClass A Bᵐᵒᵖ N] in
theorem bot_cond_right (S : Submodule Bᵐᵒᵖ N) : ∀ a : A, op a ∈ (⊥ : Submodule Aᵐᵒᵖ Aᵐᵒᵖ) →
    ∀ n : N, a • n ∈ S := by
  intro a ha n
  rw [Submodule.mem_bot, op_eq_zero_iff] at ha
  rw [ha, zero_smul]; exact S.zero_mem

/-- `[[0, S], [0, 0]]` (right ideal) is uniform when `S` is a uniform right `B`-submodule. -/
theorem isUniform_rN {S : Submodule Bᵐᵒᵖ N} (hS : IsUniformSubmodule S) :
    IsUniformSubmodule (rTri ⊥ ⊥ S (bot_cond_right S) : Ideal (Triangular A B N)ᵐᵒᵖ) := by
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.ne_bot
  refine isUniformSubmodule_of_forall ?_ fun x hx y hy hx0 hy0 => ?_
  · refine (Submodule.ne_bot_iff _).mpr ⟨op (mk 0 0 m), ⟨by simp, by simp, by simpa using hm⟩, ?_⟩
    rw [Ne, op_eq_zero_iff, mk_eq_zero_iff]; exact fun h => hm0 h.2.2
  · obtain ⟨hxa, hxb, hxn⟩ := hx
    obtain ⟨hya, hyb, hyn⟩ := hy
    rw [Submodule.mem_bot, op_eq_zero_iff] at hxa hxb hya hyb
    have hxn0 : entN x.unop ≠ 0 := fun h => hx0 (unop_injective (by
      rw [unop_zero]; exact eq_zero_iff.mpr ⟨hxa, hxb, h⟩))
    have hyn0 : entN y.unop ≠ 0 := fun h => hy0 (unop_injective (by
      rw [unop_zero]; exact eq_zero_iff.mpr ⟨hya, hyb, h⟩))
    obtain ⟨r, s, hrs, hne⟩ := exists_common_of_isUniform hS hxn hyn hxn0 hyn0
    refine ⟨op (mk 0 r.unop 0), op (mk 0 s.unop 0), unop_injective (ext' ?_ ?_ ?_), ?_⟩
    · simp [hxa, hya]
    · simp [hxb, hyb]
    · simpa [hxa, hya] using hrs
    · intro h
      have := congrArg (fun z => entN (unop z)) h
      exact hne (by simpa [hxa] using this)

/-- `[[0, 0], [0, J]]` (right ideal) is uniform when `J` is a uniform right ideal of `B`. -/
theorem isUniform_rB {J : Submodule Bᵐᵒᵖ Bᵐᵒᵖ} (hJ : IsUniformSubmodule J) :
    IsUniformSubmodule (rTri ⊥ J ⊥ (bot_cond_right ⊥) : Ideal (Triangular A B N)ᵐᵒᵖ) := by
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ.ne_bot
  refine isUniformSubmodule_of_forall ?_ fun x hx y hy hx0 hy0 => ?_
  · refine (Submodule.ne_bot_iff _).mpr ⟨op (mk 0 b.unop 0), ⟨by simp, by simpa using hb, by simp⟩, ?_⟩
    rw [Ne, op_eq_zero_iff, mk_eq_zero_iff]; exact fun h => hb0 (unop_injective h.2.1)
  · obtain ⟨hxa, hxb, hxn⟩ := hx
    obtain ⟨hya, hyb, hyn⟩ := hy
    rw [Submodule.mem_bot, op_eq_zero_iff] at hxa hya
    rw [Submodule.mem_bot] at hxn hyn
    have hxb0 : op (entB x.unop) ≠ 0 := fun h => hx0 (unop_injective (by
      rw [unop_zero]; exact eq_zero_iff.mpr ⟨hxa, op_eq_zero_iff _ |>.mp h, hxn⟩))
    have hyb0 : op (entB y.unop) ≠ 0 := fun h => hy0 (unop_injective (by
      rw [unop_zero]; exact eq_zero_iff.mpr ⟨hya, op_eq_zero_iff _ |>.mp h, hyn⟩))
    obtain ⟨r, s, hrs, hne⟩ := exists_common_of_isUniform hJ hxb hyb hxb0 hyb0
    refine ⟨op (mk 0 r.unop 0), op (mk 0 s.unop 0), unop_injective (ext' ?_ ?_ ?_), ?_⟩
    · simp [hxa, hya]
    · have := congrArg unop hrs
      simpa using this
    · simp [hxn, hyn]
    · intro h
      have := congrArg (fun z => op (entB (unop z))) h
      simp only [unop_smul_op, unop_op, entB_mul, entB_mk, op_mul, op_unop, unop_zero, entB_zero,
        op_zero] at this
      exact hne (by simpa [smul_eq_mul] using this)

/-- `[[I, 0], [0, 0]]` (right ideal, when `I N = 0`) is uniform when `I` is a uniform right ideal
of `A`. -/
theorem isUniform_rA {I : Submodule Aᵐᵒᵖ Aᵐᵒᵖ}
    (hIN : ∀ a : A, op a ∈ I → ∀ n : N, a • n ∈ (⊥ : Submodule Bᵐᵒᵖ N))
    (hI : IsUniformSubmodule I) :
    IsUniformSubmodule (rTri I ⊥ ⊥ hIN : Ideal (Triangular A B N)ᵐᵒᵖ) := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI.ne_bot
  refine isUniformSubmodule_of_forall ?_ fun x hx y hy hx0 hy0 => ?_
  · refine (Submodule.ne_bot_iff _).mpr ⟨op (mk a.unop 0 0), ⟨by simpa using ha, by simp, by simp⟩, ?_⟩
    rw [Ne, op_eq_zero_iff, mk_eq_zero_iff]; exact fun h => ha0 (unop_injective h.1)
  · obtain ⟨hxa, hxb, hxn⟩ := hx
    obtain ⟨hya, hyb, hyn⟩ := hy
    rw [Submodule.mem_bot, op_eq_zero_iff] at hxb hyb
    rw [Submodule.mem_bot] at hxn hyn
    have hxa0 : op (entA x.unop) ≠ 0 := fun h => hx0 (unop_injective (by
      rw [unop_zero]; exact eq_zero_iff.mpr ⟨op_eq_zero_iff _ |>.mp h, hxb, hxn⟩))
    have hya0 : op (entA y.unop) ≠ 0 := fun h => hy0 (unop_injective (by
      rw [unop_zero]; exact eq_zero_iff.mpr ⟨op_eq_zero_iff _ |>.mp h, hyb, hyn⟩))
    obtain ⟨r, s, hrs, hne⟩ := exists_common_of_isUniform hI hxa hya hxa0 hya0
    refine ⟨op (mk r.unop 0 0), op (mk s.unop 0 0), unop_injective (ext' ?_ ?_ ?_), ?_⟩
    · have := congrArg unop hrs
      simpa using this
    · simp [hxb, hyb]
    · simp [hxn, hyn]
    · intro h
      have := congrArg (fun z => op (entA (unop z))) h
      simp only [unop_smul_op, unop_op, entA_mul, entA_mk, op_mul, op_unop, unop_zero, entA_zero,
        op_zero] at this
      exact hne (by simpa [smul_eq_mul] using this)

/-- **The first row is uniform** when `N` is a uniform right `B`-module and no nonzero `a ∈ A`
kills all of `N` from the left. -/
theorem isUniform_rowOne' (hN : IsUniformSubmodule (⊤ : Submodule Bᵐᵒᵖ N))
    (hAN : ∀ a : A, a ≠ 0 → ∃ n : N, a • n ≠ 0) :
    IsUniformSubmodule (rowOne : Ideal (Triangular A B N)ᵐᵒᵖ) := by
  have hrN := isUniform_rN (A := A) hN
  refine isUniform_of_le_of_forall hrN (fun x hx => ?_) fun x hx hx0 => ?_
  · have := hx.2.1
    rw [Submodule.mem_bot, op_eq_zero_iff] at this
    exact this
  · have hxb : entB x.unop = 0 := hx
    by_cases ha : entA x.unop = 0
    · exact ⟨1, by rwa [one_smul], by rw [one_smul]; exact ⟨by simp [ha], by simp [hxb], trivial⟩⟩
    · obtain ⟨n, hn⟩ := hAN _ ha
      refine ⟨op (mk 0 0 n), ?_, ?_⟩
      · intro h
        have := congrArg (fun z => entN (unop z)) h
        exact hn (by simpa using this)
      · exact ⟨by simp, by simp, trivial⟩

/-- **Right uniform dimension `2`** for `[[A, N], [0, B]]` with `B` right uniform, `N` a uniform
right `B`-module, and `A` acting faithfully elementwise on `N`. -/
theorem udim_op_eq_two (hB : IsUniformSubmodule (⊤ : Submodule Bᵐᵒᵖ Bᵐᵒᵖ))
    (hN : IsUniformSubmodule (⊤ : Submodule Bᵐᵒᵖ N))
    (hAN : ∀ a : A, a ≠ 0 → ∃ n : N, a • n ≠ 0) :
    udim (Triangular A B N)ᵐᵒᵖ (Triangular A B N)ᵐᵒᵖ = 2 := by
  have hrow2 : (rowTwo : Ideal (Triangular A B N)ᵐᵒᵖ) = rTri ⊥ ⊤ ⊥ (bot_cond_right ⊥) := by
    ext z
    simp only [mem_rowTwo, mem_rTri, Submodule.mem_bot, op_eq_zero_iff, Submodule.mem_top,
      true_and]
  have hU2 : IsUniformSubmodule (rowTwo : Ideal (Triangular A B N)ᵐᵒᵖ) := by
    rw [hrow2]; exact isUniform_rB hB
  refine udim_eq_of_isUniformSum (isUniformSum_two (isUniform_rowOne' hN hAN) hU2
    (disjoint_iff.mpr rowOne_inf_rowTwo)) ?_
  rw [rowOne_sup_rowTwo]; exact isEssential_top

/-- **Left uniform dimension `2`** for `[[A, N], [0, B]]` with `A` left uniform, `N` a uniform
left `A`-module, and `B` acting faithfully elementwise on `N`. -/
theorem udim_eq_two (hA : IsUniformSubmodule (⊤ : Submodule A A))
    (hN : IsUniformSubmodule (⊤ : Submodule A N))
    (hBN : ∀ b : B, b ≠ 0 → ∃ n : N, (op b : Bᵐᵒᵖ) • n ≠ 0) :
    udim (Triangular A B N) (Triangular A B N) = 2 := by
  have hcol1 : (colOne : Ideal (Triangular A B N)) = lTri ⊤ ⊥ ⊥ (bot_cond_left ⊥) := by
    ext z
    simp only [mem_colOne, mem_lTri, Submodule.mem_bot, Submodule.mem_top, true_and]
  have hU1 : IsUniformSubmodule (colOne : Ideal (Triangular A B N)) := by
    rw [hcol1]; exact isUniform_lA hA
  refine udim_eq_of_isUniformSum (isUniformSum_two hU1 (isUniform_colTwo' hN hBN)
    (disjoint_iff.mpr colOne_inf_colTwo)) ?_
  rw [colOne_sup_colTwo]; exact isEssential_top

/-- **Left uniform dimension `3`** for `[[A, N], [0, B]]` when `N` is killed by an essential
uniform left ideal `J` of `B`: `_TT = colOne ⊕ [[0, N], [0, 0]] ⊕ [[0, 0], [0, J]]` up to
essentiality. -/
theorem udim_eq_three_of_kill (hA : IsUniformSubmodule (⊤ : Submodule A A))
    (hN : IsUniformSubmodule (⊤ : Submodule A N)) {J : Submodule B B}
    (hJN : ∀ b ∈ J, ∀ n : N, (op b : Bᵐᵒᵖ) • n ∈ (⊥ : Submodule A N))
    (hJ : IsUniformSubmodule J) (hJess : ∀ b : B, b ≠ 0 → ∃ c : B, c * b ∈ J ∧ c * b ≠ 0) :
    udim (Triangular A B N) (Triangular A B N) = 3 := by
  have hU1 := isUniform_lA (B := B) (N := N) hA
  have hU2 := isUniform_lN (B := B) hN
  have hU3 := isUniform_lB hJN hJ
  have h23 : Disjoint (lTri ⊥ ⊥ ⊤ (bot_cond_left ⊤) : Ideal (Triangular A B N)) (lTri ⊥ J ⊥ hJN) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨ha, hb, -⟩ ⟨-, -, hn⟩
    rw [Submodule.mem_bot] at ha hb hn
    exact eq_zero_iff.mpr ⟨ha, hb, hn⟩
  have hle : (lTri ⊥ ⊥ ⊤ (bot_cond_left ⊤) : Ideal (Triangular A B N)) ⊔ lTri ⊥ J ⊥ hJN ≤
      colTwo := sup_le (fun x hx => (Submodule.mem_bot _).mp hx.1)
        (fun x hx => (Submodule.mem_bot _).mp hx.1)
  have h1 : Disjoint (lTri ⊤ ⊥ ⊥ (bot_cond_left ⊥) : Ideal (Triangular A B N))
      (lTri ⊥ ⊥ ⊤ (bot_cond_left ⊤) ⊔ lTri ⊥ J ⊥ hJN) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨-, hb, hn⟩ hx
    have ha : entA x = 0 := hle hx
    rw [Submodule.mem_bot] at hb hn
    exact eq_zero_iff.mpr ⟨ha, hb, hn⟩
  refine udim_eq_of_isUniformSum (isUniformSum_three hU1 hU2 hU3 h23 h1)
    (DartLean.isEssential_of_forall_exists_smul fun x hx0 => ?_)
  by_cases ha : entA x = 0
  · by_cases hb : entB x = 0
    · refine ⟨1, by rwa [one_smul], ?_⟩
      rw [one_smul]
      exact Submodule.mem_sup_right (Submodule.mem_sup_left ⟨by simp [ha], by simp [hb], trivial⟩)
    · obtain ⟨c, hcJ, hc0⟩ := hJess _ hb
      refine ⟨mk 0 c 0, ?_, Submodule.mem_sup_right (Submodule.mem_sup_right ?_)⟩
      · intro h
        exact hc0 (by simpa [smul_eq_mul] using congrArg entB h)
      · exact ⟨by simp [smul_eq_mul, ha], by simpa [smul_eq_mul] using hcJ, by simp [smul_eq_mul]⟩
  · refine ⟨mk 1 0 0, ?_, ?_⟩
    · intro h
      exact ha (by simpa [smul_eq_mul] using congrArg entA h)
    · have hdec : mk (1 : A) (0 : B) (0 : N) • x =
          mk (entA x) 0 0 + mk 0 0 (entN x) := by
        refine ext' ?_ ?_ ?_ <;> simp [smul_eq_mul]
      rw [hdec]
      exact Submodule.add_mem_sup ⟨by simp, by simp, by simp⟩
        (Submodule.mem_sup_left ⟨by simp, by simp, trivial⟩)

/-- **Right uniform dimension `3`** for `[[A, N], [0, B]]` when `N` is killed by an essential
uniform right ideal `I` of `A`: `T_T = [[I, 0], [0, 0]] ⊕ [[0, N], [0, 0]] ⊕ rowTwo` up to
essentiality. -/
theorem udim_op_eq_three_of_kill (hB : IsUniformSubmodule (⊤ : Submodule Bᵐᵒᵖ Bᵐᵒᵖ))
    (hN : IsUniformSubmodule (⊤ : Submodule Bᵐᵒᵖ N)) {I : Submodule Aᵐᵒᵖ Aᵐᵒᵖ}
    (hIN : ∀ a : A, op a ∈ I → ∀ n : N, a • n ∈ (⊥ : Submodule Bᵐᵒᵖ N))
    (hI : IsUniformSubmodule I) (hIess : ∀ a : A, a ≠ 0 → ∃ c : A, op (a * c) ∈ I ∧ a * c ≠ 0) :
    udim (Triangular A B N)ᵐᵒᵖ (Triangular A B N)ᵐᵒᵖ = 3 := by
  have hU1 := isUniform_rA (B := B) hIN hI
  have hU2 := isUniform_rN (A := A) hN
  have hU3 := isUniform_rB (A := A) (N := N) hB
  have h23 : Disjoint (rTri ⊥ ⊥ ⊤ (bot_cond_right ⊤) : Ideal (Triangular A B N)ᵐᵒᵖ)
      (rTri ⊥ ⊤ ⊥ (bot_cond_right ⊥)) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨ha, hb, -⟩ ⟨-, -, hn⟩
    rw [Submodule.mem_bot, op_eq_zero_iff] at ha hb
    rw [Submodule.mem_bot] at hn
    exact unop_injective (by rw [unop_zero]; exact eq_zero_iff.mpr ⟨ha, hb, hn⟩)
  have hle : ∀ x ∈ (rTri ⊥ ⊥ ⊤ (bot_cond_right ⊤) : Ideal (Triangular A B N)ᵐᵒᵖ) ⊔
      rTri ⊥ ⊤ ⊥ (bot_cond_right ⊥), entA x.unop = 0 := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    have h1 := hy.1
    have h2 := hz.1
    rw [Submodule.mem_bot, op_eq_zero_iff] at h1 h2
    simp [h1, h2]
  have h1 : Disjoint (rTri I ⊥ ⊥ hIN : Ideal (Triangular A B N)ᵐᵒᵖ)
      (rTri ⊥ ⊥ ⊤ (bot_cond_right ⊤) ⊔ rTri ⊥ ⊤ ⊥ (bot_cond_right ⊥)) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨-, hb, hn⟩ hx
    have ha := hle x hx
    rw [Submodule.mem_bot, op_eq_zero_iff] at hb
    rw [Submodule.mem_bot] at hn
    exact unop_injective (by rw [unop_zero]; exact eq_zero_iff.mpr ⟨ha, hb, hn⟩)
  refine udim_eq_of_isUniformSum (isUniformSum_three hU1 hU2 hU3 h23 h1)
    (DartLean.isEssential_of_forall_exists_smul fun x hx0 => ?_)
  by_cases ha : entA x.unop = 0
  · refine ⟨1, by rwa [one_smul], ?_⟩
    rw [one_smul]
    have hdec : x = op (mk 0 0 (entN x.unop)) + op (mk 0 (entB x.unop) 0) := by
      apply unop_injective
      refine ext' ?_ ?_ ?_ <;> simp [ha]
    rw [hdec]
    exact Submodule.mem_sup_right (Submodule.add_mem_sup ⟨by simp, by simp, trivial⟩
      ⟨by simp, trivial, by simp⟩)
  · obtain ⟨c, hcI, hc0⟩ := hIess _ ha
    refine ⟨op (mk c 0 0), ?_, Submodule.mem_sup_left ⟨by simpa using hcI, by simp, by simp⟩⟩
    intro h
    exact hc0 (by simpa using congrArg (fun z => entA (unop z)) h)

theorem lN_sup (U V : Submodule A N) :
    (lTri ⊥ ⊥ U (bot_cond_left U) : Ideal (Triangular A B N)) ⊔ lTri ⊥ ⊥ V (bot_cond_left V) =
      lTri ⊥ ⊥ (U ⊔ V) (bot_cond_left (U ⊔ V)) := by
  refine le_antisymm (sup_le (fun x hx => ⟨hx.1, hx.2.1, Submodule.mem_sup_left hx.2.2⟩)
    (fun x hx => ⟨hx.1, hx.2.1, Submodule.mem_sup_right hx.2.2⟩)) fun x hx => ?_
  obtain ⟨ha, hb, hn⟩ := hx
  rw [Submodule.mem_bot] at ha hb
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hn
  have hx : x = mk 0 0 u + mk 0 0 v := by
    refine ext' ?_ ?_ ?_ <;> simp [ha, hb, huv]
  rw [hx]
  exact Submodule.add_mem_sup ⟨by simp, by simp, by simpa using hu⟩ ⟨by simp, by simp, by simpa using hv⟩

theorem lN_disjoint {U V : Submodule A N} (h : Disjoint U V) :
    Disjoint (lTri ⊥ ⊥ U (bot_cond_left U) : Ideal (Triangular A B N)) (lTri ⊥ ⊥ V (bot_cond_left V)) := by
  rw [Submodule.disjoint_def] at h ⊢
  rintro x ⟨ha, hb, hu⟩ ⟨-, -, hv⟩
  rw [Submodule.mem_bot] at ha hb
  exact eq_zero_iff.mpr ⟨ha, hb, h _ hu hv⟩

theorem isUniformSum_lN : ∀ {k : ℕ} {S : Submodule A N}, IsUniformSum k S →
    IsUniformSum k (lTri ⊥ ⊥ S (bot_cond_left S) : Ideal (Triangular A B N)) := by
  intro k
  induction k with
  | zero =>
      intro S hS
      rw [isUniformSum_zero_iff] at hS ⊢
      subst hS
      rw [eq_bot_iff]
      rintro x ⟨ha, hb, hn⟩
      rw [Submodule.mem_bot] at ha hb hn ⊢
      exact eq_zero_iff.mpr ⟨ha, hb, hn⟩
  | succ k ih =>
      rintro S ⟨U, V, hU, hV, hUV, rfl⟩
      exact ⟨_, _, isUniform_lN hU, ih hV, lN_disjoint hUV, (lN_sup U V).symm⟩

/-- **Left uniform dimension `1 + k`** for `[[A, N], [0, B]]` with `A` left uniform, `N` a direct
sum of `k` uniform `A`-submodules, and `B` acting faithfully elementwise on `N`. -/
theorem udim_eq_succ (hA : IsUniformSubmodule (⊤ : Submodule A A)) {k : ℕ}
    (hN : IsUniformSum k (⊤ : Submodule A N))
    (hBN : ∀ b : B, b ≠ 0 → ∃ n : N, (op b : Bᵐᵒᵖ) • n ≠ 0) :
    udim (Triangular A B N) (Triangular A B N) = 1 + k := by
  have hU1 := isUniform_lA (B := B) (N := N) hA
  have hS := isUniformSum_lN (B := B) hN
  have hdisj : Disjoint (lTri ⊤ ⊥ ⊥ (bot_cond_left ⊥) : Ideal (Triangular A B N))
      (lTri ⊥ ⊥ ⊤ (bot_cond_left ⊤)) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨-, hb, hn⟩ ⟨ha, -, -⟩
    rw [Submodule.mem_bot] at ha hb hn
    exact eq_zero_iff.mpr ⟨ha, hb, hn⟩
  have hsum : IsUniformSum (k + 1) ((lTri ⊤ ⊥ ⊥ (bot_cond_left ⊥) : Ideal (Triangular A B N)) ⊔
      lTri ⊥ ⊥ ⊤ (bot_cond_left ⊤)) := ⟨_, _, hU1, hS, hdisj, rfl⟩
  rw [add_comm, ← Nat.cast_one, ← Nat.cast_add]
  refine udim_eq_of_isUniformSum hsum ?_
  refine DartLean.isEssential_of_forall_exists_smul fun x hx0 => ?_
  by_cases hb : entB x = 0
  · refine ⟨1, by rwa [one_smul], ?_⟩
    rw [one_smul]
    have hx : x = mk (entA x) 0 0 + mk 0 0 (entN x) := by
      refine ext' ?_ ?_ ?_ <;> simp [hb]
    rw [hx]
    exact Submodule.add_mem_sup ⟨by simp, by simp, by simp⟩ ⟨by simp, by simp, trivial⟩
  · obtain ⟨n, hn⟩ := hBN _ hb
    refine ⟨mk 0 0 n, ?_, Submodule.mem_sup_right ⟨by simp [smul_eq_mul], by simp [smul_eq_mul],
      trivial⟩⟩
    intro h
    exact hn (by simpa [smul_eq_mul] using congrArg entN h)

theorem rN_sup (U V : Submodule Bᵐᵒᵖ N) :
    (rTri ⊥ ⊥ U (bot_cond_right U) : Ideal (Triangular A B N)ᵐᵒᵖ) ⊔ rTri ⊥ ⊥ V (bot_cond_right V) =
      rTri ⊥ ⊥ (U ⊔ V) (bot_cond_right (U ⊔ V)) := by
  refine le_antisymm (sup_le (fun x hx => ⟨hx.1, hx.2.1, Submodule.mem_sup_left hx.2.2⟩)
    (fun x hx => ⟨hx.1, hx.2.1, Submodule.mem_sup_right hx.2.2⟩)) fun x hx => ?_
  obtain ⟨ha, hb, hn⟩ := hx
  rw [Submodule.mem_bot, op_eq_zero_iff] at ha hb
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hn
  have hx : x = op (mk 0 0 u) + op (mk 0 0 v) := by
    apply unop_injective
    refine ext' ?_ ?_ ?_ <;> simp [ha, hb, huv]
  rw [hx]
  exact Submodule.add_mem_sup ⟨by simp, by simp, by simpa using hu⟩ ⟨by simp, by simp, by simpa using hv⟩

theorem rN_disjoint {U V : Submodule Bᵐᵒᵖ N} (h : Disjoint U V) :
    Disjoint (rTri ⊥ ⊥ U (bot_cond_right U) : Ideal (Triangular A B N)ᵐᵒᵖ)
      (rTri ⊥ ⊥ V (bot_cond_right V)) := by
  rw [Submodule.disjoint_def] at h ⊢
  rintro x ⟨ha, hb, hu⟩ ⟨-, -, hv⟩
  rw [Submodule.mem_bot, op_eq_zero_iff] at ha hb
  exact unop_injective (by rw [unop_zero]; exact eq_zero_iff.mpr ⟨ha, hb, h _ hu hv⟩)

theorem isUniformSum_rN : ∀ {k : ℕ} {S : Submodule Bᵐᵒᵖ N}, IsUniformSum k S →
    IsUniformSum k (rTri ⊥ ⊥ S (bot_cond_right S) : Ideal (Triangular A B N)ᵐᵒᵖ) := by
  intro k
  induction k with
  | zero =>
      intro S hS
      rw [isUniformSum_zero_iff] at hS ⊢
      subst hS
      rw [eq_bot_iff]
      rintro x ⟨ha, hb, hn⟩
      rw [Submodule.mem_bot, op_eq_zero_iff] at ha hb
      rw [Submodule.mem_bot] at hn ⊢
      exact unop_injective (by rw [unop_zero]; exact eq_zero_iff.mpr ⟨ha, hb, hn⟩)
  | succ k ih =>
      rintro S ⟨U, V, hU, hV, hUV, rfl⟩
      exact ⟨_, _, isUniform_rN hU, ih hV, rN_disjoint hUV, (rN_sup U V).symm⟩

/-- **Right uniform dimension `k + 1`** for `[[A, N], [0, B]]` with `B` right uniform, `N` a direct
sum of `k` uniform right `B`-submodules, and `A` acting faithfully elementwise on `N`. -/
theorem udim_op_eq_succ (hB : IsUniformSubmodule (⊤ : Submodule Bᵐᵒᵖ Bᵐᵒᵖ)) {k : ℕ}
    (hN : IsUniformSum k (⊤ : Submodule Bᵐᵒᵖ N))
    (hAN : ∀ a : A, a ≠ 0 → ∃ n : N, a • n ≠ 0) :
    udim (Triangular A B N)ᵐᵒᵖ (Triangular A B N)ᵐᵒᵖ = k + 1 := by
  have hU2 := isUniform_rB (A := A) (N := N) hB
  have hS := isUniformSum_rN (A := A) hN
  have hdisj : Disjoint (rTri ⊥ ⊤ ⊥ (bot_cond_right ⊥) : Ideal (Triangular A B N)ᵐᵒᵖ)
      (rTri ⊥ ⊥ ⊤ (bot_cond_right ⊤)) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨ha, -, hn⟩ ⟨-, hb, -⟩
    rw [Submodule.mem_bot, op_eq_zero_iff] at ha hb
    rw [Submodule.mem_bot] at hn
    exact unop_injective (by rw [unop_zero]; exact eq_zero_iff.mpr ⟨ha, hb, hn⟩)
  have hsum : IsUniformSum (k + 1) ((rTri ⊥ ⊤ ⊥ (bot_cond_right ⊥) : Ideal (Triangular A B N)ᵐᵒᵖ) ⊔
      rTri ⊥ ⊥ ⊤ (bot_cond_right ⊤)) := ⟨_, _, hU2, hS, hdisj, rfl⟩
  refine udim_eq_of_isUniformSum hsum ?_
  refine DartLean.isEssential_of_forall_exists_smul fun x hx0 => ?_
  by_cases ha : entA x.unop = 0
  · refine ⟨1, by rwa [one_smul], ?_⟩
    rw [one_smul]
    have hx : x = op (mk 0 (entB x.unop) 0) + op (mk 0 0 (entN x.unop)) := by
      apply unop_injective
      refine ext' ?_ ?_ ?_ <;> simp [ha]
    rw [hx]
    exact Submodule.add_mem_sup ⟨by simp, trivial, by simp⟩ ⟨by simp, by simp, trivial⟩
  · obtain ⟨n, hn⟩ := hAN _ ha
    refine ⟨op (mk 0 0 n), ?_, Submodule.mem_sup_right ⟨by simp, by simp, trivial⟩⟩
    intro h
    exact hn (by simpa using congrArg (fun z => entN (unop z)) h)

end Tri

section PairRing

/-! ### Rings `P ⊕ P·y` with `y·c = ε(c)·y`, `y² = 0`

`R = P ⊕ P y` with multiplication `(p + q y)(p' + q' y) = p p' + (p q' + ε(p') q) y`, for a
commutative domain `P` and an endomorphism `ε` killing some nonzero `t`.  Then the left ideals
`{p + 0y : ε p = 0}` and `P y` are uniform, independent, and their sum is essential (multiply by
`t`): left uniform dimension `2`. -/

variable {P : Type*} [CommRing P] [IsDomain P] {T : Type*} [Ring T]

theorem udim_pair_eq_two (nf : P → P → T) (ε : P →+* P)
    (hsurj : ∀ z : T, ∃ p q, z = nf p q)
    (hinj : ∀ {p q p' q'}, nf p q = nf p' q' → p = p' ∧ q = q')
    (hadd : ∀ p q p' q', nf p q + nf p' q' = nf (p + p') (q + q'))
    (hmul : ∀ p q p' q', nf p q * nf p' q' = nf (p * p') (p * q' + ε p' * q))
    (hzero : nf 0 0 = 0) {t : P} (ht : t ≠ 0) (hεt : ε t = 0) : udim T T = 2 := by
  have hnf0 : ∀ {p q}, nf p q = 0 ↔ p = 0 ∧ q = 0 := fun {p q} =>
    ⟨fun h => hinj (h.trans hzero.symm), fun ⟨hp, hq⟩ => by rw [hp, hq, hzero]⟩
  let U : Submodule T T :=
    { carrier := {z | ∃ p, ε p = 0 ∧ z = nf p 0}
      add_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨p', hp', rfl⟩
        exact ⟨p + p', by rw [map_add, hp, hp', add_zero], by rw [hadd, add_zero]⟩
      zero_mem' := ⟨0, map_zero ε, hzero.symm⟩
      smul_mem' := by
        rintro c _ ⟨p, hp, rfl⟩
        obtain ⟨a, b, rfl⟩ := hsurj c
        exact ⟨a * p, by rw [map_mul, hp, mul_zero], by
          rw [smul_eq_mul, hmul, hp, mul_zero, zero_mul, add_zero]⟩ }
  let V : Submodule T T :=
    { carrier := {z | ∃ q, z = nf 0 q}
      add_mem' := by
        rintro _ _ ⟨q, rfl⟩ ⟨q', rfl⟩
        exact ⟨q + q', by rw [hadd, add_zero]⟩
      zero_mem' := ⟨0, hzero.symm⟩
      smul_mem' := by
        rintro c _ ⟨q, rfl⟩
        obtain ⟨a, b, rfl⟩ := hsurj c
        exact ⟨a * q, by rw [smul_eq_mul, hmul, mul_zero, map_zero, zero_mul, add_zero]⟩ }
  have hUu : IsUniformSubmodule U := by
    refine isUniformSubmodule_of_forall ?_ ?_
    · refine (Submodule.ne_bot_iff _).mpr ⟨nf t 0, ⟨t, hεt, rfl⟩, fun h => ht (hnf0.mp h).1⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ h0 h0'
      have hp0 : p ≠ 0 := fun h => h0 (by rw [h, hzero])
      have hp0' : p' ≠ 0 := fun h => h0' (by rw [h, hzero])
      refine ⟨nf p' 0, nf p 0, ?_, ?_⟩
      · rw [smul_eq_mul, smul_eq_mul, hmul, hmul, hp, hp']; congr 1 <;> ring
      · rw [smul_eq_mul, hmul, Ne, hnf0]
        exact fun h => mul_ne_zero hp0' hp0 h.1
  have hVu : IsUniformSubmodule V := by
    refine isUniformSubmodule_of_forall ?_ ?_
    · refine (Submodule.ne_bot_iff _).mpr ⟨nf 0 1, ⟨1, rfl⟩, fun h => one_ne_zero (hnf0.mp h).2⟩
    · rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ h0 h0'
      have hq0 : q ≠ 0 := fun h => h0 (by rw [h, hzero])
      have hq0' : q' ≠ 0 := fun h => h0' (by rw [h, hzero])
      refine ⟨nf q' 0, nf q 0, ?_, ?_⟩
      · rw [smul_eq_mul, smul_eq_mul, hmul, hmul, map_zero]; congr 1 <;> ring
      · rw [smul_eq_mul, hmul, Ne, hnf0]
        exact fun h => mul_ne_zero hq0' hq0 (by simpa using h.2)
  have hdisj : Disjoint U V := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨p, -, rfl⟩ ⟨q, hq⟩
    rw [(hinj hq).1, hzero]
  refine udim_eq_of_isUniformSum (isUniformSum_two hUu hVu hdisj)
    (DartLean.isEssential_of_forall_exists_smul fun z hz0 => ?_)
  obtain ⟨p, q, rfl⟩ := hsurj z
  by_cases hp : p = 0
  · subst hp
    exact ⟨1, by rwa [one_smul], by rw [one_smul]; exact Submodule.mem_sup_right ⟨q, rfl⟩⟩
  · refine ⟨nf t 0, ?_, ?_⟩
    · rw [smul_eq_mul, hmul, Ne, hnf0]
      exact fun h => mul_ne_zero ht hp h.1
    · have hdec : nf t 0 • nf p q = nf (t * p) 0 + nf 0 (t * q) := by
        rw [smul_eq_mul, hmul, hadd]; congr 1 <;> simp
      rw [hdec]
      exact Submodule.add_mem_sup ⟨t * p, by rw [map_mul, hεt, zero_mul], rfl⟩ ⟨_, rfl⟩

end PairRing

section OreNotRightOre

/-! ### `k[t; σ, δ]` with `σ` not surjective is not right Ore

For `α ∉ σ(k)`, `t·f = (αt)·g` is impossible with `g ≠ 0`: comparing leading coefficients gives
`σ(lc f) = α σ(lc g)`, i.e. `α = σ(lc f · lc g⁻¹)`.  So `tR ∩ αtR = 0` and the right uniform
dimension is infinite (`NonOreDomain.not_P_85_left` on the opposite ring). -/

variable {k : Type*} [DivisionRing k] {σ : k →+* k} (δ : OreDerivation k σ)

theorem OrePoly_not_P_85_right_of_not_surjective (hσ : ¬ Function.Surjective σ) :
    ¬ P_85.right (OrePoly δ) := by
  classical
  have hinj : Function.Injective σ := σ.injective
  have : IsDomain (OrePoly δ) := OrePoly.isDomain_of_injective δ hinj
  obtain ⟨α, hα⟩ : ∃ α : k, ∀ d : k, σ d ≠ α := by
    by_contra hcon
    push Not at hcon
    exact hσ fun c => (hcon c).imp fun _ h => h
  have hα0 : α ≠ 0 := fun h => hα 0 (by rw [map_zero, h])
  set A : OrePoly δ := OrePoly.monomial δ 1 1
  set B : OrePoly δ := OrePoly.monomial δ 1 α
  have hA : A ≠ 0 := OrePoly.monomial_ne_zero δ one_ne_zero
  have hB : B ≠ 0 := OrePoly.monomial_ne_zero δ hα0
  refine NonOreDomain.not_P_85_left (T := (OrePoly δ)ᵐᵒᵖ) (a := MulOpposite.op A)
    (b := MulOpposite.op B) (by simpa using hA) (by simpa using hB) fun p q hpq => ?_
  by_contra hne
  have hq : MulOpposite.unop q ≠ 0 := fun h => hne (by
    rw [← MulOpposite.op_unop q, h, MulOpposite.op_zero, zero_mul])
  have heq : A * MulOpposite.unop p = B * MulOpposite.unop q := by
    have := congrArg MulOpposite.unop hpq
    simpa using this
  have hp : MulOpposite.unop p ≠ 0 := fun h => by
    rw [h, mul_zero] at heq
    exact mul_ne_zero hB hq heq.symm
  have hlc := congrArg (OrePoly.leadingCoeff δ) heq
  rw [OrePoly.leadingCoeff_monomial_mul δ hinj 1 one_ne_zero hp,
    OrePoly.leadingCoeff_monomial_mul δ hinj 1 hα0 hq] at hlc
  simp only [Function.iterate_one, one_mul] at hlc
  have hg0 : σ (OrePoly.leadingCoeff δ (MulOpposite.unop q)) ≠ 0 :=
    (map_ne_zero σ).mpr (OrePoly.leadingCoeff_ne_zero δ hq)
  refine hα (OrePoly.leadingCoeff δ (MulOpposite.unop p) *
    (OrePoly.leadingCoeff δ (MulOpposite.unop q))⁻¹) ?_
  rw [map_mul, map_inv₀, hlc, mul_assoc, mul_inv_cancel₀ hg0, mul_one]

end OreNotRightOre

end UDC

end DartLean
