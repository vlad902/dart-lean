module

public import DartLean.Slop.Divisibility.PIRSerial
public import DartLean.Slop.Distributive.BezoutPInjSerial
public import DartLean.Slop.Distributive.UniserialSemiprimary
public import DartLean.Slop.Injectivity.PInjectiveArtinian

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Left serial, left P-injective rings

Two results, both elementwise (no Morita equivalence, no composition lengths):

* **Left serial ∧ left P-injective ⟹ right serial** (`P_77_right_of_P_77_left_of_P_95_left`).
  Take a serial decomposition `1 = Σ cᵢ` with each `R cᵢ` uniserial.  For `a, b ∈ cᵢ R` the left
  annihilators satisfy `z a = 0 ⟺ (z cᵢ) a = 0`, so `l(a)`, `l(b)` are comparable because their
  traces in `R cᵢ` are; P-injectivity (`r(l(a)) = aR`) makes `aR`, `bR` comparable
  (`BezoutPInjSerial.right_chain`).

* **Left serial ∧ left P-injective ∧ ACC on left annihilators ⟹ quasi-Frobenius**
  (`P_19_of_P_89_left_of_P_77_left_of_P_95_left`).
  1. Rutter (`isArtinianRing_op_of_pInjective`) makes `R` right Artinian, so semiprimary, and a left
     serial semiprimary ring is left Artinian (`P_63_left_of_P_77_left_of_P_20`).  `R` is right serial by the first result,
     and every local idempotent `e` has `Re` and `eR` uniserial (`lchain_of_P_77_left`, a
     block-condition-free version of `PIRSerial.lchain_of_P_77`).
  2. *`Soc(_R R) ⊆ Soc(R_R)`* (`mul_jacobson_eq_zero_of_jacobson_mul`): if `J y = 0` and
     `y = c y` with `c` local, then `R y` is simple, so `l(y j) = l(y)` whenever `y j ≠ 0`, and
     P-injectivity gives `y = y j t`, i.e. `y = 0`.
  3. *`Soc(R_R) ⊆ Soc(_R R)`* (`jacobson_mul_eq_zero_of_mul_jacobson`), the type count.  For local
     `e, f` write `SocR e f` if some nonzero `z ∈ eRf` has `z J = 0` (the simple socle of `eR` has
     the type of `f`) and `SocL e f` if some nonzero `y ∈ eRf` has `J y = 0`.  By step 2,
     `SocL ⊆ SocR`.  Uniseriality of `eR` makes `SocR e ·` a single isomorphism class
     (`iso_of_socR`), uniseriality of `Rf` makes `SocL · f` a single class (`iso_of_socL`), and
     both relations only depend on classes.  Choosing `τ j` with `SocL (c (τ j)) (c j)` (a minimal
     left ideal in `R cⱼ`) gives a map on the finite set of classes which is injective, hence
     surjective; so `SocR = SocL` (`socL_of_socR`).  A nonzero `z ∈ cᵢ R cⱼ` with `z J = 0` then lies
     in the same simple right ideal as some `y` with `J y = 0`, whence `J z = 0`.
  4. Steps 2 and 3 plus the two uniserial conditions give the elementwise Dieudonné condition
     `PIRSerial.EQCond` on both sides (`eqCond_of_chains'`), and `PIRSerial.P_19_of_eqCond` (the
     annihilator-length engine) concludes.

This replaces the proof sketch "basic reduction + length count + Nicholson–Yousif Thm 2.30" by a
count of isomorphism types of socles, which needs neither basicness nor lengths. -/

namespace SerialPInj

open PIRSerial

variable {R : Type u} [Ring R]

/-! ### Left serial ∧ left P-injective ⟹ right serial -/

/-- **Left serial ∧ left P-injective ⟹ right serial.** -/
theorem P_77_right_of_P_77_left_of_P_95_left (h77 : P_77.left R) (h95 : P_95.left R) :
    P_77.right R := by
  classical
  obtain ⟨ι, f, hind, hsup, hch⟩ := h77
  obtain ⟨s, c, hcmem, hsum, hidem, horth⟩ :=
    AzumayaExchange.exists_finset_orthogonal_idempotents f hind hsup
  set d : Fin s.card → R := fun i => c (s.equivFin.symm i) with hd
  have hdc : CompleteOrthogonalIdempotents d :=
    { idem := fun i => hidem _ (s.equivFin.symm i).property
      ortho := fun i j hij => horth _ (s.equivFin.symm i).property _ fun h =>
        hij (s.equivFin.symm.injective (Subtype.ext h.symm))
      complete := by
        rw [← hsum, ← Finset.sum_coe_sort s c]
        exact Equiv.sum_comp s.equivFin.symm (fun x : s => c x) }
  have hchainL : ∀ i (N N' : Ideal R), N ≤ Ideal.span {d i} → N' ≤ Ideal.span {d i} →
      N ≤ N' ∨ N' ≤ N := fun i N N' hN hN' => by
    have hle : Ideal.span {d i} ≤ f (s.equivFin.symm i) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hcmem _ (s.equivFin.symm i).property))
    exact hch _ N N' (hN.trans hle) (hN'.trans hle)
  have hchainR : ∀ i (x y : R), (∃ t, d i * y = d i * x * t) ∨ (∃ t, d i * x = d i * y * t) :=
    fun i => BezoutPInjSerial.right_chain h95 (hdc.idem i) (hchainL i)
  have hchain : ∀ i (x y : Rᵐᵒᵖ), (∃ t, y * op (d i) = t * (x * op (d i))) ∨
      (∃ t, x * op (d i) = t * (y * op (d i))) := by
    intro i x y
    rcases hchainR i x.unop y.unop with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨op t, unop_injective (by simpa [mul_assoc] using ht)⟩
    · exact Or.inr ⟨op t, unop_injective (by simpa [mul_assoc] using ht)⟩
  have hcop := BezoutPInjSerial.completeOrthogonalIdempotents_op hdc
  exact P_77_left_of_completeOrthogonalIdempotents (R := Rᵐᵒᵖ) hcop fun i =>
    BezoutPInjSerial.chain_of_principal_chain (hcop.idem i) (hchain i)

/-! ### Uniseriality at every local idempotent -/

/-- In a left serial ring **every** local idempotent `e` has `R e` uniserial.  (This is
`PIRSerial.lchain_of_P_77` without the block condition: `e cₗ e ∉ J` already makes `e ≅ cₗ`.) -/
theorem lchain_of_P_77_left (h77 : P_77.left R) {e : R} (he : IsLocalIdempotent e) :
    LChain e := by
  obtain ⟨ι, f, hind, hsup, hch⟩ := h77
  obtain ⟨s, c, hcmem, hsum, hidem, -⟩ :=
    AzumayaExchange.exists_finset_orthogonal_idempotents f hind hsup
  obtain ⟨l, hl, hlJ⟩ : ∃ l ∈ s, e * c l * e ∉ Ring.jacobson R := by
    by_contra hcon
    push Not at hcon
    refine he.not_mem_jacobson ?_
    have : e = ∑ l ∈ s, e * c l * e := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one, he.isIdempotentElem.eq]
    rw [this]
    exact Submodule.sum_mem _ hcon
  have hcid : IsIdempotentElem (c l) := hidem l hl
  have hchain : LChain (c l) := fun N N' hN hN' =>
    hch l N N' (hN.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hcmem l hl))))
      (hN'.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hcmem l hl))))
  have hc0 : c l ≠ 0 := fun h0 => hlJ (by rw [h0, mul_zero, zero_mul]; exact zero_mem _)
  have hcloc : IsLocalIdempotent (c l) := isLocalIdempotent_of_chain hcid hc0 hchain
  obtain ⟨a, u, -, haf, -, -, hau, -⟩ := dichotomy_aux he hcloc (a₀ := e * c l) (b := c l * e)
    (by rw [← mul_assoc, he.isIdempotentElem.eq]) (by rw [mul_assoc, hcid.eq])
    (by rw [mul_assoc, he.isIdempotentElem.eq]) (by rw [← mul_assoc, hcid.eq])
    (by rwa [show e * c l * (c l * e) = e * c l * e by
      rw [← mul_assoc, mul_assoc e, hcid.eq]])
  exact lchain_transport he.isIdempotentElem hcid haf hau hchain

/-! ### Simple cyclic left modules and minimal one-sided ideals -/

/-- Mirror of `PIRSerial.exists_mul_eq_of_mul_ne_zero`: if `J y = 0` and `f` is local then `R f y`
is simple, so every nonzero `r f y` generates it. -/
theorem exists_mul_eq_of_mul_ne_zero' {f y r : R} (hf : IsLocalIdempotent f)
    (hyJ : ∀ j ∈ Ring.jacobson R, j * y = 0) (h : r * f * y ≠ 0) :
    ∃ d, f * y = d * (r * f * y) := by
  have hJ : ∀ j ∈ Ring.jacobson Rᵐᵒᵖ, op y * j = 0 := fun j hj => by
    have hj' : j.unop ∈ Ring.jacobson R :=
      TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by simpa using hj)
    rw [← op_unop j, ← op_mul, hyJ _ hj', op_zero]
  obtain ⟨d, hd⟩ := exists_mul_eq_of_mul_ne_zero (KaschCS.isLocalIdempotent_op hf) hJ
    (r := op r) (fun h0 => h (op_injective (by simpa [mul_assoc] using h0)))
  exact ⟨d.unop, op_injective (by simpa [mul_assoc] using hd)⟩

/-- In a left Artinian ring every nonzero `R f` (`f` idempotent) contains a nonzero `y` with
`J y = 0` (a generator of a minimal left ideal inside `R f`). -/
theorem exists_jacobson_mul_eq_zero [IsArtinianRing R] {f : R} (hf : IsIdempotentElem f)
    (hf0 : f ≠ 0) : ∃ y : R, y ≠ 0 ∧ y * f = y ∧ ∀ j ∈ Ring.jacobson R, j * y = 0 := by
  let S : Set (Ideal R) := {N | ∃ y : R, y ≠ 0 ∧ y * f = y ∧ N = Ideal.span {y}}
  have hS : S.Nonempty := ⟨_, f, hf0, hf.eq, rfl⟩
  obtain ⟨N, ⟨y, hy0, hyf, rfl⟩, hmin⟩ := (wellFounded_lt (α := Ideal R)).has_min S hS
  refine ⟨y, hy0, hyf, fun j hj => ?_⟩
  by_contra hne
  have hle : Ideal.span {j * y} ≤ Ideal.span {y} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨j, rfl⟩
  have hnlt := hmin _ ⟨j * y, hne, by rw [mul_assoc, hyf], rfl⟩
  have hge : Ideal.span {y} ≤ Ideal.span {j * y} := by
    by_contra h'; exact hnlt (lt_of_le_of_ne hle fun h => h' h.ge)
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (hge (Ideal.subset_span rfl))
  have h0 : (1 - m * j) * y = 0 := by rw [sub_mul, one_mul, mul_assoc, hm, sub_self]
  exact hy0 ((TauCeti.Ring.isUnit_one_sub_of_mem_jacobson ((Ring.jacobson R).mul_mem_left m hj)).mul_right_eq_zero.mp h0)

/-- Mirror of `exists_jacobson_mul_eq_zero`: in a right Artinian ring every nonzero `e R`
contains a nonzero `z` with `z J = 0`. -/
theorem exists_mul_jacobson_eq_zero [IsArtinianRing Rᵐᵒᵖ] {e : R} (he : IsIdempotentElem e)
    (he0 : e ≠ 0) : ∃ z : R, z ≠ 0 ∧ e * z = z ∧ ∀ j ∈ Ring.jacobson R, z * j = 0 := by
  have he' : IsIdempotentElem (op e) := by
    change op e * op e = op e; rw [← op_mul, he.eq]
  obtain ⟨y, hy0, hye, hyJ⟩ := exists_jacobson_mul_eq_zero he' (by simpa using he0)
  refine ⟨y.unop, by simpa using hy0, op_injective (by simpa using hye), fun j hj => ?_⟩
  have := hyJ (op j) (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj)
  exact op_injective (by simpa using this)

/-! ### `Soc(_R R) ⊆ Soc(R_R)` from left P-injectivity -/

variable {n : ℕ} {c : Fin n → R}

/-- **`Soc(_R R) ⊆ Soc(R_R)`** in a left P-injective ring with a complete set of local idempotents:
`J y = 0` implies `y J = 0`. -/
theorem mul_jacobson_eq_zero_of_jacobson_mul (h95 : P_95.left R) (hc1 : ∑ i, c i = 1)
    (hcl : ∀ i, IsLocalIdempotent (c i)) {y : R} (hy : ∀ j ∈ Ring.jacobson R, j * y = 0) :
    ∀ j ∈ Ring.jacobson R, y * j = 0 := by
  have hpi := (P_95_iff R).mp h95
  intro j hj
  have hsum : y * j = ∑ k, c k * y * j := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hc1, one_mul]
  rw [hsum]
  refine Finset.sum_eq_zero fun k _ => ?_
  set y' := c k * y with hy'
  have hy'J : ∀ j ∈ Ring.jacobson R, j * y' = 0 := fun j' hj' => by
    rw [hy', ← mul_assoc]; exact hy _ ((Ring.jacobson R).mul_mem_right _ hj')
  have hfy : c k * y' = y' := by rw [hy', ← mul_assoc, (hcl k).isIdempotentElem.eq]
  by_contra hne
  have hl : ∀ x, x * (y' * j) = 0 → x * y' = 0 := by
    intro x hx
    by_contra hxy
    obtain ⟨d, hd⟩ := exists_mul_eq_of_mul_ne_zero' (hcl k) hy'J (r := x)
      (by rwa [mul_assoc, hfy])
    refine hne ?_
    calc y' * j = c k * y' * j := by rw [hfy]
      _ = d * (x * (y' * j)) := by rw [hd, mul_assoc x, hfy]; simp only [mul_assoc]
      _ = 0 := by rw [hx, mul_zero]
  obtain ⟨t, ht⟩ := hpi (y' * j) y' hl
  have h0 : y' * (1 - j * t) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← ht, sub_self]
  have hy0 : y' = 0 :=
    (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson ((Ring.jacobson R).mul_mem_right t hj)).mul_left_eq_zero.mp h0
  exact hne (by rw [hy0, zero_mul])

/-! ### Socle types -/

/-- `SocR e f`: some nonzero `z ∈ e R f` has `z J = 0`. -/
def SocR (e f : R) : Prop :=
  ∃ z : R, z ≠ 0 ∧ e * z = z ∧ z * f = z ∧ ∀ j ∈ Ring.jacobson R, z * j = 0

/-- `SocL e f`: some nonzero `y ∈ e R f` has `J y = 0`. -/
def SocL (e f : R) : Prop :=
  ∃ y : R, y ≠ 0 ∧ e * y = y ∧ y * f = y ∧ ∀ j ∈ Ring.jacobson R, j * y = 0

/-- `Iso e f`: `R e ≅ R f`, witnessed by `a ∈ e R f`, `u ∈ f R e` with `a u = e`, `u a = f`. -/
def Iso (e f : R) : Prop :=
  ∃ a u : R, e * a = a ∧ a * f = a ∧ f * u = u ∧ u * e = u ∧ a * u = e ∧ u * a = f

theorem iso_refl {e : R} (he : IsIdempotentElem e) : Iso e e :=
  ⟨e, e, he.eq, he.eq, he.eq, he.eq, he.eq, he.eq⟩

theorem Iso.symm {e f : R} (h : Iso e f) : Iso f e := by
  obtain ⟨a, u, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨u, a, h3, h4, h1, h2, h6, h5⟩

theorem Iso.trans {e f g : R} (h : Iso e f) (h' : Iso f g) : Iso e g := by
  obtain ⟨a, u, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨a', u', h1', h2', h3', h4', h5', h6'⟩ := h'
  refine ⟨a * a', u' * u, by rw [← mul_assoc, h1], by rw [mul_assoc, h2'],
    by rw [← mul_assoc, h3'], by rw [mul_assoc, h4], ?_, ?_⟩
  · calc a * a' * (u' * u) = a * (a' * u') * u := by simp only [mul_assoc]
      _ = e := by rw [h5', h2, h5]
  · calc u' * u * (a * a') = u' * (u * a) * a' := by simp only [mul_assoc]
      _ = u' * (f * a') := by rw [h6, mul_assoc]
      _ = g := by rw [h1', h6']

theorem SocR.iso_left {e e' f : R} (h : SocR e f) (hi : Iso e e') : SocR e' f := by
  obtain ⟨z, hz0, hez, hzf, hzJ⟩ := h
  obtain ⟨a, u, -, -, hu1, -, hau, -⟩ := hi
  refine ⟨u * z, fun h0 => hz0 ?_, by rw [← mul_assoc, hu1], by rw [mul_assoc, hzf],
    fun j hj => by rw [mul_assoc, hzJ j hj, mul_zero]⟩
  rw [← hez, ← hau, mul_assoc, h0, mul_zero]

theorem SocR.iso_right {e f f' : R} (h : SocR e f) (hi : Iso f f') : SocR e f' := by
  obtain ⟨z, hz0, hez, hzf, hzJ⟩ := h
  obtain ⟨a, u, -, ha2, -, -, hau, -⟩ := hi
  refine ⟨z * a, fun h0 => hz0 ?_, by rw [← mul_assoc, hez], by rw [mul_assoc, ha2],
    fun j hj => by rw [mul_assoc, hzJ _ ((Ring.jacobson R).mul_mem_left a hj)]⟩
  rw [← hzf, ← hau, ← mul_assoc, h0, zero_mul]

theorem SocL.iso_left {e e' f : R} (h : SocL e f) (hi : Iso e e') : SocL e' f := by
  obtain ⟨y, hy0, hey, hyf, hyJ⟩ := h
  obtain ⟨a, u, -, -, hu1, -, hau, -⟩ := hi
  refine ⟨u * y, fun h0 => hy0 ?_, by rw [← mul_assoc, hu1], by rw [mul_assoc, hyf],
    fun j hj => by rw [← mul_assoc, hyJ _ ((Ring.jacobson R).mul_mem_right u hj)]⟩
  rw [← hey, ← hau, mul_assoc, h0, mul_zero]

theorem SocL.iso_right {e f f' : R} (h : SocL e f) (hi : Iso f f') : SocL e f' := by
  obtain ⟨y, hy0, hey, hyf, hyJ⟩ := h
  obtain ⟨a, u, -, ha2, -, -, hau, -⟩ := hi
  refine ⟨y * a, fun h0 => hy0 ?_, by rw [← mul_assoc, hey], by rw [mul_assoc, ha2],
    fun j hj => by rw [← mul_assoc, hyJ j hj, zero_mul]⟩
  rw [← hyf, ← hau, ← mul_assoc, h0, zero_mul]

/-- Two nonzero elements of `e R` killed by `J` on the right, `z ∈ eRf` and `z' = z r ∈ eRf'`,
force `f ≅ f'`. -/
theorem iso_of_socR_aux {f f' z z' r : R} (hf : IsLocalIdempotent f)
    (hf' : IsLocalIdempotent f') (hzf : z * f = z) (hzJ : ∀ j ∈ Ring.jacobson R, z * j = 0)
    (hz'0 : z' ≠ 0) (hz'f : z' * f' = z') (hz' : z' = z * r) : Iso f f' := by
  have hz'a : z' = z * (f * r * f') := by
    rw [← mul_assoc, ← mul_assoc, hzf, ← hz', hz'f]
  obtain ⟨d, hd⟩ := exists_mul_eq_of_mul_ne_zero hf hzJ (r := r * f')
    (by rw [show z * f * (r * f') = z * (f * r * f') by simp only [mul_assoc], ← hz'a]; exact hz'0)
  have hf'e := hf'.isIdempotentElem.eq
  have hfe := hf.isIdempotentElem.eq
  have hzab : z = z * (f * r * f' * (f' * d * f)) := by
    calc z = z * f * f := by rw [hzf, hzf]
      _ = z * f * (r * f') * d * f := by rw [← hd]
      _ = z * (f * r * f' * (f' * d * f)) := by
        rw [show f * r * f' * (f' * d * f) = f * r * (f' * f') * d * f by simp only [mul_assoc],
          hf'e]
        simp only [mul_assoc]
  exact dichotomy_aux (a₀ := f * r * f') (b := f' * d * f) hf hf'
    (by simp only [← mul_assoc, hfe]) (by rw [mul_assoc, hf'e])
    (by rw [mul_assoc, hfe]) (by simp only [← mul_assoc, hf'e])
    fun hJ => hz'0 (by rw [hz', show z = 0 from hzab.trans (hzJ _ hJ), zero_mul])

/-- `SocR e ·` is a single isomorphism class when `e R` is uniserial. -/
theorem iso_of_socR {e f f' : R} (hRc : LChain (op e)) (hf : IsLocalIdempotent f)
    (hf' : IsLocalIdempotent f') (h : SocR e f) (h' : SocR e f') : Iso f f' := by
  obtain ⟨z, hz0, hez, hzf, hzJ⟩ := h
  obtain ⟨z', hz'0, hez', hz'f, hz'J⟩ := h'
  have hmem : ∀ x, e * x = x → Ideal.span {op x} ≤ Ideal.span {op e} := fun x hx => by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨op x, by rw [← op_mul, hx]⟩
  rcases hRc _ _ (hmem z' hez') (hmem z hez) with hle | hle
  · obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.subset_span rfl))
    exact iso_of_socR_aux hf hf' hzf hzJ hz'0 hz'f (r := m.unop)
      (by have := congrArg unop hm; simpa using this.symm)
  · obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.subset_span rfl))
    exact (iso_of_socR_aux hf' hf hz'f hz'J hz0 hzf (r := m.unop)
      (by have := congrArg unop hm; simpa using this.symm)).symm

/-- Mirror of `iso_of_socR_aux`. -/
theorem iso_of_socL_aux {e e' y y' r : R} (he : IsLocalIdempotent e)
    (he' : IsLocalIdempotent e') (hey : e * y = y) (hyJ : ∀ j ∈ Ring.jacobson R, j * y = 0)
    (hy'0 : y' ≠ 0) (he'y' : e' * y' = y') (hy' : y' = r * y) : Iso e e' := by
  have hee := he.isIdempotentElem.eq
  have he'e := he'.isIdempotentElem.eq
  have hy'a : y' = e' * r * e * y := by rw [mul_assoc _ e, hey, ← he'y', hy', mul_assoc]
  obtain ⟨d, hd⟩ := exists_mul_eq_of_mul_ne_zero' he hyJ (r := e' * r) (by rw [← hy'a]; exact hy'0)
  have hyab : y = e * d * e' * (e' * r * e) * y := by
    calc y = e * (e * y) := by rw [hey, hey]
      _ = e * d * (e' * r * e * y) := by rw [hd]; simp only [mul_assoc]
      _ = e * d * e' * (e' * r * e) * y := by
        rw [show e * d * e' * (e' * r * e) = e * d * (e' * e') * r * e by simp only [mul_assoc],
          he'e]
        simp only [mul_assoc]
  exact dichotomy_aux (a₀ := e * d * e') (b := e' * r * e) he he'
    (by simp only [← mul_assoc, hee]) (by rw [mul_assoc, he'e])
    (by rw [mul_assoc, hee]) (by simp only [← mul_assoc, he'e])
    fun hJ => hy'0 (by rw [hy', show y = 0 from hyab.trans (hyJ _ hJ), mul_zero])

/-- `SocL · f` is a single isomorphism class when `R f` is uniserial. -/
theorem iso_of_socL {e e' f : R} (hL : LChain f) (he : IsLocalIdempotent e)
    (he' : IsLocalIdempotent e') (h : SocL e f) (h' : SocL e' f) : Iso e e' := by
  obtain ⟨y, hy0, hey, hyf, hyJ⟩ := h
  obtain ⟨y', hy'0, hey', hy'f, hy'J⟩ := h'
  have hmem : ∀ x, x * f = x → Ideal.span {x} ≤ Ideal.span {f} := fun x hx => by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨x, hx⟩
  rcases hL _ _ (hmem y' hy'f) (hmem y hyf) with hle | hle
  · obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.subset_span rfl))
    exact iso_of_socL_aux he he' hey hyJ hy'0 hey' hm.symm
  · obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.subset_span rfl))
    exact (iso_of_socL_aux he' he hey' hy'J hy0 hey hm.symm).symm

/-! ### The type count: `SocR = SocL` -/

section Count

variable (hc1 : ∑ i, c i = 1) (hcl : ∀ i, IsLocalIdempotent (c i))
include hc1 hcl

/-- Every local `e` has `SocR e cᵢ` for some `i` (right Artinian). -/
theorem exists_socR [IsArtinianRing Rᵐᵒᵖ] {e : R} (he : IsLocalIdempotent e) :
    ∃ i, SocR e (c i) := by
  obtain ⟨z, hz0, hez, hzJ⟩ := exists_mul_jacobson_eq_zero he.isIdempotentElem he.ne_zero
  obtain ⟨i, hi⟩ : ∃ i, z * c i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz0 (by rw [← mul_one z, ← hc1, Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ => hcon i)
  exact ⟨i, z * c i, hi, by rw [← mul_assoc, hez], by rw [mul_assoc, (hcl i).isIdempotentElem.eq],
    fun j hj => by rw [mul_assoc, hzJ _ ((Ring.jacobson R).mul_mem_left _ hj)]⟩

/-- Every local `f` has `SocL cᵢ f` for some `i` (left Artinian). -/
theorem exists_socL [IsArtinianRing R] {f : R} (hf : IsLocalIdempotent f) :
    ∃ i, SocL (c i) f := by
  obtain ⟨y, hy0, hyf, hyJ⟩ := exists_jacobson_mul_eq_zero hf.isIdempotentElem hf.ne_zero
  obtain ⟨i, hi⟩ : ∃ i, c i * y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hy0 (by rw [← one_mul y, ← hc1, Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ => hcon i)
  exact ⟨i, c i * y, hi, by rw [← mul_assoc, (hcl i).isIdempotentElem.eq],
    by rw [mul_assoc, hyf], fun j hj => by rw [← mul_assoc, hyJ _ ((Ring.jacobson R).mul_mem_right _ hj)]⟩

/-- **The type count.**  Under `SocL ⊆ SocR`, with all `R cᵢ`, `cᵢ R` uniserial and `R` Artinian
on the left, `SocR cᵢ cⱼ` implies `SocL cᵢ cⱼ`. -/
theorem socL_of_socR [IsArtinianRing R]
    (hL : ∀ e : R, IsLocalIdempotent e → LChain e)
    (hRc : ∀ e : R, IsLocalIdempotent e → LChain (op e))
    (hLR : ∀ e f : R, SocL e f → SocR e f) {i j : Fin n} (h : SocR (c i) (c j)) :
    SocL (c i) (c j) := by
  choose τ hτ using fun j : Fin n => exists_socL hc1 hcl (hcl j)
  let s : Setoid (Fin n) :=
    { r := fun a b => Iso (c a) (c b)
      iseqv := ⟨fun a => iso_refl (hcl a).isIdempotentElem, fun h => h.symm,
        fun h h' => h.trans h'⟩ }
  have hwd : ∀ a b, s a b → s (τ a) (τ b) := fun a b hab =>
    iso_of_socL (hL _ (hcl b)) (hcl _) (hcl _) ((hτ a).iso_right hab) (hτ b)
  let T : Quotient s → Quotient s := Quotient.map τ hwd
  have hinj : Function.Injective T := by
    intro p q hpq
    induction p using Quotient.ind with | _ a => ?_
    induction q using Quotient.ind with | _ b => ?_
    have hab : s (τ a) (τ b) := Quotient.exact hpq
    have h1 : SocR (c (τ a)) (c a) := hLR _ _ (hτ a)
    have h2 : SocR (c (τ a)) (c b) := (hLR _ _ (hτ b)).iso_left (Iso.symm hab)
    exact Quotient.sound (iso_of_socR (hRc _ (hcl _)) (hcl a) (hcl b) h1 h2)
  obtain ⟨q, hq⟩ := (Finite.injective_iff_surjective.mp hinj) (Quotient.mk s i)
  induction q using Quotient.ind with | _ a => ?_
  have hai : s (τ a) i := Quotient.exact hq
  have h1 : SocL (c i) (c a) := (hτ a).iso_left hai
  exact h1.iso_right (iso_of_socR (hRc _ (hcl i)) (hcl a) (hcl j) (hLR _ _ h1) h)

/-- **`Soc(R_R) ⊆ Soc(_R R)`**: `x J = 0` implies `J x = 0`. -/
theorem jacobson_mul_eq_zero_of_mul_jacobson [IsArtinianRing R]
    (hL : ∀ e : R, IsLocalIdempotent e → LChain e)
    (hRc : ∀ e : R, IsLocalIdempotent e → LChain (op e))
    (hsoc : ∀ y : R, (∀ j ∈ Ring.jacobson R, j * y = 0) → ∀ j ∈ Ring.jacobson R, y * j = 0)
    {x : R} (hx : ∀ j ∈ Ring.jacobson R, x * j = 0) : ∀ j ∈ Ring.jacobson R, j * x = 0 := by
  have hLR : ∀ e f : R, SocL e f → SocR e f := fun e f ⟨y, hy0, hey, hyf, hyJ⟩ =>
    ⟨y, hy0, hey, hyf, hsoc y hyJ⟩
  intro j' hj'
  have hsum : j' * x = ∑ i, ∑ k, j' * (c i * x * c k) := by
    conv_lhs => rw [← one_mul x, ← mul_one (1 * x), ← hc1]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hsum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  set z := c i * x * c k with hz
  have hzJ : ∀ j ∈ Ring.jacobson R, z * j = 0 := fun j hj => by
    rw [hz, mul_assoc (c i * x), mul_assoc, hx _ ((Ring.jacobson R).mul_mem_left _ hj), mul_zero]
  have hiz : c i * z = z := by rw [hz, ← mul_assoc, ← mul_assoc, (hcl i).isIdempotentElem.eq]
  have hzk : z * c k = z := by rw [hz, mul_assoc, (hcl k).isIdempotentElem.eq]
  by_cases hz0 : z = 0
  · rw [hz0, mul_zero]
  obtain ⟨y, hy0, hiy, hyk, hyJ⟩ := socL_of_socR hc1 hcl hL hRc hLR ⟨z, hz0, hiz, hzk, hzJ⟩
  have hmem : ∀ w, c i * w = w → Ideal.span {op w} ≤ Ideal.span {op (c i)} := fun w hw => by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨op w, by rw [← op_mul, hw]⟩
  rcases hRc _ (hcl i) _ _ (hmem z hiz) (hmem y hiy) with hle | hle
  · obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.subset_span rfl))
    have : z = y * m.unop := by have := congrArg unop hm; simpa using this.symm
    rw [this, ← mul_assoc, hyJ _ hj', zero_mul]
  · obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.subset_span rfl))
    have hym : y = z * m.unop := by have := congrArg unop hm; simpa using this.symm
    obtain ⟨d, hd⟩ := exists_mul_eq_of_mul_ne_zero (hcl k) hzJ (r := m.unop)
      (by rw [hzk, ← hym]; exact hy0)
    have : z = y * d := by rw [← hzk, hd, hzk, ← hym]
    rw [this, ← mul_assoc, hyJ _ hj', zero_mul]

end Count

/-! ### The Dieudonné condition and the main theorem -/

/-- `PIRSerial.eqCond_of_chains` with the block condition replaced by `Soc(_R R) ⊆ Soc(R_R)`. -/
theorem eqCond_of_chains' (hc1 : ∑ i, c i = 1) (hcl : ∀ i, IsLocalIdempotent (c i))
    (hRc : ∀ e : R, IsLocalIdempotent e → LChain (op e))
    (hsoc : ∀ y : R, (∀ j ∈ Ring.jacobson R, j * y = 0) → ∀ j ∈ Ring.jacobson R, y * j = 0) :
    EQCond R := by
  intro e a b he ha0 hea hbJ
  have heb : e * (e * b) = e * b := by rw [← mul_assoc, he.isIdempotentElem.eq]
  have hJeb : ∀ j ∈ Ring.jacobson R, j * (e * b) = 0 := fun j hj => by
    rw [← mul_assoc]; exact hbJ _ ((Ring.jacobson R).mul_mem_right e hj)
  have hebJ := hsoc _ hJeb
  by_cases hb0 : e * b = 0
  · exact ⟨0, by rw [hb0, mul_zero]⟩
  obtain ⟨i, hi, g, hg⟩ := exists_eq_mul_mul hc1 hcl hRc he heb hebJ hb0
  have hmem : ∀ z, e * z = z → Ideal.span {op z} ≤ Ideal.span {op e} := fun z hz => by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨op z, by rw [← op_mul, hz]⟩
  rcases hRc e he _ _ (hmem a hea) (hmem (e * b * c i) (by rw [← mul_assoc, ← mul_assoc,
      he.isIdempotentElem.eq])) with h | h
  · obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.subset_span rfl))
    have hm' : a = e * b * c i * m.unop := by have := congrArg unop hm; simpa using this.symm
    obtain ⟨d, hd⟩ := exists_mul_eq_of_mul_ne_zero (hcl i) hebJ (hm' ▸ ha0)
    exact ⟨d * g, by rw [hg, hd, ← hm', mul_assoc]⟩
  · obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.subset_span rfl))
    have hm' : e * b * c i = a * m.unop := by have := congrArg unop hm; simpa using this.symm
    exact ⟨m.unop * g, by rw [hg, hm', mul_assoc]⟩

/-- **Left serial ∧ left P-injective ∧ ACC on left annihilators ⟹ quasi-Frobenius.** -/
theorem P_19_of_P_89_left_of_P_77_left_of_P_95_left (h89 : P_89.left R) (h77 : P_77.left R)
    (h95 : P_95.left R) : P_19 R := by
  have hr77 : P_77.right R := P_77_right_of_P_77_left_of_P_95_left h77 h95
  have : IsArtinianRing Rᵐᵒᵖ := isArtinianRing_op_of_pInjective h89 h95
  have h20 : P_20 R := (P_20.symmetric_iff R).mpr (inferInstance : IsSemiprimaryRing Rᵐᵒᵖ)
  have : IsSemiprimaryRing R := h20
  have : IsArtinianRing R := P_63_left_of_P_77_left_of_P_20 ⟨h77, h20⟩
  obtain ⟨k, hk⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  obtain ⟨n, c, hc, hcl⟩ := FaithPage.exists_completeOrthogonalIdempotents_isLocalIdempotent R
    IsSemiprimaryRing.isSemisimpleRing fun x hx => ⟨k, by
      have := Ideal.pow_mem_pow hx k
      rwa [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at this⟩
  have hL : ∀ e : R, IsLocalIdempotent e → LChain e := fun e he => lchain_of_P_77_left h77 he
  have hRc : ∀ e : R, IsLocalIdempotent e → LChain (op e) := fun e he =>
    lchain_of_P_77_left (R := Rᵐᵒᵖ) hr77 (KaschCS.isLocalIdempotent_op he)
  have hLR : ∀ y : R, (∀ j ∈ Ring.jacobson R, j * y = 0) → ∀ j ∈ Ring.jacobson R, y * j = 0 :=
    fun y hy => mul_jacobson_eq_zero_of_jacobson_mul h95 hc.complete hcl hy
  have hRL : ∀ x : R, (∀ j ∈ Ring.jacobson R, x * j = 0) → ∀ j ∈ Ring.jacobson R, j * x = 0 :=
    fun x hx => jacobson_mul_eq_zero_of_mul_jacobson hc.complete hcl hL hRc hLR hx
  have hEQ : EQCond R := eqCond_of_chains' hc.complete hcl hRc hLR
  have hcop := BezoutPInjSerial.completeOrthogonalIdempotents_op hc
  have hRcop : ∀ ε : Rᵐᵒᵖ, IsLocalIdempotent ε → LChain (op ε) := fun ε hε =>
    lchain_of_P_77_left (R := Rᵐᵒᵖᵐᵒᵖ) (P_77.well_defined (RingEquiv.opOp R) h77)
      (KaschCS.isLocalIdempotent_op hε)
  have hLRop : ∀ y : Rᵐᵒᵖ, (∀ j ∈ Ring.jacobson Rᵐᵒᵖ, j * y = 0) →
      ∀ j ∈ Ring.jacobson Rᵐᵒᵖ, y * j = 0 := by
    intro y hy j hj
    have hJ : ∀ {w : Rᵐᵒᵖ}, w ∈ Ring.jacobson Rᵐᵒᵖ → w.unop ∈ Ring.jacobson R := fun hw =>
      TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by simpa using hw)
    have hy' : ∀ j ∈ Ring.jacobson R, y.unop * j = 0 := fun j' hj' => by
      have := hy (op j') (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj')
      exact op_injective (by simpa using this)
    exact unop_injective (by simpa using hRL _ hy' _ (hJ hj))
  have hEQop : EQCond Rᵐᵒᵖ := eqCond_of_chains' (R := Rᵐᵒᵖ) hcop.complete
    (fun i => KaschCS.isLocalIdempotent_op (hcl i)) hRcop hLRop
  exact P_19_of_eqCond hEQ hEQop

end SerialPInj

end DartLean
