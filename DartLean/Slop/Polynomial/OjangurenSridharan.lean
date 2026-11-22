module

public import DartLean.Slop.Matrix.ICMatrixPID

@[expose] public section

universe u

namespace DartLean

open P158

namespace Stafford

variable {S : Type u} [Ring S]

/-- `{w : Fin 2 → S | w 0 = 0} ≃ₗ S`, the second-coordinate identification. -/
def kerProjEquiv (S : Type u) [Ring S] :
    LinearMap.ker (LinearMap.proj (R := S) (φ := fun _ : Fin 2 => S) 0) ≃ₗ[S] S where
  toFun w := (w : Fin 2 → S) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := ⟨![0, t], rfl⟩
  left_inv := by
    rintro ⟨w, hw⟩
    have hw0 : w 0 = 0 := hw
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [hw0]
  right_inv _ := rfl

/-- **A non-cyclic kernel refutes internal cancellation for `S²`.**

Given `P Q : S` with `S = SQ + SP` (witnessed by `u * Q + v * P = 1`), the left `S`-module map
`φ : S² → S`, `w ↦ w 0 * Q + w 1 * P` is a split surjection, so `S² = ker φ ⊕ C` with `C ≅ S`.
Projecting to the second coordinate identifies `ker φ` with the left ideal
`L = {x | x * P ∈ S * Q}`.  If `L` is not principal — no `g ∈ L` has `L ⊆ S g` — then
`ker φ ≇ S`, and comparing the two decompositions `S² = ker φ ⊕ C = S ⊕ S` refutes `ICMod`. -/
theorem not_icMod_two (P Q u v : S) (huv : u * Q + v * P = 1)
    (hL : ∀ g : S, (∃ s : S, g * P = s * Q) →
        ∃ x t : S, x * P = t * Q ∧ ∀ c : S, x ≠ c * g) :
    ¬ ICMod S (Fin 2 → S) := by
  intro hIC
  -- The split surjection `φ : S² → S`.
  let φ : (Fin 2 → S) →ₗ[S] S :=
    { toFun := fun w => w 0 * Q + w 1 * P
      map_add' := by intro x y; simp only [Pi.add_apply, add_mul]; abel
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, mul_add] }
  let σ : S →ₗ[S] (Fin 2 → S) :=
    { toFun := fun t => ![t * u, t * v]
      map_add' := by intro x y; funext i; fin_cases i <;> simp [add_mul]
      map_smul' := by intro c x; funext i; fin_cases i <;> simp [mul_assoc]
      }
  have hφσ : ∀ t : S, φ (σ t) = t := by
    intro t
    change (![t * u, t * v] : Fin 2 → S) 0 * Q + (![t * u, t * v] : Fin 2 → S) 1 * P = t
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc,
      ← mul_add, huv, mul_one]
  have hσinj : Function.Injective σ := by
    intro x y h
    have := congrArg φ h
    rwa [hφσ, hφσ] at this
  have hφsurj : Function.Surjective φ := fun t => ⟨σ t, hφσ t⟩
  -- The two idempotents.
  let e : Module.End S (Fin 2 → S) := σ ∘ₗ φ
  have he : IsIdempotentElem e := by
    refine LinearMap.ext fun w => ?_
    change σ (φ (σ (φ w))) = σ (φ w)
    rw [hφσ]
  let π : (Fin 2 → S) →ₗ[S] S := LinearMap.proj 0
  let ι : S →ₗ[S] (Fin 2 → S) := LinearMap.single S (fun _ : Fin 2 => S) 0
  have hπι : ∀ t : S, π (ι t) = t := fun t => by simp [π, ι]
  have hιinj : Function.Injective ι := by
    intro x y h
    have := congrArg π h
    rwa [hπι, hπι] at this
  let e' : Module.End S (Fin 2 → S) := ι ∘ₗ π
  have he' : IsIdempotentElem e' := by
    refine LinearMap.ext fun w => ?_
    change ι (π (ι (π w))) = ι (π w)
    rw [hπι]
  have hrange : LinearMap.range e = LinearMap.range σ := by
    rw [show e = σ ∘ₗ φ from rfl, LinearMap.range_comp, LinearMap.range_eq_top.2 hφsurj,
      Submodule.map_top]
  have hker : LinearMap.ker e = LinearMap.ker φ := by
    rw [show e = σ ∘ₗ φ from rfl, LinearMap.ker_comp, LinearMap.ker_eq_bot.2 hσinj,
      Submodule.comap_bot]
  have hrange' : LinearMap.range e' = LinearMap.range ι := by
    rw [show e' = ι ∘ₗ π from rfl, LinearMap.range_comp,
      LinearMap.range_eq_top.2 (fun t => ⟨ι t, hπι t⟩), Submodule.map_top]
  have hker' : LinearMap.ker e' = LinearMap.ker π := by
    rw [show e' = ι ∘ₗ π from rfl, LinearMap.ker_comp, LinearMap.ker_eq_bot.2 hιinj,
      Submodule.comap_bot]
  -- `range e ≅ S ≅ range e'`.
  have hiso : Nonempty ((LinearMap.range e) ≃ₗ[S] (LinearMap.range e')) :=
    ⟨((LinearEquiv.ofEq _ _ hrange).trans
        ((LinearEquiv.ofInjective σ hσinj).symm.trans (LinearEquiv.ofInjective ι hιinj))).trans
      (LinearEquiv.ofEq _ _ hrange'.symm)⟩
  obtain ⟨ψ⟩ := hIC _ _ _ _ (LinearMap.IsIdempotentElem.isCompl he)
    (LinearMap.IsIdempotentElem.isCompl he') hiso
  -- Hence `ker φ ≅ S`, i.e. `ker φ` is a cyclic module.
  let E : S ≃ₗ[S] LinearMap.ker φ :=
    ((kerProjEquiv S).symm.trans
      ((LinearEquiv.ofEq _ _ hker'.symm).trans ψ.symm)).trans (LinearEquiv.ofEq _ _ hker)
  set gv : Fin 2 → S := (E 1 : Fin 2 → S) with hgv
  have hgvmem : gv ∈ LinearMap.ker φ := (E 1).property
  have hcyc : ∀ x : LinearMap.ker φ, ∃ c : S, (x : Fin 2 → S) = c • gv := by
    intro x
    refine ⟨E.symm x, ?_⟩
    have h1 : E (E.symm x) = (E.symm x) • E 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    have h2 : (x : Fin 2 → S) = ((E (E.symm x) : LinearMap.ker φ) : Fin 2 → S) := by
      rw [E.apply_symm_apply]
    rw [h2, h1]
    rfl
  -- `g := gv 1` lies in `L`.
  have hgL : ∃ s : S, gv 1 * P = s * Q := by
    refine ⟨-(gv 0), ?_⟩
    have h0 : gv 0 * Q + gv 1 * P = 0 := hgvmem
    rw [neg_mul, eq_neg_iff_add_eq_zero, add_comm]
    exact h0
  obtain ⟨x, t, hxt, hx⟩ := hL (gv 1) hgL
  -- `![-t, x]` lies in `ker φ`, so it is a multiple of `gv`, contradicting `hx`.
  have hmem : (![-t, x] : Fin 2 → S) ∈ LinearMap.ker φ := by
    change (![-t, x] : Fin 2 → S) 0 * Q + (![-t, x] : Fin 2 → S) 1 * P = 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, hxt, neg_add_cancel]
  obtain ⟨c, hc⟩ := hcyc ⟨_, hmem⟩
  exact hx c (by simpa using congrFun hc 1)

end Stafford

/-! ### The Ojanguren–Sridharan ideal over `D[X][Y]`

Throughout, `D` is a division ring containing a "quaternion pair" `a, b`: `a² = b² = -1`,
`ab = -ba` and `ab ≠ ba`.  Write `A = D[X]`, `S = A[Y]`, and set

* `p = X + C a ∈ A`, `P = C p ∈ S`, `Q = Y + C (C b) ∈ S`.

Then `S = SQ + SP` and the left ideal `L = {x | x * P ∈ S * Q}` is not principal.
-/

section OS

open Polynomial

variable {R : Type*} [Ring R] {a b : R}

/-- `(X - C a) * (X + C a) = X² + 1` when `a² = -1`. -/
theorem pm_mul_pp (ha : a * a = -1) :
    (X - C a) * (X + C a) = (X ^ 2 + 1 : R[X]) := by
  have hx : (X : R[X]) * C a = C a * X := X_mul
  calc (X - C a) * (X + C a)
      = X * X + (X * C a - C a * X) - C a * C a := by noncomm_ring
    _ = X ^ 2 + 1 := by rw [hx, sub_self, ← C_mul, ha]; simp [sq]

/-- `(X + C a) * (X - C a) = X² + 1` when `a² = -1`. -/
theorem pp_mul_pm (ha : a * a = -1) :
    (X + C a) * (X - C a) = (X ^ 2 + 1 : R[X]) := by
  have hx : (X : R[X]) * C a = C a * X := X_mul
  calc (X + C a) * (X - C a)
      = X * X - (X * C a - C a * X) - C a * C a := by noncomm_ring
    _ = X ^ 2 + 1 := by rw [hx, sub_self, ← C_mul, ha]; simp [sq]

/-- `(X + C a) * C b = C b * (X - C a)` when `ab = -ba`. -/
theorem pp_mul_C (hab : a * b = -(b * a)) :
    (X + C a) * C b = C b * (X - C a : R[X]) := by
  have hx : (X : R[X]) * C b = C b * X := X_mul
  rw [add_mul, mul_sub, hx, ← C_mul, ← C_mul, hab, map_neg, sub_eq_add_neg]

/-- `(X² + 1)` is central in `R[X]`. -/
theorem Xsq_add_one_mul_C (r : R) : (X ^ 2 + 1 : R[X]) * C r = C r * (X ^ 2 + 1) := by
  rw [add_mul, mul_add, X_pow_mul, one_mul, mul_one]

/-- Comparing the two coefficients of a linear polynomial. -/
theorem linear_inj {u v u' v' : R} (h : C u * X + C v = (C u' * X + C v' : R[X])) :
    u = u' ∧ v = v' := by
  constructor
  · simpa using congrArg (fun z => z.coeff 1) h
  · simpa using congrArg (fun z => z.coeff 0) h

variable (a b)

/-- Stafford's non-unit `p = X + C a ∈ R[X]`. -/
noncomputable def osp : R[X] := X + C a

/-- `P = C p ∈ Polynomial (Polynomial R)`. -/
noncomputable def osP : Polynomial (Polynomial R) := C (osp a)

/-- `Q = Y + C (C b) ∈ Polynomial (Polynomial R)`. -/
noncomputable def osQ : Polynomial (Polynomial R) := X + C (C b)

variable {a b}

theorem osp_ne_zero [Nontrivial R] : osp a ≠ 0 := fun h => by
  have := natDegree_X_add_C (R := R) a
  rw [show (X + C a : R[X]) = osp a from rfl, h] at this
  simp at this

theorem osP_ne_zero [Nontrivial R] : osP a ≠ 0 := fun h => by
  exact osp_ne_zero (by simpa [osP] using h)

theorem natDegree_osP : (osP a).natDegree = 0 := natDegree_C _

theorem natDegree_osQ [Nontrivial R] : (osQ b).natDegree = 1 := natDegree_X_add_C _

/-- `P * Q - Q * P = C (C (ab - ba))`: the whole construction runs on this commutator. -/
theorem osP_mul_osQ_sub : osP a * osQ b - osQ b * osP a = C (C (a * b - b * a)) := by
  have key : osp a * C b - C b * osp a = C (a * b - b * a) := by
    simp only [osp, add_mul, mul_add, X_mul, ← C_mul, map_sub]
    abel
  have h : osP a * osQ b - osQ b * osP a = C (osp a * C b - C b * osp a) := by
    simp only [osP, osQ, mul_add, add_mul, X_mul, ← C_mul, map_sub]
    abel
  rw [h, key]

/-- Stafford's monic degree-two element of `L`: `Y² + 1`. -/
theorem osv1_mem (hb : b * b = -1) :
    (X ^ 2 + 1 : Polynomial (Polynomial R)) * osP a = (osP a * (X - C (C b))) * osQ b := by
  have hCb : (C b : R[X]) * C b = -1 := by rw [← C_mul, hb, map_neg, map_one]
  have h1 : (X - C (C b)) * (X + C (C b)) = (X ^ 2 + 1 : Polynomial (Polynomial R)) := pm_mul_pp hCb
  rw [osQ, mul_assoc, h1, osP, Xsq_add_one_mul_C]

/-- The key identity behind Stafford's degree-one element of `L`. -/
theorem osc_key (ha : a * a = -1) (hb : b * b = -1) (hab : a * b = -(b * a)) :
    (X - C a) * osp a = (-(osp a * C b)) * osp a * C b := by
  have h1 : osp a * C b = C b * (X - C a) := pp_mul_C hab
  have h2 : (X - C a) * osp a = (X ^ 2 + 1 : R[X]) := pm_mul_pp ha
  have h3 : (C b : R[X]) * C b = -1 := by rw [← C_mul, hb, map_neg, map_one]
  symm
  calc (-(osp a * C b)) * osp a * C b
      = -(osp a * C b * (osp a * C b)) := by noncomm_ring
    _ = -(C b * ((X - C a) * osp a) * C b) := by nth_rewrite 1 [h1]; noncomm_ring
    _ = -(C b * C b * (X ^ 2 + 1)) := by
          rw [h2, mul_assoc, Xsq_add_one_mul_C, ← mul_assoc]
    _ = (X ^ 2 + 1 : R[X]) := by rw [h3]; noncomm_ring
    _ = (X - C a) * osp a := h2.symm

/-- Stafford's degree-one element of `L`: `C c₁ * Y + C c₀` with `c₁ = -(p * C b)`,
`c₀ = X - C a`. -/
theorem osv2_mem (ha : a * a = -1) (hb : b * b = -1) (hab : a * b = -(b * a)) :
    (C (-(osp a * C b)) * X + C (X - C a) : Polynomial (Polynomial R)) * osP a
      = C ((-(osp a * C b)) * osp a) * osQ b := by
  have key := osc_key ha hb hab
  have hL : (C (-(osp a * C b)) * X + C (X - C a) : Polynomial (Polynomial R)) * osP a
      = C ((-(osp a * C b)) * osp a) * X + C ((X - C a) * osp a) := by
    rw [osP, add_mul, mul_assoc, X_mul, ← mul_assoc, ← C_mul, ← C_mul]
  have hR : C ((-(osp a * C b)) * osp a) * osQ b
      = C ((-(osp a * C b)) * osp a) * X + C ((-(osp a * C b)) * osp a * C b) := by
    rw [osQ, mul_add, ← C_mul]
  rw [hL, hR, key]

theorem osQ_ne_zero [Nontrivial R] : osQ b ≠ 0 := X_add_C_ne_zero _

theorem natDegree_osp [Nontrivial R] : (osp a).natDegree = 1 := natDegree_X_add_C _

end OS

section OSDivisionRing

open Polynomial

variable {D : Type u} [DivisionRing D] {a b : D}

/-- **Stafford's condition `(*)`**: `S = S·Q + S·P` for `S = D[X][Y]`, witnessed by the
commutator `PQ - QP = C (C (ab - ba))` being a unit. -/
theorem os_split (hne : a * b ≠ b * a) :
    ∃ u v : Polynomial (Polynomial D), u * osQ b + v * osP a = 1 := by
  have hγ : a * b - b * a ≠ 0 := sub_ne_zero.2 hne
  have key : ∀ x y z : Polynomial (Polynomial D),
      z * x * y + -(z * y) * x = z * (x * y - y * x) := by
    intro x y z
    have h1 : (-(z * y)) * x = -(z * (y * x)) := by
      rw [neg_mul (α := Polynomial (Polynomial D)), mul_assoc]
    rw [h1, mul_sub, mul_assoc, sub_eq_add_neg]
  refine ⟨C (C (a * b - b * a)⁻¹) * osP a, -(C (C (a * b - b * a)⁻¹) * osQ b), ?_⟩
  rw [key, osP_mul_osQ_sub, ← C_mul, ← C_mul, inv_mul_cancel₀ hγ, map_one, map_one]

/-- **The Ojanguren–Sridharan left ideal is not principal.**

`L = {x | x * P ∈ S * Q}` contains the monic degree-two element `Y² + 1` and the degree-one
element `C c₁ * Y + C (X - C a)` with `c₁ = -(p * C b)`.  If `L ⊆ S g` for some `g ∈ L`, the
first forces `g`'s leading coefficient to have `X`-degree `0` and the second forces
`deg_Y g = 1`; writing `g = C λ * Y + C μ`, membership `g ∈ L` then reads `μ p = λ p (C b)`,
which after comparing coefficients gives `ba = ab`, contradicting `hne`.

This is J. T. Stafford, *Stably free, projective right ideals*, Compositio Math. **54** (1985)
63–78, Theorem 1.2 and Corollary 1.5 (with the explicit generators of §3(ii)), stated on the
left. -/
theorem os_not_principal (ha : a * a = -1) (hb : b * b = -1) (hab : a * b = -(b * a))
    (hne : a * b ≠ b * a) (g : Polynomial (Polynomial D))
    (hg : ∃ s, g * osP a = s * osQ b) :
    ∃ x t : Polynomial (Polynomial D), x * osP a = t * osQ b ∧ ∀ c, x ≠ c * g := by
  obtain ⟨s, hs⟩ := hg
  have hv1 : (X ^ 2 + 1 : Polynomial (Polynomial D)) * osP a
      = (osP a * (X - C (C b))) * osQ b := osv1_mem (a := a) hb
  have hv2 : (C (-(osp a * C b)) * X + C (X - C a) : Polynomial (Polynomial D)) * osP a
      = C ((-(osp a * C b)) * osp a) * osQ b := osv2_mem ha hb hab
  by_cases h1 : ∀ c, (X ^ 2 + 1 : Polynomial (Polynomial D)) ≠ c * g
  · exact ⟨_, _, hv1, h1⟩
  by_cases h2 : ∀ c, (C (-(osp a * C b)) * X + C (X - C a) : Polynomial (Polynomial D)) ≠ c * g
  · exact ⟨_, _, hv2, h2⟩
  exfalso
  simp only [not_forall, not_not] at h1 h2
  obtain ⟨d1, hd1⟩ := h1
  obtain ⟨d2, hd2⟩ := h2
  -- Basic nonvanishing.
  have hb0 : b ≠ 0 := by
    intro h; rw [h, mul_zero] at hb; exact one_ne_zero (neg_eq_zero.1 hb.symm)
  have hp0 : osp a ≠ 0 := X_add_C_ne_zero _
  have hP0 : osP a ≠ 0 := fun h => hp0 (by simpa [osP] using h)
  have hQ0 : osQ b ≠ 0 := X_add_C_ne_zero _
  have hc10 : (-(osp a * C b) : Polynomial D) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero hp0 (C_ne_zero.2 hb0))
  have hv1deg : (X ^ 2 + 1 : Polynomial (Polynomial D)).natDegree = 2 := by
    rw [show (1 : Polynomial (Polynomial D)) = C 1 from (map_one C).symm, natDegree_X_pow_add_C]
  have hv1lc : (X ^ 2 + 1 : Polynomial (Polynomial D)).leadingCoeff = 1 := by
    rw [show (1 : Polynomial (Polynomial D)) = C 1 from (map_one C).symm,
      leadingCoeff_X_pow_add_C (by norm_num)]
  have hv1ne : (X ^ 2 + 1 : Polynomial (Polynomial D)) ≠ 0 := fun h => by
    rw [h] at hv1deg; simp at hv1deg
  have hv2deg : (C (-(osp a * C b)) * X + C (X - C a) : Polynomial (Polynomial D)).natDegree = 1 :=
    natDegree_linear hc10
  have hv2ne : (C (-(osp a * C b)) * X + C (X - C a) : Polynomial (Polynomial D)) ≠ 0 := fun h => by
    rw [h] at hv2deg; simp at hv2deg
  have hg0 : g ≠ 0 := by intro h; rw [h, mul_zero] at hd1; exact hv1ne hd1
  have hd10 : d1 ≠ 0 := by intro h; rw [h, zero_mul] at hd1; exact hv1ne hd1
  have hd20 : d2 ≠ 0 := by intro h; rw [h, zero_mul] at hd2; exact hv2ne hd2
  have hs0 : s ≠ 0 := by
    intro h; rw [h, zero_mul] at hs; exact mul_ne_zero hg0 hP0 hs
  -- Degrees.
  have hdegg : g.natDegree = s.natDegree + 1 := by
    have e1 : (g * osP a).natDegree = g.natDegree := by
      rw [natDegree_mul hg0 hP0, natDegree_osP, add_zero]
    rw [hs, natDegree_mul hs0 hQ0, natDegree_osQ] at e1
    omega
  have e2 : d2.natDegree + g.natDegree = 1 := by
    rw [hd2, natDegree_mul hd20 hg0] at hv2deg; exact hv2deg
  have hgdeg : g.natDegree = 1 := by omega
  have hsdeg : s.natDegree = 0 := by omega
  have hd1deg : d1.natDegree = 1 := by
    rw [hd1, natDegree_mul hd10 hg0, hgdeg] at hv1deg; omega
  -- The leading coefficient of `g` has `X`-degree zero.
  have hlc : d1.leadingCoeff * g.leadingCoeff = 1 := by
    rw [hd1, leadingCoeff_mul] at hv1lc; exact hv1lc
  have hlcg0 : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg0
  have hlcd0 : d1.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hd10
  have hlcdeg : g.leadingCoeff.natDegree = 0 := by
    have h := natDegree_mul hlcd0 hlcg0
    rw [hlc, natDegree_one] at h
    omega
  obtain ⟨lam, hlam⟩ := natDegree_eq_zero.1 hlcdeg
  have hlam0 : lam ≠ 0 := by
    intro h; rw [h, map_zero] at hlam; exact hlcg0 hlam.symm
  -- `g = C λ * Y + C μ` and `s = C d`.
  have hgform : g = C g.leadingCoeff * X + C (g.coeff 0) := by
    have h := eq_X_add_C_of_natDegree_le_one (p := g) (le_of_eq hgdeg)
    rwa [show g.coeff 1 = g.leadingCoeff by rw [leadingCoeff, hgdeg]] at h
  obtain ⟨d, hd⟩ := natDegree_eq_zero.1 hsdeg
  -- Compare the two sides of `g * P = s * Q` coefficientwise.
  have hLHS : g * osP a
      = C (g.leadingCoeff * osp a) * X + C (g.coeff 0 * osp a) := by
    conv_lhs => rw [hgform]
    rw [osP, add_mul, mul_assoc, X_mul, ← mul_assoc, ← C_mul, ← C_mul]
  have hRHS : s * osQ b = C d * X + C (d * C b) := by
    conv_lhs => rw [← hd]
    rw [osQ, mul_add, ← C_mul]
  rw [hLHS, hRHS] at hs
  obtain ⟨he1, he2⟩ := linear_inj hs
  rw [← he1, ← hlam] at he2
  -- `he2 : μ * p = C λ * p * C b`; the degree count forces `μ` to be a constant.
  have hR2 : C lam * osp a * C b = C (lam * b) * X + C (lam * a * b) := by
    rw [osp, mul_add, ← C_mul, add_mul, mul_assoc, X_mul, ← mul_assoc, ← C_mul, ← C_mul]
  have hlamb : lam * b ≠ 0 := mul_ne_zero hlam0 hb0
  have hmu0 : g.coeff 0 ≠ 0 := by
    intro h
    rw [h, zero_mul] at he2
    rw [hR2] at he2
    have := natDegree_linear (a := lam * b) (b := lam * a * b) hlamb
    rw [← he2] at this
    simp at this
  have hmudeg : (g.coeff 0).natDegree = 0 := by
    have h := natDegree_mul hmu0 hp0
    rw [he2, hR2, natDegree_linear hlamb, natDegree_osp] at h
    omega
  obtain ⟨mu, hmu⟩ := natDegree_eq_zero.1 hmudeg
  rw [← hmu, hR2, osp, mul_add, ← C_mul] at he2
  obtain ⟨f1, f2⟩ := linear_inj he2
  have hfin : lam * (b * a) = lam * (a * b) := by
    rw [← mul_assoc, ← f1, f2, mul_assoc]
  exact hne (mul_left_cancel₀ hlam0 hfin).symm

/-- **`D[X][Y]²` is not internally cancellable** for a division ring `D` containing a
quaternion pair `a, b` (Ojanguren–Sridharan). -/
theorem not_icMod_polynomial₂ (ha : a * a = -1) (hb : b * b = -1) (hab : a * b = -(b * a))
    (hne : a * b ≠ b * a) :
    ¬ ICMod (Polynomial (Polynomial D)) (Fin 2 → Polynomial (Polynomial D)) := by
  obtain ⟨u, v, huv⟩ := os_split (a := a) hne
  exact Stafford.not_icMod_two (osP a) (osQ b) u v huv (os_not_principal ha hb hab hne)

/-- **`M₂(D[X, Y])` is not an IC ring** — Khurana–Lam, *Rings with internal cancellation*,
J. Algebra **284** (2005), Proposition 5.10. -/
theorem not_ic_matrix_polynomial₂ (ha : a * a = -1) (hb : b * b = -1) (hab : a * b = -(b * a))
    (hne : a * b ≠ b * a) :
    ¬ IC (Matrix (Fin 2) (Fin 2) (Polynomial (Polynomial D))) := fun h =>
  not_icMod_polynomial₂ ha hb hab hne ((ic_matrix_iff_icMod 2).1 h)

end OSDivisionRing

end DartLean
