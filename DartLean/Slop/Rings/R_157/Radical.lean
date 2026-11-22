module

public import DartLean.Slop.MonoidAlgebra.GroupAlgebraFun
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Rings.R_157.Def
public import DartLean.Slop.Rings.R_157.Top

@[expose] public section

/-! # The Jacobson radical of `𝔽₂[S₄]`

`S₄` acts on `V = {v ∈ 𝔽₂⁴ : ∑ vᵢ = 0} / ⟨(1,1,1,1)⟩ ≅ 𝔽₂²`; this is the natural representation
of `S₄ ↠ S₃ ≅ GL₂(𝔽₂)` (the kernel is the Klein group `V₄`).  Together with the augmentation it
gives an algebra map

`ρ = (aug, ψ) : 𝔽₂[S₄] → 𝔽₂ × M₂(𝔽₂)`

onto a semisimple ring, and **`J(𝔽₂[S₄]) = ker ρ`**:

* `J ≤ ker ρ`: `ρ` is surjective and the target has zero Jacobson radical;
* `ker ρ ≤ J`: `ker ρ` is generated as a left ideal by `u₁ = 1 + (01)(23)`, `u₂ = 1 + (02)(13)`
  and `w = ∑_{τ ∈ S₃} τ` (`S₃` the stabilizer of `3`), and every word of length `4` in these
  vanishes (a `decide` on coefficient vectors), so `(ker ρ)⁴ = 0`.

The generation step: every `σ ∈ S₄` is `τ v` (and `v' τ`) with `τ ∈ S₃`, `v ∈ V₄`, and
`σ - τ = τ (v - 1)` lies in the left ideal of `u₁, u₂`.  So every `x` is, modulo that ideal, an
`𝔽₂`-combination of `S₃`; the six vectors `ρ(τ) = (1, ψ τ)` satisfy exactly one relation (their
sum), so if `ρ x = 0` that combination is `0` or `w`. -/

namespace DartLean

namespace R_157.Rad

open Equiv MonoidAlgebra

/-- `S₄`. -/
abbrev S4 := Equiv.Perm (Fin 4)

/-- The double transposition `(0 1)(2 3)`. -/
def v1 : S4 := swap 0 1 * swap 2 3

/-- The double transposition `(0 2)(1 3)`. -/
def v2 : S4 := swap 0 2 * swap 1 3

/-- The Klein four-group `V₄ = {1, v₁, v₂, v₁v₂}`. -/
def V4l : List S4 := [1, v1, v2, v1 * v2]

/-- The stabilizer `S₃` of `3`. -/
def tau : Fin 6 → S4 := ![1, swap 0 1, swap 0 2, swap 1 2, swap 0 1 * swap 1 2,
  swap 1 2 * swap 0 1]

/-- The coordinates of the class of `e_a + e_b` in `V`, in the basis `[e₀ + e₁], [e₀ + e₂]`
(the three pairings of `{0,1,2,3}` give the three nonzero vectors). -/
def pc (a b : Fin 4) : Fin 2 → ZMod 2 := fun k =>
  if a.val + b.val = 1 ∨ a.val + b.val = 5 then (if k = 0 then 1 else 0)
  else if a.val + b.val = 2 ∨ a.val + b.val = 4 then (if k = 0 then 0 else 1) else 1

/-- The matrix of `σ` acting on `V`. -/
def psiMat (σ : S4) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j => pc (σ 0) (σ (if j = 0 then 1 else 2)) i

theorem psiMat_one : psiMat 1 = 1 := by decide

private theorem psiMat_swap_mul : ∀ i : Fin 3, ∀ ρ : S4,
    psiMat (swap i.castSucc i.succ * ρ) = psiMat (swap i.castSucc i.succ) * psiMat ρ := by
  decide +kernel

/-- Checked on the adjacent transpositions, which generate `S₄` as a monoid. -/
theorem psiMat_mul : ∀ σ τ : S4, psiMat (σ * τ) = psiMat σ * psiMat τ := by
  intro σ τ
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin 3 => swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction_left with
  | one => rw [one_mul, psiMat_one, one_mul]
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    rw [mul_assoc, psiMat_swap_mul, psiMat_swap_mul, ih, mul_assoc]

/-- `S₄ → GL₂(𝔽₂) ⊆ M₂(𝔽₂)`. -/
def psiHom : S4 →* Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun := psiMat
  map_one' := psiMat_one
  map_mul' := psiMat_mul

/-- The augmentation `𝔽₂[S₄] → 𝔽₂`. -/
noncomputable def augA : R_157 →ₐ[ZMod 2] ZMod 2 := MonoidAlgebra.lift (ZMod 2) (ZMod 2) S4 1

/-- The `2`-dimensional representation `𝔽₂[S₄] → M₂(𝔽₂)`. -/
noncomputable def psiA : R_157 →ₐ[ZMod 2] Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  MonoidAlgebra.lift (ZMod 2) _ S4 psiHom

/-- `ρ = (aug, ψ) : 𝔽₂[S₄] → 𝔽₂ × M₂(𝔽₂)`. -/
noncomputable def rho : R_157 →ₐ[ZMod 2] ZMod 2 × Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  augA.prod psiA

/-- The group element `σ` in `𝔽₂[S₄]`. -/
noncomputable def dg (σ : S4) : R_157 := MonoidAlgebra.single σ 1

theorem rho_dg (σ : S4) : rho (dg σ) = ((1 : ZMod 2), psiMat σ) := by
  change (MonoidAlgebra.lift (ZMod 2) (ZMod 2) S4 1 (MonoidAlgebra.single σ 1),
    MonoidAlgebra.lift (ZMod 2) _ S4 psiHom (MonoidAlgebra.single σ 1)) = _
  rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, one_smul, one_smul]
  rfl

theorem rho_eq_zero_iff (x : R_157) : rho x = 0 ↔ augA x = 0 ∧ psiA x = 0 := by
  simp [rho, Prod.ext_iff]

theorem dg_mul (σ τ : S4) : dg σ * dg τ = dg (σ * τ) := by
  rw [dg, dg, dg, MonoidAlgebra.single_mul_single, one_mul]

theorem dg_one : dg 1 = 1 := rfl

/-- `w = ∑_{τ ∈ S₃} τ`. -/
noncomputable def wElt : R_157 := ∑ i, dg (tau i)

/-- The three left-ideal generators of `J(𝔽₂[S₄])`: `1 + (01)(23)`, `1 + (02)(13)` and
`∑_{τ ∈ S₃} τ`. -/
noncomputable def gen : Fin 3 → R_157
  | 0 => 1 + dg v1
  | 1 => 1 + dg v2
  | 2 => wElt

theorem gen_zero : gen 0 = 1 + dg v1 := rfl
theorem gen_one : gen 1 = 1 + dg v2 := rfl
theorem gen_two : gen 2 = wElt := rfl

theorem rho_gen (i : Fin 3) : rho (gen i) = 0 := by
  fin_cases i
  · change rho (1 + dg v1) = 0
    rw [map_add, map_one, rho_dg]; decide
  · change rho (1 + dg v2) = 0
    rw [map_add, map_one, rho_dg]; decide
  · change rho wElt = 0
    rw [wElt, map_sum]
    simp only [rho_dg]
    decide

/-! ### Words of length four vanish -/

/-- The support of each generator, each element `s` paired with the table of right translation
`k ↦ index of (enum k) * s⁻¹` in the enumeration `allL` of `S₄` below. -/
def suppT : Fin 3 → List (S4 × List ℕ)
  | 0 => [(1,
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]),
    (v1,
      [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22])]
  | 1 => [(1,
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]),
    (v2,
      [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13, 18, 19, 16, 17, 22, 23, 20, 21])]
  | 2 => [(tau 0,
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]),
    (tau 1,
      [4, 5, 7, 6, 0, 1, 3, 2, 16, 17, 19, 18, 20, 21, 23, 22, 8, 9, 11, 10, 12, 13, 15, 14]),
    (tau 2,
      [8, 11, 10, 9, 20, 23, 22, 21, 0, 3, 2, 1, 16, 19, 18, 17, 12, 15, 14, 13, 4, 7, 6, 5]),
    (tau 3,
      [12, 14, 13, 15, 16, 18, 17, 19, 20, 22, 21, 23, 0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11]),
    (tau 4,
      [20, 23, 21, 22, 8, 11, 9, 10, 12, 15, 13, 14, 4, 7, 5, 6, 0, 3, 1, 2, 16, 19, 17, 18]),
    (tau 5,
      [16, 18, 19, 17, 12, 14, 15, 13, 4, 6, 7, 5, 8, 10, 11, 9, 20, 22, 23, 21, 0, 2, 3, 1])]

/-- An enumeration of `S₄` as `S₃ · V₄`. -/
def allL : List S4 := (List.ofFn tau).flatMap fun t => V4l.map (t * ·)

/-- The `k`-th element of `allL`. -/
def enumN (k : ℕ) : S4 := allL.getD k 1

theorem suppT_tab : ∀ b : Fin 3, ∀ p ∈ suppT b, ∀ k ∈ List.range 24,
    enumN (p.2.getD k 0) = enumN k * p.1⁻¹ ∧ p.2.getD k 0 < 24 := by decide

theorem enumN_eq_one : ∀ k ∈ List.range 24, (enumN k = 1 ↔ k = 0) := by decide

theorem enumN_surj : ∀ g : S4, ∃ k ∈ List.range 24, enumN k = g := by decide

theorem gen_eq_sum (b : Fin 3) : gen b = ((suppT b).map fun p => dg p.1).sum := by
  fin_cases b
  · change 1 + dg v1 = dg 1 + (dg v1 + 0); rw [add_zero, dg_one]
  · change 1 + dg v2 = dg 1 + (dg v2 + 0); rw [add_zero, dg_one]
  · change wElt = _
    simp [wElt, suppT, Fin.sum_univ_six, add_assoc]

/-- The coefficient vector (in the enumeration `allL`) of a word in the generators, computed as
a list so that the kernel shares the intermediate vectors. -/
def vecN : List (Fin 3) → List (ZMod 2)
  | [] => (List.range 24).map fun k => if k = 0 then 1 else 0
  | b :: l => (List.range 24).map fun k =>
      ((suppT b).map fun p => (vecN l).getD (p.2.getD k 0) 0).sum

theorem coeff_mul_listSum (x : R_157) (L : List (S4 × List ℕ)) (g : S4) :
    (x * (L.map fun p => dg p.1).sum).coeff g = (L.map fun p => x.coeff (g * p.1⁻¹)).sum := by
  induction L with
  | nil => simp
  | cons s L ih =>
    rw [List.map_cons, List.sum_cons, mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      dg, MonoidAlgebra.coeff_mul_single_apply, mul_one, List.map_cons, List.sum_cons]

theorem getD_range_map (f : ℕ → ZMod 2) {k : ℕ} (hk : k < 24) :
    ((List.range 24).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem coeff_genWord (l : List (Fin 3)) {k : ℕ} (hk : k < 24) :
    (genWord gen l).coeff (enumN k) = (vecN l).getD k 0 := by
  induction l generalizing k with
  | nil =>
    rw [vecN, getD_range_map _ hk]
    have h1 : genWord gen ([] : List (Fin 3)) = dg 1 := rfl
    have h := (eq_comm.trans (enumN_eq_one k (List.mem_range.mpr hk)) : 1 = enumN k ↔ k = 0)
    rw [h1, dg, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [h]
  | cons b l ih =>
    rw [vecN, getD_range_map _ hk, genWord, gen_eq_sum, coeff_mul_listSum]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨h1, h2⟩ := suppT_tab b p hp k (List.mem_range.mpr hk)
    rw [← h1, ih h2]

/-- One step of `vecN`, on an explicit vector. -/
private def stepN (b : Fin 3) (v : List (ZMod 2)) : List (ZMod 2) :=
  (List.range 24).map fun k => ((suppT b).map fun p => v.getD (p.2.getD k 0) 0).sum

private theorem vecN_cons (b : Fin 3) (l : List (Fin 3)) : vecN (b :: l) = stepN b (vecN l) :=
  rfl

/-- The coefficient vectors of the words of length `1`. -/
private def lvl1 : List (List (ZMod 2)) := [
  [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The coefficient vectors of the words of length `2`. -/
private def lvl2 : List (List (ZMod 2)) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0],
  [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1],
  [1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
  [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The coefficient vectors of the words of length `3`. -/
private def lvl3 : List (List (ZMod 2)) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

private theorem lvl1_spec : ∀ b : Fin 3, vecN [b] ∈ lvl1 := by decide +kernel

private theorem lvl2_spec : ∀ v ∈ lvl1, ∀ b : Fin 3, stepN b v ∈ lvl2 := by decide +kernel

private theorem lvl3_spec : ∀ v ∈ lvl2, ∀ b : Fin 3, stepN b v ∈ lvl3 := by decide +kernel

private theorem lvl4_spec : ∀ v ∈ lvl3, ∀ b : Fin 3, stepN b v = List.replicate 24 0 := by
  decide +kernel

/-- Words of length `4` have zero coefficient vector, computed level by level through the
(few) distinct vectors of words of length `1`, `2`, `3`, so that the kernel works on explicit
vectors. -/
theorem vecN_four : ∀ b₁ b₂ b₃ b₄ : Fin 3, vecN [b₁, b₂, b₃, b₄] = List.replicate 24 0 := by
  intro b₁ b₂ b₃ b₄
  rw [vecN_cons, vecN_cons, vecN_cons]
  exact lvl4_spec _ (lvl3_spec _ (lvl2_spec _ (lvl1_spec b₄) b₃) b₂) b₁

theorem genWord_four (l : List (Fin 3)) (hl : l.length = 4) : genWord gen l = 0 := by
  match l, hl with
  | [b₁, b₂, b₃, b₄], _ =>
    refine GroupAlgebraFun.ext_coeff fun g => ?_
    obtain ⟨k, hk, rfl⟩ := enumN_surj g
    have hk' := List.mem_range.mp hk
    rw [coeff_genWord _ hk', vecN_four]
    interval_cases k <;> rfl

/-! ### Generation of `ker ρ` -/

theorem exists_left : ∀ σ : S4, ∃ i : Fin 6, ∃ v ∈ V4l, σ = tau i * v := by decide

theorem exists_right : ∀ σ : S4, ∃ i : Fin 6, ∃ v ∈ V4l, σ = v * tau i := by decide

/-- The six vectors `ρ(τ)`, `τ ∈ S₃`, satisfy only the relation "all of them". -/
theorem rel_const : ∀ c : Fin 6 → ZMod 2,
    ∑ i, c i • ((1 : ZMod 2), psiMat (tau i)) = 0 → ∀ i, c i = c 0 := by decide

theorem dg_sub_one_left (P : R_157 → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ r a, P a → P (r * a)) (hgen : ∀ i, P (gen i)) : ∀ v ∈ V4l, P (dg v - 1) := by
  have h1 : P (dg v1 - 1) := by
    have : dg v1 - 1 = gen 0 - (1 + 1) := by rw [gen_zero]; abel
    rw [this, one_add_one_eq_two, DartLean.R_157.two_eq_zero, sub_zero]; exact hgen 0
  have h2 : P (dg v2 - 1) := by
    have : dg v2 - 1 = gen 1 - (1 + 1) := by rw [gen_one]; abel
    rw [this, one_add_one_eq_two, DartLean.R_157.two_eq_zero, sub_zero]; exact hgen 1
  intro v hv
  simp only [V4l, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · rw [dg_one, sub_self]; exact h0
  · exact h1
  · exact h2
  · have : dg (v1 * v2) - 1 = dg v1 * (dg v2 - 1) + (dg v1 - 1) := by
      rw [← dg_mul]; noncomm_ring
    rw [this]; exact hadd _ _ (hmul _ _ h2) h1

theorem dg_sub_one_right (P : R_157 → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ r a, P a → P (a * r)) (hgen : ∀ i, P (gen i)) : ∀ v ∈ V4l, P (dg v - 1) := by
  have h1 : P (dg v1 - 1) := by
    have : dg v1 - 1 = gen 0 - (1 + 1) := by rw [gen_zero]; abel
    rw [this, one_add_one_eq_two, DartLean.R_157.two_eq_zero, sub_zero]; exact hgen 0
  have h2 : P (dg v2 - 1) := by
    have : dg v2 - 1 = gen 1 - (1 + 1) := by rw [gen_one]; abel
    rw [this, one_add_one_eq_two, DartLean.R_157.two_eq_zero, sub_zero]; exact hgen 1
  intro v hv
  simp only [V4l, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · rw [dg_one, sub_self]; exact h0
  · exact h1
  · exact h2
  · have : dg (v1 * v2) - 1 = (dg v1 - 1) * dg v2 + (dg v2 - 1) := by
      rw [← dg_mul]; noncomm_ring
    rw [this]; exact hadd _ _ (hmul _ _ h1) h2

/-- The reduction step shared by both sides: if `P` is closed under `+` and `𝔽₂`-scaling and
every group element is congruent modulo `P` to an element of `S₃`, then every `x` is congruent
modulo `P` to an `𝔽₂`-combination of `S₃`. -/
theorem exists_reduce (P : R_157 → Prop) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : ZMod 2) a, P a → P (r • a))
    (hsingle : ∀ σ : S4, ∃ i : Fin 6, P (dg σ - dg (tau i))) (x : R_157) :
    ∃ c : Fin 6 → ZMod 2, P (x - ∑ i, c i • dg (tau i)) := by
  induction x using MonoidAlgebra.induction_on with
  | of σ =>
    obtain ⟨i, hi⟩ := hsingle σ
    refine ⟨Pi.single i 1, ?_⟩
    have : ∑ j, (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2) j • dg (tau j) = dg (tau i) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_smul]
    rw [this]
    exact hi
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨c + d, ?_⟩
    convert hadd _ _ hc hd using 1
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact (sub_add_sub_comm _ _ _ _).symm
  | smul r x hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨r • c, ?_⟩
    convert hsmul r _ hc using 1
    simp only [Pi.smul_apply, smul_sub, Finset.smul_sum, smul_smul, smul_eq_mul]

/-- Finishing step: with `ρ x = 0`, the `S₃`-combination is `0` or `w`. -/
theorem of_reduce (P : R_157 → Prop) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : ZMod 2) a, P a → P (r • a)) (hw : P wElt)
    (hker : ∀ a, P a → rho a = 0)
    (x : R_157) (hx : rho x = 0) (c : Fin 6 → ZMod 2) (hc : P (x - ∑ i, c i • dg (tau i))) :
    P x := by
  have hy : rho (∑ i, c i • dg (tau i)) = 0 := by
    have h1 := hker _ hc
    rw [map_sub, hx, zero_sub, neg_eq_zero] at h1
    exact h1
  rw [map_sum] at hy
  simp only [map_smul, rho_dg] at hy
  have hconst := rel_const c hy
  have hyw : ∑ i, c i • dg (tau i) = c 0 • wElt := by
    rw [wElt, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hconst i]
  have : x = (x - ∑ i, c i • dg (tau i)) + c 0 • wElt := by rw [← hyw]; abel
  rw [this]
  exact hadd _ _ hc (hsmul _ _ hw)

/-- **`ker ρ` is generated by `gen` as a left ideal**, in the form of an induction principle. -/
theorem induction_left (P : R_157 → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ r a, P a → P (r * a)) (hgen : ∀ i, P (gen i)) (x : R_157) (hx : rho x = 0) :
    P x := by
  let Q : R_157 → Prop := fun a => P a ∧ rho a = 0
  have hQ0 : Q 0 := ⟨h0, map_zero _⟩
  have hQadd : ∀ a b, Q a → Q b → Q (a + b) := fun a b ha hb =>
    ⟨hadd _ _ ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
  have hQmul : ∀ r a, Q a → Q (r * a) := fun r a ha =>
    ⟨hmul _ _ ha.1, by rw [map_mul, ha.2, mul_zero]⟩
  have hQgen : ∀ i, Q (gen i) := fun i => ⟨hgen i, rho_gen i⟩
  have hQsmul : ∀ (r : ZMod 2) a, Q a → Q (r • a) := fun r a ha => by
    rw [Algebra.smul_def]; exact hQmul _ _ ha
  have hsingle : ∀ σ : S4, ∃ i : Fin 6, Q (dg σ - dg (tau i)) := by
    intro σ
    obtain ⟨i, v, hv, rfl⟩ := exists_left σ
    refine ⟨i, ?_⟩
    have : dg (tau i * v) - dg (tau i) = dg (tau i) * (dg v - 1) := by
      rw [mul_sub, mul_one, dg_mul]
    rw [this]
    exact hQmul _ _ (dg_sub_one_left Q hQ0 hQadd hQmul hQgen v hv)
  obtain ⟨c, hc⟩ := exists_reduce Q hQadd hQsmul hsingle x
  exact (of_reduce Q hQadd hQsmul (hQgen 2) (fun a ha => ha.2) x hx c hc).1

/-- **`ker ρ` is generated by `gen` as a right ideal**, in the form of an induction principle. -/
theorem induction_right (P : R_157 → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ r a, P a → P (a * r)) (hgen : ∀ i, P (gen i)) (x : R_157) (hx : rho x = 0) :
    P x := by
  let Q : R_157 → Prop := fun a => P a ∧ rho a = 0
  have hQ0 : Q 0 := ⟨h0, map_zero _⟩
  have hQadd : ∀ a b, Q a → Q b → Q (a + b) := fun a b ha hb =>
    ⟨hadd _ _ ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
  have hQmul : ∀ r a, Q a → Q (a * r) := fun r a ha =>
    ⟨hmul _ _ ha.1, by rw [map_mul, ha.2, zero_mul]⟩
  have hQgen : ∀ i, Q (gen i) := fun i => ⟨hgen i, rho_gen i⟩
  have hQsmul : ∀ (r : ZMod 2) a, Q a → Q (r • a) := fun r a ha => by
    rw [Algebra.smul_def, Algebra.commutes]; exact hQmul _ _ ha
  have hsingle : ∀ σ : S4, ∃ i : Fin 6, Q (dg σ - dg (tau i)) := by
    intro σ
    obtain ⟨i, v, hv, rfl⟩ := exists_right σ
    refine ⟨i, ?_⟩
    have : dg (v * tau i) - dg (tau i) = (dg v - 1) * dg (tau i) := by
      rw [sub_mul, one_mul, dg_mul]
    rw [this]
    exact hQmul _ _ (dg_sub_one_right Q hQ0 hQadd hQmul hQgen v hv)
  obtain ⟨c, hc⟩ := exists_reduce Q hQadd hQsmul hsingle x
  exact (of_reduce Q hQadd hQsmul (hQgen 2) (fun a ha => ha.2) x hx c hc).1

/-! ### `J = ker ρ` -/

theorem ker_le_span : RingHom.ker rho.toRingHom ≤ Ideal.span (Set.range gen) := by
  intro x hx
  exact induction_left (· ∈ Ideal.span (Set.range gen)) (zero_mem _)
    (fun _ _ => add_mem) (fun r _ h => Ideal.mul_mem_left _ r h)
    (fun i => Ideal.subset_span ⟨i, rfl⟩) x (RingHom.mem_ker.mp hx)

theorem ker_pow_four : RingHom.ker rho.toRingHom ^ 4 = ⊥ :=
  pow_eq_bot_of_words gen _ ker_le_span 4 genWord_four

theorem mem_jacobson_of_rho_eq_zero {x : R_157} (hx : rho x = 0) : x ∈ Ring.jacobson R_157 := by
  have h := mem_primeRadical_of_pow_eq_bot ker_pow_four (RingHom.mem_ker.mpr hx)
  rw [← SetLike.mem_coe, ← primeRadical_eq_jacobson_of_finite]
  exact h

/-- Every element of `𝔽₂ × M₂(𝔽₂)` is `ρ` of an `𝔽₂`-combination of `S₃`. -/
theorem span_target : ∀ y : ZMod 2 × Matrix (Fin 2) (Fin 2) (ZMod 2),
    ∃ c : Fin 6 → ZMod 2, y = ∑ i, c i • ((1 : ZMod 2), psiMat (tau i)) := by decide

theorem rho_surjective : Function.Surjective rho := by
  intro y
  obtain ⟨c, rfl⟩ := span_target y
  refine ⟨∑ i, c i • dg (tau i), ?_⟩
  rw [map_sum]
  simp only [map_smul, rho_dg]

theorem rho_eq_zero_of_mem_jacobson {x : R_157} (hx : x ∈ Ring.jacobson R_157) : rho x = 0 := by
  have hJ : Ring.jacobson (ZMod 2 × Matrix (Fin 2) (Fin 2) (ZMod 2)) = ⊥ :=
    IsSemisimpleRing.jacobson_eq_bot _
  have : rho x ∈ Ring.jacobson (ZMod 2 × Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro s
    obtain ⟨r, rfl⟩ := rho_surjective s
    have hu := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx r).map rho
    rwa [map_add, map_one, map_mul] at hu
  rw [hJ] at this
  exact this

/-- **`J(𝔽₂[S₄]) = ker ρ`.** -/
theorem mem_jacobson_iff (x : R_157) : x ∈ Ring.jacobson R_157 ↔ rho x = 0 :=
  ⟨rho_eq_zero_of_mem_jacobson, mem_jacobson_of_rho_eq_zero⟩

end R_157.Rad

namespace R_157.Rad

open Equiv MonoidAlgebra GroupAlgebraFun

/-! ### Idempotents up to conjugacy

Idempotents congruent modulo `J` are conjugate (`v = ef + (1 - e)(1 - f)` is `≡ 1 mod J`, and
`ev = ef = vf`), and the idempotents of `𝔽₂ × M₂(𝔽₂)` fall into six `GL₂(𝔽₂)`-conjugacy classes,
`(a, 0)`, `(a, 1)`, `(a, E₁₁)` for `a ∈ 𝔽₂`.  Lifts of the six classes inside `𝔽₂[S₃]`: -/

theorem isUnit_of_rho_eq_one {z : R_157} (hz : rho z = 1) : IsUnit z := by
  have hj : z - 1 ∈ Ring.jacobson R_157 :=
    (mem_jacobson_iff _).mpr (by rw [map_sub, hz, map_one, sub_self])
  have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj 1
  rwa [one_mul, add_sub_cancel] at this

/-- The supports (as indices into `tau`) of the six representative idempotents: `0`, `1`,
`1 + σ + σ²`, `σ + σ²`, `1 + (01) + (02) + (12)(01)` and `(01) + (02) + (01)(12)`, where
`σ = (01)(12)`. -/
def epsL : Fin 6 → List (Fin 6) := ![[], [0], [0, 4, 5], [4, 5], [0, 1, 2, 5], [1, 2, 4]]

/-- The `k`-th representative idempotent. -/
noncomputable def eps (k : Fin 6) : R_157 := ((epsL k).map fun i => dg (tau i)).sum

/-- Its coefficient vector. -/
def epsC (k : Fin 6) : S4 → ZMod 2 :=
  fun h => ((epsL k).map fun i => if h = tau i then 1 else 0).sum

theorem ofFun_add (f g : S4 → ZMod 2) :
    (ofFun (f + g) : MonoidAlgebra (ZMod 2) S4) = ofFun f + ofFun g :=
  GroupAlgebraFun.ext_coeff fun h => by
    simp [MonoidAlgebra.coeff_add]

theorem listSum_dg_eq_ofFun (L : List (Fin 6)) : (L.map fun i => dg (tau i)).sum =
    (ofFun (fun h => (L.map fun i => if h = tau i then (1 : ZMod 2) else 0).sum) :
      MonoidAlgebra (ZMod 2) S4) := by
  induction L with
  | nil =>
    refine GroupAlgebraFun.ext_coeff fun h => ?_
    simp
  | cons i l ih =>
    have : (fun h : S4 => ((i :: l).map fun j => if h = tau j then (1 : ZMod 2) else 0).sum)
        = delta (tau i) + fun h => (l.map fun j => if h = tau j then (1 : ZMod 2) else 0).sum := by
      funext h; simp [delta]
    rw [this, ofFun_add, ofFun_delta, List.map_cons, List.sum_cons, ih]
    rfl

theorem eps_eq_ofFun (k : Fin 6) : eps k = (ofFun (epsC k) : MonoidAlgebra (ZMod 2) S4) :=
  listSum_dg_eq_ofFun (epsL k)

/-- Convolution with an `S₃`-supported indicator sum only sees its support. -/
private theorem sum_listInd_mul (L : List (Fin 6)) (v : S4 → ZMod 2) (x : S4) :
    ∑ h, (L.map fun i => if h = tau i then (1 : ZMod 2) else 0).sum * v (h⁻¹ * x) =
      (L.map fun i => v ((tau i)⁻¹ * x)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem conv_epsC_aux : ∀ k : Fin 6, ∀ x : S4,
    ((epsL k).map fun i => epsC k ((tau i)⁻¹ * x)).sum = epsC k x := by
  decide +kernel

theorem conv_epsC : ∀ k : Fin 6, conv (epsC k) (epsC k) = epsC k := fun k =>
  funext fun x => (sum_listInd_mul (epsL k) (epsC k) x).trans (conv_epsC_aux k x)

theorem eps_idem (k : Fin 6) : eps k * eps k = eps k := by
  rw [eps_eq_ofFun, ofFun_mul, conv_epsC]

/-- `ρ` of the representatives. -/
def tgt (k : Fin 6) : ZMod 2 × Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  ((epsL k).map fun i => ((1 : ZMod 2), psiMat (tau i))).sum

theorem rho_eps (k : Fin 6) : rho (eps k) = tgt k := by
  rw [eps, tgt, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => rho_dg (tau i)

/-- Every idempotent of `𝔽₂ × M₂(𝔽₂)` is `ψ(τ)`-conjugate to one of the six `tgt k`. -/
theorem target_idem : ∀ y : ZMod 2 × Matrix (Fin 2) (Fin 2) (ZMod 2), y * y = y →
    ∃ k : Fin 6, ∃ i : Fin 6,
      y = ((1 : ZMod 2), psiMat (tau i)) * tgt k * ((1 : ZMod 2), psiMat (tau i)⁻¹) := by
  decide

theorem dg_inv_mul (σ : S4) : dg σ⁻¹ * dg σ = 1 := by rw [dg_mul, inv_mul_cancel, dg_one]

theorem dg_mul_inv (σ : S4) : dg σ * dg σ⁻¹ = 1 := by rw [dg_mul, mul_inv_cancel, dg_one]

/-- The group element `σ` as a unit. -/
noncomputable def dgU (σ : S4) : R_157ˣ := ⟨dg σ, dg σ⁻¹, dg_mul_inv σ, dg_inv_mul σ⟩

/-- **Idempotents of `𝔽₂[S₄]`**: exactly the conjugates `u εₖ u⁻¹` of the six representatives. -/
theorem isIdempotentElem_iff (x : R_157) :
    IsIdempotentElem x ↔ ∃ (u : R_157ˣ) (k : Fin 6), x = ↑u * eps k * ↑u⁻¹ := by
  constructor
  · intro hx
    have hy : rho x * rho x = rho x := by rw [← map_mul, hx.eq]
    obtain ⟨k, i, hki⟩ := target_idem (rho x) hy
    obtain ⟨f, hf⟩ : ∃ f : R_157, f = dg (tau i) * eps k * dg (tau i)⁻¹ := ⟨_, rfl⟩
    have hfi : f * f = f := by
      calc f * f = dg (tau i) * (eps k * (dg (tau i)⁻¹ * dg (tau i)) * eps k) * dg (tau i)⁻¹ := by
            simp only [hf, mul_assoc]
        _ = f := by rw [dg_inv_mul, mul_one, eps_idem, hf, mul_assoc]
    have hrf : rho f = rho x := by
      rw [hf, map_mul, map_mul, rho_dg, rho_dg, rho_eps, hki]
    obtain ⟨v, hv⟩ : ∃ v : R_157, v = x * f + (1 - x) * (1 - f) := ⟨_, rfl⟩
    have hrv : rho v = 1 := by
      rw [hv, map_add, map_mul, map_mul, map_sub, map_sub, map_one, hrf]
      calc rho x * rho x + (1 - rho x) * (1 - rho x)
          = 1 + (rho x * rho x - rho x) + (rho x * rho x - rho x) := by noncomm_ring
        _ = 1 := by rw [hy, sub_self, add_zero, add_zero]
    obtain ⟨vu, hvu⟩ := isUnit_of_rho_eq_one hrv
    have hxv : x * v = v * f := by
      have h1 : x * v = x * x * f + (x - x * x) * (1 - f) := by rw [hv]; noncomm_ring
      have h2 : v * f = x * (f * f) + (1 - x) * (f - f * f) := by rw [hv]; noncomm_ring
      rw [h1, h2, hx.eq, hfi, sub_self, sub_self, zero_mul, mul_zero]
    refine ⟨vu * dgU (tau i), k, ?_⟩
    have hx' : x = v * f * ↑vu⁻¹ := by
      rw [← hxv, ← hvu, mul_assoc, Units.mul_inv, mul_one]
    rw [hx', hf, ← hvu, Units.val_mul, mul_inv_rev, Units.val_mul]
    simp only [dgU, Units.inv_mk, mul_assoc]
  · rintro ⟨u, k, rfl⟩
    change _ * _ = _
    calc ↑u * eps k * ↑u⁻¹ * (↑u * eps k * ↑u⁻¹)
        = ↑u * (eps k * (↑u⁻¹ * ↑u) * eps k) * ↑u⁻¹ := by simp only [mul_assoc]
      _ = ↑u * eps k * ↑u⁻¹ := by rw [Units.inv_mul, mul_one, eps_idem, mul_assoc]

end R_157.Rad

end DartLean
