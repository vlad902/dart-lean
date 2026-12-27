module

public import DartLean.Slop.Rings.R_157.Subsets

@[expose] public section

namespace DartLean

namespace R157Soc

/-! # The left socle of `𝔽₂[S₄]` is a sum of three simple left ideals

`x ∈ soc(𝔽₂[S₄])` iff `J x = 0`, i.e. `(1 + v) x = 0` for `v ∈ V₄` and `w x = 0`
(`R_157_mem_socle_iff`).  The first condition says `x` is constant on the cosets `V₄ τᵢ`
(`τᵢ ∈ S₃`), so `x = ∑ dᵢ Nᵢ` with `Nᵢ = ∑_{v ∈ V₄} v τᵢ` (`eq_Nv_of_mem_socle`); on such
elements `S₄` acts through the regular representation of `S₄/V₄ ≅ S₃` on the coefficient vector
`d ∈ 𝔽₂⁶` (`dg_mul_Nv`), and the second condition cuts out a `5`-dimensional subspace.  That
subspace is the direct sum of the trivial line `𝔽₂ (1,…,1)` and two `2`-dimensional simple
`S₃`-modules, all computed by `decide`.  Each piece `D` gives the left ideal `{∑ dᵢ Nᵢ | d ∈ D}`
(`NvSub`), simple because `S₄` permutes the nonzero vectors of `D` transitively. -/

open Equiv MonoidAlgebra R_157.Rad

/-- The coset index: `act σ i = j` iff `σ τᵢ ∈ V₄ τⱼ`. -/
def act (σ : S4) (i : Fin 6) : Fin 6 :=
  ((List.finRange 6).find? fun j => decide (σ * tau i * (tau j)⁻¹ ∈ V4l)).getD 0

/-- `Nᵢ = ∑_{v ∈ V₄} v τᵢ`, the sum over the coset `V₄ τᵢ`. -/
noncomputable def N (i : Fin 6) : R_157 := (V4l.map fun v => dg (v * tau i)).sum

/-- The table of `act (tau k)`, which determines `act` on the coset `V₄ τₖ`. -/
private def actT : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 0, 5, 4, 3, 2], ![2, 4, 0, 5, 1, 3], ![3, 5, 4, 0, 2, 1],
    ![4, 2, 3, 1, 5, 0], ![5, 3, 1, 2, 0, 4]]

/-- `σ` encoded as the base-`4` number with digits `σ 0, σ 1, σ 2, σ 3`; the kernel checks below
run on these codes, which is much faster than evaluating permutations. -/
private def cd (σ : S4) : ℕ := (σ 0).val + 4 * (σ 1).val + 16 * (σ 2).val + 64 * (σ 3).val

/-- Apply an encoded permutation. -/
private def ap (c x : ℕ) : ℕ := c / 4 ^ x % 4

/-- Compose encoded permutations. -/
private def cmpC (c d : ℕ) : ℕ :=
  ap c (ap d 0) + 4 * ap c (ap d 1) + 16 * ap c (ap d 2) + 64 * ap c (ap d 3)

private def V4C : List ℕ := [228, 177, 78, 27]
private def tauC : Fin 6 → ℕ := ![228, 225, 198, 216, 201, 210]
private def tauIC : Fin 6 → ℕ := ![228, 225, 198, 216, 210, 201]

private theorem ap_cd (σ : S4) (x : Fin 4) : ap (cd σ) x.val = (σ x).val := by
  have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt; have := (σ 3).isLt
  fin_cases x <;> simp only [ap, cd] <;> norm_num <;> omega

private theorem cd_inj : Function.Injective cd := fun σ τ h =>
  Equiv.ext fun x => Fin.ext (by rw [← ap_cd, h, ap_cd])

private theorem cd_mul (σ τ : S4) : cd (σ * τ) = cmpC (cd σ) (cd τ) := by
  have h0 : ap (cd τ) 0 = (τ 0).val := ap_cd τ 0
  have h1 : ap (cd τ) 1 = (τ 1).val := ap_cd τ 1
  have h2 : ap (cd τ) 2 = (τ 2).val := ap_cd τ 2
  have h3 : ap (cd τ) 3 = (τ 3).val := ap_cd τ 3
  rw [cmpC, h0, h1, h2, h3, ap_cd, ap_cd, ap_cd, ap_cd]
  rfl

private theorem cd_V4l : V4l.map cd = V4C := by decide
private theorem cd_tau : ∀ i, cd (tau i) = tauC i := by decide
private theorem cd_tauI : ∀ i, cd (tau i)⁻¹ = tauIC i := by decide

private theorem mem_V4l {σ : S4} : σ ∈ V4l ↔ cd σ ∈ V4C := by
  rw [← cd_V4l, List.mem_map_of_injective cd_inj]

/-- `act` on codes. -/
private def actC (c : ℕ) (i : Fin 6) : Fin 6 :=
  ((List.finRange 6).find? fun j => decide (cmpC (cmpC c (tauC i)) (tauIC j) ∈ V4C)).getD 0

private theorem act_eq_actC (σ : S4) (i : Fin 6) : act σ i = actC (cd σ) i := by
  simp only [act, actC, mem_V4l, cd_mul, cd_tau, cd_tauI]

private theorem act_eq : ∀ i : Fin 6, ∀ v ∈ V4l, ∀ j : Fin 6, act (v * tau i) j = actT i j := by
  have h : ∀ i : Fin 6, ∀ c ∈ V4C, ∀ j : Fin 6, actC (cmpC c (tauC i)) j = actT i j := by
    decide +kernel
  intro i v hv j
  rw [act_eq_actC, cd_mul, cd_tau]
  exact h i _ (mem_V4l.1 hv) j

private theorem act_perm_aux : ∀ k : Fin 6, ∀ u ∈ V4l, ∀ i : Fin 6,
    List.Perm (V4l.map fun v => u * tau k * (v * tau i))
      (V4l.map fun v => v * tau (actT k i)) := by
  have h : ∀ k : Fin 6, ∀ u ∈ V4C, ∀ i : Fin 6,
      List.Perm (V4C.map fun c => cmpC (cmpC u (tauC k)) (cmpC c (tauC i)))
        (V4C.map fun c => cmpC c (tauC (actT k i))) := by
    decide +kernel
  intro k u hu i
  rw [← List.map_perm_map_iff cd_inj, List.map_map, List.map_map]
  have e1 : (cd ∘ fun v => u * tau k * (v * tau i)) =
      (fun c => cmpC (cmpC (cd u) (tauC k)) (cmpC c (tauC i))) ∘ cd := by
    funext v; simp only [Function.comp, cd_mul, cd_tau]
  have e2 : (cd ∘ fun v => v * tau (actT k i)) = (fun c => cmpC c (tauC (actT k i))) ∘ cd := by
    funext v; simp only [Function.comp, cd_mul, cd_tau]
  rw [e1, e2, ← List.map_map, ← List.map_map (g := fun c => cmpC c _), cd_V4l]
  exact h k _ (mem_V4l.1 hu) i

theorem act_perm : ∀ σ : S4, ∀ i : Fin 6,
    List.Perm (V4l.map fun v => σ * (v * tau i)) (V4l.map fun v => v * tau (act σ i)) := by
  intro σ i
  obtain ⟨k, u, hu, rfl⟩ := exists_right σ
  rw [act_eq k u hu i]
  exact act_perm_aux k u hu i

theorem act_V4 : ∀ v ∈ V4l, ∀ i : Fin 6, act v i = i := by
  have h : ∀ c ∈ V4C, ∀ i : Fin 6, actC c i = i := by decide +kernel
  intro v hv i
  rw [act_eq_actC]
  exact h _ (mem_V4l.1 hv) i

theorem N_eq (i : Fin 6) : N i = ((V4l.map fun v => v * tau i).map dg).sum := by
  rw [N, List.map_map]; rfl

theorem dg_mul_N (σ : S4) (i : Fin 6) : dg σ * N i = N (act σ i) := by
  rw [N_eq, N_eq, ← ((act_perm σ i).map dg).sum_eq, List.map_map, List.map_map,
    ← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun v _ => dg_mul _ _

/-- `∑ dᵢ Nᵢ`. -/
noncomputable def Nv (d : Fin 6 → ZMod 2) : R_157 := ∑ i, d i • N i

/-- The action of `σ` on coefficient vectors. -/
def actV (σ : S4) (d : Fin 6 → ZMod 2) : Fin 6 → ZMod 2 :=
  fun j => ∑ i, if act σ i = j then d i else 0

/-- `actV` with the coset action given by a table. -/
private def actVT (f : Fin 6 → Fin 6) (d : Fin 6 → ZMod 2) : Fin 6 → ZMod 2 :=
  fun j => ∑ i, if f i = j then d i else 0

private theorem actV_eq (i : Fin 6) {v : S4} (hv : v ∈ V4l) (d : Fin 6 → ZMod 2) :
    actV (v * tau i) d = actVT (actT i) d :=
  funext fun j => by simp only [actV, actVT, act_eq i v hv]

private theorem actV_tau (i : Fin 6) (d : Fin 6 → ZMod 2) : actV (tau i) d = actVT (actT i) d := by
  rw [← actV_eq i (v := 1) (by decide) d, one_mul]

private theorem actV_mem_of {D : List (Fin 6 → ZMod 2)}
    (h : ∀ k : Fin 6, ∀ d ∈ D, actVT (actT k) d ∈ D) : ∀ σ : S4, ∀ d ∈ D, actV σ d ∈ D := by
  intro σ d hd
  obtain ⟨i, v, hv, rfl⟩ := exists_right σ
  rw [actV_eq i hv]
  exact h i d hd

private theorem actV_trans_of {D : List (Fin 6 → ZMod 2)}
    (h : ∀ d ∈ D, d ≠ 0 → ∀ e ∈ D, e ≠ 0 → ∃ k : Fin 6, actVT (actT k) d = e) :
    ∀ d ∈ D, d ≠ 0 → ∀ e ∈ D, e ≠ 0 → ∃ σ : S4, actV σ d = e := by
  intro d hd hd0 e he he0
  obtain ⟨k, hk⟩ := h d hd hd0 e he he0
  exact ⟨tau k, by rw [actV_tau, hk]⟩

theorem dg_mul_Nv (σ : S4) (d : Fin 6 → ZMod 2) : dg σ * Nv d = Nv (actV σ d) := by
  simp only [Nv, actV, Finset.mul_sum, mul_smul_comm, dg_mul_N, Finset.sum_smul, ite_smul,
    zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem Nv_add (a b : Fin 6 → ZMod 2) : Nv (a + b) = Nv a + Nv b := by
  simp [Nv, add_smul, Finset.sum_add_distrib]

theorem Nv_zero : Nv 0 = 0 := by simp [Nv]

theorem Nv_sum (f : Fin 6 → Fin 6 → ZMod 2) : Nv (∑ k, f k) = ∑ k, Nv (f k) := by
  simp only [Nv, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem coeff_listSum_dg (L : List S4) (h : S4) :
    ((L.map dg).sum).coeff h = (L.map fun g => if g = h then (1 : ZMod 2) else 0).sum := by
  induction L with
  | nil => simp
  | cons g L ih =>
    rw [List.map_cons, List.sum_cons, MonoidAlgebra.coeff_add, add_apply, ih, dg,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, List.map_cons, List.sum_cons]
    by_cases hg : h = g <;> simp [hg, eq_comm]

theorem N_coeff_table : ∀ i j : Fin 6,
    (V4l.map fun v => if v * tau j = tau i then (1 : ZMod 2) else 0).sum =
      if j = i then 1 else 0 := by
  decide +kernel

theorem N_coeff (i j : Fin 6) : (N j).coeff (tau i) = if j = i then 1 else 0 := by
  rw [N_eq, coeff_listSum_dg, List.map_map]
  exact N_coeff_table i j

theorem Nv_coeff (d : Fin 6 → ZMod 2) (i : Fin 6) : (Nv d).coeff (tau i) = d i := by
  rw [Nv, MonoidAlgebra.coeff_sum, sum_apply]
  calc _ = ∑ j, (if j = i then d j else 0) := Finset.sum_congr rfl fun j _ => by
          rw [MonoidAlgebra.coeff_smul_apply, N_coeff, smul_eq_mul, mul_ite, mul_one, mul_zero]
    _ = d i := by simp

theorem Nv_injective {d e : Fin 6 → ZMod 2} (h : Nv d = Nv e) : d = e :=
  funext fun i => by rw [← Nv_coeff d i, h, Nv_coeff]

theorem actV_V4 {v : S4} (hv : v ∈ V4l) (d : Fin 6 → ZMod 2) : actV v d = d :=
  funext fun j => by simp [actV, act_V4 v hv]

/-! ### Socle elements are coset sums -/

theorem dg_mul_eq_of_mem_socle {x : R_157} (hx : x ∈ Ring.socle R_157) :
    ∀ v ∈ V4l, dg v * x = x := by
  have hgen := (R_157_mem_socle_iff x).1 hx
  intro v hv
  have := dg_sub_one_left (fun a => a * x = 0) (zero_mul x)
    (fun a b ha hb => by rw [add_mul, ha, hb, add_zero])
    (fun r a ha => by rw [mul_assoc, ha, mul_zero]) hgen v hv
  rwa [sub_mul, one_mul, sub_eq_zero] at this

theorem eq_Nv_of_mem_socle {x : R_157} (hx : x ∈ Ring.socle R_157) :
    x = Nv (fun i => x.coeff (tau i)) := by
  set y := x - Nv (fun i => x.coeff (tau i)) with hy
  have hyv : ∀ v ∈ V4l, dg v * y = y := fun v hv => by
    rw [hy, mul_sub, dg_mul_eq_of_mem_socle hx v hv, dg_mul_Nv, actV_V4 hv]
  have hy0 : ∀ i, y.coeff (tau i) = 0 := fun i => by
    rw [hy, MonoidAlgebra.coeff_sub, sub_apply, Nv_coeff, sub_self]
  have : y = 0 := GroupAlgebraFun.ext_coeff fun g => by
    obtain ⟨i, v, hv, rfl⟩ := exists_right g
    have h := congrArg (fun z : R_157 => z.coeff (v * tau i)) (hyv v hv)
    rw [dg, MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_mul_cancel_left] at h
    rw [← h, hy0]
    rfl
  exact sub_eq_zero.mp this

theorem wElt_mul_Nv (d : Fin 6 → ZMod 2) : wElt * Nv d = Nv (∑ k, actV (tau k) d) := by
  rw [wElt, Finset.sum_mul, Nv_sum]
  exact Finset.sum_congr rfl fun k _ => dg_mul_Nv _ _

/-! ### The three simple pieces -/

/-- The left ideal `{∑ dᵢ Nᵢ | d ∈ D}` attached to an `S₄`-stable subspace `D ⊆ 𝔽₂⁶`. -/
noncomputable def NvSub (D : List (Fin 6 → ZMod 2)) (h0 : 0 ∈ D)
    (hadd : ∀ a ∈ D, ∀ b ∈ D, a + b ∈ D) (hact : ∀ σ : S4, ∀ d ∈ D, actV σ d ∈ D) :
    Submodule R_157 R_157 where
  carrier := {x | ∃ d ∈ D, x = Nv d}
  zero_mem' := ⟨0, h0, Nv_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, hadd a ha b hb, (Nv_add a b).symm⟩
  smul_mem' := by
    rintro r _ ⟨d, hd, rfl⟩
    change ∃ e ∈ D, r * Nv d = Nv e
    induction r using MonoidAlgebra.induction_on with
    | of σ => exact ⟨actV σ d, hact σ d hd, dg_mul_Nv σ d⟩
    | add r s hr hs =>
      obtain ⟨e, he, hre⟩ := hr
      obtain ⟨f, hf, hsf⟩ := hs
      exact ⟨e + f, hadd e he f hf, by rw [add_mul, hre, hsf, Nv_add]⟩
    | smul a r hr =>
      obtain ⟨e, he, hre⟩ := hr
      rw [smul_mul_assoc, hre]
      fin_cases a
      · exact ⟨0, h0, by rw [Nv_zero]; exact zero_smul _ _⟩
      · exact ⟨e, he, one_smul _ _⟩

theorem mem_NvSub {D : List (Fin 6 → ZMod 2)} {h0 hadd hact} {x : R_157} :
    x ∈ NvSub D h0 hadd hact ↔ ∃ d ∈ D, x = Nv d := Iff.rfl

theorem isAtom_NvSub (D : List (Fin 6 → ZMod 2)) (h0 hadd hact)
    (hne : ∃ d ∈ D, d ≠ 0)
    (htrans : ∀ d ∈ D, d ≠ 0 → ∀ e ∈ D, e ≠ 0 → ∃ σ : S4, actV σ d = e) :
    IsAtom (NvSub D h0 hadd hact) := by
  refine ⟨fun h => ?_, fun M hM => ?_⟩
  · obtain ⟨d, hd, hd0⟩ := hne
    have hmem : Nv d ∈ NvSub D h0 hadd hact := ⟨d, hd, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hd0 (Nv_injective (hmem.trans Nv_zero.symm))
  · by_contra hM0
    obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
    obtain ⟨d, hd, rfl⟩ := hM.le hxM
    have hd0 : d ≠ 0 := by rintro rfl; exact hx0 Nv_zero
    refine hM.ne (le_antisymm hM.le fun y hy => ?_)
    obtain ⟨e, he, rfl⟩ := hy
    by_cases he0 : e = 0
    · rw [he0, Nv_zero]; exact M.zero_mem
    obtain ⟨σ, rfl⟩ := htrans d hd hd0 e he he0
    rw [← dg_mul_Nv]
    exact M.smul_mem (dg σ) hxM

/-- The trivial line `𝔽₂ (1, …, 1)`. -/
def D1 : List (Fin 6 → ZMod 2) := [![0, 0, 0, 0, 0, 0], ![1, 1, 1, 1, 1, 1]]

/-- A `2`-dimensional simple `S₃`-submodule of `𝔽₂⁶`. -/
def D2 : List (Fin 6 → ZMod 2) :=
  [![0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 1], ![1, 1, 0, 1, 0, 1], ![1, 1, 1, 0, 1, 0]]

/-- Another `2`-dimensional simple `S₃`-submodule of `𝔽₂⁶`. -/
def D3 : List (Fin 6 → ZMod 2) :=
  [![0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 1, 1], ![1, 0, 1, 1, 1, 0], ![1, 1, 1, 0, 0, 1]]

theorem D1_zero : (0 : Fin 6 → ZMod 2) ∈ D1 := by decide
theorem D2_zero : (0 : Fin 6 → ZMod 2) ∈ D2 := by decide
theorem D3_zero : (0 : Fin 6 → ZMod 2) ∈ D3 := by decide
theorem D1_add : ∀ a ∈ D1, ∀ b ∈ D1, a + b ∈ D1 := by decide +kernel
theorem D2_add : ∀ a ∈ D2, ∀ b ∈ D2, a + b ∈ D2 := by decide +kernel
theorem D3_add : ∀ a ∈ D3, ∀ b ∈ D3, a + b ∈ D3 := by decide +kernel
theorem D1_act : ∀ σ : S4, ∀ d ∈ D1, actV σ d ∈ D1 :=
  actV_mem_of (by decide +kernel)
theorem D2_act : ∀ σ : S4, ∀ d ∈ D2, actV σ d ∈ D2 :=
  actV_mem_of (by decide +kernel)
theorem D3_act : ∀ σ : S4, ∀ d ∈ D3, actV σ d ∈ D3 :=
  actV_mem_of (by decide +kernel)
theorem D1_ne : ∃ d ∈ D1, d ≠ 0 := by decide
theorem D2_ne : ∃ d ∈ D2, d ≠ 0 := by decide
theorem D3_ne : ∃ d ∈ D3, d ≠ 0 := by decide
theorem D1_trans : ∀ d ∈ D1, d ≠ 0 → ∀ e ∈ D1, e ≠ 0 → ∃ σ : S4, actV σ d = e :=
  actV_trans_of (by decide +kernel)
theorem D2_trans : ∀ d ∈ D2, d ≠ 0 → ∀ e ∈ D2, e ≠ 0 → ∃ σ : S4, actV σ d = e :=
  actV_trans_of (by decide +kernel)
theorem D3_trans : ∀ d ∈ D3, d ≠ 0 → ∀ e ∈ D3, e ≠ 0 → ∃ σ : S4, actV σ d = e :=
  actV_trans_of (by decide +kernel)

/-- Each column of `actT` is a permutation of `Fin 6` (Latin square). -/
private theorem actT_col : ∀ i j : Fin 6, (∑ k, if actT k i = j then (1 : ZMod 2) else 0) = 1 := by
  decide +kernel

private theorem sum_actVT (d : Fin 6 → ZMod 2) (j : Fin 6) :
    (∑ k, actVT (actT k) d) j = ∑ i, d i := by
  simp only [Finset.sum_apply, actVT]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc _ = ∑ k, (if actT k i = j then (1 : ZMod 2) else 0) * d i :=
        Finset.sum_congr rfl fun k _ => by rw [ite_mul, one_mul, zero_mul]
    _ = d i := by rw [← Finset.sum_mul, actT_col, one_mul]

/-- The elements of `D1 + D2 + D3`. -/
private def SS (d : Fin 6 → ZMod 2) : Prop := ∃ a ∈ D1, ∃ b ∈ D2, ∃ c ∈ D3, d = a + (b + c)

private theorem SS_zero : SS 0 := ⟨0, D1_zero, 0, D2_zero, 0, D3_zero, by simp⟩

private theorem SS_add {x y : Fin 6 → ZMod 2} (hx : SS x) (hy : SS y) : SS (x + y) := by
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hx
  obtain ⟨a', ha', b', hb', c', hc', rfl⟩ := hy
  exact ⟨a + a', D1_add a ha a' ha', b + b', D2_add b hb b' hb', c + c', D3_add c hc c' hc',
    by abel⟩

private theorem SS_smul (r : ZMod 2) {x : Fin 6 → ZMod 2} (hx : SS x) : SS (r • x) := by
  rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
  · rw [zero_smul]; exact SS_zero
  · rw [one_smul]; exact hx

/-- `eᵢ + e₀`, spanning the even-weight vectors. -/
private def fE (i : Fin 6) : Fin 6 → ZMod 2 := fun j => (if j = i then 1 else 0) + (if j = 0 then 1 else 0)

private theorem SS_fE : ∀ i, SS (fE i) := by
  unfold SS; decide +kernel

private theorem decomp_aux (d : Fin 6 → ZMod 2) (hd : ∑ i, d i = 0) : SS d := by
  have : d = ∑ i, d i • fE i := funext fun j => by
    simp only [Finset.sum_apply, Pi.smul_apply, fE, smul_eq_mul, mul_add, mul_ite, mul_one,
      mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs <;> simp only [hd, Finset.sum_const_zero, add_zero]
  rw [this]
  exact Finset.sum_induction _ SS (fun _ _ => SS_add) SS_zero fun i _ => SS_smul _ (SS_fE i)

/-- The `w`-condition cuts out exactly `D1 ⊕ D2 ⊕ D3`. -/
theorem decomp : ∀ d : Fin 6 → ZMod 2, ∑ k, actV (tau k) d = 0 →
    ∃ a ∈ D1, ∃ b ∈ D2, ∃ c ∈ D3, d = a + (b + c) := by
  intro d hd
  simp only [actV_tau] at hd
  exact decomp_aux d ((sum_actVT d 0).symm.trans (congrFun hd 0))

theorem disj23 : ∀ b ∈ D2, ∀ c ∈ D3, b = c → b = 0 := by decide +kernel
theorem disj123 : ∀ a ∈ D1, ∀ b ∈ D2, ∀ c ∈ D3, b + c = a → a = 0 := by
  decide +kernel

/-- The trivial simple left ideal `𝔽₂ ∑_{σ ∈ S₄} σ`. -/
noncomputable abbrev U1 : Submodule R_157 R_157 := NvSub D1 D1_zero D1_add D1_act
/-- A simple left ideal of dimension `2`. -/
noncomputable abbrev U2 : Submodule R_157 R_157 := NvSub D2 D2_zero D2_add D2_act
/-- Another simple left ideal of dimension `2`. -/
noncomputable abbrev U3 : Submodule R_157 R_157 := NvSub D3 D3_zero D3_add D3_act

theorem isSimpleModule_U1 : IsSimpleModule R_157 U1 :=
  isSimpleModule_iff_isAtom.mpr (isAtom_NvSub _ _ _ _ D1_ne D1_trans)
theorem isSimpleModule_U2 : IsSimpleModule R_157 U2 :=
  isSimpleModule_iff_isAtom.mpr (isAtom_NvSub _ _ _ _ D2_ne D2_trans)
theorem isSimpleModule_U3 : IsSimpleModule R_157 U3 :=
  isSimpleModule_iff_isAtom.mpr (isAtom_NvSub _ _ _ _ D3_ne D3_trans)

theorem disjoint_U2_U3 : Disjoint U2 U3 := by
  rw [Submodule.disjoint_def]
  rintro x ⟨b, hb, rfl⟩ ⟨c, hc, hbc⟩
  rw [disj23 b hb c hc (Nv_injective hbc), Nv_zero]

theorem disjoint_U1_U23 : Disjoint U1 (U2 ⊔ U3) := by
  rw [Submodule.disjoint_def]
  rintro x ⟨a, ha, rfl⟩ hx
  obtain ⟨y, ⟨b, hb, rfl⟩, z, ⟨c, hc, rfl⟩, hyz⟩ := Submodule.mem_sup.mp hx
  rw [← Nv_add] at hyz
  rw [disj123 a ha b hb c hc (Nv_injective hyz), Nv_zero]

/-- **`soc(𝔽₂[S₄]) ⊆ U₁ ⊕ U₂ ⊕ U₃`** (in fact equal). -/
theorem socle_le : Ring.socle R_157 ≤ U1 ⊔ (U2 ⊔ U3) := by
  intro x hx
  have hw : wElt * x = 0 := (R_157_mem_socle_iff x).1 hx 2
  have hxe := eq_Nv_of_mem_socle hx
  set d : Fin 6 → ZMod 2 := fun i => x.coeff (tau i)
  rw [hxe, wElt_mul_Nv] at hw
  obtain ⟨a, ha, b, hb, c, hc, hd⟩ := decomp d (Nv_injective (hw.trans Nv_zero.symm))
  rw [hxe, hd, Nv_add, Nv_add]
  exact Submodule.add_mem_sup ⟨a, ha, rfl⟩ (Submodule.add_mem_sup ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩)

end R157Soc

end DartLean
