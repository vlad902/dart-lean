module

public import DartLean.Slop.Rings.R_83.P_16
public import DartLean.Slop.Rings.R_83.Krull
public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.Rings.R_83.P_107

@[expose] public section

/-! # Socles of `RING_000083`

`A = S(C, F)` (`R_83`), with `C ⊆ End_F(V)` via `cEnd`, and `ε = E₀₀(eₙ)`, where `eₙ = v₀ ⊗ φ₀`
has `F`-rank one.  Both socles of `A` are the ideal `K` of **small** matrices
(`R_83.SterSMU.smallIdeal`): finitely many nonzero rows, all entries mapping into one finite-dimensional
`W ⊆ V`.  Read as `F`-linear maps of `(f₁V)^(ℕ)`, these are exactly the maps of finite `F`-rank.

* `A ε` is a minimal left ideal: `A` is prime and `ε A ε = F ε` is a field
  (`SimpleInjectiveRules.isAtom_span_of_corner_semiprime`).  So `ε` lies in the socle, and so does
  the two-sided ideal `A ε A`.
* `K ⊆ A ε A`: if `x ∈ K` with rows vanishing past `n` and entries mapping into `W`, pick a basis
  `w₁, …, w_m` of `f₁ W` with coordinate functionals `b_k`; then
  `x = ∑_{i<n} ∑_k E_{i0}(rk1(φ₀, w_k)) · ε · T_{ik}`, where `T_{ik}` is the row matrix
  `(rk1(b_k ∘ x_{ij}, v₀))_j`, since `rk1(φ₀, w) eₙ rk1(ψ, v₀) = rk1(ψ, w)`.
* `soc ⊆ K`: a minimal left ideal `L ∋ u ≠ 0` contains `ε r u ≠ 0` (primeness), which is in `K`
  because `ε` is; so `L ⊓ K ≠ 0` and `L ⊆ K`.
* The right socle: `A` is semiprime, so the right socle is the left one
  (`SimpleInjectiveRules.op_mem_socle_op`).
-/

universe u

namespace DartLean

namespace R_83

open SterS R_83.SterSMU R_83 R_83 Module LinearMap

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

theorem semiprime : P_11 (SC F F') := fun a ha => (prime a a ha).elim id id

theorem eps_mem_socle : eps F F' ∈ Ring.socle (SC F F') := by
  rw [socle_eq_sSup_atoms]
  exact le_sSup (show Ideal.span ({eps F F'} : Set (SC F F')) ∈ {p : Ideal (SC F F') | IsAtom p}
    from DartLean.R_83.SterSMU.isAtom_span_eps) (Ideal.subset_span (Set.mem_singleton _))

theorem mul_eps_mul_mem_socle (a b : SC F F') : a * eps F F' * b ∈ Ring.socle (SC F F') :=
  Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ eps_mem_socle)

theorem eps_mem_smallIdeal : eps F F' ∈ smallIdeal F F' := by
  rw [mem_smallIdeal]
  refine ⟨1, rowsVanish_muAt _ 0 0, Submodule.span F {vE F F'},
    Submodule.fg_span_singleton _, fun i j v => ?_⟩
  change cEnd (entry (muAt eLastC 0 0) i j) v ∈ _
  rw [entry_muAt]
  split_ifs
  · rw [cEnd_eLastC, eLast_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  all_goals exact Submodule.zero_mem _

/-- The row matrix `(g_j)_j` as an element of `S(C, F)`. -/
noncomputable def row (g : ℕ → C F F') : SC F F' := ⟨DartLean.SterS.rowMat' g, R_83.topRow'_mem_sub F g⟩

theorem entry_mu_mul_row (c : C F F') (g : ℕ → C F F') (i p j : ℕ) :
    entry (mu c i 0 * row g).val p j = if p = i then c * g j else 0 := by
  have h := entry_mul_muAt_mul (1 : E (C F F')) (DartLean.SterS.rowMat' g) c i 0 p j
  rw [one_mul] at h
  change entry (muAt c i 0 * DartLean.SterS.rowMat' g) p j = _
  rw [h, entry_one, DartLean.SterS.entry_rowMat', ite_eq_left rfl]
  split_ifs with h1 h2 h2
  · rw [one_mul]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [zero_mul]

/-- **`K ⊆ A ε A`**: every small matrix is a finite sum of `a ε b`. -/
theorem mem_socle_of_isSmall {x : SC F F'} (hx : IsSmall x.val) : x ∈ Ring.socle (SC F F') := by
  classical
  obtain ⟨n, hn, W, hW, hxW⟩ := hx
  set W' : Submodule F (V F') := W.map (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F'))
  have : Module.Finite F W' := Module.Finite.iff_fg.mpr (hW.map _)
  have : Module.Free F W' := Module.Free.of_divisionRing F W'
  set b := Module.finBasis F W'
  have hW' : ∀ i j v, cEnd (entry x.val i j) v ∈ W' := fun i j v => by
    rw [← f1S_cEnd_apply]
    exact Submodule.mem_map_of_mem (hxW i j v)
  have hbf : ∀ k, DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (b k : V F') = b k := fun k => by
    obtain ⟨w, -, hw⟩ := Submodule.mem_map.mp (b k).property
    rw [← hw, f1S_f1S_apply]
  -- `ψ_{ijk} = b_k ∘ x_{ij}`
  let ψ : ℕ → ℕ → Fin (Module.finrank F W') → Dual F (V F') := fun i j k =>
    (b.coord k).comp ((cEnd (entry x.val i j)).codRestrict W' (hW' i j))
  have hsum : ∀ i j, ∑ k, rk1 (ψ i j k) (b k) = entry x.val i j := fun i j => by
    refine cEnd_injective (LinearMap.ext fun v => ?_)
    rw [cEnd_sum_apply]
    rw [show (∑ k, cEnd (rk1 (ψ i j k) (b k : V F')) v) =
        ∑ k, ψ i j k (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') v) • (b k : V F') from
      Finset.sum_congr rfl fun k _ => cEnd_rk1_apply _ _ (hbf k) v]
    have hrepr := b.sum_repr ⟨cEnd (entry x.val i j) (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') v), hW' i j _⟩
    have h2 := congrArg Subtype.val hrepr
    rw [Submodule.coe_sum] at h2
    exact ((Finset.sum_congr rfl fun k _ => rfl).trans h2).trans (cEnd_f1S_apply _ v)
  have hx_eq : x = ∑ i ∈ Finset.range n, ∑ k,
      mu (rk1 (phiE F F') (b k)) i 0 * eps F F' * row (fun j => rk1 (ψ i j k) (vE F F')) := by
    refine Subtype.ext (ext_entry fun p j => ?_)
    rw [R_83.SterSMU.coe_sum, entry_sum]
    simp_rw [R_83.SterSMU.coe_sum, entry_sum]
    have hterm : ∀ i k, entry (mu (rk1 (phiE F F') (b k)) i 0 * eps F F' *
        row (fun j => rk1 (ψ i j k) (vE F F'))).val p j =
        if p = i then rk1 (ψ i j k) (b k) else 0 := fun i k => by
      rw [eps, mu_mul_mu, ite_eq_left rfl, entry_mu_mul_row]
      split_ifs
      · exact (rk1_eq_mul_eLastC_mul _ (hbf k)).symm
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq, Finset.mem_range]
    by_cases hp : p < n
    · simp only [hp, ↓reduceIte]
      exact (hsum p j).symm
    · simp only [hp, ↓reduceIte, Finset.sum_const_zero]
      exact hn.entry (by omega) j
  rw [hx_eq]
  exact sum_mem fun i _ => sum_mem fun k _ => mul_eps_mul_mem_socle _ _

/-- **`soc ⊆ K`**: a minimal left ideal meets `K` (it contains some `ε r u ≠ 0`). -/
theorem isSmall_of_mem_socle {x : SC F F'} (hx : x ∈ Ring.socle (SC F F')) : IsSmall x.val := by
  rw [← mem_smallIdeal]
  change x ∈ (smallIdeal F F').asIdeal
  refine (show Ring.socle (SC F F') ≤ (smallIdeal F F').asIdeal from ?_) hx
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun L hL => ?_
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL.1
  obtain ⟨r, hr⟩ := exists_eps_mul_ne_zero hu0
  have hmem : eps F F' * r * u ∈ L ⊓ (smallIdeal F F').asIdeal :=
    ⟨by rw [mul_assoc]; exact L.mul_mem_left _ (L.mul_mem_left _ hu),
      TwoSidedIdeal.mem_asIdeal.mpr ((smallIdeal F F').mul_mem_right _ _
        ((smallIdeal F F').mul_mem_right _ _ eps_mem_smallIdeal))⟩
  rcases hL.le_iff.mp (inf_le_left : L ⊓ (smallIdeal F F').asIdeal ≤ L) with h | h
  · rw [h] at hmem
    exact absurd ((Submodule.mem_bot _).mp hmem) hr
  · exact h ▸ inf_le_right

/-- **The socle of `S(C, F)` is the ideal of small matrices.** -/
theorem mem_socle_iff (x : SC F F') : x ∈ Ring.socle (SC F F') ↔ IsSmall x.val :=
  ⟨isSmall_of_mem_socle, mem_socle_of_isSmall⟩

open MulOpposite in
theorem mem_socle_op_iff (x : (SC F F')ᵐᵒᵖ) :
    x ∈ Ring.socle (SC F F')ᵐᵒᵖ ↔ IsSmall x.unop.val := by
  rw [← mem_socle_iff]
  exact ⟨fun h => SimpleInjectiveRules.mem_socle_of_op_mem semiprime h,
    fun h => SimpleInjectiveRules.op_mem_socle_op semiprime h⟩

end R_83

/-- **DART `SUBSET_000008` (left socle) of `RING_000083`.**  The socle is the ideal of matrices
of finite `F`-rank: finitely many nonzero rows, and all entries (elements of `C ⊆ End_F(V)`)
mapping into one finite-dimensional `F`-subspace of `V`.  Equivalently it is `A ε A`,
`ε = E₀₀(eₙ)`. -/
theorem R_83_mem_socle_iff (prm : R_83.Param.{u}) (x : R_83 prm) :
    x ∈ Ring.socle (R_83 prm) ↔
      ∃ n, SterS.RowsVanish n (x : R_83.SterSMU.SC (F_83 prm) (F'_83 prm)).val ∧
        ∃ W : Submodule (F_83 prm) (R_83.V (F'_83 prm)), W.FG ∧
          ∀ i j v, R_83.cEnd (SterS.entry (x : R_83.SterSMU.SC (F_83 prm) (F'_83 prm)).val i j) v ∈ W :=
  R_83.mem_socle_iff (F := F_83 prm) (F' := F'_83 prm) x

/-- **DART `SUBSET_000007` (right socle) of `RING_000083`**: the same ideal (`A` is semiprime). -/
theorem R_83_mem_socle_op_iff (prm : R_83.Param.{u}) (x : (R_83 prm)ᵐᵒᵖ) :
    x ∈ Ring.socle (R_83 prm)ᵐᵒᵖ ↔
      ∃ n, SterS.RowsVanish n (x.unop : R_83.SterSMU.SC (F_83 prm) (F'_83 prm)).val ∧
        ∃ W : Submodule (F_83 prm) (R_83.V (F'_83 prm)), W.FG ∧
          ∀ i j v, R_83.cEnd (SterS.entry (x.unop : R_83.SterSMU.SC (F_83 prm) (F'_83 prm)).val i j) v ∈ W :=
  R_83.mem_socle_op_iff (F := F_83 prm) (F' := F'_83 prm) x

end DartLean
