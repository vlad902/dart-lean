module

public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.Rings.R_176.MatrixUnits
public import DartLean.Slop.Rings.R_176.Flag
public import DartLean.Slop.RingRelations.RR_142

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `T_ω(ℚ)` and the CS condition (`PROP_000110`)

**Not left CS.**  Let `L` be the left ideal of matrices with only finitely many nonzero columns
(it contains `E₀₀ ≠ 0`).  Suppose `L` is essential in a summand `D` (`D ⊕ D' = T`), and write
`1 = e + e'` with `e ∈ D`, `e' ∈ D'`; then `d = d e` for all `d ∈ D`.  For the "row-sum" maps
`ψ_w v = (∑ᵢ wᵢ vᵢ) e₀`, the truncations `ψₙ = ψ_{[· ≤ n]}` lie in `L ⊆ D`, so `ψₙ e = ψₙ`; as
`e eⱼ` is supported in `{0, …, j}`, `ψ_∞` (all weights `1`) agrees with `ψⱼ` there, so
`ψ_∞ e = ψ_∞ ∈ D`.  But `T ψ_∞ ∩ L = 0`: every column of `t ψ_∞` equals `t e₀`.  So `L` is not
essential in `D`.

**Right CS.**  For a right ideal `I ≠ 0` let `W = {z eₖ | z ∈ I}` (a subspace: `z₁e_{k₁} + z₂e_{k₂}`
is `(z₁E_{k₁K} + z₂E_{k₂K}) e_K`), and `e ∈ T` an idempotent with image `W` (IMG,
`R_176.exists_idempotent_image`).  Then `T = eT ⊕ (1-e)T`, `I ≤ eT`, and `I` is essential in `eT`:
for `0 ≠ y ∈ eT` with `y eⱼ ≠ 0`, `y eⱼ = z eₖ` with `z ∈ I`, and for `K ≥ j, k`,
`y E_{jK} = z E_{kK} ∈ yT ∩ I` is nonzero. -/

namespace R_176.P110

open R_176

/-- `ψ_w : v ↦ (∑ᵢ wᵢ vᵢ) e₀`. -/
noncomputable def psiEnd (w : ℕ → ℚ) : Module.End ℚ (ℕ →₀ ℚ) :=
  (Finsupp.lsingle 0 : ℚ →ₗ[ℚ] (ℕ →₀ ℚ)) ∘ₗ Finsupp.lsum ℚ fun i => w i • LinearMap.id

theorem psiEnd_single (w : ℕ → ℚ) (j : ℕ) (c : ℚ) :
    psiEnd w (Finsupp.single j c) = Finsupp.single 0 (w j * c) := by
  simp [psiEnd]

theorem entry_psiEnd (w : ℕ → ℚ) (i j : ℕ) :
    entry (psiEnd w) i j = Finsupp.single 0 (w j) i := by
  rw [entry_def, psiEnd_single, mul_one]

theorem psiEnd_mem (w : ℕ → ℚ) : psiEnd w ∈ R_176Sub := by
  intro i j hji
  rw [entry_psiEnd, Finsupp.single_apply, ite_eq_right]
  intro h
  omega

/-- `ψ_w` as an element of `T`. -/
noncomputable def psi (w : ℕ → ℚ) : R_176 := ⟨psiEnd w, psiEnd_mem w⟩

/-- The left ideal of matrices with finitely many nonzero columns. -/
noncomputable def L : Ideal R_176 where
  carrier := {t | ∃ n, ∀ j, n ≤ j → toEnd t (Finsupp.single j 1) = 0}
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun j hj => ?_⟩
    rw [map_add, LinearMap.add_apply, hn j (le_of_max_le_left hj), hm j (le_of_max_le_right hj),
      add_zero]
  zero_mem' := ⟨0, fun j _ => by rw [map_zero]; rfl⟩
  smul_mem' := by
    rintro c t ⟨n, hn⟩
    refine ⟨n, fun j hj => ?_⟩
    rw [smul_eq_mul, map_mul, mul_apply_eq_comp, hn j hj, map_zero]

end R_176.P110

open R_176 R_176.P110 in
/-- **`T_ω(ℚ)` is not left CS.** -/
@[dart_ring_property]
theorem not_P_110_left_R_176 : ¬ P_110.left R_176 := by
  intro hCS
  have hL : L ≠ ⊥ := by
    intro h0
    have hmem : R_176.matrixUnit 0 0 ∈ L := by
      refine ⟨1, fun j hj => ?_⟩
      rw [R_176.toEnd_matrixUnit le_rfl]
      exact rankOne_single_of_ne (by omega) _
    rw [h0, Submodule.mem_bot] at hmem
    exact R_176.matrixUnit_ne_zero le_rfl hmem
  obtain ⟨D, ⟨D', hcompl⟩, hLD, hess⟩ := hCS L hL
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top :
    (1 : R_176) ∈ D ⊔ D')
  have hfix : ∀ d ∈ D, d * e = d := by
    intro d hd
    have h1 : d - d * e = d * e' := by
      rw [sub_eq_iff_eq_add', ← mul_add, hee, mul_one]
    have h2 : d * e' ∈ D ⊓ D' :=
      ⟨h1 ▸ D.sub_mem hd (D.mul_mem_left d he), D'.mul_mem_left d he'⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at h2
    exact (sub_eq_zero.mp (h1.trans h2)).symm
  -- the truncations lie in `L`
  classical
  let w : ℕ → ℕ → ℚ := fun n i => if i ≤ n then 1 else 0
  have hwL : ∀ n, psi (w n) ∈ L := fun n => ⟨n + 1, fun j hj => by
    change psiEnd (w n) (Finsupp.single j 1) = 0
    rw [psiEnd_single]
    simp only [w, ite_eq_right (show ¬ j ≤ n by omega), zero_mul, Finsupp.single_zero]⟩
  -- `ψ_∞ e = ψ_∞`
  have hinf : psi (fun _ => 1) * e = psi (fun _ => 1) := by
    refine toEnd_injective (DartLean.RR_142.ext_single fun j => ?_)
    have hfj := congrArg (fun x : R_176 => toEnd x (Finsupp.single j 1)) (hfix _ (hLD (hwL j)))
    simp only [map_mul, mul_apply_eq_comp] at hfj ⊢
    -- `ψ_∞` and `ψ_j` agree on `e eⱼ`
    have hagree : toEnd (psi (fun _ => 1)) (toEnd e (Finsupp.single j 1))
        = toEnd (psi (w j)) (toEnd e (Finsupp.single j 1)) := by
      rw [← sub_eq_zero, ← LinearMap.sub_apply]
      ext k
      refine apply_eq_zero_of_forall _ _ k fun m hm => ?_
      have hmj : m ≤ j := by
        by_contra hmj
        exact Finsupp.mem_support_iff.mp hm (toEnd_mem e m j (by omega))
      change (psiEnd _ - psiEnd _) (Finsupp.single m 1) k = 0
      rw [LinearMap.sub_apply, psiEnd_single, psiEnd_single]
      simp [w, hmj]
    rw [hagree, hfj]
    change psiEnd (w j) (Finsupp.single j 1) = psiEnd (fun _ => 1) (Finsupp.single j 1)
    rw [psiEnd_single, psiEnd_single]
    simp [w]
  have hK : Ideal.span {psi (fun _ => 1)} ≤ D := by
    rw [Ideal.span_singleton_le_iff_mem, ← hinf]
    exact D.mul_mem_left _ he
  have hpsi0 : psi (fun _ => 1) ≠ 0 := by
    intro h0
    have := congrArg (fun x : R_176 => toEnd x (Finsupp.single 0 1) 0) h0
    change psiEnd _ (Finsupp.single 0 1) 0 = 0 at this
    rw [psiEnd_single] at this
    simp at this
  have hKne : Ideal.span {psi (fun _ => 1)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hpsi0
  apply hess _ hK hKne
  refine eq_bot_iff.mpr fun z hz => ?_
  obtain ⟨⟨n, hn⟩, hzK⟩ := hz
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hzK
  have hcol : ∀ j, toEnd (t * psi (fun _ => 1)) (Finsupp.single j 1)
      = toEnd t (Finsupp.single 0 1) := by
    intro j
    rw [map_mul, mul_apply_eq_comp]
    change toEnd t (psiEnd _ (Finsupp.single j 1)) = _
    rw [psiEnd_single, one_mul]
  rw [Submodule.mem_bot]
  refine toEnd_injective (DartLean.RR_142.ext_single fun j => ?_)
  rw [hcol, ← hcol n, hn n le_rfl, map_zero]
  rfl

namespace R_176.P110

open R_176

/-- The matrix unit `E_{kK}` (`k ≤ K`): `e_K ↦ e_k`. -/
noncomputable def EU (k K : ℕ) (h : k ≤ K) : R_176 :=
  ⟨rankOne K (Finsupp.single k 1), rankOne_single_mem_R_176Sub' h⟩

/-- The span `W = {z eₖ | z ∈ I}` of the images of a right ideal. -/
noncomputable def imgSpace (I : Ideal R_176ᵐᵒᵖ) : Submodule ℚ (ℕ →₀ ℚ) where
  carrier := {v | ∃ z ∈ I, ∃ k, v = toEnd z.unop (Finsupp.single k 1)}
  zero_mem' := ⟨0, I.zero_mem, 0, by rw [MulOpposite.unop_zero, map_zero]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨z₁, hz₁, k₁, rfl⟩ ⟨z₂, hz₂, k₂, rfl⟩
    refine ⟨MulOpposite.op (EU k₁ (max k₁ k₂) (le_max_left _ _)) * z₁ +
      MulOpposite.op (EU k₂ (max k₁ k₂) (le_max_right _ _)) * z₂,
      I.add_mem (I.mul_mem_left _ hz₁) (I.mul_mem_left _ hz₂), max k₁ k₂, ?_⟩
    simp only [MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_op, map_add,
      map_mul, LinearMap.add_apply, mul_apply_eq_comp]
    change _ = toEnd z₁.unop (rankOne _ (Finsupp.single k₁ 1) (Finsupp.single (max k₁ k₂) 1)) +
      toEnd z₂.unop (rankOne _ (Finsupp.single k₂ 1) (Finsupp.single (max k₁ k₂) 1))
    rw [rankOne_single_self, rankOne_single_self]
  smul_mem' := by
    rintro c _ ⟨z, hz, k, rfl⟩
    refine ⟨MulOpposite.op (algebraMap ℚ R_176 c) * z, I.mul_mem_left _ hz, k, ?_⟩
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, map_mul, mul_apply_eq_comp]
    change _ = toEnd z.unop ((algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) c) (Finsupp.single k 1))
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, map_smul]

end R_176.P110

open R_176 R_176.P110 in
/-- **`T_ω(ℚ)` is right CS.** -/
@[dart_ring_property]
theorem P_110_right_R_176 : P_110.right R_176 := by
  intro I hI
  obtain ⟨e, heW, hefix⟩ := exists_idempotent_image (imgSpace I)
  have hee : e * e = e := toEnd_injective (DartLean.RR_142.ext_single fun j => by
    rw [map_mul, mul_apply_eq_comp, hefix _ (heW _)])
  let D : Ideal R_176ᵐᵒᵖ :=
    { carrier := {z | e * z.unop = z.unop}
      add_mem' := fun {a b} ha hb => by
        change e * (a.unop + b.unop) = a.unop + b.unop
        rw [mul_add, ha, hb]
      zero_mem' := by change e * 0 = 0; rw [mul_zero]
      smul_mem' := fun c z hz => by
        change e * (z.unop * c.unop) = z.unop * c.unop
        rw [← mul_assoc, hz] }
  let D' : Ideal R_176ᵐᵒᵖ :=
    { carrier := {z | e * z.unop = 0}
      add_mem' := fun {a b} ha hb => by
        change e * (a.unop + b.unop) = 0
        rw [mul_add, ha, hb, add_zero]
      zero_mem' := by change e * 0 = 0; rw [mul_zero]
      smul_mem' := fun c z hz => by
        change e * (z.unop * c.unop) = 0
        rw [← mul_assoc, hz, zero_mul] }
  refine ⟨D, ⟨D', ⟨?_, ?_⟩⟩, ⟨fun z hz => ?_, fun K hKD hK hIK => ?_⟩⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro z ⟨h1, h2⟩
    rw [Submodule.mem_bot]
    have : z.unop = 0 := (show e * z.unop = z.unop from h1).symm.trans h2
    rw [← MulOpposite.op_unop z, this, MulOpposite.op_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    refine Submodule.mem_sup.mpr ⟨MulOpposite.op (e * z.unop), ?_,
      MulOpposite.op ((1 - e) * z.unop), ?_, ?_⟩
    · change e * (e * z.unop) = e * z.unop
      rw [← mul_assoc, hee]
    · change e * ((1 - e) * z.unop) = 0
      rw [← mul_assoc, mul_sub, mul_one, hee, sub_self, zero_mul]
    · rw [← MulOpposite.op_add, ← add_mul, add_sub_cancel, one_mul, MulOpposite.op_unop]
  · change e * z.unop = z.unop
    exact toEnd_injective (DartLean.RR_142.ext_single fun k => by
      rw [map_mul, mul_apply_eq_comp, hefix _ ⟨z, hz, k, rfl⟩])
  · obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    have hy0' : toEnd y.unop ≠ 0 := fun h => hy0 (by
      rw [← MulOpposite.op_unop y, toEnd_injective (h.trans (map_zero _).symm),
        MulOpposite.op_zero])
    obtain ⟨j, hj⟩ : ∃ j, toEnd y.unop (Finsupp.single j 1) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hy0' (DartLean.RR_142.ext_single fun j => by rw [hcon j]; rfl)
    have hyW : toEnd y.unop (Finsupp.single j 1) ∈ imgSpace I := by
      have h1 : e * y.unop = y.unop := hKD hyK
      rw [← h1, map_mul, mul_apply_eq_comp]
      exact heW _
    obtain ⟨z, hzI, k, hzk⟩ := hyW
    set N := max j k
    have heq : MulOpposite.op (EU j N (le_max_left _ _)) * y
        = MulOpposite.op (EU k N (le_max_right _ _)) * z := by
      apply MulOpposite.unop_injective
      apply toEnd_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, map_mul]
      change toEnd y.unop * rankOne N (Finsupp.single j 1)
        = toEnd z.unop * rankOne N (Finsupp.single k 1)
      rw [mul_rankOne, mul_rankOne, hzk]
    have hmem : MulOpposite.op (EU j N (le_max_left _ _)) * y ∈ I ⊓ K :=
      ⟨heq ▸ I.mul_mem_left _ hzI, Ideal.mul_mem_left K _ hyK⟩
    rw [hIK, Submodule.mem_bot] at hmem
    have := congrArg (fun x : R_176ᵐᵒᵖ => toEnd x.unop) hmem
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, map_mul, MulOpposite.unop_zero,
      map_zero] at this
    change toEnd y.unop * rankOne N (Finsupp.single j 1) = 0 at this
    rw [mul_rankOne, rankOne_eq_zero_iff] at this
    exact hj this

end DartLean
