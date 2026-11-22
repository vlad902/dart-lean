module

public import DartLean.Slop.Rings.R_44.Subsets
public import DartLean.Slop.ChainConditions.SemiNoetherianLocalSeparated
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.Rings.R_44.MatrixUnits
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_89.Def

@[expose] public section

/-! # `R_44`: ring-property facts

Proofs of `P_m` facts about `R_44` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

namespace R_44

/-- A ring whose only left ideals are `⊥` and `⊤` is Artinian. -/
theorem isArtinianRing_of_forall_ideal {A : Type*} [Ring A]
    (h : ∀ I : Ideal A, I = ⊥ ∨ I = ⊤) : IsArtinianRing A := by
  have hbot : Acc (· < · : Ideal A → Ideal A → Prop) ⊥ :=
    ⟨⊥, fun y hy => absurd hy (by simp)⟩
  refine ⟨fun I => ?_⟩
  rcases h I with rfl | rfl
  · exact hbot
  · refine ⟨⊤, fun y hy => ?_⟩
    rcases h y with rfl | rfl
    · exact hbot
    · exact absurd hy (lt_irrefl _)

/-- **`PROP_000024` (semilocal) for `RING_000044`**: `R_44` is local, so every nonzero element of
`R_44 ⧸ J` is a unit and the quotient has no ideals but `⊥` and `⊤`. -/
@[dart_ring_property]
theorem P_24_R_44 : P_24 R_44 := by
  refine isArtinianRing_of_forall_ideal fun I => ?_
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact Or.inl rfl
  refine Or.inr ?_
  obtain ⟨y, hyI, hy0⟩ := (Submodule.ne_bot_iff I).mp hI
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hxJ : x ∉ Ring.jacobson R_44 := by
    intro hc
    exact hy0 ((Ideal.Quotient.eq_zero_iff_mem).mpr hc)
  have hxJ' : x ∉ R_44.J := by
    intro hc
    exact hxJ (by rw [← SetLike.mem_coe, R_44_jacobson_eq]; exact hc)
  exact Ideal.eq_top_of_isUnit_mem I hyI ((isUnit_iff.mpr hxJ').map _)

end R_44

end

section

/-- DART records `PROP_000032` (semicommutative) as **false** for `RING_000044`, with the reason
"$e_{12}e_{34}=0$ but $e_{12}e_{23}e_{34}\neq 0$".

In this file's `0`-indexed matrix units that is `E₀₁ · E₂₃ = 0` while `E₀₁ · E₁₂ · E₂₃ = E₀₃ ≠ 0`:
all four indices are strictly increasing, so every matrix unit involved really does lie in
`S_44 ⊆ R_44`. -/
@[dart_ring_property]
theorem not_P_32_R_44 : ¬ P_32 R_44 := by
  dsimp [P_32]
  intro h
  have hab : (R_44.E 0 1 : R_44) * R_44.E 2 3 = 0 :=
    R_44.E_mul_E_of_ne (by omega) (by omega) (by omega)
  have hx := h (R_44.E 0 1) (R_44.E 2 3) hab (R_44.E 1 2)
  rw [R_44.E_mul_E (by omega : (0:ℕ) < 1) (by omega : (1:ℕ) < 2),
    R_44.E_mul_E (by omega : (0:ℕ) < 2) (by omega : (2:ℕ) < 3)] at hx
  exact R_44.E_ne_zero (by omega : (0:ℕ) < 3) hx

end

section

open Module (End)

/-- **`RING_000044` is right nonsingular** (`PROP_000073`, right).

For `x ≠ 0` pick `i` with `x eᵢ ≠ 0` and put `p = E_{i,i+1}`.  For any `y`,
`x (p y) v = (y v)_{i+1} · x eᵢ`, so `x (p y) = 0` forces every `(y v)_{i+1} = 0`, i.e. `p y = 0`:
the nonzero right ideal `pR` meets `r(x)` trivially, so `r(x)` is not essential
(`EndFinsupp.isLeftNonsingular_mop_of_exists`). -/
@[dart_ring_property]
theorem P_73_right_R_44 : P_73.right R_44 := by
  refine EndFinsupp.isLeftNonsingular_mop_of_exists fun x hx => ?_
  obtain ⟨i, hi⟩ : ∃ i, (x : End ℚ V_44) (ev44 i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (R_44_coe_injective (End_ext_ev fun j => by rw [h j]; rfl))
  refine ⟨R_44.E i (i + 1), R_44.E_ne_zero (by omega), fun y hy => ?_⟩
  apply R_44_coe_injective
  refine LinearMap.ext fun v => ?_
  have h1 := congrArg (fun z : R_44 => (z : End ℚ V_44) v) hy
  change (x : End ℚ V_44) ((R_44.E i (i + 1) : End ℚ V_44) ((y : End ℚ V_44) v)) = 0 at h1
  change (R_44.E i (i + 1) : End ℚ V_44) ((y : End ℚ V_44) v) = 0
  rw [R_44.coe_E (by omega), R_44.muMat_apply] at h1 ⊢
  rw [← Finsupp.smul_single_one, map_smul] at h1
  rw [(smul_eq_zero.mp h1).resolve_right hi, Finsupp.single_zero]

end

section

open Module (End)

/-! ### `RING_000044` is not right coherent (`PROP_000087`, right)

The principal right ideal `E₀₁R` is not finitely presented: its presentation
`R → E₀₁R`, `x ↦ E₀₁ x`, has kernel `r(E₀₁)`, which contains every `E_{i,i+1}` with `i ≥ 2`.  A
finitely generated right ideal inside `S` has all its elements' images inside one `Vₙ`
(`range (s x) ≤ range s`), but `E_{n+2,n+3} ∈ r(E₀₁)` has `e_{n+2}` in its image. -/

namespace R_44.P87

open R_44

/-- Right ideals (left ideals of `Rᵐᵒᵖ`) whose members have image inside `Vₙ`. -/
noncomputable def B (n : ℕ) : Ideal R_44ᵐᵒᵖ where
  carrier := {z | LinearMap.range (z.unop : End ℚ V_44) ≤ Vlt n}
  add_mem' {a b} ha hb := by
    rintro _ ⟨v, rfl⟩
    change (a.unop : End ℚ V_44) v + (b.unop : End ℚ V_44) v ∈ Vlt n
    exact Submodule.add_mem _ (ha ⟨v, rfl⟩) (hb ⟨v, rfl⟩)
  zero_mem' := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.zero_mem _
  smul_mem' c z hz := by
    rintro _ ⟨v, rfl⟩
    change (z.unop : End ℚ V_44) ((c.unop : End ℚ V_44) v) ∈ Vlt n
    exact hz ⟨_, rfl⟩

/-- A column bound for elements of `S` (junk `0` otherwise). -/
noncomputable def bound (z : R_44ᵐᵒᵖ) : ℕ :=
  haveI := Classical.propDecidable ((z.unop : End ℚ V_44) ∈ S_44)
  if h : (z.unop : End ℚ V_44) ∈ S_44 then Classical.choose h.2 else 0

theorem mem_B_bound {z : R_44ᵐᵒᵖ} (hz : (z.unop : End ℚ V_44) ∈ S_44) : z ∈ B (bound z) := by
  have hb : bound z = Classical.choose hz.2 := by rw [bound, dite_eq_left hz]
  rw [hb]
  exact range_le_Vlt hz.1 (Classical.choose_spec hz.2)

theorem B_mono {m n : ℕ} (h : m ≤ n) : B m ≤ B n := fun _ hz => hz.trans (Vlt_mono h)

/-- The generator `E₀₁` of the bad right ideal. -/
noncomputable def a : R_44ᵐᵒᵖ := MulOpposite.op (E 0 1)

/-- Elements of `r(E₀₁)` lie in `S`. -/
theorem mem_S_of_mul_eq_zero {z : R_44ᵐᵒᵖ} (hz : z * a = 0) : (z.unop : End ℚ V_44) ∈ S_44 := by
  have h0 : E 0 1 * z.unop = 0 := by
    have := congrArg MulOpposite.unop hz
    simpa [a] using this
  by_contra hS
  have hu : IsUnit z.unop := isUnit_iff.mpr hS
  obtain ⟨u, hu⟩ := hu
  have : E 0 1 = 0 := by
    have := congrArg (· * (↑u⁻¹ : R_44)) h0
    simpa [← hu, mul_assoc] using this
  exact E_ne_zero (by omega) this

end R_44.P87

open R_44 R_44.P87 in
/-- **`RING_000044` is not right coherent.** -/
@[dart_ring_property]
theorem not_P_87_right_R_44 : ¬ P_87.right R_44 := by
  intro h
  set I : Ideal R_44ᵐᵒᵖ := Ideal.span {a}
  have hfp : Module.FinitePresentation R_44ᵐᵒᵖ I := h I (Submodule.fg_span_singleton a)
  set l : R_44ᵐᵒᵖ →ₗ[R_44ᵐᵒᵖ] I :=
    LinearMap.toSpanSingleton R_44ᵐᵒᵖ I ⟨a, Ideal.mem_span_singleton_self a⟩
  have hl : Function.Surjective l := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨c, rfl⟩
  have hker : ∀ z, z ∈ LinearMap.ker l ↔ z * a = 0 := by
    intro z
    rw [LinearMap.mem_ker]
    constructor
    · intro h0; exact congrArg Subtype.val h0
    · intro h0; exact Subtype.ext h0
  obtain ⟨S, hS⟩ := Module.FinitePresentation.fg_ker l hl
  set n := S.sup bound
  have hle : LinearMap.ker l ≤ B n := by
    rw [← hS, Submodule.span_le]
    intro s hs
    have hsS : (s.unop : End ℚ V_44) ∈ S_44 :=
      mem_S_of_mul_eq_zero ((hker s).mp (hS ▸ Submodule.subset_span hs))
    exact B_mono (Finset.le_sup (f := bound) hs) (mem_B_bound hsS)
  have hmem : MulOpposite.op (E (n + 2) (n + 3)) ∈ LinearMap.ker l := by
    rw [hker]
    apply MulOpposite.unop_injective
    simp only [a, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero]
    exact E_mul_E_of_ne (by omega) (by omega) (by omega)
  have hB := hle hmem ⟨ev44 (n + 3), rfl⟩
  change ((E (n + 2) (n + 3) : R_44) : End ℚ V_44) (ev44 (n + 3)) ∈ Vlt n at hB
  rw [coe_E (by omega), muMat_ev, ite_eq_left rfl] at hB
  have h3 : (n + 2) ∈ (ev44 (n + 2)).support := by simp [ev44]
  have := (Finsupp.mem_supported ℚ _).mp hB h3
  change n + 2 < n at this
  omega

end

section

/-! ### `RING_000044` lacks ACC on left annihilators (`PROP_000089`)

With `X_n = {E_{i,i+1} : i ≥ n + 1}`, the left annihilators `f n = l(X_n)` form an ascending chain
and `E_{0,n+1} ∈ f (n+1) ∖ f n`: `E_{0,n+1} E_{i,i+1} = 0` for `i ≥ n + 2`, but
`E_{0,n+1} E_{n+1,n+2} = E_{0,n+2} ≠ 0`. -/

/-- `PROP_000089` (ACC on left annihilators) fails for `RING_000044`. -/
@[dart_ring_property]
theorem not_P_89_left_R_44 : ¬ P_89.left R_44 := by
  intro h
  obtain ⟨n, hn⟩ := h (fun n => {a : R_44 | ∀ i, n + 1 ≤ i → a * R_44.E i (i + 1) = 0})
    (fun n => ⟨{x | ∃ i, n + 1 ≤ i ∧ x = R_44.E i (i + 1)}, by
      ext a
      constructor
      · intro ha x ⟨i, hi, hx⟩
        rw [hx]
        exact ha i hi
      · intro ha i hi
        exact ha _ ⟨i, hi, rfl⟩⟩)
    (fun n a ha i hi => ha i (by omega))
  have hmem : (R_44.E 0 (n + 1) : R_44) ∈
      {a : R_44 | ∀ i, n + 1 + 1 ≤ i → a * R_44.E i (i + 1) = 0} := by
    intro i hi
    exact R_44.E_mul_E_of_ne (by omega) (by omega) (by omega)
  have := hn hmem (n + 1) le_rfl
  rw [R_44.E_mul_E (by omega) (by omega)] at this
  exact R_44.E_ne_zero (by omega) this

end

section

open Module (End)

/-! ### `RING_000044` is left semi-Noetherian (`PROP_000176`)

`R_44 = ℚ·1 + S` is local with `J = S` (`R_44_jacobson_eq`), and it is `J`-adically separated:
`F n = {x | x eⱼ ∈ V_{j+1-n} ∀ j}` (entries only on superdiagonals of distance `≥ n`) is a
filtration of left ideals with `F 0 = R`, `J · F n ⊆ F (n+1)` and `⋂ F n = 0`.  So the local
separated criterion `P_176_left_of_isLocalRing_of_filtration` (C4) applies. -/

namespace R_44

/-- The `n`-th superdiagonal filtration step, as a left ideal. -/
noncomputable def F (n : ℕ) : Ideal R_44 where
  carrier := {x | ∀ j, (x : End ℚ V_44) (ev44 j) ∈ Vlt (j + 1 - n)}
  add_mem' {a b} ha hb j := by
    change (a : End ℚ V_44) (ev44 j) + (b : End ℚ V_44) (ev44 j) ∈ _
    exact Submodule.add_mem _ (ha j) (hb j)
  zero_mem' j := by
    change (0 : End ℚ V_44) (ev44 j) ∈ _
    exact Submodule.zero_mem _
  smul_mem' c x hx j := by
    change (c : End ℚ V_44) ((x : End ℚ V_44) (ev44 j)) ∈ _
    exact R_44.map_Vlt_le_of_mem c _ ⟨_, hx j, rfl⟩

theorem F_zero : F 0 = ⊤ := by
  refine eq_top_iff.mpr fun x _ j => ?_
  exact R_44.map_Vlt_le_of_mem x _ ⟨_, ev_mem_Vlt (by omega), rfl⟩

theorem mul_mem_F (n : ℕ) (a : R_44) (ha : a ∈ Ring.jacobson R_44) (b : R_44) (hb : b ∈ F n) :
    a * b ∈ F (n + 1) := by
  have haJ : a ∈ R_44.J := by
    have : a ∈ (Ring.jacobson R_44 : Set R_44) := ha
    rwa [R_44_jacobson_eq] at this
  intro j
  change (a : End ℚ V_44) ((b : End ℚ V_44) (ev44 j)) ∈ _
  have h := map_Vlt_le_pred (R_44.mem_J_iff.mp haJ).1 (j + 1 - n) ⟨_, hb j, rfl⟩
  rwa [Nat.sub_sub] at h

theorem eq_zero_of_mem_F (x : R_44) (hx : ∀ n, x ∈ F n) : x = 0 := by
  refine R_44_coe_injective (End_ext_ev fun j => ?_)
  have h := hx (j + 1) j
  rw [Nat.sub_self, Vlt_zero, Submodule.mem_bot] at h
  rw [h]
  rfl

end R_44

/-- **`RING_000044` is left semi-Noetherian**: local and `J`-adically separated (C4). -/
@[dart_ring_property]
theorem P_176_left_R_44 : P_176.left R_44 :=
  SemiNoetherianLocalSeparated.P_176_left_of_isLocalRing_of_filtration R_44.F
    R_44.F_zero R_44.mul_mem_F R_44.eq_zero_of_mem_F

end

section

open Module (End)

/-! ### `RING_000044` is not subdirectly irreducible (`PROP_000178`)

For `n : ℕ` let `I_n = {x ∈ S | x e_k = 0 for all k < n}`, the elements of `S` whose first `n`
columns vanish.  Each `I_n` is a two-sided ideal (every element of `R` preserves `Vₙ`), it contains
`E_{0,n+1} ≠ 0`, and `⋂ I_n = 0`.  So a nonzero ideal lying in all nonzero ideals would lie in some
`I_{k+1}` while having a nonzero column `k`. -/

namespace R_44

theorem kills_Vlt {f : End ℚ V_44} {n : ℕ} (h : ∀ k < n, f (ev44 k) = 0) {v : V_44}
    (hv : v ∈ Vlt n) : f v = 0 := by
  rw [Vlt_eq_span] at hv
  refine Submodule.span_induction ?_ (map_zero f) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hv
  rintro _ ⟨k, hk, rfl⟩
  exact h k hk

/-- `I_n`: the elements of `S` whose first `n` columns vanish. -/
noncomputable def colIdeal (n : ℕ) : TwoSidedIdeal R_44 :=
  TwoSidedIdeal.mk' {x | x ∈ R_44.J ∧ ∀ k < n, (x : End ℚ V_44) (ev44 k) = 0}
    ⟨R_44.mem_Jideal.1 R_44.Jideal.zero_mem, fun k _ => rfl⟩
    (fun {x y} hx hy => ⟨R_44.mem_Jideal.1 (R_44.Jideal.add_mem (R_44.mem_Jideal.2 hx.1) (R_44.mem_Jideal.2 hy.1)),
      fun k hk => by
        change ((x : End ℚ V_44) + (y : End ℚ V_44)) (ev44 k) = 0
        rw [LinearMap.add_apply, hx.2 k hk, hy.2 k hk, add_zero]⟩)
    (fun {x} hx => ⟨R_44.mem_Jideal.1 (R_44.Jideal.neg_mem (R_44.mem_Jideal.2 hx.1)),
      fun k hk => by
        change (-(x : End ℚ V_44)) (ev44 k) = 0
        rw [LinearMap.neg_apply, hx.2 k hk, neg_zero]⟩)
    (fun {r x} hx => ⟨R_44.mem_Jideal.1 (R_44.Jideal.mul_mem_left r _ (R_44.mem_Jideal.2 hx.1)),
      fun k hk => by
        change ((r : End ℚ V_44) * (x : End ℚ V_44)) (ev44 k) = 0
        rw [mul_apply_eq_comp, hx.2 k hk, map_zero]⟩)
    (fun {x r} hx => ⟨R_44.mem_Jideal.1 (R_44.Jideal.mul_mem_right _ r (R_44.mem_Jideal.2 hx.1)),
      fun k hk => by
        change ((x : End ℚ V_44) * (r : End ℚ V_44)) (ev44 k) = 0
        rw [mul_apply_eq_comp]
        refine kills_Vlt hx.2 ?_
        have hmem : (r : End ℚ V_44) (ev44 k) ∈ Vlt (k + 1) :=
          R_44.map_Vlt_le_of_mem r (k + 1) ⟨ev44 k, ev_mem_Vlt (Nat.lt_succ_self k), rfl⟩
        exact Vlt_mono hk hmem⟩)

theorem mem_colIdeal {n : ℕ} {x : R_44} :
    x ∈ colIdeal n ↔ x ∈ R_44.J ∧ ∀ k < n, (x : End ℚ V_44) (ev44 k) = 0 := by
  simp [colIdeal, TwoSidedIdeal.mem_mk']

theorem colIdeal_ne_bot (n : ℕ) : colIdeal n ≠ ⊥ := by
  intro h
  have hmem : (R_44.E 0 (n + 1) : R_44) ∈ colIdeal n := by
    rw [mem_colIdeal]
    refine ⟨R_44.mem_J_iff.2 ?_, fun k hk => ?_⟩
    · rw [R_44.coe_E (by omega)]
      exact muMat_mem_S_44 (by omega)
    · rw [R_44.coe_E (by omega), muMat_ev]
      exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  rw [h, TwoSidedIdeal.mem_bot] at hmem
  exact R_44.E_ne_zero (by omega) hmem

end R_44

/-- `PROP_000178` (subdirectly irreducible) fails for `RING_000044`. -/
@[dart_ring_property]
theorem not_P_178_R_44 : ¬ P_178 R_44 := by
  rintro ⟨I, hI, hmin⟩
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hI (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot _).2 (hc x hx))
  obtain ⟨k, hk⟩ : ∃ k, (x : End ℚ V_44) (ev44 k) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx0 (R_44_coe_injective (End_ext_ev fun j => by rw [hc j]; rfl))
  have h := hmin _ (R_44.colIdeal_ne_bot (k + 1)) hxI
  exact hk ((R_44.mem_colIdeal.1 h).2 k (Nat.lt_succ_self k))

end

end DartLean
