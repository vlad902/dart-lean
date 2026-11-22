module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_16.Def
public import DartLean.Slop.Socle.SemiArtinianVRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_100189` — a von Neumann regular ring is left semi-Artinian iff right semi-Artinian

**Citation** (`T_100189/CITE.yaml`): A. A. Tuganbaev, *Rings Close to Regular*, Kluwer (2002),
Proposition 7.14(1), p. 80.

`T_100189_iff` is DaRT's original statement.  **Generalization** (`T_100189_fullySemiprime`,
row `T_100189/LOG_2.yaml` as `T_100189_2`): *fully semiprime* (`P_16`) in place of von Neumann regular.  This is
also Tuganbaev's Proposition 7.14(1), whose first condition is "every nonzero factor ring is
semiprime with a minimal one-sided ideal": a fully semiprime left semi-Artinian ring satisfies it,
hence is regular (`P_14_of_P_16_of_P_177_left`, row `T_100189/LOG.yaml`).  The Lean proof of
that step is `isVonNeumannRegular_of_factorSemiprime_of_P_177_left`
(`DartLean/Slop/Socle/SemiArtinianVRing.lean`, Loewy induction); then `T_100189` applies.

Proof.  Two general facts and one regular-ring fact.
* `P_177_left_of_forall_twoSided` (any ring): `R` is left semi-Artinian as soon as every proper
  **two-sided** ideal `T` is covered by some left ideal (i.e. `R ⧸ T` has a minimal left ideal).
  Given a proper left ideal `N`, take (Zorn) a maximal two-sided `T ≤ N`; the sum of the left
  ideals covering `T` is two-sided and strictly above `T`, so it is not inside `N`, and some
  cover `A` of `T` with `A ⊄ N` gives the cover `N ⊔ A` of `N` (modular law).
* A left ideal covers `T` iff `LeftCover T`: some `e ∉ T` with `e ∈ T + R s e` whenever
  `s e ∉ T` — an elementwise condition.
* For a von Neumann regular ring and two-sided `T`, `LeftCover T ⟹ RightCover T` (the mirror
  condition): make `e` idempotent; for `e s ∉ T` write `e s = e s z e s`, `g = e s z e`; then
  `g ∉ T`, `LeftCover` gives `e ∈ T + R g`, and `e g = g = g²` force `e - g ∈ T`, so
  `e ∈ T + e s R`.  `RightCover T` in `R` is `LeftCover Tᵒᵖ` in `Rᵐᵒᵖ`. -/

variable {R : Type u} [Ring R]

namespace T_100189Aux

/-- `M` covers `N` in the lattice of left ideals (the shape `P_177` uses). -/
def Covers (N M : Ideal R) : Prop :=
  N ≤ M ∧ M ≠ N ∧ ∀ M' : Ideal R, N ≤ M' → M' ≤ M → M' = N ∨ M' = M

/-- Elementwise form of "some left ideal covers `T`". -/
def LeftCover (T : Ideal R) : Prop :=
  ∃ e ∉ T, ∀ s : R, s * e ∉ T → ∃ t ∈ T, ∃ r : R, e = t + r * s * e

/-- The mirror of `LeftCover`. -/
def RightCover (T : Ideal R) : Prop :=
  ∃ e ∉ T, ∀ s : R, e * s ∉ T → ∃ t ∈ T, ∃ r : R, e = t + e * s * r

theorem leftCover_of_covers {T A : Ideal R} (h : Covers T A) : LeftCover T := by
  obtain ⟨hle, hne, hmin⟩ := h
  obtain ⟨x, hxA, hxT⟩ : ∃ x ∈ A, x ∉ T := by
    by_contra hc
    push Not at hc
    exact hne (le_antisymm hc hle)
  refine ⟨x, hxT, fun s hs => ?_⟩
  have hM : T ⊔ Ideal.span {s * x} ≤ A :=
    sup_le hle ((Ideal.span_singleton_le_iff_mem _).mpr (A.smul_mem s hxA))
  rcases hmin _ le_sup_left hM with h | h
  · exact absurd (h ▸ Submodule.mem_sup_right (Ideal.subset_span rfl)) hs
  · obtain ⟨t, ht, y, hy, hxy⟩ := Submodule.mem_sup.mp (h ▸ hxA : x ∈ T ⊔ Ideal.span {s * x})
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨t, ht, r, by rw [mul_assoc r s x, hr, hxy]⟩

theorem covers_of_leftCover {T : Ideal R} (h : LeftCover T) : ∃ A, Covers T A := by
  obtain ⟨e, heT, he⟩ := h
  refine ⟨T ⊔ Ideal.span {e}, le_sup_left, fun hc => heT ?_, fun M' h1 h2 => ?_⟩
  · exact hc ▸ Submodule.mem_sup_right (Ideal.subset_span rfl)
  by_cases hM : M' ≤ T
  · exact Or.inl (le_antisymm hM h1)
  right
  refine le_antisymm h2 (sup_le h1 ((Ideal.span_singleton_le_iff_mem _).mpr ?_))
  obtain ⟨m, hmM, hmT⟩ := Set.not_subset.mp hM
  obtain ⟨t, ht, y, hy, rfl⟩ := Submodule.mem_sup.mp (h2 hmM)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have hre : r * e ∉ T := fun hc => hmT (T.add_mem ht hc)
  have hreM : r * e ∈ M' := by
    have := M'.sub_mem hmM (h1 ht)
    rwa [add_sub_cancel_left] at this
  obtain ⟨t', ht', r', he'⟩ := he r hre
  rw [he', mul_assoc]
  exact M'.add_mem (h1 ht') (M'.smul_mem r' hreM)

/-- **Regular rings: a left cover of a two-sided ideal yields a right cover.** -/
theorem rightCover_of_leftCover (hvnr : IsVonNeumannRegular R) {T : Ideal R} [T.IsTwoSided]
    (h : LeftCover T) : RightCover T := by
  obtain ⟨x, hxT, hx⟩ := h
  obtain ⟨y, hy⟩ := hvnr x
  -- `e = y x` is an idempotent with the `LeftCover` property
  set e := y * x with he_def
  have hee : e * e = e := by rw [he_def, mul_assoc, ← mul_assoc x, ← hy]
  have heT : e ∉ T := fun hc => hxT (by rw [hy, mul_assoc]; exact Ideal.mul_mem_left T x hc)
  have hcov : ∀ s : R, s * e ∉ T → ∃ t ∈ T, ∃ r : R, e = t + r * s * e := by
    intro s hs
    have hs' : (s * y) * x ∉ T := by rwa [mul_assoc]
    obtain ⟨t, ht, r, hr⟩ := hx (s * y) hs'
    refine ⟨y * t, Ideal.mul_mem_left T y ht, y * r, ?_⟩
    have h' : y * x = y * (t + r * (s * y) * x) := congrArg (y * ·) hr
    rw [he_def]
    conv_lhs => rw [h']
    simp only [mul_add, mul_assoc]
  refine ⟨e, heT, fun s hs => ?_⟩
  obtain ⟨z, hz⟩ := hvnr (e * s)
  set g := e * s * z * e with hg
  have hgs : g * s = e * s := by
    rw [hg]
    conv_rhs => rw [hz]
    simp only [mul_assoc]
  have hgT : g ∉ T := fun hc => hs (hgs ▸ Ideal.mul_mem_right s T hc)
  obtain ⟨t, ht, r, hr⟩ := hcov (e * s * z) hgT
  have heg : e * g = g := by rw [hg]; simp only [← mul_assoc, hee]
  have hge : g * e = g := by rw [hg, mul_assoc _ e e, hee]
  have hgg : g * g = g := by
    calc g * g = g * e * s * z * e := by rw [hg]; simp only [mul_assoc]
      _ = g := by rw [hge, hgs]
  have h1 : e = t + r * g := by rw [hr, hg]; simp only [mul_assoc]
  have h2 : g = t * g + r * g := by
    conv_lhs => rw [← heg]
    rw [h1, add_mul, mul_assoc r g g, hgg]
  have h3 : r * g = g - t * g := by rw [eq_sub_iff_add_eq, add_comm]; exact h2.symm
  refine ⟨t - t * g, T.sub_mem ht (Ideal.mul_mem_right g T ht), z * e, ?_⟩
  have h4 : e * s * (z * e) = g := by rw [hg]; simp only [mul_assoc]
  rw [h4]
  conv_lhs => rw [h1, h3]
  abel

/-- **Two-sided Loewy criterion** (any ring): if every proper two-sided ideal is covered by a left
ideal, then `R` is left semi-Artinian. -/
theorem P_177_left_of_forall_twoSided
    (H : ∀ T : Ideal R, T.IsTwoSided → T ≠ ⊤ → ∃ A, Covers T A) : P_177.left R := by
  intro N hN
  -- a maximal two-sided ideal inside `N`
  set S : Set (Ideal R) := {T : Ideal R | T.IsTwoSided ∧ T ≤ N} with hS
  have hbotS : (⊥ : Ideal R) ∈ S := ⟨inferInstance, bot_le⟩
  obtain ⟨T, ⟨hT2, hTN⟩, hTmax⟩ := zorn_le₀ S (by
    intro c hcS hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, hbotS, by simp⟩
    · refine ⟨sSup c, ⟨⟨fun b hx => ?_⟩, sSup_le fun I hI => (hcS hI).2⟩,
        fun z hz => le_sSup hz⟩
      obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed hne hchain.directedOn).mp hx
      have : Ideal.IsTwoSided J := (hcS hJc).1
      exact le_sSup hJc (Ideal.mul_mem_right b J hxJ))
  have hTtop : T ≠ ⊤ := fun h => hN (top_le_iff.mp (h ▸ hTN))
  -- the "socle over `T`"
  set C : Set (Ideal R) := {A | Covers T A} with hC
  have hTC : ∀ A ∈ C, T ≤ A := fun A hA => hA.1
  obtain ⟨A₀, hA₀⟩ := H T hT2 hTtop
  have hTsoc : T ≤ sSup C := (hTC A₀ hA₀).trans (le_sSup (show A₀ ∈ C from hA₀))
  have hsoc2 : (sSup C).IsTwoSided := by
    refine ⟨fun {x} b hx => ?_⟩
    have key : sSup C ≤ Submodule.comap (LinearMap.mulRight R b) (sSup C) := by
      refine sSup_le fun A hA => ?_
      rw [← Submodule.map_le_iff_le_comap]
      set M := T ⊔ Submodule.map (LinearMap.mulRight R b) A with hM
      have hTM : T ≤ M := le_sup_left
      suffices hMC : M = T ∨ Covers T M by
        rcases hMC with h | h
        · exact le_sup_right.trans (h ▸ hTsoc : M ≤ sSup C)
        · exact le_sup_right.trans (le_sSup h)
      by_cases hMT : M = T
      · exact Or.inl hMT
      refine Or.inr ⟨hTM, hMT, fun M' h1 h2 => ?_⟩
      have hTcomap : T ≤ Submodule.comap (LinearMap.mulRight R b) M' ⊓ A :=
        le_inf (fun t ht => h1 (Ideal.mul_mem_right b T ht)) (hTC A hA)
      rcases hA.2.2 _ hTcomap inf_le_right with h | h
      · left
        refine le_antisymm (fun m hm => ?_) h1
        obtain ⟨t, ht, y, hy, rfl⟩ := Submodule.mem_sup.mp (h2 hm)
        obtain ⟨a, haA, rfl⟩ := Submodule.mem_map.mp hy
        have hab : a * b ∈ M' := by
          have := M'.sub_mem hm (h1 ht)
          rwa [add_sub_cancel_left] at this
        have haT : a ∈ T := h ▸ (⟨hab, haA⟩ :
          a ∈ Submodule.comap (LinearMap.mulRight R b) M' ⊓ A)
        exact T.add_mem ht (Ideal.mul_mem_right b T haT)
      · right
        refine le_antisymm h2 (sup_le h1 ?_)
        rw [Submodule.map_le_iff_le_comap]
        exact h ▸ inf_le_left
    exact key hx
  -- `sSup C` is two-sided and strictly above `T`, so it is not inside `N`
  have hsocN : ¬ sSup C ≤ N := by
    intro hle
    have := hTmax ⟨hsoc2, hle⟩ hTsoc
    exact hA₀.2.1 (le_antisymm ((le_sSup (show A₀ ∈ C from hA₀)).trans this) hA₀.1)
  obtain ⟨A, hAC, hAN⟩ : ∃ A ∈ C, ¬ A ≤ N := by
    by_contra hc
    push Not at hc
    exact hsocN (sSup_le hc)
  -- `N ⊔ A` covers `N`
  refine ⟨N ⊔ A, le_sup_left, fun hc => hAN (le_sup_right.trans hc.le), fun M' h1 h2 => ?_⟩
  have hmod : (N ⊔ A) ⊓ M' = N ⊔ A ⊓ M' := sup_inf_assoc_of_le A h1
  have hM' : M' = N ⊔ A ⊓ M' := by rw [← hmod, inf_eq_right.mpr h2]
  rcases hAC.2.2 (A ⊓ M') (le_inf (hTC A hAC) (hTN.trans h1)) inf_le_left with h | h
  · left; rw [hM', h, sup_eq_left.mpr hTN]
  · right; rw [hM', h]

end T_100189Aux

open T_100189Aux MulOpposite

/-- One direction of **T_100189**: a von Neumann regular left semi-Artinian ring is right
semi-Artinian. -/
theorem P_177_right_of_left (h14 : P_14 R) (h : P_177.left R) : P_177.right R := by
  refine P_177_left_of_forall_twoSided (R := Rᵐᵒᵖ) fun T' hT' hne => ?_
  -- the corresponding two-sided ideal of `R`
  let T : Ideal R :=
    { carrier := {x | op x ∈ T'}
      add_mem' := fun ha hb => by simpa using T'.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        change op (c * x) ∈ T'
        rw [op_mul]
        exact Ideal.mul_mem_right (op c) T' hx }
  have hmemT : ∀ x : R, x ∈ T ↔ op x ∈ T' := fun x => Iff.rfl
  have hT2 : T.IsTwoSided := ⟨fun {x} b hx => by
    rw [hmemT, op_mul]
    exact T'.smul_mem (op b) hx⟩
  have hTne : T ≠ ⊤ := fun hc => hne (by
    rw [eq_top_iff]
    intro y _
    have : y.unop ∈ T := hc ▸ Submodule.mem_top
    have := (hmemT _).mp this
    rwa [op_unop] at this)
  obtain ⟨M, hM⟩ := h T hTne
  obtain ⟨e, heT, he⟩ := rightCover_of_leftCover h14 (leftCover_of_covers hM)
  refine covers_of_leftCover ⟨op e, heT, fun s hs => ?_⟩
  have hs' : e * s.unop ∉ T := by
    rw [hmemT, op_mul, op_unop]; exact hs
  obtain ⟨t, ht, r, hr⟩ := he s.unop hs'
  refine ⟨op t, ht, op r, ?_⟩
  conv_lhs => rw [hr]
  simp [mul_assoc]

/-- **T_100189** (DaRT `variety: 1`): *for a von Neumann regular ring, right semi-Artinian ⟺ left
semi-Artinian*. -/
theorem T_100189_iff :
    P_14 R ∧ P_177.right R ↔ P_14 R ∧ P_177.left R :=
  and_congr_right_iff.mpr fun h14 => by
  refine ⟨fun h => ?_, P_177_right_of_left h14⟩
  have h' := P_177_right_of_left (R := Rᵐᵒᵖ) (P_14.symmetric h14) h
  exact P_177.well_defined (RingEquiv.opOp R).symm h'

/-- A fully semiprime ring (`P_16`) has every factor ring semiprime (`FactorSemiprime`); the case
`I = ⊤` is trivial. -/
theorem factorSemiprime_of_P_16 (h16 : P_16 R) : FactorSemiprime R := by
  intro I _ a ha
  by_cases htop : I = ⊤
  · rw [htop]; exact Submodule.mem_top
  have hJ : I.toTwoSided ≠ ⊤ := fun hc => htop (by
    rw [eq_top_iff]
    intro x _
    have : x ∈ I.toTwoSided := hc ▸ TwoSidedIdeal.mem_top (x := x)
    simpa using this)
  simpa using (semiprime_quotient_iff _).mp (h16 _ hJ) a (fun r => by simpa using ha r)

/-- **Fully semiprime `∧` left semi-Artinian `⟹` von Neumann regular** (Tuganbaev, *Rings Close
to Regular*, Prop. 7.14(1); row `T_100189/LOG.yaml`). -/
theorem P_14_of_P_16_of_P_177_left (h16 : P_16 R) (h : P_177.left R) : P_14 R :=
  isVonNeumannRegular_of_factorSemiprime_of_P_177_left (factorSemiprime_of_P_16 h16) h

/-- **Generalized T_100189** (row `T_100189/LOG_2.yaml` as `T_100189_2`): *for a fully semiprime ring, right
semi-Artinian ⟺ left semi-Artinian* (Tuganbaev, *Rings Close to Regular*, Prop. 7.14(1)). -/
theorem T_100189_fullySemiprime (h16 : P_16 R) : P_177.right R ↔ P_177.left R := by
  refine ⟨fun h => ?_, fun h => ((and_congr_right_iff.mp T_100189_iff (P_14_of_P_16_of_P_177_left h16 h))).mpr h⟩
  have h14 : P_14 R := (SymmetricRingProperty.symmetric_iff R P_14).mpr
    (P_14_of_P_16_of_P_177_left (R := Rᵐᵒᵖ) (P_16.symmetric h16) h)
  exact ((and_congr_right_iff.mp T_100189_iff h14)).mp h

/-- **T_100189**, the row as recorded in `T_100189/LOG.yaml`: fully semiprime ∧ left semi-Artinian ⟹
von Neumann regular. -/
@[dart_ring_theorem]
theorem T_100189 : P_16 R ∧ P_177.left R → P_14 R :=
  fun ⟨h16, h⟩ => P_14_of_P_16_of_P_177_left h16 h

/-- **T_100189_2**, the row recorded in `T_100189/LOG_2.yaml`: fully semiprime ∧ left semi-Artinian ⟹
right semi-Artinian (the mirror is the other half of `T_100189_fullySemiprime`). -/
@[dart_ring_theorem]
theorem T_100189_2 : P_16 R ∧ P_177.left R → P_177.right R :=
  fun ⟨h16, h⟩ => (T_100189_fullySemiprime h16).mpr h

end DartLean
