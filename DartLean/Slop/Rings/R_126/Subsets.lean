module

public import DartLean.Slop.Rings.R_126.Def
public import DartLean.Slop.Triangular.TriangularJacobson
public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.Rings.R_126.Uniform
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_126.Properties

@[expose] public section

namespace DartLean

/-- **Nilpotents** of the triangular ring `[[ℤ, S/M], [0, S]]` (`S` the Weyl algebra): the
matrices with vanishing diagonal, since the diagonal `ℤ × S` is reduced. -/
@[dart_ring_fact]
theorem R_126_nilpotents_eq (prm : R_126.Param) :
    nilpotents (R_126 prm) = {x | TrivSqZeroExt.fst x = 0} := by
  have : IsDomain R_66 := R_66_isDomain
  exact nilpotents_trivSqZeroExt_of_isReduced (R := ℤ × R_66) (M := R_126N prm)

/-- **The prime radical** (`SUBSET_000011`): the elements with vanishing diagonal, since the
diagonal is reduced and the off-diagonal part is a nilpotent ideal. -/
theorem R_126_mem_primeRadical_iff (prm : R_126.Param) (x : (R_126 prm)) :
    x ∈ primeRadical (R_126 prm) ↔ TrivSqZeroExt.fst x = 0 := by
  have : IsDomain R_66 := R_66_isDomain
  exact TrivSqZeroExt.mem_primeRadical_iff_of_isReduced (R := ℤ × R_66) (M := R_126N prm) (x := x)

/-- `primeRadical (R_126 prm)` as a set (`R_126_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_126_primeRadical_eq (prm : R_126.Param) :
    (primeRadical (R_126 prm) : Set ((R_126 prm))) = {x : (R_126 prm) | TrivSqZeroExt.fst x = 0} :=
  Set.ext fun y => R_126_mem_primeRadical_iff (x := y)

/-- The Jacobson radical of `R_126`: its prime radical, the radical being nilpotent (`T_100448`). -/
@[dart_ring_fact]
theorem R_126_jacobson_eq (prm : R_126.Param) :
    (Ring.jacobson (R_126 prm) : Set (R_126 prm)) = {x : R_126 prm | TrivSqZeroExt.fst x = 0} :=
  (T_100448 (P_21_R_126 prm)).trans (R_126_primeRadical_eq prm)

/-- A unit of `[[ℤ, S/M], [0, S]]` (`S = A₁(ℚ)`) is a matrix with diagonal entries units:
`±1 ∈ ℤ` and a nonzero scalar of the Weyl algebra. -/
theorem R_126_mem_units_iff (prm : R_126.Param) (x : R_126 prm) :
    x ∈ units (R_126 prm) ↔ ((TrivSqZeroExt.fst x).1 = 1 ∨ (TrivSqZeroExt.fst x).1 = -1) ∧
      ∃ c : ℚ, c ≠ 0 ∧ (TrivSqZeroExt.fst x).2 = algebraMap ℚ R_66 c := by
  refine (TrivSqZeroExt.isUnit_iff_isUnit_fst (R := ℤ × R_66) (M := R_126N prm) (x := x)).trans ?_
  rw [Prod.isUnit_iff, Int.isUnit_iff]
  exact and_congr Iff.rfl (R_66_mem_units_iff _)

/-- `units (R_126 prm)` as a set (`R_126_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_126_units_eq (prm : R_126.Param) :
    (units (R_126 prm) : Set (R_126 prm)) =
      {x : R_126 prm | ((TrivSqZeroExt.fst x).1 = 1 ∨ (TrivSqZeroExt.fst x).1 = -1) ∧ ∃ c : ℚ, c ≠ 0
        ∧ (TrivSqZeroExt.fst x).2 = algebraMap ℚ R_66 c} :=
  Set.ext fun y => R_126_mem_units_iff (x := y)

/-- **Idempotents** of `[[ℤ, S/M], [0, S]]`: `0`, `1`, and the matrices `[[1, n], [0, 0]]`,
`[[0, n], [0, 1]]` with arbitrary `n ∈ S/M` (both diagonal rings have only trivial idempotents). -/
theorem R_126_mem_idempotents_iff (prm : R_126.Param) (x : R_126 prm) :
    x ∈ idempotents (R_126 prm) ↔
      x = 0 ∨ x = 1 ∨ TrivSqZeroExt.fst x = (1, 0) ∨ TrivSqZeroExt.fst x = (0, 1) := by
  have : IsDomain R_66 := R_66_isDomain
  have hZ : ∀ a : ℤ, a * a = a ↔ a = 0 ∨ a = 1 := fun a => IsIdempotentElem.iff_eq_zero_or_one
  have hS : ∀ b : R_66, b * b = b ↔ b = 0 ∨ b = 1 := fun b => IsIdempotentElem.iff_eq_zero_or_one
  have hsnd : ∀ (a : ℤ) (b : R_66) (n : R_126N prm),
      ((a, b) : ℤ × R_66) • n + MulOpposite.op ((a, b) : ℤ × R_66) • n = a • n + (MulOpposite.op b : R_66op) • n :=
    fun a b n => rfl
  have key : ∀ y z : R_126 prm, y = z ↔ y.fst = z.fst ∧ y.snd = z.snd :=
    fun y z => TrivSqZeroExt.ext_iff
  have h0 : (0 : R_126 prm).fst = 0 ∧ (0 : R_126 prm).snd = 0 := ⟨rfl, rfl⟩
  have h1 : (1 : R_126 prm).fst = 1 ∧ (1 : R_126 prm).snd = 0 := ⟨rfl, rfl⟩
  change x * x = x ↔ _
  rw [key, key, key, R_126.fst_mul, R_126.snd_mul, h0.1, h0.2, h1.1, h1.2]
  obtain ⟨⟨a, b⟩, n⟩ := x
  change ((a, b) * (a, b) = (a, b) ∧ ((a, b) : ℤ × R_66) • n + MulOpposite.op ((a, b) : ℤ × R_66) • n = n) ↔
    ((a, b) = (0 : ℤ × R_66) ∧ n = 0) ∨ ((a, b) = (1 : ℤ × R_66) ∧ n = 0) ∨
      (a, b) = ((1 : ℤ), (0 : R_66)) ∨ (a, b) = ((0 : ℤ), (1 : R_66))
  rw [hsnd, Prod.mk_mul_mk, Prod.mk.injEq, hZ, hS]
  simp only [Prod.mk_eq_zero, Prod.mk_eq_one, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hn⟩
    · left; simpa using hn.symm
    · right; right; right; exact ⟨rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl⟩
    · right; left
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      have h2 : n + n = n := by simpa using hn
      simpa using h2
  · rintro (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- `idempotents (R_126 prm)` as a set (`R_126_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_126_idempotents_eq (prm : R_126.Param) :
    (idempotents (R_126 prm) : Set (R_126 prm)) =
      {x : R_126 prm | x = 0 ∨ x = 1 ∨ TrivSqZeroExt.fst x = (1, 0) ∨ TrivSqZeroExt.fst x = (0, 1)}
        :=
  Set.ext fun y => R_126_mem_idempotents_iff (x := y)

/-! ### The right socle: `[[0, S/M], [0, 0]]` -/

/-- **`SUB_7` (right socle) for `RING_000126`**: the off-diagonal `[[0, S/M], [0, 0]]`.  The right
socle is killed by the radical `⊇ [[0, S/M], [0, 0]]` on the left, which forces the `ℤ`-entry to
vanish (`S/M` is a `ℚ`-space); its `S`-entry lies in the right socle of the Weyl algebra, which is
`0` (`R_66_socle_op_eq`); and `[[0, n], [0, 0]]·R = [[0, n S], [0, 0]]` is minimal because `S/M` is
a simple right `S`-module. -/
theorem R_126_mem_socle_op_iff (prm : R_126.Param) (X : (R_126 prm)ᵐᵒᵖ) :
    X ∈ Ring.socle (R_126 prm)ᵐᵒᵖ ↔ TrivSqZeroExt.fst X.unop = 0 := by
  let T := TrivSqZeroExt (ℤ × R_66) (R_126N prm)
  let inr' : R_126N prm → R_126 prm := fun m => show T from TrivSqZeroExt.inr m
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective X
  rw [MulOpposite.unop_op]
  constructor
  · intro hx
    have hz : ∀ n : R_126N prm, x.fst.1 • n = 0 := by
      intro n
      have hJ : MulOpposite.op (inr' n) ∈ Ring.jacobson (R_126 prm)ᵐᵒᵖ :=
        TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr
          (TrivSqZeroExt.mem_jacobson_iff.mpr (by simp [inr']))
      have h := jacobson_mul_socle_eq_zero hJ hx
      rw [← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff] at h
      have h2 : TrivSqZeroExt.snd ((show T from x) * TrivSqZeroExt.inr n) = 0 :=
        congrArg TrivSqZeroExt.snd h
      rw [TrivSqZeroExt.snd_mul] at h2
      simpa [R_126.smul_def] using h2
    have hn1 : (Submodule.Quotient.mk (1 : R_66op) : R_126N prm) ≠ 0 := by
      rw [Ne, Submodule.Quotient.mk_eq_zero]
      exact fun h => prm.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    have h1 : x.fst.1 = 0 := by
      by_contra h0
      exact hn1 (DartLean.R_126.int_smul_eq_zero prm h0 (hz _))
    have hS : MulOpposite.op x.fst.2 ∈ Ring.socle R_66ᵐᵒᵖ :=
      map_mem_socle_of_surjective
        (RingHom.op ((RingHom.snd ℤ R_66).comp
          (TrivSqZeroExt.fstRingHom (ℤ × R_66) (R_126N prm))))
        (fun s => ⟨MulOpposite.op (show R_126 prm from TrivSqZeroExt.inl ((0 : ℤ), s.unop)),
          by simp⟩) hx
    rw [R_66_socle_op_eq, Ideal.mem_bot, MulOpposite.op_eq_zero_iff] at hS
    exact Prod.ext h1 hS
  · intro hx
    have hxe : x = inr' x.snd :=
      TrivSqZeroExt.ext (by simpa [inr'] using hx) (by simp [inr'])
    rw [hxe]
    set n := x.snd
    by_cases hn : n = 0
    · rw [hn, show inr' 0 = 0 from TrivSqZeroExt.inr_zero _, MulOpposite.op_zero]
      exact zero_mem _
    have hne : MulOpposite.op (inr' n) ≠ 0 := by
      rw [Ne, MulOpposite.op_eq_zero_iff]
      exact fun h => hn (TrivSqZeroExt.inr_injective (h.trans (TrivSqZeroExt.inr_zero _).symm))
    have hmul : ∀ (r : (R_126 prm)ᵐᵒᵖ) (m : R_126N prm),
        r * MulOpposite.op (inr' m) =
          MulOpposite.op (inr' ((MulOpposite.op r.unop.fst.2 : R_66op) • m)) := by
      intro r m
      rw [← MulOpposite.op_unop r, ← MulOpposite.op_mul, MulOpposite.unop_op]
      congr 1
      change (TrivSqZeroExt.inr m : T) * (show T from r.unop) = TrivSqZeroExt.inr _
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [TrivSqZeroExt.fst_mul]
        simp
      · rw [TrivSqZeroExt.snd_mul]
        simp [R_126.op_smul_def]
    have hsimple := DartLean.R_126N_isSimpleModule_op prm
    refine le_socle_of_isAtom (isAtom_span_singleton hne fun y hy hy0 => ?_)
      (Ideal.mem_span_singleton_self _)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [smul_eq_mul, hmul] at hy0 ⊢
    set s : R_66op := MulOpposite.op r.unop.fst.2
    have hsn : s • n ≠ 0 := fun h => hy0 (by
      rw [h, show inr' 0 = 0 from TrivSqZeroExt.inr_zero _, MulOpposite.op_zero])
    have htop : (R_66op ∙ (s • n) : Submodule R_66op (R_126N prm)) = ⊤ :=
      (eq_bot_or_eq_top (R_66op ∙ (s • n))).resolve_left
        (fun h => hsn (Submodule.span_singleton_eq_bot.mp h))
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (htop ▸ Submodule.mem_top : n ∈ _)
    refine Submodule.mem_span_singleton.2
      ⟨MulOpposite.op (show R_126 prm from TrivSqZeroExt.inl ((0 : ℤ), t.unop)), ?_⟩
    rw [smul_eq_mul, hmul]
    congr 2

/-- `Ring.socle (R_126 prm)ᵐᵒᵖ` as a set (`R_126_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_126_socle_op_eq (prm : R_126.Param) :
    (Ring.socle (R_126 prm)ᵐᵒᵖ : Set ((R_126 prm)ᵐᵒᵖ)) =
      {X : (R_126 prm)ᵐᵒᵖ | TrivSqZeroExt.fst X.unop = 0} :=
  Set.ext fun y => R_126_mem_socle_op_iff (X := y)

/-! ### The right singular ideal: `[[0, S/M], [0, 0]]` again -/

/-- The right annihilator `{s : n s = 0}` of a nonzero `n ∈ S/M` is a **nonzero** right ideal:
otherwise `S ≅ S/M` would be a simple right module, i.e. a minimal right ideal, but the Weyl
algebra has zero right socle. -/
theorem R_126N_ann_ne_bot (prm : R_126.Param) {n : R_126N prm} (hn : n ≠ 0) :
    LinearMap.ker (LinearMap.toSpanSingleton R_66op (R_126N prm) n) ≠ ⊥ := by
  intro hker
  have := DartLean.R_126N_isSimpleModule_op prm
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton R_66op (R_126N prm) n) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton]
    exact (eq_bot_or_eq_top (R_66op ∙ n)).resolve_left
      (fun h => hn (Submodule.span_singleton_eq_bot.mp h))
  let e := LinearEquiv.ofBijective _ ⟨LinearMap.ker_eq_bot.mp hker, hsurj⟩
  have hR : IsSimpleModule R_66op R_66op := IsSimpleModule.congr e
  have htop : IsSimpleModule R_66op (⊤ : Ideal R_66op) := IsSimpleModule.congr Submodule.topEquiv
  have hle : (⊤ : Ideal R_66op) ≤ Ring.socle R_66op := TauCeti.le_socle htop
  rw [show Ring.socle R_66op = ⊥ from R_66_socle_op_eq] at hle
  exact one_ne_zero ((Submodule.mem_bot _).mp (hle Submodule.mem_top))

/-- **`SUB_5` (right singular ideal) for `RING_000126`**: the off-diagonal `[[0, S/M], [0, 0]]`.
If `r(x)` is essential it meets `[[0, S/M], [0, 0]]` (killing the `ℤ`-entry, `S/M` being a
`ℚ`-space) and `[[0, 0], [0, S]]` (killing the `S`-entry, `S` a domain).  Conversely
`r([[0, n], [0, 0]]) = {y : n·y₂₂ = 0}`, and since the Weyl algebra is a right Noetherian domain
(so `dS` is an essential right ideal for `d ≠ 0`) every `y` has a nonzero right multiple there. -/
theorem R_126_mem_singularIdeal_op_iff (prm : R_126.Param) (X : (R_126 prm)ᵐᵒᵖ) :
    X ∈ singularIdeal (R_126 prm)ᵐᵒᵖ ↔ TrivSqZeroExt.fst X.unop = 0 := by
  have := R_66_isDomain
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective X
  rw [MulOpposite.unop_op, mem_singularIdeal]
  have hann : ∀ y : R_126 prm, MulOpposite.op y ∈ leftAnnihilator {MulOpposite.op x} ↔
      (show TrivSqZeroExt (ℤ × R_66) (R_126N prm) from x) * (show TrivSqZeroExt (ℤ × R_66) (R_126N prm) from y) = 0 := fun y => by
    rw [mem_leftAnnihilator_singleton, ← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff]
    rfl
  -- products with the generators we use
  have hinr : ∀ (z : TrivSqZeroExt (ℤ × R_66) (R_126N prm)) (m : R_126N prm), z * TrivSqZeroExt.inr m = TrivSqZeroExt.inr (z.fst.1 • m) := by
    intro z m
    refine TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_mul]; simp) ?_
    rw [TrivSqZeroExt.snd_mul]
    simp [R_126.smul_def]
  have hinr' : ∀ (z : TrivSqZeroExt (ℤ × R_66) (R_126N prm)) (m : R_126N prm), TrivSqZeroExt.inr m * z =
      TrivSqZeroExt.inr ((MulOpposite.op z.fst.2 : R_66op) • m) := by
    intro z m
    refine TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_mul]; simp) ?_
    rw [TrivSqZeroExt.snd_mul]
    simp [R_126.op_smul_def]
  constructor
  · intro hx
    -- the `ℤ`-entry
    have hn1 : (Submodule.Quotient.mk (1 : R_66op) : R_126N prm) ≠ 0 := by
      rw [Ne, Submodule.Quotient.mk_eq_zero]
      exact fun h => prm.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    set n0 : R_126N prm := Submodule.Quotient.mk 1
    have hK1 : (Ideal.span {MulOpposite.op (show R_126 prm from TrivSqZeroExt.inr n0)} :
        Ideal (R_126 prm)ᵐᵒᵖ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot, MulOpposite.op_eq_zero_iff]
      exact fun h => hn1 (TrivSqZeroExt.inr_injective (h.trans (TrivSqZeroExt.inr_zero _).symm))
    obtain ⟨Y, ⟨hYl, hYK⟩, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx _ hK1)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hYK
    have hY : r • MulOpposite.op (show R_126 prm from TrivSqZeroExt.inr n0) =
        MulOpposite.op (show R_126 prm from TrivSqZeroExt.inr
          ((MulOpposite.op (show TrivSqZeroExt (ℤ × R_66) (R_126N prm) from r.unop).fst.2 : R_66op) • n0)) := by
      rw [smul_eq_mul, ← MulOpposite.op_unop r, ← MulOpposite.op_mul]
      congr 1
      exact hinr' (show TrivSqZeroExt (ℤ × R_66) (R_126N prm) from r.unop) n0
    rw [hY] at hY0 hYl
    rw [SetLike.mem_coe, hann] at hYl
    change (show TrivSqZeroExt (ℤ × R_66) (R_126N prm) from x) * TrivSqZeroExt.inr _ = 0 at hYl
    rw [hinr] at hYl
    have hm0 : (MulOpposite.op (show TrivSqZeroExt (ℤ × R_66) (R_126N prm) from r.unop).fst.2 : R_66op) • n0 ≠ 0 := fun h =>
      hY0 (by rw [h]; exact congrArg MulOpposite.op (TrivSqZeroExt.inr_zero _))
    have ha : x.fst.1 = 0 := by
      by_contra h0
      exact hm0 (DartLean.R_126.int_smul_eq_zero prm h0
        (TrivSqZeroExt.inr_injective (hYl.trans (TrivSqZeroExt.inr_zero _).symm)))
    -- the `S`-entry
    have hK2 : (Ideal.span {MulOpposite.op (show R_126 prm from TrivSqZeroExt.inl ((0 : ℤ), (1 : R_66)))} :
        Ideal (R_126 prm)ᵐᵒᵖ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot, MulOpposite.op_eq_zero_iff]
      intro h
      have := congrArg (fun z : TrivSqZeroExt (ℤ × R_66) (R_126N prm) => z.fst.2) h
      simp at this
    obtain ⟨Y, ⟨hYl, hYK⟩, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx _ hK2)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hYK
    set s := (show TrivSqZeroExt (ℤ × R_66) (R_126N prm) from r.unop).fst.2
    have hY : r • MulOpposite.op (show R_126 prm from TrivSqZeroExt.inl ((0 : ℤ), (1 : R_66))) =
        MulOpposite.op (show R_126 prm from TrivSqZeroExt.inl ((0 : ℤ), s)) := by
      rw [smul_eq_mul, ← MulOpposite.op_unop r, ← MulOpposite.op_mul]
      congr 1
      change (TrivSqZeroExt.inl ((0 : ℤ), (1 : R_66)) : TrivSqZeroExt (ℤ × R_66) (R_126N prm)) * (show TrivSqZeroExt (ℤ × R_66) (R_126N prm) from r.unop) = _
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [TrivSqZeroExt.fst_mul]
        ext <;> simp [s]
      · rw [TrivSqZeroExt.snd_mul]
        simp [R_126.smul_def]
    rw [hY] at hY0 hYl
    rw [SetLike.mem_coe, hann] at hYl
    have hs0 : s ≠ 0 := fun h => hY0 (by
      rw [h, show ((0 : ℤ), (0 : R_66)) = 0 from rfl, TrivSqZeroExt.inl_zero]
      rfl)
    have hb := congrArg (fun z : TrivSqZeroExt (ℤ × R_66) (R_126N prm) => z.fst.2) hYl
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, Prod.snd_mul,
      TrivSqZeroExt.fst_zero, Prod.snd_zero] at hb
    exact Prod.ext ha ((mul_eq_zero.mp hb).resolve_right hs0)
  · intro hx
    set n := (@id (TrivSqZeroExt (ℤ × R_66) (R_126N prm)) x).snd
    have hxe : (@id (TrivSqZeroExt (ℤ × R_66) (R_126N prm)) x) = TrivSqZeroExt.inr n :=
      TrivSqZeroExt.ext (by simpa using hx) (by simp [n])
    refine isEssential_of_forall_exists_smul fun Y hY => ?_
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective Y
    set d := (@id (TrivSqZeroExt (ℤ × R_66) (R_126N prm)) y).fst.2
    by_cases hd : (MulOpposite.op d : R_66op) • n = 0
    · refine ⟨1, by rwa [one_smul], ?_⟩
      rw [one_smul, hann]
      change (@id (TrivSqZeroExt (ℤ × R_66) (R_126N prm)) x) * (@id (TrivSqZeroExt (ℤ × R_66) (R_126N prm)) y) = 0
      rw [hxe, hinr', hd, TrivSqZeroExt.inr_zero]
    · have hn : n ≠ 0 := fun h => hd (by rw [h, smul_zero])
      have hd0 : d ≠ 0 := fun h => hd (by rw [h, MulOpposite.op_zero, zero_smul])
      -- `R_66op · op d` is essential, so it meets the annihilator of `n`
      have hnoeth : IsNoetherian R_66op R_66op := R_66_isNoetherianRing_op
      have hess := Goldie.isEssential_range_mulRight
        (hasFiniteUniformDimension_of_isNoetherian (R := R_66op) (M := R_66op))
        (a := MulOpposite.op d) (fun σ hσ => (mul_eq_zero.mp hσ).resolve_right
          (fun h => hd0 (MulOpposite.op_injective h)))
      obtain ⟨w, ⟨hwr, hwA⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (hess _ (R_126N_ann_ne_bot prm hn))
      obtain ⟨σ, rfl⟩ := LinearMap.mem_range.mp hwr
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        LinearMap.mulRight_apply] at hwA
      have hσd : σ * MulOpposite.op d = MulOpposite.op (d * σ.unop) := by simp
      have hprod : (@id (TrivSqZeroExt (ℤ × R_66) (R_126N prm)) y) * TrivSqZeroExt.inl ((0 : ℤ), σ.unop) =
          TrivSqZeroExt.inl ((0 : ℤ), d * σ.unop) +
            TrivSqZeroExt.inr (σ • (@id (TrivSqZeroExt (ℤ × R_66) (R_126N prm)) y).snd) := by
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
          ext <;> simp [d]
        · rw [TrivSqZeroExt.snd_mul]
          simp [R_126.op_smul_def, id]
      have hne : (@id (TrivSqZeroExt (ℤ × R_66) (R_126N prm)) y) * TrivSqZeroExt.inl ((0 : ℤ), σ.unop) ≠ 0 := by
        rw [hprod]
        intro h
        have h2 := congrArg (fun z : TrivSqZeroExt (ℤ × R_66) (R_126N prm) => z.fst.2) h
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          add_zero, TrivSqZeroExt.fst_zero, Prod.snd_zero] at h2
        exact hw0 (by rw [LinearMap.mulRight_apply, hσd, h2, MulOpposite.op_zero])
      have hz : (@id (TrivSqZeroExt (ℤ × R_66) (R_126N prm)) x) * ((@id (TrivSqZeroExt (ℤ × R_66) (R_126N prm)) y) * TrivSqZeroExt.inl ((0 : ℤ), σ.unop)) = 0 := by
        rw [hprod, hxe, mul_add, hinr', hinr']
        simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, Prod.snd_zero,
          MulOpposite.op_zero, zero_smul, TrivSqZeroExt.inr_zero, add_zero]
        rw [← hσd, hwA, TrivSqZeroExt.inr_zero]
      refine ⟨MulOpposite.op (@id (R_126 prm) (TrivSqZeroExt.inl ((0 : ℤ), σ.unop))), ?_, ?_⟩
      · rw [smul_eq_mul, ← MulOpposite.op_mul, Ne, MulOpposite.op_eq_zero_iff]
        exact hne
      · rw [smul_eq_mul, ← MulOpposite.op_mul, hann]
        exact hz

/-- `singularIdeal (R_126 prm)ᵐᵒᵖ` as a set (`R_126_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_126_singularIdeal_op_eq (prm : R_126.Param) :
    (singularIdeal (R_126 prm)ᵐᵒᵖ : Set ((R_126 prm)ᵐᵒᵖ)) =
      {X : (R_126 prm)ᵐᵒᵖ | TrivSqZeroExt.fst X.unop = 0} :=
  Set.ext fun y => R_126_mem_singularIdeal_op_iff (X := y)

/-- **Zero divisors** (`SUBSET_000009`) of `[[ℤ, S/M], [0, S]]`: `[[a, n], [0, b]]` is a zero divisor
iff `a = 0` or right multiplication by `b` on the simple right `S`-module `S/M` is not injective
(`Triangular.mem_zeroDivisors_iff`; `S/M` is a `ℚ`-space, so a nonzero `a` kills nothing).  The
second clause covers `b = 0`, and genuinely depends on `b` and `M`. -/
theorem R_126_mem_zeroDivisors_iff (prm : R_126.Param) (x : R_126 prm) :
    x ∈ zeroDivisors (R_126 prm) ↔ (TrivSqZeroExt.fst x).1 = 0 ∨
      ∃ n : R_126N prm, n ≠ 0 ∧ (MulOpposite.op (TrivSqZeroExt.fst x).2 : R_66op) • n = 0 := by
  have : IsDomain R_66 := R_66_isDomain
  have : Nontrivial (R_126N prm) := (DartLean.R_126N_isSimpleModule_op prm).nontrivial
  rw [mem_zeroDivisors_iff_of_ringEquiv (R_126.toTri prm),
    Triangular.mem_zeroDivisors_iff]
  refine or_congr ⟨fun ⟨n, hn, h⟩ => by_contra fun ha => hn
    (DartLean.R_126.int_smul_eq_zero prm ha h), fun ha => ?_⟩ Iff.rfl
  obtain ⟨n, hn⟩ := exists_ne (0 : R_126N prm)
  exact ⟨n, hn, by rw [show (TrivSqZeroExt.fst ((R_126.toTri prm) x)).1 = 0 from ha,
    zero_smul]⟩

/-- `zeroDivisors (R_126 prm)` as a set (`R_126_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_126_zeroDivisors_eq (prm : R_126.Param) :
    (zeroDivisors (R_126 prm) : Set (R_126 prm)) =
      {x : R_126 prm | (TrivSqZeroExt.fst x).1 = 0 ∨ ∃ n : R_126N prm, n ≠ 0 ∧
        (MulOpposite.op (TrivSqZeroExt.fst x).2 : R_66op) • n = 0} :=
  Set.ext fun y => R_126_mem_zeroDivisors_iff (x := y)

end DartLean
