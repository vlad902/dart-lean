module

public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.Slop.Rings.R_87.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_87.Dimension
public import DartLean.Slop.Triangular.TriangularCornerReflect
public import DartLean.Slop.PI.PIModuleFinite
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.PI.KaplanskyFull
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

/-! # `R_87`: ring-property facts

Proofs of `P_m` facts about `R_87` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open Quaternion

/-- **DART's `PROP_000033` (NI ring) for `RING_000087`.**

DART's reason: *"The set of nilpotent elements is the ideal of strictly upper triangular
matrices."*  `R_87 = [[ℂ, N], [0, ℍ]]` has both corners reduced (a field and a division ring), so
an element is nilpotent exactly when its diagonal part vanishes
(`Triangular.isNilpotent_iff_fst_eq_zero`) — a two-sided ideal. -/
@[dart_ring_property]
theorem P_33_R_87 : P_33 R_87 :=
  Triangular.P_33_of_isReduced (A := ℂ) (B := ℍ[ℝ]) (N := R_87N)

end

section

open Quaternion

/-! ### `RING_000087` is a PI ring (`PROP_000051`)

`R_87 = [[ℂ, ℍ], [0, ℍ]]` is a `10`-dimensional `ℝ`-algebra, but it carries no `Algebra ℝ`
instance in this repo (`Triangular A B N` is a `TrivSqZeroExt` over `A × B`, with no base ring
threaded through).  Rather than install one, `R_87` is embedded into `M₂(ℍ)` by

  `[[a, n], [0, b]] ↦ !![ι(a), n; 0, b]`,  `ι : ℂ ↪ ℍ` the embedding `R_87emb`,

which is a ring homomorphism precisely because `R_87.mk_mul_mk` *is* the triangular
matrix product, and is injective because `ι` is.  `M₂(ℍ)` is `16`-dimensional over its central
subfield `ℝ`, hence PI (`P51.P_51_of_moduleFinite`), and PI passes to subrings
(`DartLean.PICentralSimple.P_51_of_injective`).

Note `M₂(ℍ)` is *not* covered by `P51.P_51_matrix`, which needs a commutative base ring; the
module-finiteness route is what handles a noncommutative but finite-dimensional base. -/

/-- The embedding `R_87 ↪ M₂(ℍ)`. -/
noncomputable def R_87.toMat : R_87 →+* Matrix (Fin 2) (Fin 2) (Quaternion ℝ) where
  toFun p := !![R_87emb p.fst.1, p.entry; 0, p.fst.2]
  map_one' := by
    rw [← R_87.mk_one]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [-R_87.mk_one]
  map_zero' := by
    rw [← R_87.mk_zero]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [-R_87.mk_zero]
  map_add' p q := by
    obtain ⟨a, b, n, rfl⟩ := R_87.exists_mk p
    obtain ⟨a', b', n', rfl⟩ := R_87.exists_mk q
    rw [R_87.mk_add_mk]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp
  map_mul' p q := by
    obtain ⟨a, b, n, rfl⟩ := R_87.exists_mk p
    obtain ⟨a', b', n', rfl⟩ := R_87.exists_mk q
    rw [R_87.mk_mul_mk]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, map_mul]

theorem R_87.toMat_injective : Function.Injective R_87.toMat := by
  intro p q h
  obtain ⟨a, b, n, rfl⟩ := R_87.exists_mk p
  obtain ⟨a', b', n', rfl⟩ := R_87.exists_mk q
  have h00 : R_87emb a = R_87emb a' := by
    have := congrFun (congrFun h 0) 0
    simpa [R_87.toMat] using this
  have h01 : n = n' := by
    have := congrFun (congrFun h 0) 1
    simpa [R_87.toMat] using this
  have h11 : b = b' := by
    have := congrFun (congrFun h 1) 1
    simpa [R_87.toMat] using this
  exact R_87.mk_eq_mk_iff.mpr ⟨(R_87emb : ℂ →+* Quaternion ℝ).injective h00, h11, h01⟩

/-- **`PROP_000051` (polynomial identity) holds for `RING_000087`** (Berberian's incompressible
Baer ring), DART's `has_on_left = true` (a symmetric property). -/
@[dart_ring_property]
theorem P_51_R_87 : P_51 R_87 :=
  DartLean.PICentralSimple.P_51_of_injective R_87.toMat R_87.toMat_injective
    (P51.P_51_of_moduleFinite ℝ (Matrix (Fin 2) (Fin 2) (Quaternion ℝ)))

end

section

open Triangular Quaternion

/-! ### `RING_000087` is right serial (`PROP_000077`)

`R = [[ℂ, ℍ], [0, ℍ]]`.  The Peirce decomposition `R_R = e₁₁R ⊕ e₂₂R` (`rowOne ⊕ rowTwo`) has
uniserial summands: `rowTwo ≅ ℍ_ℍ` has a chain of right ideals because `ℍ` is a division ring,
and `rowOne = [[ℂ, ℍ], [0, 0]]` is uniserial by `Triangular.le_total_of_le_rowOne`: `ℍ` is
divisible as a left `ℂ`-module, `ℂ` is a field, and the right `ℍ`-submodules of `ℍ` form a chain
(`ℍ_ℍ` is simple). -/

namespace R_87

theorem divring_ideal_le_total {K : Type*} [DivisionRing K] (I J : Ideal K) : I ≤ J ∨ J ≤ I := by
  rcases Ideal.eq_bot_or_top I with rfl | rfl
  · exact Or.inl bot_le
  · exact Or.inr le_top

theorem submodule_le_total (X Y : Submodule ℍ[ℝ]ᵐᵒᵖ R_87N) : X ≤ Y ∨ Y ≤ X := by
  have key : ∀ Z : Submodule ℍ[ℝ]ᵐᵒᵖ R_87N, Z = ⊥ ∨ Z = ⊤ := by
    intro Z
    by_cases h : Z = ⊥
    · exact Or.inl h
    · right
      obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff Z).1 h
      rw [eq_top_iff]
      intro m _
      have hn0' : R_87N.val n ≠ 0 := fun h' => hn0 (R_87N.of_eq_zero_iff.mpr h')
      have : m = (MulOpposite.op ((R_87N.val n)⁻¹ * R_87N.val m) : ℍ[ℝ]ᵐᵒᵖ) • n := by
        change R_87N.val m = R_87N.val n * ((R_87N.val n)⁻¹ * R_87N.val m)
        rw [← mul_assoc, mul_inv_cancel₀ hn0', one_mul]
      rw [this]
      exact Z.smul_mem _ hn
  rcases key X with rfl | rfl
  · exact Or.inl bot_le
  · exact Or.inr le_top

theorem divA (a : ℂ) (ha : a ≠ 0) (n : R_87N) : ∃ n' : R_87N, a • n' = n := by
  have h : R_87emb a ≠ 0 := (map_ne_zero R_87emb).mpr ha
  refine ⟨R_87N.of ((R_87emb a)⁻¹ * R_87N.val n), ?_⟩
  rw [R_87N.smul_def]
  change R_87emb a * ((R_87emb a)⁻¹ * R_87N.val n) = n
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
  rfl

end R_87

/-- **`RING_000087` is right serial** (`PROP_000077`, `has_on_right`): `R_R = e₁₁R ⊕ e₂₂R` with
both summands uniserial. -/
@[dart_ring_property]
theorem P_77_right_R_87 : P_77.right R_87 := by
  refine ⟨Bool, fun i => cond i (rowTwo : Ideal (Triangular ℂ ℍ[ℝ] R_87N)ᵐᵒᵖ) rowOne,
    ?_, ?_, ?_⟩
  · rw [iSupIndep_pair (i := true) (j := false) (by decide) (by decide)]
    exact disjoint_iff.mpr (by rw [inf_comm]; exact rowOne_inf_rowTwo)
  · rw [iSup_bool_eq]
    rw [sup_comm]
    exact rowOne_sup_rowTwo
  · rintro (_ | _) J K hJ hK
    · exact le_total_of_le_rowOne R_87.divA
        (ideal_le_total_op R_87.divring_ideal_le_total)
        R_87.submodule_le_total hJ hK
    · exact le_total_of_le_rowTwo R_87.divring_ideal_le_total hJ hK

/-! ### `RING_000087` is not left serial (`PROP_000077`)

In a decomposition `R = ⨁ fᵢ` into left ideals, `1 ∈ ⨆ fᵢ` is not killed by the ring map
`πB : R → ℍ` (`(2,2)` entry), so some `fᵢ` contains `e` with `b = e₂₂ ≠ 0`.  Then `fᵢ` contains
`y₁ = E₁₂ e = b E₁₂` and `y₂ = (jE₁₂) e = (jb) E₁₂`; the left ideal `R (nE₁₂)` is
`{(an) E₁₂ : a ∈ ℂ}`, and `jb ∉ ℂb`, `b ∉ ℂjb` (because `j ∉ ℂ` and `1 ∉ ℂj` inside `ℍ`), so the
two cyclic left ideals are incomparable and `fᵢ` is not uniserial.  No Krull–Schmidt needed. -/

namespace R_87

open R_87

/-- The `(2,2)` entry, a ring map `R_87 → ℍ`. -/
noncomputable def πB : R_87 →+* ℍ[ℝ] :=
  (RingHom.snd ℂ ℍ[ℝ]).comp (TrivSqZeroExt.fstRingHom _ _)

@[simp] theorem πB_mk (a : ℂ) (b n : ℍ[ℝ]) : πB (R_87.mk a b n) = b := by
  change ((R_87.mk a b n).fst).2 = b
  rw [R_87.fst_mk]

/-- The quaternion `j`. -/
noncomputable def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

theorem emb_eq (a : ℂ) : R_87emb a = ⟨a.re, a.im, 0, 0⟩ := by
  change Complex.lift ⟨R_87I, R_87I_sq⟩ a = _
  rw [Complex.lift_apply]
  ext <;> simp [R_87I]

theorem qj_ne_emb (a : ℂ) : qj ≠ R_87emb a := by
  intro h
  have := congrArg QuaternionAlgebra.imJ h
  rw [emb_eq] at this
  simp [qj] at this

theorem one_ne_emb_mul_qj (a : ℂ) : (1 : ℍ[ℝ]) ≠ R_87emb a * qj := by
  intro h
  have := congrArg QuaternionAlgebra.re h
  rw [emb_eq, qj, QuaternionAlgebra.mk_mul_mk] at this
  simp at this

theorem mem_span_mk {n m : ℍ[ℝ]} (h : R_87.mk 0 0 m ∈ Ideal.span {R_87.mk 0 0 n}) :
    ∃ a : ℂ, m = R_87emb a * n := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨a, b, n', rfl⟩ := R_87.exists_mk t
  rw [R_87.mk_mul_mk, R_87.mk_eq_mk_iff] at ht
  refine ⟨a, ?_⟩
  rw [← ht.2.2, mul_zero, add_zero]

end R_87

open R_87 R_87 in
/-- **`RING_000087` is not left serial** (`PROP_000077`). -/
@[dart_ring_property]
theorem not_P_77_left_R_87 : ¬ P_77.left R_87 := by
  rintro ⟨ι, f, -, hsup, hchain⟩
  obtain ⟨i, hi⟩ : ∃ i, ¬ f i ≤ RingHom.ker πB := by
    by_contra hcon
    push Not at hcon
    have h1 : (1 : R_87) ∈ RingHom.ker πB := (iSup_le hcon) (hsup ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨e, he, heφ⟩ := Set.not_subset.mp hi
  rw [SetLike.mem_coe, RingHom.mem_ker] at heφ
  obtain ⟨a, b, n, rfl⟩ := R_87.exists_mk e
  rw [πB_mk] at heφ
  have hmem : ∀ q : ℍ[ℝ], R_87.mk 0 0 (q * b) ∈ f i := by
    intro q
    have : R_87.mk 0 0 q * R_87.mk a b n = R_87.mk 0 0 (q * b) := by
      rw [R_87.mk_mul_mk, R_87.mk_eq_mk_iff]
      refine ⟨zero_mul _, zero_mul _, ?_⟩
      rw [map_zero, zero_mul, zero_add]
    rw [← this]
    exact (f i).mul_mem_left _ he
  have hy1 := hmem 1
  have hy2 := hmem qj
  rw [one_mul] at hy1
  rcases hchain i (Ideal.span {R_87.mk 0 0 b}) (Ideal.span {R_87.mk 0 0 (qj * b)})
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy1))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy2)) with h | h
  · obtain ⟨c, hc⟩ := mem_span_mk (h (Ideal.subset_span rfl))
    refine one_ne_emb_mul_qj c (mul_right_cancel₀ heφ ?_)
    rw [one_mul, mul_assoc]
    exact hc
  · obtain ⟨c, hc⟩ := mem_span_mk (h (Ideal.subset_span rfl))
    exact qj_ne_emb c (mul_right_cancel₀ heφ hc)

end

section

open Quaternion

/-! ### `PROP_000144` (compressible) FAILS for `RING_000087 = [[ℂ, ℍ], [0, ℍ]]`

DART's reason: *"With `e = [[1,0],[0,0]]`, `Z(eRe) ≠ e Z(R) e`."*  Berberian's incompressible
Baer ring is exactly this.  The corner `eRe = {[[a,0],[0,0]] : a ∈ ℂ}` is commutative, so
`Z(eRe) = eRe ≅ ℂ`.  The centre of `R` itself is only `ℝ`: a central `[[a, n], [0, b]]` must
commute with every purely off-diagonal `[[0, m], [0, 0]]`, and the product rule
`R_87.mk_mul_mk` turns that into `ι(a)·m = m·b` for all `m ∈ ℍ` (with `ι = R_87emb : ℂ ↪ ℍ`);
`m = 1` gives `b = ι(a)`, and then `ι(a)` commutes with all of `ℍ`, i.e. is real.  So
`e Z(R) e ≅ ℝ ⊊ ℂ ≅ Z(eRe)`.

The witness is `x = [[i, 0], [0, 0]] ∈ Z(eRe) \ e Z(R) e`: `ι(i) = I` does not commute with `J`.
-/

namespace R_87

/-- `I` and `J` do not commute — the `k`-coordinates of `IJ` and `JI` are `1` and `-1`. -/
theorem I_mul_J_ne : R_87I * DartLean.R_87.qj ≠ DartLean.R_87.qj * R_87I := by
  intro hc
  have h := congrArg QuaternionAlgebra.imK hc
  change ((⟨0, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩ : ℍ[ℝ,-1,-1])).imK
      = ((⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ : ℍ[ℝ,-1,-1])).imK at h
  rw [QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.mk_mul_mk] at h
  norm_num at h

/-- The idempotent `e = [[1, 0], [0, 0]]`. -/
noncomputable def eIdem : R_87 := mk 1 0 0

theorem isIdempotentElem_eIdem : IsIdempotentElem eIdem := by
  rw [IsIdempotentElem, eIdem, mk_mul_mk]
  simp

/-- `e · r · e = [[a, 0], [0, 0]]`, where `a` is the `(1,1)` entry of `r`. -/
theorem eIdem_conj (r : R_87) : eIdem * r * eIdem = mk r.fst.1 0 0 := by
  obtain ⟨a, b, n, rfl⟩ := exists_mk r
  rw [eIdem, mk_mul_mk, mk_mul_mk]
  simp

end R_87

/-- **`PROP_000144` (compressible) FAILS for `RING_000087`.** -/
@[dart_ring_property]
theorem not_P_144_R_87 : ¬ P_144 R_87 := by
  intro h
  have hx : R_87.mk Complex.I 0 0 ∈ cornerCenter R_87.eIdem := by
    refine ⟨⟨R_87.mk Complex.I 0 0, ?_⟩, ?_⟩
    · change R_87.eIdem * R_87.mk Complex.I 0 0 * R_87.eIdem = _
      rw [R_87.eIdem_conj]; simp
    · rintro y ⟨r, rfl⟩
      change R_87.mk Complex.I 0 0 * (R_87.eIdem * r * R_87.eIdem)
        = (R_87.eIdem * r * R_87.eIdem) * R_87.mk Complex.I 0 0
      rw [R_87.eIdem_conj r, R_87.mk_mul_mk, R_87.mk_mul_mk, mul_comm]
      simp
  rw [h R_87.eIdem R_87.isIdempotentElem_eIdem] at hx
  obtain ⟨z, hzc, hzx⟩ := hx
  have hzx : R_87.eIdem * z * R_87.eIdem = R_87.mk Complex.I 0 0 := hzx
  rw [R_87.eIdem_conj z] at hzx
  have ha : z.fst.1 = Complex.I := (R_87.mk_eq_mk_iff.mp hzx).1
  -- centrality of `z` against the purely off-diagonal elements
  obtain ⟨a, b, n, rfl⟩ := R_87.exists_mk z
  have ha' : a = Complex.I := by simpa using ha
  have hcomm : ∀ m : ℍ[ℝ], R_87emb a * m = m * b := by
    intro m
    have hz := Semigroup.mem_center_iff.mp hzc (R_87.mk 0 0 m)
    rw [R_87.mk_mul_mk, R_87.mk_mul_mk] at hz
    have := (R_87.mk_eq_mk_iff.mp hz).2.2
    simpa using this.symm
  have hb : R_87emb a = b := by simpa using hcomm 1
  have h2 := hcomm DartLean.R_87.qj
  have hI : R_87emb Complex.I = R_87I := by
    change (Complex.lift ⟨R_87I, R_87I_sq⟩ : ℂ →ₐ[ℝ] ℍ[ℝ]) Complex.I = R_87I
    rw [Complex.lift_apply]
    exact Complex.liftAux_apply_I _ _
  rw [← hb, ha', hI] at h2
  exact R_87.I_mul_J_ne h2

end

section

/-- `RING_000087` (`[[ℂ, ℍ], [0, ℍ]]`) is **not countable** (`PROP_000149`): it has cardinality
`𝔠` (`R_87_card_eq`). -/
@[dart_ring_property]
theorem not_P_149_R_87 : ¬ P_149 R_87 := by
  dsimp [P_149]
  exact R_87_not_countable

end

/-- **`PROP_000073` (nonsingular) for `RING_000087`**, on the right. -/
@[dart_ring_property]
theorem P_73_right_R_87 : P_73.right R_87 :=
  R_87_isLeftNonsingular_mop

end DartLean
