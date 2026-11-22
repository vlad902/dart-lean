module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_206.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Framework.StarChirality
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.PI.PIModuleFinite
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Localization.OreCentralMultiple
public import DartLean.Slop.Rings.R_26.P_144
public import DartLean.Slop.Rings.R_29.Properties

@[expose] public section

/-! # `R_206`: ring-property facts

Proofs of `P_m` facts about `R_206` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- The diagonal `ℤ × ℤ` of the Kronecker algebra is semiprimitive. -/
theorem R_206_diag_jacobson_eq_bot : Ring.jacobson (ℤ × ℤ) = ⊥ :=
  jacobson_prod_eq_bot jacobson_int_eq_bot jacobson_int_eq_bot

/-- **DART's `PROP_000021` (nilpotent radical) for `RING_000206`.**

DART's reason: *"Jacobson radical squares to zero."*  `Γ₂(ℤ) = (ℤ × ℤ) ⋉ (ℤ × ℤ)` is a trivial
square-zero extension of the semiprimitive ring `ℤ × ℤ`, so its radical is exactly the
off-diagonal copy `[[0, ℤ × ℤ], [0, 0]]`, which squares to zero. -/
@[dart_ring_property]
theorem P_21_R_206 : P_21 R_206 :=
  TrivSqZeroExt.isNilpotent_jacobson_of_jacobson_eq_bot (R := ℤ × ℤ) (M := R_206N)
    R_206_diag_jacobson_eq_bot

end

section

/-- `RING_000206` is **not strongly connected** (`PROP_000037`,
`has_on_left = has_on_right = false`): the diagonal idempotent `e = [[1,0],[0,0]]` is neither `0`
nor `1`. -/
@[dart_ring_property]
theorem not_P_37_R_206 : ¬ P_37 R_206 := by
  dsimp [P_37]
  intro h
  rcases h R_206.e R_206.e_mul_e with h | h
  · exact R_206.e_ne_zero h
  · exact R_206.e_ne_one h

end

section

open R_206

/-- Two `mk`-presentations agree exactly on their three coordinates. -/
theorem R_206.mk_eq_mk_iff {a b a' b' : ℤ} {m m' : R_206N} :
    mk a b m = mk a' b' m' ↔ a = a' ∧ b = b' ∧ m = m' := by
  constructor
  · intro h
    have h1 := congrArg TrivSqZeroExt.fst h
    have h2 := congrArg TrivSqZeroExt.snd h
    rw [fst_mk, fst_mk] at h1
    rw [snd_mk, snd_mk] at h2
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem R_206.mk_zero : mk 0 0 0 = 0 := by
  rw [mk]; simp [Prod.mk_zero_zero]

theorem R_206.mk_one : mk 1 1 0 = 1 := by
  rw [mk]; simp [Prod.mk_one_one]
  rfl

/-- **`PROP_000038` (directly irreducible) holds for `RING_000206`**, the Kronecker algebra
`Γ₂(ℤ) = [[ℤ, ℤ×ℤ], [0, ℤ]]`: the only central idempotents are `0` and `1`.

Write a central idempotent as `[[a, m], [0, b]]`.  Idempotence on the diagonal makes `a` and `b`
idempotent integers, hence `0` or `1`.  Commuting with the off-diagonal element
`x = [[0, (1,0)], [0, 0]]` gives `a • (1,0) = b • (1,0)`, i.e. `a = b` (this is where the
*bimodule* structure enters: the left action of the diagonal is through its first coordinate, the
right action through its second).  Finally the off-diagonal component of `p² = p` reads
`a • m + b • m = m`, i.e. `0 = m` when `a = b = 0` and `2m = m` when `a = b = 1`; either way
`m = 0`. -/
@[dart_ring_property]
theorem P_38_R_206 : P_38 R_206 := by
  intro p hp hc
  obtain ⟨a, b, m, rfl⟩ : ∃ a b m, p = mk a b m :=
    ⟨p.fst.1, p.fst.2, p.snd, TrivSqZeroExt.ext (by simp) (by simp)⟩
  -- centrality against the off-diagonal element `x`
  have hcross : a • R_206N.of (1, 0) = b • R_206N.of (1, 0) := by
    have h := hc (mk 0 0 (R_206N.of (1, 0)))
    rw [mk_mul_mk, mk_mul_mk] at h
    have := (mk_eq_mk_iff.mp h).2.2
    simpa using this
  have hab : a = b := by
    have h2 : (a • ((1 : ℤ), (0 : ℤ)) : ℤ × ℤ) = b • ((1 : ℤ), (0 : ℤ)) := hcross
    have h3 := congrArg Prod.fst h2
    simpa using h3
  subst hab
  -- idempotence
  have hsq : mk (a * a) (a * a) (a • m + a • m) = mk a a m := by
    rw [← mk_mul_mk]; exact hp.eq
  have hidem := mk_eq_mk_iff.mp hsq
  have ha : a * a = a := hidem.1
  have hm : a • m + a • m = m := hidem.2.2
  have ha01 : a = 0 ∨ a = 1 := by
    rcases eq_or_ne a 0 with h | h
    · exact Or.inl h
    · refine Or.inr (mul_right_cancel₀ h ?_)
      rw [one_mul]; exact ha
  rcases ha01 with rfl | rfl
  · left
    rw [← mk_zero, mk_eq_mk_iff]
    refine ⟨rfl, rfl, ?_⟩
    simpa using hm.symm
  · right
    rw [← mk_one, mk_eq_mk_iff]
    refine ⟨rfl, rfl, ?_⟩
    rw [one_smul] at hm
    exact add_right_cancel (b := m) (by rw [zero_add]; exact hm)

end

section

namespace R_206

/-! ### `RING_000206` (`Γ₂(ℤ)`) is involutive

DART's recorded reason for `PROP_000163` is *"Swap the diagonal entries."*  That is reflection in
the antidiagonal, `[[a, m], [0, b]] ↦ [[b, m], [0, a]]`.  It is an anti-automorphism because the
two corner rings coincide (`ℤ`, commutative) and the bimodule `ℤ × ℤ` is balanced: the left action
of `a` and the right action of `b` are both multiplication by an integer, so the two off-diagonal
contributions `a·m'` and `m·b'` are simply exchanged.

Structurally this is `Triangular.starRing` (`DartLean/Slop/Triangular/TriangularRing.lean`), but `R_206` is
built as a bare `TrivSqZeroExt (ℤ × ℤ) R_206N` with its own bimodule instances rather than
through the `TriBimod`/`Triangular` synonyms, so the four lines are redone here in `R_206`'s own
coordinates. -/

theorem mk_fst_snd (p : R_206) : mk p.fst.1 p.fst.2 p.snd = p :=
  ext (by rw [fst_mk]) (by rw [snd_mk])

theorem mk_add_mk (a b a' b' : ℤ) (m m' : R_206N) :
    mk a b m + mk a' b' m' = mk (a + a') (b + b') (m + m') := by
  refine ext ?_ ?_
  · rw [TrivSqZeroExt.fst_add, fst_mk, fst_mk, fst_mk, Prod.mk_add_mk]
  · rw [TrivSqZeroExt.snd_add, snd_mk, snd_mk, snd_mk]

/-- Reflection in the antidiagonal, `[[a, m], [0, b]] ↦ [[b, m], [0, a]]`. -/
def flip (p : R_206) : R_206 := mk p.fst.2 p.fst.1 p.snd

@[simp] theorem flip_mk (a b : ℤ) (m : R_206N) : flip (mk a b m) = mk b a m := by
  rw [flip, fst_mk, snd_mk]

/-- **The antidiagonal flip is an involutive anti-automorphism of `Γ₂(ℤ)`.** -/
@[instance_reducible]
def starRing : StarRing R_206 where
  star := flip
  star_involutive p := by
    conv_lhs => rw [← mk_fst_snd p]
    rw [flip_mk, flip_mk, mk_fst_snd]
  star_mul p q := by
    conv_lhs => rw [← mk_fst_snd p, ← mk_fst_snd q]
    conv_rhs => rw [← mk_fst_snd p, ← mk_fst_snd q]
    rw [mk_mul_mk, flip_mk, flip_mk, flip_mk, mk_mul_mk, mul_comm, mul_comm q.fst.1 p.fst.1,
      add_comm]
  star_add p q := by
    conv_lhs => rw [← mk_fst_snd p, ← mk_fst_snd q]
    conv_rhs => rw [← mk_fst_snd p, ← mk_fst_snd q]
    rw [mk_add_mk, flip_mk, flip_mk, flip_mk, mk_add_mk]

end R_206

/-- **`PROP_000163` ("involutive") for `RING_000206`**, the Kronecker algebra `Γ₂(ℤ)`: DART's
*"Swap the diagonal entries"* involution. -/
@[dart_ring_property]
theorem P_163_R_206 : P_163 R_206 := ⟨R_206.starRing⟩

end

section

namespace R_206

/-- The additive parametrization `ℤ⁴ → Γ₂(ℤ)`, `(a, b, m) ↦ [[a, m], [0, b]]`. -/
def mkAddHom : (ℤ × ℤ) × (ℤ × ℤ) →+ R_206 where
  toFun q := mk q.1.1 q.1.2 (R_206N.of q.2)
  map_zero' := by
    refine ext ?_ ?_
    · simp
    · rw [snd_mk]; rfl
  map_add' p q := by
    rw [mk_add_mk]
    rfl

theorem mkAddHom_surjective : Function.Surjective mkAddHom := fun p =>
  ⟨((p.fst.1, p.fst.2), R_206N.val p.snd), mk_fst_snd p⟩

end R_206

/-- `Γ₂(ℤ)` is finitely generated as a `ℤ`-module (by `ℤ⁴`). -/
theorem R_206.moduleFinite : Module.Finite ℤ R_206 :=
  Module.Finite.of_surjective (R_206.mkAddHom.toIntLinearMap) R_206.mkAddHom_surjective

/-- `RING_000206` is a polynomial-identity ring (`PROP_000051`): it is module-finite over the
central subring `ℤ`, so some standard identity `s_{N}` vanishes. -/
@[dart_ring_property]
theorem P_51_R_206 : P_51 R_206 :=
  haveI := R_206.moduleFinite
  P51.P_51_of_moduleFinite ℤ R_206

end

section

/-- `Γ₂(ℤ) = [[ℤ, ℤ × ℤ], [0, ℤ]]` is, as an additive group, just `ℤ⁴`, hence a finitely
generated `ℤ`-module. -/
instance R_206_moduleFinite : Module.Finite ℤ R_206 := by
  unfold R_206 R_206N
  exact inferInstanceAs (Module.Finite ℤ ((ℤ × ℤ) × (ℤ × ℤ)))

instance R_206_op_moduleFinite : Module.Finite ℤ R_206ᵐᵒᵖ :=
  Module.Finite.equiv (MulOpposite.opLinearEquiv ℤ (M := R_206))

/-- DART records `RING_000206 × PROP_000064` as **has, on both sides**, with the reason "it is
clearly even Noetherian as a `ℤ`-module".  Formalized exactly that way, on the left: `Γ₂(ℤ)` is a
finitely generated module over the (Noetherian, central) subring `ℤ`, so
`IsNoetherianRing.of_finite` applies. -/
@[dart_ring_property]
theorem P_64_left_R_206 : P_64.left R_206 := by
  dsimp [P_64, RingProperty.left]
  exact IsNoetherianRing.of_finite ℤ R_206

/-- The same on the right: `Γ₂(ℤ)ᵐᵒᵖ` is likewise a finitely generated `ℤ`-module. -/
@[dart_ring_property]
theorem P_64_right_R_206 : P_64.right R_206 := by
  dsimp [P_64, RingProperty.right]
  exact IsNoetherianRing.of_finite ℤ R_206ᵐᵒᵖ

end

section

namespace R_206

/-! ### Two witness left ideals

The left-nonsingularity argument for `[[ℤ, ℤ²], [0, ℤ]]` is the division-ring argument of
`DartLean/Slop/Triangular/TriangularNonsingular.lean` with "invertible" replaced by "torsion free": a
nonzero integer never kills a nonzero element of `ℤ²`.  Since the corner rings here are `ℤ`
rather than division rings, that file's `DivisionRing` hypotheses do not apply, and `R_206` is
built from bare `TrivSqZeroExt` rather than the `Triangular`/`TriBimod` synonyms, so the two
witness ideals are rebuilt in `R_206`'s own coordinates (as was done for `PROP_000163`). -/

/-- The left ideal `[[ℤ, 0], [0, 0]]`. -/
def diagLeftIdeal : Ideal R_206 where
  carrier := {p | p.fst.2 = 0 ∧ p.snd = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {p q} hp hq := by
    refine ⟨?_, ?_⟩
    · rw [TrivSqZeroExt.fst_add, Prod.snd_add, hp.1, hq.1, add_zero]
    · rw [TrivSqZeroExt.snd_add, hp.2, hq.2, add_zero]
  smul_mem' c {p} hp := by
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, fst_mul, Prod.snd_mul, hp.1, mul_zero]
    · rw [smul_eq_mul, snd_mul, hp.2, smul_zero, zero_add, R_206.Bimodule.op_smul_def]
      simp [hp.1]

/-- The (two-sided) left ideal `[[0, ℤ²], [0, 0]]`. -/
def offLeftIdeal : Ideal R_206 where
  carrier := {p | p.fst = 0}
  zero_mem' := rfl
  add_mem' {p q} hp hq := by
    change (p + q).fst = 0
    rw [TrivSqZeroExt.fst_add, hp, hq, add_zero]
  smul_mem' c {p} hp := by
    change (c * p).fst = 0
    rw [fst_mul, hp, mul_zero]

theorem diagLeftIdeal_ne_bot : (diagLeftIdeal : Ideal R_206) ≠ ⊥ := by
  intro h
  have hmem : (e : R_206) ∈ (diagLeftIdeal : Ideal R_206) := ⟨by rw [e, fst_mk], by rw [e, snd_mk]⟩
  rw [h, Ideal.mem_bot] at hmem
  exact e_ne_zero hmem

theorem offLeftIdeal_ne_bot : (offLeftIdeal : Ideal R_206) ≠ ⊥ := by
  intro h
  have hmem : (x : R_206) ∈ (offLeftIdeal : Ideal R_206) := by
    change (x : R_206).fst = 0
    rw [x, fst_mk]; rfl
  rw [h, Ideal.mem_bot] at hmem
  exact x_ne_zero hmem

/-- A nonzero integer does not kill a nonzero element of `ℤ²`. -/
theorem smul_eq_zero_of_ne {c : ℤ} {v : ℤ × ℤ} (h : c • v = 0) (hc : c ≠ 0) : v = 0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] at h1 h2
  have e1 : v.1 = 0 := by
    rcases mul_eq_zero.mp h1 with h' | h'
    · exact absurd h' hc
    · exact h'
  have e2 : v.2 = 0 := by
    rcases mul_eq_zero.mp h2 with h' | h'
    · exact absurd h' hc
    · exact h'
  exact Prod.ext e1 e2

/-- **`Γ₂(ℤ)` is left nonsingular.** -/
theorem isLeftNonsingular_R_206 : IsLeftNonsingular R_206 := by
  intro z hz
  by_contra hz0
  obtain ⟨a, b, m, rfl⟩ : ∃ a b m, z = mk a b m :=
    ⟨z.fst.1, z.fst.2, z.snd, (ext (by rw [fst_mk]) (by rw [snd_mk])).symm⟩
  by_cases hb : b = 0
  · subst hb
    have ham : a ≠ 0 ∨ m ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hz0 (by rw [hcon.1, hcon.2]; exact DartLean.R_206.mk_zero)
    refine hz diagLeftIdeal diagLeftIdeal_ne_bot
      ((Submodule.eq_bot_iff _).mpr fun y hy => ?_)
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
    obtain ⟨hyd, hyo⟩ : y.fst.2 = 0 ∧ y.snd = 0 := hy2
    rw [mem_leftAnnihilator_singleton] at hy1
    have hyeq : y = mk y.fst.1 0 0 := ext (by rw [fst_mk, ← hyd]) (by rw [snd_mk, hyo])
    rw [hyeq, mk_mul_mk] at hy1
    have h1 : y.fst.1 * a = 0 := by
      have := congrArg (fun p : R_206 => p.fst.1) hy1
      rwa [fst_mk] at this
    have h3 : y.fst.1 • m + (0 : ℤ) • (0 : R_206N) = 0 := by
      have := congrArg (fun p : R_206 => p.snd) hy1
      rwa [snd_mk] at this
    rw [zero_smul, add_zero] at h3
    have hc : y.fst.1 = 0 := by
      rcases ham with ha | hm
      · rcases mul_eq_zero.mp h1 with h' | h'
        · exact h'
        · exact absurd h' ha
      · by_contra hc0
        exact hm (smul_eq_zero_of_ne h3 hc0)
    rw [hyeq, hc]
    exact DartLean.R_206.mk_zero
  · refine hz offLeftIdeal offLeftIdeal_ne_bot
      ((Submodule.eq_bot_iff _).mpr fun y hy => ?_)
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
    have hyf : y.fst = 0 := hy2
    rw [mem_leftAnnihilator_singleton] at hy1
    have hyeq : y = mk 0 0 y.snd := ext (by rw [fst_mk, hyf]; rfl) (by rw [snd_mk])
    rw [hyeq, mk_mul_mk] at hy1
    have h3 : (0 : ℤ) • m + b • y.snd = 0 := by
      have := congrArg (fun p : R_206 => p.snd) hy1
      rwa [snd_mk] at this
    rw [zero_smul, zero_add] at h3
    have hm : y.snd = 0 := smul_eq_zero_of_ne h3 hb
    rw [hyeq, hm]
    exact DartLean.R_206.mk_zero

end R_206

/-- **`PROP_000073` ("nonsingular") for `RING_000206`** = the Kronecker algebra `Γ₂(ℤ)`, on both
sides.  DART records `true`/`true`, reason *"Nonsingular elements must lie in `J(R)`, and the
annihilator of nonzero elements of `J(R)` is `[0, M; 0, 0]`, which is not essential"*.

The proof used here is the cheaper direct one: for `z = [[a, m], [0, b]] ≠ 0` one of the two
nonzero left ideals `[[ℤ,0],[0,0]]`, `[[0,ℤ²],[0,0]]` meets `l(z)` trivially — if `b ≠ 0` the
second one does (`b · n = 0` forces `n = 0` in the torsion-free `ℤ²`), and if `b = 0` the first
does.  So no nonzero element has an essential left annihilator.  The right-hand side follows
from the antidiagonal involution `R_206.starRing` (`PROP_000163`). -/
@[dart_ring_property]
theorem P_73_left_R_206 : P_73.left R_206 := R_206.isLeftNonsingular_R_206

@[dart_ring_property]
theorem P_73_right_R_206 : P_73.right R_206 :=
  RingProperty.right_of_starRing R_206.starRing P_73_left_R_206

end

section

namespace R_206

/-- The scalar `[[k, 0], [0, k]]` is central. -/
theorem mk_scalar_mem_center (k : ℤ) : mk k k 0 ∈ Set.center R_206 := by
  rw [Set.mem_center_iff]
  refine ⟨fun p => ?_, fun _ _ => (mul_assoc _ _ _).symm, fun _ _ => mul_assoc _ _ _⟩
  change mk k k 0 * p = p * mk k k 0
  rw [← mk_fst_snd p, mk_mul_mk, mk_mul_mk, mk_eq_mk_iff]
  refine ⟨mul_comm _ _, mul_comm _ _, ?_⟩
  simp only [smul_zero, add_zero, zero_add]

/-- The scalar `[[k, 0], [0, k]]`, `k ≠ 0`, is regular (`ℤ × ℤ` is torsion-free). -/
theorem mk_scalar_mem_nonZeroDivisors {k : ℤ} (hk : k ≠ 0) :
    mk k k 0 ∈ nonZeroDivisors R_206 := by
  have key : ∀ p : R_206, mk k k 0 * p = 0 → p = 0 := by
    intro p hp
    rw [← mk_fst_snd p, mk_mul_mk, ← DartLean.R_206.mk_zero, mk_eq_mk_iff] at hp
    rw [← mk_fst_snd p, ← DartLean.R_206.mk_zero, mk_eq_mk_iff]
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨(mul_eq_zero.mp h1).resolve_left hk, (mul_eq_zero.mp h2).resolve_left hk, ?_⟩
    rw [smul_zero, add_zero] at h3
    have h3' : (k • R_206N.val p.snd : ℤ × ℤ) = 0 := h3
    rw [Prod.ext_iff] at h3'
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
      mul_eq_zero, hk, false_or] at h3'
    exact Prod.ext h3'.1 h3'.2
  refine mem_nonZeroDivisors_iff.mpr ⟨fun p hp => key p hp, fun p hp => key p ?_⟩
  rw [(Set.mem_center_iff.mp (mk_scalar_mem_center k)).comm p |>.eq]; exact hp

/-- A regular element `[[a, n], [0, b]]` has `a ≠ 0` and `b ≠ 0`. -/
theorem fst_ne_zero_of_mem_nonZeroDivisors {s : R_206} (hs : s ∈ nonZeroDivisors R_206) :
    s.fst.1 ≠ 0 ∧ s.fst.2 ≠ 0 := by
  obtain ⟨hL, hR⟩ := mem_nonZeroDivisors_iff.mp hs
  constructor
  · intro ha
    have h0 : s * mk 1 0 0 = 0 := by
      rw [← mk_fst_snd s, mk_mul_mk, ← DartLean.R_206.mk_zero, mk_eq_mk_iff, ha]
      simp
    have := hL _ h0
    rw [← DartLean.R_206.mk_zero, mk_eq_mk_iff] at this
    exact one_ne_zero this.1
  · intro hb
    have h0 : mk 0 1 0 * s = 0 := by
      rw [← mk_fst_snd s, mk_mul_mk, ← DartLean.R_206.mk_zero, mk_eq_mk_iff, hb]
      simp
    have := hR _ h0
    rw [← DartLean.R_206.mk_zero, mk_eq_mk_iff] at this
    exact one_ne_zero this.2.1

end R_206

open R_206 in
/-- **`RING_000206` (`Γ₂(ℤ)`) is right Ore** (`PROP_000094`).  A regular `s = [[a, n], [0, b]]`
has `a, b ≠ 0`, and `s · [[b, −n], [0, a]] = ab · 1` is central and regular, so
`r · (ab) = s · ([[b, −n], [0, a]] r)` (see `OreCentralMultiple.P_94_right`; the central
localization at `ℤ ∖ 0` is the Artinian ring `[[ℚ, ℚ²], [0, ℚ]]`). -/
@[dart_ring_property]
theorem P_94_right_R_206 : P_94.right R_206 := by
  refine OreCentralMultiple.P_94_right fun s hs => ?_
  obtain ⟨ha, hb⟩ := fst_ne_zero_of_mem_nonZeroDivisors hs
  have hgen : ∀ (a b : ℤ) (n : R_206N), mk a b n * mk b a (-n) = mk (a * b) (a * b) 0 := by
    intro a b n
    rw [mk_mul_mk, mk_eq_mk_iff]
    refine ⟨rfl, mul_comm _ _, ?_⟩
    rw [smul_neg, neg_add_cancel]
  have hmul : s * mk s.fst.2 s.fst.1 (-s.snd) = mk (s.fst.1 * s.fst.2) (s.fst.1 * s.fst.2) 0 := by
    have := hgen s.fst.1 s.fst.2 s.snd
    rwa [mk_fst_snd] at this
  refine ⟨mk s.fst.2 s.fst.1 (-s.snd), ?_, ?_⟩
  · rw [hmul]; exact mk_scalar_mem_nonZeroDivisors (mul_ne_zero ha hb)
  · rw [hmul]; exact mk_scalar_mem_center _

end

section

/-- **`PROP_000096` ("quasi-duo") for `RING_000206`** = the Kronecker algebra `Γ₂(ℤ)`, on both
sides.  DART records `true`/`true` with reason *"`R/J(R)` is duo"*.

`J(Γ₂(ℤ))` is the preimage of `J(ℤ × ℤ)` under the diagonal projection
(`TrivSqZeroExt.mem_jacobson_iff`), so it contains every element with zero diagonal — in
particular every additive commutator, since the diagonal ring `ℤ × ℤ` is commutative.  Hence
`R/J(R)` is commutative and every maximal one-sided ideal is two-sided
(`DartLean.P_96_of_commutator_mem_jacobson`).  The right-hand side follows from the antidiagonal
involution `R_206.starRing` (`PROP_000163`). -/
@[dart_ring_property]
theorem P_96_left_R_206 : P_96.left R_206 := by
  refine DartLean.P_96_of_commutator_mem_jacobson (fun x y => ?_)
  refine TrivSqZeroExt.mem_jacobson_iff (R := ℤ × ℤ) (M := R_206N) |>.mpr ?_
  have h : (x * y - y * x).fst = 0 := by
    rw [TrivSqZeroExt.fst_sub, R_206.fst_mul, R_206.fst_mul, mul_comm, sub_self]
  rw [h]
  exact Ideal.zero_mem _

@[dart_ring_property]
theorem P_96_right_R_206 : P_96.right R_206 :=
  RingProperty.right_of_starRing R_206.starRing P_96_left_R_206

end

section

namespace R_206

end R_206

open R_206 in
/-- **`RING_000206` (`Γ₂(ℤ)`) is compressible** (`PROP_000144`), by the triangular-ring argument.
An idempotent `[[p, x], [0, q]]` has `p, q ∈ {0, 1}` and `px + xq = x`.  For `e ≠ 0, 1` the
corner `eRe` is `ℤ e` (`e r e = r₁₁ e` resp. `r₂₂ e`), which is `e Z(R) e` via the central scalars
`[[k, 0], [0, k]]`; `e = 0` is trivial and `e = 1` is `Z(R) = Z(R)`. -/
@[dart_ring_property]
theorem P_144_R_206 : P_144 R_206 := by
  intro e he
  by_cases he1 : e = 1
  · subst he1; exact DartLean.cornerCenter_one_eq_centerCorner
  obtain ⟨p, q, x, rfl⟩ : ∃ p q x, e = mk p q x := ⟨_, _, _, (mk_fst_snd e).symm⟩
  have he' := he.eq
  rw [mk_mul_mk, mk_eq_mk_iff] at he'
  obtain ⟨hp, hq, hx⟩ := he'
  have hp' : p = 0 ∨ p = 1 := by
    have : p * (p - 1) = 0 := by rw [mul_sub, hp, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hq' : q = 0 ∨ q = 1 := by
    have : q * (q - 1) = 0 := by rw [mul_sub, hq, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  refine DartLean.cornerCenter_eq_centerCorner_of_forall_exists_center he fun r => ?_
  obtain ⟨a, b, m, rfl⟩ : ∃ a b m, r = mk a b m := ⟨_, _, _, (mk_fst_snd r).symm⟩
  rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
  · -- `e = 0`
    simp only [zero_smul, add_zero] at hx
    subst hx
    refine ⟨mk 0 0 0, mk_scalar_mem_center 0, ?_⟩
    simp only [mk_mul_mk, mk_eq_mk_iff]
    simp
  · refine ⟨mk b b 0, mk_scalar_mem_center b, ?_⟩
    simp only [mk_mul_mk, mk_eq_mk_iff]
    simp
  · refine ⟨mk a a 0, mk_scalar_mem_center a, ?_⟩
    simp only [mk_mul_mk, mk_eq_mk_iff]
    simp
  · exfalso
    apply he1
    simp only [one_smul] at hx
    have hx0 : x = 0 := by simpa using hx
    rw [hx0]
    exact R_206.mk_one

end

section

/-- `RING_000206` is **countable** (`PROP_000149`): as a set it is `ℤ × ℤ × (ℤ × ℤ)`. -/
@[dart_ring_property]
theorem P_149_R_206 : P_149 R_206 := by
  dsimp [P_149]
  infer_instance

end

section

namespace R_206N

@[simp] theorem val_add (v w : R_206N) : val (v + w) = val v + val w := rfl
@[simp] theorem val_neg (v : R_206N) : val (-v) = -val v := rfl
@[simp] theorem val_smul (a : ℤ) (v : R_206N) : val (a • v) = a • val v := rfl

end R_206N

namespace R_206

/-- The off-diagonal ideal `{[[0, (v, 0)], [0, 0]]}`. -/
def Nfst : TwoSidedIdeal R_206 :=
  TwoSidedIdeal.mk' {x | x.fst = 0 ∧ (R_206N.val x.snd).2 = 0}
    ⟨by simp, by simp⟩
    (fun {x y} ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => ⟨by rw [TrivSqZeroExt.fst_add, hx1, hy1, add_zero],
      by rw [TrivSqZeroExt.snd_add, R_206N.val_add]; simp [hx2, hy2]⟩)
    (fun {x} ⟨hx1, hx2⟩ => ⟨by rw [TrivSqZeroExt.fst_neg, hx1, neg_zero],
      by rw [TrivSqZeroExt.snd_neg, R_206N.val_neg]; simp [hx2]⟩)
    (fun {r x} ⟨hx1, hx2⟩ => ⟨by rw [fst_mul, hx1, mul_zero],
      by rw [snd_mul, hx1, R_206N.val_add]; simp [R_206.Bimodule.smul_def, hx2]⟩)
    (fun {x r} ⟨hx1, hx2⟩ => ⟨by rw [fst_mul, hx1, zero_mul],
      by rw [snd_mul, hx1, R_206N.val_add]; simp [R_206.Bimodule.op_smul_def, hx2]⟩)

/-- The off-diagonal ideal `{[[0, (0, w)], [0, 0]]}`. -/
def Nsnd : TwoSidedIdeal R_206 :=
  TwoSidedIdeal.mk' {x | x.fst = 0 ∧ (R_206N.val x.snd).1 = 0}
    ⟨by simp, by simp⟩
    (fun {x y} ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => ⟨by rw [TrivSqZeroExt.fst_add, hx1, hy1, add_zero],
      by rw [TrivSqZeroExt.snd_add, R_206N.val_add]; simp [hx2, hy2]⟩)
    (fun {x} ⟨hx1, hx2⟩ => ⟨by rw [TrivSqZeroExt.fst_neg, hx1, neg_zero],
      by rw [TrivSqZeroExt.snd_neg, R_206N.val_neg]; simp [hx2]⟩)
    (fun {r x} ⟨hx1, hx2⟩ => ⟨by rw [fst_mul, hx1, mul_zero],
      by rw [snd_mul, hx1, R_206N.val_add]; simp [R_206.Bimodule.smul_def, hx2]⟩)
    (fun {x r} ⟨hx1, hx2⟩ => ⟨by rw [fst_mul, hx1, zero_mul],
      by rw [snd_mul, hx1, R_206N.val_add]; simp [R_206.Bimodule.op_smul_def, hx2]⟩)

theorem mem_Nfst {x : R_206} : x ∈ Nfst ↔ x.fst = 0 ∧ (R_206N.val x.snd).2 = 0 := by
  simp [Nfst, TwoSidedIdeal.mem_mk']

theorem mem_Nsnd {x : R_206} : x ∈ Nsnd ↔ x.fst = 0 ∧ (R_206N.val x.snd).1 = 0 := by
  simp [Nsnd, TwoSidedIdeal.mem_mk']

end R_206

/-- `RING_000206` is not subdirectly irreducible (`PROP_000178`): the square-zero off-diagonal
ideal `ℤ × ℤ` splits as `ℤ × 0` and `0 × ℤ`, two nonzero ideals meeting in `0`. -/
@[dart_ring_property]
theorem not_P_178_R_206 : ¬ P_178 R_206 := by
  rintro ⟨I, hI, hmin⟩
  have hne : ∀ J : TwoSidedIdeal R_206, (∃ x ∈ J, x ≠ 0) → J ≠ ⊥ := by
    rintro J ⟨x, hx, hx0⟩ hJ
    rw [hJ, TwoSidedIdeal.mem_bot] at hx
    exact hx0 hx
  have h1 := hmin R_206.Nfst (hne _ ⟨R_206.x, R_206.mem_Nfst.2 ⟨by simp [R_206.x], by simp [R_206.x]⟩,
    R_206.x_ne_zero⟩)
  have h2 := hmin R_206.Nsnd (hne _ ⟨R_206.mk 0 0 (R_206N.of (0, 1)),
    R_206.mem_Nsnd.2 ⟨by simp, by simp⟩, fun h => by
      have := congrArg (fun p : R_206 => R_206N.val p.snd) h
      simp at this⟩)
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hI (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot _).2 (hc x hx))
  obtain ⟨hf1, hs1⟩ := R_206.mem_Nfst.1 (h1 hxI)
  obtain ⟨-, hs2⟩ := R_206.mem_Nsnd.1 (h2 hxI)
  refine hx0 (R_206.ext (by rw [hf1]; rfl) ?_)
  have : R_206N.val x.snd = 0 := Prod.ext hs2 hs1
  exact this

end

section

open Polynomial

/-- **Peirce trick with an injectivity hypothesis**: if `E` is idempotent, `u ≠ 0` satisfies
`E u = u`, `u E = 0`, and the only `r` with `r (1 - E) = 0` and `r u = 0` is `r = 0`, then `R` is
not left McCoy, witnessed by `f = E + u t`, `g = (1 - E) - u t`. -/
theorem R_206.not_P_156_left_of_peirce {R : Type*} [Ring R] {E u : R} (hE : IsIdempotentElem E)
    (h1 : E * u = u) (h2 : u * E = 0) (hu0 : u ≠ 0)
    (hinj : ∀ r : R, r * (1 - E) = 0 → r * u = 0 → r = 0) : ¬ P_156.left R := by
  intro hmc
  have huu : u * u = 0 := by
    calc u * u = u * (E * u) := by rw [h1]
      _ = 0 := by rw [← mul_assoc, h2, zero_mul]
  have hE1 : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE.eq, sub_self]
  have hu1 : u * (1 - E) = u := by rw [mul_sub, mul_one, h2, sub_zero]
  set f : R[X] := C E + C u * X with hf
  set g : R[X] := C (1 - E) - C u * X with hg
  have hf0 : f ≠ 0 := fun h => hu0 (by simpa [f, coeff_one] using congrArg (fun p => p.coeff 1) h)
  have hg0 : g ≠ 0 := fun h => hu0 (by simpa [g, coeff_one] using congrArg (fun p => p.coeff 1) h)
  have hfg : f * g = 0 := by
    have hX : ∀ a : R, X * C a = C a * X := fun a => X_mul_C a
    have hXu : X * (C u * X) = C u * (X * X) := by rw [← mul_assoc, hX, mul_assoc]
    calc f * g = C (E * (1 - E)) + C (u * (1 - E) - E * u) * X - C (u * u) * X * X := by
          simp only [f, g, add_mul, mul_sub, C_mul, C_sub, sub_mul, mul_assoc, hX, hXu]
          abel
      _ = 0 := by rw [hE1, hu1, h1, huu, sub_self]; simp
  obtain ⟨r, hr, hrg⟩ := hmc f g hf0 hg0 hfg
  have c0 : r * (1 - E) = 0 := by simpa [g, coeff_one] using congrArg (fun p => p.coeff 0) hrg
  have c1 : r * u = 0 := by simpa [g, coeff_one] using congrArg (fun p => p.coeff 1) hrg
  exact hr (hinj r c0 c1)

namespace R_206

theorem mul_e_eq (r : R_206) : r * e = mk r.fst.1 0 0 := by
  conv_lhs => rw [← mk_fst_snd r]
  rw [e, mk_mul_mk]
  refine ext ?_ ?_ <;> simp

end R_206

/-- `RING_000206` is not left McCoy (`PROP_000156`): with `e = E₁₁` and `u = (1, 0) E₁₂`, the
polynomials `f = e + u t`, `g = (1 - e) - u t` satisfy `f g = 0`, while `r (1 - e) = 0 = r u`
forces `r = 0`. -/
@[dart_ring_property]
theorem not_P_156_left_R_206 : ¬ P_156.left R_206 := by
  refine R_206.not_P_156_left_of_peirce (E := R_206.e) (u := R_206.x) ?_ R_206.e_mul_x
    R_206.x_mul_e R_206.x_ne_zero ?_
  · exact R_206.e_mul_e
  · intro r h0 h1
    have hre : r = r * R_206.e := by
      rw [mul_sub, mul_one, sub_eq_zero] at h0
      exact h0
    rw [R_206.mul_e_eq] at hre
    rw [hre, R_206.x, R_206.mk_mul_mk] at h1
    have h2 := congrArg (fun p : R_206 => (R_206N.val p.snd).1) h1
    have h3 : r.fst.1 = 0 := by simpa using h2
    rw [hre, h3]
    refine R_206.ext ?_ ?_
    · simp
    · rw [R_206.snd_mk]; rfl

/-- `RING_000206` is not right McCoy (`PROP_000156`): `Γ₂(ℤ)` is a `*`-ring
(`R_206.starRing`, the antidiagonal flip), so the left refutation transports. -/
@[dart_ring_property]
theorem not_P_156_right_R_206 : ¬ P_156.right R_206 :=
  RingProperty.not_right_of_starRing R_206.starRing not_P_156_left_R_206

end

section

/-- `RING_000206` is not a left UGP ring (`PROP_000157`): with `y = [[0, (1,0)], [0, 5]]` and
`x = [[0, (2,0)], [0, 5]]` one has `R x = R y` (`x = [[2,0],[0,1]] y`,
`y = [[3,(-1,0)],[0,1]] x`), but a unit `u = [[±1, ·], [0, ±1]]` with `x = u y` would need
`2 = ±1 + 5 q`. -/
@[dart_ring_property]
theorem not_P_157_left_R_206 : ¬ P_157.left R_206 := by
  intro h
  set y : R_206 := R_206.mk 0 5 (R_206N.of (1, 0)) with hy
  set x : R_206 := R_206.mk 0 5 (R_206N.of (2, 0)) with hx
  set u1 : R_206 := R_206.mk 2 1 0 with hu1
  set u2 : R_206 := R_206.mk 3 1 (R_206N.of (-1, 0)) with hu2
  have hxy : x = u1 * y := by
    rw [hx, hu1, hy, R_206.mk_mul_mk]
    refine R_206.ext ?_ ?_ <;> simp
    rfl
  have hyx : y = u2 * x := by
    rw [hx, hu2, hy, R_206.mk_mul_mk]
    refine R_206.ext ?_ ?_ <;> simp
    rfl
  have hset : {z : R_206 | ∃ r : R_206, z = r * x} = {z : R_206 | ∃ r : R_206, z = r * y} := by
    ext z
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * u1, by rw [hxy, mul_assoc]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * u2, by rw [hyx, mul_assoc]⟩
  obtain ⟨u, hu, hxu⟩ := h x y hset
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hfst : u.fst.1 * w.fst.1 = 1 := by
    have := congrArg (fun p : R_206 => p.fst.1) hw
    have h1 : (1 : R_206).fst = 1 := TrivSqZeroExt.fst_one
    rw [R_206.fst_mul, h1] at this
    exact this
  have ha : u.fst.1 = 1 ∨ u.fst.1 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hfst
  rw [← R_206.mk_fst_snd u, hx, hy, R_206.mk_mul_mk] at hxu
  have h2 := congrArg (fun p : R_206 => (R_206N.val p.snd).1) hxu
  simp at h2
  omega

end

end DartLean
