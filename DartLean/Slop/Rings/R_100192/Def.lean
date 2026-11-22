module

public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.ChainConditions.LocalIdempotents
public import DartLean.Slop.Annihilators.AnnihilatorDomain
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_90.Def

@[expose] public section

/-! # Infinitely many orthogonal idempotents in an adic completion

If a commutative ring `R` maps to `S` and the images of `e : ℕ → R` are nonzero pairwise
orthogonal idempotents of `S`, then along `I = ker φ` the classes `ē n ∈ R ⧸ I` are nonzero
orthogonal idempotents, which lift (uniquely, `AdicCompletionEngines`) to nonzero orthogonal
idempotents of `R̂ = AdicCompletion I R`.

An infinite orthogonal family of nonzero idempotents in a commutative ring kills finite uniform
dimension (`P_85`), ACC and DCC on annihilators (`P_89`, `P_90`), Goldie (`P_86`) and ACC on
principal ideals (`P_88`).  Taking `R = ℤ[X_n : n ∈ ℕ]` (a UFD, so it has all five properties) and
`φ` the evaluation at the unit vectors `δ_m ∈ ℤ^ℕ`, i.e. `φ(f) = (f(δ_m))_m ∈ ℤ^ℕ`, the variables
`X_n ↦ δ_n` are such a family: this refutes `MP_13` for all five properties. -/

universe u

namespace DartLean

namespace R_100192

open AdicCompletion

variable {R : Type u} [CommRing R]

/-- **Engine**: orthogonal idempotents modulo `ker φ` give orthogonal idempotents of the
`ker φ`-adic completion. -/
theorem exists_orthogonalIdempotents_adicCompletion {S : Type*} [CommRing S] (φ : R →+* S)
    (e : ℕ → R) (he : OrthogonalIdempotents (fun n => φ (e n))) (h0 : ∀ n, φ (e n) ≠ 0) :
    ∃ g : ℕ → AdicCompletion (RingHom.ker φ) R, OrthogonalIdempotents g ∧ ∀ n, g n ≠ 0 := by
  have hq : ∀ n, IsIdempotentElem (Ideal.Quotient.mk (RingHom.ker φ) (e n)) := fun n => by
    rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_mul,
      (he.idem n).eq, sub_self]
  choose g hg hge using fun n =>
    AdicCompletionEngines.exists_isIdempotentElem_evalOneₐ_eq (RingHom.ker φ) (hq n)
  refine ⟨g, ⟨hg, fun i j hij => ?_⟩, fun n hn => h0 n ?_⟩
  · refine AdicCompletionEngines.eq_zero_of_isIdempotentElem_of_evalOneₐ_eq_zero
      (RingHom.ker φ) ((hg i).mul (hg j)) ?_
    rw [map_mul, hge, hge, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, map_mul]
    exact he.ortho hij
  · have := hge n
    rw [hn, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker] at this
    exact this

/-- The same family already lives in `R ⧸ ker φ` (used for `MP_15`: a quotient is a finite-type
algebra). -/
theorem exists_orthogonalIdempotents_quotient {S : Type*} [CommRing S] (φ : R →+* S)
    (e : ℕ → R) (he : OrthogonalIdempotents (fun n => φ (e n))) (h0 : ∀ n, φ (e n) ≠ 0) :
    ∃ g : ℕ → R ⧸ RingHom.ker φ, OrthogonalIdempotents g ∧ ∀ n, g n ≠ 0 := by
  refine ⟨fun n => Ideal.Quotient.mk _ (e n), ⟨fun n => ?_, fun i j hij => ?_⟩, fun n hn => h0 n ?_⟩
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_mul,
      (he.idem n).eq, sub_self]
  · change Ideal.Quotient.mk _ (e i) * Ideal.Quotient.mk _ (e j) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, map_mul]
    exact he.ortho hij
  · change Ideal.Quotient.mk _ (e n) = 0 at hn
    rwa [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker] at hn

section Consequences

variable {S : Type*} [CommRing S] {g : ℕ → S}

/-- An infinite orthogonal family of nonzero idempotents refutes finite uniform dimension. -/
theorem not_P_85 (hg : OrthogonalIdempotents g) (h0 : ∀ n, g n ≠ 0) : ¬ P_85.left S :=
  fun h => orthogonallyFinite_of_no_infinite_iSupIndep h ⟨g, hg, h0⟩

/-- … and Goldie. -/
theorem not_P_86 (hg : OrthogonalIdempotents g) (h0 : ∀ n, g n ≠ 0) : ¬ P_86.left S :=
  fun h => not_P_85 hg h0 h.1

/-- … and ACC on (left) annihilators: the annihilators of the tails `{g j | n ≤ j}` increase
strictly (`g n` enters at step `n + 1`). -/
theorem not_P_89 (hg : OrthogonalIdempotents g) (h0 : ∀ n, g n ≠ 0) : ¬ P_89.left S := by
  intro h
  obtain ⟨n, hn⟩ := h (fun n => {a : S | ∀ x ∈ g '' {j | n ≤ j}, a * x = 0})
    (fun n => ⟨_, rfl⟩)
    (fun n a ha x ⟨j, hj, hx⟩ => ha x ⟨j, Nat.le_of_succ_le hj, hx⟩)
  have hmem : g n ∈ {a : S | ∀ x ∈ g '' {j | n + 1 ≤ j}, a * x = 0} := by
    rintro x ⟨j, hj, rfl⟩
    exact hg.ortho (show n ≠ j by have : n + 1 ≤ j := hj; omega)
  have := hn hmem (g n) ⟨n, (le_refl n : n ≤ n), rfl⟩
  exact h0 n ((hg.idem n).eq ▸ this)

/-- … and DCC on (left) annihilators: the annihilators of `{g j | j < n}` decrease strictly. -/
theorem not_P_90 (hg : OrthogonalIdempotents g) (h0 : ∀ n, g n ≠ 0) : ¬ P_90.left S := by
  intro h
  obtain ⟨n, hn⟩ := h (fun n => {a : S | ∀ x ∈ g '' {j | j < n}, a * x = 0})
    (fun n => ⟨_, rfl⟩)
    (fun n a ha x ⟨j, hj, hx⟩ => ha x ⟨j, Nat.lt_succ_of_lt hj, hx⟩)
  have hmem : g n ∈ {a : S | ∀ x ∈ g '' {j | j < n}, a * x = 0} := by
    rintro x ⟨j, hj, rfl⟩
    exact hg.ortho (show n ≠ j by have : j < n := hj; omega)
  have := hn hmem (g n) ⟨n, (Nat.lt_succ_self n : n < n + 1), rfl⟩
  exact h0 n ((hg.idem n).eq ▸ this)

/-- The partial sums `E n = ∑_{j < n} g j`. -/
private theorem partial_mul (hg : OrthogonalIdempotents g) (n : ℕ) :
    (∑ j ∈ Finset.range n, g j) * g n = 0 := by
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun j hj => hg.ortho (by simp at hj; omega)

private theorem partial_idem (hg : OrthogonalIdempotents g) (n : ℕ) :
    IsIdempotentElem (∑ j ∈ Finset.range n, g j) := by
  induction n with
  | zero => simp [IsIdempotentElem]
  | succ n ih =>
    have h1 := partial_mul hg n
    have h2 := (hg.idem n).eq
    rw [IsIdempotentElem, Finset.sum_range_succ] at *
    linear_combination ih + 2 * h1 + h2

/-- … and ACC on principal ideals: `(E 0) ⊊ (E 1) ⊊ ⋯` for the partial sums `E n`. -/
theorem not_P_88 (hg : OrthogonalIdempotents g) (h0 : ∀ n, g n ≠ 0) : ¬ P_88.left S := by
  intro h
  set E : ℕ → S := fun n => ∑ j ∈ Finset.range n, g j with hE
  let c : ℕ → {I : Ideal S // I.IsPrincipal} := fun n => ⟨Ideal.span {E n}, ⟨⟨E n, rfl⟩⟩⟩
  have hlt : ∀ n, c n < c (n + 1) := by
    intro n
    have hsucc : E (n + 1) = E n + g n := Finset.sum_range_succ _ _
    refine lt_of_le_of_ne ?_ fun heq => ?_
    · change Ideal.span {E n} ≤ Ideal.span {E (n + 1)}
      rw [Ideal.span_singleton_le_span_singleton, hsucc]
      refine ⟨E n, ?_⟩
      have h1 := partial_mul hg n
      have h2 := (partial_idem hg n).eq
      simp only [hE] at h1 h2 ⊢
      linear_combination -h2 - h1
    · have hmem : E (n + 1) ∈ Ideal.span {E n} := by
        have := congrArg Subtype.val heq
        change Ideal.span {E n} = Ideal.span {E (n + 1)} at this
        rw [this]; exact Ideal.mem_span_singleton_self _
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
      apply h0 n
      have h1 := partial_mul hg n
      have h2 := (hg.idem n).eq
      simp only [hE] at h1 hr
      rw [Finset.sum_range_succ] at hr
      linear_combination -h2 - (g n) * hr + (r - 1) * h1
  exact (wellFounded_iff_isEmpty_descending_chain.mp h).elim ⟨c, hlt⟩

end Consequences

/-! ## The witness `ℤ[X_n : n ∈ ℕ]` -/

/-- Evaluation of `ℤ[X_n]` at every unit vector `δ_m ∈ ℤ^ℕ`. -/
noncomputable def evalDelta : MvPolynomial (ULift.{u} ℕ) ℤ →+* (ℕ → ℤ) :=
  RingHom.pi fun m => MvPolynomial.eval fun i => if i.down = m then 1 else 0

theorem evalDelta_X (n : ℕ) :
    evalDelta (MvPolynomial.X (ULift.up n)) = Pi.single n 1 := by
  funext m
  simp only [evalDelta, RingHom.pi_apply, MvPolynomial.eval_X, Pi.single_apply]
  split_ifs <;> simp_all [eq_comm]

theorem orthogonal_evalDelta :
    OrthogonalIdempotents fun n => evalDelta.{u} (MvPolynomial.X (ULift.up n)) := by
  refine ⟨fun n => ?_, fun i j hij => ?_⟩
  · rw [evalDelta_X, IsIdempotentElem, ← Pi.single_mul, one_mul]
  · change evalDelta _ * evalDelta _ = 0
    rw [evalDelta_X, evalDelta_X]
    funext m
    simp only [Pi.mul_apply, Pi.single_apply, Pi.zero_apply]
    split_ifs <;> simp_all

theorem evalDelta_X_ne_zero (n : ℕ) : evalDelta.{u} (MvPolynomial.X (ULift.up n)) ≠ 0 := by
  rw [evalDelta_X]
  exact fun h => (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa using congrFun h n)

theorem exists_orthogonal :
    ∃ g : ℕ → AdicCompletion (RingHom.ker evalDelta.{u}) (MvPolynomial (ULift.{u} ℕ) ℤ),
      OrthogonalIdempotents g ∧ ∀ n, g n ≠ 0 :=
  exists_orthogonalIdempotents_adicCompletion _ _ orthogonal_evalDelta evalDelta_X_ne_zero

theorem exists_orthogonal_quotient :
    ∃ g : ℕ → MvPolynomial (ULift.{u} ℕ) ℤ ⧸ RingHom.ker evalDelta.{u},
      OrthogonalIdempotents g ∧ ∀ n, g n ≠ 0 :=
  exists_orthogonalIdempotents_quotient _ _ orthogonal_evalDelta evalDelta_X_ne_zero

theorem ker_evalDelta_ne_top : RingHom.ker evalDelta.{u} ≠ ⊤ := fun h => by
  have h1 : (1 : MvPolynomial (ULift.{u} ℕ) ℤ) ∈ RingHom.ker evalDelta := h ▸ Submodule.mem_top
  rw [RingHom.mem_ker, map_one] at h1
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrFun h1 0)

/-- A commutative domain has finite (indeed `1`) uniform dimension: two nonzero ideals meet. -/
theorem P_85_left_of_isDomain {A : Type*} [CommRing A] [IsDomain A] : P_85.left A := by
  rintro ⟨f, hne, hind⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne 0)
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne 1)
  have h1 : a * b ∈ f 0 := by rw [mul_comm]; exact (f 0).smul_mem b ha
  have h2 : a * b ∈ ⨆ j, ⨆ (_ : j ≠ 0), f j :=
    Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem one_ne_zero ((f 1).smul_mem a hb))
  exact mul_ne_zero ha0 hb0 (Submodule.disjoint_def.mp (hind 0) _ h1 h2)

theorem P_85_left_mvPolynomial : P_85.left (MvPolynomial (ULift.{u} ℕ) ℤ) :=
  P_85_left_of_isDomain

theorem P_89_left_mvPolynomial : P_89.left (MvPolynomial (ULift.{u} ℕ) ℤ) :=
  P_89_of_isDomain

theorem P_90_left_mvPolynomial : P_90.left (MvPolynomial (ULift.{u} ℕ) ℤ) :=
  P_90_of_isDomain

theorem P_86_left_mvPolynomial : P_86.left (MvPolynomial (ULift.{u} ℕ) ℤ) :=
  T_116_mirror.mpr ⟨P_89_left_mvPolynomial, P_85_left_mvPolynomial⟩

end R_100192

end DartLean

namespace DartLean.R_100192

/-- The quotient `ℤ[X_n] ⧸ ker evalDelta` is a nontrivial finite-type algebra. -/
instance : Nontrivial (MvPolynomial (ULift.{u} ℕ) ℤ ⧸ RingHom.ker evalDelta.{u}) :=
  Ideal.Quotient.nontrivial_iff.mpr ker_evalDelta_ne_top

end DartLean.R_100192
