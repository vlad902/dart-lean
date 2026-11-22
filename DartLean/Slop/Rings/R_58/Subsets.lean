module

public import DartLean.Slop.Rings.R_58.Properties
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_58.AntiAutIndex
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

/-- `SUBSET_000001`: the Jacobson radical of `R_58` is `{0}`.

A nonzero `j ∈ J(R_58)` lifts to an infinite-rank `f ∈ T`, so `a * j * b = 1` for suitable `a, b`
(`exists_mul_mul_eq_one_of_not_fg_range`).  Then `a * j` is again in the radical (a left ideal) and
has a right inverse, which `not_mul_eq_one_of_mem_jacobson` rules out. -/
@[dart_ring_fact]
theorem R_58_jacobson_eq : Ring.jacobson R_58 = ⊥ := by
  refine eq_bot_iff.mpr fun j hj => ?_
  by_contra hj0
  rw [Submodule.mem_bot] at hj0
  obtain ⟨f, rfl⟩ := R_58.mk_surjective j
  have hfS : f ∉ R_58S := fun h => hj0 (R_58.mk_eq_zero_iff.mpr h)
  have hfg : ¬ (LinearMap.range (f : Module.End ℚ (ℕ →₀ ℚ))).FG := fun h => hfS (mem_R_58S.mpr h)
  obtain ⟨g, h, hgh⟩ :=
    exists_mul_mul_eq_one_of_not_fg_range rank_R_15_module (f : Module.End ℚ (ℕ →₀ ℚ)) hfg
  have hmap : R_58.mk g * R_58.mk f * R_58.mk h = (1 : R_58) := by
    rw [← map_mul, ← map_mul]
    exact (congrArg R_58.mk hgh).trans (map_one _)
  exact not_mul_eq_one_of_mem_jacobson (Submodule.smul_mem _ (R_58.mk g) hj) hmap

/-- **A simple ring that is not semisimple has zero socle**: by `IsSimpleRing.tfae`, for a simple
ring "semisimple" is equivalent to "there exists a minimal left ideal", and the socle is the
supremum of the atoms. -/
theorem socle_eq_bot_of_isSimpleRing {S : Type*} [Ring S] [IsSimpleRing S]
    (h : ¬ IsSemisimpleRing S) : Ring.socle S = ⊥ := by
  have hna : ¬ ∃ I : Ideal S, IsAtom I := fun ha => h ((IsSimpleRing.tfae.out 3 1).mp ha)
  rw [socle_eq_sSup_atoms]
  exact sSup_eq_bot.mpr fun I hI => absurd ⟨I, hI⟩ hna

@[dart_ring_fact]
theorem R_58_socle_eq : Ring.socle R_58 = ⊥ :=
  have : IsSimpleRing R_58 := P_3_R_58
  socle_eq_bot_of_isSimpleRing not_P_5_R_58

@[dart_ring_fact]
theorem R_58_socle_op_eq : Ring.socle R_58ᵐᵒᵖ = ⊥ :=
  have : IsSimpleRing R_58ᵐᵒᵖ := P_3.symmetric P_3_R_58
  socle_eq_bot_of_isSimpleRing (fun h => not_P_5_R_58 ((P_5.symmetric_iff R_58).mpr h))

/-- `R_58` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_58_zeroDivisors_eq : zeroDivisors R_58 = (units R_58)ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr P_14_R_58

open R_58 in
/-- **Fredholm operators lift to units of `R_58`**: an explicit parametrix.  Choose a complement
`C` of `ker X` and a left inverse `g` of `X|_C`; then `Y = g` satisfies `YX ≡ 1` (error in
`ker X`) and `XY ≡ 1` (error the image of a complement of `range X`). -/
theorem R_58_isUnit_mk_of_isFred {X : R_15} (h : IsFred (X : Module.End ℚ (ℕ →₀ ℚ))) :
    IsUnit (R_58.mk X) := by
  classical
  set f : Module.End ℚ (ℕ →₀ ℚ) := X with hfX
  have hker := h.ker
  have hcoker := h.coker
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  have hinj : LinearMap.ker (f ∘ₗ C.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hmem : (c : ℕ →₀ ℚ) ∈ LinearMap.ker f ⊓ C := ⟨hc, c.property⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (f ∘ₗ C.subtype) hinj
  have hgc : ∀ c ∈ C, (g (f c) : ℕ →₀ ℚ) = c := fun c hc => by
    have := congrArg (fun φ => ((φ ⟨c, hc⟩ : C) : ℕ →₀ ℚ)) hg
    simpa using this
  set Y : Module.End ℚ (ℕ →₀ ℚ) := C.subtype ∘ₗ g with hY
  have hdec : ∀ v : ℕ →₀ ℚ, ∃ k ∈ LinearMap.ker f, ∃ c ∈ C, k + c = v := fun v =>
    Submodule.mem_sup.mp (hC.sup_eq_top ▸ Submodule.mem_top : v ∈ LinearMap.ker f ⊔ C)
  have hYf : ∀ v, Y (f v) - v ∈ LinearMap.ker f := fun v => by
    obtain ⟨k, hk, c, hc, rfl⟩ := hdec v
    have hk' : f k = 0 := hk
    simp only [hY, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, map_add, hk',
      zero_add, hgc c hc]
    rw [show c - (k + c) = -k by abel]
    exact neg_mem hk
  have h1 : (Y ∘ₗ f - LinearMap.id).HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range]
    refine Submodule.FG.of_le (Module.Finite.iff_fg.mp hker) ?_
    rintro _ ⟨v, rfl⟩
    exact hYf v
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range f)
  have hWfin : Module.Finite ℚ W :=
    Module.Finite.equiv (Submodule.quotientEquivOfIsCompl _ W hW)
  have hfY : ∀ u, f (Y (f u)) = f u := fun u => by
    have := hYf u
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
    exact this
  have h2 : (f ∘ₗ Y - LinearMap.id).HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range]
    refine Submodule.FG.of_le (Submodule.FG.map (f ∘ₗ Y - LinearMap.id)
      (Module.Finite.iff_fg.mp hWfin)) ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨r, hr, w, hw, rfl⟩ := Submodule.mem_sup.mp
      (hW.sup_eq_top ▸ Submodule.mem_top : v ∈ LinearMap.range f ⊔ W)
    obtain ⟨u, rfl⟩ := hr
    refine ⟨w, hw, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply,
      map_add, hfY]
    abel
  let YR : R_15 := Y
  have e1 : R_58.mk (YR * X) = 1 := mk_eq_one_iff.mpr h1
  have e2 : R_58.mk (X * YR) = 1 := mk_eq_one_iff.mpr h2
  rw [map_mul] at e1 e2
  exact ⟨⟨R_58.mk X, R_58.mk YR, e2, e1⟩, rfl⟩

open R_58 in
/-- The units of `End(ℚ^(ℕ)) / (finite rank)` are the classes of Fredholm operators (finite
dimensional kernel and cokernel). -/
theorem R_58_mem_units_iff (x : R_58) :
    x ∈ units R_58 ↔ ∃ X : R_15, R_58.mk X = x ∧ IsFred (X : Module.End ℚ (ℕ →₀ ℚ)) := by
  constructor
  · intro hx
    obtain ⟨X, rfl⟩ := R_58.mk_surjective x
    exact ⟨X, rfl, isFred_of_isUnit hx⟩
  · rintro ⟨X, rfl, hX⟩
    exact R_58_isUnit_mk_of_isFred hX

open R_58 in
/-- `units R_58` as a set (`R_58_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_58_units_eq :
    (units R_58 : Set R_58) =
      {x : R_58 | ∃ X : R_15, R_58.mk X = x ∧ IsFred (X : Module.End ℚ (ℕ →₀ ℚ))} :=
  Set.ext fun y => R_58_mem_units_iff (x := y)

/-- Two endomorphisms differing by a finite-rank map have the same class in `R_58`. -/
theorem R_58_mk_eq_of_fg {X Y : Module.End ℚ (ℕ →₀ ℚ)} (h : (LinearMap.range (Y - X)).FG) :
    R_58.mk (show R_15 from Y) = R_58.mk (show R_15 from X) := by
  rw [← sub_eq_zero, ← map_sub]
  exact R_58.mk_eq_zero_iff_fg.mpr h

/-- **Nilpotents** of `End(ℚ^(ℕ)) / (finite rank)`: nilpotents lift, so they are exactly the
classes of nilpotent operators. -/
theorem R_58_mem_nilpotents_iff (x : R_58) :
    x ∈ nilpotents R_58 ↔
      ∃ X : Module.End ℚ (ℕ →₀ ℚ), IsNilpotent X ∧ R_58.mk (show R_15 from X) = x := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨X, rfl⟩ := R_58.mk_surjective x
    let X' : Module.End ℚ (ℕ →₀ ℚ) := X
    have hg : (LinearMap.range (X' ^ (n + 1))).FG := by
      refine R_58.mk_eq_zero_iff_fg.mp ?_
      change R_58.mk (X ^ (n + 1)) = 0
      rw [map_pow, pow_succ, hn, zero_mul]
    obtain ⟨π, h1, h2, h3⟩ := exists_proj_ker_of_fg_range X' (X' ^ (n + 1)) hg
    refine ⟨X' * π, ⟨n + 1, ?_⟩, R_58_mk_eq_of_fg h3⟩
    rw [pow_mul_proj_of_commute (Commute.self_pow X' (n + 1)) h1 h2]
    refine LinearMap.ext fun v => ?_
    exact h1 v
  · rintro ⟨X, hX, rfl⟩
    exact hX.map R_58.mk

/-- `nilpotents R_58` as a set (`R_58_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_58_nilpotents_eq :
    (nilpotents R_58 : Set R_58) =
      {x : R_58 | ∃ X : Module.End ℚ (ℕ →₀ ℚ), IsNilpotent X ∧ R_58.mk (show R_15 from X) = x} :=
  Set.ext fun y => R_58_mem_nilpotents_iff (x := y)

/-- **Idempotents** of `End(ℚ^(ℕ)) / (finite rank)`: idempotents lift, so they are exactly the
classes of projections onto a subspace along a complement. -/
theorem R_58_mem_idempotents_iff (x : R_58) :
    x ∈ idempotents R_58 ↔
      ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q),
        R_58.mk (show R_15 from p.projection q h) = x := by
  constructor
  · intro hx
    obtain ⟨X, rfl⟩ := R_58.mk_surjective x
    let X' : Module.End ℚ (ℕ →₀ ℚ) := X
    have hg : (LinearMap.range (X' * X' - X')).FG := by
      refine R_58.mk_eq_zero_iff_fg.mp ?_
      change R_58.mk (X * X - X) = 0
      rw [map_sub, map_mul, hx.eq, sub_self]
    obtain ⟨π, h1, h2, h3⟩ := exists_proj_ker_of_fg_range X' (X' * X' - X') hg
    have hc : Commute X' (X' * X' - X') :=
      ((Commute.refl X').mul_right (Commute.refl X')).sub_right (Commute.refl X')
    have hN : IsIdempotentElem (X' * π) := by
      have h := pow_mul_proj_of_commute hc h1 h2 1
      rw [pow_two, pow_two] at h
      change (X' * π) * (X' * π) = X' * π
      rw [h]
      refine LinearMap.ext fun v => ?_
      have := h1 v
      change X' (X' (π v)) - X' (π v) = 0 at this
      exact sub_eq_zero.mp this
    obtain ⟨p, q, h, hpq⟩ := (isIdempotentElem_iff_exists_projection _).mp hN
    exact ⟨p, q, h, by rw [← hpq]; exact R_58_mk_eq_of_fg h3⟩
  · rintro ⟨p, q, h, rfl⟩
    exact (Submodule.isIdempotentElem_projection h).map R_58.mk

/-- `idempotents R_58` as a set (`R_58_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_58_idempotents_eq :
    (idempotents R_58 : Set R_58) =
      {x : R_58 | ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), R_58.mk
        (show R_15 from p.projection q h) = x} :=
  Set.ext fun y => R_58_mem_idempotents_iff (x := y)

end DartLean
