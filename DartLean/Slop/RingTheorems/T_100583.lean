module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100583` — commutative ∧ ACC annihilator ∧ essential socle ⟹ semiprimary

**Strengthening.**  The natural first form concluded *semilocal ∧ π-regular*
(`P_24 ∧ P_46`); the same hypotheses give **semiprimary** (`P_20`), which implies both.  The
conclusion cannot be Artinian/Noetherian: `k ⋉ V` with `dim V = ∞` has annihilators `0, 𝔪, R`
and essential socle `𝔪`.

**Proof.**  Elementary, no literature source known (the closest is Chen–Ding–Yousif, *On Noetherian rings with essential socle*,
J. Aust. Math. Soc. 76 (2004), Cor. 2.3, which additionally assumes a finitely generated socle).
Let `R` be commutative with ACC on annihilators and essential socle `S`.

1. *`ann S = ann F` for a finite `F ⊆ S`.*  Take `F ⊆ S` finite with `ann(ann F)` maximal (ACC);
   for `s ∈ S`, `ann(ann(F ∪ {s})) = ann(ann F)` contains `s`, so `ann F` kills `s`.
2. *`R ⧸ ann F` is a semisimple ring*: `r ↦ (r s)_{s ∈ F}` embeds it in `S^F`.
3. *`I := ann F` is nilpotent*: each `a ∈ I` has `ann a ⊇ S` essential, so Mewborn–Winton
   (`isNilpotent_of_wellFoundedGT_leftAnnihilator`) applies.  Hence `I ≤ J(R)`.
4. `J(R) S = 0` gives `J(R) ≤ I`.  So `J(R) = I` is nilpotent and `R ⧸ J(R)` is semisimple.

Commutativity is needed: the triangular ring `[[ℚ, ℚ], [0, ℤ]]` is left Noetherian with essential
left socle `[[ℚ, ℚ], [0, 0]]` but `R ⧸ J ≅ ℚ × ℤ`.  Since `R` is commutative the sides of `P_89`
and `P_101` are immaterial: `T_100583` is DaRT's side code `2`, `T_100583_right` the mirror.
-/

namespace T100583

variable {R : Type u} [CommRing R]

/-- Step 1: ann(S) = ann(F₀) for a finite `F₀ ⊆ S`. -/
theorem exists_finset_ann (hacc : P_89.left R) (S : Set R) :
    ∃ F : Finset R, (F : Set R) ⊆ S ∧ ∀ r ∈ leftAnnihilator (F : Set R), ∀ s ∈ S, r * s = 0 := by
  classical
  have hwf := wellFoundedGT_leftAnnihilatorPoset hacc
  let g : {F : Finset R // (F : Set R) ⊆ S} → LeftAnnihilatorPoset R := fun F =>
    ⟨leftAnnihilator (leftAnnihilator (F.val : Set R) : Set R), _, rfl⟩
  obtain ⟨_, ⟨F, rfl⟩, hmax⟩ := hwf.has_min (Set.range g) ⟨g ⟨∅, by simp⟩, ⟨_, rfl⟩⟩
  refine ⟨F.val, F.property, fun r hr s hs => ?_⟩
  let F' : {F : Finset R // (F : Set R) ⊆ S} := ⟨insert s F.val, by
    simp only [Finset.coe_insert]; exact Set.insert_subset hs F.property⟩
  have hle : g F ≤ g F' := by
    intro x hx y hy
    exact hx y (fun z hz => hy z (by simp [F', hz]))
  have heq : g F' = g F := by
    by_contra hne
    exact hmax _ ⟨F', rfl⟩ (lt_of_le_of_ne hle (Ne.symm hne))
  -- `s ∈ l(l(F'))` by commutativity, hence `s ∈ l(l(F))`.
  have hs' : s ∈ (g F' : Ideal R) := fun y hy => by
    rw [mul_comm]; exact hy s (by simp [F'])
  rw [heq] at hs'
  rw [mul_comm]
  exact hs' r hr

/-- Step 2: for a finite `F ⊆ soc(R)`, `R ⧸ l(F)` is a semisimple ring: it embeds into
`F → soc(R)` via `r ↦ (r s)_{s ∈ F}`. -/
theorem isSemisimpleRing_quotient (F : Finset R) (hF : (F : Set R) ⊆ Ring.socle R) :
    IsSemisimpleRing (R ⧸ leftAnnihilator (F : Set R)) := by
  let φ : R →ₗ[R] (F → Ring.socle R) :=
    LinearMap.pi fun s => LinearMap.toSpanSingleton R (Ring.socle R) ⟨s.val, hF s.property⟩
  have hker : LinearMap.ker φ = leftAnnihilator (F : Set R) := by
    ext r
    simp [φ, funext_iff, Subtype.ext_iff]
  have : IsSemisimpleModule R (R ⧸ LinearMap.ker φ) :=
    IsSemisimpleModule.congr (φ.quotKerEquivRange)
  rw [hker] at this
  have hM : Module.IsTorsionBySet R (R ⧸ leftAnnihilator (F : Set R))
      (leftAnnihilator (F : Set R)) := fun x a => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ a.property
  convert (Module.IsTorsionBySet.isSemisimpleModule_iff hM).mpr this
  ext a x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

/-- **T_100583, commutative core.** A commutative ring with ACC on annihilators and essential socle
is semiprimary. -/
theorem isSemiprimaryRing (hacc : P_89.left R) (hess : IsEssential (Ring.socle R)) :
    IsSemiprimaryRing R := by
  obtain ⟨F, hFS, hann⟩ := exists_finset_ann hacc (Ring.socle R : Set R)
  set I := leftAnnihilator (F : Set R) with hIdef
  -- `I = ann(soc R)` consists of elements whose annihilator contains the essential socle.
  have hInil : IsNilpotent I :=
    isNilpotent_of_wellFoundedGT_leftAnnihilator (wellFoundedGT_leftAnnihilatorPoset hacc)
      (fun a ha r => I.mul_mem_right r ha)
      (fun a ha => hess.mono fun s hs => by
        rw [mem_leftAnnihilator_singleton, mul_comm]; exact hann a ha s hs)
  have hIJ : I ≤ Ring.jacobson R := by
    obtain ⟨n, hn⟩ := hInil
    intro x hx
    refine nilradical_le_jacobson R (mem_nilradical.mpr ⟨n, ?_⟩)
    have : x ^ n ∈ I ^ n := Ideal.pow_mem_pow hx n
    rwa [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at this
  have hJI : Ring.jacobson R ≤ I := fun j hj s hs =>
    jacobson_mul_socle_eq_zero hj (hFS hs)
  have : IsSemisimpleRing (R ⧸ I) := isSemisimpleRing_quotient F hFS
  refine ⟨RingHom.isSemisimpleRing_of_surjective (Ideal.Quotient.factor hIJ)
    (Ideal.Quotient.factor_surjective hIJ), ?_⟩
  obtain ⟨n, hn⟩ := hInil
  refine ⟨n, le_bot_iff.mp ?_⟩
  have := Ideal.pow_right_mono hJI n
  rwa [hn, Ideal.zero_eq_bot] at this

end T100583

variable {R : Type u} [Ring R]

/-- **T_100583** (matching `T_100583/LOG.yaml`, side codes `0:1 ∧ 2:89 ∧ 2:101 ⟹ 0:20`):
*commutative ∧ ACC on annihilators ∧ essential socle ⟹ semiprimary.* -/
@[dart_ring_theorem]
theorem T_100583 : P_1 R ∧ P_89.left R ∧ P_101.left R → P_20 R := by
  rintro ⟨h1, h89, h101⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact T100583.isSemiprimaryRing h89 h101

/-- The mirror of `T_100583` (DaRT side code `3` on `P_89` and `P_101`); for a commutative ring the
two sides coincide. -/
theorem T_100583_right : P_1 R ∧ P_89.right R ∧ P_101.right R → P_20 R := by
  rintro ⟨h1, h89, h101⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact T_100583 ⟨h1, P_89.well_defined (RingEquiv.toOpposite R).symm h89,
    P_101.well_defined (RingEquiv.toOpposite R).symm h101⟩

end DartLean
