module

public import DartLean.Slop.RingProperties.P_97.MetaRefutations
public import DartLean.Slop.RingTheorems.T_388
public import DartLean.Slop.Radicals.TNilpotent
public import DartLean.Slop.Rings.R_100198.PerfectAdicWitness
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # Metaproperty refutations for `P_148`

Hand-written `not_MP_<k>_P_148` refutations (moved out of `Meta.lean`). -/

namespace DartLean

section

universe u

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000148`).

**`R⟦X⟧` is never a max ring, for any nontrivial `R`.**  Witness: the field `QWitness`, which *is*
a max ring (`P_148_qWitness`, via the left-perfect ⟹ left-max-ring implication in
`DartLean/Slop/Radicals/TNilpotent.lean`).

The mechanism is the general one recorded below as
`not_exists_isCoatom_of_smul_surjective`: if `x ∈ J(S)` acts *surjectively* on a nonzero
`S`-module `M`, then `M` has no maximal submodule.  (For a coatom `N` and any `m`, if `x • m ∉ N`
then `N ⊔ S∙(x • m) = ⊤ ∋ m`, so `(1 - s x) • m ∈ N` for some `s`; but `1 - s x` is a unit because
`x ∈ J(S)`, so `m ∈ N` and hence `x • m ∈ N` — contradiction.  So `x • M ⊆ N`, and surjectivity
gives `N = ⊤`.)  This is the module-theoretic content of Bass's lemma "`J` left T-nilpotent iff
`J • M ≠ M` for every nonzero `M`" (Lam, *A First Course in Noncommutative Rings*, 2nd ed., Thm
(23.16)), specialised to a single element; equivalently it is the "only if" half of Hamsher's
characterisation of max rings (R. Hamsher, *Commutative rings over which every module has a maximal
submodule*, Proc. AMS **18** (1967) 1133–1137), already present in this repo as `T_388`
(`P_148.left R → P_97.left R`: a max ring has T-nilpotent radical).

For `S = R⟦X⟧` take `x = X`, which lies in `J(S)` for **every** ring `R`
(`X_mem_jacobson_powerSeries`).  For the module we take `M = Frac(k⟦X⟧) = k((X))` with `k` a
field: `X` is a nonzero element of a domain, hence invertible in the fraction field, so `X` acts
surjectively (indeed bijectively) on `M`.

Note that `¬ MP_14 P_148` also follows abstractly from `T_388` plus `¬ MP_14 P_97`
(T-nilpotent radical, `P_97/MetaRefutations.lean`) — the direct argument is recorded because
`not_exists_isCoatom_of_smul_surjective` is reusable for any "every module has a maximal
submodule"-flavoured cell.

Contrast `MP_4_P_148` (quotients, **true**) and DART's recorded `MP_12 P_148 = false`. -/

theorem not_exists_isCoatom_of_smul_surjective {S : Type*} [Ring S] {x : S}
    (hx : x ∈ Ring.jacobson S) (M : Type*) [AddCommGroup M] [Module S M] [Nontrivial M]
    (hsurj : ∀ m : M, ∃ m' : M, x • m' = m) : ¬ ∃ N : Submodule S M, IsCoatom N := by
  rintro ⟨N, hN⟩
  have key : ∀ m : M, x • m ∈ N := by
    intro m
    by_contra hmem
    have hmemspan : x • m ∈ N ⊔ Submodule.span S {x • m} :=
      le_sup_right (a := N) (Submodule.mem_span_singleton_self _)
    have hlt : N < N ⊔ Submodule.span S {x • m} :=
      lt_of_le_of_ne le_sup_left (fun he => hmem (he ▸ hmemspan))
    have htop : N ⊔ Submodule.span S {x • m} = ⊤ := hN.2 _ hlt
    have hm : m ∈ N ⊔ Submodule.span S {x • m} := htop ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hm
    obtain ⟨n, hn, z, hz, hnz⟩ := hm
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hu : IsUnit (1 - s * x) := by
      have h := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx) (-s)
      simpa [sub_eq_add_neg] using h
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have hn' : n = m - s • (x • m) := eq_sub_of_add_eq hnz
    have heq : (1 - s * x) • m = n := by
      rw [hn', sub_smul, one_smul, mul_smul]
    have hmN : m ∈ N := by
      have hrw : m = v • ((1 - s * x) • m) := by rw [smul_smul, hv, one_smul]
      rw [hrw, heq]
      exact N.smul_mem _ hn
    exact hmem (N.smul_mem x hmN)
  refine hN.1 (top_le_iff.mp ?_)
  intro m _
  obtain ⟨m', hm'⟩ := hsurj m
  exact hm' ▸ key m'

/-- A field is a max ring: it is (left) perfect — `J = ⊥` is T-nilpotent and `R ⧸ J ≅ R` is
Artinian — and a left perfect ring is a left max ring
(`exists_isCoatom_of_isArtinianQuotient_of_isLeftTNilpotent`, `DartLean/Slop/Radicals/TNilpotent.lean`). -/
theorem P_148_qWitness : P_148.left QWitness.{u} := by
  dsimp [P_148, RingProperty.left]
  intro M _ _ hnt
  have _ : Nontrivial M := hnt
  refine exists_isCoatom_of_isArtinianQuotient_of_isLeftTNilpotent
    QWitness.quotient_jacobson_isArtinianRing (isLeftTNilpotent_of_forall_ofFn fun f hf => ⟨0, ?_⟩) M
  have h0 : f 0 = 0 := by
    have h := hf 0
    rw [QWitness.jacobson_eq_bot, Ideal.mem_bot] at h
    exact h
  simp [h0]

end

/-- **`MP_6` (arbitrary products) is FALSE for `P_148` (max ring).**  DART-unrecorded.  Each
`ℤ/2^{i+1}` is finite, so its radical quotient is Artinian and its (nilpotent) radical is
T-nilpotent, hence it is a max ring (`exists_isCoatom_of_isArtinianQuotient_of_isLeftTNilpotent`).
But `∏ᵢ ℤ/2^{i+1}` does not have T-nilpotent radical (`not_P_97_nilProd`: the constant sequence
`(2)ᵢ` has no vanishing initial product), so it is not a max ring (`T_388_mirror`, Hamsher).
(`∏_ℕ 𝔽₂` is not a witness: a commutative von Neumann regular ring *is* a max ring,
`M_𝔪 = M ⧸ 𝔪M`.) -/
@[dart_metaproperty]
theorem not_MP_6_P_148.{v} : ¬ MP_6.{v} P_148 := fun h =>
  not_P_97_nilProd.{v} (T_388_mirror (h PiNilIndex.NilFactor.{v} fun i => by
    dsimp [P_148, RingProperty.left]
    intro M _ _ hnt
    have : IsArtinianRing (PiNilIndex.NilFactor.{v} i ⧸ Ring.jacobson (PiNilIndex.NilFactor.{v} i)) :=
      isArtinian_of_finite
    exact exists_isCoatom_of_isArtinianQuotient_of_isLeftTNilpotent this
      (isLeftTNilpotent_iff_old.mpr (P_97_nilFactor i)) M))

/-- **`MP_13` (`I`-adic completion) is FALSE for `P_148` (max ring).**  DART-unrecorded.  The
perfect ring `R = ℚ[x₀, x₁, …] ⧸ (xᵢxⱼ (i ≠ j), xᵢ^{i(i+1)+1})` of
`DartLean/Slop/Rings/R_100198/PerfectAdicWitness.lean` is a max ring (a left perfect ring is a left max ring,
`exists_isCoatom_of_isArtinianQuotient_of_isLeftTNilpotent`), but in its `𝔪`-adic completion the
radical element `z = ∑ xᵢ^{i+1}` is not nilpotent, so the radical is not T-nilpotent and the
completion is not a max ring (`T_388_mirror`, Hamsher). -/
@[dart_metaproperty]
theorem not_MP_13_P_148.{v} : ¬ MP_13.{v} P_148 := by
  intro h
  have hR : P_148.left R_100198.R.{v} := by
    dsimp [P_148, RingProperty.left]
    intro M _ _ hnt
    exact exists_isCoatom_of_isArtinianQuotient_of_isLeftTNilpotent
      R_100198.P_82_left_R.1 (isLeftTNilpotent_iff_old.mpr R_100198.P_82_left_R.2) M
  obtain ⟨n, hn⟩ := T_388_mirror (P_148.well_defined
    (NCAdicCompletion.equivAdicCompletion R_100198.m) (h R_100198.m R_100198.m_ne_top hR))
    (fun _ => R_100198.z) fun _ => R_100198.z_mem_jacobson
  rw [List.prod_ofFn, Fin.prod_const] at hn
  exact R_100198.z_pow_ne_zero (n + 1) hn

end DartLean
