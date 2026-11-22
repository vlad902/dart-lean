module

public import DartLean.Slop.Distributive.AzumayaExchange
public import DartLean.Slop.ChainConditions.PFSemilocal
public import DartLean.Slop.RingProperties.P_28.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.QuasiFrobenius.KaschACCPHelpers
public import DartLean.Slop.Injectivity.MininjectiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100809` — primary ∧ left serial ⟹ subdirectly irreducible

**Proof** (elementary; no Morita reduction to `R ≅ Mₙ(B)` is needed).  Let `R` be primary
(`J` nilpotent, `R ⧸ J` simple Artinian) and `R = ⊕ R cₗ` with orthogonal idempotents `cₗ` and
uniserial `R cₗ`.  Fix `v₀ ≠ 0` in a minimal left ideal (one exists: `R` is semiprimary).  We show
that `v₀` lies in every nonzero two-sided ideal `T`, so `R v₀ R` is the monolith.
1. `T` contains a minimal left ideal `R k` (semiprimary rings have essential left socle).
2. *Fullness* (`exists_mul_mul_ne_zero`): for every idempotent `e ≠ 0`, `k R e ≠ 0`.  Otherwise
   `A = {a | k R a = 0}` is a two-sided ideal containing `e ∉ J`; as `R ⧸ J` is simple,
   `1 = a + j` with `a ∈ A`, `j ∈ J`, so `k = k j = k j² = ⋯ = 0` (`J` nilpotent).
3. For each `l`, `v₀ cₗ` is `0` or generates a minimal left ideal inside `R cₗ`; so does
   `k r cₗ ≠ 0` (step 2), which lies in `T`.  The left ideals in `R cₗ` form a chain, so the two
   minimal left ideals coincide and `v₀ cₗ ∈ T`.  Hence `v₀ = ∑ v₀ cₗ ∈ T`.

The argument only uses that each summand `R cₗ` has at most one minimal left ideal
(`p178_of_sum`).  The same core also gives *primary ∧ left CS ⟹ subdirectly irreducible*
(`p178_of_p28_of_p110`: split `1` into primitive idempotents, whose left ideals are uniform in a
left CS ring); left serial and left CS are independent for primary rings, so neither rule implies
the other.  The rule is uncited.
-/

namespace PrimarySerialSI

variable {R : Type u} [Ring R]

/-- **Fullness.**  In a primary ring, `k R e ≠ 0` for `k ≠ 0` and every idempotent `e ≠ 0`. -/
theorem exists_mul_mul_ne_zero [IsSemiprimaryRing R] (hs : IsSimpleRing (R ⧸ Ring.jacobson R))
    {k : R} (hk : k ≠ 0) {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    ∃ r, k * r * e ≠ 0 := by
  by_contra hall
  push Not at hall
  let A : Ideal R :=
    { carrier := {a | ∀ r, k * r * a = 0}
      add_mem' := fun ha hb r => by rw [mul_add, ha r, hb r, add_zero]
      zero_mem' := fun r => by rw [mul_zero]
      smul_mem' := fun c a ha r => by
        rw [smul_eq_mul, ← mul_assoc, mul_assoc k r c]; exact ha (r * c) }
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have htwo : (A.map π).IsTwoSided := by
    refine ⟨fun b ha => ?_⟩
    obtain ⟨a, haA, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp ha
    obtain ⟨b, rfl⟩ := hπ b
    rw [← map_mul]
    refine Ideal.mem_map_of_mem π fun r => ?_
    rw [← mul_assoc, haA r, zero_mul]
  rcases (isSimpleRing_iff_isTwoSided_imp.mp hs).2 _ htwo with h | h
  · have : π e ∈ A.map π := Ideal.mem_map_of_mem π (hall : e ∈ A)
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact he0 (eq_zero_of_isIdempotentElem_of_mem_jacobson he this)
  · have : (1 : R ⧸ Ring.jacobson R) ∈ A.map π := h ▸ Submodule.mem_top
    obtain ⟨a, ha, hae⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp this
    set j := 1 - a with hj
    have hjJ : j ∈ Ring.jacobson R := Ideal.Quotient.eq.mp (by rw [map_one, hae])
    have hkj : k * j = k := by
      have := ha 1
      rw [mul_one] at this
      rw [hj, mul_sub, mul_one, this, sub_zero]
    have hpow : ∀ n : ℕ, k * j ^ n = k := by
      intro n
      induction n with
      | zero => rw [pow_zero, mul_one]
      | succ n ih => rw [pow_succ, ← mul_assoc, ih, hkj]
    obtain ⟨N, hN⟩ := IsSemiprimaryRing.isNilpotent (R := R)
    have hjN : j ^ N = 0 := by
      have := Ideal.pow_mem_pow hjJ N
      rwa [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at this
    exact hk (by rw [← hpow N, hjN, mul_zero])

/-- **Core of T_100809.**  A primary ring `R = ⊕ R cₗ` in which each `R cₗ` contains at most one
minimal left ideal is subdirectly irreducible. -/
theorem p178_of_sum {ι : Type*} (h28 : P_28 R) (s : Finset ι) (c : ι → R)
    (hsum : ∑ l ∈ s, c l = 1) (hidem : ∀ l ∈ s, IsIdempotentElem (c l))
    (hat : ∀ l ∈ s, ∀ A B : Ideal R, IsAtom A → IsAtom B → A ≤ Ideal.span {c l} →
      B ≤ Ideal.span {c l} → A = B) : P_178 R := by
  have : IsSemiprimaryRing R := h28.1
  have hs : IsSimpleRing (R ⧸ Ring.jacobson R) := h28.2
  have : Nontrivial R := by
    by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    have : Subsingleton (R ⧸ Ring.jacobson R) := Ideal.Quotient.mk_surjective.subsingleton
    exact not_nontrivial (R ⧸ Ring.jacobson R) inferInstance
  -- a minimal left ideal `S₀` and `v₀ ≠ 0` in it
  obtain ⟨S₀, -, hS₀, hS₀0⟩ :=
    exists_isSimpleModule_le_of_isSemiprimaryRing (M := R) (L := (⊤ : Ideal R)) top_ne_bot
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS₀0
  have hvat : IsAtom (Ideal.span {v}) :=
    DartLean.MinInjHelpers.isAtom_span_of_mem (isSimpleModule_iff_isAtom.mp hS₀) hvS hv0
  refine ⟨TwoSidedIdeal.span {v}, fun h => hv0 ?_, fun T hT => ?_⟩
  · have : v ∈ TwoSidedIdeal.span {v} := TwoSidedIdeal.subset_span rfl
    rwa [h, TwoSidedIdeal.mem_bot] at this
  rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
  -- a minimal left ideal `R k ⊆ T`
  have hTne : T.asIdeal ≠ ⊥ := by
    intro h
    apply hT
    rw [eq_bot_iff]
    intro z hz
    have : z ∈ T.asIdeal := TwoSidedIdeal.mem_asIdeal.mpr hz
    rw [h, Submodule.mem_bot] at this
    exact (TwoSidedIdeal.mem_bot R).mpr this
  obtain ⟨V, hVT, hV, hV0⟩ := exists_isSimpleModule_le_of_isSemiprimaryRing hTne
  obtain ⟨k, hkV, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
  have hkat : IsAtom (Ideal.span {k}) :=
    DartLean.MinInjHelpers.isAtom_span_of_mem (isSimpleModule_iff_isAtom.mp hV) hkV hk0
  have hkT : k ∈ T := TwoSidedIdeal.mem_asIdeal.mp (hVT hkV)
  -- each component `v cₗ` lies in `T`
  have hcomp : ∀ l ∈ s, v * c l ∈ T := by
    intro l hl
    by_cases hvc : v * c l = 0
    · rw [hvc]; exact T.zero_mem
    have hc0 : c l ≠ 0 := fun h => hvc (by rw [h, mul_zero])
    obtain ⟨r, hr⟩ := exists_mul_mul_ne_zero hs hk0 (hidem l hl) hc0
    have h1 := DartLean.KaschACCP.isAtom_mul hvat hvc
    have h2 := DartLean.KaschACCP.isAtom_mul hkat (by rwa [mul_assoc] at hr : k * (r * c l) ≠ 0)
    have hcl : ∀ y : R, Ideal.span {y * c l} ≤ Ideal.span {c l} := fun y =>
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩))
    have h3 : Ideal.span {k * (r * c l)} ≤ Ideal.span {c l} := by
      rw [← mul_assoc]; exact hcl _
    have heq := hat l hl _ _ h1 h2 (hcl v) h3
    have hmem : v * c l ∈ Ideal.span {k * (r * c l)} := heq ▸ Ideal.mem_span_singleton_self _
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
    rw [← ht]
    exact T.mul_mem_left _ _ (T.mul_mem_right _ _ hkT)
  have hv : v = ∑ l ∈ s, v * c l := by rw [← Finset.mul_sum, hsum, mul_one]
  rw [hv]
  exact sum_mem hcomp

/-- **T_100809.**  A primary left serial ring is subdirectly irreducible. -/
theorem p178_of_p28_of_p77 (h28 : P_28 R) (h77 : P_77.left R) : P_178 R := by
  obtain ⟨ι, f, hind, hsup, hch⟩ := h77
  obtain ⟨s, c, hcmem, hsum, hidem, -⟩ :=
    AzumayaExchange.exists_finset_orthogonal_idempotents f hind hsup
  refine p178_of_sum h28 s c hsum hidem fun l hl A B hA hB hAl hBl => ?_
  have hle : Ideal.span {c l} ≤ f l :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hcmem l hl))
  rcases hch l A B (hAl.trans hle) (hBl.trans hle) with h | h
  · exact (hB.le_iff.mp h).resolve_left hA.1
  · exact ((hA.le_iff.mp h).resolve_left hB.1).symm

/-- **Variant: a primary left CS ring is subdirectly irreducible.**  `1` splits into primitive
idempotents `eᵢ` (`R` is orthogonally finite, being semilocal), each `R eᵢ` is uniform since `R`
is left CS (`CSOrthFinite.isUniformSubmodule_span`), so it has at most one minimal left ideal. -/
theorem p178_of_p28_of_p110 (h28 : P_28 R) (h110 : P_110.left R) : P_178 R := by
  have : IsSemiprimaryRing R := h28.1
  have hcs := isCSRing_of_P_110 h110
  have hart : IsArtinianRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mp
      (IsSemiprimaryRing.isSemiperfectRing (R := R)).1
  obtain ⟨l, hprim, -, -, hlsum⟩ :=
    exists_splitsIntoPrimitives_one (orthogonallyFinite_of_isArtinianRing_quotient hart)
  refine p178_of_sum h28 Finset.univ (fun i : Fin l.length => l[i.val]) ?_
    (fun i _ => (hprim _ (List.getElem_mem _)).isIdempotentElem)
    fun i _ A B hA hB hAl hBl => ?_
  · rw [Fin.sum_univ_getElem, hlsum]
  · have hu := CSOrthFinite.isUniformSubmodule_span hcs (hprim _ (List.getElem_mem i.isLt))
    have hne := hu.2 A B hAl hBl hA.1 hB.1
    have h1 : A ⊓ B = A := (hA.le_iff.mp inf_le_left).resolve_left hne
    have h2 : A ⊓ B = B := (hB.le_iff.mp inf_le_right).resolve_left hne
    rw [← h1, h2]

end PrimarySerialSI

variable {R : Type u} [Ring R]

/-- **T_100809** (matching `T_100809/LOG.yaml`, side codes `0:28 ∧ 2:77 ⟹ 0:178`): *a primary left
serial ring is subdirectly irreducible.* -/
@[dart_ring_theorem]
theorem T_100809 : P_28 R ∧ P_77.{u}.left R → P_178 R := fun ⟨h28, h77⟩ =>
  PrimarySerialSI.p178_of_p28_of_p77 h28 h77

/-- **T_100809, mirror** (side codes `0:28 ∧ 3:77 ⟹ 0:178`): `T_100809` at `Rᵐᵒᵖ`. -/
theorem T_100809_right : P_28 R ∧ P_77.{u}.right R → P_178 R := fun ⟨h28, h77⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_178).mpr
    (T_100809 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_28).mp h28, h77⟩)

end DartLean
