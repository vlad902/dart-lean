module

public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.CommutativeAlgebra.PrimeQuotientCover
public import DartLean.Slop.Rings.R_168.Lim
public import DartLean.Slop.CommutativeAlgebra.IntJacobson
public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.Excellence.NotJ2Constructions
public import DartLean.Slop.RingProperties.P_27.Meta
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_213
public import DartLean.Slop.Rings.R_1.Properties
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.Modules.PrincipalProjective
public import DartLean.Slop.Socle.SocleZeroCells

@[expose] public section

/-! # `R_168`: ring-property facts

Proofs of `P_m` facts about `R_168` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000001` (commutative) as **true** for `RING_000168`: it is a subring of
the commutative ring `∏_{i∈ℕ} ℤ`. -/
@[dart_ring_property]
theorem P_1_R_168 : P_1 R_168 := by
  dsimp [P_1]
  infer_instance

end

section

/-- `RING_000168` does **not** have stable range 1 (`PROP_000027`).

`ℤ` is an image of `R_168` (`RR_213`), stable range 1 passes to quotients (`MP_4_P_27`), and `ℤ`
lacks it (`not_P_27_R_1`). -/
@[dart_ring_property]
theorem not_P_27_R_168 : ¬ P_27 R_168 := fun h =>
  not_P_27_R_1 (RR_213.left_of_MP_4 MP_4_P_27 h)

end

section

/-- DART records `PROP_000039` (orthogonally finite) as **false** for `RING_000168`, with the
explicit witnesses *"`(1,0,0,…), (0,1,0,0,…), (0,0,1,0,0,…), …`"*: the coordinate unit vectors
are infinitely many nonzero pairwise orthogonal idempotents. -/
@[dart_ring_property]
theorem not_P_39_R_168 : ¬ P_39 R_168 := by
  intro h
  exact h ⟨R_168_e, ⟨R_168_e_idem, fun _ _ hij => R_168_e_orthogonal hij⟩, R_168_e_ne_zero⟩

end

section

/-- `RING_000168` lacks `I_0` (`PROP_000048`): the ideal `2R` is not contained in `J(R)`
(`1 + 2` is not a unit) but contains no nonzero idempotent, since the coordinates of an
idempotent are `0` or `1` and those of an element of `2R` are even. -/
@[dart_ring_property]
theorem not_P_48_R_168 : ¬ P_48 R_168 := by
  intro h
  obtain ⟨e, he, hidem, hne⟩ := h (Ideal.span {2}) fun hle =>
    R_168.two_notMem_jacobson (hle (Ideal.mem_span_singleton_self 2))
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp he
  apply hne
  refine R_168.eq_zero_of_ev fun n => ?_
  have h1 := congrArg (R_168.ev n) hidem
  simp only [map_mul, map_ofNat] at h1
  have h2 : R_168.ev n c * (2 * R_168.ev n c - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rw [map_mul, h3, zero_mul]
  · omega

end

section

/-! ### `RING_000168` is Bézout (`PROP_000067`)

For `x, y ∈ R_168` the coordinatewise `gcd` `g = (gcd(x_k, y_k))_k` and the coordinatewise Bézout
coefficients `gcdA`, `gcdB` and quotients `x_k / g_k`, `y_k / g_k` are again eventually constant
(`R_168.map₂`), so `(x, y) = (g)`. -/

namespace R_168

/-- The coordinatewise `gcd`. -/
def gcd (x y : R_168) : R_168 := map₂ (fun a b => (Int.gcd a b : ℤ)) x y

theorem span_pair_eq (x y : R_168) : Ideal.span {x, y} = Ideal.span {gcd x y} := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.mem_span_singleton'.mpr ⟨map₂ (fun a b => a / (Int.gcd a b : ℤ)) x y,
        ext_ev fun n => ?_⟩, Ideal.mem_span_singleton'.mpr
        ⟨map₂ (fun a b => b / (Int.gcd a b : ℤ)) x y, ext_ev fun n => ?_⟩⟩
    · rw [map_mul, gcd, ev_map₂, ev_map₂]
      exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
    · rw [map_mul, gcd, ev_map₂, ev_map₂]
      exact Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_pair]
    refine ⟨map₂ Int.gcdA x y, map₂ Int.gcdB x y, ext_ev fun n => ?_⟩
    simp only [map_add, map_mul, ev_map₂, gcd]
    rw [Int.gcd_eq_gcd_ab]
    ring

end R_168

/-- **`RING_000168` is (left) Bézout** (`PROP_000067`). -/
@[dart_ring_property]
theorem P_67_left_R_168 : P_67.left R_168 := by
  change IsBezout R_168
  rw [IsBezout.iff_span_pair_isPrincipal]
  exact fun x y => ⟨⟨R_168.gcd x y, R_168.span_pair_eq x y⟩⟩

end

section

/-! ### `RING_000168` is not hereditary (`PROP_000070`)

`I = {f : lim f even}` is not projective.  Any `R`-linear `φ : I → R` sends `2` into `2R`:
`e_k φ(2) = φ(e_k · 2) = φ(2 · e_k) = 2 φ(e_k)`, so every coordinate of `φ(2)` is even, and the
coordinatewise half of `φ(2)` is again eventually constant.  A splitting `s` of
`R^{(I)} → I` (dual basis) then writes `2 = Σ_j s(2)_j j = 2 Σ_j d_j j` with `d_j ∈ R`, and `2`
is a nonzerodivisor, so `1 = Σ_j d_j j ∈ I` — but `lim 1 = 1` is odd. -/

namespace R_168

/-- `I = {f : lim f even}`. -/
noncomputable def evenLim : Ideal R_168 := RingHom.ker ((Int.castRingHom (ZMod 2)).comp lim)

theorem mem_evenLim {f : R_168} : f ∈ evenLim ↔ ((lim f : ℤ) : ZMod 2) = 0 := Iff.rfl

theorem two_mem_evenLim : (2 : R_168) ∈ evenLim := by
  rw [mem_evenLim, map_ofNat]
  decide

theorem e_mem_evenLim (k : ℕ) : R_168_e k ∈ evenLim := by
  rw [mem_evenLim, lim_e, Int.cast_zero]

theorem one_notMem_evenLim : (1 : R_168) ∉ evenLim := by
  rw [mem_evenLim, map_one, Int.cast_one]
  decide

/-- **Every `R`-linear `φ : I → R` sends `2` into `2R`.** -/
theorem exists_two_mul (φ : evenLim →ₗ[R_168] R_168) :
    ∃ d : R_168, φ ⟨2, two_mem_evenLim⟩ = 2 * d := by
  have hev : ∀ k, ev k (φ ⟨2, two_mem_evenLim⟩) = 2 * ev k (φ ⟨R_168_e k, e_mem_evenLim k⟩) := by
    intro k
    have h1 : R_168_e k • (⟨2, two_mem_evenLim⟩ : evenLim)
        = (2 : R_168) • (⟨R_168_e k, e_mem_evenLim k⟩ : evenLim) :=
      Subtype.ext (by simp [mul_comm])
    have h2 := congrArg φ h1
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
    have h3 := congrArg (ev k) h2
    simp only [map_mul, ev_e, ite_true, one_mul, map_ofNat] at h3
    exact h3
  refine ⟨map₁ (fun a => a / 2) (φ ⟨2, two_mem_evenLim⟩), ext_ev fun n => ?_⟩
  rw [map_mul, map_ofNat, ev_map₁, Int.mul_ediv_cancel' ⟨_, hev n⟩]

end R_168

/-- **`RING_000168` is not (left) hereditary** (`PROP_000070`). -/
@[dart_ring_property]
theorem not_P_70_left_R_168 : ¬ P_70.left R_168 := by
  intro h
  obtain ⟨s, hs⟩ := (h R_168.evenLim).out
  set two : R_168.evenLim := ⟨2, R_168.two_mem_evenLim⟩
  choose d hd using fun j : R_168.evenLim => R_168.exists_two_mul ((Finsupp.lapply j).comp s)
  have h1 := congrArg Subtype.val (hs two)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at h1
  simp only [Submodule.coe_smul, id, smul_eq_mul] at h1
  set t : R_168 := ∑ j ∈ (s two).support, d j * (j : R_168)
  have ht : t ∈ R_168.evenLim :=
    Submodule.sum_mem _ fun j _ => R_168.evenLim.mul_mem_left _ j.property
  have h2 : (1 - t) * 2 = 0 := by
    have hsj : ∀ j, s two j = 2 * d j := fun j => hd j
    have : ∑ j ∈ (s two).support, s two j * (j : R_168) = 2 * t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hsj, mul_assoc]
    rw [this] at h1
    change (1 - t) * 2 = 0
    linear_combination -h1
  have h3 : 1 - t = 0 := R_168.eq_zero_of_mul_two_eq_zero h2
  exact R_168.one_notMem_evenLim (by rw [sub_eq_zero] at h3; rw [h3]; exact ht)

end

section

/-! ### `RING_000168` is semihereditary (`PROP_000071`)

Every finitely generated ideal is principal, `xR` (`P_67_left_R_168`), and the annihilator of `x`
is generated by the idempotent `e = (1_{x_k = 0})_k` (again eventually constant), so `xR` is
projective (`projective_span_singleton_of_ker_eq_span`). -/

namespace R_168

/-- The indicator of the zero set of `x`. -/
def zeroInd (x : R_168) : R_168 := map₁ (fun a => if a = 0 then 1 else 0) x

theorem zeroInd_idem (x : R_168) : IsIdempotentElem (zeroInd x) :=
  ext_ev fun n => by
    simp only [zeroInd, map_mul, ev_map₁]
    split_ifs <;> simp

theorem ker_mulRight_eq (x : R_168) :
    LinearMap.ker (LinearMap.mulRight R_168 x) = Ideal.span {zeroInd x} := by
  ext r
  rw [LinearMap.mem_ker, LinearMap.mulRight_apply, Ideal.mem_span_singleton']
  constructor
  · intro h
    refine ⟨r, ext_ev fun n => ?_⟩
    have hn := congrArg (ev n) h
    rw [map_mul, map_zero] at hn
    simp only [zeroInd, map_mul, ev_map₁]
    split_ifs with hx
    · rw [mul_one]
    · rw [mul_zero, (mul_eq_zero.mp hn).resolve_right hx]
  · rintro ⟨a, rfl⟩
    refine ext_ev fun n => ?_
    simp only [zeroInd, map_mul, ev_map₁, map_zero]
    split_ifs with hx
    · rw [hx, mul_zero]
    · rw [mul_zero, zero_mul]

end R_168

/-- **`RING_000168` is (left) semihereditary** (`PROP_000071`). -/
@[dart_ring_property]
theorem P_71_left_R_168 : P_71.left R_168 := by
  intro I hI
  have hB : IsBezout R_168 := P_67_left_R_168
  obtain ⟨x, rfl⟩ := (hB.isPrincipal_of_FG I hI).principal
  exact projective_span_singleton_of_ker_eq_span (R_168.zeroInd_idem x) (R_168.ker_mulRight_eq x)

end

section

/-- `RING_000168` has **zero socle** (`PROP_000100`, left): the coordinate evaluations separate
points into `ℤ`, so `socle_eq_bot_of_intHom_separating` applies. -/
@[dart_ring_property]
theorem not_P_100_left_R_168 : ¬ P_100.left R_168 := by
  intro h
  refine h (socle_eq_bot_of_intHom_separating fun b hb => ?_)
  by_contra hc
  push Not at hc
  exact hb (R_168.eq_zero_of_ev fun n => hc (R_168.ev n).toAddMonoidHom)

end

section

/-! ### `RING_000168` is a Jacobson ring (`PROP_000125`)

Every prime `P` contains the kernel of a surjection `R_168 → ℤ` (a coordinate evaluation, or the
limit map; `R_168.exists_hom_of_isPrime`), and `ℤ` is Jacobson, so
`isJacobsonRing_of_forall_isPrime_exists_quotient` applies. -/

/-- **`RING_000168` is a Jacobson ring** (`PROP_000125`). -/
@[dart_ring_property]
theorem P_125_R_168 : P_125 R_168 := by
  refine ⟨⟨⟨mul_comm⟩⟩, isJacobsonRing_of_forall_isPrime_exists_quotient fun P hP => ?_⟩
  obtain ⟨φ, hφ, hk⟩ := R_168.exists_hom_of_isPrime P
  exact ⟨RingHom.ker φ, R_168.ker_le_of_forall hk, isJacobsonRing_quotient_ker φ hφ⟩

end

section

/-! ### `RING_000168` is universally Japanese (`PROP_000139`)

Every prime `P` contains the kernel of a surjection `R_168 → ℤ` (`R_168.exists_hom_of_isPrime`),
and `ℤ` is universally Japanese, so `P_139_of_forall_isPrime_exists_quotient` applies. -/

/-- **`RING_000168` is universally Japanese** (`PROP_000139`). -/
@[dart_ring_property]
theorem P_139_R_168 : P_139 R_168 := by
  refine P_139_of_forall_isPrime_exists_quotient fun P hP => ?_
  obtain ⟨φ, hφ, hk⟩ := R_168.exists_hom_of_isPrime P
  exact ⟨RingHom.ker φ, R_168.ker_le_of_forall hk,
    P_139_quotient_ker φ hφ (P_139_of_finiteType_int ℤ inferInstance)⟩

end

section

/-! ### `RING_000168` is J-1 (`PROP_000141`)

Every localization of `R_168` at a prime is regular, so the regular locus is all of `Spec R_168`.
For a prime `P`, `R_168.exists_hom_of_isPrime` gives a surjection `φ : R_168 → ℤ` whose kernel
dies in `(R_168)_P`, so `(R_168)_P ≅ ℤ_{φ(P)}` is regular
(`NotJ2.isRegularLocalRing_comap_of_surjective`). -/

/-- Every localization of `R_168` at a prime is a regular local ring. -/
theorem R_168.isRegularLocalRing_atPrime (P : Ideal R_168) [hP : P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  obtain ⟨φ, hφ, hk⟩ := R_168.exists_hom_of_isPrime P
  have hker := R_168.ker_le_of_forall hk
  have : (P.map φ).IsPrime := Ideal.map_isPrime_of_surjective hφ hker
  refine NotJ2.isRegularLocalRing_comap_of_surjective φ hφ (P.map φ) P ?_ ?_
  · rw [Ideal.comap_map_of_surjective _ hφ, sup_eq_left]
    exact hker
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := hk x hx
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff P.primeCompl]
    exact ⟨⟨s, hs⟩, by rw [mul_comm]; exact hxs⟩

/-- **`RING_000168` is J-1** (`PROP_000141`): its regular locus is everything. -/
@[dart_ring_property]
theorem P_141_R_168 : P_141 R_168 := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  have : regularLocus R_168 = Set.univ :=
    Set.eq_univ_of_forall fun p => R_168.isRegularLocalRing_atPrime p.asIdeal
  change IsOpen (regularLocus R_168)
  rw [this]
  exact isOpen_univ

end

end DartLean
