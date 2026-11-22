module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Rings.R_221.Dimension
public import DartLean.Slop.CommutativeAlgebra.IntJacobson
public import DartLean.Slop.CommutativeAlgebra.PrimeQuotientCover
public import DartLean.Slop.Rings.R_221.Primes
public import DartLean.Slop.Excellence.ExcellenceRulesBasic
public import DartLean.Slop.RingProperties.P_27.Meta
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_1.Properties
public import DartLean.Slop.RingRelations.RR_226
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.Rings.R_221.Idempotents
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.Rings.R_221.Coord
public import DartLean.RingProperties.P_67.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Modules.ProjectiveIdealRegular
public import DartLean.Slop.Products.PiIndicatorBaer

@[expose] public section

/-! # `R_221`: ring-property facts

Proofs of `P_m` facts about `R_221` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000001` (commutative) as **true** for `RING_000221`: it is a subring of
the commutative ring `ℕ → ℤ`. -/
@[dart_ring_property]
theorem P_1_R_221 : P_1 R_221 := by
  dsimp [P_1]
  infer_instance

end

section

/-- DART records `PROP_000006` (semiprimitive) as **true** for `RING_000221`.  If `x ∈ J`, then
`1 + 3x` is a unit, so each coordinate `1 + 3xₙ ∈ {±1}`, forcing `xₙ = 0`. -/
@[dart_ring_property]
theorem P_6_R_221 : P_6 R_221 := by
  change Ring.jacobson R_221 = ⊥
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  refine R_221.eq_zero_of_ev fun n => ?_
  have h := R_221.isUnit_ev ((TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx) 3) n
  simp only [map_add, map_one, map_mul, map_ofNat, Int.isUnit_iff] at h
  omega

end

section

/-- `RING_000221` does **not** have stable range 1 (`PROP_000027`): `ℤ` is an image of `R_221`,
stable range 1 passes to quotients (`MP_4_P_27`), and `ℤ` lacks it (`not_P_27_R_1`). -/
@[dart_ring_property]
theorem not_P_27_R_221 : ¬ P_27 R_221 := fun h ↦
  not_P_27_R_1 (RR_226.left_of_MP_4 MP_4_P_27 h)

end

section

/-- DART records `PROP_000039` (orthogonally finite) as **false** for `RING_000221`: the
indicators `R_221.e k` of `{i | v₂(i + 1) = k}` (period `2 ^ (k + 1)`) are infinitely many nonzero
pairwise orthogonal idempotents. -/
@[dart_ring_property]
theorem not_P_39_R_221 : ¬ P_39 R_221 :=
  fun h ↦ h ⟨R_221.e, R_221.e_orthogonal, R_221.e_ne_zero⟩

end

section

/-- `RING_000221` lacks `I_0` (`PROP_000048`): the ideal `2R` is not contained in `J(R)`
(`1 + 2` is not a unit) but contains no nonzero idempotent, since the coordinates of an
idempotent are `0` or `1` and those of an element of `2R` are even. -/
@[dart_ring_property]
theorem not_P_48_R_221 : ¬ P_48 R_221 := by
  intro h
  obtain ⟨e, he, hidem, hne⟩ := h (Ideal.span {2}) fun hle ↦
    R_221.two_notMem_jacobson (hle (Ideal.mem_span_singleton_self 2))
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp he
  apply hne
  refine R_221.eq_zero_of_ev fun n ↦ ?_
  have h1 := congrArg (R_221.ev n) hidem
  simp only [map_mul, map_ofNat] at h1
  have h2 : R_221.ev n c * (2 * R_221.ev n c - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rw [map_mul, h3, zero_mul]
  · omega

end

section

/-! ### `RING_000221` is Bézout (`PROP_000067`)

For periodic `x, y` the coordinatewise `gcd`, Bézout coefficients `gcdA`, `gcdB` and quotients
`x_k / g_k`, `y_k / g_k` are again periodic (`R_221.map₂`), so `(x, y) = (g)`. -/

namespace R_221

/-- The coordinatewise `gcd`. -/
def gcd (x y : R_221) : R_221 := map₂ (fun a b => (Int.gcd a b : ℤ)) x y

theorem span_pair_eq (x y : R_221) : Ideal.span {x, y} = Ideal.span {gcd x y} := by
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

end R_221

/-- **`RING_000221` is (left) Bézout** (`PROP_000067`). -/
@[dart_ring_property]
theorem P_67_left_R_221 : P_67.left R_221 := by
  change IsBezout R_221
  rw [IsBezout.iff_span_pair_isPrincipal]
  exact fun x y => ⟨⟨R_221.gcd x y, R_221.span_pair_eq x y⟩⟩

/-- `PROP_000067` for `RING_000221` on the right: `R_221` is commutative. -/
@[dart_ring_property]
theorem P_67_right_R_221 : P_67.right R_221 :=
  P_67.well_defined (RingEquiv.toOpposite R_221) P_67_left_R_221

end

section

/-! ### `RING_000221` (periodic integer sequences) is not hereditary

Let `e_N` be the indicator of `{i : 2^N ∣ i}` (period `2^N`) and `S_N := (2, 1 - e_N)`.  Since
`1 - e_N = (1 - e_N)(1 - e_{N+1})`, the `S_N` increase; their union `I` (the ideal of sequences
that are even on `{i : 2^N ∣ i}` for some `N`) contains the non-zero-divisor `2`.  The chain is
strict: `1 - e_{N+1} = 2a + b (1 - e_N)` evaluated at `i = 2^N` gives `1 = 2 a(2^N)`.  So `I` is
not finitely generated, hence not projective (`fg_of_projective_of_regular_mem`). -/

namespace R_221

/-- The indicator of the multiples of `2^N`, a `2^N`-periodic sequence. -/
def dyadicInd (N : ℕ) : R_221 :=
  ⟨fun i => if 2 ^ N ∣ i then 1 else 0, 2 ^ N, Nat.pos_of_neZero _, fun i => by
    simp only [Nat.dvd_add_self_right]⟩

@[simp] theorem ev_dyadicInd (N i : ℕ) : ev i (dyadicInd N) = if 2 ^ N ∣ i then 1 else 0 := rfl

theorem one_sub_dyadicInd_mul (N : ℕ) :
    (1 - dyadicInd N) * (1 - dyadicInd (N + 1)) = 1 - dyadicInd N := by
  refine ext_ev fun i => ?_
  simp only [map_mul, map_sub, map_one, ev_dyadicInd]
  by_cases h : 2 ^ N ∣ i
  · simp [h]
  · have h' : ¬ 2 ^ (N + 1) ∣ i := fun h' => h ((pow_dvd_pow 2 N.le_succ).trans h')
    simp [h, h']

/-- The chain `S_N = (2, 1 - e_N)`. -/
def dyadicChain (N : ℕ) : Ideal R_221 := Ideal.span {2, 1 - dyadicInd N}

theorem dyadicChain_mono : Monotone dyadicChain := by
  refine monotone_nat_of_le_succ fun N => Ideal.span_le.mpr ?_
  rintro x (rfl | rfl)
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [← one_sub_dyadicInd_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

theorem one_sub_dyadicInd_succ_notMem (N : ℕ) : 1 - dyadicInd (N + 1) ∉ dyadicChain N := by
  intro h
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h
  have := congrArg (ev (2 ^ N)) hab
  have h' : ¬ 2 ^ (N + 1) ∣ 2 ^ N := Nat.pow_dvd_pow_iff_le_right (by norm_num) |>.not.mpr
    (by omega)
  simp only [map_add, map_mul, map_sub, map_one, ev_dyadicInd, dvd_refl, ite_true, h',
    ite_false, map_ofNat] at this
  omega

end R_221

/-- `PROP_000070` (hereditary) fails for `RING_000221`: the ideal `⨆_N (2, 1 - e_N)` contains the
non-zero-divisor `2` but is not finitely generated, so it is not projective. -/
@[dart_ring_property]
theorem not_P_70_left_R_221 : ¬ P_70.left R_221 := by
  classical
  intro hher
  set S := R_221.dyadicChain
  have hmono : Monotone S := R_221.dyadicChain_mono
  set I : Ideal R_221 := ⨆ N, S N
  have hdir : Directed (· ≤ ·) S := hmono.directed_le
  have hle : ∀ N, S N ≤ I := fun N => le_iSup S N
  have h2 : (2 : R_221) ∈ I := hle 0 (Ideal.subset_span (Set.mem_insert _ _))
  have hreg : ∀ y : R_221, y * 2 = 0 → y = 0 := fun y hy => R_221.eq_zero_of_ev fun i => by
    have := congrArg (R_221.ev i) hy
    simp only [map_mul, map_ofNat, map_zero] at this
    omega
  obtain ⟨G, hG⟩ := fg_of_projective_of_regular_mem I (hher I) h2 hreg
  have hGI : ∀ g ∈ G, ∃ N, g ∈ S N := by
    intro g hg
    have : g ∈ I := hG ▸ Ideal.subset_span hg
    exact (Submodule.mem_iSup_of_directed S hdir).mp this
  choose Nf hNf using fun g : {x // x ∈ G} => hGI (g : R_221) g.property
  obtain ⟨M, hM⟩ := Finite.exists_le Nf
  have hIle : I ≤ S M := by
    rw [← hG, Ideal.span_le]
    intro g hg
    exact hmono (hM ⟨g, hg⟩) (hNf ⟨g, hg⟩)
  exact R_221.one_sub_dyadicInd_succ_notMem M
    (hIle (hle (M + 1) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))

/-- `RING_000221` is not right hereditary: transported from the left cell (commutative). -/
@[dart_ring_property]
theorem not_P_70_right_R_221 : ¬ P_70.right R_221 := fun h =>
  not_P_70_left_R_221
    ((RingProperty.left_iff_right_of_isMulCommutative (R := R_221) ⟨⟨mul_comm⟩⟩).mpr h)

end

section

/-! ### `RING_000221` is Rickart (`PROP_000072`)

The left annihilator of `x` is generated by the indicator idempotent of the zero set
`{i | xᵢ = 0}`; that set is `n`-periodic when `x` is, so its indicator lies in `R_221`
(`PiIndicator.P_72_left_of_indicator_zeroSet`). -/

/-- **`RING_000221` is left Rickart** (`PROP_000072`). -/
@[dart_ring_property]
theorem P_72_left_R_221 : P_72.left R_221 := by
  refine PiIndicator.P_72_left_of_indicator_zeroSet (D := fun _ : ℕ => ℤ)
    R_221.subring.subtype Subtype.val_injective fun x => ?_
  obtain ⟨n, hn, hx⟩ := x.property
  refine ⟨⟨PiIndicator.ind (D := fun _ : ℕ => ℤ) {i | x.val i = 0}, n, hn, fun i => ?_⟩, rfl⟩
  classical
  simp [PiIndicator.ind, hx i]

/-- `PROP_000072` for `RING_000221` on the right: `R_221` is commutative. -/
@[dart_ring_property]
theorem P_72_right_R_221 : P_72.right R_221 :=
  P_72.well_defined (RingEquiv.toOpposite R_221) P_72_left_R_221

end

section

/-- `RING_000221` (periodic integer sequences) **has** `PROP_000125` (Jacobson): it is integral
over the Jacobson ring `ℤ`. -/
@[dart_ring_property]
theorem P_125_R_221 : P_125 R_221 := by
  exact ⟨⟨⟨mul_comm⟩⟩, isJacobsonRing_of_isIntegral (R := ℤ)⟩

end

section

/-- **`RING_000221` (periodic integer sequences) is universally Japanese** (`PROP_000139`): for
every prime `P`, `R_221 ⧸ P` is a homomorphic image of `ℤ` (`R_221.finiteType_quotient`), hence
a finitely generated ring, hence universally Japanese. -/
@[dart_ring_property]
theorem P_139_R_221 : P_139 R_221 :=
  P_139_of_forall_isPrime_exists_quotient fun P _ =>
    ⟨P, le_rfl, P_139_of_finiteType_int _ (R_221.finiteType_quotient P)⟩

end

section

/-- **`RING_000221` (periodic integer sequences) is J-1** (`PROP_000141`): every localization at
a prime is `ℤ_(p)` or `ℚ` (`R_221.isRegularLocalRing_localization`), so the regular locus is all
of `Spec R_221`. -/
@[dart_ring_property]
theorem P_141_R_221 : P_141 R_221 :=
  ⟨⟨⟨mul_comm⟩⟩, ExcellenceRulesBasic.isOpen_regularLocus_of_forall R_221
    fun P _ => R_221.isRegularLocalRing_localization P⟩

end

end DartLean
