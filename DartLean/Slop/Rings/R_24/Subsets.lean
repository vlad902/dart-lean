module

public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.Rings.R_24.Coords
public import DartLean.Slop.Socle.Socle

@[expose] public section

/-! # Subsets of `RING_000024` -/

namespace DartLean

namespace R_24

/-! ## Minimal left ideals of `RING_000024`

`R_24` is a local `13`-dimensional `𝔽₂`-algebra with maximal ideal `W 1` (the span of the
nonempty generator words, `DartLean/Slop/Rings/R_24/Def.lean`).  An element `v ∈ W 2` killed on
the left by every generator is killed by all of `W 1` (`W_one_mul_eq_zero`), so
`R·v = 𝔽₂·v = {0, v}` is an atom (`span_singleton_isAtom`).  This applies to `xy` and `yz`
(`x·xy = 0`, `y·xy = yxy = 0`, `z·xy = zxy = 0`, and cyclically), which feeds the socle
computation below. -/

theorem one_add_one : (1 : R_24) + 1 = 0 := by
  have h : algebraMap (ZMod 2) R_24 (1 + 1) = 0 := by
    rw [show (1 + 1 : ZMod 2) = 0 from rfl, map_zero]
  rwa [map_add, map_one] at h

theorem add_self (a : R_24) : a + a = 0 := by
  calc a + a = (1 + 1) * a := by rw [add_mul, one_mul]
    _ = 0 := by rw [one_add_one, zero_mul]

theorem eq_of_add_eq_zero {a b : R_24} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simpa [add_assoc, add_self] using this

/-- `W 1 ≤ ⟨x,y,z⟩ + W 2`. -/
theorem W_one_le_sup : W 1 ≤ Submodule.span (ZMod 2) (Set.range gen) ⊔ W 2 :=
  repW_one_le (g := gen)

/-- If every generator kills `v` on the left and `v` is a product of at least two generators,
then the whole maximal ideal kills `v`. -/
theorem W_one_mul_eq_zero {v : R_24} (hg : ∀ j : Fin 3, gen j * v = 0) (hv : v ∈ W 2)
    {u : R_24} (hu : u ∈ W 1) : u * v = 0 := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp (W_one_le_sup hu)
  have h1 : p * v = 0 := by
    refine Submodule.span_induction (p := fun p _ => p * v = 0) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨j, rfl⟩; exact hg j
    · exact zero_mul v
    · intro a b _ _ ha hb; rw [add_mul, ha, hb, add_zero]
    · intro c a _ ha; rw [smul_mul_assoc, ha, smul_zero]
  have h2 : q * v = 0 := by
    have hm : q * v ∈ W 4 := W_mul 2 2 (Submodule.mul_mem_mul hq hv)
    rwa [W_four_eq_bot, Submodule.mem_bot] at hm
  rw [add_mul, h1, h2, add_zero]

/-- `r · v = aug(r) · v` whenever the maximal ideal kills `v`. -/
theorem mul_eq_aug_smul {v : R_24} (hv : ∀ u ∈ W 1, u * v = 0) (r : R_24) :
    r * v = (aug r) • v := by
  have h1 : r - algebraMap (ZMod 2) R_24 (aug r) ∈ W 1 :=
    mem_W_one_of_aug_eq_zero (by simp)
  have h2 := hv _ h1
  rw [sub_mul] at h2
  have h3 : algebraMap (ZMod 2) R_24 (aug r) * v = (aug r) • v := (Algebra.smul_def _ _).symm
  rw [← h3, ← sub_eq_zero]
  exact h2

theorem mem_span_singleton_iff {v : R_24} (hv : ∀ u ∈ W 1, u * v = 0) {w : R_24} :
    w ∈ Ideal.span ({v} : Set R_24) ↔ w = 0 ∨ w = v := by
  constructor
  · intro hw
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hw
    rw [smul_eq_mul, mul_eq_aug_smul hv] at hr
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (aug r) with h | h
    · exact Or.inl (by rw [← hr, h, zero_smul])
    · exact Or.inr (by rw [← hr, h, one_smul])
  · rintro (rfl | rfl)
    · exact Submodule.zero_mem _
    · exact Ideal.subset_span rfl

/-- Each such `v` spans an **atom** of the left-ideal lattice. -/
theorem span_singleton_isAtom {v : R_24} (hv : ∀ u ∈ W 1, u * v = 0) (hv0 : v ≠ 0) :
    IsAtom (Ideal.span ({v} : Set R_24)) := by
  constructor
  · intro hbot
    have hmem : v ∈ (⊥ : Ideal R_24) := hbot ▸ Ideal.subset_span rfl
    exact hv0 ((Submodule.mem_bot _).mp hmem)
  · intro q hq
    by_contra hne
    obtain ⟨a, haq, ha0⟩ := (Submodule.ne_bot_iff q).mp hne
    rcases (mem_span_singleton_iff hv).mp (hq.le haq) with rfl | rfl
    · exact ha0 rfl
    · exact absurd (le_antisymm hq.le ((Ideal.span_le).mpr (by simpa using haq))) hq.ne

theorem isSimpleModule_span_singleton {v : R_24} (hv : ∀ u ∈ W 1, u * v = 0) (hv0 : v ≠ 0) :
    IsSimpleModule R_24 (Ideal.span ({v} : Set R_24)) :=
  isSimpleModule_iff_isAtom.mpr (span_singleton_isAtom hv hv0)

theorem span_singleton_le_socle {v : R_24} (hv : ∀ u ∈ W 1, u * v = 0) (hv0 : v ≠ 0) :
    Ideal.span ({v} : Set R_24) ≤ Ring.socle R_24 :=
  TauCeti.le_socle (isSimpleModule_span_singleton hv hv0)

/-! ### The three atoms -/

theorem xy_mem_W_two : gen 0 * gen 1 ∈ W 2 :=
  Submodule.subset_span ⟨[0, 1], by simp, by simp⟩

theorem yz_mem_W_two : gen 1 * gen 2 ∈ W 2 :=
  Submodule.subset_span ⟨[1, 2], by simp, by simp⟩

theorem gen_zero_mul_xy : gen 0 * (gen 0 * gen 1) = 0 := by rw [← mul_assoc, gen_sq, zero_mul]
theorem gen_one_mul_xy : gen 1 * (gen 0 * gen 1) = 0 := by
  rw [← mul_assoc]; exact gen_mul_mul_gen 1 (gen 0)
theorem gen_two_mul_xy : gen 2 * (gen 0 * gen 1) = 0 := by
  rw [← mul_assoc]; simpa using gen_cyc 2

theorem gen_zero_mul_yz : gen 0 * (gen 1 * gen 2) = 0 := by
  rw [← mul_assoc]; simpa using gen_cyc 0
theorem gen_one_mul_yz : gen 1 * (gen 1 * gen 2) = 0 := by rw [← mul_assoc, gen_sq, zero_mul]
theorem gen_two_mul_yz : gen 2 * (gen 1 * gen 2) = 0 := by
  rw [← mul_assoc]; exact gen_mul_mul_gen 2 (gen 1)

theorem gen_mul_xy (j : Fin 3) : gen j * (gen 0 * gen 1) = 0 := by
  fin_cases j
  · exact gen_zero_mul_xy
  · exact gen_one_mul_xy
  · exact gen_two_mul_xy

theorem gen_mul_yz (j : Fin 3) : gen j * (gen 1 * gen 2) = 0 := by
  fin_cases j
  · exact gen_zero_mul_yz
  · exact gen_one_mul_yz
  · exact gen_two_mul_yz

theorem W_one_mul_xy (u : R_24) (hu : u ∈ W 1) : u * (gen 0 * gen 1) = 0 :=
  W_one_mul_eq_zero gen_mul_xy xy_mem_W_two hu

theorem W_one_mul_yz (u : R_24) (hu : u ∈ W 1) : u * (gen 1 * gen 2) = 0 :=
  W_one_mul_eq_zero gen_mul_yz yz_mem_W_two hu

/-- The maximal ideal `W 1` of the local ring `R_24`, as a left ideal. -/
noncomputable def maxIdeal : Ideal R_24 where
  carrier := (W 1 : Set R_24)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' r u hu := by
    change r * u ∈ W 1
    have h1 : r - algebraMap (ZMod 2) R_24 (aug r) ∈ W 1 :=
      mem_W_one_of_aug_eq_zero (by simp)
    have hid : r * u = algebraMap (ZMod 2) R_24 (aug r) * u
        + (r - algebraMap (ZMod 2) R_24 (aug r)) * u := by rw [sub_mul]; abel
    rw [hid]
    refine Submodule.add_mem _ ?_ ?_
    · rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hu
    · exact W_anti (by norm_num) (W_mul 1 1 (Submodule.mul_mem_mul h1 hu))

@[simp] theorem mem_maxIdeal {u : R_24} : u ∈ maxIdeal ↔ u ∈ W 1 := Iff.rfl

end R_24

section

open Pointwise

@[dart_ring_fact]
theorem R_24_idempotents_eq : idempotents R_24 = {0, 1} := by
  ext e
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  change IsIdempotentElem e ↔ _
  constructor
  · intro he
    by_cases h : R_24.aug e = 0
    · exact Or.inl (by simpa [he.pow_succ_eq 3] using R_24.pow_four_eq_zero h)
    · exact Or.inr ((R_24.isUnit_of_aug_ne_zero h).mul_left_cancel (by rw [he, mul_one]))
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one


/-- The maximal ideal `W 1` lies in the Jacobson radical: it is a nil left ideal. -/
theorem R_24.W_one_le_jacobson {u : R_24} (hu : u ∈ R_24.W 1) : u ∈ Ring.jacobson R_24 := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  have hyu : y * u ∈ R_24.W 1 := R_24.maxIdeal.mul_mem_left y hu
  have h := (R_24.isNilpotent_of_aug_eq_zero (R_24.aug_eq_zero_of_mem_W_one hyu)).neg.isUnit_one_sub
  simpa [sub_eq_add_neg] using h

/-- The left socle of `R_24` is the annihilator of the maximal ideal `W 1`: the elements killed
on the left by every non-unit. -/
theorem R_24_mem_socle_iff (x : R_24) : x ∈ Ring.socle R_24 ↔ ∀ u ∈ R_24.W 1, u * x = 0 := by
  constructor
  · intro hx u hu
    exact jacobson_mul_socle_eq_zero (R_24.W_one_le_jacobson hu) hx
  · intro h
    by_cases hx : x = 0
    · subst hx; exact Submodule.zero_mem _
    · exact R_24.span_singleton_le_socle h hx (Ideal.subset_span rfl)

/-- `Ring.socle R_24` as a set (`R_24_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_24_socle_eq :
    (Ring.socle R_24 : Set R_24) = {x : R_24 | ∀ u ∈ R_24.W 1, u * x = 0} :=
  Set.ext fun y => R_24_mem_socle_iff (x := y)

/-- The Jacobson radical of `R_24` is the maximal ideal `W 1`. -/
@[dart_ring_fact]
theorem R_24_jacobson_eq : Ring.jacobson R_24 = R_24.maxIdeal := by
  refine le_antisymm (fun x hx => ?_) (fun x hx => R_24.W_one_le_jacobson hx)
  have hx' : R_24.aug x = 0 := by
    by_contra h
    exact RadicalShape.not_isUnit_of_mem_jacobson hx (R_24.isUnit_of_aug_ne_zero h)
  exact R_24.mem_W_one_of_aug_eq_zero hx'

/-! ## Elementwise subsets of `RING_000024`

`R_24` is local with residue field `𝔽₂`; the augmentation `aug : R_24 →ₐ 𝔽₂` (the coefficient of
`1`) controls everything. -/

/-- **Units** (`SUBSET_000002`): the elements with augmentation `≠ 0`, i.e. constant term `1`. -/
@[dart_ring_fact]
theorem R_24_units_eq : units R_24 = {x | R_24.aug x ≠ 0} := by
  ext x
  change IsUnit x ↔ R_24.aug x ≠ 0
  refine ⟨fun h hx => ?_, R_24.isUnit_of_aug_ne_zero⟩
  have := h.map (R_24.aug : R_24 →+* ZMod 2)
  rw [RingHom.coe_coe, hx] at this
  exact not_isUnit_zero this

/-- **Nilpotents** (`SUBSET_000003`): the elements with augmentation `0` (the maximal ideal). -/
@[dart_ring_fact]
theorem R_24_nilpotents_eq : nilpotents R_24 = {x | R_24.aug x = 0} := by
  ext x
  change IsNilpotent x ↔ R_24.aug x = 0
  refine ⟨fun h => ?_, R_24.isNilpotent_of_aug_eq_zero⟩
  exact (h.map (R_24.aug : R_24 →+* ZMod 2)).eq_zero

/-- **Zero divisors** (`SUBSET_000009`): the non-units, i.e. the elements with augmentation `0`. -/
@[dart_ring_fact]
theorem R_24_zeroDivisors_eq : zeroDivisors R_24 = {x | R_24.aug x = 0} := by
  rw [zeroDivisors_eq_compl_units_of_finite, R_24_units_eq]
  ext x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ne_eq, not_not]

instance R_24_instIsLocalRing : IsLocalRing R_24 := R_24_isLocalRing

/-- **Maximal ideal** (`SUBSET_000010`): the unique maximal (left) ideal is the set of
non-units `{x | aug x = 0}` (`R_24` is local but noncommutative). -/
@[dart_ring_fact]
theorem R_24_maximalIdeal_eq :
    (IsLocalRing.nonunitsIdeal R_24 : Set R_24) = {x | R_24.aug x = 0} := by
  ext x
  rw [SetLike.mem_coe, IsLocalRing.mem_nonunitsIdeal]
  have := Set.ext_iff.mp R_24_units_eq x
  simp only [units, Set.mem_ofPred_eq, ne_eq] at this ⊢
  rw [this, not_not]

/-- **Prime radical** (`SUBSET_000011`): the Jacobson radical, the elements with augmentation
`0`. -/
@[dart_ring_fact]
theorem R_24_primeRadical_eq : (primeRadical R_24 : Set R_24) = {x | R_24.aug x = 0} := by
  rw [primeRadical_eq_jacobson_of_finite, R_24_jacobson_eq]
  ext x
  exact ⟨fun hx => R_24.aug_eq_zero_of_mem_W_one hx, fun hx => R_24.mem_W_one_of_aug_eq_zero hx⟩

/-- **Right socle** (`SUBSET_000007`): the elements killed on the right by every non-unit,
`soc(R_R) = {x | x · W₁ = 0}`. -/
theorem R_24_mem_socle_op_iff (x : R_24ᵐᵒᵖ) :
    x ∈ Ring.socle R_24ᵐᵒᵖ ↔ ∀ u ∈ R_24.W 1, x.unop * u = 0 := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  rw [op_mem_socle_iff_of_finite, MulOpposite.unop_op]
  simp only [← SetLike.mem_coe, R_24_jacobson_eq]
  rfl

/-- `Ring.socle R_24ᵐᵒᵖ` as a set (`R_24_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_24_socle_op_eq :
    (Ring.socle R_24ᵐᵒᵖ : Set R_24ᵐᵒᵖ) = {x : R_24ᵐᵒᵖ | ∀ u ∈ R_24.W 1, x.unop * u = 0} :=
  Set.ext fun y => R_24_mem_socle_op_iff (x := y)

/-! ## Socles and singular ideals in coordinates

In the word basis `1, x, y, z, xy, yx, yz, zy, zx, xz, xzy, yxz, zyx` (indices `0 … 12`), both
socles are the span of `xy, yz, zx, xzy, yxz, zyx`: the coordinates `0, 1, 2, 3, 5, 7, 9` vanish.
Since the two socles coincide, `soc · J = 0`, so both singular ideals are `J`. -/

namespace R_24

theorem coeffs_lc (v : Fin 13 → ZMod 2) : coeffs (lc v) = v := basisEquiv.symm_apply_apply v

theorem lc_single (k : Fin 13) : lc (Pi.single k 1) = mono k := by
  simp [lc, Pi.single_apply]

theorem co_mono (i k : Fin 13) :
    co i (mono k) = (Pi.single k (1 : ZMod 2) : Fin 13 → ZMod 2) i := by
  rw [co_apply, ← lc_single, coeffs_lc]

theorem co_gen0 (i : Fin 13) :
    co i (gen 0) = (Pi.single 1 (1 : ZMod 2) : Fin 13 → ZMod 2) i := co_mono i 1
theorem co_gen1 (i : Fin 13) :
    co i (gen 1) = (Pi.single 2 (1 : ZMod 2) : Fin 13 → ZMod 2) i := co_mono i 2
theorem co_gen2 (i : Fin 13) :
    co i (gen 2) = (Pi.single 3 (1 : ZMod 2) : Fin 13 → ZMod 2) i := co_mono i 3

theorem aug_eq_co_zero (r : R_24) : aug r = co 0 r := by
  conv_lhs => rw [← lc_coeffs r]
  rw [aug_lc]; rfl

theorem mem_W_one_iff_co (u : R_24) : u ∈ W 1 ↔ co 0 u = 0 := by
  rw [← aug_eq_co_zero]
  exact ⟨aug_eq_zero_of_mem_W_one, mem_W_one_of_aug_eq_zero⟩

/-- The socle coordinates condition. -/
def SocP (x : R_24) : Prop :=
  co 0 x = 0 ∧ co 1 x = 0 ∧ co 2 x = 0 ∧ co 3 x = 0 ∧ co 5 x = 0 ∧ co 7 x = 0 ∧ co 9 x = 0

theorem mul_eq_zero_of_socP {u x : R_24} (hu : co 0 u = 0) (hx : SocP x) : u * x = 0 := by
  obtain ⟨h0, h1, h2, h3, h5, h7, h9⟩ := hx
  rw [eq_zero_iff_co]
  intro i
  fin_cases i
  · simp [co_mul_0, hu]
  · simp [co_mul_1, hu, h0]
  · simp [co_mul_2, hu, h0]
  · simp [co_mul_3, hu, h0]
  · simp [co_mul_4, hu, h0, h2]
  · simp [co_mul_5, h0, hu, h1]
  · simp [co_mul_6, hu, h0, h3]
  · simp [co_mul_7, hu, h0, h2]
  · simp [co_mul_8, hu, h0, h1]
  · simp [co_mul_9, hu, h0, h3]
  · simp [co_mul_10, hu, h0, h7, h2]
  · simp [co_mul_11, hu, h0, h9, h3]
  · simp [co_mul_12, hu, h0, h5, h1]

theorem mul_eq_zero_of_socP' {x u : R_24} (hx : SocP x) (hu : co 0 u = 0) : x * u = 0 := by
  obtain ⟨h0, h1, h2, h3, h5, h7, h9⟩ := hx
  rw [eq_zero_iff_co]
  intro i
  fin_cases i
  · simp [co_mul_0, h0]
  · simp [co_mul_1, hu, h0]
  · simp [co_mul_2, hu, h0]
  · simp [co_mul_3, hu, h0]
  · simp [co_mul_4, hu, h0, h1]
  · simp [co_mul_5, h0, hu, h2]
  · simp [co_mul_6, hu, h0, h2]
  · simp [co_mul_7, hu, h0, h3]
  · simp [co_mul_8, hu, h0, h3]
  · simp [co_mul_9, hu, h0, h1]
  · simp [co_mul_10, hu, h0, h1, h9]
  · simp [co_mul_11, hu, h0, h2, h5]
  · simp [co_mul_12, hu, h0, h3, h7]

theorem socP_of_gen_mul {x : R_24} (h : ∀ i, gen i * x = 0) : SocP x := by
  have e0 := fun k => congrArg (co k) (h 0)
  have e1 := fun k => congrArg (co k) (h 1)
  have e2 := fun k => congrArg (co k) (h 2)
  exact ⟨by simpa [co_mul_1, co_gen0] using e0 1, by simpa [co_mul_5, co_gen1] using e1 5,
    by simpa [co_mul_4, co_gen0] using e0 4, by simpa [co_mul_9, co_gen0] using e0 9,
    by simpa [co_mul_12, co_gen2] using e2 12, by simpa [co_mul_10, co_gen0] using e0 10,
    by simpa [co_mul_11, co_gen1] using e1 11⟩

theorem socP_of_mul_gen {x : R_24} (h : ∀ i, x * gen i = 0) : SocP x := by
  have e0 := fun k => congrArg (co k) (h 0)
  have e1 := fun k => congrArg (co k) (h 1)
  have e2 := fun k => congrArg (co k) (h 2)
  exact ⟨by simpa [co_mul_1, co_gen0] using e0 1, by simpa [co_mul_4, co_gen1] using e1 4,
    by simpa [co_mul_5, co_gen0] using e0 5, by simpa [co_mul_8, co_gen0] using e0 8,
    by simpa [co_mul_11, co_gen2] using e2 11, by simpa [co_mul_12, co_gen0] using e0 12,
    by simpa [co_mul_10, co_gen1] using e1 10⟩

end R_24

open R_24 in
/-- **`SUBSET_000008` (left socle) for `RING_000024`**: `span{xy, yz, zx, xzy, yxz, zyx}`, i.e. the
coordinates `0, 1, 2, 3, 5, 7, 9` vanish. -/
theorem R_24_mem_socle_iff_co (x : R_24) : x ∈ Ring.socle R_24 ↔ SocP x := by
  rw [R_24_mem_socle_iff]
  refine ⟨fun h => socP_of_gen_mul fun i => h _ (gen_mem_W_one i),
    fun hx u hu => mul_eq_zero_of_socP ((mem_W_one_iff_co u).mp hu) hx⟩

open R_24 in
/-- **`SUBSET_000007` (right socle) for `RING_000024`**: the same span as the left socle. -/
theorem R_24_op_mem_socle_iff_co (x : R_24) :
    MulOpposite.op x ∈ Ring.socle R_24ᵐᵒᵖ ↔ SocP x := by
  rw [R_24_mem_socle_op_iff, MulOpposite.unop_op]
  refine ⟨fun h => socP_of_mul_gen fun i => h _ (gen_mem_W_one i),
    fun hx u hu => mul_eq_zero_of_socP' hx ((mem_W_one_iff_co u).mp hu)⟩

theorem R_24.socP_xzy : R_24.SocP (R_24.mono 10) := by
  simp [R_24.SocP, R_24.co_mono]

theorem R_24.mono_ten_ne_zero : R_24.mono 10 ≠ 0 := fun h => by
  have := R_24.co_mono 10 10
  rw [h, map_zero, Pi.single_eq_same] at this
  exact zero_ne_one this

open R_24 in
/-- **`SUBSET_000006` (left singular ideal) for `RING_000024`: `J = {aug = 0}`.** -/
@[dart_ring_fact]
theorem R_24_singularIdeal_eq : (singularIdeal R_24 : Set R_24) = {x | R_24.aug x = 0} := by
  ext z
  rw [SetLike.mem_coe, mem_singularIdeal_iff_socle_mul, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra hz
    exact mono_ten_ne_zero ((isUnit_of_aug_ne_zero hz).mul_left_eq_zero.mp
      (h _ ((R_24_mem_socle_iff_co _).mpr socP_xzy)))
  · intro hz s hs
    exact mul_eq_zero_of_socP' ((R_24_mem_socle_iff_co s).mp hs) (by rwa [← aug_eq_co_zero])

open R_24 in
/-- **`SUBSET_000005` (right singular ideal) for `RING_000024`: `J = {aug = 0}`.** -/
@[dart_ring_fact]
theorem R_24_singularIdeal_op_eq :
    (singularIdeal R_24ᵐᵒᵖ : Set R_24ᵐᵒᵖ) = {x | R_24.aug x.unop = 0} := by
  have : Finite R_24ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  ext z
  obtain ⟨z, rfl⟩ := MulOpposite.op_surjective z
  rw [SetLike.mem_coe, mem_singularIdeal_iff_socle_mul, Set.mem_ofPred_eq, MulOpposite.unop_op]
  constructor
  · intro h
    by_contra hz
    have h1 := h _ ((R_24_op_mem_socle_iff_co _).mpr socP_xzy)
    rw [← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff] at h1
    exact mono_ten_ne_zero ((isUnit_of_aug_ne_zero hz).mul_right_eq_zero.mp h1)
  · intro hz s hs
    obtain ⟨s, rfl⟩ := MulOpposite.op_surjective s
    rw [R_24_op_mem_socle_iff_co] at hs
    rw [← MulOpposite.op_mul, mul_eq_zero_of_socP ((aug_eq_co_zero z).symm.trans hz) hs,
      MulOpposite.op_zero]

end

end DartLean
