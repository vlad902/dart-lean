module

public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Triangular.TriangularSocle
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Rings.R_23.Elements
public import DartLean.Ring
public import DartLean.Slop.RingTheorems.T_100030
public import DartLean.Slop.Rings.R_23.P_generated

@[expose] public section

namespace DartLean

/-- `R_23` is local: an element is a unit exactly when its residue is `1`. -/
@[dart_ring_fact]
theorem R_23_units_eq : units R_23 = {x : R_23 | ev_23 x = 1} := by
  ext x
  simp only [units, Set.mem_ofPred_eq]
  constructor
  · intro hx
    have h : IsUnit (ev_23 x) := hx.map ev_23
    exact DartLean.NielsenACCP.zmod2_eq_one fun h0 ↦ by simp [h0] at h
  · intro hx
    have hy : ev_23 (x - 1) = 0 := by rw [map_sub, hx, map_one, sub_self]
    have hmul : (x - 1) * (x - 1) = 0 := mul_eq_zero_of_ev_eq_zero hy hy
    refine IsUnit.of_mul_eq_one (2 - x) ?_
    have h2 : x * (2 - x) = 1 - (x - 1) * (x - 1) := by ring
    rw [h2, hmul, sub_zero]

@[dart_ring_fact]
theorem R_23_nilpotents_eq : nilpotents R_23 = {x : R_23 | ev_23 x = 0} := by
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    have : IsNilpotent (ev_23 x) := ⟨n, by rw [← map_pow, hn, map_zero]⟩
    exact this.eq_zero
  · intro hx
    exact ⟨2, by rw [pow_two]; exact mul_eq_zero_of_ev_eq_zero hx hx⟩

/-- The prime radical of `R_23`: its nilpotents, `R_23` being 2-primal (`T_100030`). -/
@[dart_ring_fact]
theorem R_23_primeRadical_eq : (primeRadical R_23 : Set R_23) = {x : R_23 | ev_23 x = 0} :=
  (T_100030 P_34_R_23).trans R_23_nilpotents_eq

@[dart_ring_fact]
theorem R_23_zeroDivisors_eq : zeroDivisors R_23 = {x : R_23 | ev_23 x = 0} := by
  ext x
  simp only [zeroDivisors, Set.mem_ofPred_eq]
  constructor
  · intro hx
    by_contra h
    have hu : IsUnit x := by
      exact (Set.ext_iff.mp R_23_units_eq x).mpr (DartLean.NielsenACCP.zmod2_eq_one h)
    exact hx hu.mem_nonZeroDivisors
  · intro hx hmem
    have hxx : x * x = 0 := mul_eq_zero_of_ev_eq_zero hx hx
    have hx0 : x = 0 := (mem_nonZeroDivisors_iff.mp hmem).1 x hxx
    have : (1 : R_23) = 0 := (mem_nonZeroDivisors_iff.mp hmem).2 1 (by rw [hx0, mul_zero])
    exact one_ne_zero this

/-- `R_23` is local: `ker ev_23` is its only maximal ideal. -/
theorem R_23_eq_ker_of_isMaximal (m : Ideal R_23) (hm : m.IsMaximal) :
    m = RingHom.ker ev_23 := by
  have hle : m ≤ RingHom.ker ev_23 := by
    intro y hy
    rw [RingHom.mem_ker]
    by_contra h
    have hu : IsUnit y := (Set.ext_iff.mp R_23_units_eq y).mpr (DartLean.NielsenACCP.zmod2_eq_one h)
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hy hu)
  exact hm.eq_of_le R_23_ker_ev_isMaximal.ne_top hle

/-- The Jacobson radical of `𝔽₂[x, y]/(x, y)²` is its (unique) maximal ideal `(x, y)/(x, y)²`. -/
@[dart_ring_fact]
theorem R_23_jacobson_eq : Ring.jacobson R_23 = RingHom.ker ev_23 := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine le_antisymm (sInf_le R_23_ker_ev_isMaximal) (le_sInf fun m hm ↦ ?_)
  exact (R_23_eq_ker_of_isMaximal m hm).ge

/-- `R_23` is local, with unique maximal ideal `ker ev_23`. -/
instance : IsLocalRing R_23 :=
  IsLocalRing.of_unique_max_ideal ⟨RingHom.ker ev_23, R_23_ker_ev_isMaximal,
    R_23_eq_ker_of_isMaximal⟩

@[dart_ring_fact]
theorem R_23_maximalIdeal_eq : IsLocalRing.maximalIdeal R_23 = RingHom.ker ev_23 :=
  (IsLocalRing.eq_maximalIdeal R_23_ker_ev_isMaximal).symm

@[dart_ring_fact]
theorem R_23_idempotents_eq : idempotents R_23 = {0, 1} := by
  ext x
  simp only [idempotents, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx'
    have hx : IsIdempotentElem x := hx'
    have hev : IsIdempotentElem (ev_23 x) := by
      change ev_23 x * ev_23 x = ev_23 x
      rw [← map_mul, hx]
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hev with h | h
    · left
      exact IsIdempotentElem.eq_zero_of_isNilpotent hx
        ⟨2, by rw [pow_two]; exact mul_eq_zero_of_ev_eq_zero h h⟩
    · right
      have h1 : ev_23 (1 - x) = 0 := by simp [h]
      have h1s : IsIdempotentElem (1 - x) := IsIdempotentElem.one_sub hx
      have h2 := IsIdempotentElem.eq_zero_of_isNilpotent h1s
        ⟨2, by rw [pow_two]; exact mul_eq_zero_of_ev_eq_zero h1 h1⟩
      exact (sub_eq_zero.mp h2).symm
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-! # DART's recorded subsets of `RING_000023` (`𝔽₂[x, y]/(x, y)²`)

DART records four one-sided subsets for this eight-element local ring, all with the same value,
"elements of even weight":

* `SUBSET_000005` / `SUBSET_000006` — the right and left singular ideals;
* `SUBSET_000007` / `SUBSET_000008` — the right and left socles.

`R_23` is **commutative**, so the two sides coincide and each is proved once.  "Even weight"
means the maximal ideal `𝔪 = (x, y) = ker ev_23` (`Def.lean` already records
`R_23_jacobson_eq`, `R_23_nilpotents_eq` and `R_23_zeroDivisors_eq` as this same set), which has
four elements `0, x, y, x + y`.

Both computations come from `𝔪² = 0` (`mul_eq_zero_of_ev_eq_zero`):

* **Socle.**  Each nonzero `u ∈ 𝔪` spans the *two-element* ideal `{0, u}`
  (`mem_span_singleton_iff_of_ev_eq_zero`), which is therefore an atom; summing over
  `u ∈ 𝔪` gives `𝔪 ≤ socle`.  Conversely a minimal ideal cannot contain a unit (else it is
  `⊤`, which is not simple because `𝔪` is a proper nonzero submodule), so it lies in `𝔪`.
* **Singular ideal.**  `𝔪` is an essential ideal: a nonzero ideal either lies inside `𝔪` or
  contains a unit and is all of `R`.  Since `𝔪 ≤ l(u)` for every `u ∈ 𝔪`, every element of `𝔪`
  is singular.  A unit `u` has `l(u) = ⊥`, which is not essential, so `Z(R) = 𝔪` exactly. -/

open _root_.Ideal

/-- The maximal ideal `𝔪 = ker ev_23` of `R_23`, DART's "elements of even weight". -/
noncomputable abbrev m_23 : Ideal R_23 := RingHom.ker ev_23

theorem mem_m_23 {z : R_23} : z ∈ m_23 ↔ ev_23 z = 0 := RingHom.mem_ker

theorem x_23_mem_m_23 : x_23 ∈ m_23 := mem_m_23.mpr ev_23_x_23

theorem m_23_ne_bot : m_23 ≠ ⊥ := fun h => x_23_ne_zero (by
  simpa using (Submodule.eq_bot_iff _).mp h x_23 x_23_mem_m_23)

theorem m_23_ne_top : m_23 ≠ ⊤ := fun h => by
  have : (1 : R_23) ∈ m_23 := h ▸ Submodule.mem_top
  rw [mem_m_23, map_one] at this
  exact one_ne_zero this

/-- An ideal of `R_23` containing an element of odd weight is everything. -/
theorem eq_top_of_ev_ne_zero {I : Ideal R_23} {z : R_23} (hz : z ∈ I) (h : ev_23 z ≠ 0) :
    I = ⊤ := by
  have hu : IsUnit z := by
    have hmem : z ∈ units R_23 := by
      rw [R_23_units_eq]
      exact DartLean.NielsenACCP.zmod2_eq_one h
    exact hmem
  exact Ideal.eq_top_of_isUnit_mem _ hz hu

/-! ### The socle -/

/-- A nonzero square-zero element spans an atom of the ideal lattice. -/
theorem isAtom_span_of_mem_m_23 {u : R_23} (hu : u ∈ m_23) (hu0 : u ≠ 0) :
    IsAtom (Ideal.span {u}) := by
  refine isAtom_span_singleton hu0 fun y hy hy0 => ?_
  rcases (mem_span_singleton_iff_of_ev_eq_zero (mem_m_23.mp hu) y).mp hy with rfl | rfl
  · exact absurd rfl hy0
  · exact Ideal.mem_span_singleton_self _

theorem m_23_le_socle : m_23 ≤ Ring.socle R_23 := by
  intro u hu
  rcases eq_or_ne u 0 with rfl | hu0
  · exact Submodule.zero_mem _
  · have hatom : IsAtom (Ideal.span {u}) := isAtom_span_of_mem_m_23 hu hu0
    have : Ideal.span {u} ≤ Ring.socle R_23 := by
      rw [socle_eq_sSup_atoms]
      exact le_sSup hatom
    exact this (Ideal.mem_span_singleton_self u)

theorem socle_le_m_23 : Ring.socle R_23 ≤ m_23 := by
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun p hp => ?_
  by_contra hle
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp hle
  have hptop : p = ⊤ := eq_top_of_ev_ne_zero hz (fun h => hz' (mem_m_23.mpr h))
  subst hptop
  -- `⊤` is not an atom: `𝔪` lies strictly between `⊥` and `⊤`.
  exact absurd (hp.2 m_23 (lt_top_iff_ne_top.mpr m_23_ne_top)) m_23_ne_bot

/-- **DART's `SUBSET_000007` / `SUBSET_000008` for `RING_000023`**: the socle is the maximal
ideal, the "even weight" elements. -/
@[dart_ring_fact]
theorem R_23_socle_eq : Ring.socle R_23 = m_23 :=
  le_antisymm socle_le_m_23 m_23_le_socle

/-! ### The singular ideal -/

/-- The maximal ideal is essential: a nonzero ideal either lies in `𝔪` or is all of `R`. -/
theorem isEssential_m_23 : IsEssential m_23 := by
  intro K hK
  obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  by_cases hev : ev_23 k = 0
  · refine fun h => hk0 ?_
    have : k ∈ m_23 ⊓ K := ⟨mem_m_23.mpr hev, hk⟩
    simpa using (Submodule.eq_bot_iff _).mp h k this
  · have : K = ⊤ := eq_top_of_ev_ne_zero hk hev
    subst this
    simpa using m_23_ne_bot

theorem mem_singularIdeal_of_mem_m_23 {u : R_23} (hu : u ∈ m_23) :
    u ∈ singularIdeal R_23 := by
  rw [mem_singularIdeal]
  refine IsEssential.mono (N := m_23) (fun z hz => ?_) isEssential_m_23
  rw [mem_leftAnnihilator_singleton]
  exact mul_eq_zero_of_ev_eq_zero (mem_m_23.mp hz) (mem_m_23.mp hu)

theorem notMem_singularIdeal_of_ev_ne_zero {u : R_23} (hu : ev_23 u ≠ 0) :
    u ∉ singularIdeal R_23 := by
  rw [mem_singularIdeal]
  intro hess
  have hbot : leftAnnihilator ({u} : Set R_23) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun z hz => ?_
    rw [mem_leftAnnihilator_singleton] at hz
    by_contra hz0
    -- `u` is a unit, so `z * u = 0` forces `z = 0`.
    have hunit : IsUnit u := by
      have : u ∈ units R_23 := by
        rw [R_23_units_eq]; exact DartLean.NielsenACCP.zmod2_eq_one hu
      exact this
    obtain ⟨v, hv⟩ := hunit.exists_right_inv
    exact hz0 (by have := congrArg (· * v) hz; simpa [mul_assoc, hv] using this)
  rw [hbot] at hess
  exact hess ⊤ (by simp) (by simp)

/-- **DART's `SUBSET_000005` / `SUBSET_000006` for `RING_000023`**: the (left = right) singular
ideal is the maximal ideal, the "even weight" elements. -/
@[dart_ring_fact]
theorem R_23_singularIdeal_eq :
    (singularIdeal R_23 : Set R_23) = (m_23 : Set R_23) := by
  ext u
  constructor
  · intro hu
    by_contra h
    exact notMem_singularIdeal_of_ev_ne_zero (fun hev => h (mem_m_23.mpr hev)) hu
  · exact fun hu => mem_singularIdeal_of_mem_m_23 hu

/-! ### The right-hand cells (`SUBSET_000005` / `SUBSET_000007`)

`R_23` is commutative, so `op : R_23 → R_23ᵐᵒᵖ` is a ring isomorphism and both right-hand cells
are the `op`-image of the left-hand ones (`DartLean/Slop/Socle/SubsetsOpposite.lean`). -/

/-- **DART's `SUBSET_000007` for `RING_000023`**: the *right* socle is again the "even weight"
elements, `op '' 𝔪`. -/
@[dart_ring_fact]
theorem R_23_socle_op_eq :
    (Ring.socle R_23ᵐᵒᵖ : Set R_23ᵐᵒᵖ) = MulOpposite.op '' (m_23 : Set R_23) :=
  coe_socle_op_eq _ (by rw [R_23_socle_eq])

/-- **DART's `SUBSET_000005` for `RING_000023`**: the *right* singular ideal is again the
"even weight" elements, `op '' 𝔪`. -/
@[dart_ring_fact]
theorem R_23_singularIdeal_op_eq :
    (singularIdeal R_23ᵐᵒᵖ : Set R_23ᵐᵒᵖ) = MulOpposite.op '' (m_23 : Set R_23) :=
  coe_singularIdeal_op_eq _ R_23_singularIdeal_eq

end DartLean
