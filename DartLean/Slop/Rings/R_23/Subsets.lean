module

public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Rings.R_23.Elements
public import DartLean.Ring
public import DartLean.Slop.RingTheorems.T_100030
public import DartLean.Slop.Rings.R_23.P_generated
public import DartLean.Slop.Polynomial.MvPolynomialSqZeroDims

@[expose] public section

/-! # DART's recorded subsets of `RING_000023` (`𝔽₂[x, y]/(x, y)²`)

The units, nilpotents, Jacobson radical, maximal ideal, idempotents and socle are
specializations of `DartLean.MvPolynomialSqZero` (`R_23` is definitionally
`MvPolynomialSqZero.Q (Fin 2) (ZMod 2)`).  DART's "elements of even weight" is the maximal ideal
`𝔪 = (x, y) = ker ev_23` (`m_23`).

**Singular ideal.**  `𝔪` is an essential ideal: a nonzero ideal either lies inside `𝔪` or
contains a unit and is all of `R`.  Since `𝔪 ≤ l(u)` for every `u ∈ 𝔪`, every element of `𝔪`
is singular.  A unit `u` has `l(u) = ⊥`, which is not essential, so `Z(R) = 𝔪` exactly.

`R_23` is commutative, so the right-hand cells are the `op`-images of the left-hand ones. -/

namespace DartLean

theorem R_23_isUnit_iff (x : R_23) : IsUnit x ↔ ev_23 x = 1 :=
  (MvPolynomialSqZero.isUnit_iff_ev_ne_zero (σ := Fin 2) (k := ZMod 2) x).trans
    ⟨DartLean.NielsenACCP.zmod2_eq_one, fun h ↦ by change ev_23 x ≠ 0; rw [h]; exact one_ne_zero⟩

/-- `R_23` is local: an element is a unit exactly when its residue is `1`. -/
@[dart_ring_fact]
theorem R_23_units_eq : units R_23 = {x : R_23 | ev_23 x = 1} :=
  Set.ext R_23_isUnit_iff

@[dart_ring_fact]
theorem R_23_nilpotents_eq : nilpotents R_23 = {x : R_23 | ev_23 x = 0} :=
  Set.ext (MvPolynomialSqZero.isNilpotent_iff_ev_eq_zero (σ := Fin 2) (k := ZMod 2))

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
    exact hx ((R_23_isUnit_iff x).mpr (DartLean.NielsenACCP.zmod2_eq_one h)).mem_nonZeroDivisors
  · intro hx hmem
    have hx0 : x = 0 := (mem_nonZeroDivisors_iff.mp hmem).1 x (mul_eq_zero_of_ev_eq_zero hx hx)
    exact one_ne_zero ((mem_nonZeroDivisors_iff.mp hmem).2 1 (by rw [hx0, mul_zero]))

/-- The Jacobson radical of `𝔽₂[x, y]/(x, y)²` is its (unique) maximal ideal `(x, y)/(x, y)²`. -/
@[dart_ring_fact]
theorem R_23_jacobson_eq : Ring.jacobson R_23 = RingHom.ker ev_23 :=
  MvPolynomialSqZero.jacobson_eq (σ := Fin 2) (k := ZMod 2)

@[dart_ring_fact]
theorem R_23_maximalIdeal_eq : IsLocalRing.maximalIdeal R_23 = RingHom.ker ev_23 :=
  MvPolynomialSqZero.maximalIdeal_eq (σ := Fin 2) (k := ZMod 2)

@[dart_ring_fact]
theorem R_23_idempotents_eq : idempotents R_23 = {0, 1} :=
  Set.ext (MvPolynomialSqZero.isIdempotentElem_iff (σ := Fin 2) (k := ZMod 2))

open _root_.Ideal

/-- The maximal ideal `𝔪 = ker ev_23` of `R_23`, DART's "elements of even weight". -/
noncomputable abbrev m_23 : Ideal R_23 := RingHom.ker ev_23

theorem mem_m_23 {z : R_23} : z ∈ m_23 ↔ ev_23 z = 0 := RingHom.mem_ker

theorem m_23_ne_bot : m_23 ≠ ⊥ := fun h => x_23_ne_zero (by
  simpa using (Submodule.eq_bot_iff _).mp h x_23 (mem_m_23.mpr ev_23_x_23))

/-- An ideal of `R_23` containing an element of odd weight is everything. -/
theorem eq_top_of_ev_ne_zero {I : Ideal R_23} {z : R_23} (hz : z ∈ I) (h : ev_23 z ≠ 0) :
    I = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ hz ((R_23_isUnit_iff z).mpr (DartLean.NielsenACCP.zmod2_eq_one h))

/-- **DART's `SUBSET_000007` / `SUBSET_000008` for `RING_000023`**: the socle is the maximal
ideal, the "even weight" elements. -/
@[dart_ring_fact]
theorem R_23_socle_eq : Ring.socle R_23 = m_23 :=
  MvPolynomialSqZero.socle_eq (σ := Fin 2) (k := ZMod 2)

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
    exact ((R_23_isUnit_iff u).mpr (DartLean.NielsenACCP.zmod2_eq_one hu)).mul_left_eq_zero.mp hz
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
