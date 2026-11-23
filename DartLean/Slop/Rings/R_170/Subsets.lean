module

public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Rings.R_170.P_19
public import DartLean.Slop.RingTheorems.T_100448
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingTheorems.T_8
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingTheorems.T_93
public import DartLean.Slop.Rings.R_170.Def
public import DartLean.Slop.Rings.R_170.P_63

@[expose] public section

open MulOpposite

namespace DartLean

/-- **DART's `SUBSET_000001` for `RING_000170`**: the Jacobson radical is the strictly upper
triangular subset. Same argument as for `R_72`: `U_170` is square-zero, and the two surjections
onto the field `𝔽₂` have semisimple targets. -/
@[dart_ring_fact]
theorem R_170_jacobson_eq : (Ring.jacobson R_170 : Set R_170) = U_170 := by
  ext x
  simp only [SetLike.mem_coe]
  constructor
  · intro hx
    rw [mem_jacobson_iff_isUnit] at hx
    rw [mem_U_170_iff]
    refine ⟨?_, ?_⟩
    · have hj : α_170 x ∈ Ring.jacobson (ZMod 2) := by
        rw [mem_jacobson_iff_isUnit]
        intro Y Z
        obtain ⟨y, rfl⟩ := α_170_surjective Y
        obtain ⟨z, rfl⟩ := α_170_surjective Z
        simpa using (hx y z).map α_170
      rw [IsSemisimpleRing.jacobson_eq_bot] at hj
      simpa using hj
    · have hj : ρ_170 x ∈ Ring.jacobson (ZMod 2) := by
        rw [mem_jacobson_iff_isUnit]
        intro Y Z
        obtain ⟨y, rfl⟩ := ρ_170_surjective Y
        obtain ⟨z, rfl⟩ := ρ_170_surjective Z
        simpa using (hx y z).map ρ_170
      rw [IsSemisimpleRing.jacobson_eq_bot] at hj
      simpa using hj
  · intro hx
    rw [mem_jacobson_iff_isUnit]
    intro y z
    have hmem : y * x * z ∈ U_170 := U_170_mul_mem_right z (U_170_mul_mem_left y hx)
    have h0 : (y * x * z) * (y * x * z) = 0 := U_170_mul_eq_zero hmem hmem
    have hkey : (1 + y * x * z) * (1 - y * x * z) = 1 - (y * x * z) * (y * x * z) := by
      noncomm_ring
    have hkey2 : (1 - y * x * z) * (1 + y * x * z) = 1 - (y * x * z) * (y * x * z) := by
      noncomm_ring
    exact ⟨⟨1 + y * x * z, 1 - y * x * z, by rw [hkey, h0, sub_zero],
      by rw [hkey2, h0, sub_zero]⟩, rfl⟩

namespace R_170

open MulOpposite

/-! # DART's socle and singular-ideal cells for `RING_000170`

DART records *"subset of strictly upper triangular matrices"* — the four elements
`U_170 = {c170 0 p 0 s}` — as the value of **five** subsets of `RING_000170`: the Jacobson
radical (`SUBSET_000001`, `R_170_jacobson_eq`), the nilpotents (`SUBSET_000003`,
`R_170_nilpotents_eq`), the left socle (`SUBSET_000008`, `R_170_socle_eq`), the **right socle**
(`SUBSET_000007`, `R_170_socle_op_eq`) and the **right and left singular ideals**
(`SUBSET_000005` / `SUBSET_000006`, obtained from the nilpotents by the closure).
This namespace holds the theory; the DART cells themselves are stated after `end R170`.

* **Right socle.**  `Struct.lean` already has the anti-automorphism `rev : c170 a p r s ↦
  c170 r p a s` and the resulting `revEquiv : R_170 ≃+* R_170ᵐᵒᵖ`.  `rev` fixes `U_170`
  setwise, so the right socle is `op '' U_170` (`mem_socle_congr`). -/

/-- `rev` preserves the strictly upper triangular subset (it swaps only the two diagonal
coordinates, which both vanish on `U_170`). -/
theorem rev_mem_U_170 {x : R_170} (hx : x ∈ U_170) : rev x ∈ U_170 := by
  obtain ⟨p, s, rfl⟩ := hx
  exact ⟨p, s, by rw [rev_c170]⟩

theorem revEquiv_symm_apply (z : R_170ᵐᵒᵖ) : revEquiv.symm z = rev z.unop := rfl

/-- Membership in `U_170` on the opposite side. -/
theorem revEquiv_symm_mem_U_170_iff {z : R_170ᵐᵒᵖ} :
    revEquiv.symm z ∈ U_170 ↔ z ∈ op '' U_170 := by
  rw [revEquiv_symm_apply, Set.mem_image]
  constructor
  · intro hz
    exact ⟨z.unop, by simpa [rev_rev] using rev_mem_U_170 hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact rev_mem_U_170 hx

/-! ### The right socle (`SUBSET_000007`) -/

theorem mem_jacobson_iff (x : R_170) :
    x ∈ Ring.jacobson R_170 ↔ α_170 x = 0 ∧ ρ_170 x = 0 := by
  have h : (x ∈ Ring.jacobson R_170) = (x ∈ U_170) := by
    rw [← SetLike.mem_coe, R_170_jacobson_eq]
  rw [show (x ∈ Ring.jacobson R_170) ↔ (x ∈ U_170) from h ▸ Iff.rfl, mem_U_170_iff]

theorem eP_mem_jacobson : (c170 0 1 0 0 : R_170) ∈ Ring.jacobson R_170 :=
  (mem_jacobson_iff _).mpr ⟨α_170_c170 .., ρ_170_c170 ..⟩

theorem eS_mem_jacobson : (c170 0 0 0 1 : R_170) ∈ Ring.jacobson R_170 :=
  (mem_jacobson_iff _).mpr ⟨α_170_c170 .., ρ_170_c170 ..⟩

/-- **The socle of `RING_000170` is its Jacobson radical**, the four strictly upper triangular
elements `{c170 0 p 0 s}`.  (`J² = 0` gives `J ⊆ r(J)`; conversely `P·x = ρ(x)·P` and
`S·x = α(x)·S` force any `x ∈ r(J)` to have `α x = ρ x = 0`.) -/
theorem socle_eq_jacobson : Ring.socle R_170 = Ring.jacobson R_170 := by
  have : IsSemiprimaryRing R_170 :=
    P19.isSemiprimaryRing_of_injective P_19_R_170.1 P_19_R_170.2
  rw [socle_eq_rightAnnihilatorIdeal_jacobson R_170]
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · rw [mem_rightAnnihilatorIdeal] at hx
    have h1 := hx _ eP_mem_jacobson
    have h2 := hx _ eS_mem_jacobson
    rw [eP_mul] at h1
    rw [eS_mul] at h2
    rw [mem_jacobson_iff]
    constructor
    · have := congrArg σ_170 h2; simpa using this
    · have := congrArg π_170 h1; simpa using this
  · rw [mem_rightAnnihilatorIdeal]
    intro j hj
    rw [← SetLike.mem_coe, R_170_jacobson_eq] at hj hx
    exact U_170_mul_eq_zero hj hx

/-! ### The left singular ideal (`SUBSET_000006`) -/

theorem eP_ne_zero : (c170 0 1 0 0 : R_170) ≠ 0 := by
  rw [c170_zero, Ne, c170_eq_iff]
  rintro ⟨-, h, -, -⟩
  exact one_ne_zero h

/-! ### The right singular ideal (`SUBSET_000005`) -/

end R_170

open R_170

/-! ## DART's recorded subsets of `RING_000170`

The socle and singular-ideal cells, stated at the top level (their proofs live in the `R_170`
namespace above). -/

/-- **DART's `SUBSET_000008` for `RING_000170`**: the left socle is the strictly upper triangular
subset — it coincides with the Jacobson radical (`R_170.socle_eq_jacobson`). -/
@[dart_ring_fact]
theorem R_170_socle_eq : (Ring.socle R_170 : Set R_170) = U_170 := by
  rw [socle_eq_jacobson]; exact R_170_jacobson_eq

/-- **DART's `SUBSET_000007` for `RING_000170`**: the right socle is again the strictly upper
triangular subset. -/
@[dart_ring_fact]
theorem R_170_socle_op_eq : (Ring.socle R_170ᵐᵒᵖ : Set R_170ᵐᵒᵖ) = op '' U_170 := by
  ext z
  rw [SetLike.mem_coe, mem_socle_congr revEquiv, socle_eq_jacobson, ← SetLike.mem_coe,
    R_170_jacobson_eq]
  exact revEquiv_symm_mem_U_170_iff

/-- **DART's `SUBSET_000003` for `RING_000170`**: the nilpotents are exactly the strictly upper
triangular elements. (`a` and `r` are ring homomorphisms to a field, so they vanish on any
nilpotent; conversely `U_170` is square-zero.) -/
@[dart_ring_fact]
theorem R_170_nilpotents_eq : nilpotents R_170 = U_170 := by
  ext x
  constructor
  · rintro ⟨n, hn⟩
    rw [mem_U_170_iff]
    have ha : α_170 x ^ n = 0 := by rw [← map_pow, hn, map_zero]
    have hr : ρ_170 x ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact ⟨pow_eq_zero_iff'.mp ha |>.1, pow_eq_zero_iff'.mp hr |>.1⟩
  · intro hx
    exact ⟨2, by rw [pow_two]; exact U_170_mul_eq_zero hx hx⟩

/-- **DART's `SUBSET_000004` for `RING_000170`**: the idempotents are the elements with
`a + r = 1` or `p = s = 0`, i.e. the eight elements with `a ≠ r`, together with `0` and `1`. -/
@[dart_ring_fact]
theorem R_170_idempotents_eq :
    idempotents R_170 = {x | ∃ a p r s, x = c170 a p r s ∧ (a + r = 1 ∨ (p = 0 ∧ s = 0))} := by
  ext x
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  simp only [idempotents, Set.mem_ofPred_eq, c170_isIdempotentElem_iff, zmod2_c170_idem_iff]
  constructor
  · intro h; exact ⟨a, p, r, s, rfl, h⟩
  · rintro ⟨a', p', r', s', heq, h⟩
    rw [c170_eq_iff] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    exact h

/-- **DART's `SUBSET_000002` for `RING_000170`**: the units are the elements with `a = r = 1`. -/
@[dart_ring_fact]
theorem R_170_units_eq : units R_170 = {x | ∃ p s, x = c170 1 p 1 s} := by
  ext x
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  simp only [units, Set.mem_ofPred_eq, c170_isUnit_iff]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨p, s, rfl⟩
  · rintro ⟨p', s', heq⟩
    rw [c170_eq_iff] at heq
    exact ⟨heq.1, heq.2.2.1⟩

/-- **DART's `SUBSET_000009` for `RING_000170`**: the zero divisors are the non-units, i.e. the
elements `c170 a p r s` with `a = 0` or `r = 0` (`R_170` is finite). -/
@[dart_ring_fact]
theorem R_170_zeroDivisors_eq : zeroDivisors R_170 = {x | α_170 x = 0 ∨ ρ_170 x = 0} := by
  rw [zeroDivisors_eq_compl_units_of_finite]
  ext x
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  simp only [Set.mem_compl_iff, units, Set.mem_ofPred_eq, c170_isUnit_iff, α_170_c170,
    ρ_170_c170]
  have : ∀ a r : ZMod 2, ¬ (a = 1 ∧ r = 1) ↔ a = 0 ∨ r = 0 := by decide
  exact this _ _

end DartLean
