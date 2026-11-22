module

public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_195.Socle
public import DartLean.Slop.Rings.R_195.P_94
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

namespace DartLean

/-! # DART's `SUBSET_000011` (prime radical) for `RING_000195`, Small's Noetherian non-Ore ring

DART records the prime radical as *"the subset of strictly upper triangular matrices"*, the same
set `J_195` it records for the Jacobson radical and for the nilpotents.

Both inclusions are short:

* `J_195 ≤ primeRadical`.  `J_195` is a two-sided ideal with `J³ = 0`
  (`J_195_mul_mul_eq_zero`), so each of its elements is **strongly nilpotent** at depth `2`:
  `(x r x) r' (x r x) = x · (r x r') · (x r x)` is a product of three elements of `J_195`.
  `mem_of_snil` then puts it in every prime.
* `primeRadical ≤ J_195`.  `J_195` is the intersection of the kernels of the four diagonal
  surjections `πa, πw : R ↠ ℤ` and `πu, πz : R ↠ 𝔽₂`.  Each target is a domain, so each kernel
  is a prime two-sided ideal (`isPrimeIdeal_ker`), and the prime radical lies in all four.

Note this cannot be run through "nil ⟹ prime radical": a nil ideal need only lie in the *upper*
nilradical.  What is used is nilpotence of `J_195`, not nilness. -/

/-- Every element of `J_195` is strongly nilpotent at depth `2`. -/
theorem snil_two_of_mem_J_195 {x : R_195} (hx : x ∈ J_195) : SNil x 2 := by
  intro r r'
  change (x * r * x) * r' * (x * r * x) = 0
  have h1 : x * r * x ∈ J_195 := J_195_mul_mem_left (x * r) hx
  have h2 : r * x * r' ∈ J_195 := J_195_mul_mem_right r' (J_195_mul_mem_left r hx)
  have key : x * (r * x * r') * (x * r * x) = 0 := J_195_mul_mul_eq_zero hx h2 h1
  calc (x * r * x) * r' * (x * r * x)
      = x * (r * x * r') * (x * r * x) := by noncomm_ring
    _ = 0 := key

/-- **DART's `SUBSET_000011` for `RING_000195`**: the prime radical is the set of strictly upper
triangular elements. -/
@[dart_ring_fact]
theorem R_195_primeRadical_eq : (primeRadical R_195 : Set R_195) = J_195 := by
  ext x
  simp only [SetLike.mem_coe]
  constructor
  · intro hx
    rw [mem_J_195_iff]
    have ha := mem_primeRadical.mp hx _ (isPrimeIdeal_ker πa)
    have hw := mem_primeRadical.mp hx _ (isPrimeIdeal_ker πw)
    have hu := mem_primeRadical.mp hx _ (isPrimeIdeal_ker πu)
    have hz := mem_primeRadical.mp hx _ (isPrimeIdeal_ker πz)
    exact ⟨(TwoSidedIdeal.mem_ker (f := πa)).mp ha, (TwoSidedIdeal.mem_ker (f := πu)).mp hu,
      (TwoSidedIdeal.mem_ker (f := πw)).mp hw, (TwoSidedIdeal.mem_ker (f := πz)).mp hz⟩
  · intro hx
    exact mem_primeRadical.mpr fun P hP => mem_of_snil hP 2 x (snil_two_of_mem_J_195 hx)

/-- **`SUBSET_000001` for `RING_000195`**: the Jacobson radical is the set of strictly
upper triangular elements.

`⊇`: such an `x` has `(y x t)³ = 0`, so `1 + y x t` is a unit with inverse
`1 - yxt + (yxt)²`.  `⊆`: the four surjections `πa, πw : R ↠ ℤ` and `πu, πz : R ↠ 𝔽₂` land in
semiprimitive rings (`jacobson_int_eq_bot`, `jacobson_eq_bot_of_divisionRing`). -/
@[dart_ring_fact]
theorem R_195_jacobson_eq : (Ring.jacobson R_195 : Set R_195) = J_195 := by
  ext x
  simp only [SetLike.mem_coe]
  constructor
  · intro hx
    rw [mem_jacobson_iff_isUnit] at hx
    rw [mem_J_195_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hj : πa x ∈ Ring.jacobson ℤ := by
        rw [mem_jacobson_iff_isUnit]
        intro Y Z
        obtain ⟨y, rfl⟩ := πa_surjective Y
        obtain ⟨t, rfl⟩ := πa_surjective Z
        simpa using (hx y t).map πa
      rw [jacobson_int_eq_bot] at hj; simpa using hj
    · have hj : πu x ∈ Ring.jacobson (ZMod 2) := by
        rw [mem_jacobson_iff_isUnit]
        intro Y Z
        obtain ⟨y, rfl⟩ := πu_surjective Y
        obtain ⟨t, rfl⟩ := πu_surjective Z
        simpa using (hx y t).map πu
      rw [jacobson_eq_bot_of_divisionRing] at hj; simpa using hj
    · have hj : πw x ∈ Ring.jacobson ℤ := by
        rw [mem_jacobson_iff_isUnit]
        intro Y Z
        obtain ⟨y, rfl⟩ := πw_surjective Y
        obtain ⟨t, rfl⟩ := πw_surjective Z
        simpa using (hx y t).map πw
      rw [jacobson_int_eq_bot] at hj; simpa using hj
    · have hj : πz x ∈ Ring.jacobson (ZMod 2) := by
        rw [mem_jacobson_iff_isUnit]
        intro Y Z
        obtain ⟨y, rfl⟩ := πz_surjective Y
        obtain ⟨t, rfl⟩ := πz_surjective Z
        simpa using (hx y t).map πz
      rw [jacobson_eq_bot_of_divisionRing] at hj; simpa using hj
  · intro hx
    rw [mem_jacobson_iff_isUnit]
    intro y t
    have hmem : y * x * t ∈ J_195 := J_195_mul_mem_right t (J_195_mul_mem_left y hx)
    have h0 : (y * x * t) * (y * x * t) * (y * x * t) = 0 :=
      J_195_mul_mul_eq_zero hmem hmem hmem
    set n := y * x * t with hn
    refine ⟨⟨1 + n, 1 - n + n * n, ?_, ?_⟩, rfl⟩
    · have : (1 + n) * (1 - n + n * n) = 1 + n * n * n := by noncomm_ring
      rw [this, h0, add_zero]
    · have : (1 - n + n * n) * (1 + n) = 1 + n * n * n := by noncomm_ring
      rw [this, h0, add_zero]

/-- **`SUBSET_000003` for `RING_000195`**: the nilpotents are the set of strictly upper
triangular elements.  The four diagonal quotients land in the reduced rings `ℤ` and `𝔽₂`, so a
nilpotent element is strictly upper triangular; conversely `J³ = 0`. -/
@[dart_ring_fact]
theorem R_195_nilpotents_eq : nilpotents R_195 = J_195 := by
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    rw [mem_J_195_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact IsReduced.eq_zero _ ⟨n, by rw [← map_pow, hn, map_zero]⟩
    · exact IsReduced.eq_zero _ ⟨n, by rw [← map_pow, hn, map_zero]⟩
    · exact IsReduced.eq_zero _ ⟨n, by rw [← map_pow, hn, map_zero]⟩
    · exact IsReduced.eq_zero _ ⟨n, by rw [← map_pow, hn, map_zero]⟩
  · exact J_195_isNilpotent

namespace R_195

theorem mem_jacobson_of_mem_J {j : R_195} (hj : j ∈ J_195) : j ∈ Ring.jacobson R_195 := by
  have : j ∈ (Ring.jacobson R_195 : Set R_195) := by rw [R_195_jacobson_eq]; exact hj
  exact this

/-! #### The left socle (`SUBSET_000008`) -/

/-- **DART's `SUBSET_000008` for `RING_000195`**: the left socle is the set of matrices supported
on the `(0,1)` and `(0,3)` slots. -/
@[dart_ring_fact]
theorem R_195_socle_eq : (Ring.socle R_195 : Set R_195) = leftSocle_195 := by
  ext x
  simp only [SetLike.mem_coe]
  constructor
  · intro hx
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
    -- the three `ℤ`-slots die because the socle is `2`-torsion
    obtain ⟨ha, hc, hw⟩ := slots_eq_zero_of_two_nsmul (socle_le_torsion hx)
    simp only [πa_e195, sc_e195, πw_e195] at ha hc hw
    subst ha; subst hc; subst hw
    -- `E₀₁ ∈ J(R)` kills `u` and `v`
    have h1 := jacobson_mul_socle_eq_zero
      (mem_jacobson_of_mem_J (show E01 ∈ J_195 from ⟨1, 0, 0, 0, rfl⟩)) hx
    rw [E01, e195_mul] at h1
    simp only [mul_zero, zero_mul, one_mul, add_zero, zero_add, Int.cast_zero] at h1
    rw [e195_eq_zero_iff] at h1
    -- `E₀₃ ∈ J(R)` kills `z`
    have h2 := jacobson_mul_socle_eq_zero
      (mem_jacobson_of_mem_J (show E03 ∈ J_195 from ⟨0, 0, 1, 0, rfl⟩)) hx
    rw [E03, e195_mul] at h2
    simp only [mul_zero, zero_mul, one_mul, add_zero, zero_add, Int.cast_zero] at h2
    rw [e195_eq_zero_iff] at h2
    refine ⟨b, d, ?_⟩
    rw [h1.2.1, h1.2.2.2.1, h2.2.2.2.1]
  · rintro ⟨b, d, rfl⟩
    have hE01 : E01 ∈ Ring.socle R_195 :=
      DartLean.le_socle_of_isAtom isAtom_span_E01 (Ideal.mem_span_singleton_self _)
    have hE03 : E03 ∈ Ring.socle R_195 :=
      DartLean.le_socle_of_isAtom isAtom_span_E03 (Ideal.mem_span_singleton_self _)
    rcases DartLean.SemiArtinianCompletion.zmod2_cases b with rfl | rfl <;> rcases DartLean.SemiArtinianCompletion.zmod2_cases d with rfl | rfl
    · rw [← e195_zero]; exact Submodule.zero_mem _
    · exact (show e195 0 0 0 1 0 0 0 0 = E03 from rfl) ▸ hE03
    · exact (show e195 0 1 0 0 0 0 0 0 = E01 from rfl) ▸ hE01
    · have : e195 0 1 0 1 0 0 0 0 = E01 + E03 := by
        rw [E01, E03, e195_add]; norm_num
      rw [this]
      exact Submodule.add_mem _ hE01 hE03

/-! #### The right socle (`SUBSET_000007`) -/

/-- **DART's `SUBSET_000007` for `RING_000195`**: the right socle is the set of matrices supported
on the `(0,3)`, `(1,3)` and `(3,3)` slots. -/
@[dart_ring_fact]
theorem R_195_socle_op_eq :
    (Ring.socle R_195ᵐᵒᵖ : Set R_195ᵐᵒᵖ) = MulOpposite.op '' rightSocle_195 := by
  ext X
  simp only [SetLike.mem_coe, Set.mem_image]
  constructor
  · intro hX
    obtain ⟨a, b, c, d, u, v, w, z, hxe⟩ := e195_surjective X.unop
    -- `2`-torsion kills the `ℤ`-slots
    have h2 : (2 : ℕ) • X.unop = 0 := by
      have hx : (2 : ℕ) • X = 0 := socle_op_le_torsion hX
      have h := congrArg MulOpposite.unop hx
      rwa [show MulOpposite.unop ((2 : ℕ) • X) = (2 : ℕ) • MulOpposite.unop X from rfl] at h
    obtain ⟨ha, hc, hw⟩ := slots_eq_zero_of_two_nsmul h2
    rw [hxe] at ha hc hw
    simp only [πa_e195, sc_e195, πw_e195] at ha hc hw
    subst ha; subst hc; subst hw
    -- `E₁₃ ∈ J(R)` kills `b` and `u`, read on the right
    have h1 := jacobson_mul_socle_eq_zero
      (j := MulOpposite.op E13)
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr
        (mem_jacobson_of_mem_J (show E13 ∈ J_195 from ⟨0, 0, 0, 1, rfl⟩))) hX
    have h1' : X.unop * E13 = 0 := by
      have := congrArg MulOpposite.unop h1
      simpa using this
    rw [hxe, E13, e195_mul] at h1'
    simp only [mul_zero, mul_one, add_zero, zero_add, Int.cast_zero] at h1'
    rw [e195_eq_zero_iff] at h1'
    refine ⟨X.unop, ⟨d, v, z, ?_⟩, rfl⟩
    rw [hxe, h1'.2.2.2.1, h1'.2.2.2.2.2.1]
  · rintro ⟨x, ⟨d, v, z, rfl⟩, rfl⟩
    have hE03 : MulOpposite.op E03 ∈ Ring.socle R_195ᵐᵒᵖ :=
      DartLean.le_socle_of_isAtom isAtom_span_op_E03 (Ideal.mem_span_singleton_self _)
    have hE13 : MulOpposite.op E13 ∈ Ring.socle R_195ᵐᵒᵖ :=
      DartLean.le_socle_of_isAtom isAtom_span_op_E13 (Ideal.mem_span_singleton_self _)
    have hE44 : MulOpposite.op E44 ∈ Ring.socle R_195ᵐᵒᵖ :=
      DartLean.le_socle_of_isAtom isAtom_span_op_E44 (Ideal.mem_span_singleton_self _)
    have hsum : ∀ d v z : ZMod 2, MulOpposite.op (e195 0 0 0 d 0 v 0 z) ∈ Ring.socle R_195ᵐᵒᵖ := by
      intro d v z
      have key : ∀ (p q : R_195), MulOpposite.op p ∈ Ring.socle R_195ᵐᵒᵖ →
          MulOpposite.op q ∈ Ring.socle R_195ᵐᵒᵖ → MulOpposite.op (p + q) ∈ Ring.socle R_195ᵐᵒᵖ := by
        intro p q hp hq
        have : MulOpposite.op (p + q) = MulOpposite.op p + MulOpposite.op q := rfl
        rw [this]
        exact Submodule.add_mem _ hp hq
      rcases DartLean.SemiArtinianCompletion.zmod2_cases d with rfl | rfl <;> rcases DartLean.SemiArtinianCompletion.zmod2_cases v with rfl | rfl <;>
        rcases DartLean.SemiArtinianCompletion.zmod2_cases z with rfl | rfl
      · rw [← e195_zero]; exact Submodule.zero_mem _
      · exact (show e195 0 0 0 0 0 0 0 1 = E44 from rfl) ▸ hE44
      · exact (show e195 0 0 0 0 0 1 0 0 = E13 from rfl) ▸ hE13
      · have : e195 0 0 0 0 0 1 0 1 = E13 + E44 := by rw [E13, E44, e195_add]; norm_num
        rw [this]; exact key _ _ hE13 hE44
      · exact (show e195 0 0 0 1 0 0 0 0 = E03 from rfl) ▸ hE03
      · have : e195 0 0 0 1 0 0 0 1 = E03 + E44 := by rw [E03, E44, e195_add]; norm_num
        rw [this]; exact key _ _ hE03 hE44
      · have : e195 0 0 0 1 0 1 0 0 = E03 + E13 := by rw [E03, E13, e195_add]; norm_num
        rw [this]; exact key _ _ hE03 hE13
      · have : e195 0 0 0 1 0 1 0 1 = E03 + E13 + E44 := by
          rw [E03, E13, E44, e195_add, e195_add]; norm_num
        rw [this]; exact key _ _ (key _ _ hE03 hE13) hE44
    exact hsum d v z

end R_195

/-- The units of `R_195` are the matrices whose diagonal entries `a, u, w, z` are units:
`a, w = ±1` in `ℤ` and `u = z = 1` in `ℤ/2`.  (The diagonal map kills exactly `J_195`.) -/
theorem R_195_mem_units_iff (x : R_195) :
    x ∈ units R_195 ↔ (πa x = 1 ∨ πa x = -1) ∧ πu x = 1 ∧ (πw x = 1 ∨ πw x = -1) ∧ πz x = 1 := by
  change IsUnit (x : ↥S_195) ↔ _
  let f : ↥S_195 →+* (ℤ × ZMod 2) × (ℤ × ZMod 2) := (πa.prod πu).prod (πw.prod πz)
  have hf : Function.Surjective f := fun y =>
    ⟨e195 y.1.1 0 0 0 y.1.2 0 y.2.1 y.2.2, by simp [f]⟩
  have hker : ∀ y, f y = 0 → y ∈ Ring.jacobson (↥S_195) := fun y hy => by
    have h : y ∈ (Ring.jacobson R_195 : Set R_195) := by
      rw [R_195_jacobson_eq, mem_J_195_iff]
      simp only [f, Prod.ext_iff, RingHom.prod_apply, Prod.fst_zero, Prod.snd_zero] at hy
      exact ⟨hy.1.1, hy.1.2, hy.2.1, hy.2.2⟩
    exact h
  rw [isUnit_iff_isUnit_map_of_ker_le_jacobson f hf hker]
  simp only [f, RingHom.prod_apply, Prod.isUnit_iff, Int.isUnit_iff]
  have key : ∀ a : ZMod 2, IsUnit a ↔ a = 1 := by decide
  rw [key, key]
  tauto

/-- `units R_195` as a set (`R_195_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_195_units_eq :
    (units R_195 : Set R_195) =
      {x : R_195 | (πa x = 1 ∨ πa x = -1) ∧ πu x = 1 ∧ (πw x = 1 ∨ πw x = -1) ∧ πz x = 1} :=
  Set.ext fun y => R_195_mem_units_iff (x := y)

namespace R_195

/-- **Sufficiency of the regularity criterion, general case**: `e195 a b c d 1 v w 1` with `a` odd
and `w ≠ 0` is a two-sided non-zero-divisor, whatever `b, c, d, v`. -/
theorem mem_nonZeroDivisors_of_params {a c w : ℤ} {b d v : ZMod 2} (ha : (a : ZMod 2) = 1)
    (hw : w ≠ 0) : e195 a b c d 1 v w 1 ∈ nonZeroDivisors R_195 := by
  have hane : a ≠ 0 := by rintro rfl; simp at ha
  refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    rw [e195_mul, ha, e195_eq_zero_iff] at hy
    obtain ⟨hA, hB, hC, hD, hU, hV, hW, hZ⟩ := hy
    simp only [one_mul] at hU hZ
    have ha' : a' = 0 := (mul_eq_zero.mp hA).resolve_left hane
    have hw' : w' = 0 := (mul_eq_zero.mp hW).resolve_left hw
    subst hU hZ hw'
    simp only [one_mul, mul_zero, add_zero] at hB hV hC
    subst hB hV
    simp only [mul_zero, add_zero, one_mul] at hD hC
    have hc' : c' = 0 := (mul_eq_zero.mp hC).resolve_left hane
    exact e195_eq_zero_iff.mpr ⟨ha', rfl, hc', hD, rfl, rfl, rfl, rfl⟩
  · obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    rw [e195_mul, e195_eq_zero_iff] at hy
    obtain ⟨hA, hB, hC, hD, hU, hV, hW, hZ⟩ := hy
    simp only [mul_one] at hU hZ
    have ha' : a' = 0 := (mul_eq_zero.mp hA).resolve_right hane
    have hw' : w' = 0 := (mul_eq_zero.mp hW).resolve_right hw
    subst ha' hU hZ hw'
    simp only [Int.cast_zero, zero_mul, zero_add, mul_one] at hB hC hD hV
    subst hB hV
    simp only [zero_mul, zero_add] at hD hC
    have hc' : c' = 0 := (mul_eq_zero.mp hC).resolve_right hw
    exact e195_eq_zero_iff.mpr ⟨rfl, rfl, hc', hD, rfl, rfl, rfl, rfl⟩

end R_195

open R_195 in
/-- **Zero divisors** of `R_195`: an element `e195 a b c d u v w z` is a two-sided non-zero-divisor
exactly when `a` is odd, `w ≠ 0` and `u = z = 1`; so the zero divisors are the elements with `a`
even, `w = 0`, `u = 0` or `z = 0`. -/
theorem R_195_mem_zeroDivisors_iff (x : R_195) :
    x ∈ zeroDivisors R_195 ↔ (πa x : ZMod 2) = 0 ∨ πw x = 0 ∨ πu x = 0 ∨ πz x = 0 := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
  simp only [zeroDivisors, Set.mem_ofPred_eq, πa_e195, πw_e195, πu_e195, πz_e195]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hw, hu, hz⟩ := hcon
    have ha1 : (a : ZMod 2) = 1 := (DartLean.SemiArtinianCompletion.zmod2_cases _).resolve_left ha
    have hu1 : u = 1 := (DartLean.SemiArtinianCompletion.zmod2_cases _).resolve_left hu
    have hz1 : z = 1 := (DartLean.SemiArtinianCompletion.zmod2_cases _).resolve_left hz
    subst hu1 hz1
    exact h (mem_nonZeroDivisors_of_params ha1 hw)
  · intro h hreg
    have ha := castA_eq_one_of_isRegular hreg
    have hw := w_ne_zero_of_isRegular hreg
    have hu := u_eq_one_of_isRegular hreg ha
    have hz := z_eq_one_of_isRegular hreg ha hu
    rcases h with h | h | h | h
    · rw [ha] at h; exact one_ne_zero h
    · exact hw h
    · rw [hu] at h; exact one_ne_zero h
    · rw [hz] at h; exact one_ne_zero h

open R_195 in
/-- `zeroDivisors R_195` as a set (`R_195_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_195_zeroDivisors_eq :
    (zeroDivisors R_195 : Set R_195) =
      {x : R_195 | (πa x : ZMod 2) = 0 ∨ πw x = 0 ∨ πu x = 0 ∨ πz x = 0} :=
  Set.ext fun y => R_195_mem_zeroDivisors_iff (x := y)

open R_195 in
/-- **Idempotents** of `R_195`, in the eight coordinates: `a, w ∈ {0, 1}` and the off-diagonal
entries satisfy `c(a + w - 1) = 0`, `b(a + u + 1) = 0`, `v(u + z + 1) = 0` and
`d(a + z + 1) = b v` (the last three in `ℤ/2`). -/
theorem R_195_mem_idempotents_iff (x : R_195) :
    x ∈ idempotents R_195 ↔
      (πa x = 0 ∨ πa x = 1) ∧ (πw x = 0 ∨ πw x = 1) ∧ sc x * (πa x + πw x - 1) = 0 ∧
        sb x * ((πa x : ZMod 2) + πu x + 1) = 0 ∧ sv x * (πu x + πz x + 1) = 0 ∧
        sd x * ((πa x : ZMod 2) + πz x + 1) = sb x * sv x := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
  simp only [idempotents, Set.mem_ofPred_eq, IsIdempotentElem,
    πa_e195, πw_e195, πu_e195, πz_e195, sb_e195, sc_e195, sd_e195, sv_e195]
  rw [e195_mul, DartLean.R_195.e195_inj_iff_basics]
  have hZ : ∀ t : ℤ, t * t = t ↔ t = 0 ∨ t = 1 := fun t => by
    constructor
    · intro h
      have : t * (t - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> norm_num
  have hb : ∀ α b u : ZMod 2, α * b + b * u = b ↔ b * (α + u + 1) = 0 := by decide
  have hv : ∀ u v z : ZMod 2, u * v + v * z = v ↔ v * (u + z + 1) = 0 := by decide
  have hd : ∀ α b d v z : ZMod 2, α * d + b * v + d * z = d ↔ d * (α + z + 1) = b * v := by
    decide
  have hu : ∀ u : ZMod 2, u * u = u := by decide
  rw [hZ, hZ, hb, hv, hd]
  simp only [hu, true_and, and_true]
  constructor
  · rintro ⟨ha, hb', hc, hd', hv', hw⟩
    exact ⟨ha, hw, by linear_combination hc, hb', hv', hd'⟩
  · rintro ⟨ha, hw, hc, hb', hv', hd'⟩
    exact ⟨ha, hb', by linear_combination hc, hd', hv', hw⟩

open R_195 in
/-- `idempotents R_195` as a set (`R_195_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_195_idempotents_eq :
    (idempotents R_195 : Set R_195) =
      {x : R_195 | (πa x = 0 ∨ πa x = 1) ∧ (πw x = 0 ∨ πw x = 1) ∧ sc x * (πa x + πw x - 1) = 0 ∧ sb
        x * ((πa x : ZMod 2) + πu x + 1) = 0 ∧ sv x * (πu x + πz x + 1) = 0 ∧ sd x *
        ((πa x : ZMod 2) + πz x + 1) = sb x * sv x} :=
  Set.ext fun y => R_195_mem_idempotents_iff (x := y)

/-! # The left singular ideal of `RING_000195` (`SUB_6`)

`Z(_R R)` is the left socle `{[[0, b, 0, d], 0, 0, 0]}` (`leftSocle_195`).

* `⊆`: an essential left ideal meets each of the left ideals `R e` generated by the diagonal
  matrix units `e` (columns `0, 1, 2, 3` of `R`); reading off the products column by column kills
  the slots `a, c` (column `0`), `w` (column `2`), `u, v` (column `1`) and `z` (column `3`).
* `⊇`: `y · x` for `x` in the socle only sees `a' mod 2`, so `l(x)` contains `y` itself when
  `a'` is even and `2y ≠ 0` otherwise. -/

open R_195

namespace R_195

theorem exists_mul_ne_zero_of_isEssential {x : R_195}
    (hx : IsEssential (leftAnnihilator {x})) {g : R_195} (hg : g ≠ 0) :
    ∃ r : R_195, r * g ≠ 0 ∧ r * g * x = 0 := by
  have hK : (Ideal.span {g} : Ideal R_195) ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨y, ⟨hyl, hyK⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx _ hK)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hyK
  exact ⟨r, hy0, mem_leftAnnihilator_singleton.mp hyl⟩

end R_195

open R_195 R_195 in
/-- **`SUB_6` (left singular ideal) for `RING_000195`**: the left socle `[[0, ℤ/2, 0, ℤ/2], …]`. -/
@[dart_ring_fact]
theorem R_195_singularIdeal_eq : (singularIdeal R_195 : Set R_195) = leftSocle_195 := by
  ext x
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
  simp only [SetLike.mem_coe, mem_singularIdeal]
  constructor
  · intro hx
    -- column `0`: kills `a` and `c`
    obtain ⟨r, hr0, hr⟩ := exists_mul_ne_zero_of_isEssential hx
      (g := e195 1 0 0 0 0 0 0 0) (by rw [Ne, e195_eq_zero_iff]; simp)
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective r
    rw [e195_mul] at hr0 hr
    rw [e195_mul] at hr
    simp only [mul_one, mul_zero, zero_mul, add_zero] at hr0 hr
    rw [Ne, e195_eq_zero_iff] at hr0
    rw [e195_eq_zero_iff] at hr
    have ha' : a' ≠ 0 := fun h => hr0 ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have ha : a = 0 := (mul_eq_zero.mp hr.1).resolve_left ha'
    have hc : c = 0 := (mul_eq_zero.mp hr.2.2.1).resolve_left ha'
    subst ha hc
    -- column `2`: kills `w`
    obtain ⟨r, hr0, hr⟩ := exists_mul_ne_zero_of_isEssential hx
      (g := e195 0 0 0 0 0 0 1 0) (by rw [Ne, e195_eq_zero_iff]; simp)
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective r
    rw [e195_mul, e195_mul] at hr
    rw [e195_mul] at hr0
    simp only [mul_one, mul_zero, add_zero, zero_add, Int.cast_zero, zero_mul] at hr0 hr
    rw [Ne, e195_eq_zero_iff] at hr0
    rw [e195_eq_zero_iff] at hr
    have hw : w = 0 := by
      by_contra hw
      refine hr0 ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩
      · exact (mul_eq_zero.mp hr.2.2.1).resolve_right hw
      · exact (mul_eq_zero.mp hr.2.2.2.2.2.2.1).resolve_right hw
    subst hw
    -- column `1`: kills `u` and `v`
    obtain ⟨r, hr0, hr⟩ := exists_mul_ne_zero_of_isEssential hx
      (g := e195 0 0 0 0 1 0 0 0) (by rw [Ne, e195_eq_zero_iff]; simp)
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective r
    rw [e195_mul, e195_mul] at hr
    rw [e195_mul] at hr0
    simp only [mul_one, mul_zero, add_zero, zero_add, Int.cast_zero, zero_mul] at hr0 hr
    rw [Ne, e195_eq_zero_iff] at hr0
    rw [e195_eq_zero_iff] at hr
    have huv : u = 0 ∧ v = 0 := by
      by_cases hb' : b' = 0
      · have hu' : u' ≠ 0 := fun h => hr0 ⟨rfl, hb', rfl, rfl, h, rfl, rfl, rfl⟩
        rw [DartLean.NielsenACCP.zmod2_eq_one hu'] at hr
        simp only [one_mul] at hr
        exact ⟨hr.2.2.2.2.1, by simpa using hr.2.2.2.2.2.1⟩
      · rw [DartLean.NielsenACCP.zmod2_eq_one hb'] at hr
        simp only [one_mul] at hr
        exact ⟨by simpa using hr.2.1, by simpa using hr.2.2.2.1⟩
    obtain ⟨rfl, rfl⟩ := huv
    -- column `3`: kills `z`
    obtain ⟨r, hr0, hr⟩ := exists_mul_ne_zero_of_isEssential hx
      (g := e195 0 0 0 0 0 0 0 1) (by rw [Ne, e195_eq_zero_iff]; simp)
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective r
    rw [e195_mul, e195_mul] at hr
    rw [e195_mul] at hr0
    simp only [mul_one, mul_zero, add_zero, zero_add, Int.cast_zero, zero_mul] at hr0 hr
    rw [Ne, e195_eq_zero_iff] at hr0
    rw [e195_eq_zero_iff] at hr
    have hz : z = 0 := by
      by_contra hz
      rw [DartLean.NielsenACCP.zmod2_eq_one hz] at hr
      simp only [mul_one] at hr
      exact hr0 ⟨rfl, rfl, rfl, hr.2.2.2.1, rfl, hr.2.2.2.2.2.1, rfl, hr.2.2.2.2.2.2.2⟩
    subst hz
    exact ⟨b, d, rfl⟩
  · rintro ⟨b', d', hx⟩
    have ha : a = 0 := by simpa using congrArg πa hx
    have hc : c = 0 := by simpa using congrArg sc hx
    have hu : u = 0 := by simpa using congrArg πu hx
    have hv : v = 0 := by simpa using congrArg sv hx
    have hw : w = 0 := by simpa using congrArg πw hx
    have hz : z = 0 := by simpa using congrArg πz hx
    subst ha hc hu hv hw hz
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := rfl
    refine isEssential_of_forall_exists_smul fun y hy => ?_
    obtain ⟨a', b'', c', d'', u', v', w', z', rfl⟩ := e195_surjective y
    by_cases ha' : ((a' : ℤ) : ZMod 2) = 0
    · refine ⟨1, by rwa [one_smul], ?_⟩
      rw [one_smul, mem_leftAnnihilator_singleton, e195_mul, ha']
      simp only [mul_zero, zero_mul, add_zero]
      exact e195_zero.symm
    · have ha0 : a' ≠ 0 := fun h => ha' (by rw [h, Int.cast_zero])
      have hprod : e195 2 0 0 0 0 0 2 0 * e195 a' b'' c' d'' u' v' w' z' =
          e195 (2 * a') 0 (2 * c') 0 0 0 (2 * w') 0 := by
        rw [e195_mul, h2]
        simp
      refine ⟨e195 2 0 0 0 0 0 2 0, ?_, ?_⟩
      · rw [smul_eq_mul, hprod, Ne, e195_eq_zero_iff]
        exact fun h => ha0 ((mul_eq_zero.mp h.1).resolve_left two_ne_zero)
      · rw [smul_eq_mul, hprod, mem_leftAnnihilator_singleton, e195_mul]
        have h2' : (2 : ZMod 2) = 0 := rfl
        simp only [mul_zero, zero_mul, add_zero, Int.cast_mul, Int.cast_ofNat, h2']
        exact e195_zero.symm

end DartLean
