module

public import DartLean.Slop.Modules.ColonCoherence
public import DartLean.Slop.Rings.R_63.RegularLocus
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Rings.R_63.Def

@[expose] public section

universe u

open TrivSqZeroExt

namespace DartLean

/-! # `RING_000063` is coherent (`PROP_000087`)

By Glaz's colon criterion (`ColonCoherence.coherent_of_fg_colon`) it suffices that `(I : a)` is
finitely generated for every finitely generated ideal `I` of `T = ℤ ⋉ E`, `E = ℤ(2^∞)`.

* **An ideal `J` containing some `x` with `x.fst ≠ 0` is principal**: if `J.fst = dℤ` (`d ≠ 0`,
  attained by `y₀ ∈ J`) then `J = R y₀`, since `E` is divisible and `(0, d u) = y₀ (0, u)`.
* **An ideal inside `K_c = {(0, m) : c m = 0}` (`c ≠ 0`) is finite**, as `E[c]` lies in the finite
  cyclic group `ℤ e_{|c|}` (`e_j = 1/2ʲ`).

If `I` has an element of nonzero first coordinate, so does `(I : a) ⊇ I`.  Otherwise the
generators of `I` are killed by some `2ᴺ`; then `(I : a) ∋ (2ᴹ, 0)` if `a.fst = 0`
(`2ᴹ a.snd = 0`), and `(I : a) ⊆ K_{2ᴺ a.fst}` if `a.fst ≠ 0`. -/

namespace R_63

open R_63 (T snd_mul' exists_two_pow_smul_eq_zero)

/-- `e_k = 1/2ᵏ` in the universe-`u` copy of `ℤ(2^∞)`. -/
def eU (k : ℕ) : Pru2.PruferTwo.{u} := ULift.up (Pru2.e k)

theorem zsmul_eU (z : ℤ) (k : ℕ) : z • eU.{u} k = ULift.up (z • Pru2.e k) :=
  Pru2.PruferTwo.equivPru.injective (by rw [map_zsmul]; rfl)

theorem two_pow_smul_eU_self (k : ℕ) : ((2 : ℤ) ^ k) • eU.{u} k = 0 :=
  Pru2.PruferTwo.equivPru.injective (by
    rw [map_zsmul, map_zero]; exact Pru2.two_pow_smul_e_self k)

/-- `z • e_k = 0` forces `2ᵏ ∣ z`. -/
theorem two_pow_dvd_of_zsmul_e_eq_zero {z : ℤ} {k : ℕ} (h : z • Pru2.e k = 0) :
    (2 : ℤ) ^ k ∣ z := by
  rw [Pru2.e, Pru2.mk_smul, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨b, hb, a, hab⟩ := h
  have h1 : (2 : ℤ) ^ k ∣ b * z := ⟨a, by
    have h2 : ((2 : ℚ) ^ k) ≠ 0 := pow_ne_zero _ two_ne_zero
    have : (b : ℚ) * z = (2 : ℚ) ^ k * a := by
      rw [← hab]; field_simp
    exact_mod_cast this⟩
  exact (Pru2.isCoprime_two_pow_of_odd hb k).symm.dvd_of_dvd_mul_left h1

/-- **`E[c]` lies in the finite cyclic group `ℤ e_{|c|}`**, with a coefficient `< 2^{|c|}`. -/
theorem exists_eq_of_zsmul_eq_zero {c : ℤ} (hc : c ≠ 0) {m : Pru2.PruferTwo.{u}}
    (hm : c • m = 0) :
    ∃ n ∈ Finset.Ico (0 : ℤ) (2 ^ c.natAbs), m = n • eU.{u} c.natAbs := by
  have hcop : ∃ z : ℤ, m = z • eU.{u} c.natAbs := by
    rcases Pru2.PruferTwo.cyclic_comparable m (eU c.natAbs) with ⟨n, hn⟩ | ⟨n, hn⟩
    · exfalso
      have h0 : c • Pru2.e c.natAbs = 0 := by
        have := congrArg ULift.down (show c • eU.{u} c.natAbs = 0 by
          rw [← hn, smul_comm, hm, smul_zero])
        rwa [zsmul_eU] at this
      have hdvd' := two_pow_dvd_of_zsmul_e_eq_zero h0
      have := Int.le_of_dvd (abs_pos.mpr hc) ((dvd_abs _ _).mpr hdvd')
      have h3 : (c.natAbs : ℤ) < 2 ^ c.natAbs := by exact_mod_cast Nat.lt_two_pow_self
      rw [Int.abs_eq_natAbs] at this
      omega
    · exact ⟨n, hn.symm⟩
  obtain ⟨z, rfl⟩ := hcop
  have hpos : (0 : ℤ) < 2 ^ c.natAbs := by positivity
  refine ⟨z % (2 ^ c.natAbs), ?_, ?_⟩
  · rw [Finset.mem_Ico]
    exact ⟨Int.emod_nonneg z hpos.ne', Int.emod_lt_of_pos z hpos⟩
  · conv_lhs => rw [← Int.emod_add_ediv_mul z (2 ^ c.natAbs)]
    rw [add_smul, mul_smul, two_pow_smul_eU_self, smul_zero, add_zero]

/-- `K_c = {(0, m) : c m = 0}`. -/
noncomputable def K (c : ℤ) : Ideal T.{u} where
  carrier := {x | x.fst = 0 ∧ c • x.snd = 0}
  add_mem' := by
    rintro x y ⟨hx0, hx⟩ ⟨hy0, hy⟩
    refine ⟨by rw [fst_add, hx0, hy0, add_zero], ?_⟩
    rw [snd_add, smul_add, hx, hy, add_zero]
  zero_mem' := ⟨fst_zero, by rw [snd_zero, smul_zero]⟩
  smul_mem' := by
    rintro r x ⟨hx0, hx⟩
    refine ⟨by rw [smul_eq_mul, fst_mul, hx0, mul_zero], ?_⟩
    rw [smul_eq_mul, snd_mul', hx0, zero_smul, add_zero, smul_comm, hx, smul_zero]

theorem mem_K {c : ℤ} {x : T.{u}} : x ∈ K c ↔ x.fst = 0 ∧ c • x.snd = 0 := Iff.rfl

theorem K_mono {c d : ℤ} (h : c ∣ d) : K.{u} c ≤ K d := by
  rintro x ⟨hx0, hx⟩
  obtain ⟨e, rfl⟩ := h
  exact ⟨hx0, by rw [mul_comm, mul_smul, hx, smul_zero]⟩

/-- `K_c` is finite for `c ≠ 0`, so every ideal inside it is finitely generated. -/
theorem fg_of_le_K {c : ℤ} (hc : c ≠ 0) {J : Ideal T.{u}} (hJ : J ≤ K c) : J.FG := by
  have hfin : (K.{u} c : Set T.{u}).Finite := by
    refine ((Finset.Ico (0 : ℤ) (2 ^ c.natAbs)).finite_toSet.image
      (fun n : ℤ => (inr (n • eU.{u} c.natAbs) : T.{u}))).subset ?_
    rintro x ⟨hx0, hx⟩
    obtain ⟨n, hn, hxn⟩ := exists_eq_of_zsmul_eq_zero hc hx
    refine ⟨n, hn, ?_⟩
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_inr, hx0]
    · rw [snd_inr, hxn]
  refine ⟨(hfin.subset hJ).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  exact Submodule.span_eq J

/-- **An ideal with an element of nonzero first coordinate is principal.** -/
theorem fg_of_exists_fst_ne_zero {J : Ideal T.{u}} {x : T.{u}} (hxJ : x ∈ J) (hx : x.fst ≠ 0) :
    J.FG := by
  set Jf : Ideal ℤ := J.map R_63.π with hJf
  set d : ℤ := Submodule.IsPrincipal.generator Jf with hd
  have hJfd : Jf = Ideal.span {d} := (Ideal.span_singleton_generator Jf).symm
  have hsurj : Function.Surjective R_63.π.{u} := NilKernel.trivFst_surjective
  have hmem : ∀ y ∈ J, d ∣ y.fst := fun y hy => by
    have : R_63.π y ∈ Jf := Ideal.mem_map_of_mem _ hy
    rwa [hJfd, Ideal.mem_span_singleton] at this
  obtain ⟨y₀, hy₀J, hy₀⟩ : ∃ y₀ ∈ J, R_63.π y₀ = d := by
    have : d ∈ Jf := by rw [hJfd]; exact Ideal.mem_span_singleton_self d
    exact (Ideal.mem_map_iff_of_surjective _ hsurj).mp this
  change y₀.fst = d at hy₀
  have hd0 : d ≠ 0 := fun h => hx (zero_dvd_iff.mp (h ▸ hmem x hxJ))
  refine ⟨{y₀}, le_antisymm ?_ ?_⟩
  · rw [Finset.coe_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact hy₀J
  · intro y hy
    rw [Finset.coe_singleton, Ideal.mem_span_singleton']
    obtain ⟨k, hk⟩ := hmem y hy
    obtain ⟨u, hu⟩ := Pru2.PruferTwo.divisible d hd0 (y - inl k * y₀).snd
    refine ⟨inl k + inr u, ?_⟩
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_mul, fst_add, fst_inl, fst_inr, add_zero, hy₀, hk, mul_comm]
    · rw [snd_sub, snd_mul', fst_inl, snd_inl, smul_zero, add_zero] at hu
      rw [snd_mul', fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, hy₀,
        hu]
      abel

/-- Every element of a finitely generated ideal inside `0 ⋉ E` is killed by one power of `2`. -/
theorem exists_le_K {I : Ideal T.{u}} (hI : I.FG) (h0 : ∀ x ∈ I, x.fst = 0) :
    ∃ N : ℕ, I ≤ K ((2 : ℤ) ^ N) := by
  classical
  obtain ⟨G, hG⟩ := hI
  choose! Ng hNg using fun g : T.{u} => exists_two_pow_smul_eq_zero g.snd
  refine ⟨G.sup Ng, ?_⟩
  rw [← hG, Ideal.span_le]
  intro g hg
  refine K_mono (pow_dvd_pow 2 (Finset.le_sup hg)) ⟨h0 g (hG ▸ Ideal.subset_span hg), hNg g⟩

/-- **Colon ideals of finitely generated ideals are finitely generated.** -/
theorem fg_colon (I : Ideal T.{u}) (hI : I.FG) (a : T.{u}) : (I.colon {a}).FG := by
  by_cases hex : ∃ x ∈ I, x.fst ≠ 0
  · obtain ⟨x, hxI, hx⟩ := hex
    refine fg_of_exists_fst_ne_zero (x := x) ?_ hx
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact I.mul_mem_right _ hxI
  · push Not at hex
    obtain ⟨N, hIN⟩ := exists_le_K hI hex
    by_cases ha : a.fst = 0
    · obtain ⟨M, hM⟩ := exists_two_pow_smul_eq_zero a.snd
      refine fg_of_exists_fst_ne_zero (x := inl ((2 : ℤ) ^ M)) ?_ (by
        rw [fst_inl]; positivity)
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      have : (inl ((2 : ℤ) ^ M) : T.{u}) * a = 0 := by
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [fst_mul, fst_inl, ha, mul_zero, fst_zero]
        · rw [snd_mul', fst_inl, snd_inl, ha, hM, zero_smul, add_zero, snd_zero]
      rw [this]
      exact I.zero_mem
    · refine fg_of_le_K (c := (2 : ℤ) ^ N * a.fst) (mul_ne_zero (by positivity) ha)
        fun r hr => ?_
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr
      obtain ⟨hra0, hra⟩ := mem_K.mp (hIN hr)
      rw [fst_mul] at hra0
      have hr0 : r.fst = 0 := (mul_eq_zero.mp hra0).resolve_right ha
      refine ⟨hr0, ?_⟩
      rw [snd_mul', hr0, zero_smul, zero_add] at hra
      rw [mul_smul]
      exact hra

end R_63

/-- **`RING_000063` is (left) coherent** (`PROP_000087`): Glaz's colon criterion. -/
@[dart_ring_property]
theorem P_87_left_R_63 : P_87.left R_63.{u} :=
  ColonCoherence.coherent_of_fg_colon (R := R_63.T.{u}) R_63.fg_colon

end DartLean
