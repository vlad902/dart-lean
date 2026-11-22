module

public import DartLean.Slop.Rings.R_188.P_74
public import DartLean.Slop.Rings.R_188.MaxQuotient
public import DartLean.Slop.RingProperties.P_7.Def

@[expose] public section

namespace DartLean

/-! # `RING_000188` is not Baer (`PROP_000007`)

Conditional-expectation argument.

Write `ηᵢ = ½(1 + a_{iλ₀}) ∈ ℚA`, `zₙ = ∏_{i<n} ηᵢ`, `xₙ = zₙ (1 - ηₙ)(1 - ηₙ₊₁)` and
`q_m = ∑_{k<m} x_k + z_m`.  In the commutative ring `ℚA`, `q_m xₙ = xₙ` for all `m, n`
(`R_188.P7.q_mul_x`).  Suppose `l({xₙ}) = ℚG·e` with `e` idempotent and put `g = 1 - e`.  Then
`g xₙ = xₙ` and `q_m g = g`.  The coefficient projection `E : ℚG → ℚA` is a `ℚA`-bimodule map
(`R_188.P7.E_mul_ιA`, `R_188.P7.E_ιA_mul`), so `ψ = E g ∈ ℚA` satisfies `ψ xₙ = xₙ` and
`q_m ψ = ψ`.  Evaluate at the characters `ev_c` of `ℚA` (`c : ℕ → Bool` the sign pattern on the
`λ₀`-coordinates): `ψ` only sees coordinates `< M`.  With `c` = "`-` exactly at `M, M+1`",
`ev_c(x_M) = 1` forces `ev_c ψ = 1`; with `c'` = "`-` exactly at `M`" (same below `M`),
`ev_{c'}(q_{M+1}) = 0` forces `ev_{c'} ψ = 0` — but `ev_{c'} ψ = ev_c ψ`. -/

namespace R_188.P7

/-! ## Algebra of commuting idempotents -/

section Alg

variable {S : Type*} [CommRing S] (η : ℕ → S)

/-- `zₙ = ∏_{i<n} ηᵢ`. -/
def z (n : ℕ) : S := ∏ i ∈ Finset.range n, η i

/-- `xₙ = zₙ (1 - ηₙ)(1 - ηₙ₊₁)`. -/
def x (n : ℕ) : S := z η n * (1 - η n) * (1 - η (n + 1))

/-- `q_m = ∑_{k<m} x_k + z_m`. -/
def q (m : ℕ) : S := ∑ k ∈ Finset.range m, x η k + z η m

variable {η} (hη : ∀ i, η i * η i = η i)
include hη

theorem one_sub_idem (i : ℕ) : (1 - η i) * (1 - η i) = 1 - η i := by
  linear_combination hη i

theorem z_mul_z_of_le {a b : ℕ} (hab : a ≤ b) : z η a * z η b = z η b := by
  have hs : Finset.range b = Finset.range a ∪ (Finset.range b \ Finset.range a) := by
    rw [Finset.union_sdiff_of_subset (Finset.range_subset_range.mpr hab)]
  have hd : Disjoint (Finset.range a) (Finset.range b \ Finset.range a) := Finset.disjoint_sdiff
  rw [z, z, hs, Finset.prod_union hd, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => hη i

theorem z_mul_one_sub {k n : ℕ} (hkn : k < n) : z η n * (1 - η k) = 0 := by
  rw [z, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hkn)]
  linear_combination (-(∏ i ∈ (Finset.range n).erase k, η i)) * hη k

theorem x_mul_x_self (n : ℕ) : x η n * x η n = x η n := by
  have h1 := z_mul_z_of_le hη (le_refl n)
  have h2 := one_sub_idem hη n
  have h3 := one_sub_idem hη (n + 1)
  simp only [x]
  linear_combination ((1 - η n) * (1 - η (n + 1))) ^ 2 * h1 +
    z η n * (1 - η (n + 1)) ^ 2 * h2 + z η n * (1 - η n) * h3

theorem x_mul_x_of_lt {k n : ℕ} (hkn : k < n) : x η k * x η n = 0 := by
  have h := z_mul_one_sub hη hkn
  simp only [x]
  linear_combination z η k * (1 - η (k + 1)) * (1 - η n) * (1 - η (n + 1)) * h

theorem x_mul_x_of_ne {k n : ℕ} (hkn : k ≠ n) : x η k * x η n = 0 := by
  rcases lt_or_gt_of_ne hkn with h | h
  · exact x_mul_x_of_lt hη h
  · rw [mul_comm]; exact x_mul_x_of_lt hη h

theorem q_mul_x (m n : ℕ) : q η m * x η n = x η n := by
  rw [q, add_mul, Finset.sum_mul]
  rcases lt_or_ge n m with h | h
  · rw [Finset.sum_eq_single n (fun k _ hk => x_mul_x_of_ne hη hk)
      (fun hn => absurd (Finset.mem_range.mpr h) hn), x_mul_x_self hη]
    have : z η m * x η n = 0 := by
      have h0 := z_mul_one_sub hη h
      simp only [x]
      linear_combination z η n * (1 - η (n + 1)) * h0
    rw [this, add_zero]
  · rw [Finset.sum_eq_zero fun k hk => x_mul_x_of_lt hη
      (lt_of_lt_of_le (Finset.mem_range.mp hk) h), zero_add]
    simp only [x]
    rw [← mul_assoc, ← mul_assoc, z_mul_z_of_le hη h]

end Alg

open R_188 R_188 R_188.P74 R_188.M

universe u

variable (prm : R_188.Param.{u})

/-! ## The characters of `ℚA` -/

/-- `b ↦ ∑_{c i} b i`. -/
noncomputable def lin (c : ℕ → Bool) : (ℕ →₀ ZMod 2) →+ ZMod 2 :=
  Finsupp.liftAddHom fun i => if c i then AddMonoidHom.id _ else 0

theorem lin_apply (c : ℕ → Bool) (b : ℕ →₀ ZMod 2) :
    lin c b = b.sum fun i t => if c i then t else 0 := by
  rw [lin, Finsupp.liftAddHom_apply]
  refine Finsupp.sum_congr fun i _ => ?_
  split_ifs <;> rfl

/-- The character `A → ℚ` of the sign pattern `c` on the `λ₀`-coordinates. -/
noncomputable def chi (c : ℕ → Bool) : Multiplicative (R_188.A prm) →* ℚ where
  toFun a := sg (lin c (restr prm a.toAdd))
  map_one' := by simp
  map_mul' a b := by rw [toAdd_mul, map_add, map_add, sg_add]

/-- The evaluation `ℚA → ℚ` at `c`. -/
noncomputable def ev (c : ℕ → Bool) : KA prm →+* ℚ :=
  (MonoidAlgebra.lift ℚ ℚ (Multiplicative (R_188.A prm)) (chi prm c)).toRingHom

theorem ev_apply (c : ℕ → Bool) (ψ : KA prm) :
    ev prm c ψ = ψ.coeff.sum fun a t => t • chi prm c a := by
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_apply]

theorem chi_apply (c : ℕ → Bool) (a : Multiplicative (R_188.A prm)) :
    chi prm c a = sg (lin c (restr prm a.toAdd)) := rfl

theorem ev_single (c : ℕ → Bool) (a : Multiplicative (R_188.A prm)) (t : ℚ) :
    ev prm c (MonoidAlgebra.single a t) = t * chi prm c a := by
  change MonoidAlgebra.lift ℚ ℚ _ (chi prm c) _ = _
  rw [MonoidAlgebra.lift_single, smul_eq_mul]

theorem restr_a (i : ℕ) : restr prm (R_188.a prm i (l0 prm)).toAdd = Finsupp.single i 1 := by
  ext j
  rw [restr_apply]
  change Finsupp.single (i, l0 prm) (1 : ZMod 2) (j, l0 prm) = _
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- `ηᵢ = ½(1 + a_{iλ₀})`. -/
noncomputable def η (i : ℕ) : KA prm :=
  MonoidAlgebra.single 1 (1 / 2) * (1 + u prm i (l0 prm))

theorem η_idem (i : ℕ) : η prm i * η prm i = η prm i := by
  have hu := u_mul_self prm i (l0 prm)
  have hh : MonoidAlgebra.single (1 : Multiplicative (R_188.A prm)) (1 / 2 : ℚ) * 2 = 1 := by
    rw [MonoidAlgebra.ofNat_def, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.one_def]
    norm_num
  simp only [η]
  linear_combination (MonoidAlgebra.single (1 : Multiplicative (R_188.A prm)) (1 / 2 : ℚ)) ^ 2 *
      hu + MonoidAlgebra.single (1 : Multiplicative (R_188.A prm)) (1 / 2 : ℚ) *
      (1 + u prm i (l0 prm)) * hh

theorem ev_η (c : ℕ → Bool) (i : ℕ) : ev prm c (η prm i) = if c i then 0 else 1 := by
  rw [η, map_mul, map_add, map_one, ev_single, u, ev_single, map_one, chi_apply, restr_a,
    lin_apply, Finsupp.sum_single_index (by split_ifs <;> rfl)]
  cases c i <;> norm_num [sg]

theorem ev_one_sub_η (c : ℕ → Bool) (i : ℕ) :
    ev prm c (1 - η prm i) = if c i then 1 else 0 := by
  rw [map_sub, map_one, ev_η]
  cases c i <;> norm_num

/-- A bound for the `λ₀`-coordinates of `a`. -/
noncomputable def bnd (a : Multiplicative (R_188.A prm)) : ℕ := (restr prm a.toAdd).support.sup id + 1

theorem lt_bnd {a : Multiplicative (R_188.A prm)} {i : ℕ} (hi : i ∈ (restr prm a.toAdd).support) :
    i < bnd prm a :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)

/-- `ev_c ψ` only depends on `c` below some bound. -/
theorem exists_bound (ψ : KA prm) : ∃ M : ℕ, ∀ c c' : ℕ → Bool, (∀ i < M, c i = c' i) →
    ev prm c ψ = ev prm c' ψ := by
  classical
  refine ⟨ψ.coeff.support.sup (bnd prm), ?_⟩
  intro c c' hcc
  rw [ev_apply, ev_apply]
  refine Finsupp.sum_congr fun a ha => ?_
  have hM : bnd prm a ≤ ψ.coeff.support.sup (bnd prm) := Finset.le_sup ha
  rw [chi_apply, chi_apply, lin_apply, lin_apply]
  have key : ((restr prm a.toAdd).sum fun i (t : ZMod 2) => if c i then t else 0) =
      (restr prm a.toAdd).sum fun i (t : ZMod 2) => if c' i then t else 0 :=
    Finsupp.sum_congr fun i hi => by rw [hcc i (lt_of_lt_of_le (lt_bnd prm hi) hM)]
  rw [key]

/-! ## The conditional expectation `E : ℚG → ℚA` -/

/-- `A` as a subgroup of `G`. -/
noncomputable def AG : Subgroup (R_188.G prm) := (SemidirectProduct.inl : _ →* R_188.G prm).range

open Classical in
/-- Restriction of coefficients to `A`. -/
noncomputable def πA : MonoidAlgebra ℚ (R_188.G prm) →+ MonoidAlgebra ℚ (R_188.G prm) :=
  (MonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    (Finsupp.filterAddHom (· ∈ AG prm))).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

open Classical in
theorem coeff_πA (y : MonoidAlgebra ℚ (R_188.G prm)) (g : R_188.G prm) :
    (πA prm y).coeff g = if g ∈ AG prm then y.coeff g else 0 := by
  simp [πA, MonoidAlgebra.coeffAddEquiv, MonoidAlgebra.coeffEquiv]
  rfl

theorem πA_single_mul (w : R_188.G prm) (hw : w ∈ AG prm) (t : ℚ)
    (r : MonoidAlgebra ℚ (R_188.G prm)) :
    πA prm (MonoidAlgebra.single w t * r) = MonoidAlgebra.single w t * πA prm r := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [coeff_πA, MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_single_mul_apply,
    coeff_πA, (AG prm).mul_mem_cancel_left ((AG prm).inv_mem hw)]
  split_ifs <;> simp

theorem πA_mul_single (w : R_188.G prm) (hw : w ∈ AG prm) (t : ℚ)
    (r : MonoidAlgebra ℚ (R_188.G prm)) :
    πA prm (r * MonoidAlgebra.single w t) = πA prm r * MonoidAlgebra.single w t := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [coeff_πA, MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_mul_single_apply,
    coeff_πA, (AG prm).mul_mem_cancel_right ((AG prm).inv_mem hw)]
  split_ifs <;> simp

theorem πA_ιA_mul (y : KA prm) (r : MonoidAlgebra ℚ (R_188.G prm)) :
    πA prm (ιA prm y * r) = ιA prm y * πA prm r := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb, add_mul]
  | single a t =>
    simp only [ιA, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    exact πA_single_mul prm _ ⟨a, rfl⟩ t r

theorem πA_mul_ιA (y : KA prm) (r : MonoidAlgebra ℚ (R_188.G prm)) :
    πA prm (r * ιA prm y) = πA prm r * ιA prm y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, mul_add]
  | single a t =>
    simp only [ιA, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    exact πA_mul_single prm _ ⟨a, rfl⟩ t r

theorem πA_one : πA prm 1 = 1 := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [coeff_πA]
  split_ifs with hg
  · rfl
  · rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    rintro rfl; exact hg (AG prm).one_mem

theorem πA_ιA (y : KA prm) : πA prm (ιA prm y) = ιA prm y := by
  rw [← mul_one (ιA prm y), πA_ιA_mul, πA_one]

theorem πA_mem_range (r : MonoidAlgebra ℚ (R_188.G prm)) : ∃ y, ιA prm y = πA prm r := by
  classical
  refine ⟨MonoidAlgebra.comapDomain SemidirectProduct.inl SemidirectProduct.inl_injective
    (πA prm r), MonoidAlgebra.mapDomain_comapDomain ?_ _⟩
  intro g hg
  by_contra hcon
  apply Finsupp.mem_support_iff.mp hg
  rw [coeff_πA, ite_eq_right_iff]
  rintro ⟨a, rfl⟩
  exact absurd ⟨a, rfl⟩ hcon

/-- `E : ℚG → ℚA`. -/
noncomputable def E (r : MonoidAlgebra ℚ (R_188.G prm)) : KA prm :=
  (πA_mem_range prm r).choose

theorem ιA_E (r : MonoidAlgebra ℚ (R_188.G prm)) : ιA prm (E prm r) = πA prm r :=
  (πA_mem_range prm r).choose_spec

theorem E_ιA_mul (y : KA prm) (r : MonoidAlgebra ℚ (R_188.G prm)) :
    E prm (ιA prm y * r) = y * E prm r :=
  ιA_injective prm (by rw [ιA_E, πA_ιA_mul, map_mul, ιA_E])

theorem E_mul_ιA (y : KA prm) (r : MonoidAlgebra ℚ (R_188.G prm)) :
    E prm (r * ιA prm y) = E prm r * y :=
  ιA_injective prm (by rw [ιA_E, πA_mul_ιA, map_mul, ιA_E])

theorem E_ιA (y : KA prm) : E prm (ιA prm y) = y :=
  ιA_injective prm (by rw [ιA_E, πA_ιA])

/-! ## The contradiction -/

theorem ev_z (c : ℕ → Bool) (n : ℕ) {i : ℕ} (hi : i < n) (hc : c i = true) :
    ev prm c (z (η prm) n) = 0 := by
  rw [z, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by rw [ev_η, hc]; rfl)

theorem not_baer (e : MonoidAlgebra ℚ (R_188.G prm)) (he : IsIdempotentElem e)
    (hL : leftAnnihilator (Set.range fun n => ιA prm (x (η prm) n)) = Ideal.span {e}) : False := by
  set g := 1 - e
  have hX : ∀ n, g * ιA prm (x (η prm) n) = ιA prm (x (η prm) n) := by
    intro n
    have : e ∈ leftAnnihilator (Set.range fun n => ιA prm (x (η prm) n)) :=
      hL ▸ Ideal.mem_span_singleton_self e
    rw [mem_leftAnnihilator] at this
    rw [sub_mul, one_mul, this _ ⟨n, rfl⟩, sub_zero]
  have hQ : ∀ m, ιA prm (q (η prm) m) * g = g := by
    intro m
    have hmem : 1 - ιA prm (q (η prm) m) ∈
        leftAnnihilator (Set.range fun n => ιA prm (x (η prm) n)) := by
      rw [mem_leftAnnihilator]
      rintro _ ⟨n, rfl⟩
      rw [sub_mul, one_mul, ← map_mul, q_mul_x (DartLean.R_188.P7.η_idem prm), sub_self]
    rw [hL, Ideal.mem_span_singleton'] at hmem
    obtain ⟨a, ha⟩ := hmem
    have h0 : (1 - ιA prm (q (η prm) m)) * g = 0 := by
      rw [← ha, mul_assoc]
      change a * (e * (1 - e)) = 0
      rw [mul_sub, mul_one, he.eq, sub_self, mul_zero]
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    exact h0.symm
  set ψ := E prm g
  have hψx : ∀ n, ψ * x (η prm) n = x (η prm) n := fun n => by
    rw [← E_mul_ιA, hX, E_ιA]
  have hqψ : ∀ m, q (η prm) m * ψ = ψ := fun m => by
    rw [← E_ιA_mul, hQ]
  obtain ⟨M, hM⟩ := exists_bound prm ψ
  let c : ℕ → Bool := fun i => decide (i = M ∨ i = M + 1)
  let c' : ℕ → Bool := fun i => decide (i = M)
  have hcc : ∀ i < M, c i = c' i := fun i hi => by
    simp only [c, c']
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  -- `ev_c (x_M) = 1`, so `ev_c ψ = 1`
  have hxM : ev prm c (x (η prm) M) = 1 := by
    rw [x, map_mul, map_mul, ev_one_sub_η, ev_one_sub_η, z, map_prod]
    rw [Finset.prod_eq_one fun i hi => by
      rw [ev_η, show c i = false from decide_eq_false (by
        have := Finset.mem_range.mp hi; omega)]; rfl]
    simp [c]
  have h1 : ev prm c ψ = 1 := by
    have := congrArg (ev prm c) (hψx M)
    rw [map_mul, hxM, mul_one] at this
    exact this
  -- `ev_{c'} (q_{M+1}) = 0`, so `ev_{c'} ψ = 0`
  have hq0 : ev prm c' (q (η prm) (M + 1)) = 0 := by
    rw [q, map_add, map_sum, ev_z prm c' (M + 1) (i := M) (by omega) (by simp [c']), add_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk := Finset.mem_range.mp hk
    rw [x, map_mul, map_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · rw [ev_one_sub_η, show c' k = false from decide_eq_false (by omega)]
      simp
    · rw [ev_one_sub_η prm c' (k + 1), show c' (k + 1) = false from decide_eq_false (by omega)]
      simp
  have h2 : ev prm c' ψ = 0 := by
    have := congrArg (ev prm c') (hqψ (M + 1))
    rw [map_mul, hq0, zero_mul] at this
    exact this.symm
  rw [hM c c' hcc, h2] at h1
  exact zero_ne_one h1

end R_188.P7

/-- **`RING_000188` is not Baer** (every `Λ`). -/
@[dart_ring_property]
theorem not_P_7_R_188 (prm : R_188.Param.{u}) : ¬ P_7 (R_188 prm) := by
  intro h
  obtain ⟨e, he, hL⟩ := (P7.isCompl_iff_eq_span _).mp
    (h (Set.range fun n => R_188.P74.ιA prm (R_188.P7.x (R_188.P7.η prm) n)))
  exact R_188.P7.not_baer prm e he hL

end DartLean
