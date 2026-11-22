module

public import DartLean.Slop.Products.PiUpperTriangular
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingTheorems.T_147

@[expose] public section

/-! # A 2-primal ring whose power series ring is not even NI

In the spirit of G. Marks, *Direct product and power series formations over 2-primal rings*, in
*Advances in Ring Theory* (Granville, OH, 1996), Trends Math., Birkhäuser, 1997, pp. 239–245,
Example 2, but with a simpler base ring.

Let `Fac d := UT_{d+1}(𝔽₂)` and let `R ⊆ ∏_d Fac d` be the subring of tuples that are
*eventually scalar with a common scalar diagonal*: `u_d - c·1` is strictly upper triangular for
every `d`, and `u_d = c·1` for all large `d`.  (So `R = 𝔽₂ · 1 ⊕ ⨁_d J(Fac d)`.)

* **`R` is 2-primal** — indeed every prime ideal is completely prime.  The augmentation
  `ε : R → 𝔽₂`, `u ↦ c`, has kernel `I = ⨁_d J(Fac d)`, and every element of `I` lies in a
  *nilpotent* piece (finitely many factors of bounded size), so the halving descent of
  `band_one_mem_of_isPrimeIdeal` puts `I` inside every prime `P`.  As `R / I ≅ 𝔽₂`, `P` is
  completely prime.
* **`R⟦λ⟧` is not NI** (hence not 2-primal): with `e_d, o_d ∈ Fac d` the even/odd halves of the
  shift matrix (`e_d² = o_d² = 0`, `(e_d + o_d)^d ≠ 0`), put `a = ∑ e_d λ^d`, `b = ∑ o_d λ^d`
  (each `e_d` placed in the `d`-th factor).  The factors are orthogonal, so `a² = b² = 0`, but
  the `m`-th factor of `(a + b)^m` is `(e_m + o_m)^m λ^{m²} ≠ 0`.
-/

namespace DartLean

namespace R_100164

open UpperTri PowerSeries

/-- The `d`-th factor `UT_{d+1}(𝔽₂)`. -/
abbrev Fac (d : ℕ) : Type := UT (d + 1) (ZMod 2)

/-- The full product `∏_d UT_{d+1}(𝔽₂)`. -/
abbrev Big : Type := ∀ d : ℕ, Fac d

/-- The defining condition of the subring: common scalar diagonal `c`, eventually scalar. -/
def Good (u : Big) : Prop :=
  ∃ c : ZMod 2, ∃ D : ℕ, ∀ d, Band 1 ((u d).val - c • 1) ∧ (D ≤ d → (u d).val = c • 1)

theorem band_one_smul {m : ℕ} {M : Matrix (Fin m) (Fin m) (ZMod 2)} (c : ZMod 2)
    (h : Band 1 M) : Band 1 (c • M) := fun i j hij => by
  simp [Matrix.smul_apply, h i j hij]

/-- The subring `R`. -/
def Rs : Subring Big where
  carrier := {u | Good u}
  zero_mem' := ⟨0, 0, fun d => ⟨by simpa using band_zero 1, fun _ => by simp⟩⟩
  one_mem' := ⟨1, 0, fun d => ⟨by simpa using band_zero 1, fun _ => by simp⟩⟩
  add_mem' := by
    rintro u v ⟨c₁, D₁, hu⟩ ⟨c₂, D₂, hv⟩
    refine ⟨c₁ + c₂, max D₁ D₂, fun d => ⟨?_, fun hd => ?_⟩⟩
    · have : ((u + v) d).val - (c₁ + c₂) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2))
          = ((u d).val - c₁ • 1) + ((v d).val - c₂ • 1) := by
        rw [Pi.add_apply, Subring.coe_add, add_smul]; abel
      rw [this]; exact (hu d).1.add (hv d).1
    · rw [Pi.add_apply, Subring.coe_add, (hu d).2 (le_of_max_le_left hd),
        (hv d).2 (le_of_max_le_right hd), add_smul]
  neg_mem' := by
    rintro u ⟨c, D, hu⟩
    refine ⟨-c, D, fun d => ⟨?_, fun hd => ?_⟩⟩
    · have : ((-u) d).val - (-c) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2))
          = -((u d).val - c • 1) := by
        rw [Pi.neg_apply, Subring.coe_neg, neg_smul]; abel
      rw [this]; exact (hu d).1.neg
    · rw [Pi.neg_apply, Subring.coe_neg, (hu d).2 hd, neg_smul]
  mul_mem' := by
    rintro u v ⟨c₁, D₁, hu⟩ ⟨c₂, D₂, hv⟩
    refine ⟨c₁ * c₂, max D₁ D₂, fun d => ⟨?_, fun hd => ?_⟩⟩
    · have : ((u * v) d).val - (c₁ * c₂) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2))
          = ((u d).val - c₁ • 1) * (v d).val + c₁ • ((v d).val - c₂ • 1) := by
        rw [Pi.mul_apply, Subring.coe_mul, sub_mul, smul_sub, smul_smul, smul_one_mul]; abel
      rw [this]
      exact (by simpa using (hu d).1.mul (v d).property : Band 1 _).add (band_one_smul c₁ (hv d).1)
    · rw [Pi.mul_apply, Subring.coe_mul, (hu d).2 (le_of_max_le_left hd),
        (hv d).2 (le_of_max_le_right hd), smul_one_mul, smul_smul]

/-- The ring `R`. -/
abbrev R : Type := Rs

/-- The augmentation `ε : R → 𝔽₂`, read off the (only) diagonal entry of the `0`-th factor. -/
def eps : R →+* ZMod 2 :=
  (Pi.evalRingHom (fun _ : Fin (0 + 1) => ZMod 2) 0).comp
    ((diagHom (0 + 1) (ZMod 2)).comp ((Pi.evalRingHom Fac 0).comp Rs.subtype))

theorem eps_apply (u : R) : eps u = (u.val 0).val 0 0 := rfl

/-- The scalar in `Good` is `ε`. -/
theorem good_eps (u : R) :
    ∃ D : ℕ, ∀ d, Band 1 ((u.val d).val - eps u • 1) ∧ (D ≤ d → (u.val d).val = eps u • 1) := by
  obtain ⟨c, D, hu⟩ := u.property
  have hc : c = eps u := by
    have := (hu 0).1 0 0 (by simp)
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      sub_eq_zero] at this
    rw [eps_apply, this]
  exact ⟨D, hc ▸ hu⟩

/-- **The augmentation ideal lies in every prime**: halving descent on the band index. -/
theorem mem_of_eps_eq_zero {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) {x : R}
    (hx : eps x = 0) : x ∈ P := by
  obtain ⟨D, hD⟩ := good_eps x
  rw [hx] at hD
  simp only [zero_smul, sub_zero] at hD
  -- `S k`: elements supported below `D` in `Band k` everywhere lie in `P`.
  let S : ℕ → Prop := fun k => ∀ y : R, (∀ d, D ≤ d → (y.val d).val = 0) →
    (∀ d, Band k (y.val d).val) → y ∈ P
  have base : S D := by
    intro y hsupp hband
    have : y = 0 := by
      refine Subtype.ext (funext fun d => Subtype.ext ?_)
      by_cases hd : D ≤ d
      · exact hsupp d hd
      · exact eq_zero_of_band_self ((hband d).mono (by omega))
    rw [this]; exact P.zero_mem
  have step : ∀ k, 1 ≤ k → S (k + 1) → S k := by
    intro k hk hS y hsupp hband
    refine (hP.2 y y fun r => hS _ (fun d hd => ?_) (fun d => ?_)).elim id id
    · change (y.val d).val * (r.val d).val * (y.val d).val = 0
      rw [hsupp d hd, zero_mul, zero_mul]
    · change Band (k + 1) ((y.val d).val * (r.val d).val * (y.val d).val)
      exact (((hband d).mul (r.val d).property).mul (hband d)).mono (by omega)
  have key : ∀ j k, 1 ≤ k → D ≤ k + j → S k := by
    intro j
    induction j with
    | zero =>
      intro k _ hk y hsupp hband
      exact base y hsupp fun d => (hband d).mono (by omega)
    | succ j ih =>
      intro k hk1 hk
      exact step k hk1 (ih (k + 1) (by omega) (by omega))
  exact key D 1 le_rfl (by omega) x (fun d hd => (hD d).2 hd) fun d => (hD d).1

/-- **Every prime ideal of `R` is completely prime.** -/
theorem isPrime_of_isPrimeIdeal {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) :
    P.asIdeal.IsPrime := by
  refine ⟨(asIdeal_ne_top_iff P).mpr hP.1, fun {a b} hab => ?_⟩
  rw [TwoSidedIdeal.mem_asIdeal] at hab
  by_cases ha : eps a = 0
  · exact Or.inl (TwoSidedIdeal.mem_asIdeal.mpr (mem_of_eps_eq_zero hP ha))
  by_cases hb : eps b = 0
  · exact Or.inr (TwoSidedIdeal.mem_asIdeal.mpr (mem_of_eps_eq_zero hP hb))
  exfalso
  have hab1 : eps (a * b) = 1 := by
    rw [map_mul]
    have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    rw [h2 _ ha, h2 _ hb, one_mul]
  have hm : a * b - 1 ∈ P := mem_of_eps_eq_zero hP (by rw [map_sub, hab1, map_one, sub_self])
  have h1 : (1 : R) ∈ P := by
    have := P.sub_mem hab hm
    rwa [sub_sub_cancel] at this
  exact hP.1 ((TwoSidedIdeal.one_mem_iff P).mp h1)

/-- **`R` is 2-primal.** -/
theorem P_34_R : P_34 R := fun _ hP => isPrime_of_isPrimeIdeal hP.1

/-- **`R` is NI** (`T_147`). -/
theorem P_33_R : P_33 R := T_147 P_34_R

/-! ### The power series ring -/

/-- The even half of the shift in the `d`-th factor. -/
def evenE (d : ℕ) : Fac d := ⟨altEven d (ZMod 2), sub_mem_UT _ _ _⟩

/-- The odd half of the shift in the `d`-th factor. -/
def oddE (d : ℕ) : Fac d := ⟨altOdd d (ZMod 2), sub_mem_UT _ _ _⟩

theorem evenE_mul_self (d : ℕ) : evenE d * evenE d = 0 :=
  Subtype.ext (by rw [Subring.coe_mul, ← sq]; exact sq_eq_zero_of_alt d (ZMod 2) 0)

theorem oddE_mul_self (d : ℕ) : oddE d * oddE d = 0 :=
  Subtype.ext (by rw [Subring.coe_mul, ← sq]; exact sq_eq_zero_of_alt d (ZMod 2) 1)

theorem evenE_add_oddE_pow_ne_zero (d : ℕ) : (evenE d + oddE d) ^ d ≠ 0 := by
  intro h
  have hsum : evenE d + oddE d = ⟨shift d (ZMod 2), sub_mem_UT _ _ _⟩ :=
    Subtype.ext (altEven_add_altOdd d (ZMod 2))
  rw [hsum] at h
  exact shift_pow_ne_zero d (ZMod 2) (congrArg Subtype.val h)

/-- Place a family `z d ∈ Fac d` (one entry, in factor `n`) into `R`. -/
def single (z : ∀ d, Fac d) (hz : ∀ d, Band 1 (z d).val) (n : ℕ) : R :=
  ⟨fun d => if d = n then z d else 0, 0, n + 1, fun d => by
    by_cases h : d = n
    · subst h; simpa using hz d
    · simp only [h, ite_false, zero_smul, sub_zero]
      exact ⟨band_zero 1, fun _ => rfl⟩⟩

theorem single_apply (z : ∀ d, Fac d) (hz) (n d : ℕ) :
    (single z hz n).val d = if d = n then z d else 0 := rfl

theorem single_mul_single (z : ∀ d, Fac d) (hz) (hsq : ∀ d, z d * z d = 0) (i j : ℕ) :
    single z hz i * single z hz j = 0 := by
  refine Subtype.ext (funext fun d => ?_)
  change (single z hz i).val d * (single z hz j).val d = 0
  rw [single_apply, single_apply]
  split_ifs <;> simp [hsq]

/-- `a = ∑ e_d λ^d`. -/
def aa : PowerSeries R := PowerSeries.mk (single evenE fun _ => band_one_sub _ _ _)

/-- `b = ∑ o_d λ^d`. -/
def bb : PowerSeries R := PowerSeries.mk (single oddE fun _ => band_one_sub _ _ _)

theorem sq_eq_zero_of_single (z : ∀ d, Fac d) (hz) (hsq : ∀ d, z d * z d = 0) :
    PowerSeries.mk (single z hz) * PowerSeries.mk (single z hz) = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mul]
  simp only [map_zero]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, single_mul_single z hz hsq]

theorem isNilpotent_aa : IsNilpotent aa :=
  ⟨2, by rw [sq]; exact sq_eq_zero_of_single _ _ evenE_mul_self⟩

theorem isNilpotent_bb : IsNilpotent bb :=
  ⟨2, by rw [sq]; exact sq_eq_zero_of_single _ _ oddE_mul_self⟩

/-- Projection onto the `m`-th factor. -/
def proj (m : ℕ) : R →+* Fac m := (Pi.evalRingHom Fac m).comp Rs.subtype

theorem map_proj_aa_add_bb (m : ℕ) :
    PowerSeries.map (proj m) (aa + bb) = PowerSeries.C (evenE m + oddE m) * PowerSeries.X ^ m := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_map, map_add, aa, bb, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul_X_pow, map_add]
  change (if m = n then evenE m else 0) + (if m = n then oddE m else 0) = _
  by_cases h : m = n
  · subst h; simp
  · simp [h, Ne.symm h]

theorem not_isNilpotent_aa_add_bb : ¬ IsNilpotent (aa + bb) := by
  rintro ⟨m, hm⟩
  have h := congrArg (PowerSeries.map (proj m)) hm
  have hcomm : Commute (PowerSeries.C (evenE m + oddE m)) (PowerSeries.X ^ m) :=
    (PowerSeries.commute_X (PowerSeries.C (evenE m + oddE m))).pow_right m
  rw [map_pow, map_proj_aa_add_bb, map_zero, hcomm.mul_pow, ← map_pow, ← pow_mul] at h
  have hc := congrArg (PowerSeries.coeff (m * m)) h
  simp only [PowerSeries.coeff_C_mul_X_pow, map_zero, ↓reduceIte] at hc
  exact evenE_add_oddE_pow_ne_zero m hc

/-- **`R⟦λ⟧` is not NI.** -/
theorem not_P_33_powerSeries : ¬ P_33 (PowerSeries R) := fun h =>
  not_isNilpotent_aa_add_bb (h.1 _ _ isNilpotent_aa isNilpotent_bb)

/-- **`R⟦λ⟧` is not 2-primal.** -/
theorem not_P_34_powerSeries : ¬ P_34 (PowerSeries R) := fun h =>
  not_P_33_powerSeries (T_147 h)

end R_100164

end DartLean
