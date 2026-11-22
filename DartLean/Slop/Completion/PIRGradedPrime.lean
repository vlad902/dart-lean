module

public import DartLean.Slop.Localization.GoldieQuotient
public import DartLean.Slop.NCAdicCompletion.PrincipalEngine
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
public import Mathlib.RingTheory.Length

@[expose] public section

/-! # Graded stabilization for a prime principal ideal `P = R a` of a left PIR

This is the **prime case** (`F5`) of the `MP_13 P_66` chain (the `P`-adic completion of a left
principal ideal ring is a left principal ideal ring).  Let `R` be a left PIR and `P = R a` a
two-sided **prime** ideal, `P ≠ ⊤`, with `a` left regular (`x a = 0 → x = 0`).  We verify the
hypothesis of the engine `NCAdicCompletion.isPrincipalIdealRing_of_gradedStab`: every chain of left
ideals `P ^ (m + 1) ≤ G m ≤ P ^ m` with `P * G m ≤ G (m + 1)` eventually satisfies
`G (m + 1) ≤ P * G m ⊔ P ^ (m + 2)` (`gradedStab_of_prime`), hence `R̂_P` is a left PIR
(`isPrincipalIdealRing_completion_of_prime`).

## The argument

* `a R ⊆ R a` (`P` is two-sided), so `P ^ n = R aⁿ` (`pow_eq_span`), and `a r = σ(r) a` defines a
  ring endomorphism `σ` of `R` (`sigma`, using left regularity of `a`) with `σ(P) ⊆ P`; it induces
  `τ : B →+* B` on the prime left PIR `B = R ⧸ P` (`tau`).
* **`τ` inverts left regular elements** (`isUnit_tau`): for `λ = π l` left regular, write
  `R l + R a = R z` (`R` is a left PIR); comparing generators gives `π z = v λ`, `λ = u π z` with
  `u v = 1`, hence `v u = 1` (`B` is left Noetherian, so Dedekind-finite); `a = w z` forces `π w = 0`,
  `w = s a`, and then `a = s σ(z) a`, i.e. `s σ(z) = 1`.  So `τ λ = τ(u) · π(σ z)` is a unit.
* Hence `τ` extends to `τ̂ : Q → B` on the classical quotient ring `Q` of `B` (simple Artinian by
  Goldie), and `φ = ι ∘ τ̂ : Q → Q` is injective (`Q` is simple).
* **Rank.** For `x ∈ Q` let `ρ(x) = height (Q x)` in the (finite-length) lattice of left ideals of
  `Q`.  Because every left ideal of `Q` is `Q g` with `x g = x` on it (`exists_mul_eq_self`),
  `M ↦ Q φ(M)` is **strictly monotone** (`strictMono_span_image`), so `ρ(x) ≤ ρ(φ x)`
  (`height_span_le`); every element of `Q` is von Neumann regular (`exists_mul_mul_eq`).
* **Chain.** Write `{r | r aᵐ ∈ G m} = R cₘ` and `λₘ = π cₘ`.  Then `τ(λₘ) ∈ B λₘ₊₁`, so
  `ρ(ι λₘ) ≤ ρ(ι τ λₘ) ≤ ρ(ι λₘ₊₁)` is bounded and nondecreasing, hence eventually constant; then
  `Q ι(τ λₘ) = Q ι(λₘ₊₁)`, and regularity of `τ λₘ = τ λₘ · b · τ λₘ` pulls this back to
  `λₘ₊₁ ∈ B τ(λₘ)`, which unwinds to `G (m + 1) ≤ P * G m ⊔ P ^ (m + 2)`.
-/

namespace DartLean

namespace PIRGradedPrime

open GoldieQuotient

/-! ### The twisting endomorphism `σ` -/

section Sigma

variable {R : Type*} [Ring R] {a : R}

/-- Right cancellation of a left regular element. -/
theorem eq_of_mul_eq_mul (hreg : ∀ x : R, x * a = 0 → x = 0) {x y : R} (h : x * a = y * a) :
    x = y :=
  sub_eq_zero.mp (hreg _ (by rw [sub_mul, h, sub_self]))

/-- A two-sided `P = R a` satisfies `a R ⊆ R a`. -/
theorem exists_mul_eq_mul_of_isTwoSided {P : Ideal R} [P.IsTwoSided] (hPa : P = Ideal.span {a})
    (r : R) : ∃ s, a * r = s * a := by
  have ha : a ∈ P := hPa ▸ Ideal.mem_span_singleton_self a
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (hPa ▸ P.mul_mem_right r ha)
  exact ⟨s, hs.symm⟩

/-- **Powers of `P = R a`**: `P ^ n = R aⁿ` (`P` two-sided). -/
theorem pow_eq_span {P : Ideal R} [P.IsTwoSided] (hPa : P = Ideal.span {a}) (n : ℕ) :
    P ^ n = Ideal.span {a ^ n} := by
  subst hPa
  exact Ideal.span_singleton_pow a n

variable (hright : ∀ r : R, ∃ s, a * r = s * a)

/-- The twist: `a r = sig r * a`. -/
noncomputable def sig (r : R) : R :=
  (hright r).choose

theorem mul_sig (r : R) : a * r = sig hright r * a :=
  (hright r).choose_spec

variable (hreg : ∀ x : R, x * a = 0 → x = 0)

/-- `σ` is a ring endomorphism (left regularity of `a` makes it well defined and multiplicative). -/
noncomputable def sigma : R →+* R where
  toFun := sig hright
  map_one' := eq_of_mul_eq_mul hreg (by rw [← mul_sig, mul_one, one_mul])
  map_mul' r s := eq_of_mul_eq_mul hreg (by
    calc sig hright (r * s) * a = a * (r * s) := (mul_sig hright _).symm
      _ = a * r * s := (mul_assoc _ _ _).symm
      _ = sig hright r * (a * s) := by rw [mul_sig hright r, mul_assoc]
      _ = sig hright r * sig hright s * a := by rw [mul_sig hright s, mul_assoc])
  map_zero' := eq_of_mul_eq_mul hreg (by rw [← mul_sig, mul_zero, zero_mul])
  map_add' r s := eq_of_mul_eq_mul hreg (by rw [← mul_sig, add_mul, ← mul_sig, ← mul_sig, mul_add])

theorem sigma_apply (r : R) : sigma hright hreg r = sig hright r :=
  rfl

theorem sigma_self : sigma hright hreg a = a :=
  eq_of_mul_eq_mul hreg (by rw [sigma_apply, ← mul_sig])

theorem sigma_mem {P : Ideal R} (hPa : P = Ideal.span {a}) {r : R} (hr : r ∈ P) :
    sigma hright hreg r ∈ P := by
  rw [hPa] at hr ⊢
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  rw [map_mul, sigma_self]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)

/-- The induced endomorphism `τ` of `B = R ⧸ P`. -/
noncomputable def tau (P : Ideal R) [P.IsTwoSided] (hPa : P = Ideal.span {a}) : R ⧸ P →+* R ⧸ P :=
  Ideal.Quotient.lift P ((Ideal.Quotient.mk P).comp (sigma hright hreg))
    (fun _ hr => Ideal.Quotient.eq_zero_iff_mem.mpr (sigma_mem hright hreg hPa hr))

theorem tau_mk (P : Ideal R) [P.IsTwoSided] (hPa : P = Ideal.span {a}) (r : R) :
    tau hright hreg P hPa (Ideal.Quotient.mk P r) = Ideal.Quotient.mk P (sig hright r) :=
  Ideal.Quotient.lift_mk _ _ _

end Sigma

/-! ### The quotient `B = R ⧸ P` -/

section Quotient

variable {R : Type*} [Ring R]

/-- **`τ` inverts left regular elements** of `B`. -/
theorem isUnit_tau [IsPrincipalIdealRing R] {a : R} (hright : ∀ r : R, ∃ s, a * r = s * a)
    (hreg : ∀ x : R, x * a = 0 → x = 0) (P : Ideal R) [P.IsTwoSided] (hPa : P = Ideal.span {a})
    (l : R ⧸ P) (hl : ∀ x, x * l = 0 → x = 0) : IsUnit (tau hright hreg P hPa l) := by
  have : IsPrincipalIdealRing (R ⧸ P) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  obtain ⟨lt, rfl⟩ := Ideal.Quotient.mk_surjective l
  set mk := Ideal.Quotient.mk P
  obtain ⟨z, hz⟩ := (IsPrincipalIdealRing.principal (Ideal.span {lt} ⊔ P)).principal
  have hmemz : ∀ x ∈ Ideal.span {lt} ⊔ P, ∃ c, c * z = x := fun x hx => by
    rw [hz] at hx
    exact Submodule.mem_span_singleton.mp hx
  have hzJ : z ∈ Ideal.span {lt} ⊔ P := hz ▸ Submodule.mem_span_singleton_self z
  obtain ⟨y, hy, p, hp, hyp⟩ := Submodule.mem_sup.mp hzJ
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have hπz : mk z = mk v * mk lt := by
    rw [← hyp, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hp, add_zero, map_mul]
  obtain ⟨u, hu⟩ := hmemz lt (Submodule.mem_sup_left (Ideal.mem_span_singleton_self lt))
  have hlt : mk lt = mk u * mk z := by rw [← map_mul, hu]
  have huv : mk u * mk v = 1 := by
    have h0 : (1 - mk u * mk v) * mk lt = 0 := by
      rw [sub_mul, one_mul, mul_assoc, ← hπz, ← hlt, sub_self]
    exact (sub_eq_zero.mp (hl _ h0)).symm
  have hvu : mk v * mk u = 1 := IsDedekindFiniteMonoid.mul_eq_one_symm huv
  have haP : a ∈ P := hPa ▸ Ideal.mem_span_singleton_self a
  obtain ⟨w, hw⟩ := hmemz a (Submodule.mem_sup_right haP)
  have hwP : w ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 : mk w * mk v * mk lt = 0 := by
      rw [mul_assoc, ← hπz, ← map_mul, hw]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr haP
    have h2 := hl _ h1
    calc mk w = mk w * (mk v * mk u) := by rw [hvu, mul_one]
      _ = 0 := by rw [← mul_assoc, h2, zero_mul]
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp (hPa ▸ hwP)
  have hs1 : s * sig hright z = 1 := eq_of_mul_eq_mul hreg (by
    rw [mul_assoc, ← mul_sig, one_mul, ← mul_assoc, hw])
  rw [hlt, map_mul]
  refine IsUnit.mul ?_ ?_
  · have h1 : tau hright hreg P hPa (mk u) * tau hright hreg P hPa (mk v) = 1 := by
      rw [← map_mul, huv, map_one]
    exact ⟨⟨_, _, h1, IsDedekindFiniteMonoid.mul_eq_one_symm h1⟩, rfl⟩
  · have h1 : mk s * tau hright hreg P hPa (mk z) = 1 := by
      rw [tau_mk, ← map_mul, hs1, map_one]
    exact ⟨⟨_, _, IsDedekindFiniteMonoid.mul_eq_one_symm h1, h1⟩, rfl⟩

end Quotient

/-! ### Rank in a semisimple ring -/

section Semisimple

variable {Q : Type*} [Ring Q] [IsSemisimpleRing Q]

/-- Every left ideal `M` of a semisimple ring is `Q g` with `x g = x` for `x ∈ M`. -/
theorem exists_mul_eq_self (M : Submodule Q Q) : ∃ g ∈ M, ∀ x ∈ M, x * g = x := by
  obtain ⟨L, hML⟩ := exists_isCompl M
  have h1 : (1 : Q) ∈ M ⊔ L := by rw [hML.sup_eq_top]; trivial
  obtain ⟨g, hg, l, hl, hgl⟩ := Submodule.mem_sup.mp h1
  refine ⟨g, hg, fun x hx => ?_⟩
  have hxl' : x * l = x - x * g := by
    rw [eq_sub_iff_add_eq, ← mul_add, add_comm, hgl, mul_one]
  have hxl : x * l ∈ M ⊓ L := by
    refine ⟨?_, L.smul_mem x hl⟩
    rw [hxl']
    exact M.sub_mem hx (M.smul_mem x hg)
  rw [hML.inf_eq_bot, Submodule.mem_bot] at hxl
  rw [hxl, eq_comm, sub_eq_zero] at hxl'
  exact hxl'.symm

/-- Every element of a semisimple ring is von Neumann regular. -/
theorem exists_mul_mul_eq (x : Q) : ∃ q, x * q * x = x := by
  obtain ⟨g, hg, hgx⟩ := exists_mul_eq_self (Submodule.span Q {x})
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hg
  refine ⟨q, ?_⟩
  rw [mul_assoc]
  exact hgx x (Submodule.mem_span_singleton_self x)

/-- For an injective (not necessarily unital) ring endomorphism `φ` of a semisimple ring,
`M ↦ Q φ(M)` is strictly monotone on left ideals. -/
theorem strictMono_span_image_of_nonUnital (φ : Q →ₙ+* Q) (hφ : Function.Injective φ) :
    StrictMono (fun M : Submodule Q Q => Submodule.span Q (φ '' M)) := by
  intro M M' hMM'
  refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono hMM'.le)) ?_
  intro heq
  replace heq : Submodule.span Q (φ '' M) = Submodule.span Q (φ '' M') := heq
  obtain ⟨g, hg, hgM⟩ := exists_mul_eq_self M
  obtain ⟨y, hyM', hyM⟩ := IsConcreteLE.exists_of_lt hMM'
  have hy : φ y ∈ Submodule.span Q (φ '' M) := by
    rw [heq]
    exact Submodule.subset_span ⟨y, hyM', rfl⟩
  have key : ∀ z ∈ Submodule.span Q (φ '' M), z * φ g = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      rw [← map_mul, hgM x hx]
    | zero => simp
    | add z w _ _ hz hw => rw [add_mul, hz, hw]
    | smul c z _ hz => rw [smul_eq_mul, mul_assoc, hz]
  have hyg : y * g = y := hφ (by rw [map_mul, key _ hy])
  exact hyM (hyg ▸ M.smul_mem y hg)

/-- For an injective ring endomorphism `φ` of a semisimple ring, `M ↦ Q φ(M)` is strictly
monotone on left ideals. -/
theorem strictMono_span_image (φ : Q →+* Q) (hφ : Function.Injective φ) :
    StrictMono (fun M : Submodule Q Q => Submodule.span Q (φ '' M)) :=
  strictMono_span_image_of_nonUnital φ.toNonUnitalRingHom hφ

/-- **Rank does not drop** under an injective endomorphism of a semisimple ring. -/
theorem height_span_le (φ : Q →+* Q) (hφ : Function.Injective φ) (x : Q) :
    Order.height (Submodule.span Q {x}) ≤ Order.height (Submodule.span Q {φ x}) := by
  refine (Order.height_le_height_apply_of_strictMono _ (strictMono_span_image φ hφ) _).trans
    (Order.height_mono ?_)
  rw [Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact Submodule.mem_span_singleton.mpr ⟨φ c, by rw [smul_eq_mul, smul_eq_mul, map_mul]⟩

/-- Heights of left ideals of a semisimple ring are finite. -/
theorem height_lt_top (M : Submodule Q Q) : Order.height M < ⊤ :=
  (Order.height_mono le_top).trans_lt
    (by rw [← Module.length_eq_height]; exact lt_top_iff_ne_top.mpr Module.length_ne_top)

end Semisimple

/-- A nondecreasing sequence in `ℕ∞` bounded by a finite value is eventually constant. -/
theorem exists_stable (h : ℕ → ℕ∞) (hmono : ∀ m, h m ≤ h (m + 1)) {H : ℕ∞} (hH : H ≠ ⊤)
    (hb : ∀ m, h m ≤ H) : ∃ N, ∀ m, N ≤ m → h (m + 1) ≤ h m := by
  have hne : ∀ m, h m ≠ ⊤ := fun m => ne_top_of_le_ne_top hH (hb m)
  set t : ℕ → ℕ := fun m => (h m).toNat
  have ht : Monotone t := monotone_nat_of_le_succ fun m => ENat.toNat_le_toNat (hmono m) (hne _)
  have hbdd : BddAbove (Set.range t) :=
    ⟨H.toNat, by rintro _ ⟨m, rfl⟩; exact ENat.toNat_le_toNat (hb m) hH⟩
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty t) hbdd
  refine ⟨N, fun m hm => ?_⟩
  have h1 : t (m + 1) ≤ t m :=
    (le_csSup hbdd ⟨m + 1, rfl⟩).trans (hN ▸ ht hm)
  rw [← ENat.natCast_toNat (hne (m + 1)), ← ENat.natCast_toNat (hne m)]
  exact_mod_cast h1

/-! ### The prime case of the graded stabilization -/

/-- **Graded stabilization, prime case.**  For a left PIR `R` and a two-sided prime ideal
`P = R a ≠ ⊤` with `a` left regular, every chain `P ^ (m + 1) ≤ G m ≤ P ^ m` of left ideals with
`P * G m ≤ G (m + 1)` eventually satisfies `G (m + 1) ≤ P * G m ⊔ P ^ (m + 2)`. -/
theorem gradedStab_of_prime {R : Type*} [Ring R] [IsPrincipalIdealRing R] (P : Ideal R)
    [P.IsTwoSided] (a : R) (hPa : P = Ideal.span {a}) (hP : P ≠ ⊤)
    (hreg : ∀ n (x : R), x * a ^ n = 0 → x = 0)
    (hprime : ∀ x y : R, (∀ r, x * r * y ∈ P) → x ∈ P ∨ y ∈ P) :
    ∀ G : ℕ → Ideal R, (∀ m, P ^ (m + 1) ≤ G m) → (∀ m, G m ≤ P ^ m) →
      (∀ m, P * G m ≤ G (m + 1)) → ∃ N, ∀ m, N ≤ m → G (m + 1) ≤ P * G m ⊔ P ^ (m + 2) := by
  intro G _ hG2 hG3
  have hreg1 : ∀ x : R, x * a = 0 → x = 0 := fun x hx => hreg 1 x (by rwa [pow_one])
  have hright : ∀ r : R, ∃ s, a * r = s * a := exists_mul_eq_mul_of_isTwoSided hPa
  have haP : a ∈ P := hPa ▸ Ideal.mem_span_singleton_self a
  have : IsPrincipalIdealRing (R ⧸ P) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : Nontrivial (R ⧸ P) := Submodule.Quotient.nontrivial_iff.mpr hP
  set mk := Ideal.Quotient.mk P
  have hprimeB : ∀ x y : R ⧸ P, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0 := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := hprime x y fun r => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul]
      exact hxy (mk r)
    rcases h with h | h
    · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hsemiB := Goldie.semiprime_of_prime hprimeB
  have := oreSet hsemiB
  have := isSemisimpleRing hsemiB
  have := isSimpleRing hprimeB
  set τ := tau hright hreg1 P hPa
  have hunit : ∀ s ∈ nonZeroDivisors (R ⧸ P), IsUnit (τ s) := fun s hs =>
    isUnit_tau hright hreg1 P hPa s (mem_nonZeroDivisors_iff.mp hs).2
  set τh := lift τ hunit
  set φ := (ι (B := R ⧸ P)).comp τh
  have hφ : Function.Injective φ := ι_injective.comp (RingHom.injective τh)
  have hφι : ∀ b, φ (ι b) = ι (τ b) := fun b => by
    simp only [φ, τh, RingHom.comp_apply, lift_ι]
  -- the chain `{r | r aᵐ ∈ G m} = R cₘ`
  set C : ℕ → Submodule R R := fun m => Submodule.comap (LinearMap.toSpanSingleton R R (a ^ m)) (G m)
  have hC : ∀ m r, r ∈ C m ↔ r * a ^ m ∈ G m := fun m r => by
    simp [C]
  set c : ℕ → R := fun m => Submodule.IsPrincipal.generator (C m)
  have hcC : ∀ m, c m * a ^ m ∈ G m := fun m =>
    (hC m _).mp (Submodule.IsPrincipal.generator_mem _)
  have hCc : ∀ m r, r * a ^ m ∈ G m → ∃ s, r = s * c m := fun m r h =>
    (Submodule.IsPrincipal.mem_iff_eq_smul_generator (C m)).mp ((hC m r).mpr h)
  have hstep : ∀ m, ∃ s, sig hright (c m) = s * c (m + 1) := fun m => hCc (m + 1) _ (by
    rw [pow_succ', ← mul_assoc, ← mul_sig, mul_assoc]
    exact hG3 m (Ideal.mul_mem_mul haP (hcC m)))
  -- ranks
  set h : ℕ → ℕ∞ := fun m => Order.height (Ideal.span {ι (mk (c m))})
  have hle1 : ∀ m, h m ≤ Order.height (Ideal.span {ι (τ (mk (c m)))}) := fun m => by
    rw [← hφι]
    exact height_span_le φ hφ _
  have hsub : ∀ m, Ideal.span {ι (τ (mk (c m)))} ≤ Ideal.span {ι (mk (c (m + 1)))} :=
    fun m => by
      obtain ⟨s, hs⟩ := hstep m
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
      exact ⟨ι (mk s), by rw [← map_mul, ← map_mul, tau_mk, hs]⟩
  have hle2 : ∀ m, Order.height (Ideal.span {ι (τ (mk (c m)))}) ≤ h (m + 1) := fun m =>
    Order.height_mono (hsub m)
  obtain ⟨N, hN⟩ := exists_stable h (fun m => (hle1 m).trans (hle2 m))
    (lt_top_iff_ne_top.mp (height_lt_top ⊤)) (fun m => Order.height_mono le_top)
  refine ⟨N, fun m hm => ?_⟩
  -- `Q ι(τ λₘ) = Q ι(λₘ₊₁)`
  have heq : Ideal.span {ι (τ (mk (c m)))} = Ideal.span {ι (mk (c (m + 1)))} := by
    by_contra hne
    have hlt := Order.height_strictMono (lt_of_le_of_ne (hsub m) hne) (height_lt_top _)
    exact absurd ((hN m hm).trans (hle1 m)) (not_le.mpr hlt)
  have hmem : ι (mk (c (m + 1))) ∈ Ideal.span {ι (τ (mk (c m)))} := by
    rw [heq]; exact Ideal.mem_span_singleton_self _
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hmem
  -- `τ λₘ` is regular
  obtain ⟨q, hq⟩ := exists_mul_mul_eq (ι (mk (c m)))
  have hreg' : τ (mk (c m)) * τh q * τ (mk (c m)) = τ (mk (c m)) := by
    have := congrArg τh hq
    rwa [map_mul, map_mul, lift_ι] at this
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (τh q)
  have hlam : mk (c (m + 1)) = mk (c (m + 1)) * (mk b * τ (mk (c m))) := by
    apply ι_injective
    rw [map_mul, ← hy, mul_assoc, ← map_mul, hb, ← mul_assoc, hreg']
  -- unwind
  intro g hg
  have hg' : g ∈ Ideal.span {a ^ (m + 1)} := pow_eq_span hPa (m + 1) ▸ hG2 (m + 1) hg
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hg'
  obtain ⟨s, rfl⟩ := hCc (m + 1) r hg
  set w := s * c (m + 1) * b
  have hdiff : s * c (m + 1) - w * sig hright (c m) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    calc mk (s * c (m + 1)) = mk s * mk (c (m + 1)) := map_mul _ _ _
      _ = mk s * (mk (c (m + 1)) * (mk b * τ (mk (c m)))) := by rw [← hlam]
      _ = mk (w * sig hright (c m)) := by
        rw [tau_mk]; simp only [w, map_mul, mul_assoc]; rfl
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp (hPa ▸ hdiff)
  refine Submodule.mem_sup.mpr ⟨w * a * (c m * a ^ m), Ideal.mul_mem_mul
    (P.mul_mem_left w haP) (hcC m), p * a ^ (m + 2), ?_, ?_⟩
  · rw [pow_eq_span hPa]
    exact Ideal.mem_span_singleton'.mpr ⟨p, rfl⟩
  · rw [eq_sub_iff_add_eq] at hp
    rw [← hp]
    calc w * a * (c m * a ^ m) + p * a ^ (m + 2)
        = w * (a * c m) * a ^ m + p * a * a ^ (m + 1) := by
          rw [pow_succ' a (m + 1)]; simp only [mul_assoc]
      _ = (p * a + w * sig hright (c m)) * a ^ (m + 1) := by
          rw [mul_sig hright, pow_succ' a m, add_mul]; simp only [mul_assoc]; rw [add_comm]

/-- **The `P`-adic completion of a left PIR at a prime `P = R a`** (`a` left regular) is a left
PIR. -/
theorem isPrincipalIdealRing_completion_of_prime {R : Type*} [Ring R] [IsPrincipalIdealRing R]
    (P : Ideal R) [P.IsTwoSided] (a : R) (hPa : P = Ideal.span {a}) (hP : P ≠ ⊤)
    (hreg : ∀ n (x : R), x * a ^ n = 0 → x = 0)
    (hprime : ∀ x y : R, (∀ r, x * r * y ∈ P) → x ∈ P ∨ y ∈ P) :
    IsPrincipalIdealRing (NCAdicCompletion P R) :=
  NCAdicCompletion.isPrincipalIdealRing_of_gradedStab P
    (gradedStab_of_prime P a hPa hP hreg hprime)

end PIRGradedPrime

end DartLean
