module

public import DartLean.Slop.Rings.R_120.Def
public import DartLean.Slop.OreExtension.SkewLaurent
public import DartLean.Slop.Radicals.RatHomCentral
public import DartLean.Slop.Radicals.PrimeRadical
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Action.End
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

/-! # Cohn's `ℚ[M]` has infinite classical Krull dimension

For `m ≥ 1` let `Tₘ = ℚ[tᵢ : i ∈ ℤ/m]`, with `ℤ` acting by `tᵢ ↦ t_{i+1}`, and
`Sₘ = Tₘ ∗ ℤ = Tₘ[z^{±1}; σ]` the skew group ring (a domain: it embeds in the skew Laurent
ring over `Frac Tₘ`).  `ψₘ : ℚ[M] → Sₘ`, `y ↦ z`, `xᵢ ↦ t_{-i} z^{-i}`, respects `y xᵢ = x_{i-1}`.
Reducing indices mod `m` is equivariant, so `ψₘ` factors through `ψ₂ₘ` and
`ker ψ₂ₘ ⊆ ker ψₘ`; the inclusion is strict since `x_{-m} - x₀ yᵐ ↦ (tₘ - t₀) zᵐ`.  Hence
`ker ψ₁ ⊋ ker ψ₂ ⊋ ker ψ₄ ⊋ ⋯` is an infinite descending chain of (completely) prime ideals.
-/

namespace DartLean

namespace R_120.Krull

open Multiplicative SkewMonoidAlgebra

/-- `Tₘ = ℚ[tᵢ : i ∈ ℤ/m]`. -/
def Tz (m : ℕ) : Type := MvPolynomial (ZMod m) ℚ

noncomputable instance (m : ℕ) : CommRing (Tz m) := inferInstanceAs (CommRing (MvPolynomial _ ℚ))

instance (m : ℕ) : IsDomain (Tz m) := inferInstanceAs (IsDomain (MvPolynomial (ZMod m) ℚ))

noncomputable instance (m : ℕ) : Algebra ℚ (Tz m) :=
  inferInstanceAs (Algebra ℚ (MvPolynomial (ZMod m) ℚ))

/-- `tᵢ`. -/
noncomputable def t {m : ℕ} (i : ZMod m) : Tz m := MvPolynomial.X i

/-- Index shift `tᵢ ↦ t_{i+k}`. -/
noncomputable def sh (m : ℕ) (k : ℤ) : Tz m →+* Tz m :=
  (MvPolynomial.rename (fun i : ZMod m => i + (k : ZMod m)) :
    MvPolynomial (ZMod m) ℚ →ₐ[ℚ] MvPolynomial (ZMod m) ℚ).toRingHom

theorem sh_sh (m : ℕ) (a b : ℤ) (x : Tz m) : sh m a (sh m b x) = sh m (a + b) x := by
  have key : ∀ y : MvPolynomial (ZMod m) ℚ,
      MvPolynomial.rename (fun i : ZMod m => i + (a : ZMod m))
        (MvPolynomial.rename (fun i : ZMod m => i + (b : ZMod m)) y) =
      MvPolynomial.rename (fun i : ZMod m => i + ((a + b : ℤ) : ZMod m)) y := fun y => by
    rw [MvPolynomial.rename_rename]
    exact congrArg (fun f => MvPolynomial.rename f y) (funext fun i => by
      simp only [Function.comp_apply]; push_cast; ring)
  exact key x

theorem sh_zero (m : ℕ) (x : Tz m) : sh m 0 x = x := by
  have key : ∀ y : MvPolynomial (ZMod m) ℚ,
      MvPolynomial.rename (fun i : ZMod m => i + ((0 : ℤ) : ZMod m)) y = y := fun y => by
    rw [show (fun i : ZMod m => i + ((0 : ℤ) : ZMod m)) = id from funext fun i => by simp]
    exact MvPolynomial.rename_id_apply y
  exact key x

theorem sh_t (m : ℕ) (k : ℤ) (i : ZMod m) : sh m k (t i) = t (i + (k : ZMod m)) :=
  MvPolynomial.rename_X _ _

noncomputable instance act (m : ℕ) : MulSemiringAction (Multiplicative ℤ) (Tz m) where
  smul g x := sh m (toAdd g) x
  one_smul x := sh_zero m x
  mul_smul g h x := by
    change sh m (toAdd g + toAdd h) x = sh m (toAdd g) (sh m (toAdd h) x)
    rw [sh_sh]
  smul_zero g := map_zero _
  smul_add g := map_add _
  smul_one g := map_one _
  smul_mul g := map_mul _

theorem smul_def (m : ℕ) (g : Multiplicative ℤ) (x : Tz m) : g • x = sh m (toAdd g) x := rfl

/-! ### The skew group ring and its embedding in a skew Laurent ring -/

/-- `Frac Tₘ`. -/
abbrev K (m : ℕ) : Type := FractionRing (Tz m)

noncomputable instance actK (m : ℕ) : MulSemiringAction (Multiplicative ℤ) (K m) :=
  MulSemiringAction.compHom (K m)
    ((IsFractionRing.ringEquivOfRingEquivHom (Tz m) (K m)).comp
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) (Tz m)))

noncomputable abbrev emb (m : ℕ) : Tz m →+* K m := algebraMap (Tz m) (K m)

lemma emb_injective (m : ℕ) : Function.Injective (emb m) := IsFractionRing.injective _ _

lemma smul_emb (m : ℕ) (g : Multiplicative ℤ) (x : Tz m) : g • emb m x = emb m (g • x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

/-- `Sₘ = Tₘ ∗ ℤ`. -/
abbrev S (m : ℕ) : Type := SkewMonoidAlgebra (Tz m) (Multiplicative ℤ)

/-- `Sₘ ↪ (Frac Tₘ)[z^{±1}; σ]`. -/
noncomputable def ι (m : ℕ) : S m →+* SkewLaurent (K m) :=
  liftNCRingHom ((singleOneRingHom : K m →+* SkewLaurent (K m)).comp (emb m))
    (of (K m) (Multiplicative ℤ)) (by
      intro x g
      simp only [RingHom.comp_apply, singleOneRingHom, of_apply]
      change single 1 _ * single g 1 = single g 1 * single 1 _
      rw [single_mul_single, single_mul_single, smul_one, mul_one, one_mul, mul_one, one_mul,
        smul_emb])

lemma ι_single (m : ℕ) (g : Multiplicative ℤ) (x : Tz m) :
    ι m (single g x) = single g (emb m x) := by
  change liftNC _ _ (single g x) = _
  rw [liftNC_single]
  change single 1 (emb m x) * single g 1 = _
  rw [single_mul_single, smul_one, mul_one, one_mul]

lemma cf_ι (m : ℕ) (s : S m) (n : ℤ) :
    SkewLaurent.cf (ι m s) n = emb m (s.coeff (ofAdd n)) := by
  classical
  induction s using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | add f g hf hg => rw [map_add, SkewLaurent.cf_add, hf, hg, coeff_add, Finsupp.add_apply,
      map_add]
  | single g x =>
    rw [ι_single]
    simp only [SkewLaurent.cf, coeff_single, Finsupp.single_apply]
    split_ifs <;> simp

lemma ι_injective (m : ℕ) : Function.Injective (ι m) := by
  intro s s' h
  apply SkewMonoidAlgebra.ext
  intro g
  apply emb_injective m
  rw [← ofAdd_toAdd g, ← cf_ι, ← cf_ι, h]

instance (m : ℕ) : NoZeroDivisors (S m) := (ι_injective m).noZeroDivisors _ (map_zero _)
  (map_mul _)

/-! ### `ψₘ : ℚ[M] → Sₘ` -/

/-- `z`. -/
noncomputable def Y (m : ℕ) : S m := single (ofAdd 1) 1

/-- `t_{-j} z^{-j}`. -/
noncomputable def X (m : ℕ) (j : ℤ) : S m := single (ofAdd (-j)) (t ((-j : ℤ) : ZMod m))

theorem Y_pow (m n : ℕ) : Y m ^ n = single (ofAdd (n : ℤ)) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, Y, single_mul_single, smul_one, mul_one, ← ofAdd_add]
    push_cast; rfl

theorem Y_pow_mul_X (m n : ℕ) (j : ℤ) : Y m ^ n * X m j = X m (j - n) := by
  rw [Y_pow, X, X, single_mul_single, one_mul, smul_def, toAdd_ofAdd, sh_t, ← ofAdd_add]
  congr 2
  · ring
  · push_cast; ring

/-- The image of a normal form `x_{l₁} ⋯ x_{l_k} yⁿ`. -/
noncomputable def gFun (m : ℕ) (p : M_120) : S m := (p.xs.map (X m)).prod * Y m ^ p.ys

/-- `M → Sₘ`, `y ↦ z`, `xᵢ ↦ t_{-i} z^{-i}`. -/
noncomputable def gHom (m : ℕ) : M_120 →* S m where
  toFun := gFun m
  map_one' := by simp [gFun, M_120.one_def]
  map_mul' p q := by
    obtain ⟨l, n⟩ := p
    obtain ⟨l', n'⟩ := q
    cases l' with
    | nil => simp [gFun, pow_add, mul_assoc]
    | cons j tl =>
      simp only [gFun, M_120.mul_cons, List.map_append, List.map_cons, List.prod_append,
        List.prod_cons]
      rw [← Y_pow_mul_X m n j]
      simp only [mul_assoc]

/-- `ψₘ`. -/
noncomputable def psi (m : ℕ) : R_120 →+* S m :=
  MonoidAlgebra.liftNCRingHom ((singleOneRingHom : Tz m →+* S m).comp (algebraMap ℚ (Tz m)))
    (gHom m) (fun x y => show Commute _ _ from rat_commute _ x (gHom m y))

theorem psi_single (m : ℕ) (p : M_120) :
    psi m (MonoidAlgebra.single p (1 : ℚ)) = gFun m p := by
  rw [psi, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  rfl

/-! ### Reduction mod `m` -/

/-- `T₂ₘ → Tₘ`. -/
noncomputable def red (m : ℕ) : Tz (2 * m) →+* Tz m :=
  (MvPolynomial.rename (ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod m)) :
    MvPolynomial (ZMod (2 * m)) ℚ →ₐ[ℚ] MvPolynomial (ZMod m) ℚ).toRingHom

theorem red_t (m : ℕ) (i : ZMod (2 * m)) :
    red m (t i) = t (ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod m) i) := MvPolynomial.rename_X _ _

theorem red_smul (m : ℕ) (g : Multiplicative ℤ) (x : Tz (2 * m)) :
    red m (g • x) = g • red m x := by
  rw [smul_def, smul_def]
  have key : ∀ y : MvPolynomial (ZMod (2 * m)) ℚ,
      MvPolynomial.rename (ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod m))
        (MvPolynomial.rename (fun i : ZMod (2 * m) => i + ((toAdd g : ℤ) : ZMod (2 * m))) y) =
      MvPolynomial.rename (fun i : ZMod m => i + ((toAdd g : ℤ) : ZMod m))
        (MvPolynomial.rename (ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod m)) y) := fun y => by
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    exact congrArg (fun f => MvPolynomial.rename f y) (funext fun i => by simp)
  exact key x

/-- `S₂ₘ → Sₘ`. -/
noncomputable def redS (m : ℕ) : S (2 * m) →+* S m :=
  liftNCRingHom ((singleOneRingHom : Tz m →+* S m).comp (red m))
    (of (Tz m) (Multiplicative ℤ)) (by
      intro x g
      simp only [RingHom.comp_apply, singleOneRingHom, of_apply]
      change single 1 _ * single g 1 = single g 1 * single 1 _
      rw [single_mul_single, single_mul_single, smul_one, mul_one, one_mul, mul_one, one_mul,
        red_smul])

lemma redS_single (m : ℕ) (g : Multiplicative ℤ) (x : Tz (2 * m)) :
    redS m (single g x) = single g (red m x) := by
  change liftNC _ _ (single g x) = _
  rw [liftNC_single]
  change single 1 (red m x) * single g 1 = _
  rw [single_mul_single, smul_one, mul_one, one_mul]

theorem redS_gFun (m : ℕ) (p : M_120) : redS m (gFun (2 * m) p) = gFun m p := by
  obtain ⟨l, n⟩ := p
  simp only [gFun, map_mul, map_pow, map_list_prod, List.map_map]
  congr 2
  · refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, X, redS_single, red_t, map_intCast]
  · rw [Y, Y, redS_single, RingHom.map_one]

theorem redS_comp_psi (m : ℕ) : (redS m).comp (psi (2 * m)) = psi m := by
  refine MonoidAlgebra.ringHom_ext (fun r => ?_) (fun p => ?_)
  · exact congrArg (fun f : ℚ →+* S m => f r)
      (RingHom.ext_rat ((redS m).comp ((psi (2 * m)).comp MonoidAlgebra.singleOneRingHom))
        ((psi m).comp MonoidAlgebra.singleOneRingHom))
  · rw [RingHom.comp_apply, psi_single, psi_single, redS_gFun]

/-! ### The chain -/

/-- `ker ψₘ`. -/
noncomputable def Kr (m : ℕ) : TwoSidedIdeal R_120 := TwoSidedIdeal.ker (psi m)

theorem Kr_isPrime (m : ℕ) : IsPrimeIdeal (Kr m) := isPrimeIdeal_ker (psi m)

theorem Kr_le (m : ℕ) : Kr (2 * m) ≤ Kr m := fun a ha => by
  change a ∈ TwoSidedIdeal.ker (psi m)
  rw [TwoSidedIdeal.mem_ker, ← redS_comp_psi, RingHom.comp_apply,
    (TwoSidedIdeal.mem_ker (f := psi (2 * m))).mp ha, map_zero]

/-- `w = x_{-k} - x₀ yᵏ`. -/
noncomputable def w (k : ℕ) : R_120 :=
  MonoidAlgebra.single (M_120.x (-(k : ℤ))) (1 : ℚ) -
    MonoidAlgebra.single (M_120.x 0) (1 : ℚ) * MonoidAlgebra.single M_120.y (1 : ℚ) ^ k

theorem psi_w (m k : ℕ) : psi m (w k) = single (ofAdd (k : ℤ)) (t (k : ZMod m) - t 0) := by
  rw [w, map_sub, map_mul, map_pow, psi_single, psi_single, psi_single]
  simp only [gFun, M_120.x, M_120.y, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, one_mul, pow_zero, pow_one]
  rw [Y_pow, X, X, single_mul_single, smul_def, toAdd_ofAdd]
  simp only [neg_neg, neg_zero, Int.cast_zero, ofAdd_zero, one_mul, map_one, mul_one,
    Int.cast_natCast]
  rw [sub_eq_add_neg, sub_eq_add_neg, single_add, single_neg]

theorem w_mem (m : ℕ) : w m ∈ Kr m := by
  change w m ∈ TwoSidedIdeal.ker (psi m)
  rw [TwoSidedIdeal.mem_ker, psi_w, ZMod.natCast_self, sub_self, single_zero]

theorem w_notMem (m : ℕ) (hm : 0 < m) : w m ∉ Kr (2 * m) := by
  change w m ∉ TwoSidedIdeal.ker (psi (2 * m))
  rw [TwoSidedIdeal.mem_ker, psi_w]
  intro h
  have h2 := congrArg (fun f : S (2 * m) => f.coeff (ofAdd (m : ℤ))) h
  simp only [coeff_single, Finsupp.single_eq_same, coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply, sub_eq_zero] at h2
  have := MvPolynomial.X_injective (σ := ZMod (2 * m)) (R := ℚ) h2
  rw [ZMod.natCast_eq_zero_iff] at this
  exact absurd (Nat.le_of_dvd hm this) (by omega)

theorem Kr_lt (m : ℕ) (hm : 0 < m) : Kr (2 * m) < Kr m :=
  lt_of_le_of_ne (Kr_le m) fun h => w_notMem m hm (h ▸ w_mem m)

end R_120.Krull

end DartLean
