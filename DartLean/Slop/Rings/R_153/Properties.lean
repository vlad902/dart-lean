module

public import DartLean.Slop.Rings.R_153.Def
public import DartLean.Slop.Rings.R_153.Anti
public import DartLean.Slop.Completion.GaussDigits
public import DartLean.Slop.PI.PIStandardIdentity
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.PI.KaplanskyFull

@[expose] public section

/-! # `R_153`: ring-property facts

Proofs of `P_m` facts about `R_153` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open SkewPowerSeries

namespace R_153

/-- `1/2 ∈ ℚ(i)`. -/
noncomputable def half : GaussRat := gaussRatInv 2

theorem coe_half : ((half : GaussRat) : ℂ) = 2⁻¹ := by
  rw [half, coe_gaussRatInv (by norm_num)]
  rfl

/-- The "real part" `(a + ā)/2` of `a ∈ ℚ(i)`, as an element of `ℚ(i)`. -/
noncomputable def rePart (a : GaussRat) : GaussRat := (a + gaussConj a) * half

/-- The "imaginary part" `(a − ā)/(2i)` of `a ∈ ℚ(i)`, as an element of `ℚ(i)`. -/
noncomputable def imPart (a : GaussRat) : GaussRat := (a - gaussConj a) * half * (-gaussI)

theorem rePart_add_imPart (a : GaussRat) : rePart a + imPart a * gaussI = a := by
  apply Subtype.ext
  simp only [rePart, imPart, Subring.coe_add, Subring.coe_mul, Subring.coe_neg,
    AddSubgroupClass.coe_sub, coe_gaussConj, coe_half, coe_gaussI]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem gaussConj_rePart (a : GaussRat) : gaussConj (rePart a) = rePart a := by
  apply Subtype.ext
  simp only [rePart, Subring.coe_add, Subring.coe_mul, coe_gaussConj, coe_half, map_mul,
    map_add, Complex.conj_conj, map_inv₀, map_ofNat]
  ring

theorem gaussConj_imPart (a : GaussRat) : gaussConj (imPart a) = imPart a := by
  apply Subtype.ext
  simp only [imPart, Subring.coe_mul, Subring.coe_neg, AddSubgroupClass.coe_sub, coe_gaussConj,
    coe_half, coe_gaussI, map_mul, map_sub, map_neg, Complex.conj_conj, map_inv₀, map_ofNat,
    Complex.conj_I]
  ring

/-- `(h · C a)ₙ = hₙ a`. -/
theorem coeff_mul_C (h : R_153Series) (a : GaussRat) (n : ℕ) :
    (h * C a).coeff n = h.coeff n * a := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.mem_antidiagonal] at hpq
    have hq : q ≠ 0 := fun hq => hne (by subst hq; simp_all)
    simp [hq]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h

/-- `(h · x)₀ = 0`. -/
theorem coeff_zero_mul_X (h : R_153Series) : (h * X).coeff 0 = 0 := by
  rw [coeff_zero_mul, coeff_X]; simp

/-- `(h · x)ₙ₊₁ = σ(hₙ)`. -/
theorem coeff_succ_mul_X (h : R_153Series) (n : ℕ) :
    (h * X).coeff (n + 1) = gaussConj (h.coeff n) := by
  rw [coeff_mul, Finset.sum_eq_single (n, 1)]
  · simp
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.mem_antidiagonal] at hpq
    have hq : q ≠ 1 := fun hq => hne (by subst hq; simp only [Prod.mk.injEq, and_true]; omega)
    simp [hq]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h

/-- A series with `σ`-fixed coefficients, vanishing in odd degrees, is central in `S`. -/
theorem mem_center_of_coeff {f : R_153Series} (hfix : ∀ n, gaussConj (f.coeff n) = f.coeff n)
    (hodd : ∀ n, Odd n → f.coeff n = 0) : f ∈ Subring.center R_153Series := by
  have hiter : ∀ k n, (⇑gaussConj)^[k] (f.coeff n) = f.coeff n := by
    intro k n
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hiter' : ∀ (q : ℕ) (a : GaussRat), (⇑gaussConj)^[q] a * f.coeff q = a * f.coeff q := by
    intro q a
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | hq
    · rw [← two_mul, gaussConj_iterate_two_mul]
    · rw [hodd q hq, mul_zero, mul_zero]
  rw [Subring.mem_center_iff]
  intro g
  refine SkewPowerSeries.ext fun n => ?_
  rw [coeff_mul, coeff_mul]
  simp only [hiter, hiter']
  rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun pq _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  exact mul_comm _ _

/-- The series `∑_{n even} xⁿ uₙ`. -/
def evenPart (u : ℕ → GaussRat) : R_153Series := ofCoeff fun n => if Even n then u n else 0

theorem evenPart_mem_center {u : ℕ → GaussRat} (hu : ∀ n, gaussConj (u n) = u n) :
    evenPart u ∈ Subring.center R_153Series := by
  refine mem_center_of_coeff (fun n => ?_) (fun n hn => ?_)
  · simp only [evenPart, coeff_ofCoeff]
    split_ifs
    · exact hu n
    · exact map_zero _
  · simp [evenPart, Nat.not_even_iff_odd.mpr hn]

/-- **`S = ℚ(i)[[x; σ]]` is PI**: it is spanned over its centre by `1, i, x, xi`. -/
theorem P_51_series : P_51 R_153Series := by
  refine P51.P_51_of_span_module (Subring.center R_153Series) (B := R_153Series)
    (fun r b c => by simp only [Subring.smul_def, smul_eq_mul, mul_assoc])
    (fun r b c => by
      simp only [Subring.smul_def, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, (Subring.mem_center_iff.mp r.property b)])
    ![1, C gaussI, X, X * C gaussI] fun b => ?_
  set u1 : ℕ → GaussRat := fun n => rePart (b.coeff n)
  set u2 : ℕ → GaussRat := fun n => imPart (b.coeff n)
  set u3 : ℕ → GaussRat := fun n => rePart (b.coeff (n + 1))
  set u4 : ℕ → GaussRat := fun n => imPart (b.coeff (n + 1))
  have hb : b = evenPart u1 * 1 + evenPart u2 * C gaussI + evenPart u3 * X
      + evenPart u4 * (X * C gaussI) := by
    rw [mul_one, ← mul_assoc]
    refine SkewPowerSeries.ext fun n => ?_
    simp only [coeff_add, coeff_mul_C]
    rcases n with _ | m
    · simp only [coeff_zero_mul_X, zero_mul, add_zero, evenPart, coeff_ofCoeff,
        Even.zero, u1, u2, ite_true]
      exact (rePart_add_imPart _).symm
    · simp only [coeff_succ_mul_X, evenPart, coeff_ofCoeff, u1, u2, u3, u4]
      rcases Nat.even_or_odd m with hm | hm
      · have h1 : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hm.add_one
        simp only [hm, h1, ite_true, ite_false, zero_mul, zero_add, gaussConj_rePart,
          gaussConj_imPart]
        exact (rePart_add_imPart _).symm
      · have h1 : Even (m + 1) := hm.add_one
        have h2 : ¬ Even m := Nat.not_even_iff_odd.mpr hm
        simp only [h1, h2, ite_true, ite_false, map_zero, zero_mul, add_zero]
        exact (rePart_add_imPart _).symm
  refine ⟨![⟨evenPart u1, evenPart_mem_center fun n => gaussConj_rePart _⟩,
    ⟨evenPart u2, evenPart_mem_center fun n => gaussConj_imPart _⟩,
    ⟨evenPart u3, evenPart_mem_center fun n => gaussConj_rePart _⟩,
    ⟨evenPart u4, evenPart_mem_center fun n => gaussConj_imPart _⟩], ?_⟩
  rw [Fin.sum_univ_four]
  exact hb

end R_153

/-- **`RING_000153` satisfies a polynomial identity** (`PROP_000051`): it is a subring of
`S = ℚ(i)[[x; σ]]`, which is generated over the central subring `ℚ[[x²]]` by `1, i, x, xi`, hence
satisfies the standard identity `s₅`. -/
@[dart_ring_property]
theorem P_51_R_153 : P_51 R_153 :=
  DartLean.PICentralSimple.P_51_of_injective R_153Sub.subtype Subtype.val_injective R_153.P_51_series

end

section

open SkewPowerSeries

/-! ### `RING_000153` is **not right Noetherian** (`PROP_000064`, `has_on_right = false`)

DART's recorded reason is `Logic (modules) 22` (a module-level rule the ring engine cannot
replay); the fact itself is elementary.  Let `π = 2 - i`, so `π⁻¹ ∉ V₁ = ℤ[i]_{(π)}`, and put
`aₖ = x·π⁻ᵏ ∈ R` (constant term `0`).  Then

* `aₖ = aₖ₊₁·π` with `π ∈ V₁ ⊆ R`, so `aₖR ⊆ aₖ₊₁R`;
* if `aₖ₊₁ = aₖ·c` with `c ∈ R`, comparing `x¹`-coefficients gives `π⁻ᵏ⁻¹ = π⁻ᵏ·c₀`, i.e.
  `c₀ = π⁻¹ ∈ V₁`, which is false.

So `a₀R ⊊ a₁R ⊊ ⋯` is a strictly ascending chain of (principal) right ideals, whose union is
`xS`. -/

namespace R_153

/-- `π = 2 - i ∈ ℚ(i)`. -/
def piQ : GaussRat :=
  ⟨(piGauss : ℂ), gaussLoc_le_GaussRat prime_piGauss (gaussInt_mem_gaussLoc prime_piGauss _)⟩

theorem piQ_mem_V₁ : ((piQ : GaussRat) : ℂ) ∈ V₁ := gaussInt_mem_gaussLoc prime_piGauss _

theorem piQ_ne_zero : ((piQ : GaussRat) : ℂ) ≠ 0 := by
  change (piGauss : ℂ) ≠ 0
  intro h
  have : piGauss = 0 := GaussianInt.toComplex_injective (by simpa using h)
  exact prime_piGauss.ne_zero this

/-- `π⁻¹ ∈ ℚ(i)`. -/
noncomputable def piInv : GaussRat := gaussRatInv piQ

theorem coe_piInv : ((piInv : GaussRat) : ℂ) = ((piQ : GaussRat) : ℂ)⁻¹ :=
  coe_gaussRatInv piQ_ne_zero

theorem piInv_notMem_V₁ : ((piInv : GaussRat) : ℂ) ∉ V₁ := by
  rw [coe_piInv]
  refine notMem_gaussLoc prime_piGauss (a := 1) (b := piGauss) dvd_rfl
    (fun h => prime_piGauss.not_isUnit (isUnit_of_dvd_one h)) ?_
  rw [GaussianInt.toComplex_one]
  exact inv_mul_cancel₀ piQ_ne_zero

/-- `aₖ = x·π⁻ᵏ ∈ R`. -/
noncomputable def chainElt (k : ℕ) : ↥R_153Sub :=
  ⟨X * C (piInv ^ k), by simp⟩

theorem chainElt_mul (k : ℕ) :
    chainElt (k + 1) * (⟨C piQ, by simpa using piQ_mem_V₁⟩ : ↥R_153Sub) = chainElt k := by
  apply Subtype.ext
  change X * C (piInv ^ (k + 1)) * C piQ = X * C (piInv ^ k)
  rw [mul_assoc, ← CHom_apply, ← CHom_apply, ← map_mul, CHom_apply, pow_succ, mul_assoc,
    piInv, gaussRatInv_mul piQ_ne_zero, mul_one]

theorem not_chainElt_succ (k : ℕ) (c : ↥R_153Sub) : chainElt k * c ≠ chainElt (k + 1) := by
  intro h
  have h1 := congrArg (fun f : ↥R_153Sub => ((f : R_153Series).coeff 1 : ℂ)) h
  simp only [chainElt] at h1
  change (((X * C (piInv ^ k) * (c : R_153Series)).coeff 1 : GaussRat) : ℂ) =
    (((X * C (piInv ^ (k + 1))).coeff 1 : GaussRat) : ℂ) at h1
  rw [mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_mul] at h1
  simp only [coeff_C, ite_true, Subring.coe_mul, SubmonoidClass.coe_pow, pow_succ] at h1
  have hq : ((piInv : GaussRat) : ℂ) ^ k ≠ 0 := by
    rw [coe_piInv]; exact pow_ne_zero _ (inv_ne_zero piQ_ne_zero)
  have hc : ((((c : R_153Series).coeff 0 : GaussRat) : ℂ)) = ((piInv : GaussRat) : ℂ) :=
    mul_left_cancel₀ hq h1
  exact piInv_notMem_V₁ (hc ▸ c.property)

/-- The strictly ascending chain `aₖR` of right ideals, as ideals of `Rᵐᵒᵖ`. -/
noncomputable def chainIdeal (k : ℕ) : Ideal (↥R_153Sub)ᵐᵒᵖ :=
  Ideal.span {MulOpposite.op (chainElt k)}

theorem chainIdeal_lt (k : ℕ) : chainIdeal k < chainIdeal (k + 1) := by
  rw [lt_iff_le_and_ne]
  constructor
  · rw [chainIdeal, Ideal.span_le, Set.singleton_subset_iff]
    refine Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op ⟨C piQ, by simpa using piQ_mem_V₁⟩, ?_⟩
    rw [← MulOpposite.op_mul, chainElt_mul]
  · intro h
    have hm : MulOpposite.op (chainElt (k + 1)) ∈ chainIdeal k :=
      h ▸ Ideal.subset_span rfl
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hm
    exact not_chainElt_succ k c.unop (by
      have := congrArg MulOpposite.unop hc
      simpa using this)

end R_153

/-- `RING_000153` is **not right Noetherian** (`PROP_000064`, `has_on_right = false`). -/
@[dart_ring_property]
theorem not_P_64_right_R_153 : ¬ P_64.right R_153 := by
  intro h
  change IsNoetherianRing (↥R_153Sub)ᵐᵒᵖ at h
  obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := (· > ·)) R_153.chainIdeal
  exact hn (R_153.chainIdeal_lt n)

end

section

namespace R_153

theorem coe_piGauss : ((piGauss : GaussianInt) : ℂ) = 2 - Complex.I := by
  simp [piGauss, GaussianInt.toComplex_def]; ring

theorem coe_piGaussBar : ((piGaussBar : GaussianInt) : ℂ) = 2 + Complex.I := by
  simp [piGaussBar, GaussianInt.toComplex_def]

theorem not_piGauss_dvd_piGaussBar : ¬ piGauss ∣ piGaussBar := by
  rintro ⟨k, hk⟩
  have h1 := congrArg Zsqrtd.re hk
  have h2 := congrArg Zsqrtd.im hk
  simp [piGauss, piGaussBar] at h1 h2
  omega

theorem inv_two_add_I_mem : ((2 : ℂ) + Complex.I)⁻¹ ∈ V₁ :=
  ⟨1, piGaussBar, not_piGauss_dvd_piGaussBar, by
    rw [coe_piGaussBar]
    simpa using inv_mul_cancel₀ (show (2 : ℂ) + Complex.I ≠ 0 from fun h => by
      have := congrArg Complex.re h
      simp at this)⟩

theorem inv_two_sub_I_notMem : ((2 : ℂ) - Complex.I)⁻¹ ∉ V₁ := by
  refine notMem_gaussLoc prime_piGauss (a := 1) (b := piGauss) dvd_rfl
    (fun h => prime_piGauss.not_isUnit (isUnit_of_dvd_one h)) ?_
  rw [coe_piGauss]
  simpa using inv_mul_cancel₀ (show (2 : ℂ) - Complex.I ≠ 0 from fun h => by
    have := congrArg Complex.re h
    simp at this)

end R_153

/-- **`RING_000153` is not duo on the right** (`PROP_000084`): the right ideal `xR` is not
two-sided.  For `c = 1/(2+i) ∈ V₁` we have `c·x = x·c̄` with `c̄ = 1/(2-i) ∉ V₁`, so `c·x ∉ xR`. -/
@[dart_ring_property]
theorem not_P_84_right_R_153 : ¬ P_84.right R_153 := by
  intro h
  let x : R_153 := R_153X
  have h2 : (Ideal.span {MulOpposite.op x} : Ideal R_153ᵐᵒᵖ).IsTwoSided :=
    h (Ideal.span {MulOpposite.op x})
  let a : GaussRat := ⟨((2 : ℂ) + Complex.I)⁻¹, V₁_le_GaussRat R_153.inv_two_add_I_mem⟩
  have hcR : (SkewPowerSeries.C a : R_153Series) ∈ R_153Sub := by
    simpa [a] using R_153.inv_two_add_I_mem
  let c : R_153 := ⟨_, hcR⟩
  have hm : MulOpposite.op x * MulOpposite.op c ∈
      (Ideal.span {MulOpposite.op x} : Ideal R_153ᵐᵒᵖ) :=
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [← MulOpposite.op_mul, Ideal.mem_span_singleton'] at hm
  obtain ⟨t, ht⟩ := hm
  have ht' : x * t.unop = c * x := by
    have := congrArg MulOpposite.unop ht
    simpa using this
  let g : ↥R_153Sub := t.unop
  have hS : (SkewPowerSeries.X : R_153Series) * (g : R_153Series)
      = SkewPowerSeries.C a * SkewPowerSeries.X := congrArg Subtype.val ht'
  rw [SkewPowerSeries.C_mul_X] at hS
  have h0 := congrArg (fun f : R_153Series => f.coeff 1) hS
  simp only [SkewPowerSeries.coeff_succ_X_mul (n := 0)] at h0
  have hmem : ((g : R_153Series).coeff 0 : ℂ) ∈ V₁ := g.property
  rw [h0] at hmem
  simp only [SkewPowerSeries.coeff_C, ite_true, coe_gaussConj] at hmem
  apply R_153.inv_two_sub_I_notMem
  convert hmem using 1
  simp [a, Complex.ext_iff]

end

section

/-- **`RING_000153` is not countable** (`PROP_000149`): `ℕ → ℚ(i)` embeds as the series with
constant term `0`, which lie in `R_153` (constant term in `T`). -/
@[dart_ring_property]
theorem not_P_149_R_153 : ¬ P_149 R_153 := fun h => by
  have hc : Countable R_153 := h
  have hu := uncountable_nat_arrow (A := GaussRat)
  let g : (ℕ → GaussRat) → R_153 := fun a =>
    ⟨SkewPowerSeries.ofCoeff fun n => Nat.casesOn n 0 a, by simp⟩
  have hg : Function.Injective g := fun a b hab => by
    funext n
    have := congrArg (fun f : R_153 => (Subtype.val (show ↥R_153Sub from f)).coeff (n + 1)) hab
    simpa [g] using this
  exact not_countable (α := ℕ → GaussRat) (hg.countable)

end

section

open SkewPowerSeries GaussApprox GaussDigits

namespace R_153

/-- The constant term of an element of `R_153`, in `ℂ`. -/
def c0 (f : R_153) : ℂ := ((((show ↥R_153Sub from f) : R_153Series).coeff 0 : GaussRat) : ℂ)

theorem c0_mem_V₁ (f : R_153) : c0 f ∈ V₁ := (show ↥R_153Sub from f).property

theorem c0_mem_GaussRat (f : R_153) : c0 f ∈ GaussRat :=
  ((((show ↥R_153Sub from f) : R_153Series).coeff 0 : GaussRat)).property

theorem c0_add (f g : R_153) : c0 (f + g) = c0 f + c0 g := by
  simp only [c0]; rfl

theorem c0_sub (f g : R_153) : c0 (f - g) = c0 f - c0 g := by
  simp only [c0]; rfl

theorem c0_mul (f g : R_153) : c0 (f * g) = c0 f * c0 g := by
  change ((((show ↥R_153Sub from f).val * (show ↥R_153Sub from g).val).coeff 0 : GaussRat) : ℂ) = _
  rw [coeff_zero_mul, Subring.coe_mul]; rfl

theorem c0_zero : c0 0 = 0 := by
  change (((0 : R_153Series).coeff 0 : GaussRat) : ℂ) = 0
  simp

/-- `I_k = {f : f₀ ∈ πᵏ V₁}`, a left ideal of `R_153`. -/
def Ik (k : ℕ) : Ideal R_153 where
  carrier := {f | ∃ t ∈ V₁, c0 f = piC ^ k * t}
  add_mem' := by
    rintro f g ⟨t, ht, hf⟩ ⟨u, hu, hg⟩
    refine ⟨t + u, V₁.add_mem ht hu, ?_⟩
    rw [c0_add, hf, hg]; ring
  zero_mem' := ⟨0, V₁.zero_mem, by rw [c0_zero, mul_zero]⟩
  smul_mem' := by
    rintro c f ⟨t, ht, hf⟩
    refine ⟨c0 c * t, V₁.mul_mem (c0_mem_V₁ c) ht, ?_⟩
    change c0 (c * f) = _
    rw [c0_mul, hf]; ring

/-- A Gaussian integer, as an element of `ℚ(i)`. -/
def gi (z : GaussianInt) : GaussRat := ⟨(z : ℂ), V₁_le_GaussRat (gaussInt_mem_gaussLoc _ z)⟩

/-- A Gaussian integer, as a constant of `R_153`. -/
def cR (z : GaussianInt) : R_153 :=
  ⟨C (gi z), mem_R_153Sub.mpr (by
    rw [coeff_C, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; exact gaussInt_mem_gaussLoc prime_piGauss z)⟩

theorem c0_cR (z : GaussianInt) : c0 (cR z) = (z : ℂ) := by
  change (((C (gi z) : R_153Series).coeff 0 : GaussRat) : ℂ) = _
  rw [coeff_C, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; rfl

theorem sub_cR_mem_Ik {x : R_153} {z : GaussianInt} {k : ℕ}
    (h : ∃ w : GaussianInt, c0 x - (z : ℂ) = piC ^ k * (w : ℂ)) : x - cR z ∈ Ik k := by
  obtain ⟨w, hw⟩ := h
  refine ⟨(w : ℂ), gaussInt_mem_gaussLoc _ w, ?_⟩
  rw [c0_sub, c0_cR]
  exact hw

theorem cR_sub_cR_mem_Ik (d : Set ℕ) {k K : ℕ} (hkK : k ≤ K) :
    cR (cd d K) - cR (cd d k) ∈ Ik k := by
  obtain ⟨w, hw⟩ := pow_dvd_cd_sub d hkK
  refine sub_cR_mem_Ik ⟨w, ?_⟩
  rw [c0_cR, ← GaussianInt.toComplex_sub, hw, GaussianInt.toComplex_mul, map_pow]

end R_153

open R_153 in
/-- **`RING_000153` is not left linearly compact** (`PROP_000170`).  With `I_k = {f : f₀ ∈ πᵏV₁}`
(`π = 2 − i`) and, for every set `d ⊆ ℕ`, `c_k(d) = ∑_{j<k, j∈d} πʲ`, the system
`x ≡ c_k(d) (mod I_k)` is finitely solvable (by `c_K(d)`, `K` large).  A solution `x(d)` has
`x(d)₀ ∈ V₁ ⊆ ℚ(i)`, and `d ↦ x(d)₀` is injective (at the first index `j` where `d, d'` differ,
`x(d)₀ = x(d')₀` would give `±πʲ ∈ πʲ⁺¹V₁`, i.e. `1/π ∈ V₁`).  But `ℚ(i)` is countable and
`Set ℕ` is not. -/
@[dart_ring_property]
theorem not_P_170_left_R_153 : ¬ P_170.left R_153 := by
  intro h
  have hsol : ∀ d : Set ℕ, ∃ x : R_153, ∀ k, x - cR (cd d k) ∈ Ik k := by
    intro d
    refine h ℕ Ik (fun k => cR (cd d k)) fun s => ⟨cR (cd d (s.sup id)), fun k hk => ?_⟩
    exact cR_sub_cR_mem_Ik d (Finset.le_sup (f := id) hk)
  choose x hx using hsol
  refine not_injective_gaussRat (fun d => c0 (x d)) (fun d => c0_mem_GaussRat (x d)) ?_
  intro d d' hy
  by_contra hne
  obtain ⟨j, ε, hε, hdiff⟩ := exists_cd_sub hne
  obtain ⟨t, ht, htd⟩ := hx d (j + 1)
  obtain ⟨t', ht', htd'⟩ := hx d' (j + 1)
  rw [c0_sub, c0_cR] at htd htd'
  refine not_eps_pow_mem (j := j) hε (V₁.sub_mem ht' ht) ?_
  rw [← hdiff]
  simp only at hy
  linear_combination htd' - htd + hy

/-- **`RING_000153` is not right linearly compact** (`PROP_000170`), by the anti-automorphism
`τ`. -/
@[dart_ring_property]
theorem not_P_170_right_R_153 : ¬ P_170.right R_153 := fun h =>
  not_P_170_left_R_153 (R_153.left_iff_right.mpr h)

end

end DartLean
