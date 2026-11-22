module

public import DartLean.Slop.Rings.R_119.Krull
public import DartLean.Slop.Socle.SocleDivisionQuotient
public import Mathlib.Analysis.Normed.Field.Lemmas

@[expose] public section

/-! # Left ideals of the Toeplitz–Jacobson algebra `R_119 = ℚ⟨x, y⟩/(xy − 1)`

An elementary description of the left ideals of `R = R_119`, enough for "hereditary" and
"Bézout" (no Leavitt-path-algebra theory).  Write `FM` for the socle (finitary matrices,
`R_119.FM`) and `φ = R_119Krull.lhom : R ↠ ℚ[t, t⁻¹]`, whose kernel is `FM`.

* `exists_x_pow_mul_eq_zero`: every `f ∈ FM` has finitely many rows, `xᴺ f = 0` for `N ≫ 0`.
* `eq_zero_of_mul_aeval_eq_zero`: for a nonzero polynomial `P`, `P(x)` is right regular
  (`r P(x) = 0 → r = 0`), via the Toeplitz representation (`x` acts locally nilpotently).
* `exists_generator`: every left ideal `I` contains `d` with `I = R d + (I ∩ FM)`, where `d ∈ FM`
  or `d` is right regular.  (The ideal `{Q ∈ ℚ[X] | ∃ z ∈ I, φ z = Q}` is principal, `= (P)`;
  `d = xᴺ z₀` with `φ z₀ = P`, which equals `xᴺ P(x)` once `xᴺ` kills `z₀ − P(x) ∈ FM`.)
* `projective_of_isAtom`: every minimal left ideal is `R f` with `f² = f`.
* `projective_of_le_FM`: every left ideal inside `FM` is projective (it is semisimple).
* `span_sup_span_eq_of_mem_FM`: for `k ∈ FM` with `xᴺ k = 0`, `R a + R k = R (yᴺ a + k)`. -/

namespace DartLean

namespace R_119

open R_119.NF R_119 R_119Krull LaurentPolynomial Polynomial

attribute [local instance] R_119.instStarRing119

local notation "xx" => R_119.x
local notation "yy" => R_119.y

/-! ### Finitary matrices have finitely many rows -/

theorem mul_mem_FM {f : R_119} (hf : f ∈ FM) (z : R_119) : f * z ∈ FM := by
  induction hf using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨p, rfl⟩ := hw
      exact E_mul_mem_FM p.1 p.2 z
  | zero => rw [zero_mul]; exact FM.zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact FM.add_mem ha hb
  | smul a w _ hw => rw [smul_eq_mul, mul_assoc]; exact FM.mul_mem_left a hw

theorem star_mem_FM {f : R_119} (hf : f ∈ FM) : star f ∈ FM := by
  induction hf using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨p, rfl⟩ := hw
      rw [star_E]
      exact E_mem_FM _ _
  | zero => rw [star_zero]; exact FM.zero_mem
  | add a b _ _ ha hb => rw [star_add]; exact FM.add_mem ha hb
  | smul a w _ hw => rw [smul_eq_mul, star_mul]; exact mul_mem_FM hw _

theorem E_mul_y_pow (i j : ℕ) : E i j * yy ^ (j + 1) = 0 := by
  have h : xx ^ j * yy ^ (j + 1) = yy := by
    rw [pow_succ, ← mul_assoc, x_pow_mul_y_pow, one_mul]
  rw [E, mul_assoc, h, mul_assoc, e_mul_y, mul_zero]

theorem mul_y_pow_mono {f : R_119} {N M : ℕ} (h : f * yy ^ N = 0) (hNM : N ≤ M) :
    f * yy ^ M = 0 := by
  rw [← Nat.add_sub_cancel' hNM, pow_add, ← mul_assoc, h, zero_mul]

theorem exists_mul_y_pow_eq_zero {f : R_119} (hf : f ∈ FM) : ∃ N : ℕ, f * yy ^ N = 0 := by
  induction hf using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨p, rfl⟩ := hw
      exact ⟨p.2 + 1, E_mul_y_pow _ _⟩
  | zero => exact ⟨0, zero_mul _⟩
  | add a b _ _ ha hb =>
      obtain ⟨N, hN⟩ := ha
      obtain ⟨M, hM⟩ := hb
      exact ⟨max N M, by rw [add_mul, mul_y_pow_mono hN (le_max_left N M),
        mul_y_pow_mono hM (le_max_right N M), add_zero]⟩
  | smul a w _ hw =>
      obtain ⟨N, hN⟩ := hw
      exact ⟨N, by rw [smul_eq_mul, mul_assoc, hN, mul_zero]⟩

/-- **A finitary matrix has finitely many nonzero rows**: `xᴺ f = 0` for `N ≫ 0`. -/
theorem exists_x_pow_mul_eq_zero {f : R_119} (hf : f ∈ FM) : ∃ N : ℕ, xx ^ N * f = 0 := by
  obtain ⟨N, hN⟩ := exists_mul_y_pow_eq_zero (star_mem_FM hf)
  refine ⟨N, ?_⟩
  have := congrArg star hN
  rwa [star_mul, star_star, star_pow, star_y_119, star_zero] at this

/-! ### Nonzero polynomials in `x` are right regular -/

theorem x_mul_aeval (S : ℚ[X]) : xx * aeval xx S = aeval xx S * xx := by
  calc xx * aeval xx S = aeval xx (X * S) := by rw [map_mul, aeval_X]
    _ = aeval xx (S * X) := by rw [mul_comm]
    _ = aeval xx S * xx := by rw [map_mul, aeval_X]

theorem eq_zero_of_forall_rep_single {r : R_119}
    (h : ∀ j : ℕ, R_119.rep r (Finsupp.single j (1 : ℚ)) = 0) : r = 0 := by
  refine rep_injective (Finsupp.lhom_ext fun n c => ?_)
  rw [map_zero, LinearMap.zero_apply,
    show (Finsupp.single n c : ℕ →₀ ℚ) = c • Finsupp.single n (1 : ℚ) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, h n, smul_zero]

/-- Base case: `P(0) ≠ 0`.  Writing `P = c − X S`, `r P(x) = 0` gives `cⁿ r = r Sⁿ(x) xⁿ`, and
`xⁿ` kills `e_j` for `n > j`. -/
theorem eq_zero_of_mul_aeval_eq_zero_of_coeff {P : ℚ[X]} (hP : P.coeff 0 ≠ 0) {r : R_119}
    (h : r * aeval xx P = 0) : r = 0 := by
  set c := P.coeff 0
  have hdvd : X ∣ Polynomial.C c - P := by
    rw [X_dvd_iff, coeff_sub, coeff_C_zero, sub_self]
  obtain ⟨S, hS⟩ := hdvd
  set s := aeval xx S
  have hPeq : aeval xx P = algebraMap ℚ R_119 c - s * xx := by
    have : P = Polynomial.C c - X * S := by rw [← hS]; ring
    rw [this, map_sub, aeval_C, map_mul, aeval_X, x_mul_aeval]
  have hc : c • r = r * (s * xx) := by
    rw [hPeq, mul_sub, sub_eq_zero, ← Algebra.commutes, ← Algebra.smul_def] at h
    exact h
  have hpow : ∀ n : ℕ, c ^ n • r = r * (s ^ n * xx ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hcomm : Commute s xx := (x_mul_aeval S).symm
        have key : s * xx * (s ^ n * xx ^ n) = s ^ (n + 1) * xx ^ (n + 1) := by
          calc s * xx * (s ^ n * xx ^ n) = s * ((xx * s ^ n) * xx ^ n) := by
                simp only [mul_assoc]
            _ = s * ((s ^ n * xx) * xx ^ n) := by rw [← (hcomm.pow_left n).eq]
            _ = s ^ (n + 1) * xx ^ (n + 1) := by
                rw [pow_succ' s, pow_succ' xx]; simp only [mul_assoc]
        rw [pow_succ', mul_smul, ih, ← smul_mul_assoc, hc, mul_assoc, key]
  refine eq_zero_of_forall_rep_single fun j => ?_
  have h1 := congrArg (fun z => R_119.rep z (Finsupp.single j (1 : ℚ))) (hpow (j + 1))
  simp only [map_smul, LinearMap.smul_apply, map_mul, mul_apply_eq_comp, map_pow,
    R_119.rep_x, shiftL_pow_single, Nat.not_succ_le_self, ↓reduceIte, map_zero] at h1
  exact (smul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hP)

/-- **`P(x)` is right regular for every nonzero polynomial `P`.** -/
theorem eq_zero_of_mul_aeval_eq_zero {P : ℚ[X]} (hP : P ≠ 0) {r : R_119}
    (h : r * aeval xx P = 0) : r = 0 := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P r with
  | _ n ih =>
    by_cases h0 : P.coeff 0 = 0
    · obtain ⟨Q, rfl⟩ := X_dvd_iff.mpr h0
      have hQ : Q ≠ 0 := by rintro rfl; exact hP (mul_zero _)
      have hdeg : Q.natDegree < n := by
        rw [← hn, natDegree_X_mul hQ]
        omega
      rw [map_mul, aeval_X, ← mul_assoc] at h
      have hrx := ih _ hdeg hQ h rfl
      rw [← mul_one r, ← R_119.x_mul_y, ← mul_assoc, hrx, zero_mul]
    · exact eq_zero_of_mul_aeval_eq_zero_of_coeff h0 h

/-! ### A generator modulo the socle -/

theorem lhom_aeval (Q : ℚ[X]) : lhom (aeval xx Q) = toLaurent Q := by
  have : (lhom.comp (aeval xx) : ℚ[X] →ₐ[ℚ] LaurentPolynomial ℚ) = toLaurentAlg :=
    Polynomial.algHom_ext (by
      rw [AlgHom.comp_apply, aeval_X, lhom_x, toLaurentAlg_apply, toLaurent_X])
  rw [← toLaurentAlg_apply, ← this, AlgHom.comp_apply]

theorem lhom_x_pow (n : ℕ) : lhom (xx ^ n) = T n := by
  rw [map_pow, lhom_x, T_pow, mul_one]

/-- The polynomials `Q` such that `Q(t)` is the symbol of an element of the left ideal `I`. -/
noncomputable def polyIdeal (I : Ideal R_119) : Ideal ℚ[X] where
  carrier := {Q | ∃ z ∈ I, lhom z = toLaurent Q}
  add_mem' := by
    rintro Q₁ Q₂ ⟨z₁, h₁, e₁⟩ ⟨z₂, h₂, e₂⟩
    exact ⟨z₁ + z₂, I.add_mem h₁ h₂, by rw [map_add, map_add, e₁, e₂]⟩
  zero_mem' := ⟨0, I.zero_mem, by rw [map_zero, map_zero]⟩
  smul_mem' := by
    rintro S Q ⟨z, hz, e⟩
    exact ⟨aeval xx S * z, I.mul_mem_left _ hz, by
      rw [map_mul, lhom_aeval, e, smul_eq_mul, map_mul]⟩

/-- **Every left ideal is `R d + (I ∩ FM)`**, with `d ∈ FM` or `d` right regular. -/
theorem exists_generator (I : Ideal R_119) :
    ∃ d ∈ I, (∀ z ∈ I, ∃ r : R_119, z - r * d ∈ FM) ∧
      (d ∈ FM ∨ ∀ r : R_119, r * d = 0 → r = 0) := by
  set J := polyIdeal I
  set P := Submodule.IsPrincipal.generator J
  have hPJ : P ∈ J := Submodule.IsPrincipal.generator_mem J
  obtain ⟨z₀, hz₀I, hz₀⟩ := hPJ
  have hdiff : z₀ - aeval xx P ∈ FM :=
    mem_FM_of_lhom_eq_zero (by rw [map_sub, hz₀, lhom_aeval, sub_self])
  obtain ⟨N, hN⟩ := exists_x_pow_mul_eq_zero hdiff
  have hd : xx ^ N * z₀ = xx ^ N * aeval xx P := by
    rw [mul_sub, sub_eq_zero] at hN
    exact hN
  have hlhom_d : lhom (xx ^ N * z₀) = T N * toLaurent P := by
    rw [map_mul, lhom_x_pow, hz₀]
  refine ⟨xx ^ N * z₀, I.mul_mem_left _ hz₀I, fun z hz => ?_, ?_⟩
  · obtain ⟨n, f', hf'⟩ := exists_T_pow (lhom z)
    have hf'J : f' ∈ J := ⟨xx ^ n * z, I.mul_mem_left _ hz, by
      rw [map_mul, lhom_x_pow, hf', mul_comm]⟩
    obtain ⟨S, hS⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator J).mp hf'J
    rw [smul_eq_mul] at hS
    obtain ⟨r, hr⟩ := lhom_surjective (toLaurent S * T (-((n : ℤ) + N)))
    refine ⟨r, mem_FM_of_lhom_eq_zero ?_⟩
    have hT : (T (-((n : ℤ) + N)) * T (N : ℤ) * T (n : ℤ) : LaurentPolynomial ℚ) = 1 := by
      rw [← T_add, ← T_add, show -((n : ℤ) + N) + N + n = 0 by ring, T_zero]
    have hz : lhom z = lhom z * T n * T (-(n : ℤ)) := by
      rw [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
    rw [map_sub, map_mul, hr, hlhom_d, hz, ← hf', hS, map_mul, sub_eq_zero]
    calc toLaurent S * toLaurent P * T (-(n : ℤ))
        = toLaurent S * toLaurent P * T (-(n : ℤ)) *
            (T (-((n : ℤ) + N)) * T (N : ℤ) * T (n : ℤ)) := by rw [hT, mul_one]
      _ = toLaurent S * T (-((n : ℤ) + N)) * (T N * toLaurent P) *
            (T (-(n : ℤ)) * T (n : ℤ)) := by ring
      _ = toLaurent S * T (-((n : ℤ) + N)) * (T N * toLaurent P) := by
            rw [← T_add, neg_add_cancel, T_zero, mul_one]
  · by_cases hP : P = 0
    · left
      exact mem_FM_of_lhom_eq_zero (by rw [hlhom_d, hP, map_zero, mul_zero])
    · right
      intro r hr
      rw [hd, ← mul_assoc] at hr
      have h1 := eq_zero_of_mul_aeval_eq_zero hP hr
      rw [← mul_one r, ← x_pow_mul_y_pow N, ← mul_assoc, h1, zero_mul]

/-! ### Left ideals inside the socle are projective -/

theorem e_mul_e : e * e = e := by
  have hxe : xx * e = 0 := by
    rw [e, mul_sub, mul_one, ← mul_assoc, R_119.x_mul_y, one_mul, sub_self]
  rw [e, sub_mul, one_mul, mul_assoc, ← e, hxe, mul_zero, sub_zero]

/-- **Every minimal left ideal of `R_119` is `R f` for an idempotent `f`**, hence projective. -/
theorem projective_of_isAtom {J : Ideal R_119} (hJ : IsAtom J) : Module.Projective R_119 J := by
  obtain ⟨s, hsJ, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ.1
  obtain ⟨n, c, hn⟩ := exists_ne_zero_rep_single hs0
  obtain ⟨b, hb⟩ := exists_rep_eq (R_119.rep s (Finsupp.single n c)) (Finsupp.single 0 (1 : ℚ)) hn
  obtain ⟨d, hd⟩ := exists_rep_eq (Finsupp.single (0 : ℕ) (1 : ℚ)) (Finsupp.single n c)
    (Finsupp.single_ne_zero.mpr one_ne_zero)
  have hfix : R_119.rep (b * s * d) (Finsupp.single 0 (1 : ℚ)) = Finsupp.single 0 (1 : ℚ) := by
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hd, hb]
  have hede := e_mul_mul_e (b * s * d) hfix
  set u := e * b * s
  have hu : u * (d * e) = e := by
    calc u * (d * e) = e * (b * s * d) * e := by simp only [u, mul_assoc]
      _ = e := hede
  set f := d * e * u
  have hff : IsIdempotentElem f := by
    change d * e * u * (d * e * u) = d * e * u
    calc d * e * u * (d * e * u) = d * e * (u * (d * e)) * u := by simp only [mul_assoc]
      _ = d * e * u := by rw [hu, mul_assoc d e e, e_mul_e]
  have hfJ : f ∈ J := by
    have : f = d * e * e * b * s := by simp only [f, u, mul_assoc]
    rw [this]
    exact J.mul_mem_left _ hsJ
  have hf0 : f ≠ 0 := by
    intro h0
    have hu0 : u ≠ 0 := by
      intro h; rw [h, zero_mul] at hu; exact e_ne_zero hu.symm
    have : u * f = u := by
      calc u * f = u * (d * e) * u := by simp only [f, mul_assoc]
        _ = u := by rw [hu]; simp only [u, ← mul_assoc, e_mul_e]
    rw [h0, mul_zero] at this
    exact hu0 this.symm
  have heq : Ideal.span {f} = J := by
    rcases hJ.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hfJ) with h | h
    · exact absurd (Ideal.span_singleton_eq_bot.mp h) hf0
    · exact h
  have := SocleDiv.projective_span_idem hff
  exact Module.Projective.of_equiv (LinearEquiv.ofEq _ _ heq)

theorem FM_eq_soc : FM = SocleDiv.soc R_119 := by
  rw [← R_119_socle_eq, socle_eq_sSup_atoms]
  rfl

theorem isSemisimpleModule_of_le_FM {L : Ideal R_119} (hL : L ≤ FM) :
    IsSemisimpleModule R_119 L := by
  have := SocleDiv.isSemisimpleModule_soc (A := R_119)
  have hL' : L ≤ SocleDiv.soc R_119 := FM_eq_soc ▸ hL
  exact IsSemisimpleModule.of_injective (Submodule.inclusion hL')
    (Submodule.inclusion_injective hL')

/-- **Every left ideal inside the socle `FM` is projective.** -/
theorem projective_of_le_FM {L : Ideal R_119} (hL : L ≤ FM) : Module.Projective R_119 L := by
  have := isSemisimpleModule_of_le_FM hL
  obtain ⟨s, e, -, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R_119 L
  have hproj : ∀ m : s, Module.Projective R_119 m.val := by
    intro m
    have hsim := hs m
    have hinj : Function.Injective L.subtype := Subtype.val_injective
    let e' : m.val ≃ₗ[R_119] (m.val.map L.subtype) := Submodule.equivMapOfInjective _ hinj _
    have : IsSimpleModule R_119 (m.val.map L.subtype) := IsSimpleModule.congr e'.symm
    have hatom : IsAtom (m.val.map L.subtype : Ideal R_119) := isSimpleModule_iff_isAtom.mp this
    have := projective_of_isAtom hatom
    exact Module.Projective.of_equiv e'.symm
  exact Module.Projective.of_equiv e.symm

/-- **Bézout trick**: if `k ∈ FM` with `xᴺ k = 0`, then `R a + R k = R (yᴺ a + k)`. -/
theorem span_sup_span_eq_of_mem_FM (a : R_119) {k : R_119} (hk : k ∈ FM) :
    ∃ c : R_119, Ideal.span {a} ⊔ Ideal.span {k} = Ideal.span {c} := by
  obtain ⟨N, hN⟩ := exists_x_pow_mul_eq_zero hk
  refine ⟨yy ^ N * a + k, le_antisymm (sup_le ?_ ?_) ?_⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨xx ^ N, by rw [mul_add, ← mul_assoc, x_pow_mul_y_pow, one_mul, hN, add_zero]⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    refine ⟨1 - yy ^ N * xx ^ N, ?_⟩
    rw [sub_mul, one_mul, mul_assoc, mul_add, ← mul_assoc (xx ^ N), x_pow_mul_y_pow, one_mul,
      hN, add_zero]
    abel
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)))
      (Submodule.mem_sup_right (Ideal.mem_span_singleton_self k))

end R_119

end DartLean
