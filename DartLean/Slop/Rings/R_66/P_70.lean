module

public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Rings.R_66.Noetherian
public import Mathlib.Tactic.NoncommRing
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

namespace DartLean

open Polynomial

/-! # `PROP_000070` ("hereditary") for `RING_000066`: `A₁(ℚ)` is hereditary

`gl.dim A₁(F) = 1` for `char F = 0` is **Rinehart's theorem**: G. S. Rinehart, *Note on the global
dimension of a certain ring*, Proc. Amer. Math. Soc. **13** (1962), 341–346 (Proposition 2).  DART
records the cell citing McConnell–Robson, *Noncommutative Noetherian Rings*, p. 250, whose route
(7.5.5: `gl.dim` of a simple Ore extension) needs noncommutative flat dimension, Ore localization
and the affiliated-prime theory of §6.9.  None of that is used here: Rinehart's own argument is
short and elementary, and the version below shortens it further.

The formalization has four parts.

1. **Lemma 1** (`eq_span_of_mem_Ymap_irreducible`).  A *proper* left ideal `I` containing an
   irreducible `p(y) ∈ ℚ[y]` equals `A₁·p(y)`.  Rinehart proves this from the PBW normal form
   `θ = Σ fᵢ(y)xⁱ`; here it runs instead on the `ad y` leading-symbol calculus already set up in
   `Rings/R_66/Noetherian.lean`, so no normal form is needed.  The chain `lcIdeal I k` starts at
   the maximal ideal `(p)`, so if it ever grew it would jump to `⊤`; the witness `W` of
   `1 ∈ lcIdeal I (m+1)` then satisfies `(ad y)^m W = u(y) - x` (because `ker (ad y) = ℚ[y]`), and
   `p(y)·W - c⁻¹xᵐ⁺¹p(y) ∈ I` has `x`-order `≤ m` with symbol `p·u + p'`.  Hence `p ∣ p'`, which
   fails in characteristic `0`.  `exists_right_comb_of_not_mem` mirrors this on the right through
   the anti-automorphism `σ : x ↦ -x, y ↦ y`, which fixes `ℚ[y]` pointwise.

2. **The key step** (`projective_sup_span_of_irreducible`).  If `J` is a projective left ideal and
   `p(y)φ ∈ J` with `p` irreducible, then `J + A₁φ` is projective.  Rinehart deduces this from the
   long exact sequence of `0 → J → J + A₁φ → A₁/A₁p(y) → 0` bootstrapped through `gl.dim ≤ 2`
   (his Proposition 1, an explicit Koszul resolution over `A₁ ⊗ A₁*`).  That is unnecessary: the
   surjection `J ⊕ A₁ ↠ J + A₁φ`, `(a, r) ↦ a + rφ`, has kernel `≅ A₁` (part 1 identifies the
   colon ideal `(J : φ)` as `A₁p(y)`), and it splits exactly when
   `1 ∈ p(y)A₁ + {θ(p(y)φ) | θ ∈ Hom_{A₁}(J, A₁)}`.  That right ideal contains `p(y)A₁` properly
   — this is Rinehart's Lemma 2, sharpened to `exists_hom_apply_not_mem`: if every `θ` landed in
   `p(y)A₁` then a projectivity section of `J` could be divided by `p(y)`, putting `φ` into `J` —
   so the right-handed Lemma 1 makes it all of `A₁`.

3. **Peeling** (`projective_sup_span_of_Ymap_mem`).  Factoring an arbitrary `0 ≠ q ∈ ℚ[y]` into
   irreducibles turns step 2 into: `q(y)φ ∈ J`, `J` projective ⟹ `J + A₁φ` projective.

4. **The filtration** (`R_66_isLeftHereditary`).  `Rings/R_66/Noetherian.lean` produces witnesses
   `W 0, …, W N` with `I = A₁W 0 + ⋯ + A₁W N`, where `W k` has leading symbol the generator `g k`
   of `lcIdeal I k`, and `g (k+1) ∣ g k`.  Rinehart's relation (6) — `dₖ(y)·W (k+1)` lies in the
   span of `W 0, …, W k`, where `dₖ = gₖ/gₖ₊₁` — lets the partial spans be built up one step 3 at
   a time, starting from the principal (hence free or zero) ideal `A₁W 0`.

The right-handed cell is free from `R_66_ringEquivOp` (the anti-automorphism `x ↔ y`). -/

namespace R_66

/-! ### Elements killed by `ad y` are exactly the polynomials in `y` -/

theorem exists_Ymap_of_ady_eq_zero {P : R_66} (h : adAlg ℚ y P = 0) :
    ∃ u : ℚ[X], P = Ymap u := by
  obtain ⟨u, hu⟩ := exists_symb P
  have hord : ord P = 0 := Nat.le_zero.1 (ord_le (by simpa using h))
  rw [hord] at hu
  exact ⟨u, by simpa using hu⟩

theorem ady_pow_x_pow_succ (m : ℕ) :
    ((adAlg ℚ y) ^ m) (x ^ (m + 1)) = ((-1 : ℚ) ^ m * ((m + 1).factorial : ℚ)) • x := by
  have h := ady_pow_monomial m 0 (m + 1)
  have h1 : (m + 1).descFactorial (m + 1) = (m + 1).factorial := Nat.descFactorial_self _
  rw [Nat.descFactorial_succ] at h1
  simp only [Nat.add_sub_cancel_left, one_mul] at h1
  simpa [h1] using h

/-! ### The anti-automorphism `x ↦ -x`, `y ↦ y`

Unlike `R_66.opHom` (which swaps `x` and `y`), this anti-automorphism fixes the polynomial
subalgebra `ℚ[y]` pointwise, so it mirrors left-handed statements about ideals containing a
polynomial in `y` into their right-handed counterparts. -/

/-- The free-algebra map behind the anti-automorphism `x ↦ -x`, `y ↦ y`. -/
noncomputable def negOpFree : WeylFree →ₐ[ℚ] R_66ᵐᵒᵖ :=
  FreeAlgebra.lift ℚ fun i => if i = 0 then MulOpposite.op (-x) else MulOpposite.op y

@[simp] theorem negOpFree_X0 : negOpFree R_66.X0 = MulOpposite.op (-x) := by
  simp only [negOpFree, R_66.X0, FreeAlgebra.lift_ι_apply]
  rfl

@[simp] theorem negOpFree_Y0 : negOpFree R_66.Y0 = MulOpposite.op y := by
  simp only [negOpFree, R_66.Y0, FreeAlgebra.lift_ι_apply]
  rfl

/-- The anti-automorphism `x ↦ -x`, `y ↦ y`, as an algebra map into the opposite ring. -/
noncomputable def negOpHom : R_66 →ₐ[ℚ] R_66ᵐᵒᵖ :=
  RingQuot.liftAlgHom ℚ ⟨negOpFree, by
    rintro _ _ ⟨⟩
    have h : y * (-x) - (-x) * y = (1 : R_66) := by
      rw [mul_neg, neg_mul, neg_sub_neg]; exact rel
    rw [map_sub, map_mul, map_mul, negOpFree_X0, negOpFree_Y0, map_one,
      ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, h]
    rfl⟩

@[simp] theorem negOpHom_mk (a : WeylFree) : negOpHom (mk a) = negOpFree a := by
  rw [negOpHom, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem negOpHom_x : negOpHom x = MulOpposite.op (-x) :=
  (negOpHom_mk R_66.X0).trans negOpFree_X0

@[simp] theorem negOpHom_y : negOpHom y = MulOpposite.op y :=
  (negOpHom_mk R_66.Y0).trans negOpFree_Y0

/-- The anti-automorphism `σ` of `A₁(ℚ)` which negates `x` and fixes `y`. -/
noncomputable def sig (a : R_66) : R_66 := (negOpHom a).unop

@[simp] theorem sig_x : sig x = -x := by simp [sig]

@[simp] theorem sig_y : sig y = y := by simp [sig]

@[simp] theorem sig_one : sig 1 = 1 := by simp [sig]

@[simp] theorem sig_zero : sig 0 = 0 := by simp [sig]

theorem sig_mul (a b : R_66) : sig (a * b) = sig b * sig a := by simp [sig]

theorem sig_add (a b : R_66) : sig (a + b) = sig a + sig b := by simp [sig]

theorem sig_smul (c : ℚ) (a : R_66) : sig (c • a) = c • sig a := by simp [sig]

/-- `σ` read in the other direction. -/
noncomputable def negOpInv : R_66ᵐᵒᵖ →ₐ[ℚ] R_66 where
  toFun a := (negOpHom a.unop).unop
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp
  commutes' r := by simp

@[simp] theorem negOpInv_apply (a : R_66ᵐᵒᵖ) : negOpInv a = (negOpHom a.unop).unop := rfl

theorem negOpInv_comp_negOpHom : negOpInv.comp negOpHom = AlgHom.id ℚ R_66 :=
  algHom_ext (by simp) (by simp)

@[simp] theorem sig_sig (a : R_66) : sig (sig a) = a :=
  congrArg (fun f : R_66 →ₐ[ℚ] R_66 => f a) negOpInv_comp_negOpHom

theorem sig_y_pow (n : ℕ) : sig (y ^ n) = y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, sig_mul, ih, sig_y, ← pow_succ']; exact pow_succ y n

/-- `σ` fixes the polynomial subalgebra `ℚ[y]` pointwise. -/
@[simp] theorem sig_Ymap (p : ℚ[X]) : sig (Ymap p) = Ymap p := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro f g hf hg; rw [map_add, sig_add, hf, hg]
  · intro n a
    have hL : Ymap ((Polynomial.monomial n) a) = a • y ^ n := by
      simp [Ymap, Polynomial.aeval_monomial, Algebra.smul_def]
    rw [hL, sig_smul, sig_y_pow]

/-! ### Rinehart's Lemma 1

A *proper* one-sided ideal of `A₁(ℚ)` containing an irreducible `p(y) ∈ ℚ[y]` is exactly the
principal ideal it generates.  This is where characteristic `0` enters, through `p' ≠ 0`.

The proof is Rinehart's, rephrased through the `ad y` leading-symbol calculus of
`Rings/R_66/Noetherian.lean` so that no PBW normal form `Σ fᵢ(y)xⁱ` is needed.  The chain of
leading-coefficient ideals `lcIdeal I k` starts at `(p)`; if it ever grew it would have to jump
straight to `⊤` (as `(p)` is maximal), and the witness `W` of `1 ∈ lcIdeal I (m+1)` then produces
an element of `I` of `x`-order `≤ m` whose symbol is `p·u + p'`, forcing `p ∣ p'`. -/

section Lemma1

variable {I : Ideal R_66}

theorem exists_symb_of_ady_pow_eq_zero {P : R_66} {m : ℕ}
    (h : ((adAlg ℚ y) ^ (m + 1)) P = 0) : ∃ p : ℚ[X], ((adAlg ℚ y) ^ m) P = Ymap p := by
  refine exists_Ymap_of_ady_eq_zero ?_
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact h

theorem lcIdeal_zero_ne_top (hI : I ≠ ⊤) : lcIdeal I 0 ≠ ⊤ := by
  intro h
  obtain ⟨Q, hQI, hQ1, -⟩ : (1 : ℚ[X]) ∈ lcIdeal I 0 := h ▸ Submodule.mem_top
  refine hI (Ideal.eq_top_iff_one _ |>.2 ?_)
  have hQ : Q = 1 := by simpa using hQ1
  rwa [hQ] at hQI

theorem lcIdeal_zero_eq_span (hI : I ≠ ⊤) {p : ℚ[X]} (hp : Irreducible p) (hmem : Ymap p ∈ I) :
    lcIdeal I 0 = Ideal.span {p} := by
  have hpmem : p ∈ lcIdeal I 0 := ⟨Ymap p, hmem, by simp, by rw [pow_one, ady_Ymap]⟩
  have hmax : (Ideal.span ({p} : Set ℚ[X])).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp
  exact (hmax.eq_of_le (lcIdeal_zero_ne_top hI)
    (Ideal.span_le.2 (by simpa using hpmem))).symm

/-- **Rinehart's Lemma 1, symbol form.**  For a proper left ideal containing an irreducible
`p(y)`, *every* stage of the leading-coefficient chain is `(p)`. -/
theorem lcIdeal_eq_span (hI : I ≠ ⊤) {p : ℚ[X]} (hp : Irreducible p) (hmem : Ymap p ∈ I) :
    ∀ k : ℕ, lcIdeal I k = Ideal.span {p} := by
  have hmax : (Ideal.span ({p} : Set ℚ[X])).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp
  have hbase := lcIdeal_zero_eq_span hI hp hmem
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact hbase
    | (m + 1) =>
      by_contra hne
      have hsub : Ideal.span ({p} : Set ℚ[X]) ≤ lcIdeal I (m + 1) := by
        rw [← hbase]; exact lcIdeal_mono I (Nat.zero_le _)
      have htop : lcIdeal I (m + 1) = ⊤ := by
        by_contra h
        exact hne (hmax.eq_of_le h hsub).symm
      obtain ⟨W, hWI, hW1, hW2⟩ : (1 : ℚ[X]) ∈ lcIdeal I (m + 1) := htop ▸ Submodule.mem_top
      rw [map_one] at hW1
      -- the scalars
      have hm0 : ((-1 : ℚ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      have hf0 : (((m + 1).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hc0 : ((-1 : ℚ) ^ (m + 1) * (((m + 1).factorial : ℚ))) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) hf0
      -- `(ad y) ^ m W = p(y)-free part`: it differs from `-x` by an element of `ℚ[y]`
      obtain ⟨u, hu⟩ : ∃ u : ℚ[X], ((adAlg ℚ y) ^ m) W + x = Ymap u := by
        refine exists_Ymap_of_ady_eq_zero ?_
        have hV : adAlg ℚ y (((adAlg ℚ y) ^ m) W) = 1 := by
          rw [← mul_apply_eq_comp, ← pow_succ', hW1]
        rw [map_add, hV, ady_x, add_neg_cancel]
      have hVal : ((adAlg ℚ y) ^ m) W = Ymap u - x := by rw [← hu]; abel
      -- the test element
      set Z : R_66 := Ymap p * W -
        ((-1 : ℚ) ^ (m + 1) * (((m + 1).factorial : ℚ)))⁻¹ • (x ^ (m + 1) * Ymap p) with hZdef
      have hZI : Z ∈ I := by
        refine I.sub_mem (I.mul_mem_left _ hWI) ?_
        rw [Algebra.smul_def]
        exact I.mul_mem_left _ (I.mul_mem_left _ hmem)
      have hadk : ((adAlg ℚ y) ^ (m + 1)) Z = 0 := by
        rw [hZdef, map_sub, map_smul, ady_pow_Ymap_mul, hW1, mul_one,
          adAlg_pow_mul_right (ady_Ymap p) (m + 1) (x ^ (m + 1)), ady_pow_x_pow,
          smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hc0, one_smul, sub_self]
      have hadm : ((adAlg ℚ y) ^ m) Z = Ymap (p * u + derivative p) := by
        have hcd : ((-1 : ℚ) ^ (m + 1) * (((m + 1).factorial : ℚ)))⁻¹ *
            ((-1 : ℚ) ^ m * (((m + 1).factorial : ℚ))) = -1 := by
          have hkey : ((-1 : ℚ) ^ (m + 1) * (((m + 1).factorial : ℚ)))
              = -((-1 : ℚ) ^ m * (((m + 1).factorial : ℚ))) := by rw [pow_succ]; ring
          rw [hkey, inv_neg, neg_mul, inv_mul_cancel₀ (mul_ne_zero hm0 hf0)]
        have hd : x * Ymap p - Ymap p * x = Ymap (derivative p) := by
          rw [← adAlg_apply (R := ℚ)]; exact adx_Ymap p
        rw [hZdef, map_sub, map_smul, ady_pow_Ymap_mul, hVal,
          adAlg_pow_mul_right (ady_Ymap p) m (x ^ (m + 1)), ady_pow_x_pow_succ,
          smul_mul_assoc, smul_smul, hcd, neg_one_smul, sub_neg_eq_add, map_add, map_mul, ← hd]
        noncomm_ring
      have hmemm : p * u + derivative p ∈ lcIdeal I m := ⟨Z, hZI, hadm, hadk⟩
      rw [ih m (by omega), Ideal.mem_span_singleton] at hmemm
      have hdvd : p ∣ derivative p := (dvd_add_right (dvd_mul_right p u)).mp hmemm
      have hdeg : p.natDegree ≠ 0 := hp.natDegree_pos.ne'
      have hd0 : derivative p ≠ 0 := Polynomial.derivative_ne_zero.2 hdeg
      have h1 := Polynomial.natDegree_le_of_dvd hdvd hd0
      have h2 := Polynomial.natDegree_derivative_lt hdeg
      omega

/-- **Rinehart's Lemma 1.**  A proper left ideal of `A₁(ℚ)` containing an irreducible `p(y)` is
`A₁(ℚ)·p(y)`. -/
theorem eq_span_of_mem_Ymap_irreducible (hI : I ≠ ⊤) {p : ℚ[X]} (hp : Irreducible p)
    (hmem : Ymap p ∈ I) : I = Ideal.span {Ymap p} := by
  refine le_antisymm ?_ (Ideal.span_le.2 (by simpa using hmem))
  have key : ∀ n : ℕ, ∀ Q ∈ I, ord Q = n → Q ∈ Ideal.span ({Ymap p} : Set R_66) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Q hQI hord
      obtain ⟨s, hs⟩ := exists_symb Q
      rw [hord] at hs
      have hQn1 : ((adAlg ℚ y) ^ (n + 1)) Q = 0 := by rw [← hord]; exact ady_pow_ord_succ Q
      have hsmem : s ∈ lcIdeal I n := ⟨Q, hQI, hs, hQn1⟩
      rw [lcIdeal_eq_span hI hp hmem n, Ideal.mem_span_singleton] at hsmem
      obtain ⟨h, rfl⟩ := hsmem
      have hc0 : ((-1 : ℚ) ^ n * ((n.factorial : ℚ))) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      set Z : R_66 := ((-1 : ℚ) ^ n * ((n.factorial : ℚ)))⁻¹ • (Ymap h * (x ^ n * Ymap p))
        with hZdef
      have hZspan : Z ∈ Ideal.span ({Ymap p} : Set R_66) := by
        refine Submodule.mem_span_singleton.2
          ⟨((-1 : ℚ) ^ n * ((n.factorial : ℚ)))⁻¹ • (Ymap h * x ^ n), ?_⟩
        rw [hZdef, smul_eq_mul, smul_mul_assoc, mul_assoc]
      have hZI : Z ∈ I := by
        rw [hZdef, Algebra.smul_def]
        exact I.mul_mem_left _ (I.mul_mem_left _ (I.mul_mem_left _ hmem))
      have hZn : ((adAlg ℚ y) ^ n) Z = Ymap (p * h) := by
        rw [hZdef, map_smul, ady_pow_Ymap_mul, adAlg_pow_mul_right (ady_Ymap p) n (x ^ n),
          ady_pow_x_pow, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul,
          inv_mul_cancel₀ hc0, one_smul, ← map_mul, mul_comm h p]
      have hdiff : ((adAlg ℚ y) ^ n) (Q - Z) = 0 := by rw [map_sub, hs, hZn, sub_self]
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · have hQZ : Q = Z := by
          have hz : Q - Z = 0 := by simpa using hdiff
          rwa [sub_eq_zero] at hz
        rw [hQZ]; exact hZspan
      · have h1 : Q - Z ∈ Ideal.span ({Ymap p} : Set R_66) :=
          ih (ord (Q - Z)) (ord_lt hnpos hdiff) (Q - Z) (I.sub_mem hQI hZI) rfl
        have hQeq : Q = (Q - Z) + Z := by abel
        rw [hQeq]
        exact Ideal.add_mem _ h1 hZspan
  intro Q hQ
  exact key (ord Q) Q hQ rfl

end Lemma1

/-! ### Rinehart's Lemma 1, right-handed form

The anti-automorphism `σ` (`x ↦ -x`, `y ↦ y`) fixes `ℚ[y]`, so it turns the left-handed Lemma 1
into the statement that `p(y)·A₁(ℚ)` is a *maximal right ideal*. -/

/-- If `r` is not a right multiple of the irreducible `p(y)`, then `p(y)` and `r` generate the
unit right ideal. -/
theorem exists_right_comb_of_not_mem {p : ℚ[X]} (hp : Irreducible p) {r : R_66}
    (hr : ¬ ∃ s : R_66, r = Ymap p * s) : ∃ c d : R_66, Ymap p * c + r * d = 1 := by
  by_cases hItop : Ideal.span ({Ymap p, sig r} : Set R_66) = ⊤
  · obtain ⟨a, b, hab⟩ :=
      Submodule.mem_span_pair.1 (hItop ▸ (Submodule.mem_top : (1 : R_66) ∈ ⊤))
    refine ⟨sig a, sig b, ?_⟩
    have h := congrArg sig hab
    rw [sig_add, smul_eq_mul, smul_eq_mul, sig_mul, sig_mul, sig_Ymap, sig_sig, sig_one] at h
    exact h
  · exfalso
    have hmem : Ymap p ∈ Ideal.span ({Ymap p, sig r} : Set R_66) :=
      Ideal.subset_span (by simp)
    have heq := eq_span_of_mem_Ymap_irreducible hItop hp hmem
    have hsr : sig r ∈ Ideal.span ({Ymap p} : Set R_66) := by
      rw [← heq]; exact Ideal.subset_span (by simp)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hsr
    refine hr ⟨sig a, ?_⟩
    have h := congrArg sig ha
    rw [smul_eq_mul, sig_mul, sig_Ymap, sig_sig] at h
    exact h.symm

/-! ### The dual of an ideal separates an unabsorbed generator

This is Rinehart's Lemma 2, in the sharper form that makes the long exact sequence unnecessary:
if `J` is projective and `φ ∉ J` while `P·φ ∈ J`, then some `θ ∈ Hom_{A₁}(J, A₁)` sends `P·φ`
*outside* `P·A₁`.  (If every `θ` landed in `P·A₁`, a projectivity section of `J` would divide out
by `P` and exhibit `φ` itself as an element of `J`.) -/

theorem exists_hom_apply_not_mem {J : Ideal R_66} (hJ : Module.Projective R_66 J)
    {P φ : R_66} (hP : P ≠ 0) (hPφ : P * φ ∈ J) (hφ : φ ∉ J) :
    ∃ θ : J →ₗ[R_66] R_66, ¬ ∃ s : R_66, θ ⟨P * φ, hPφ⟩ = P * s := by
  classical
  have := R_66_isDomain
  by_contra hcon
  push Not at hcon
  obtain ⟨sec, hsec⟩ := hJ.out
  set u : J := ⟨P * φ, hPφ⟩ with hu
  have hcoord : ∀ a : J, ∃ s : R_66, (sec u) a = P * s := fun a =>
    hcon ((FunLike.evalLinearMap R_66 (J →₀ R_66) a).comp sec)
  choose cc hcc using hcoord
  have hcc0 : ∀ a : J, cc a ≠ 0 → a ∈ (sec u).support := by
    intro a ha
    rw [Finsupp.mem_support_iff]
    intro h0
    refine ha ?_
    have h1 := hcc a
    rw [h0] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hP
  set w : (J →₀ R_66) := Finsupp.onFinset (sec u).support cc hcc0 with hw
  have hzw : sec u = P • w := by
    ext a
    rw [smul_apply, smul_eq_mul, hw, Finsupp.onFinset_apply, ← hcc a]
  have h1 : Finsupp.linearCombination R_66 (id : J → J) (sec u) = u := hsec u
  rw [hzw, map_smul] at h1
  have h2 : P * ((Finsupp.linearCombination R_66 (id : J → J) w : J) : R_66) = P * φ :=
    congrArg Subtype.val h1
  have h3 : ((Finsupp.linearCombination R_66 (id : J → J) w : J) : R_66) = φ :=
    mul_left_cancel₀ hP h2
  exact hφ (h3 ▸ (Finsupp.linearCombination R_66 (id : J → J) w).property)

/-! ### The key step

`J` projective, `p(y)` irreducible, `p(y)·φ ∈ J`  ⟹  `J + A₁φ` projective.

Rinehart deduces this from the long exact sequence of `0 → J → J + Rφ → R/Rp(y) → 0` together
with `gl.dim ≤ 2` (his Proposition 1).  The argument below is a direct substitute: the surjection
`J ⊕ A₁ ↠ J + A₁φ`, `(a, r) ↦ a + rφ`, has kernel `≅ A₁` (by Lemma 1, the colon ideal
`(J : φ)` is `A₁p(y)`), and the obstruction to splitting it is exactly
`1 ∈ p(y)A₁ + {θ(p(y)φ) | θ ∈ Hom(J, A₁)}`.  That set is a right ideal properly containing
`p(y)A₁` (by `exists_hom_apply_not_mem`), hence is all of `A₁` (by the right-handed Lemma 1). -/
theorem projective_sup_span_of_irreducible {J : Ideal R_66} (hJ : Module.Projective R_66 J)
    {p : ℚ[X]} (hp : Irreducible p) {φ : R_66} (hPφ : Ymap p * φ ∈ J) :
    Module.Projective R_66 (J ⊔ Ideal.span {φ} : Ideal R_66) := by
  classical
  have := R_66_isDomain
  have := hJ
  by_cases hφ : φ ∈ J
  · have hsup : J ⊔ Ideal.span ({φ} : Set R_66) = J :=
      sup_eq_left.2 (Ideal.span_le.2 (by simpa using hφ))
    rw [hsup]; exact hJ
  have hP : Ymap p ≠ 0 := Ymap_ne_zero hp.ne_zero
  set u : J := ⟨Ymap p * φ, hPφ⟩ with hudef
  -- the colon ideal `(J : φ)` is `A₁·p(y)` (Lemma 1)
  set K : Ideal R_66 :=
    Submodule.comap (LinearMap.toSpanSingleton R_66 R_66 φ) J with hKdef
  have hmemK : ∀ r : R_66, r ∈ K ↔ r * φ ∈ J := by
    intro r
    rw [hKdef, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hKtop : K ≠ ⊤ := fun h => hφ (by simpa using (hmemK 1).1 (h ▸ Submodule.mem_top))
  have hK : K = Ideal.span {Ymap p} :=
    eq_span_of_mem_Ymap_irreducible hKtop hp ((hmemK _).2 hPφ)
  -- the dual of `J` reaches outside `p(y)A₁`, so `p(y)A₁ + θ(p(y)φ)A₁` is everything
  obtain ⟨θ, hθ⟩ := exists_hom_apply_not_mem hJ hP hPφ hφ
  obtain ⟨c, d, hcd⟩ := exists_right_comb_of_not_mem hp hθ
  set θ₁ : J →ₗ[R_66] R_66 :=
    { toFun := fun a => θ a * d
      map_add' := fun a b => by rw [map_add, add_mul]
      map_smul' := fun s a => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc] } with hθ₁def
  have hθ₁u : Ymap p * c + θ₁ u = 1 := hcd
  -- the presentation `J ⊕ A₁ ↠ J + A₁φ`
  set π : (J × R_66) →ₗ[R_66] R_66 :=
    (J.subtype).coprod (LinearMap.toSpanSingleton R_66 R_66 φ) with hπdef
  have hπapp : ∀ m : J × R_66, π m = (m.1 : R_66) + m.2 * φ := by
    intro m
    rw [hπdef, LinearMap.coprod_apply, Submodule.subtype_apply,
      LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hπrange : ∀ m : J × R_66, π m ∈ (J ⊔ Ideal.span ({φ} : Set R_66) : Ideal R_66) := by
    intro m
    rw [hπapp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left m.1.property)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨m.2, (smul_eq_mul _ _).symm⟩))
  set π' : (J × R_66) →ₗ[R_66] (J ⊔ Ideal.span ({φ} : Set R_66) : Ideal R_66) :=
    π.codRestrict _ hπrange with hπ'def
  have hπ'app : ∀ m : J × R_66, ((π' m : R_66)) = (m.1 : R_66) + m.2 * φ := by
    intro m; rw [hπ'def, LinearMap.codRestrict_apply, hπapp]
  have hsurj : Function.Surjective π' := by
    rintro ⟨z, hz⟩
    rw [Submodule.mem_sup] at hz
    obtain ⟨a, ha, b, hb, hab⟩ := hz
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hb
    refine ⟨(⟨a, ha⟩, r), Subtype.ext ?_⟩
    rw [hπ'app]
    simpa [← hr, smul_eq_mul] using hab
  -- the second component of the splitting
  set Lam : (J × R_66) →ₗ[R_66] R_66 :=
    LinearMap.coprod
      { toFun := fun a => θ₁ a * Ymap p
        map_add' := fun a b => by rw [map_add, add_mul]
        map_smul' := fun s a => by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc] }
      { toFun := fun r => r * (1 - c * Ymap p)
        map_add' := fun a b => add_mul _ _ _
        map_smul' := fun s r => by
          simp only [smul_eq_mul, RingHom.id_apply, mul_assoc] } with hLamdef
  have hLam : ∀ m : J × R_66, Lam m = θ₁ m.1 * Ymap p + m.2 * (1 - c * Ymap p) := by
    intro m; rw [hLamdef]; rfl
  have hker : ∀ m : J × R_66, π m = 0 → Lam m = 0 := by
    rintro ⟨a, r⟩ h
    rw [hπapp] at h
    have ha1 : (a : R_66) = -(r * φ) := by rw [eq_neg_iff_add_eq_zero]; exact h
    have hrJ : r * φ ∈ J := by
      rw [show r * φ = -(a : R_66) by rw [ha1, neg_neg]]
      exact J.neg_mem a.property
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hK ▸ (hmemK r).2 hrJ)
    rw [smul_eq_mul] at hs
    have haeq : a = -(s • u) := by
      refine Subtype.ext ?_
      rw [ha1, ← hs]
      simp only [Submodule.coe_neg, Submodule.coe_smul_of_tower, smul_eq_mul, hudef, mul_assoc]
    have hθu : θ₁ u = 1 - Ymap p * c := by rw [← hθ₁u]; abel
    rw [hLam]
    simp only [haeq, map_neg, map_smul, smul_eq_mul, ← hs, hθu]
    noncomm_ring
  -- `Lam` descends along `π'`
  have hlamwd : ∀ m n : J × R_66, π' m = π' n → Lam m = Lam n := by
    intro m n hmn
    have h0 : π (m - n) = 0 := by
      rw [map_sub, ← LinearMap.codRestrict_apply (p := (J ⊔ Ideal.span ({φ} : Set R_66) :
          Ideal R_66)) (f := π) (h := hπrange),
        ← LinearMap.codRestrict_apply (p := (J ⊔ Ideal.span ({φ} : Set R_66) :
          Ideal R_66)) (f := π) (h := hπrange)]
      rw [← hπ'def]
      rw [hmn, sub_self]
    have := hker _ h0
    rw [map_sub] at this
    exact sub_eq_zero.1 this
  set lam : (J ⊔ Ideal.span ({φ} : Set R_66) : Ideal R_66) →ₗ[R_66] R_66 :=
    { toFun := fun z => Lam (Function.surjInv hsurj z)
      map_add' := by
        intro z w
        obtain ⟨m, rfl⟩ := hsurj z
        obtain ⟨n, rfl⟩ := hsurj w
        rw [← map_add]
        rw [hlamwd _ m (Function.surjInv_eq hsurj _), hlamwd _ n (Function.surjInv_eq hsurj _),
          hlamwd _ (m + n) (Function.surjInv_eq hsurj _), map_add]
      map_smul' := by
        intro s z
        obtain ⟨m, rfl⟩ := hsurj z
        rw [← map_smul, RingHom.id_apply]
        rw [hlamwd _ m (Function.surjInv_eq hsurj _),
          hlamwd _ (s • m) (Function.surjInv_eq hsurj _), map_smul] } with hlamdef
  have hlam : ∀ m : J × R_66, lam (π' m) = Lam m := by
    intro m
    rw [hlamdef]
    exact hlamwd _ m (Function.surjInv_eq hsurj _)
  -- the splitting
  have hmemJ : ∀ z : (J ⊔ Ideal.span ({φ} : Set R_66) : Ideal R_66),
      (z : R_66) - lam z * φ ∈ J := by
    intro z
    obtain ⟨m, rfl⟩ := hsurj z
    rw [hlam, hLam, hπ'app]
    have hcalc : (m.1 : R_66) + m.2 * φ - (θ₁ m.1 * Ymap p + m.2 * (1 - c * Ymap p)) * φ
        = (m.1 : R_66) + (m.2 * c - θ₁ m.1) * (Ymap p * φ) := by noncomm_ring
    rw [hcalc]
    exact J.add_mem m.1.property (J.mul_mem_left _ hPφ)
  set base : (J ⊔ Ideal.span ({φ} : Set R_66) : Ideal R_66) →ₗ[R_66] R_66 :=
    (J ⊔ Ideal.span ({φ} : Set R_66) : Ideal R_66).subtype -
      (LinearMap.toSpanSingleton R_66 R_66 φ).comp lam with hbasedef
  have hbase : ∀ z, base z = (z : R_66) - lam z * φ := by
    intro z
    rw [hbasedef, LinearMap.sub_apply, Submodule.subtype_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, smul_eq_mul]
  set sect : (J ⊔ Ideal.span ({φ} : Set R_66) : Ideal R_66) →ₗ[R_66] (J × R_66) :=
    (base.codRestrict J fun z => by rw [hbase]; exact hmemJ z).prod lam with hsectdef
  refine Module.Projective.of_split sect π' (LinearMap.ext fun z => Subtype.ext ?_)
  rw [LinearMap.comp_apply, hπ'app]
  change base z + lam z * φ = (z : R_66)
  rw [hbase]
  abel

/-! ### Peeling off irreducible factors

`Ymap q * φ ∈ J` for an arbitrary nonzero `q ∈ ℚ[y]` still gives `J + A₁φ` projective: factor `q`
into irreducibles and climb the chain `J + A₁·(pᵢ⋯p_s φ)` one irreducible at a time. -/
theorem projective_sup_span_of_Ymap_mem :
    ∀ (n : ℕ) (q : ℚ[X]), q.natDegree = n → q ≠ 0 → ∀ J : Ideal R_66,
      Module.Projective R_66 J → ∀ φ : R_66, Ymap q * φ ∈ J →
      Module.Projective R_66 (J ⊔ Ideal.span {φ} : Ideal R_66) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hqdeg hq0 J hJ φ hmem
    rcases eq_or_ne q.natDegree 0 with h0 | h0
    · -- `q` is a nonzero constant, so `φ ∈ J` already
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : q.coeff 0 ≠ 0 := fun h => hq0 (by rw [hqC, h, map_zero])
      have hφ : φ ∈ J := by
        have h1 : Ymap q = algebraMap ℚ R_66 (q.coeff 0) := by
          rw [hqC]; simp [Ymap]
        have h2 := J.mul_mem_left (algebraMap ℚ R_66 (q.coeff 0)⁻¹) hmem
        rwa [h1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul] at h2
      rw [sup_eq_left.2 (Ideal.span_le.2 (by simpa using hφ))]
      exact hJ
    · obtain ⟨P, hPirr, q', hq'⟩ : ∃ P : ℚ[X], Irreducible P ∧ ∃ q', q = P * q' := by
        obtain ⟨P, hP, hdvd⟩ := Polynomial.exists_irreducible_of_natDegree_ne_zero h0
        obtain ⟨q', hq'⟩ := hdvd
        exact ⟨P, hP, q', hq'⟩
      have hq'0 : q' ≠ 0 := by rintro rfl; rw [mul_zero] at hq'; exact hq0 hq'
      have hdeg : q'.natDegree < n := by
        have := hPirr.natDegree_pos
        rw [← hqdeg, hq', Polynomial.natDegree_mul hPirr.ne_zero hq'0]
        omega
      have hψ : Ymap q' * (Ymap P * φ) ∈ J := by
        rw [← mul_assoc, ← map_mul, mul_comm q' P, ← hq']
        exact hmem
      have h1 := ih q'.natDegree hdeg q' rfl hq'0 J hJ (Ymap P * φ) hψ
      have h2 := projective_sup_span_of_irreducible h1 hPirr (φ := φ)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      have hle : Ideal.span ({Ymap P * φ} : Set R_66) ≤ Ideal.span ({φ} : Set R_66) :=
        Ideal.span_le.2 (by
          simp only [Set.singleton_subset_iff, SetLike.mem_coe]
          exact Submodule.mem_span_singleton.2 ⟨Ymap P, (smul_eq_mul _ _).symm⟩)
      rwa [sup_assoc, sup_eq_right.2 hle] at h2

end R_66

open R_66

/-! ### `A₁(ℚ)` is left hereditary

Every left ideal `I` is generated by the finitely many degree-by-degree witnesses `W 0, …, W N`
of `Rings/R_66/Noetherian.lean`, and Rinehart's relation (6) — `dₖ(y)·W (k+1) ∈ Σ_{j ≤ k} A₁ W j`
with `dₖ = gₖ/gₖ₊₁` — lets the partial spans `Iseg j = A₁W 0 + ⋯ + A₁W j` be built up one
`projective_sup_span_of_Ymap_mem` step at a time. -/
theorem R_66_isLeftHereditary : ∀ I : Ideal R_66, Module.Projective R_66 I := by
  classical
  have := R_66_isDomain
  intro I
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℚ[X] ℚ[X]) ⟨lcIdeal I, lcIdeal_mono I⟩
  replace hN : ∀ m, N ≤ m → lcIdeal I N = lcIdeal I m := hN
  have hgen : ∀ m : ℕ, ∃ (Wm : R_66) (gm : ℚ[X]), Wm ∈ I ∧ Ideal.span {gm} = lcIdeal I m ∧
      ((adAlg ℚ y) ^ m) Wm = Ymap gm ∧ ((adAlg ℚ y) ^ (m + 1)) Wm = 0 := by
    intro m
    obtain ⟨Q, hQI, hQ1, hQ2⟩ := Submodule.IsPrincipal.generator_mem (lcIdeal I m)
    exact ⟨Q, Submodule.IsPrincipal.generator (lcIdeal I m), hQI,
      Submodule.IsPrincipal.span_singleton_generator _, hQ1, hQ2⟩
  choose W g hWI hgspan hW1 hW2 using hgen
  set Iseg : ℕ → Ideal R_66 :=
    fun j => Ideal.span (((Finset.range (j + 1)).image W : Finset R_66) : Set R_66) with hIsegdef
  have hWseg : ∀ k j : ℕ, k ≤ j → W k ∈ Iseg j := by
    intro k j hkj
    refine Ideal.subset_span ?_
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    exact ⟨k, by omega, rfl⟩
  have hsegle : ∀ (j : ℕ) (J : Ideal R_66), (∀ k, k ≤ j → W k ∈ J) → Iseg j ≤ J := by
    intro j J hJ
    refine Ideal.span_le.2 ?_
    rintro z hz
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    exact hJ k (by omega)
  have hsegI : ∀ j, Iseg j ≤ I := fun j => hsegle j I fun k _ => hWI k
  have hsegmono : ∀ i j : ℕ, i ≤ j → Iseg i ≤ Iseg j :=
    fun i j hij => hsegle i _ fun k hk => hWseg k j (by omega)
  have hIsegsucc : ∀ j : ℕ, Iseg (j + 1) = Iseg j ⊔ Ideal.span ({W (j + 1)} : Set R_66) := by
    intro j
    rw [hIsegdef]
    simp only [Finset.range_add_one, Finset.image_insert, Finset.coe_insert, Ideal.span_insert]
    exact sup_comm _ _
  -- every element of `I` of `x`-order `≤ n` lies in `Iseg (min n N)`
  have key : ∀ n : ℕ, ∀ P ∈ I, ((adAlg ℚ y) ^ (n + 1)) P = 0 → P ∈ Iseg (min n N) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hPI hP1
      obtain ⟨q, hq⟩ := exists_symb_of_ady_pow_eq_zero hP1
      have hqmem : q ∈ lcIdeal I n := ⟨P, hPI, hq, hP1⟩
      obtain ⟨Z, hZseg, hZ1, hZ2⟩ : ∃ Z ∈ Iseg (min n N), ((adAlg ℚ y) ^ n) Z = Ymap q ∧
          ((adAlg ℚ y) ^ (n + 1)) Z = 0 := by
        rcases le_or_gt n N with hn | hn
        · rw [min_eq_left hn]
          rw [← hgspan n, Ideal.mem_span_singleton] at hqmem
          obtain ⟨s, hs⟩ := hqmem
          refine ⟨Ymap s * W n, (Iseg n).mul_mem_left _ (hWseg n n le_rfl), ?_, ?_⟩
          · rw [ady_pow_Ymap_mul, hW1 n, ← map_mul, hs, mul_comm]
          · rw [ady_pow_Ymap_mul, hW2 n, mul_zero]
        · rw [min_eq_right hn.le]
          have hqN : q ∈ lcIdeal I N := by rw [hN n hn.le]; exact hqmem
          rw [← hgspan N, Ideal.mem_span_singleton] at hqN
          obtain ⟨s, hs⟩ := hqN
          obtain ⟨k, hkn⟩ : ∃ k : ℕ, n = k + N := ⟨n - N, by omega⟩
          have hcc : ((k + N).choose k : ℚ) *
              ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ)) ≠ 0 :=
            mul_ne_zero
              (Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right k N)).ne')
              (mul_ne_zero (pow_ne_zero _ (by norm_num))
                (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
          have hprod : ((adAlg ℚ y) ^ n) (x ^ k * W N) =
              (((k + N).choose k : ℚ) *
                ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ))) • Ymap (g N) := by
            rw [hkn, adAlg_pow_mul (R := ℚ) y k N (x ^ k) (W N)
              (ady_pow_succ_x_pow k) (hW2 N), ady_pow_x_pow, hW1 N,
              smul_mul_assoc, one_mul, smul_smul]
          have hprod2 : ((adAlg ℚ y) ^ (n + 1)) (x ^ k * W N) = 0 := by
            have hx2 : ((adAlg ℚ y) ^ (k + 1 + 1)) (x ^ k) = 0 :=
              ady_pow_eq_zero_of_le (ady_pow_succ_x_pow k) (by omega)
            have h := adAlg_pow_mul (R := ℚ) y (k + 1) N (x ^ k) (W N) hx2 (hW2 N)
            rw [show k + 1 + N = n + 1 by omega] at h
            rw [h, ady_pow_succ_x_pow k, zero_mul, smul_zero]
          refine ⟨Ymap ((((k + N).choose k : ℚ) *
            ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ)))⁻¹ • s) *
              (x ^ k * W N), ?_, ?_, ?_⟩
          · rw [← mul_assoc]
            exact (Iseg N).mul_mem_left _ (hWseg N N le_rfl)
          · rw [ady_pow_Ymap_mul, hprod, mul_smul_comm, ← map_mul, ← map_smul]
            congr 1
            rw [smul_mul_assoc, smul_smul, mul_inv_cancel₀ hcc, one_smul, mul_comm, ← hs]
          · rw [ady_pow_Ymap_mul, hprod2, mul_zero]
      have hdiff : ((adAlg ℚ y) ^ n) (P - Z) = 0 := by rw [map_sub, hq, hZ1, sub_self]
      have hPZ : P - Z ∈ Iseg (min n N) := by
        rcases Nat.eq_zero_or_pos n with h0 | hnpos
        · subst h0
          have hz : P - Z = 0 := by simpa using hdiff
          rw [hz]; exact Submodule.zero_mem _
        · exact hsegmono _ _ (by omega)
            (ih (n - 1) (by omega) (P - Z) (I.sub_mem hPI (hsegI _ hZseg))
              (by rw [show n - 1 + 1 = n by omega]; exact hdiff))
      have hPeq : P = (P - Z) + Z := by abel
      rw [hPeq]
      exact Submodule.add_mem _ hPZ hZseg
  have hIeq : I = Iseg N := by
    refine le_antisymm (fun P hP => ?_) (hsegI N)
    exact hsegmono _ _ (min_le_right _ _) (key (ord P) P hP (ady_pow_ord_succ P))
  -- the leading-coefficient chain divides downwards
  have hdvd1 : ∀ j : ℕ, g (j + 1) ∣ g j := by
    intro j
    have h1 : g j ∈ lcIdeal I (j + 1) :=
      lcIdeal_mono I (Nat.le_succ j) (by rw [← hgspan j]; exact Ideal.mem_span_singleton_self _)
    rw [← hgspan (j + 1), Ideal.mem_span_singleton] at h1
    exact h1
  have hdvd : ∀ k j : ℕ, k ≤ j → g j ∣ g k := by
    intro k j hkj
    induction j with
    | zero => rw [Nat.le_zero.1 hkj]
    | succ j ihj =>
      rcases Nat.lt_or_ge k (j + 1) with h | h
      · exact dvd_trans (hdvd1 j) (ihj (by omega))
      · rw [Nat.le_antisymm hkj h]
  -- a vanishing leading coefficient forces the witness to vanish
  have hgzero : ∀ m : ℕ, g m = 0 → ∀ Q ∈ I, ((adAlg ℚ y) ^ (m + 1)) Q = 0 → Q = 0 := by
    intro m
    induction m with
    | zero =>
      intro hg Q hQ hQ1
      obtain ⟨q, hq⟩ := exists_symb_of_ady_pow_eq_zero hQ1
      have hqmem : q ∈ lcIdeal I 0 := ⟨Q, hQ, hq, hQ1⟩
      rw [← hgspan 0, hg, Ideal.mem_span_singleton, zero_dvd_iff] at hqmem
      rw [hqmem, map_zero] at hq
      simpa using hq
    | succ m ihm =>
      intro hg Q hQ hQ1
      obtain ⟨q, hq⟩ := exists_symb_of_ady_pow_eq_zero hQ1
      have hqmem : q ∈ lcIdeal I (m + 1) := ⟨Q, hQ, hq, hQ1⟩
      rw [← hgspan (m + 1), hg, Ideal.mem_span_singleton, zero_dvd_iff] at hqmem
      rw [hqmem, map_zero] at hq
      exact ihm (zero_dvd_iff.1 (hg ▸ hdvd1 m)) Q hQ hq
  -- Rinehart's relation (6)
  have hstep6 : ∀ j : ℕ, j < N → g j ≠ 0 →
      ∃ t : ℚ[X], t ≠ 0 ∧ Ymap t * W (j + 1) ∈ Iseg j := by
    intro j hjN hgj
    obtain ⟨t, ht⟩ := hdvd1 j
    have ht0 : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; exact hgj ht
    refine ⟨t, ht0, ?_⟩
    have hcc0 : (-((j : ℚ) + 1)) ≠ 0 := by
      simp only [neg_ne_zero]; positivity
    have hstep : ((adAlg ℚ y) ^ (j + 1)) (x * W j) = (-((j : ℚ) + 1)) • Ymap (g j) := by
      have h := adAlg_pow_mul (R := ℚ) y 1 j x (W j) ady_pow_two_x (hW2 j)
      rw [show 1 + j = j + 1 by omega] at h
      rw [h, pow_one, ady_x, hW1 j, neg_one_mul, Nat.choose_one_right]
      push_cast
      module
    have hstep2 : ((adAlg ℚ y) ^ (j + 1 + 1)) (x * W j) = 0 := by
      have hx3 : ((adAlg ℚ y) ^ 3) x = 0 := ady_pow_eq_zero_of_le ady_pow_two_x (by omega)
      have h := adAlg_pow_mul (R := ℚ) y 2 j x (W j) hx3 (hW2 j)
      rw [show 2 + j = j + 1 + 1 by omega] at h
      rw [h, ady_pow_two_x, zero_mul, smul_zero]
    have hZI : Ymap t * W (j + 1) - (-((j : ℚ) + 1))⁻¹ • (x * W j) ∈ I := by
      refine I.sub_mem (I.mul_mem_left _ (hWI (j + 1))) ?_
      rw [Algebra.smul_def]
      exact I.mul_mem_left _ (I.mul_mem_left _ (hWI j))
    have hZ1 : ((adAlg ℚ y) ^ (j + 1))
        (Ymap t * W (j + 1) - (-((j : ℚ) + 1))⁻¹ • (x * W j)) = 0 := by
      rw [map_sub, map_smul, ady_pow_Ymap_mul, hW1 (j + 1), hstep, ← map_mul,
        smul_smul, inv_mul_cancel₀ hcc0, one_smul, mul_comm t (g (j + 1)), ← ht, sub_self]
    have hZseg := key j _ hZI hZ1
    rw [min_eq_left hjN.le] at hZseg
    have hsplit : Ymap t * W (j + 1) =
        (Ymap t * W (j + 1) - (-((j : ℚ) + 1))⁻¹ • (x * W j))
          + (-((j : ℚ) + 1))⁻¹ • (x * W j) := by abel
    rw [hsplit]
    refine Submodule.add_mem _ hZseg ?_
    rw [Algebra.smul_def]
    exact (Iseg j).mul_mem_left _ ((Iseg j).mul_mem_left _ (hWseg j j le_rfl))
  -- principal left ideals are projective
  have hspanproj : ∀ a : R_66, Module.Projective R_66 (Ideal.span ({a} : Set R_66)) := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · rw [Ideal.span_singleton_eq_bot.2 rfl]
      refine Module.Projective.of_split (M := R_66) 0 0 ?_
      exact LinearMap.ext fun z => Subsingleton.elim _ _
    · have hinj : Function.Injective (LinearMap.toSpanSingleton R_66 R_66 a) := by
        intro r s hrs
        simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hrs
        exact mul_right_cancel₀ ha hrs
      have heq : LinearMap.range (LinearMap.toSpanSingleton R_66 R_66 a)
          = Ideal.span ({a} : Set R_66) := (LinearMap.span_singleton_eq_range R_66 R_66 a).symm
      exact Module.Projective.of_equiv (heq ▸ LinearEquiv.ofInjective _ hinj)
  -- climb the filtration
  have hmain : ∀ j : ℕ, j ≤ N → Module.Projective R_66 (Iseg j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : Iseg 0 = Ideal.span ({W 0} : Set R_66) := by
        rw [hIsegdef]; simp
      rw [h0]; exact hspanproj _
    | succ j ihj =>
      intro hjN
      have hj : j < N := by omega
      rcases eq_or_ne (g j) 0 with hgj | hgj
      · -- everything below `j` vanishes, so `Iseg (j+1)` is principal
        have hbot : Iseg j = ⊥ := by
          refine le_bot_iff.1 (hsegle j ⊥ fun k hk => ?_)
          rw [Submodule.mem_bot]
          exact hgzero k (zero_dvd_iff.1 (hgj ▸ hdvd k j hk)) (W k) (hWI k) (hW2 k)
        rw [hIsegsucc, hbot, bot_sup_eq]
        exact hspanproj _
      · obtain ⟨t, ht0, htmem⟩ := hstep6 j hj hgj
        rw [hIsegsucc]
        exact projective_sup_span_of_Ymap_mem t.natDegree t rfl ht0 (Iseg j) (ihj (by omega))
          (W (j + 1)) htmem
  rw [hIeq]
  exact hmain N le_rfl

/-- `PROP_000070` ("hereditary") for `RING_000066`, left-handed: every left ideal of `A₁(ℚ)` is
projective.

This is **Rinehart's theorem**: G. S. Rinehart, *Note on the global dimension of a certain ring*,
Proc. Amer. Math. Soc. **13** (1962), 341–346, Proposition 2 (`gl.d.(A₁(F)) ≤ 1` for
`char F = 0`); DART cites it through McConnell–Robson, *Noncommutative Noetherian Rings*, p. 250.
The content is `R_66_isLeftHereditary` above. -/
@[dart_ring_property]
theorem P_70_left_R_66 : P_70.left R_66 := R_66_isLeftHereditary

/-- `PROP_000070` for `RING_000066` on both sides.  The right-handed half is *not* independent
content: the anti-automorphism `x ↔ y` (`R_66_ringEquivOp`) transports the left-handed
statement. -/
@[dart_ring_property]
theorem P_70_right_R_66 : P_70.right R_66 := (R_66_left_iff_right P_70).1 P_70_left_R_66

end DartLean
