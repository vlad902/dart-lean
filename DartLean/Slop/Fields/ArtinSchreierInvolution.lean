module

public import DartLean.Slop.Fields.ArtinSchreierRealClosed
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-!
# Artin–Schreier: an algebraically closed field of characteristic zero is `F(√-1)`, `F` real closed

Let `K` be algebraically closed of characteristic zero.

* `exists_maximal_isSemireal` — Zorn: a maximal semireal subfield `F ≤ K` (a sum-of-squares
  identity in a union of a chain lives in one member).
* `isRealClosed_of_maximal` — such an `F` is real closed: `x` or `-x` is a square (look at
  `F⟮√x⟯`), and an odd-degree irreducible polynomial over `F` is linear (strong induction on the
  degree, clearing `1 + Σ gⱼ² ≡ 0 mod minpoly`).
* `adjoin_eq_top_of_maximal` — `K` is algebraic over `F` (for transcendental `x`, `F⟮x⟯` is semireal)
  and `K = F⟮i⟯`, `i² = -1` (`isAlgClosed_of_isRealClosed`).
* `exists_ringEquiv_involutive_inv` — **main theorem**: there is a ring automorphism `s` of `K`
  with `s ∘ s = id` and `s ζ = ζ⁻¹` for every root of unity `ζ`.

The maximality condition must be semireality: a maximal subfield merely avoiding `√-1` need not be
real (a char-0 field with absolute Galois group `ℤ₂` and quadratic extension `F(√-1)` is maximal
`√-1`-free in its algebraic closure).
-/

noncomputable section

open Polynomial Module IntermediateField

namespace DartLean
namespace ArtinSchreier

theorem isSemireal_of_ringHom {A B : Type*} [CommRing A] [CommRing B] [IsSemireal B]
    (f : A →+* B) : IsSemireal A := by
  rw [isSemireal_iff_not_isSumSq_neg_one]
  intro h
  exact IsSemireal.not_isSumSq_neg_one B (by simpa using isSumSq_map f h)

section Zorn

variable {K : Type*} [Field K]

theorem isSemireal_sSup_of_isChain {c : Set (Subfield K)} (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) (h : ∀ S ∈ c, IsSemireal S) : IsSemireal (sSup c : Subfield K) := by
  have hdir : DirectedOn (· ≤ ·) c := hc.directedOn
  have key : ∀ x : ↥(sSup c), IsSumSq x → ∃ S ∈ c, ∃ hx : (x : K) ∈ S,
      IsSumSq (⟨x, hx⟩ : S) := by
    intro x hx
    induction hx with
    | zero =>
      obtain ⟨S, hS⟩ := hne
      exact ⟨S, hS, S.zero_mem, IsSumSq.zero⟩
    | @sq_add a s _ ih =>
      obtain ⟨S₁, hS₁, hs₁, h₁⟩ := ih
      obtain ⟨S₂, hS₂, ha₂⟩ := (Subfield.mem_sSup_of_directedOn hne hdir).mp a.property
      obtain ⟨S₃, hS₃, h13, h23⟩ := hdir S₁ hS₁ S₂ hS₂
      refine ⟨S₃, hS₃, S₃.add_mem (S₃.mul_mem (h23 ha₂) (h23 ha₂)) (h13 hs₁), ?_⟩
      exact IsSumSq.sq_add (⟨a, h23 ha₂⟩ : S₃) (isSumSq_map (Subfield.inclusion h13) h₁)
  rw [isSemireal_iff_not_isSumSq_neg_one]
  intro h1
  obtain ⟨S, hS, hm, hsq⟩ := key _ h1
  have := h S hS
  apply IsSemireal.not_isSumSq_neg_one S
  convert hsq using 1

variable [CharZero K]

theorem exists_maximal_isSemireal :
    ∃ F : Subfield K, Maximal (fun S : Subfield K => IsSemireal S) F := by
  let f := Rat.castHom K
  have h0 : IsSemireal f.fieldRange := isSemireal_of_ringHom f.rangeRestrictFieldEquiv.symm.toRingHom
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ {S : Subfield K | IsSemireal S}
    (fun c hcs hc y hy => ⟨sSup c, isSemireal_sSup_of_isChain hc ⟨y, hy⟩ hcs,
      fun _ hz => le_sSup hz⟩) _ h0
  exact ⟨F, hF⟩

end Zorn

section Maximal

variable {K : Type*} [Field K] [IsAlgClosed K] {F : Subfield K}
  (hF : Maximal (fun S : Subfield K => IsSemireal S) F)
include hF

omit [IsAlgClosed K] in
theorem mem_of_isSemireal {E : IntermediateField F K} (hE : IsSemireal E) {x : K} (hx : x ∈ E) :
    x ∈ F := by
  have hle : F ≤ E.toSubfield := fun y hy => E.algebraMap_mem ⟨y, hy⟩
  exact hF.2 hE hle hx

theorem isSumSq_neg_of_not_isSquare {x : F} (hx : ¬ IsSquare x) : IsSumSq (-x) := by
  have : IsSemireal F := hF.1
  obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (x : K)
  have hrF : r ∉ F := fun h => hx ⟨⟨r, h⟩, Subtype.ext hr⟩
  have hns : IsSumSq (-1 : F⟮r⟯) := by
    by_contra h
    exact hrF (mem_of_isSemireal hF (IsSemireal.of_not_isSumSq_neg_one h)
      (mem_adjoin_simple_self F r))
  have key : ∀ y : F⟮r⟯, IsSumSq y →
      ∃ A B c : F, IsSumSq A ∧ IsSumSq B ∧ (y : K) = A + B * x + c * r := by
    intro y hy
    induction hy with
    | zero => exact ⟨0, 0, 0, .zero, .zero, by simp⟩
    | @sq_add z s _ ih =>
      obtain ⟨A, B, c, hA, hB, hs⟩ := ih
      obtain ⟨a, b, hz⟩ := mem_adjoin_of_mul_self_eq (e := x) (by rw [← hr]; rfl) z.property
      refine ⟨a * a + A, b * b + B, a * b + a * b + c, .sq_add a hA, .sq_add b hB, ?_⟩
      have hz' : (z : K) = a + b * r := hz
      push_cast
      rw [hs, hz']
      linear_combination (b : K) * b * hr.symm
  obtain ⟨A, B, c, hA, hB, h1⟩ := key _ hns
  push_cast at h1
  have hc : c = 0 := by
    by_contra hc
    apply hrF
    have : r = (((-1 - A - B * x) / c : F) : K) := by
      have hc' : (c : K) ≠ 0 := by exact_mod_cast hc
      push_cast
      field_simp
      linear_combination -h1
    rw [this]; exact Subtype.mem _
  subst hc
  rw [ZeroMemClass.coe_zero, zero_mul, add_zero] at h1
  have h2 : (-1 : F) = A + B * x := Subtype.ext (by push_cast; linear_combination h1)
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact IsSemireal.not_isSumSq_neg_one F (by rw [h2]; simpa using hA)
  have : -x = (1 + A) * B * (B⁻¹ * B⁻¹) := by
    field_simp
    linear_combination h2
  rw [this]
  exact ((IsSumSq.one.add hA).mul hB).mul (IsSumSq.mul_self _)

theorem isSquare_or_isSquare_neg_of_maximal (x : F) : IsSquare x ∨ IsSquare (-x) := by
  have : IsSemireal F := hF.1
  by_contra h
  push Not at h
  have h1 := isSumSq_neg_of_not_isSquare hF h.1
  have h2 := isSumSq_neg_of_not_isSquare hF h.2
  rw [neg_neg] at h2
  have hx0 : x ≠ 0 := by rintro rfl; exact h.1 ⟨0, by simp⟩
  apply IsSemireal.not_isSumSq_neg_one F
  have : (-1 : F) = (-x) * x * (x⁻¹ * x⁻¹) := by field_simp
  rw [this]
  exact (h1.mul h2).mul (IsSumSq.mul_self _)

theorem natDegree_minpoly_eq_one_of_odd :
    ∀ n : ℕ, ∀ θ : K, (minpoly F θ).natDegree = n → Odd n → n = 1 := by
  have : IsSemireal F := hF.1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro θ hθ hodd
  by_contra hn1
  have hn0 : n ≠ 0 := by rintro rfl; simp at hodd
  have hint : IsIntegral F θ := by
    by_contra h
    rw [minpoly.eq_zero h, natDegree_zero] at hθ
    exact hn0 hθ.symm
  have hθF : θ ∉ F := fun h => hn1 (hθ ▸ minpoly.natDegree_eq_one_iff.mpr ⟨⟨θ, h⟩, rfl⟩)
  have hns : IsSumSq (-1 : F⟮θ⟯) := by
    by_contra h
    exact hθF (mem_of_isSemireal hF (IsSemireal.of_not_isSumSq_neg_one h)
      (mem_adjoin_simple_self F θ))
  have hmon := minpoly.monic hint
  have key : ∀ y : F⟮θ⟯, IsSumSq y →
      ∃ P : F[X], IsSumSq P ∧ P.natDegree ≤ 2 * (n - 1) ∧ aeval θ P = y := by
    intro y hy
    induction hy with
    | zero => exact ⟨0, .zero, by simp, by simp⟩
    | @sq_add z s _ ih =>
      obtain ⟨P, hP, hPd, hPe⟩ := ih
      have hz : (z : K) ∈ (aeval (R := F) θ).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval F θ,
          ← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
        exact z.property
      obtain ⟨g, hg⟩ := hz
      have hg'd : (g %ₘ minpoly F θ).natDegree < n :=
        hθ ▸ natDegree_modByMonic_lt g hmon (minpoly.ne_one F θ)
      have hg'e : aeval θ (g %ₘ minpoly F θ) = z := by
        rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval F θ)]; exact hg
      refine ⟨g %ₘ minpoly F θ * (g %ₘ minpoly F θ) + P, .sq_add _ hP, ?_, ?_⟩
      · refine (natDegree_add_le _ _).trans (max_le ?_ hPd)
        exact natDegree_mul_le.trans (by omega)
      · simp [hg'e, hPe]
  obtain ⟨P, hP, hPd, hPe⟩ := key _ hns
  have hS0 : 1 * 1 + P ≠ 0 := PolySumSq.mul_self_add_ne_zero one_ne_zero hP
  have hSsq : IsSumSq (1 * 1 + P) := .sq_add 1 hP
  have hSe : aeval θ (1 * 1 + P) = 0 := by simp [hPe]
  obtain ⟨h, hh⟩ := minpoly.dvd F θ hSe
  have hSeven : Even (1 * 1 + P).natDegree :=
    ((PolySumSq.isSumSq_eq_zero_or hSsq).resolve_left hS0).1
  have hSd : (1 * 1 + P).natDegree ≤ 2 * (n - 1) :=
    (natDegree_add_le _ _).trans (max_le (by simp) hPd)
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hh; exact hS0 hh
  have hdeg : (1 * 1 + P).natDegree = n + h.natDegree := by
    rw [hh, natDegree_mul hmon.ne_zero hh0, hθ]
  have hhodd : Odd h.natDegree := by
    obtain ⟨k, hk⟩ := hSeven
    obtain ⟨m, hm⟩ := hodd
    exact ⟨k - m - 1, by omega⟩
  obtain ⟨q, hqodd, hqmon, hqirr, hqh⟩ := exists_odd_natDegree_monic_irreducible_factor h hhodd
  have hqd : q.natDegree < n := (natDegree_le_of_dvd hqh hh0).trans_lt (by omega)
  obtain ⟨θ', hθ'⟩ := IsAlgClosed.exists_aeval_eq_zero K q (degree_pos_of_irreducible hqirr).ne'
  have hmin : q = minpoly F θ' := minpoly.eq_of_irreducible_of_monic hqirr hθ' hqmon
  have h1 : q.natDegree = 1 := ih _ hqd θ' (by rw [← hmin]) hqodd
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp (hmin ▸ h1)
  have hSθ' : aeval θ' (1 * 1 + P) = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero (hqh.trans (Dvd.intro_left _ hh.symm)) hθ'
  rw [← hc, aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap F K).injective] at hSθ'
  have hPc : IsSumSq (aeval c P) := isSumSq_map (aeval c) hP
  exact mul_self_add_isSumSq_ne_zero one_ne_zero hPc (by simpa using hSθ')

theorem isRealClosed_of_maximal : IsRealClosed F where
  toIsSemireal := hF.1
  isSquare_or_isSquare_neg := isSquare_or_isSquare_neg_of_maximal hF
  exists_isRoot_of_odd_natDegree {f} hf := by
    refine exists_root_of_odd_natDegree_irreducible_imp_natDegree_eq_one
      (fun {q} hqmon hqodd hqirr => ?_) f hf
    obtain ⟨θ', hθ'⟩ :=
      IsAlgClosed.exists_aeval_eq_zero K q (degree_pos_of_irreducible hqirr).ne'
    have hmin : q = minpoly F θ' := minpoly.eq_of_irreducible_of_monic hqirr hθ' hqmon
    exact natDegree_minpoly_eq_one_of_odd hF _ θ' (by rw [← hmin]) hqodd

omit [IsAlgClosed K] in
/-- `K` is algebraic over a maximal semireal subfield: for transcendental `x`, `F⟮x⟯` is semireal
(clear denominators in `-1 = Σ (pⱼ(x)/qⱼ(x))²`). -/
theorem isIntegral_of_maximal (x : K) : IsIntegral F x := by
  have : IsSemireal F := hF.1
  by_contra hx
  have htr : ∀ p : F[X], aeval x p = 0 → p = 0 := fun p hp => by
    by_contra h0
    exact hx (isAlgebraic_iff_isIntegral.mp ⟨p, h0, hp⟩)
  have key : ∀ y : F⟮x⟯, IsSumSq y → ∃ d t : F[X], d ≠ 0 ∧ IsSumSq t ∧
      aeval x d * aeval x d * y = aeval x t := by
    intro y hy
    induction hy with
    | zero => exact ⟨1, 0, one_ne_zero, .zero, by simp⟩
    | @sq_add z s _ ih =>
      obtain ⟨d, t, hd, ht, hdt⟩ := ih
      obtain ⟨p, q, hz⟩ := (mem_adjoin_simple_iff F (z : K)).mp z.property
      by_cases hq : q = 0
      · refine ⟨d, t, hd, ht, ?_⟩
        rw [hq, map_zero, div_zero] at hz
        push_cast
        rw [hz, ← hdt]
        ring
      · have hqx : aeval x q ≠ 0 := fun h => hq (htr q h)
        refine ⟨q * d, p * d * (p * d) + q * q * t, mul_ne_zero hq hd,
          .sq_add _ ((IsSumSq.mul_self q).mul ht), ?_⟩
        push_cast
        simp only [map_add, map_mul]
        rw [hz, ← hdt]
        field_simp
  have hsr : IsSemireal F⟮x⟯ := by
    rw [isSemireal_iff_not_isSumSq_neg_one]
    intro h
    obtain ⟨d, t, hd, ht, hdt⟩ := key _ h
    apply PolySumSq.mul_self_add_ne_zero hd ht
    apply htr
    simp only [map_add, map_mul]
    push_cast at hdt
    linear_combination -hdt
  exact hx (isIntegral_algebraMap (x := (⟨x, mem_of_isSemireal hF hsr
    (mem_adjoin_simple_self F x)⟩ : F)))

/-- **Artin–Schreier.** A maximal semireal subfield `F` of `K` is real closed and `K = F(i)`. -/
theorem exists_adjoin_eq_top_of_maximal :
    ∃ i : K, i * i = -1 ∧ minpoly F i = X ^ 2 + 1 ∧ F⟮i⟯ = ⊤ ∧ finrank F K = 2 := by
  have : IsRealClosed F := isRealClosed_of_maximal hF
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : K)
  have hint := isIntegral_of_maximal hF i
  have hmon : (X ^ 2 + 1 : F[X]).Monic := monic_X_pow_add_C _ two_ne_zero
  have hroot : aeval i (X ^ 2 + 1 : F[X]) = 0 := by simp [sq, ← hi]
  have hdvd := minpoly.dvd F i hroot
  have hdeg2 : (X ^ 2 + 1 : F[X]).natDegree = 2 := natDegree_X_pow_add_C
  have hle : (minpoly F i).natDegree ≤ 2 := hdeg2 ▸ natDegree_le_of_dvd hdvd hmon.ne_zero
  have hne1 : (minpoly F i).natDegree ≠ 1 := fun h =>
    notMem_range_of_mul_self_eq_neg_one (F := F) hi.symm (minpoly.natDegree_eq_one_iff.mp h)
  have hpos := minpoly.natDegree_pos hint
  have h2 : (minpoly F i).natDegree = 2 := by omega
  have hmin : minpoly F i = X ^ 2 + 1 :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon hdvd (by omega)).symm
  have hL : finrank F F⟮i⟯ = 2 := (adjoin.finrank hint).trans h2
  have hgen : AdjoinSimple.gen F i * AdjoinSimple.gen F i = -1 := Subtype.ext (by simp [← hi])
  have : IsAlgClosed F⟮i⟯ := isAlgClosed_of_isRealClosed hL hgen
  have htop : F⟮i⟯ = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    have hy : IsIntegral F⟮i⟯ y := (isIntegral_of_maximal hF y).tower_top
    have h1 := IsAlgClosed.degree_eq_one_of_irreducible F⟮i⟯ (minpoly.irreducible hy)
    obtain ⟨w, hw⟩ := minpoly.natDegree_eq_one_iff.mp (natDegree_eq_of_degree_eq_some h1)
    rw [← hw]
    exact w.property
  refine ⟨i, hi.symm, hmin, htop, ?_⟩
  rw [← finrank_top', ← htop, hL]

end Maximal

/-- In a semireal field, a sum of squares that is a root of unity is `1`. -/
theorem eq_one_of_isSumSq_of_pow_eq_one {F : Type*} [Field F] [IsSemireal F] {N : F}
    (hN : IsSumSq N) {n : ℕ} (hn : 0 < n) (h : N ^ n = 1) : N = 1 := by
  by_contra h1
  have hgeom : ∑ k ∈ Finset.range n, N ^ k = 0 := by
    have := geom_sum_mul N n
    rw [h, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [Finset.sum_range_succ', pow_zero] at hgeom
  have hpow : ∀ k, IsSumSq (N ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact IsSumSq.one
    | succ k ih => rw [pow_succ]; exact ih.mul hN
  have : IsSumSq (∑ k ∈ Finset.range (0 + m), N ^ (k + 1)) := IsSumSq.sum fun k _ => hpow (k + 1)
  exact mul_self_add_isSumSq_ne_zero one_ne_zero this (by rw [one_mul, add_comm]; exact hgeom)

/-- **Main theorem.** An algebraically closed field `K` of characteristic zero has a ring
automorphism `s` with `s ∘ s = id` and `s ζ = ζ⁻¹` for every root of unity `ζ` ("complex
conjugation" with respect to a real closed subfield `F`, `K = F(√-1)`). -/
theorem exists_ringEquiv_involutive_inv (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    ∃ s : K ≃+* K, (∀ x, s (s x) = x) ∧ ∀ ζ : K, ∀ n : ℕ, 0 < n → ζ ^ n = 1 → s ζ = ζ⁻¹ := by
  obtain ⟨F, hF⟩ := exists_maximal_isSemireal (K := K)
  have : IsSemireal F := hF.1
  obtain ⟨i, hi, hmin, htop, -⟩ := exists_adjoin_eq_top_of_maximal hF
  have hint : IsIntegral F i := isIntegral_of_maximal hF i
  have hmem : -i ∈ (minpoly F i).aroots K := by
    rw [mem_aroots, hmin]
    refine ⟨(monic_X_pow_add_C _ two_ne_zero).ne_zero, ?_⟩
    simp [sq, hi]
  let φ : F⟮i⟯ →ₐ[F] K := (algHomAdjoinIntegralEquiv F hint).symm ⟨-i, hmem⟩
  have hφ : φ (AdjoinSimple.gen F i) = -i := algHomAdjoinIntegralEquiv_symm_apply_gen F hint _
  let e : K ≃ₐ[F] F⟮i⟯ := ((equivOfEq htop).trans topEquiv).symm
  have he : ∀ y, ((e y : F⟮i⟯) : K) = y := fun y => rfl
  let σ : K →ₐ[F] K := φ.comp e.toAlgHom
  have hσi : σ i = -i := by
    have : e i = AdjoinSimple.gen F i := Subtype.ext (he i)
    change φ (e i) = -i
    rw [this, hφ]
  have hrepr : ∀ y : K, ∃ a b : F, y = algebraMap F K a + algebraMap F K b * i := fun y =>
    mem_adjoin_of_mul_self_eq (e := -1) (by simp [hi]) (htop ▸ mem_top : y ∈ F⟮i⟯)
  have hσab : ∀ a b : F, σ (algebraMap F K a + algebraMap F K b * i) =
      algebraMap F K a - algebraMap F K b * i := fun a b => by
    rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hσi]; ring
  have hinv : ∀ y, σ (σ y) = y := fun y => by
    obtain ⟨a, b, rfl⟩ := hrepr y
    rw [hσab, map_sub, map_mul, AlgHom.commutes, AlgHom.commutes, hσi]; ring
  refine ⟨(AlgEquiv.ofAlgHom σ σ (AlgHom.ext hinv) (AlgHom.ext hinv)).toRingEquiv, hinv, ?_⟩
  intro ζ n hn hζ
  change σ ζ = ζ⁻¹
  obtain ⟨a, b, rfl⟩ := hrepr ζ
  apply eq_inv_of_mul_eq_one_right
  have hN : (algebraMap F K a + algebraMap F K b * i) * σ (algebraMap F K a + algebraMap F K b * i)
      = algebraMap F K (a * a + b * b) := by
    rw [hσab, map_add, map_mul, map_mul]; linear_combination (-(algebraMap F K b) ^ 2) * hi
  rw [hN]
  have hNn : (a * a + b * b) ^ n = 1 := by
    apply (algebraMap F K).injective
    rw [map_pow, ← hN, mul_pow, hζ, ← map_pow, hζ, map_one, one_mul, map_one]
  rw [eq_one_of_isSumSq_of_pow_eq_one (IsSumSq.sq_add a (IsSumSq.mul_self b)) hn hNn, map_one]

end ArtinSchreier
end DartLean
