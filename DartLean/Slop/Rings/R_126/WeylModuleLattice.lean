module

public import DartLean.Slop.Rings.R_66.Opposite
public import Mathlib.RingTheory.Filtration
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

namespace DartLean

/-! # Operators on simple modules over the first Weyl algebra

For a simple module `N` over `A₁(ℚ) = R_66` (`x = ∂`, `y = t`) there is an element `b` acting
injectively but not surjectively. The module is
given through a ring hom `ψ : R_66 →+* A` and an `A`-module `N`, so that the same statements
cover left modules (`ψ = id`), right modules (`ψ = R_66.opEquiv`) and twists by the Fourier
automorphism `R_66.fourier`.

* `R_66.exists_normalForm`: `b ≠ 0` is `Σ_{j ≤ m} p_j(y) xʲ` with `p_m ≠ 0`.
* `R_126.WeylModule.eq_zero_of_forall_mem_pow`: if `N` is `ℚ[y]`-torsion-free and cyclic on `u`, and
  `b u = 0` with leading coefficient `D`, then `⋂ₖ (y - c)ᵏ N = 0` whenever `D(c) ≠ 0`. The proof
  is the lattice argument: `L₀ = Σ_{j<m} ℚ[y] xʲ u` satisfies `D x L₀ ⊆ L₀`, every element has a
  `Dᵉ`-multiple in `L₀`, and Krull's intersection theorem applies to the finite `ℚ[y]`-module `L₀`.
* torsion dichotomy and the absence of nonzero finite-dimensional modules (trace of `[x, y] = 1`).
* `R_126.WeylModule.exists_injective_not_surjective`: the injective non-surjective `b` above.
-/

open Polynomial

namespace R_66

theorem x_mul_Ymap (p : ℚ[X]) : x * Ymap p = Ymap p * x + Ymap (derivative p) := by
  rw [← adx_Ymap, adAlg_apply]; abel

theorem Ymap_mul_x (p : ℚ[X]) : Ymap p * x = x * Ymap p - Ymap (derivative p) := by
  rw [x_mul_Ymap]; abel

theorem Ymap_C (c : ℚ) : Ymap (C c) = algebraMap ℚ R_66 c := by simp [Ymap]

/-- Every element is a finite sum `Σ_{j < K} p_j(y) xʲ`. -/
theorem exists_sum_range (b : R_66) :
    ∃ (K : ℕ) (p : ℕ → ℚ[X]), b = ∑ j ∈ Finset.range K, Ymap (p j) * x ^ j := by
  have hmem : b ∈ Submodule.span ℚ (Set.range fun p : ℕ × ℕ => y ^ p.1 * x ^ p.2) := by
    rw [span_monomials]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  refine ⟨c.support.sup Prod.snd + 1, fun j => ∑ q ∈ c.support.filter (fun q => q.2 = j),
    C (c q) * X ^ q.1, ?_⟩
  rw [← hc, Finsupp.sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := c.support) (t := Finset.range
    (c.support.sup Prod.snd + 1)) (g := Prod.snd)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(Finset.mem_filter.1 hq).2.symm, map_mul, Ymap_C, map_pow, Ymap_X, Algebra.smul_def,
      mul_assoc]
  · intro q hq
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hq))

/-- **Normal form.** A nonzero element is `Σ_{j ≤ m} p_j(y) xʲ` with `p_m ≠ 0`. -/
theorem exists_normalForm {b : R_66} (hb : b ≠ 0) :
    ∃ (m : ℕ) (p : ℕ → ℚ[X]), p m ≠ 0 ∧ b = ∑ j ∈ Finset.range (m + 1), Ymap (p j) * x ^ j := by
  obtain ⟨K, p, hK⟩ := exists_sum_range b
  induction K with
  | zero => exact absurd (by simpa using hK) hb
  | succ K ih =>
    by_cases hpK : p K = 0
    · refine ih ?_
      rw [hK, Finset.sum_range_succ, hpK, map_zero, zero_mul, add_zero]
    · exact ⟨K, p, hpK, hK⟩

/-! ### The Fourier automorphism `x ↦ -y`, `y ↦ x` -/

/-- The free-algebra map behind the Fourier automorphism. -/
noncomputable def fourierFree : WeylFree →ₐ[ℚ] R_66 :=
  FreeAlgebra.lift ℚ fun i => if i = 0 then -y else x

/-- The Fourier automorphism `x ↦ -y`, `y ↦ x` of `A₁(ℚ)`. -/
noncomputable def fourier : R_66 →ₐ[ℚ] R_66 :=
  RingQuot.liftAlgHom ℚ ⟨fourierFree, by
    rintro _ _ ⟨⟩
    simp only [map_sub, map_mul, map_one, fourierFree, R_66.X0, R_66.Y0, FreeAlgebra.lift_ι_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, neg_mul, mul_neg]
    rw [← rel]; abel⟩

theorem fourier_mk (a : WeylFree) : fourier (mk a) = fourierFree a := by
  rw [fourier, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem fourier_x : fourier x = -y := by
  rw [x, fourier_mk]; simp [fourierFree, R_66.X0]

@[simp] theorem fourier_y : fourier y = x := by
  rw [y, fourier_mk]; simp [fourierFree, R_66.Y0]

theorem fourier_Ymap (p : ℚ[X]) : fourier (Ymap p) = aeval x p := by
  rw [Ymap, ← Polynomial.aeval_algHom_apply, fourier_y]

theorem fourier_injective : Function.Injective fourier := by
  have h : (fourier.comp (fourier.comp fourier)).comp fourier = AlgHom.id ℚ R_66 :=
    algHom_ext (by simp) (by simp)
  intro a b hab
  have := congrArg (fourier.comp (fourier.comp fourier)) hab
  simpa [← AlgHom.comp_apply, h] using this

theorem fourier_surjective : Function.Surjective fourier := by
  have h : fourier.comp (fourier.comp (fourier.comp fourier)) = AlgHom.id ℚ R_66 :=
    algHom_ext (by simp) (by simp)
  intro s
  exact ⟨(fourier.comp (fourier.comp fourier)) s,
    congrArg (fun f : R_66 →ₐ[ℚ] R_66 => f s) h⟩

/-- Induction over the PBW monomials `yⁱxʲ`. -/
theorem induction_monomial {P : R_66 → Prop} (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (q : ℚ) a, P a → P (q • a)) (hmono : ∀ i j, P (y ^ i * x ^ j)) (s : R_66) : P s := by
  have hmem : s ∈ Submodule.span ℚ (Set.range fun p : ℕ × ℕ => y ^ p.1 * x ^ p.2) := by
    rw [span_monomials]; trivial
  induction hmem using Submodule.span_induction with
  | mem z hz => obtain ⟨⟨i, j⟩, rfl⟩ := hz; exact hmono i j
  | zero => exact h0
  | add a b _ _ ha hb => exact hadd a b ha hb
  | smul q a _ ha => exact hsmul q a ha

end R_66

namespace R_66

theorem mul_derivative_pow (D : ℚ[X]) (e : ℕ) :
    D * derivative (D ^ e) = C (e : ℚ) * derivative D * D ^ e := by
  rw [derivative_pow]
  cases e with
  | zero => simp
  | succ e => rw [Nat.add_one_sub_one]; ring

theorem Dx_mul_eq (D : ℚ[X]) (e j : ℕ) :
    Ymap (D ^ (e + 1)) * x ^ (j + 1) = (Ymap D * x) * (Ymap (D ^ e) * x ^ j) -
      Ymap (C (e : ℚ) * derivative D) * (Ymap (D ^ e) * x ^ j) := by
  have h1 : (Ymap D * x) * (Ymap (D ^ e) * x ^ j) = Ymap D * (x * Ymap (D ^ e)) * x ^ j := by
    simp only [mul_assoc]
  rw [h1, x_mul_Ymap, mul_add, add_mul, ← mul_assoc, ← map_mul, ← pow_succ', mul_assoc,
    ← pow_succ', ← map_mul, mul_derivative_pow, map_mul _ (C (e : ℚ) * derivative D), mul_assoc]
  abel

end R_66

/-! ### Modules over `A₁(ℚ)` through a ring hom `ψ` -/

namespace R_126.WeylModule

open R_66

variable {A N : Type*} [Ring A] [AddCommGroup N] [Module A N] (ψ : R_66 →+* A)

/-- `N` is torsion-free over `ℚ[y]`. -/
def YTorsionFree : Prop := ∀ p : ℚ[X], p ≠ 0 → ∀ n : N, ψ (Ymap p) • n = 0 → n = 0

section Lattice

/-- The lattice `L₀ = Σ_{j<m} ℚ[y] xʲ u`. -/
noncomputable def L0 [Module ℚ[X] N] (u : N) (m : ℕ) : Submodule ℚ[X] N :=
  Submodule.span ℚ[X] (Set.range fun j : Fin m => ψ (x ^ (j : ℕ)) • u)

variable [Module ℚ[X] N] {ψ} (hX : ∀ (f : ℚ[X]) (n : N), f • n = ψ (Ymap f) • n)
  (u : N) (m : ℕ) (p : ℕ → ℚ[X])

include hX

omit hX in
theorem gen_mem_L0 {j : ℕ} (hj : j < m) : ψ (x ^ j) • u ∈ L0 ψ u m :=
  Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

theorem poly_gen_mem_L0 (f : ℚ[X]) {j : ℕ} (hj : j < m) : ψ (Ymap f * x ^ j) • u ∈ L0 ψ u m := by
  rw [map_mul, mul_smul, ← hX]
  exact Submodule.smul_mem _ f (gen_mem_L0 u m hj)

theorem top_mem_L0 (hbu : ψ (∑ j ∈ Finset.range (m + 1), Ymap (p j) * x ^ j) • u = 0) :
    ψ (Ymap (p m) * x ^ m) • u ∈ L0 ψ u m := by
  rw [Finset.sum_range_succ, map_add, add_smul] at hbu
  have h : ψ (Ymap (p m) * x ^ m) • u =
      -(ψ (∑ j ∈ Finset.range m, Ymap (p j) * x ^ j) • u) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hbu
  rw [h]
  refine Submodule.neg_mem _ ?_
  rw [map_sum, Finset.sum_smul]
  exact Submodule.sum_mem _ fun j hj => poly_gen_mem_L0 hX u m (p j) (Finset.mem_range.1 hj)

/-- `D x L₀ ⊆ L₀` for the leading coefficient `D = p m`. -/
theorem Dx_mem_L0 (hbu : ψ (∑ j ∈ Finset.range (m + 1), Ymap (p j) * x ^ j) • u = 0)
    {l : N} (hl : l ∈ L0 ψ u m) : ψ (Ymap (p m) * x) • l ∈ L0 ψ u m := by
  induction hl using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    rw [← mul_smul, ← map_mul, mul_assoc, ← pow_succ']
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with h | h
    · exact poly_gen_mem_L0 hX u m _ h
    · rw [show (j : ℕ) + 1 = m from h]; exact top_mem_L0 hX u m p hbu
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul f l hl0 hl =>
    have e : Ymap (p m) * x * Ymap f =
        Ymap f * (Ymap (p m) * x) + Ymap (p m * derivative f) := by
      rw [mul_assoc, x_mul_Ymap, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        ← map_mul, mul_comm (p m) f]
    rw [hX, ← mul_smul, ← map_mul, e, map_add, add_smul, map_mul, mul_smul, ← hX, ← hX]
    exact Submodule.add_mem _ (Submodule.smul_mem _ f hl) (Submodule.smul_mem _ _ hl0)

theorem exists_pow_x_pow_mem_L0
    (hbu : ψ (∑ j ∈ Finset.range (m + 1), Ymap (p j) * x ^ j) • u = 0) (j : ℕ) :
    ∃ e, ψ (Ymap (p m ^ e) * x ^ j) • u ∈ L0 ψ u m := by
  induction j with
  | zero =>
    rcases Nat.eq_zero_or_pos m with hm | hm
    · refine ⟨1, ?_⟩
      have := top_mem_L0 hX u m p hbu
      rw [pow_one, pow_zero]
      rw [hm, pow_zero] at this
      rwa [hm]
    · exact ⟨0, by simpa using gen_mem_L0 (ψ := ψ) u m hm⟩
  | succ j ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e + 1, ?_⟩
    rw [Dx_mul_eq, map_sub, sub_smul, map_mul ψ (Ymap (p m) * x), mul_smul,
      map_mul ψ (Ymap (C (e : ℚ) * derivative (p m))), mul_smul, ← hX]
    exact Submodule.sub_mem _ (Dx_mem_L0 hX u m p hbu he) (Submodule.smul_mem _ _ he)

/-- Every element of the cyclic module has a `Dᵉ`-multiple in `L₀`. -/
theorem exists_pow_mul_mem_L0
    (hbu : ψ (∑ j ∈ Finset.range (m + 1), Ymap (p j) * x ^ j) • u = 0) (s : R_66) :
    ∃ e, ψ (Ymap (p m ^ e) * s) • u ∈ L0 ψ u m := by
  induction s using induction_monomial with
  | h0 => exact ⟨0, by simp⟩
  | hadd a b ha hb =>
    obtain ⟨e₁, h₁⟩ := ha
    obtain ⟨e₂, h₂⟩ := hb
    refine ⟨e₁ + e₂, ?_⟩
    have e : Ymap (p m ^ (e₁ + e₂)) * (a + b) =
        Ymap (p m ^ e₂) * (Ymap (p m ^ e₁) * a) + Ymap (p m ^ e₁) * (Ymap (p m ^ e₂) * b) := by
      rw [pow_add, map_mul, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        mul_comm (p m ^ e₁)]
    have k : ∀ (f : ℚ[X]) (t : R_66), ψ (Ymap f * t) • u = f • (ψ t • u) := fun f t => by
      rw [hX, ← mul_smul, ← map_mul]
    rw [e, map_add, add_smul, k _ (Ymap (p m ^ e₁) * a), k _ (Ymap (p m ^ e₂) * b)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)
  | hsmul q a ha =>
    obtain ⟨e, he⟩ := ha
    refine ⟨e, ?_⟩
    rw [mul_smul_comm, Algebra.smul_def, ← Ymap_C, map_mul, mul_smul, ← hX]
    exact Submodule.smul_mem _ _ he
  | hmono i j =>
    obtain ⟨e, he⟩ := exists_pow_x_pow_mem_L0 hX u m p hbu j
    refine ⟨e, ?_⟩
    have e' : Ymap (p m ^ e) * (y ^ i * x ^ j) = Ymap (X ^ i) * (Ymap (p m ^ e) * x ^ j) := by
      rw [Ymap_X_pow, ← mul_assoc, ← mul_assoc, ← Ymap_X_pow, ← map_mul, ← map_mul,
        mul_comm (p m ^ e)]
    rw [e', map_mul, mul_smul, ← hX]
    exact Submodule.smul_mem _ _ he

/-- **The lattice argument.** If `N` is `ℚ[y]`-torsion-free and cyclic on `u`, `b u = 0` with
leading coefficient `D = p m ≠ 0`, and `D(c) ≠ 0`, then `⋂ₖ (y - c)ᵏ N = 0`. -/
theorem eq_zero_of_forall_mem_pow' (htf : YTorsionFree ψ (N := N))
    (hgen : ∀ w : N, ∃ s : R_66, w = ψ s • u) (hD : p m ≠ 0)
    (hbu : ψ (∑ j ∈ Finset.range (m + 1), Ymap (p j) * x ^ j) • u = 0) {c : ℚ}
    (hc : (p m).eval c ≠ 0) (w : N)
    (hw : ∀ k : ℕ, ∃ z : N, w = ψ (Ymap ((X - C c) ^ k)) • z) : w = 0 := by
  set D := p m with hDdef
  have hsat : ∀ z : N, ∃ e, D ^ e • z ∈ L0 ψ u m := by
    intro z
    obtain ⟨s, rfl⟩ := hgen z
    obtain ⟨e, he⟩ := exists_pow_mul_mem_L0 hX u m p hbu s
    exact ⟨e, by rw [hX, ← mul_smul, ← map_mul]; exact he⟩
  obtain ⟨e, he⟩ := hsat w
  set v := D ^ e • w with hv
  have hcop : IsCoprime (X - C c) D := by
    rw [(Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd, Polynomial.dvd_iff_isRoot]
    exact hc
  set I : Ideal ℚ[X] := Ideal.span {X - C c} with hI
  have : Module.Finite ℚ[X] (L0 ψ u m) := Module.Finite.span_of_finite ℚ[X] (Set.finite_range _)
  have hmem : (⟨v, he⟩ : L0 ψ u m) ∈ (⨅ k : ℕ, I ^ k • ⊤ : Submodule ℚ[X] (L0 ψ u m)) := by
    refine Submodule.mem_iInf _ |>.2 fun k => ?_
    obtain ⟨z, hz⟩ := hw k
    obtain ⟨E, hE⟩ := hsat z
    obtain ⟨t, h, hth⟩ := (hcop.pow (m := k) (n := E)).symm
    have hzw : w = (X - C c) ^ k • z := by rw [hX]; exact hz
    -- `v = (X - c)ᵏ • (t • Dᵉ • D^E • z + h • v)`
    have hl : t • D ^ e • D ^ E • z + h • v ∈ L0 ψ u m :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hE))
        (Submodule.smul_mem _ _ he)
    have hveq : v = (X - C c) ^ k • (t • D ^ e • D ^ E • z + h • v) := by
      have h1 : v = (t * D ^ E + h * (X - C c) ^ k) • v := by rw [hth, one_smul]
      conv_lhs => rw [h1]
      rw [add_smul, smul_add, mul_smul, mul_smul, hv, hzw]
      simp only [smul_smul]
      congr 1
      · ring_nf
      · ring_nf
    have hk : (X - C c) ^ k ∈ I ^ k := Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k
    have := Submodule.smul_mem_smul hk (Submodule.mem_top (x := (⟨_, hl⟩ : L0 ψ u m)))
    convert this using 1
    exact Subtype.ext hveq
  obtain ⟨⟨r, hrI⟩, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff I _).1 hmem
  have hr' : (1 - r) • v = 0 := by
    have := congrArg Subtype.val hr
    rw [Submodule.coe_smul] at this
    rw [sub_smul, one_smul, sub_eq_zero]
    exact this.symm
  have h1r : 1 - r ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [← h0, ← Ideal.eq_top_iff_one, hI, Ideal.span_singleton_eq_top] at hrI
    exact Polynomial.not_isUnit_X_sub_C c hrI
  rw [hX] at hr'
  have hv0 : v = 0 := htf _ h1r _ hr'
  rw [hv, hX] at hv0
  exact htf _ (pow_ne_zero _ hD) _ hv0

end Lattice

/-! ### Wrappers without a `ℚ[X]`-module instance -/

/-- `ℚ[X]` acting through `y`. -/
@[reducible] noncomputable def polyModule : Module ℚ[X] N :=
  Module.compHom N (ψ.comp (Ymap : ℚ[X] →+* R_66))

theorem exists_eval_ne_zero {D : ℚ[X]} (hD : D ≠ 0) : ∃ c : ℚ, D.eval c ≠ 0 := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset D.roots.toFinset
  refine ⟨c, fun h => hc ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hD]
  exact h

/-- **Lattice argument, packaged.** A `ℚ[y]`-torsion-free module, cyclic on `u` and killed by
some `b ≠ 0`, has `⋂ₖ (y - c)ᵏ N = 0` for some `c ∈ ℚ`. -/
theorem exists_iInf_eq_bot (htf : YTorsionFree ψ (N := N)) (u : N)
    (hgen : ∀ w : N, ∃ s : R_66, w = ψ s • u) {b : R_66} (hb : b ≠ 0) (hbu : ψ b • u = 0) :
    ∃ c : ℚ, ∀ w : N, (∀ k : ℕ, ∃ z : N, w = ψ (Ymap ((X - C c) ^ k)) • z) → w = 0 := by
  let := polyModule ψ (N := N)
  obtain ⟨m, p, hD, rfl⟩ := exists_normalForm hb
  obtain ⟨c, hc⟩ := exists_eval_ne_zero hD
  exact ⟨c, eq_zero_of_forall_mem_pow' (fun _ _ => rfl) u m p htf hgen hD hbu hc⟩

/-- In the torsion-free case `y - c` is injective and not surjective. -/
theorem exists_injective_not_surjective_of_tf (htf : YTorsionFree ψ (N := N)) (u : N)
    (hu : u ≠ 0) (hgen : ∀ w : N, ∃ s : R_66, w = ψ s • u) {b : R_66} (hb : b ≠ 0)
    (hbu : ψ b • u = 0) :
    ∃ c : ℚ, (∀ n : N, ψ (Ymap (X - C c)) • n = 0 → n = 0) ∧
      ∃ w : N, ∀ n : N, ψ (Ymap (X - C c)) • n ≠ w := by
  obtain ⟨c, hc⟩ := exists_iInf_eq_bot ψ htf u hgen hb hbu
  refine ⟨c, htf _ (X_sub_C_ne_zero c), ?_⟩
  by_contra hcon
  push Not at hcon
  have hpow : ∀ (k : ℕ) (w : N), ∃ z : N, w = ψ (Ymap ((X - C c) ^ k)) • z := by
    intro k
    induction k with
    | zero => intro w; exact ⟨w, by simp⟩
    | succ k ih =>
      intro w
      obtain ⟨z, hz⟩ := ih w
      obtain ⟨z', rfl⟩ := hcon z
      exact ⟨z', by rw [hz, ← mul_smul, ← map_mul, ← map_mul, ← pow_succ]⟩
  exact hu (hc u fun k => hpow k u)

/-! ### Torsion dichotomy -/

/-- `n` is `ℚ[y]`-torsion. -/
def IsYTorsion (n : N) : Prop := ∃ p : ℚ[X], p ≠ 0 ∧ ψ (Ymap p) • n = 0

theorem IsYTorsion.add {n n' : N} (h : IsYTorsion ψ n) (h' : IsYTorsion ψ n') :
    IsYTorsion ψ (n + n') := by
  obtain ⟨p, hp, hpn⟩ := h
  obtain ⟨q, hq, hqn⟩ := h'
  refine ⟨q * p, mul_ne_zero hq hp, ?_⟩
  have h1 : ψ (Ymap (q * p)) • n = 0 := by rw [map_mul, map_mul, mul_smul, hpn, smul_zero]
  have h2 : ψ (Ymap (q * p)) • n' = 0 := by
    rw [mul_comm, map_mul, map_mul, mul_smul, hqn, smul_zero]
  rw [smul_add, h1, h2, add_zero]

theorem IsYTorsion.ymap_smul {n : N} (h : IsYTorsion ψ n) (f : ℚ[X]) :
    IsYTorsion ψ (ψ (Ymap f) • n) := by
  obtain ⟨p, hp, hpn⟩ := h
  refine ⟨p, hp, ?_⟩
  rw [← mul_smul, ← map_mul, ← map_mul, mul_comm, map_mul, map_mul, mul_smul, hpn, smul_zero]

theorem IsYTorsion.x_smul {n : N} (h : IsYTorsion ψ n) : IsYTorsion ψ (ψ x • n) := by
  obtain ⟨p, hp, hpn⟩ := h
  refine ⟨p ^ 2, pow_ne_zero 2 hp, ?_⟩
  have e : Ymap (p ^ 2) * x = x * Ymap (p ^ 2) - Ymap (C 2 * derivative p) * Ymap p := by
    rw [Ymap_mul_x, ← map_mul, derivative_pow]
    congr 2
    norm_num
    ring
  rw [← mul_smul, ← map_mul, e, map_sub, sub_smul, map_mul, mul_smul, map_mul ψ (Ymap _),
    mul_smul, pow_two, map_mul, map_mul, mul_smul, hpn, smul_zero, smul_zero, smul_zero,
    sub_zero]

theorem IsYTorsion.smul {n : N} (h : IsYTorsion ψ n) (s : R_66) : IsYTorsion ψ (ψ s • n) := by
  induction s using induction_monomial with
  | h0 => exact ⟨1, one_ne_zero, by simp⟩
  | hadd a b ha hb => rw [map_add, add_smul]; exact ha.add ψ hb
  | hsmul q a ha =>
    rw [Algebra.smul_def, ← Ymap_C, map_mul, mul_smul]; exact ha.ymap_smul ψ _
  | hmono i j =>
    have hx : ∀ j : ℕ, IsYTorsion ψ (ψ (x ^ j) • n) := by
      intro j
      induction j with
      | zero => simpa using h
      | succ j ih => rw [pow_succ', map_mul, mul_smul]; exact ih.x_smul ψ
    rw [← Ymap_X_pow, map_mul, mul_smul]
    exact (hx j).ymap_smul ψ _

/-- **Torsion dichotomy** for a module in which every nonzero element generates. -/
theorem yTorsionFree_or_forall (hgen : ∀ u : N, u ≠ 0 → ∀ w : N, ∃ s : R_66, w = ψ s • u) :
    YTorsionFree ψ (N := N) ∨ ∀ n : N, IsYTorsion ψ n := by
  by_cases h : YTorsionFree ψ (N := N)
  · exact Or.inl h
  · refine Or.inr fun w => ?_
    simp only [YTorsionFree, not_forall] at h
    obtain ⟨p, hp, n, hpn, hn⟩ := h
    obtain ⟨s, rfl⟩ := hgen n hn w
    exact IsYTorsion.smul ψ ⟨p, hp, hpn⟩ s

/-- A nonzero element of a module in which it generates has a nonzero annihilator: `A₁` is not a
division ring (`x` has no left inverse). -/
theorem exists_ne_zero_smul_eq_zero (hgen : ∀ u : N, u ≠ 0 → ∀ w : N, ∃ s : R_66, w = ψ s • u)
    (u : N) : ∃ b : R_66, b ≠ 0 ∧ ψ b • u = 0 := by
  by_cases hx : ψ x • u = 0
  · exact ⟨x, x_ne_zero, hx⟩
  · obtain ⟨s, hs⟩ := hgen _ hx u
    refine ⟨s * x - 1, sub_ne_zero.2 (not_mul_x_eq_one s), ?_⟩
    rw [map_sub, map_one, sub_smul, one_smul, map_mul, mul_smul, ← hs, sub_self]

/-! ### No nonzero finite-dimensional modules -/

/-- The cyclic subspace of a monic-annihilated vector: `Tⁱ v` lies in the span of
`v, T v, …, T^(d-1) v`, `d = deg P`. -/
theorem pow_apply_mem_span {V : Type*} [AddCommGroup V] [Module ℚ V] (T : Module.End ℚ V)
    {P : ℚ[X]} (hP : P.Monic) {v : V} (hv : aeval T P v = 0) (i : ℕ) :
    (T ^ i) v ∈ Submodule.span ℚ (Set.range fun k : Fin P.natDegree => (T ^ (k : ℕ)) v) := by
  by_cases h1 : P = 1
  · subst h1
    simp only [map_one, one_apply_eq_self] at hv
    subst hv
    rw [map_zero]
    exact Submodule.zero_mem _
  have h2 : aeval T ((X : ℚ[X]) ^ i) = aeval T (X ^ i %ₘ P) + aeval T (X ^ i /ₘ P) * aeval T P := by
    rw [← map_mul, ← map_add, mul_comm (X ^ i /ₘ P) P, modByMonic_add_div]
  have e : (T ^ i) v = aeval T (X ^ i %ₘ P) v := by
    rw [← aeval_X_pow (R := ℚ), h2, LinearMap.add_apply, mul_apply_eq_comp, hv, map_zero,
      add_zero]
  rw [e, aeval_eq_sum_range' (natDegree_modByMonic_lt _ hP h1), LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, Finset.mem_range.1 hk⟩, rfl⟩)

/-- `ℚ` acting through `ψ`. -/
@[reducible] noncomputable def ratModule : Module ℚ N :=
  Module.compHom N (ψ.comp (algebraMap ℚ R_66))

section Rat

variable [Module ℚ N] {ψ} (hQ : ∀ (q : ℚ) (n : N), q • n = ψ (algebraMap ℚ R_66 q) • n)
include hQ

/-- The action as a `ℚ`-algebra map `R_66 → End_ℚ N`. -/
noncomputable def actHom : R_66 →ₐ[ℚ] Module.End ℚ N where
  toFun s :=
    { toFun := fun n => ψ s • n
      map_add' := smul_add _
      map_smul' := fun q n => by
        simp only [RingHom.id_apply]
        rw [hQ, hQ, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, Algebra.commutes] }
  map_one' := by ext n; simp
  map_mul' a b := by ext n; simp [mul_smul]
  map_zero' := by ext n; simp
  map_add' a b := by ext n; simp [add_smul]
  commutes' q := by ext n; simp [hQ]

theorem actHom_apply (s : R_66) (n : N) : actHom hQ s n = ψ s • n := rfl

/-- A module on which both `ℚ[y]` and some nonzero `q(x)` act with torsion, cyclic on `u ≠ 0`,
is finite-dimensional over `ℚ`, which is impossible: `trace [x, y] = trace 1 = dim N`. -/
theorem false_of_torsion (u : N) (hu : u ≠ 0) (hgen : ∀ w : N, ∃ s : R_66, w = ψ s • u)
    (hy : ∀ n : N, IsYTorsion ψ n) {q : ℚ[X]} (hq : q ≠ 0) (hqu : ψ (aeval x q) • u = 0) :
    False := by
  set T := actHom hQ
  have hTpoly : ∀ (s : R_66) (f : ℚ[X]) (n : N), aeval (T s) f n = ψ (aeval s f) • n := by
    intro s f n
    rw [aeval_algHom_apply]; rfl
  have hmon : ∀ {f : ℚ[X]} {s : R_66} {n : N}, f ≠ 0 → ψ (aeval s f) • n = 0 →
      aeval (T s) (f * C f.leadingCoeff⁻¹) n = 0 := by
    intro f s n hf hfn
    rw [hTpoly, mul_comm, map_mul, aeval_C, map_mul, mul_smul, hfn, smul_zero]
  choose P hP0 hP using fun j : ℕ => hy (ψ (x ^ j) • u)
  set Q := q * C q.leadingCoeff⁻¹
  set Pm : ℕ → ℚ[X] := fun j => P j * C (P j).leadingCoeff⁻¹
  set V : Submodule ℚ N := Submodule.span ℚ (Set.range fun ji : (Σ j : Fin Q.natDegree,
    Fin (Pm j).natDegree) => (T y ^ (ji.2 : ℕ)) ((T x ^ (ji.1 : ℕ)) u))
  have ha : ∀ j : ℕ, (T x ^ j) u ∈
      Submodule.span ℚ (Set.range fun k : Fin Q.natDegree => (T x ^ (k : ℕ)) u) :=
    pow_apply_mem_span _ (monic_mul_leadingCoeff_inv hq) (hmon hq hqu)
  have hb : ∀ (j : Fin Q.natDegree) (i : ℕ), (T y ^ i) ((T x ^ (j : ℕ)) u) ∈ V := by
    intro j i
    have hxj : (T x ^ (j : ℕ)) u = ψ (x ^ (j : ℕ)) • u := by
      rw [← map_pow]; rfl
    have hPu : aeval (T y) (Pm j) ((T x ^ (j : ℕ)) u) = 0 := by
      refine hmon (hP0 j) ?_
      rw [hxj]
      exact hP j
    refine Submodule.span_le.2 ?_ (pow_apply_mem_span _ (monic_mul_leadingCoeff_inv (hP0 j))
      hPu i)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨⟨j, k⟩, rfl⟩
  have hmono : ∀ i j : ℕ, (T y ^ i) ((T x ^ j) u) ∈ V := by
    intro i j
    have key : ∀ z ∈ Submodule.span ℚ (Set.range fun k : Fin Q.natDegree => (T x ^ (k : ℕ)) u),
        (T y ^ i) z ∈ V := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨k, rfl⟩ := hz; exact hb k i
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    exact key _ (ha j)
  have hall : ∀ s : R_66, T s u ∈ V := by
    intro s
    induction s using induction_monomial with
    | h0 => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    | hadd a b ha hb => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
    | hsmul c a ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha
    | hmono i j => rw [map_mul, map_pow, map_pow, mul_apply_eq_comp]; exact hmono i j
  have htop : V = ⊤ := eq_top_iff.2 fun w _ => by
    obtain ⟨s, rfl⟩ := hgen w
    exact hall s
  have : Module.Finite ℚ N := ⟨htop ▸ Submodule.fg_span (Set.finite_range _)⟩
  have : Nontrivial N := ⟨⟨u, 0, hu⟩⟩
  have hrel : T x * T y - T y * T x = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, rel, map_one]
  have htr : LinearMap.trace ℚ N 1 = 0 := by
    rw [← hrel, map_sub, LinearMap.trace_mul_comm, sub_self]
  rw [LinearMap.trace_one] at htr
  exact (Module.finrank_pos (R := ℚ) (M := N)).ne' (by exact_mod_cast htr)

end Rat

theorem hgen_fourier (hgen : ∀ u : N, u ≠ 0 → ∀ w : N, ∃ s : R_66, w = ψ s • u) :
    ∀ u : N, u ≠ 0 → ∀ w : N, ∃ s : R_66, w = (ψ.comp fourier.toRingHom) s • u := by
  intro u hu w
  obtain ⟨s, hs⟩ := hgen u hu w
  obtain ⟨s', rfl⟩ := fourier_surjective s
  exact ⟨s', hs⟩

/-- In a module over `A₁(ℚ)` in which every nonzero element generates (e.g. a simple
module), some nonzero `b` (of the form `y - c` or `x - c`) acts injectively but not surjectively. -/
theorem exists_injective_not_surjective
    (hgen : ∀ u : N, u ≠ 0 → ∀ w : N, ∃ s : R_66, w = ψ s • u) (u : N) (hu : u ≠ 0) :
    ∃ b : R_66, b ≠ 0 ∧ (∀ n : N, ψ b • n = 0 → n = 0) ∧ ∃ w : N, ∀ n : N, ψ b • n ≠ w := by
  rcases yTorsionFree_or_forall ψ hgen with htf | hy
  · obtain ⟨b₀, hb₀, hb₀u⟩ := exists_ne_zero_smul_eq_zero ψ hgen u
    obtain ⟨c, hinj, hns⟩ :=
      exists_injective_not_surjective_of_tf ψ htf u hu (hgen u hu) hb₀ hb₀u
    exact ⟨Ymap (X - C c), Ymap_ne_zero (X_sub_C_ne_zero c), hinj, hns⟩
  set ψ' := ψ.comp fourier.toRingHom
  rcases yTorsionFree_or_forall ψ' (hgen_fourier ψ hgen) with htf | hy'
  · obtain ⟨b₀, hb₀, hb₀u⟩ := exists_ne_zero_smul_eq_zero ψ' (hgen_fourier ψ hgen) u
    obtain ⟨c, hinj, hns⟩ :=
      exists_injective_not_surjective_of_tf ψ' htf u hu (hgen_fourier ψ hgen u hu) hb₀ hb₀u
    exact ⟨fourier (Ymap (X - C c)),
      (map_ne_zero_iff _ fourier_injective).2 (Ymap_ne_zero (X_sub_C_ne_zero c)), hinj, hns⟩
  · obtain ⟨q, hq, hqu⟩ := hy' u
    let := ratModule ψ (N := N)
    refine (false_of_torsion (fun _ _ => rfl) u hu (hgen u hu) hy hq ?_).elim
    rw [← fourier_Ymap]
    exact hqu

end R_126.WeylModule

end DartLean
