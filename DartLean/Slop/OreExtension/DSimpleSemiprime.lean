module

public import DartLean.Slop.OreExtension.DifferentialPolynomial
public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.ChainConditions.UniformDimension
public import DartLean.Slop.RingProperties.P_89.Meta
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! # `d`-simple `ℚ`-algebras are semiprime; nonsingularity from a nonsingular overring

* `RingDerivation.iterate_mul` — the general Leibniz rule
  `dⁿ(a b) = ∑_{i+j=n} C(n,i) dⁱa · dʲb` for a derivation of a noncommutative ring.
* `RingDerivation.semiprime_of_dSimple` — **a `d`-simple `ℚ`-algebra is semiprime**
  (`a k a = 0 ⟹ a = 0`).  This is Posner's theorem (Proc. AMS 11 (1960), "Differentiably simple
  rings": a differentiably simple ring of characteristic `0` is prime) in the form needed here.
  Proof: for a maximal left ideal `M`, the set `Q = {a | ∀ n t, dⁿ(a) t ∈ M}` is a `d`-stable
  two-sided ideal not containing `1`, so `Q = 0`.  If `a k a = 0` and `a ≠ 0`, let `m` be least
  with `dᵐ(a) t ∉ M` for some `t`, and `b = dᵐ a`.  Expanding `0 = d²ᵐ(a r a)` and discarding the
  terms that lie in `M` (all but one, by minimality of `m`) gives `C(2m,m) · b r b t ∈ M`, so
  `b k b k ⊆ M` (`C(2m,m)` is invertible in a `ℚ`-algebra).  Writing `1 = m₀ + s b t₀` (maximality
  of `M`, `b t₀ ∉ M`) then gives `b t₀ = b t₀ m₀ + (b t₀ s b) t₀ ∈ M`, a contradiction.
* `isLeftNonsingular_of_injective_of_P_89` — a **semiprime** ring that embeds in a ring with ACC
  on left annihilators is left nonsingular.
* `isLeftNonsingular_of_injective` — a **semiprime** ring that embeds in a left nonsingular ring
  of finite left uniform dimension is left nonsingular: the overring has ACC on left annihilators
  (closed left ideals), this passes to subrings (`MP_3_P_89`), and Mewborn–Winton + semiprime
  kills the singular ideal (`Goldie.isLeftNonsingular_of_semiprime`).
-/

namespace DartLean

open Finset

universe u

namespace RingDerivation

variable {k : Type u} [Ring k] (d : RingDerivation k)

/-- `d` as an element of `AddMonoid.End k`, so that its powers are additive maps. -/
def toEnd : AddMonoid.End k := d.toAddMonoidHom

theorem coe_toEnd_pow (n : ℕ) : ⇑(d.toEnd ^ n) = (⇑d)^[n] := by
  rw [AddMonoid.End.coe_pow]
  rfl

theorem iterate_map_zero' (n : ℕ) : (⇑d)^[n] 0 = 0 := by
  rw [← coe_toEnd_pow]; exact (d.toEnd ^ n).map_zero

theorem iterate_map_add' (n : ℕ) (a b : k) : (⇑d)^[n] (a + b) = (⇑d)^[n] a + (⇑d)^[n] b := by
  rw [← coe_toEnd_pow]; exact (d.toEnd ^ n).map_add a b

theorem iterate_map_neg' (n : ℕ) (a : k) : (⇑d)^[n] (-a) = -(⇑d)^[n] a := by
  rw [← coe_toEnd_pow]; exact (d.toEnd ^ n).map_neg a

/-- **General Leibniz rule** for a derivation of a (noncommutative) ring. -/
theorem iterate_mul (n : ℕ) (a b : k) :
    (⇑d)^[n] (a * b) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((⇑d)^[ij.1] a * (⇑d)^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := k) (fun i j => (⇑d)^[i] a * (⇑d)^[j] b) n,
      Function.iterate_succ_apply', ih]
    have hsum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → k), d (∑ x ∈ s, f x) = ∑ x ∈ s, d (f x) :=
      fun s f => map_sum d.toAddMonoidHom f s
    have hns : ∀ (m : ℕ) (x : k), d (m • x) = m • d x :=
      fun m x => map_nsmul d.toAddMonoidHom m x
    rw [hsum]
    simp only [hns, d.leibniz, smul_add, sum_add_distrib, Function.iterate_succ_apply']
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

/-- **A `d`-simple `ℚ`-algebra is semiprime** (Posner 1960). -/
theorem semiprime_of_dSimple [Algebra ℚ k] [Nontrivial k]
    (hds : ∀ I : TwoSidedIdeal k, (∀ a ∈ I, d a ∈ I) → I = ⊥ ∨ I = ⊤)
    (a : k) (ha : ∀ r : k, a * r * a = 0) : a = 0 := by
  classical
  obtain ⟨M, hM⟩ := Ideal.exists_maximal k
  have hM1 : (1 : k) ∉ M := fun h => hM.ne_top ((Ideal.eq_top_iff_one M).mpr h)
  have hnsmul : ∀ (m : ℕ) {x : k}, x ∈ M → m • x ∈ M := fun m x hx => M.nsmul_mem hx m
  -- The `d`-stable two-sided ideal `Q`.
  let Q : TwoSidedIdeal k := TwoSidedIdeal.mk'
    {a | ∀ n : ℕ, ∀ t : k, (⇑d)^[n] a * t ∈ M}
    (fun n t => by rw [d.iterate_map_zero', zero_mul]; exact M.zero_mem)
    (fun {x y} hx hy n t => by
      rw [d.iterate_map_add', add_mul]; exact M.add_mem (hx n t) (hy n t))
    (fun {x} hx n t => by
      rw [d.iterate_map_neg', neg_mul]; exact M.neg_mem (hx n t))
    (fun {r x} hx n t => by
      rw [d.iterate_mul, sum_mul]
      refine M.sum_mem fun ij _ => ?_
      rw [smul_mul_assoc, mul_assoc]
      exact hnsmul _ (M.mul_mem_left _ (hx _ _)))
    (fun {x r} hx n t => by
      rw [d.iterate_mul, sum_mul]
      refine M.sum_mem fun ij _ => ?_
      rw [smul_mul_assoc, mul_assoc]
      exact hnsmul _ (hx _ _))
  have hQmem : ∀ x, x ∈ Q ↔ ∀ n : ℕ, ∀ t : k, (⇑d)^[n] x * t ∈ M := fun x =>
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  have hQ : Q = ⊥ := by
    rcases hds Q (fun x hx => (hQmem _).mpr fun n t => by
      rw [← Function.iterate_succ_apply]; exact (hQmem x).mp hx _ t) with h | h
    · exact h
    · exfalso
      have h1 : (1 : k) ∈ Q := by rw [h]; trivial
      have := (hQmem 1).mp h1 0 1
      simp only [Function.iterate_zero, id_eq, mul_one] at this
      exact hM1 this
  by_contra ha0
  have hnot : ∃ m : ℕ, ∃ t : k, (⇑d)^[m] a * t ∉ M := by
    by_contra hall
    push Not at hall
    have : a ∈ Q := (hQmem a).mpr hall
    rw [hQ, TwoSidedIdeal.mem_bot] at this
    exact ha0 this
  let m := Nat.find hnot
  have hmin : ∀ i < m, ∀ t : k, (⇑d)^[i] a * t ∈ M := fun i hi t => by
    have := Nat.find_min hnot hi
    push Not at this
    exact this t
  obtain ⟨t₀, ht₀⟩ := Nat.find_spec hnot
  set b := (⇑d)^[m] a with hb
  -- Any `dʲ(r a) t` with `j < m` lies in `M`.
  have hlow : ∀ r : k, ∀ j < m, ∀ t : k, (⇑d)^[j] (r * a) * t ∈ M := by
    intro r j hj t
    rw [d.iterate_mul, sum_mul]
    refine M.sum_mem fun ij hij => ?_
    rw [smul_mul_assoc, mul_assoc]
    refine hnsmul _ (M.mul_mem_left _ (hmin _ ?_ _))
    have := (mem_antidiagonal.1 hij)
    omega
  -- `dᵐ(r a) t ≡ r b t`.
  have hmid : ∀ r t : k, (⇑d)^[m] (r * a) * t - r * b * t ∈ M := by
    intro r t
    rw [d.iterate_mul, sum_mul, ← add_sum_erase _ _ (show ((0 : ℕ), m) ∈ antidiagonal m by simp)]
    rw [show m.choose (0, m).1 • ((⇑d)^[(0, m).1] r * (⇑d)^[(0, m).2] a) * t = r * b * t by
      simp [hb], add_sub_cancel_left]
    refine M.sum_mem fun ij hij => ?_
    rw [smul_mul_assoc, mul_assoc]
    refine hnsmul _ (M.mul_mem_left _ (hmin _ ?_ _))
    obtain ⟨hne, hij⟩ := mem_erase.1 hij
    have hsum := mem_antidiagonal.1 hij
    have : ij.2 ≠ m := fun h => hne (Prod.ext (by simp; omega) (by simpa using h))
    omega
  -- Key: `b r b t ∈ M`.
  have hkey : ∀ r t : k, b * r * b * t ∈ M := by
    intro r t
    have h0 : (⇑d)^[2 * m] (a * (r * a)) * t = 0 := by
      rw [← mul_assoc, ha r, d.iterate_map_zero', zero_mul]
    rw [d.iterate_mul, sum_mul,
      ← add_sum_erase _ _ (show (m, m) ∈ antidiagonal (2 * m) by simp; omega)] at h0
    have hrest : ∑ x ∈ (antidiagonal (2 * m)).erase (m, m),
        ((2 * m).choose x.1 • ((⇑d)^[x.1] a * (⇑d)^[x.2] (r * a))) * t ∈ M := by
      refine M.sum_mem fun ij hij => ?_
      obtain ⟨hne, hij⟩ := mem_erase.1 hij
      have hsum := mem_antidiagonal.1 hij
      rw [smul_mul_assoc, mul_assoc]
      refine hnsmul _ ?_
      rcases lt_or_ge ij.1 m with h1 | h1
      · exact hmin _ h1 _
      · have h2 : ij.2 < m := by
          by_contra h2
          exact hne (Prod.ext (by simp; omega) (by simp; omega))
        exact M.mul_mem_left _ (hlow r _ h2 t)
    have hterm : ((2 * m).choose m • (b * (⇑d)^[m] (r * a))) * t ∈ M := by
      have := eq_neg_of_add_eq_zero_left h0
      rw [this]; exact M.neg_mem hrest
    rw [smul_mul_assoc, mul_assoc] at hterm
    have hterm2 : (2 * m).choose m • (b * ((⇑d)^[m] (r * a) * t - r * b * t)) ∈ M :=
      hnsmul _ (M.mul_mem_left _ (hmid r t))
    have hdiff := M.sub_mem hterm hterm2
    rw [← smul_sub, mul_sub, sub_sub_cancel] at hdiff
    have hC : ((2 * m).choose m : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have := M.mul_mem_left (algebraMap ℚ k ((2 * m).choose m : ℚ)⁻¹) hdiff
    rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap ℚ k), ← map_mul,
      inv_mul_cancel₀ hC, (algebraMap ℚ k).map_one, one_mul] at this
    simpa [mul_assoc] using this
  -- Maximality of `M` gives the contradiction.
  have hsup : M ⊔ Submodule.span k {b * t₀} = ⊤ := by
    refine hM.out.2 _ (lt_of_le_of_ne le_sup_left fun h => ht₀ ?_)
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h1 : (1 : k) ∈ M ⊔ Submodule.span k {b * t₀} := hsup ▸ Submodule.mem_top
  obtain ⟨m₀, hm₀, y, hy, hsum⟩ := Submodule.mem_sup.1 h1
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
  apply ht₀
  have : b * t₀ = b * t₀ * m₀ + b * (t₀ * s) * b * t₀ := by
    have e : b * t₀ = b * t₀ * (m₀ + s • (b * t₀)) := by rw [hsum, mul_one]
    conv_lhs => rw [e]
    rw [smul_eq_mul]; noncomm_ring
  rw [this]
  exact M.add_mem (M.mul_mem_left _ hm₀) (hkey _ _)

end RingDerivation

/-- A semiprime ring embedding in a ring with ACC on left annihilators is left nonsingular (ACC on
left annihilators passes to subrings, and Mewborn–Winton + semiprime kills the singular ideal). -/
theorem isLeftNonsingular_of_injective_of_P_89 {k S : Type u} [Ring k] [Ring S] (φ : k →+* S)
    (hφ : Function.Injective φ) (hS89 : P_89.left S)
    (hsemi : ∀ a : k, (∀ r : k, a * r * a = 0) → a = 0) : IsLeftNonsingular k := by
  have hr : P_89.left φ.range := MP_3_P_89 φ.range hS89
  let e : k ≃+* φ.range :=
    RingEquiv.ofBijective φ.rangeRestrict ⟨fun x y h => hφ (congrArg Subtype.val h),
      φ.rangeRestrict_surjective⟩
  have hk : P_89.left k := P_89.well_defined e.symm hr
  exact Goldie.isLeftNonsingular_of_semiprime hsemi (wellFoundedGT_leftAnnihilatorPoset hk)

/-- A semiprime ring embedding in a left nonsingular ring of finite left uniform dimension is left
nonsingular (the overring is then left Goldie, ACC on left annihilators passes to subrings, and
Mewborn–Winton + semiprime kills the singular ideal). -/
theorem isLeftNonsingular_of_injective {k S : Type u} [Ring k] [Ring S] (φ : k →+* S)
    (hφ : Function.Injective φ) (hS : IsLeftNonsingular S) (hfin : HasFiniteUniformDimension S S)
    (hsemi : ∀ a : k, (∀ r : k, a * r * a = 0) → a = 0) : IsLeftNonsingular k :=
  isLeftNonsingular_of_injective_of_P_89 φ hφ
    (P_89_left_of_wellFoundedGT (wellFoundedGT_leftAnnihilator_of_isLeftNonsingular hfin hS))
    hsemi

end DartLean
