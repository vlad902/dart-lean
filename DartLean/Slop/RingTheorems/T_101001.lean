module

public import DartLean.Slop.FPF.SemiperfectSemiprimeFPF
public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.Annihilators.ReducedAnnihilator
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.FPF.FPFSameSideOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_101001` — reduced + FPF (R) ⟹ quasi-continuous (R)

No citation: this project's own proof. The Baer half is implicit in C. Faith
and S. Page, *FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS Lecture Note Series 88
(1984), remark before 3.31 (via Prop. 3.29). S. Kobayashi, *On non-singular FPF-rings II*, Osaka J.
Math. 22 (1985), Thm 2 (3 ⟹ 1) gives the conclusion once the maximal right quotient ring is known to
be strongly regular, which for a reduced ring needs Burgess (1984) Thm 1.3 + Faith–Page 3.29 —
material reproving, so not cited. Searched Faith–Page, Kobayashi I/II, Herbera–Menal (1989).

**Proof** (`ReducedFPF.P_109_left`, left-handed: reduced ∧ left FPF ⟹ left quasi-continuous).
Elementary: no maximal quotient ring, no Ore condition.  In a reduced ring `ab = 0 ⟹ ba = 0` and
`aRb = 0`, so the right annihilator `r(N)` of a left ideal `N` is a two-sided ideal.

0. *Support idempotents* (`exists_support`).  Faith–Page 3.4 (`SPFPF.exists_central_idem`, the FPF
   test on `R/T × R/r(T)`) applied to `T = r(N)` gives a central idempotent `u` with `n u = n` for
   `n ∈ N` and `z u = 0` whenever `N z = 0`.
1. *CS.*  Let `u` be the support of `N`; `N ≤ Ru`.  If `0 ≠ x ∈ Ru` with `Rx ∩ N = 0`, let `g` be
   the support of `Rx` (`x g = x`).  The module `R/N × R/Rg` is faithful: if `rR ⊆ N` and
   `rR ⊆ Rg` then `rx ∈ N ∩ Rx = 0`, so `Rx · r = 0`, `r g = 0`, and `r = r g = 0`.  FPF
   (`FPFRegular.exists_sum_eq_one_of_faithful`) gives `1 = ∑ (s₁ z₁ + s₂ z₂)` with `N z₁ = 0`
   (so `z₁ u = 0`) and `g z₂ = 0`; multiplying by the central `u g` gives `u g = 0`, so
   `x = x u g = 0`.  Hence `N` is essential in the summand `Ru`.
2. *C3.*  Idempotents of a reduced ring are central; `Re ∩ Rf = 0` forces `ef = 0`, so
   `Re + Rf = R(e + f)` with `e + f` idempotent, a summand.

`semiprime` cannot replace `reduced` (try_rule: 12 ring-table clashes, e.g. `M₂(ℤ)`-type rings).
-/

namespace ReducedFPF

open MulOpposite

variable {R : Type u} [Ring R]

/-- **Support idempotent.**  In a reduced left FPF ring every left ideal `N` has a central
idempotent `u` with `n u = n` on `N` and `z u = 0` on its right annihilator. -/
theorem exists_support [IsReduced R] (hFPF : P_79.{u}.left R) (N : Ideal R) :
    ∃ u : R, IsIdempotentElem u ∧ (∀ x, x * u = u * x) ∧ (∀ n ∈ N, n * u = n) ∧
      (∀ z, (∀ n ∈ N, n * z = 0) → z * u = 0) := by
  let T : TwoSidedIdeal R := TwoSidedIdeal.mk' {z | ∀ n ∈ N, n * z = 0}
    (fun n _ => mul_zero n)
    (fun hx hy n hn => by rw [mul_add, hx n hn, hy n hn, add_zero])
    (fun hx n hn => by rw [mul_neg, hx n hn, neg_zero])
    (fun {x y} hy n hn => by rw [← mul_assoc]; exact DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero (hy n hn) x)
    (fun {x y} hx n hn => by rw [← mul_assoc, hx n hn, zero_mul])
  have hT : ∀ z, z ∈ T ↔ ∀ n ∈ N, n * z = 0 := fun z => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z
  obtain ⟨u, hu, huc, hTu, hz⟩ := SPFPF.exists_central_idem (DartLean.FPFSameSideOre.P_11_of_isReduced ‹_›) hFPF T
  refine ⟨u, hu, huc, fun n hn => hz n fun t ht => ?_, fun z hzN => hTu z ((hT z).2 hzN)⟩
  exact ReducedAnn.mul_eq_zero_symm ((hT t).1 ht n hn)

/-- **Left CS.** -/
theorem isCSRing [IsReduced R] (hFPF : P_79.{u}.left R) : IsCSRing R := by
  intro N
  obtain ⟨u, hu, huc, hNu, hzu⟩ := exists_support hFPF N
  refine ⟨Ideal.span {u}, ⟨_, isCompl_span_singleton_idempotent hu⟩,
    fun n hn => Ideal.mem_span_singleton'.mpr ⟨n, hNu n hn⟩, ?_⟩
  intro K hKu hK0 hNK
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK0
  -- `R x ∩ N = 0`
  have hdisj : ∀ y, y ∈ N → y ∈ K → y = 0 := fun y hyN hyK => by
    have : y ∈ N ⊓ K := ⟨hyN, hyK⟩
    rw [hNK] at this; exact this
  obtain ⟨g, hg, hgc, hxg, hzg⟩ := exists_support hFPF (Ideal.span {x})
  have hxg' : x * g = x := hxg x (Ideal.mem_span_singleton_self x)
  obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hFPF N (Ideal.span {g}) (fun r hr1 hr2 => by
      have hrx : r * x = 0 := hdisj _ (hr1 x) (K.smul_mem r hxK)
      have hrg : r * g = 0 := hzg r fun m hm => by
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hm
        rw [mul_assoc, ReducedAnn.mul_eq_zero_symm hrx, mul_zero]
      have := (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp (by simpa using hr2 1)
      rw [← this, hrg])
  have hug : u * g = 0 := by
    rw [← one_mul (u * g), ← hsum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : z₁ i * u = 0 := hzu _ fun m hm => hz₁ i m hm
    have h2 : z₂ i * g = 0 := by
      rw [hgc]; exact hz₂ i g (Ideal.mem_span_singleton_self g)
    rw [add_mul, mul_assoc, ← mul_assoc (z₁ i), h1, zero_mul, mul_zero, zero_add,
      ← huc g, mul_assoc, ← mul_assoc (z₂ i), h2, zero_mul, mul_zero]
  have hxu : x * u = x := (TauCeti.mem_span_singleton_iff_mul_eq_self hu).mp (hKu hxK)
  exact hx0 (by rw [← hxg', ← hxu, mul_assoc, hug, mul_zero])

/-- **T_101001, left-handed core**: a reduced left FPF ring is left quasi-continuous. -/
theorem P_109_left (h10 : P_10 R) (hFPF : P_79.{u}.left R) : P_109.left R := by
  have : IsReduced R := h10
  refine ⟨isCSRing hFPF, fun e f he hf hef => ?_⟩
  have hef0 : e * f = 0 := by
    have hmem : e * f ∈ Ideal.span ({e} : Set R) ⊓ Ideal.span {f} := by
      refine ⟨?_, Ideal.mul_mem_left _ e (Ideal.mem_span_singleton_self f)⟩
      rw [DartLean.IsIdempotentElem.mul_comm_of_isReduced he f]
      exact Ideal.mul_mem_left _ f (Ideal.mem_span_singleton_self e)
    rw [hef] at hmem; exact hmem
  have hfe0 : f * e = 0 := ReducedAnn.mul_eq_zero_symm hef0
  have hh : IsIdempotentElem (e + f) := by
    change (e + f) * (e + f) = e + f
    rw [add_mul, mul_add, mul_add, he.eq, hf.eq, hef0, hfe0]; abel
  refine ⟨Ideal.span {1 - (e + f)}, ?_⟩
  convert isCompl_span_singleton_idempotent hh using 1
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨e, by rw [mul_add, he.eq, hef0, add_zero]⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨f, by rw [mul_add, hf.eq, hfe0, zero_add]⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self e))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))

end ReducedFPF

variable {R : Type u} [Ring R]

/-- **T_101001, mirror** (side codes `0 ∧ 2 ⟹ 2`): *reduced ∧ left FPF ⟹ left quasi-continuous*. -/
theorem T_101001_left : P_10 R ∧ P_79.{u}.left R → P_109.left R :=
  fun ⟨h10, h79⟩ => ReducedFPF.P_109_left h10 h79

/-- **T_101001** (`0:10 ∧ 3:79 ⟹ 3:109`): *reduced ∧ right FPF ⟹ right quasi-continuous*. -/
@[dart_ring_theorem]
theorem T_101001 : P_10 R ∧ P_79.{u}.right R → P_109.right R :=
  fun ⟨h10, h79⟩ => ReducedFPF.P_109_left (R := Rᵐᵒᵖ) (P_10.symmetric h10) h79

end DartLean
