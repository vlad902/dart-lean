module

public import DartLean.Slop.Distributive.DistributivePrimeSquareZero
public import DartLean.Slop.Distributive.Saturation
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingTheorems.T_146
public import DartLean.Slop.RingTheorems.T_166

@[expose] public section

/-! # Prime left distributive rings have the left unique generator property

Write `l(b)` for the left annihilator of `b`, and `K(M)` for the set of elements killed on the left
by some element outside the maximal left ideal `M`; it is a two-sided ideal contained in `M`.

1. If some element outside `M` is a left zero divisor, then every right zero divisor lies in `K(M)`
   (`exists_notMem_mul_eq_zero`).  Say `a b = 0` with `a ≠ 0` and `b ∉ K(M)`.  The left
   annihilators of elements form a chain, so `a K(M) = 0`, contradicting primeness.
2. If `b ≠ 0` and `l(b)` is not contained in `M`, then `l(b) + K(M) = R`
   (`exists_leftAnn_one_sub`).  Otherwise take a maximal left ideal `N` containing the sum, and
   apply Stephenson's criterion to `σ ∈ l(b) ∖ M` and `p ∈ K(M)` with `p b ≠ 0`.
3. Let `R a = R b` with `a = s b`, `b = t a` and `b ≠ 0`.  If `l(b)` lies in every maximal left
   ideal then `s` lies in none, so it is a unit.  Otherwise choose `l ∈ l(b)` with `1 - l ∈ K(M)`
   by step 2.  Then `u = s + (1 - s) l` satisfies `u b = a` and lies in no maximal left ideal.

No published source is known; this is this project's own proof.
-/

namespace DartLean
namespace PrimeDistributiveUGP

open DistributiveArmendariz DistributivePrimeSquareZero

variable {R : Type*} [Ring R]

/-- Key lemma: if some element outside `M` is a left zero divisor, then every
right zero divisor is killed by an element outside `M`. -/
theorem exists_notMem_mul_eq_zero (hd : P_104.left R) (hp : P_9 R) {M : Ideal R}
    (hM : M.IsMaximal) {σ x a b : R} (hσ : σ ∉ M) (hσx : σ * x = 0) (hx : x ≠ 0)
    (ha : a ≠ 0) (hab : a * b = 0) : ∃ τ ∉ M, τ * b = 0 := by
  by_contra! h
  refine (hp a x fun r => ?_).elim ha hx
  obtain ⟨u, v, hu, huv⟩ := (satData hd hM).ore r σ hσ
  have hur : u * (r * x) = 0 := by rw [← mul_assoc, huv, mul_assoc, hσx, mul_zero]
  rw [mul_assoc]
  rcases leftAnn_chain hd hp (x := b) (y := r * x) with h' | h'
  · exact h' a hab
  · exact absurd (h' u hur) (h u hu)

/-- In a left distributive ring, an element outside every maximal left ideal is a unit. -/
theorem isUnit_of_forall_notMem (hd : P_104.left R) {u : R}
    (h : ∀ M : Ideal R, M.IsMaximal → u ∉ M) : IsUnit u := by
  have : IsDedekindFiniteMonoid R := T_146 (T_166 (Or.inl hd))
  have ht : Ideal.span {u} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    exact h M hM (hle (Ideal.mem_span_singleton_self u))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (ht ▸ Submodule.mem_top : (1 : R) ∈ _)
  exact ⟨⟨u, y, mul_eq_one_comm.mp hy, hy⟩, rfl⟩

/-- If `ℓ(b) ⊄ M`, some `l ∈ ℓ(b)` has `1 - l` killed by an element outside `M`. -/
theorem exists_leftAnn_one_sub (hd : P_104.left R) (hp : P_9 R) {M : Ideal R}
    (hM : M.IsMaximal) {σ b : R} (hσ : σ ∉ M) (hσb : σ * b = 0) (hb : b ≠ 0) :
    ∃ l : R, l * b = 0 ∧ ∃ τ ∉ M, τ * (1 - l) = 0 := by
  have hS := satData hd hM
  have ne0 : ∀ {t : R}, t ∉ M → t ≠ 0 := fun ht h0 => ht (h0 ▸ M.zero_mem)
  let K := DistributiveSemiNoetherian.saturate hS ⊥
  have hbK : b ∈ K := ⟨σ, hσ, by simpa using hσb⟩
  by_cases htop : LinearMap.ker (LinearMap.mulRight R b) ⊔ K = ⊤
  · obtain ⟨l, hl, k, ⟨τ, hτ, hk⟩, hlk⟩ :=
      Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ _)
    exact ⟨l, by simpa using hl, τ, hτ, by simpa [← hlk] using hk⟩
  obtain ⟨N, hN, hle⟩ := Ideal.exists_le_maximal _ htop
  obtain ⟨p, hpK, hpb⟩ : ∃ p ∈ K, p * b ≠ 0 := by
    by_contra! h
    exact (hp b b fun r => h _ (K.mul_mem_right r hbK)).elim hb hb
  obtain ⟨w, c, d, h1, h2⟩ := DistributiveHelpers.exists_stephenson hd σ p
  have hwN : w ∈ N := by
    obtain ⟨τ, hτ, hτw⟩ := K.mul_mem_left c hpK
    have hτw : τ * w * σ = 0 := by rw [mul_assoc, h1]; simpa using hτw
    have h0 : τ * w = 0 := by
      by_contra hne
      obtain ⟨ρ, hρ, hρσ⟩ := exists_notMem_mul_eq_zero hd hp hM hσ hσb hb hne hτw
      exact hS.mul hρ hσ (hρσ ▸ M.zero_mem)
    exact hle (Ideal.mem_sup_right ⟨τ, hτ, by simpa using h0⟩)
  have h1w : 1 - w ∉ N := fun h => (satData hd hN).one (by simpa using N.add_mem h hwN)
  obtain ⟨τ, hτ, hτb⟩ := exists_notMem_mul_eq_zero hd hp hN h1w
    (show (1 - w) * (p * b) = 0 by rw [← mul_assoc, h2, mul_assoc, hσb, mul_zero]) hpb
    (ne0 hσ) hσb
  exact (hτ (hle (Ideal.mem_sup_left (by simpa using hτb)))).elim

end PrimeDistributiveUGP

open DistributiveArmendariz PrimeDistributiveUGP

variable {R : Type*} [Ring R]

/-- A prime left distributive ring has the left unique generator property. -/
@[dart_ring_theorem]
theorem T_102575 : P_9 R ∧ P_104.left R → P_157.left R := by
  rintro ⟨hp, hd⟩ a b hab
  obtain ⟨s, hs⟩ : ∃ r, a = r * b := (Set.ext_iff.mp hab a).mp ⟨1, (one_mul a).symm⟩
  obtain ⟨t, ht⟩ : ∃ r, b = r * a := (Set.ext_iff.mp hab b).mpr ⟨1, (one_mul b).symm⟩
  by_cases hb : b = 0
  · exact ⟨1, isUnit_one, by rw [hs, hb, mul_zero, mul_zero]⟩
  have hts : (1 - t * s) * b = 0 := by rw [sub_mul, one_mul, mul_assoc, ← hs, ← ht, sub_self]
  have hsN : ∀ N : Ideal R, N.IsMaximal → (∀ l, l * b = 0 → l ∈ N) → s ∉ N := fun N hN h hsN =>
    (satData hd hN).one (by simpa using N.add_mem (h _ hts) (N.mul_mem_left t hsN))
  by_cases hall : ∀ N : Ideal R, N.IsMaximal → ∀ l, l * b = 0 → l ∈ N
  · exact ⟨s, isUnit_of_forall_notMem hd fun N hN => hsN N hN (hall N hN), hs⟩
  push Not at hall
  obtain ⟨M, hM, σ, hσb, hσ⟩ := hall
  obtain ⟨l, hl, τ, hτ, hτl⟩ := exists_leftAnn_one_sub hd hp hM hσ hσb hb
  refine ⟨s + (1 - s) * l, isUnit_of_forall_notMem hd fun N hN hu => ?_, by
    rw [add_mul, mul_assoc, hl, mul_zero, add_zero, hs]⟩
  by_cases hLN : ∀ l, l * b = 0 → l ∈ N
  · exact hsN N hN hLN (by simpa using N.sub_mem hu (N.mul_mem_left (1 - s) (hLN l hl)))
  push Not at hLN
  obtain ⟨σ', hσ'b, hσ'⟩ := hLN
  obtain ⟨ρ, hρ, hρl⟩ := exists_notMem_mul_eq_zero hd hp hN hσ' hσ'b hb
    (show τ ≠ 0 from fun h0 => hτ (h0 ▸ M.zero_mem)) hτl
  have h1l : 1 - l ∈ N := by
    by_contra h
    exact (satData hd hN).mul hρ h (hρl ▸ N.zero_mem)
  exact (satData hd hN).one (by
    have := N.add_mem hu (N.mul_mem_left (1 - s) h1l)
    rwa [show s + (1 - s) * l + (1 - s) * (1 - l) = 1 by noncomm_ring] at this)

/-- The right-handed form. -/
theorem T_102575_right : P_9 R ∧ P_104.right R → P_157.right R :=
  fun ⟨hp, hd⟩ => T_102575 (R := Rᵐᵒᵖ) ⟨P_9.symmetric hp, hd⟩

end DartLean
