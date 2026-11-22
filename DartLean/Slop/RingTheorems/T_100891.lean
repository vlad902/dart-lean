module

public import DartLean.RingProperties.P_36.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Injectivity.FaithPage

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100891` — left Artinian ∧ Abelian ∧ left Bezout ⟹ symmetric

**Proof.**  `R` is left Artinian, hence left Noetherian and semiprimary, so `1 = ∑ eᵢ` for
orthogonal *local* idempotents `eᵢ` (`FaithPage.exists_completeOrthogonalIdempotents_isLocalIdempotent`),
which are central since `R` is Abelian.  Since `abc = 0` gives `(eᵢa)(eᵢb)(eᵢc) = eᵢabc = 0` and
`acb = ∑ (eᵢa)(eᵢc)(eᵢb)`, it suffices to treat one block `Re` with `e` central and local.

1. `I := J ∩ Re` is a finitely generated left ideal, so `I = Rx` (left Bezout).  `I` is two-sided,
   so `xR ⊆ Rx`, and by induction `xⁿR ⊆ Rxⁿ`.  `x ∈ J` is nilpotent.
2. Put `gₖ := e xᵏ` (so `g₀ = e`, `gₖ = xᵏ` for `k ≥ 1`); `gₙ gₘ = gₙ₊ₘ` and `gₙ R ⊆ R gₙ`.
3. *Every `a ∈ Re` has `Ra = R gₖ` for some `k`.*  For `a = 0` take `gₖ = 0`.  Otherwise take the
   largest `k` with `a ∈ R gₖ`, say `a = u gₖ` with `u ∈ eRe`.  If `u ∈ J` then `u ∈ I = Rx` and
   `a ∈ R gₖ₊₁`; so `u` is a unit of the local corner `eRe` and `gₖ = u⁻¹ a`.
4. *If `Ry = R gₙ` and `Rb = R gₗ` then `R yb = R gₙ₊ₗ`*, using `gₙ R ⊆ R gₙ` on both sides.
5. So for `a, b, c ∈ Re` with `Ra = R gₖ`, `Rb = R gₗ`, `Rc = R gₘ`, both `R abc` and `R acb`
   equal `R gₖ₊ₗ₊ₘ`; in particular `abc = 0 ⟺ acb = 0`.  ∎

Elementary (found by a brute-force sweep of small finite rings in this project); a search of the
held literature on symmetric and reversible rings found no statement of it, so it carries no
citation.
-/

namespace ArtinianAbelianBezout

variable {R : Type u} [Ring R]

/-- **One block.**  In a left Noetherian, left Bezout ring with nil Jacobson radical, a central
local idempotent `e` cuts out a symmetric block: for `a, b, c ∈ Re`, `abc = 0 → acb = 0`. -/
theorem block_symm [IsNoetherianRing R] [IsBezout R]
    (hnil : ∀ z ∈ Ring.jacobson R, IsNilpotent z) {e : R} (hloc : IsLocalIdempotent e)
    (hcen : ∀ r : R, e * r = r * e) {a b c : R} (ha : a * e = a) (hb : b * e = b)
    (hc : c * e = c) (habc : a * b * c = 0) : a * c * b = 0 := by
  classical
  have hee : e * e = e := hloc.isIdempotentElem.eq
  set J := Ring.jacobson R
  set I : Ideal R := J ⊓ Ideal.span {e} with hI_def
  have hfg : I.FG := IsNoetherian.noetherian I
  obtain ⟨x, hx⟩ := (IsBezout.isPrincipal_of_FG I hfg).principal
  have hxI : x ∈ I := by rw [hx]; exact Submodule.mem_span_singleton_self x
  have hxJ : x ∈ J := hxI.1
  have hxe : x * e = x := by
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hxI.2
    rw [← hp, mul_assoc, hee]
  have hex : e * x = x := by rw [hcen, hxe]
  -- membership in `I = R x`
  have hmemI : ∀ z ∈ J, z * e = z → ∃ s, s * x = z := by
    intro z hzJ hze
    have hzI : z ∈ I := ⟨hzJ, Ideal.mem_span_singleton'.mpr ⟨z, hze⟩⟩
    rw [hx] at hzI
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hzI
    exact ⟨s, hs⟩
  -- `x R ⊆ R x`
  have hxR : ∀ r : R, ∃ t, t * x = x * r := by
    intro r
    refine hmemI (x * r) (Ideal.mul_mem_right r J hxJ) ?_
    rw [mul_assoc, ← hcen, ← mul_assoc, hxe]
  have hxnR : ∀ n : ℕ, ∀ r : R, ∃ t, t * x ^ n = x ^ n * r := by
    intro n
    induction n with
    | zero => intro r; exact ⟨r, by simp⟩
    | succ n ih =>
      intro r
      obtain ⟨t, ht⟩ := hxR r
      obtain ⟨t', ht'⟩ := ih t
      refine ⟨t', ?_⟩
      rw [pow_succ, ← mul_assoc, ht', mul_assoc, ht, mul_assoc]
  obtain ⟨N, hN⟩ := hnil x hxJ
  -- the generators `g k = e * x ^ k`
  set g : ℕ → R := fun k => e * x ^ k with hg_def
  have hgR : ∀ n : ℕ, ∀ r : R, ∃ t, t * g n = g n * r := by
    intro n r
    obtain ⟨t, ht⟩ := hxnR n r
    refine ⟨t, ?_⟩
    simp only [hg_def]
    rw [← mul_assoc, ← hcen, mul_assoc, ht, mul_assoc]
  have hgmul : ∀ n m : ℕ, g n * g m = g (n + m) := by
    intro n m
    simp only [hg_def]
    rw [mul_assoc, ← mul_assoc (x ^ n), ← hcen (x ^ n), mul_assoc, ← mul_assoc e e, hee,
      ← pow_add]
  have hge : ∀ n, e * g n = g n := by
    intro n; simp only [hg_def]; rw [← mul_assoc, hee]
  have hgN : g N = 0 := by simp [hg_def, hN]
  have hgsucc : ∀ k, x * g k = g (k + 1) := by
    intro k; simp only [hg_def]
    rw [← mul_assoc, ← hcen, mul_assoc, ← pow_succ']
  -- `Assoc y k`: `R y = R (g k)`
  let Assoc : R → ℕ → Prop := fun y k => (∃ p, y = p * g k) ∧ (∃ q, g k = q * y)
  -- step 3
  have hV : ∀ y : R, y * e = y → ∃ k, Assoc y k := by
    intro y hy
    by_cases hy0 : y = 0
    · exact ⟨N, ⟨0, by rw [hy0, zero_mul]⟩, ⟨0, by rw [hgN, zero_mul]⟩⟩
    have hex' : ∃ m, ¬ ∃ p, y = p * g m := ⟨N, fun ⟨p, hp⟩ => hy0 (by rw [hp, hgN, mul_zero])⟩
    have hm0 : Nat.find hex' ≠ 0 := by
      intro h
      have := Nat.find_spec hex'
      rw [h] at this
      exact this ⟨y, by simp [hg_def, hy]⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hPk : ∃ p, y = p * g k := by
      have := Nat.find_min hex' (show k < Nat.find hex' by omega)
      push Not at this
      exact this
    have hPk1 : ¬ ∃ p, y = p * g (k + 1) := by
      have := Nat.find_spec hex'
      rwa [hk] at this
    obtain ⟨p, hp⟩ := hPk
    set w := e * p with hw_def
    have hyw : y = w * g k := by
      rw [hw_def, mul_assoc, ← hp, hcen, hy]
    have hwe : w * e = w := by rw [hw_def, mul_assoc, ← hcen, ← mul_assoc, hee]
    have hew : e * w = w := by rw [hw_def, ← mul_assoc, hee]
    refine ⟨k, ⟨w, hyw⟩, ?_⟩
    rcases hloc.mem_jacobson_or_isUnit w hew hwe with hwJ | ⟨v, -, -, -, hvw⟩
    · exfalso
      obtain ⟨s, hs⟩ := hmemI w hwJ hwe
      exact hPk1 ⟨s, by rw [hyw, ← hs, mul_assoc, hgsucc]⟩
    · exact ⟨v, by rw [hyw, ← mul_assoc, hvw, hge]⟩
  -- step 4
  have hW : ∀ y z : R, ∀ n l, Assoc y n → Assoc z l → Assoc (y * z) (n + l) := by
    rintro y z n l ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ⟨⟨β, hβ⟩, ⟨β', hβ'⟩⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨t, ht⟩ := hgR n β
      exact ⟨p * t, by rw [hp, hβ, mul_assoc, ← mul_assoc (g n), ← ht, mul_assoc t, hgmul,
        mul_assoc]⟩
    · obtain ⟨t', ht'⟩ := hgR n β'
      refine ⟨t' * q, ?_⟩
      calc g (n + l) = g n * g l := (hgmul n l).symm
        _ = g n * β' * z := by rw [hβ']; simp only [hg_def, mul_assoc]
        _ = t' * g n * z := by rw [ht']
        _ = t' * q * (y * z) := by rw [hq]; noncomm_ring
  obtain ⟨k, hka⟩ := hV a ha
  obtain ⟨l, hlb⟩ := hV b hb
  obtain ⟨m, hmc⟩ := hV c hc
  have h1 := hW _ _ _ _ (hW _ _ _ _ hka hlb) hmc
  have h2 := hW _ _ _ _ (hW _ _ _ _ hka hmc) hlb
  obtain ⟨⟨_, -⟩, ⟨q₁, hq₁⟩⟩ := h1
  obtain ⟨⟨p₂, hp₂⟩, ⟨_, -⟩⟩ := h2
  have hz : g (k + l + m) = 0 := by rw [hq₁, habc, mul_zero]
  rw [hp₂, show k + m + l = k + l + m by omega, hz, mul_zero]

/-- **Left Artinian ∧ Abelian ∧ left Bezout ⟹ symmetric.** -/
theorem symm [IsArtinianRing R] [IsBezout R] (hab : P_40 R) (a b c : R)
    (habc : a * b * c = 0) : a * c * b = 0 := by
  classical
  have hnil : ∀ z ∈ Ring.jacobson R, IsNilpotent z := by
    intro z hz
    obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
    refine ⟨n, ?_⟩
    have : z ^ n ∈ Ring.jacobson R ^ n := Ideal.pow_mem_pow hz n
    rwa [hn, Ideal.zero_eq_bot, Submodule.mem_bot] at this
  obtain ⟨n, ε, hcomp, hloc⟩ :=
    FaithPage.exists_completeOrthogonalIdempotents_isLocalIdempotent R
      IsSemiprimaryRing.isSemisimpleRing hnil
  have hcen : ∀ i, ∀ r : R, ε i * r = r * ε i := fun i r => hab _ (hcomp.idem i) r
  have hblock : ∀ i, ε i * (a * c * b) = 0 := by
    intro i
    have he : ε i * ε i = ε i := (hcomp.idem i).eq
    have hbl : ∀ r : R, ε i * r * ε i = ε i * r := fun r => by
      rw [mul_assoc, ← hcen, ← mul_assoc, he]
    have h3 : ∀ u v w : R, ε i * u * (ε i * v) * (ε i * w) = ε i * (u * v * w) := by
      intro u v w
      calc ε i * u * (ε i * v) * (ε i * w) = ε i * (u * ε i) * v * (ε i * w) := by noncomm_ring
        _ = ε i * (ε i * u) * v * (ε i * w) := by rw [← hcen i u]
        _ = ε i * u * v * (w * ε i) := by rw [← mul_assoc (ε i) (ε i), he, hcen i w]
        _ = ε i * (u * v * w) * ε i := by noncomm_ring
        _ = ε i * (u * v * w) := hbl _
    have key := block_symm hnil (hloc i) (hcen i) (hbl a) (hbl b) (hbl c)
      (by rw [h3, habc, mul_zero])
    rw [← h3, key]
  calc a * c * b = (∑ i, ε i) * (a * c * b) := by rw [hcomp.complete, one_mul]
    _ = 0 := by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ => hblock i

end ArtinianAbelianBezout

/-- **`T_100891`**: left Artinian ∧ Abelian ∧ left Bezout ⟹ symmetric. -/
@[dart_ring_theorem]
theorem T_100891 {R : Type u} [Ring R] : P_63.left R ∧ P_40 R ∧ P_67.left R → P_36 R := by
  rintro ⟨h63, h40, h67⟩
  have : IsArtinianRing R := h63
  have : IsBezout R := h67
  exact ArtinianAbelianBezout.symm h40

/-- The mirror of `T_100891`: right Artinian ∧ Abelian ∧ right Bezout ⟹ symmetric. -/
theorem T_100891_right (R : Type u) [Ring R] (h63 : P_63.right R) (h40 : P_40 R)
    (h67 : P_67.right R) : P_36 R :=
  (SymmetricRingProperty.symmetric_iff' R P_36).mpr
    (T_100891 (R := Rᵐᵒᵖ) ⟨(RingProperty.right_iff_left_op R).mp h63,
      (SymmetricRingProperty.symmetric_iff' R P_40).mp h40,
      (RingProperty.right_iff_left_op R).mp h67⟩)

end DartLean
