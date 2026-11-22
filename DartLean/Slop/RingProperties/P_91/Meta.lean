module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Products.PiIdealLattice
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-!
# Metaproperties of `P_91` (dual ring)

DART records `METAPROP_000003` (subrings), `_4` (quotients) and `_12` (polynomial rings) all
**false** for `PROP_000091`, and records nothing for `METAPROP_000007`/`METAPROP_000008`
(corners).  This file supplies `MP_8`.

Being a **dual ring** — every left ideal `B` satisfies `l.ann (r.ann B) = B` — is a classical
Morita invariant (Kaplansky, *Dual rings*, Ann. of Math. **49** (1948) 689–701; Hajarnavis–Norton,
*On dual rings and their modules*, J. Algebra **93** (1985) 253–266; Nicholson–Yousif,
*Quasi-Frobenius Rings*, CUP Tracts **158**, §2.4, where dual rings are studied under the name
"left and right mininjective + Kasch + …" style characterizations).  What is proved here is only
the corner leg, elementarily, with no Morita machinery: nothing is claimed about `MP_2`.
-/

universe u

/-- **`MP_8` for `P_91` (dual ring).**  DART-unrecorded (`METAPROP_000008` has no record for
`PROP_000091`).

Fix a full idempotent `e` and a left ideal `B` of `eRe`; push it up to `N := R·B`
(`Corner.spanIdeal`).  For `q ∈ eRe` annihilating everything that `B` annihilates *inside `eRe`*,
one shows `q ∈ N` by testing `N`'s own condition: given `y ∈ R` with `c · y = 0` for every
`c ∈ N`, and any `r ∈ R`, the truncation `e (y r) e` lies in `eRe` and is killed by every `b ∈ B`
(because `b · e = b` and `b · y = 0`), so `q · e (y r) e = 0`, i.e. `q y r e = 0` for **every**
`r`.  Fullness — `1 = ∑ᵢ aᵢ e bᵢ` — then collapses this to `q y = ∑ᵢ (q y aᵢ e) bᵢ = 0`.  Hence
`q ∈ l.ann (r.ann N) = N` by `P_91 R`, and `q ∈ N ∩ eRe = B` by the (fullness-free) half
`Corner.cornerIdeal_spanIdeal` of the ideal correspondence.

The reverse inclusion `B ⊆ l.ann (r.ann B)` is the Galois-connection unit and holds in any ring.

The one place fullness is indispensable is the collapse `q y r e = 0 ∀r ⟹ q y = 0`: for a general
idempotent the corner only ever sees the truncations `e (y r) e` of `y`, exactly as in
`Corner.eq_zero_of_mul_addOneSub_eq_zero` (`P_83`). -/
@[dart_metaproperty]
theorem MP_8_P_91 : MP_8 P_91 := by
  classical
  dsimp [MP_8, P_91, RingProperty.left]
  intro R _ e he hfull h B
  obtain ⟨n, a, b, hsum⟩ := Corner.exists_sum_mul_mul_eq_one hfull
  ext q
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hq => ?_, fun hq y hy => hy q hq⟩
  have hqe : q.val * e = q.val := Corner.val_mul he q
  -- `q.1` lies in `R·B`, by `P_91 R` applied to the left ideal `R·B`.
  have hmemN : q.val ∈ Corner.spanIdeal he B := by
    have hR := h (Corner.spanIdeal he B)
    rw [← SetLike.mem_coe, ← hR]
    intro y hy
    -- `hy : ∀ c ∈ R·B, c * y = 0`.  First: `q.1 * y * r * e = 0` for every `r`.
    have key : ∀ r : R, q.val * y * r * e = 0 := by
      intro r
      have hqp : q * Corner.proj he (y * r) = 0 := by
        refine hq _ fun c hc => ?_
        refine Subtype.ext ?_
        change c.val * (e * (y * r) * e) = 0
        calc c.val * (e * (y * r) * e) = c.val * e * y * r * e := by noncomm_ring
          _ = c.val * y * r * e := by rw [Corner.val_mul he c]
          _ = 0 := by rw [hy c.val (Corner.val_mem_spanIdeal he B hc)]; simp
      have hval : q.val * (e * (y * r) * e) = 0 := congrArg Subtype.val hqp
      calc q.val * y * r * e = q.val * e * y * r * e := by rw [hqe]
        _ = q.val * (e * (y * r) * e) := by noncomm_ring
        _ = 0 := hval
    calc q.val * y = q.val * y * (∑ i, a i * e * b i) := by rw [hsum, mul_one]
      _ = ∑ i, (q.val * y * a i * e) * b i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by noncomm_ring
      _ = 0 := Finset.sum_eq_zero fun i _ => by rw [key (a i), zero_mul]
  have hmem : q ∈ Corner.cornerIdeal he (Corner.spanIdeal he B) := hmemN
  rwa [Corner.cornerIdeal_spanIdeal] at hmem

/-! ## Products (`MP_5` / `MP_6`)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000091`).

Both annihilator operations are **coordinatewise for an arbitrary index type**:

* `r.ann(B) = {y | ∀ i, y i ∈ r.ann(proj B i)}` — the "⊆" direction lifts a coordinate element of
  `proj B i` to an element of `B`, the "⊇" direction reads off `(b y) i = bᵢ yᵢ`;
* `l.ann(r.ann B) = ∏ᵢ l.ann(r.ann (proj B i))` — the "⊆" direction tests against
  `Pi.single i yᵢ`, which lies in `r.ann B` whenever `yᵢ ∈ r.ann(proj B i)`.

So for **every** index type `l.ann(r.ann B) = ∏ᵢ proj B i`, and the double-annihilator condition
for `∏ᵢ Rᵢ` is *exactly* the statement that every ideal of the product is the product of its
coordinate ideals.  That is `PiIdeal.pi_proj_eq`, which holds precisely for **finite** `ι`: hence
`MP_5` TRUE, `MP_6` FALSE, with the failure isolated in the ideal-lattice decomposition rather
than in any annihilator computation.  The `MP_6` counterexample is the standing `∏_ℕ 𝔽₂` with `B`
the ideal of finitely supported tuples: `r.ann(B) = 0`, so `l.ann(r.ann B)` is everything, while
`B` is proper. -/

namespace P91

open PiIdeal

variable {ι : Type u} {R : ι → Type u} [∀ i, Ring (R i)]

/-- The right annihilator of an ideal of a product is coordinatewise.  No finiteness. -/
theorem rightAnn_iff (B : Ideal (∀ i, R i)) (y : ∀ i, R i) :
    (∀ b ∈ B, b * y = 0) ↔ ∀ i, ∀ c ∈ proj B i, c * y i = 0 := by
  constructor
  · intro h i c hc
    obtain ⟨b, hb, rfl⟩ := mem_proj_iff.mp hc
    exact congrFun (h b hb) i
  · intro h b hb
    funext i
    exact h i (b i) (mem_proj_iff.mpr ⟨b, hb, rfl⟩)

/-- **The double annihilator of an ideal of a product is the product of the coordinate double
annihilators.**  No finiteness. -/
theorem doubleAnn_eq (B : Ideal (∀ i, R i)) :
    {x : ∀ i, R i | ∀ y : ∀ i, R i, (∀ b ∈ B, b * y = 0) → x * y = 0}
      = {x : ∀ i, R i | ∀ i, x i ∈
          {c : R i | ∀ d : R i, (∀ b ∈ proj B i, b * d = 0) → c * d = 0}} := by
  classical
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx i d hd
    have hy : ∀ b ∈ B, b * (Pi.single i d : ∀ j, R j) = 0 := by
      refine (rightAnn_iff B _).mpr fun j c hc => ?_
      by_cases hj : j = i
      · subst hj; simpa using hd c hc
      · simp [hj]
    simpa using congrFun (hx _ hy) i
  · intro hx y hy
    funext i
    exact hx i (y i) fun b hb => (rightAnn_iff B y).mp hy i b hb

/-- **`P_91` for a product is exactly the coordinatewise statement, plus the decomposition of the
ideal lattice.** -/
theorem dual_pi [Finite ι] (h : ∀ i, P_91.left (R i)) : P_91.left (∀ i, R i) := by
  intro B
  rw [doubleAnn_eq B]
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hx
    rw [← pi_proj_eq B]
    exact (Ideal.mem_pi _ _).mpr fun i => by
      have := h i (proj B i)
      rw [Set.ext_iff] at this
      exact (this (x i)).mp (hx i)
  · intro hx i
    have := h i (proj B i)
    rw [Set.ext_iff] at this
    exact (this (x i)).mpr (mem_proj_iff.mpr ⟨x, hx, rfl⟩)

end P91

/-- **`MP_5` is TRUE for `P_91`.** -/
@[dart_metaproperty]
theorem MP_5_P_91 : MP_5.{u} P_91 := by
  dsimp [MP_5, RingProperty.left]
  intro ι _ _ R _ hR
  exact P91.dual_pi hR

end DartLean
