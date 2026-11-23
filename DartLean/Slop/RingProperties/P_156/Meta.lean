module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.RingProperties.P_155.Meta
public import DartLean.Slop.Framework.FiniteTypeMetaProperty

@[expose] public section

universe u

namespace DartLean

open Polynomial

/-! # Metaproperties of `P_156` (McCoy)

DART records `PROP_000156` as having `METAPROP_000005` (finite products, `MP_5`, via the generic
`MP_5_of_MP_6` bridge) and `METAPROP_000006` (arbitrary products, `MP_6`). -/

/-- **Arbitrary products.** For each index `i`, project `f, g : Polynomial (∀ i, R i)` down to
`fᵢ, gᵢ : Polynomial (R i)` via the coefficientwise ring hom `Polynomial.map (Pi.evalRingHom R i)`;
`fᵢ * gᵢ = 0` for every `i` since `f * g = 0`. At each `i` we exhibit some `xᵢ : R i` with
`C xᵢ * gᵢ = 0`, *and* `xᵢ ≠ 0` whenever `fᵢ ≠ 0`:

- if `fᵢ = 0`, take `xᵢ = 0` (the implication `fᵢ ≠ 0 → xᵢ ≠ 0` is vacuous, and `C 0 * gᵢ = 0`);
- if `fᵢ ≠ 0` and `gᵢ = 0`, take `xᵢ` to be *any* nonzero coefficient of `fᵢ` (it witnesses
  `xᵢ ≠ 0`, and `C xᵢ * gᵢ = C xᵢ * 0 = 0` regardless of the choice of `xᵢ`);
- if `fᵢ ≠ 0` and `gᵢ ≠ 0`, take `xᵢ` to be the McCoy witness for `R i` (applied to `fᵢ, gᵢ`).

Assembling `r := fun i => xᵢ` (via choice) gives `C r * g = 0` (checked coefficientwise, using
`(C r * g).coeff n = r * g.coeff n` and its per-factor analogue). Since `f ≠ 0`, some coefficient
`f.coeff m` is nonzero, i.e. `(f.coeff m) i₀ ≠ 0` for some `i₀`, so `f_{i₀} ≠ 0` and hence
`r i₀ ≠ 0`, giving `r ≠ 0`. No finiteness of the index type is needed anywhere in this argument. -/
@[dart_metaproperty]
theorem MP_6_P_156 : MP_6 P_156 := by
  dsimp [MP_6, P_156, RingProperty.left]
  intro ι _ R _ hR f g hf hg hfg
  set φ : ∀ i, Polynomial (∀ i, R i) →+* Polynomial (R i) :=
    fun i => Polynomial.mapRingHom (Pi.evalRingHom R i) with hφ
  have hprod : ∀ i, φ i f * φ i g = 0 := by
    intro i
    change (f.map (Pi.evalRingHom R i)) * (g.map (Pi.evalRingHom R i)) = 0
    rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
  have hex : ∀ i, ∃ x : R i, (φ i f ≠ 0 → x ≠ 0) ∧ Polynomial.C x * φ i g = 0 := by
    intro i
    by_cases hfi : φ i f = 0
    · exact ⟨0, fun h => absurd hfi h, by simp⟩
    · by_cases hgi : φ i g = 0
      · have : ∃ n, (φ i f).coeff n ≠ 0 := by
          by_contra h
          push Not at h
          exact hfi (AddMonoidAlgebra.ext <| Finsupp.ext (by simpa using h))
        obtain ⟨n, hn⟩ := this
        exact ⟨(φ i f).coeff n, fun _ => hn, by rw [hgi, mul_zero]⟩
      · obtain ⟨x, hx, hxeq⟩ := hR i (φ i f) (φ i g) hfi hgi (hprod i)
        exact ⟨x, fun _ => hx, hxeq⟩
  choose x hx1 hx2 using hex
  refine ⟨x, ?_, ?_⟩
  · have hfne : ∃ m, f.coeff m ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (AddMonoidAlgebra.ext <| Finsupp.ext (by simpa using h))
    obtain ⟨m, hm⟩ := hfne
    have : ∃ i, (f.coeff m) i ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (funext h)
    obtain ⟨i₀, hi₀⟩ := this
    have hfi₀ : φ i₀ f ≠ 0 := by
      intro h
      apply hi₀
      have := congrArg (fun p => p.coeff m) h
      simpa [φ, Polynomial.coeff_map] using this
    intro h0
    exact (hx1 i₀ hfi₀) (by rw [h0]; rfl)
  · refine AddMonoidAlgebra.ext <| Finsupp.ext ?_
    intro n
    funext i
    have h1 : (Polynomial.C x * g).coeff n = x * g.coeff n := Polynomial.coeff_C_mul _
    have h2 : ((Polynomial.C x * g).coeff n) i = x i * (g.coeff n) i := by
      rw [h1]; rfl
    have h3 : (g.coeff n) i = (φ i g).coeff n := by simp [φ, Polynomial.coeff_map]
    have h4 : (Polynomial.C (x i) * φ i g).coeff n = x i * (φ i g).coeff n :=
      Polynomial.coeff_C_mul _
    rw [h2, h3, ← h4, hx2 i]
    rfl

@[dart_metaproperty]
theorem MP_5_P_156 : MP_5 P_156 := MP_5_of_MP_6 MP_6_P_156

/-- **Polynomial rings.** DART cites Koşan, *Extensions of rings having McCoy condition*, Canad.
Math. Bull. 52 (2009), Theorem 2.8, for this fact (we have not obtained a copy of that paper) The
proof below is a direct, self-contained argument via the same `blockSubst`/block-recovery
technique as `MP_12_P_155` (Armendariz): given `F, G : Polynomial (Polynomial R)` nonzero with
`F * G = 0`, pick `k` large enough that `blockSubst k` recovers every coefficient of `F` and `G`
as an isolated block. `blockSubst k F` and `blockSubst k G` are then nonzero elements of
`Polynomial R` (a zero `blockSubst k F` would force every block, hence every coefficient of `F`,
to vanish) with vanishing product, so McCoy-ness of `R` gives a nonzero `r : R` with
`C r * blockSubst k G = 0`, i.e. `r` left-annihilates *every* coefficient of `blockSubst k G` —
in particular every block, i.e. every `(G.coeff n).coeff a`. Reassembling: `C r : Polynomial R` is
a nonzero element of `S := Polynomial R` witnessing McCoy-ness of `S` for `(F, G)`, since
`C (C r) * G = 0` checks out coefficientwise via exactly the same fact. -/
@[dart_metaproperty]
theorem MP_12_P_156 : MP_12 P_156 := by
  dsimp [MP_12, P_156, RingProperty.left]
  intro R _ hR F G hF hG hFG
  set k : ℕ := max (blockDegreeBound F) (blockDegreeBound G) with hk_def
  have hFk : ∀ m, (F.coeff m).natDegree < k :=
    fun m => lt_of_lt_of_le (lt_blockDegreeBound F m) (le_max_left _ _)
  have hGk : ∀ m, (G.coeff m).natDegree < k :=
    fun m => lt_of_lt_of_le (lt_blockDegreeBound G m) (le_max_right _ _)
  have hFnonzero : blockSubst k F = 0 → F = 0 := by
    intro h0
    refine AddMonoidAlgebra.ext <| Finsupp.ext ?_; intro n
    refine AddMonoidAlgebra.ext <| Finsupp.ext ?_; intro a
    rw [Polynomial.coeff_zero]
    by_cases ha : a < k
    · rw [← blockSubst_coeff F hFk n a ha, h0]
      simp
    · push Not at ha
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hFk n) ha)
  have hGnonzero : blockSubst k G = 0 → G = 0 := by
    intro h0
    refine AddMonoidAlgebra.ext <| Finsupp.ext ?_; intro n
    refine AddMonoidAlgebra.ext <| Finsupp.ext ?_; intro a
    rw [Polynomial.coeff_zero]
    by_cases ha : a < k
    · rw [← blockSubst_coeff G hGk n a ha, h0]
      simp
    · push Not at ha
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hGk n) ha)
  have hψF0 : blockSubst k F ≠ 0 := fun h0 => hF (hFnonzero h0)
  have hψG0 : blockSubst k G ≠ 0 := fun h0 => hG (hGnonzero h0)
  have hψFG : blockSubst k F * blockSubst k G = 0 := by rw [← map_mul, hFG, map_zero]
  obtain ⟨r, hr_ne, hr_eq⟩ := hR (blockSubst k F) (blockSubst k G) hψF0 hψG0 hψFG
  have hcoeff : ∀ n a : ℕ, r * (G.coeff n).coeff a = 0 := by
    intro n a
    by_cases ha : a < k
    · have hthis := congrArg (fun p : Polynomial R => p.coeff (k * n + a)) hr_eq
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hthis
      rwa [blockSubst_coeff G hGk n a ha] at hthis
    · push Not at ha
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hGk n) ha), mul_zero]
  refine ⟨Polynomial.C r, fun h => hr_ne (Polynomial.C_eq_zero.mp h), ?_⟩
  refine AddMonoidAlgebra.ext <| Finsupp.ext ?_
  intro n
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
  refine AddMonoidAlgebra.ext <| Finsupp.ext ?_
  intro a
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
  exact hcoeff n a

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000156`).

Degenerate: *every* commutative ring is McCoy — this is McCoy's own theorem, available in Mathlib
as `Polynomial.notMem_nonZeroDivisors_iff` (a polynomial over a commutative ring is a zero divisor
iff it is killed by a nonzero constant) — and the center of any ring is commutative, so the
hypothesis on `R` is never used. -/
theorem P_156_of_isMulCommutative (R : Type u) [Ring R] (hc : IsMulCommutative R) :
    P_156.left R := by
    let _ : CommRing R := IsMulCommutative.instCommRing
    intro f g hf hg hfg
    have hgn : g ∉ nonZeroDivisors (Polynomial R) := fun hmem ↦ hf (hmem.2 f hfg)
    obtain ⟨a, ha, hag⟩ := Polynomial.notMem_nonZeroDivisors_iff.mp hgn
    exact ⟨a, ha, by rw [← Polynomial.smul_eq_C_mul]; exact hag⟩

@[dart_metaproperty]
theorem MP_10_P_156 : MP_10 P_156 :=
  MP_10_of_forall_isMulCommutative P_156 P_156_of_isMulCommutative

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000156`).

Degenerate, exactly as `MP_10_P_156` above: every commutative ring is McCoy, and
`Localization S` is commutative whenever `R` is, so `MP_9`'s hypothesis on `R` is never used.
See `DartLean.MP_9_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_9_P_156 : MP_9 P_156 :=
  MP_9_of_forall_isMulCommutative P_156 P_156_of_isMulCommutative

/-! ## Full corners (`MP_8`)

**DART-unrecorded (`METAPROP_000008` has no record for `PROP_000156`).**

`MP_8` holds: a full-idempotent corner of a left McCoy ring is left McCoy.  The proof has one
genuinely delicate point, because the *naive* push-up is **vacuous**.

Given `f, g ∈ (eRe)[X]` nonzero with `f g = 0`, push both down into `R[X]` with `P155.valPoly`
(the additive-and-multiplicative coefficientwise inclusion `eRe ⊆ R`, built for `MP_7_P_155`).
Applying `P_156 R` to the pair `(F, G)` gives a nonzero `r` annihilating every coefficient of `G`
— **but this is no information at all**: the coefficients of `G` all lie in `eRe`, hence are
killed on the left by the whole of `R(1−e)`, which is nonzero as soon as `e ≠ 1`.  The McCoy
witness `r` may be entirely inside `R(1−e)` and useless.

The fix is to *enlarge* `G`, not `F`.  Since every coefficient `F_i` of `F` satisfies
`F_i = F_i e`, we have `F_i·(1−e) = 0`, so appending `(1−e)` as a fresh top coefficient keeps the
product zero:

`G' := G + C(1 − e)·X^N`,  `N > deg G`,  still satisfies `F·G' = 0`, and `G' ≠ 0`.

Now `P_156 R` on `(F, G')` yields `r ≠ 0` with `r(1 − e) = 0` — i.e. `r e = r`, so `r` is *not*
allowed to hide in `R(1−e)` — together with `r·G_k = 0` for every `k`.  Fullness finishes:
writing `1 = ∑ᵢ aᵢ e bᵢ`, if every truncation `e bᵢ r` vanished then `r = ∑ᵢ aᵢ (e bᵢ r) = 0`,
so some `q := e bᵢ r` is nonzero; `q ∈ eRe` (here `r e = r` is used a second time), and
`q · g_k = e bᵢ (r G_k) = 0`.

Fullness is genuinely used and no `MP_7` is claimed: for a general idempotent the truncations of
`r` need not determine `r`, which is the same failure mode as in
`Corner.eq_zero_of_mul_addOneSub_eq_zero` (`P_83`).

**Consistency with DART's own data.**  DART records `MP_1` and `MP_2` **false** for `PROP_000156`
(both with example `RING_000011`), and the matrix leg fails as badly as possible: `Mₙ(A)` is
*never* McCoy for `n ≥ 2` and `A` nontrivial (Nielsen, *Semi-commutativity and the McCoy
condition*, J. Algebra **298** (2006) 134–141 — explicitly, `f = E₁₂ − E₁₁X` and `g = E₁₁ + E₂₁X`
satisfy `fg = 0` while the only `r` with `rE₁₁ = rE₂₁ = 0` is `r = 0`).  So this is again the
true-corner/false-matrix split of `P_7`, `P_92`, `P_98`, `P_104`, `P_105`, `P_155`, `P_157`.  In
particular `MP_1` cannot be recovered from `MP_2 ∧ MP_8` here — the failure really is on the
matrix side.

Background: R. E. McCoy, *Remarks on divisors of zero*, Amer. Math. Monthly **49** (1942) 286–295
(commutative rings are McCoy); Nielsen, op. cit.; Camillo–Nielsen, *McCoy rings and zero-divisors*,
J. Pure Appl. Algebra **212** (2008) 599–615. -/

/-- **`MP_8` for `PROP_000156` (McCoy)** — DART-unrecorded. -/
@[dart_metaproperty]
theorem MP_8_P_156 : MP_8 P_156 := by
  classical
  dsimp [MP_8, P_156, RingProperty.left]
  intro R _ e he hfull hR f g hf hg hfg
  set F : Polynomial R := P155.valPoly he f with hFdef
  set G : Polynomial R := P155.valPoly he g with hGdef
  set N : ℕ := G.natDegree + 1 with hNdef
  set G' : Polynomial R := G + Polynomial.C ((1 : R) - e) * Polynomial.X ^ N with hG'def
  have hFne : F ≠ 0 := fun hc => hf (P155.valPoly_eq_zero he hc)
  have hGne : G ≠ 0 := fun hc => hg (P155.valPoly_eq_zero he hc)
  -- coefficients of the added monomial
  have hmonoN : (Polynomial.C ((1 : R) - e) * Polynomial.X ^ N).coeff N = (1 : R) - e := by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  have hmono0 : ∀ k, k ≠ N → (Polynomial.C ((1 : R) - e) * Polynomial.X ^ N).coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [hk]
  have hGN : G.coeff N = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hNdef]; omega)
  have hgN : g.coeff N = 0 := by
    refine Subtype.ext ?_
    have := P155.coeff_valPoly he g N
    rw [← hGdef, hGN] at this
    exact this.symm
  -- `G'` is nonzero
  have hG'ne : G' ≠ 0 := by
    by_cases h1e : (1 : R) - e = 0
    · rw [hG'def, h1e, map_zero, zero_mul, add_zero]
      exact hGne
    · intro hc
      have hcN : G'.coeff N = 0 := by rw [hc, Polynomial.coeff_zero]
      rw [hG'def, Polynomial.coeff_add, hGN, hmonoN, zero_add] at hcN
      exact h1e hcN
  -- `F` kills `1 - e` on the right, so the enlarged product is still zero
  have hFC : F * Polynomial.C ((1 : R) - e) = 0 := by
    ext k
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_zero, hFdef, P155.coeff_valPoly,
      mul_sub, mul_one, Corner.val_mul he (f.coeff k), sub_self]
  have hFG' : F * G' = 0 := by
    rw [hG'def, mul_add, hFdef, hGdef, ← P155.valPoly_mul, hfg, P155.valPoly_zero, zero_add,
      ← mul_assoc, ← hFdef, hFC, zero_mul]
  obtain ⟨r, hr0, hrG⟩ := hR F G' hFne hG'ne hFG'
  have hcoeffr : ∀ k, r * G'.coeff k = 0 := by
    intro k
    have h := congrArg (fun p : Polynomial R => p.coeff k) hrG
    simpa [Polynomial.coeff_C_mul] using h
  -- `r (1 - e) = 0`, i.e. `r` really lives in `Re`
  have hre : r * e = r := by
    have h := hcoeffr N
    rw [hG'def, Polynomial.coeff_add, hGN, hmonoN, zero_add, mul_sub, mul_one] at h
    exact (sub_eq_zero.mp h).symm
  -- and `r` kills every coefficient of `g`
  have hrg : ∀ k, r * (g.coeff k).val = 0 := by
    intro k
    by_cases hk : k = N
    · rw [hk, hgN]
      exact mul_zero _
    · have h := hcoeffr k
      rw [hG'def, Polynomial.coeff_add, hmono0 k hk, add_zero, hGdef,
        P155.coeff_valPoly] at h
      exact h
  -- fullness: some truncation of `r` survives
  obtain ⟨n, a, b, hsum⟩ := Corner.exists_sum_mul_mul_eq_one hfull
  obtain ⟨i, hi⟩ : ∃ i : Fin n, e * b i * r ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hr0 ?_
    calc r = (∑ i, a i * e * b i) * r := by rw [hsum, one_mul]
      _ = ∑ i, a i * (e * b i * r) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by noncomm_ring
      _ = 0 := by simp [hcon]
  set q : he.Corner := Corner.proj he (b i * r) with hqdef
  have hqval : q.val = e * b i * r := by
    rw [hqdef, Corner.proj_val, show e * (b i * r) * e = e * b i * (r * e) by noncomm_ring, hre]
  refine ⟨q, fun hc => hi (by rw [← hqval, hc]; rfl), ?_⟩
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun k => ?_
  rw [Polynomial.coeff_zero, Polynomial.coeff_C_mul]
  refine Subtype.ext ?_
  change q.val * (g.coeff k).val = 0
  rw [hqval, mul_assoc, hrg k, mul_zero]

/-! ### `MP_11`, `MP_15` — both free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated algebras) each conclude the
property for a **commutative** ring, so a property enjoyed by *every* commutative ring gets both
for free, with the hypothesis entirely unused.  Since the property (McCoy) holds for every
commutative ring (`P_156_of_isMulCommutative`), this closes both DART-unrecorded pairs.  `MP_13`
is *not* free: the completion `NCAdicCompletion` of a noncommutative ring need not be commutative,
and it is refuted: `MP_12` holds, so `not_MP_14_P_156` forces `¬ MP_13`
(`MP_14_of_MP_12_of_MP_13`). -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000156`).  Degenerate, exactly as `MP_9_P_156`/`MP_10_P_156`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_156 : MP_11 P_156 :=
  MP_11_of_forall_isMulCommutative P_156 P_156_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000156`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_156 : MP_15 P_156 :=
  MP_15_of_forall_isMulCommutative P_156 P_156_of_isMulCommutative

end DartLean
