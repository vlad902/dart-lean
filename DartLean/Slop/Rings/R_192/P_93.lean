module

public import DartLean.Slop.RingProperties.P_93.Def
public import DartLean.Slop.Rings.R_192.Properties
public import DartLean.Slop.Modules.ProductNotFree

@[expose] public section

/-!
# `RING_000192` (the Magnus algebra) is **not** a free ideal ring

DART records `PROP_000093` ("free ideal ring") **false** on both sides for `RING_000192`, the
Magnus algebra `R = ℚ⟪X, Y⟫`.  This file proves both cells.

## The witness

P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006, Exercise 3.3.9 (p. 207): *when `|X| > 1`, `k⟨⟨X⟩⟩` has left ideals
isomorphic to `R^ℕ`, and hence is not a fir.*  The left ideal is

`L = { ∑ᵢ aᵢ · X Yⁱ : aᵢ ∈ R }`

— the series converge because `aᵢ X Yⁱ` has order `≥ i + 1` — which is the set of power series
all of whose words contain the letter `X`.  Two things are proved about it:

* `R_192L_complete`: `L` is **complete** for the `X`-adic remainder: every series
  `∑ᵢ Xⁱ vᵢ` with `vᵢ ∈ L` converges in `L`, with remainder `Xⁿ · (something in L)`;
* `R_192L_not_finite`: `L` is **not finitely generated**, because the "coefficient of `X Yⁱ`"
  functionals `wc (wrd i)` map `L` onto `ℚ^ℕ` semilinearly along the constant-term map
  `R_192Aug : R → ℚ`, and `k` vectors never span `ℚ^{k+1}`.

`DartLean/Slop/Modules/ProductNotFree.lean` (`not_free_of_seriesComplete`) then says that a complete
module which is not finitely generated is not free — the Baer/Specker-style mechanism: a free
module of infinite rank is never complete, since a limit of `∑ᵢ Xⁱ bᵢ` over distinct basis
vectors would need infinite support.  So `L` is a non-free left ideal and `R` is not a left fir.

The right-hand cell needs no new work: word reversal is an involutive anti-automorphism of
`ℚ⟪X, Y⟫` (`R_192.starRing`, built in `P_163.lean`), so `ℚ⟪X, Y⟫ᵐᵒᵖ ≅ ℚ⟪X, Y⟫` and
`P_93.well_defined` transports the left-hand refutation; the transported witness is the right
ideal `{ ∑ᵢ Yⁱ X aᵢ }`.

## Consistency with `PROP_000015`

Cohn's Theorem 2.9.5 (p. 160) makes `R` a **semifir** (DART's `PROP_000015`, recorded true; see
`P_15_R_192`), i.e. every *finitely generated* one-sided ideal **is** free.  So the witness here
has to be a non-finitely-generated ideal, and it is: `R_192L_not_finite` is exactly that, and
`P_15`/`P_93` being true/false is Cohn's own dichotomy, not a contradiction.
-/

namespace DartLean

open MonoidAlgebra Finsupp

namespace R_192

theorem gen_notMem_pow_two (i : Fin 2) :
    FA.gen (K := ℚ) i ∉ R_192I ^ 2 := by
  intro h
  rw [R_192I] at h
  have hd := FA.lowDeg_of_mem_augIdeal_pow h (FreeMonoid.of i)
    (by rw [FA.support_gen]; exact Finset.mem_singleton_self _)
  rw [FreeMonoid.toList_of, List.length_singleton] at hd
  omega


/-! ### Truncations, lifts and word coefficients -/

/-- One step of compatibility for a *lift*: a representative at level `n + 1` is one at
level `n`. -/
theorem coeff_eq_mk_succ {f : R_192} {u : R_192Free} {n : ℕ}
    (h : coeff f (n + 1) = mkQuot (n + 1) u) : coeff f n = mkQuot n u :=
  evalHom_compat n f u h

/-- A representative of the level-`n` truncation represents every lower truncation. -/
theorem coeff_eq_mk_of_le {f : R_192} {u : R_192Free} : ∀ {m n : ℕ}, m ≤ n →
    coeff f n = mkQuot n u → coeff f m = mkQuot m u := by
  intro m n
  induction n with
  | zero => intro hmn h; rwa [Nat.le_zero.mp hmn]
  | succ n ih =>
    intro hmn h
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact h
    · exact ih (by omega) (coeff_eq_mk_succ h)

/-- A chosen representative in `ℚ⟨X, Y⟩` of the level-`n` truncation of a power series. -/
noncomputable def rep (f : R_192) (n : ℕ) : R_192Free :=
  (Ideal.Quotient.mk_surjective (coeff f n)).choose

@[simp] theorem mkQuot_rep (f : R_192) (n : ℕ) : mkQuot n (rep f n) = coeff f n :=
  (Ideal.Quotient.mk_surjective (coeff f n)).choose_spec

/-- The **coefficient of the word `w`** in a power series: read off any representative of a
truncation at level `> |w|`. -/
noncomputable def wc (w : FreeMonoid (Fin 2)) (f : R_192) : ℚ :=
  (rep f (w.toList.length + 1)).coeff w

/-- Any representative at any level `> |w|` computes `wc w`. -/
theorem wc_spec {w : FreeMonoid (Fin 2)} {f : R_192} {n : ℕ} {u : R_192Free}
    (hn : w.toList.length < n) (hu : coeff f n = mkQuot n u) : wc w f = u.coeff w := by
  have h1 : coeff f (w.toList.length + 1) = mkQuot (w.toList.length + 1) u := coeff_eq_mk_of_le (by omega) hu
  have h2 : mkQuot (w.toList.length + 1) (rep f (w.toList.length + 1)) = mkQuot (w.toList.length + 1) u := by
    rw [mkQuot_rep, h1]
  have h3 : rep f (w.toList.length + 1) - u ∈ R_192I ^ (w.toList.length + 1) := by
    rw [mkQuot_apply, mkQuot_apply, Ideal.Quotient.eq] at h2
    exact h2
  have h4 : (rep f (w.toList.length + 1) - u).coeff w = 0 := by
    by_contra hne
    have hmem : w ∈ (rep f (w.toList.length + 1) - u).coeff.support := Finsupp.mem_support_iff.mpr hne
    have hlen := FA.lowDeg_of_mem_augIdeal_pow (by rw [R_192I] at h3; exact h3) w hmem
    omega
  have h5 : (rep f (w.toList.length + 1)).coeff w - u.coeff w = 0 := by
    rw [← Finsupp.sub_apply, ← MonoidAlgebra.coeff_sub]
    exact h4
  exact sub_eq_zero.mp h5

theorem wc_congr {w : FreeMonoid (Fin 2)} {f g : R_192} {n : ℕ} (hn : w.toList.length < n)
    (h : coeff f n = coeff g n) : wc w f = wc w g := by
  rw [wc_spec hn (by rw [h, mkQuot_rep]), wc_spec (f := g) hn (mkQuot_rep g n).symm]

/-- The word coefficient as an additive map. -/
noncomputable def wcHom (w : FreeMonoid (Fin 2)) : R_192 →+ ℚ where
  toFun := wc w
  map_zero' := by
    rw [wc_spec (n := w.toList.length + 1) (u := 0) (lt_add_one _) (by rw [coeff_zero, map_zero])]
    simp
  map_add' f g := by
    rw [wc_spec (n := w.toList.length + 1) (u := rep f (w.toList.length + 1) + rep g (w.toList.length + 1))
      (lt_add_one _) (by rw [coeff_add, ← mkQuot_rep f, ← mkQuot_rep g, map_add])]
    rw [wc, wc, MonoidAlgebra.coeff_add, Finsupp.add_apply]

@[simp] theorem wcHom_apply (w : FreeMonoid (Fin 2)) (f : R_192) : wcHom w f = wc w f := rfl

/-- The constant term of a power series is the constant term of any of its representatives. -/
theorem R_192Aug_eq_eps {f : R_192} {n : ℕ} {u : R_192Free} (hn : 1 ≤ n)
    (hu : coeff f n = mkQuot n u) : R_192Aug f = FA.eps u := by
  have h1 : coeff f 1 = mkQuot 1 u := coeff_eq_mk_of_le hn hu
  unfold R_192Aug
  rw [RingHom.comp_apply, evalHom_apply, h1, mkQuot_apply, Ideal.Quotient.lift_mk]
  rfl

theorem R_192Aug_ofFree (u : R_192Free) : R_192Aug (ofFree u) = FA.eps u :=
  R_192Aug_eq_eps (n := 1) le_rfl (by rw [coeff_ofFree])

@[simp] theorem R_192Aug_algebraMap (c : ℚ) : R_192Aug (algebraMap ℚ R_192 c) = c := by
  rw [show algebraMap ℚ R_192 c = ofFree (algebraMap ℚ R_192Free c) from (ofFree.commutes c).symm,
    R_192Aug_ofFree, AlgHom.commutes]
  rfl

/-! ### Convergent series -/

/-- The sum `∑ᵢ t i` of a series whose `i`-th term vanishes to order `i`: level by level it is
the finite sum `∑_{i < n} t i`. -/
noncomputable def seriesSum (t : ℕ → R_192) (ht : ∀ i, coeff (t i) i = 0) : R_192 :=
  (⟨fun n => coeff (∑ i ∈ Finset.range n, t i) n, fun n => by
      rw [coeff_proj (∑ i ∈ Finset.range (n + 1), t i) n, Finset.sum_range_succ, coeff_add,
        ht n, add_zero]⟩ : R_192Sub)

@[simp] theorem coeff_seriesSum (t : ℕ → R_192) (ht : ∀ i, coeff (t i) i = 0) (n : ℕ) :
    coeff (seriesSum t ht) n = coeff (∑ i ∈ Finset.range n, t i) n := rfl

/-! ### Powers of `X` -/

theorem coeff_X_pow_eq_zero {n k : ℕ} (h : n ≤ k) : coeff ((X : R_192) ^ k) n = 0 := by
  rw [show (X : R_192) ^ k = ofFree ((FA.gen 0 : R_192Free) ^ k) by rw [X, map_pow],
    coeff_ofFree, mkQuot_apply, Ideal.Quotient.eq_zero_iff_mem, R_192I]
  exact Ideal.pow_le_pow_right h (Ideal.pow_mem_pow (FA.gen_mem_augIdeal 0) k)

theorem X_pow_ne_zero (k : ℕ) : (X : R_192) ^ k ≠ 0 := pow_ne_zero k DartLean.R_192.X_ne_zero_p178

/-- **Separation**: `⋂ₙ Xⁿ · R = 0`. -/
theorem eq_zero_of_X_pow_dvd {f : R_192} (h : ∀ n, ∃ s, f = X ^ n * s) : f = 0 := by
  refine ext_coeff fun n => ?_
  obtain ⟨s, hs⟩ := h n
  rw [hs, coeff_mul, coeff_X_pow_eq_zero (le_refl n), zero_mul, coeff_zero]

theorem coeff_X_pow_mul_eq_zero (c : R_192) {n k : ℕ} (h : n ≤ k) :
    coeff ((X : R_192) ^ k * c) n = 0 := by
  rw [coeff_mul, coeff_X_pow_eq_zero h, zero_mul]

/-- The sum `∑ᵢ Xⁱ · c i`, which converges for any coefficient sequence `c`. -/
noncomputable def geoSum (c : ℕ → R_192) : R_192 :=
  seriesSum (fun i => X ^ i * c i) fun i => coeff_X_pow_mul_eq_zero (c i) le_rfl

@[simp] theorem coeff_geoSum (c : ℕ → R_192) (n : ℕ) :
    coeff (geoSum c) n = coeff (∑ i ∈ Finset.range n, X ^ i * c i) n := rfl

/-- **The tail of `∑ᵢ Xⁱ cᵢ` is divisible by `Xⁿ`.** -/
theorem geoSum_sub_partial (c : ℕ → R_192) (n : ℕ) :
    geoSum c - ∑ i ∈ Finset.range n, X ^ i * c i = X ^ n * geoSum fun i => c (n + i) := by
  refine ext_coeff fun m => ?_
  have hTzero : ∀ i, m ≤ i → coeff ((X : R_192) ^ i * c i) m = 0 :=
    fun i hi => coeff_X_pow_mul_eq_zero (c i) hi
  have hsumT1 : ∀ k : ℕ, coeff (∑ i ∈ Finset.range k, (X : R_192) ^ i * c i) m
      = ∑ i ∈ Finset.range k, coeff ((X : R_192) ^ i * c i) m :=
    fun k => map_sum (evalHom m) (fun i => (X : R_192) ^ i * c i) (Finset.range k)
  have hsumT2 : ∀ k : ℕ, coeff (∑ i ∈ Finset.range k, (X : R_192) ^ (n + i) * c (n + i)) m
      = ∑ i ∈ Finset.range k, coeff ((X : R_192) ^ (n + i) * c (n + i)) m :=
    fun k => map_sum (evalHom m) (fun i => (X : R_192) ^ (n + i) * c (n + i)) (Finset.range k)
  have htrunc : ∀ k, m ≤ k → ∑ i ∈ Finset.range k, coeff ((X : R_192) ^ i * c i) m
      = ∑ i ∈ Finset.range m, coeff ((X : R_192) ^ i * c i) m := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [Finset.sum_range_succ, ih, hTzero k hk, add_zero]
  have hsplit : ∀ k, ∑ i ∈ Finset.range (n + k), coeff ((X : R_192) ^ i * c i) m
      = ∑ i ∈ Finset.range n, coeff ((X : R_192) ^ i * c i) m
        + ∑ i ∈ Finset.range k, coeff ((X : R_192) ^ (n + i) * c (n + i)) m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 from rfl, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, add_assoc]
  have hmul : ∀ i : ℕ, (X : R_192) ^ n * (X ^ i * c (n + i)) = X ^ (n + i) * c (n + i) := by
    intro i
    rw [← mul_assoc, ← pow_add]
  have hcs : ∀ f g : R_192, coeff (f - g) m = coeff f m - coeff g m :=
    fun f g => map_sub (evalHom m) f g
  rw [hcs, coeff_geoSum, hsumT1 m, hsumT1 n, coeff_mul, coeff_geoSum, ← coeff_mul, Finset.mul_sum,
    Finset.sum_congr rfl fun i _ => hmul i, hsumT2 m, ← htrunc (n + m) (by omega), hsplit m]
  abel

/-! ### The words `X Yⁱ` -/

/-- The word `X Yⁱ`. -/
def wrd (i : ℕ) : FreeMonoid (Fin 2) := FreeMonoid.of 0 * FreeMonoid.of 1 ^ i

theorem toList_of_pow (a : Fin 2) (i : ℕ) :
    FreeMonoid.toList ((FreeMonoid.of a) ^ i) = List.replicate i a := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, FreeMonoid.toList_mul, ih]; simp [List.replicate_succ']

theorem toList_wrd (i : ℕ) : FreeMonoid.toList (wrd i) = (0 : Fin 2) :: List.replicate i 1 := by
  rw [wrd, FreeMonoid.toList_mul, toList_of_pow]
  rfl

theorem length_wrd (i : ℕ) : (wrd i).toList.length = i + 1 := by
  simp [toList_wrd]

/-- Distinct words `X Yⁱ` are not left translates of one another: `d · X Yʲ = X Yⁱ` forces
`i = j`.  (The `X` is the unique occurrence of the letter `0`, and it is the first letter.) -/
theorem wrd_mul_ne {i j : ℕ} (hij : i ≠ j) (d : FreeMonoid (Fin 2)) : d * wrd j ≠ wrd i := by
  intro hd
  have hlist : FreeMonoid.toList d ++ ((0 : Fin 2) :: List.replicate j 1)
      = (0 : Fin 2) :: List.replicate i 1 := by
    rw [← toList_wrd, ← toList_wrd, ← FreeMonoid.toList_mul, hd]
  have hcount : (FreeMonoid.toList d).count (0 : Fin 2) = 0 := by
    have := congrArg (fun l : List (Fin 2) => l.count 0) hlist
    simp [List.count_append, List.count_replicate] at this
    omega
  have hnotmem : (0 : Fin 2) ∉ FreeMonoid.toList d := List.count_eq_zero.mp hcount
  match hdl : FreeMonoid.toList d with
  | [] =>
    rw [hdl] at hlist
    simp only [List.nil_append, List.cons.injEq, true_and] at hlist
    have hlen := congrArg List.length hlist
    simp only [List.length_replicate] at hlen
    exact hij hlen.symm
  | x :: xs =>
    rw [hdl] at hlist hnotmem
    simp only [List.cons_append, List.cons.injEq] at hlist
    exact hnotmem (hlist.1 ▸ List.mem_cons_self ..)

/-- The power series `X Yⁱ`. -/
noncomputable def xy (i : ℕ) : R_192 := ofFree (MonoidAlgebra.single (wrd i) 1)

theorem xy_eq (i : ℕ) : xy i = X * Y ^ i := by
  rw [X, Y, ← map_pow, ← map_mul, xy]
  congr 1
  simp [FA.gen, wrd, MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single]

theorem coeff_xy_eq_zero {i n : ℕ} (h : n ≤ i + 1) : coeff (xy i) n = 0 := by
  rw [xy, coeff_ofFree, mkQuot_apply, Ideal.Quotient.eq_zero_iff_mem, R_192I]
  refine Ideal.pow_le_pow_right h ?_
  rw [← FA.lowDeg_iff_mem_augIdeal_pow]
  intro w hw
  rw [Finsupp.mem_support_iff] at hw
  by_cases hwi : w = wrd i
  · rw [hwi, length_wrd]
  · simp [MonoidAlgebra.coeff_single, Ne.symm hwi] at hw

/-! ### Cohn's left ideal `L = { ∑ᵢ aᵢ · X Yⁱ }` -/

/-- The sum of the convergent series `∑ᵢ aᵢ · X Yⁱ`. -/
noncomputable def Phi (a : ℕ → R_192) : R_192 :=
  seriesSum (fun i => a i * xy i) fun i => by
    rw [coeff_mul, coeff_xy_eq_zero (by omega), mul_zero]

@[simp] theorem coeff_Phi (a : ℕ → R_192) (n : ℕ) :
    coeff (Phi a) n = coeff (∑ i ∈ Finset.range n, a i * xy i) n := rfl

/-- `Phi` as a map of left `R`-modules `Rᴺ → R`. -/
noncomputable def PhiLin : (ℕ → R_192) →ₗ[R_192] R_192 where
  toFun := Phi
  map_add' a b := by
    refine ext_coeff fun n => ?_
    have h : ∑ i ∈ Finset.range n, (a + b) i * xy i
        = (∑ i ∈ Finset.range n, a i * xy i) + ∑ i ∈ Finset.range n, b i * xy i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [add_mul]
    rw [coeff_Phi, h, coeff_add, coeff_add, coeff_Phi, coeff_Phi]
  map_smul' r a := by
    refine ext_coeff fun n => ?_
    have h : ∑ i ∈ Finset.range n, (r • a) i * xy i
        = r * ∑ i ∈ Finset.range n, a i * xy i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul, mul_assoc]
    rw [coeff_Phi, h, coeff_mul, RingHom.id_apply, smul_eq_mul, coeff_mul, coeff_Phi]

@[simp] theorem PhiLin_apply (a : ℕ → R_192) : PhiLin a = Phi a := rfl

end R_192

open R_192 in
/-- **Cohn's left ideal** `L = { ∑ᵢ aᵢ · X Yⁱ : aᵢ ∈ ℚ⟪X, Y⟫ }` — equivalently, the set of power
series all of whose words contain the letter `X`.  (Cohn, *Free Ideal Rings and Localization in
General Rings*, CUP 2006, Exercise 3.3.9, p. 207.) -/
noncomputable def R_192L : Ideal R_192 := LinearMap.range R_192.PhiLin

namespace R_192

theorem mem_R_192L (a : ℕ → R_192) : Phi a ∈ R_192L := ⟨a, rfl⟩

/-- **`L` is complete**: every series `∑ᵢ Xⁱ vᵢ` with `vᵢ ∈ L` converges in `L`, with a
remainder divisible by `Xⁿ`. -/
theorem R_192L_complete (v : ℕ → R_192L) :
    ∃ z : R_192L, ∀ n : ℕ, ∃ y : R_192L,
      z - ∑ i ∈ Finset.range n, (X : R_192) ^ i • v i = (X : R_192) ^ n • y := by
  choose w hw using fun i : ℕ => LinearMap.mem_range.mp (v i).property
  refine ⟨⟨Phi fun k => geoSum fun i => w i k, mem_R_192L _⟩, fun n => ?_⟩
  refine ⟨⟨Phi fun k => geoSum fun i => w (n + i) k, mem_R_192L _⟩, ?_⟩
  apply Subtype.ext
  have hcoe : ((∑ i ∈ Finset.range n, (X : R_192) ^ i • v i : R_192L) : R_192)
      = ∑ i ∈ Finset.range n, (X : R_192) ^ i * Phi (w i) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [SetLike.val_smul, smul_eq_mul, ← hw i, PhiLin_apply]
  have hsum : ∑ i ∈ Finset.range n, (X : R_192) ^ i * Phi (w i)
      = Phi (∑ i ∈ Finset.range n, (X : R_192) ^ i • w i) := by
    rw [← PhiLin_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, PhiLin_apply, smul_eq_mul]
  have hkey : (fun k => geoSum fun i => w i k) - ∑ i ∈ Finset.range n, (X : R_192) ^ i • w i
      = (X : R_192) ^ n • fun k => geoSum fun i => w (n + i) k := by
    funext k
    have h1 : (∑ i ∈ Finset.range n, (X : R_192) ^ i • w i) k
        = ∑ i ∈ Finset.range n, (X : R_192) ^ i * w i k := by
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]
    change geoSum (fun i => w i k) - (∑ i ∈ Finset.range n, (X : R_192) ^ i • w i) k = _
    rw [h1, geoSum_sub_partial (fun i => w i k) n]
    rfl
  change Phi (fun k => geoSum fun i => w i k) - _ = (X : R_192) ^ n * Phi _
  rw [hcoe, hsum, ← PhiLin_apply, ← PhiLin_apply, ← map_sub, hkey, map_smul, PhiLin_apply,
    smul_eq_mul]

/-! ### `L` is not finitely generated -/

/-- The coefficient of `X Yⁱ` in `a · X Yʲ` is `δᵢⱼ` times the constant term of `a`. -/
theorem wc_mul_xy (a : R_192) (i j : ℕ) :
    wc (wrd i) (a * xy j) = if i = j then R_192Aug a else 0 := by
  have hu : coeff a (i + 2) = mkQuot (i + 2) (rep a (i + 2)) := (mkQuot_rep a (i + 2)).symm
  have hmul : coeff (a * xy j) (i + 2)
      = mkQuot (i + 2) (rep a (i + 2) * MonoidAlgebra.single (wrd j) 1) := by
    rw [coeff_mul, hu, xy, coeff_ofFree, ← map_mul]
  rw [wc_spec (by rw [length_wrd]; omega) hmul]
  by_cases hij : i = j
  · subst hij
    have H : ∀ m' ∈ (rep a (i + 2)).coeff.support, m' * wrd i = wrd i ↔ m' = 1 := by
      intro m' _
      exact ⟨fun h => mul_right_cancel (b := wrd i) (by rw [h, one_mul]), fun h => by
        rw [h, one_mul]⟩
    rw [ite_eq_left rfl, MonoidAlgebra.coeff_mul_single_eq_coeff_mul 1 H, mul_one,
      ← FA.eps_apply, ← R_192Aug_eq_eps (n := i + 2) (by omega) hu]
  · rw [ite_eq_right hij]
    exact MonoidAlgebra.coeff_mul_single_of_forall_mul_ne 1 _ fun d => wrd_mul_ne hij d

/-- The coefficient of `X Yⁱ` in `∑ⱼ aⱼ X Yʲ` is the constant term of `aᵢ`. -/
theorem wc_Phi (a : ℕ → R_192) (i : ℕ) : wc (wrd i) (Phi a) = R_192Aug (a i) := by
  have hcongr : wc (wrd i) (Phi a) = wc (wrd i) (∑ j ∈ Finset.range (i + 2), a j * xy j) :=
    wc_congr (n := i + 2) (by rw [length_wrd]; omega) (coeff_Phi a (i + 2))
  rw [hcongr, ← wcHom_apply, map_sum]
  rw [show (∑ j ∈ Finset.range (i + 2), wcHom (wrd i) (a j * xy j))
      = ∑ j ∈ Finset.range (i + 2), if i = j then R_192Aug (a j) else 0 from
    Finset.sum_congr rfl fun j _ => by rw [wcHom_apply, wc_mul_xy (a j) i j]]
  rw [Finset.sum_ite_eq (Finset.range (i + 2)) i fun j => R_192Aug (a j),
    ite_eq_left (Finset.mem_range.mpr (by omega))]

/-- The constant terms of a sequence can be prescribed arbitrarily. -/
theorem exists_Phi_wc (c : ℕ → ℚ) : ∃ a : ℕ → R_192, ∀ i, wc (wrd i) (Phi a) = c i :=
  ⟨fun i => algebraMap ℚ R_192 (c i), fun i => by rw [wc_Phi, R_192Aug_algebraMap]⟩

/-- **`L` is not finitely generated.**  The word coefficients at `X Yⁱ` map `L` onto `ℚ^ℕ`,
semilinearly along the constant-term map, so no finite family can generate it. -/
theorem R_192L_not_finite : ¬ Module.Finite R_192 ↥R_192L := by
  classical
  intro hfin
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hfin
  set N := s.card + 1 with hN
  set ψ : R_192 → (Fin N → ℚ) := fun f i => wc (wrd i) f with hψ
  set V : Submodule ℚ (Fin N → ℚ) := Submodule.span ℚ (ψ '' (↑s : Set R_192)) with hV
  have hψadd : ∀ f g : R_192, ψ (f + g) = ψ f + ψ g := fun f g => by
    funext i; exact (wcHom (wrd i)).map_add f g
  have hψsmul : ∀ (r x : R_192), x ∈ R_192L → ψ (r * x) = R_192Aug r • ψ x := by
    rintro r x ⟨a, rfl⟩
    funext i
    have h1 : r * PhiLin a = Phi (r • a) := by
      rw [← smul_eq_mul, ← map_smul, PhiLin_apply]
    change wc (wrd i) (r * PhiLin a) = R_192Aug r * wc (wrd i) (PhiLin a)
    rw [h1, PhiLin_apply, wc_Phi, wc_Phi, Pi.smul_apply, smul_eq_mul, map_mul]
  have hmem : ∀ x ∈ R_192L, ψ x ∈ V := by
    intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero =>
      have : ψ 0 = 0 := by funext i; exact (wcHom (wrd i)).map_zero
      rw [this]
      exact V.zero_mem
    | add y z hy hz ihy ihz => rw [hψadd]; exact V.add_mem ihy ihz
    | smul r y hy ih =>
      rw [smul_eq_mul, hψsmul r y (by rw [← hs]; exact hy)]
      exact V.smul_mem _ ih
  have htop : V = ⊤ := by
    rw [eq_top_iff]
    rintro c -
    obtain ⟨a, ha⟩ := exists_Phi_wc fun i => if h : i < N then c ⟨i, h⟩ else 0
    have hc : ψ (Phi a) = c := by
      funext i
      rw [hψ]
      change wc (wrd i) (Phi a) = c i
      rw [ha i, dite_eq_left i.isLt]
    rw [← hc]
    exact hmem _ (mem_R_192L a)
  have hcard : N ≤ s.card := by
    have h1 : Set.finrank ℚ (↑(s.image ψ) : Set (Fin N → ℚ)) ≤ (s.image ψ).card :=
      finrank_span_finset_le_card _
    rw [Finset.coe_image, Set.finrank, ← hV, htop, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.trans (Finset.card_image_le)
  omega

/-- **`L` is not free**: it is complete but not finitely generated
(`DartLean/Slop/Modules/ProductNotFree.lean`). -/
theorem R_192L_not_free : ¬ Module.Free R_192 ↥R_192L :=
  not_free_of_seriesComplete (fun i => (X : R_192) ^ i) (fun i => (X : R_192) ^ i)
    X_pow_ne_zero (fun n => ⟨X, pow_succ X n⟩) (fun _ h => eq_zero_of_X_pow_dvd h)
    R_192L_complete R_192L_not_finite

end R_192

/-- **`PROP_000093` ("free ideal ring") fails on the left for `RING_000192`.**  DART records
**false**; the witness is Cohn's left ideal `R_192L = { ∑ᵢ aᵢ X Yⁱ }`, which is not free
(P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006, Exercise 3.3.9,
p. 207). -/
@[dart_ring_property]
theorem not_P_93_left_R_192 : ¬ P_93.left R_192 := fun h => R_192.R_192L_not_free (h.1 R_192L)

/-- **`PROP_000093` ("free ideal ring") fails on the right for `RING_000192`.**  DART records
**false**; this is the left-hand cell transported along **word reversal**, the involutive
anti-automorphism of `ℚ⟪X, Y⟫` built in `P_163.lean` (`R_192.starRing`), which makes
`ℚ⟪X, Y⟫ᵐᵒᵖ ≅ ℚ⟪X, Y⟫`.  Concretely the witness becomes the right ideal `{ ∑ᵢ Yⁱ X aᵢ }`. -/
@[dart_ring_property]
theorem not_P_93_right_R_192 : ¬ P_93.right R_192 := by
  let : StarRing R_192 := R_192.starRing
  exact fun h => not_P_93_left_R_192 (P_93.well_defined (starRingEquiv (R := R_192)).symm h)

end DartLean
