module

public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.Radicals.PrimitiveRing
public import DartLean.Slop.Rings.R_31.NonNilpotent
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

namespace DartLean

universe u

/-! # Primitivity of `RING_000031` (`PROP_000074`): ingredients

DaRT records `PROP_000074` ("primitive") for `RING_000031` as `has_on_left = true` and
`has_on_right = true`, citing A. W. Chatters and C. R. Hajarnavis, *Rings with Chain Conditions*,
Research Notes in Mathematics **44**, Pitman (1980), pp. 27–30.  The proof is Example 1.36,
**p. 30**:

> We shall now show that `R` is right primitive.  Because `G` is dense in `W` there exists
> `g ∈ G` such that `p < g(p) < g(p + ½) ≤ p + ½`.  Thus `g ∈ T*` and `gⁿ(p) ≤ p + ½` for each
> positive integer `n`.  Therefore `g` is not a nilpotent element of `R`, from which it follows
> that `1 + g` is not a unit of `R`.  Let `M` be a maximal right ideal of `R` which contains
> `1 + g` then `g ∉ M` so that `U` is not contained in `M`.  Therefore `R/M` is a faithful simple
> right `R`-module.

The three ingredients:

* the non-nilpotent `g` is `R_31.exists_nonnilpotent_mem_T` (`NonNilpotent.lean`), which
  replaces the density appeal by the explicit generator `bump x = x + (1 + cos 2πx)/7` and its
  rational conjugates;
* "`1 - g` has no one-sided inverse": `R_31.one_sub_basisElem_mul_ne_one` (`Subsets.lean`, right
  inverse) and `R_31.mul_one_sub_basisElem_ne_one` (here, left inverse), both by the
  `T`-coefficient counting argument;
* "`U ⊄ M`, therefore `R/M` is faithful": the book uses that `U = span_K T*` is the only proper
  nonzero ideal (p. 29).  Only one element of `U` is needed: `R_31.exists_mul_mul_eq_basisElem`
  shows every nonzero `x` has `a x b = g`.  Its analytic input is the compression lemma
  `R_31.exists_bergmanG_compress` (for `p ≤ y < p + 1` and `w > p`, some `h ∈ G` has
  `h(p) > p`, `h(y) < w`), built as `bumpAtᵐ ∘ (x ↦ x + r)` with rational `r`.

The generic step is `R_31.p74_left_of_sandwich`, which feeds
`PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot`.
-/

namespace R_31

open AnalyticTrans

/-! ### A generic primitivity criterion -/

/-- **Primitivity from an absorbing element.**  If `x : A` is such that `1 - x` has no left
inverse, and every nonzero `r` can be sandwiched to `x` (`a * r * b = x`), then any maximal left
ideal `m ∋ 1 - x` has zero core, so `A` is left primitive. -/
theorem p74_left_of_sandwich {A : Type u} [Ring A] (x : A) (hx : ∀ y : A, y * (1 - x) ≠ 1)
    (habs : ∀ r : A, r ≠ 0 → ∃ a b : A, a * r * b = x) : P_74.left A := by
  have hne : Ideal.span {1 - x} ≠ ⊤ := by
    intro htop
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
    exact hx y hy
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have h1 : 1 - x ∈ m := hle (Ideal.mem_span_singleton_self _)
  refine PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot hm fun r hr => ?_
  obtain ⟨a, b, hab⟩ := habs r hr
  refine ⟨b, fun hrb => hm.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
  have hxm : x ∈ m := by
    rw [← hab, mul_assoc]
    exact m.mul_mem_left a hrb
  simpa using m.add_mem h1 hxm

variable {prm : Param.{u}}

/-! ### `1 - v` has no left inverse either -/

/-- If `t` is not of the form `r * s`, then `t` does not occur in `y * basisElem s`. -/
theorem Tcoeff_mul_basisElem {t s : S prm} (ht : t ∈ T prm) (y : R_31 prm)
    (h : ∀ r : S prm, t ≠ r * s) : Tcoeff t (y * basisElem prm s) = 0 := by
  classical
  have hf : mk prm (rep prm y * MonoidAlgebra.single s (1 : prm.K)) = y * basisElem prm s := by
    rw [map_mul, mk_rep]; rfl
  rw [Tcoeff_eq ht hf]
  by_contra hne
  obtain ⟨r, -, hr⟩ := Finset.mem_image.1
    (MonoidAlgebra.support_coeff_mul_single_subset (rep prm y) (1 : prm.K) s
      (Finsupp.mem_support_iff.2 hne))
  exact h r hr.symm

/-- **A non-nilpotent basis element `v` never has `1 - v` left invertible**: from
`y (1 - v) = 1` we get `y = ∑_{i<n} vⁱ + y vⁿ`, and `vʲ` (`j < n`) cannot occur in `y vⁿ`
since `r vⁿ = vʲ` would force `r v^{n-j} = 1` with `valP (r v^{n-j}) > p`. -/
theorem mul_one_sub_basisElem_ne_one {v : S prm} (hvT : ∀ m : ℕ, v ^ m ∈ T prm)
    (hvmono : StrictMono (fun m : ℕ => valP (v ^ m))) (y : R_31 prm) :
    y * (1 - basisElem prm v) ≠ 1 := by
  classical
  intro hy
  have hy' : y = 1 + y * basisElem prm v := by
    have h1 : y - y * basisElem prm v = 1 := by rw [← hy]; noncomm_ring
    rw [← h1]; abel
  have hexpand : ∀ n : ℕ,
      y = (∑ i ∈ Finset.range n, basisElem prm v ^ i) + y * basisElem prm v ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        calc y = (∑ i ∈ Finset.range n, basisElem prm v ^ i) + y * basisElem prm v ^ n := ih
          _ = (∑ i ∈ Finset.range n, basisElem prm v ^ i)
                + (1 + y * basisElem prm v) * basisElem prm v ^ n := by rw [← hy']
          _ = _ := by rw [pow_succ']; noncomm_ring
  set N : ℕ := (rep prm y).coeff.support.card with hN
  have hinj : Function.Injective (fun m : ℕ => v ^ m) := by
    intro i j hij
    exact hvmono.injective (congrArg valP hij)
  have hkey : ∀ j ∈ Finset.range (N + 1), Tcoeff (v ^ j) y = 1 := by
    intro j hj
    have hjlt : j < N + 1 := Finset.mem_range.1 hj
    have h1 : Tcoeff (v ^ j) y
        = Tcoeff (v ^ j) (∑ i ∈ Finset.range (N + 1), basisElem prm v ^ i)
          + Tcoeff (v ^ j) (y * basisElem prm v ^ (N + 1)) := by
      conv_lhs => rw [hexpand (N + 1)]
      exact Tcoeff_add (hvT j) _ _
    have h2 : Tcoeff (v ^ j) (y * basisElem prm v ^ (N + 1)) = 0 := by
      rw [basisElem_pow]
      refine Tcoeff_mul_basisElem (hvT j) y fun r heq => ?_
      obtain ⟨k, hk⟩ : ∃ k, N + 1 = j + (k + 1) := ⟨N - j, by omega⟩
      have hcancel : r * v ^ (k + 1) = 1 := by
        refine mul_right_cancel' (c := v ^ j) ?_
        rw [one_mul, mul_assoc, ← pow_add, add_comm, ← hk, heq]
      have hval : prm.p < valP (r * v ^ (k + 1)) := by
        rw [valP_mul]
        have h0 : prm.p < valP (v ^ (k + 1)) := by
          have := hvmono (Nat.succ_pos k)
          simpa [valP] using this
        calc prm.p ≤ (r : AnalyticTrans) prm.p := p_le_valP r
          _ < (r : AnalyticTrans) (valP (v ^ (k + 1))) := AnalyticTrans.lt_iff_lt.mpr h0
      rw [hcancel] at hval
      simp [valP] at hval
    have h3 : Tcoeff (v ^ j) (∑ i ∈ Finset.range (N + 1), basisElem prm v ^ i) = 1 := by
      rw [Tcoeff_sum (hvT j), Finset.sum_eq_single j]
      · rw [basisElem_pow]
        exact Tcoeff_basisElem_self (hvT j)
      · intro i _ hij
        rw [basisElem_pow]
        exact Tcoeff_basisElem_of_ne (hvT j) fun heq => hij (hinj heq)
      · intro h
        exact absurd hj h
    rw [h1, h2, h3, add_zero]
  have hsub : (Finset.range (N + 1)).image (fun j => v ^ j) ⊆ (rep prm y).coeff.support := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
    refine Tcoeff_ne_zero_mem_support ?_
    rw [hkey j hj]
    exact one_ne_zero
  have hcard : N + 1 ≤ N := by
    calc N + 1 = (Finset.range (N + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (N + 1)).image (fun j => v ^ j)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (rep prm y).coeff.support.card := Finset.card_le_card hsub
  omega

/-! ### The compression lemma (Chatters–Hajarnavis p. 29, the density of `G` in `W`) -/

/-- **Compression.**  For `p ≤ y < p + 1` and `p < w` there is `g ∈ G` with `g(p) ≥ p` and
`g(y) < w`.  Take a fixed point `z = ½ + β ∈ (p, min w (p+1))` of `e = bumpAt β` and a rational
`r ∈ (z - 1 - p, z - y)`; then `p + r, y + r ∈ (z - 1, z)`, the `e`-orbit of `y + r` stays below
`z < w`, and the `e`-orbit of `p + r` converges up to `z > p`.  So `g = eᵐ ∘ (x ↦ x + r)` works
for large `m`. -/
theorem exists_bergmanG_compress {p y w : ℝ} (hpy : p ≤ y) (hy : y < p + 1) (hw : p < w) :
    ∃ g ∈ BergmanG, p < g p ∧ g y < w := by
  obtain ⟨β, hβ1, hβ2⟩ : ∃ β : ℚ, p - 1 / 2 < (β : ℝ) ∧ (β : ℝ) < min w (p + 1) - 1 / 2 :=
    exists_rat_btwn (by have : p < min w (p + 1) := lt_min hw (by linarith); linarith)
  set z : ℝ := 1 / 2 + (β : ℝ) with hz
  have hzw : z < w := by have := min_le_left w (p + 1); rw [hz]; linarith
  have hzp1 : z < p + 1 := by have := min_le_right w (p + 1); rw [hz]; linarith
  have hzp : p < z := by rw [hz]; linarith
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℚ, z - 1 - p < (r : ℝ) ∧ (r : ℝ) < z - y :=
    exists_rat_btwn (by linarith)
  set e : AnalyticTrans := bumpAt β with he
  have hfix : e z = z := bumpAt_fixed β
  have hmove : ∀ x, z - 1 < x → x < z → x < e x := fun x h1 h2 =>
    lt_bumpAt_of_mem_Ioo (by rw [← hz]; linarith) (by rw [← hz]; linarith)
  obtain ⟨m, hm⟩ := exists_pow_apply_gt hfix hmove (p := p + r) (by linarith) (by linarith) hzp
  refine ⟨e ^ m * shift (r : ℝ), mul_mem (pow_mem (bumpAt_mem_bergmanG β) m)
    (shift_mem_bergmanG r), ?_, ?_⟩
  · simpa [mul_apply, shift_apply] using hm
  · have := pow_apply_lt hfix (p := y + r) (by linarith) m
    rw [mul_apply, shift_apply]
    linarith

/-- **Every nonzero element sandwiches to the basis element `v`** as soon as `valP v > p`: this
is Chatters–Hajarnavis' "every nonzero ideal contains `U`" (p. 29) for the one element needed. -/
theorem exists_mul_mul_eq_basisElem {v : S prm} (hv : prm.p < valP v) {x : R_31 prm}
    (hx : x ≠ 0) : ∃ a b : R_31 prm, a * x * b = basisElem prm v := by
  obtain ⟨t, htT, c, hc⟩ := exists_mul_left_eq_basisElem hx
  obtain ⟨g, hgG, hgp, hgt⟩ := exists_bergmanG_compress (p_le_valP t) (valP_lt_of_mem_T htT) hv
  set gS : S prm := ⟨g, mem_S_of hgp.le hgG⟩
  have hle : valP (gS * t) ≤ valP v := by rw [valP_mul]; exact hgt.le
  obtain ⟨b, hb⟩ := basisElem_eq_mul_left hle
  refine ⟨basisElem prm gS * c, b, ?_⟩
  rw [hb, ← basisElem_mul_eq, mul_assoc (basisElem prm gS), hc]

/-- The non-nilpotent basis element used for both sides. -/
theorem exists_primitive_witness (prm : Param.{u}) :
    ∃ v : S prm, (∀ m : ℕ, v ^ m ∈ T prm) ∧ prm.p < valP v ∧
      StrictMono (fun m : ℕ => valP (v ^ m)) :=
  exists_nonnilpotent_mem_T prm (by linarith)

end R_31

end DartLean
