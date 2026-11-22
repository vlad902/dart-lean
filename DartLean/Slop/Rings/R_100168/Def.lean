module

public import DartLean.Slop.Modules.Coherent
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Rings.R_52.Def
public import DartLean.Slop.Rings.R_52.Socle

@[expose] public section

/-! # `R_52⟦X⟧` is not coherent

`R_52` is the Boolean ring of eventually constant sequences `ℕ → 𝔽₂`, with coordinate idempotents
`eₙ = R_52_e n`.  It is von Neumann regular, hence coherent (`P_87_left_R_52`).  In `R_52⟦X⟧` put

`f = Σᵢ e_{2i} Xⁱ`.

* Reading `h * f = 0` in coordinate `2n` gives `πₘ(h) · Xⁿ = 0` in the domain `𝔽₂⟦X⟧`, so every
  coefficient of `h` vanishes at every even coordinate; in particular the constant terms of
  `ann(f)` lie in `E = {x | x(2n) = 0 ∀ n}`.
* Each odd `e_{2k+1}` (as a constant series) kills `f`.

So the image of `ann(f)` under the constant-coefficient map is an ideal of `R_52` contained in `E`
and containing every `e_{2k+1}`.  An element of `E` that is eventually constant is eventually `0`,
so a finitely generated ideal inside `E` vanishes beyond some index `N` — but it contains
`e_{2N+1}`.  Hence `ann(f)` is not finitely generated, and `R_52⟦X⟧` is not coherent
(`fg_leftAnnihilator_singleton_of_coherent`).

This refutes `MP_14 P_87` with a much cheaper witness than the `∏ ℚ⟦x,y⟧` / uniform-coherence
route (Soublin–Goto).
-/

namespace DartLean

namespace R_100168

open PowerSeries

/-- Evaluation at coordinate `m`. -/
def π (m : ℕ) : R_52 →+* ZMod 2 :=
  (Pi.evalRingHom (fun _ : ℕ => ZMod 2) m).comp evConstSubring₂.subtype

theorem π_apply (m : ℕ) (x : R_52) : π m x = x.val m := rfl

/-- `f = Σᵢ e_{2i} Xⁱ`. -/
noncomputable def f : R_52⟦X⟧ := PowerSeries.mk fun i => R_52_e (2 * i)

theorem map_π_f (n : ℕ) : PowerSeries.map (π (2 * n)) f = PowerSeries.monomial n 1 := by
  ext j
  simp only [f, coeff_map, coeff_mk, coeff_monomial, π_apply, R_52_e_apply]
  by_cases h : j = n
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' (by omega), ite_eq_right_iff.mpr fun h' => absurd h' h]

theorem π_constantCoeff_of_mul_eq_zero {h : R_52⟦X⟧} (hh : h * f = 0) (n : ℕ) :
    π (2 * n) (constantCoeff h) = 0 := by
  have := congrArg (fun g => coeff (0 + n) (PowerSeries.map (π (2 * n)) g)) hh
  simp only [map_mul, map_π_f, map_zero, ← X_pow_eq, coeff_mul_X_pow] at this
  simpa using this

/-- Sequences vanishing at every even coordinate. -/
def E : Ideal R_52 := ⨅ n : ℕ, RingHom.ker (π (2 * n))

/-- Sequences vanishing from coordinate `N` on. -/
def K (N : ℕ) : Ideal R_52 := ⨅ m : ℕ, ⨅ (_ : N ≤ m), RingHom.ker (π m)

theorem map_ann_le_E :
    Ideal.map (constantCoeff (R := R_52)) (leftAnnihilator ({f} : Set R_52⟦X⟧)) ≤ E := by
  rw [Ideal.map_le_iff_le_comap]
  intro h hh
  rw [mem_leftAnnihilator_singleton] at hh
  simp only [Ideal.mem_comap, E, Ideal.mem_iInf, RingHom.mem_ker]
  exact π_constantCoeff_of_mul_eq_zero hh

theorem e_odd_mem (k : ℕ) :
    R_52_e (2 * k + 1) ∈
      Ideal.map (constantCoeff (R := R_52)) (leftAnnihilator ({f} : Set R_52⟦X⟧)) := by
  have hmem : (C (R_52_e (2 * k + 1)) : R_52⟦X⟧) ∈ leftAnnihilator ({f} : Set R_52⟦X⟧) := by
    rw [mem_leftAnnihilator_singleton]
    ext j
    rw [coeff_C_mul, f, coeff_mk, map_zero]
    apply Subtype.ext
    funext m
    change (R_52_e (2 * k + 1)).val m * (R_52_e (2 * j)).val m = 0
    rw [R_52_e_apply, R_52_e_apply]
    split_ifs <;> first | omega | simp
  simpa using Ideal.mem_map_of_mem (constantCoeff (R := R_52)) hmem

/-- An element of `E` vanishes from some coordinate on. -/
theorem exists_K_of_mem_E {x : R_52} (hx : x ∈ E) : ∃ N, x ∈ K N := by
  obtain ⟨c, N, hN⟩ := x.property
  have h0 : x.val (2 * N) = 0 := by
    have := (Ideal.mem_iInf.mp hx) N
    simpa [RingHom.mem_ker, π_apply] using this
  refine ⟨N, ?_⟩
  simp only [K, Ideal.mem_iInf, RingHom.mem_ker, π_apply]
  intro m hm
  rw [hN m hm, ← hN (2 * N) (by omega), h0]

theorem K_mono {N M : ℕ} (h : N ≤ M) : K N ≤ K M := by
  intro x hx
  simp only [K, Ideal.mem_iInf] at hx ⊢
  exact fun m hm => hx m (le_trans h hm)

theorem not_fg_ann : ¬ (leftAnnihilator ({f} : Set R_52⟦X⟧)).FG := by
  classical
  intro hfg
  have hJ := hfg.map (constantCoeff (R := R_52))
  set J := Ideal.map (constantCoeff (R := R_52)) (leftAnnihilator ({f} : Set R_52⟦X⟧)) with hJdef
  obtain ⟨S, hS⟩ := hJ
  have hSE : ∀ s ∈ S, s ∈ E := fun s hs =>
    map_ann_le_E (hS ▸ Ideal.subset_span hs : s ∈ J)
  choose! Nf hNf using fun s (hs : s ∈ S) => exists_K_of_mem_E (hSE s hs)
  set N := S.sup Nf
  have hJK : J ≤ K N := by
    rw [← hS, Ideal.span_le]
    intro s hs
    exact K_mono (Finset.le_sup (f := Nf) hs) (hNf s hs)
  have := hJK (e_odd_mem N)
  simp only [K, Ideal.mem_iInf, RingHom.mem_ker, π_apply, R_52_e_apply] at this
  simpa using this (2 * N + 1) (by omega)

/-- **`R_52⟦X⟧` is not coherent.** -/
theorem not_P_87_left_powerSeries_R_52 : ¬ P_87.left R_52⟦X⟧ := fun h =>
  not_fg_ann (fg_leftAnnihilator_singleton_of_coherent h f)

end R_100168

end DartLean
