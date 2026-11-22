module

public import DartLean.Slop.Rings.R_24.Reps

@[expose] public section

namespace DartLean

namespace R_24

/-! # A linear basis for `RING_000024`

`R_24 = 𝔽₂⟨x,y,z⟩/((SxS)² + (SyS)² + (SzS)² + SxyzS + SyzxS + SzxyS)`.  Because `g i * s * g i = 0`
for **every** `s`, a word in `x, y, z` survives only if its letters are pairwise distinct; and the
three cyclic words `xyz`, `yzx`, `zxy` are killed as well.  That leaves the `13` words

`1`, `x`, `y`, `z`, `xy`, `yx`, `yz`, `zy`, `zx`, `xz`, `xzy`, `yxz`, `zyx`,

and DART's note records `R_24` as a `13`-dimensional `𝔽₂`-algebra.  This file proves that: `mono`
below is an `𝔽₂`-basis (`lc_bijective`), whence `Nat.card R_24 = 8192` (`DIM_000003`).

**Method.** Spanning is the pigeonhole argument already in `Def.lean`.  Independence is certified
by six explicit "chain" representations, three into `M₃(𝔽₂)` and three into `M₄(𝔽₂)`, obtained
from `R_24.exists_lift`:

| rep | `x, y, z` | recovers |
|---|---|---|
| `gA` | `E₀₁, E₁₂, 0`     | `1`(0,0), `x`(0,1), `y`(1,2), `xy`(0,2) |
| `gB` | `0, E₀₁, E₁₂`     | `z`(1,2), `yz`(0,2) |
| `gC` | `E₁₂, 0, E₀₁`     | `zx`(0,2) |
| `gD` | `E₀₁, E₂₃, E₁₂`   | `xz`(0,2), `zy`(1,3), `xzy`(0,3) |
| `gE` | `E₂₃, E₁₂, E₀₁`   | `yx`(1,3), `zyx`(0,3) |
| `gF` | `E₁₂, E₀₁, E₂₃`   | `yxz`(0,3) |

All six send each generator to a matrix unit raising the row index by one, so a word of length `k`
lands in the `k`-th superdiagonal and the entries above read off the coordinates independently.
The `matA … matF` lemmas below give the resulting matrix of `lc v` in closed form; they are also
what `P_35.lean` uses to turn `a * b = 0` into equations on coordinates. -/

open Matrix

/-- The `13` surviving words, as elements of `R_24`.

Index order: `1, x, y, z, xy, yx, yz, zy, zx, xz, xzy, yxz, zyx`. -/
noncomputable def mono : Fin 13 → R_24 :=
  ![1, gen 0, gen 1, gen 2,
    gen 0 * gen 1, gen 1 * gen 0, gen 1 * gen 2, gen 2 * gen 1, gen 2 * gen 0, gen 0 * gen 2,
    gen 0 * gen 2 * gen 1, gen 1 * gen 0 * gen 2, gen 2 * gen 1 * gen 0]

/-- The same `13` words evaluated at an arbitrary triple `g` in an arbitrary ring. -/
def monoOf {A : Type*} [Ring A] (g : Fin 3 → A) : Fin 13 → A :=
  ![1, g 0, g 1, g 2,
    g 0 * g 1, g 1 * g 0, g 1 * g 2, g 2 * g 1, g 2 * g 0, g 0 * g 2,
    g 0 * g 2 * g 1, g 1 * g 0 * g 2, g 2 * g 1 * g 0]

/-- The `𝔽₂`-linear combination of the `13` words with coefficient vector `v`. -/
noncomputable def lc (v : Fin 13 → ZMod 2) : R_24 := ∑ i, v i • mono i

theorem map_mono {A : Type*} [Ring A] [Algebra (ZMod 2) A] (ψ : R_24 →ₐ[ZMod 2] A)
    (g : Fin 3 → A) (hg : ∀ i, ψ (gen i) = g i) (i : Fin 13) : ψ (mono i) = monoOf g i := by
  fin_cases i <;> simp only [mono, monoOf, hg, map_mul, map_one, Fin.reduceFinMk, Matrix.cons_val]

theorem map_lc {A : Type*} [Ring A] [Algebra (ZMod 2) A] (ψ : R_24 →ₐ[ZMod 2] A)
    (g : Fin 3 → A) (hg : ∀ i, ψ (gen i) = g i) (v : Fin 13 → ZMod 2) :
    ψ (lc v) = ∑ i, v i • monoOf g i := by
  rw [lc, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_mono ψ g hg i]

/-! ### Spanning -/

theorem gen_gen_gen_aab (a c : Fin 3) : gen a * gen a * gen c = 0 := by rw [gen_sq, zero_mul]

theorem gen_gen_gen_abb (a b : Fin 3) : gen a * gen b * gen b = 0 := by
  rw [mul_assoc, gen_sq, mul_zero]

theorem gen_gen_gen_aba (a b : Fin 3) : gen a * gen b * gen a = 0 := gen_mul_mul_gen a (gen b)

theorem xyz_eq_zero : gen 0 * gen 1 * gen 2 = 0 := by simpa using gen_cyc 0
theorem yzx_eq_zero : gen 1 * gen 2 * gen 0 = 0 := by simpa using gen_cyc 1
theorem zxy_eq_zero : gen 2 * gen 0 * gen 1 = 0 := by simpa using gen_cyc 2

theorem span_mono_eq_top : Submodule.span (ZMod 2) (Set.range mono) = ⊤ := by
  set N := Submodule.span (ZMod 2) (Set.range mono) with hN
  have hm : ∀ i : Fin 13, mono i ∈ N := fun i => Submodule.subset_span ⟨i, rfl⟩
  have h1 : (1 : R_24) ∈ N := by simpa [mono] using hm 0
  have hg1 : ∀ a : Fin 3, gen a ∈ N := by
    intro a; fin_cases a
    · simpa [mono] using hm 1
    · simpa [mono] using hm 2
    · simpa [mono] using hm 3
  have hg2 : ∀ a b : Fin 3, gen a * gen b ∈ N := by
    intro a b
    have e4 : gen 0 * gen 1 ∈ N := by simpa [mono] using hm 4
    have e5 : gen 1 * gen 0 ∈ N := by simpa [mono] using hm 5
    have e6 : gen 1 * gen 2 ∈ N := by simpa [mono] using hm 6
    have e7 : gen 2 * gen 1 ∈ N := by simpa [mono] using hm 7
    have e8 : gen 2 * gen 0 ∈ N := by simpa [mono] using hm 8
    have e9 : gen 0 * gen 2 ∈ N := by simpa [mono] using hm 9
    fin_cases a <;> fin_cases b <;>
      simp only [gen_sq] <;>
      first
        | exact Submodule.zero_mem _
        | assumption
  have hg3 : ∀ a b c : Fin 3, gen a * gen b * gen c ∈ N := by
    intro a b c
    have e10 : gen 0 * gen 2 * gen 1 ∈ N := by simpa [mono] using hm 10
    have e11 : gen 1 * gen 0 * gen 2 ∈ N := by simpa [mono] using hm 11
    have e12 : gen 2 * gen 1 * gen 0 ∈ N := by simpa [mono] using hm 12
    have hcase : ∀ a b c : Fin 3, a = b ∨ b = c ∨ a = c ∨
        (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨
        (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by
      decide
    rcases hcase a b c with h | h | h |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · subst h; rw [gen_gen_gen_aab]; exact Submodule.zero_mem _
    · subst h; rw [gen_gen_gen_abb]; exact Submodule.zero_mem _
    · subst h; rw [gen_gen_gen_aba]; exact Submodule.zero_mem _
    · rw [xyz_eq_zero]; exact Submodule.zero_mem _
    · rw [yzx_eq_zero]; exact Submodule.zero_mem _
    · rw [zxy_eq_zero]; exact Submodule.zero_mem _
    · exact e10
    · exact e11
    · exact e12
  rw [_root_.eq_top_iff, ← span_shortProds_eq_top, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  have hl : l.length ≤ 3 := hl
  match l, hl with
  | [], _ => simpa using h1
  | [a], _ => simpa using hg1 a
  | [a, b], _ => simpa [mul_assoc] using hg2 a b
  | [a, b, c], _ => simpa [mul_assoc] using hg3 a b c

theorem exists_lc (r : R_24) : ∃ v : Fin 13 → ZMod 2, lc v = r := by
  have : r ∈ Submodule.span (ZMod 2) (Set.range mono) := by rw [span_mono_eq_top]; trivial
  simpa [lc] using Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mp this

theorem lc_surjective : Function.Surjective lc := exists_lc

/-- The augmentation reads off the coefficient of `1`. -/
theorem aug_lc (v : Fin 13 → ZMod 2) : aug (lc v) = v 0 := by
  rw [map_lc aug (fun _ => 0) fun i => aug_gen i]
  simp [monoOf, Fin.sum_univ_succ]

/-! ### The six chain representations -/

/-- `E₀₁` in `M₄(𝔽₂)`. -/
def m4_01 : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0,1,0,0; 0,0,0,0; 0,0,0,0; 0,0,0,0]
/-- `E₁₂` in `M₄(𝔽₂)`. -/
def m4_12 : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0,0,0,0; 0,0,1,0; 0,0,0,0; 0,0,0,0]
/-- `E₂₃` in `M₄(𝔽₂)`. -/
def m4_23 : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0,0,0,0; 0,0,0,0; 0,0,0,1; 0,0,0,0]

/-- `x ↦ E₀₁, y ↦ E₁₂, z ↦ 0`. -/
def gA : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2) := ![m3_01, m3_12, 0]
/-- `x ↦ 0, y ↦ E₀₁, z ↦ E₁₂`. -/
def gB : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2) := ![0, m3_01, m3_12]
/-- `x ↦ E₁₂, y ↦ 0, z ↦ E₀₁`. -/
def gC : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2) := ![m3_12, 0, m3_01]
/-- `x ↦ E₀₁, y ↦ E₂₃, z ↦ E₁₂`. -/
def gD : Fin 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) := ![m4_01, m4_23, m4_12]
/-- `x ↦ E₂₃, y ↦ E₁₂, z ↦ E₀₁`. -/
def gE : Fin 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) := ![m4_23, m4_12, m4_01]
/-- `x ↦ E₁₂, y ↦ E₀₁, z ↦ E₂₃`. -/
def gF : Fin 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) := ![m4_12, m4_01, m4_23]

theorem exists_psiA : ∃ ψ : R_24 →ₐ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2), ∀ i, ψ (gen i) = gA i :=
  exists_lift (g := gA) (by decide) (by decide) (by decide) (by decide)

theorem exists_psiB : ∃ ψ : R_24 →ₐ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2), ∀ i, ψ (gen i) = gB i :=
  exists_lift (g := gB) (by decide) (by decide) (by decide) (by decide)

theorem exists_psiC : ∃ ψ : R_24 →ₐ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2), ∀ i, ψ (gen i) = gC i :=
  exists_lift (g := gC) (by decide) (by decide) (by decide) (by decide)

theorem exists_psiD : ∃ ψ : R_24 →ₐ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2), ∀ i, ψ (gen i) = gD i :=
  exists_lift (g := gD) (by decide) (by decide) (by decide) (by decide)

theorem exists_psiE : ∃ ψ : R_24 →ₐ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2), ∀ i, ψ (gen i) = gE i :=
  exists_lift (g := gE) (by decide) (by decide) (by decide) (by decide)

theorem exists_psiF : ∃ ψ : R_24 →ₐ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2), ∀ i, ψ (gen i) = gF i :=
  exists_lift (g := gF) (by decide) (by decide) (by decide) (by decide)

/-- The image of `lc v` under the rep `gA`. -/
theorem matA (v : Fin 13 → ZMod 2) :
    ∑ i, v i • monoOf gA i = !![v 0, v 1, v 4; 0, v 0, v 2; 0, 0, v 0] := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, monoOf, gA, m3_01, m3_12,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.zero_apply,
      Fin.reduceFinMk, Fin.reduceSucc, Matrix.cons_val, Matrix.cons_val_succ, Matrix.of_apply,
      Matrix.one_apply, Fin.reduceEq, reduceIte,
      smul_eq_mul, mul_zero, zero_mul, mul_one, add_zero, zero_add]

theorem matB (v : Fin 13 → ZMod 2) :
    ∑ i, v i • monoOf gB i = !![v 0, v 2, v 6; 0, v 0, v 3; 0, 0, v 0] := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, monoOf, gB, m3_01, m3_12,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.zero_apply,
      Fin.reduceFinMk, Fin.reduceSucc, Matrix.cons_val, Matrix.cons_val_succ, Matrix.of_apply,
      Matrix.one_apply, Fin.reduceEq, reduceIte,
      smul_eq_mul, mul_zero, zero_mul, mul_one, add_zero, zero_add]

theorem matC (v : Fin 13 → ZMod 2) :
    ∑ i, v i • monoOf gC i = !![v 0, v 3, v 8; 0, v 0, v 1; 0, 0, v 0] := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, monoOf, gC, m3_01, m3_12,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.zero_apply,
      Fin.reduceFinMk, Fin.reduceSucc, Matrix.cons_val, Matrix.cons_val_succ, Matrix.of_apply,
      Matrix.one_apply, Fin.reduceEq, reduceIte,
      smul_eq_mul, mul_zero, zero_mul, mul_one, add_zero, zero_add]

theorem matD (v : Fin 13 → ZMod 2) :
    ∑ i, v i • monoOf gD i
      = !![v 0, v 1, v 9, v 10; 0, v 0, v 3, v 7; 0, 0, v 0, v 2; 0, 0, 0, v 0] := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, monoOf, gD, m4_01, m4_12, m4_23,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.reduceFinMk, Fin.reduceSucc, Matrix.cons_val, Matrix.cons_val_succ, Matrix.of_apply,
      Matrix.one_apply, Fin.reduceEq, reduceIte,
      smul_eq_mul, mul_zero, zero_mul, mul_one, add_zero, zero_add]

theorem matE (v : Fin 13 → ZMod 2) :
    ∑ i, v i • monoOf gE i
      = !![v 0, v 3, v 7, v 12; 0, v 0, v 2, v 5; 0, 0, v 0, v 1; 0, 0, 0, v 0] := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, monoOf, gE, m4_01, m4_12, m4_23,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.reduceFinMk, Fin.reduceSucc, Matrix.cons_val, Matrix.cons_val_succ, Matrix.of_apply,
      Matrix.one_apply, Fin.reduceEq, reduceIte,
      smul_eq_mul, mul_zero, zero_mul, mul_one, add_zero, zero_add]

theorem matF (v : Fin 13 → ZMod 2) :
    ∑ i, v i • monoOf gF i
      = !![v 0, v 2, v 5, v 11; 0, v 0, v 1, v 9; 0, 0, v 0, v 3; 0, 0, 0, v 0] := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, monoOf, gF, m4_01, m4_12, m4_23,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.reduceFinMk, Fin.reduceSucc, Matrix.cons_val, Matrix.cons_val_succ, Matrix.of_apply,
      Matrix.one_apply, Fin.reduceEq, reduceIte,
      smul_eq_mul, mul_zero, zero_mul, mul_one, add_zero, zero_add]

/-! ### Linear independence -/

theorem lc_injective : Function.Injective lc := by
  have key : ∀ v : Fin 13 → ZMod 2, lc v = 0 → v = 0 := by
    intro v hv
    obtain ⟨ψA, hA⟩ := exists_psiA
    obtain ⟨ψB, hB⟩ := exists_psiB
    obtain ⟨ψC, hC⟩ := exists_psiC
    obtain ⟨ψD, hD⟩ := exists_psiD
    obtain ⟨ψE, hE⟩ := exists_psiE
    obtain ⟨ψF, hF⟩ := exists_psiF
    have eA : (!![v 0, v 1, v 4; 0, v 0, v 2; 0, 0, v 0]
        : Matrix (Fin 3) (Fin 3) (ZMod 2)) = 0 := by
      rw [← matA v, ← map_lc ψA gA hA, hv, map_zero]
    have eB : (!![v 0, v 2, v 6; 0, v 0, v 3; 0, 0, v 0]
        : Matrix (Fin 3) (Fin 3) (ZMod 2)) = 0 := by
      rw [← matB v, ← map_lc ψB gB hB, hv, map_zero]
    have eC : (!![v 0, v 3, v 8; 0, v 0, v 1; 0, 0, v 0]
        : Matrix (Fin 3) (Fin 3) (ZMod 2)) = 0 := by
      rw [← matC v, ← map_lc ψC gC hC, hv, map_zero]
    have eD : (!![v 0, v 1, v 9, v 10; 0, v 0, v 3, v 7; 0, 0, v 0, v 2; 0, 0, 0, v 0]
        : Matrix (Fin 4) (Fin 4) (ZMod 2)) = 0 := by
      rw [← matD v, ← map_lc ψD gD hD, hv, map_zero]
    have eE : (!![v 0, v 3, v 7, v 12; 0, v 0, v 2, v 5; 0, 0, v 0, v 1; 0, 0, 0, v 0]
        : Matrix (Fin 4) (Fin 4) (ZMod 2)) = 0 := by
      rw [← matE v, ← map_lc ψE gE hE, hv, map_zero]
    have eF : (!![v 0, v 2, v 5, v 11; 0, v 0, v 1, v 9; 0, 0, v 0, v 3; 0, 0, 0, v 0]
        : Matrix (Fin 4) (Fin 4) (ZMod 2)) = 0 := by
      rw [← matF v, ← map_lc ψF gF hF, hv, map_zero]
    have c0 : v 0 = 0 := by simpa using congrArg (fun M => M 0 0) eA
    have c1 : v 1 = 0 := by simpa using congrArg (fun M => M 0 1) eA
    have c2 : v 2 = 0 := by simpa using congrArg (fun M => M 1 2) eA
    have c4 : v 4 = 0 := by simpa using congrArg (fun M => M 0 2) eA
    have c3 : v 3 = 0 := by simpa using congrArg (fun M => M 1 2) eB
    have c6 : v 6 = 0 := by simpa using congrArg (fun M => M 0 2) eB
    have c8 : v 8 = 0 := by simpa using congrArg (fun M => M 0 2) eC
    have c9 : v 9 = 0 := by simpa using congrArg (fun M => M 0 2) eD
    have c7 : v 7 = 0 := by simpa using congrArg (fun M => M 1 3) eD
    have c10 : v 10 = 0 := by simpa using congrArg (fun M => M 0 3) eD
    have c5 : v 5 = 0 := by simpa using congrArg (fun M => M 1 3) eE
    have c12 : v 12 = 0 := by simpa using congrArg (fun M => M 0 3) eE
    have c11 : v 11 = 0 := by simpa using congrArg (fun M => M 0 3) eF
    funext i
    fin_cases i <;> assumption
  intro u w h
  have : lc (u - w) = 0 := by
    have : lc (u - w) = lc u - lc w := by
      simp [lc, sub_smul, Finset.sum_sub_distrib]
    rw [this, h, sub_self]
  have := key _ this
  have := sub_eq_zero.mp this
  exact this

theorem lc_bijective : Function.Bijective lc := ⟨lc_injective, lc_surjective⟩

/-- The `13` words `1, x, y, z, xy, yx, yz, zy, zx, xz, xzy, yxz, zyx` are an `𝔽₂`-basis of
`R_24`; DART's note "`13` dimensional `F` algebra". -/
noncomputable def basisEquiv : (Fin 13 → ZMod 2) ≃ R_24 := Equiv.ofBijective lc lc_bijective

end R_24

end DartLean
