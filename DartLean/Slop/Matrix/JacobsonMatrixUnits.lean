module

public import DartLean.Slop.PI.AbstractMatrixUnitPI
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace DartLean

namespace JacobsonMU

/-! # Growing systems of matrix units (Jacobson, *Structure of Rings*, Ch. X §11)

N. Jacobson, *Structure of Rings*, rev. ed., AMS Colloquium Publications 37 (1964), Ch. X §11,
Theorems 1–3 (pp. 237–239), specialised to what is needed for exchange PI rings.

A **system of matrix units of size `ι`** is recorded by its "first column and row": a nonzero
idempotent `h` and elements `c i ∈ S h`, `r i ∈ h S` with `r i * c j = δᵢⱼ h`; the matrix units
themselves are `c i * r j`, with sum of diagonal `u = ∑ c i * r i`.

Throughout, `S` is assumed to be an **I-ring in the strong form** `hI`: every nonzero `x` has a
nonzero idempotent `x * t` in `x S` (true in an exchange ring with zero Jacobson radical).
Under `hI`:

* `ext_nil` (Jacobson Thm 2(1)): a nonzero square-zero element of `h S h` doubles the system;
* `ext_central` (Jacobson Thm 2(2)): if `u` is not central, the system grows by one;
* so a system of maximal size (it exists once sizes are bounded, `exists_bound` from a monic
  polynomial identity via `P51.not_P_51_of_matrixUnitSystems`) has `u` central and `h S h`
  without square-zero elements (Jacobson Thm 3, without primitive ideals); if `S` is
  indecomposable then `u = 1`, `h S h` is a division ring, and `S` is semisimple
  (`isSemisimpleRing_of_bound`).
-/

universe u

variable {S : Type u} [Ring S]

theorem mul_rel {a b c : S} (H : a * b = c) (x : S) : x * a * b = x * c := by
  rw [mul_assoc, H]

/-- A system of matrix units indexed by `ι`, recorded by its first column `c` and row `r`. -/
structure Sys (S : Type u) [Ring S] (ι : Type) [DecidableEq ι] where
  h : S
  c : ι → S
  r : ι → S
  h_idem : h * h = h
  h_ne : h ≠ 0
  c_h : ∀ i, c i * h = c i
  h_r : ∀ i, h * r i = r i
  r_c : ∀ i j, r i * c j = if i = j then h else 0

namespace Sys

variable {ι : Type} [DecidableEq ι] (σ : Sys S ι)

theorem r_c_self (i : ι) : σ.r i * σ.c i = σ.h := by rw [σ.r_c, ite_eq_left rfl]

theorem r_c_ne {i j : ι} (hij : i ≠ j) : σ.r i * σ.c j = 0 := by rw [σ.r_c, ite_eq_right hij]

/-- The sum of the diagonal matrix units. -/
noncomputable def u [Fintype ι] : S := ∑ i, σ.c i * σ.r i

theorem u_c [Fintype ι] (j : ι) : σ.u * σ.c j = σ.c j := by
  rw [u, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [mul_assoc, σ.r_c_self, σ.c_h]
  · intro i _ hij; rw [mul_assoc, σ.r_c_ne hij, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem r_u [Fintype ι] (j : ι) : σ.r j * σ.u = σ.r j := by
  rw [u, Finset.mul_sum, Finset.sum_eq_single j]
  · rw [← mul_assoc, σ.r_c_self, σ.h_r]
  · intro i _ hij; rw [← mul_assoc, σ.r_c_ne (Ne.symm hij), zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem u_idem [Fintype ι] : σ.u * σ.u = σ.u := by
  change (∑ i, σ.c i * σ.r i) * σ.u = σ.u
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, σ.r_u]

/-- Reindexing a system along an equivalence. -/
def reindex {κ : Type} [DecidableEq κ] (e : ι ≃ κ) : Sys S κ where
  h := σ.h
  c := σ.c ∘ e.symm
  r := σ.r ∘ e.symm
  h_idem := σ.h_idem
  h_ne := σ.h_ne
  c_h i := σ.c_h _
  h_r i := σ.h_r _
  r_c i j := by
    simp only [Function.comp_apply, σ.r_c, e.symm.injective.eq_iff]

end Sys

/-! ## Bounded size from a polynomial identity -/

/-- **A monic polynomial identity bounds the size of matrix-unit systems.**  If `R` is PI and
`φ : R →+* S` is surjective, there is `N` with every system of matrix units of `S` of size
`≤ N` (a system of size `N + 1` would feed `P51.not_P_51_of_matrixUnitSystems`). -/
theorem exists_bound {R : Type*} [Ring R] (hR : P_51 R) (φ : R →+* S)
    (hφ : Function.Surjective φ) :
    ∃ N : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Sys S ι → Fintype.card ι ≤ N := by
  by_contra hcon
  push Not at hcon
  refine AbstractMatrixUnits.not_P_51_of_matrixUnitSystems φ (fun N => ?_) hR
  obtain ⟨ι, _, _, σ, hN⟩ := hcon N
  set k := Fintype.card ι
  let σ' : Sys S (Fin k) := σ.reindex (Fintype.equivFin ι)
  let E : ℕ → ℕ → S := fun a b =>
    if h : a < k ∧ b < k then σ'.c ⟨a, h.1⟩ * σ'.r ⟨b, h.2⟩ else 0
  refine ⟨E, ?_, fun j => hφ _, ?_⟩
  · intro i j k' l hij hjN hkl hlN
    have hi : i < k := by omega
    have hj : j < k := by omega
    have hk : k' < k := by omega
    have hl : l < k := by omega
    simp only [E, dite_eq_left (And.intro hi hj), dite_eq_left (And.intro hk hl), dite_eq_left (And.intro hi hl)]
    rw [mul_assoc, ← mul_assoc (σ'.r _), σ'.r_c]
    by_cases hjk : j = k'
    · subst hjk; rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_assoc, σ'.c_h]
    · rw [ite_eq_right (fun h => hjk (Fin.mk.inj_iff.mp h)), ite_eq_right hjk, zero_mul, mul_zero]
  · have h0 : 0 < k := by omega
    have hN' : N < k := hN
    simp only [E, dite_eq_left (And.intro h0 hN')]
    intro hzero
    apply σ'.h_ne
    have := congrArg (fun z => σ'.r ⟨0, h0⟩ * z * σ'.c ⟨N, hN'⟩) hzero
    simp only [mul_zero, zero_mul] at this
    rw [← this, ← mul_assoc, σ'.r_c_self, mul_assoc, σ'.r_c_self, σ'.h_idem]

/-! ## Consequences of the strong I-ring property -/

section IRing

variable (hI : ∀ x : S, x ≠ 0 → ∃ t, IsIdempotentElem (x * t) ∧ x * t ≠ 0)
include hI

/-- Semiprimeness: `x ≠ 0 ⟹ x S x ≠ 0`. -/
theorem exists_mul_mul_ne_zero {x : S} (hx : x ≠ 0) : ∃ t, x * t * x ≠ 0 := by
  obtain ⟨t, hid, hne⟩ := hI x hx
  refine ⟨t, fun h0 => hne ?_⟩
  rw [← hid.eq, ← mul_assoc, h0, zero_mul]

/-- The I-ring property inside a corner `h S h`. -/
theorem corner_idem {h w : S} (hh : h * h = h) (hw1 : h * w = w) (hw2 : w * h = w)
    (hw0 : w ≠ 0) :
    ∃ t, h * t = t ∧ t * h = t ∧ w * t * (w * t) = w * t ∧ w * t ≠ 0 := by
  obtain ⟨t0, hid, hne⟩ := hI w hw0
  have hid' : w * t0 * (w * t0) = w * t0 := hid.eq
  have hg : h * (w * t0) = w * t0 := by rw [← mul_assoc, hw1]
  have hwt : w * (h * t0 * h) = w * t0 * h := by
    rw [← mul_assoc, ← mul_assoc, hw2]
  refine ⟨h * t0 * h, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, hh]
  · rw [mul_assoc, hh]
  · rw [hwt]
    calc w * t0 * h * (w * t0 * h) = w * t0 * (h * (w * t0)) * h := by simp only [mul_assoc]
      _ = w * t0 * h := by rw [hg, hid']
  · rw [hwt]
    intro h0
    apply hne
    calc w * t0 = w * t0 * (w * t0) := hid'.symm
      _ = w * t0 * (h * (w * t0)) := by rw [hg]
      _ = w * t0 * h * (w * t0) := by simp only [mul_assoc]
      _ = 0 := by rw [h0, zero_mul]

variable {ι : Type} [DecidableEq ι]

/-- **Jacobson Thm 2(1).**  A nonzero square-zero element of the corner `h S h` turns a system
of size `ι` into one of size `ι × Fin 2`. -/
theorem ext_nil (σ : Sys S ι) {a : S} (ha1 : σ.h * a = a) (ha2 : a * σ.h = a) (haa : a * a = 0)
    (ha0 : a ≠ 0) : Nonempty (Sys S (ι × Fin 2)) := by
  obtain ⟨b, hb1, hb2, hab, hab0⟩ := corner_idem hI σ.h_idem ha1 ha2 ha0
  set h := σ.h
  obtain ⟨E, hEdef⟩ : ∃ E, E = a * b := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = b * E := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A, A = E * a := ⟨_, rfl⟩
  have hEE : E * E = E := by rw [hEdef]; exact hab
  replace hab0 : E ≠ 0 := by rw [hEdef]; exact hab0
  have hEh : E * h = E := by rw [hEdef, mul_assoc, hb2]
  have hAh : A * h = A := by rw [hAdef, mul_assoc, ha2]
  have hhE : h * E = E := by rw [hEdef, ← mul_assoc, ha1]
  have hhB : h * B = B := by rw [hBdef, ← mul_assoc, hb1]
  have hAE : A * E = 0 := by
    rw [hAdef, hEdef, mul_assoc, ← mul_assoc a a, haa, zero_mul, mul_zero]
  have hAB : A * B = E := by
    rw [hAdef, hBdef, mul_assoc, ← mul_assoc a b, ← hEdef, ← mul_assoc, hEE, hEE]
  have hBE : B * E = B := by rw [hBdef, mul_assoc, hEE]
  have hEA : E * A = A := by rw [hAdef, ← mul_assoc, hEE]
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = B - E * B := ⟨_, rfl⟩
  have hhC1 : h * C1 = C1 := by rw [hC1, mul_sub, ← mul_assoc, hhB, hhE]
  have hEC1 : E * C1 = 0 := by rw [hC1, mul_sub, ← mul_assoc, hEE, sub_self]
  have hAC1 : A * C1 = E := by rw [hC1, mul_sub, ← mul_assoc, hAE, zero_mul, sub_zero, hAB]
  have hC1E : C1 * E = C1 := by rw [hC1, sub_mul, hBE, mul_assoc, hBE]
  let D : Fin 2 → S := ![E, A]
  let C : Fin 2 → S := ![E, C1]
  have hDh : ∀ k, D k * h = D k := by
    intro k; fin_cases k
    · exact hEh
    · exact hAh
  have hhC : ∀ k, h * C k = C k := by
    intro k; fin_cases k
    · exact hhE
    · exact hhC1
  have hDC : ∀ k l, D k * C l = if k = l then E else 0 := by
    intro k l; fin_cases k <;> fin_cases l
    · exact hEE
    · exact hEC1
    · exact hAE
    · exact hAC1
  have hCE : ∀ k, C k * E = C k := by
    intro k; fin_cases k
    · exact hEE
    · exact hC1E
  have hED : ∀ k, E * D k = D k := by
    intro k; fin_cases k
    · exact hEE
    · exact hEA
  refine ⟨⟨E, fun p => σ.c p.1 * C p.2, fun p => D p.2 * σ.r p.1, hEE, hab0,
    fun p => by simp only [mul_assoc, hCE], fun p => by simp only [← mul_assoc, hED],
    fun p q => ?_⟩⟩
  obtain ⟨i, k⟩ := p
  obtain ⟨j, l⟩ := q
  calc D k * σ.r i * (σ.c j * C l) = D k * (σ.r i * σ.c j) * C l := by simp only [mul_assoc]
    _ = _ := by
      rw [σ.r_c]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, hDh, hDC]
        by_cases hkl : k = l
        · subst hkl; simp
        · rw [ite_eq_right hkl, ite_eq_right (fun h => hkl (Prod.mk.inj h).2)]
      · rw [ite_eq_right hij, mul_zero, zero_mul, ite_eq_right (fun h => hij (Prod.mk.inj h).1)]

/-- **Jacobson Thm 2(2).**  If the diagonal sum `u` is not central, a system of size `ι` grows to
one of size `Option ι`. -/
theorem ext_central [Fintype ι] (σ : Sys S ι) {s : S} (hs : σ.u * s ≠ s * σ.u) :
    Nonempty (Sys S (Option ι)) := by
  obtain ⟨u, hudef⟩ : ∃ u, u = σ.u := ⟨_, rfl⟩
  set h := σ.h
  have huu : u * u = u := by rw [hudef]; exact σ.u_idem
  rw [← hudef] at hs
  have hu1 : u * (1 - u) = 0 := by rw [mul_sub, mul_one, huu, sub_self]
  have h1u : (1 - u) * u = 0 := by rw [sub_mul, one_mul, huu, sub_self]
  -- Step 1: `u S (1 - u) ≠ 0`.
  have step1 : ∃ s', u * s' * (1 - u) ≠ 0 := by
    by_cases h1 : u * s * (1 - u) = 0
    · have h2 : (1 - u) * s * u ≠ 0 := by
        intro h2; apply hs
        have e : u * s - s * u = u * s * (1 - u) - (1 - u) * s * u := by noncomm_ring
        rw [← sub_eq_zero, e, h1, h2, sub_zero]
      obtain ⟨t, ht⟩ := exists_mul_mul_ne_zero hI h2
      refine ⟨t, fun h0 => ht ?_⟩
      calc (1 - u) * s * u * t * ((1 - u) * s * u)
          = (1 - u) * s * (u * t * (1 - u)) * s * u := by simp only [mul_assoc]
        _ = 0 := by rw [h0]; simp
    · exact ⟨s, h1⟩
  obtain ⟨s', hs'⟩ := step1
  -- Step 2: a nonzero `y ∈ h S (1 - u)`.
  have step2 : ∃ i, σ.r i * s' * (1 - u) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hs'
    calc u * s' * (1 - u) = (∑ i, σ.c i * σ.r i) * s' * (1 - u) := by nth_rw 1 [hudef]; rfl
      _ = ∑ i, σ.c i * (σ.r i * s' * (1 - u)) := by
          rw [Finset.sum_mul, Finset.sum_mul]; simp only [mul_assoc]
      _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hcon i, mul_zero]
  obtain ⟨i0, hy0⟩ := step2
  obtain ⟨y, hydef⟩ : ∃ y, y = σ.r i0 * s' * (1 - u) := ⟨_, rfl⟩
  replace hy0 : y ≠ 0 := by rw [hydef]; exact hy0
  have hhy : h * y = y := by rw [hydef, ← mul_assoc, ← mul_assoc, σ.h_r]
  have hy1u : y * (1 - u) = y := by
    rw [hydef, mul_assoc, show (1 - u) * (1 - u) = 1 - u by rw [sub_mul, one_mul, hu1, sub_zero]]
  have hyu : y * u = 0 := by rw [← hy1u, mul_assoc, h1u, mul_zero]
  -- Step 3: `z0 ∈ (1 - u) S h` with `y z0 ≠ 0`.
  obtain ⟨t, ht⟩ := exists_mul_mul_ne_zero hI hy0
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = (1 - u) * t * h := ⟨_, rfl⟩
  have hyz0 : y * z0 ≠ 0 := by
    have e : y * z0 * y = y * t * y := by
      calc y * z0 * y = y * (1 - u) * t * (h * y) := by rw [hz0]; simp only [mul_assoc]
        _ = y * t * y := by rw [hy1u, hhy]
    intro h0; apply ht
    rw [← e, h0, zero_mul]
  have hz0h : z0 * h = z0 := by rw [hz0, mul_assoc, σ.h_idem]
  have huz0 : u * z0 = 0 := by rw [hz0, ← mul_assoc, ← mul_assoc, hu1, zero_mul, zero_mul]
  have hw1 : h * (y * z0) = y * z0 := by rw [← mul_assoc, hhy]
  have hw2 : y * z0 * h = y * z0 := by rw [mul_assoc, hz0h]
  obtain ⟨t', ht'1, ht'2, hH, hH0⟩ := corner_idem hI σ.h_idem hw1 hw2 hyz0
  obtain ⟨z, hzdef⟩ : ∃ z, z = z0 * t' := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H, H = y * z := ⟨_, rfl⟩
  have hHH : H * H = H := by rw [hHdef, hzdef, ← mul_assoc y z0 t']; exact hH
  have hH0' : H ≠ 0 := by rw [hHdef, hzdef, ← mul_assoc]; exact hH0
  have hhH : h * H = H := by rw [hHdef, ← mul_assoc, hhy]
  have hHh : H * h = H := by rw [hHdef, hzdef, mul_assoc, mul_assoc, ht'2]
  have huz : u * z = 0 := by rw [hzdef, ← mul_assoc, huz0, zero_mul]
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 = H * y := ⟨_, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ z1, z1 = z * H := ⟨_, rfl⟩
  have hy1z1 : y1 * z1 = H := by
    rw [hy1, hz1, mul_assoc, ← mul_assoc y z, ← hHdef, hHH, hHH]
  have hy1u : y1 * u = 0 := by rw [hy1, mul_assoc, hyu, mul_zero]
  have huz1 : u * z1 = 0 := by rw [hz1, ← mul_assoc, huz, zero_mul]
  refine ⟨⟨H, fun p => Option.elim p z1 (fun i => σ.c i * H),
    fun p => Option.elim p y1 (fun i => H * σ.r i), hHH, hH0', fun p => ?_, fun p => ?_,
    fun p q => ?_⟩⟩
  · cases p with
    | none => simp only [Option.elim_none]; rw [hz1, mul_assoc, hHH]
    | some i => simp only [Option.elim_some]; rw [mul_assoc, hHH]
  · cases p with
    | none => simp only [Option.elim_none]; rw [hy1, ← mul_assoc, hHH]
    | some i => simp only [Option.elim_some]; rw [← mul_assoc, hHH]
  · cases p with
    | none =>
      cases q with
      | none => simp only [Option.elim_none]; exact hy1z1
      | some j =>
        simp only [Option.elim_none, Option.elim_some, reduceCtorEq, ite_false]
        rw [← σ.u_c j, ← mul_assoc, ← mul_assoc, ← hudef, hy1u, zero_mul, zero_mul]
    | some i =>
      cases q with
      | none =>
        simp only [Option.elim_none, Option.elim_some, reduceCtorEq, ite_false]
        rw [← σ.r_u i, mul_assoc, mul_assoc, ← hudef, huz1, mul_zero, mul_zero]
      | some j =>
        simp only [Option.elim_some, Option.some.injEq]
        calc H * σ.r i * (σ.c j * H) = H * (σ.r i * σ.c j) * H := by simp only [mul_assoc]
          _ = _ := by
            rw [σ.r_c]
            by_cases hij : i = j
            · rw [ite_eq_left hij, ite_eq_left hij, hHh, hHH]
            · rw [ite_eq_right hij, ite_eq_right hij, mul_zero, zero_mul]

end IRing

/-! ## A maximal system: Jacobson Thm 3 without primitive ideals -/

/-- In a corner `h S h` without nonzero square-zero elements, idempotents are central in the
corner. -/
theorem corner_idem_comm {h g x : S} (hsq : ∀ a, h * a = a → a * h = a → a * a = 0 → a = 0)
    (hgg : g * g = g) (hg1 : h * g = g) (hg2 : g * h = g) (hx1 : h * x = x) (hx2 : x * h = x) :
    g * x = x * g := by
  have k1 : g * x - g * x * g = 0 := by
    refine hsq _ ?_ ?_ ?_
    · rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, hg1]
    · rw [sub_mul, mul_assoc, hx2, mul_assoc, hg2]
    · have e : (g * x - g * x * g) * (g * x - g * x * g)
          = g * x * (g - g * g) * x - g * x * (g - g * g) * x * g := by noncomm_ring
      rw [e, hgg, sub_self]; simp
  have k2 : x * g - g * x * g = 0 := by
    refine hsq _ ?_ ?_ ?_
    · rw [mul_sub, ← mul_assoc, hx1, ← mul_assoc, ← mul_assoc, hg1]
    · rw [sub_mul, mul_assoc, hg2, mul_assoc, hg2]
    · have e : (x * g - g * x * g) * (x * g - g * x * g)
          = x * (g - g * g) * x * g - g * x * (g - g * g) * x * g := by noncomm_ring
      rw [e, hgg, sub_self]; simp
  rw [sub_eq_zero.mp k1, sub_eq_zero.mp k2]

section Maximal

variable {ι : Type} [DecidableEq ι] [Fintype ι] (σ : Sys S ι)

/-- If `u = 1`, `S` is indecomposable and `h S h` has no nonzero square-zero element, the only
idempotents of `h S h` are `0` and `h`. -/
theorem corner_idem_trivial (hu : σ.u = 1)
    (hind : ∀ e : S, IsIdempotentElem e → (∀ s, e * s = s * e) → e = 0 ∨ e = 1)
    (hsq : ∀ a, σ.h * a = a → a * σ.h = a → a * a = 0 → a = 0)
    {g : S} (hgg : g * g = g) (hg1 : σ.h * g = g) (hg2 : g * σ.h = g) (i0 : ι) :
    g = 0 ∨ g = σ.h := by
  set G : S := ∑ i, σ.c i * g * σ.r i with hG
  have hrG : ∀ j, σ.r j * G = g * σ.r j := by
    intro j
    rw [hG, Finset.mul_sum, Finset.sum_eq_single j]
    · rw [← mul_assoc, ← mul_assoc, σ.r_c_self, hg1]
    · intro i _ hij; rw [← mul_assoc, ← mul_assoc, σ.r_c_ne (Ne.symm hij), zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hGc : ∀ j, G * σ.c j = σ.c j * g := by
    intro j
    rw [hG, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [mul_assoc, σ.r_c_self, mul_assoc, hg2]
    · intro i _ hij; rw [mul_assoc, σ.r_c_ne hij, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hGG : IsIdempotentElem G := by
    change G * G = G
    conv_lhs => rw [hG]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, hrG, ← mul_assoc, mul_assoc (σ.c i), hgg]
  have hcorner : ∀ (i j : ι) (s : S), g * (σ.r i * s * σ.c j) = σ.r i * s * σ.c j * g := by
    intro i j s
    refine corner_idem_comm hsq hgg hg1 hg2 ?_ ?_
    · rw [← mul_assoc, ← mul_assoc, σ.h_r]
    · rw [mul_assoc, σ.c_h]
  have hGcent : ∀ s, G * s = s * G := by
    intro s
    have e1 : G * s = ∑ i, ∑ j, σ.c i * (g * (σ.r i * s * σ.c j)) * σ.r j := by
      calc G * s = (∑ i, σ.c i * g * σ.r i * s) * σ.u := by rw [hu, mul_one, hG, Finset.sum_mul]
        _ = _ := by
          rw [Sys.u, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [mul_assoc]
    have e2 : s * G = ∑ i, ∑ j, σ.c i * (σ.r i * s * σ.c j * g) * σ.r j := by
      calc s * G = (∑ i, σ.c i * σ.r i * s) * G := by
            rw [← Finset.sum_mul, ← Sys.u, hu, one_mul]
        _ = _ := by
          rw [hG, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [mul_assoc]
    rw [e1, e2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hcorner]
  have hgG : g = σ.r i0 * G * σ.c i0 := by
    rw [mul_assoc, hGc, ← mul_assoc, σ.r_c_self, hg1]
  rcases hind G hGG hGcent with h0 | h1
  · left; rw [hgG, h0, mul_zero, zero_mul]
  · right; rw [hgG, h1, mul_one, σ.r_c_self]

omit [Fintype ι] in
/-- Nonzero elements of the corner are invertible in the corner. -/
theorem corner_inv (hI : ∀ x : S, x ≠ 0 → ∃ t, IsIdempotentElem (x * t) ∧ x * t ≠ 0)
    (htriv : ∀ g, g * g = g → σ.h * g = g → g * σ.h = g → g = 0 ∨ g = σ.h)
    {w : S} (hw1 : σ.h * w = w) (hw2 : w * σ.h = w) (hw0 : w ≠ 0) :
    ∃ t, σ.h * t = t ∧ t * w = σ.h := by
  obtain ⟨t, ht1, ht2, hid, hne⟩ := corner_idem hI σ.h_idem hw1 hw2 hw0
  have hwt : w * t = σ.h := by
    rcases htriv (w * t) hid (by rw [← mul_assoc, hw1]) (by rw [mul_assoc, ht2]) with h0 | h1
    · exact absurd h0 hne
    · exact h1
  refine ⟨t, ht1, ?_⟩
  have hid2 : t * w * (t * w) = t * w := by
    rw [mul_assoc, ← mul_assoc w, hwt, ← mul_assoc, ht2]
  rcases htriv (t * w) hid2 (by rw [← mul_assoc, ht1]) (by rw [mul_assoc, hw2]) with h0 | h1
  · exfalso; apply hw0
    rw [← hw1, ← hwt, mul_assoc, h0, mul_zero]
  · exact h1

/-- With `u = 1` and a division-ring corner, `S` is semisimple: each `S (c i r i)` is a simple
left ideal and they sum to `S`. -/
theorem isSemisimpleRing_of_sys (hu : σ.u = 1)
    (hinv : ∀ w, σ.h * w = w → w * σ.h = w → w ≠ 0 → ∃ t, σ.h * t = t ∧ t * w = σ.h) :
    IsSemisimpleRing S := by
  have hgen : ∀ i (x : S), x ∈ Submodule.span S {σ.c i * σ.r i} → x ≠ 0 →
      ∃ a : S, a * x = σ.c i * σ.r i := by
    intro i x hx hx0
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp only [smul_eq_mul] at hx0 ⊢
    set x := s * (σ.c i * σ.r i) with hxdef
    have hxe : x * σ.c i * σ.r i = x := by
      rw [hxdef]; simp only [mul_assoc]
      rw [← mul_assoc (σ.r i) (σ.c i), σ.r_c_self, σ.h_r]
    have hxc : x * σ.c i ≠ 0 := by
      intro h0; apply hx0; rw [← hxe, h0, zero_mul]
    have hj : ∃ j, σ.r j * x * σ.c i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hxc
      calc x * σ.c i = σ.u * (x * σ.c i) := by rw [hu, one_mul]
        _ = ∑ j, σ.c j * (σ.r j * x * σ.c i) := by
          rw [Sys.u, Finset.sum_mul]; simp only [mul_assoc]
        _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hcon j, mul_zero]
    obtain ⟨j, hj⟩ := hj
    obtain ⟨t, ht1, ht⟩ := hinv (σ.r j * x * σ.c i)
      (by rw [← mul_assoc, ← mul_assoc, σ.h_r]) (by rw [mul_assoc, σ.c_h]) hj
    refine ⟨σ.c i * t * σ.r j, ?_⟩
    calc σ.c i * t * σ.r j * x = σ.c i * t * σ.r j * (x * σ.c i * σ.r i) := by rw [hxe]
      _ = σ.c i * (t * (σ.r j * x * σ.c i)) * σ.r i := by simp only [mul_assoc]
      _ = σ.c i * σ.r i := by rw [ht, mul_assoc, σ.h_r]
  have hatom : ∀ i, IsAtom (Submodule.span S {σ.c i * σ.r i}) := by
    intro i
    refine ⟨?_, fun b hb => ?_⟩
    · intro h0
      have hmem : σ.c i * σ.r i ∈ Submodule.span S {σ.c i * σ.r i} :=
        Submodule.mem_span_singleton_self _
      rw [h0, Submodule.mem_bot] at hmem
      apply σ.h_ne
      calc σ.h = σ.r i * (σ.c i * σ.r i) * σ.c i := by
            rw [← mul_assoc, σ.r_c_self, mul_assoc, σ.r_c_self, σ.h_idem]
        _ = 0 := by rw [hmem, mul_zero, zero_mul]
    · by_contra hb0
      obtain ⟨x, hxb, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb0
      obtain ⟨a, ha⟩ := hgen i x (hb.le hxb) hx0
      have : σ.c i * σ.r i ∈ b := by rw [← ha]; exact b.smul_mem a hxb
      exact hb.not_ge ((Submodule.span_singleton_le_iff_mem _ _).mpr this)
  refine IsSemisimpleModule.of_sSup_simples_eq_top (eq_top_iff.mpr fun x _ => ?_)
  have hx : x = x * σ.u := by rw [hu, mul_one]
  rw [hx, Sys.u, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine (le_sSup ?_ : Submodule.span S {σ.c i * σ.r i} ≤ _) ?_
  · exact (isSimpleModule_iff_isAtom).mpr (hatom i)
  · exact Submodule.smul_mem _ x (Submodule.mem_span_singleton_self _)

end Maximal

/-- **Jacobson, *Structure of Rings*, Ch. X Thm 3 (p. 239), for bounded matrix-unit systems.**
A nontrivial indecomposable ring with the strong I-ring property `hI` in which systems of matrix
units have bounded size is semisimple (indeed simple Artinian). -/
theorem isSemisimpleRing_of_bound [Nontrivial S]
    (hI : ∀ x : S, x ≠ 0 → ∃ t, IsIdempotentElem (x * t) ∧ x * t ≠ 0)
    (hind : ∀ e : S, IsIdempotentElem e → (∀ s, e * s = s * e) → e = 0 ∨ e = 1)
    (hb : ∃ N, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Sys S ι → Fintype.card ι ≤ N) :
    IsSemisimpleRing S := by
  classical
  obtain ⟨N, hN⟩ := hb
  let P : ℕ → Prop := fun k => Nonempty (Sys S (Fin k))
  have hP1 : P 1 := ⟨⟨1, fun _ => 1, fun _ => 1, mul_one 1, one_ne_zero, fun _ => mul_one 1,
    fun _ => mul_one 1, fun i j => by rw [Subsingleton.elim i j, ite_eq_left rfl, mul_one]⟩⟩
  have hPN : ∀ k, P k → k ≤ N := fun k ⟨σ⟩ => by simpa using hN (Fin k) σ
  set k := Nat.findGreatest P N with hk
  have hPk : P k := Nat.findGreatest_spec (hPN 1 hP1) hP1
  have hmax : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Sys S ι → Fintype.card ι ≤ k :=
    fun ι _ _ τ => Nat.le_findGreatest (hN ι τ) ⟨τ.reindex (Fintype.equivFin ι)⟩
  have hk1 : 1 ≤ k := Nat.le_findGreatest (hPN 1 hP1) hP1
  obtain ⟨σ⟩ := hPk
  have hcent : ∀ s, σ.u * s = s * σ.u := by
    intro s
    by_contra hs
    obtain ⟨τ⟩ := ext_central hI σ hs
    have := hmax _ τ
    simp at this
  have hsq : ∀ a, σ.h * a = a → a * σ.h = a → a * a = 0 → a = 0 := by
    intro a ha1 ha2 haa
    by_contra ha0
    obtain ⟨τ⟩ := ext_nil hI σ ha1 ha2 haa ha0
    have := hmax _ τ
    simp at this
    omega
  have hu : σ.u = 1 := by
    rcases hind σ.u σ.u_idem hcent with h0 | h1
    · exfalso
      apply σ.h_ne
      have := σ.r_u ⟨0, hk1⟩
      rw [h0, mul_zero] at this
      rw [← σ.r_c_self ⟨0, hk1⟩, ← this, zero_mul]
    · exact h1
  have htriv := fun g (hgg : g * g = g) hg1 hg2 =>
    corner_idem_trivial σ hu hind hsq hgg hg1 hg2 ⟨0, hk1⟩
  exact isSemisimpleRing_of_sys σ hu fun w hw1 hw2 hw0 => corner_inv σ hI htriv hw1 hw2 hw0

end JacobsonMU

end DartLean
