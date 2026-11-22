module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-! # Finitely generated colon ideals ⟹ coherent

**Theorem** (Glaz, *Commutative Coherent Rings*, LNM 1371, Thm 2.3.2, in its colon form): a
commutative ring `R` is coherent as soon as `(I : a)` is finitely generated for every finitely
generated ideal `I` and every `a ∈ R` (for `I = 0` this is "`ann a` is finitely generated").

Proof: the syzygy module `K(a) = ker (Rⁿ → R, v ↦ ∑ vᵢ aᵢ)` of a generating family is finitely
generated, by induction on `n`.  Projecting `K(a₀, a')` to the `0`-th coordinate has image
`((a') : a₀)` and kernel `0 × K(a')`, both finitely generated.  Then `I ≅ Rⁿ ⧸ K(a)` is finitely
presented. -/

namespace DartLean

namespace ColonCoherence

variable {R : Type*} [CommRing R]

/-- The map `Rⁿ → R`, `v ↦ ∑ vᵢ aᵢ`. -/
def syz {n : ℕ} (a : Fin n → R) : (Fin n → R) →ₗ[R] R where
  toFun v := ∑ i, v i * a i
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.mul_sum, mul_assoc]

theorem syz_apply {n : ℕ} (a v : Fin n → R) : syz a v = ∑ i, v i * a i := rfl

theorem range_syz {n : ℕ} (a : Fin n → R) :
    LinearMap.range (syz a) = Ideal.span (Set.range a) := by
  ext x
  rw [LinearMap.mem_range, Ideal.span, Submodule.mem_span_range_iff_exists_fun]
  simp only [syz_apply, smul_eq_mul]

/-- `w ↦ (0, w)`. -/
def shift (n : ℕ) : (Fin n → R) →ₗ[R] (Fin (n + 1) → R) where
  toFun w := Fin.cons 0 w
  map_add' v w := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' r v := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem syz_shift {n : ℕ} (a : Fin (n + 1) → R) (w : Fin n → R) :
    syz a (shift n w) = syz (Fin.tail a) w := by
  simp [syz_apply, shift, Fin.sum_univ_succ, Fin.tail]

/-- **The syzygy modules are finitely generated** when all colon ideals of finitely generated
ideals are. -/
theorem fg_ker_syz (h : ∀ I : Ideal R, I.FG → ∀ a : R, (I.colon {a}).FG) :
    ∀ (n : ℕ) (a : Fin n → R), (LinearMap.ker (syz a)).FG := by
  intro n
  induction n with
  | zero =>
    intro a
    have : LinearMap.ker (syz a) = ⊤ := by
      ext v; simp [syz_apply]
    rw [this]
    exact Module.Finite.fg_top
  | succ n ih =>
    intro a
    set K := LinearMap.ker (syz a) with hK
    set f : (Fin (n + 1) → R) →ₗ[R] R := LinearMap.proj 0 with hf
    refine Submodule.fg_of_fg_map_of_fg_inf_ker f ?_ ?_
    · have hmap : K.map f = (Ideal.span (Set.range (Fin.tail a))).colon {a 0} := by
        ext r
        rw [Submodule.mem_map, Submodule.mem_colon_singleton, smul_eq_mul, ← range_syz]
        constructor
        · rintro ⟨v, hv, rfl⟩
          refine ⟨-(Fin.tail v), ?_⟩
          rw [LinearMap.mem_ker, syz_apply, Fin.sum_univ_succ] at hv
          rw [syz_apply]
          simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hf, LinearMap.proj_apply]
          simp only [Fin.tail]
          linear_combination -hv
        · rintro ⟨c, hc⟩
          refine ⟨Fin.cons r (-c), ?_, by simp [hf]⟩
          rw [LinearMap.mem_ker, syz_apply, Fin.sum_univ_succ]
          rw [syz_apply] at hc
          simp only [Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
          simp only [Fin.tail] at hc
          linear_combination -hc
      rw [hmap]
      exact h _ (Submodule.fg_span (Set.finite_range _)) _
    · have hinf : K ⊓ LinearMap.ker f = (LinearMap.ker (syz (Fin.tail a))).map (shift n) := by
        ext v
        simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_map]
        constructor
        · rintro ⟨hv, hv0⟩
          have hveq : v = shift n (Fin.tail v) := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simpa [hf, shift] using hv0
            · simp [shift, Fin.tail]
          refine ⟨Fin.tail v, ?_, hveq.symm⟩
          rw [← syz_shift, ← hveq]
          exact hv
        · rintro ⟨w, hw, rfl⟩
          refine ⟨by rw [hK, LinearMap.mem_ker, syz_shift]; exact hw, by simp [hf, shift]⟩
      rw [hinf]
      exact (ih _).map _

/-- **Glaz 2.3.2 (colon form): finitely generated colon ideals ⟹ coherent.** -/
theorem coherent_of_fg_colon (h : ∀ I : Ideal R, I.FG → ∀ a : R, (I.colon {a}).FG) :
    ∀ I : Ideal R, I.FG → Module.FinitePresentation R I := by
  intro I hI
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hrange : LinearMap.range (syz a) = I := by rw [range_syz]; exact ha
  set l : (Fin n → R) →ₗ[R] I :=
    (syz a).codRestrict I (fun v => hrange ▸ LinearMap.mem_range_self _ v) with hl
  have hlsurj : Function.Surjective l := by
    rintro ⟨x, hx⟩
    rw [← hrange] at hx
    obtain ⟨v, hv⟩ := hx
    exact ⟨v, Subtype.ext hv⟩
  have hlker : (LinearMap.ker l).FG := by
    rw [hl, LinearMap.ker_codRestrict]
    exact fg_ker_syz h n a
  exact Module.finitePresentation_of_free_of_surjective l hlsurj hlker

end ColonCoherence

end DartLean
