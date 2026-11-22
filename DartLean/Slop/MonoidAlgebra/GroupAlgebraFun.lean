module

public import DartLean.Slop.MonoidAlgebra.GroupAlgebraCoeff
public import Mathlib.Algebra.MonoidAlgebra.Basic

@[expose] public section

namespace DartLean

/-! # Group algebras over a finite group as plain coefficient vectors

Over a **finite** group `G`, `k[G]` is just `G → k` with convolution.  This file makes that
identification usable as a *computation*: `ofFun` turns a function into a group-algebra element,
`conv` is convolution, `ofFun_mul` says `ofFun u * ofFun v = ofFun (conv u v)`, and `ofFun_inj`
turns an equation in `k[G]` into an equation of functions.  When `k` and `G` are finite with
decidable equality, every such equation — and every equation quantified over a finite family of
coefficient functions — is decidable, so `decide` can discharge it.

`corner_comm_of_gens` is the one non-formal ingredient: to check that `z` centralizes the corner
`e k[G] e` it is enough to check it against `e·g·e` for the *group elements* `g`, since
`r ↦ z(ere) - (ere)z` is additive and `k[G]` is spanned by them.

Used by `DartLean/Slop/Rings/R_157/Properties.lean`. -/

open MonoidAlgebra Finset

namespace GroupAlgebraFun

variable {k G : Type*} [CommRing k] [Group G] [Fintype G] [DecidableEq G]

/-- The element of `k[G]` with the given coefficient vector. -/
noncomputable def ofFun (f : G → k) : MonoidAlgebra k G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)

omit [Group G] [DecidableEq G] in
@[simp] theorem coeff_ofFun (f : G → k) (g : G) : (ofFun f).coeff g = f g := rfl

omit [Group G] [Fintype G] [DecidableEq G] in
theorem ext_coeff {x y : MonoidAlgebra k G} (h : ∀ g, x.coeff g = y.coeff g) : x = y :=
  MonoidAlgebra.coeff_injective (Finsupp.ext h)

omit [Group G] [DecidableEq G] in
theorem ofFun_coeff (x : MonoidAlgebra k G) : ofFun (fun g => x.coeff g) = x :=
  ext_coeff fun _ => rfl

omit [Group G] [DecidableEq G] in
theorem ofFun_inj {u v : G → k} (h : ofFun u = ofFun v) : u = v :=
  funext fun g => by simpa using congrArg (fun x : MonoidAlgebra k G => x.coeff g) h

/-- Convolution of coefficient vectors. -/
def conv (u v : G → k) : G → k := fun x => ∑ h, u h * v (h⁻¹ * x)

omit [DecidableEq G] in
theorem ofFun_mul (u v : G → k) : ofFun u * ofFun v = ofFun (conv u v) :=
  ext_coeff fun g => by rw [coeff_mul_univ]; simp [conv]

/-- The indicator of a single group element: `ofFun (delta g) = g`. -/
def delta (g : G) : G → k := fun h => if h = g then 1 else 0

omit [Group G] in
theorem ofFun_delta (g : G) : ofFun (delta g) = MonoidAlgebra.single g (1 : k) :=
  ext_coeff fun h => by
    simp only [coeff_ofFun, delta]
    by_cases hh : h = g
    · subst hh; simp
    · rw [ite_eq_right hh]
      exact (Finsupp.single_eq_of_ne (a := g) (a' := h) (b := (1 : k))
        (fun hc => hh hc)).symm

/-- Right translation of a coefficient vector; convolution with a `delta` on the right. -/
def rsh (g : G) (u : G → k) : G → k := fun x => u (x * g⁻¹)

theorem conv_delta_right (u : G → k) (g : G) : conv u (delta g) = rsh g u := by
  funext x
  rw [conv, rsh, Finset.sum_eq_single (x * g⁻¹)]
  · have h1 : (x * g⁻¹)⁻¹ * x = g := by simp [mul_inv_rev, mul_assoc]
    rw [delta]
    simp []
  · intro b _ hb
    have hne : b⁻¹ * x ≠ g := fun hc => hb (by
      rw [← hc, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul])
    simp only [delta, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ (x * g⁻¹)) h

/-- To centralize a corner `e·k[G]·e` it suffices to centralize `e·g·e` for group elements
`g`. -/
theorem corner_comm_of_gens (e z : MonoidAlgebra k G)
    (h : ∀ g : G, z * (e * ofFun (delta g) * e) = (e * ofFun (delta g) * e) * z)
    (r : MonoidAlgebra k G) : z * (e * r * e) = (e * r * e) * z := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
      have := h g
      rwa [ofFun_delta] at this
  | add x y hx hy => simp only [mul_add, add_mul, hx, hy]
  | smul c x hx =>
      simp only [mul_smul_comm, smul_mul_assoc, hx]

end GroupAlgebraFun

end DartLean
