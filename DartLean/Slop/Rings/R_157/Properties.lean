module

public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraFun
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraStar
public import DartLean.Slop.Rings.R_157.Def
public import DartLean.Slop.QuasiFrobenius.FrobeniusSocle
public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.Rings.R_157.Top

@[expose] public section

/-! # `R_157`: ring-property facts

Proofs of `P_m` facts about `R_157` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000018` (Frobenius) for `RING_000157`**, `𝔽₂[S₄]`; DART's recorded reason is
*"every group ring using a field and finite group is Frobenius"*.

That reason is now a theorem, in exactly the generality DART states it:
`GroupAlgebraFrobenius.P_18_monoidAlgebra` (`DartLean/Slop/QuasiFrobenius/FrobeniusSocle.lean`) proves
`P_18 (MonoidAlgebra k G)` for **every** field `k` and finite group `G`.

The quasi-Frobenius conjunct was already available (`P_19_R_157`, via the Frobenius form
`λ x = x_1`).  The new conjunct is `soc(A) ≅ A ⧸ J(A)`, which for a Frobenius algebra follows
from a single socle generator `c`: taking a nondegenerate form `μ` on the semisimple algebra
`A ⧸ J(A)` (every finite-dimensional semisimple algebra is Frobenius —
`FrobeniusAlgebra.exists_isNondegenerate_of_isSemisimpleRing`, by Artin–Wedderburn), `c` is the
element representing `μ ∘ π` under `a ↦ λ (· * a)`, and then `x ↦ x * c` has kernel `J(A)` and
range `soc(A)`. -/
@[dart_ring_property]
theorem P_18_R_157 : P_18 R_157 :=
  GroupAlgebraFrobenius.P_18_monoidAlgebra (ZMod 2) (Equiv.Perm (Fin 4))

end

section

namespace R_157

/-- The transposition `(0 1)`. -/
def g1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
/-- The transposition `(0 2)`. -/
def g2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2

theorem of_mul (σ τ : Equiv.Perm (Fin 4)) : of σ * of τ = of (σ * τ) := by
  change MonoidAlgebra.single σ (1 : ZMod 2) * MonoidAlgebra.single τ (1 : ZMod 2) = _
  rw [MonoidAlgebra.single_mul_single, mul_one]
  rfl

theorem of_one : of 1 = 1 := rfl

theorem of_g1_mul_self : of g1 * of g1 = 1 := by
  rw [of_mul, show g1 * g1 = 1 by decide, of_one]

theorem of_g2_mul_self : of g2 * of g2 = 1 := by
  rw [of_mul, show g2 * g2 = 1 by decide, of_one]

end R_157

/-- An involution `x` (`x² = 1`) in characteristic two has `(1 + x)² = 0`. -/
theorem R_157.isNilpotent_one_add {x : R_157} (hx : x * x = 1) : IsNilpotent (1 + x) := by
  refine ⟨2, ?_⟩
  have : (1 + x) * (1 + x) = 1 + x * x + (x + x) := by noncomm_ring
  rw [pow_two, this, hx, ← two_mul, ← two_mul, ← mul_add, DartLean.R_157.two_eq_zero, zero_mul]

theorem R_157.one_add_one : (1 : R_157) + 1 = 0 := by
  rw [one_add_one_eq_two, DartLean.R_157.two_eq_zero]

open R_157 in
/-- `e = c + c²` for `c = (01)(02)` a 3-cycle. -/
theorem R_157.sq_sum : (of g1 + of g2) * (of g1 + of g2) = of (g1 * g2) + of (g2 * g1) := by
  rw [add_mul, mul_add, mul_add, of_g1_mul_self, of_g2_mul_self, of_mul, of_mul]
  calc (1 : R_157) + of (g1 * g2) + (of (g2 * g1) + 1)
      = (1 + 1) + of (g1 * g2) + of (g2 * g1) := by abel
    _ = _ := by rw [R_157.one_add_one, zero_add]

open R_157 in
theorem R_157.sq_sum_idem : IsIdempotentElem ((of g1 + of g2) * (of g1 + of g2)) := by
  rw [IsIdempotentElem, R_157.sq_sum, add_mul, mul_add, mul_add, of_mul, of_mul, of_mul, of_mul,
    show (g1 * g2) * (g1 * g2) = g2 * g1 by decide, show (g1 * g2) * (g2 * g1) = 1 by decide,
    show (g2 * g1) * (g1 * g2) = 1 by decide, show (g2 * g1) * (g2 * g1) = g1 * g2 by decide,
    of_one]
  calc of (g2 * g1) + 1 + (1 + of (g1 * g2))
      = (1 + 1) + of (g1 * g2) + of (g2 * g1) := by abel
    _ = _ := by rw [R_157.one_add_one, zero_add]

open R_157 in
theorem R_157.sq_sum_ne_zero : (of g1 + of g2) * (of g1 + of g2) ≠ 0 := by
  rw [R_157.sq_sum]
  intro h
  have := congrArg (fun z : R_157 => MonoidAlgebra.coeff z (g1 * g2)) h
  have hne : g2 * g1 ≠ g1 * g2 := by decide
  change (MonoidAlgebra.single (g1 * g2) (1 : ZMod 2) + MonoidAlgebra.single (g2 * g1) (1 : ZMod 2)).coeff
    (g1 * g2) = 0 at this
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_apply, hne, ↓reduceIte] at this
  revert this; decide

/-- In `𝔽₂[S₄]`, nilpotents are not closed under addition (`PROP_000033`): `u = 1 + (01)` and
`v = 1 + (02)` square to zero, while `(u + v)² = c + c²` is a nonzero idempotent (`c` a
3-cycle). -/
@[dart_ring_property]
theorem not_P_33_R_157 : ¬ P_33 R_157 := by
  refine RadicalShape.not_P_33_of_add (R_157.isNilpotent_one_add R_157.of_g1_mul_self)
    (R_157.isNilpotent_one_add R_157.of_g2_mul_self) ?_
  have hsum : (1 + R_157.of R_157.g1) + (1 + R_157.of R_157.g2)
      = R_157.of R_157.g1 + R_157.of R_157.g2 := by
    rw [show (1 + R_157.of R_157.g1) + (1 + R_157.of R_157.g2)
        = (1 + 1) + (R_157.of R_157.g1 + R_157.of R_157.g2) by abel, R_157.one_add_one, zero_add]
  rw [hsum]
  exact RadicalShape.not_isNilpotent_of_sq_isIdempotentElem R_157.sq_sum_idem
    R_157.sq_sum_ne_zero

end

section

namespace R_157

open Equiv Finset MonoidAlgebra

/-! ### `RING_000157 = 𝔽₂[S₄]` is directly irreducible

DART records `PROP_000038` **true** with a MathOverflow/StackExchange link; the mathematical
content is that `S₄` has a **single** `2`-block.  (By the Nakayama conjecture the `p`-blocks of
`S_n` are indexed by `p`-cores of partitions of `n`; for `p = 2`, `n = 4` the only `2`-core of
the right size is `∅`, so all five partitions of `4` lie in one block.)

Block theory is not needed to *verify* this for a group as small as `S₄`, and the argument used
here is completely elementary and finite:

* a **central** element of `k[G]` has a coefficient function that is constant on conjugacy
  classes (`coeff_conj`), so it is determined by its `5` values on the `5` classes of `S₄`;
* the idempotent equation `e·e = e` reads, coefficientwise, `∑_h a_h a_{h⁻¹x} = a_x`
  (`coeff_mul_univ`);
* over `𝔽₂` there are only `2^5 = 32` class functions, so the resulting system is decidable —
  and `decide` finds exactly the two solutions `a = 0` and `a = δ₁`, i.e. `e = 0` and `e = 1`.

The `2`-block statement is *not* a shortcut here: note that `𝔽₂[S₄] / (I(V₄)·𝔽₂[S₄]) ≅ 𝔽₂[S₃]`
with nilpotent kernel, and `𝔽₂[S₃]` **is** decomposable (`S₃` has two `2`-blocks), so lifting
central idempotents along the nil kernel provably cannot work — centrality is not preserved. -/

/-- Representatives of the five conjugacy classes of `S₄`: `1`, a transposition, a double
transposition, a `3`-cycle, a `4`-cycle. -/
def rep : Fin 5 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 3 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 4 => Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

/-- The class index of a permutation of `Fin 4`, read off from its fixed points and order. -/
def idx (h : Equiv.Perm (Fin 4)) : Fin 5 :=
  if h = 1 then 0
  else if (Finset.univ.filter (fun i : Fin 4 => h i = i)).card = 2 then 1
  else if (Finset.univ.filter (fun i : Fin 4 => h i = i)).card = 1 then 3
  else if h * h = 1 then 2
  else 4

theorem idx_rep : ∀ i : Fin 5, idx (rep i) = i := by decide

theorem exists_conj_rep :
    ∀ h : Equiv.Perm (Fin 4), ∃ g : Equiv.Perm (Fin 4), g * rep (idx h) * g⁻¹ = h := by decide

theorem idx_eq_zero_iff : ∀ h : Equiv.Perm (Fin 4), idx h = 0 ↔ h = 1 := by decide

/-- **The decidable core.**  Over `𝔽₂` the only class functions on `S₄` that are idempotent for
convolution are `0` and the delta at the identity. -/
theorem key (f : Fin 5 → ZMod 2)
    (hf : ∀ i : Fin 5, (∑ h : Equiv.Perm (Fin 4), f (idx h) * f (idx (h⁻¹ * rep i))) = f i) :
    f = 0 ∨ f = fun i => if i = 0 then 1 else 0 := by
  revert f hf
  decide +kernel

/-- The coefficient function of a central element of a group algebra is a class function. -/
theorem coeff_conj {k G : Type*} [Semiring k] [Group G] (e : MonoidAlgebra k G)
    (hc : ∀ x : MonoidAlgebra k G, e * x = x * e) (g h : G) :
    e.coeff (g * h * g⁻¹) = e.coeff h := by
  have := congrArg (fun z : MonoidAlgebra k G => z.coeff (g * h)) (hc (MonoidAlgebra.single g 1))
  simpa [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply,
    mul_assoc] using this

end R_157

/-- **`PROP_000038` ("directly irreducible") for `RING_000157`** = `𝔽₂[S₄]`: the only central
idempotents are `0` and `1`. -/
@[dart_ring_property]
theorem P_38_R_157 : P_38 R_157 := by
  intro e he hcentral
  classical
  have hclass : ∀ h : Equiv.Perm (Fin 4),
      e.coeff h = e.coeff (R_157.rep (R_157.idx h)) := by
    intro h
    obtain ⟨g, hg⟩ := R_157.exists_conj_rep h
    have hc := R_157.coeff_conj e hcentral g (R_157.rep (R_157.idx h))
    rw [hg] at hc
    exact hc
  have hsum : ∀ i : Fin 5,
      (∑ h : Equiv.Perm (Fin 4),
        e.coeff (R_157.rep (R_157.idx h)) *
          e.coeff (R_157.rep (R_157.idx (h⁻¹ * R_157.rep i)))) = e.coeff (R_157.rep i) := by
    intro i
    have h1 : (e * e).coeff (R_157.rep i) = e.coeff (R_157.rep i) := by rw [he.eq]
    rw [coeff_mul_univ] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun h _ => by rw [← hclass, ← hclass]
  rcases R_157.key (fun i => e.coeff (R_157.rep i)) hsum with h0 | h1
  · left
    refine (eq_zero_iff_coeff e).mpr fun g => ?_
    rw [hclass g]
    exact congrFun h0 (R_157.idx g)
  · right
    refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
    have hcg : e.coeff g = if R_157.idx g = 0 then 1 else 0 := by
      rw [hclass g]; exact congrFun h1 (R_157.idx g)
    rw [hcg]
    by_cases hg : g = 1
    · subst hg
      rw [ite_eq_left ((R_157.idx_eq_zero_iff (1 : Equiv.Perm (Fin 4))).mpr rfl)]
      exact (MonoidAlgebra.coeff_one_one (R := ZMod 2) (M := Equiv.Perm (Fin 4))).symm
    · have hne : R_157.idx g ≠ 0 := fun hc => hg ((R_157.idx_eq_zero_iff g).mp hc)
      rw [ite_eq_right hne]
      change (0 : ZMod 2) = (1 : MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 4))).coeff g
      rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
      exact (Finsupp.single_eq_of_ne (a := (1 : Equiv.Perm (Fin 4))) (a' := g) (b := (1 : ZMod 2))
        (fun hc => hg hc)).symm

end

section

/-- DART records `PROP_000043` (finite) as **true** for `RING_000157`: `𝔽₂[S₄]` has `2^24`
elements (see `R_157_card_eq`). -/
@[dart_ring_property]
theorem P_43_R_157 : P_43 R_157 := by
  dsimp [P_43]
  infer_instance

end

section

open GroupAlgebraFun

namespace R_157

open Equiv MonoidAlgebra Finset GroupAlgebraFun

/-! ### `RING_000157 = 𝔽₂[S₄]` is not compressible

DART records `PROP_000144` **false**.  Compressibility asks `Z(eRe) = e·Z(R)·e` for **every**
idempotent `e`.  The witness here is the norm idempotent of `⟨σ⟩ ≅ C₃`, `σ = (0 1 2)`:

`e = 1 + σ + σ²`  (idempotent because `|C₃| = 3` is odd, so `e² = 3e = e` over `𝔽₂`),

together with

`z = e·(0 1)·e = (0 1) + (0 2) + (1 2)`,  the sum of the three transpositions of `S₃ ⊆ S₄`.

The corner `e·𝔽₂[S₄]·e` is the Hecke algebra of `(S₄, C₃)`; it has dimension `4` — one basis
vector per `C₃`-double coset — and is commutative, so `z ∈ Z(eRe)`.  But `e·Z(R)·e` is only
`3`-dimensional and misses `z`.

Both halves are finite computations on coefficient vectors
(`DartLean/Slop/MonoidAlgebra/GroupAlgebraFun.lean`):

* `z` centralizes the corner: since `ze = ez = z`, the identity `z(ege) = (ege)z` collapses to
  `z·g·e = e·g·z`, checked for the `24` group elements `g` (`corner_comm_of_gens` reduces the
  universally quantified `r` to those);
* `z ∉ e·Z(R)·e`: a central `w` commutes with `e`, so `e w e = w e`, and its coefficient vector
  is a **class function** (`coeff_conj`, from `PROP_000038`), leaving `2⁵ = 32` candidates.  All
  of them give `(we)` the *same* value at `(2 3)` and at `(1 2)` — whereas `z` has coefficient
  `0` at `(2 3)` and `1` at `(1 2)`.
-/

/-- The `3`-cycle `σ = (0 1 2)`. -/
def sig : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Coefficient vector of the idempotent `e = 1 + σ + σ²`. -/
def ec : Equiv.Perm (Fin 4) → ZMod 2 :=
  fun h => if h = 1 ∨ h = sig ∨ h = sig * sig then 1 else 0

/-- Coefficient vector of `z = (0 1) + (0 2) + (1 2)`. -/
def zc : Equiv.Perm (Fin 4) → ZMod 2 :=
  fun h => if h = Equiv.swap 0 1 ∨ h = Equiv.swap 0 2 ∨ h = Equiv.swap 1 2 then 1 else 0

noncomputable def eIdem : R_157 := (ofFun ec : MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 4)))
noncomputable def zElt : R_157 := (ofFun zc : MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 4)))

/-- The group element `g`, as an element of `𝔽₂[S₄]`. -/
noncomputable def dg (g : Equiv.Perm (Fin 4)) : R_157 :=
  (ofFun (delta g) : MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 4)))

/-- `σ` encoded as the base-`4` number with digits `σ 0, σ 1, σ 2, σ 3`. -/
private def cd (σ : Equiv.Perm (Fin 4)) : ℕ :=
  (σ 0).val + 4 * (σ 1).val + 16 * (σ 2).val + 64 * (σ 3).val
/-- Apply an encoded permutation. -/
private def ap (c x : ℕ) : ℕ := c / 4 ^ x % 4
/-- Compose encoded permutations. -/
private def cmpC (c d : ℕ) : ℕ :=
  ap c (ap d 0) + 4 * ap c (ap d 1) + 16 * ap c (ap d 2) + 64 * ap c (ap d 3)
/-- Invert an encoded permutation. -/
private def invC (c : ℕ) : ℕ := 4 ^ ap c 1 + 2 * 4 ^ ap c 2 + 3 * 4 ^ ap c 3

private theorem ap_cd (σ : Equiv.Perm (Fin 4)) (x : Fin 4) : ap (cd σ) x.val = (σ x).val := by
  have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt; have := (σ 3).isLt
  fin_cases x <;> simp only [ap, cd] <;> norm_num <;> omega

private theorem cd_inj : Function.Injective cd := fun σ τ h =>
  Equiv.ext fun x => Fin.ext (by rw [← ap_cd, h, ap_cd])

private theorem cd_mul (σ τ : Equiv.Perm (Fin 4)) : cd (σ * τ) = cmpC (cd σ) (cd τ) := by
  have h0 : ap (cd τ) 0 = (τ 0).val := ap_cd τ 0
  have h1 : ap (cd τ) 1 = (τ 1).val := ap_cd τ 1
  have h2 : ap (cd τ) 2 = (τ 2).val := ap_cd τ 2
  have h3 : ap (cd τ) 3 = (τ 3).val := ap_cd τ 3
  rw [cmpC, h0, h1, h2, h3, ap_cd, ap_cd, ap_cd, ap_cd]
  rfl

private theorem cd_inv (σ : Equiv.Perm (Fin 4)) : cd σ⁻¹ = invC (cd σ) := by
  have h1 : ap (cd σ) 1 = (σ 1).val := ap_cd σ 1
  have h2 : ap (cd σ) 2 = (σ 2).val := ap_cd σ 2
  have h3 : ap (cd σ) 3 = (σ 3).val := ap_cd σ 3
  have A : cd σ⁻¹ = ∑ j : Fin 4, (σ⁻¹ j).val * 4 ^ j.val := by
    rw [cd, Fin.sum_univ_four]; norm_num; ring
  have B : invC (cd σ) = ∑ i : Fin 4, i.val * 4 ^ (σ i).val := by
    rw [invC, h1, h2, h3, Fin.sum_univ_four]; norm_num
  rw [A, B, ← Equiv.sum_comp σ⁻¹ (fun i : Fin 4 => i.val * 4 ^ (σ i).val)]
  simp

private def LL : List (Equiv.Perm (Fin 4)) :=
  [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1].flatMap fun t =>
    [1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2].map (· * t)
private def C24 : List ℕ := [228, 177, 78, 27, 225, 180, 75, 30, 198, 147, 108, 57, 216, 141,
  114, 39, 201, 156, 99, 54, 210, 135, 120, 45]

private theorem cd_LL : LL.map cd = C24 := by decide
/-- A code `n` either repeats a digit or lies in `C24`. -/
private def digitsOK (n : ℕ) : Bool :=
  ap n 0 == ap n 1 || ap n 0 == ap n 2 || ap n 0 == ap n 3 || ap n 1 == ap n 2 ||
    ap n 1 == ap n 3 || ap n 2 == ap n 3 || C24.contains n

private theorem cd_mem (σ : Equiv.Perm (Fin 4)) : cd σ ∈ C24 := by
  have key : ∀ n < 256, digitsOK n = true := by decide +kernel
  have hne (i j : Fin 4) (h : i ≠ j) : ap (cd σ) i.val ≠ ap (cd σ) j.val := by
    rw [ap_cd, ap_cd]; exact fun e => h (σ.injective (Fin.ext e))
  have hlt : cd σ < 256 := by
    have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt; have := (σ 3).isLt
    simp only [cd]; omega
  have := key _ hlt
  simp only [digitsOK, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
  rcases this with (((((h | h) | h) | h) | h) | h) | h
  · exact absurd h (hne 0 1 (by decide))
  · exact absurd h (hne 0 2 (by decide))
  · exact absurd h (hne 0 3 (by decide))
  · exact absurd h (hne 1 2 (by decide))
  · exact absurd h (hne 1 3 (by decide))
  · exact absurd h (hne 2 3 (by decide))
  · exact h

private theorem sum_eq_C24 (G : ℕ → ZMod 2) :
    ∑ h : Equiv.Perm (Fin 4), G (cd h) = (C24.map G).sum := by
  have hnd : LL.Nodup := List.Nodup.of_map cd (cd_LL ▸ (by decide : C24.Nodup))
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 4))) = LL.toFinset := Finset.ext fun g => by
    simp only [Finset.mem_univ, List.mem_toFinset, true_iff]
    rw [← List.mem_map_of_injective cd_inj, cd_LL]; exact cd_mem g
  rw [huniv, List.sum_toFinset _ hnd, ← cd_LL, List.map_map]; rfl

private theorem conv_rsh_list (S : List (Equiv.Perm (Fin 4))) (hS : S.Nodup)
    {u v : Equiv.Perm (Fin 4) → ZMod 2} (hu : ∀ h, u h = if h ∈ S then 1 else 0)
    (g x : Equiv.Perm (Fin 4)) :
    conv (rsh g u) v x = (S.map fun s => v (g⁻¹ * s⁻¹ * x)).sum := by
  rw [conv, ← Equiv.sum_comp (Equiv.mulRight g)]
  simp only [Equiv.coe_mulRight, rsh, mul_inv_cancel_right, mul_inv_rev, hu, ite_mul, one_mul,
    zero_mul]
  rw [← Finset.sum_filter, ← List.sum_toFinset _ hS]
  exact Finset.sum_congr (Finset.ext fun k => by simp) fun k _ => by rw [mul_assoc]

private theorem rsh_one (u : Equiv.Perm (Fin 4) → ZMod 2) : rsh 1 u = u :=
  funext fun h => by simp [rsh]

private def eL : List (Equiv.Perm (Fin 4)) := [1, sig, sig * sig]
private def zL : List (Equiv.Perm (Fin 4)) := [Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2]

private theorem ec_mem (h : Equiv.Perm (Fin 4)) : ec h = if h ∈ eL then 1 else 0 := by
  simp only [ec, eL, List.mem_cons, List.not_mem_nil, or_false]
private theorem zc_mem (h : Equiv.Perm (Fin 4)) : zc h = if h ∈ zL then 1 else 0 := by
  simp only [zc, zL, List.mem_cons, List.not_mem_nil, or_false]
private theorem eL_nodup : eL.Nodup := by decide
private theorem zL_nodup : zL.Nodup := by decide
private theorem cd_eL : eL.map cd = [228, 201, 210] := by decide
private theorem cd_zL : zL.map cd = [225, 198, 216] := by decide

private def ecC (c : ℕ) : ZMod 2 := if c = 228 ∨ c = 201 ∨ c = 210 then 1 else 0
private def zcC (c : ℕ) : ZMod 2 := if c = 225 ∨ c = 198 ∨ c = 216 then 1 else 0

private theorem ec_code (h : Equiv.Perm (Fin 4)) : ec h = ecC (cd h) := by
  simp only [ec, ecC, ← cd_inj.eq_iff, show cd 1 = 228 from rfl, show cd sig = 201 by decide,
    show cd (sig * sig) = 210 by decide]
private theorem zc_code (h : Equiv.Perm (Fin 4)) : zc h = zcC (cd h) := by
  simp only [zc, zcC, ← cd_inj.eq_iff, show cd (Equiv.swap 0 1) = 225 by decide,
    show cd (Equiv.swap 0 2) = 198 by decide, show cd (Equiv.swap 1 2) = 216 by decide]

/-- `conv (rsh g u) v x` on codes, `u` the indicator of the codes `S`. -/
private def convC (S : List ℕ) (vC : ℕ → ZMod 2) (a x : ℕ) : ZMod 2 :=
  (S.map fun s => vC (cmpC (cmpC (invC a) (invC s)) x)).sum

private theorem conv_code {L : List (Equiv.Perm (Fin 4))} (hL : L.Nodup)
    {u v : Equiv.Perm (Fin 4) → ZMod 2} {vC : ℕ → ZMod 2}
    (hu : ∀ h, u h = if h ∈ L then 1 else 0) (hv : ∀ h, v h = vC (cd h))
    (g x : Equiv.Perm (Fin 4)) :
    conv (rsh g u) v x = convC (L.map cd) vC (cd g) (cd x) := by
  rw [conv_rsh_list L hL hu, convC, List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => by
    simp only [Function.comp, hv, cd_mul, cd_inv]

theorem conv_ec_ec : conv ec ec = ec := funext fun x => by
  have h := conv_code eL_nodup ec_mem ec_code 1 x
  rw [rsh_one] at h
  rw [h, ec_code, cd_eL]
  exact (by decide +kernel : ∀ c ∈ C24, convC [228, 201, 210] ecC 228 c = ecC c) _ (cd_mem x)

theorem conv_e_s_e : conv (rsh (Equiv.swap 0 1) ec) ec = zc := funext fun x => by
  rw [conv_code eL_nodup ec_mem ec_code, zc_code, cd_eL, show cd (Equiv.swap 0 1) = 225 by decide]
  exact (by decide +kernel : ∀ c ∈ C24, convC [228, 201, 210] ecC 225 c = zcC c) _ (cd_mem x)

theorem conv_zc_ec : conv zc ec = zc := funext fun x => by
  have h := conv_code zL_nodup zc_mem ec_code 1 x
  rw [rsh_one] at h
  rw [h, zc_code, cd_zL]
  exact (by decide +kernel : ∀ c ∈ C24, convC [225, 198, 216] ecC 228 c = zcC c) _ (cd_mem x)

theorem conv_ec_zc : conv ec zc = zc := funext fun x => by
  have h := conv_code eL_nodup ec_mem zc_code 1 x
  rw [rsh_one] at h
  rw [h, zc_code, cd_eL]
  exact (by decide +kernel : ∀ c ∈ C24, convC [228, 201, 210] zcC 228 c = zcC c) _ (cd_mem x)

/-- The corner-commutation check, on the `24` group generators. -/
theorem z_comm_gens : ∀ g : Equiv.Perm (Fin 4), conv (rsh g zc) ec = conv (rsh g ec) zc := by
  have key : ∀ a ∈ C24, ∀ c ∈ C24, convC [225, 198, 216] ecC a c =
      convC [228, 201, 210] zcC a c := by decide +kernel
  intro g; funext x
  rw [conv_code zL_nodup zc_mem ec_code, conv_code eL_nodup ec_mem zc_code, cd_eL, cd_zL]
  exact key _ (cd_mem g) _ (cd_mem x)

/-- For every class function `f`, the element `w·e` takes the same coefficient at `(2 3)` and at
`(1 2)`. -/
theorem central_two_point : ∀ f : Fin 5 → ZMod 2,
    conv (fun h => f (idx h)) ec (Equiv.swap 2 3)
      = conv (fun h => f (idx h)) ec (Equiv.swap 1 2) := by decide

theorem zc_swap23 : zc (Equiv.swap 2 3) = 0 := by decide

theorem zc_swap12 : zc (Equiv.swap 1 2) = 1 := by decide

theorem eIdem_idem : IsIdempotentElem eIdem := by
  change eIdem * eIdem = eIdem
  rw [eIdem, ofFun_mul, conv_ec_ec]

theorem zElt_mul_eIdem : zElt * eIdem = zElt := by
  rw [zElt, eIdem, ofFun_mul, conv_zc_ec]

theorem eIdem_mul_zElt : eIdem * zElt = zElt := by
  rw [eIdem, zElt, ofFun_mul, conv_ec_zc]

theorem zElt_eq : eIdem * dg (Equiv.swap 0 1) * eIdem = zElt := by
  rw [eIdem, dg, ofFun_mul, conv_delta_right, ofFun_mul, conv_e_s_e, zElt]

theorem corner_step (g : Equiv.Perm (Fin 4)) :
    zElt * (eIdem * dg g * eIdem) = eIdem * dg g * eIdem * zElt := by
  calc zElt * (eIdem * dg g * eIdem)
      = zElt * eIdem * dg g * eIdem := by simp only [mul_assoc]
    _ = zElt * dg g * eIdem := by rw [zElt_mul_eIdem]
    _ = (ofFun (conv (rsh g zc) ec) : MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 4))) := by
        rw [zElt, dg, eIdem, ofFun_mul, conv_delta_right, ofFun_mul]
    _ = (ofFun (conv (rsh g ec) zc) : MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 4))) := by
        rw [z_comm_gens g]
    _ = eIdem * dg g * zElt := by
        rw [eIdem, dg, zElt, ofFun_mul, conv_delta_right, ofFun_mul]
    _ = eIdem * dg g * (eIdem * zElt) := by rw [eIdem_mul_zElt]
    _ = eIdem * dg g * eIdem * zElt := by simp only [mul_assoc]

end R_157

/-- **`PROP_000144` ("compressible") fails for `RING_000157`** = `𝔽₂[S₄]`. -/
@[dart_ring_property]
theorem not_P_144_R_157 : ¬ P_144 R_157 := by
  intro hcomp
  have hmem : R_157.zElt ∈ cornerCenter R_157.eIdem := by
    refine ⟨⟨R_157.dg (Equiv.swap 0 1), R_157.zElt_eq⟩, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact GroupAlgebraFun.corner_comm_of_gens R_157.eIdem R_157.zElt (fun g => R_157.corner_step g) r
  rw [hcomp R_157.eIdem R_157.eIdem_idem] at hmem
  obtain ⟨w, hw, hwz'⟩ := hmem
  have hwz : R_157.eIdem * w * R_157.eIdem = R_157.zElt := hwz'
  have hcw : ∀ x : R_157, x * w = w * x := fun x => Semigroup.mem_center_iff.mp hw x
  have hwe : R_157.eIdem * w * R_157.eIdem = w * R_157.eIdem := by
    rw [hcw R_157.eIdem, mul_assoc, R_157.eIdem_idem.eq]
  have hclass : ∀ g : Equiv.Perm (Fin 4),
      w.coeff g = w.coeff (R_157.rep (R_157.idx g)) := by
    intro g
    obtain ⟨u, hu⟩ := R_157.exists_conj_rep g
    have hc := R_157.coeff_conj w (fun x => (hcw x).symm) u (R_157.rep (R_157.idx g))
    rw [hu] at hc
    exact hc
  have hwf : w = (ofFun (fun g => (fun i => w.coeff (R_157.rep i)) (R_157.idx g)) :
      MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 4))) :=
    (ofFun_coeff w).symm.trans (congrArg ofFun (funext hclass))
  rw [hwe, hwf, R_157.eIdem, ofFun_mul, R_157.zElt] at hwz
  have hfun := ofFun_inj hwz
  have h23 := congrFun hfun (Equiv.swap 2 3)
  have h12 := congrFun hfun (Equiv.swap 1 2)
  rw [R_157.zc_swap23] at h23
  rw [R_157.zc_swap12] at h12
  have hkey := R_157.central_two_point (fun i => w.coeff (R_157.rep i))
  rw [h23, h12] at hkey
  exact zero_ne_one hkey

end

section

/-- **`PROP_000163` ("involutive") for `RING_000157`** (`𝔽₂[S₄]`): DART's recorded reason is
*"There's a canonical one defined by `g ↦ g⁻¹`"*, which is `P_163_monoidAlgebra` — every group
algebra over a commutative ring is involutive. -/
@[dart_ring_property]
theorem P_163_R_157 : P_163 R_157 :=
  P_163_monoidAlgebra (ZMod 2) (Equiv.Perm (Fin 4))

end

end DartLean
