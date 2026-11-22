module

public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Rings.R_22.TwoAdic
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Rings.R_22.Coords
public import DartLean.Slop.Polynomial.CoeffVanishTwisted
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.RingProperties.P_32.Def
public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.Triangular.TriangularCommCorners
public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Rings.R_22.Subsets
public import DartLean.Slop.Localization.OreCentralMultiple

@[expose] public section

/-! # `R_22`: ring-property facts

Proofs of `P_m` facts about `R_22` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open R_22 Polynomial

/-- **`RING_000022` is semicommutative** (`PROP_000032`).  If `ab = 0` then `π a · π b = 0` in the
domain `ℤ[x]`.  If `π a = 0` then `a = q(x) y` and `ab = 0` forces `q · C(ε b) = 0`, whence
`a c b = q · C(ε c) · C(ε b) y = 0`.  Otherwise `π b = 0`, `b = s(x) y`, and `ab = (π a)(x) s(x) y`
forces `s = 0`. -/
@[dart_ring_property]
theorem P_32_R_22 : P_32 R_22 := by
  intro a b hab c
  by_cases ha : pi a = 0
  · obtain ⟨q, rfl⟩ := eq_evalx_mul_y_of_pi_eq_zero ha
    have h1 := hab
    rw [evalx_mul_y_mul] at h1
    have h2 : q * C (eps b) = 0 := evalx_mul_y_eq_zero_iff.mp h1
    rw [evalx_mul_y_mul, evalx_mul_y_mul]
    have : q * C (eps c) * C (eps b) = 0 := by
      rw [mul_assoc, mul_comm (C (eps c)), ← mul_assoc, h2, zero_mul]
    rw [this, map_zero, zero_mul]
  · have hpi : pi a * pi b = 0 := by rw [← map_mul, hab, map_zero]
    have hb : pi b = 0 := (mul_eq_zero.mp hpi).resolve_left ha
    obtain ⟨p, q, rfl⟩ := exists_normalForm a
    obtain ⟨s, rfl⟩ := eq_evalx_mul_y_of_pi_eq_zero hb
    have hp : p ≠ 0 := by
      intro h0
      apply ha
      rw [map_add, pi_evalx, map_mul, pi_y, mul_zero, add_zero, h0]
    have hyy : y * (evalx s * y) = 0 :=
      mul_eq_zero_of_pi_eq_zero pi_y (by rw [map_mul, pi_y, mul_zero])
    have h1 : evalx (p * s) * y = 0 := by
      rw [← hab, add_mul, map_mul, mul_assoc (evalx p), mul_assoc (evalx q), hyy, mul_zero,
        add_zero]
    have hs : s = 0 := (mul_eq_zero.mp (evalx_mul_y_eq_zero_iff.mp h1)).resolve_left hp
    subst hs
    simp

end

section

/-- DART records `PROP_000037` (strongly connected) as **true** for `RING_000022`, with the reason
"routine computation with generic element".

The computation is exactly the word-length grading: `(y², yx)` is a *monomial* ideal, so the
grading of `ℤ⟨x,y⟩` descends to `R_22` (as the coaction `G_22` of `Def.lean`), its degree-`0` part
is `ℤ`, and `Coaction.isIdempotentElem_eq_zero_or_one` then pins every idempotent to `0` or `1`:
the degree-`0` component of an idempotent is an idempotent of `ℤ`, and if it vanishes then so does
every higher component, by induction on the degree. -/
@[dart_ring_property]
theorem P_37_R_22 : P_37 R_22 := fun _ he => G_22.isIdempotentElem_eq_zero_or_one he

end

section

open R_22

/-- Every commutator of `R_22` lies in `ker π`, since `ℤ[x]` is commutative. -/
theorem pi_commutator_R_22 (a b : R_22) : pi (a * b - b * a) = 0 := by
  rw [map_sub, map_mul, map_mul, mul_comm, sub_self]

/-- **`RING_000022` is a polynomial-identity ring** (`PROP_000051`): commutators lie in the
square-zero ideal `ker π = ℤ[x] y`, so `[x₁,x₂][x₃,x₄] = 0`. -/
@[dart_ring_property]
theorem P_51_R_22 : P_51 R_22 := by
  refine P51.P_51_of_commutator_listProd 2 ?_
  intro l hl hcomm
  match l, hl, hcomm with
  | [u, v], _, hcomm =>
    obtain ⟨a, b, rfl⟩ := hcomm u (by simp)
    obtain ⟨c, d, rfl⟩ := hcomm v (by simp)
    simpa using mul_eq_zero_of_pi_eq_zero (pi_commutator_R_22 a b) (pi_commutator_R_22 c d)

end

section

namespace R_22

open Polynomial MulOpposite

/-- The right ideals `Kᵢ = { q(x)·y : q.coeff i = 0 }` of `R_22`, as left ideals of `R_22ᵐᵒᵖ`.

This is a right ideal because right multiplication acts on `ℤ[x]·y` through the augmentation:
`(q(x)y)·a = (q · ε a)(x) · y` (`evalx_mul_y_mul`), which scales every coefficient of `q`. -/
def Kop (i : ℕ) : Submodule R_22ᵐᵒᵖ R_22ᵐᵒᵖ where
  carrier := {z | ∃ q : Polynomial ℤ, q.coeff i = 0 ∧ z.unop = evalx q * y}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨q, hq, ha⟩ ⟨q', hq', hb⟩
    exact ⟨q + q', by simp [hq, hq'], by rw [unop_add, ha, hb, map_add, add_mul]⟩
  smul_mem' := by
    rintro c a ⟨q, hq, ha⟩
    refine ⟨q * C (eps c.unop), by simp [hq], ?_⟩
    rw [smul_eq_mul, unop_mul, ha, evalx_mul_y_mul]

/-- **`PROP_000085` (finite uniform dimension) fails on the right for `RING_000022`.**

DART's reason, verbatim: *"`∑ xⁱyℤ` is an infinite direct sum of right ideals in the ring"*
(T.Y. Lam, *Lectures on Modules and Rings*, p. 329).  Since `y·a = ε(a)·y`, the right ideal
generated by `xⁱy` is just `ℤ·xⁱy`, and those are independent because the normal form
`p(x) + q(x)y` is unique (`evalx_mul_y_injective`, from the triangular model `repT`). -/
@[dart_ring_property]
theorem not_P_85_right_R_22 : ¬ P_85.right R_22 := by
  intro h
  refine h ⟨fun i => Submodule.span R_22ᵐᵒᵖ {op (evalx ((X : Polynomial ℤ) ^ i) * y)}, ?_, ?_⟩
  · intro i hcon
    have : op (evalx ((X : Polynomial ℤ) ^ i) * y) = 0 := by
      rw [← Submodule.mem_bot (R := R_22ᵐᵒᵖ), ← hcon]
      exact Submodule.mem_span_singleton_self _
    rw [← op_zero, op_inj, evalx_mul_y_eq_zero_iff] at this
    exact pow_ne_zero i Polynomial.X_ne_zero this
  · intro i
    -- the span of the `j`-th generator for `j ≠ i` sits inside `Kop i`
    have hle : (⨆ j, ⨆ _ : j ≠ i, Submodule.span R_22ᵐᵒᵖ
        {op (evalx ((X : Polynomial ℤ) ^ j) * y)}) ≤ Kop i := by
      refine iSup_le fun j => iSup_le fun hj => Submodule.span_le.2 ?_
      rintro _ rfl
      exact ⟨(X : Polynomial ℤ) ^ j, by simp [coeff_X_pow, Ne.symm hj], rfl⟩
    refine Disjoint.mono_right hle ?_
    rw [Submodule.disjoint_def]
    rintro z hz ⟨q, hq, hzq⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [smul_eq_mul, unop_mul, unop_op, evalx_mul_y_mul] at hzq
    have hqe := evalx_mul_y_injective hzq
    rw [← hqe] at hq
    simp only [coeff_mul_C, coeff_X_pow] at hq
    have hc0 : eps (unop c) = 0 := by simpa using hq
    rw [smul_eq_mul]
    refine MulOpposite.unop_injective ?_
    rw [unop_mul, unop_op, unop_zero, evalx_mul_y_mul, hc0]
    simp

end R_22

end

section

open Polynomial

/-- For a **surjective** ring hom `f : R →+* S`, the `R`-submodules of an `S`-module `M` whose
`R`-action is `r • m = f r • m` are exactly its `S`-submodules; so `S`-Noetherian gives
`R`-Noetherian.  (`isNoetherian_of_tower` is the — always available — converse.) -/
theorem isNoetherian_of_surjective_smul {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M]
    [Module R M] [Module S M] (f : R →+* S) (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (m : M), r • m = f r • m) (h : IsNoetherian S M) : IsNoetherian R M := by
  let e : Submodule R M ↪o Submodule S M :=
    OrderEmbedding.ofMapLEIff
      (fun N : Submodule R M =>
        ({ carrier := (N : Set M)
           zero_mem' := N.zero_mem
           add_mem' := fun ha hb => N.add_mem ha hb
           smul_mem' := fun s m hm => by
             obtain ⟨r, rfl⟩ := hf s
             rw [← hsmul]
             exact N.smul_mem r hm } : Submodule S M))
      (fun _ _ => Iff.rfl)
  exact isNoetherian_mk (e.dual.wellFounded wellFounded_lt)

/-- **Noetherianity for a square-zero extension whose kernel is parametrized by the quotient.**

If `f : R ↠ S` is surjective with `S` Noetherian, and there is an additive `k : S → R` with
image exactly `ker f` and `k (f z · q) = z · k q`, then `0 → S →^k R →^f S → 0` is an exact
sequence of left `R`-modules whose outer terms are `S` with `R` acting through `f`.  Hence `R`
is left Noetherian. -/
theorem isNoetherianRing_of_ker_param {R S : Type*} [Ring R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (hS : IsNoetherianRing S)
    (k : S → R) (hk_add : ∀ a b, k (a + b) = k a + k b)
    (hk_smul : ∀ (z : R) (q : S), k (f z * q) = z * k q)
    (hker : ∀ z : R, f z = 0 ↔ ∃ q, z = k q) : IsNoetherianRing R := by
  let : Module R S := Module.compHom S f
  have hsmul : ∀ (z : R) (q : S), z • q = f z * q := fun _ _ => rfl
  have hNoethS : IsNoetherian R S :=
    isNoetherian_of_surjective_smul f hf (fun z q => by rw [hsmul]; rfl)
      (by rwa [isNoetherianRing_iff] at hS)
  let toKer : S →ₗ[R] R :=
    { toFun := k
      map_add' := hk_add
      map_smul' := fun z q => by
        change k (z • q) = z • k q
        rw [hsmul, hk_smul, smul_eq_mul] }
  let piLin : R →ₗ[R] S :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun z a => by
        change f (z * a) = z • f a
        rw [hsmul, map_mul] }
  rw [isNoetherianRing_iff]
  refine isNoetherian_of_range_eq_ker toKer piLin ?_
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    change f (k q) = 0
    exact (hker _).mpr ⟨q, rfl⟩
  · intro hz
    obtain ⟨q, rfl⟩ := (hker z).mp hz
    exact ⟨q, rfl⟩

namespace R_22

/-- **`PROP_000064` (Noetherian) holds on the left for `RING_000022`** (DART `has_on_left =
true`; T.Y. Lam, *A First Course in Noncommutative Rings*, p. 21).

`0 → ℤ[x]·y → R_22 →^π ℤ[x] → 0` is exact, with `k q = q(x)·y` parametrizing the kernel;
`k (π(z)·q) = z · k q` because `y·p(x) = p(0)·y` and `y² = 0`.  Both outer terms are `ℤ[X]` with
`R_22` acting through `π`, hence Noetherian by Hilbert's basis theorem. -/
@[dart_ring_property]
theorem P_64_left_R_22 : P_64.left R_22 := by
  refine isNoetherianRing_of_ker_param pi pi_surjective inferInstance
    (fun q => evalx q * y) (fun a b => by rw [map_add, add_mul]) ?_ ?_
  · intro z q
    obtain ⟨p, q', rfl⟩ := exists_normalForm z
    have hz : pi (evalx p + evalx q' * y) = p := by
      simp [map_add, map_mul, pi_evalx, pi_y]
    have h2 : (evalx q' * y) * (evalx q * y) = 0 := by
      rw [mul_assoc, ← mul_assoc y, y_mul_evalx, mul_assoc, y_mul_y, mul_zero, mul_zero]
    rw [hz, map_mul, add_mul, h2, add_zero, mul_assoc]
  · intro z
    constructor
    · intro hz
      obtain ⟨q, hq⟩ := eq_evalx_mul_y_of_pi_eq_zero hz
      exact ⟨q, hq⟩
    · rintro ⟨q, rfl⟩
      rw [map_mul, pi_y, mul_zero]

end R_22

/-- **`PROP_000064` (Noetherian) fails on the right for `RING_000022`** (DART `has_on_right =
false`; Lam, *A First Course in Noncommutative Rings*, p. 21).  A right Noetherian ring has
finite right uniform dimension (`T_10` at `R_22ᵐᵒᵖ`), which `R_22` does not
(`not_P_85_right_R_22`).  This is the exact left/right asymmetry of the ring: right
multiplication on the ideal `ℤ[x]·y` factors through `ε : R_22 ↠ ℤ`, so that ideal is `ℤ[X]` as
a *left* module but only a `ℤ`-module on the right. -/
@[dart_ring_property]
theorem not_P_64_right_R_22 : ¬ P_64.right R_22 := fun h =>
  R_22.not_P_85_right_R_22 (T_10 (R := R_22ᵐᵒᵖ) h).1

end

section

namespace R_22

open Polynomial MulOpposite

/-- Every element of the left ideal `R·x` is `r(x)·x` for some `r`, i.e. lies in `evalx (X·ℤ[X])`
(the `y`-part dies because `y·x = 0`). -/
theorem mem_span_x {w : R_22} (hw : w ∈ Ideal.span ({x} : Set R_22)) :
    ∃ r : Polynomial ℤ, w = evalx (X * r) := by
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨p, q, rfl⟩ := exists_normalForm z
  refine ⟨p, ?_⟩
  rw [smul_eq_mul, add_mul, mul_assoc, y_mul_x, mul_zero, add_zero, mul_comm X p, map_mul,
    evalx_X]

/-- **`PROP_000073` (nonsingular) holds on the left for `RING_000022`** (DART `has_on_left =
true`; T.Y. Lam, *Lectures on Modules and Rings*, p. 249).

The single left ideal `R·x` already witnesses non-essentiality of every nonzero annihilator:
elements of `R·x` are `evalx (X·r)`, and `evalx (X r) · (p(x) + q(x)y) = evalx (X r p) +
evalx (X r q)·y`, which vanishes iff `X r p = 0` and `X r q = 0`.  For `a ≠ 0` one of `p, q` is
nonzero, so `r = 0` in the domain `ℤ[X]`: `l(a) ⊓ R·x = ⊥` while `R·x ≠ ⊥`. -/
@[dart_ring_property]
theorem P_73_left_R_22 : P_73.left R_22 := by
  intro a ha
  by_contra hne
  obtain ⟨p, q, hpq⟩ := exists_normalForm a
  have hnz : ¬ (p = 0 ∧ q = 0) := fun h => hne (by rw [hpq, h.1, h.2]; simp)
  refine ha (Ideal.span ({x} : Set R_22)) ?_ ?_
  · intro hbot
    exact x_ne_zero (by
      rw [← Submodule.mem_bot (R := R_22), ← hbot]
      exact Submodule.mem_span_singleton_self x)
  · rw [Submodule.eq_bot_iff]
    rintro w ⟨hwl, hwx⟩
    obtain ⟨r, rfl⟩ := mem_span_x hwx
    have h0 : evalx (X * r) * a = 0 := hwl a rfl
    rw [hpq, mul_add, ← map_mul, ← mul_assoc, ← map_mul] at h0
    obtain ⟨h1, h2⟩ := normalForm_eq_zero_iff.mp h0
    have hr : r = 0 := by
      rcases not_and_or.mp hnz with hp | hq
      · rcases mul_eq_zero.mp h1 with hc | hc
        · rcases mul_eq_zero.mp hc with hc' | hc'
          · exact absurd hc' X_ne_zero
          · exact hc'
        · exact absurd hc hp
      · rcases mul_eq_zero.mp h2 with hc | hc
        · rcases mul_eq_zero.mp hc with hc' | hc'
          · exact absurd hc' X_ne_zero
          · exact hc'
        · exact absurd hc hq
    rw [hr, mul_zero, map_zero]

/-- **`PROP_000073` (nonsingular) fails on the right for `RING_000022`.**

Right multiplication factors through the augmentation (`y · z = ε(z) · y`), so the *right*
annihilator of `y` is `ker ε`, which is an essential right ideal: any nonzero right ideal `K`
contains some `z ≠ 0`, and if `ε z ≠ 0` then `z·x = evalx (p·X) ≠ 0` lies in `K ∩ ker ε`. -/
@[dart_ring_property]
theorem not_P_73_right_R_22 : ¬ P_73.right R_22 := by
  intro h
  have hy : (op y : R_22ᵐᵒᵖ) ≠ 0 := by
    intro hc
    have : y = 0 := by simpa using congrArg unop hc
    exact one_ne_zero (evalx_mul_y_eq_zero_iff.mp (by simpa using this))
  refine hy (h (op y) ?_)
  intro K hK hbot
  obtain ⟨w, hwK, hw⟩ : ∃ w ∈ K, w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hK (Submodule.eq_bot_iff _ |>.mpr hc)
  obtain ⟨p, q, hpq⟩ := exists_normalForm w.unop
  by_cases hp0 : p.coeff 0 = 0
  · -- `w` already annihilates `y` on the right
    refine hw ?_
    have hmem : w ∈ leftAnnihilator ({op y} : Set R_22ᵐᵒᵖ) := by
      intro t ht
      rw [ht]
      refine MulOpposite.unop_injective ?_
      rw [unop_mul, unop_op, unop_zero, y_mul, hpq, eps_normalForm, hp0]
      simp
    rw [← Submodule.mem_bot (R := R_22ᵐᵒᵖ), ← hbot]
    exact ⟨hmem, hwK⟩
  · -- otherwise `w·x` is a nonzero element of `K ∩ l(op y)`
    have hwx : op x * w ∈ K := K.smul_mem (op x) hwK
    have hunop : (op x * w).unop = evalx (p * X) := by
      rw [unop_mul, unop_op, hpq, add_mul, mul_assoc, y_mul_x, mul_zero, add_zero, map_mul,
        evalx_X]
    have hne : op x * w ≠ 0 := by
      intro hc
      have : evalx (p * X) = 0 := by rw [← hunop, hc]; simp
      have hpx : p * X = 0 := by
        have h2 := congrArg pi this
        rwa [pi_evalx, map_zero] at h2
      rcases mul_eq_zero.mp hpx with hc' | hc'
      · exact hp0 (by rw [hc']; simp)
      · exact X_ne_zero hc'
    refine hne ?_
    have hmem : op x * w ∈ leftAnnihilator ({op y} : Set R_22ᵐᵒᵖ) := by
      intro t ht
      rw [ht]
      refine MulOpposite.unop_injective ?_
      rw [unop_mul, unop_op, unop_zero, hunop, y_mul, eps_evalx]
      simp
    rw [← Submodule.mem_bot (R := R_22ᵐᵒᵖ), ← hbot]
    exact ⟨hmem, hwx⟩

end R_22

end

section

/-! ### `RING_000022` is not right FPF (`PROP_000079`)

Take the cyclic right module `M = R/yR`, as a left `R_22ᵐᵒᵖ`-module.
Here `yR = ℤ y` (`y · a = ε(a) y`).

* `M` is faithful: if `M · r = 0` then `r ∈ ℤy`, say `r = n y`, and `x r = n·xy ∈ ℤy` forces
  `n = 0`.
* `M` is no generator: a map `M → R_R` sends `1̄` to some `c` with `c y = 0`, i.e. `π(c) = 0`
  (`π : R_22 ↠ ℤ[x]` kills `y`), so its image lies in the proper ideal `ker π = ℤ[x]y`; hence so
  does the image of any map `Mⁿ → R_R`, which therefore misses `1`. -/

namespace R_22

open Polynomial MulOpposite

theorem mem_span_op_y {z : R_22ᵐᵒᵖ} (hz : z ∈ (Ideal.span {op y} : Ideal R_22ᵐᵒᵖ)) :
    ∃ n : ℤ, unop z = nf 0 (C n) := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨p, q, hpq⟩ := exists_nf (unop a)
  refine ⟨p.coeff 0, ?_⟩
  rw [unop_mul, unop_op, hpq, y_eq_nf, nf_mul, nf_eq_iff]
  exact ⟨zero_mul _, by ring⟩

end R_22

open R_22 Polynomial MulOpposite in
/-- **`PROP_000079` (FPF) fails on the right for `RING_000022`.** -/
@[dart_ring_property]
theorem not_P_79_right_R_22 : ¬ P_79.right R_22 := by
  intro h
  set K : Ideal R_22ᵐᵒᵖ := Ideal.span {op y} with hK
  have hyK : op y ∈ K := Ideal.subset_span rfl
  have hfin : Module.Finite R_22ᵐᵒᵖ (R_22ᵐᵒᵖ ⧸ K) := inferInstance
  have hfaith : FaithfulSMul R_22ᵐᵒᵖ (R_22ᵐᵒᵖ ⧸ K) := by
    refine ⟨fun {r₁ r₂} hr => ?_⟩
    rw [← sub_eq_zero]
    have hm : ∀ a : R_22ᵐᵒᵖ, (r₁ - r₂) * a ∈ K := by
      intro a
      have h1 := hr (Submodule.Quotient.mk a)
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
        smul_eq_mul, smul_eq_mul, ← sub_mul] at h1
      exact h1
    obtain ⟨n, hn⟩ := mem_span_op_y (by simpa using hm 1)
    obtain ⟨m, hm'⟩ := mem_span_op_y (hm (op x))
    rw [unop_mul, unop_op, hn, x_eq_nf, nf_mul, nf_eq_iff] at hm'
    have hn0 : n = 0 := by
      have := congrArg (·.coeff 1) hm'.2
      simp only [mul_zero, add_zero, coeff_X_mul, coeff_C, one_ne_zero,
        ite_false] at this
      exact this
    apply unop_injective
    rw [hn, hn0, C_0, nf_zero, unop_zero]
  obtain ⟨n, f, hf⟩ := h (R_22ᵐᵒᵖ ⧸ K) hfin hfaith
  have hpi : ∀ v, pi (unop (f v)) = 0 := by
    have hsingle : ∀ (i : Fin n) (q : R_22ᵐᵒᵖ ⧸ K), pi (unop (f (Pi.single i q))) = 0 := by
      intro i q
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective K q
      have ha : (Pi.single i (Submodule.Quotient.mk a) : Fin n → R_22ᵐᵒᵖ ⧸ K)
          = a • Pi.single i (Submodule.Quotient.mk 1) := by
        rw [← Pi.single_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      have hy0 : op y • (Pi.single i (Submodule.Quotient.mk 1) : Fin n → R_22ᵐᵒᵖ ⧸ K) = 0 := by
        rw [← Pi.single_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
          (Submodule.Quotient.mk_eq_zero K).mpr hyK, Pi.single_zero]
      have hc := congrArg f hy0
      rw [map_smul, map_zero, smul_eq_mul] at hc
      have hc' := congrArg unop hc
      rw [unop_mul, unop_op, unop_zero] at hc'
      obtain ⟨p, q, hpq⟩ := exists_nf (unop (f (Pi.single i (Submodule.Quotient.mk 1))))
      rw [hpq, y_eq_nf, nf_mul, ← nf_zero, nf_eq_iff] at hc'
      have hp : p = 0 := by simpa using hc'.2
      rw [ha, map_smul, smul_eq_mul, unop_mul, map_mul, hpq, pi_nf, hp, zero_mul]
    intro v
    rw [← Finset.univ_sum_single v, map_sum, Finset.unop_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ => hsingle i (v i)
  obtain ⟨v, hv⟩ := hf 1
  have := hpi v
  rw [hv, unop_one, map_one] at this
  exact one_ne_zero this

end

section

/-! ### `RING_000022` is a UGP ring on both sides (`PROP_000157`)

Write `nf p q = p(x) + q(x)·y`, `nf p q · nf p' q' = nf (p p') (p q' + p'(0) q)`; `nf p q` is a
unit as soon as `p` is (inverse `nf p⁻¹ …`; here `p = ±1`).

* **Left** (`Ra = Rb`, `a = s b`, `b = t a`).  If `π(a) ≠ 0` then `π(s) π(t) = 1`, so `s` is a unit.
  If `π(a) = 0` then `π(b) = 0`, and the `y`-parts satisfy `M = π(s) N`, `N = π(t) M` in the domain
  `ℤ[x]`: either `M = N = 0`, or `π(s)` is a unit and `nf (π s) 0` works.
* **Right** (`aR = bR`, `a = b s`, `b = a t`).  If `π(a) ≠ 0`, again `s` is a unit.  If `π(a) = 0`
  then `M = s(0)·N`, `N = t(0)·M` over `ℤ`, so `M = N = 0` or `s(0) = ±1` and `nf (s(0)) 0` works. -/

namespace R_22

open Polynomial

theorem isUnit_nf {p : Polynomial ℤ} (hp : IsUnit p) (q : Polynomial ℤ) : IsUnit (nf p q) := by
  obtain ⟨e, he, rfl⟩ := Polynomial.isUnit_iff.mp hp
  have hee : e * e = 1 := by
    rcases Int.isUnit_iff.mp he with rfl | rfl <;> rfl
  refine ⟨⟨nf (C e) q, nf (C e) (-q), ?_, ?_⟩, rfl⟩
  · rw [nf_mul, coeff_C_zero, ← C_mul, hee, C_1, ← nf_one, nf_eq_iff]
    exact ⟨rfl, by ring⟩
  · rw [nf_mul, coeff_C_zero, ← C_mul, hee, C_1, ← nf_one, nf_eq_iff]
    exact ⟨rfl, by ring⟩

theorem isUnit_of_mul_cancel {A s t : Polynomial ℤ} (hA : A ≠ 0) (h : A = s * (t * A)) :
    IsUnit s := by
  have h1 : (s * t - 1) * A = 0 := by rw [sub_mul, mul_assoc, ← h, one_mul, sub_self]
  have h2 : s * t = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hA)
  exact IsUnit.of_mul_eq_one t h2

end R_22

open R_22 Polynomial in
/-- **`PROP_000157` (UGP) holds on the left for `RING_000022`.** -/
@[dart_ring_property]
theorem P_157_left_R_22 : P_157.left R_22 := by
  intro a b hab
  obtain ⟨s, hs⟩ : ∃ s, a = s * b := by
    have : a ∈ {x : R_22 | ∃ r, x = r * a} := ⟨1, (one_mul a).symm⟩
    rwa [hab] at this
  obtain ⟨t, ht⟩ : ∃ t, b = t * a := by
    have : b ∈ {x : R_22 | ∃ r, x = r * b} := ⟨1, (one_mul b).symm⟩
    rwa [← hab] at this
  obtain ⟨A, M, rfl⟩ := exists_nf a
  obtain ⟨B, N, rfl⟩ := exists_nf b
  obtain ⟨s₁, s₂, rfl⟩ := exists_nf s
  obtain ⟨t₁, t₂, rfl⟩ := exists_nf t
  rw [nf_mul, nf_eq_iff] at hs ht
  by_cases hA : A = 0
  · subst hA
    have hB : B = 0 := by rw [ht.1, mul_zero]
    subst hB
    simp only [coeff_zero, C_0, zero_mul, add_zero] at hs ht
    by_cases hM : M = 0
    · subst hM
      have hN : N = 0 := by rw [ht.2, mul_zero]
      subst hN
      exact ⟨1, isUnit_one, by rw [one_mul]⟩
    · have hu : IsUnit s₁ := isUnit_of_mul_cancel hM (by rw [← ht.2]; exact hs.2)
      refine ⟨nf s₁ 0, isUnit_nf hu 0, ?_⟩
      rw [nf_mul, nf_eq_iff]
      exact ⟨by ring, by rw [hs.2]; simp⟩
  · have hu : IsUnit s₁ := isUnit_of_mul_cancel hA (by rw [← ht.1]; exact hs.1)
    exact ⟨nf s₁ s₂, isUnit_nf hu s₂, by rw [nf_mul, nf_eq_iff]; exact hs⟩

open R_22 Polynomial MulOpposite in
/-- **`PROP_000157` (UGP) holds on the right for `RING_000022`.** -/
@[dart_ring_property]
theorem P_157_right_R_22 : P_157.right R_22 := by
  intro a' b' hab
  obtain ⟨s', hs⟩ : ∃ s, a' = s * b' := by
    have : a' ∈ {x : R_22ᵐᵒᵖ | ∃ r, x = r * a'} := ⟨1, (one_mul a').symm⟩
    rwa [hab] at this
  obtain ⟨t', ht⟩ : ∃ t, b' = t * a' := by
    have : b' ∈ {x : R_22ᵐᵒᵖ | ∃ r, x = r * b'} := ⟨1, (one_mul b').symm⟩
    rwa [← hab] at this
  have hs' := congrArg unop hs
  have ht' := congrArg unop ht
  rw [unop_mul] at hs' ht'
  obtain ⟨A, M, ha⟩ := exists_nf (unop a')
  obtain ⟨B, N, hb⟩ := exists_nf (unop b')
  obtain ⟨s₁, s₂, hs₀⟩ := exists_nf (unop s')
  obtain ⟨t₁, t₂, ht₀⟩ := exists_nf (unop t')
  rw [ha, hb, hs₀, nf_mul, nf_eq_iff] at hs'
  rw [ha, hb, ht₀, nf_mul, nf_eq_iff] at ht'
  suffices ∃ u : R_22, IsUnit u ∧ nf A M = nf B N * u by
    obtain ⟨u, hu, hau⟩ := this
    have hu' : IsUnit (op u) := by
      obtain ⟨v, rfl⟩ := hu
      exact ⟨⟨op (v : R_22), op ↑v⁻¹, by rw [← op_mul, v.inv_mul, op_one],
        by rw [← op_mul, v.mul_inv, op_one]⟩, rfl⟩
    refine ⟨op u, hu', ?_⟩
    apply unop_injective
    rw [unop_mul, unop_op, ha, hau, hb]
  by_cases hA : A = 0
  · subst hA
    have hB : B = 0 := by rw [ht'.1, zero_mul]
    subst hB
    simp only [zero_mul, zero_add] at hs' ht'
    by_cases hM : M = 0
    · subst hM
      have hN : N = 0 := by rw [ht'.2, mul_zero]
      subst hN
      exact ⟨1, isUnit_one, by rw [mul_one]⟩
    · have hu : IsUnit (C (s₁.coeff 0)) := isUnit_of_mul_cancel hM (by
        rw [← ht'.2]; exact hs'.2)
      refine ⟨nf (C (s₁.coeff 0)) 0, isUnit_nf hu 0, ?_⟩
      rw [nf_mul, nf_eq_iff]
      exact ⟨by ring, by rw [hs'.2]; simp⟩
  · have hu : IsUnit s₁ := by
      refine isUnit_of_mul_cancel (t := t₁) hA ?_
      calc A = B * s₁ := hs'.1
        _ = A * t₁ * s₁ := by rw [← ht'.1]
        _ = s₁ * (t₁ * A) := by ring
    exact ⟨nf s₁ s₂, isUnit_nf hu s₂, by rw [nf_mul, nf_eq_iff]; exact hs'⟩

end

section

/-! ### `RING_000022` satisfies ACC on principal right ideals (`PROP_000088`)

Write `a = nf p q = p(x) + q(x)·y`; `a R ⊆ b R` means `a = b t`, i.e. `p = p' t₁` and
`q = p' t₂ + t₁(0) q'` for `b = nf p' q'`, `t = nf t₁ t₂`.  Measure a generator by

* `(0, deg p, |lc p|)` if `p ≠ 0`;
* `(1, 0, |lc q|)` if `p = 0 ≠ q`;
* `(2, 0, 0)` if `a = 0`,

in `ℕ ×ₗ ℕ ×ₗ ℕ`.  A strict inclusion `aR ⊊ bR` strictly lowers the measure (`measure_lt`):
if `p ≠ 0` then `p' ∣ p`, and equal degree and `|lc|` force `t₁ = ±1`, making `t` a unit and
`aR = bR`; if `p = p' = 0` then `q = t₁(0)·q'` over `ℤ`, and `|t₁(0)| = 1` again gives `aR = bR`.
So the measure of the chosen generator is strictly antitone on principal right ideals, and
`ℕ ×ₗ ℕ ×ₗ ℕ` is well-founded. -/

namespace R_22

open Polynomial MulOpposite

/-- The measure of the generator `nf p q`. -/
noncomputable def measure' (p q : Polynomial ℤ) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  if p ≠ 0 then toLex (0, toLex (p.natDegree, p.leadingCoeff.natAbs))
  else if q ≠ 0 then toLex (1, toLex (0, q.leadingCoeff.natAbs))
  else toLex (2, toLex (0, 0))

theorem natAbs_eq_one_of_isUnit_aux {c : ℤ} (h : c.natAbs = 1) : IsUnit (C c) := by
  rcases Int.natAbs_eq c with hc | hc <;> rw [h] at hc <;> subst hc
  · exact isUnit_one
  · exact (isUnit_one.neg).map C

theorem measure_lt {p q p' q' t₁ t₂ : Polynomial ℤ}
    (hab : nf p q = nf p' q' * nf t₁ t₂)
    (hn : ¬ ∃ t' : R_22, nf p' q' = nf p q * t') :
    measure' p' q' < measure' p q := by
  have hab0 := hab
  rw [nf_mul, nf_eq_iff] at hab
  obtain ⟨hp, hq⟩ := hab
  by_cases hp0 : p = 0
  · have hp'0 : p' = 0 ∨ t₁ = 0 := mul_eq_zero.mp (hp ▸ hp0)
    by_cases hp'0' : p' = 0
    · subst hp0 hp'0'
      simp only [zero_mul, zero_add] at hq
      by_cases hq0 : q = 0
      · have hq'0 : q' ≠ 0 := by
          rintro rfl
          exact hn ⟨0, by rw [mul_zero, nf_zero]⟩
        simp [measure', hq0, hq'0, Prod.Lex.lt_iff]
      · have hm : t₁.coeff 0 ≠ 0 := fun h => hq0 (by rw [hq, h, C_0, zero_mul])
        have hq'0 : q' ≠ 0 := fun h => hq0 (by rw [hq, h, mul_zero])
        have hlc : q.leadingCoeff.natAbs = (t₁.coeff 0).natAbs * q'.leadingCoeff.natAbs := by
          rw [hq, leadingCoeff_mul, leadingCoeff_C, Int.natAbs_mul]
        have hlc' : q'.leadingCoeff.natAbs ≠ 0 := by
          simpa using hq'0
        have hlt : q'.leadingCoeff.natAbs < q.leadingCoeff.natAbs := by
          rw [hlc]
          rcases Nat.lt_or_ge 1 (t₁.coeff 0).natAbs with h2 | h2
          · exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hlc') h2
          · exfalso
            have h1 : (t₁.coeff 0).natAbs = 1 := by
              have := Int.natAbs_pos.mpr hm
              omega
            obtain ⟨u, hu⟩ := natAbs_eq_one_of_isUnit_aux h1
            refine hn ⟨nf (C (t₁.coeff 0)) 0, ?_⟩
            rw [nf_mul, nf_eq_iff, hq]
            refine ⟨by ring, ?_⟩
            have hcc : C (t₁.coeff 0) * C (t₁.coeff 0) = 1 := by
              rw [← C_mul, ← Int.natAbs_mul_self' (t₁.coeff 0), h1]; rfl
            calc q' = C (t₁.coeff 0) * C (t₁.coeff 0) * q' := by rw [hcc, one_mul]
              _ = _ := by simp; ring
        simp [measure', hq0, hq'0, Prod.Lex.lt_iff, hlt]
    · by_cases hq0 : q = 0 <;> simp [measure', hp0, hp'0', hq0, Prod.Lex.lt_iff]
  · have hp'0 : p' ≠ 0 := fun h => hp0 (by rw [hp, h, zero_mul])
    have ht0 : t₁ ≠ 0 := fun h => hp0 (by rw [hp, h, mul_zero])
    have hdeg : p.natDegree = p'.natDegree + t₁.natDegree := by rw [hp, natDegree_mul hp'0 ht0]
    have hlc : p.leadingCoeff.natAbs = p'.leadingCoeff.natAbs * t₁.leadingCoeff.natAbs := by
      rw [hp, leadingCoeff_mul, Int.natAbs_mul]
    have key : p'.natDegree < p.natDegree ∨
        p'.natDegree = p.natDegree ∧ p'.leadingCoeff.natAbs < p.leadingCoeff.natAbs := by
      rcases Nat.eq_zero_or_pos t₁.natDegree with hd | hd
      · right
        refine ⟨by omega, ?_⟩
        have hlc' : p'.leadingCoeff.natAbs ≠ 0 := by simpa using hp'0
        have ht1 : t₁.leadingCoeff.natAbs ≠ 0 := by simpa using ht0
        rw [hlc]
        rcases Nat.lt_or_ge 1 t₁.leadingCoeff.natAbs with h2 | h2
        · exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hlc') h2
        · exfalso
          have h1 : t₁.leadingCoeff.natAbs = 1 := by omega
          have htC : t₁ = C t₁.leadingCoeff := by
            rw [leadingCoeff, hd]; exact eq_C_of_natDegree_eq_zero hd
          have hu : IsUnit t₁ := htC ▸ natAbs_eq_one_of_isUnit_aux h1
          obtain ⟨v, hv⟩ := isUnit_nf hu t₂
          refine hn ⟨↑v⁻¹, ?_⟩
          rw [hab0, ← hv, Units.mul_inv_cancel_right]
      · left; omega
    simp [measure', hp0, hp'0, Prod.Lex.lt_iff, key]

end R_22

open R_22 MulOpposite in
/-- **`PROP_000088` (ACC on principal ideals) holds on the right for `RING_000022`.** -/
@[dart_ring_property]
theorem P_88_right_R_22 : P_88.right R_22 := by
  change WellFoundedGT {I : Ideal R_22ᵐᵒᵖ // I.IsPrincipal}
  let gen : {I : Ideal R_22ᵐᵒᵖ // I.IsPrincipal} → R_22ᵐᵒᵖ := fun I => I.property.principal.choose
  have hgen : ∀ I : {I : Ideal R_22ᵐᵒᵖ // I.IsPrincipal}, I.val = Ideal.span {gen I} :=
    fun I => I.property.principal.choose_spec
  let μ : {I : Ideal R_22ᵐᵒᵖ // I.IsPrincipal} → ℕ ×ₗ ℕ ×ₗ ℕ :=
    fun I => measure' (pi (unop (gen I))) (ycoeff (unop (gen I)))
  refine StrictAnti.wellFoundedGT (f := μ) fun I J hIJ => ?_
  have hle : I.val ≤ J.val := hIJ.le
  have hnle : ¬ J.val ≤ I.val := fun h => hIJ.not_ge h
  have hgI : gen I ∈ J.val := hle (by rw [hgen I]; exact Ideal.subset_span rfl)
  rw [hgen J] at hgI
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hgI
  refine measure_lt (t₁ := pi (unop r)) (t₂ := ycoeff (unop r)) ?_ ?_
  · rw [← eq_nf (unop (gen I)), ← eq_nf (unop (gen J)), ← eq_nf (unop r), ← hr, unop_mul]
  · rintro ⟨t', ht'⟩
    apply hnle
    rw [hgen J, Ideal.span_singleton_le_iff_mem, hgen I]
    rw [← eq_nf (unop (gen J)), ← eq_nf (unop (gen I))] at ht'
    refine Ideal.mem_span_singleton'.mpr ⟨op t', ?_⟩
    apply unop_injective
    rw [unop_mul, unop_op, ht']

end

section

/-! ### `RING_000022` is left Ore but not right Ore (`PROP_000094`)

Write `nf f g = f(x) + g(x)·y`, `nf f g · nf h k = nf (f h) (f k + h(0) g)`.

* `nf f g` with `f(0) ≠ 0` is regular (`mem_nonZeroDivisors_of_coeff`), and a regular `nf f g`
  has `f(0) ≠ 0` (else `y · nf f g = 0`).
* **Left Ore.**  For `r = nf h k` and regular `s = nf f g`, `s' = f(0) f` is regular and
  `r' = nf (f(0) h) (f k - h g)` satisfies `s' r = r' s`.
* **Not right Ore.**  `s = x + 2` is regular; `y s' = s r'` gives `s'(0)·y = (x+2)·r'`, whose
  `y`-part `(X+2)·b' = s'(0)` forces `s'(0) = 0` (evaluate at `-2`), so `y s' = 0` and `s'` is not
  regular. -/

namespace R_22

open Polynomial

theorem mem_nonZeroDivisors_of_coeff {f g : Polynomial ℤ} (hf : f.coeff 0 ≠ 0) :
    nf f g ∈ nonZeroDivisors R_22 := by
  have hf0 : f ≠ 0 := fun h => hf (by rw [h, coeff_zero])
  have hC : C (f.coeff 0) ≠ 0 := C_ne_zero.mpr hf
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨a, b, rfl⟩ := exists_nf z
    rw [nf_mul, ← nf_zero, nf_eq_iff] at hz
    obtain ⟨h1, h2⟩ := hz
    have ha : a = 0 := (mul_eq_zero.mp h1).resolve_left hf0
    rw [ha, coeff_zero, C_0, zero_mul, add_zero] at h2
    have hb : b = 0 := (mul_eq_zero.mp h2).resolve_left hf0
    rw [ha, hb, nf_zero]
  · obtain ⟨a, b, rfl⟩ := exists_nf z
    rw [nf_mul, ← nf_zero, nf_eq_iff] at hz
    obtain ⟨h1, h2⟩ := hz
    have ha : a = 0 := (mul_eq_zero.mp h1).resolve_right hf0
    rw [ha, zero_mul, zero_add] at h2
    have hb : b = 0 := (mul_eq_zero.mp h2).resolve_left hC
    rw [ha, hb, nf_zero]

theorem y_ne_zero : y ≠ 0 := by
  rw [y_eq_nf, ← nf_zero, Ne, nf_eq_iff]
  exact fun h => one_ne_zero h.2

theorem y_mul_nf (f g : Polynomial ℤ) : y * nf f g = nf 0 (C (f.coeff 0)) := by
  rw [y_eq_nf, nf_mul, nf_eq_iff]
  exact ⟨zero_mul _, by ring⟩

theorem coeff_ne_zero_of_mem {f g : Polynomial ℤ} (hs : nf f g ∈ nonZeroDivisors R_22) :
    f.coeff 0 ≠ 0 := by
  intro h
  apply y_ne_zero
  refine (mem_nonZeroDivisors_iff.mp hs).2 y ?_
  rw [y_mul_nf, h, C_0, nf_zero]

end R_22

open R_22 Polynomial in
/-- **`PROP_000094` (Ore) holds on the left for `RING_000022`.** -/
@[dart_ring_property]
theorem P_94_left_R_22 : P_94.left R_22 := by
  refine OreLocalization.nonempty_oreSet_iff.mpr ⟨fun r₁ r₂ s hrs => ⟨1, ?_⟩, fun r s => ?_⟩
  · have h : (r₁ - r₂) * (s : R_22) = 0 := by rw [sub_mul, hrs, sub_self]
    have := (mem_nonZeroDivisors_iff.mp s.property).2 _ h
    rw [Submonoid.coe_one, one_mul, one_mul, ← sub_eq_zero]
    exact this
  · obtain ⟨f, g, hs⟩ := exists_nf (s : R_22)
    obtain ⟨h, k, rfl⟩ := exists_nf r
    have hc : f.coeff 0 ≠ 0 := coeff_ne_zero_of_mem (hs ▸ s.property)
    have hs' : (C (f.coeff 0) * f).coeff 0 ≠ 0 := by
      rw [coeff_C_mul]; exact mul_ne_zero hc hc
    refine ⟨nf (C (f.coeff 0) * h) (f * k - h * g),
      ⟨nf (C (f.coeff 0) * f) 0, mem_nonZeroDivisors_of_coeff hs'⟩, ?_⟩
    rw [hs]
    change nf _ _ * nf h k = nf _ _ * nf f g
    rw [nf_mul, nf_mul, nf_eq_iff]
    exact ⟨by ring, by ring⟩

open R_22 Polynomial MulOpposite in
/-- **`PROP_000094` (Ore) fails on the right for `RING_000022`.** -/
@[dart_ring_property]
theorem not_P_94_right_R_22 : ¬ P_94.right R_22 := by
  intro h
  obtain ⟨-, hore⟩ := OreLocalization.nonempty_oreSet_iff.mp h
  have hs : nf (X + 2) 0 ∈ nonZeroDivisors R_22 := mem_nonZeroDivisors_of_coeff (by simp)
  obtain ⟨r', s', heq⟩ := hore (op y) ⟨op (nf (X + 2) 0), DartLean.OreCentralMultiple.op_mem_nonZeroDivisors hs⟩
  have heq' := congrArg unop heq
  simp only [unop_mul, unop_op] at heq'
  have hs'mem := DartLean.OreCentralMultiple.unop_mem_nonZeroDivisors s'.property
  obtain ⟨a, b, hab⟩ := exists_nf (unop (s' : R_22ᵐᵒᵖ))
  obtain ⟨c, d, hcd⟩ := exists_nf (unop r')
  rw [hab, hcd, y_mul_nf, nf_mul, nf_eq_iff] at heq'
  obtain ⟨-, h2⟩ := heq'
  have ha : a.coeff 0 = 0 := by
    have := congrArg (eval (-2)) h2
    simpa using this
  exact coeff_ne_zero_of_mem (hab ▸ hs'mem) ha

end

section

namespace R_22

/-- Commutators of `R_22` lie in `ker π = (y) = J(R_22)`. -/
theorem commutator_mem_jacobson (a b : R_22) : a * b - b * a ∈ Ring.jacobson R_22 := by
  rw [R_22_jacobson_eq, ← ker_pi_eq_span_y, RingHom.mem_ker, map_sub, map_mul, map_mul, mul_comm,
    sub_self]

end R_22

/-- **`RING_000022` is left quasi-duo (`PROP_000096`)**: commutators lie in `J(R)`. -/
@[dart_ring_property]
theorem P_96_left_R_22 : P_96.left R_22 :=
  DartLean.P_96_of_commutator_mem_jacobson R_22.commutator_mem_jacobson

/-- **`RING_000022` is right quasi-duo (`PROP_000096`)**: the same argument in `R_22ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem P_96_right_R_22 : P_96.right R_22 := by
  refine DartLean.P_96_of_commutator_mem_jacobson (R := R_22ᵐᵒᵖ) fun x y => ?_
  have h : x * y - y * x = MulOpposite.op (-(x.unop * y.unop - y.unop * x.unop)) := by
    simp
  rw [h]
  refine (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff).mpr ?_
  exact Ring.jacobson R_22 |>.neg_mem (R_22.commutator_mem_jacobson _ _)

end

section

/-- **`RING_000022` has zero left socle** (`PROP_000100`): a minimal left ideal `S` would satisfy
`S = 2S = 2ⁿS ⊆ ⋂ 2ⁿ R = 0` (`R_22.twoAdicSep`). -/
@[dart_ring_property]
theorem not_P_100_left_R_22 : ¬ P_100.left R_22 := fun h =>
  h (socle_eq_bot_of_twoAdicSep R_22 R_22.twoAdicSep)

/-- **`RING_000022` has zero right socle** (`PROP_000100`): the same argument in `R_22ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem not_P_100_right_R_22 : ¬ P_100.right R_22 := fun h =>
  h (socle_eq_bot_of_twoAdicSep R_22ᵐᵒᵖ R_22.twoAdicSep.op)

end

section

/-- `ℤ⟨x, y⟩` is countable (words in two letters with integer coefficients). -/
theorem countable_DieudonneFree : Countable DieudonneFree := by
  have h1 : Countable (FreeMonoid (Fin 2)) := Function.Injective.countable (f := FreeMonoid.toList) (fun _ _ => FreeMonoid.ext)
  have h2 : Countable (MonoidAlgebra ℤ (FreeMonoid (Fin 2))) :=
    Function.Injective.countable (f := MonoidAlgebra.coeff) (fun a b => by
      cases a; cases b; simp)
  exact Countable.of_equiv _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid).toEquiv.symm

/-- `R_22` is countable, being a quotient of the countable ring `ℤ⟨x, y⟩`. -/
@[dart_ring_property]
theorem P_149_R_22 : P_149 R_22 := by
  dsimp [P_149]
  have := countable_DieudonneFree
  exact R_22.mk_surjective.countable

end

section

/-! ### `RING_000022` is Armendariz (`PROP_000155`)

Write elements as `nf a b = a(x) + b(x)·y` with `nf a b · nf c d = nf (ac) (ad + c(0) b)`.
Let `f g = 0` in `R_22[t]` and read off coefficientwise with the additive maps `π` (the `ℤ[x]`
part), `ycoeff` (the `y` part) and `C ∘ ε` (`c ↦ c(0)`), into the domain `ℤ[x]`
(`McCoy.coeff_vanish_twisted`):

* if some `π(g_j) ≠ 0` then every `π(f_i) = 0`; then either some `g_j(0) ≠ 0`, forcing every
  `ycoeff(f_i) = 0`, i.e. `f = 0`, or every `g_j(0) = 0`, and `f_i g_j = nf 0 (g_j(0) b_i) = 0`;
* if every `π(g_j) = 0`, then either some `ycoeff(g_j) ≠ 0`, forcing every `π(f_i) = 0` and
  `f_i g_j = 0` (`(ℤ[x]y)² = 0`), or `g = 0`. -/

namespace R_22

open Polynomial

/-- `c ↦ C (ε c)`, as an additive map `R_22 →+ ℤ[x]`. -/
noncomputable def epsC : R_22 →+ Polynomial ℤ := ((C : ℤ →+* Polynomial ℤ).comp eps).toAddMonoidHom

@[simp] theorem epsC_apply (z : R_22) : epsC z = C (eps z) := rfl

end R_22

open R_22 Polynomial in
/-- **`PROP_000155` (Armendariz) holds for `RING_000022`.** -/
@[dart_ring_property]
theorem P_155_R_22 : P_155 R_22 := by
  intro f g hfg i j
  by_cases hG1 : ∃ j₁, pi (g.coeff j₁) ≠ 0
  · obtain ⟨j₁, hj₁⟩ := hG1
    have hF1 : ∀ i, pi.toAddMonoidHom (f.coeff i) = 0 :=
      McCoy.coeff_vanish_twisted pi.toAddMonoidHom pi.toAddMonoidHom pi.toAddMonoidHom
        (fun _ => True) (fun _ => True) (fun u s _ _ => by simp [mul_comm])
        (fun _ => trivial) (fun _ => trivial) hfg hj₁
    by_cases hE : ∃ j₂, eps (g.coeff j₂) ≠ 0
    · obtain ⟨j₂, hj₂⟩ := hE
      have hB : ∀ i, ycoeff (f.coeff i) = 0 :=
        McCoy.coeff_vanish_twisted ycoeff epsC ycoeff (fun u => pi u = 0) (fun _ => True)
          (fun u s hu _ => by
            obtain ⟨a, b, rfl⟩ := exists_nf u
            obtain ⟨c, d, rfl⟩ := exists_nf s
            rw [pi_nf] at hu
            rw [nf_mul, ycoeff_nf, ycoeff_nf, epsC_apply, eps_nf, hu, zero_mul, zero_add])
          (fun i => hF1 i) (fun _ => trivial) hfg (by simpa using hj₂)
      have hf0 : f.coeff i = 0 := by
        rw [eq_nf (f.coeff i), hB i, show pi (f.coeff i) = 0 from hF1 i, nf_zero]
      rw [hf0, zero_mul]
    · push Not at hE
      rw [eq_nf (f.coeff i), eq_nf (g.coeff j), nf_mul, show pi (f.coeff i) = 0 from hF1 i]
      have h0 : (pi (g.coeff j)).coeff 0 = 0 := by rw [← eps_nf, ← eq_nf]; exact hE j
      rw [h0, C_0, zero_mul, zero_mul, zero_mul, add_zero, nf_zero]
  · push Not at hG1
    by_cases hY : ∃ j₂, ycoeff (g.coeff j₂) ≠ 0
    · obtain ⟨j₂, hj₂⟩ := hY
      have hA : ∀ i, pi.toAddMonoidHom (f.coeff i) = 0 :=
        McCoy.coeff_vanish_twisted ycoeff ycoeff pi.toAddMonoidHom (fun _ => True)
          (fun s => pi s = 0)
          (fun u s _ hs => by
            obtain ⟨a, b, rfl⟩ := exists_nf u
            obtain ⟨c, d, rfl⟩ := exists_nf s
            rw [pi_nf] at hs
            rw [nf_mul, ycoeff_nf, ycoeff_nf, hs, RingHom.toAddMonoidHom_eq_coe,
              AddMonoidHom.coe_ofClass, pi_nf]
            simp [mul_comm])
          (fun _ => trivial) (fun j => hG1 j) hfg hj₂
      rw [eq_nf (f.coeff i), eq_nf (g.coeff j), nf_mul, show pi (f.coeff i) = 0 from hA i,
        hG1 j]
      simp
    · push Not at hY
      have hg0 : g.coeff j = 0 := by rw [eq_nf (g.coeff j), hG1 j, hY j, nf_zero]
      rw [hg0, mul_zero]

end

section

/-! ### `RING_000022` is right semi-Noetherian (`PROP_000176`)

Every nonzero right ideal `N` of `R_22` has a maximal submodule.  The engine
(`exists_cover_of_character`): if an additive "character" `θ : N → F` into a field satisfies
`θ(n r) = θ(n)·σ(r)` for a surjective ring map `σ : R → F` and is nonzero on `N`, then
`{n ∈ N | θ n = 0}` is a maximal submodule of `N`.  Two characters cover all cases
(`K = ℤ[x]y` with `R/K = ℤ[x]`, and `R` acting on `K_R` through `ε`):

* if `π(N) ≠ 0`, pick `n₀ ∈ N` with `p = π(n₀) ≠ 0`, an integer `a` with `p(a) ≠ 0` and a prime
  `ℓ > |p(a)|`; then `θ = σ = (ev_a mod ℓ) ∘ π`;
* if `π(N) = 0`, then `N ⊆ ℤ[x]y` and `N` acts through `ε`; pick a coefficient index `i` where
  some element of `N` has nonzero `y`-part coefficient, let `dℤ` be the image of
  `n ↦ ycoeff(n)ᵢ`, and take `θ(n) = (ycoeff(n)ᵢ / d) mod 2`, `σ = ε mod 2`. -/

/-- **A character makes a maximal submodule.** -/
theorem exists_cover_of_character {A : Type*} [Ring A] {F : Type*} [Field F] (σ : A →+* F)
    (hσ : Function.Surjective σ) (θ : A → F) (N : Ideal A)
    (hadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hmul : ∀ r, ∀ n ∈ N, θ (r * n) = σ r * θ n)
    {n₀ : A} (hn₀ : n₀ ∈ N) (hθ : θ n₀ ≠ 0) :
    ∃ M : Ideal A, M ≤ N ∧ M ≠ N ∧ ∀ M' : Ideal A, M ≤ M' → M' ≤ N → M' = M ∨ M' = N := by
  have h0 : θ 0 = 0 := by
    have := hmul 0 n₀ hn₀
    rwa [zero_mul, map_zero, zero_mul] at this
  let M : Ideal A :=
    { carrier := {n | n ∈ N ∧ θ n = 0}
      zero_mem' := ⟨N.zero_mem, h0⟩
      add_mem' := fun {a b} ha hb => ⟨N.add_mem ha.1 hb.1, by
        rw [hadd a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun c n hn => ⟨N.smul_mem c hn.1, by
        rw [smul_eq_mul, hmul c n hn.1, hn.2, mul_zero]⟩ }
  refine ⟨M, fun n hn => hn.1, fun h => hθ (h ▸ hn₀ : n₀ ∈ M).2, fun M' h1 h2 => ?_⟩
  by_cases hall : ∀ n ∈ M', θ n = 0
  · exact Or.inl (le_antisymm (fun n hn => ⟨h2 hn, hall n hn⟩) h1)
  · push Not at hall
    obtain ⟨n', hn'M, hn'⟩ := hall
    refine Or.inr (le_antisymm h2 fun w hw => ?_)
    obtain ⟨r, hr⟩ := hσ (θ w / θ n')
    have hrn : -r * n' ∈ N := N.mul_mem_left _ (h2 hn'M)
    have hv : w + -r * n' ∈ M := ⟨N.add_mem hw hrn, by
      rw [hadd w hw _ hrn, hmul _ _ (h2 hn'M), map_neg, hr, neg_mul, div_mul_cancel₀ _ hn',
        add_neg_cancel]⟩
    have := M'.add_mem (h1 hv) (M'.mul_mem_left r hn'M)
    rwa [add_assoc, neg_mul, neg_add_cancel, add_zero] at this

namespace R_22

open Polynomial MulOpposite

/-- `π ∘ unop`, a ring map out of `R_22ᵐᵒᵖ` (the target is commutative). -/
noncomputable def piOp : R_22ᵐᵒᵖ →+* Polynomial ℤ :=
  pi.fromOpposite fun _ _ => Commute.all _ _

/-- `ε ∘ unop`. -/
noncomputable def epsOp : R_22ᵐᵒᵖ →+* ℤ :=
  eps.fromOpposite fun _ _ => Commute.all _ _

@[simp] theorem piOp_apply (z : R_22ᵐᵒᵖ) : piOp z = pi (unop z) := rfl

@[simp] theorem epsOp_apply (z : R_22ᵐᵒᵖ) : epsOp z = eps (unop z) := rfl

theorem ycoeff_mul_of_pi_eq_zero {n : R_22} (hn : pi n = 0) (r : R_22) :
    ycoeff (n * r) = ycoeff n * C (eps r) := by
  obtain ⟨p, q, rfl⟩ := exists_nf n
  obtain ⟨a, b, rfl⟩ := exists_nf r
  rw [pi_nf] at hn
  subst hn
  rw [nf_mul, ycoeff_nf, ycoeff_nf, eps_nf]
  ring

end R_22

open R_22 Polynomial MulOpposite in
/-- **`PROP_000176` (semi-Noetherian) holds on the right for `RING_000022`.** -/
@[dart_ring_property]
theorem P_176_right_R_22 : P_176.right R_22 := by
  intro N hN
  by_cases hA : ∃ n ∈ N, piOp n ≠ 0
  · obtain ⟨n₀, hn₀, hp⟩ := hA
    set p := piOp n₀
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset p.roots.toFinset
    have hpa : p.eval a ≠ 0 := fun h =>
      ha (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h))
    obtain ⟨ℓ, hℓ, hℓp⟩ := Nat.exists_infinite_primes ((p.eval a).natAbs + 1)
    have : Fact ℓ.Prime := ⟨hℓp⟩
    set ev : Polynomial ℤ →+* ZMod ℓ := eval₂RingHom (Int.castRingHom (ZMod ℓ)) (a : ZMod ℓ)
    have hev : Function.Surjective (ev.comp piOp) := fun c => by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
      refine ⟨op (nf (C k) 0), ?_⟩
      simp [ev]
    refine exists_cover_of_character (ev.comp piOp) hev (ev.comp piOp) N
      (fun a _ b _ => map_add _ a b) (fun r n _ => map_mul _ r n) hn₀ ?_
    change ev p ≠ 0
    have hev_p : ev p = ((p.eval a : ℤ) : ZMod ℓ) := by
      simp only [ev, coe_eval₂RingHom]
      exact eval₂_hom (Int.castRingHom (ZMod ℓ)) a
    rw [hev_p, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hdvd
    have := Int.natAbs_le_of_dvd_ne_zero hdvd hpa
    simp at this
    omega
  · push Not at hA
    obtain ⟨n₁, hn₁, hn₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    have hy₁ : ycoeff (unop n₁) ≠ 0 := by
      intro h
      apply hn₁0
      apply unop_injective
      rw [eq_nf (unop n₁), h, show pi (unop n₁) = 0 from hA n₁ hn₁, nf_zero, unop_zero]
    obtain ⟨i, hi⟩ : ∃ i, (ycoeff (unop n₁)).coeff i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hy₁ (AddMonoidAlgebra.ext <| Finsupp.ext fun i => by rw [hc i, coeff_zero])
    let φ : R_22ᵐᵒᵖ →+ ℤ :=
      { toFun := fun n => (ycoeff (unop n)).coeff i
        map_zero' := by simp
        map_add' := fun a b => by simp [unop_add, map_add] }
    have hφ : ∀ n, φ n = (ycoeff (unop n)).coeff i := fun _ => rfl
    obtain ⟨d, hd⟩ :=
      (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq (N.toAddSubgroup.map φ)).1 inferInstance
    replace hd := hd.symm
    have hdvd : ∀ n ∈ N, d ∣ φ n := by
      intro n hn
      have : φ n ∈ N.toAddSubgroup.map φ := ⟨n, hn, rfl⟩
      rw [hd] at this
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by rw [← hk]; change k • d = d * k; rw [smul_eq_mul, mul_comm]⟩
    obtain ⟨n₂, hn₂, hφ₂⟩ : ∃ n₂ ∈ N, φ n₂ = d := by
      have : d ∈ N.toAddSubgroup.map φ := by rw [hd]; exact AddSubgroup.mem_zmultiples d
      obtain ⟨n₂, hn₂, h⟩ := this
      exact ⟨n₂, hn₂, h⟩
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hi (zero_dvd_iff.mp (hdvd n₁ hn₁))
    set σ : R_22ᵐᵒᵖ →+* ZMod 2 := (Int.castRingHom (ZMod 2)).comp epsOp with hσdef
    have hσ : Function.Surjective σ := fun c => by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
      exact ⟨op (nf (C k) 0), by simp [hσdef]⟩
    refine exists_cover_of_character σ hσ (fun n => ((φ n / d : ℤ) : ZMod 2)) N
      (fun a _ b hb => ?_) (fun r n hn => ?_) hn₂ ?_
    · simp only [map_add]
      rw [Int.add_ediv_of_dvd_right (hdvd b hb), Int.cast_add]
    · have h1 : φ (r * n) = eps (unop r) * φ n := by
        rw [hφ, hφ, unop_mul, ycoeff_mul_of_pi_eq_zero (hA n hn), coeff_mul_C, mul_comm]
      simp only [h1, hσdef, RingHom.comp_apply, epsOp_apply, eq_intCast]
      rw [Int.mul_ediv_assoc _ (hdvd n hn), Int.cast_mul]
    · rw [hφ₂, Int.ediv_self hd0, Int.cast_one]
      exact one_ne_zero

end

section

/-- **`RING_000022` is not subdirectly irreducible** (`PROP_000178`): the ideals `2ⁿ R` are
nonzero and two-sided with zero intersection (`R_22.twoAdicSep`). -/
@[dart_ring_property]
theorem not_P_178_R_22 : ¬ P_178 R_22 :=
  not_P_178_of_twoAdicSep R_22 R_22.twoAdicSep

end

end DartLean
