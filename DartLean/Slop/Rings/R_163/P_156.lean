module

public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Rings.R_163.Def
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.Opposites

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000163` is McCoy on both sides (`PROP_000156`)

DART records `PROP_000156` for `RING_000163` with `has_on_left = has_on_right = true`, citing
Camillo–Nielsen, *McCoy rings and zero-divisors*, J. Pure Appl. Algebra **212** (2008) 599–615,
Proposition 3.2; the whole point of the
ring is that `R⟦t⟧` is *not* McCoy (their Proposition 3.3), so the McCoy property of `R` itself is
the load-bearing half.  Proposition 3.3 is formalized too, also without normal forms, in
`R_163/PowerSeries.lean` (`not_P_156_right_powerSeries_R_163_aux`, via a faithful action of `R_163`
on the free `𝔽₂`-module of words).

### No Diamond Lemma is needed

The paper proves Proposition 3.2 by reducing every element to the normal form of its Lemma 3.1,
which is an application of Bergman's Diamond Lemma; The two things the
argument actually *uses* are both available directly from the presentation, with no normal forms:

1. **`y_S ≠ 0` (and `x_S ≠ 0`, and every variable `≠ 0`).**  Every defining relation is a sum of
   *quadratic* monomials, except the tower relation, which is linear and identifies two variables.
   So the assignment "**every** variable `↦ E₁₂`" into `M₂(𝔽₂)` — a square-zero matrix — satisfies
   all of them, and detects every variable as nonzero (`nil163`, `v163_ne_zero`).  This replaces
   the paper's "since all the ideals we quotient by consist of sums of monomials of grade 2,
   `y_S ≠ 0`".
2. **The `ℕ`-grading with `A₀ = 𝔽₂`** (the paper's Lemma 3.5 argument, used in the last paragraph
   of Proposition 3.2).  Instead of decomposing `R₁₆₃` as a direct sum, the grading is packaged as
   its *coaction* `ψ : R₁₆₃ →ₐ R₁₆₃[u]`, `v ↦ v·u` (`psi163`): homogeneity of the relations is
   exactly what makes `ψ` well defined, and `dg n a := (ψ a).coeff n` is the grade-`n` component.
   Evaluating `u = 1` retracts `ψ`, so `a ≠ 0` has some `dg n a ≠ 0` (`exists_dg_ne_zero`); and
   `dg 0 = algebraMap ∘ ε` for the augmentation `ε` killing all variables (`dg_zero_eq_eps`) — the
   "grade 0 is just the field" input, proved by induction over the free algebra.

### The argument (left-handed form; `.right` is the mirror)

Let `f * g = 0` with `f ≠ 0`.

* **Case B** (`eps163_coeff_eq_zero`): *every* coefficient of `g` has `ε = 0`.  Otherwise pick `ℓ`
  least with `ε(g_ℓ) ≠ 0`, `d` the least grade occurring in any coefficient of `f`, and `k` least
  with `dg d (f_k) ≠ 0`.  In the grade-`d` part of the `x^(k+ℓ)`-coefficient of `f * g` every term
  dies by minimality except `dg d (f_k) · ε(g_ℓ) = dg d (f_k) ≠ 0` (over `𝔽₂`, `ε(g_ℓ) = 1`),
  contradicting `f * g = 0`.
* **Case A** (`exists_left_annihilator`): every element of `R₁₆₃` lies in the subalgebra generated
  by finitely many variables (`exists_adj163`, by induction over the free algebra), so all the
  coefficients of `g` lie in `adj163 T` for one finite `T ⊆ Var163`.  Push `T` to a common tower
  level and take `S` there: `x_S` kills each generator on the left (relations `xa`/`xb`/`xs`), and
  `{a | x_S · a = ε(a)·x_S}` is a subalgebra, so `x_S` kills every `ε`-free element of `adj163 T`.
  Hence `C x_S * g = 0` with `x_S ≠ 0`.

The right-handed half repeats the mirror argument with `y_S` (relations `cy`/`dy`/`sy`), then
transports it across `Polynomial.opRingEquiv` to `R₁₆₃ᵐᵒᵖ[X]`, which is what `P_156.right`
unfolds to. -/

section


/-! ### `2 × 2` matrix units over `𝔽₂`

Shared target values for the specializations `R₁₆₃ → M₂(𝔽₂)` used in the `RING_000163` property files. -/

/-- `E₁₂`, a square-zero matrix. -/
def E12163 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
/-- `E₂₁`. -/
def E21163 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 0; 1, 0]
/-- `E₂₂`. -/
def E22163 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 0; 0, 1]

lemma E12163_mul_self : E12163 * E12163 = 0 := by decide +kernel

lemma E12163_ne_zero : E12163 ≠ 0 := by decide +kernel


end

/-- The image of a variable in `R₁₆₃`. -/
noncomputable abbrev v163 (v : Var163) : R_163 := mk163 (g163 v)

@[simp] lemma v163_def (v : Var163) : v163 v = mk163 (g163 v) := rfl

/-- A defining relation, at the level of `R₁₆₃`. -/
lemma mk163_rel {p q : A163} (h : Rel163 p q) : mk163 p = mk163 q :=
  RingQuot.mkAlgHom_rel (ZMod 2) h

/-- The tower relation, at the level of `R₁₆₃`. -/
lemma v163_up (n : ℕ) (v : Sig163 n) : v163 ⟨n, v⟩ = v163 ⟨n + 1, Sig163.up v⟩ :=
  mk163_rel (Rel163.tower n v)

/-! ### The augmentation `ε : R₁₆₃ → 𝔽₂` -/

/-- The augmentation sending every variable to `0`.  Every defining relation is a sum of
*products of two variables*, so it dies. -/
noncomputable def eps163 : R_163 →ₐ[ZMod 2] ZMod 2 :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) (fun _ => (0 : ZMod 2)), by
    intro p q h
    induction h with
    | tower n v => simp [g163]
    | ac n => simp [g163]
    | adbc n => simp [g163]
    | bd n => simp [g163]
    | xa S j => simp [g163]
    | xb S j => simp [g163]
    | cy S j => simp [g163]
    | dy S j => simp [g163]
    | xs S s hs => simp [g163]
    | sy S s hs => simp [g163]⟩

@[simp] lemma eps163_mk163 (z : A163) :
    eps163 (mk163 z) = FreeAlgebra.lift (ZMod 2) (fun _ => (0 : ZMod 2)) z :=
  RingQuot.liftAlgHom_mkAlgHom_apply (ZMod 2) _ _ z

@[simp] lemma eps163_v163 (v : Var163) : eps163 (v163 v) = 0 := by
  simp [g163]

/-! ### Every variable is nonzero -/


/-- The square-zero specialization sending **every** variable to `E₁₂`.  Every defining relation
is a sum of products of two variables, hence maps to a sum of `E₁₂E₁₂ = 0`; the tower relation is
satisfied because all variables get the same value. -/
noncomputable def nil163 : R_163 →ₐ[ZMod 2] Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) (fun _ => E12163), by
    intro p q h
    induction h with
    | tower n v => simp [g163]
    | ac n => simp [g163, E12163_mul_self]
    | adbc n => simp [g163, E12163_mul_self]
    | bd n => simp [g163, E12163_mul_self]
    | xa S j => simp [g163, E12163_mul_self]
    | xb S j => simp [g163, E12163_mul_self]
    | cy S j => simp [g163, E12163_mul_self]
    | dy S j => simp [g163, E12163_mul_self]
    | xs S s hs => simp [g163, E12163_mul_self]
    | sy S s hs => simp [g163, E12163_mul_self]⟩

@[simp] lemma nil163_mk163 (z : A163) :
    nil163 (mk163 z) = FreeAlgebra.lift (ZMod 2) (fun _ => E12163) z :=
  RingQuot.liftAlgHom_mkAlgHom_apply (ZMod 2) _ _ z

@[simp] lemma nil163_v163 (v : Var163) : nil163 (v163 v) = E12163 := by
  simp [g163]

/-- **No variable dies in `R₁₆₃`.**  This is the fact the `Def.lean` docstring flagged as needing
Bergman's Diamond Lemma (`y_S ≠ 0`); it is free from the square-zero specialization, because every
relation of the presentation is a sum of *quadratic* monomials. -/
theorem v163_ne_zero (v : Var163) : v163 v ≠ 0 := by
  intro h
  have := congrArg nil163 h
  rw [nil163_v163, map_zero] at this
  exact E12163_ne_zero this

/-! ### The grading coaction `ψ : R₁₆₃ → R₁₆₃[u]` -/

/-- `ψ` sends a variable `v` to `v·u`; a monomial of grade `n` therefore goes to (itself)`·uⁿ`,
so the `uⁿ`-coefficient of `ψ a` is the grade-`n` component of `a`.  This is well defined because
every defining relation is *homogeneous*: the three coefficient families and the annihilation
families are quadratic, and the tower relation is linear. -/
noncomputable def psi163 : R_163 →ₐ[ZMod 2] Polynomial R_163 :=
  RingQuot.liftAlgHom (ZMod 2)
    ⟨FreeAlgebra.lift (ZMod 2) (fun v => Polynomial.monomial 1 (v163 v)), by
      intro p q h
      induction h with
      | tower n v =>
          simp only [g163, FreeAlgebra.lift_ι_apply]
          rw [v163_up n v]
      | ac n =>
          have key := mk163_rel (Rel163.ac n)
          simp only [map_sum, map_mul, map_zero] at key
          simp only [map_sum, map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero,
            Polynomial.monomial_mul_monomial]
          rw [← map_sum (Polynomial.monomial (1 + 1) : R_163 →ₗ[R_163] Polynomial R_163),
            key, map_zero]
      | adbc n =>
          have key := mk163_rel (Rel163.adbc n)
          simp only [map_sum, map_mul, map_add, map_zero] at key
          simp only [map_sum, map_mul, map_add, g163, FreeAlgebra.lift_ι_apply, map_zero,
            Polynomial.monomial_mul_monomial]
          simp only [← map_add]
          rw [← map_sum (Polynomial.monomial (1 + 1) : R_163 →ₗ[R_163] Polynomial R_163),
            key, map_zero]
      | bd n =>
          have key := mk163_rel (Rel163.bd n)
          simp only [map_sum, map_mul, map_zero] at key
          simp only [map_sum, map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero,
            Polynomial.monomial_mul_monomial]
          rw [← map_sum (Polynomial.monomial (1 + 1) : R_163 →ₗ[R_163] Polynomial R_163),
            key, map_zero]
      | xa S j =>
          have key := mk163_rel (Rel163.xa S j)
          simp only [map_mul, map_zero] at key
          simp [g163, Polynomial.monomial_mul_monomial, key]
      | xb S j =>
          have key := mk163_rel (Rel163.xb S j)
          simp only [map_mul, map_zero] at key
          simp [g163, Polynomial.monomial_mul_monomial, key]
      | cy S j =>
          have key := mk163_rel (Rel163.cy S j)
          simp only [map_mul, map_zero] at key
          simp [g163, Polynomial.monomial_mul_monomial, key]
      | dy S j =>
          have key := mk163_rel (Rel163.dy S j)
          simp only [map_mul, map_zero] at key
          simp [g163, Polynomial.monomial_mul_monomial, key]
      | xs S s hs =>
          have key := mk163_rel (Rel163.xs S s hs)
          simp only [map_mul, map_zero] at key
          simp [g163, Polynomial.monomial_mul_monomial, key]
      | sy S s hs =>
          have key := mk163_rel (Rel163.sy S s hs)
          simp only [map_mul, map_zero] at key
          simp [g163, Polynomial.monomial_mul_monomial, key]⟩

@[simp] lemma psi163_mk163 (z : A163) :
    psi163 (mk163 z) =
      FreeAlgebra.lift (ZMod 2) (fun v => Polynomial.monomial 1 (v163 v)) z :=
  RingQuot.liftAlgHom_mkAlgHom_apply (ZMod 2) _ _ z

@[simp] lemma psi163_v163 (v : Var163) : psi163 (v163 v) = Polynomial.monomial 1 (v163 v) := by
  simp [g163]

lemma mk163_surjective : Function.Surjective mk163 :=
  RingQuot.mkAlgHom_surjective (ZMod 2) Rel163

/-! ### Graded components -/

/-- The grade-`n` component of `a : R₁₆₃`, read off from `ψ`. -/
noncomputable def dg (n : ℕ) (a : R_163) : R_163 := (psi163 a).coeff n

@[simp] lemma dg_zero (n : ℕ) : dg n 0 = 0 := by simp [dg]

lemma dg_add (n : ℕ) (a b : R_163) : dg n (a + b) = dg n a + dg n b := by simp [dg]

lemma dg_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → R_163) :
    dg n (∑ i ∈ s, f i) = ∑ i ∈ s, dg n (f i) := by
  simp [dg, map_sum]

lemma dg_mul (n : ℕ) (a b : R_163) :
    dg n (a * b) = ∑ p ∈ Finset.antidiagonal n, dg p.1 a * dg p.2 b := by
  simp [dg, map_mul, Polynomial.coeff_mul]

/-- The grade-`0` component is the augmentation: `R₁₆₃` is generated in degree `1`, so its
degree-`0` part is exactly `𝔽₂·1`. -/
lemma dg_zero_eq_eps (a : R_163) : dg 0 a = algebraMap (ZMod 2) R_163 (eps163 a) := by
  obtain ⟨z, rfl⟩ := mk163_surjective a
  induction z using FreeAlgebra.induction with
  | grade0 r => simp [dg]
  | grade1 v => simp [dg]
  | mul p q hp hq =>
      rw [map_mul, dg, map_mul, Polynomial.mul_coeff_zero, ← dg, ← dg, hp, hq, map_mul,
        ← map_mul]
  | add p q hp hq => rw [map_add, dg_add, hp, hq, map_add, map_add]

/-- Evaluation at `u = 1`: a retraction of `ψ`. -/
noncomputable def chi163 : Polynomial R_163 →+* R_163 :=
  Polynomial.eval₂RingHom' (RingHom.id R_163) 1 (fun a => Commute.one_right a)

lemma chi163_psi163 (a : R_163) : chi163 (psi163 a) = a := by
  obtain ⟨z, rfl⟩ := mk163_surjective a
  induction z using FreeAlgebra.induction with
  | grade0 r => simp [chi163, Polynomial.eval₂RingHom']
  | grade1 v => simp [chi163, Polynomial.eval₂RingHom', g163]
  | mul p q hp hq => rw [map_mul, map_mul, map_mul, hp, hq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- A nonzero element has a nonzero graded component. -/
lemma exists_dg_ne_zero {a : R_163} (h : a ≠ 0) : ∃ n, dg n a ≠ 0 := by
  by_contra hc
  push Not at hc
  refine h ?_
  have hz : psi163 a = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n => by simpa [dg] using hc n
  rw [← chi163_psi163 a, hz, map_zero]

/-! ### Every element involves only finitely many variables -/

/-- The subalgebra generated by a finite set of variables. -/
noncomputable def adj163 (T : Finset Var163) : Subalgebra (ZMod 2) R_163 :=
  Algebra.adjoin (ZMod 2) (v163 '' (T : Set Var163))

lemma adj163_mono {T T' : Finset Var163} (h : T ⊆ T') : adj163 T ≤ adj163 T' :=
  Algebra.adjoin_mono (Set.image_mono (by exact_mod_cast h))

lemma v163_mem_adj163 {T : Finset Var163} {v : Var163} (h : v ∈ T) : v163 v ∈ adj163 T :=
  Algebra.subset_adjoin ⟨v, by simpa using h, rfl⟩

lemma exists_adj163 (a : R_163) : ∃ T : Finset Var163, a ∈ adj163 T := by
  obtain ⟨z, rfl⟩ := mk163_surjective a
  induction z using FreeAlgebra.induction with
  | grade0 r => exact ⟨∅, by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r⟩
  | grade1 v => exact ⟨{v}, v163_mem_adj163 (Finset.mem_singleton_self v)⟩
  | mul p q hp hq =>
      obtain ⟨T₁, h₁⟩ := hp
      obtain ⟨T₂, h₂⟩ := hq
      exact ⟨T₁ ∪ T₂, by
        rw [map_mul]
        exact mul_mem (adj163_mono Finset.subset_union_left h₁)
          (adj163_mono Finset.subset_union_right h₂)⟩
  | add p q hp hq =>
      obtain ⟨T₁, h₁⟩ := hp
      obtain ⟨T₂, h₂⟩ := hq
      exact ⟨T₁ ∪ T₂, by
        rw [map_add]
        exact add_mem (adj163_mono Finset.subset_union_left h₁)
          (adj163_mono Finset.subset_union_right h₂)⟩

lemma exists_adj163_poly (g : Polynomial R_163) :
    ∃ T : Finset Var163, ∀ i, g.coeff i ∈ adj163 T := by
  refine Polynomial.induction_on' g ?_ ?_
  · rintro p q ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
    refine ⟨T₁ ∪ T₂, fun i => ?_⟩
    rw [Polynomial.coeff_add]
    exact add_mem (adj163_mono Finset.subset_union_left (h₁ i))
      (adj163_mono Finset.subset_union_right (h₂ i))
  · intro n a
    obtain ⟨T, hT⟩ := exists_adj163 a
    refine ⟨T, fun i => ?_⟩
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split
    · exact hT
    · exact zero_mem _

/-! ### The left annihilator `x_S` -/

/-- If `u` kills every generator of `adj163 T` on the left, it kills every augmentation-free
element of `adj163 T` on the left. -/
lemma mul_eq_smul_of_mem_adj163 {u : R_163} {T : Finset Var163}
    (hu : ∀ v ∈ T, u * v163 v = 0) {a : R_163} (ha : a ∈ adj163 T) :
    u * a = algebraMap (ZMod 2) R_163 (eps163 a) * u := by
  let S : Subalgebra (ZMod 2) R_163 :=
    { carrier := {a : R_163 | u * a = algebraMap (ZMod 2) R_163 (eps163 a) * u}
      mul_mem' := by
        rintro a b (ha : u * a = _) (hb : u * b = _)
        change u * (a * b) = _
        rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, ← map_mul, map_mul eps163]
      one_mem' := by
        change u * 1 = _
        simp
      add_mem' := by
        rintro a b (ha : u * a = _) (hb : u * b = _)
        change u * (a + b) = _
        rw [mul_add, ha, hb, ← add_mul, ← map_add, map_add eps163]
      zero_mem' := by
        change u * 0 = _
        simp
      algebraMap_mem' := by
        intro r
        change u * algebraMap (ZMod 2) R_163 r = _
        rw [AlgHom.commutes]
        simp [Algebra.commutes] }
  have hle : adj163 T ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro x ⟨v, hv, rfl⟩
    change u * v163 v = _
    rw [hu v (by simpa using hv), eps163_v163, map_zero, zero_mul]
  exact hle ha

/-- The tower embedding `Σ_m ↪ Σ_n` for `m ≤ n`. -/
def Sig163.emb {m n : ℕ} (h : m ≤ n) (v : Sig163 m) : Sig163 n :=
  Nat.leRecOn h (fun {_} w => Sig163.up w) v

lemma v163_emb {m n : ℕ} (h : m ≤ n) (v : Sig163 m) :
    v163 ⟨m, v⟩ = v163 ⟨n, Sig163.emb h v⟩ := by
  induction n, h using Nat.le_induction with
  | base => rw [Sig163.emb, Nat.leRecOn_self]
  | succ n hn ih => rw [Sig163.emb, Nat.leRecOn_succ hn, ← Sig163.emb, ← v163_up, ih]

/-- A level at which all variables of `T` live. -/
def lvl163 (T : Finset Var163) : ℕ := T.sup Sigma.fst

/-- All the variables of `T`, pushed up to the common level `lvl163 T`. -/
def killerSet (T : Finset Var163) : Finset (Sig163 (lvl163 T)) :=
  T.attach.image fun v => Sig163.emb (Finset.le_sup (f := Sigma.fst) v.property) v.val.2

/-- The variable `x_S` for `S` the set of all variables occurring in `T`: a nonzero element
killing every element of `T` on the left. -/
noncomputable def killer163 (T : Finset Var163) : R_163 := v163 (vx (killerSet T))

lemma killer163_ne_zero (T : Finset Var163) : killer163 T ≠ 0 := v163_ne_zero _

lemma killer163_mul {T : Finset Var163} {v : Var163} (hv : v ∈ T) :
    killer163 T * v163 v = 0 := by
  obtain ⟨m, w⟩ := v
  have hs : Sig163.emb (Finset.le_sup (f := Sigma.fst) hv) w ∈ killerSet T :=
    Finset.mem_image.mpr ⟨⟨⟨m, w⟩, hv⟩, Finset.mem_attach _ _, rfl⟩
  have hrel := mk163_rel (Rel163.xs (killerSet T) _ hs)
  rw [map_mul, map_zero] at hrel
  rw [killer163, v163_emb (Finset.le_sup (f := Sigma.fst) hv) w]
  exact hrel

/-! ### The two cases of Camillo–Nielsen's Proposition 3.2 -/

/-- **Case A.**  If no coefficient of `g` has a constant term, all of them are killed on the left
by a single `x_S`. -/
lemma exists_left_annihilator {g : Polynomial R_163} (hg : ∀ i, eps163 (g.coeff i) = 0) :
    ∃ r : R_163, r ≠ 0 ∧ Polynomial.C r * g = 0 := by
  obtain ⟨T, hT⟩ := exists_adj163_poly g
  refine ⟨killer163 T, killer163_ne_zero T, AddMonoidAlgebra.ext <| Finsupp.ext fun i => ?_⟩
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
  have h := mul_eq_smul_of_mem_adj163 (fun v hv => killer163_mul hv) (hT i)
  rw [hg i, map_zero, zero_mul] at h
  exact h

/-- **Case B.**  If `f ≠ 0` and `f * g = 0`, then no coefficient of `g` has a constant term.

Grading argument: let `d` be the smallest grade occurring in any coefficient of `f`, `k` the
smallest index whose coefficient has a nonzero grade-`d` part, and `ℓ` the smallest index whose
coefficient of `g` has a nonzero constant term.  The grade-`d` part of the `x^(k+ℓ)`-coefficient
of `f * g` collapses to `f_k`'s grade-`d` part times `g_ℓ`'s (nonzero, hence `= 1`) constant
term. -/
lemma eps163_coeff_eq_zero {f g : Polynomial R_163} (hf : f ≠ 0) (hfg : f * g = 0) (i : ℕ) :
    eps163 (g.coeff i) = 0 := by
  classical
  by_contra hB
  -- `ℓ`: the least index whose `g`-coefficient has a nonzero constant term
  have hex : ∃ l, eps163 (g.coeff l) ≠ 0 := ⟨i, hB⟩
  set l := Nat.find hex with hldef
  have hlne : eps163 (g.coeff l) ≠ 0 := Nat.find_spec hex
  have hlmin : ∀ v < l, eps163 (g.coeff v) = 0 := fun v hv => by
    simpa using Nat.find_min hex hv
  -- `d`: the least grade occurring in a coefficient of `f`
  have hfex : ∃ d, ∃ u, dg d (f.coeff u) ≠ 0 := by
    have : ∃ u, f.coeff u ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (AddMonoidAlgebra.ext <| Finsupp.ext (by simpa using h))
    obtain ⟨u, hu⟩ := this
    obtain ⟨d, hd⟩ := exists_dg_ne_zero hu
    exact ⟨d, u, hd⟩
  set d := Nat.find hfex with hddef
  have hdspec : ∃ u, dg d (f.coeff u) ≠ 0 := Nat.find_spec hfex
  have hdmin : ∀ j < d, ∀ u, dg j (f.coeff u) = 0 := fun j hj u => by
    have := Nat.find_min hfex hj
    push Not at this
    exact this u
  -- `k`: the least index whose `f`-coefficient has a nonzero grade-`d` part
  set k := Nat.find hdspec with hkdef
  have hkne : dg d (f.coeff k) ≠ 0 := Nat.find_spec hdspec
  have hkmin : ∀ u < k, dg d (f.coeff u) = 0 := fun u hu => by
    simpa using Nat.find_min hdspec hu
  -- the grade-`d` part of a product with a coefficient of `g`
  have inner : ∀ u v : ℕ, dg d (f.coeff u * g.coeff v)
      = dg d (f.coeff u) * algebraMap (ZMod 2) R_163 (eps163 (g.coeff v)) := by
    intro u v
    rw [dg_mul, Finset.sum_eq_single_of_mem (d, 0) (by simp)]
    · rw [dg_zero_eq_eps]
    · rintro ⟨p, q⟩ hpq hne
      have hsum : p + q = d := Finset.mem_antidiagonal.mp hpq
      have hp : p < d := by
        rcases Nat.lt_or_ge p d with h | h
        · exact h
        · exfalso
          have hq : q = 0 := by omega
          have hp' : p = d := by omega
          exact hne (by simp [hp', hq])
      rw [hdmin p hp u, zero_mul]
  -- the grade-`d` part of the `x^(k+l)` coefficient of `f * g`
  have h0 : dg d ((f * g).coeff (k + l)) = 0 := by rw [hfg]; simp
  rw [Polynomial.coeff_mul, dg_sum] at h0
  rw [Finset.sum_congr rfl (fun p _ => inner p.1 p.2)] at h0
  rw [Finset.sum_eq_single_of_mem (k, l) (by simp)] at h0
  · have h1 : eps163 (g.coeff l) = 1 := by
      generalize eps163 (g.coeff l) = x at hlne ⊢
      revert hlne
      revert x
      decide
    rw [h1, map_one, mul_one] at h0
    exact hkne h0
  · rintro ⟨u, v⟩ huv hne
    have hsum : u + v = k + l := Finset.mem_antidiagonal.mp huv
    rcases Nat.lt_or_ge v l with hv | hv
    · rw [hlmin v hv, map_zero, mul_zero]
    · have hu : u < k := by
        rcases Nat.lt_or_ge u k with h | h
        · exact h
        · exfalso
          have : u = k ∧ v = l := by omega
          exact hne (by simp [this.1, this.2])
      rw [hkmin u hu, zero_mul]

/-! ### `RING_000163` is left McCoy -/

/-- `RING_000163` satisfies `PROP_000156` on the left. -/
@[dart_ring_property]
theorem P_156_left_R_163 : P_156.left R_163 := by
  intro f g hf _ hfg
  exact exists_left_annihilator (eps163_coeff_eq_zero hf hfg)

/-! ### The right-handed mirror

The presentation is left-right symmetric (`x_S` ↔ `y_S`, `aᵢ, bᵢ` ↔ `cᵢ, dᵢ`), so the same two
cases run with the sides exchanged.  Rather than build the anti-automorphism, the mirrored
argument is repeated here directly; all of the infrastructure above is side-agnostic. -/

/-- Right-handed mirror of `mul_eq_smul_of_mem_adj163`. -/
lemma mul_eq_smul_of_mem_adj163' {u : R_163} {T : Finset Var163}
    (hu : ∀ v ∈ T, v163 v * u = 0) {a : R_163} (ha : a ∈ adj163 T) :
    a * u = u * algebraMap (ZMod 2) R_163 (eps163 a) := by
  let S : Subalgebra (ZMod 2) R_163 :=
    { carrier := {a : R_163 | a * u = u * algebraMap (ZMod 2) R_163 (eps163 a)}
      mul_mem' := by
        rintro a b (ha : a * u = _) (hb : b * u = _)
        change a * b * u = _
        rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc, ← map_mul, map_mul eps163]
      one_mem' := by
        change (1 : R_163) * u = _
        simp
      add_mem' := by
        rintro a b (ha : a * u = _) (hb : b * u = _)
        change (a + b) * u = _
        rw [add_mul, ha, hb, ← mul_add, ← map_add, map_add eps163]
      zero_mem' := by
        change (0 : R_163) * u = _
        simp
      algebraMap_mem' := by
        intro r
        change algebraMap (ZMod 2) R_163 r * u = _
        rw [AlgHom.commutes]
        simp [Algebra.commutes] }
  have hle : adj163 T ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro x ⟨v, hv, rfl⟩
    change v163 v * u = _
    rw [hu v (by simpa using hv), eps163_v163, map_zero, mul_zero]
  exact hle ha

/-- The variable `y_S`: a nonzero element killing every element of `T` on the right. -/
noncomputable def killer163' (T : Finset Var163) : R_163 := v163 (vy (killerSet T))

lemma killer163'_ne_zero (T : Finset Var163) : killer163' T ≠ 0 := v163_ne_zero _

lemma killer163'_mul {T : Finset Var163} {v : Var163} (hv : v ∈ T) :
    v163 v * killer163' T = 0 := by
  obtain ⟨m, w⟩ := v
  have hs : Sig163.emb (Finset.le_sup (f := Sigma.fst) hv) w ∈ killerSet T :=
    Finset.mem_image.mpr ⟨⟨⟨m, w⟩, hv⟩, Finset.mem_attach _ _, rfl⟩
  have hrel := mk163_rel (Rel163.sy (killerSet T) _ hs)
  rw [map_mul, map_zero] at hrel
  rw [killer163', v163_emb (Finset.le_sup (f := Sigma.fst) hv) w]
  exact hrel

/-- **Case B, mirrored.** -/
lemma eps163_coeff_eq_zero' {f g : Polynomial R_163} (hg : g ≠ 0) (hfg : f * g = 0) (i : ℕ) :
    eps163 (f.coeff i) = 0 := by
  classical
  by_contra hB
  have hex : ∃ k, eps163 (f.coeff k) ≠ 0 := ⟨i, hB⟩
  set k := Nat.find hex with hkdef
  have hkne : eps163 (f.coeff k) ≠ 0 := Nat.find_spec hex
  have hkmin : ∀ u < k, eps163 (f.coeff u) = 0 := fun u hu => by
    simpa using Nat.find_min hex hu
  have hgex : ∃ d, ∃ v, dg d (g.coeff v) ≠ 0 := by
    have : ∃ v, g.coeff v ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (AddMonoidAlgebra.ext <| Finsupp.ext (by simpa using h))
    obtain ⟨v, hv⟩ := this
    obtain ⟨d, hd⟩ := exists_dg_ne_zero hv
    exact ⟨d, v, hd⟩
  set d := Nat.find hgex with hddef
  have hdspec : ∃ v, dg d (g.coeff v) ≠ 0 := Nat.find_spec hgex
  have hdmin : ∀ j < d, ∀ v, dg j (g.coeff v) = 0 := fun j hj v => by
    have := Nat.find_min hgex hj
    push Not at this
    exact this v
  set l := Nat.find hdspec with hldef
  have hlne : dg d (g.coeff l) ≠ 0 := Nat.find_spec hdspec
  have hlmin : ∀ v < l, dg d (g.coeff v) = 0 := fun v hv => by
    simpa using Nat.find_min hdspec hv
  have inner : ∀ u v : ℕ, dg d (f.coeff u * g.coeff v)
      = algebraMap (ZMod 2) R_163 (eps163 (f.coeff u)) * dg d (g.coeff v) := by
    intro u v
    rw [dg_mul, Finset.sum_eq_single_of_mem (0, d) (by simp)]
    · rw [dg_zero_eq_eps]
    · rintro ⟨p, q⟩ hpq hne
      have hsum : p + q = d := Finset.mem_antidiagonal.mp hpq
      have hq : q < d := by
        rcases Nat.lt_or_ge q d with h | h
        · exact h
        · exfalso
          have hp : p = 0 := by omega
          have hq' : q = d := by omega
          exact hne (by simp [hp, hq'])
      rw [hdmin q hq v, mul_zero]
  have h0 : dg d ((f * g).coeff (k + l)) = 0 := by rw [hfg]; simp
  rw [Polynomial.coeff_mul, dg_sum] at h0
  rw [Finset.sum_congr rfl (fun p _ => inner p.1 p.2)] at h0
  rw [Finset.sum_eq_single_of_mem (k, l) (by simp)] at h0
  · have h1 : eps163 (f.coeff k) = 1 := by
      generalize eps163 (f.coeff k) = x at hkne ⊢
      revert hkne
      revert x
      decide
    rw [h1, map_one, one_mul] at h0
    exact hlne h0
  · rintro ⟨u, v⟩ huv hne
    have hsum : u + v = k + l := Finset.mem_antidiagonal.mp huv
    rcases Nat.lt_or_ge u k with hu | hu
    · rw [hkmin u hu, map_zero, zero_mul]
    · have hv : v < l := by
        rcases Nat.lt_or_ge v l with h | h
        · exact h
        · exfalso
          have : u = k ∧ v = l := by omega
          exact hne (by simp [this.1, this.2])
      rw [hlmin v hv, mul_zero]

/-- **`RING_000163` is right McCoy** (Camillo–Nielsen, Proposition 3.2), stated inside `R₁₆₃`
itself: a nonzero right annihilator of all coefficients of `f`. -/
theorem R_163_right_mccoy {f g : Polynomial R_163} (hg : g ≠ 0) (hfg : f * g = 0) :
    ∃ r : R_163, r ≠ 0 ∧ ∀ i, f.coeff i * r = 0 := by
  obtain ⟨T, hT⟩ := exists_adj163_poly f
  refine ⟨killer163' T, killer163'_ne_zero T, fun i => ?_⟩
  have h := mul_eq_smul_of_mem_adj163' (fun v hv => killer163'_mul hv) (hT i)
  rw [eps163_coeff_eq_zero' hg hfg i, map_zero, mul_zero] at h
  exact h

/-- Coefficients of the `R₁₆₃[X]`-avatar of a polynomial over `R₁₆₃ᵐᵒᵖ`. -/
lemma coeff_unop_opRingEquiv_symm (f : Polynomial R_163ᵐᵒᵖ) (n : ℕ) :
    (MulOpposite.unop ((Polynomial.opRingEquiv R_163).symm f)).coeff n =
      MulOpposite.unop (f.coeff n) := by
  have h := Polynomial.coeff_opRingEquiv ((Polynomial.opRingEquiv R_163).symm f) n
  rw [RingEquiv.apply_symm_apply] at h
  rw [h, MulOpposite.unop_op]

/-- `RING_000163` satisfies `PROP_000156` on the right. -/
@[dart_ring_property]
theorem P_156_right_R_163 : P_156.right R_163 := by
  intro f g hf hg hfg
  set F : Polynomial R_163 := MulOpposite.unop ((Polynomial.opRingEquiv R_163).symm f) with hFdef
  set G : Polynomial R_163 := MulOpposite.unop ((Polynomial.opRingEquiv R_163).symm g) with hGdef
  have hF : F ≠ 0 := by
    simp only [hFdef, ne_eq, MulOpposite.unop_eq_zero_iff, EmbeddingLike.map_eq_zero_iff]
    exact hf
  have hGF : G * F = 0 := by
    have : (Polynomial.opRingEquiv R_163).symm (f * g) = 0 := by rw [hfg, map_zero]
    rw [map_mul] at this
    have h2 := congrArg MulOpposite.unop this
    rw [MulOpposite.unop_mul, MulOpposite.unop_zero] at h2
    exact h2
  obtain ⟨r, hr, hann⟩ := R_163_right_mccoy hF hGF
  refine ⟨MulOpposite.op r, by simpa using hr, AddMonoidAlgebra.ext <| Finsupp.ext fun i => ?_⟩
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
  have hgi : G.coeff i = MulOpposite.unop (g.coeff i) := coeff_unop_opRingEquiv_symm g i
  have := hann i
  rw [hgi] at this
  exact MulOpposite.unop_injective (by simpa using this)

end DartLean
