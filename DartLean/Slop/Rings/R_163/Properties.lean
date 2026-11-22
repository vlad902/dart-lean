module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_163.P_156
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.RingProperties.P_37.Def
public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Rings.R_112.Properties
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Rings.R_163.Words
public import DartLean.Slop.RingProperties.P_90.Def

@[expose] public section

/-! # `R_163`: ring-property facts

Proofs of `P_m` facts about `R_163` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000163` is strongly connected (`PROP_000037`)

`R₁₆₃` is Camillo and Nielsen's McCoy ring (V. Camillo, P. P. Nielsen, *McCoy rings and
zero-divisors*, J. Pure Appl. Algebra **212** (2008) 599–615, §3).  It is `ℕ`-graded and connected
(all relations are homogeneous quadratic, so the coaction `ψ : R → R[u]`, `v ↦ v·u`, gives graded
components `dg n` with `dg 0 = ε`, the augmentation).  Such a ring has only trivial idempotents:
if `e² = e` and `ε(e) = 0` but `e ≠ 0`, let `m` be least with `dg m e ≠ 0`; then `m > 0` and
`dg m e = dg m (e²) = ∑_{i+j=m} dg i e · dg j e = 0`, since one of `i, j` is `< m`.  If
`ε(e) = 1`, apply this to `1 − e`. -/

/-- In `R₁₆₃`, an idempotent with zero augmentation is `0`. -/
lemma eq_zero_of_isIdempotentElem_of_eps163 {e : R_163} (he : IsIdempotentElem e)
    (h0 : eps163 e = 0) : e = 0 := by
  classical
  by_contra hne
  have hex := exists_dg_ne_zero hne
  obtain ⟨m, hm, hlt⟩ : ∃ m, dg m e ≠ 0 ∧ ∀ k < m, dg k e = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hm
    rw [dg_zero_eq_eps, h0, map_zero]
  apply hm
  rw [← he.eq, dg_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rcases Nat.lt_or_ge p.1 m with h1 | h1
  · rw [hlt _ h1, zero_mul]
  · rw [hlt p.2 (by omega), mul_zero]

/-- `RING_000163` is **strongly connected**: its only idempotents are `0` and `1`. -/
@[dart_ring_property]
theorem P_37_R_163 : P_37 R_163 := by
  intro e he
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (eps163 e) with h | h
  · exact .inl (eq_zero_of_isIdempotentElem_of_eps163 he h)
  · exact .inr (sub_eq_zero.mp
      (eq_zero_of_isIdempotentElem_of_eps163 he.one_sub (by simp [h]))).symm

end

section

/-! ### `RING_000163` is stably finite (`PROP_000042`)

`R₁₆₃` is connected `ℕ`-graded with degree-`0` part `𝔽₂` (the coaction `ψ` of `P_156.lean`), so
`Coaction.isStablyFiniteRing` applies over the commutative (hence stably finite) base `𝔽₂`. -/

/-- The grading of `R₁₆₃`, as a connected `ℕ`-grading over `𝔽₂` in coaction form. -/
noncomputable def G163 : Coaction (ZMod 2) R_163 where
  psi := psi163.toRingHom
  eps := eps163.toRingHom
  incl := algebraMap (ZMod 2) R_163
  evalOne_psi a := chi163_psi163 a
  psi_coeff_zero a := dg_zero_eq_eps a

@[simp] theorem G163_dg (n : ℕ) (a : R_163) : G163.dg n a = dg n a := rfl

@[dart_ring_property]
theorem P_42_R_163 : P_42 R_163 := by
  dsimp [P_42]
  exact G163.isStablyFiniteRing

end

section

/-! ### The specialization `φ : R_163 → 𝔽₂`

`R₁₆₃` is Camillo and Nielsen's McCoy ring (V. Camillo, P. P. Nielsen, *McCoy rings and
zero-divisors*, J. Pure Appl. Algebra **212** (2008) 599–615, §3).  The specialization
`φ : R₁₆₃ → 𝔽₂` sends `a₀ ↦ 1` and every other variable `↦ 0`.  (`φ` respects every relation:
each relator involves a `c`, `d`, `x_S` or `y_S` letter, or a `b`-letter times something, all of
which die.) -/

/-- Value of a base variable under `φ`: `a₀ ↦ 1`, everything else `↦ 0`. -/
def phiVal0163 : Gen163 → ZMod 2
  | .a 0 => 1
  | _ => 0

/-- Value of a level-`n` variable under `φ`: base variables as above, every `x_S`/`y_S` to `0`. -/
def phiValSig163 : ∀ n, Sig163 n → ZMod 2
  | 0 => phiVal0163
  | n + 1 => Sum.elim (phiValSig163 n) (fun _ => 0)

/-- Value of a variable of `Σ n, Σₙ` under `φ`. -/
def phiVal163 : Var163 → ZMod 2
  | ⟨n, v⟩ => phiValSig163 n v

@[simp] lemma phiVal163_va_zero : phiVal163 (va 0) = 1 := rfl

@[simp] lemma phiVal163_vb (i : ℕ) : phiVal163 (vb i) = 0 := by cases i <;> rfl

@[simp] lemma phiVal163_vc (i : ℕ) : phiVal163 (vc i) = 0 := by cases i <;> rfl

@[simp] lemma phiVal163_vd (i : ℕ) : phiVal163 (vd i) = 0 := by cases i <;> rfl

@[simp] lemma phiVal163_vx {n : ℕ} (S : Finset (Sig163 n)) : phiVal163 (vx S) = 0 := rfl

@[simp] lemma phiVal163_vy {n : ℕ} (S : Finset (Sig163 n)) : phiVal163 (vy S) = 0 := rfl

/-- The specialization `R₁₆₃ → 𝔽₂` sending `a₀ ↦ 1` and every other variable to `0`. -/
noncomputable def phi163 : R_163 →ₐ[ZMod 2] ZMod 2 :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) phiVal163, by
    intro p q h
    induction h with
    | tower n v => simp only [g163, FreeAlgebra.lift_ι_apply]; rfl
    | ac n => simp
    | adbc n => simp
    | bd n => simp
    | xa S j => simp
    | xb S j => simp
    | cy S j => simp
    | dy S j => simp
    | xs S s hs => simp
    | sy S s hs => simp⟩

@[simp] lemma phi163_v163 (v : Var163) : phi163 (v163 v) = phiVal163 v :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (ZMod 2) _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-! ### `RING_000163` is not left Bézout (`PROP_000067`)

If `R a₀ + R b₀ = R z`, then `ε(z) = 0`, and comparing degree-`1` components of `a₀ = r z` and
`b₀ = r' z` gives `a₀ = ε(r) · dg₁ z`, `b₀ = ε(r') · dg₁ z`.  Both are nonzero so
`ε(r) = ε(r') = 1` and `a₀ = b₀`, contradicting `φ(a₀) = 1 ≠ 0 = φ(b₀)`. -/

/-- If `a₀`-type variable `v` equals `r * z` with `ε z = 0`, then `v = dg₁ z`. -/
lemma var_eq_dg_one163 {v : Var163} {r z : R_163} (hz : eps163 z = 0) (h : r * z = v163 v) :
    v163 v = dg 1 z := by
  have h1 : dg 1 (r * z) = v163 v := by
    rw [h, dg, psi163_v163, Polynomial.coeff_monomial]; simp
  rw [dg_mul] at h1
  have h0z : dg 0 z = 0 := by rw [dg_zero_eq_eps, hz, map_zero]
  have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [hant, Finset.sum_pair (by decide)] at h1
  simp only [h0z, mul_zero, add_zero, dg_zero_eq_eps] at h1
  have hr : eps163 r = 1 := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (eps163 r) with h0 | h0
    · exfalso
      rw [h0, map_zero, zero_mul] at h1
      exact v163_ne_zero v h1.symm
    · exact h0
  rw [hr, map_one, one_mul] at h1
  exact h1.symm

/-- **`RING_000163` is not left Bézout** (`PROP_000067`). -/
@[dart_ring_property]
theorem not_P_67_left_R_163 : ¬ P_67.left R_163 := by
  dsimp [P_67, RingProperty.left]
  intro hbez
  set I : Ideal R_163 := Ideal.span {v163 (va 0), v163 (vb 0)} with hIdef
  have hfg : I.FG := Submodule.fg_span (Set.toFinite _)
  obtain ⟨d, hd⟩ := IsBezout.isPrincipal_of_FG I hfg
  have haI : v163 (va 0) ∈ I := Ideal.subset_span (by simp)
  have hbI : v163 (vb 0) ∈ I := Ideal.subset_span (by simp)
  have hdI : d ∈ I := by rw [hd]; exact Ideal.mem_span_singleton_self d
  rw [hd, Ideal.mem_span_singleton'] at haI hbI
  obtain ⟨r, hr⟩ := haI
  obtain ⟨r', hr'⟩ := hbI
  rw [hIdef, Ideal.mem_span_pair] at hdI
  obtain ⟨p, q, hpq⟩ := hdI
  have hε : eps163 d = 0 := by
    rw [← hpq]
    simp
  have e1 := var_eq_dg_one163 hε hr
  have e2 := var_eq_dg_one163 hε hr'
  have := congrArg phi163 (e1.trans e2.symm)
  rw [phi163_v163, phi163_v163, phiVal163_va_zero, phiVal163_vb] at this
  exact one_ne_zero this

end

section

/-! ### `RING_000163` is left nonsingular (`PROP_000073`)

Camillo–Nielsen's McCoy ring (*McCoy rings and zero-divisors*, J. Pure Appl. Algebra **212**
(2008) 599–615, §3).  Given `x ≠ 0`, let `x ∈ adj163 T` and take the letter `w = y_∅` at level
`lvl163 T`, born above every letter of `x`.  By `Phi163_mul_vy_mul`,
`Φ(r w x) = Φ(r w) · Φ(x)` in the free monoid algebra on words, which has no zero divisors; as
`Φ` is injective, `r w x = 0` forces `r w = 0`.  So the nonzero left ideal `R w` meets `l(x)`
trivially, and `l(x)` is not essential. -/

/-- **`RING_000163` is left nonsingular** (`PROP_000073`). -/
@[dart_ring_property]
theorem P_73_left_R_163 : P_73.left R_163 := by
  intro x hx
  by_contra hne
  obtain ⟨T, hT⟩ := exists_adj163 x
  set w : R_163 := v163 (vy (∅ : Finset (Sig163 (lvl163 T)))) with hw
  have hK : Ideal.span ({w} : Set R_163) ≠ ⊥ := by
    intro h
    have : w ∈ Ideal.span ({w} : Set R_163) := Ideal.subset_span rfl
    rw [h, Ideal.mem_bot] at this
    exact v163_ne_zero _ this
  refine hx _ hK (eq_bot_iff.mpr fun z hz => ?_)
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz2
  have hzx : r * w * x = 0 := (mem_leftAnnihilator.mp hz1) x rfl
  have key := Phi163_mul_vy_mul hT le_rfl ∅ r
  rw [← hw, hzx] at key
  have h0 : Phi163 0 = 0 := by simp [Phi163]
  rw [h0] at key
  rcases cat163_eq_zero key.symm with h | h
  · exact (Submodule.mem_bot _).mpr (Phi163_eq_zero h)
  · exact absurd (Phi163_eq_zero h) hne

end

section

/-! ### `RING_000163` fails DCC on left annihilators (`PROP_000090`)

With `S n = {c₁, …, cₙ} ⊆ Σ₀` and `wₙ = x_{S n}`, the chain `fₙ = l.ann{c₁, …, cₙ}` is strictly
decreasing: `wₙ ∈ fₙ` by the relations `xs`, while `wₙ cₙ₊₁ ≠ 0` is witnessed by a matrix
specialization `sp n : R₁₆₃ → M₂(𝔽₂)` with `x_{S n} ↦ E₁₂`, `cₙ₊₁ ↦ E₂₁`, all else `↦ 0`. -/

/-- The finite set `{c₁, …, cₙ} ⊆ Σ₀`. -/
def S163 (n : ℕ) : Finset (Sig163 0) :=
  (Finset.range n).image (fun i => (Gen163.c (i + 1) : Sig163 0))

lemma mem_S163 {n : ℕ} {s : Sig163 0} : s ∈ S163 n ↔ ∃ i < n, s = Gen163.c (i + 1) := by
  refine Finset.mem_image.trans ?_
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_range.mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_range.mpr hi, rfl⟩

/-- Base-level values of `sp n`: `c_{n+1} ↦ E₂₁`, everything else `↦ 0`. -/
def spVal0163 (n : ℕ) : Gen163 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | .c j => if j = n + 1 then !![0, 0; 1, 0] else 0
  | _ => 0

/-- Level-by-level values of `sp n`. -/
def spValSig163 (n : ℕ) : ∀ k, Sig163 k → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | 0 => spVal0163 n
  | 1 => Sum.elim (spValSig163 n 0)
      (Sum.elim (fun S => if S = S163 n then !![0, 1; 0, 0] else 0) (fun _ => 0))
  | k + 2 => Sum.elim (spValSig163 n (k + 1)) (fun _ => 0)

def spVal163 (n : ℕ) : Var163 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | ⟨k, v⟩ => spValSig163 n k v

@[simp] lemma spVal163_va (n i : ℕ) : spVal163 n (va i) = 0 := rfl
@[simp] lemma spVal163_vb (n i : ℕ) : spVal163 n (vb i) = 0 := rfl
@[simp] lemma spVal163_vd (n i : ℕ) : spVal163 n (vd i) = 0 := rfl

lemma spVal163_vy (n : ℕ) {k : ℕ} (S : Finset (Sig163 k)) : spVal163 n (vy S) = 0 := by
  cases k with
  | zero => rfl
  | succ k => rfl

lemma spVal163_vx_succ (n : ℕ) {k : ℕ} (S : Finset (Sig163 (k + 1))) :
    spVal163 n (vx S) = 0 := rfl

lemma spVal163_vx_zero (n : ℕ) (S : Finset (Sig163 0)) :
    spVal163 n (vx S) = if S = S163 n then !![0, 1; 0, 0] else 0 := rfl

lemma spVal163_vc (n j : ℕ) :
    spVal163 n (vc j) = if j = n + 1 then !![0, 0; 1, 0] else 0 := rfl

lemma spVal163_up (n k : ℕ) (v : Sig163 k) :
    spVal163 n ⟨k + 1, Sig163.up v⟩ = spVal163 n ⟨k, v⟩ := by
  cases k with
  | zero => rfl
  | succ k => rfl

noncomputable def sp163 (n : ℕ) : R_163 →ₐ[ZMod 2] Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) (spVal163 n), by
    intro p q h
    induction h with
    | tower k v => simp only [g163, FreeAlgebra.lift_ι_apply]; exact (spVal163_up n k v).symm
    | ac k => simp [Finset.sum_eq_zero, g163]
    | adbc k => simp [g163]
    | bd k => simp [g163]
    | xa S j => simp [g163]
    | xb S j => simp [g163]
    | cy S j => simp [g163, spVal163_vy]
    | dy S j => simp [g163, spVal163_vy]
    | @xs k S s hs =>
        cases k with
        | zero =>
            simp only [g163, map_mul, FreeAlgebra.lift_ι_apply, map_zero]
            rw [spVal163_vx_zero]
            split_ifs with hS
            · subst hS
              obtain ⟨i, hi, rfl⟩ := mem_S163.mp hs
              have : spVal163 n ⟨0, Gen163.c (i + 1)⟩ = 0 := by
                rw [show (⟨0, Gen163.c (i + 1)⟩ : Var163) = vc (i + 1) from rfl, spVal163_vc]
                simp [show i ≠ n by omega]
              rw [this, mul_zero]
            · rw [zero_mul]
        | succ k =>
            simp only [g163, map_mul, FreeAlgebra.lift_ι_apply, map_zero]
            rw [show spVal163 n (vx S) = 0 from rfl, zero_mul]
    | @sy k S s hs =>
        simp only [g163, map_mul, FreeAlgebra.lift_ι_apply, map_zero]
        rw [spVal163_vy, mul_zero]⟩

@[simp] lemma sp163_v163 (n : ℕ) (v : Var163) : sp163 n (v163 v) = spVal163 n v :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (ZMod 2) _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- **`RING_000163` fails DCC on left annihilators** (`PROP_000090`). -/
@[dart_ring_property]
theorem not_P_90_left_R_163 : ¬ P_90.left R_163 := by
  intro h
  obtain ⟨n, hn⟩ := h (fun n => {a : R_163 | ∀ x ∈ ({v163 (vc (i + 1)) | i < n} : Set R_163),
      a * x = 0})
    (fun n => ⟨_, rfl⟩)
    (fun n a ha x hx => ha x (by
      obtain ⟨i, hi, rfl⟩ := hx
      exact ⟨i, by omega, rfl⟩))
  have hw : v163 (vx (S163 n)) ∈ {a : R_163 | ∀ x ∈ ({v163 (vc (i + 1)) | i < n} : Set R_163),
      a * x = 0} := by
    rintro x ⟨i, hi, rfl⟩
    have : mk163 (g163 (vx (S163 n)) * g163 (vc (i + 1))) = mk163 0 :=
      mk163_rel (Rel163.xs (S163 n) (Gen163.c (i + 1)) (mem_S163.mpr ⟨i, hi, rfl⟩))
    simpa [g163] using this
  have h2 := hn hw (v163 (vc (n + 1 )) ) ⟨n, Nat.lt_succ_self n, rfl⟩
  have := congrArg (sp163 n) h2
  rw [map_mul, map_zero, sp163_v163, sp163_v163, spVal163_vx_zero, spVal163_vc] at this
  simp only [↓reduceIte] at this
  revert this
  decide +kernel

end

section

/-! ### `RING_000163` is countable (`PROP_000149`)

Each `Σₙ` is countable (finite subsets of a countable type are countable), so `R₁₆₃` is a
quotient of the free `𝔽₂`-algebra on the countable set `Σ n, Σₙ`. -/

instance : Countable Gen163 :=
  Function.Injective.countable (f := (fun g => match g with
    | .a i => (0, i) | .b i => (1, i) | .c i => (2, i) | .d i => ((3 : ℕ), i) :
      Gen163 → ℕ × ℕ))
    (by intro x y h; cases x <;> cases y <;> simp_all)

instance countableSig163 : ∀ n, Countable (Sig163 n)
  | 0 => inferInstanceAs (Countable Gen163)
  | n + 1 => by
      have := countableSig163 n
      exact inferInstanceAs (Countable (Sig163 n ⊕ Finset (Sig163 n) ⊕ Finset (Sig163 n)))

@[dart_ring_property]
theorem P_149_R_163 : P_149 R_163 := by
  change Countable R_163
  have : Countable (FreeMonoid Var163) :=
    Function.Injective.countable (f := FreeMonoid.toList) (fun _ _ => FreeMonoid.ext)
  have : Countable (FreeMonoid Var163 →₀ ZMod 2) := inferInstance
  have hinj : Function.Injective fun p : A163 =>
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ZMod 2) (X := Var163) p).coeff :=
    MonoidAlgebra.coeff_injective.comp (AlgEquiv.injective _)
  have : Countable A163 := hinj.countable
  exact mk163_surjective.countable

end

section

open Polynomial

/-! ### `RING_000163` is not Armendariz (`PROP_000155`)

The specialization `arm163 : R₁₆₃ → M₂(𝔽₂)`, `a₀ ↦ E₂₂`, `b₀ ↦ E₂₁`, `c₀ ↦ E₁₂`, `d₀ ↦ E₂₂`, all
other variables `↦ 0`, respects the relations.  Then `(a₀ + b₀ t)(c₀ + d₀ t) = 0` in `R[t]` while
`a₀ d₀ ↦ E₂₂ ≠ 0`. -/

lemma E22_mul_E12_163 : E22163 * E12163 = 0 := by decide +kernel
lemma E22_mul_E22_163 : E22163 * E22163 = E22163 := by decide +kernel
lemma E21_mul_E12_163 : E21163 * E12163 = E22163 := by decide +kernel
lemma E21_mul_E22_163 : E21163 * E22163 = 0 := by decide +kernel
lemma E22_ne_zero_163 : E22163 ≠ 0 := by decide +kernel

def armVal0163 : Gen163 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | .a 0 => E22163
  | .b 0 => E21163
  | .c 0 => E12163
  | .d 0 => E22163
  | _ => 0

def armValSig163 : ∀ n, Sig163 n → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | 0 => armVal0163
  | n + 1 => Sum.elim (armValSig163 n) (fun _ => 0)

def armVal163 : Var163 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | ⟨n, v⟩ => armValSig163 n v

@[simp] lemma armVal163_va_zero : armVal163 (va 0) = E22163 := rfl
@[simp] lemma armVal163_vb_zero : armVal163 (vb 0) = E21163 := rfl
@[simp] lemma armVal163_vc_zero : armVal163 (vc 0) = E12163 := rfl
@[simp] lemma armVal163_vd_zero : armVal163 (vd 0) = E22163 := rfl
@[simp] lemma armVal163_va_succ (i : ℕ) : armVal163 (va (i + 1)) = 0 := rfl
@[simp] lemma armVal163_vb_succ (i : ℕ) : armVal163 (vb (i + 1)) = 0 := rfl
@[simp] lemma armVal163_vc_succ (i : ℕ) : armVal163 (vc (i + 1)) = 0 := rfl
@[simp] lemma armVal163_vd_succ (i : ℕ) : armVal163 (vd (i + 1)) = 0 := rfl
@[simp] lemma armVal163_vx {n : ℕ} (S : Finset (Sig163 n)) : armVal163 (vx S) = 0 := rfl
@[simp] lemma armVal163_vy {n : ℕ} (S : Finset (Sig163 n)) : armVal163 (vy S) = 0 := rfl

/-- Every pair `(i, j) ≠ (0, 0)` has a positive index, so its summand dies. -/
lemma arm_sum_zero163 (n : ℕ) (hn : n ≠ 0) (F : ℕ × ℕ → Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hF : ∀ i j, (i ≠ 0 ∨ j ≠ 0) → F (i, j) = 0) :
    ∑ p ∈ Finset.antidiagonal n, F p = 0 := by
  refine Finset.sum_eq_zero fun ⟨i, j⟩ hp => hF i j ?_
  have := Finset.mem_antidiagonal.mp hp
  simp only at this
  omega

noncomputable def arm163 : R_163 →ₐ[ZMod 2] Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) armVal163, by
    intro p q h
    induction h with
    | tower n v => simp only [g163, FreeAlgebra.lift_ι_apply]; rfl
    | ac n =>
        simp only [map_sum, map_mul, FreeAlgebra.lift_ι_apply, map_zero]
        by_cases hn : n = 0
        · subst hn
          simp [E22_mul_E12_163]
        · refine arm_sum_zero163 n hn _ fun i j hij => ?_
          rcases hij with hi | hj
          · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
            simp
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
            simp
    | adbc n =>
        simp only [map_sum, map_mul, map_add, FreeAlgebra.lift_ι_apply, map_zero]
        by_cases hn : n = 0
        · subst hn
          simp only [Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton,
            armVal163_va_zero, armVal163_vd_zero, armVal163_vb_zero, armVal163_vc_zero,
            E22_mul_E22_163, E21_mul_E12_163]
          decide +kernel
        · refine arm_sum_zero163 n hn _ fun i j hij => ?_
          rcases hij with hi | hj
          · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
            simp
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
            simp
    | bd n =>
        simp only [map_sum, map_mul, FreeAlgebra.lift_ι_apply, map_zero]
        by_cases hn : n = 0
        · subst hn
          simp [E21_mul_E22_163]
        · refine arm_sum_zero163 n hn _ fun i j hij => ?_
          rcases hij with hi | hj
          · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
            simp
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
            simp
    | xa S j => simp
    | xb S j => simp
    | cy S j => simp
    | dy S j => simp
    | xs S s hs => simp
    | sy S s hs => simp⟩

@[simp] lemma arm163_v163 (v : Var163) : arm163 (v163 v) = armVal163 v :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (ZMod 2) _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

lemma rel0_ac163 : v163 (va 0) * v163 (vc 0) = 0 := by
  have := mk163_rel (Rel163.ac 0)
  simpa [g163] using this

lemma rel0_adbc163 : v163 (va 0) * v163 (vd 0) + v163 (vb 0) * v163 (vc 0) = 0 := by
  have := mk163_rel (Rel163.adbc 0)
  simpa [g163] using this

lemma rel0_bd163 : v163 (vb 0) * v163 (vd 0) = 0 := by
  have := mk163_rel (Rel163.bd 0)
  simpa [g163] using this

/-- **`RING_000163` is not Armendariz** (`PROP_000155`). -/
@[dart_ring_property]
theorem not_P_155_R_163 : ¬ P_155 R_163 := by
  intro h
  have hfg : (C (v163 (va 0)) + C (v163 (vb 0)) * X) * (C (v163 (vc 0)) + C (v163 (vd 0)) * X)
      = 0 := by
    have e : (C (v163 (va 0)) + C (v163 (vb 0)) * X) * (C (v163 (vc 0)) + C (v163 (vd 0)) * X)
        = C (v163 (va 0) * v163 (vc 0))
          + C (v163 (va 0) * v163 (vd 0) + v163 (vb 0) * v163 (vc 0)) * X
          + C (v163 (vb 0) * v163 (vd 0)) * X ^ 2 := by
      simp only [C_mul, C_add, mul_add, add_mul, mul_assoc, X_mul, pow_two]
      abel
    rw [e, rel0_ac163, rel0_adbc163, rel0_bd163]
    simp
  have key := h _ _ hfg 0 1
  simp only [coeff_add, coeff_C_zero, coeff_C_succ, coeff_C_mul, coeff_X_zero,
    coeff_X_one, mul_one, mul_zero, add_zero, zero_add] at key
  have key2 := congrArg arm163 key
  rw [map_mul, map_zero, arm163_v163, arm163_v163] at key2
  exact E22_ne_zero_163 (by simpa [E22_mul_E22_163] using key2)

end

end DartLean
