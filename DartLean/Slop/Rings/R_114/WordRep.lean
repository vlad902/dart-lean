module

public import DartLean.Slop.Rings.R_114.Relations

@[expose] public section

namespace DartLean

/-! # `RING_000114`: the good words of degree `≤ 3` survive

`R_114 = 𝔽₂⟨a₀,a₁,a₂,b₀,b₁,b₂,c⟩ / I`.  Call a word **bad** if some letter `aᵢ` is followed by a
letter `bⱼ` at distance `1` or `2` (i.e. it contains a subword `aᵢbⱼ` or `aᵢ x bⱼ`), and **good**
if it has length `≤ 3` and is not bad.  Every relator of `R_114` is a combination of bad words
and words of length `≥ 4`; both kinds of word span two-sided ideals of the free algebra.  Hence
the good words are linearly independent modulo `I`.

We realise this by a representation, with no normal form: `R_114` acts on
`V = List (Fin 7) → 𝔽₂` (coefficient functions on words), the generator `g` sending `f` to
`u ↦ f (tail u)` if `u = g :: tail u` is good and to `0` otherwise.  Then `rho x δ_[]` reads off
the coefficients of `x` on the good words (`coef`).

The two structural facts about this action (`rhoFree_local`, `rhoFree_notGood`) say that
`rho x g u` only sees `g` on suffixes of `u`, up to the augmentation `ε x`.

Indices: `0,1,2 = a₀,a₁,a₂`, `3,4,5 = b₀,b₁,b₂`, `6 = c`. -/

namespace R_114.W

/-- Letters `a₀, a₁, a₂`. -/
def isA (i : Fin 7) : Bool := decide (i.val < 3)

/-- Letters `b₀, b₁, b₂`. -/
def isB (i : Fin 7) : Bool := decide (3 ≤ i.val ∧ i.val < 6)

/-- A word is *bad* if some `aᵢ` is followed by some `bⱼ` at distance `1` or `2`. -/
def bad : List (Fin 7) → Bool
  | x :: y :: rest =>
      (isA x && isB y) || (match rest with
        | z :: _ => isA x && isB z
        | [] => false) || bad (y :: rest)
  | _ => false

/-- A word is *good* if it has length `≤ 3` and is not bad. -/
def good (u : List (Fin 7)) : Bool := decide (u.length ≤ 3) && !bad u

/-- The coefficient space. -/
abbrev V : Type := List (Fin 7) → ZMod 2

/-- The action of a generator. -/
def act (i : Fin 7) : V →ₗ[ZMod 2] V where
  toFun f u := if u.head? = some i ∧ good u = true then f u.tail else 0
  map_add' f g := by
    funext u
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r f := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem act_apply (i : Fin 7) (f : V) (u : List (Fin 7)) :
    act i f u = if u.head? = some i ∧ good u = true then f u.tail else 0 := rfl

/-- The representation of the free algebra. -/
noncomputable def rhoFree : R_114Free →ₐ[ZMod 2] Module.End (ZMod 2) V :=
  FreeAlgebra.lift (ZMod 2) act

@[simp] theorem rhoFree_ι (i : Fin 7) : rhoFree (FreeAlgebra.ι (ZMod 2) i) = act i := by
  simp [rhoFree, FreeAlgebra.lift_ι_apply]

/-- A proper suffix of `u`. -/
def PSuf (t u : List (Fin 7)) : Prop := t <:+ u ∧ t.length < u.length

/-- **Locality.** If `g` vanishes on the proper suffixes of `u`, then `rho x g u = ε x · g u`. -/
theorem rhoFree_local (x : R_114Free) :
    ∀ (g : V) (u : List (Fin 7)), (∀ t, PSuf t u → g t = 0) →
      rhoFree x g u = R_114.epsFree x * g u := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
      intro g u _
      simp [AlgHom.commutes, Module.algebraMap_end_apply]
  | grade1 i =>
      intro g u hg
      rw [rhoFree_ι, act_apply, R_114.epsFree_ι, zero_mul]
      split_ifs with h
      · apply hg
        obtain ⟨h1, -⟩ := h
        cases u with
        | nil => simp at h1
        | cons a t => exact ⟨List.suffix_cons a t, by simp⟩
      · rfl
  | add x y hx hy =>
      intro g u hg
      rw [map_add, LinearMap.add_apply, Pi.add_apply, hx g u hg, hy g u hg, map_add, add_mul]
  | mul x y hx hy =>
      intro g u hg
      rw [map_mul, mul_apply_eq_comp]
      have h' : ∀ t, PSuf t u → rhoFree y g t = 0 := by
        intro t ht
        rw [hy g t (fun s hs => hg s ⟨hs.1.trans ht.1, hs.2.trans ht.2⟩), hg t ht, mul_zero]
      rw [hx _ u h', hy g u hg, map_mul, mul_assoc]

/-- **Off the good words**, `rho x g u = ε x · g u`. -/
theorem rhoFree_notGood (x : R_114Free) :
    ∀ (g : V) (u : List (Fin 7)), good u = false →
      rhoFree x g u = R_114.epsFree x * g u := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
      intro g u _
      simp [AlgHom.commutes, Module.algebraMap_end_apply]
  | grade1 i =>
      intro g u hu
      rw [rhoFree_ι, act_apply, R_114.epsFree_ι, zero_mul]
      simp [hu]
  | add x y hx hy =>
      intro g u hu
      rw [map_add, LinearMap.add_apply, Pi.add_apply, hx g u hu, hy g u hu, map_add, add_mul]
  | mul x y hx hy =>
      intro g u hu
      rw [map_mul, mul_apply_eq_comp, hx _ u hu, hy g u hu, map_mul, mul_assoc]

/-- If `g` vanishes on every suffix of `u` (including `u`), so does `rho x g`. -/
theorem rhoFree_eq_zero_of_suffix (x : R_114Free) (g : V) (u : List (Fin 7))
    (hg : ∀ t, t <:+ u → g t = 0) : rhoFree x g u = 0 := by
  rw [rhoFree_local x g u (fun t ht => hg t ht.1), hg u (List.suffix_refl u), mul_zero]

/-- An augmentation element raises the vanishing length by one. -/
theorem rhoFree_vanish_succ {x : R_114Free} (hx : R_114.epsFree x = 0) {g : V} {n : ℕ}
    (hg : ∀ t : List (Fin 7), t.length < n → g t = 0) :
    ∀ t : List (Fin 7), t.length < n + 1 → rhoFree x g t = 0 := by
  intro t ht
  rw [rhoFree_local x g t (fun s hs => hg s (by have := hs.2; omega)), hx, zero_mul]

theorem not_good_long (u : List (Fin 7)) (h : 4 ≤ u.length) : good u = false := by
  simp only [good, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]
  left; omega

/-- `aᵢ p bⱼ t` with `p` nonempty is never good. -/
theorem not_good_sandwich {i j : Fin 7} (hi : isA i = true) (hj : isB j = true)
    (p t : List (Fin 7)) (hp : p ≠ []) : good (i :: (p ++ j :: t)) = false := by
  match p, hp with
  | [x], _ =>
      have : bad (i :: x :: j :: t) = true := by simp [bad, hi, hj]
      simp [good, this]
  | x :: y :: q, _ =>
      apply not_good_long
      simp only [List.cons_append, List.length_cons, List.length_append]
      omega

theorem not_good_adjacent {i j : Fin 7} (hi : isA i = true) (hj : isB j = true)
    (t : List (Fin 7)) : good (i :: j :: t) = false := by
  have : bad (i :: j :: t) = true := by simp [bad, hi, hj]
  simp [good, this]

/-- The quadratic relators `aᵢ bⱼ` act as `0`. -/
theorem rhoFree_ab {i j : Fin 7} (hi : isA i = true) (hj : isB j = true) :
    rhoFree (FreeAlgebra.ι (ZMod 2) i * FreeAlgebra.ι (ZMod 2) j) = 0 := by
  refine LinearMap.ext fun g => funext fun u => ?_
  rw [map_mul, mul_apply_eq_comp, rhoFree_ι, rhoFree_ι, act_apply]
  simp only [LinearMap.zero_apply, Pi.zero_apply]
  split_ifs with h
  · rw [act_apply]
    split_ifs with h'
    · exfalso
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h1', -⟩ := h'
      match u, h1 with
      | _ :: t, h1 =>
          simp only [List.head?_cons, Option.some.injEq] at h1
          subst h1
          match t, h1' with
          | _ :: t', h1' =>
              simp only [List.tail_cons, List.head?_cons, Option.some.injEq] at h1'
              subst h1'
              rw [not_good_adjacent hi hj] at h2
              exact Bool.false_ne_true h2
    · rfl
  · rfl

/-- The cubic relators `aᵢ r bⱼ` (`r` in the augmentation ideal) act as `0`. -/
theorem rhoFree_arb {i j : Fin 7} (hi : isA i = true) (hj : isB j = true) {r : R_114Free}
    (hr : R_114.epsFree r = 0) :
    rhoFree (FreeAlgebra.ι (ZMod 2) i * r * FreeAlgebra.ι (ZMod 2) j) = 0 := by
  refine LinearMap.ext fun g => funext fun u => ?_
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, rhoFree_ι, rhoFree_ι,
    act_apply]
  simp only [LinearMap.zero_apply, Pi.zero_apply]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    match u, h1 with
    | _ :: u', h1 =>
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        simp only [List.tail_cons]
        rw [rhoFree_local r _ u' ?_, hr, zero_mul]
        intro t ht
        rw [act_apply]
        split_ifs with h3
        · exfalso
          obtain ⟨h3a, -⟩ := h3
          obtain ⟨⟨p, rfl⟩, hlen⟩ := ht
          match t, h3a with
          | _ :: t', h3a =>
              simp only [List.head?_cons, Option.some.injEq] at h3a
              subst h3a
              have hp : p ≠ [] := by
                rintro rfl
                simp at hlen
              rw [not_good_sandwich hi hj p t' hp] at h2
              exact Bool.false_ne_true h2
        · rfl
  · rfl

/-- The quartic relators act as `0`. -/
theorem rhoFree_quartic {r₁ r₂ r₃ r₄ : R_114Free} (h₁ : R_114.epsFree r₁ = 0)
    (h₂ : R_114.epsFree r₂ = 0) (h₃ : R_114.epsFree r₃ = 0)
    (h₄ : R_114.epsFree r₄ = 0) : rhoFree (r₁ * r₂ * r₃ * r₄) = 0 := by
  refine LinearMap.ext fun g => funext fun u => ?_
  simp only [map_mul, mul_apply_eq_comp, LinearMap.zero_apply, Pi.zero_apply]
  have v0 : ∀ t : List (Fin 7), t.length < 0 → g t = 0 := fun t ht => absurd ht (by omega)
  have v1 := rhoFree_vanish_succ h₄ v0
  have v2 := rhoFree_vanish_succ h₃ v1
  have v3 := rhoFree_vanish_succ h₂ v2
  have v4 := rhoFree_vanish_succ h₁ v3
  by_cases hu : u.length < 4
  · exact v4 u hu
  · rw [rhoFree_notGood r₁ _ u (not_good_long u (by omega)), h₁, zero_mul]

theorem isA_A (j : Fin 3) : isA (Fin.castLE (by omega) j) = true := by
  fin_cases j <;> decide

theorem isB_B (j : Fin 3) : isB ⟨3 + (j : ℕ), by omega⟩ = true := by
  fin_cases j <;> decide

theorem rhoFree_A_B (i j : Fin 3) : rhoFree (R_114.A i * R_114.B j) = 0 :=
  rhoFree_ab (isA_A i) (isB_B j)

theorem rhoFree_A_r_B (i j : Fin 3) {r : R_114Free} (hr : R_114.IsAug r) :
    rhoFree (R_114.A i * r * R_114.B j) = 0 :=
  rhoFree_arb (isA_A i) (isB_B j) hr

theorem rhoFree_rel {x y : R_114Free} (h : R_114.Rel x y) : rhoFree x = rhoFree y := by
  cases h with
  | a0b0 => rw [rhoFree_A_B, map_zero]
  | a1b2_a2b1 => rw [map_add, rhoFree_A_B, rhoFree_A_B, map_zero, add_zero]
  | a0b1_a1b0 => rw [map_add, rhoFree_A_B, rhoFree_A_B, map_zero, add_zero]
  | a0b2_a1b1_a2b0 =>
      rw [map_add, map_add, rhoFree_A_B, rhoFree_A_B, rhoFree_A_B, map_zero, add_zero, add_zero]
  | a2b2 => rw [rhoFree_A_B, map_zero]
  | a0rb0 r hr => rw [rhoFree_A_r_B 0 0 hr, map_zero]
  | a2rb2 r hr => rw [rhoFree_A_r_B 2 2 hr, map_zero]
  | asumrbsum r hr =>
      simp only [add_mul, mul_add, map_add, rhoFree_A_r_B _ _ hr, map_zero, add_zero]
  | quartic r₁ r₂ r₃ r₄ h₁ h₂ h₃ h₄ => rw [rhoFree_quartic h₁ h₂ h₃ h₄, map_zero]

/-- The representation of `R_114` on coefficient functions. -/
noncomputable def rho : R_114 →ₐ[ZMod 2] Module.End (ZMod 2) V :=
  RingQuot.liftAlgHom (ZMod 2) ⟨rhoFree, fun _ _ h => rhoFree_rel h⟩

@[simp] theorem rho_mk (x : R_114Free) : rho (R_114.mk x) = rhoFree x := by
  rw [rho, R_114.mk, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The image of the `i`-th generator. -/
noncomputable def gen (i : Fin 7) : R_114 := R_114.mk (FreeAlgebra.ι (ZMod 2) i)

@[simp] theorem rho_gen (i : Fin 7) : rho (gen i) = act i := by simp [gen]

theorem gen_a (j : Fin 3) : R_114.a j = gen (Fin.castLE (by omega) j) := rfl
theorem gen_b (j : Fin 3) : R_114.b j = gen ⟨3 + (j : ℕ), by omega⟩ := rfl
theorem gen_c : R_114.c = gen 6 := rfl

/-- The unit vector at the empty word. -/
def δ : V := fun t => if t = [] then 1 else 0

/-- The coefficient of `x` on the word `u` (meaningful for good `u`). -/
noncomputable def coef (u : List (Fin 7)) (x : R_114) : ZMod 2 := rho x δ u

theorem coef_add (u : List (Fin 7)) (x y : R_114) : coef u (x + y) = coef u x + coef u y := by
  simp [coef]

theorem coef_smul (u : List (Fin 7)) (r : ZMod 2) (x : R_114) : coef u (r • x) = r * coef u x := by
  simp [coef]

@[simp] theorem coef_zero (u : List (Fin 7)) : coef u 0 = 0 := by simp [coef]

theorem rho_eq_zero_of_suffix (x : R_114) (g : V) (u : List (Fin 7))
    (hg : ∀ t, t <:+ u → g t = 0) : rho x g u = 0 := by
  obtain ⟨X, rfl⟩ := R_114.mk_surjective x
  rw [rho_mk]
  exact rhoFree_eq_zero_of_suffix X g u hg

/-- `coef u (y * w) = 0` as soon as `rho w δ` vanishes on the suffixes of `u`. -/
theorem coef_mul_eq_zero (y w : R_114) (u : List (Fin 7))
    (hw : ∀ t, t <:+ u → rho w δ t = 0) : coef u (y * w) = 0 := by
  rw [coef, map_mul, mul_apply_eq_comp]
  exact rho_eq_zero_of_suffix y _ u hw

/-- The `ρ`-image of a generator applied to `f` is supported on words starting with it. -/
theorem act_ne_zero {i : Fin 7} {f : V} {t : List (Fin 7)} (h : act i f t ≠ 0) :
    ∃ t', t = i :: t' ∧ good t = true ∧ f t' ≠ 0 := by
  rw [act_apply] at h
  split_ifs at h with h'
  · obtain ⟨h1, h2⟩ := h'
    match t, h1 with
    | _ :: t', h1 =>
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        exact ⟨t', rfl, h2, h⟩
  · exact absurd rfl h

/-- `ρ (gen i * w) δ` is supported on `i :: s` if `ρ w δ` is supported on `s`. -/
theorem rho_gen_mul_support (i : Fin 7) (w : R_114) (s : List (Fin 7))
    (hs : ∀ t, rho w δ t ≠ 0 → t = s) : ∀ t, rho (gen i * w) δ t ≠ 0 → t = i :: s := by
  intro t ht
  rw [map_mul, mul_apply_eq_comp, rho_gen] at ht
  obtain ⟨t', rfl, -, h⟩ := act_ne_zero ht
  rw [hs t' h]

theorem rho_gen_support (i : Fin 7) : ∀ t, rho (gen i) δ t ≠ 0 → t = [i] := by
  intro t ht
  rw [rho_gen] at ht
  obtain ⟨t', rfl, -, h⟩ := act_ne_zero ht
  have : t' = [] := by by_contra h'; exact h (by simp [δ, h'])
  rw [this]

/-- Elements of `A³` are absorbed by `R` on both sides up to the augmentation. -/
theorem mul_triple (y p q r : R_114) (hp : R_114.eps p = 0) (hq : R_114.eps q = 0)
    (hr : R_114.eps r = 0) : y * (p * q * r) = R_114.eps y • (p * q * r) := by
  have hy : y = algebraMap (ZMod 2) R_114 (R_114.eps y) + (y - algebraMap (ZMod 2) R_114 (R_114.eps y)) := by
    abel
  have hy' : R_114.eps (y - algebraMap (ZMod 2) R_114 (R_114.eps y)) = 0 := by simp
  have hz : (y - algebraMap (ZMod 2) R_114 (R_114.eps y)) * (p * q * r) = 0 := by
    rw [← mul_assoc, ← mul_assoc]; exact R_114.quartic _ p q r hy' hp hq hr
  conv_lhs => rw [hy]
  rw [add_mul, hz, add_zero, ← Algebra.smul_def]

theorem triple_mul (y p q r : R_114) (hp : R_114.eps p = 0) (hq : R_114.eps q = 0)
    (hr : R_114.eps r = 0) : p * q * r * y = R_114.eps y • (p * q * r) := by
  have hy : y = algebraMap (ZMod 2) R_114 (R_114.eps y) + (y - algebraMap (ZMod 2) R_114 (R_114.eps y)) := by
    abel
  have hy' : R_114.eps (y - algebraMap (ZMod 2) R_114 (R_114.eps y)) = 0 := by simp
  conv_lhs => rw [hy]
  rw [mul_add, R_114.quartic p q r _ hp hq hr hy', add_zero, ← Algebra.commutes,
    ← Algebra.smul_def]

@[simp] theorem eps_gen (i : Fin 7) : R_114.eps (gen i) = 0 := by simp [gen]

theorem coef_ccc_ccc : coef [6, 6, 6] (R_114.c * R_114.c * R_114.c) = 1 := by
  simp [coef, gen_c, map_mul, mul_apply_eq_comp, act_apply, δ, good, bad, isA, isB]

theorem coef_cca0_ccc : coef [6, 6, 0] (R_114.c * R_114.c * R_114.c) = 0 := by
  simp [coef, gen_c, map_mul, mul_apply_eq_comp, act_apply, good, bad, isA, isB]

theorem coef_ccc_cca0 : coef [6, 6, 6] (R_114.c * R_114.c * R_114.a 0) = 0 := by
  simp [coef, gen_a, gen_c, map_mul, mul_apply_eq_comp, act_apply, good, bad, isA, isB]

theorem coef_cca0_cca0 : coef [6, 6, 0] (R_114.c * R_114.c * R_114.a 0) = 1 := by
  simp [coef, gen_a, gen_c, map_mul, mul_apply_eq_comp, act_apply, δ, good, bad, isA, isB]

theorem ccc_ne_zero : R_114.c * R_114.c * R_114.c ≠ 0 := fun h => by
  have := coef_ccc_ccc
  rw [h, coef_zero] at this
  exact zero_ne_one this

theorem eps_c : R_114.eps R_114.c = 0 := by rw [gen_c]; exact eps_gen 6

theorem eps_a (j : Fin 3) : R_114.eps (R_114.a j) = 0 := by rw [gen_a]; exact eps_gen _

end R_114.W

end DartLean

namespace DartLean.R_114T

theorem gen_one : DartLean.R_114.W.gen 1 = R_114.a 1 := rfl

end DartLean.R_114T

namespace DartLean.R_114T

theorem gen_two : DartLean.R_114.W.gen 2 = R_114.a 2 := rfl

end DartLean.R_114T

namespace DartLean.R_114T

theorem gen_four : DartLean.R_114.W.gen 4 = R_114.b 1 := rfl

end DartLean.R_114T

namespace DartLean.R_114T

theorem gen_five : DartLean.R_114.W.gen 5 = R_114.b 2 := rfl

end DartLean.R_114T

namespace DartLean.R_114T

theorem gen_three : DartLean.R_114.W.gen 3 = R_114.b 0 := rfl

end DartLean.R_114T

namespace DartLean.R_114T

theorem gen_zero : DartLean.R_114.W.gen 0 = R_114.a 0 := rfl

end DartLean.R_114T
