module

public import DartLean.Slop.Socle.MaxRingPrincipal
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

/-!
# Max rings and ideal-adic powers: free ideals in max rings

A **left max ring** is a ring over which every nonzero left module has a maximal submodule (DART
`PROP_000148`).  This file proves:

**Key lemma** (`false_of_left`, `false_of_right`).  Let `R` be a left (or right) max ring, `I` a
two-sided ideal and `a ∈ I`.  Then `a ^ k ∈ I ^ (k + 1)` for some `k`.

*Proof.*  Suppose `a ^ k ∉ I ^ (k + 1)` for every `k`.  Let `M` be the colimit of the left modules
`R ⧸ I ^ n` along right multiplication by `a` (well defined because `I ^ n a ⊆ I ^ (n + 1)`).  The
class of `1` in `R ⧸ I` survives in `M`, so `M ≠ 0`; let `S` be a simple quotient of `M` and `sₙ`
the image of `1 ∈ R ⧸ I ^ n`, so `a sₙ₊₁ = sₙ`, `I ^ n sₙ = 0` and the `sₙ` generate `S`.  The
submodule `I S` is `0` or `S`.  If `I S = 0` then `sₙ = a sₙ₊₁ = 0` for all `n`, so `S = 0`.  If
`I S = S`, pick `sₙ ≠ 0`; the annihilator of `I ^ n` in `S` is a nonzero submodule, hence `S`; and
`I ^ (k + 1) S = 0` together with `S = I S` gives `I ^ k S = 0`, down to `I ^ 0 S = S = 0`. ∎

Rather than a colimit of quotients, the module `M` is built here as a quotient of the colimit
`MaxRingPrincipal.Colim a` of `R --·a--> R --·a--> ⋯` (already used for `LOG_000392`) by the
submodule of classes `y • uₘ` with `y ∈ I ^ m`.  The lemma is proved for an abstract filtration
`F` (`MaxRingPRU.Filt`), which transports to `Rᵐᵒᵖ` without change; this gives the right-max form.

**Free ideals.**  If a nonzero proper two-sided ideal `I` is free as a *left* module, with basis
vector `e` and coordinate `c : I → R` (left linear, `c e = 1`), then `a = e` has `a ^ k ∉ I ^ (k + 1)`
for every `k`: elements of `I ^ (k + 1) = I ^ k I` have all coordinates in `I ^ k`
(`c (x i) = x c(i)`), while `c (a ^ k e) = a ^ k`.  Induction on `k` from `1 ∉ I` finishes it.  So by
the key lemma:

* `isSimpleRing_of_free_left_of_max_left` / `_right`: if every two-sided ideal is free as a
  left (`Rᵐᵒᵖ`: right) module, `R` is nontrivial, and `R` is max on either side, then `R` is simple.

In particular a left or right free ideal ring (fir) that is a left or right max ring is simple
(T_101120, T_101121 and their mirrors).  Neither the unique-rank (IBN) clause of "fir", nor freeness of
the one-sided ideals, nor that `R` is a domain is used.  It generalizes `LOG_000392` (principal
left ideal domain ∧ left max ⟹ simple), whose proof is the case `I = R d` with `d` normal.
Freeness cannot be weakened to projectivity: a hereditary max domain need not be simple.
-/

universe u

namespace DartLean

namespace MaxRingPRU

open MaxRingPrincipal

variable {R : Type u} [Ring R]

/-- An abstract "`I`-adic" filtration by two-sided ideals `F n` (morally `I ^ n`, with `F 1` the
ideal `I`), together with an element `a ∈ F 1` whose powers satisfy `a ^ k ∉ F (k + 1)`.  The key
lemma says no such data exist over a left (or right) max ring. -/
structure Filt (a : R) (F : ℕ → Set R) : Prop where
  zero_mem : ∀ n, (0 : R) ∈ F n
  add_mem : ∀ n x y, x ∈ F n → y ∈ F n → x + y ∈ F n
  mul_mem_left : ∀ n r x, x ∈ F n → r * x ∈ F n
  mul_mem_right : ∀ n x r, x ∈ F n → x * r ∈ F n
  one_mem : (1 : R) ∈ F 0
  mul_succ : ∀ k x y, x ∈ F k → y ∈ F 1 → x * y ∈ F (k + 1)
  succ_mul : ∀ k x y, y ∈ F 1 → x ∈ F k → y * x ∈ F (k + 1)
  mem_one : a ∈ F 1
  pow_not_mem : ∀ k, a ^ k ∉ F (k + 1)

/-- Transport of the data to `Rᵐᵒᵖ`. -/
theorem Filt.op {a : R} {F : ℕ → Set R} (h : Filt a F) :
    Filt (MulOpposite.op a) (fun n => MulOpposite.unop ⁻¹' F n) where
  zero_mem n := h.zero_mem n
  add_mem n _ _ hx hy := h.add_mem n _ _ hx hy
  mul_mem_left n _ _ hx := h.mul_mem_right n _ _ hx
  mul_mem_right n _ _ hx := h.mul_mem_left n _ _ hx
  one_mem := h.one_mem
  mul_succ k _ _ hx hy := h.succ_mul k _ _ hy hx
  succ_mul k _ _ hy hx := h.mul_succ k _ _ hx hy
  mem_one := h.mem_one
  pow_not_mem k := by
    simpa [Set.mem_preimage, MulOpposite.unop_pow] using h.pow_not_mem k

/-- Transport of the data from `Rᵐᵒᵖ` back to `R`. -/
theorem Filt.unop {a : Rᵐᵒᵖ} {F : ℕ → Set Rᵐᵒᵖ} (h : Filt a F) :
    Filt (MulOpposite.unop a) (fun n => MulOpposite.op ⁻¹' F n) where
  zero_mem n := h.zero_mem n
  add_mem n _ _ hx hy := h.add_mem n _ _ hx hy
  mul_mem_left n _ _ hx := h.mul_mem_right n _ _ hx
  mul_mem_right n _ _ hx := h.mul_mem_left n _ _ hx
  one_mem := h.one_mem
  mul_succ k _ _ hx hy := h.succ_mul k _ _ hy hx
  succ_mul k _ _ hy hx := h.mul_succ k _ _ hx hy
  mem_one := h.mem_one
  pow_not_mem k := by
    simpa [Set.mem_preimage, MulOpposite.op_pow] using h.pow_not_mem k

theorem Filt.mul_pow_mem {a : R} {F : ℕ → Set R} (h : Filt a F) {n : ℕ} {x : R} (hx : x ∈ F n) :
    ∀ k, x * a ^ k ∈ F (n + k)
  | 0 => by simpa using hx
  | k + 1 => by
    rw [pow_succ, ← mul_assoc]
    exact h.mul_succ _ _ _ (h.mul_pow_mem hx k) h.mem_one

/-- `uₙ = a ^ k • uₙ₊ₖ` in the colimit of `R --·a--> R --·a--> ⋯`. -/
theorem gen_eq_pow_smul (a : R) (n : ℕ) : ∀ k, Colim.gen a n = a ^ k • Colim.gen a (n + k)
  | 0 => by simp
  | k + 1 => by
    rw [gen_eq_pow_smul a n k, ← Colim.smul_gen_succ a (n + k), smul_smul, ← pow_succ]
    rfl

/-- Left max form: over a left max ring there is no `Filt` data. -/
theorem false_of_left {a : R} {F : ℕ → Set R} (h : Filt a F)
    (hmax : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      Nontrivial M → ∃ N : Submodule R M, IsCoatom N) : False := by
  classical
  -- The submodule of classes `y • uₘ`, `y ∈ F m`; the quotient is `colim (R ⧸ F n, ·a)`.
  let N : Submodule R (Colim a) :=
    { carrier := {z | ∃ m y, y ∈ F m ∧ y • Colim.gen a m = z}
      add_mem' := by
        rintro _ _ ⟨m₁, y₁, hy₁, rfl⟩ ⟨m₂, y₂, hy₂, rfl⟩
        refine ⟨m₁ + m₂, y₁ * a ^ m₂ + y₂ * a ^ m₁,
          h.add_mem _ _ _ (h.mul_pow_mem hy₁ m₂) (by rw [add_comm]; exact h.mul_pow_mem hy₂ m₁),
          ?_⟩
        rw [add_smul, mul_smul, mul_smul, ← gen_eq_pow_smul, add_comm m₁ m₂, ← gen_eq_pow_smul]
      zero_mem' := ⟨0, 0, h.zero_mem 0, zero_smul _ _⟩
      smul_mem' := by
        rintro r _ ⟨m, y, hy, rfl⟩
        exact ⟨m, r * y, h.mul_mem_left _ _ _ hy, mul_smul _ _ _⟩ }
  have hmemN : ∀ m y, y ∈ F m → y • Colim.gen a m ∈ N := fun m y hy => ⟨m, y, hy, rfl⟩
  -- `u₁ ∉ N`, because `a ^ k ∉ F (k + 1)`.
  have hu1 : Colim.gen a 1 ∉ N := by
    rintro ⟨m, y, hy, hyu⟩
    have e1 : Colim.gen a 1 = a ^ m • Colim.gen a (m + 1) := by
      rw [gen_eq_pow_smul a 1 m, add_comm]
    have e2 : y • Colim.gen a m = (y * a) • Colim.gen a (m + 1) := by
      rw [gen_eq_pow_smul a m 1, pow_one, mul_smul]
    have hof : Colim.of a (m + 1) (a ^ m) = Colim.of a (m + 1) (y * a) := by
      rw [← Colim.smul_gen, ← Colim.smul_gen, ← e1, ← e2, hyu]
    obtain ⟨j, hj, hjeq⟩ := Module.DirectLimit.exists_eq_of_of_eq hof
    simp only [sysMap_apply] at hjeq
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_sub_cancel_left] at hjeq
    apply h.pow_not_mem (m + t)
    rw [pow_add, hjeq, show m + t + 1 = m + 1 + t by omega]
    exact h.mul_pow_mem (h.mul_succ _ _ _ hy h.mem_one) t
  have hNtop : N ≠ ⊤ := fun hN => hu1 (hN ▸ Submodule.mem_top)
  have hnt : Nontrivial (Colim a ⧸ N) := Submodule.Quotient.nontrivial_iff.2 hNtop
  obtain ⟨P, hP⟩ := hmax _ hnt
  -- The simple module `S` and the images `sₙ` of the `uₙ`.
  let S := (Colim a ⧸ N) ⧸ P
  have hS : IsSimpleModule R S := isSimpleModule_iff_isCoatom.2 hP
  let π : Colim a →ₗ[R] S := P.mkQ ∘ₗ N.mkQ
  have hπ : Function.Surjective π := P.mkQ_surjective.comp N.mkQ_surjective
  let s : ℕ → S := fun n => π (Colim.gen a n)
  have hs_succ : ∀ n, a • s (n + 1) = s n := by
    intro n
    simp only [s, ← map_smul, Colim.smul_gen_succ]
  have hs_span : ∀ z : S, ∃ (n : ℕ) (x : R), x • s n = z := by
    intro z
    obtain ⟨w, rfl⟩ := hπ z
    obtain ⟨n, x, hx⟩ := Colim.exists_gen a w
    exact ⟨n, x, by simp only [s, ← map_smul, hx]⟩
  have hs_kill : ∀ n y, y ∈ F n → y • s n = 0 := by
    intro n y hy
    rw [show y • s n = π (y • Colim.gen a n) from (map_smul π y _).symm]
    change P.mkQ (N.mkQ _) = 0
    rw [N.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 (hmemN n y hy), map_zero]
  -- Annihilators of the `F n` in `S` are submodules.
  let A : ℕ → Submodule R S := fun n =>
    { carrier := {z | ∀ y ∈ F n, y • z = 0}
      add_mem' := fun hz hw y hy => by rw [smul_add, hz y hy, hw y hy, add_zero]
      zero_mem' := fun y _ => smul_zero y
      smul_mem' := fun r z hz y hy => by
        rw [smul_smul]; exact hz _ (h.mul_mem_right _ _ _ hy) }
  -- `I S`.
  let T : Submodule R S := Submodule.span R {z | ∃ i ∈ F 1, ∃ w : S, i • w = z}
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : S)
  rcases eq_bot_or_eq_top T with hT | hT
  · -- `I S = 0`: then every `sₙ = a • sₙ₊₁` vanishes.
    obtain ⟨n, x, rfl⟩ := hs_span z₀
    have : s n ∈ T := by
      rw [← hs_succ n]
      exact Submodule.subset_span ⟨a, h.mem_one, s (n + 1), rfl⟩
    rw [hT, Submodule.mem_bot] at this
    exact hz₀ (by rw [this, smul_zero])
  · -- `I S = S`: kill `S` by descending from some `F n`.
    have hstep : ∀ k, A (k + 1) = ⊤ → A k = ⊤ := by
      intro k hk
      rw [eq_top_iff, ← hT, Submodule.span_le]
      rintro _ ⟨i, hi, w, rfl⟩ y hy
      rw [smul_smul]
      exact (hk ▸ Submodule.mem_top : w ∈ A (k + 1)) _ (h.mul_succ _ _ _ hy hi)
    obtain ⟨n, x, hx⟩ := hs_span z₀
    have hsn : s n ≠ 0 := fun h0 => hz₀ (by rw [← hx, h0, smul_zero])
    have hAn : A n = ⊤ := by
      refine (eq_bot_or_eq_top (A n)).resolve_left fun hbot => hsn ?_
      have : s n ∈ A n := fun y hy => hs_kill n y hy
      rwa [hbot, Submodule.mem_bot] at this
    have hdown : ∀ k d, d + k = n → A d = ⊤ := by
      intro k
      induction k with
      | zero => intro d hd; simp only [add_zero] at hd; exact hd ▸ hAn
      | succ k ih => intro d hd; exact hstep d (ih (d + 1) (by omega))
    have h0 : z₀ ∈ A 0 := hdown n 0 (by omega) ▸ Submodule.mem_top
    exact hz₀ (by simpa using h0 1 h.one_mem)

/-- Right max form. -/
theorem false_of_right {a : R} {F : ℕ → Set R} (h : Filt a F)
    (hmax : ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M],
      Nontrivial M → ∃ N : Submodule Rᵐᵒᵖ M, IsCoatom N) : False :=
  false_of_left h.op hmax

/-! ### Powers of an ideal, and free ideals -/

/-- The powers `I ^ n` of a left ideal (`Ideal R` has no monoid structure for noncommutative `R`):
`ipow I 0 = ⊤`, `ipow I (n + 1) = ipow I n * I`. -/
def ipow (I : Ideal R) : ℕ → Ideal R
  | 0 => ⊤
  | n + 1 => ipow I n * I

theorem ipow_isTwoSided (I : Ideal R) [I.IsTwoSided] : ∀ n, (ipow I n).IsTwoSided
  | 0 => Ideal.instIsTwoSidedTop
  | n + 1 => by
    have := ipow_isTwoSided I n
    exact Ideal.IsTwoSided.instHMul

theorem mem_of_mem_ipow_one {I : Ideal R} {y : R} (hy : y ∈ ipow I 1) : y ∈ I :=
  Submodule.mul_induction_on hy (fun m _ _ hn => I.mul_mem_left m hn)
    (fun _ _ hx hy => I.add_mem hx hy)

theorem mul_mem_ipow_succ (I : Ideal R) [I.IsTwoSided] :
    ∀ k {y x : R}, y ∈ I → x ∈ ipow I k → y * x ∈ ipow I (k + 1)
  | 0, y, x, hy, _ => by
    change y * x ∈ ⊤ * I
    simpa using Ideal.mul_mem_mul (Submodule.mem_top : (1 : R) ∈ ⊤) (Ideal.mul_mem_right x I hy)
  | k + 1, y, x, hy, hx => by
    refine Submodule.mul_induction_on hx (fun m hm n hn => ?_) (fun _ _ h₁ h₂ => ?_)
    · rw [← mul_assoc]
      exact Ideal.mul_mem_mul (mul_mem_ipow_succ I k hy hm) hn
    · rw [mul_add]; exact Submodule.add_mem _ h₁ h₂

/-- The coordinate of an element of `I ^ (n + 1) = I ^ n I`, along a left basis of `I`, lies in
`I ^ n`. -/
theorem coord_mem_ipow (I : Ideal R) [I.IsTwoSided] {ι : Type*} (b : Module.Basis ι R I) (j : ι)
    (n : ℕ) {y : R} (hy : y ∈ ipow I (n + 1)) : ∃ h : y ∈ I, b.coord j ⟨y, h⟩ ∈ ipow I n := by
  have := ipow_isTwoSided I n
  refine Submodule.mul_induction_on (C := fun y => ∃ h : y ∈ I, b.coord j ⟨y, h⟩ ∈ ipow I n) hy
    (fun m hm n hn => ⟨I.mul_mem_left m hn, ?_⟩) (fun x y ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨I.add_mem hx hy, ?_⟩)
  · have : (⟨m * n, I.mul_mem_left m hn⟩ : I) = m • ⟨n, hn⟩ := rfl
    rw [this, map_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hm
  · have : (⟨x + y, I.add_mem hx hy⟩ : I) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, map_add]
    exact Submodule.add_mem _ hx' hy'

/-- **Free ideals give `Filt` data.**  If a proper two-sided ideal `I` has a left basis `b`, then
`a = b j` has `a ^ k ∉ I ^ (k + 1)` for every `k`. -/
theorem filt_of_basis (I : Ideal R) [I.IsTwoSided] (hI : I ≠ ⊤) {ι : Type*}
    (b : Module.Basis ι R I) (j : ι) :
    Filt ((b j : I) : R) (fun n => (ipow I n : Set R)) where
  zero_mem n := (ipow I n).zero_mem
  add_mem n _ _ hx hy := (ipow I n).add_mem hx hy
  mul_mem_left n r _ hx := (ipow I n).mul_mem_left r hx
  mul_mem_right n _ r hx := by
    have := ipow_isTwoSided I n
    exact Ideal.mul_mem_right r _ hx
  one_mem := Submodule.mem_top
  mul_succ _ _ _ hx hy := Ideal.mul_mem_mul hx (mem_of_mem_ipow_one hy)
  succ_mul k _ _ hy hx := mul_mem_ipow_succ I k (mem_of_mem_ipow_one hy) hx
  mem_one := by
    change _ ∈ ⊤ * I
    simp
  pow_not_mem := by
    intro k
    induction k with
    | zero =>
      intro h1
      rw [pow_zero] at h1
      exact hI ((Ideal.eq_top_iff_one I).2 (mem_of_mem_ipow_one h1))
    | succ k ih =>
      intro hk
      obtain ⟨h, hc⟩ := coord_mem_ipow I b j (k + 1) hk
      have : (⟨((b j : I) : R) ^ (k + 1), h⟩ : I) = ((b j : I) : R) ^ k • b j := by
        ext; simp [pow_succ]
      rw [this, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at hc
      exact ih hc

/-- A nonzero proper two-sided ideal that is free as a left module gives `Filt` data. -/
theorem exists_filt (J : TwoSidedIdeal R) (hfree : Module.Free R J.asIdeal) (hbot : J ≠ ⊥)
    (htop : J ≠ ⊤) : ∃ (a : R) (F : ℕ → Set R), Filt a F := by
  obtain ⟨x, hxJ, hx0⟩ : ∃ x ∈ J, x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hbot (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot R).2 (hc x hx))
  have hI : J.asIdeal ≠ ⊤ := fun h =>
    htop (J.eq_top (TwoSidedIdeal.mem_asIdeal.1 (h ▸ Submodule.mem_top)))
  let b := Module.Free.chooseBasis R J.asIdeal
  have : Nontrivial J.asIdeal :=
    nontrivial_of_ne ⟨x, TwoSidedIdeal.mem_asIdeal.2 hxJ⟩ 0 (fun h => hx0 (congrArg Subtype.val h))
  obtain ⟨j⟩ := b.index_nonempty
  exact ⟨_, _, filt_of_basis J.asIdeal hI b j⟩

/-- The same, for an ideal of `R` that is free as a *right* module, i.e. its opposite is free as
a left `Rᵐᵒᵖ`-module. -/
theorem exists_filt_op (J : TwoSidedIdeal R) (hfree : Module.Free Rᵐᵒᵖ J.op.asIdeal)
    (hbot : J ≠ ⊥) (htop : J ≠ ⊤) : ∃ (a : R) (F : ℕ → Set R), Filt a F := by
  have hbot' : J.op ≠ ⊥ := fun h => hbot (eq_bot_iff.2 fun x hx => by
    have : MulOpposite.op x ∈ J.op := TwoSidedIdeal.mem_op_iff.2 hx
    rw [h, TwoSidedIdeal.mem_bot] at this
    exact (TwoSidedIdeal.mem_bot R).2 (MulOpposite.op_eq_zero_iff x |>.1 this))
  have htop' : J.op ≠ ⊤ := fun h => htop (J.eq_top (by
    have : (1 : Rᵐᵒᵖ) ∈ J.op := by rw [h]; simp
    exact TwoSidedIdeal.mem_op_iff.1 this))
  obtain ⟨a, F, hF⟩ := exists_filt J.op hfree hbot' htop'
  exact ⟨_, _, hF.unop⟩

/-! ### Simplicity -/

/-- **Free two-sided ideals in a max ring.**  A nontrivial ring, max on the left or on the right,
in which every two-sided ideal is free as a left module, is simple. -/
theorem isSimpleRing_of_free_left [Nontrivial R]
    (hfree : ∀ J : TwoSidedIdeal R, Module.Free R J.asIdeal)
    (hmax : (∀ (M : Type u) [AddCommGroup M] [Module R M],
        Nontrivial M → ∃ N : Submodule R M, IsCoatom N) ∨
      (∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M],
        Nontrivial M → ∃ N : Submodule Rᵐᵒᵖ M, IsCoatom N)) :
    IsSimpleRing R :=
  IsSimpleRing.of_eq_bot_or_eq_top fun J => by
    by_contra hJ
    push Not at hJ
    obtain ⟨a, F, hF⟩ := exists_filt J (hfree J) hJ.1 hJ.2
    rcases hmax with hmax | hmax
    · exact false_of_left hF hmax
    · exact false_of_right hF hmax

/-- **Free two-sided ideals in a max ring**, right-free form: a nontrivial ring, max on the left
or on the right, in which every two-sided ideal is free as a right module, is simple. -/
theorem isSimpleRing_of_free_right [Nontrivial R]
    (hfree : ∀ J : TwoSidedIdeal Rᵐᵒᵖ, Module.Free Rᵐᵒᵖ J.asIdeal)
    (hmax : (∀ (M : Type u) [AddCommGroup M] [Module R M],
        Nontrivial M → ∃ N : Submodule R M, IsCoatom N) ∨
      (∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M],
        Nontrivial M → ∃ N : Submodule Rᵐᵒᵖ M, IsCoatom N)) :
    IsSimpleRing R :=
  IsSimpleRing.of_eq_bot_or_eq_top fun J => by
    by_contra hJ
    push Not at hJ
    obtain ⟨a, F, hF⟩ := exists_filt_op J (hfree J.op) hJ.1 hJ.2
    rcases hmax with hmax | hmax
    · exact false_of_left hF hmax
    · exact false_of_right hF hmax

end MaxRingPRU

end DartLean
