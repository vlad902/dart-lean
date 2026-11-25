module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import DartLean.Slop.ChainConditions.GoldieBezoutSymmetry

@[expose] public section

/-! # Idempotents in right Bézout rings modulo a nilpotent ideal

General tools for producing, in a right Bézout ring `R` with a nilpotent ideal `P`, an element `w`
with `l(w) = P` (used for `T_101326`: `R ⧸ primeRadical R` is left Goldie).

* `HasCornerInverses e` (`e c e = c ≠ 0 ⟹ d c = e`) and `IsLCC e` (nonzero elements of `eRe` are
  left cancellable on `eR`).
* `exists_completeOrthogonalIdempotents_hasCornerInverses`: a semisimple ring has a complete
  orthogonal family of idempotents with corner inverses (diagonal matrix units, Wedderburn–Artin).
* `exists_right_gcd_fintype`: finite right gcds in a right Bézout ring.
* `exists_conj_eq` (**Bézout conjugation trick**): if `κ : A → Q`, `Q` is Dedekind finite, `A` has
  finite right gcds and `ε` is a complete orthogonal family in `Q` with `ε k * κ s ∈ κ A` for a
  unit `κ s`, then a unit `u = κ g` conjugates every `ε k` into `κ A`.
* `isLCC_of_conj`: such conjugates pull back to LCC idempotents of `A`.
-/

namespace DartLean

namespace BezoutIdempotents

universe u v

variable {R : Type u} [Ring R]

/-- `e` has **corner inverses**: every nonzero `c ∈ eRe` has a left inverse in `eRe` (relative to
the identity `e`). For an idempotent of a semisimple ring this says `eRe` is a division ring. -/
def HasCornerInverses (e : R) : Prop :=
  ∀ c : R, e * c * e = c → c ≠ 0 → ∃ d : R, d * c = e

/-- `e` is **LCC**: every nonzero `c ∈ eRe` is left cancellable on `eR`. -/
def IsLCC (e : R) : Prop :=
  ∀ c y : R, e * c * e = c → c ≠ 0 → e * y = y → c * y = 0 → y = 0

theorem HasCornerInverses.map {S : Type v} [Ring S] (φ : R ≃+* S) {e : R}
    (h : HasCornerInverses e) : HasCornerInverses (φ e) := by
  intro c hc hc0
  obtain ⟨d, hd⟩ := h (φ.symm c) (by
    apply φ.injective; simp only [map_mul, RingEquiv.apply_symm_apply]; exact hc)
    (by simpa using hc0)
  exact ⟨φ d, by simpa using congrArg φ hd⟩

section Matrix

variable {n : ℕ} (D : Fin n → Type v) [∀ i, DivisionRing (D i)] (d : Fin n → ℕ)

/-- The diagonal matrix units of `∏ i, M_{d i}(D i)`. -/
noncomputable def diagUnit (k : Σ i, Fin (d i)) : Π i, Matrix (Fin (d i)) (Fin (d i)) (D i) :=
  Pi.single k.1 (Matrix.single k.2 k.2 1)

theorem diagUnit_mul_diagUnit (k l : Σ i, Fin (d i)) :
    diagUnit D d k * diagUnit D d l = if k = l then diagUnit D d k else 0 := by
  obtain ⟨i, j⟩ := k
  obtain ⟨i', j'⟩ := l
  by_cases hi : i = i'
  · subst hi
    simp only [diagUnit, ← Pi.single_mul]
    by_cases hj : j = j'
    · subst hj; simp
    · have : (⟨i, j⟩ : Σ i, Fin (d i)) ≠ ⟨i, j'⟩ := fun h => hj (eq_of_heq (Sigma.mk.inj h).2)
      simp [this, hj]
  · have : (⟨i, j⟩ : Σ i, Fin (d i)) ≠ ⟨i', j'⟩ := fun h => hi (Sigma.mk.inj h).1
    rw [ite_eq_right_iff.mpr (fun h => absurd h this)]
    funext m
    simp only [diagUnit, Pi.mul_apply, Pi.zero_apply]
    by_cases hm : m = i
    · subst hm; rw [Pi.single_eq_of_ne hi, mul_zero]
    · rw [Pi.single_eq_of_ne hm, zero_mul]

theorem completeOrthogonalIdempotents_diagUnit :
    CompleteOrthogonalIdempotents (diagUnit D d) := by
  refine ⟨⟨fun k => ?_, fun k l hkl => ?_⟩, ?_⟩
  · simpa [IsIdempotentElem] using diagUnit_mul_diagUnit D d k k
  · simpa [hkl] using diagUnit_mul_diagUnit D d k l
  · rw [Fintype.sum_sigma]
    have : ∀ i, ∑ j : Fin (d i), diagUnit D d ⟨i, j⟩ = Pi.single i 1 := fun i => by
      funext m
      simp only [diagUnit, Finset.sum_apply]
      by_cases hm : m = i
      · subst hm; simpa using Matrix.sum_single_one
      · simp [Pi.single_eq_of_ne hm]
    simp only [this]
    exact Finset.univ_sum_single 1

theorem hasCornerInverses_diagUnit (k : Σ i, Fin (d i)) : HasCornerInverses (diagUnit D d k) := by
  obtain ⟨i, j⟩ := k
  have key : ∀ c : Π i, Matrix (Fin (d i)) (Fin (d i)) (D i),
      diagUnit D d ⟨i, j⟩ * c * diagUnit D d ⟨i, j⟩ = Pi.single i (Matrix.single j j (c i j j)) := by
    intro c
    funext m
    simp only [diagUnit, Pi.mul_apply]
    by_cases hm : m = i
    · subst hm; simp
    · simp [Pi.single_eq_of_ne hm]
  intro c hc hc0
  have hx : c i j j ≠ 0 := by
    intro h0
    apply hc0
    rw [← hc, key, h0]
    simp
  have hc' : c = Pi.single i (Matrix.single j j (c i j j)) := (key c).symm.trans hc |>.symm
  refine ⟨Pi.single i (Matrix.single j j (c i j j)⁻¹), ?_⟩
  calc Pi.single i (Matrix.single j j (c i j j)⁻¹) * c
      = Pi.single i (Matrix.single j j (c i j j)⁻¹) *
          Pi.single i (Matrix.single j j (c i j j)) := congrArg _ hc'
    _ = diagUnit D d ⟨i, j⟩ := by
      rw [← Pi.single_mul, Matrix.single_mul_single_same, inv_mul_cancel₀ hx]; rfl

end Matrix

/-- A **semisimple** ring has a complete orthogonal family of idempotents with corner inverses
(the diagonal matrix units of a Wedderburn–Artin decomposition). -/
theorem exists_completeOrthogonalIdempotents_hasCornerInverses [IsSemisimpleRing R] :
    ∃ (ι : Type u) (_ : Fintype ι) (ε : ι → R),
      CompleteOrthogonalIdempotents ε ∧ ∀ k, HasCornerInverses (ε k) := by
  obtain ⟨n, D, d, _, -, ⟨φ⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R
  refine ⟨ULift.{u} (Σ i, Fin (d i)), inferInstance, fun k => φ.symm (diagUnit D d k.down),
    ?_, fun k => (hasCornerInverses_diagUnit D d k.down).map φ.symm⟩
  have h := (completeOrthogonalIdempotents_diagUnit D d).map (φ.symm : _ →+* R)
  exact (CompleteOrthogonalIdempotents.equiv Equiv.ulift).mpr h


/-! ### Finite right gcds and the conjugation trick -/

/-- **Finite right gcds** in a right Bézout ring: `Σ x k R = g R` with `g = Σ x k a k`. -/
theorem exists_right_gcd_fintype (hb : IsBezout Rᵐᵒᵖ) {ι : Type*} [Fintype ι] (x : ι → R) :
    ∃ g : R, (∀ k, ∃ p, x k = g * p) ∧ ∃ a : ι → R, g = ∑ k, x k * a k := by
  classical
  obtain ⟨g, hg⟩ := IsBezout.isPrincipal_of_FG
    (Ideal.span (Set.range fun k => MulOpposite.op (x k))) (Submodule.fg_span (Set.finite_range _))
  have hmem : ∀ k, MulOpposite.op (x k) ∈ Ideal.span ({g} : Set Rᵐᵒᵖ) := fun k => by
    rw [show Ideal.span ({g} : Set Rᵐᵒᵖ) = Rᵐᵒᵖ ∙ g from rfl, ← hg]
    exact Ideal.subset_span ⟨k, rfl⟩
  have hg' : g ∈ Ideal.span (Set.range fun k => MulOpposite.op (x k)) := by
    rw [hg]; exact Submodule.mem_span_singleton_self g
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Rᵐᵒᵖ).mp hg'
  refine ⟨g.unop, fun k => ?_, fun k => (c k).unop, ?_⟩
  · obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp (hmem k)
    exact ⟨p.unop, by simpa using congrArg MulOpposite.unop hp.symm⟩
  · rw [← hc]
    simp

section Conj

variable {A : Type*} {Q : Type*} [Ring A] [Ring Q] {ι : Type*} [Fintype ι]

theorem mul_sum_of_orthogonal {ε : ι → Q} (hε : OrthogonalIdempotents ε) (k : ι) (y : ι → Q) :
    ε k * ∑ j, ε j * y j = ε k * y k := by
  rw [Finset.mul_sum, Finset.sum_eq_single k]
  · rw [← mul_assoc, (hε.idem k).eq]
  · intro j _ hjk
    rw [← mul_assoc, hε.ortho (Ne.symm hjk), zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **Bézout conjugation trick.** If `ε` is a complete orthogonal family in a Dedekind finite ring
`Q`, `κ : A → Q`, `ε k * κ s = κ (x k)` with `κ s` a unit, and `A` has finite right gcds, then the
gcd `g` of the `x k` has `κ g` a unit and `(κ g)⁻¹ ε k (κ g) ∈ κ A` for every `k`. -/
theorem exists_conj_eq [IsDedekindFiniteMonoid Q] (κ : A →+* Q)
    (hgcd : ∀ x : ι → A, ∃ g : A, (∀ k, ∃ p, x k = g * p) ∧ ∃ a : ι → A, g = ∑ k, x k * a k)
    {ε : ι → Q} (hε : CompleteOrthogonalIdempotents ε) {s : A} (hs : IsUnit (κ s))
    (hx : ∀ k, ∃ x : A, ε k * κ s = κ x) :
    ∃ u : Qˣ, ∀ k, ∃ f : A, κ f = ↑u⁻¹ * ε k * u := by
  choose x hx using hx
  obtain ⟨g, hp, a, ha⟩ := hgcd x
  choose p hp using hp
  have hsum : κ s = κ g * κ (∑ k, p k) := by
    calc κ s = (∑ k, ε k) * κ s := by rw [hε.complete, one_mul]
      _ = ∑ k, κ (x k) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => hx k
      _ = κ g * κ (∑ k, p k) := by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [hp k, map_mul]
  have h1 : κ g * (κ (∑ k, p k) * ↑hs.unit⁻¹) = 1 := by
    rw [← mul_assoc, ← hsum, IsUnit.mul_val_inv]
  let u : Qˣ := ⟨κ g, κ (∑ k, p k) * ↑hs.unit⁻¹, h1, mul_eq_one_symm h1⟩
  refine ⟨u, fun k => ⟨p k * a k, ?_⟩⟩
  have hεg : ε k * κ g = κ g * κ (p k * a k) := by
    calc ε k * κ g = ε k * ∑ j, ε j * (κ s * κ (a j)) := by
          rw [ha, map_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by rw [map_mul, ← hx j, mul_assoc]
      _ = ε k * (κ s * κ (a k)) := mul_sum_of_orthogonal hε.toOrthogonalIdempotents k _
      _ = κ g * κ (p k * a k) := by rw [← mul_assoc, hx k, hp k, map_mul, map_mul, mul_assoc]
  change κ (p k * a k) = ↑u⁻¹ * ε k * ↑u
  rw [mul_assoc, show (↑u : Q) = κ g from rfl, hεg, ← mul_assoc,
    show ((u⁻¹ : Qˣ) : Q) * κ g = 1 from u.inv_mul, one_mul]

/-- A conjugate `u⁻¹ ε u` of an idempotent with corner inverses, pulled back along an injective
`κ`, is LCC. -/
theorem isLCC_of_conj (κ : A →+* Q) (hκ : Function.Injective κ) {ε : Q}
    (hε : HasCornerInverses ε) (u : Qˣ) {f : A} (hf : κ f = ↑u⁻¹ * ε * u) : IsLCC f := by
  intro c y hc hc0 hy hcy
  set v : Q := ↑u
  set vi : Q := ↑u⁻¹
  have he : ε = v * κ f * vi := by rw [hf]; simp [v, vi, mul_assoc]
  have hκc : κ c ≠ 0 := fun h => hc0 (hκ (by rw [h, map_zero]))
  have hfcf : κ f * (κ c * (κ f * vi)) = κ c * vi := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hc]
  obtain ⟨d, hd⟩ := hε (v * κ c * vi) (by
    rw [he]
    simp only [mul_assoc, vi, v, Units.inv_mul_cancel_left]
    rw [hfcf])
    (by
      intro h
      apply hκc
      have : κ c = vi * (v * κ c * vi) * v := by simp [v, vi, mul_assoc]
      rw [this, h, mul_zero, zero_mul])
  apply hκ
  rw [map_zero, ← hy, map_mul, hf, ← hd]
  simp only [mul_assoc, vi, v, Units.inv_mul_cancel_left]
  rw [← map_mul, hcy, map_zero, mul_zero, mul_zero, mul_zero]

end Conj

/-! ### Modulo a nilpotent ideal -/

section Nil

variable (P : TwoSidedIdeal R)

theorem mem_pow_succ_of_mul_right {i : ℕ} {x y : R} (hx : x ∈ P.asIdeal ^ i) (hy : y ∈ P) :
    x * y ∈ P.asIdeal ^ (i + 1) := by
  rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
  exact Ideal.mul_mem_mul hx (TwoSidedIdeal.mem_asIdeal.mpr hy)

theorem mem_pow_succ_of_mul_left {i : ℕ} {x y : R} (hy : y ∈ P) (hx : x ∈ P.asIdeal ^ i) :
    y * x ∈ P.asIdeal ^ (i + 1) := by
  rw [Ideal.IsTwoSided.pow_succ]
  exact Ideal.mul_mem_mul (TwoSidedIdeal.mem_asIdeal.mpr hy) hx

/-- **KL'** (left cancellation through an LCC idempotent).  Let `P` be an ideal with `R/P`
semiprime, such that elements left cancellable modulo `P` are left cancellable, and let `e` be an
idempotent which is LCC modulo `P`.  If `x = x e`, `x z = 0` and `e z ≠ 0`, then `x ∈ P`. -/
theorem mem_of_mul_eq_zero (hsemi : ∀ a : R, (∀ r, a * r * a ∈ P) → a ∈ P)
    (hcanc : ∀ c : R, (∀ y, c * y ∈ P → y ∈ P) → ∀ z, c * z = 0 → z = 0)
    {e : R} (he : IsIdempotentElem e)
    (hL : ∀ c y : R, e * c * e = c → c ∉ P → e * y = y → c * y ∈ P → y ∈ P)
    {x z : R} (hxe : x * e = x) (hxz : x * z = 0) (hez : e * z ≠ 0) : x ∈ P := by
  by_contra hx
  obtain ⟨r, hr⟩ : ∃ r, e * r * x ∉ P := by
    by_contra h
    push Not at h
    exact hx (hsemi x fun r => by
      have : x * r * x = x * (e * r * x) := by
        calc x * r * x = (x * e) * r * x := by rw [hxe]
          _ = x * (e * r * x) := by simp only [mul_assoc]
      rw [this]; exact P.mul_mem_left _ _ (h r))
  set c := e * r * x with hcdef
  have hce : c * e = c := by rw [hcdef, mul_assoc, hxe]
  have hec : e * c = c := by rw [hcdef, ← mul_assoc, ← mul_assoc, he.eq]
  have hfc : (1 - e) * c = 0 := by rw [sub_mul, one_mul, hec, sub_self]
  have hcz : c * z = 0 := by rw [hcdef, mul_assoc, hxz, mul_zero]
  have hd : ∀ y, (c + (1 - e)) * y ∈ P → y ∈ P := by
    intro y hy
    have h1 : c * y ∈ P := by
      have := P.mul_mem_left e _ hy
      rwa [← mul_assoc, mul_add, hec, mul_sub, mul_one, he.eq, sub_self, add_zero] at this
    have h2 : (1 - e) * y ∈ P := by
      have := P.mul_mem_left (1 - e) _ hy
      rwa [← mul_assoc, mul_add, hfc, zero_add, he.one_sub.eq] at this
    have h3 : e * y ∈ P :=
      hL c (e * y) (by rw [hec, hce]) hr (by rw [← mul_assoc, he.eq])
        (by rw [← mul_assoc, hce]; exact h1)
    have : y = e * y + (1 - e) * y := by rw [sub_mul, one_mul]; abel
    rw [this]; exact P.add_mem h3 h2
  apply hez
  apply hcanc _ hd
  rw [add_mul, ← mul_assoc, hce, hcz, sub_mul, one_mul, ← mul_assoc, he.eq, sub_self, add_zero]

/-- **Centrality trick.**  In a right Bézout ring with a nilpotent ideal `I` and Dedekind
finite `R/I`, an idempotent central modulo `I` satisfies `(1 - f) r f = 0`. -/
theorem one_sub_mul_mul_eq_zero (hb : IsBezout Rᵐᵒᵖ) (I : TwoSidedIdeal R) {h : ℕ}
    (hh : I.asIdeal ^ h = ⊥) [IsDedekindFiniteMonoid (R ⧸ I.asIdeal)] {f : R}
    (hf : IsIdempotentElem f) (hc : ∀ r, f * r - r * f ∈ I) (r : R) : (1 - f) * r * f = 0 := by
  set π : R →+* R ⧸ I.asIdeal := Ideal.Quotient.mk I.asIdeal
  have hπ0 : ∀ x, π x = 0 ↔ x ∈ I := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  have hF : ∀ y, π f * y = y * π f := fun y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]; exact (hπ0 _).mpr (hc y)
  have hFF : π f * π f = π f := by rw [← map_mul, hf.eq]
  have hff : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hf.eq, sub_self]
  have hff' : (1 - f) * f = 0 := by rw [sub_mul, one_mul, hf.eq, sub_self]
  have hcI : ∀ t, f * t * (1 - f) ∈ I := fun t => by
    have : f * t * (1 - f) = (f * t - t * f) * (1 - f) := by
      rw [sub_mul (f * t), mul_assoc t f, hff, mul_zero, sub_zero]
    rw [this]; exact I.mul_mem_right _ _ (hc t)
  -- the key step
  have key : ∀ i, ∀ x ∈ I.asIdeal ^ (i + 1), (1 - f) * x = x → x * f = x →
      x ∈ I.asIdeal ^ (i + 2) := by
    intro i x hx hfx hxf
    obtain ⟨g, p, q, s, t, hfg, hxg, hg⟩ := GoldieBezout.exists_right_gcd hb f x
    have hfx0 : f * x = 0 := by rw [← hfx, ← mul_assoc, hff, zero_mul]
    have hfsp : f * s * p = f := by
      calc f * s * p = f * g * p := by rw [hg, mul_add, ← mul_assoc f x, hfx0, zero_mul, add_zero,
            ← mul_assoc, hf.eq]
        _ = f := by rw [mul_assoc, ← hfg, hf.eq]
    have hfg' : (1 - f) * g = x * t := by
      rw [hg, mul_add, ← mul_assoc, hff', zero_mul, zero_add, ← mul_assoc, hfx]
    have hxtp : x * t * p = 0 := by rw [← hfg', mul_assoc, ← hfg, hff']
    -- corner inverse modulo `I`
    have hab : π (f * p * f * (f * s * f)) = π f := by
      set a := π (f * p * f)
      set b := π (f * s * f)
      have ha : a = π f * π p * π f := by simp [a]
      have hb' : b = π f * π s * π f := by simp [b]
      have hba : b * a = π f := by
        rw [ha, hb']
        calc π f * π s * π f * (π f * π p * π f)
            = π f * π s * (π f * π f) * π p * π f := by simp only [mul_assoc]
          _ = π f * π s * π p * π f := by
            rw [hFF, mul_assoc (π f * π s) (π f) (π p), hF (π p)]; simp only [mul_assoc, hFF]
          _ = π (f * s * p) * π f := by simp only [map_mul]
          _ = π f := by rw [hfsp, hFF]
      have hbF : b * π f = b := by rw [hb', mul_assoc, hFF]
      have hFa : π f * a = a := by rw [ha, ← mul_assoc, ← mul_assoc, hFF]
      have haF : a * π f = a := by rw [ha, mul_assoc, hFF]
      have hF1 : π f * (1 - π f) = 0 := by rw [mul_sub, mul_one, hFF, sub_self]
      have hF1' : (1 - π f) * π f = 0 := by rw [sub_mul, one_mul, hFF, sub_self]
      have hF2 : (1 - π f) * (1 - π f) = 1 - π f := by rw [sub_mul, one_mul, hF1, sub_zero]
      have h1 : (b + (1 - π f)) * (a + (1 - π f)) = 1 := by
        have hb1 : b * (1 - π f) = 0 := by rw [mul_sub, mul_one, hbF, sub_self]
        have ha1 : (1 - π f) * a = 0 := by rw [sub_mul, one_mul, hFa, sub_self]
        rw [add_mul, mul_add, mul_add, hba, hb1, ha1, hF2]; abel
      have h2 := mul_eq_one_symm h1
      have h3 : π f * ((a + (1 - π f)) * (b + (1 - π f))) = a * b := by
        have ha1 : a * (1 - π f) = 0 := by rw [mul_sub, mul_one, haF, sub_self]
        rw [← mul_assoc, mul_add (π f) a, hFa, hF1, add_zero, mul_add, ha1, add_zero]
      rw [h2, mul_one] at h3
      rw [map_mul]; exact h3.symm
    set n := f - f * p * f * (f * s * f) with hn
    have hnI : n ∈ I := by
      rw [← hπ0, hn, map_sub, hab, sub_self]
    -- `x t (1 - f) ∈ I^(i+2)`
    have hx1 : x * t * (1 - f) ∈ I.asIdeal ^ (i + 2) := by
      have : x * t * (1 - f) = x * (f * t * (1 - f)) := by
        rw [← mul_assoc, ← mul_assoc, hxf]
      rw [this]; exact mem_pow_succ_of_mul_right I hx (hcI t)
    have hx2 : x * t * f ∈ I.asIdeal ^ (i + 2) := by
      have e1 : x * t * f * p * f = -(x * t * (1 - f) * p * f) := by
        refine eq_neg_of_add_eq_zero_left ?_
        rw [← add_mul, ← add_mul, ← mul_add, add_sub_cancel, mul_one, hxtp, zero_mul]
      have e2 : x * t * f * p * f ∈ I.asIdeal ^ (i + 2) := by
        rw [e1]; exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hx1))
      have hxtf : x * t * f * f = x * t * f := by rw [mul_assoc (x * t) f f, hf.eq]
      have e3' : x * t * f * n = x * t * f - x * t * f * p * f * (f * s * f) := by
        rw [hn, mul_sub, hxtf]
        congr 1
        simp only [← mul_assoc]
        rw [hxtf]
      have e3 : x * t * f = x * t * f * p * f * (f * s * f) + x * t * f * n := by
        rw [e3']; abel
      rw [e3]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ e2) ?_
      have : x * t * f ∈ I.asIdeal ^ (i + 1) :=
        Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hx)
      exact mem_pow_succ_of_mul_right I this hnI
    have hxt : x * t ∈ I.asIdeal ^ (i + 2) := by
      have : x * t = x * t * f + x * t * (1 - f) := by rw [mul_sub, mul_one]; abel
      rw [this]; exact Ideal.add_mem _ hx2 hx1
    have : x = x * t * q := by rw [← hfg', mul_assoc, ← hxg, hfx]
    rw [this]; exact Ideal.mul_mem_right _ _ hxt
  have hall : ∀ i, (1 - f) * r * f ∈ I.asIdeal ^ (i + 1) := by
    intro i
    induction i with
    | zero =>
      rw [zero_add, Submodule.pow_one, TwoSidedIdeal.mem_asIdeal]
      have : (1 - f) * r * f = (r * f - f * r) * f := by
        simp only [sub_mul, one_mul, mul_assoc, hf.eq]
      rw [this]; exact I.mul_mem_right _ _ (by rw [← neg_sub]; exact I.neg_mem (hc r))
    | succ i ih =>
      refine key i _ ih ?_ ?_
      · rw [← mul_assoc, ← mul_assoc, hf.one_sub.eq]
      · rw [mul_assoc _ f f, hf.eq]
  have := hall h
  have hle : I.asIdeal ^ (h + 1) ≤ I.asIdeal ^ h := Ideal.pow_le_pow_right (Nat.le_succ h)
  have := hle this
  rwa [hh, Submodule.mem_bot] at this

/-- An idempotent central modulo a nilpotent ideal of a right Bézout ring with Dedekind finite
quotient is central. -/
theorem mul_comm_of_central_mod (hb : IsBezout Rᵐᵒᵖ) (I : TwoSidedIdeal R) {h : ℕ}
    (hh : I.asIdeal ^ h = ⊥) [IsDedekindFiniteMonoid (R ⧸ I.asIdeal)] {f : R}
    (hf : IsIdempotentElem f) (hc : ∀ r, f * r - r * f ∈ I) (r : R) : f * r = r * f := by
  have h1 := one_sub_mul_mul_eq_zero hb I hh hf hc r
  have h2 := one_sub_mul_mul_eq_zero hb I hh hf.one_sub (fun r => by
    rw [sub_mul, mul_sub, one_mul, mul_one, sub_sub_sub_cancel_left, ← neg_sub]
    exact I.neg_mem (hc r)) r
  rw [sub_sub_cancel] at h2
  have e1 : f * r = f * r * f := by
    have : f * r * (1 - f) = 0 := h2
    rw [mul_sub, mul_one, sub_eq_zero] at this; exact this
  have e2 : r * f = f * r * f := by
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h1; exact h1
  rw [e1, e2]


/-- **An element with left annihilator `P`.**  Let `R` be right Bézout, `P` an ideal with
`Pʰ = 0`, `R/P` semiprime and Dedekind finite, such that elements left cancellable modulo `P` are
left cancellable.  If `R` has a complete orthogonal family of idempotents, each LCC modulo `P`,
then `P = l(w)` for a single `w`.

Proof: `G = {j | e_j r(P) ≠ 0}` is closed under `e_l R e_j ⊄ P` (`mem_of_mul_eq_zero`), a symmetric
relation (semiprime), so `E = Σ_G e_j` is central modulo `P`, hence central
(`mul_comm_of_central_mod`); the last nonzero `(1 - E) Pᵗ` lies in `r(P)`, so every nonzero `e_k`
has `k ∈ G`.  Take `0 ≠ z_k ∈ e_k r(P)` and `w` a right gcd of the `z_k`. -/
theorem exists_leftAnnihilator_eq (hb : IsBezout Rᵐᵒᵖ) (P : TwoSidedIdeal R) {h : ℕ}
    (hh : P.asIdeal ^ h = ⊥) [IsDedekindFiniteMonoid (R ⧸ P.asIdeal)]
    (hsemi : ∀ a : R, (∀ r, a * r * a ∈ P) → a ∈ P)
    (hcanc : ∀ c : R, (∀ y, c * y ∈ P → y ∈ P) → ∀ z, c * z = 0 → z = 0)
    {ι : Type*} [Fintype ι] {e : ι → R} (he : CompleteOrthogonalIdempotents e)
    (hL : ∀ k, ∀ c y : R, e k * c * e k = c → c ∉ P → e k * y = y → c * y ∈ P → y ∈ P) :
    ∃ w : R, ∀ x, x * w = 0 ↔ x ∈ P := by
  classical
  have hidem : ∀ k, e k * e k = e k := fun k => (he.idem k).eq
  let G : ι → Prop := fun j => ∃ z, (∀ p ∈ P, p * z = 0) ∧ e j * z ≠ 0
  have hKL : ∀ k {x z : R}, x * e k = x → x * z = 0 → e k * z ≠ 0 → x ∈ P :=
    fun k _ _ => mem_of_mul_eq_zero P hsemi hcanc (he.idem k) (hL k)
  have hclos : ∀ j l x, G j → x * e j = x → e l * x = x → x ∉ P → G l := by
    rintro j l x ⟨z, hzU, hz⟩ hxe hex hxP
    refine ⟨x * z, fun p hp => ?_, ?_⟩
    · rw [← mul_assoc]; exact hzU _ (P.mul_mem_right _ _ hp)
    · rw [← mul_assoc, hex]
      intro h0
      exact hxP (hKL j hxe h0 hz)
  have hsym : ∀ j l r, e j * r * e l ∉ P → ∃ r', e l * r' * e j ∉ P := by
    intro j l r hr
    by_contra hcon
    push Not at hcon
    apply hr
    refine hsemi _ fun r' => ?_
    have : e j * r * e l * r' * (e j * r * e l) = e j * r * (e l * r' * e j) * (r * e l) := by
      simp only [mul_assoc]
    rw [this]; exact P.mul_mem_right _ _ (P.mul_mem_left _ _ (hcon r'))
  set E := ∑ j ∈ Finset.univ.filter G, e j with hEdef
  have hEidem : IsIdempotentElem E := he.toOrthogonalIdempotents.isIdempotentElem_sum
  have hcomp : 1 - E = ∑ j ∈ Finset.univ.filter (fun j => ¬ G j), e j := by
    rw [← he.complete, ← Finset.sum_filter_add_sum_filter_not Finset.univ G, hEdef, add_sub_cancel_left]
  have hexp : ∀ (s t : Finset ι) (r : R), (∑ j ∈ s, e j) * r * (∑ l ∈ t, e l) =
      ∑ j ∈ s, ∑ l ∈ t, e j * r * e l := by
    intro s t r
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  have hcent : ∀ r, E * r - r * E ∈ P := by
    intro r
    have h1 : E * r * (1 - E) ∈ P := by
      rw [hcomp, hEdef, hexp]
      refine sum_mem fun j hj => sum_mem fun l hl => ?_
      rw [Finset.mem_filter] at hj hl
      by_contra hjl
      obtain ⟨r', hr'⟩ := hsym j l r hjl
      exact hl.2 (hclos j l _ hj.2 (by rw [mul_assoc, hidem]) (by simp only [← mul_assoc, hidem]) hr')
    have h2 : (1 - E) * r * E ∈ P := by
      rw [hcomp, hEdef, hexp]
      refine sum_mem fun j hj => sum_mem fun l hl => ?_
      rw [Finset.mem_filter] at hj hl
      by_contra hx
      exact hj.2 (hclos l j _ hl.2 (by rw [mul_assoc, hidem]) (by simp only [← mul_assoc, hidem]) hx)
    have : E * r - r * E = E * r * (1 - E) - (1 - E) * r * E := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]; abel
    rw [this]; exact P.sub_mem h1 h2
  have hEc := mul_comm_of_central_mod hb P hh hEidem hcent
  -- every nonzero `e k` has `k ∈ G`
  have hG : ∀ k, e k ≠ 0 → G k := by
    intro k hk
    by_contra hGk
    set E' := 1 - E with hE'
    have hE'c : ∀ r, E' * r = r * E' := fun r => by rw [hE', sub_mul, mul_sub, one_mul, mul_one, hEc]
    have hE'idem : E' * E' = E' := hEidem.one_sub.eq
    have hEk : E * e k = 0 := by
      rw [hEdef, Finset.sum_mul]
      refine Finset.sum_eq_zero fun j hj => he.ortho ?_
      rintro rfl; exact hGk (Finset.mem_filter.mp hj).2
    have hE'k : E' * e k = e k := by rw [hE', sub_mul, one_mul, hEk, sub_zero]
    let Qp : ℕ → Prop := fun t => ∀ y ∈ P.asIdeal ^ t, E' * y = 0
    have hQh : Qp h := fun y hy => by
      rw [hh, Submodule.mem_bot] at hy; rw [hy, mul_zero]
    have hex : ∃ t, Qp t := ⟨h, hQh⟩
    have h0 : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0] at this
      have h1 := this 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
      rw [mul_one] at h1
      apply hk; rw [← hE'k, h1, zero_mul]
    obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 := Nat.exists_eq_succ_of_ne_zero h0
    have hnot : ¬ Qp t := Nat.find_min hex (by omega)
    have hQt1 : Qp (t + 1) := ht ▸ Nat.find_spec hex
    simp only [Qp, not_forall] at hnot
    obtain ⟨y, hy, hEy⟩ := hnot
    have hzU : ∀ p ∈ P, p * (E' * y) = 0 := fun p hp => by
      rw [← mul_assoc, ← hE'c, mul_assoc]
      rw [hQt1 _ (mem_pow_succ_of_mul_left P hp hy)]
    have hsum : (∑ j ∈ Finset.univ.filter (fun j => ¬ G j), e j) * (E' * y) ≠ 0 := by
      rw [← hcomp, ← mul_assoc, hE'idem]; exact hEy
    rw [Finset.sum_mul] at hsum
    obtain ⟨j, hj, hjz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact (Finset.mem_filter.mp hj).2 ⟨E' * y, hzU, hjz⟩
  have hz : ∀ k, ∃ z, (∀ p ∈ P, p * z = 0) ∧ (e k ≠ 0 → e k * z ≠ 0) := by
    intro k
    by_cases hk : e k = 0
    · exact ⟨0, fun p _ => mul_zero p, fun h' => absurd hk h'⟩
    · obtain ⟨z, hz1, hz2⟩ := hG k hk
      exact ⟨z, hz1, fun _ => hz2⟩
  choose z hzU hz0 using hz
  obtain ⟨w, hp, a, hw⟩ := exists_right_gcd_fintype hb (fun k => e k * z k)
  choose p hp using hp
  refine ⟨w, fun x => ⟨fun hxw => ?_, fun hx => ?_⟩⟩
  · have hk : ∀ k, x * e k ∈ P := by
      intro k
      by_cases hek : e k = 0
      · rw [hek, mul_zero]; exact P.zero_mem
      refine hKL k (z := e k * z k) (by rw [mul_assoc, hidem]) ?_ (by
        rw [← mul_assoc, hidem]; exact hz0 k hek)
      rw [mul_assoc, ← mul_assoc (e k), hidem, hp k, ← mul_assoc, hxw, zero_mul]
    have : x = ∑ k, x * e k := by rw [← Finset.mul_sum, he.complete, mul_one]
    rw [this]; exact sum_mem fun k _ => hk k
  · rw [hw, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← mul_assoc, ← mul_assoc, hzU k _ (P.mul_mem_right _ _ hx), zero_mul]

end Nil

end BezoutIdempotents

end DartLean
