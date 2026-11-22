module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Noetherian.Orzech
public import Mathlib.Tactic.NoncommRing
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.RingTheory.Ideal.Operations

/-! # Johnson's theorems for left principal ideal rings: the elementary structure lemmas

Elementary structure theory of (left Noetherian, resp. left principal ideal) rings, following
Jategaonkar, *Left Principal Ideal Rings*, Lecture Notes in Mathematics 123, Springer 1970,
Ch. I §2 (Fitting's lemma 1.2.5) and Ch. II §4 ("Johnson's theorems", 4.4–4.10).

Conventions: `Ideal R` is a **left** ideal, `Ideal.span {a} = R a`; two-sided ideals carry an
`[I.IsTwoSided]` instance; `IsNoetherianRing R` is left Noetherian and
`IsPrincipalIdealRing R` means every left ideal is `R a`.  Everything is stated relative to a
two-sided ideal `N` where convenient ("mod `N`" versions), which avoids quotient rings.

* **J1** (Fitting, LNM I.2.5) `fitting_rel`, `fitting`: for `b` in a left Noetherian ring there is
  `m` with `R bᵏ ∩ ℓ(bᵏ) = 0` for all `k ≥ m` (resp. modulo `N`).
* **J2** (LNM II.4.4) `Ideal.span_singleton_mul_span_singleton` / `Ideal.span_singleton_pow`
  (Mathlib) give `Ra Rb = Rab`, `(Ra)ⁿ = Raⁿ` for two-sided `Ra`; here only small companions
  (`mul_mem_span_singleton`, `isTwoSided_span_singleton_pow`, `isTwoSided_span_singleton_of`),
  plus `Ideal.isTwoSided_sup`, `Ideal.sup_pow_le_sup_pow_right` (`(S ⊔ T)ᵏ ≤ S ⊔ Tᵏ` for two-sided `S`) and `pow_mul_eq`.
* **J3** `exists_radical_rel`, `exists_largest_nilpotent`: in a left Noetherian ring, for a
  two-sided `I` there is a largest two-sided `S ⊇ I` with `Sᵏ ≤ I`, and `R ⧸ S` is semiprime;
  for `I = 0` this is the largest nilpotent ideal (LNM II.4.5 is its nilpotency).
* **J4** (LNM II.4.6, Johnson's third theorem) `johnson_third`: `R` a left PIR, `N` a nilpotent
  two-sided ideal with `R ⧸ N` prime, `R c` a two-sided ideal with `c` not nilpotent: then
  `N ≤ R c` and `ℓ(c) = 0`.  The prime-ring case is `mul_pow_eq_zero_of_prime`.
* **J5** (LNM II.4.10) `lift_decomposition`: lifting `R ⧸ N = A/N × B/N` to
  `Aˢ ⊓ Bˢ = 0`, `Aᵐ ⊔ Bⁿ = ⊤`; with the noncommutative binary Chinese remainder theorem
  `ringEquivProdOfCoprime` this gives `R ≃+* (R ⧸ Aˢ) × (R ⧸ Bˢ)` (`exists_ringEquiv_prod`).
-/

@[expose] public section

namespace DartLean.PIRJohnson

open Ideal

variable {R : Type*} [Ring R]

/-! ### Generalities on two-sided ideals (J2) -/

/-- `R a` is two-sided as soon as `a R ⊆ R a`. -/
theorem isTwoSided_span_singleton_of (a : R) (h : ∀ r, ∃ s, a * r = s * a) :
    (span {a}).IsTwoSided :=
  ⟨fun b hx ↦ by
    obtain ⟨t, rfl⟩ := mem_span_singleton'.mp hx
    obtain ⟨s, hs⟩ := h b
    exact mem_span_singleton'.mpr ⟨t * s, by rw [mul_assoc, ← hs, ← mul_assoc]⟩⟩

theorem mul_mem_span_singleton (a : R) [(span {a}).IsTwoSided] (r : R) : a * r ∈ span {a} :=
  Ideal.mul_mem_right r _ (mem_span_singleton_self a)

theorem isTwoSided_span_singleton_pow (a : R) [(span {a}).IsTwoSided] (n : ℕ) :
    (span {a ^ n}).IsTwoSided := by
  rw [← span_singleton_pow]
  infer_instance

theorem pow_mul_eq (X : Ideal R) [X.IsTwoSided] (b a : ℕ) : X ^ (b * a) = (X ^ b) ^ a := by
  induction a with
  | zero => rw [mul_zero, Submodule.pow_zero, Submodule.pow_zero]
  | succ a ih => rw [Nat.mul_succ, IsTwoSided.pow_add, ih, Submodule.pow_succ]

/-! ### Fitting's lemma (J1) -/

/-- The left ideal `{x | x * y ∈ N}`. -/
def lannRel (N : Ideal R) (y : R) : Ideal R :=
  Submodule.comap (LinearMap.toSpanSingleton R R y) N

theorem mem_lannRel {N : Ideal R} {y x : R} : x ∈ lannRel N y ↔ x * y ∈ N := by
  simp [lannRel]

/-- **Fitting's lemma, relative version** (LNM I.2.5): for `b` in a left Noetherian ring and a
two-sided ideal `N`, there is `m` such that for every `k ≥ m`, `(R bᵏ + N) ∩ ℓ_N(bᵏ) ⊆ N`. -/
theorem fitting_rel [IsNoetherianRing R] (N : Ideal R) [N.IsTwoSided] (b : R) :
    ∃ m, ∀ k, m ≤ k → ∀ x ∈ span {b ^ k} ⊔ N, x * b ^ k ∈ N → x ∈ N := by
  have hmono : Monotone fun n : ℕ ↦ lannRel N (b ^ n) := by
    refine monotone_nat_of_le_succ fun n x hx ↦ ?_
    rw [mem_lannRel] at hx ⊢
    rw [pow_succ, ← mul_assoc]
    exact Ideal.mul_mem_right b N hx
  obtain ⟨m, hm⟩ :=
    (monotone_stabilizes_iff_noetherian (R := R) (M := R)).mpr inferInstance ⟨_, hmono⟩
  refine ⟨m, fun k hk x hx hxk ↦ ?_⟩
  obtain ⟨y, hy, n, hn, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hy
  have h1 : r * b ^ (k + k) ∈ N := by
    have e : r * b ^ k * b ^ k = (r * b ^ k + n) * b ^ k - n * b ^ k := by
      rw [add_mul, add_sub_cancel_right]
    rw [pow_add, ← mul_assoc, e]
    exact sub_mem hxk (Ideal.mul_mem_right _ N hn)
  have e1 : lannRel N (b ^ m) = lannRel N (b ^ k) := hm k hk
  have e2 : lannRel N (b ^ m) = lannRel N (b ^ (k + k)) := hm (k + k) (by omega)
  have h2 : r ∈ lannRel N (b ^ k) := by
    rw [← e1, e2, mem_lannRel]
    exact h1
  exact add_mem (mem_lannRel.mp h2) hn

/-- **Fitting's lemma** (LNM I.2.5): for `b` in a left Noetherian ring there is `m` with
`R bᵏ ∩ ℓ(bᵏ) = 0` for every `k ≥ m`. -/
theorem fitting [IsNoetherianRing R] (b : R) :
    ∃ m, ∀ k, m ≤ k → ∀ x ∈ span {b ^ k}, x * b ^ k = 0 → x = 0 := by
  obtain ⟨m, hm⟩ := fitting_rel (⊥ : Ideal R) b
  exact ⟨m, fun k hk x hx hxk ↦ (Submodule.mem_bot R).mp
    (hm k hk x (Submodule.mem_sup_left hx) ((Submodule.mem_bot R).mpr hxk))⟩

/-! ### The largest nilpotent ideal (J3) -/

/-- **Radical relative to `I`** (J3, relative form): in a left Noetherian ring, for a two-sided
ideal `I` there is a two-sided `S ⊇ I` with `Sᵏ ≤ I` which contains every two-sided `T` with
some `Tʲ ≤ I`; moreover `R ⧸ S` is semiprime. -/
theorem exists_radical_rel [IsNoetherianRing R] (I : Ideal R) [I.IsTwoSided] :
    ∃ S : Ideal R, S.IsTwoSided ∧ I ≤ S ∧ (∃ k, S ^ k ≤ I) ∧
      (∀ T : Ideal R, T.IsTwoSided → (∃ j, T ^ j ≤ I) → T ≤ S) ∧
      (∀ x, (∀ r, x * r * x ∈ S) → x ∈ S) := by
  let 𝒮 : Set (Ideal R) := {S | S.IsTwoSided ∧ I ≤ S ∧ ∃ k, S ^ k ≤ I}
  have hne : 𝒮.Nonempty := ⟨I, ‹_›, le_rfl, 1, (Submodule.pow_one I).le⟩
  obtain ⟨S, ⟨hS2, hIS, k, hk⟩, hmax⟩ :=
    (set_has_maximal_iff_noetherian (R := R) (M := R)).mpr inferInstance 𝒮 hne
  have hlarge : ∀ T : Ideal R, T.IsTwoSided → (∃ j, T ^ j ≤ I) → T ≤ S := by
    rintro T hT ⟨j, hj⟩
    have := hS2
    have := Ideal.isTwoSided_sup S T
    have hmem : S ⊔ T ∈ 𝒮 := by
      refine ⟨inferInstance, hIS.trans le_sup_left, j * k, ?_⟩
      rw [pow_mul_eq]
      exact (pow_right_mono ((Ideal.sup_pow_le_sup_pow_right S T j).trans (sup_le le_rfl (hj.trans hIS))) k).trans hk
    by_contra hTS
    exact hmax _ hmem (lt_of_le_of_ne le_sup_left fun h ↦ hTS (le_sup_right.trans h.ge))
  refine ⟨S, hS2, hIS, ⟨k, hk⟩, hlarge, fun x hx ↦ ?_⟩
  have := hS2
  let X : Ideal R := span {x} * ⊤
  have hxX : x ∈ X := by
    simpa using mul_mem_mul (mem_span_singleton_self x) (Submodule.mem_top : (1 : R) ∈ ⊤)
  have h1 : span {x} * span {x} ≤ S := mul_le.mpr fun u hu v hv ↦ by
    obtain ⟨p, rfl⟩ := mem_span_singleton'.mp hu
    obtain ⟨q, rfl⟩ := mem_span_singleton'.mp hv
    rw [mul_assoc, ← mul_assoc x q x]
    exact Ideal.mul_mem_left S p (hx q)
  have hXX : X ^ 2 ≤ S := by
    calc X ^ 2 = span {x} * (⊤ * span {x}) * ⊤ := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
          simp only [X, Ideal.mul_assoc]
      _ = span {x} * span {x} * ⊤ := by rw [top_mul]
      _ ≤ S * ⊤ := mul_mono_left h1
      _ ≤ S := mul_le_left
  have := Ideal.isTwoSided_sup S X
  have hT : S ⊔ X ≤ S := hlarge _ inferInstance ⟨2 * k, by
    rw [pow_mul_eq]
    exact (pow_right_mono ((Ideal.sup_pow_le_sup_pow_right S X 2).trans (sup_le le_rfl hXX)) k).trans hk⟩
  exact hT (Submodule.mem_sup_right hxX)

/-- **The largest nilpotent ideal** (J3): a left Noetherian ring has a nilpotent two-sided
ideal `N` containing every nilpotent two-sided ideal, and `R ⧸ N` is semiprime. -/
theorem exists_largest_nilpotent [IsNoetherianRing R] :
    ∃ N : Ideal R, N.IsTwoSided ∧ (∃ k, N ^ k = ⊥) ∧
      (∀ T : Ideal R, T.IsTwoSided → (∃ j, T ^ j = ⊥) → T ≤ N) ∧
      (∀ x, (∀ r, x * r * x ∈ N) → x ∈ N) := by
  obtain ⟨S, hS2, -, ⟨k, hk⟩, hlarge, hsemi⟩ := exists_radical_rel (⊥ : Ideal R)
  exact ⟨S, hS2, ⟨k, le_bot_iff.mp hk⟩,
    fun T hT ⟨j, hj⟩ ↦ hlarge T hT ⟨j, hj.le⟩, hsemi⟩

/-! ### Johnson's third theorem (J4) -/

section Prime

variable (N : Ideal R) [N.IsTwoSided]
  (hprime : ∀ x y : R, (∀ r, x * r * y ∈ N) → x ∈ N ∨ y ∈ N)
include hprime

omit [N.IsTwoSided] in
/-- In a ring that is prime modulo `N`, a generator of a two-sided principal ideal not contained
in `N` is not nilpotent modulo `N`. -/
theorem pow_not_mem_of_prime_rel (b : R) [(span {b}).IsTwoSided] (hb : b ∉ N) (k : ℕ) :
    b ^ k ∉ N := by
  have key : ∀ k, b ^ (k + 1) ∉ N := by
    intro k
    induction k with
    | zero => simpa using hb
    | succ k ih =>
      intro h
      apply ih
      have := isTwoSided_span_singleton_pow b (k + 1)
      refine (hprime _ _ fun r ↦ ?_).elim id id
      obtain ⟨s, hs⟩ := mem_span_singleton'.mp (mul_mem_span_singleton (b ^ (k + 1)) r)
      rw [← hs, mul_assoc, ← pow_add, show k + 1 + (k + 1) = k + (k + 1 + 1) by omega, pow_add]
      exact Ideal.mul_mem_left N _ (Ideal.mul_mem_left N _ h)
  cases k with
  | zero => intro h; exact hb (by simpa using Ideal.mul_mem_left N b h)
  | succ k => exact key k

/-- **Prime-ring case of LNM II.4.6, modulo `N`**: if `R ⧸ N` is prime and `R b` is two-sided
with `b ∉ N`, then `x bⁿ ∈ N ⇒ x ∈ N`. -/
theorem mem_of_mul_pow_mem_of_prime_rel [IsNoetherianRing R] (b : R) [(span {b}).IsTwoSided]
    (hb : b ∉ N) (n : ℕ) (x : R) (hx : x * b ^ n ∈ N) : x ∈ N := by
  obtain ⟨m₀, hm₀⟩ := fitting_rel N b
  obtain ⟨m, hm0, hnm⟩ : ∃ m, m₀ ≤ m ∧ n ≤ m := ⟨max m₀ n, le_max_left _ _, le_max_right _ _⟩
  have := isTwoSided_span_singleton_pow b m
  have hxm : x * b ^ m ∈ N := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, ← mul_assoc]
    exact Ideal.mul_mem_right _ N hx
  refine (hprime (b ^ m) x fun r ↦ ?_).resolve_left (pow_not_mem_of_prime_rel N hprime b hb m)
  refine hm₀ m hm0 _ (Submodule.mem_sup_left ?_) ?_
  · rw [mul_assoc]
    exact mul_mem_span_singleton _ _
  · rw [mul_assoc]
    exact Ideal.mul_mem_left N _ hxm

/-- The engine of LNM II.4.6: if `R ⧸ N` is prime, `R b` two-sided, `b ∉ N` and `N ≤ R b`,
then `N ≤ R bⁿ` for all `n` and `ℓ(b) = 0`. -/
theorem johnson_aux [IsNoetherianRing R] (b : R) [(span {b}).IsTwoSided] (hb : b ∉ N)
    (hNb : N ≤ span {b}) : (∀ n, N ≤ span {b ^ n}) ∧ ∀ x, x * b = 0 → x = 0 := by
  have hN : ∀ n, N ≤ span {b ^ n} := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      obtain ⟨r, rfl⟩ := mem_span_singleton'.mp (hNb hy)
      have hr : r ∈ N := mem_of_mul_pow_mem_of_prime_rel N hprime b hb 1 r (by simpa using hy)
      obtain ⟨s, rfl⟩ := mem_span_singleton'.mp (ih hr)
      exact mem_span_singleton'.mpr ⟨s, by rw [pow_succ, mul_assoc]⟩
  refine ⟨hN, fun x hx ↦ ?_⟩
  obtain ⟨m, hm⟩ := fitting b
  have hxN : x ∈ N := mem_of_mul_pow_mem_of_prime_rel N hprime b hb 1 x (by simp [hx])
  refine hm (m + 1) (by omega) x (hN _ hxN) ?_
  rw [pow_succ', ← mul_assoc, hx, zero_mul]

/-- **Johnson's third theorem** (LNM II.4.6 / II.4.3): let `R` be a left principal ideal ring,
`N` a nilpotent two-sided ideal with `R ⧸ N` prime, and `R c` a two-sided ideal with `c` not
nilpotent.  Then `N ≤ R c` and `c` is left regular: `x c = 0 ⇒ x = 0`. -/
theorem johnson_third [IsPrincipalIdealRing R] (hNnil : ∃ t, N ^ t = ⊥) (c : R)
    [(span {c}).IsTwoSided] (hc : ¬ IsNilpotent c) :
    N ≤ span {c} ∧ ∀ x, x * c = 0 → x = 0 := by
  obtain ⟨t, ht⟩ := hNnil
  have hcN : c ∉ N := fun h ↦ hc ⟨t, by
    have := pow_mem_pow h t
    rwa [ht, Submodule.mem_bot] at this⟩
  have := Ideal.isTwoSided_sup (span {c}) N
  obtain ⟨b, hb⟩ : ∃ b, span {c} ⊔ N = span {b} :=
    (IsPrincipalIdealRing.principal (span {c} ⊔ N)).principal
  have : (span {b}).IsTwoSided := hb ▸ inferInstance
  have hbN : b ∉ N := fun h ↦ hcN <| (span_singleton_le_iff_mem N).mpr h <| by
    rw [← hb]
    exact Submodule.mem_sup_left (mem_span_singleton_self c)
  have hNb : N ≤ span {b} := hb ▸ le_sup_right
  have hNc : N ≤ span {c} := by
    refine ((johnson_aux N hprime b hbN hNb).1 t).trans ?_
    rw [← span_singleton_pow, ← hb]
    refine (Ideal.sup_pow_le_sup_pow_right _ _ t).trans ?_
    rw [ht, sup_bot_eq]
  exact ⟨hNc, (johnson_aux N hprime c hcN hNc).2⟩

end Prime

/-- **Prime-ring case of LNM II.4.6**: in a left Noetherian prime ring, a nonzero `c` with `R c`
two-sided is left regular, as are all its powers. -/
theorem mul_pow_eq_zero_of_prime [IsNoetherianRing R]
    (hprime : ∀ x y : R, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0) (c : R) [(span {c}).IsTwoSided]
    (hc : c ≠ 0) (n : ℕ) (x : R) (hx : x * c ^ n = 0) : x = 0 := by
  have hp : ∀ x y : R, (∀ r, x * r * y ∈ (⊥ : Ideal R)) → x ∈ (⊥ : Ideal R) ∨ y ∈ (⊥ : Ideal R) :=
    by simpa only [Submodule.mem_bot] using hprime
  simpa using mem_of_mul_pow_mem_of_prime_rel ⊥ hp c (by simpa using hc) n x (by simpa using hx)

/-! ### Lifting a decomposition modulo a nilpotent ideal (J5) -/

/-- If `R a + B = R` with `B` two-sided in a left Noetherian ring, then `x a ∈ B ⇒ x ∈ B`
(right multiplication by `a` is a surjective, hence injective, endomorphism of `R ⧸ B`). -/
theorem mem_of_mul_mem_of_sup_eq_top [IsNoetherianRing R] (a : R) (B : Ideal R) [B.IsTwoSided]
    (h : span {a} ⊔ B = ⊤) (x : R) (hx : x * a ∈ B) : x ∈ B := by
  let f : (R ⧸ B) →ₗ[R] (R ⧸ B) := B.mapQ B (LinearMap.toSpanSingleton R R a) fun y hy ↦ by
    simpa using Ideal.mul_mem_right a B hy
  obtain ⟨u, β, hβ, hu⟩ : ∃ u β, β ∈ B ∧ u * a + β = 1 := by
    have : (1 : R) ∈ span {a} ⊔ B := h ▸ Submodule.mem_top
    obtain ⟨y, hy, β, hβ, e⟩ := Submodule.mem_sup.mp this
    obtain ⟨u, rfl⟩ := mem_span_singleton'.mp hy
    exact ⟨u, β, hβ, e⟩
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective B z
    refine ⟨Submodule.Quotient.mk (y * u), ?_⟩
    simp only [f, Submodule.mapQ_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [Submodule.Quotient.eq]
    have e : y * u * a - y = -(y * β) := by
      calc y * u * a - y = y * u * a - y * (u * a + β) := by rw [hu, mul_one]
        _ = -(y * β) := by noncomm_ring
    rw [e]
    exact neg_mem (Ideal.mul_mem_left B y hβ)
  have hinj := IsNoetherian.injective_of_surjective_endomorphism f hsurj
  have hfx : f (Submodule.Quotient.mk x) = f 0 := by
    simp only [f, Submodule.mapQ_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul, map_zero]
    exact (Submodule.Quotient.mk_eq_zero B).mpr hx
  exact (Submodule.Quotient.mk_eq_zero B).mp (hinj hfx)

/-- **Lifting a decomposition modulo a nilpotent ideal** (LNM II.4.10): `R` a left principal ideal
ring, `N` a two-sided ideal with `Nᵗ = 0`, and `A`, `B ⊇ N` two-sided with `A + B = R` and
`A ∩ B ⊆ N` (i.e. `R ⧸ N = A/N × B/N`).  Then all `Aᵐ + Bⁿ = R` and `Aᵏ ∩ Bᵏ = 0` for all large
`k`. -/
theorem lift_decomposition [IsPrincipalIdealRing R] (N : Ideal R) [N.IsTwoSided] {t : ℕ}
    (ht : N ^ t = ⊥) (A B : Ideal R) [A.IsTwoSided] [B.IsTwoSided] (hAB : A ⊔ B = ⊤)
    (hinf : A ⊓ B ≤ N) (hNA : N ≤ A) (hNB : N ≤ B) :
    (∀ m n, A ^ m ⊔ B ^ n = ⊤) ∧ ∃ s, ∀ k, s ≤ k → A ^ k ⊓ B ^ k = ⊥ := by
  refine ⟨fun m n ↦ pow_sup_pow_eq_top hAB, ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, A = span {a} := (IsPrincipalIdealRing.principal A).principal
  obtain ⟨b, rfl⟩ : ∃ b, B = span {b} := (IsPrincipalIdealRing.principal B).principal
  have hN_BA : N ≤ span {b} * span {a} := fun n hn ↦ by
    obtain ⟨x, rfl⟩ := mem_span_singleton'.mp (hNA hn)
    have hx : x ∈ span {b} := mem_of_mul_mem_of_sup_eq_top a _ hAB x (hNB hn)
    exact mul_mem_mul hx (mem_span_singleton_self a)
  have hAB_N : span {a} * span {b} ≤ N := mul_le_inf.trans hinf
  have hAN1 : span {a} * N ≤ N * span {a} :=
    calc span {a} * N ≤ span {a} * (span {b} * span {a}) := mul_mono_right hN_BA
      _ = span {a} * span {b} * span {a} := (Ideal.mul_assoc).symm
      _ ≤ N * span {a} := mul_mono_left hAB_N
  have hAN : ∀ k, span {a} * N ^ k ≤ N ^ k * span {a} := by
    intro k
    induction k with
    | zero => rw [Submodule.pow_zero, IsTwoSided.mul_one, one_eq_top, top_mul]
    | succ k ih =>
      rw [Submodule.pow_succ]
      calc span {a} * (N ^ k * N) = span {a} * N ^ k * N := (Ideal.mul_assoc).symm
        _ ≤ N ^ k * span {a} * N := mul_mono_left ih
        _ = N ^ k * (span {a} * N) := Ideal.mul_assoc
        _ ≤ N ^ k * (N * span {a}) := mul_mono_right hAN1
        _ = N ^ k * N * span {a} := (Ideal.mul_assoc).symm
  have hpow : ∀ k, span {a} ^ k * span {b} ^ k ≤ N ^ k := by
    intro k
    induction k with
    | zero => simp only [Submodule.pow_zero, one_eq_top, top_mul, le_refl]
    | succ k ih =>
      rw [IsTwoSided.pow_succ (I := span {a}), Submodule.pow_succ (span {b}),
        Submodule.pow_succ N]
      calc span {a} * span {a} ^ k * (span {b} ^ k * span {b})
          = span {a} * (span {a} ^ k * span {b} ^ k) * span {b} := by
            simp only [Ideal.mul_assoc]
        _ ≤ span {a} * N ^ k * span {b} := mul_mono_left (mul_mono_right ih)
        _ ≤ N ^ k * span {a} * span {b} := mul_mono_left (hAN k)
        _ = N ^ k * (span {a} * span {b}) := Ideal.mul_assoc
        _ ≤ N ^ k * N := mul_mono_right hAB_N
  have hab : ∀ k, t ≤ k → a ^ k * b ^ k = 0 := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h0 : a ^ t * b ^ t = 0 := by
      have := hpow t (mul_mem_mul (pow_mem_pow (mem_span_singleton_self a) t)
        (pow_mem_pow (mem_span_singleton_self b) t))
      rwa [ht, Submodule.mem_bot] at this
    rw [pow_add b, add_comm t d, pow_add a, mul_assoc, ← mul_assoc (a ^ t), h0, zero_mul,
      mul_zero]
  obtain ⟨m₀, hm₀⟩ := fitting b
  refine ⟨max m₀ t, fun k hk ↦ ?_⟩
  rw [eq_bot_iff]
  intro y hy
  rw [span_singleton_pow, span_singleton_pow] at hy
  obtain ⟨hya, hyb⟩ := Submodule.mem_inf.mp hy
  obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hya
  rw [Submodule.mem_bot]
  exact hm₀ k (le_of_max_le_left hk) _ hyb
    (by rw [mul_assoc, hab k (le_of_max_le_right hk), mul_zero])

/-! ### The noncommutative binary Chinese remainder theorem -/

theorem bijective_quotient_prod (A B : Ideal R) [A.IsTwoSided] [B.IsTwoSided]
    (hsup : A ⊔ B = ⊤) (hinf : A ⊓ B = ⊥) :
    Function.Bijective ((Ideal.Quotient.mk A).prod (Ideal.Quotient.mk B)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun p ↦ ?_⟩
  · simp only [RingHom.prod_apply, Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at hx
    have : x ∈ A ⊓ B := Submodule.mem_inf.mpr hx
    rwa [hinf, Submodule.mem_bot] at this
  · obtain ⟨α, hα, β, hβ, hαβ⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : R) ∈ A ⊔ B)
    obtain ⟨p, q⟩ := p
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨x * β + y * α, ?_⟩
    simp only [RingHom.prod_apply, Prod.mk.injEq, Ideal.Quotient.eq]
    constructor
    · have e : x * β + y * α - x = -(x * α) + y * α := by
        calc x * β + y * α - x = x * β + y * α - x * (α + β) := by rw [hαβ, mul_one]
          _ = -(x * α) + y * α := by noncomm_ring
      rw [e]
      exact add_mem (neg_mem (Ideal.mul_mem_left A x hα)) (Ideal.mul_mem_left A y hα)
    · have e : x * β + y * α - y = x * β + -(y * β) := by
        calc x * β + y * α - y = x * β + y * α - y * (α + β) := by rw [hαβ, mul_one]
          _ = x * β + -(y * β) := by noncomm_ring
      rw [e]
      exact add_mem (Ideal.mul_mem_left B x hβ) (neg_mem (Ideal.mul_mem_left B y hβ))

/-- The **Chinese remainder theorem** for two comaximal two-sided ideals with zero intersection
in a noncommutative ring. -/
noncomputable def ringEquivProdOfCoprime (A B : Ideal R) [A.IsTwoSided] [B.IsTwoSided]
    (hsup : A ⊔ B = ⊤) (hinf : A ⊓ B = ⊥) : R ≃+* (R ⧸ A) × (R ⧸ B) :=
  RingEquiv.ofBijective _ (bijective_quotient_prod A B hsup hinf)

/-- LNM II.4.10 packaged: the decomposition `R ⧸ N = A/N × B/N` lifts to
`R ≃+* (R ⧸ Aᵏ) × (R ⧸ Bᵏ)` for all large `k`. -/
theorem exists_ringEquiv_prod [IsPrincipalIdealRing R] (N : Ideal R) [N.IsTwoSided] {t : ℕ}
    (ht : N ^ t = ⊥) (A B : Ideal R) [A.IsTwoSided] [B.IsTwoSided] (hAB : A ⊔ B = ⊤)
    (hinf : A ⊓ B ≤ N) (hNA : N ≤ A) (hNB : N ≤ B) :
    ∃ s, ∀ k, s ≤ k → A ^ k ⊓ B ^ k = ⊥ ∧ Nonempty (R ≃+* (R ⧸ A ^ k) × (R ⧸ B ^ k)) := by
  obtain ⟨hsup, s, hs⟩ := lift_decomposition N ht A B hAB hinf hNA hNB
  exact ⟨s, fun k hk ↦ ⟨hs k hk, ⟨ringEquivProdOfCoprime _ _ (hsup k k) (hs k hk)⟩⟩⟩

end DartLean.PIRJohnson
