module

public import DartLean.Slop.ChainConditions.PIRKrullIntersection
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.RingProperties.P_9.Def
public import Mathlib.Order.Irreducible
public import DartLean.Slop.ChainConditions.GoldieSemiprime
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.ChainConditions.BezoutACCPSemiNoetherian
public import DartLean.Slop.ChainConditions.Semiperfect
public import DartLean.Slop.Radicals.TNilpotent
public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

/-! # Irreducible ideals of a left principal ideal ring with ACC on principal right ideals

A weak form of the mirror of Goldie's structure theorem (Goldie, *Non-commutative principal ideal
rings*, Arch. Math. 13 (1962), §3, Lemmas 3.1–3.4 and Theorem C, with "ACC on principal right
ideals" in place of "right Noetherian").  Let `R` be a left principal ideal ring and `Q` a
meet-irreducible two-sided ideal.

* `GoldiePIR.prim` (Goldie 3.4): if `B A ⊆ Q` for a set `B` and a two-sided ideal `A`, then
  `B ⊆ Q` or `Aⁿ ⊆ Q` for some `n`.  (`A = R a` with `a R ⊆ R a`; for large `n` the two-sided
  ideals `R aⁿ + Q` and `{x | x R aⁿ ⊆ Q}` meet in `Q`, by the stabilization of the colon chain
  `{x | x aⁿ ∈ Q}`.)
* `GoldiePIR.exists_prime_over`: there is a two-sided `P ⊇ Q` with `Pᵏ ⊆ Q` and `R ⧸ P` prime
  (a maximal ideal nilpotent modulo `Q` is prime modulo `Q`, by `prim`).
* `GoldiePIR.isSemisimpleRing_of_ne` (Goldie 3.2–3.3):
  with ACC on principal right ideals, if `P ≠ Q` then `R ⧸ P` is semisimple: for `c` regular
  modulo `P` write `R c + P = R a`; then `a` is regular modulo `P`, `P = P a ⊆ ⋂ R aⁿ`, so the
  Krull intersection lemma gives `P (1 - a v) = 0`, `prim` gives `1 - a v ∈ P`, and `c` is a
  unit modulo `P`.
* `GoldiePIR.prime_or_isSemiprimaryRing`: hence `R ⧸ Q` is prime or semiprimary.
* `GoldiePIR.P_88_right_quotient`: ACC on principal right ideals passes to a prime quotient
  `R ⧸ P` when some two-sided ideal `Q' ⊄ P` has `Q' P = 0`.
* `GoldiePIR.isArtinianRing_of_uniform`: a left uniform, non-prime such ring is left Artinian.
-/

namespace DartLean.GoldiePIR

universe u

open PIRKrull

variable {R : Type u} [Ring R]

theorem asIdeal_strictMono : StrictMono (TwoSidedIdeal.asIdeal (R := R)) := by
  intro I J h
  refine lt_of_le_of_ne (TwoSidedIdeal.asIdeal.monotone h.le) fun heq => h.ne ?_
  refine TwoSidedIdeal.ext fun x => ?_
  rw [← TwoSidedIdeal.mem_asIdeal, heq, TwoSidedIdeal.mem_asIdeal]

theorem wellFoundedGT_twoSidedIdeal [IsNoetherianRing R] : WellFoundedGT (TwoSidedIdeal R) :=
  asIdeal_strictMono.wellFoundedGT

/-- A two-sided ideal of a left principal ideal ring is `R a` with `a R ⊆ R a`. -/
theorem exists_generator [IsPrincipalIdealRing R] (A : TwoSidedIdeal R) :
    ∃ a : R, A.asIdeal = Ideal.span {a} ∧ ∀ r, ∃ s, a * r = s * a := by
  have hspan := Submodule.IsPrincipal.span_singleton_generator A.asIdeal
  set g := Submodule.IsPrincipal.generator A.asIdeal
  refine ⟨g, hspan.symm, fun r => ?_⟩
  have hmem : g * r ∈ A.asIdeal :=
    TwoSidedIdeal.mem_asIdeal.2 (A.mul_mem_right _ _ (TwoSidedIdeal.mem_asIdeal.1
      (Submodule.IsPrincipal.generator_mem _)))
  rw [← hspan, Ideal.mem_span_singleton'] at hmem
  obtain ⟨s, hs⟩ := hmem
  exact ⟨s, hs.symm⟩

/-- The colon ideals `{x | x aⁿ ∈ Q}` stabilize: for large `p`, `w a^(2p) ∈ Q → w aᵖ ∈ Q`. -/
theorem exists_colon_stable [IsNoetherianRing R] (Q : TwoSidedIdeal R) (a : R) :
    ∃ k₀ : ℕ, ∀ p, k₀ ≤ p → ∀ w : R, w * a ^ (p + p) ∈ Q → w * a ^ p ∈ Q := by
  let C : ℕ →o Ideal R :=
    ⟨fun n => Submodule.comap (LinearMap.toSpanSingleton R R (a ^ n)) Q.asIdeal,
      fun i j hij x hx => by
        simp only [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul,
          TwoSidedIdeal.mem_asIdeal] at hx ⊢
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
        rw [pow_add, ← mul_assoc]
        exact Q.mul_mem_right _ _ hx⟩
  obtain ⟨k₀, hk₀⟩ := (monotone_stabilizes_iff_noetherian (R := R) (M := R)).2 inferInstance C
  refine ⟨k₀, fun p hp w hw => ?_⟩
  have hw2 : w ∈ C (p + p) := TwoSidedIdeal.mem_asIdeal.2 hw
  rw [← hk₀ (p + p) (by omega), hk₀ p hp] at hw2
  exact TwoSidedIdeal.mem_asIdeal.1 hw2

/-- **Goldie 3.4 (mirrored)**: if `Q` is meet-irreducible and `B A ⊆ Q`, then `B ⊆ Q` or some
power of `A` lies in `Q`. -/
theorem prim [IsPrincipalIdealRing R] {Q : TwoSidedIdeal R} (hQ : InfIrred Q)
    (A : TwoSidedIdeal R) (B : Set R) (hBA : ∀ b ∈ B, ∀ x ∈ A, b * x ∈ Q) :
    (∀ b ∈ B, b ∈ Q) ∨ ∃ n, A.asIdeal ^ n ≤ Q.asIdeal := by
  obtain ⟨a, hA, haR⟩ := exists_generator A
  have haA : a ∈ A := TwoSidedIdeal.mem_asIdeal.1 (hA ▸ Ideal.mem_span_singleton_self a)
  obtain ⟨k₀, hk₀⟩ := exists_colon_stable Q a
  set n := k₀ + 1
  let X : TwoSidedIdeal R := TwoSidedIdeal.mk' {z | ∃ w, z - w * a ^ n ∈ Q}
    ⟨0, by simp⟩
    (fun {x y} ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ + w₂, by
      have := Q.add_mem h₁ h₂
      rwa [show x - w₁ * a ^ n + (y - w₂ * a ^ n) = x + y - (w₁ + w₂) * a ^ n by noncomm_ring]
        at this⟩)
    (fun {x} ⟨w, h⟩ => ⟨-w, by
      have := Q.neg_mem h
      rwa [show -(x - w * a ^ n) = -x - -w * a ^ n by noncomm_ring] at this⟩)
    (fun {x y} ⟨w, h⟩ => ⟨x * w, by
      have := Q.mul_mem_left x _ h
      rwa [mul_sub, ← mul_assoc] at this⟩)
    (fun {x y} ⟨w, h⟩ => by
      obtain ⟨s, hs⟩ := pow_mul_eq haR n y
      refine ⟨w * s, ?_⟩
      have := Q.mul_mem_right _ y h
      rwa [sub_mul, mul_assoc w, hs, ← mul_assoc] at this)
  have hXm : ∀ z, z ∈ X ↔ ∃ w, z - w * a ^ n ∈ Q := fun z => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z
  let Y : TwoSidedIdeal R := TwoSidedIdeal.mk' {x | ∀ r, x * r * a ^ n ∈ Q}
    (fun r => by simp)
    (fun {x y} hx hy r => by rw [add_mul, add_mul]; exact Q.add_mem (hx r) (hy r))
    (fun {x} hx r => by rw [neg_mul, neg_mul]; exact Q.neg_mem (hx r))
    (fun {x y} hy r => by rw [mul_assoc, mul_assoc]; exact Q.mul_mem_left x _ (by
      rw [← mul_assoc]; exact hy r))
    (fun {x y} hx r => by rw [mul_assoc x y r]; exact hx (y * r))
  have hYm : ∀ z, z ∈ Y ↔ ∀ r, z * r * a ^ n ∈ Q := fun z => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z
  have hXY : X ⊓ Y = Q := by
    refine le_antisymm (fun z hz => ?_) (le_inf (fun z hz => (hXm z).2 ⟨0, by simpa using hz⟩)
      (fun z hz => (hYm z).2 fun r => Q.mul_mem_right _ _ (Q.mul_mem_right _ _ hz)))
    obtain ⟨hz1, hz2⟩ := (TwoSidedIdeal.mem_inf R).1 hz
    obtain ⟨w, hw⟩ := (hXm z).1 hz1
    have hz3 : z * 1 * a ^ n ∈ Q := (hYm z).1 hz2 1
    have h1 : w * a ^ (n + n) ∈ Q := by
      have := Q.sub_mem hz3 (Q.mul_mem_right _ (a ^ n) hw)
      rwa [mul_one, sub_mul, sub_sub_cancel, mul_assoc, ← pow_add] at this
    have h2 := hk₀ n (by omega) w h1
    have := Q.add_mem hw h2
    rwa [sub_add_cancel] at this
  rcases hQ.2 hXY with hX | hY
  · right
    refine ⟨n, (hA ▸ span_pow_le haR n).trans ?_⟩
    rw [Ideal.span_singleton_le_iff_mem, TwoSidedIdeal.mem_asIdeal, ← hX, hXm]
    exact ⟨1, by simp⟩
  · left
    intro b hb
    rw [← hY, hYm]
    intro r
    rw [mul_assoc]
    refine hBA b hb _ (A.mul_mem_left _ _ ?_)
    exact TwoSidedIdeal.mem_asIdeal.1 (Ideal.pow_le_self (by omega)
      (hA ▸ Ideal.pow_mem_pow (Ideal.mem_span_singleton_self a) n))

/-- The left colon `{x | x A ⊆ P}` of two-sided ideals is a two-sided ideal. -/
def lcolon (P A : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x | ∀ y ∈ A, x * y ∈ P} (fun y _ => by simp)
    (fun {x y} hx hy z hz => by rw [add_mul]; exact P.add_mem (hx z hz) (hy z hz))
    (fun {x} hx z hz => by rw [neg_mul]; exact P.neg_mem (hx z hz))
    (fun {x y} hy z hz => by rw [mul_assoc]; exact P.mul_mem_left _ _ (hy z hz))
    (fun {x y} hx z hz => by rw [mul_assoc]; exact hx _ (A.mul_mem_left _ _ hz))

theorem mem_lcolon {P A : TwoSidedIdeal R} {x : R} : x ∈ lcolon P A ↔ ∀ y ∈ A, x * y ∈ P :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- `{y | a R y ⊆ P}` is a two-sided ideal. -/
def rcolonElt (P : TwoSidedIdeal R) (a : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {y | ∀ r, a * r * y ∈ P} (fun r => by simp)
    (fun {x y} hx hy r => by rw [mul_add]; exact P.add_mem (hx r) (hy r))
    (fun {x} hx r => by rw [mul_neg]; exact P.neg_mem (hx r))
    (fun {x y} hy r => by rw [← mul_assoc, mul_assoc a]; exact hy (r * x))
    (fun {x y} hx r => by rw [← mul_assoc]; exact P.mul_mem_right _ _ (hx r))

theorem mem_rcolonElt {P : TwoSidedIdeal R} {a y : R} : y ∈ rcolonElt P a ↔ ∀ r, a * r * y ∈ P :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y

theorem not_top_le {Q : TwoSidedIdeal R} (hQ : InfIrred Q) : ¬ (⊤ : Ideal R) ≤ Q.asIdeal :=
  fun h => hQ.1 fun _ _ _ _ => TwoSidedIdeal.mem_asIdeal.1 (h Submodule.mem_top)

/-- From `(B A)ᵏ ⊆ Q`, some power of `A` or of `B` lies in `Q`. -/
theorem nil_or_nil [IsPrincipalIdealRing R] {Q : TwoSidedIdeal R} (hQ : InfIrred Q)
    (A B : TwoSidedIdeal R) (k : ℕ) (h : (B.asIdeal * A.asIdeal) ^ k ≤ Q.asIdeal) :
    (∃ n, A.asIdeal ^ n ≤ Q.asIdeal) ∨ ∃ n, B.asIdeal ^ n ≤ Q.asIdeal := by
  induction k with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top] at h
    exact absurd h (not_top_le hQ)
  | succ k ih =>
    have h' : (B.asIdeal * A.asIdeal) ^ k * B.asIdeal * A.asIdeal ≤ Q.asIdeal := by
      rwa [Submodule.pow_succ, ← mul_assoc] at h
    rcases prim hQ A ((B.asIdeal * A.asIdeal) ^ k * B.asIdeal : Ideal R) (fun b hb x hx =>
      TwoSidedIdeal.mem_asIdeal.1 (h' (Ideal.mul_mem_mul hb (TwoSidedIdeal.mem_asIdeal.2 hx))))
      with h1 | h1
    · rcases prim hQ B ((B.asIdeal * A.asIdeal) ^ k : Ideal R) (fun b hb x hx =>
        h1 _ (Ideal.mul_mem_mul hb (TwoSidedIdeal.mem_asIdeal.2 hx))) with h2 | h2
      · exact ih fun x hx => TwoSidedIdeal.mem_asIdeal.2 (h2 x hx)
      · exact Or.inr h2
    · exact Or.inl h1

/-- **A prime over an irreducible ideal**: a maximal two-sided ideal `P ⊇ Q` with `Pᵏ ⊆ Q` is
prime. -/
theorem exists_prime_over [IsPrincipalIdealRing R] {Q : TwoSidedIdeal R} (hQ : InfIrred Q) :
    ∃ P : TwoSidedIdeal R, Q ≤ P ∧ (∃ k, P.asIdeal ^ k ≤ Q.asIdeal) ∧ P_9 (R ⧸ P.asIdeal) := by
  have := wellFoundedGT_twoSidedIdeal (R := R)
  obtain ⟨P, ⟨hQP, hk⟩, hmax⟩ := (wellFounded_gt (α := TwoSidedIdeal R)).has_min
    {P | Q ≤ P ∧ ∃ k, P.asIdeal ^ k ≤ Q.asIdeal} ⟨Q, le_rfl, 1, by rw [Submodule.pow_one]⟩
  have hmax' : ∀ A : TwoSidedIdeal R, P ≤ A → (∃ n, A.asIdeal ^ n ≤ Q.asIdeal) → A ≤ P :=
    fun A hPA hA => by
      by_contra hc
      exact hmax A ⟨hQP.trans hPA, hA⟩ (lt_of_le_of_ne hPA fun h => hc (h ▸ le_rfl))
  refine ⟨P, hQP, hk, fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have habP : ∀ r, a * r * b ∈ P := fun r => by
    have := hxy (Ideal.Quotient.mk _ r)
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
    exact TwoSidedIdeal.mem_asIdeal.1 this
  set A := P ⊔ TwoSidedIdeal.span {b}
  set B := P ⊔ TwoSidedIdeal.span {a}
  have hAZ : A ≤ rcolonElt P a := sup_le
    (fun y hy => mem_rcolonElt.2 fun r => P.mul_mem_left _ _ hy)
    (TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 (mem_rcolonElt.2 habP)))
  have hBY : B ≤ lcolon P A := sup_le
    (fun x hx => mem_lcolon.2 fun y _ => P.mul_mem_right _ _ hx)
    (TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 (mem_lcolon.2 fun y hy => by
      simpa using mem_rcolonElt.1 (hAZ hy) 1)))
  have hBA : B.asIdeal * A.asIdeal ≤ P.asIdeal := Submodule.mul_le.2 fun x hx y hy =>
    TwoSidedIdeal.mem_asIdeal.2 (mem_lcolon.1 (hBY (TwoSidedIdeal.mem_asIdeal.1 hx)) y
      (TwoSidedIdeal.mem_asIdeal.1 hy))
  obtain ⟨k, hk⟩ := hk
  rcases nil_or_nil hQ A B k ((Ideal.pow_right_mono hBA k).trans hk) with hA | hB
  · right
    have hb : b ∈ A := (le_sup_right : TwoSidedIdeal.span {b} ≤ A)
      (TwoSidedIdeal.subset_span rfl)
    exact Ideal.Quotient.eq_zero_iff_mem.2 (TwoSidedIdeal.mem_asIdeal.2 (hmax' A le_sup_left hA hb))
  · left
    have ha : a ∈ B := (le_sup_right : TwoSidedIdeal.span {a} ≤ B)
      (TwoSidedIdeal.subset_span rfl)
    exact Ideal.Quotient.eq_zero_iff_mem.2 (TwoSidedIdeal.mem_asIdeal.2 (hmax' B le_sup_left hB ha))

/-- If `R ⧸ P` is prime and `Aⁿ ⊆ P` for a two-sided ideal `A`, then `A ⊆ P`. -/
theorem le_of_pow_le {P A : TwoSidedIdeal R} (h9 : P_9 (R ⧸ P.asIdeal)) {n : ℕ}
    (hn : A.asIdeal ^ n ≤ P.asIdeal) : A ≤ P := by
  intro x hx
  by_contra hxP
  have hπ : ∀ y, Ideal.Quotient.mk P.asIdeal y = 0 ↔ y ∈ P := fun y =>
    Ideal.Quotient.eq_zero_iff_mem.trans TwoSidedIdeal.mem_asIdeal
  have hx0 : Ideal.Quotient.mk P.asIdeal x ≠ 0 := fun h => hxP ((hπ x).1 h)
  have key : ∀ m, ∃ y ∈ A.asIdeal ^ (m + 1), Ideal.Quotient.mk P.asIdeal y ≠ 0 := by
    intro m
    induction m with
    | zero => exact ⟨x, by rw [zero_add, Submodule.pow_one]; exact TwoSidedIdeal.mem_asIdeal.2 hx,
        hx0⟩
    | succ m ih =>
      obtain ⟨y, hy, hy0⟩ := ih
      have : ∃ r, Ideal.Quotient.mk P.asIdeal y * r * Ideal.Quotient.mk P.asIdeal x ≠ 0 := by
        by_contra hcon
        push Not at hcon
        rcases h9 _ _ hcon with h | h
        · exact hy0 h
        · exact hx0 h
      obtain ⟨r', hr'⟩ := this
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
      refine ⟨y * (r * x), ?_, ?_⟩
      · rw [Submodule.pow_succ]
        exact Ideal.mul_mem_mul hy (TwoSidedIdeal.mem_asIdeal.2 (A.mul_mem_left _ _ hx))
      · rwa [map_mul, map_mul, ← mul_assoc]
  obtain ⟨y, hy, hy0⟩ := key n
  exact hy0 ((hπ y).2 (TwoSidedIdeal.mem_asIdeal.1 (hn (Ideal.pow_le_pow_right n.le_succ hy))))

/-- **Goldie 3.2–3.3 (mirrored)**: if `Q` is irreducible, `Q ≤ P`, `R ⧸ P` is
prime and `P ≠ Q`, then `R ⧸ P` is semisimple. -/
theorem isSemisimpleRing_of_ne [IsPrincipalIdealRing R]
    (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}) {Q P : TwoSidedIdeal R}
    (hQ : InfIrred Q) (hQP : Q ≤ P) (h9 : P_9 (R ⧸ P.asIdeal)) (hne : P ≠ Q) :
    IsSemisimpleRing (R ⧸ P.asIdeal) := by
  set S := R ⧸ P.asIdeal
  set π : R →+* S := Ideal.Quotient.mk P.asIdeal with hπdef
  have hπ : ∀ x, π x = 0 ↔ x ∈ P := fun x =>
    Ideal.Quotient.eq_zero_iff_mem.trans TwoSidedIdeal.mem_asIdeal
  have : IsPrincipalIdealRing S :=
    IsPrincipalIdealRing.of_surjective π Ideal.Quotient.mk_surjective
  have hsemi : ∀ a : S, (∀ r, a * r * a = 0) → a = 0 := Goldie.semiprime_of_prime h9
  have h86 : P_86.left S := T_10 (inferInstance : IsNoetherianRing S)
  have hns := Goldie.isLeftNonsingular_of_semiprime hsemi h86.2
  have hdim : HasFiniteUniformDimension S S :=
    hasFiniteUniformDimension_of_wellFoundedGT inferInstance
  let _ := GoldieSemiprime.oreSet hsemi h86
  have hDF := GoldieSemiprime.isDedekindFiniteMonoid_oreLocalization hsemi h86
  refine Goldie.isSemisimpleRing_of_forall_isUnit hsemi hns hdim fun c' hc => ?_
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  /- `R c + P = R a`. -/
  obtain ⟨a, ha⟩ : ∃ a, Ideal.span {c} ⊔ P.asIdeal = Ideal.span {a} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1
    (ha ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self c) : c ∈ Ideal.span {a})
  obtain ⟨y, hy, p, hp, hyp⟩ := Submodule.mem_sup.1
    (ha ▸ Ideal.mem_span_singleton_self a : a ∈ Ideal.span {c} ⊔ P.asIdeal)
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  have h3 : π a = π u * π c := by
    rw [← hyp, map_add, (hπ p).2 (TwoSidedIdeal.mem_asIdeal.1 hp), add_zero, map_mul]
  have h4 : π c = π w * π a := by rw [← hw, map_mul]
  /- `π a` is regular (it is a unit in the quotient ring of `S`). -/
  have hareg : π a ∈ nonZeroDivisors S := by
    rw [← GoldieSemiprime.isUnit_ι_iff]
    obtain ⟨U, hU⟩ := (GoldieSemiprime.isUnit_ι_iff.2 hc :
      IsUnit (GoldieQuotient.ι (π c) : OreLocalization (nonZeroDivisors S) S))
    refine IsUnit.of_mul_eq_one_right (↑U⁻¹ * GoldieQuotient.ι (π w)) ?_
    rw [mul_assoc, ← map_mul, ← h4, ← hU, Units.inv_mul]
  have hPa : ∀ x ∈ P, ∃ r ∈ P, x = r * a := by
    intro x hx
    have hx' : x ∈ Ideal.span {a} := ha ▸ Ideal.mem_sup_right (TwoSidedIdeal.mem_asIdeal.2 hx)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx'
    refine ⟨r, (hπ r).1 ((mem_nonZeroDivisors_iff.1 hareg).2 _ ?_), rfl⟩
    rw [← map_mul]; exact (hπ _).2 hx
  have hPinf : ∀ x ∈ P, x ∈ ⨅ n : ℕ, Ideal.span {a ^ n} := by
    intro x hx
    rw [mem_iInf_span_pow]
    intro n
    induction n generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨r, hr, rfl⟩ := hPa x hx
      obtain ⟨t, ht⟩ := ih r hr
      exact ⟨t, by rw [ht, pow_succ, mul_assoc]⟩
  /- Krull intersection: `P (1 - a v) = 0`. -/
  obtain ⟨v, hv⟩ := exists_mul_one_sub_eq_zero hacc a
  let A : TwoSidedIdeal R := TwoSidedIdeal.mk' {z | ∀ b ∈ P, b * z = 0} (fun b _ => mul_zero b)
    (fun {x y} hx hy b hb => by rw [mul_add, hx b hb, hy b hb, add_zero])
    (fun {x} hx b hb => by rw [mul_neg, hx b hb, neg_zero])
    (fun {x y} hy b hb => by rw [← mul_assoc]; exact hy _ (P.mul_mem_right _ _ hb))
    (fun {x y} hx b hb => by rw [← mul_assoc, hx b hb, zero_mul])
  have hAm : ∀ z, z ∈ A ↔ ∀ b ∈ P, b * z = 0 := fun z => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z
  have hvA : 1 - a * v ∈ A := (hAm _).2 fun b hb => hv b (hPinf b hb)
  rcases prim hQ A (P : Set R) (fun b hb x hx => by rw [(hAm x).1 hx b hb]; exact Q.zero_mem)
    with h | ⟨n, hn⟩
  · exact absurd (le_antisymm (fun x hx => h x hx) hQP) hne
  have hvP : 1 - a * v ∈ P :=
    le_of_pow_le h9 (hn.trans (TwoSidedIdeal.asIdeal.monotone hQP)) hvA
  /- `π a` is a unit. -/
  have h1 : π a * π v = 1 := by
    have := (hπ _).2 hvP
    rw [map_sub, map_one, map_mul, sub_eq_zero] at this
    exact this.symm
  have h2 : π v * π a = 1 := by
    have : π a * (π v * π a - 1) = 0 := by
      rw [mul_sub, ← mul_assoc, h1, one_mul, mul_one, sub_self]
    exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hareg).1 _ this)
  have hau : IsUnit (π a) := ⟨⟨π a, π v, h1, h2⟩, rfl⟩
  /- Hence `π c = π w * π a` is a unit. -/
  have h5 : π u * π w = 1 := by
    have : (π u * π w - 1) * π a = 0 := by rw [sub_mul, mul_assoc, ← h4, ← h3, one_mul, sub_self]
    exact sub_eq_zero.1 (hau.mul_left_eq_zero.1 this)
  have h6 : π w * π u = 1 := by
    have h7 : (π w * π u - 1) * π w = 0 := by
      rw [sub_mul, mul_assoc, h5, mul_one, one_mul, sub_self]
    have : (π w * π u - 1) * π c = 0 := by rw [h4, ← mul_assoc, h7, zero_mul]
    exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hc).2 _ this)
  have hwu : IsUnit (π w) := ⟨⟨π w, π u, h6, h5⟩, rfl⟩
  change IsUnit (π c)
  rw [h4]
  exact hwu.mul hau

/-- If `Q ≤ P`, `Pᵏ ⊆ Q` and `R ⧸ P` is semisimple, then `R ⧸ Q` is semiprimary. -/
theorem isSemiprimaryRing_quotient {Q P : TwoSidedIdeal R} (hQP : Q ≤ P) {k : ℕ}
    (hk : P.asIdeal ^ k ≤ Q.asIdeal) (hss : IsSemisimpleRing (R ⧸ P.asIdeal)) :
    IsSemiprimaryRing (R ⧸ Q.asIdeal) := by
  set R' := R ⧸ Q.asIdeal
  set πQ : R →+* R' := Ideal.Quotient.mk Q.asIdeal
  let f : R' →+* R ⧸ P.asIdeal :=
    Ideal.Quotient.factor (TwoSidedIdeal.asIdeal.monotone hQP)
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective _
  set N := RingHom.ker f
  have hN : IsSemisimpleRing (R' ⧸ N) :=
    (RingHom.quotientKerEquivOfSurjective hf).symm.isSemisimpleRing
  have hNmap : N ≤ Ideal.map πQ P.asIdeal := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have : y ∈ P.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 hx
    exact Ideal.mem_map_of_mem _ this
  have hpow : ∀ m, N ^ m ≤ Ideal.map πQ (P.asIdeal ^ m) := by
    intro m
    induction m with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top, Ideal.map_top]
    | succ m ih =>
      rw [Submodule.pow_succ]
      refine Submodule.mul_le.2 fun x hx y hy => ?_
      obtain ⟨x', hx', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1
        (ih hx)
      obtain ⟨y', hy', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1
        (hNmap hy)
      rw [← map_mul, Submodule.pow_succ]
      exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul hx' hy')
  have hNk : N ^ k = ⊥ := by
    refine eq_bot_iff.2 ((hpow k).trans ?_)
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact hk hx
  have hJN : Ring.jacobson R' = N := by
    refine le_antisymm (Ring.jacobson_le_of_eq_bot (IsSemisimpleRing.jacobson_eq_bot _))
      (DartLean.CenterTopRegular.le_jacobson_of_forall_isNilpotent fun x hx => ⟨k, ?_⟩)
    have := Ideal.pow_mem_pow hx k
    rw [hNk] at this
    exact (Submodule.mem_bot _).1 this
  exact ⟨(Ideal.quotEquivOfEq hJN.symm).isSemisimpleRing, ⟨k, hJN ▸ hNk⟩⟩

/-- **The dichotomy** (Goldie's Theorem C, weak form): for an irreducible two-sided ideal `Q` of a
left principal ideal ring with ACC on principal right ideals, `R ⧸ Q` is prime or semiprimary. -/
theorem prime_or_isSemiprimaryRing [IsPrincipalIdealRing R]
    (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}) {Q : TwoSidedIdeal R}
    (hQ : InfIrred Q) : P_9 (R ⧸ Q.asIdeal) ∨ IsSemiprimaryRing (R ⧸ Q.asIdeal) := by
  obtain ⟨P, hQP, ⟨k, hk⟩, h9⟩ := exists_prime_over hQ
  by_cases hPQ : P = Q
  · subst hPQ
    exact Or.inl h9
  · exact Or.inr (isSemiprimaryRing_quotient hQP hk (isSemisimpleRing_of_ne hacc hQ hQP h9 hPQ))

/-- A semiprimary ring is right semi-Noetherian (it is a right max ring). -/
theorem P_176_right_of_isSemiprimaryRing {S : Type u} [Ring S] (h : IsSemiprimaryRing S) :
    P_176.right S := by
  have : IsSemiprimaryRing Sᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' S P_20).mp h
  obtain ⟨hss, hnil⟩ := IsSemiprimaryRing.isLeftPerfectRing (R := Sᵐᵒᵖ)
  refine BezoutACCP.P_176_left_of_forall_covBy (R := Sᵐᵒᵖ) fun N hN => ?_
  have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hN
  obtain ⟨C, hC⟩ := exists_isCoatom_of_isArtinianQuotient_of_isLeftTNilpotent
    (R := Sᵐᵒᵖ) inferInstance hnil N
  have := Submodule.map_covBy_of_injective N.injective_subtype hC.covBy_top
  rw [Submodule.map_subtype_top] at this
  exact ⟨_, this⟩

/-- **ACC on principal right ideals passes to a prime quotient `R ⧸ P` with a left annihilator
`Q'` of `P` not contained in `P`**: a chain `c̄ₙ (R ⧸ P)` gives the chain `q₀ cₙ R` in `R`
(`Q' = R q₀`), and `q₀ x = 0` forces `x ∈ P` because `R ⧸ P` is prime. -/
theorem P_88_right_quotient [IsPrincipalIdealRing R]
    (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}) {P Q' : TwoSidedIdeal R}
    (h9 : P_9 (R ⧸ P.asIdeal)) (hQ' : ¬ Q' ≤ P) (hann : ∀ q ∈ Q', ∀ p ∈ P, q * p = 0) :
    WellFoundedGT {I : Ideal (R ⧸ P.asIdeal)ᵐᵒᵖ // I.IsPrincipal} := by
  set S := R ⧸ P.asIdeal
  set π : R →+* S := Ideal.Quotient.mk P.asIdeal
  have hπ : ∀ x, π x = 0 ↔ x ∈ P := fun x =>
    Ideal.Quotient.eq_zero_iff_mem.trans TwoSidedIdeal.mem_asIdeal
  obtain ⟨q₀, hq₀, -⟩ := exists_generator Q'
  have hq₀mem : q₀ ∈ Q' := TwoSidedIdeal.mem_asIdeal.1 (hq₀ ▸ Ideal.mem_span_singleton_self q₀)
  obtain ⟨q₁, hq₁, hq₁P⟩ := Set.not_subset.1 hQ'
  /- `q₀ x = 0` forces `x ∈ P`. -/
  have hkill : ∀ x, q₀ * x = 0 → π x = 0 := by
    intro x hx
    have hQx : ∀ q ∈ Q', q * x = 0 := by
      intro q hq
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 (hq₀ ▸ TwoSidedIdeal.mem_asIdeal.2 hq)
      rw [mul_assoc, hx, mul_zero]
    refine (h9 (π q₁) (π x) fun r' => ?_).resolve_left fun h => hq₁P ((hπ q₁).1 h)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
    change π q₁ * π r * π x = 0
    rw [← map_mul, ← map_mul, hQx _ (Q'.mul_mem_right _ _ hq₁), map_zero]
  /- `c̄ = d̄ t̄` lifts to `q₀ c = q₀ d t`. -/
  have hlift : ∀ c d t : R, π c = π d * π t → q₀ * c = q₀ * d * t := by
    intro c d t h
    have : c - d * t ∈ P := (hπ _).1 (by rw [map_sub, map_mul, h, sub_self])
    have := hann q₀ hq₀mem _ this
    rw [mul_sub, sub_eq_zero, ← mul_assoc] at this
    exact this
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro F
  have hgen : ∀ n, ∃ c : R, (F n).val = Ideal.span {MulOpposite.op (π c)} := fun n => by
    have := (F n).property
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective
      (Submodule.IsPrincipal.generator (F n).val).unop
    refine ⟨c, ?_⟩
    rw [show π c = (Submodule.IsPrincipal.generator (F n).val).unop from hc,
      MulOpposite.op_unop]
    exact (Submodule.IsPrincipal.span_singleton_generator _).symm
  choose c hc using hgen
  have hmemF : ∀ m n, (F m).val ≤ (F n).val ↔ ∃ t : R, π (c m) = π (c n) * π t := by
    intro m n
    rw [hc m, hc n, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨t', ht'⟩ := Ideal.Quotient.mk_surjective t.unop
      refine ⟨t', ?_⟩
      have := congrArg MulOpposite.unop ht
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op] at this
      change π t' = _ at ht'
      rw [← this, ht']
    · rintro ⟨t, ht⟩
      exact ⟨MulOpposite.op (π t), by rw [← MulOpposite.op_mul, ht]⟩
  have hG : Monotone fun n => BezoutACCP.rprin (q₀ * c n) := by
    refine monotone_nat_of_le_succ fun n => ?_
    obtain ⟨t, ht⟩ := (hmemF n (n + 1)).1 (F.monotone n.le_succ)
    change Ideal.span _ ≤ Ideal.span _
    rw [Ideal.span_singleton_le_iff_mem]
    exact BezoutACCP.op_mem_rprin.2 ⟨t, by rw [hlift _ _ _ ht, mul_assoc]⟩
  obtain ⟨N, hN⟩ := hacc.monotone_chain_condition ⟨_, hG⟩
  refine ⟨N, fun m hm => Subtype.ext (le_antisymm (F.monotone hm) ?_)⟩
  have heq := hN m hm
  have hmem : MulOpposite.op (q₀ * c m) ∈ (BezoutACCP.rprin (q₀ * c N)).val := by
    rw [show BezoutACCP.rprin (q₀ * c N) = BezoutACCP.rprin (q₀ * c m) from heq]
    exact Ideal.subset_span rfl
  obtain ⟨s, hs⟩ := BezoutACCP.op_mem_rprin.1 hmem
  refine (hmemF m N).2 ⟨s, ?_⟩
  have := hkill (c m - c N * s) (by rw [mul_sub, hs, mul_assoc, sub_self])
  rw [map_sub, map_mul, sub_eq_zero] at this
  exact this

/-- If `0` is meet-irreducible among the two-sided ideals, `R` itself is prime or semiprimary. -/
theorem prime_or_isSemiprimaryRing_of_infIrred_bot [IsPrincipalIdealRing R]
    (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal})
    (hQ : InfIrred (⊥ : TwoSidedIdeal R)) : P_9 R ∨ IsSemiprimaryRing R := by
  have e : R ⧸ (⊥ : TwoSidedIdeal R).asIdeal ≃+* R := RingEquiv.quotientBot R
  exact (prime_or_isSemiprimaryRing hacc hQ).imp (P_9.well_defined e) (P_20.well_defined e)

/-- **A left uniform, non-prime left principal ideal ring with ACC on principal right ideals is
left Artinian.**  Two nonzero two-sided ideals meet, so `0` is irreducible. -/
theorem isArtinianRing_of_uniform [IsPrincipalIdealRing R]
    (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}) (h105 : P_105.left R)
    (h9 : ¬ P_9 R) : IsArtinianRing R := by
  obtain ⟨hnt, hu⟩ := h105
  have hQ : InfIrred (⊥ : TwoSidedIdeal R) := by
    refine ⟨fun hmax => ?_, fun c d hcd => ?_⟩
    · have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) :=
        hmax (le_top : (⊥ : TwoSidedIdeal R) ≤ ⊤) (show (1 : R) ∈ (⊤ : TwoSidedIdeal R) from trivial)
      exact one_ne_zero ((TwoSidedIdeal.mem_bot R).1 h1)
    · by_contra hcon
      push Not at hcon
      have hne : ∀ e : TwoSidedIdeal R, e ≠ ⊥ → e.asIdeal ≠ ⊥ := fun e he hbot =>
        he (TwoSidedIdeal.ext fun x => by
          rw [← TwoSidedIdeal.mem_asIdeal, hbot, TwoSidedIdeal.mem_bot, Submodule.mem_bot])
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (hu _ _ (hne c hcon.1) (hne d hcon.2))
      obtain ⟨hxc, hxd⟩ := Submodule.mem_inf.1 hx
      have : x ∈ c ⊓ d := (TwoSidedIdeal.mem_inf R).2
        ⟨TwoSidedIdeal.mem_asIdeal.1 hxc, TwoSidedIdeal.mem_asIdeal.1 hxd⟩
      rw [hcd] at this
      exact hx0 ((TwoSidedIdeal.mem_bot R).1 this)
  have hsp := (prime_or_isSemiprimaryRing_of_infIrred_bot hacc hQ).resolve_left h9
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.1 inferInstance

end DartLean.GoldiePIR
