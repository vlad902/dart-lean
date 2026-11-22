module

public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Injectivity.UtumiDedekindFinite
public import DartLean.Slop.Localization.MaximalQuotientRingNonsingular
public import DartLean.Slop.Injectivity.UtumiUnitRegular
public import DartLean.Slop.Regular.Vaserstein
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

universe u

namespace DartLean

/-! # `T_100538` — a two-sided CS, one-sided nonsingular ring is stably finite

**No citation.**  The argument is original to this project (Theorems A′ and A); it is Utumi's theorem (Lam, *Lectures on Modules and Rings*, (6.48),
formalized in `UtumiDedekindFinite.lean`) run with the off-diagonal matrix units in the maximal
quotient ring.  Everything here is the left-handed mirror, with `Q = Qˡ_max(R)` for a left
nonsingular `R`.

* **Theorem A′** (`MaxQuotUtumi.no_family`).  If `R` is left and right CS, there is no infinite
  family of orthogonal idempotents `eᵢ ∈ R`, `e₀ ≠ 0`, with matrix units `qᵢⱼ ∈ Q`, `qᵢᵢ = eᵢ`.
  Lam's steps (A)/(B), with the left ideal of step (B) cut down to the dense left ideals
  `Dⱼ = {d | d qⱼ₀ ∈ R}`.
* **Representing summands** (`MaxQuotUtumi.exists_rep`).  For an idempotent `P ∈ Q`, `QP ∩ R` is
  essential in a summand `Re` (left CS), and `QP = Qe` because `R ≤ Q` is dense and `R` is left
  nonsingular.
* **Theorem A** (`MaxQuotUtumi.isDedekindFiniteMonoid`).  If `Q` is not Dedekind finite,
  Jacobson's matrix units `Pᵢ` in `Q` are transported, one at a time, to orthogonal idempotents
  `eₙ ∈ R` with `Qeₙ ≅ QPₙ` (`eₙ` represents `Q Pₙ(1 - sₙ)`, `sₙ = e₀ + ⋯ + eₙ₋₁`), contradicting
  Theorem A′.
* `Q` is left self-injective and Dedekind finite, so `Q/J(Q)` is unit-regular (Utumi; Goodearl,
  *Von Neumann Regular Rings*, 9.17), `Q` has stable range 1 and is stably finite, and so is
  `R ⊆ Q`. -/

open MulOpposite

namespace MaxQuotUtumi

variable {R : Type u} [Ring R]

local notation "Q" => MaxLeftQuotientRing R
local notation "ι" => (MaxLeftQuotientRing.ofRing : R →+* MaxLeftQuotientRing R)

/-- The dense left ideal `{d | d q ∈ R}` of denominators of `q ∈ Q`. -/
def denom (q : Q) : Ideal R where
  carrier := {d | ∃ b : R, ι d * q = ι b}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨b, hb⟩ ⟨b', hb'⟩
    exact ⟨b + b', by rw [map_add, add_mul, hb, hb', map_add]⟩
  smul_mem' := by
    rintro r x ⟨b, hb⟩
    exact ⟨r * b, by rw [smul_eq_mul, map_mul, mul_assoc, hb, map_mul]⟩

theorem isDenseLeftIdeal_denom (q : Q) : IsDenseLeftIdeal (denom q) := by
  obtain ⟨f, rfl⟩ := MaxLeftQuotientRing.mk_surjective q
  exact f.dense.mono fun d hd => ⟨f.toFun d, MaxLeftQuotientRing.ofRing_mul_mk f hd⟩

/-- Left-handed: in a left and right CS ring `R` there is no
infinite family of orthogonal idempotents `e i ∈ R` with `e 0 ≠ 0` carrying matrix units
`q i j ∈ Qˡ_max(R)` with `q i i = e i`. -/
theorem no_family (hl : IsCSRing R) (hr : IsCSRing Rᵐᵒᵖ) (e : ℕ → R)
    (hidem : ∀ i, e i * e i = e i) (horth : ∀ i j, i ≠ j → e i * e j = 0) (he0 : e 0 ≠ 0)
    (q : ℕ → ℕ → Q) (hq : ∀ i j k l, q i j * q k l = if j = k then q i l else 0)
    (hqe : ∀ i, q i i = ι (e i)) : False := by
  classical
  have hι : Function.Injective ι := MaxLeftQuotientRing.ofRing_injective
  have hqq : ∀ i j l, q i j * q j l = q i l := fun i j l => by rw [hq]; simp
  have hqne : ∀ i j k l, j ≠ k → q i j * q k l = 0 := fun i j k l h => by rw [hq]; simp [h]
  -- (A) right CS: `∑ᵢ eᵢ R` is essential in a summand `g R`.
  obtain ⟨G, hGL, hGess⟩ :=
    exists_mul_self_of_isCSRing hr (Ideal.span (Set.range fun i => op (e i)))
  set g : R := G.unop with hgdef
  have hge : ∀ i, g * e i = e i := by
    intro i
    have h := hGL _ (Ideal.subset_span ⟨i, rfl⟩)
    simpa [hgdef] using congrArg unop h
  -- (B) left CS: `∑_{j} D_{j+1} (q_{j+1,0} + e_{j+1}) g` is essential in a summand `R f`.
  set Y : ℕ → Q := fun j => (q (j + 1) 0 + ι (e (j + 1))) * ι g with hYdef
  let Tj : ℕ → Ideal R := fun j =>
    { carrier := {b | ∃ d ∈ denom (q (j + 1) 0), ι b = ι d * Y j}
      zero_mem' := ⟨0, (denom _).zero_mem, by simp⟩
      add_mem' := by
        rintro x y ⟨d, hd, hx⟩ ⟨d', hd', hy⟩
        exact ⟨d + d', (denom _).add_mem hd hd', by rw [map_add, hx, hy, map_add, add_mul]⟩
      smul_mem' := by
        rintro r x ⟨d, hd, hx⟩
        exact ⟨r * d, (denom _).smul_mem r hd, by
          rw [smul_eq_mul, map_mul, hx, map_mul, mul_assoc]⟩ }
  set T : Ideal R := ⨆ j, Tj j with hTdef
  obtain ⟨f, hfT, hfess⟩ := exists_mul_self_of_isCSRing hl T
  -- Step 2: `g f = g`.
  have hstep2 : g * f = g := by
    by_contra hne
    have hy : op (1 - f) * G ≠ 0 := by
      intro hc
      refine hne ?_
      have h1 : g * (1 - f) = 0 := by simpa [hgdef] using congrArg unop hc
      rw [mul_sub, mul_one, sub_eq_zero] at h1
      exact h1.symm
    obtain ⟨X, hX0, hXL⟩ := hGess _ hy
    set w : R := g * (1 - f) * X.unop with hwdef
    have hXw : X * (op (1 - f) * G) = op w := by
      apply unop_injective; simp [hwdef, hgdef, mul_assoc]
    rw [hXw] at hX0 hXL
    have hw0 : w ≠ 0 := fun h => hX0 (by rw [h, op_zero])
    -- `w` is killed by every `q_{j+1,0} + e_{j+1}`
    have ha : ∀ j, (q (j + 1) 0 + ι (e (j + 1))) * ι w = 0 := by
      intro j
      refine MaxLeftQuotientRing.eq_zero_of_forall_ofRing_mul_eq_zero
        (isDenseLeftIdeal_denom (q (j + 1) 0)) fun d hd => ?_
      have hb : ι d * Y j ∈ Set.range ι := by
        obtain ⟨b, hb⟩ := hd
        exact ⟨b * g + d * e (j + 1) * g, by
          rw [hYdef]; simp only [map_add, map_mul, ← hb]; noncomm_ring⟩
      obtain ⟨b, hb⟩ := hb
      have hbT : b ∈ T := (le_iSup Tj j) ⟨d, hd, hb⟩
      have hbf : b * (1 - f) = 0 := by rw [mul_sub, mul_one, hfT b hbT, sub_self]
      calc ι d * ((q (j + 1) 0 + ι (e (j + 1))) * ι w)
          = ι d * Y j * ι ((1 - f) * X.unop) := by
            rw [hYdef, hwdef]; simp only [map_mul]; noncomm_ring
        _ = 0 := by rw [← hb, ← map_mul, ← mul_assoc, hbf, zero_mul, map_zero]
    -- decompose `w` along the `e i`
    have hspan : op w ∈ Ideal.span (Set.range fun i => op (e i)) := hXL
    obtain ⟨s, hs0, hs⟩ := exists_finset_sum_mul_of_mem_span (e := fun i => op (e i))
      (fun i j hij => by
        apply unop_injective; simp [horth j i (Ne.symm hij)])
      (fun i => by apply unop_injective; simp [hidem i]) hspan
    have hs0' : ∀ i ∉ s, e i * w = 0 := fun i hi => by
      simpa using congrArg unop (hs0 i hi)
    have hs' : w = ∑ i ∈ s, e i * w := by simpa using congrArg unop hs
    set n : ℕ := s.sup id + 1 with hndef
    have hns : n ∉ s := by
      intro hmem
      have := Finset.le_sup (f := (id : ℕ → ℕ)) hmem
      simp only [id] at this
      omega
    have hn0 : q n 0 * ι w = 0 := by
      have h := ha (n - 1)
      rw [show n - 1 + 1 = n by omega, add_mul, ← map_mul, hs0' n hns, map_zero, add_zero] at h
      exact h
    have hj0 : ∀ j, q j 0 * ι w = 0 := fun j => by rw [← hqq j n 0, mul_assoc, hn0, mul_zero]
    have hei : ∀ i, e i * w = 0 := by
      intro i
      apply hι
      rw [map_mul, map_zero]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [← hqe 0]; exact hj0 0
      · have h := ha (i - 1)
        rw [show i - 1 + 1 = i by omega, add_mul, hj0 i, zero_add] at h
        exact h
    exact hw0 (by rw [hs']; simp [hei])
  -- Step 3: the contradiction.
  have hg0 : e 0 * g ≠ 0 := by
    intro hc
    refine he0 ?_
    calc e 0 = e 0 * (g * e 0) := by rw [hge 0, hidem 0]
      _ = 0 := by rw [← mul_assoc, hc, zero_mul]
  have hgf : e 0 * g * f = e 0 * g := by rw [mul_assoc, hstep2]
  obtain ⟨z, hz0, hzT⟩ := hfess (e 0 * g) (by rw [hgf]; exact hg0)
  rw [hgf] at hz0 hzT
  set v : R := z * (e 0 * g) with hvdef
  obtain ⟨F, hF, hFsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp Tj v).mp hzT
  -- each `F k` dies
  have hFk : ∀ k, F k = 0 := by
    intro k
    have hve : v * e (k + 1) = 0 := by
      rw [hvdef, mul_assoc, mul_assoc, hge, horth 0 (k + 1) (by omega), mul_zero]
    -- `F i * e (k+1) = 0` for `i ≠ k`, and `ι (F k * e (k+1)) = ι d * ι e (k+1)`
    have hYe : ∀ i, Y i * ι (e (k + 1)) = if i = k then ι (e (k + 1)) else 0 := by
      intro i
      rw [hYdef]
      simp only
      rw [mul_assoc, ← map_mul, hge, add_mul, ← hqe (k + 1), hqne _ _ _ _ (by omega), zero_add,
        hqe (k + 1), ← map_mul]
      by_cases hik : i = k
      · subst hik; rw [hidem, ite_eq_left rfl]
      · rw [horth _ _ (by omega), map_zero, ite_eq_right hik]
    have hFe : ∀ i, i ≠ k → F i * e (k + 1) = 0 := by
      intro i hik
      obtain ⟨d, -, hd⟩ := hF i
      apply hι
      rw [map_mul, hd, mul_assoc, hYe, ite_eq_right hik, mul_zero, map_zero]
    have hFk' : F k * e (k + 1) = 0 := by
      rw [← hve, ← hFsum, Finsupp.sum, Finset.sum_mul, Finset.sum_eq_single k]
      · intro i _ hik; exact hFe i hik
      · intro hk; rw [Finsupp.notMem_support_iff.mp hk, zero_mul]
    obtain ⟨d, -, hd⟩ := hF k
    have hde : ι d * ι (e (k + 1)) = 0 := by
      have := congrArg ι hFk'
      rw [map_mul, hd, map_zero, mul_assoc, hYe, ite_eq_left rfl] at this
      exact this
    apply hι
    rw [hd, map_zero, hYdef]
    simp only
    rw [← hqq (k + 1) (k + 1) 0, hqe (k + 1),
      show ι d * ((ι (e (k + 1)) * q (k + 1) 0 + ι (e (k + 1))) * ι g)
        = ι d * ι (e (k + 1)) * (q (k + 1) 0 + 1) * ι g by noncomm_ring, hde, zero_mul, zero_mul]
  refine hz0 ?_
  rw [← hFsum, Finsupp.sum]
  exact Finset.sum_eq_zero fun k _ => hFk k


/-- **Representing summands of `Q`**: for an idempotent `P ∈ Q = Qˡ_max(R)`, `R` left CS and left
nonsingular, there is an idempotent `e ∈ R` with `Qe = QP`, i.e. `eP = e` and `Pe = P`. -/
theorem exists_rep (hns : IsLeftNonsingular R) (hl : IsCSRing R) {P : Q} (hP : P * P = P) :
    ∃ e : R, e * e = e ∧ ι e * P = ι e ∧ P * ι e = P := by
  have hι : Function.Injective ι := MaxLeftQuotientRing.ofRing_injective
  let C : Ideal R :=
    { carrier := {r | ι r * P = ι r}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        have hx' : ι x * P = ι x := hx
        have hy' : ι y * P = ι y := hy
        change ι (x + y) * P = ι (x + y)
        rw [map_add, add_mul, hx', hy']
      smul_mem' := fun r x hx => by
        have hx' : ι x * P = ι x := hx
        change ι (r * x) * P = ι (r * x)
        rw [map_mul, mul_assoc, hx'] }
  obtain ⟨D, ⟨D', hcompl⟩, hess⟩ := hl C
  have h1 : (1 : R) ∈ D ⊔ D' := by rw [hcompl.sup_eq_top]; trivial
  obtain ⟨e, heD, e', he', hsum⟩ := Submodule.mem_sup.mp h1
  have hself : ∀ d ∈ D, d * e = d := by
    intro d hd
    have hd1 : d * e + d * e' = d := by rw [← mul_add, hsum, mul_one]
    have hmem : d - d * e ∈ D ⊓ D' := by
      refine ⟨D.sub_mem hd (D.smul_mem d heD), ?_⟩
      have : d - d * e = d * e' := (eq_sub_of_add_eq' hd1).symm
      rw [this]
      exact D'.smul_mem d he'
    rw [hcompl.inf_eq_bot] at hmem
    have hzero : d - d * e = 0 := by simpa using hmem
    exact (sub_eq_zero.mp hzero).symm
  have hee : e * e = e := hself e heD
  -- `K = {s | s e ∈ C}` is essential
  let K : Ideal R := Submodule.comap (LinearMap.mulRight R e) C
  have hmemK : ∀ s, s ∈ K ↔ s * e ∈ C := fun s => Iff.rfl
  have hK : IsEssential K := by
    refine isEssential_of_forall_exists_mul fun y hy => ?_
    rw [exists_congr fun _ => and_comm]
    by_cases hye : y * e = 0
    · refine ⟨1, (hmemK _).2 ?_, by rwa [one_mul]⟩
      rw [one_mul, hye]; exact C.zero_mem
    · have hsp : Ideal.span {y * e} ≤ D := by
        rw [Ideal.span_le, Set.singleton_subset_iff]; exact D.smul_mem y heD
      have hne : (Ideal.span {y * e} : Ideal R) ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]; exact hye
      obtain ⟨v, ⟨hvC, hvsp⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess.2 _ hsp hne)
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hvsp
      exact ⟨r, (hmemK _).2 (by rw [mul_assoc]; exact hvC),
        fun h => hv0 (by rw [← mul_assoc, h, zero_mul])⟩
  have h1 : ι e * (1 - P) = 0 := by
    refine MaxLeftQuotientRing.eq_zero_of_forall_ofRing_mul_eq_zero
      (isDenseLeftIdeal_of_isEssential hns hK) fun s hs => ?_
    have hs' : ι (s * e) * P = ι (s * e) := (hmemK s).1 hs
    rw [← mul_assoc, ← map_mul, mul_sub, mul_one, hs', sub_self]
  have he1 : ι e * P = ι e := by
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
  have h2 : P - P * ι e = 0 := by
    by_contra hne
    obtain ⟨d', b, hdb, hb0⟩ := MaxLeftQuotientRing.exists_ofRing_mul_eq_ne_zero hne
    have hbC : b ∈ C := by
      change ι b * P = ι b
      rw [← hdb, mul_assoc, sub_mul, mul_assoc, he1, hP]
    have hbe : b * e = b := hself b (hess.1 hbC)
    apply hb0
    apply hι
    rw [← hbe, map_mul, ← hdb, mul_assoc, sub_mul, mul_assoc, ← map_mul, hee, sub_self, mul_zero,
      map_zero]
  exact ⟨e, hee, he1, (sub_eq_zero.mp h2).symm⟩

/-- Left-handed: if `R` is left and right CS and left nonsingular,
then `Qˡ_max(R)` is Dedekind finite. -/
theorem isDedekindFiniteMonoid (hns : IsLeftNonsingular R) (hl : IsCSRing R)
    (hr : IsCSRing Rᵐᵒᵖ) : IsDedekindFiniteMonoid Q := by
  classical
  have hι : Function.Injective ι := MaxLeftQuotientRing.ofRing_injective
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hba
  set E : ℕ → ℕ → Q := matrixUnit b a with hEdef
  have hE : ∀ i j k l, E i j * E k l = if j = k then E i l else 0 := matrixUnit_mul hab
  have hEE : ∀ i j l, E i j * E j l = E i l := fun i j l => matrixUnit_mul_self hab i j l
  have hEne : ∀ i j k l, j ≠ k → E i j * E k l = 0 :=
    fun i j k l h => matrixUnit_mul_of_ne hab h i l
  set P : ℕ → Q := fun i => E i i with hPdef
  have hPP : ∀ i, P i * P i = P i := fun i => hEE i i i
  have hPo : ∀ i j, i ≠ j → P i * P j = 0 := fun i j h => hEne i i j j h
  set π : ℕ → Q := fun n => ∑ i ∈ Finset.range n, P i with hπdef
  have hπP : ∀ n, π n * P n = 0 := fun n => by
    simp only [hπdef, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i hi => hPo i n (by simp at hi; omega)
  have hPπ : ∀ n, P n * π n = 0 := fun n => by
    simp only [hπdef, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi => hPo n i (by simp at hi; omega)
  have hπS : ∀ n, π (n + 1) = π n + P n := fun n => Finset.sum_range_succ _ _
  let rep : Q → R := fun c =>
    if h : c * c = c then Classical.choose (exists_rep hns hl h) else 0
  have hrep : ∀ c : Q, c * c = c →
      rep c * rep c = rep c ∧ ι (rep c) * c = ι (rep c) ∧ c * ι (rep c) = c := fun c hc => by
    simp only [rep, dite_eq_left hc]
    exact Classical.choose_spec (exists_rep hns hl hc)
  let s : ℕ → R := fun n =>
    Nat.rec (motive := fun _ => R) 0 (fun m sm => sm + (1 - sm) * rep (P m * (1 - ι sm))) n
  have hs0 : s 0 = 0 := rfl
  set c : ℕ → Q := fun n => P n * (1 - ι (s n)) with hcdef
  set e : ℕ → R := fun n => (1 - s n) * rep (c n) with hedef
  have hsS : ∀ n, s (n + 1) = s n + e n := fun n => rfl
  -- the one-step facts, given the invariant at `n`
  have key : ∀ n, s n * s n = s n → ι (s n) * π n = ι (s n) →
      ι (s n) * P n = 0 ∧ c n * c n = c n ∧ c n * ι (s n) = 0 ∧ P n * c n = c n ∧
      e n * e n = e n ∧ s n * e n = 0 ∧ e n * s n = 0 ∧ ι (e n) * c n = ι (e n) ∧
      c n * ι (e n) = c n ∧ c n * P n = P n := by
    intro n h1 h2
    have hss : ι (s n) * ι (s n) = ι (s n) := by rw [← map_mul, h1]
    have F1 : ι (s n) * P n = 0 := by rw [← h2, mul_assoc, hπP, mul_zero]
    have hsP : (1 - ι (s n)) * P n = P n := by rw [sub_mul, one_mul, F1, sub_zero]
    have F2 : c n * c n = c n := by
      simp only [hcdef]
      rw [show P n * (1 - ι (s n)) * (P n * (1 - ι (s n)))
          = P n * ((1 - ι (s n)) * P n) * (1 - ι (s n)) by noncomm_ring, hsP, hPP]
    have F8 : c n * ι (s n) = 0 := by
      simp only [hcdef]
      rw [mul_assoc, sub_mul, one_mul, hss, sub_self, mul_zero]
    obtain ⟨hrr, hrc, hcr⟩ := hrep (c n) F2
    obtain ⟨r, hr⟩ : ∃ r, r = rep (c n) := ⟨_, rfl⟩
    rw [← hr] at hrr hrc hcr
    have hen : e n = (1 - s n) * r := by rw [hr]
    have hrs : r * s n = 0 := by
      apply hι
      rw [map_mul, ← hrc, mul_assoc, F8, mul_zero, map_zero]
    have F3 : e n * e n = e n := by
      rw [hen, show (1 - s n) * r * ((1 - s n) * r) = (1 - s n) * (r * r) - (1 - s n) * (r * s n) * r
        by noncomm_ring, hrs, hrr]
      simp
    have F4 : s n * e n = 0 := by
      rw [hen, ← mul_assoc, mul_sub, mul_one, h1, sub_self, zero_mul]
    have F5 : e n * s n = 0 := by
      rw [hen, mul_assoc, hrs, mul_zero]
    have F6 : ι (e n) * c n = ι (e n) := by
      rw [hen, map_mul, mul_assoc, hrc]
    have hc1 : c n * (1 - ι (s n)) = c n := by rw [mul_sub, mul_one, F8, sub_zero]
    have F7 : c n * ι (e n) = c n := by
      rw [hen, map_mul, map_sub, map_one, ← mul_assoc, hc1, hcr]
    have F9 : P n * c n = c n := by simp only [hcdef]; rw [← mul_assoc, hPP]
    have F10 : c n * P n = P n := by simp only [hcdef]; rw [mul_assoc, hsP, hPP]
    exact ⟨F1, F2, F8, F9, F3, F4, F5, F6, F7, F10⟩
  have inv : ∀ n, s n * s n = s n ∧ ι (s n) * π n = ι (s n) ∧ π n * ι (s n) = π n := by
    intro n
    induction n with
    | zero => simp [hs0, hπdef]
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨F1, F2, F8, F9, F3, F4, F5, F6, F7, F10⟩ := key n h1 h2
      have hsP' : (1 - ι (s n)) * P n = P n := by rw [sub_mul, one_mul, F1, sub_zero]
      have hcπ : c n * π (n + 1) = c n := by
        rw [hπS]
        simp only [hcdef]
        rw [mul_add, mul_assoc, sub_mul, one_mul, h2, mul_assoc, hsP', hPP, mul_sub, hPπ]
        noncomm_ring
      have hPdec : P n = c n + P n * ι (s n) := by simp only [hcdef]; noncomm_ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hsS, mul_add, add_mul, add_mul, h1, F4, F5, F3, add_zero, zero_add]
      · rw [hsS, map_add, add_mul, ← F6, mul_assoc (ι (e n)), hcπ, hπS, mul_add, h2, F1, add_zero]
      · rw [hsS, map_add, hπS, mul_add, add_mul, add_mul, h3]
        have hπe : π n * ι (e n) = 0 := by
          rw [← h3, mul_assoc, ← map_mul, F4, map_zero, mul_zero]
        have hPe : P n * ι (e n) = c n := by
          rw [hPdec, add_mul, F7, mul_assoc, ← map_mul, F4, map_zero, mul_zero, add_zero]
        rw [hπe, hPe, zero_add]
        conv_rhs => rw [hPdec]
        abel
  have keyn : ∀ n, _ := fun n => key n (inv n).1 (inv n).2.1
  -- the `e n` are orthogonal
  have hsei : ∀ n i, i < n → s n * e i = e i ∧ e i * s n = e i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      obtain ⟨F1, F2, F8, F9, F3, F4, F5, F6, F7, F10⟩ := keyn n
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · obtain ⟨h1, h2⟩ := ih i hi
        have hni : e n * e i = 0 := by rw [← h1, ← mul_assoc, F5, zero_mul]
        have hin : e i * e n = 0 := by rw [← h2, mul_assoc, F4, mul_zero]
        rw [hsS, add_mul, mul_add, h1, h2, hni, hin, add_zero]
        exact ⟨rfl, rfl⟩
      · rw [hsS, add_mul, mul_add, F4, F5, F3, zero_add]
        exact ⟨rfl, rfl⟩
  have horth : ∀ i j, i ≠ j → e i * e j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · rw [← (hsei j i h).2, mul_assoc, (keyn j).2.2.2.2.2.1, mul_zero]
    · rw [← (hsei i j h).1, ← mul_assoc, (keyn i).2.2.2.2.2.2.1, zero_mul]
  -- matrix units in `Q` with diagonal `e i`
  set x : ℕ → Q := fun i => ι (e i) * P i with hxdef
  set y : ℕ → Q := fun i => c i * ι (e i) with hydef
  have hyx : ∀ j k, y j * x k = if j = k then P j else 0 := by
    intro j k
    simp only [hxdef, hydef]
    by_cases hjk : j = k
    · subst hjk
      obtain ⟨F1, F2, F8, F9, F3, F4, F5, F6, F7, F10⟩ := keyn j
      rw [ite_eq_left rfl, show c j * ι (e j) * (ι (e j) * P j) = c j * ι (e j * e j) * P j by
        rw [(map_mul ι (e j) (e j) : ι (e j * e j) = ι (e j) * ι (e j))]; simp only [mul_assoc], F3, F7, F10]
    · rw [ite_eq_right hjk, show c j * ι (e j) * (ι (e k) * P k) = c j * ι (e j * e k) * P k by
        rw [(map_mul ι (e j) (e k) : ι (e j * e k) = ι (e j) * ι (e k))]; simp only [mul_assoc], horth j k hjk, map_zero, mul_zero, zero_mul]
  set q : ℕ → ℕ → Q := fun i j => x i * E i j * y j with hqdef
  have hq : ∀ i j k l, q i j * q k l = if j = k then q i l else 0 := by
    intro i j k l
    simp only [hqdef]
    rw [show x i * E i j * y j * (x k * E k l * y l) = x i * E i j * (y j * x k) * E k l * y l by
      noncomm_ring, hyx]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, ite_eq_left rfl, hPdef]
      simp only
      rw [mul_assoc (x i * E i j), hEE j j l, mul_assoc (x i), hEE i j l]
    · rw [ite_eq_right hjk, ite_eq_right hjk, mul_zero, zero_mul, zero_mul]
  have hqe : ∀ i, q i i = ι (e i) := by
    intro i
    obtain ⟨F1, F2, F8, F9, F3, F4, F5, F6, F7, F10⟩ := keyn i
    simp only [hqdef, hxdef, hydef]
    rw [show ι (e i) * P i * E i i * (c i * ι (e i)) = ι (e i) * (P i * P i * c i) * ι (e i) by
      simp only [hPdef]; noncomm_ring, hPP, F9, F6, ← map_mul, F3]
  have he0 : e 0 ≠ 0 := by
    intro h0
    have := hyx 0 0
    rw [ite_eq_left rfl, hxdef] at this
    simp only [h0, map_zero, zero_mul, mul_zero] at this
    exact matrixUnit_ne_zero hab hba 0 0 this.symm
  exact no_family hl hr e (fun i => (keyn i).2.2.2.2.1) horth he0 q hq hqe

/-- **Left-handed core of T_100538**: a left and right CS, left nonsingular ring is stably finite. -/
theorem isStablyFiniteRing (hns : IsLeftNonsingular R) (hl : IsCSRing R)
    (hr : IsCSRing Rᵐᵒᵖ) : IsStablyFiniteRing R := by
  have hdf := isDedekindFiniteMonoid hns hl hr
  have hsr : IsStableRange1 Q := isStableRange1_of_quotient_jacobson
    (isStableRange1_of_isUnitRegular
      (UtumiUnitRegular.isUnitRegular_quotient_jacobson (MaxLeftQuotientRing.injective hns) hdf))
  have hsf : IsStablyFiniteRing Q := Vaserstein.isStablyFiniteRing_of_isStableRange1 hsr
  refine ⟨fun n => ?_⟩
  exact IsDedekindFiniteMonoid.of_injective
    ((MaxLeftQuotientRing.ofRing : R →+* Q).mapMatrix : Matrix (Fin n) (Fin n) R →+* _).toMonoidHom
    (fun A B h => by
      ext i j
      exact MaxLeftQuotientRing.ofRing_injective (congrFun (congrFun h i) j))

end MaxQuotUtumi

variable {R : Type u} [Ring R]

/-- Mirror of `T_100538` (side codes `1 ∧ 2 ⟹ 0`): *CS on both sides ∧ left nonsingular ⟹ stably
finite*. -/
theorem T_100538_mirror : P_110.left R ∧ P_110.right R ∧ P_73.left R → P_42 R :=
  fun ⟨hl, hr, hns⟩ =>
    MaxQuotUtumi.isStablyFiniteRing hns (isCSRing_of_P_110 hl) (isCSRing_of_P_110 (R := Rᵐᵒᵖ) hr)

/-- **T_100538** (side codes `1 ∧ 3 ⟹ 0`): *CS on both sides ∧ right nonsingular ⟹ stably
finite*. -/
@[dart_ring_theorem]
theorem T_100538 : P_110.left R ∧ P_110.right R ∧ P_73.right R → P_42 R := fun ⟨hl, hr, hns⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_42).mpr
    (T_100538_mirror (R := Rᵐᵒᵖ) ⟨hr, (RingProperty.left_iff_right_op R).mp hl, hns⟩)

end DartLean
