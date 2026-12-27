module

public import DartLean.Slop.Localization.HereditaryOre
public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_158.Def

@[expose] public section

namespace DartLean

universe u

namespace HereditaryACCP

/-! # Left hereditary rings and ACC on principal left ideals

Shared theory for `T_100785` (left hereditary ∧ finite right uniform dimension ⟹ left ACCP) and
`T_100786` (left hereditary ∧ orthogonally finite ∧ IC ⟹ left ACCP).

Let `R a₀ ≤ R a₁ ≤ ⋯` be a chain of principal left ideals that does not stop, with union `L`.
If `R` is left hereditary, `L` is projective, so it has a dual basis `s : L → (L →₀ R)`.
Write `Eₙ = {φ(aₙ) : φ ∈ Hom_R(L, R)}`, a right ideal of `R`.

* **Mittag-Leffler** (`exists_tower_of_chain`): the support of `s(aₙ)` lies in some `R a_M`, and
  this makes `Eₙ = τₙ R` principal, with an explicit `τₙ`.
* **Small's theorem** (`isRightBaerRing_of_isLeftRickartRing`, already in `Rickart.lean`):
  left hereditary ∧ orthogonally finite ⟹ right Rickart, so `r(τₙ) = (1 - vₙ) R` with `vₙ`
  idempotent and `Eₙ ≅ vₙ R`.
* **Split surjections**: restriction `Eₙ₊₁ ↠ Eₙ` (left multiplication by `cₙ`, where
  `aₙ = cₙ aₙ₊₁`) splits. In idempotent terms there are `wₙ ∈ vₙ R vₙ₊₁` and
  `zₙ ∈ vₙ₊₁ R vₙ` with `wₙ zₙ = vₙ`, so `uₙ = zₙ wₙ ≤ vₙ₊₁` is an idempotent equivalent to `vₙ`
  (`Tower`).
* **Bergman–Cohn** (G. M. Bergman and P. M. Cohn, *The centres of 2-firs and hereditary rings*,
  Proc. London Math. Soc. (3) 23 (1971) 83–98, Lemma 1.1, done with the dual basis): if
  `uₙ = vₙ₊₁` for all large `n`, some `R a_N` is dense in `L`, so `L` is finitely generated and the
  chain stops. Hence `vₙ₊₁ - uₙ ≠ 0` infinitely often.

Two endings:

* `false_of_tower_of_hasFiniteUniformDimension`: transporting orthogonal families along
  `p ↦ zₙ p wₙ` and adding `vₙ₊₁ - uₙ` gives orthogonal families of nonzero idempotents of every
  finite size, against finite right uniform dimension.
* `false_of_tower_of_regUReg`: under internal cancellation every regular element is unit-regular
  (Khurana–Lam), so `uₙ = Uₙ vₙ Uₙ⁻¹` for a unit `Uₙ`. Conjugating back gives an increasing chain
  of idempotents `ωₙ` whose differences are an infinite orthogonal family of nonzero idempotents.
-/

variable {R : Type u} [Ring R]

/-! ## The idempotent tower -/

/-- The idempotent data extracted from a non-stopping principal chain: `vₙ` idempotent,
`wₙ ∈ vₙ R vₙ₊₁`, `zₙ ∈ vₙ₊₁ R vₙ`, `wₙ zₙ = vₙ`. -/
def Tower (v w z : ℕ → R) : Prop :=
  ∀ n, IsIdempotentElem (v n) ∧ v n * w n = w n ∧ w n * v (n + 1) = w n ∧
    v (n + 1) * z n = z n ∧ z n * v n = z n ∧ w n * z n = v n

/-- **The algebraic core.** Abstract "dual data" for a chain `aₙ = cₙ aₙ₊₁`: a type `Φ` of
functionals with values `ev φ n = φ(aₙ)`, such that the values at `n` are exactly `τₙ R`, and no
`aₙ` is dense. Over a right Rickart ring this yields a `Tower` with `zₙ wₙ ≠ vₙ₊₁` infinitely
often. -/
theorem exists_tower {Φ : Type*} (ev : Φ → ℕ → R) (c τ : ℕ → R)
    (hc : ∀ φ n, ev φ n = c n * ev φ (n + 1))
    (ha : ∀ φ n, ∃ r, ev φ n = τ n * r)
    (hb : ∀ n r, ∃ φ, ev φ n = τ n * r)
    (hd : ∀ N, (∀ φ, ev φ N = 0 → ∀ m, N ≤ m → ev φ m = 0) → False)
    (hRR : IsRightRickartRing R) :
    ∃ v w z : ℕ → R, Tower v w z ∧ ∀ N, ∃ n, N ≤ n ∧ z n * w n ≠ v (n + 1) := by
  choose k hk using fun n => hRR (τ n)
  set v : ℕ → R := fun n => 1 - k n with hvdef
  have hvidem : ∀ n, IsIdempotentElem (v n) := fun n => (hk n).1.one_sub
  have hτ0 : ∀ n x, τ n * x = 0 ↔ v n * x = 0 := by
    intro n x
    rw [(hk n).2 x]
    simp only [hvdef, sub_mul, one_mul, sub_eq_zero, eq_comm]
  have hτv : ∀ n, τ n * v n = τ n := by
    intro n
    have : τ n * k n = 0 := ((hk n).2 (k n)).2 (hk n).1.eq
    simp [hvdef, mul_sub, this]
  have hw' : ∀ n, ∃ w', c n * τ (n + 1) = τ n * w' := by
    intro n
    obtain ⟨φ, hφ⟩ := hb (n + 1) 1
    obtain ⟨r, hr⟩ := ha φ n
    exact ⟨r, by rw [← hr, hc φ n, hφ, mul_one]⟩
  have hz' : ∀ n, ∃ z', τ n = c n * τ (n + 1) * z' := by
    intro n
    obtain ⟨φ, hφ⟩ := hb n 1
    obtain ⟨r, hr⟩ := ha φ (n + 1)
    exact ⟨r, by rw [mul_assoc, ← hr, ← hc φ n, hφ, mul_one]⟩
  choose w' hw' using hw'
  choose z' hz' using hz'
  set w : ℕ → R := fun n => v n * w' n * v (n + 1) with hwdef
  set z : ℕ → R := fun n => v (n + 1) * z' n * v n with hzdef
  have hvw : ∀ n, v n * w n = w n := fun n => by
    simp only [hwdef, ← mul_assoc, (hvidem n).eq]
  have hwv : ∀ n, w n * v (n + 1) = w n := fun n => by
    simp only [hwdef, mul_assoc, (hvidem (n + 1)).eq]
  have hvz : ∀ n, v (n + 1) * z n = z n := fun n => by
    simp only [hzdef, ← mul_assoc, (hvidem (n + 1)).eq]
  have hzv : ∀ n, z n * v n = z n := fun n => by
    simp only [hzdef, mul_assoc, (hvidem n).eq]
  have hτw : ∀ n, τ n * w n = c n * τ (n + 1) := by
    intro n
    calc τ n * w n = τ n * v n * w' n * v (n + 1) := by simp only [hwdef, mul_assoc]
      _ = c n * (τ (n + 1) * v (n + 1)) := by rw [hτv, ← hw' n, mul_assoc]
      _ = c n * τ (n + 1) := by rw [hτv]
  have hwz : ∀ n, w n * z n = v n := by
    intro n
    have h1 : τ n * (w n * z n - v n) = 0 := by
      calc τ n * (w n * z n - v n) = (τ n * w n) * z n - τ n * v n := by noncomm_ring
        _ = c n * (τ (n + 1) * v (n + 1)) * z' n * v n - τ n := by
          rw [hτw, hτv]; simp only [hzdef, mul_assoc]
        _ = 0 := by rw [hτv, ← hz' n, hτv, sub_self]
    have h2 := (hτ0 n _).1 h1
    rw [mul_sub, ← mul_assoc, hvw, (hvidem n).eq, sub_eq_zero] at h2
    exact h2
  refine ⟨v, w, z, fun n => ⟨hvidem n, hvw n, hwv n, hvz n, hzv n, hwz n⟩, ?_⟩
  intro N
  by_contra hcon
  push Not at hcon
  refine hd N fun φ hφ m hm => ?_
  induction m, hm using Nat.le_induction with
  | base => exact hφ
  | succ m hm ih =>
    obtain ⟨r, hr⟩ := ha φ (m + 1)
    have h1 : τ m * (w m * r) = 0 := by
      rw [← mul_assoc, hτw, mul_assoc, ← hr, ← hc, ih]
    have h2 : w m * r = 0 := by
      have := (hτ0 m _).1 h1
      rwa [← mul_assoc, hvw] at this
    have h3 : v (m + 1) * r = 0 := by
      rw [← hcon m hm, mul_assoc, h2, mul_zero]
    rw [hr, ← hτv (m + 1), mul_assoc, h3, mul_zero]

/-! ## From a non-stopping principal chain to the tower -/

/-- **Mittag-Leffler + Bergman–Cohn.** A non-stopping increasing chain of principal left ideals
`R aₙ` with projective union, over a right Rickart ring, gives a `Tower` with `zₙ wₙ ≠ vₙ₊₁`
infinitely often. -/
theorem exists_tower_of_chain (a : ℕ → R)
    (hmono : Monotone fun n => (Ideal.span {a n} : Ideal R))
    (hproj : Module.Projective R (⨆ n, Ideal.span {a n} : Ideal R))
    (hstrict : ∀ n, ∃ m, n ≤ m ∧ ¬ Ideal.span {a m} ≤ (Ideal.span {a n} : Ideal R))
    (hRR : IsRightRickartRing R) :
    ∃ v w z : ℕ → R, Tower v w z ∧ ∀ N, ∃ n, N ≤ n ∧ z n * w n ≠ v (n + 1) := by
  set L : Ideal R := ⨆ n, Ideal.span {a n} with hL
  have hmemL : ∀ n, a n ∈ L := fun n =>
    Submodule.mem_iSup_of_mem n (Ideal.mem_span_singleton_self _)
  have hdir : ∀ x : R, x ∈ L → ∃ n, x ∈ (Ideal.span {a n} : Ideal R) := fun x hx =>
    (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 hx
  let A : ℕ → L := fun n => ⟨a n, hmemL n⟩
  obtain ⟨s, hs⟩ := hproj.out
  have hexp : ∀ p : L, (p : R) = (s p).sum fun x r => r * (x : R) := by
    intro p
    have h := congrArg L.subtype (hs p)
    rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply] at h
    exact h.symm
  have hbound : ∀ p : L, ∃ M, ∀ x ∈ (s p).support, (x : R) ∈ (Ideal.span {a M} : Ideal R) := by
    intro p
    choose k hk using fun x : L => hdir x x.property
    exact ⟨(s p).support.sup k, fun x hx => hmono (Finset.le_sup hx) (hk x)⟩
  -- the chain factors `aₙ = cₙ aₙ₊₁`
  have hcex : ∀ n, ∃ c, c * a (n + 1) = a n := fun n =>
    Ideal.mem_span_singleton'.1 (hmono (Nat.le_succ n) (Ideal.mem_span_singleton_self _))
  choose c hc using hcex
  -- Mittag-Leffler: a level `M n` containing the support of `s (A n)`
  choose M hM using fun n => hbound (A n)
  have hρex : ∀ n (x : L), ∃ ρ : R, (x : R) ∈ (Ideal.span {a (M n)} : Ideal R) →
      ρ * a (M n) = x := by
    intro n x
    by_cases hx : (x : R) ∈ (Ideal.span {a (M n)} : Ideal R)
    · obtain ⟨ρ, hρ⟩ := Ideal.mem_span_singleton'.1 hx
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose ρ hρ using hρex
  set τ : ℕ → R := fun n => (s (A n)).sum fun x r => r * ρ n x with hτdef
  have hAτ : ∀ n, A n = τ n • A (M n) := by
    intro n
    apply Subtype.ext
    change a n = τ n * a (M n)
    have h := hexp (A n)
    change a n = _ at h
    rw [h, hτdef, Finsupp.sum_mul]
    refine Finsupp.sum_congr fun x hx => ?_
    rw [mul_assoc, hρ n x (hM n x hx)]
  let ev : (L →ₗ[R] R) → ℕ → R := fun φ n => φ (A n)
  have hcA : ∀ n, A n = c n • A (n + 1) := fun n => Subtype.ext (hc n).symm
  refine exists_tower ev c τ (fun φ n => ?_) (fun φ n => ?_) (fun n r => ?_) (fun N H => ?_) hRR
  · change φ (A n) = c n * φ (A (n + 1))
    rw [hcA n, map_smul, smul_eq_mul]
  · refine ⟨φ (A (M n)), ?_⟩
    change φ (A n) = _
    rw [hAτ n, map_smul, smul_eq_mul]
  · refine ⟨Finsupp.linearCombination R (fun x => ρ n x * r) ∘ₗ s, ?_⟩
    change Finsupp.linearCombination R (fun x => ρ n x * r) (s (A n)) = τ n * r
    rw [Finsupp.linearCombination_apply, hτdef, Finsupp.sum_mul]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [smul_eq_mul, mul_assoc]
  · -- density of `R a_N` forces `L ≤ R a_K`
    have hzero : ∀ φ : L →ₗ[R] R, φ (A N) = 0 → ∀ p : L, φ p = 0 := by
      intro φ hφ p
      obtain ⟨m, hm⟩ := hdir p p.property
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hmono (le_max_left m N) hm)
      have hp : p = r • A (max m N) := Subtype.ext hr.symm
      have h0 : φ (A (max m N)) = 0 := H φ hφ _ (le_max_right m N)
      rw [hp, map_smul, h0, smul_zero]
    have hsupp : ∀ p : L, (s p).support ⊆ (s (A N)).support := by
      intro p x hx
      by_contra hxN
      have h0 := hzero (FunLike.evalLinearMap R (L →₀ R) x ∘ₗ s)
        (by simpa using Finsupp.notMem_support_iff.1 hxN) p
      exact (Finsupp.mem_support_iff.1 hx) (by simpa using h0)
    obtain ⟨K, hK⟩ := hbound (A N)
    have hall : ∀ p : L, (p : R) ∈ (Ideal.span {a K} : Ideal R) := by
      intro p
      rw [hexp p]
      exact Submodule.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ (hK x (hsupp p hx))
    obtain ⟨m, -, hm⟩ := hstrict K
    exact hm ((Ideal.span_singleton_le_iff_mem _).2 (hall (A m)))

/-- **The reduction.** A left hereditary, orthogonally finite ring in which no `Tower` has
`zₙ wₙ ≠ vₙ₊₁` infinitely often has ACC on principal left ideals. -/
theorem p88_left_of_tower (h70 : P_70.left R) (horth : OrthogonallyFinite R)
    (hkill : ∀ v w z : ℕ → R, Tower v w z → (∀ N, ∃ n, N ≤ n ∧ z n * w n ≠ v (n + 1)) →
      False) : P_88.left R := by
  have hRR : IsRightRickartRing R :=
    (isRightBaerRing_of_isLeftRickartRing
      (isLeftRickartRing_of_projective_span_singleton fun _ => h70 _) horth).isRightRickartRing
  change WellFoundedGT {I : Ideal R // I.IsPrincipal}
  refine wellFoundedGT_iff_monotone_chain_condition'.2 fun f => ?_
  by_contra hcon
  push Not at hcon
  choose a ha using fun n => (f n).property.principal
  have hspan : ∀ n, (Ideal.span {a n} : Ideal R) = (f n).val := fun n => (ha n).symm
  have hmono : Monotone fun n => (Ideal.span {a n} : Ideal R) := fun m n hmn => by
    simp only [hspan]
    exact f.monotone hmn
  have hstrict : ∀ n, ∃ m, n ≤ m ∧ ¬ Ideal.span {a m} ≤ (Ideal.span {a n} : Ideal R) := by
    intro n
    obtain ⟨m, hnm, hlt⟩ := hcon n
    exact ⟨m, hnm, by rw [hspan, hspan]; exact not_le_of_gt hlt⟩
  obtain ⟨v, w, z, hT, hinf⟩ := exists_tower_of_chain a hmono (h70 _) hstrict hRR
  exact hkill v w z hT hinf

/-! ## Ending 1: finite right uniform dimension -/

/-- A list of pairwise orthogonal nonzero idempotents, all below `b`. -/
def OrthList (l : List R) (b : R) : Prop :=
  (∀ x ∈ l, IsIdempotentElem x ∧ x ≠ 0 ∧ x * b = x ∧ b * x = x) ∧
    l.Pairwise fun x y => x * y = 0 ∧ y * x = 0

/-- One step up the tower: `p ↦ zₙ p wₙ` carries an orthogonal list below `vₙ` to one below
`vₙ₊₁`, and `vₙ₊₁ - zₙ wₙ` may be added. -/
theorem OrthList.step {v w z : ℕ → R} (hT : Tower v w z) {n : ℕ} {l : List R}
    (hl : OrthList l (v n)) :
    OrthList (l.map fun p => z n * p * w n) (v (n + 1)) ∧
      (v (n + 1) - z n * w n ≠ 0 →
        OrthList ((v (n + 1) - z n * w n) :: l.map fun p => z n * p * w n) (v (n + 1))) := by
  obtain ⟨-, hvw, hwv, hvz, hzv, hwz⟩ := hT n
  have hmap : OrthList (l.map fun p => z n * p * w n) (v (n + 1)) := by
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hpi, hp0, hpv, hvp⟩ := hl.1 p hp
      refine ⟨?_, ?_, ?_, ?_⟩
      · change z n * p * w n * (z n * p * w n) = z n * p * w n
        calc z n * p * w n * (z n * p * w n) = z n * (p * (w n * z n) * p) * w n := by
              noncomm_ring
          _ = z n * p * w n := by rw [hwz, hpv, hpi.eq]
      · intro h0
        apply hp0
        calc p = v n * p * v n := by rw [hvp, hpv]
          _ = w n * (z n * p * w n) * z n := by rw [← hwz]; noncomm_ring
          _ = 0 := by rw [h0, mul_zero, zero_mul]
      · rw [mul_assoc, hwv]
      · rw [← mul_assoc, ← mul_assoc, hvz]
    · refine List.pairwise_map.2 (hl.2.imp_of_mem fun {p q} hp hq hpq => ?_)
      obtain ⟨-, -, hpv, -⟩ := hl.1 p hp
      obtain ⟨-, -, hqv, -⟩ := hl.1 q hq
      refine ⟨?_, ?_⟩
      · calc z n * p * w n * (z n * q * w n) = z n * (p * (w n * z n) * q) * w n := by
              noncomm_ring
          _ = 0 := by rw [hwz, hpv, hpq.1, mul_zero, zero_mul]
      · calc z n * q * w n * (z n * p * w n) = z n * (q * (w n * z n) * p) * w n := by
              noncomm_ring
          _ = 0 := by rw [hwz, hqv, hpq.2, mul_zero, zero_mul]
  refine ⟨hmap, fun hk => ⟨fun x hx => ?_, ?_⟩⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨?_, hk, ?_, ?_⟩
      · change (v (n + 1) - z n * w n) * (v (n + 1) - z n * w n) = v (n + 1) - z n * w n
        have hv := (hT (n + 1)).1.eq
        calc (v (n + 1) - z n * w n) * (v (n + 1) - z n * w n)
            = v (n + 1) * v (n + 1) - (v (n + 1) * z n) * w n - z n * (w n * v (n + 1))
              + z n * (w n * z n) * w n := by noncomm_ring
          _ = v (n + 1) - z n * w n := by
              rw [hv, hvz, hwv, hwz, hzv]; abel
      · rw [sub_mul, (hT (n + 1)).1.eq, mul_assoc, hwv]
      · rw [mul_sub, (hT (n + 1)).1.eq, ← mul_assoc, hvz]
    · exact hmap.1 x hx
  · refine List.Pairwise.cons (fun y hy => ?_) hmap.2
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    obtain ⟨-, -, hpv, hvp⟩ := hl.1 p hp
    refine ⟨?_, ?_⟩
    · calc (v (n + 1) - z n * w n) * (z n * p * w n)
          = (v (n + 1) * z n) * p * w n - z n * ((w n * z n) * p) * w n := by noncomm_ring
        _ = 0 := by rw [hvz, hwz, hvp, sub_self]
    · calc z n * p * w n * (v (n + 1) - z n * w n)
          = z n * p * (w n * v (n + 1)) - z n * (p * (w n * z n)) * w n := by noncomm_ring
        _ = 0 := by rw [hwv, hwz, hpv]; noncomm_ring

/-- A `Tower` with `zₙ wₙ ≠ vₙ₊₁` infinitely often carries orthogonal lists of nonzero idempotents
of every length. -/
theorem exists_orthList {v w z : ℕ → R} (hT : Tower v w z)
    (hinf : ∀ N, ∃ n, N ≤ n ∧ z n * w n ≠ v (n + 1)) (m : ℕ) :
    ∃ n, ∃ l : List R, OrthList l (v n) ∧ m ≤ l.length := by
  induction m with
  | zero => exact ⟨0, [], ⟨by simp, List.Pairwise.nil⟩, le_rfl⟩
  | succ m ih =>
    obtain ⟨n, l, hl, hlen⟩ := ih
    obtain ⟨n', hnn', hne⟩ := hinf n
    -- transport `l` from level `n` to level `n'`
    have htrans : ∀ k, n ≤ k → ∃ l' : List R, OrthList l' (v k) ∧ m ≤ l'.length := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact ⟨l, hl, hlen⟩
      | succ k _ ih =>
        obtain ⟨l', hl', hlen'⟩ := ih
        exact ⟨_, (hl'.step hT).1, by simpa using hlen'⟩
    obtain ⟨l', hl', hlen'⟩ := htrans n' hnn'
    refine ⟨n' + 1, _, ((hl'.step hT).2 (sub_ne_zero.2 hne.symm)), ?_⟩
    simp only [List.length_cons, List.length_map]
    omega

/-- An orthogonal list in `R` gives an independent chain of that length of left ideals of
`Rᵐᵒᵖ` (i.e. right ideals `x R` of `R`). -/
theorem OrthList.hasIndepChain {b : R} :
    ∀ {l : List R}, OrthList l b → ∀ A : Submodule Rᵐᵒᵖ Rᵐᵒᵖ,
      (∀ x ∈ l, MulOpposite.op x ∈ A) → HasIndepChain l.length A
  | [], _, _, _ => trivial
  | x :: t, hl, A, hA => by
    obtain ⟨hxi, hx0, -, -⟩ := hl.1 x (List.mem_cons_self ..)
    have ht : OrthList t b :=
      ⟨fun y hy => hl.1 y (List.mem_cons_of_mem _ hy), (List.pairwise_cons.1 hl.2).2⟩
    have hxt : ∀ y ∈ t, x * y = 0 ∧ y * x = 0 := (List.pairwise_cons.1 hl.2).1
    set W : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := Submodule.span Rᵐᵒᵖ (MulOpposite.op '' {y | y ∈ t})
    refine ⟨Submodule.span Rᵐᵒᵖ {MulOpposite.op x}, W, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Ne, Submodule.span_singleton_eq_bot]
      exact fun h => hx0 (MulOpposite.op_eq_zero_iff x |>.1 h)
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 (hA x (List.mem_cons_self ..))
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hA y (List.mem_cons_of_mem _ hy)
    · rw [Submodule.disjoint_def]
      intro y hy1 hy2
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy1
      have hfix : r • MulOpposite.op x * MulOpposite.op x = r • MulOpposite.op x := by
        rw [smul_eq_mul, mul_assoc, ← MulOpposite.op_mul, hxi.eq]
      have hkill : ∀ y ∈ W, y * MulOpposite.op x = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨y, hy, rfl⟩ := hy
          rw [← MulOpposite.op_mul, (hxt y hy).1, MulOpposite.op_zero]
        | zero => rw [zero_mul]
        | add y y' _ _ h h' => rw [add_mul, h, h', add_zero]
        | smul r y _ h => rw [smul_eq_mul, mul_assoc, h, mul_zero]
      rw [← hfix, hkill _ hy2]
    · exact OrthList.hasIndepChain ht W fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩

/-- **Ending 1.** Finite right uniform dimension kills every `Tower` with `zₙ wₙ ≠ vₙ₊₁`
infinitely often. -/
theorem false_of_tower_of_hasFiniteUniformDimension
    (hU : HasFiniteUniformDimension Rᵐᵒᵖ Rᵐᵒᵖ) {v w z : ℕ → R} (hT : Tower v w z)
    (hinf : ∀ N, ∃ n, N ≤ n ∧ z n * w n ≠ v (n + 1)) : False := by
  obtain ⟨n, l, hl, hlen⟩ := exists_orthList hT hinf ((udim Rᵐᵒᵖ Rᵐᵒᵖ).toNat + 1)
  have h := (hasIndepChain_le_udim (hl.hasIndepChain ⊤ fun _ _ => Submodule.mem_top)).trans
    (udim_eq_toNat hU).le
  norm_cast at h
  omega

/-! ## Ending 2: internal cancellation -/

/-- Internal cancellation makes every regular element unit-regular (Khurana–Lam), read in `R`
itself. -/
theorem regUReg_of_ic (h : P158.IC R) : P158.RegUReg R := by
  have h1 : P158.RegUReg (Module.End R R) := P158.ICMod.regUReg_end h
  have h2 : P158.RegUReg Rᵐᵒᵖ :=
    P158.RegUReg.of_mulEquiv (RingEquiv.moduleEndSelf R).symm.toMulEquiv h1
  exact P158.RegUReg.of_mulEquiv (RingEquiv.opOp R).symm.toMulEquiv h2.op

/-- If `U P = Q U` for a unit `U` then `Q = U P U⁻¹`. -/
theorem eq_conj_of_mul_eq {P Q : R} (U : Rˣ) (h : (U : R) * P = Q * U) :
    Q = U * P * ↑U⁻¹ := by
  rw [h, mul_assoc, Units.mul_inv, mul_one]

/-- The unit `1 + n` for `n² = 0`. -/
def unitOfSqZero (n : R) (hn : n * n = 0) : Rˣ :=
  ⟨1 + n, 1 - n, by rw [mul_sub, mul_one, add_mul, one_mul, hn]; abel,
    by rw [mul_add, mul_one, sub_mul, one_mul, hn]; abel⟩

/-- `P` and `Q` are conjugate: `U P = Q U` for a unit `U`. -/
def Conj (P Q : R) : Prop := ∃ U : Rˣ, (U : R) * P = Q * U

theorem Conj.trans {P Q S : R} (h₁ : Conj P Q) (h₂ : Conj Q S) : Conj P S := by
  obtain ⟨U, hU⟩ := h₁
  obtain ⟨V, hV⟩ := h₂
  refine ⟨V * U, ?_⟩
  rw [Units.val_mul, mul_assoc, hU, ← mul_assoc, hV, mul_assoc]

/-- Idempotents generating the same right ideal (`P Q = Q`, `Q P = P`) are conjugate. -/
theorem conj_of_right {P Q : R} (hP : P * P = P) (hQ : Q * Q = Q) (h1 : P * Q = Q)
    (h2 : Q * P = P) : Conj P Q := by
  have hn : (P - Q) * (P - Q) = 0 := by
    calc (P - Q) * (P - Q) = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
      _ = 0 := by rw [hP, h1, h2, hQ]; abel
  refine ⟨unitOfSqZero (P - Q) hn, ?_⟩
  change (1 + (P - Q)) * P = Q * (1 + (P - Q))
  calc (1 + (P - Q)) * P = P + P * P - Q * P := by noncomm_ring
    _ = Q + Q * P - Q * Q := by rw [hP, h2, hQ]; abel
    _ = Q * (1 + (P - Q)) := by noncomm_ring

/-- Idempotents generating the same left ideal (`P Q = P`, `Q P = Q`) are conjugate. -/
theorem conj_of_left {P Q : R} (hP : P * P = P) (hQ : Q * Q = Q) (h1 : P * Q = P)
    (h2 : Q * P = Q) : Conj P Q := by
  have hn : (Q - P) * (Q - P) = 0 := by
    calc (Q - P) * (Q - P) = Q * Q - Q * P - P * Q + P * P := by noncomm_ring
      _ = 0 := by rw [hP, h1, h2, hQ]; abel
  refine ⟨unitOfSqZero (Q - P) hn, ?_⟩
  change (1 + (Q - P)) * P = Q * (1 + (Q - P))
  calc (1 + (Q - P)) * P = P + Q * P - P * P := by noncomm_ring
    _ = Q + Q * Q - Q * P := by rw [hP, h2, hQ]; abel
    _ = Q * (1 + (Q - P)) := by noncomm_ring

/-- **Conjugate idempotents.** If every regular element is unit-regular, Murray–von Neumann
equivalent idempotents (`x y = p`, `y x = q`, `x ∈ p R q`) are conjugate by a unit. -/
theorem exists_conj_of_regUReg (hreg : P158.RegUReg R) {p q x y : R}
    (hx : p * x = x) (hxq : x * q = x) (hxy : x * y = p) (hyx : y * x = q) :
    ∃ U : Rˣ, q = U * p * ↑U⁻¹ := by
  have hxyx : x * y * x = x := by rw [hxy, hx]
  obtain ⟨μ, hμ⟩ := hreg x ⟨y, hxyx⟩
  have hpp : p * p = p := by rw [← hxy, ← mul_assoc, hxyx]
  have hqq : q * q = q := by rw [← hyx, mul_assoc, ← mul_assoc x, hxyx]
  -- `p ~ x μ`
  have c1 : Conj p (x * μ) := by
    refine conj_of_right hpp ?_ ?_ ?_
    · rw [← mul_assoc, hμ]
    · rw [← mul_assoc, hx]
    · rw [← hxy, ← mul_assoc, hμ]
  -- `x μ ~ μ x` via `μ`
  have c2 : Conj (x * μ) (μ * x) := ⟨μ, by noncomm_ring⟩
  -- `μ x ~ q`
  have c3 : Conj ((μ : R) * x) q := by
    refine conj_of_left ?_ hqq ?_ ?_
    · rw [mul_assoc, ← mul_assoc x, hμ]
    · rw [mul_assoc, hxq]
    · rw [← hyx, mul_assoc, ← mul_assoc x, hμ]
  obtain ⟨U, hU⟩ := (c1.trans c2).trans c3
  exact ⟨U, eq_conj_of_mul_eq U hU⟩

/-- In an increasing chain of idempotents (`ωₙ ωₙ₊₁ = ωₙ = ωₙ₊₁ ωₙ`) the differences
`ωₙ₊₁ - ωₙ` are pairwise orthogonal idempotents. -/
theorem orthogonalIdempotents_sub {ω : ℕ → R} (hω : ∀ n, IsIdempotentElem (ω n))
    (hup : ∀ n, ω n * ω (n + 1) = ω n ∧ ω (n + 1) * ω n = ω n) :
    OrthogonalIdempotents fun n => ω (n + 1) - ω n := by
  have hle : ∀ m n, m ≤ n → ω m * ω n = ω m ∧ ω n * ω m = ω m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨(hω m).eq, (hω m).eq⟩
    | succ n _ ih =>
      refine ⟨?_, ?_⟩
      · rw [← ih.1, mul_assoc, (hup n).1]
      · rw [← ih.2, ← mul_assoc, (hup n).2]
  have horth : ∀ m n, m < n → (ω (m + 1) - ω m) * (ω (n + 1) - ω n) = 0 ∧
      (ω (n + 1) - ω n) * (ω (m + 1) - ω m) = 0 := by
    intro m n hmn
    have a1 := hle (m + 1) (n + 1) (by omega)
    have a2 := hle (m + 1) n hmn
    have a3 := hle m (n + 1) (by omega)
    have a4 := hle m n hmn.le
    constructor
    · calc (ω (m + 1) - ω m) * (ω (n + 1) - ω n)
          = ω (m + 1) * ω (n + 1) - ω (m + 1) * ω n - ω m * ω (n + 1) + ω m * ω n := by
            noncomm_ring
        _ = 0 := by rw [a1.1, a2.1, a3.1, a4.1]; abel
    · calc (ω (n + 1) - ω n) * (ω (m + 1) - ω m)
          = ω (n + 1) * ω (m + 1) - ω (n + 1) * ω m - ω n * ω (m + 1) + ω n * ω m := by
            noncomm_ring
        _ = 0 := by rw [a1.2, a2.2, a3.2, a4.2]; abel
  refine ⟨fun n => ?_, fun m n hmn => ?_⟩
  · change (ω (n + 1) - ω n) * (ω (n + 1) - ω n) = ω (n + 1) - ω n
    calc (ω (n + 1) - ω n) * (ω (n + 1) - ω n)
        = ω (n + 1) * ω (n + 1) - ω (n + 1) * ω n - ω n * ω (n + 1) + ω n * ω n := by
          noncomm_ring
      _ = ω (n + 1) - ω n := by rw [(hω _).eq, (hω _).eq, (hup n).1, (hup n).2]; abel
  · rcases lt_or_gt_of_ne hmn with h | h
    · exact (horth m n h).1
    · exact (horth n m h).2

/-- Running products `Q (n + 1) = U n * Q n`, `Q 0 = 1`. -/
def unitProd (U : ℕ → Rˣ) : ℕ → Rˣ
  | 0 => 1
  | n + 1 => U n * unitProd U n

/-- **Ending 2.** Under "regular ⟹ unit-regular", an orthogonally finite ring has no `Tower`
with `zₙ wₙ ≠ vₙ₊₁` infinitely often. -/
theorem false_of_tower_of_regUReg (hreg : P158.RegUReg R) (horth : OrthogonallyFinite R)
    {v w z : ℕ → R} (hT : Tower v w z) (hinf : ∀ N, ∃ n, N ≤ n ∧ z n * w n ≠ v (n + 1)) :
    False := by
  -- `uₙ = zₙ wₙ = Uₙ vₙ Uₙ⁻¹`
  have hU : ∀ n, ∃ U : Rˣ, z n * w n = U * v n * ↑U⁻¹ := by
    intro n
    obtain ⟨-, hvw, -, -, hzv, hwz⟩ := hT n
    exact exists_conj_of_regUReg hreg hvw (by rw [← mul_assoc, hwz, hvw]) hwz rfl
  choose U hU using hU
  -- `Q (n + 1) = Uₙ Q n`, `ωₙ = Qₙ⁻¹ vₙ Qₙ`
  set Q : ℕ → Rˣ := unitProd U with hQdef
  have hQ : ∀ n, Q (n + 1) = U n * Q n := fun n => rfl
  set ω : ℕ → R := fun n => (((Q n)⁻¹ : Rˣ) : R) * v n * (Q n : R) with hωdef
  -- conjugation by a unit is multiplicative
  have hconj : ∀ (C : Rˣ) (x y : R), (↑C⁻¹ * x * C) * (↑C⁻¹ * y * C) = ↑C⁻¹ * (x * y) * C := by
    intro C x y
    calc (↑C⁻¹ * x * C) * (↑C⁻¹ * y * C) = ↑C⁻¹ * x * (↑C * ↑C⁻¹) * y * C := by noncomm_ring
      _ = ↑C⁻¹ * (x * y) * C := by rw [Units.mul_inv, mul_one]; noncomm_ring
  -- `ωₙ = C⁻¹ uₙ C` and `ωₙ₊₁ = C⁻¹ vₙ₊₁ C` with `C = Q (n+1)`
  have hωu : ∀ n, ω n = (((Q (n + 1))⁻¹ : Rˣ) : R) * (z n * w n) * Q (n + 1) := by
    intro n
    rw [hU n, hQ n]
    simp only [hωdef, mul_inv_rev, Units.val_mul]
    calc (((Q n)⁻¹ : Rˣ) : R) * v n * ↑(Q n)
        = (((Q n)⁻¹ : Rˣ) : R) * ((((U n)⁻¹ : Rˣ) : R) * ↑(U n)) * v n * ((((U n)⁻¹ : Rˣ) : R) * ↑(U n)) * ↑(Q n) := by
          rw [Units.inv_mul]; noncomm_ring
      _ = _ := by noncomm_ring
  have hu : ∀ n, IsIdempotentElem (z n * w n) ∧ z n * w n * v (n + 1) = z n * w n ∧
      v (n + 1) * (z n * w n) = z n * w n := by
    intro n
    obtain ⟨-, -, hwv, hvz, hzv, hwz⟩ := hT n
    refine ⟨?_, by rw [mul_assoc, hwv], by rw [← mul_assoc, hvz]⟩
    change z n * w n * (z n * w n) = z n * w n
    rw [mul_assoc, ← mul_assoc (w n), hwz, ← mul_assoc, hzv]
  have hωidem : ∀ n, IsIdempotentElem (ω n) := by
    intro n
    change ω n * ω n = ω n
    simp only [hωdef]
    rw [hconj, (hT n).1.eq]
  have hup : ∀ n, ω n * ω (n + 1) = ω n ∧ ω (n + 1) * ω n = ω n := by
    intro n
    rw [hωu n]
    change _ * ((((Q (n + 1))⁻¹ : Rˣ) : R) * v (n + 1) * Q (n + 1)) = _ ∧
      ((((Q (n + 1))⁻¹ : Rˣ) : R) * v (n + 1) * Q (n + 1)) * _ = _
    rw [hconj, hconj, (hu n).2.1, (hu n).2.2]
    exact ⟨rfl, rfl⟩
  have hO := orthogonalIdempotents_sub hωidem hup
  have hne : ∀ n, z n * w n ≠ v (n + 1) → ω (n + 1) - ω n ≠ 0 := by
    intro n hn h0
    apply hn
    have h1 : ω (n + 1) = ω n := sub_eq_zero.1 h0
    rw [hωu n] at h1
    change (((Q (n + 1))⁻¹ : Rˣ) : R) * v (n + 1) * Q (n + 1) = _ at h1
    have h2 := congrArg (fun t => (Q (n + 1) : R) * t * (((Q (n + 1))⁻¹ : Rˣ) : R)) h1
    simp only [← mul_assoc, Units.mul_inv, one_mul] at h2
    simp only [mul_assoc, Units.mul_inv, mul_one] at h2
    exact h2.symm
  obtain ⟨φ, hφ, hφne⟩ := Nat.exists_strictMono_subsequence
    (P := fun n => z n * w n ≠ v (n + 1)) fun n => by
      obtain ⟨m, hm, hne⟩ := hinf (n + 1)
      exact ⟨m, by omega, hne⟩
  exact horth ⟨fun i => ω (φ i + 1) - ω (φ i), hO.embedding ⟨φ, hφ.injective⟩,
    fun i => hne _ (hφne i)⟩

end HereditaryACCP

end DartLean
