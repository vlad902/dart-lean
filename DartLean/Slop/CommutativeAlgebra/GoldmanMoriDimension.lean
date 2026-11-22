module

public import DartLean.Slop.RingTheorems.T_101045
public import DartLean.Slop.CommutativeAlgebra.GoldmanSemilocal
public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.Slop.ChainConditions.SemiNoetherianCommutative


@[expose] public section

universe u

namespace DartLean

/-! # Goldman Mori domains have Krull dimension `≤ 1`

Divisorial ideals are spelled inside `R` as in `P_122` (`IsDivisorialIdeal`), and "Mori" is
`WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}`.

* `GoldmanMori.eq_of_le_of_isMaximal` (global form): if `π ≠ 0` lies
  in every nonzero prime of a Mori domain, then a nonzero prime `Q` inside a maximal ideal `M` is
  `M`.  Pick `y ∈ M ∖ Q`.  The colons `J n = (πR : yⁿ)` are nonzero divisorial ideals, so they
  stabilise: `J (N+1) = J N`.  Put `m = N + 1`.  No prime avoiding `y` contains `yᵐ - π` (such a
  prime is `⊥`, giving `π = yᵐ ∈ Q`, or contains `π`, hence `yᵐ`), so `yᵐ - π ∣ yʲ` for some `j`;
  let `k` be the least such `j`, `yᵏ = (yᵐ - π) e`.
  - `k ≥ m`, `k = m + d`: `w = e - yᵈ` has `yᵐ w = π e`, so `w ∈ J m = J N`, `y^N w = π b`, and
    cancelling `π` gives `(yᵐ - π) b = y^(N+d)` with `N + d < k`: contradiction.
  - `k < m`, so `k ≤ N`: `f = y^(N-k) e` has `(yᵐ - π) f = y^N`, hence `(yᵐ - π)(y f - 1) = π`.
    `s = 1 - y f ∉ M` (as `y ∈ M`), and `s yᵐ = -π y f ∈ Q`, so `s ∈ Q ⊆ M` or `y ∈ Q`:
    contradiction.

  Mori is used once, for the chain `(πR : yⁿ)`.  This works in `R` itself: no localisation (and
  so no "localisations of Mori domains are Mori") is needed.
* `GoldmanMori.krullDimLE_one`: a Goldman Mori domain has `Ring.KrullDimLE 1`.
* `GoldmanMori.exists_pow_radical_le` (Raillard's theorem, Barucci 2000 Thm 2.6, for a principal
  ideal; no domain hypothesis): with ACC on nonzero divisorial ideals, `rad(uR)ⁿ ⊆ uR` for some
  `n`.  The divisorial chain `T n = (uR : Pⁿ)`, `P = rad(uR)`, stabilises at `T n`.  If `1 ∉ T n`,
  pick `x ∉ T n` with `(uR : x)` maximal.  Some `z ∈ P` has `x z ∉ T n` (else `x ∈ T (n+1)`), so
  `(uR : x z) = (uR : x)`.  With `r` least such that `u ∣ x zʳ` (`r ≥ 2`),
  `z^(r-1) ∈ (uR : x z) = (uR : x)` contradicts minimality of `r`.
* `GoldmanMori.P_176_left`: a Goldman Mori domain is semi-Noetherian.  If `𝔪 N = N` for every
  maximal ideal (finitely many by `T_101045`), then `Π N = N` for `Π` their product.  `Π ⊆ rad(uR)`
  since every prime over `u` is maximal, so `N ⊆ u N`, and `N ⊆ u^(k+1) N` for every `k`.  A
  nonzero `x ∈ N` divides some `uᵏ`, which forces `u` to be a unit.
-/

namespace GoldmanMori

variable {R : Type u} [CommRing R]

theorem mem_colon_span_singleton_iff {π r : R} {S : Set R} :
    r ∈ (Ideal.span {π}).colon S ↔ ∀ s ∈ S, π ∣ r * s := by
  simp [Submodule.mem_colon, Ideal.mem_span_singleton, smul_eq_mul]

/-- The colon `(I : S)` of a divisorial ideal by any set is divisorial. -/
theorem isDivisorialIdeal_colon_set {I : Ideal R} (hI : IsDivisorialIdeal I) (S : Set R) :
    IsDivisorialIdeal (I.colon S) := by
  intro x hx
  rw [Submodule.mem_colon]
  intro s hs
  have hxs : x ∈ I.colon {s} := isDivisorialIdeal_colon hI s x fun a b hb hab =>
    hx a b hb fun i hi => hab i (Submodule.mem_colon_singleton.mpr
      (Submodule.mem_colon.mp hi s hs))
  exact Submodule.mem_colon_singleton.mp hxs

/-- **Raillard's theorem for a principal ideal** (Barucci, *Mori domains*, Thm 2.6): with ACC on
nonzero divisorial ideals, some power of `rad(uR)` lies in `uR`. -/
theorem exists_pow_radical_le {u : R} (hu : u ≠ 0)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) :
    ∃ n : ℕ, (Ideal.span {u}).radical ^ n ≤ Ideal.span {u} := by
  classical
  set P := (Ideal.span {u}).radical with hPdef
  have hdivU := isDivisorialIdeal_span_singleton (R := R) hu
  let T : ℕ → Ideal R := fun n => (Ideal.span {u}).colon (↑(P ^ n) : Set R)
  have hT : ∀ n r, r ∈ T n ↔ ∀ s ∈ P ^ n, u ∣ r * s := fun n r => mem_colon_span_singleton_iff
  have huT : ∀ n, u ∈ T n := fun n => (hT n u).mpr fun s _ => dvd_mul_right u s
  have hT0 : ∀ n, T n ≠ ⊥ := fun n h => hu (by simpa [h] using huT n)
  let Tsub : ℕ → {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} := fun n =>
    ⟨T n, hT0 n, isDivisorialIdeal_colon_set hdivU _⟩
  obtain ⟨_, ⟨n, rfl⟩, hmaxT⟩ := hwf.has_min (Set.range Tsub) ⟨Tsub 0, 0, rfl⟩
  have hTmono : T n ≤ T (n + 1) := fun r hr => (hT _ r).mpr fun s hs =>
    (hT n r).mp hr s (Ideal.pow_le_pow_right (Nat.le_succ n) hs)
  have hstab : T (n + 1) = T n := by
    by_contra hne
    exact hmaxT (Tsub (n + 1)) ⟨n + 1, rfl⟩
      (show Tsub n < Tsub (n + 1) from lt_of_le_of_ne hTmono fun h =>
        hne (congrArg Subtype.val h).symm)
  by_cases h1 : (1 : R) ∈ T n
  · refine ⟨n, fun s hs => Ideal.mem_span_singleton.mpr ?_⟩
    simpa using (hT n 1).mp h1 s hs
  exfalso
  -- `x ∉ T n` with `(uR : x)` maximal.
  let C : R → {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} := fun x =>
    ⟨(Ideal.span {u}).colon {x}, fun h => hu (by
        have : u ∈ (Ideal.span {u}).colon {x} := mem_colon_span_singleton_iff.mpr
          fun s _ => dvd_mul_right u s
        rwa [h, Ideal.mem_bot] at this),
      isDivisorialIdeal_colon_set hdivU _⟩
  have hC : ∀ x r, r ∈ (C x).val ↔ u ∣ r * x := fun x r => by
    change r ∈ (Ideal.span {u}).colon {x} ↔ _
    rw [mem_colon_span_singleton_iff]; simp
  obtain ⟨_, ⟨x, hxT, rfl⟩, hmaxC⟩ := hwf.has_min {I | ∃ x, x ∉ T n ∧ C x = I}
    ⟨C 1, 1, h1, rfl⟩
  -- Some `z ∈ P` has `x z ∉ T n`.
  obtain ⟨z, hzP, hxzT⟩ : ∃ z ∈ P, x * z ∉ T n := by
    by_contra hall
    push Not at hall
    apply hxT
    rw [← hstab, hT]
    intro s hs
    rw [pow_succ] at hs
    refine Submodule.mul_induction_on hs (fun a ha b hb => ?_) fun a b ha hb => ?_
    · have := (hT n _).mp (hall b hb) a ha
      exact this.trans (by rw [show x * b * a = x * (a * b) by ring])
    · rw [mul_add]; exact dvd_add ha hb
  have hCeq : C (x * z) = C x := by
    by_contra hne
    refine hmaxC (C (x * z)) ⟨x * z, hxzT, rfl⟩ (lt_of_le_of_ne (fun r hr => ?_) fun h => hne h.symm)
    rw [hC] at hr ⊢
    exact hr.mul_right z |>.trans (by rw [mul_assoc])
  obtain ⟨j, hj⟩ := hzP
  have hex : ∃ r, u ∣ x * z ^ r := ⟨j, (Ideal.mem_span_singleton.mp hj).mul_left x⟩
  have hxu : ¬ u ∣ x := fun h => hxT ((hT n x).mpr fun s _ => h.mul_right s)
  have hxzu : ¬ u ∣ x * z := fun h => hxzT ((hT n _).mpr fun s _ => h.mul_right s)
  obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = r + 2 := by
    rcases h : Nat.find hex with _ | _ | r
    · have := Nat.find_spec hex; rw [h] at this; exact absurd (by simpa using this) hxu
    · have := Nat.find_spec hex; rw [h] at this; exact absurd (by simpa using this) hxzu
    · exact ⟨r, rfl⟩
  have hspec := Nat.find_spec hex
  rw [hr] at hspec
  have hmem : z ^ (r + 1) ∈ (C x).val := by
    rw [← hCeq, hC]
    exact hspec.trans (by rw [show z ^ (r + 1) * (x * z) = x * z ^ (r + 2) by ring])
  rw [hC] at hmem
  exact Nat.find_min hex (show r + 1 < Nat.find hex by omega)
    (hmem.trans (by rw [mul_comm]))

variable [IsDomain R]

/-- **Global form**: if `π ≠ 0` lies in every nonzero prime of a Mori domain, a
nonzero prime contained in a maximal ideal equals it. -/
theorem eq_of_le_of_isMaximal {π : R} (hπ : π ≠ 0)
    (hP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → π ∈ P)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I})
    {Q M : Ideal R} (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hM : M.IsMaximal) (hQM : Q ≤ M) :
    Q = M := by
  classical
  by_contra hne
  obtain ⟨y, hyM, hyQ⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hQM hne)
  have hπQ : π ∈ Q := hP Q hQ hQ0
  have hdivπ := isDivisorialIdeal_span_singleton (R := R) hπ
  -- The chain `J n = (πR : yⁿ)` stabilises.
  let J : ℕ → {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} := fun n =>
    ⟨(Ideal.span {π}).colon {y ^ n}, fun h => hπ (by
        have : π ∈ (Ideal.span {π}).colon {y ^ n} := mem_colon_span_singleton_iff.mpr
          fun s _ => dvd_mul_right π s
        rwa [h, Ideal.mem_bot] at this),
      isDivisorialIdeal_colon_set hdivπ _⟩
  have hJ : ∀ n w, w ∈ (J n).val ↔ π ∣ w * y ^ n := fun n w => by
    change w ∈ (Ideal.span {π}).colon {y ^ n} ↔ _
    rw [mem_colon_span_singleton_iff]; simp
  obtain ⟨_, ⟨N, rfl⟩, hmaxJ⟩ := hwf.has_min (Set.range J) ⟨J 0, 0, rfl⟩
  have hstab : ∀ w, π ∣ w * y ^ (N + 1) → π ∣ w * y ^ N := by
    have hle : (J N).val ≤ (J (N + 1)).val := fun w hw => by
      rw [hJ] at hw ⊢
      exact hw.mul_right y |>.trans (by rw [pow_succ, mul_assoc])
    have heq : J (N + 1) = J N := by
      by_contra hne
      exact hmaxJ (J (N + 1)) ⟨N + 1, rfl⟩ (lt_of_le_of_ne hle fun h => hne h.symm)
    intro w hw
    rw [← hJ, ← heq, hJ]
    exact hw
  -- `y^(N+1) - π` divides a power of `y`.
  have hex : ∃ j, (y ^ (N + 1) - π) ∣ y ^ j := by
    by_contra hall
    push Not at hall
    obtain ⟨p, hp, hIp, hdisj⟩ := Ideal.exists_le_prime_disjoint (Submonoid.powers y)
      (I := Ideal.span {y ^ (N + 1) - π}) (Set.disjoint_left.mpr fun a ha ⟨j, hj⟩ => by
        apply hall j
        subst hj
        exact Ideal.mem_span_singleton.mp ha)
    have hmem : y ^ (N + 1) - π ∈ p := hIp (Ideal.mem_span_singleton_self _)
    by_cases hp0 : p = ⊥
    · rw [hp0, Ideal.mem_bot, sub_eq_zero] at hmem
      exact hyQ (hQ.mem_of_pow_mem _ (hmem ▸ hπQ))
    · have hyp : y ^ (N + 1) ∈ p := by
        have := p.add_mem hmem (hP p hp hp0)
        rwa [sub_add_cancel] at this
      exact Set.disjoint_left.mp hdisj hyp ⟨N + 1, rfl⟩
  obtain ⟨e, he⟩ := Nat.find_spec hex
  rcases le_or_gt (N + 1) (Nat.find hex) with hk | hk
  · -- `k ≥ m`
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd] at he
    have hw : π ∣ (e - y ^ d) * y ^ (N + 1) := ⟨e, by linear_combination -he⟩
    obtain ⟨b, hb⟩ := hstab _ hw
    have hb' : (y ^ (N + 1) - π) * b = y ^ (N + d) := by
      apply mul_left_cancel₀ hπ
      linear_combination -(y ^ (N + 1) - π) * hb - y ^ N * he
    exact Nat.find_min hex (show N + d < Nat.find hex by omega) ⟨b, hb'.symm⟩
  · -- `k < m`
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp hk)
    generalize Nat.find hex = k at he hd
    have hfe : (y ^ (N + 1) - π) * (y * (y ^ d * e) - 1) = π := by
      rw [hd] at he ⊢
      linear_combination -(y ^ (d + 1)) * he
    set f := y ^ d * e with hf
    have hsM : (1 - y * f) ∉ M := fun h => hM.ne_top ((Ideal.eq_top_iff_one _).mpr (by
      have := M.add_mem h (M.mul_mem_right f hyM)
      rwa [sub_add_cancel] at this))
    have hsQ : (1 - y * f) * y ^ (N + 1) ∈ Q := by
      have : (1 - y * f) * y ^ (N + 1) = -(y * f) * π := by linear_combination -hfe
      rw [this]
      exact Q.mul_mem_left _ hπQ
    rcases hQ.mem_or_mem hsQ with h | h
    · exact hsM (hQM h)
    · exact hyQ (hQ.mem_of_pow_mem _ h)

/-- In a Mori domain with `π ≠ 0` in every nonzero prime, every nonzero prime is maximal. -/
theorem isMaximal_of_ne_bot {π : R} (hπ : π ≠ 0)
    (hP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → π ∈ P)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I})
    {Q : Ideal R} (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) : Q.IsMaximal := by
  obtain ⟨M, hM, hQM⟩ := Q.exists_le_maximal hQ.ne_top
  rw [eq_of_le_of_isMaximal hπ hP hwf hQ hQ0 hM hQM]
  exact hM

/-- **A Goldman Mori domain has Krull dimension `≤ 1`.** -/
theorem krullDimLE_one {π : R} (hπ : π ≠ 0)
    (hP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → π ∈ P)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) : Ring.KrullDimLE 1 R :=
  Ring.KrullDimLE.mk₁' fun _ hQ0 hQ => isMaximal_of_ne_bot hπ hP hwf hQ hQ0

theorem ringKrullDim_le_one {π : R} (hπ : π ≠ 0)
    (hP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → π ∈ P)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) :
    ringKrullDim R ≤ (1 : ℕ∞) := by
  have := krullDimLE_one hπ hP hwf
  exact_mod_cast Ring.krullDimLE_iff.mp this

/-- **A Goldman Mori domain is `h`-local.** -/
theorem isHLocal {π : R} (hπ : π ≠ 0)
    (hP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → π ∈ P)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) : IsHLocal R := by
  have hfin := finite_maximal hπ hP hwf
  refine ⟨fun I _ _ => hfin.subset fun m hm => hm.1, fun Q hQ hQ0 => ?_⟩
  have hQm := isMaximal_of_ne_bot hπ hP hwf hQ hQ0
  exact ⟨Q, ⟨hQm, le_rfl⟩, fun m ⟨hm, hQle⟩ => (hQm.eq_of_le hm.ne_top hQle).symm⟩

/-- **A Goldman Mori domain is semi-Noetherian.** -/
theorem P_176_left {u : R} (hu : u ≠ 0) (hdvd : ∀ b : R, b ≠ 0 → ∃ n : ℕ, b ∣ u ^ n)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) : P_176.left R := by
  classical
  have hP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → u ∈ P := fun P hP hP0 =>
    mem_of_isPrime_of_ne_bot_of_forall_dvd_pow hdvd hP hP0
  refine P_176_of_forall_exists_maximal_mul_ne fun N hN => ?_
  by_cases hunit : IsUnit u
  · obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    have hm0 : m = ⊥ := by
      by_contra hm0
      exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ (hP m hm.isPrime hm0) hunit)
    exact ⟨m, hm, by rw [hm0, Ideal.bot_mul]; exact hN.symm⟩
  by_contra hall
  push Not at hall
  obtain ⟨s, hs⟩ : ∃ s : Finset (Ideal R), ∀ m, m ∈ s ↔ m.IsMaximal :=
    ⟨(finite_maximal hu hP hwf).toFinset, fun m => by simp⟩
  -- `(∏ 𝔪) N = N`
  have hprodN : ∀ t ⊆ s, (∏ m ∈ t, m) * N = N := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert a t hat ih =>
      intro hts
      rw [Finset.prod_insert hat, mul_assoc, ih ((Finset.subset_insert a t).trans hts)]
      exact hall a ((hs a).mp (hts (Finset.mem_insert_self a t)))
  have hprodP : (∏ m ∈ s, m) ≤ (Ideal.span {u}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun J ⟨huJ, hJ⟩ => ?_
    have hJ0 : J ≠ ⊥ := fun h => hu (by
      have := huJ (Ideal.mem_span_singleton_self u)
      rwa [h, Ideal.mem_bot] at this)
    have hJs : J ∈ s := (hs J).mpr (isMaximal_of_ne_bot hu hP hwf hJ hJ0)
    exact Ideal.prod_le_inf.trans (Finset.inf_le hJs)
  obtain ⟨n, hn⟩ := exists_pow_radical_le hu hwf
  have hpowN : ∀ k, (∏ m ∈ s, m) ^ k * N = N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hprodN s le_rfl, ih]
  have hNu : N ≤ Ideal.span {u} * N := by
    calc N = (∏ m ∈ s, m) ^ n * N := (hpowN n).symm
      _ ≤ Ideal.span {u} * N := Ideal.mul_mono ((Ideal.pow_right_mono hprodP n).trans hn) le_rfl
  have hNk : ∀ k, N ≤ Ideal.span {u ^ k} * N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc N ≤ Ideal.span {u ^ k} * N := ih
        _ ≤ Ideal.span {u ^ k} * (Ideal.span {u} * N) := Ideal.mul_mono le_rfl hNu
        _ = Ideal.span {u ^ (k + 1)} * N := by
          rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, pow_succ]
  obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain ⟨k, c, hc⟩ := hdvd x hx0
  obtain ⟨z, -, hz⟩ := Ideal.mem_span_singleton_mul.mp (hNk (k + 1) hxN)
  apply hunit
  refine IsUnit.of_mul_eq_one (z * c) (mul_left_cancel₀ (pow_ne_zero k hu) ?_)
  rw [← hz] at hc
  linear_combination -hc

/-- **A Mori domain is Goldman iff it is semilocal of Krull dimension `≤ 1`.**  Forward:
`krullDimLE_one` and `finite_maximal` (`T_101045`).  Backward needs no Mori hypothesis: any domain
of dimension `≤ 1` with finitely many maximal ideals is Goldman
(`GoldmanSemilocal.P_145_of_finite_maximal`). -/
theorem P_145_iff_of_mori (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) :
    P_145 R ↔ Ring.KrullDimLE 1 R ∧ {I : Ideal R | I.IsMaximal}.Finite := by
  constructor
  · intro h
    obtain ⟨u, hu, hdvd⟩ := exists_forall_dvd_pow_of_P_145 h
    have hP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → u ∈ P := fun P hP hP0 =>
      mem_of_isPrime_of_ne_bot_of_forall_dvd_pow hdvd hP hP0
    exact ⟨krullDimLE_one hu hP hwf, finite_maximal hu hP hwf⟩
  · rintro ⟨hdim, hfin⟩
    have : Ring.DimensionLEOne R := by
      constructor
      intro p hp0 hp
      exact Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim p hp0 hp
    exact GoldmanSemilocal.P_145_of_finite_maximal hfin

end GoldmanMori

end DartLean
