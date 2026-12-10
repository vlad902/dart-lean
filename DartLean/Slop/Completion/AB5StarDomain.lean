module

public import DartLean.Slop.Completion.AB5StarRing

@[expose] public section

universe u

namespace DartLean

/-! # Local AB5\* domains: Noetherianity criteria and punctured separation

Throughout `R` is a commutative ring whose ideal lattice is AB5\* (`IsAB5Star R R`, see
`DartLean/Slop/Completion/AB5StarRing.lean`) and `L x = ⋂ₙ xⁿR` (`MaximalRing.powInf`).  These are
the AB5\* versions of the linear-compactness arguments of `MaximalRingAntichain`,
`MaximalRingDeep` and `MaximalRingPunctured`:

* `AB5Ring.le_of_le_sup_mul` (*Lemma G′*) and `AB5Ring.false_of_saturated_chain` (*Lemma A*):
  verbatim transfers, with the chain property and Lemma A0 (`AB5Ring.not_antichain`) as inputs.
* `AB5Ring.isNoetherianRing_of_wellFoundedGT` (*Lemma N*): a local AB5\* domain with ACC on
  principal ideals is Noetherian.  For an ideal `I` take a finitely generated `J ≤ I` with
  `I = J + 𝔪I` (`exists_fg_le_sup`); if `a ∈ I ∖ J`, take `N ⊇ J` maximal in `I` avoiding
  `a`.  Every ideal strictly between `N` and `I` contains `a`, which yields `tₙ ∈ 𝔪` with
  `a ∈ N + t₁⋯tₙ I` for all `n`.  ACCP makes `⋂ₙ t₁⋯tₙR = 0`
  (`eq_zero_of_forall_mem_span`), and AB5\* puts `a` in `N`.  The argument maps `I/J` into an
  injective hull of the residue field; the maximal `N` replaces that hull.
* `AB5Ring.isNoetherianRing_localization` (*Lemma PN*): if `L a = 0` in a local AB5\* ring, then
  `R_P` is Noetherian for every prime `P ∌ a`.  A sequence `yᵢ ∈ aⁱR` with `yᵢ ∉ Σ_{j<i} yⱼR`
  is thinned out, using that every ideal is `a`-adically closed, to an ideal antichain
  (contradicting Lemma A0).
* `AB5Ring.finite_primeSpectrum` (*Theorem Z″\**): a non-Noetherian local AB5\* domain with
  `L x = 0` for every nonzero nonunit `x` has finitely many primes.

The linearly compact versions of these arguments are in the `MaximalRing*` files.
-/

namespace AB5Ring

open IsLocalRing
open MaximalRing (powInf mem_powInf span_pow_antitone dvd_of_chain piece exists_mem_piece
  exists_isPrime_ne_bot_notMem)

variable {R : Type u} [CommRing R]

/-! ### The multiplicative chain lemmas -/

/-- In an AB5\* ring, if `L ρ = 0` and `Q ≤ ρQ + Q′` then `Q ≤ Q′`. -/
theorem le_of_le_sup_mul (hab : IsAB5Star R R) {ρ : R} (hρ : powInf ρ = ⊥)
    {Q Q' : Ideal R} (h : Q ≤ Ideal.span {ρ} * Q ⊔ Q') : Q ≤ Q' := by
  have key : ∀ k : ℕ, Q ≤ Q' ⊔ Ideal.span {ρ ^ k} := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine h.trans (sup_le ?_ le_sup_left)
      calc Ideal.span {ρ} * Q ≤ Ideal.span {ρ} * (Q' ⊔ Ideal.span {ρ ^ k}) :=
            Ideal.mul_mono_right ih
        _ ≤ Q' ⊔ Ideal.span {ρ ^ (k + 1)} := by
          rw [Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton, ← pow_succ']
          exact sup_le_sup_right (Ideal.mul_le.mpr fun _ _ _ hj => Ideal.mul_mem_left _ _ hj) _
  have := iInf_sup_le hab Q' _ (span_pow_antitone ρ)
  intro q hq
  have hq' : q ∈ ⨅ k, Q' ⊔ Ideal.span {ρ ^ k} := (Submodule.mem_iInf _).mpr fun k => key k hq
  have := this hq'
  change q ∈ Q' ⊔ powInf ρ at this
  simpa [hρ] using this

/-- Let `zₙ = zₙ₊₁ ρₙ` with `L ρₙ = 0` for all `n` in a local AB5\* ring.  Then there
is no strictly descending chain `Q₀ > Q₁ > ⋯` of `z₀`-saturated ideals. -/
theorem false_of_saturated_chain [IsLocalRing R] (hab : IsAB5Star R R) {z ρ : ℕ → R}
    (hz : ∀ n, z n = z (n + 1) * ρ n) (hρ : ∀ n, powInf (ρ n) = ⊥) (Q : ℕ → Ideal R)
    (hQ : ∀ n, Q (n + 1) < Q n) (hsat : ∀ k r, z 0 * r ∈ Q k → r ∈ Q k) : False := by
  classical
  have hanti : Antitone Q := antitone_nat_of_succ_le fun n => (hQ n).le
  have hsat' : ∀ {w : R}, w ∣ z 0 → ∀ k r, w * r ∈ Q k → r ∈ Q k := by
    rintro w ⟨c, hc⟩ k r hr
    exact hsat k r (by rw [hc, mul_right_comm]; exact Ideal.mul_mem_right _ _ hr)
  have hρdvd : ∀ n, ρ n ∣ z 0 := fun n =>
    (Dvd.intro_left _ (hz n).symm).trans (dvd_of_chain hz (Nat.zero_le n))
  have hex : ∀ n, ∃ q ∈ Q n, q ∉ Ideal.span {ρ n} * Q n ⊔ Q (n + 1) := by
    intro n
    by_contra! hcon
    exact (hQ n).not_ge (le_of_le_sup_mul hab (hρ n) hcon)
  choose q hqQ hqn using hex
  let a : ℕ → R := fun n => z (n + 1) * q n
  refine not_antichain hab a fun n hn => ?_
  have hsplit : Ideal.span (a '' {i | i ≠ n}) ≤
      Ideal.span {z n} ⊔ Q (n + 1) := Ideal.span_le.mpr ?_
  · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hsplit hn)
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    have e1 : z (n + 1) * (q n - ρ n * s) = v := by
      rw [hz n] at huv; simp only [a] at huv; linear_combination -huv
    have h1 : q n - ρ n * s ∈ Q (n + 1) :=
      hsat' (dvd_of_chain hz (Nat.zero_le _)) _ _ (e1 ▸ hv)
    have h2 : ρ n * s ∈ Q n := by
      have := (Q n).sub_mem (hqQ n) (hanti (Nat.le_succ n) h1)
      simpa using this
    have h3 : s ∈ Q n := hsat' (hρdvd n) _ _ h2
    refine hqn n ?_
    have : q n = ρ n * s + (q n - ρ n * s) := by ring
    rw [this]
    exact Submodule.add_mem_sup (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) h3) h1
  · rintro _ ⟨i, hi, rfl⟩
    rcases lt_or_gt_of_ne (show i ≠ n from hi) with hlt | hgt
    · refine Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ?_)
      exact (dvd_of_chain hz (show i + 1 ≤ n by omega)).trans (dvd_mul_right _ _)
    · exact Ideal.mem_sup_right (hanti (show n + 1 ≤ i by omega)
        (Ideal.mul_mem_left _ _ (hqQ i)))

/-! ### Noetherianity from ACC on principal ideals -/

/-- In a local domain with ACC on principal ideals, `⋂ₙ cₙR = 0` whenever
`cₙ₊₁ = cₙ tₙ` with every `tₙ ∈ 𝔪`. -/
theorem eq_zero_of_forall_mem_span [IsDomain R] [IsLocalRing R]
    (hacc : WellFoundedGT {I : Ideal R // I.IsPrincipal}) (c t : ℕ → R)
    (hc : ∀ n, c (n + 1) = c n * t n) (ht : ∀ n, t n ∈ maximalIdeal R) {a : R}
    (ha : ∀ n, a ∈ Ideal.span {c n}) : a = 0 := by
  by_contra ha0
  have hc0 : ∀ n, c n ≠ 0 := fun n h => ha0 (by simpa [h] using ha n)
  have hb : ∀ n, ∃ b, c n * b = a := fun n => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (ha n)
    exact ⟨b, by rw [mul_comm]; exact hb⟩
  choose b hb using hb
  have hstep : ∀ n, b n = t n * b (n + 1) := fun n => by
    apply mul_left_cancel₀ (hc0 n)
    rw [hb n, ← mul_assoc, ← hc n, hb (n + 1)]
  let f : ℕ →o {I : Ideal R // I.IsPrincipal} :=
    ⟨fun n => ⟨Ideal.span {b n}, ⟨⟨b n, rfl⟩⟩⟩, monotone_nat_of_le_succ fun n => by
      change Ideal.span {b n} ≤ Ideal.span {b (n + 1)}
      rw [Ideal.span_singleton_le_span_singleton, hstep n]
      exact dvd_mul_left _ _⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition f
  have heq : Ideal.span {b n} = Ideal.span {b (n + 1)} :=
    congrArg Subtype.val (hn (n + 1) (Nat.le_succ n))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
    (show b (n + 1) ∈ Ideal.span {b n} from heq ▸ Ideal.mem_span_singleton_self _)
  have hunit : IsUnit (1 - r * t n) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro h
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr
      (by simpa using add_mem h (Ideal.mul_mem_left _ r (ht n))))
  have h0 : (1 - r * t n) * b (n + 1) = 0 := by
    rw [sub_mul, one_mul, mul_assoc, ← hstep n, hr, sub_self]
  have hb0 : b (n + 1) = 0 := (hunit.mul_right_eq_zero).mp h0
  exact ha0 (by rw [← hb (n + 1), hb0, mul_zero])

/-- A local AB5\* domain with ACC on principal ideals is Noetherian. -/
theorem isNoetherianRing_of_wellFoundedGT [IsDomain R] [IsLocalRing R] (hab : IsAB5Star R R)
    (hacc : WellFoundedGT {I : Ideal R // I.IsPrincipal}) : IsNoetherianRing R := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain ⟨J, hJfg, hJI, hIJ⟩ := exists_fg_le_sup hab I
  suffices hIJ' : I ≤ J by rwa [le_antisymm hIJ' hJI]
  intro a haI
  by_contra haJ
  let F : Set (Ideal R) := {N | J ≤ N ∧ N ≤ I ∧ a ∉ N}
  obtain ⟨N, -, ⟨hJN, hNI, haN⟩, hNmax⟩ := zorn_le_nonempty₀ F (fun c hcF hc y hy => by
    refine ⟨sSup c, ⟨(hcF hy).1.trans (le_sSup hy), sSup_le fun z hz => (hcF hz).2.1, ?_⟩,
      fun z hz => le_sSup hz⟩
    rw [Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn]
    rintro ⟨z, hz, haz⟩
    exact (hcF hz).2.2 haz) J ⟨le_rfl, hJI, haJ⟩
  have hamem : ∀ X : Ideal R, N ≤ X → X ≤ I → ¬ X ≤ N → a ∈ X := fun X hNX hXI hXN => by
    by_contra haX
    exact hXN (hNmax ⟨hJN.trans hNX, hXI, haX⟩ hNX)
  have hI' : I ≤ N ⊔ maximalIdeal R * I := hIJ.trans (sup_le_sup_right hJN _)
  -- one step
  have step : ∀ c : R, a ∈ N ⊔ Ideal.span {c} * I →
      ∃ t ∈ maximalIdeal R, a ∈ N ⊔ Ideal.span {c * t} * I := by
    intro c hc
    have hle : Ideal.span {c} * I ≤ N ⊔ Ideal.span {c} * (maximalIdeal R * I) :=
      (Ideal.mul_mono_right hI').trans (by
        rw [Ideal.mul_sup]; exact sup_le_sup_right Ideal.mul_le_right _)
    have hc' : a ∈ N ⊔ Ideal.span {c} * (maximalIdeal R * I) :=
      (sup_le le_sup_left hle) hc
    have hex : ∃ m ∈ maximalIdeal R, ∃ i ∈ I, c * (m * i) ∉ N := by
      by_contra! hall
      have hY : maximalIdeal R * I ≤ Submodule.comap (LinearMap.mulLeft R c) N :=
        Ideal.mul_le.mpr fun m hm i hi => by
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply]; exact hall m hm i hi
      have : Ideal.span {c} * (maximalIdeal R * I) ≤ N :=
        Ideal.span_singleton_mul_le_iff.mpr fun z hz => by
          have := hY hz
          rwa [Submodule.mem_comap, LinearMap.mulLeft_apply] at this
      exact haN ((sup_le le_rfl this) hc')
    obtain ⟨m, hm, i, hi, hcmi⟩ := hex
    have haX := hamem (N ⊔ Ideal.span {c * (m * i)}) le_sup_left
      (sup_le hNI (Ideal.span_le.mpr (by
        rintro _ rfl; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hi))))
      fun h => hcmi (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    obtain ⟨n, hn, w, hw, rfl⟩ := Submodule.mem_sup.mp haX
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    refine ⟨r * m, Ideal.mul_mem_left _ _ hm, Submodule.add_mem_sup hn ?_⟩
    have : r * (c * (m * i)) = c * (r * m) * i := by ring
    rw [this]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hi
  choose! tf htf hatf using step
  have h1 : a ∈ N ⊔ Ideal.span {(1 : R)} * I := by
    rw [Ideal.span_singleton_one, Ideal.top_mul]; exact Ideal.mem_sup_right haI
  let c : ℕ → R := fun k => Nat.rec (motive := fun _ => R) 1 (fun _ x => x * tf x) k
  have hct : ∀ n, c (n + 1) = c n * tf (c n) := fun n => rfl
  have hcmem : ∀ n, a ∈ N ⊔ Ideal.span {c n} * I := by
    intro n
    induction n with
    | zero => exact h1
    | succ n ih => rw [hct]; exact hatf _ ih
  let t : ℕ → R := fun n => tf (c n)
  have ht : ∀ n, t n ∈ maximalIdeal R := fun n => htf _ (hcmem n)
  have hanti : Antitone fun n => Ideal.span {c n} * I := antitone_nat_of_succ_le fun n =>
    Ideal.mul_mono_left (by
      rw [hct, Ideal.span_singleton_le_span_singleton]; exact dvd_mul_right _ _)
  have := iInf_sup_le hab N _ hanti ((Submodule.mem_iInf _).mpr fun n => hcmem n)
  obtain ⟨n, hn, w, hw, hnw⟩ := Submodule.mem_sup.mp this
  have hw0 : w = 0 := eq_zero_of_forall_mem_span hacc c t hct ht fun k =>
    Ideal.mul_le_left ((Submodule.mem_iInf _).mp hw k)
  exact haN (by rw [← hnw, hw0, add_zero]; exact hn)

/-- In a non-Noetherian local AB5\* domain there is a divisibility chain `zₙ = zₙ₊₁ ρₙ` with
`z₀ ≠ 0` and every `ρₙ` a nonzero nonunit. -/
theorem exists_divisibility_chain [IsDomain R] [IsLocalRing R] (hab : IsAB5Star R R)
    (hN : ¬ IsNoetherianRing R) :
    ∃ z ρ : ℕ → R, z 0 ≠ 0 ∧ (∀ n, z n = z (n + 1) * ρ n) ∧ ∀ n, ρ n ≠ 0 ∧ ¬ IsUnit (ρ n) := by
  have hnwf : ¬ WellFoundedGT {I : Ideal R // I.IsPrincipal} :=
    fun h => hN (isNoetherianRing_of_wellFoundedGT hab h)
  rw [WellFoundedGT, wellFounded_iff_isEmpty_descending_chain,
    not_isEmpty_iff] at hnwf
  obtain ⟨⟨f, hf⟩⟩ := hnwf
  have hgen : ∀ n, ∃ w : R, (f n : Ideal R) = Ideal.span {w} := fun n =>
    ⟨_, ((f n).property.span_singleton_generator).symm⟩
  choose w hw using hgen
  have hlt : ∀ n, Ideal.span {w n} < Ideal.span {w (n + 1)} := fun n => by
    rw [← hw, ← hw]; exact hf n
  have hdiv : ∀ n, ∃ c, w n = w (n + 1) * c := fun n =>
    (Ideal.mem_span_singleton'.mp ((hlt n).le (Ideal.mem_span_singleton_self _))).imp
      fun c hc => by rw [← hc, mul_comm]
  choose c hc using hdiv
  have hw0 : ∀ n, w (n + 1) ≠ 0 := fun n h0 => by
    have := hlt n
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at this
    exact not_lt_bot this
  refine ⟨fun n => w (n + 1), fun n => c (n + 1), hw0 0, fun n => hc (n + 1), fun n => ⟨?_, ?_⟩⟩
  · intro h0; exact hw0 n (by rw [hc (n + 1)]; simp only at h0; rw [h0, mul_zero])
  · intro hu
    have := (hlt (n + 1)).ne
    exact this (by rw [hc (n + 1), Ideal.span_singleton_mul_right_unit hu])

/-! ### Localization at a prime avoiding `a` -/

/-- No sequence `yᵢ ∈ aⁱR` has `yᵢ ∉ Σ_{j<i} yⱼR` for all `i`, when `L a = 0` in a local AB5\*
ring: thinning the sequence out produces an ideal antichain. -/
theorem false_of_null_seq [IsLocalRing R] (hab : IsAB5Star R R) {a : R} (ha : powInf a = ⊥)
    {y : ℕ → R} (hy : ∀ i, y i ∈ Ideal.span {a ^ i}) (hind : ∀ i, y i ∉ piece y i) : False := by
  have hclosed : ∀ i, ∃ N, y i ∉ piece y i ⊔ Ideal.span {a ^ N} := by
    intro i
    by_contra! h
    exact hind i (mem_of_forall_mem_sup hab ha _ h)
  choose N hN using hclosed
  let n : ℕ → ℕ := fun l => Nat.rec 0 (fun _ k => max (k + 1) (N k)) l
  have hsucc : ∀ l, n (l + 1) = max (n l + 1) (N (n l)) := fun l => rfl
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun l => by
    rw [hsucc]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  refine not_antichain hab (fun l => y (n l)) fun l hl => hN (n l) ?_
  refine (Ideal.span_le.mpr ?_) hl
  rintro _ ⟨m, hm, rfl⟩
  rcases lt_or_gt_of_ne (show m ≠ l from hm) with hlt | hgt
  · exact Ideal.mem_sup_left (Ideal.subset_span ⟨n m, hmono hlt, rfl⟩)
  · refine Ideal.mem_sup_right (span_pow_antitone a ?_ (hy (n m)))
    calc N (n l) ≤ n (l + 1) := by rw [hsucc]; exact le_max_right _ _
      _ ≤ n m := hmono.monotone (show l + 1 ≤ m by omega)

/-- If `L a = 0` in a local AB5\* ring, every ideal `J` has an `n`
and a finitely generated `J₀ ≤ J` with `J ∩ aⁿR ≤ J₀`. -/
theorem exists_fg_inf_le [IsLocalRing R] (hab : IsAB5Star R R) {a : R} (ha : powInf a = ⊥)
    (J : Ideal R) : ∃ n : ℕ, ∃ J₀ : Ideal R, J₀.FG ∧ J₀ ≤ J ∧ J ⊓ Ideal.span {a ^ n} ≤ J₀ := by
  classical
  by_contra! h
  have pick : ∀ (n : ℕ) (s : Finset R), (s : Set R) ⊆ J →
      ∃ y ∈ J ⊓ Ideal.span {a ^ n}, y ∉ Ideal.span (s : Set R) := by
    intro n s hs
    have := h n (Ideal.span s) ⟨s, rfl⟩ (Ideal.span_le.mpr hs)
    exact Set.not_subset.mp this
  choose g hgJ hgn using pick
  let seq : ℕ → {s : Finset R // (s : Set R) ⊆ J} := fun k => Nat.rec ⟨∅, by simp⟩
    (fun n s => ⟨insert (g n s.val s.property) s.val, by
      rw [Finset.coe_insert]
      exact Set.insert_subset ((hgJ n s.val s.property).1) s.property⟩) k
  let y : ℕ → R := fun n => g n (seq n).val (seq n).property
  have hseq : ∀ n, ((seq n).val : Set R) = y '' Set.Iio n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change ((insert (y n) (seq n).val : Finset R) : Set R) = _
      rw [Finset.coe_insert, ih]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_Iio]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact Or.inr ⟨i, h, rfl⟩
        · exact Or.inl rfl
  refine false_of_null_seq hab ha (y := y) (fun i => (hgJ i _ _).2) fun i hi => ?_
  refine hgn i (seq i).val (seq i).property ?_
  change y i ∈ Ideal.span ((seq i).val : Set R)
  rw [hseq]
  exact hi

/-- If `L a = 0` in a local AB5\* ring and `a ∉ P`, then `R_P` is Noetherian. -/
theorem isNoetherianRing_localization [IsLocalRing R] (hab : IsAB5Star R R) {a : R}
    (ha : powInf a = ⊥) (P : Ideal R) [P.IsPrime] (haP : a ∉ P) :
    IsNoetherianRing (Localization.AtPrime P) := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro b
  let f := algebraMap R (Localization.AtPrime P)
  obtain ⟨n, J₀, hfg, hle, hJ⟩ := exists_fg_inf_le hab ha (b.comap f)
  have hb : b = J₀.map f := by
    refine le_antisymm ?_ ?_
    · have hmc : (b.comap f).map f = b :=
        IsLocalization.map_under P.primeCompl (Localization.AtPrime P) b
      rw [← hmc, Ideal.map_le_iff_le_comap]
      intro j hj
      have hmem : a ^ n * j ∈ J₀ :=
        hJ ⟨Ideal.mul_mem_left _ _ hj, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩
      have hu : IsUnit (f (a ^ n)) := IsLocalization.map_units (Localization.AtPrime P)
        (⟨a ^ n, fun h => haP (‹P.IsPrime›.mem_of_pow_mem n h)⟩ : P.primeCompl)
      have := Ideal.mem_map_of_mem f hmem
      rw [map_mul] at this
      exact (Ideal.unit_mul_mem_iff_mem _ hu).mp this
    · rw [Ideal.map_le_iff_le_comap]; exact hle
  rw [hb]
  exact hfg.map f

/-! ### Finiteness of the spectrum -/

/-- In a local AB5\* domain with `L x = 0` for every nonzero nonunit `x`, a nonzero non-maximal
prime is minimal over any `z ≠ 0` lying in every nonzero prime. -/
theorem mem_minimalPrimes_of_forall [IsDomain R] [IsLocalRing R] (hab : IsAB5Star R R)
    (hL : ∀ x : R, x ≠ 0 → ¬ IsUnit x → powInf x = ⊥) {z : R} (hz : z ≠ 0)
    (hzP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → z ∈ P) (P : Ideal R) [hP : P.IsPrime]
    (hP0 : P ≠ ⊥) (hPm : P ≠ IsLocalRing.maximalIdeal R) :
    P ∈ (Ideal.span {z}).minimalPrimes := by
  refine ⟨⟨hP, Ideal.span_le.mpr (by simpa using hzP P hP hP0)⟩, ?_⟩
  rintro P' ⟨hP', hzP'⟩ hP'P
  by_contra hne
  have hlt : P' < P := lt_of_le_of_ne hP'P fun h => hne (h ▸ le_rfl)
  obtain ⟨a, ham, haP⟩ : ∃ a ∈ IsLocalRing.maximalIdeal R, a ∉ P := by
    by_contra! h
    exact hPm (le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) h)
  have ha0 : a ≠ 0 := fun h => haP (h ▸ zero_mem P)
  have hNoeth := isNoetherianRing_localization hab (hL a ha0 ham) P haP
  let A := Localization.AtPrime P
  let f := algebraMap R A
  have hinj : Function.Injective f := IsLocalization.injective A P.primeCompl_le_nonZeroDivisors
  have hdisj : Disjoint (P.primeCompl : Set R) P' := by
    rw [Set.disjoint_left]; intro x hx hx'; exact hx (hP'P hx')
  let P₁ : Ideal A := P'.map f
  have hP₁ : P₁.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl A P' hP' hdisj
  have hP₁c : P₁.comap f = P' :=
    IsLocalization.under_map_of_isPrime_disjoint P.primeCompl A hP' hdisj
  have hMc : (IsLocalRing.maximalIdeal A).comap f = P :=
    IsLocalization.AtPrime.under_maximalIdeal A P
  have hP'0 : P' ≠ ⊥ := fun h => hz (by
    have := hzP' (Ideal.mem_span_singleton_self z); rwa [h] at this)
  have h1 : ⊥ < P₁ := bot_lt_iff_ne_bot.mpr fun h => hP'0 (by
    rw [← hP₁c, h, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot f).mp hinj])
  have h2 : P₁ < IsLocalRing.maximalIdeal A := lt_of_le_of_ne
    (IsLocalRing.le_maximalIdeal hP₁.ne_top) fun h => by
      rw [← hP₁c, h, hMc] at hlt; exact lt_irrefl _ hlt
  obtain ⟨Q, hQ, hQ0, hzQ⟩ := exists_isPrime_ne_bot_notMem
    (show f z ≠ 0 from fun h => hz (hinj (h.trans (map_zero f).symm))) h1 h2
  refine hzQ ?_
  have hQc : (Q.comap f).IsPrime := Ideal.comap_isPrime f Q
  refine Ideal.mem_comap.mp (hzP _ hQc fun h => hQ0 ?_)
  have hmc : (Q.comap f).map f = Q := IsLocalization.map_under P.primeCompl A Q
  rw [← hmc, h, Ideal.map_bot]

/-- A non-Noetherian local AB5\* domain in which `⋂ₙ xⁿR = 0` for every nonzero
nonunit `x` has finitely many primes. -/
theorem finite_primeSpectrum [IsDomain R] [IsLocalRing R] (hab : IsAB5Star R R)
    (hL : ∀ x : R, x ≠ 0 → ¬ IsUnit x → powInf x = ⊥) (hN : ¬ IsNoetherianRing R) :
    Finite (PrimeSpectrum R) := by
  obtain ⟨z, ρ, hz0, hz, hρ⟩ := exists_divisibility_chain hab hN
  have hρL : ∀ n, powInf (ρ n) = ⊥ := fun n => hL _ (hρ n).1 (hρ n).2
  have hzP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → z 0 ∈ P := by
    intro P hP hP0
    by_contra hz0P
    obtain ⟨y, hyP, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    let Q : ℕ → Ideal R := fun k =>
      { carrier := {r | ∃ j : ℕ, z 0 ^ j * r ∈ Ideal.span {y ^ k}}
        add_mem' := by
          rintro r s ⟨j, hj⟩ ⟨i, hi⟩
          refine ⟨j + i, ?_⟩
          have : z 0 ^ (j + i) * (r + s) = z 0 ^ i * (z 0 ^ j * r) + z 0 ^ j * (z 0 ^ i * s) := by
            ring
          rw [this]
          exact add_mem (Ideal.mul_mem_left _ _ hj) (Ideal.mul_mem_left _ _ hi)
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c r ⟨j, hj⟩
          refine ⟨j, ?_⟩
          have : z 0 ^ j * (c • r) = c * (z 0 ^ j * r) := by rw [smul_eq_mul]; ring
          rw [this]
          exact Ideal.mul_mem_left _ _ hj }
    have hmemQ : ∀ k r, r ∈ Q k ↔ ∃ j : ℕ, z 0 ^ j * r ∈ Ideal.span {y ^ k} := fun _ _ => Iff.rfl
    refine false_of_saturated_chain hab hz hρL Q (fun k => lt_of_le_of_ne ?_ ?_) ?_
    · intro r hr
      obtain ⟨j, hj⟩ := (hmemQ _ _).mp hr
      exact (hmemQ _ _).mpr ⟨j, span_pow_antitone y (Nat.le_succ k) hj⟩
    · intro heq
      have hyk : y ^ k ∈ Q k := (hmemQ _ _).mpr ⟨0, by simp⟩
      rw [← heq] at hyk
      obtain ⟨j, hj⟩ := (hmemQ _ _).mp hyk
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hj
      have hyk0 : y ^ k ≠ 0 := pow_ne_zero _ hy0
      have : z 0 ^ j = y * t := by
        apply mul_right_cancel₀ hyk0
        rw [← ht]; ring
      exact hz0P (hP.mem_of_pow_mem j (this ▸ Ideal.mul_mem_right _ _ hyP))
    · intro k r ⟨j, hj⟩
      exact ⟨j + 1, by rw [pow_succ, mul_assoc]; exact hj⟩
  have hfin := finite_minimalPrimes hab (Ideal.span {z 0})
  have hsub : (Set.range PrimeSpectrum.asIdeal : Set (Ideal R)) ⊆
      {⊥, IsLocalRing.maximalIdeal R} ∪ (Ideal.span {z 0}).minimalPrimes := by
    rintro _ ⟨p, rfl⟩
    by_cases h0 : p.asIdeal = ⊥
    · exact Or.inl (Or.inl h0)
    by_cases hm : p.asIdeal = IsLocalRing.maximalIdeal R
    · exact Or.inl (Or.inr hm)
    exact Or.inr (mem_minimalPrimes_of_forall hab hL hz0 hzP p.asIdeal h0 hm)
  have : Finite (Set.range (PrimeSpectrum.asIdeal (R := R))) :=
    ((Set.toFinite _).union hfin |>.subset hsub).to_subtype
  exact Finite.of_injective (fun p => (⟨p.asIdeal, p, rfl⟩ : Set.range PrimeSpectrum.asIdeal))
    fun p q h => PrimeSpectrum.ext (congrArg Subtype.val h)

end AB5Ring

end DartLean
