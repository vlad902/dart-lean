module

public import DartLean.Slop.Excellence.J2LinearlyCompactDomain
public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.Excellence.J2LinearlyCompactHelpers
public import DartLean.Slop.Valuation.FGCHelpers

@[expose] public section

/-! # J-2 linearly compact rings with ACC on annihilators are Noetherian

Core of `T_101280`.  All rings are commutative; "linearly compact" is `P_170.left`, "ACC
annihilator" is `P_89.left`.

* `J2LC.map_le_maximalIdeal_mul_map` (no linear compactness, no domain): let `(D, 𝔪)` be a J-2 local
  ring and `I` an ideal with `I = 𝔪 I` and `D ⧸ I` Noetherian and `𝔪`-adically complete.  Then
  `I_P = P I_P` for every prime `P ⊇ I`.  For `P = 𝔪` this is the hypothesis; for `P ≠ 𝔪` it is
  the second half of `J2LocalDomain.false_of_cone` (`exists_dvr` on `D ⧸ P`, then `final_step`),
  which never used that `D` is a domain.
* `J2LC.eq_bot_of_forall_map_le` — the annihilator argument.  Let `(R, 𝔪)` be local with ACC on
  annihilators, `N` an ideal contained in every prime with `R ⧸ N` Noetherian, and `M` an ideal
  with `N M = 0` and `M_P = P M_P` for every prime `P`.  Then `M = 0`.  Induction on the height of
  `P / N` in `R ⧸ N` shows `M_P = 0` for every `P`: if `M_Q = 0` for all `Q ⊊ P`, then for
  `y ∈ M` the annihilator `ann y ⊇ N` has `P` as its only prime below `P`, so (in the Noetherian
  ring `R ⧸ N`) some `s ∉ P` and `k` have `s Pᵏ y = 0`; the annihilators `ann (Pᵏ)` stabilise at
  some `K`, so `Pᴷ M_P = 0`, and `M_P = Pᴷ M_P` gives `M_P = 0`.  At `P = 𝔪` this is `M = 0`.
* `J2LC.isNoetherianRing_of_isJ2_of_P_170_of_P_89_of_isLocalRing` — the local case with
  `N = 𝔪^ω`: `R ⧸ N` is complete Noetherian and `N = 𝔪N` (`J2LinearlyCompactDomain.lean`); `N`
  lies in every prime (every `R ⧸ P` is a J-2 linearly compact domain, so `(𝔪/P)^ω = 0`), so `N`
  is nil, hence nilpotent (Herstein–Small, `FisherNil.isNilpotent_of_acc_both`); apply the
  annihilator argument to `M = Nʲ` for `j = n, n - 1, …, 1`, where `Nⁿ⁺¹ = 0`.
* `J2LC.isNoetherianRing_of_isJ2_of_P_170_of_P_89` — the global case: a linearly compact ring is
  semiperfect, so a finite product of local rings `R ⧸ (1 - e)`, each J-2, linearly compact and with
  ACC on annihilators.
-/

universe u

namespace DartLean

namespace J2LC

open IsLocalRing

section Layer

variable {D : Type u} [CommRing D] [IsLocalRing D]

/-- **`I_P = P I_P`.**  A J-2 local ring `(D, 𝔪)` with an ideal `I = 𝔪 I` such that `D ⧸ I` is
Noetherian and `𝔪`-adically complete has `I_P = P I_P` for every prime `P ⊇ I`.  The case
`P ≠ 𝔪` is the second half of `J2LocalDomain.false_of_cone`, which does not use that `D` is a
domain. -/
theorem map_le_maximalIdeal_mul_map (hJ : IsJ2 D) (I : Ideal D)
    (ha : I ≤ maximalIdeal D * I) (hb : IsNoetherianRing (D ⧸ I))
    (hc : IsAdicComplete ((maximalIdeal D).map (Ideal.Quotient.mk I)) (D ⧸ I))
    (P : Ideal D) [hPp : P.IsPrime] (hIP : I ≤ P) :
    I.map (algebraMap D (Localization.AtPrime P)) ≤
      maximalIdeal (Localization.AtPrime P) * I.map (algebraMap D (Localization.AtPrime P)) := by
  classical
  set A := Localization.AtPrime P
  set fA := algebraMap D A
  by_contra hrankA
  -- the case `P = 𝔪`
  by_cases hPm : P = maximalIdeal D
  · apply hrankA
    have := Ideal.map_mono (f := fA) ha
    rwa [Ideal.map_mul, ← hPm, Localization.AtPrime.map_eq_maximalIdeal] at this
  -- `B = D ⧸ P`
  set B := D ⧸ P
  have hBnf : ¬ IsField B := by
    intro h
    have : P.IsMaximal := Ideal.Quotient.maximal_of_isField P h
    exact hPm (IsLocalRing.eq_maximalIdeal this)
  have : IsNoetherianRing B := isNoetherianRing_of_surjective (D ⧸ I) B
    (Ideal.Quotient.factor hIP) (Ideal.Quotient.factor_surjective hIP)
  have : IsLocalRing B := .of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  set K := P.ResidueField
  obtain ⟨B'', hB''fg, 𝔓, h𝔓, h𝔪𝔓, hDVR⟩ :=
    J2LocalDomain.exists_dvr (B := B) (K := K) (J2LocalDomain.P_139_quotient I hb hc P hIP) hBnf
  obtain ⟨s, hs⟩ := hB''fg
  -- the residue map and lifts
  have hDK : ∀ d : D, algebraMap A K (fA d) = algebraMap B K (Ideal.Quotient.mk P d) := by
    intro d
    rw [← IsScalarTower.algebraMap_apply D A K, IsScalarTower.algebraMap_apply D B K,
      Ideal.Quotient.algebraMap_eq]
  choose lift hlift using fun y : K => IsLocalRing.residue_surjective (R := A) y
  set D'' : Subalgebra D A := Algebra.adjoin D ((s.image lift : Finset A) : Set A)
  have hρmem : ∀ x : D'', algebraMap A K x ∈ B'' := by
    intro x
    have hle : D'' ≤ (B''.restrictScalars D).comap (IsScalarTower.toAlgHom D A K) := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      change algebraMap A K (lift t) ∈ B''
      rw [show algebraMap A K (lift t) = t from hlift t, ← hs]
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr ht)
    exact hle x.property
  let ρ : D'' →+* B'' := ((algebraMap A K).comp (D''.val : D'' →+* A)).codRestrict B'' hρmem
  have hρ : ∀ x : D'', (ρ x : K) = algebraMap A K x := fun _ => rfl
  have hρsurj : Function.Surjective ρ := by
    rintro ⟨k, hk⟩
    suffices H : ∃ d : D'', algebraMap A K d = k by
      obtain ⟨d, hd⟩ := H; exact ⟨d, Subtype.ext hd⟩
    have hk' : k ∈ Algebra.adjoin B (s : Set K) := hs ▸ hk
    clear hk
    induction hk' using Algebra.adjoin_induction with
    | mem y hy =>
      exact ⟨⟨lift y, Algebra.subset_adjoin (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)))⟩, hlift y⟩
    | algebraMap b =>
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨algebraMap D D'' d, hDK d⟩
    | add x y _ _ hx hy =>
      obtain ⟨d, hd⟩ := hx; obtain ⟨e, he⟩ := hy
      exact ⟨d + e, by rw [Subalgebra.coe_add, map_add, hd, he]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨d, hd⟩ := hx; obtain ⟨e, he⟩ := hy
      exact ⟨d * e, by rw [Subalgebra.coe_mul, map_mul, hd, he]⟩
  have hρD : ∀ d : D, ρ (algebraMap D D'' d) = algebraMap B B'' (Ideal.Quotient.mk P d) :=
    fun d => Subtype.ext (hDK d)
  -- the final step, with `Λ = D''_𝔔` and `V = B''_𝔓`
  refine J2LocalDomain.final_step (Λ := Localization.AtPrime (𝔓.comap ρ))
    (V := Localization.AtPrime 𝔓) hJ
    ((Subalgebra.fg_iff_finiteType _).mp ⟨_, rfl⟩) I ha hb ρ hρsurj 𝔓
    (fun i hi => by rw [hρD, Ideal.Quotient.eq_zero_iff_mem.mpr (hIP hi), map_zero])
    (fun m hm => by
      rw [hρD]
      apply h𝔪𝔓
      apply Ideal.mem_map_of_mem
      rw [mem_maximalIdeal]
      exact fun hu => (mem_maximalIdeal m).mp hm (J2LocalDomain.isUnit_of_isUnit_mk P hu))
    (D''.val : D'' →+* A) (fun e he => ?_) (fun d hd => ?_) ?_
  · by_contra hne
    apply he
    have h0 : ρ e = 0 := by
      apply Subtype.ext
      rw [hρ, ZeroMemClass.coe_zero]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hne)
    rw [h0]; exact 𝔓.zero_mem
  · rw [← IsLocalRing.residue_eq_zero_iff]
    have := congrArg Subtype.val hd
    rwa [hρ, ZeroMemClass.coe_zero] at this
  · exact hrankA

end Layer

section Annihilator

variable {R : Type u} [CommRing R]

/-- **Local torsion.**  Let `N ≤ P` with `R ⧸ N` Noetherian, `P` prime, and `J ⊇ N` an ideal such
that `P` is the only prime between `J` and `P`.  Then some `s ∉ P` has `s Pᵏ ⊆ J` for some `k`. -/
theorem exists_mul_pow_le {N J P : Ideal R} [hP : P.IsPrime] (hN : IsNoetherianRing (R ⧸ N))
    (hNJ : N ≤ J) (hNP : N ≤ P)
    (hJP : ∀ Q : Ideal R, Q.IsPrime → J ≤ Q → Q ≤ P → Q = P) :
    ∃ s, s ∉ P ∧ ∃ k : ℕ, ∀ p ∈ P ^ k, s * p ∈ J := by
  classical
  set π := Ideal.Quotient.mk N
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π = N := Ideal.mk_ker
  set J' := J.map π
  set P' := P.map π
  have hP' : P'.IsPrime := Ideal.map_isPrime_of_surjective hπ (by rw [hker]; exact hNP)
  have hcomapP : P'.comap π = P := by
    rw [Ideal.comap_map_of_surjective' _ hπ, hker, sup_eq_left.mpr hNP]
  have hcomapJ : J'.comap π = J := by
    rw [Ideal.comap_map_of_surjective' _ hπ, hker, sup_eq_left.mpr hNJ]
  -- minimal primes of `J'` below `P'` equal `P'`
  have hbelow : ∀ Q ∈ J'.minimalPrimes, Q ≤ P' → Q = P' := by
    intro Q hQ hQP
    have hQp : Q.IsPrime := hQ.1.1
    have h1 : Q.comap π = P := hJP _ (Ideal.comap_isPrime π Q)
      (hcomapJ ▸ Ideal.comap_mono hQ.1.2) (hcomapP ▸ Ideal.comap_mono hQP)
    rw [← Ideal.map_comap_of_surjective π hπ Q, h1]
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (R ⧸ N) J'
  set T := hfin.toFinset.filter (fun Q => ¬ Q ≤ P')
  have hch : ∀ Q ∈ T, ∃ x ∈ Q, x ∉ P' := fun Q hQ => by
    have := (Finset.mem_filter.mp hQ).2
    exact Set.not_subset.mp this
  choose! g hgQ hgP using hch
  set s' := ∏ Q ∈ T, g Q
  have hs' : s' ∉ P' := by
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨Q, hQ, h⟩
    exact hgP Q hQ h
  have hrad : Ideal.span {s'} * P' ≤ J'.radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mul_le]
    intro a ha b hb
    rw [Submodule.mem_sInf]
    intro Q hQ
    by_cases hQP : Q ≤ P'
    · rw [hbelow Q hQ hQP]; exact P'.mul_mem_left a hb
    · have hQT : Q ∈ T := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hQ, hQP⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      have hs'Q : s' ∈ Q := by
        obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem g hQT
        rw [show s' = g Q * d from hd]
        exact Ideal.mul_mem_right _ _ (hgQ Q hQT)
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hs'Q)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (IsNoetherian.noetherian _)
  obtain ⟨s₀, hs₀⟩ := hπ s'
  refine ⟨s₀ ^ k, fun h => hs' ?_, k, fun p hp => ?_⟩
  · have : π (s₀ ^ k) ∈ P' := Ideal.mem_map_of_mem π h
    rw [map_pow, hs₀] at this
    exact hP'.mem_of_pow_mem k this
  · rw [← hcomapJ, Ideal.mem_comap]
    apply hk
    rw [mul_pow, map_mul, map_pow, hs₀]
    refine Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k) ?_
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem π hp

/-- **Stabilisation.**  With ACC on annihilators, the chain `ann (Pᵏ)` stabilises. -/
theorem exists_leftAnnihilator_pow_stable (hacc : P_89.left R) (P : Ideal R) :
    ∃ K : ℕ, ∀ k, leftAnnihilator ((P ^ k : Ideal R) : Set R) ≤
      leftAnnihilator ((P ^ K : Ideal R) : Set R) := by
  have := wellFoundedGT_leftAnnihilatorPoset hacc
  have hmono : ∀ {i j : ℕ}, i ≤ j → leftAnnihilator ((P ^ i : Ideal R) : Set R) ≤
      leftAnnihilator ((P ^ j : Ideal R) : Set R) := fun hij r hr x hx =>
    hr x (Ideal.pow_le_pow_right hij hx)
  let a : ℕ →o LeftAnnihilatorPoset R :=
    ⟨fun k => ⟨leftAnnihilator ((P ^ k : Ideal R) : Set R), _, rfl⟩, fun i j hij => hmono hij⟩
  obtain ⟨K, hK⟩ := WellFoundedGT.monotone_chain_condition a
  refine ⟨K, fun k => ?_⟩
  rcases le_total k K with h | h
  · exact hmono h
  · exact (congrArg Subtype.val (hK k h)).symm.le

variable [IsLocalRing R]

/-- **The annihilator argument.**  `(R, 𝔪)` local with ACC on annihilators, `N` an ideal in every
prime with `R ⧸ N` Noetherian, `M` an ideal with `N M = 0` and `M_P = P M_P` at every prime `P`:
then `M = 0`. -/
theorem eq_bot_of_forall_map_le (hacc : P_89.left R) (N M : Ideal R)
    (hNP : ∀ P : Ideal R, P.IsPrime → N ≤ P) (hN : IsNoetherianRing (R ⧸ N))
    (hNM : N * M = ⊥)
    (hdiv : ∀ (P : Ideal R) [P.IsPrime], M.map (algebraMap R (Localization.AtPrime P)) ≤
      maximalIdeal (Localization.AtPrime P) * M.map (algebraMap R (Localization.AtPrime P))) :
    M = ⊥ := by
  classical
  set π := Ideal.Quotient.mk N
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hN𝔪 : N ≤ maximalIdeal R := hNP _ (maximalIdeal.isMaximal R).isPrime
  have : Nontrivial (R ⧸ N) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hN𝔪)
  have : IsLocalRing (R ⧸ N) := .of_surjective' π hπ
  have hcomap : ∀ P : Ideal R, P.IsPrime → (P.map π).comap π = P := fun P hP => by
    rw [Ideal.comap_map_of_surjective' _ hπ, Ideal.mk_ker, sup_eq_left.mpr (hNP P hP)]
  -- `Z P`: `M_P = 0`
  have key : ∀ (h : ℕ∞) (P : Ideal R), P.IsPrime → (P.map π).height = h →
      ∀ y ∈ M, ∃ s, s ∉ P ∧ s * y = 0 := by
    intro h
    induction h using WellFoundedLT.induction with
    | _ h ih =>
    intro P hP hPh y hy
    have hP' : (P.map π).IsPrime :=
      Ideal.map_isPrime_of_surjective hπ (by rw [Ideal.mk_ker]; exact hNP P hP)
    -- every `Q ⊊ P` has `M_Q = 0`
    have hZ : ∀ Q : Ideal R, Q.IsPrime → Q < P → ∀ y ∈ M, ∃ s, s ∉ Q ∧ s * y = 0 := by
      intro Q hQ hQP
      have hQ' : (Q.map π).IsPrime :=
        Ideal.map_isPrime_of_surjective hπ (by rw [Ideal.mk_ker]; exact hNP Q hQ)
      have hlt : Q.map π < P.map π := by
        refine lt_of_le_of_ne (Ideal.map_mono hQP.le) fun heq => hQP.ne ?_
        rw [← hcomap Q hQ, heq, hcomap P hP]
      exact ih _ (hPh ▸ Ideal.height_strict_mono_of_isPrime_of_isPrime hlt) Q hQ rfl
    -- local torsion of every element
    have htor : ∀ y ∈ M, ∃ s, s ∉ P ∧ ∃ k : ℕ, ∀ p ∈ P ^ k, s * p * y = 0 := by
      intro y hy
      have hNJ : N ≤ leftAnnihilator ({y} : Set R) := fun n hn x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        have := Ideal.mul_mem_mul hn hy
        rwa [hNM, Ideal.mem_bot] at this
      obtain ⟨s, hs, k, hk⟩ := exists_mul_pow_le (P := P) hN hNJ (hNP P hP) fun Q hQ hJQ hQP => by
        by_contra hne
        obtain ⟨t, ht, hty⟩ := hZ Q hQ (lt_of_le_of_ne hQP hne) y hy
        exact ht (hJQ (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact hty))
      exact ⟨s, hs, k, fun p hp => hk p hp y rfl⟩
    obtain ⟨K, hK⟩ := exists_leftAnnihilator_pow_stable hacc P
    set A := Localization.AtPrime P
    set f := algebraMap R A
    have hbot : (P ^ K * M).map f = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mul_le]
      intro p hp z hz
      obtain ⟨s, hs, k, hk⟩ := htor z hz
      have hsz : s * z ∈ leftAnnihilator ((P ^ K : Ideal R) : Set R) :=
        hK k (show s * z ∈ leftAnnihilator ((P ^ k : Ideal R) : Set R) from fun x hx => by
          have := hk x hx
          rw [mul_comm s x, mul_assoc] at this
          rw [mul_comm]; exact this)
      rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff P.primeCompl]
      refine ⟨⟨s, hs⟩, ?_⟩
      have := hsz p hp
      change s * (p * z) = 0
      rw [mul_left_comm]
      rw [mul_comm] at this
      exact this
    have hM : M.map f = ⊥ := by
      refine le_bot_iff.mp ?_
      calc M.map f ≤ maximalIdeal A ^ K * M.map f :=
            J2LocalDomain.le_pow_mul_of_le_mul (hdiv P) K
        _ = (P ^ K * M).map f := by
            rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_mul, Ideal.map_pow]
        _ = ⊥ := hbot
        _ ≤ ⊥ := le_rfl
    have : f y = 0 := by
      have := Ideal.mem_map_of_mem f hy
      rwa [hM, Ideal.mem_bot] at this
    obtain ⟨⟨s, hs⟩, hsy⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl A y).mp this
    exact ⟨s, hs, hsy⟩
  refine le_bot_iff.mp fun y hy => ?_
  obtain ⟨s, hs, hsy⟩ := key _ (maximalIdeal R) (maximalIdeal.isMaximal R).isPrime rfl y hy
  have hu : IsUnit s := by
    by_contra h; exact hs ((mem_maximalIdeal s).mpr h)
  rw [Ideal.mem_bot]
  simpa [hu.mul_right_eq_zero] using hsy

end Annihilator

section Local

variable {R : Type u} [CommRing R]

/-- ACC on annihilators passes to the factor `R ⧸ (1 - e)` (`≅ e R`) of an idempotent `e`. -/
theorem P_89_left_quotient_span_one_sub {e : R} (he : IsIdempotentElem e) (h : P_89.left R) :
    P_89.left (R ⧸ Ideal.span {1 - e}) := by
  set π := Ideal.Quotient.mk (Ideal.span {1 - e})
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hee : e * e = e := he.eq
  have hπ0 : ∀ x : R, π x = 0 ↔ e * x = 0 := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨s, rfl⟩; linear_combination (-s) * hee
    · intro h; exact ⟨x, by linear_combination (-1 : R) * h⟩
  intro g hg hmono
  choose Y hY using hg
  obtain ⟨n, hn⟩ := h (fun n => π ⁻¹' g n)
    (fun n => ⟨{z | ∃ x, π x ∈ Y n ∧ z = x * e}, by
      ext a
      simp only [Set.mem_preimage, hY n, Set.mem_ofPred_eq]
      constructor
      · rintro ha z ⟨x, hx, rfl⟩
        have := (hπ0 (a * x)).mp (by rw [map_mul]; exact ha _ hx)
        linear_combination this
      · intro ha y hy
        obtain ⟨x, rfl⟩ := hπ y
        rw [← map_mul, hπ0]
        have := ha (x * e) ⟨x, hy, rfl⟩
        linear_combination this⟩)
    (fun n => Set.preimage_mono (hmono n))
  refine ⟨n, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := hπ y
  exact hn hy

/-- **The local case.**  A J-2 linearly compact local ring with ACC on annihilators is
Noetherian. -/
theorem isNoetherianRing_of_isJ2_of_P_170_of_P_89_of_isLocalRing [IsLocalRing R] (hJ : IsJ2 R)
    (hLC : P_170.left R) (hacc : P_89.left R) : IsNoetherianRing R := by
  set N := omegaIdeal R
  have hNoeth := isNoetherianRing_quotient_omegaIdeal hJ hLC
  have hc := isAdicComplete_quotient_omegaIdeal hLC
  have hdivN := omegaIdeal_le_mul hJ hLC
  -- `N` lies in every prime
  have hNP : ∀ P : Ideal R, P.IsPrime → N ≤ P := by
    intro P hP x hx
    set π := Ideal.Quotient.mk P
    obtain ⟨hloc, hmax⟩ := isLocalRing_quotient (le_maximalIdeal hP.ne_top)
    have hdom : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    have hJ' : IsJ2 (R ⧸ P) := IsJ2.of_finiteType hJ inferInstance
    have hLC' : P_170.left (R ⧸ P) := P_170_left_of_surjective π Ideal.Quotient.mk_surjective hLC
    have h0 := omegaIdeal_eq_bot hJ' hLC'
    have hmem : π x ∈ omegaIdeal (R ⧸ P) := by
      rw [omegaIdeal, Submodule.mem_iInf]
      intro n
      rw [hmax hloc, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem π (omegaIdeal_le_pow n hx)
    rw [h0, Ideal.mem_bot] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
  -- `N` is nilpotent (Herstein–Small)
  have hnil : ∀ x ∈ N, IsNilpotent x := fun x hx => by
    rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
    exact fun P hP => hNP P hP hx
  have hcomm : IsMulCommutative R := ⟨⟨mul_comm⟩⟩
  have hright : P_89.right R := (RingProperty.left_iff_right_of_isMulCommutative hcomm).mp hacc
  obtain ⟨n, hn⟩ := FisherNil.isNilpotent_of_acc_both hacc hright N hnil
  -- descend `Nᵐ⁺¹ = 0 ⟹ N = 0`
  have hdesc : ∀ m : ℕ, N ^ (m + 1) = ⊥ → N = ⊥ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      refine ih (eq_bot_of_forall_map_le hacc N (N ^ (m + 1)) hNP hNoeth
        (by rw [← pow_succ']; exact hm) fun P hP => ?_)
      have h3 := map_le_maximalIdeal_mul_map hJ N hdivN hNoeth hc P (hNP P hP)
      rw [Ideal.map_pow, pow_succ', ← mul_assoc]
      exact Ideal.mul_mono_left h3
  have hN0 : N = ⊥ := by
    cases n with
    | zero =>
      exfalso
      simp at hn
    | succ m => exact hdesc m hn
  rw [show omegaIdeal R = ⊥ from hN0] at hNoeth
  exact isNoetherianRing_of_ringEquiv _ (RingEquiv.quotientBot R)

/-- **A J-2 linearly compact commutative ring with ACC on annihilators is Noetherian.**  It is a
finite product of local rings `R ⧸ (1 - e)` (linearly compact ⟹ semiperfect), each J-2, linearly
compact and with ACC on annihilators. -/
theorem isNoetherianRing_of_isJ2_of_P_170_of_P_89 (hJ : IsJ2 R) (hLC : P_170.left R)
    (hacc : P_89.left R) : IsNoetherianRing R := by
  have h := (p170_left_iff_isLinearlyCompact R).mp hLC
  obtain ⟨n, ε, hc, hloc⟩ :=
    DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 (p25_of_isLinearlyCompact h)
  have hc' : CompleteOrthogonalIdempotents (ε ∘ (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)) :=
    (CompleteOrthogonalIdempotents.equiv _).mpr hc
  refine FGCHelpers.motive_of_completeOrthogonalIdempotents (motive := fun A _ ↦ IsNoetherianRing A)
    (fun A _ _ ↦ inferInstance)
    (fun _ _ _ _ _ _ ↦ inferInstance)
    (fun _ _ _ _ e hA ↦ isNoetherianRing_of_ringEquiv _ e) hc' fun i ↦ ?_
  change IsNoetherianRing (R ⧸ Ideal.span {1 - ε i.down})
  have := FGCHelpers.isLocalRing_quotient_of_isLocalIdempotent (hloc i.down)
  exact isNoetherianRing_of_isJ2_of_P_170_of_P_89_of_isLocalRing
    (IsJ2.of_finiteType hJ inferInstance)
    (P_170_left_of_surjective _ Ideal.Quotient.mk_surjective hLC)
    (P_89_left_quotient_span_one_sub (hloc i.down).isIdempotentElem hacc)

end Local

end J2LC

end DartLean
