module

public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Socle.SocleDivisionQuotient

@[expose] public section

namespace DartLean

/-! # Classical Krull dimension from a finite chain of primes

* `ringClassicalKrullDim_eq_of_primes_chain` — if the prime two-sided ideals of `A` are exactly a
  strictly increasing chain `I 0 < ⋯ < I n`, then `dim A = n`.
* `SocleDiv.ringClassicalKrullDim_eq_one` — under the hypotheses of `SocleDiv.p17` (a prime ring
  whose ideal `I = {x | P x}` lies in the left socle and has a division-ring cofactor), the ideals
  are `0 ⊊ I ⊊ A`, so `dim A = 1`.
* `SocleDiv.ringClassicalKrullDim_eq_of_layers` — under the hypotheses of
  `SocleDiv.p17_of_layers`, the proper ideals are the layers `P 0 ⊊ ⋯ ⊊ P (n - 1)`, all prime, so
  `dim A = n - 1`.
-/

variable {A : Type*} [Ring A]

/-- **Primes forming a finite chain.**  If the prime two-sided ideals of `A` are exactly the
members of a strictly increasing chain `I 0 < I 1 < ⋯ < I n`, then `dim A = n`. -/
theorem ringClassicalKrullDim_eq_of_primes_chain {n : ℕ} (I : Fin (n + 1) → TwoSidedIdeal A)
    (hmono : StrictMono I) (hprime : ∀ k, IsPrimeIdeal (I k))
    (hall : ∀ P : TwoSidedIdeal A, IsPrimeIdeal P → ∃ k, P = I k) :
    ringClassicalKrullDim A = n := by
  let f : Fin (n + 1) → {P : TwoSidedIdeal A // IsPrimeIdeal P} := fun k => ⟨I k, hprime k⟩
  have hf : StrictMono f := fun _ _ h => hmono h
  have hsurj : Function.Surjective f := fun P => by
    obtain ⟨k, hk⟩ := hall P.val P.property
    exact ⟨k, Subtype.ext hk.symm⟩
  rw [ringClassicalKrullDim, ← Order.krullDim_eq_of_orderIso (hf.orderIsoOfSurjective f hsurj)]
  refine le_antisymm (iSup_le fun p => ?_) ?_
  · have := p.length_lt_card
    rw [Fintype.card_fin] at this
    exact_mod_cast (show p.length ≤ n by omega)
  · exact Order.le_krullDim_iff.mpr ⟨LTSeries.mk n id strictMono_id, rfl⟩

/-- **A prime ring with a surjective, non-injective endomorphism has infinite classical Krull
dimension.**  The kernels of the iterates `φⁿ` are prime (`φⁿ` is onto a prime ring) and strictly
increase: if `φ z = 0 ≠ z` and `φⁿ x = z`, then `x ∈ ker φⁿ⁺¹ \ ker φⁿ`. -/
theorem ringClassicalKrullDim_eq_top_of_surjective_endo
    (hprime : ∀ a b : A, (∀ r : A, a * r * b = 0) → a = 0 ∨ b = 0) (φ : A →+* A)
    (hφ : Function.Surjective φ) {z : A} (hz : φ z = 0) (hz0 : z ≠ 0) :
    ringClassicalKrullDim A = ⊤ := by
  have hnt : Nontrivial A := ⟨⟨z, 0, hz0⟩⟩
  have hbot : IsPrimeIdeal (⊥ : TwoSidedIdeal A) := ⟨bot_ne_top, fun a b h => by
    simpa using hprime a b fun r => (TwoSidedIdeal.mem_bot A).mp (h r)⟩
  have hsurj : ∀ n : ℕ, Function.Surjective ⇑(φ ^ n) := fun n => by
    rw [RingHom.coe_pow]; exact hφ.iterate n
  have hcomap : ∀ (n : ℕ) (x : A), x ∈ (⊥ : TwoSidedIdeal A).comap (φ ^ n) ↔ (φ ^ n) x = 0 := fun n x => by
    rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot]
  have hpow : ∀ (n : ℕ) (x : A), (φ ^ (n + 1)) x = φ ((φ ^ n) x) := fun n x => by
    rw [pow_succ']; rfl
  let f : ℕ → {P : TwoSidedIdeal A // IsPrimeIdeal P} := fun n =>
    ⟨(⊥ : TwoSidedIdeal A).comap (φ ^ n), isPrimeIdeal_comap_of_surjective _ (hsurj n) hbot⟩
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    obtain ⟨x, hx⟩ := hsurj n z
    refine lt_of_le_of_ne (fun y hy => ?_) fun h => ?_
    · change y ∈ (⊥ : TwoSidedIdeal A).comap (φ ^ (n + 1))
      rw [hcomap, hpow, (hcomap n y).mp hy, map_zero]
    · have hx1 : x ∈ (f (n + 1)).val := by
        change x ∈ (⊥ : TwoSidedIdeal A).comap (φ ^ (n + 1))
        rw [hcomap, hpow, hx, hz]
      rw [← h] at hx1
      exact hz0 (hx ▸ (hcomap n x).mp hx1)
  rw [ringClassicalKrullDim, Order.krullDim_eq_top_iff]
  exact ⟨fun n => ⟨LTSeries.mk n (fun i => f i) fun _ _ h => hf h, rfl⟩⟩

namespace SocleDiv

/-- **The ideals in the `p17` setting.**  Under the hypotheses of `SocleDiv.p17`, a nonzero proper
two-sided ideal is exactly `{x | P x}`. -/
theorem mem_iff_of_ne_bot (hprime : ∀ a b : A, (∀ r : A, a * r * b = 0) → a = 0 ∨ b = 0)
    {P : A → Prop} (hsoc : ∀ x, P x → x ∈ soc A)
    (hinvL : ∀ x, ¬ P x → ∃ y, P (y * x - 1))
    (I : TwoSidedIdeal A) (hI : I ≠ ⊤) (hI0 : I ≠ ⊥) (x : A) : x ∈ I ↔ P x := by
  obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
    by_contra! h
    exact hI0 (eq_bot_iff.mpr fun x hx => (h x hx : x = 0))
  have hsocI : soc A ≤ I.asIdeal := by
    refine sSup_le fun J hJ => ?_
    obtain ⟨s, hsJ, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ.1
    obtain ⟨r, hr⟩ : ∃ r, z * r * s ≠ 0 := by
      by_contra h
      push Not at h
      rcases hprime z s h with h' | h'
      · exact hz0 h'
      · exact hs0 h'
    rcases hJ.le_iff.mp (inf_le_left : J ⊓ I.asIdeal ≤ J) with h | h
    · exfalso
      have hmem : z * r * s ∈ J ⊓ I.asIdeal :=
        ⟨J.mul_mem_left _ hsJ, (TwoSidedIdeal.mem_asIdeal).mpr (I.mul_mem_right _ _
          (I.mul_mem_right _ _ hzI))⟩
      rw [h] at hmem
      exact hr ((Submodule.mem_bot A).mp hmem)
    · rw [← h]; exact inf_le_right
  have hPI : ∀ x, P x → x ∈ I := fun x hx =>
    (TwoSidedIdeal.mem_asIdeal).mp (hsocI (hsoc x hx))
  refine ⟨fun hx => ?_, hPI x⟩
  by_contra hPx
  obtain ⟨y, hy⟩ := hinvL x hPx
  refine hI (TwoSidedIdeal.eq_top I ?_)
  have : (1 : A) = y * x - (y * x - 1) := by abel
  rw [this]
  exact I.sub_mem (I.mul_mem_left _ _ hx) (hPI _ hy)

/-- **`dim A = 1` in the `p17` setting**: the ideals are `0 ⊊ {x | P x} ⊊ A`, all proper ones
prime. -/
theorem ringClassicalKrullDim_eq_one
    (hprime : ∀ a b : A, (∀ r : A, a * r * b = 0) → a = 0 ∨ b = 0)
    {P : A → Prop} (hsoc : ∀ x, P x → x ∈ soc A)
    (hinvL : ∀ x, ¬ P x → ∃ y, P (y * x - 1)) (hinvR : ∀ x, ¬ P x → ∃ y, P (x * y - 1))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hmulL : ∀ a x, P x → P (a * x)) (hmulR : ∀ x a, P x → P (x * a)) (h1 : ¬ P 1)
    (hne : ∃ x, P x ∧ x ≠ 0) : ringClassicalKrullDim A = 1 := by
  obtain ⟨x₀, hx₀, hx₀0⟩ := hne
  have hP0 : P 0 := by simpa using hmulL 0 x₀ hx₀
  have hnt : Nontrivial A := ⟨⟨0, 1, fun h => h1 (h ▸ hP0)⟩⟩
  let F : TwoSidedIdeal A := TwoSidedIdeal.mk' {x | P x} hP0 (fun hx hy => hadd _ _ hx hy)
    (fun {x} hx => by simpa using hmulL (-1) x hx) (fun {x y} hy => hmulL x y hy)
    (fun {x y} hx => hmulR x y hx)
  have hF : ∀ x, x ∈ F ↔ P x := fun x => by rw [TwoSidedIdeal.mem_mk']; rfl
  refine ringClassicalKrullDim_eq_one_of_P_17
    (p17 hprime hsoc hinvL hinvR hadd hmulL hmulR h1) F
    (fun h => hx₀0 (by have := (hF x₀).mpr hx₀; rw [h] at this; exact this))
    (fun h => h1 ((hF 1).mp (h ▸ trivial))) fun I hI0 hIt => ?_
  ext x
  rw [hF, mem_iff_of_ne_bot hprime hsoc hinvL I hIt hI0 x]

/-- **The annihilator of a minimal left ideal `A g` is prime**: `{x | x A g = 0}` is the
annihilator of a simple module. -/
def lannSpan (g : A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {x | ∀ r, x * r * g = 0} (fun r => by simp)
    (fun {x y} hx hy r => by rw [add_mul, add_mul, hx r, hy r, add_zero])
    (fun {x} hx r => by rw [neg_mul, neg_mul, hx r, neg_zero])
    (fun {x y} hy r => by rw [mul_assoc, mul_assoc, ← mul_assoc y, hy r, mul_zero])
    (fun {x y} hx r => by rw [mul_assoc x, hx (y * r)])

theorem mem_lannSpan {g x : A} : x ∈ lannSpan g ↔ ∀ r, x * r * g = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem isPrimeIdeal_lannSpan {g : A} (hg : IsAtom (Ideal.span {g})) :
    IsPrimeIdeal (lannSpan g) := by
  have hg0 : g ≠ 0 := fun h => hg.1 (by rw [h, Ideal.span_singleton_eq_bot])
  refine ⟨fun h => hg0 ?_, fun a b hab => ?_⟩
  · have h1 : (1 : A) ∈ lannSpan g := by rw [h]; trivial
    simpa using mem_lannSpan.mp h1 1
  · by_cases hb : b ∈ lannSpan g
    · exact Or.inr hb
    left
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, b * r₀ * g ≠ 0 := by
      by_contra! h
      exact hb (mem_lannSpan.mpr h)
    have hmem : b * r₀ * g ∈ Ideal.span {g} :=
      Ideal.mem_span_singleton'.mpr ⟨b * r₀, rfl⟩
    have hspan : Ideal.span {b * r₀ * g} = Ideal.span {g} := by
      rcases hg.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hmem) with h | h
      · exact absurd (Ideal.span_singleton_eq_bot.mp h) hr₀
      · exact h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
      (hspan ▸ Ideal.mem_span_singleton_self g : g ∈ Ideal.span {b * r₀ * g})
    refine mem_lannSpan.mpr fun s => ?_
    have key := mem_lannSpan.mp (hab (s * c)) r₀
    calc a * s * g = a * s * (c * (b * r₀ * g)) := by rw [hc]
      _ = a * (s * c) * b * r₀ * g := by noncomm_ring
      _ = 0 := key

/-- **Primes avoiding a minimal left ideal are minimal.**  If `L ⊄ P₁` and `P₀ ≤ P₁` are prime,
then `P₁ ≤ P₀`: for `x ∈ P₁` and `z ∈ L \ P₁`, `x r z ∈ L ∩ P₁ = 0`. -/
theorem le_of_isAtom_not_le {L : Ideal A} (hL : IsAtom L) {P₀ P₁ : TwoSidedIdeal A}
    (hP₀ : IsPrimeIdeal P₀) (h01 : P₀ ≤ P₁) (hL₁ : ¬ L ≤ P₁.asIdeal) : P₁ ≤ P₀ := by
  obtain ⟨z, hzL, hz⟩ := Set.not_subset.mp hL₁
  have hinf : L ⊓ P₁.asIdeal = ⊥ := by
    rcases hL.le_iff.mp (inf_le_left : L ⊓ P₁.asIdeal ≤ L) with h | h
    · exact h
    · exact absurd (h ▸ inf_le_right) hL₁
  intro x hx
  refine (hP₀.2 x z fun r => ?_).resolve_right fun hz0 => ?_
  · have : x * r * z ∈ L ⊓ P₁.asIdeal :=
      ⟨L.mul_mem_left _ hzL, (TwoSidedIdeal.mem_asIdeal).mpr (P₁.mul_mem_right _ _
        (P₁.mul_mem_right _ _ hx))⟩
    rw [hinf, Submodule.mem_bot] at this
    rw [this]; exact P₀.zero_mem
  · exact hz ((TwoSidedIdeal.mem_asIdeal).mpr (h01 hz0))

/-- **`dim A ≤ 1` when `A / I` is a division ring and `I` lies in the left socle.**  A prime
containing `I` is maximal; a prime not containing `I` misses a minimal left ideal and so is
minimal (`le_of_isAtom_not_le`).  (No primeness of `A` is needed.) -/
theorem ringClassicalKrullDim_le_one {P : A → Prop} (hsoc : ∀ x, P x → x ∈ soc A)
    (hinvL : ∀ x, ¬ P x → ∃ y, P (y * x - 1)) : ringClassicalKrullDim A ≤ 1 := by
  rw [ringClassicalKrullDim, Order.krullDim_le_one_iff]
  rintro ⟨Q, hQ⟩
  by_cases hPQ : ∀ x, P x → x ∈ Q
  · refine Or.inr fun Q' hQ' => ?_
    intro y hy
    by_contra hyQ
    have hPy : ¬ P y := fun h => hyQ (hPQ y h)
    obtain ⟨z, hz⟩ := hinvL y hPy
    refine Q'.property.1 (TwoSidedIdeal.eq_top _ ?_)
    have : (1 : A) = z * y - (z * y - 1) := by abel
    rw [this]
    exact Q'.val.sub_mem (Q'.val.mul_mem_left _ _ hy) (hQ' (hPQ _ hz))
  · push Not at hPQ
    obtain ⟨x, hPx, hxQ⟩ := hPQ
    obtain ⟨L, hL, hLQ⟩ : ∃ L : Ideal A, IsAtom L ∧ ¬ L ≤ Q.asIdeal := by
      by_contra! h
      exact hxQ ((TwoSidedIdeal.mem_asIdeal).mp (sSup_le (fun J hJ => h J hJ) (hsoc x hPx)))
    exact Or.inl fun Q₀ hQ₀ => le_of_isAtom_not_le hL Q₀.property hQ₀ hLQ

section Layers

variable {n : ℕ} {P : ℕ → A → Prop} {G : ℕ → Set A}

/-- **The ideals in the layered setting.**  Under the hypotheses of `SocleDiv.p17_of_layers`, every
proper two-sided ideal is one of the layers `{x | P k x}`, `k < n`. -/
theorem exists_eq_layer (hP0 : ∀ x, P 0 x → x = 0) (hPn : P n 1)
    (hspan : ∀ k < n, ∀ x, P (k + 1) x → x ∈ Ideal.span (G k))
    (hmin : ∀ k < n, ∀ g ∈ G k, ∀ a, ¬ P k (a * g) → ∃ b, P k (b * a * g - g))
    (hreach : ∀ k < n, ∀ x, ¬ P k x → ∀ g ∈ G k, ∃ r, ¬ P k (x * r * g))
    (I : TwoSidedIdeal A) (hI : I ≠ ⊤) : ∃ k < n, ∀ x, x ∈ I ↔ P k x := by
  classical
  have hq : ∃ j, ¬ ∀ x, P j x → x ∈ I := ⟨n, fun h => hI (TwoSidedIdeal.eq_top I (h 1 hPn))⟩
  set j₀ := Nat.find hq with hj₀
  have hj₀spec : ¬ ∀ x, P j₀ x → x ∈ I := Nat.find_spec hq
  have hj₀pos : j₀ ≠ 0 := by
    intro h
    rw [h] at hj₀spec
    exact hj₀spec fun x hx => by rw [hP0 x hx]; exact I.zero_mem
  obtain ⟨k, hk⟩ : ∃ k, j₀ = k + 1 := ⟨j₀ - 1, by omega⟩
  have hkI : ∀ x, P k x → x ∈ I := by
    have := Nat.find_min hq (show k < j₀ by omega)
    push Not at this
    exact this
  have hkn : k < n := by
    have hj₀le : j₀ ≤ n := Nat.find_min' hq (fun h => hI (TwoSidedIdeal.eq_top I (h 1 hPn)))
    omega
  refine ⟨k, hkn, fun x => ⟨fun hx => ?_, hkI x⟩⟩
  by_contra hPx
  refine hj₀spec ?_
  rw [hk]
  intro y hy
  have hG : ∀ g ∈ G k, g ∈ I := by
    intro g hg
    obtain ⟨r, hr⟩ := hreach k hkn x hPx g hg
    obtain ⟨b, hb⟩ := hmin k hkn g hg (x * r) hr
    have h1 : b * (x * r) * g ∈ I := I.mul_mem_right _ _ (I.mul_mem_left _ _
      (I.mul_mem_right _ _ hx))
    have : g = b * (x * r) * g - (b * (x * r) * g - g) := by abel
    rw [this]
    exact I.sub_mem h1 (hkI _ hb)
  have hyspan := hspan k hkn y hy
  clear hy
  induction hyspan using Submodule.span_induction with
  | mem g hg => exact hG g hg
  | zero => exact I.zero_mem
  | add a b _ _ ha hb => exact I.add_mem ha hb
  | smul c a _ ha => exact I.mul_mem_left _ _ ha

/-- **`dim A = m` from `m + 1` prime layers.**  Under the hypotheses of `SocleDiv.p17_of_layers`
with `n = m + 1`, if the layers `P 0, …, P m` are realised by a strictly increasing chain of
two-sided ideals `L` and `P m` is proper, then the primes are exactly `L 0 ⊊ ⋯ ⊊ L m`. -/
theorem ringClassicalKrullDim_eq_of_layers {m : ℕ} (hP0 : ∀ x, P 0 x → x = 0) (hPn : P (m + 1) 1)
    (hspan : ∀ k < m + 1, ∀ x, P (k + 1) x → x ∈ Ideal.span (G k))
    (hmin : ∀ k < m + 1, ∀ g ∈ G k, ∀ a, ¬ P k (a * g) → ∃ b, P k (b * a * g - g))
    (hreach : ∀ k < m + 1, ∀ x, ¬ P k x → ∀ g ∈ G k, ∃ r, ¬ P k (x * r * g))
    (hprime : ∀ k < m + 1, ∀ a b, (∀ r, P k (a * r * b)) → P k a ∨ P k b)
    (L : Fin (m + 1) → TwoSidedIdeal A) (hL : ∀ (k : Fin (m + 1)) x, x ∈ L k ↔ P k x)
    (hmono : StrictMono L) (htop : ¬ P m 1) : ringClassicalKrullDim A = m := by
  have hne : ∀ k, L k ≠ ⊤ := fun k h => htop <| (hL (Fin.last m) 1).mp
    (hmono.monotone (Fin.le_last k) (h ▸ trivial))
  refine ringClassicalKrullDim_eq_of_primes_chain L hmono (fun k => ⟨hne k, fun a b hab => ?_⟩)
    fun Q hQ => ?_
  · simp only [hL] at hab ⊢
    exact hprime k k.isLt a b hab
  · obtain ⟨k, hk, hQk⟩ := exists_eq_layer hP0 hPn hspan hmin hreach Q hQ.1
    exact ⟨⟨k, hk⟩, TwoSidedIdeal.ext fun x => by rw [hQk, hL]⟩

end Layers

end SocleDiv

end DartLean
