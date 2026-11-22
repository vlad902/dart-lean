module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.RankReduction.Composite
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-!
# Helpers: rank bound by transcendence degree

For a valuation domain `W` with fraction field `K₁` and a subfield `F' ⊆ K₁` whose nonzero
elements are all of the form `π^k · unit` (`k ∈ ℤ`, `π ∈ W` fixed, e.g. `π = 1` if the valuation
is trivial on `F'`, `π = p` in mixed characteristic), the Krull dimension of `W` is at most
`trdeg(K₁/F') + 1`.  This is the elementary half of Abhyankar's inequality (cf. Kuhlmann 2010,
Lemma 2.5): elements taken from the successive layers of a chain of primes have pairwise
non-associated monomials, so a polynomial relation has a unique dominant term.
-/

universe u

namespace DartLean

open IsLocalRing TensorProduct

section Layer

variable {W : Type u} [CommRing W] [IsDomain W] [ValuationRing W]

/-- In a valuation domain, a finite sum of nonzero, pairwise non-associated elements is nonzero
(the term of least valuation dominates). -/
theorem sum_ne_zero_of_not_associated {σ : Type*} (T : Finset σ) (hT : T.Nonempty) (t : σ → W)
    (h0 : ∀ m ∈ T, t m ≠ 0) (hna : ∀ m ∈ T, ∀ m' ∈ T, Associated (t m) (t m') → m = m') :
    ∑ m ∈ T, t m ≠ 0 := by
  classical
  obtain ⟨m₀, hm₀, hdvd⟩ := exists_dvd_forall_finset W T hT t
  choose! c hc using hdvd
  have hcu : ∀ m ∈ T.erase m₀, c m ∈ maximalIdeal W := by
    intro m hm
    obtain ⟨hne, hmT⟩ := Finset.mem_erase.1 hm
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hne (hna m₀ hm₀ m hmT ⟨hu.unit, (hc m hmT).symm⟩).symm
  have hsum : ∑ m ∈ T, t m = t m₀ * (1 + ∑ m ∈ T.erase m₀, c m) := by
    rw [← Finset.add_sum_erase T t hm₀, mul_add, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m hm => hc m (Finset.mem_of_mem_erase hm)
  rw [hsum]
  refine mul_ne_zero (h0 m₀ hm₀) fun h => ?_
  have hmem : ∑ m ∈ T.erase m₀, c m ∈ maximalIdeal W := Ideal.sum_mem _ hcu
  rw [add_eq_zero_iff_eq_neg] at h
  have : (1 : W) ∈ maximalIdeal W := h ▸ (Ideal.neg_mem_iff _).2 hmem
  exact (maximalIdeal.isMaximal W).ne_top ((Ideal.eq_top_iff_one _).2 this)

/-- A **layer family**: `b i ∈ Q i` (primes), `b i ≠ 0`, and `b j ∉ Q i` for `i < j`.  It arises
from a chain of primes `𝔭₀ < ⋯ < 𝔭_r` by picking `b i ∈ 𝔭_{i+1} \ 𝔭_i`. -/
def IsLayer {s : ℕ} (b : Fin s → W) (Q : Fin s → Ideal W) : Prop :=
  ∀ i, (Q i).IsPrime ∧ b i ∈ Q i ∧ b i ≠ 0 ∧ ∀ j, i < j → b j ∉ Q i

omit [IsDomain W] [ValuationRing W] in
theorem IsLayer.tail {s : ℕ} {b : Fin (s + 1) → W} {Q : Fin (s + 1) → Ideal W}
    (h : IsLayer b Q) : IsLayer (Fin.tail b) (Fin.tail Q) :=
  fun i => ⟨(h i.succ).1, (h i.succ).2.1, (h i.succ).2.2.1,
    fun j hij => (h i.succ).2.2.2 j.succ (Fin.succ_lt_succ_iff.2 hij)⟩

omit [IsDomain W] [ValuationRing W] in
theorem not_mem_of_associated {I : Ideal W} {x y : W} (h : Associated x y) (hx : x ∉ I) :
    y ∉ I := fun hy => hx (by
  obtain ⟨v, hv⟩ := h.symm
  rw [← hv]; exact I.mul_mem_right _ hy)

omit [ValuationRing W] in
/-- **Monomials in a layer family are pairwise non-associated** (also after multiplying by
elements outside all layer primes). -/
theorem eq_of_associated_of_isLayer : ∀ {s : ℕ} (b : Fin s → W) (Q : Fin s → Ideal W),
    IsLayer b Q → ∀ (z z' : W), (∀ i, z ∉ Q i) → (∀ i, z' ∉ Q i) → ∀ e e' : Fin s → ℕ,
    Associated (z * ∏ i, b i ^ e i) (z' * ∏ i, b i ^ e' i) → e = e' := by
  intro s
  induction s with
  | zero => intro _ _ _ _ _ _ _ e e' _; exact funext fun i => i.elim0
  | succ s ih =>
    intro b Q hb z z' hz hz' e e' h
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ] at h
    have hP := (hb 0).1
    have hb0 : b 0 ≠ 0 := (hb 0).2.2.1
    have hX : ∀ f : Fin (s + 1) → ℕ, ∏ i : Fin s, b i.succ ^ f i.succ ∉ Q 0 := by
      intro f hmem
      obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff).1 hmem
      exact (hb 0).2.2.2 i.succ (Fin.succ_pos i) (hP.mem_of_pow_mem _ hi)
    have hpow : ∀ d : ℕ, 0 < d → b 0 ^ d ∈ Q 0 := fun d hd =>
      Ideal.pow_mem_of_mem _ (hb 0).2.1 d hd
    have key : ∀ (z z' : W), z ∉ Q 0 → (e e' : Fin (s + 1) → ℕ) → e 0 < e' 0 →
        ¬ Associated (z * (b 0 ^ e 0 * ∏ i : Fin s, b i.succ ^ e i.succ))
          (z' * (b 0 ^ e' 0 * ∏ i : Fin s, b i.succ ^ e' i.succ)) := by
      intro z z' hz e e' hlt h
      obtain ⟨d, hd⟩ : ∃ d, e' 0 = e 0 + (d + 1) := ⟨e' 0 - e 0 - 1, by omega⟩
      have h' : Associated (b 0 ^ e 0 * (z * ∏ i : Fin s, b i.succ ^ e i.succ))
          (b 0 ^ e 0 * (z' * b 0 ^ (d + 1) * ∏ i : Fin s, b i.succ ^ e' i.succ)) := by
        convert h using 1 <;> [ring; (rw [hd, pow_add]; ring)]
      have h'' := h'.of_mul_left (Associated.refl _) (pow_ne_zero _ hb0)
      refine not_mem_of_associated (I := Q 0) h'' ?_ ?_
      · intro hm
        rcases hP.mem_or_mem hm with h1 | h1
        · exact hz h1
        · exact hX e h1
      · exact (Q 0).mul_mem_right _ ((Q 0).mul_mem_left _ (hpow _ (Nat.succ_pos d)))
    rcases lt_trichotomy (e 0) (e' 0) with hlt | heq | hgt
    · exact absurd h (key z z' (hz 0) e e' hlt)
    · have h' : Associated (b 0 ^ e 0 * (z * ∏ i : Fin s, b i.succ ^ e i.succ))
          (b 0 ^ e 0 * (z' * ∏ i : Fin s, b i.succ ^ e' i.succ)) := by
        convert h using 1 <;> [ring; (rw [heq]; ring)]
      have h'' := h'.of_mul_left (Associated.refl _) (pow_ne_zero _ hb0)
      have htail := ih (Fin.tail b) (Fin.tail Q) hb.tail z z' (fun i => hz i.succ)
        (fun i => hz' i.succ) (Fin.tail e) (Fin.tail e') h''
      rw [← Fin.cons_self_tail e, ← Fin.cons_self_tail e', heq, htail]
    · exact absurd h.symm (key z' z (hz' 0) e' e hgt)

end Layer

section Indep

variable {W : Type u} [CommRing W] [IsDomain W] [ValuationRing W] {K₁ : Type*} [Field K₁]
  [Algebra W K₁] [IsFractionRing W K₁] {F' : Type*} [Field F'] [Algebra F' K₁]

omit [IsDomain W] [ValuationRing W] in
/-- Clearing `π`-denominators in a polynomial relation over `F'`. -/
theorem exists_scaled_aeval {ι : Type*} [Fintype ι] (x : ι → W) (P : MvPolynomial ι F') (π : W)
    (hπ0 : π ≠ 0)
    (hF' : ∀ c : F', c ≠ 0 → ∃ (k : ℤ) (u : W), IsUnit u ∧
      algebraMap F' K₁ c = algebraMap W K₁ π ^ k * algebraMap W K₁ u) :
    ∃ (N : ℕ) (k : (ι →₀ ℕ) → ℕ) (u : (ι →₀ ℕ) → W), (∀ m, IsUnit (u m)) ∧
      algebraMap W K₁ π ^ N * MvPolynomial.aeval (fun i => algebraMap W K₁ (x i)) P =
        algebraMap W K₁ (∑ m ∈ P.support, u m * π ^ k m * ∏ i, x i ^ m i) := by
  classical
  have : ∀ m : ι →₀ ℕ, ∃ (k : ℤ) (u : W), IsUnit u ∧ (P.coeff m ≠ 0 →
      algebraMap F' K₁ (P.coeff m) = algebraMap W K₁ π ^ k * algebraMap W K₁ u) := by
    intro m
    by_cases hm : P.coeff m = 0
    · exact ⟨0, 1, isUnit_one, fun h => absurd hm h⟩
    · obtain ⟨k, u, hu, h⟩ := hF' _ hm
      exact ⟨k, u, hu, fun _ => h⟩
  choose k u hu hku using this
  set N : ℕ := ∑ m ∈ P.support, (k m).natAbs
  have hN : ∀ m ∈ P.support, 0 ≤ (N : ℤ) + k m := by
    intro m hm
    have : (k m).natAbs ≤ N :=
      Finset.single_le_sum (f := fun m => (k m).natAbs) (fun _ _ => Nat.zero_le _) hm
    omega
  refine ⟨N, fun m => ((N : ℤ) + k m).toNat, u, hu, ?_⟩
  have hπ' : algebraMap W K₁ π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W K₁)).2 hπ0
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hku m (MvPolynomial.mem_support_iff.1 hm)]
  have hpow : algebraMap W K₁ π ^ N * algebraMap W K₁ π ^ k m =
      algebraMap W K₁ π ^ ((N : ℤ) + k m).toNat := by
    rw [← zpow_natCast (algebraMap W K₁ π) N, ← zpow_add₀ hπ', ← zpow_natCast,
      Int.toNat_of_nonneg (hN m hm)]
  simp only [map_mul, map_pow, map_prod]
  rw [← hpow]
  ring

/-- **Layer elements are algebraically independent** over `F'` when the nonzero elements of `F'`
are `π^k · unit` with `π` outside all layer primes. -/
theorem algebraicIndependent_of_isLayer {r : ℕ} (a : Fin r → W) (Q : Fin r → Ideal W)
    (ha : IsLayer a Q) (π : W) (hπ0 : π ≠ 0) (hπ : ∀ i, π ∉ Q i)
    (hF' : ∀ c : F', c ≠ 0 → ∃ (k : ℤ) (u : W), IsUnit u ∧
      algebraMap F' K₁ c = algebraMap W K₁ π ^ k * algebraMap W K₁ u) :
    AlgebraicIndependent F' (fun i => algebraMap W K₁ (a i)) := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  obtain ⟨N, k, u, hu, h⟩ := exists_scaled_aeval a P π hπ0 hF'
  rw [hP, mul_zero, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective W K₁)] at h
  refine sum_ne_zero_of_not_associated P.support (MvPolynomial.support_nonempty.2 hne) _ ?_ ?_ h
  · intro m _
    exact mul_ne_zero (mul_ne_zero (hu m).ne_zero (pow_ne_zero _ hπ0))
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ha i).2.2.1)
  · intro m _ m' _ hmm
    have hz : ∀ m i, u m * π ^ k m ∉ Q i := fun m i hmem => by
      have hP := (ha i).1
      rcases hP.mem_or_mem hmem with h1 | h1
      · exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 (hu m))
      · exact hπ i (hP.mem_of_pow_mem _ h1)
    have := eq_of_associated_of_isLayer a Q ha _ _ (hz m) (hz m') m m' hmm
    exact Finsupp.ext fun i => congrFun this i

/-- **Mixed-characteristic variant**: if `π` is itself the layer element `b j`, the remaining
layer elements are algebraically independent over `F'`. -/
theorem algebraicIndependent_of_isLayer_ne {s : ℕ} (b : Fin s → W) (Q : Fin s → Ideal W)
    (hb : IsLayer b Q) (j : Fin s)
    (hF' : ∀ c : F', c ≠ 0 → ∃ (k : ℤ) (u : W), IsUnit u ∧
      algebraMap F' K₁ c = algebraMap W K₁ (b j) ^ k * algebraMap W K₁ u) :
    AlgebraicIndependent F' (fun i : {i // i ≠ j} => algebraMap W K₁ (b i)) := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  obtain ⟨N, k, u, hu, h⟩ :=
    exists_scaled_aeval (fun i : {i // i ≠ j} => b i) P (b j) (hb j).2.2.1 hF'
  rw [hP, mul_zero, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective W K₁)] at h
  let E : ({i // i ≠ j} →₀ ℕ) → Fin s → ℕ := fun m i => if h : i = j then k m else m ⟨i, h⟩
  have hE : ∀ m, b j ^ k m * ∏ i : {i // i ≠ j}, b i ^ m i = ∏ i, b i ^ E m i := by
    intro m
    rw [Fintype.prod_eq_mul_prod_compl j,
      Finset.prod_subtype (p := fun i => i ≠ j) (F := inferInstance) ({j}ᶜ) (fun i => by simp)]
    congr 1
    · simp [E]
    · exact Finset.prod_congr rfl fun x _ => by simp [E, x.property]
  refine sum_ne_zero_of_not_associated P.support (MvPolynomial.support_nonempty.2 hne) _ ?_ ?_ h
  · intro m _
    exact mul_ne_zero (mul_ne_zero (hu m).ne_zero (pow_ne_zero _ (hb j).2.2.1))
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hb i).2.2.1)
  · intro m _ m' _ hmm
    rw [mul_assoc, mul_assoc, hE, hE] at hmm
    have hz : ∀ m i, u m ∉ Q i := fun m i hmem =>
      (hb i).1.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (hu m))
    have := eq_of_associated_of_isLayer b Q hb _ _ (hz m) (hz m') _ _ hmm
    ext i
    have := congrFun this i
    simpa [E, i.property] using this

end Indep

section DimBound

variable {W : Type u} [CommRing W] [IsDomain W] [ValuationRing W] {K₁ : Type u} [Field K₁]
  [Algebra W K₁] [IsFractionRing W K₁] {F' : Type u} [Field F'] [Algebra F' K₁]

omit [IsDomain W] [ValuationRing W] in
/-- A chain of primes `q₀ < ⋯ < q_r` yields a layer family `a i ∈ q_{i+1} \ q_i`. -/
theorem exists_isLayer_of_ltSeries (q : LTSeries (PrimeSpectrum W)) :
    ∃ a : Fin q.length → W, IsLayer a (fun i => (q i.succ).asIdeal) ∧
      ∀ i, a i ∉ (q i.castSucc).asIdeal := by
  have : ∀ i : Fin q.length, ∃ x ∈ (q i.succ).asIdeal, x ∉ (q i.castSucc).asIdeal := fun i =>
    IsConcreteLE.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).2 (q.step i))
  choose a ha ha' using this
  refine ⟨a, fun i => ⟨(q i.succ).isPrime, ha i, fun h0 => ha' i (h0 ▸ Ideal.zero_mem _), ?_⟩, ha'⟩
  intro j hij hmem
  exact ha' j (q.strictMono.monotone (Fin.succ_le_castSucc_iff.2 hij) hmem)

omit [ValuationRing W] in
theorem card_le_of_algebraicIndependent (n : ℕ) (htr : Algebra.trdeg F' K₁ ≤ n) {ι : Type}
    [Fintype ι] {x : ι → K₁} (hx : AlgebraicIndependent F' x) : Fintype.card ι ≤ n := by
  have h1 := hx.lift_cardinalMk_le_trdeg
  have h2 : Cardinal.lift.{0} (Algebra.trdeg F' K₁) ≤ (n : Cardinal) := by
    rw [← Cardinal.lift_natCast.{0}]; exact Cardinal.lift_le.2 htr
  have h3 := h1.trans h2
  rw [Cardinal.mk_fintype, Cardinal.lift_natCast] at h3
  exact_mod_cast h3

/-- **Rank bound.**  If every nonzero element of the subfield `F'` of `K₁ = Frac W` is
`π^k · unit` (`k ∈ ℤ`, `π ≠ 0` fixed), then `dim W ≤ trdeg(K₁/F') + 1` (cf. Kuhlmann 2010,
Lemma 2.5). -/
theorem krullDimLE_of_trdeg_le (π : W) (hπ0 : π ≠ 0)
    (hF' : ∀ c : F', c ≠ 0 → ∃ (k : ℤ) (u : W), IsUnit u ∧
      algebraMap F' K₁ c = algebraMap W K₁ π ^ k * algebraMap W K₁ u)
    (n : ℕ) (htr : Algebra.trdeg F' K₁ ≤ n) : Ring.KrullDimLE (n + 1) W := by
  classical
  have hbound : ∀ q : LTSeries (PrimeSpectrum W), π ∉ q.head.asIdeal → q.length ≤ n + 1 := by
    intro q hq
    obtain ⟨a, ha, ha'⟩ := exists_isLayer_of_ltSeries q
    by_cases hlast : π ∈ q.last.asIdeal
    · let T := Finset.univ.filter (fun i : Fin (q.length + 1) => π ∈ (q i).asIdeal)
      have hT : T.Nonempty := ⟨Fin.last _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlast⟩⟩
      have hi₀ : π ∈ (q (T.min' hT)).asIdeal := (Finset.mem_filter.1 (T.min'_mem hT)).2
      have hi₀0 : T.min' hT ≠ 0 := fun h => hq (by rw [h] at hi₀; exact hi₀)
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hi₀0
      have hjnot : π ∉ (q j.castSucc).asIdeal := fun h => by
        have := T.min'_le j.castSucc (by simp [T, h])
        rw [← hj] at this
        exact absurd this (not_le.2 Fin.castSucc_lt_succ)
      let b := Function.update a j π
      have hbj : b j = π := Function.update_self _ _ _
      have hb : IsLayer b (fun i => (q i.succ).asIdeal) := by
        intro i
        by_cases hij : i = j
        · subst hij
          dsimp only
          refine ⟨(q i.succ).isPrime, by rw [hbj, hj]; exact hi₀, by rw [hbj]; exact hπ0, ?_⟩
          intro j' hj'
          rw [show b j' = a j' from Function.update_of_ne (ne_of_gt hj') _ _]
          exact (ha i).2.2.2 j' hj'
        · rw [show b i = a i from Function.update_of_ne hij _ _]
          refine ⟨(ha i).1, (ha i).2.1, (ha i).2.2.1, fun j' hj' => ?_⟩
          by_cases hj'j : j' = j
          · rw [hj'j, hbj]
            exact fun h => hjnot (q.strictMono.monotone
              (Fin.succ_le_castSucc_iff.2 (hj'j ▸ hj')) h)
          · rw [show b j' = a j' from Function.update_of_ne hj'j _ _]
            exact (ha i).2.2.2 j' hj'
      have hind := algebraicIndependent_of_isLayer_ne (K₁ := K₁) (F' := F') b _ hb j
        (by rw [hbj]; exact hF')
      have := card_le_of_algebraicIndependent n htr hind
      simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique] at this
      omega
    · have hπ : ∀ i : Fin q.length, π ∉ (q i.succ).asIdeal := fun i h =>
        hlast (q.strictMono.monotone (Fin.le_last _) h)
      have := card_le_of_algebraicIndependent n htr
        (algebraicIndependent_of_isLayer (K₁ := K₁) (F' := F') a _ ha π hπ0 hπ hF')
      simp only [Fintype.card_fin] at this
      omega
  rw [Ring.krullDimLE_iff]
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  by_cases hp : π ∈ p.head.asIdeal
  · let b : PrimeSpectrum W := ⟨⊥, Ideal.isPrime_bot⟩
    have hb : b < p.head := by
      rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
      exact bot_lt_iff_ne_bot.2 fun h => hπ0 (by rw [h] at hp; exact hp)
    have := hbound (p.cons b hb) (by rw [RelSeries.head_cons]; exact fun h => hπ0 h)
    rw [RelSeries.cons_length] at this
    exact_mod_cast (by omega : p.length ≤ n + 1)
  · exact_mod_cast hbound p hp

end DimBound

section BaseChange

variable {O₁ O : Type u} [CommRing O₁] [IsDomain O₁] [ValuationRing O₁] [CommRing O] [IsDomain O]
  [ValuationRing O] [Algebra O₁ O]

/-- **Rank reduction core: base change along a residually surjective local extension.**  Let
`O₁ → O` be an
injective local homomorphism of valuation domains which is onto on residue fields, with `O₁` N-2
and `𝔪₁ = 𝔪₁²`.  If the finite extension `L / Frac O` descends to a finite extension `L₁ / Frac O₁`
(an `O₁`-algebra map `ψ : L₁ → L` with `F`-span `L` and `[L₁ : F₁] = [L : F]`), then the
integral closure of `O` in `L` is finite: it is `O ⊗_{O₁} S₁`, whose special fibre is that of
`S₁` (residue fields agree). -/
theorem finite_integralClosure_of_descent
    (hinj : Function.Injective (algebraMap O₁ O))
    (hloc : ∀ a : O₁, algebraMap O₁ O a ∈ maximalIdeal O ↔ a ∈ maximalIdeal O₁)
    (hres : ∀ b : O, ∃ a : O₁, b - algebraMap O₁ O a ∈ maximalIdeal O)
    (hN2 : IsN2 O₁) (hm : IsIdempotentElem (maximalIdeal O₁))
    {F : Type u} [Field F] [Algebra O F] [IsFractionRing O F]
    {L : Type u} [Field L] [Algebra O L] [Algebra F L] [IsScalarTower O F L]
    [FiniteDimensional F L] [Algebra O₁ L] [IsScalarTower O₁ O L]
    {F₁ : Type u} [Field F₁] [Algebra O₁ F₁] [IsFractionRing O₁ F₁]
    {L₁ : Type u} [Field L₁] [Algebra O₁ L₁] [Algebra F₁ L₁] [IsScalarTower O₁ F₁ L₁]
    [FiniteDimensional F₁ L₁]
    (ψ : L₁ →ₐ[O₁] L) (hdim : Module.finrank F₁ L₁ = Module.finrank F L)
    (hspan : Submodule.span F (Set.range ψ) = ⊤) :
    Module.Finite O (integralClosure O L) := by
  classical
  let S₁ := integralClosure O₁ L₁
  have : Module.Finite O₁ S₁ := hN2 F₁ L₁ inferInstance
  obtain ⟨hfree, hrank⟩ := free_integralClosure_of_finite (O := O₁) (K := F₁) (L := L₁)
  have hred := isReduced_of_finite_integralClosure (O := O₁) (K := F₁) (L := L₁) hm
  rw [isReduced_residueField_tensor_iff] at hred
  let b₁ := Module.Free.chooseBasis O₁ S₁
  let s : _ → L := fun i => ψ (b₁ i)
  have hsmul : ∀ (c : O₁) (x : L), c • x = algebraMap O F (algebraMap O₁ O c) • x := by
    intro c x
    rw [algebraMap_smul, algebraMap_smul]
  -- `ψ` maps `S₁` into the `O`-span of `s`, with coordinates the images of `b₁`-coordinates
  have hψsum : ∀ y : S₁, ψ y = ∑ i, algebraMap O F (algebraMap O₁ O (b₁.repr y i)) • s i := by
    intro y
    conv_lhs => rw [← b₁.sum_repr y]
    simp only [AddSubmonoidClass.coe_finsetSum, map_sum, Subalgebra.coe_smul, map_smul]
    exact Finset.sum_congr rfl fun i _ => hsmul _ _
  have hspanF : Submodule.span F (Set.range s) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    obtain ⟨d, hd, hint⟩ :=
      ((IsFractionRing.isAlgebraic_iff O₁ F₁ L₁).2
        (Algebra.IsAlgebraic.isAlgebraic l)).exists_integral_multiple
    have h1 : ψ (d • l) ∈ Submodule.span F (Set.range s) := by
      rw [show d • l = ((⟨d • l, hint⟩ : S₁) : L₁) from rfl, hψsum]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [map_smul, hsmul] at h1
    have hd' : algebraMap O F (algebraMap O₁ O d) ≠ 0 := by
      rw [map_ne_zero_iff _ (IsFractionRing.injective O F), map_ne_zero_iff _ hinj]
      exact hd
    have := Submodule.smul_mem _ (algebraMap O F (algebraMap O₁ O d))⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hd', one_smul] at this
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex O₁ S₁) = Module.finrank F L := by
    rw [← hdim, ← hrank, Module.finrank_eq_card_basis b₁]
  have hliF : LinearIndependent F s :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspanF.ge hcard
  let sB : Module.Basis _ F L := Module.Basis.mk hliF hspanF.ge
  have hsB : ∀ i, sB i = s i := fun i => Module.Basis.mk_apply _ _ _
  have hψcoord : ∀ (y : S₁) (i), sB.repr (ψ y) i =
      algebraMap O F (algebraMap O₁ O (b₁.repr y i)) := by
    intro y i
    have : ψ y = ∑ i, (fun i => algebraMap O F (algebraMap O₁ O (b₁.repr y i))) i • sB i := by
      rw [hψsum]; simp only [hsB]
    rw [this, sB.repr_sum_self]
  set S'' := Submodule.span O (Set.range sB) with hS''
  have hψmem : ∀ y : S₁, ψ y ∈ S'' := by
    intro y
    rw [hS'', mem_span_basis_iff]
    exact fun i => ⟨_, (hψcoord y i).symm⟩
  have h1 : (1 : L) ∈ S'' := by
    have := hψmem 1
    simpa using this
  have hmul : ∀ x y : L, x ∈ S'' → y ∈ S'' → x * y ∈ S'' := by
    intro x y hx hy
    have hxy := Submodule.mul_mem_mul hx hy
    rw [hS'', Submodule.span_mul_span] at hxy
    refine (Submodule.span_le.2 ?_) hxy
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    have := hψmem (b₁ i * b₁ j)
    simpa [hsB, s] using this
  let S : Subalgebra O L := Submodule.toSubalgebra S'' h1 hmul
  have hinjF : Function.Injective fun r : O => r • (1 : F) := by
    intro a b h
    simp only [Algebra.smul_def, mul_one] at h
    exact IsFractionRing.injective O F h
  have hliO : LinearIndependent O sB := sB.linearIndependent.restrict_scalars hinjF
  let bS : Module.Basis _ O S := Module.Basis.span hliO
  have : Module.Free O S := Module.Free.of_basis bS
  have : Module.Finite O S := Module.Finite.of_basis bS
  have hrkS : Module.finrank O S = Module.finrank F L := by
    rw [Module.finrank_eq_card_basis bS, hcard]
  -- the ideal `J = 𝔪 S''` absorbs `S''`
  have hJmul : ∀ z ∈ maximalIdeal O • S'', ∀ w ∈ S'', z * w ∈ maximalIdeal O • S'' := by
    intro z hz w hw
    refine Submodule.smul_induction_on hz (fun m hm u hu => ?_) (fun x y hx hy => ?_)
    · rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hm (hmul u w hu hw)
    · rw [add_mul]; exact Submodule.add_mem _ hx hy
  have hψJ : ∀ y : S₁, y ∈ maximalIdeal O₁ • (⊤ : Submodule O₁ S₁) →
      ψ y ∈ maximalIdeal O • S'' := by
    intro y hy
    refine Submodule.smul_induction_on (p := fun (y : S₁) => ψ (y : L₁) ∈ maximalIdeal O • S'') hy
      (fun m hm z _ => ?_) (fun x y hx hy => ?_)
    · rw [Subalgebra.coe_smul, map_smul, hsmul, algebraMap_smul]
      exact Submodule.smul_mem_smul ((hloc m).2 hm) (hψmem z)
    · rw [Subalgebra.coe_add, map_add]; exact Submodule.add_mem _ hx hy
  have hredS : IsReduced (ResidueField O ⊗[O] S) := by
    rw [isReduced_residueField_tensor_iff]
    intro x N hx
    rw [mem_smul_top_subalgebra_iff] at hx ⊢
    change (x : L) ^ N ∈ maximalIdeal O • S'' at hx
    change (x : L) ∈ maximalIdeal O • S''
    have hxS : (x : L) ∈ S'' := x.property
    choose a ha using (mem_span_basis_iff sB (x : L)).1 hxS
    choose c hc using fun i => hres (a i)
    let y : S₁ := ∑ i, c i • b₁ i
    have hrepr : ∀ i, b₁.repr y i = c i := fun i => congrFun (b₁.repr_sum_self c) i
    have hxy : (x : L) - ψ y ∈ maximalIdeal O • S'' := by
      rw [hS'', mem_smul_span_basis_iff]
      intro i
      refine ⟨a i - algebraMap O₁ O (c i), hc i, ?_⟩
      simp only [map_sub, Finsupp.sub_apply, ha, hψcoord, hrepr]
    have hYS : ψ y ∈ S'' := hψmem y
    have hpow : ψ (y ^ N) ∈ maximalIdeal O • S'' := by
      obtain ⟨t, ht⟩ := sub_dvd_pow_sub_pow (⟨ψ y, hYS⟩ : S) x N
      have ht' : (ψ y) ^ N - (x : L) ^ N = (ψ y - x) * t := congrArg Subtype.val ht
      have : (ψ y) ^ N - (x : L) ^ N ∈ maximalIdeal O • S'' := by
        rw [ht']
        refine hJmul _ ?_ _ t.property
        rw [← neg_sub]; exact Submodule.neg_mem _ hxy
      rw [map_pow, ← sub_add_cancel ((ψ y) ^ N) ((x : L) ^ N)]
      exact Submodule.add_mem _ this hx
    have hyN : y ^ N ∈ maximalIdeal O₁ • (⊤ : Submodule O₁ S₁) := by
      have hco := (mem_smul_span_basis_iff sB (maximalIdeal O) _).1 hpow
      rw [← b₁.sum_repr (y ^ N)]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ trivial
      obtain ⟨m, hm, hm'⟩ := hco i
      rw [← SubmonoidClass.coe_pow, hψcoord] at hm'
      rw [← hloc, ← IsFractionRing.injective O F hm']
      exact hm
    have hy := hψJ y (hred y N hyN)
    rw [← sub_add_cancel (x : L) (ψ y)]
    exact Submodule.add_mem _ hxy hy
  have hle := integralClosure_le_of_isReduced (K := F) S hrkS hredS
  have hge : Subalgebra.toSubmodule S ≤ Subalgebra.toSubmodule (integralClosure O L) :=
    fun x hx => IsIntegral.of_mem_of_fg S (Module.Finite.iff_fg.1 inferInstance) x hx
  refine (Module.Finite.iff_fg (N := Subalgebra.toSubmodule (integralClosure O L))).mpr ?_
  rw [le_antisymm hle hge]
  exact Module.Finite.iff_fg.1 inferInstance

end BaseChange

end DartLean
