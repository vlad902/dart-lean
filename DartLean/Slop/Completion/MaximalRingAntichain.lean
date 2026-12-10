module

public import DartLean.Slop.Completion.LinearCompactACCP

@[expose] public section

universe u

namespace DartLean

/-! # Ideal antichains and divisibility chains in linearly compact rings

Throughout `R` is a commutative ring that is linearly compact in the discrete topology
(`IsLinearlyCompact R R`, Zelinsky's notion; see `DartLean/Slop/Completion/LinearCompact.lean`),
and `L x = ⋂ₙ xⁿR` (`MaximalRing.powInf x`).

* `MaximalRing.not_antichain` (*Lemma A0*): there is no sequence `aₙ` with
  `aₙ ∉ Σ_{i ≠ n} aᵢR` for all `n`.  The congruences `x ≡ aₙ (mod Σ_{i≠n} aᵢR)` together with
  `x ∈ Σ aᵢR` are finitely solvable by finite sums; a solution lies in a finitely generated piece
  `Σ_{i ∈ T} aᵢR`, so it lies in `Σ_{i≠n} aᵢR` for `n ∉ T`, forcing `aₙ` there too.
* `MaximalRing.le_of_le_sup_mul` (*Lemma G′*): if `L ρ = 0` and `Q ≤ ρQ + Q′`, then `Q ≤ Q′`
  (chain property `LCACCP.iInf_sup_le`).
* `MaximalRing.false_of_saturated_chain` (*Lemma A*): an ACCP-failure chain `zₙ = zₙ₊₁ ρₙ` with
  all `L ρₙ = 0` is incompatible with a strictly descending chain of `z₀`-saturated ideals.  With
  `qₙ ∈ Qₙ ∖ (ρₙQₙ + Qₙ₊₁)` (Lemma G′), the elements `zₙ₊₁ qₙ` form an antichain.
* `MaximalRing.isNoetherianRing_of_wellFoundedGT`: a linearly compact ring with ACC on principal
  ideals is Noetherian (`LCACCP.hasMaxSubmodules` with `isNoetherian_of_hasMaxSubmodules`), and
  `MaximalRing.exists_divisibility_chain` extracts a divisibility chain otherwise.

The linearly compact background is D. Zelinsky, *Linearly compact modules and rings*,
Amer. J. Math. 75 (1953) 79–90.
-/

namespace MaximalRing

variable {R : Type u} [CommRing R]

/-- `L x = ⋂ₙ xⁿR`. -/
def powInf (x : R) : Ideal R := ⨅ n : ℕ, Ideal.span {x ^ n}

theorem mem_powInf {x r : R} : r ∈ powInf x ↔ ∀ n : ℕ, r ∈ Ideal.span {x ^ n} :=
  Submodule.mem_iInf _

theorem span_pow_antitone (x : R) : Antitone fun n : ℕ => Ideal.span {x ^ n} :=
  fun _ _ h => Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow x h)

/-- A linearly compact commutative ring has no infinite ideal antichain. -/
theorem not_antichain (hlc : IsLinearlyCompact R R) (a : ℕ → R)
    (ha : ∀ n, a n ∉ Ideal.span (a '' {i | i ≠ n})) : False := by
  classical
  let M : ℕ → Ideal R := fun n => Ideal.span (a '' {i | i ≠ n})
  let I : Ideal R := Ideal.span (Set.range a)
  obtain ⟨x, hx⟩ := hlc.system (ι := Option ℕ) (fun o => o.elim I M)
    (fun o => o.elim 0 a) fun s => by
      refine ⟨∑ n ∈ s.preimage some (by simp), a n, ?_⟩
      rintro (_ | n) hn
      · simpa [I] using Ideal.sum_mem _ fun i _ => Ideal.subset_span (Set.mem_range_self i)
      · have hns : n ∈ s.preimage some (by simp) := by simpa using hn
        simp only [Option.elim_some]
        rw [← Finset.add_sum_erase _ _ hns, add_sub_cancel_left]
        exact Ideal.sum_mem _ fun i hi =>
          Ideal.subset_span ⟨i, (Finset.ne_of_mem_erase hi), rfl⟩
  have hxI : x ∈ I := by simpa using hx none
  obtain ⟨T, hT, hxT⟩ := Submodule.mem_span_finite_of_mem_span hxI
  have hT' : ∀ t ∈ T, ∃ i, a i = t := fun t ht => hT ht
  choose idx hidx using hT'
  let n : ℕ := T.attach.sup (fun t => idx t.val t.property) + 1
  have hle : Ideal.span (T : Set R) ≤ M n := Ideal.span_le.mpr fun t ht => by
    refine Ideal.subset_span ⟨idx t ht, ?_, hidx t ht⟩
    have : idx t ht ≤ T.attach.sup (fun t => idx t.val t.property) :=
      Finset.le_sup (f := fun t : T => idx t.val t.property) (Finset.mem_attach T ⟨t, ht⟩)
    simp only [Set.mem_ofPred_eq, n]
    omega
  have hxn : x ∈ M n := hle hxT
  have h2 : x - a n ∈ M n := by simpa using hx (some n)
  exact ha n (by simpa using (M n).sub_mem hxn h2)

/-- In a linearly compact ring, if `L ρ = 0` and `Q ≤ ρQ + Q′` then `Q ≤ Q′`. -/
theorem le_of_le_sup_mul (hlc : IsLinearlyCompact R R) {ρ : R} (hρ : powInf ρ = ⊥)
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
  have := LCACCP.iInf_sup_le hlc Q' _ (span_pow_antitone ρ)
  intro q hq
  have hq' : q ∈ ⨅ k, Q' ⊔ Ideal.span {ρ ^ k} := (Submodule.mem_iInf _).mpr fun k => key k hq
  have := this hq'
  change q ∈ Q' ⊔ powInf ρ at this
  simpa [hρ] using this

/-- `zₙ₊₁ ∣ zₙ` iterated: `z m ∣ z n` for `n ≤ m`. -/
theorem dvd_of_chain {z ρ : ℕ → R} (hz : ∀ n, z n = z (n + 1) * ρ n) {n m : ℕ} (h : n ≤ m) :
    z m ∣ z n := by
  induction h with
  | refl => exact dvd_rfl
  | step _ ih => exact (Dvd.intro _ (hz _).symm).trans ih

/-- Let `zₙ = zₙ₊₁ ρₙ` with `L ρₙ = 0` for all `n`.  Then there is no strictly
descending chain `Q₀ > Q₁ > ⋯` of ideals that are `z₀`-saturated (`z₀ r ∈ Qₖ → r ∈ Qₖ`). -/
theorem false_of_saturated_chain (hlc : IsLinearlyCompact R R) {z ρ : ℕ → R}
    (hz : ∀ n, z n = z (n + 1) * ρ n) (hρ : ∀ n, powInf (ρ n) = ⊥) (Q : ℕ → Ideal R)
    (hQ : ∀ n, Q (n + 1) < Q n) (hsat : ∀ k r, z 0 * r ∈ Q k → r ∈ Q k) : False := by
  classical
  have hanti : Antitone Q := antitone_nat_of_succ_le fun n => (hQ n).le
  -- every divisor of `z 0` is a saturating element
  have hsat' : ∀ {w : R}, w ∣ z 0 → ∀ k r, w * r ∈ Q k → r ∈ Q k := by
    rintro w ⟨c, hc⟩ k r hr
    exact hsat k r (by rw [hc, mul_right_comm]; exact Ideal.mul_mem_right _ _ hr)
  have hρdvd : ∀ n, ρ n ∣ z 0 := fun n =>
    (Dvd.intro_left _ (hz n).symm).trans (dvd_of_chain hz (Nat.zero_le n))
  -- choose `qₙ ∈ Qₙ ∖ (ρₙ Qₙ + Qₙ₊₁)`
  have hex : ∀ n, ∃ q ∈ Q n, q ∉ Ideal.span {ρ n} * Q n ⊔ Q (n + 1) := by
    intro n
    by_contra! hcon
    exact (hQ n).not_ge (le_of_le_sup_mul hlc (hρ n) hcon)
  choose q hqQ hqn using hex
  let a : ℕ → R := fun n => z (n + 1) * q n
  refine not_antichain hlc a fun n hn => ?_
  -- split the span into the indices below and above `n`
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

/-- **Linearly compact ∧ ACCP ⟹ Noetherian** (`LCACCP.hasMaxSubmodules` and
`IsLinearlyCompact.isNoetherian_of_hasMaxSubmodules`). -/
theorem isNoetherianRing_of_wellFoundedGT (hlc : IsLinearlyCompact R R)
    (hacc : WellFoundedGT {I : Ideal R // I.IsPrincipal}) : IsNoetherianRing R :=
  isNoetherianRing_iff.mpr (hlc.isNoetherian_of_hasMaxSubmodules (LCACCP.hasMaxSubmodules hlc hacc))

/-- In a non-Noetherian linearly compact domain there is a divisibility chain `zₙ = zₙ₊₁ ρₙ`
with `z₀ ≠ 0` and every `ρₙ` a nonzero nonunit. -/
theorem exists_divisibility_chain [IsDomain R] (hlc : IsLinearlyCompact R R)
    (hN : ¬ IsNoetherianRing R) :
    ∃ z ρ : ℕ → R, z 0 ≠ 0 ∧ (∀ n, z n = z (n + 1) * ρ n) ∧ ∀ n, ρ n ≠ 0 ∧ ¬ IsUnit (ρ n) := by
  have hnwf : ¬ WellFoundedGT {I : Ideal R // I.IsPrincipal} :=
    fun h => hN (isNoetherianRing_of_wellFoundedGT hlc h)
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

end MaximalRing

end DartLean
