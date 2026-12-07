module

public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingTheorems.T_75
public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.RingTheorems.T_101042

/-! # `T_101338` — right serial ∧ left Kasch ∧ ACC on left annihilators ⟹ semiprimary

Write `J = J(R)` and `S = r(J) = {y | J y = 0}`.  Right serial gives idempotents `eᵢ` with
`∑ eᵢ = 1` and each `eᵢ R` uniserial.

1. **Kasch witnesses.** For `e ≠ 0` idempotent pick a maximal left ideal `M ⊇ R(1 - e)`; then
   `J ⊆ M`, and left Kasch embeds `R ⧸ M` into `R`, giving `v ≠ 0` with `M v = 0`, so `e v = v`
   and `J v = 0`.  Comparing with `v` inside the uniserial `eᵢ R`, every `0 ≠ x ∈ eᵢ R` has
   `β` with `0 ≠ x β ∈ S` (`exists_mul_mem_rightAnn`).
2. **Strings.** There is no sequence `zₘ = cₘ zₘ₊₁` with `cₘ ∈ J` and each `zₘ` admitting such
   a `β`: the right annihilators `r(zₘ)` would strictly descend, and their left annihilators
   would strictly ascend, against ACC on left annihilators (`no_string`).
3. **`J` is left T-nilpotent.** If `x₀ ⋯ xₙ ≠ 0` for all `n` (`xᵢ ∈ J`), a König-type choice
   threads idempotents through the product: `aₘ = e_{iₘ} xₘ e_{iₘ₊₁} ∈ J` with every
   `a₀ ⋯ aₙ ≠ 0`.  Put `Qₙ = a₁ ⋯ aₙ ∈ e_{i₁} R`; then `Qₙ ∉ S`.  For a Kasch witness
   `v ∈ S ∩ e_{i₁} R`, uniseriality forces `v = Qₘ zₘ` and `zₘ = aₘ₊₁ zₘ₊₁` for all `m`,
   a string, contradicting step 2.
4. ACC on left annihilators and left T-nilpotence give `J` nilpotent
   (`FisherNil.isNilpotent_of_isLeftTNilpotent`); serial rings are semiperfect (`T_75`).

No published source is known. -/

@[expose] public section

universe u

open MulOpposite

namespace DartLean

namespace T101338

variable {R : Type u} [Ring R]

local notation "J" => Ring.jacobson R

/-- Left Kasch: a nonzero idempotent `e` has `v ≠ 0` with `e v = v` and `J v = 0`. -/
theorem kasch_witness (hk : P_81.left R) {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    ∃ v : R, v ≠ 0 ∧ e * v = v ∧ ∀ j ∈ J, j * v = 0 := by
  have hL : (Ideal.span {1 - e} : Ideal R) ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ Ideal.span {1 - e} := h ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h1
    apply he0
    have := congrArg (· * e) hr
    simp only [one_mul, mul_assoc, sub_mul, he.eq, sub_self, mul_zero] at this
    exact this.symm
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal _ hL
  have hsimple : IsSimpleModule R (R ⧸ M) := isSimpleModule_iff_isCoatom.mpr hM.out
  obtain ⟨I, -, ⟨g⟩⟩ := hk (R ⧸ M) hsimple
  have hann : ∀ r ∈ M, r * (g (Submodule.Quotient.mk 1) : R) = 0 := by
    intro r hr
    have : r • (Submodule.Quotient.mk 1 : R ⧸ M) = 0 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact hr
    have h2 := congrArg (fun y : I => (y : R)) (g.map_smul r (Submodule.Quotient.mk 1))
    simp only [this, map_zero, Submodule.coe_zero, Submodule.coe_smul, smul_eq_mul] at h2
    exact h2.symm
  refine ⟨g (Submodule.Quotient.mk 1), ?_, ?_, fun j hj => hann j
    (Ring.jacobson_le_of_isMaximal M hj)⟩
  · intro h0
    have : (Submodule.Quotient.mk 1 : R ⧸ M) = 0 :=
      g.injective (by rw [map_zero]; exact Subtype.ext h0)
    rw [Submodule.Quotient.mk_eq_zero] at this
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr this)
  · have := hann (1 - e) (hLM (Ideal.mem_span_singleton_self _))
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm

/-- Strings: no sequence `z m = c m * z (m+1)` with `c m ∈ J` and each `z m` having a
`β` with `0 ≠ z m β ∈ r(J)`. -/
theorem no_string (hacc : P_89.left R) (z c : ℕ → R) (hc : ∀ m, c m ∈ J)
    (hz : ∀ m, z m = c m * z (m + 1))
    (hess : ∀ m, ∃ β, z m * β ≠ 0 ∧ ∀ j ∈ J, j * (z m * β) = 0) : False := by
  obtain ⟨n, hn⟩ := hacc (fun n => {a : R | ∀ x ∈ {β : R | z n * β = 0}, a * x = 0})
    (fun n => ⟨_, rfl⟩)
    (fun n a ha β hβ => ha β (by
      change z n * β = 0
      rw [hz n, mul_assoc, show z (n + 1) * β = 0 from hβ, mul_zero]))
  obtain ⟨β, hβ0, hβJ⟩ := hess (n + 1)
  have hmem : z (n + 1) ∈ {a : R | ∀ x ∈ {β : R | z (n + 1) * β = 0}, a * x = 0} :=
    fun x hx => hx
  exact hβ0 (hn hmem β (by
    change z n * β = 0
    rw [hz n, mul_assoc]; exact hβJ _ (hc n)))

section Core

variable {ι : Type*} (s : Finset ι) (e : ι → R)

theorem tp_zero (x : ℕ → R) (k : ℕ) : DartLean.LCFinCogACCP.seg x k 0 = 1 := by simp [DartLean.LCFinCogACCP.seg]

theorem tp_succ (x : ℕ → R) (k n : ℕ) : DartLean.LCFinCogACCP.seg x k (n + 1) = x k * DartLean.LCFinCogACCP.seg x (k + 1) n := by
  simp only [DartLean.LCFinCogACCP.seg, List.ofFn_succ, List.prod_cons, Fin.val_zero, add_zero, Fin.val_succ]
  congr 2; ext i; simp only [add_assoc, add_comm 1]

theorem tp_succ' (x : ℕ → R) (k n : ℕ) : DartLean.LCFinCogACCP.seg x k (n + 1) = DartLean.LCFinCogACCP.seg x k n * x (k + n) := by
  simp only [DartLean.LCFinCogACCP.seg, List.ofFn_succ', List.prod_concat, Fin.val_castSucc, Fin.val_last]

theorem tp_eq_zero_mono (x : ℕ → R) {p : R} {k n N : ℕ} (h : p * DartLean.LCFinCogACCP.seg x k n = 0) (hN : n ≤ N) :
    p * DartLean.LCFinCogACCP.seg x k N = 0 := by
  induction N, hN using Nat.le_induction with
  | base => exact h
  | succ N _ ih => rw [tp_succ', ← mul_assoc, ih, zero_mul]

/-- `p` survives every tail product from position `k`. -/
def Good (x : ℕ → R) (p : R) (k : ℕ) : Prop := ∀ n, p * DartLean.LCFinCogACCP.seg x k n ≠ 0

theorem exists_good (hsum : ∑ i ∈ s, e i = 1) (x : ℕ → R) {p : R} {k : ℕ}
    (h : Good x p k) : ∃ i ∈ s, Good x (p * e i) k := by
  classical
  by_contra hne
  push Not at hne
  simp only [Good, ne_eq, not_forall, not_not] at hne
  choose! n hn using hne
  apply h (s.sup n)
  calc p * DartLean.LCFinCogACCP.seg x k (s.sup n) = ∑ i ∈ s, p * e i * DartLean.LCFinCogACCP.seg x k (s.sup n) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
    _ = 0 := Finset.sum_eq_zero fun i hi =>
        tp_eq_zero_mono x (hn i hi) (Finset.le_sup hi)

theorem good_step (x : ℕ → R) {p : R} {k : ℕ} (h : Good x p k) : Good x (p * x k) (k + 1) :=
  fun n => by rw [mul_assoc, ← tp_succ]; exact h (n + 1)

/-- The core: under the elementwise hypotheses, `J` is left T-nilpotent. -/
theorem isLeftTNilpotent (hacc : P_89.left R) (hsum : ∑ i ∈ s, e i = 1)
    (hidem : ∀ i ∈ s, IsIdempotentElem (e i))
    (hch : ∀ i ∈ s, ∀ x y : R, e i * x = x → e i * y = y →
      (∃ t, x = y * t) ∨ (∃ t, y = x * t))
    (hk : ∀ i ∈ s, e i ≠ 0 → ∃ v : R, v ≠ 0 ∧ e i * v = v ∧ ∀ j ∈ J, j * v = 0) :
    IsLeftTNilpotent J := by
  classical
  refine isLeftTNilpotent_of_forall_ofFn fun x hxJ => ?_
  by_contra hne
  push Not at hne
  -- essentiality inside each `e i R`
  have hess : ∀ i ∈ s, ∀ y : R, e i * y = y → y ≠ 0 →
      ∃ β, y * β ≠ 0 ∧ ∀ j ∈ J, j * (y * β) = 0 := by
    intro i hi y hy hy0
    have he0 : e i ≠ 0 := fun h => hy0 (by rw [← hy, h, zero_mul])
    obtain ⟨v, hv0, hve, hvJ⟩ := hk i hi he0
    rcases hch i hi y v hy hve with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨1, by rwa [mul_one], fun j hj => by rw [mul_one, ht, ← mul_assoc, hvJ j hj,
        zero_mul]⟩
    · exact ⟨t, by rwa [← ht], fun j hj => by rw [← ht]; exact hvJ j hj⟩
  have hgood0 : Good x 1 0 := by
    intro n
    cases n with
    | zero =>
      rw [tp_zero, mul_one]; intro h1
      apply hne 0
      rw [show (List.ofFn fun i : Fin (0 + 1) => x i).prod = x 0 by simp, ← mul_one (x 0), h1,
        mul_zero]
    | succ n =>
      rw [one_mul]
      convert hne n using 2
      simp [DartLean.LCFinCogACCP.seg]
  obtain ⟨i0, hi0, hg0⟩ := exists_good s e hsum x hgood0
  rw [one_mul] at hg0
  -- choice of the next idempotent
  let nxt : R → ℕ → ι := fun p k =>
    if h : ∃ i ∈ s, Good x (p * x k * e i) (k + 1) then h.choose else i0
  have hnxt : ∀ p k, Good x p k →
      nxt p k ∈ s ∧ Good x (p * x k * e (nxt p k)) (k + 1) := by
    intro p k hp
    have h := exists_good s e hsum x (good_step x hp)
    simp only [nxt, dite_eq_left h]
    exact h.choose_spec
  let qi : ℕ → R × ι := fun m => Nat.rec (e i0, i0)
    (fun m pr => (pr.1 * x m * e (nxt pr.1 m), nxt pr.1 m)) m
  let q : ℕ → R := fun m => (qi m).1
  let idx : ℕ → ι := fun m => (qi m).2
  have hq0 : q 0 = e i0 := rfl
  have hidx0 : idx 0 = i0 := rfl
  have hqS : ∀ m, q (m + 1) = q m * x m * e (idx (m + 1)) := fun m => rfl
  have hidxS : ∀ m, idx (m + 1) = nxt (q m) m := fun m => rfl
  have hinv : ∀ m, Good x (q m) m ∧ idx m ∈ s ∧ q m * e (idx m) = q m := by
    intro m
    induction m with
    | zero => exact ⟨hq0 ▸ hg0, hidx0 ▸ hi0, by rw [hq0, hidx0, (hidem i0 hi0).eq]⟩
    | succ m ih =>
      obtain ⟨h1, h2⟩ := hnxt (q m) m ih.1
      rw [hidxS] at *
      refine ⟨by rw [hqS, hidxS]; exact h2, h1, ?_⟩
      rw [hqS, hidxS, mul_assoc, (hidem _ h1).eq]
  have hqne : ∀ m, q m ≠ 0 := fun m h => (hinv m).1 0 (by rw [h, zero_mul])
  let E : ℕ → R := fun m => e (idx m)
  have hEi : ∀ m, IsIdempotentElem (E m) := fun m => hidem _ (hinv m).2.1
  let a : ℕ → R := fun m => E m * x m * E (m + 1)
  have haJ : ∀ m, a m ∈ J := fun m =>
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hxJ m))
  have haL : ∀ m, E m * a m = a m := fun m => by
    simp only [a, ← mul_assoc, (hEi m).eq]
  have haR : ∀ m, a m * E (m + 1) = a m := fun m => by
    simp only [a, mul_assoc, (hEi (m + 1)).eq]
  have hqa : ∀ m, q (m + 1) = q m * a m := fun m => by
    rw [hqS]; simp only [a, E, ← mul_assoc, (hinv m).2.2]
  let Q : ℕ → R := fun n => Nat.rec (E 1) (fun n Qn => Qn * a (n + 1)) n
  have hQ0 : Q 0 = E 1 := rfl
  have hQS : ∀ n, Q (n + 1) = Q n * a (n + 1) := fun n => rfl
  have hQR : ∀ n, Q n * E (n + 1) = Q n := by
    intro n; cases n with
    | zero => rw [hQ0]; exact (hEi 1).eq
    | succ n => rw [hQS, mul_assoc, haR (n + 1)]
  have hqQ : ∀ n, q (n + 1) = q 0 * a 0 * Q n := by
    intro n; induction n with
    | zero => rw [hqa, hQ0, mul_assoc]; exact congrArg (q 0 * ·) (haR 0).symm
    | succ n ih => rw [hqa (n + 1), ih, hQS, mul_assoc (q 0 * a 0)]
  have hQS' : ∀ n, ¬ ∀ j ∈ J, j * Q n = 0 := by
    intro n h
    apply hqne (n + 1)
    rw [hqQ, mul_assoc, h _ (haJ 0), mul_zero]
  have hE1 : E 1 ≠ 0 := fun h => hQS' 0 (fun j _ => by rw [hQ0, h, mul_zero])
  obtain ⟨v, hv0, hve, hvJ⟩ := hk _ (hinv 1).2.1 hE1
  -- the string
  let zz : ℕ → R := fun m => Nat.rec v (fun m zm =>
    E (m + 1 + 1) * Classical.epsilon fun w => zm = a (m + 1) * w) m
  have hzz0 : zz 0 = v := rfl
  have hzzS : ∀ m, zz (m + 1) =
      E (m + 1 + 1) * Classical.epsilon fun w => zz m = a (m + 1) * w := fun m => rfl
  have hdiv : ∀ m, E (m + 1) * zz m = zz m → v = Q m * zz m →
      ∃ w, zz m = a (m + 1) * w := by
    intro m hzE hvQ
    rcases hch _ (hinv (m + 1)).2.1 (zz m) (a (m + 1)) hzE (haL (m + 1)) with h | ⟨t, ht⟩
    · exact h
    · exfalso
      apply hQS' (m + 1)
      intro j hj
      rw [hQS, ht, ← mul_assoc, ← mul_assoc, mul_assoc j, ← hvQ, hvJ j hj, zero_mul]
  have hstep : ∀ m, (∃ w, zz m = a (m + 1) * w) →
      ∃ c, zz (m + 1) = E (m + 1 + 1) * c ∧ zz m = a (m + 1) * c := fun m h =>
    ⟨_, hzzS m, Classical.epsilon_spec h⟩
  have hzinv : ∀ m, E (m + 1) * zz m = zz m ∧ v = Q m * zz m := by
    intro m
    induction m with
    | zero => exact ⟨hve, by rw [hzz0, hQ0, hve]⟩
    | succ m ih =>
      obtain ⟨c, hz1, hc⟩ := hstep m (hdiv m ih.1 ih.2)
      refine ⟨by rw [hz1, ← mul_assoc, (hEi (m + 1 + 1)).eq], ?_⟩
      rw [ih.2, hc, hz1, hQS, mul_assoc (Q m), ← mul_assoc (a (m + 1)), haR (m + 1)]
  have hstr : ∀ m, zz m = a (m + 1) * zz (m + 1) := by
    intro m
    obtain ⟨c, hz1, hc⟩ := hstep m (hdiv m (hzinv m).1 (hzinv m).2)
    rw [hz1, ← mul_assoc, haR (m + 1), hc]
  refine no_string hacc zz (fun m => a (m + 1)) (fun m => haJ (m + 1)) hstr fun m => ?_
  refine hess _ (hinv (m + 1)).2.1 _ (hzinv m).1 fun h => hv0 ?_
  rw [(hzinv m).2, h, mul_zero]

end Core

/-- Right serial data, read elementwise on `R`. -/
theorem exists_right_serial (h : P_77.right R) :
    ∃ (ι : Type u) (s : Finset ι) (e : ι → R), ∑ i ∈ s, e i = 1 ∧
      (∀ i ∈ s, IsIdempotentElem (e i)) ∧
      ∀ i ∈ s, ∀ x y : R, e i * x = x → e i * y = y →
        (∃ t, x = y * t) ∨ (∃ t, y = x * t) := by
  obtain ⟨ι, f, hindep, hsup, hchain⟩ := h
  obtain ⟨s, a, hmem, hidem, hsum⟩ := exists_idempotents_of_iSupIndep hindep hsup
  refine ⟨ι, s, fun i => unop (a i), ?_, fun i hi => ?_, fun i _ x y hx hy => ?_⟩
  · rw [← Finset.unop_sum, hsum, unop_one]
  · exact congrArg unop (hidem i hi).eq
  have hspan : ∀ z : R, unop (a i) * z = z → Ideal.span {op z} ≤ f i := fun z hz =>
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
      have : op z = op z * a i := by rw [← op_unop (a i), ← op_mul, hz]
      rw [this]; exact Ideal.mul_mem_left _ _ (hmem i)))
  have key : ∀ z w : R, Ideal.span {op z} ≤ Ideal.span {op w} → ∃ t, z = w * t := by
    intro z w hle
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self _))
    exact ⟨unop r, by rw [← op_unop r, ← op_mul] at hr; exact (op_injective hr).symm⟩
  rcases hchain i _ _ (hspan x hx) (hspan y hy) with hle | hle
  · exact Or.inl (key x y hle)
  · exact Or.inr (key y x hle)

end T101338

open T101338 in
/-- **`T_101338`**: right serial ∧ left Kasch ∧ ACC on left annihilators ⟹ semiprimary. -/
@[dart_ring_theorem]
theorem T_101338 {R : Type u} [Ring R] : P_77.right R ∧ P_81.left R ∧ P_89.left R → P_20 R := by
  rintro ⟨h77, h81, h89⟩
  obtain ⟨ι, s, e, hsum, hidem, hch⟩ := exists_right_serial h77
  have hT := isLeftTNilpotent s e h89 hsum hidem hch fun i hi he0 =>
    kasch_witness h81 (hidem i hi) he0
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr (T_75 (Or.inr h77)).1
  exact ⟨hss, FisherNil.isNilpotent_of_isLeftTNilpotent h89 _ hT⟩

end DartLean
