module

public import DartLean.Slop.Excellence.JTwoChainRing
public import DartLean.Slop.RingProperties.P_170.Def

@[expose] public section

/-! # J-2 linearly compact rings: vanishing products of nilpotents, and the zero-dimensional case

Shared lemmas for `T_101269` (and the J-2 ∧ linearly compact rules `T_101267`, `T_101268`).
All rings are commutative; "linearly compact" is `P_170.left` (finitely solvable systems of
congruences modulo ideals are solvable).

* `J2LC.exists_prod_eq_zero_of_sq_eq_zero`: in a linearly compact ring, if
  `d₀, d₁, …` all square to zero then some finite product `d₀ ⋯ d_{n-1}` vanishes.  Proof: if not,
  `A = ⋃ₙ ann(d₀ ⋯ d_{n-1})` is a proper ideal and `B/AB` (`B = Σ dₖ R`) is free over `R/A` on the
  `dₖ` (multiply a relation by `∏_{j ≠ i} dⱼ`); the system `x ≡ d₀ + ⋯ + d_{n-1} mod AB + Σ_{i≥n} dᵢR`
  is finitely solvable but not solvable.
* `J2LC.exists_prod_eq_zero_of_pow_eq_zero`: the same for `bᵢ^q = 0` with `q`
  fixed.  Induction on `e` with `q ≤ 2^e`: apply the induction hypothesis to the squares of each
  tail, cut `ℕ` into blocks with square-zero block products, and apply `exists_prod_eq_zero_of_sq_eq_zero`.
* `J2LC.fg_maximalIdeal_of_isJ2_of_P_170` — a zero-dimensional local J-2 linearly compact ring has
  finitely generated maximal ideal: the ideals `K_q = (a : a^q = 0)` exhaust the nil maximal ideal
  `𝔫`, so the NN obstruction (`JTwoChain.not_isJ2_of_nil_chain`) gives `𝔫 = K_q`; J-2 makes
  `𝔫/𝔫²` finite-dimensional, `𝔫 = T + 𝔫²` with `T` finitely generated, and an element of `𝔫 ∖ T`
  would produce a sequence of elements with `aᵢ^q = 0` and all finite products nonzero.
* `J2LC.isNoetherianRing_of_isJ2_of_P_170_of_krullDimLE_zero` — a zero-dimensional J-2 linearly
  compact ring is Noetherian (indeed Artinian), via the local case at every maximal ideal.
-/

universe u

namespace DartLean

namespace J2LC

open Finset Pointwise

section SQ

variable {R : Type u} [CommRing R]

/-- Linear compactness passes along a surjective ring map. -/
theorem P_170_left_of_surjective {S : Type u} [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (h : P_170.left R) : P_170.left S := by
  intro ι J c hfin
  choose c' hc' using fun i => hf (c i)
  obtain ⟨x, hx⟩ := h ι (fun i => (J i).comap f) c' fun s => by
    obtain ⟨y, hy⟩ := hfin s
    obtain ⟨y', rfl⟩ := hf y
    exact ⟨y', fun i hi => by simpa [Ideal.mem_comap, hc'] using hy i hi⟩
  exact ⟨f x, fun i => by simpa [Ideal.mem_comap, hc'] using hx i⟩

/-- Products of initial segments. -/
theorem prod_range_dvd {d : ℕ → R} {n m : ℕ} (h : n ≤ m) :
    ∏ i ∈ range n, d i ∣ ∏ i ∈ range m, d i :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr h)

/-- The ideal `⋃ₙ ann(d₀ ⋯ d_{n-1})`. -/
def annUnion (d : ℕ → R) : Ideal R where
  carrier := {r | ∃ n, r * ∏ i ∈ range n, d i = 0}
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    obtain ⟨u, hu⟩ := prod_range_dvd (d := d) (le_max_left n m)
    obtain ⟨v, hv⟩ := prod_range_dvd (d := d) (le_max_right n m)
    refine ⟨max n m, ?_⟩
    have h1 : a * ∏ i ∈ range (max n m), d i = 0 := by rw [hu, ← mul_assoc, hn, zero_mul]
    have h2 : b * ∏ i ∈ range (max n m), d i = 0 := by rw [hv, ← mul_assoc, hm, zero_mul]
    rw [add_mul, h1, h2, add_zero]
  zero_mem' := ⟨0, zero_mul _⟩
  smul_mem' := by
    rintro c a ⟨n, hn⟩
    exact ⟨n, by rw [smul_eq_mul, mul_assoc, hn, mul_zero]⟩

theorem mem_annUnion {d : ℕ → R} {r : R} : r ∈ annUnion d ↔ ∃ n, r * ∏ i ∈ range n, d i = 0 :=
  Iff.rfl

/-- **Freeness.**  If the `dᵢ` square to zero, every coefficient of a linear relation among them
lies in `⋃ₙ ann(d₀ ⋯ d_{n-1})`. -/
theorem mem_annUnion_of_linearCombination_eq_zero {d : ℕ → R} (hd : ∀ k, d k ^ 2 = 0)
    (w : ℕ →₀ R) (hw : Finsupp.linearCombination R d w = 0) (i : ℕ) : w i ∈ annUnion d := by
  classical
  set N := max i (w.support.sup id) + 1 with hN
  have hiN : i ∈ range N := Finset.mem_range.mpr (by omega)
  have hsupp : w.support ⊆ range N := fun k hk => Finset.mem_range.mpr <| by
    have := Finset.le_sup (f := id) hk
    simp only [id] at this
    omega
  refine ⟨N, ?_⟩
  set c := ∏ j ∈ (range N).erase i, d j
  have hsum : Finsupp.linearCombination R d w = ∑ k ∈ range N, w k * d k := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset w hsupp]
    · rfl
    · intro k _; simp
  have key : (∑ k ∈ range N, w k * d k) * c = w i * ∏ j ∈ range N, d j := by
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [mul_assoc, Finset.mul_prod_erase _ _ hiN]
    · intro k hk hki
      have hk' : k ∈ (range N).erase i := Finset.mem_erase.mpr ⟨hki, hk⟩
      rw [show c = d k * ∏ j ∈ ((range N).erase i).erase k, d j from
        (Finset.mul_prod_erase _ _ hk').symm, show w k * d k * (d k * _) =
        w k * (d k ^ 2) * ∏ j ∈ ((range N).erase i).erase k, d j by ring, hd k]
      simp
    · intro h; exact absurd hiN h
  rw [← key, ← hsum, hw, zero_mul]

/-- In a linearly compact commutative ring, a sequence of square-zero elements has
a vanishing finite product. -/
theorem exists_prod_eq_zero_of_sq_eq_zero (hLC : P_170.left R) (d : ℕ → R)
    (hd : ∀ k, d k ^ 2 = 0) : ∃ n, ∏ i ∈ range n, d i = 0 := by
  classical
  by_contra hne
  push Not at hne
  set A := annUnion d
  have h1A : (1 : R) ∉ A := by
    rintro ⟨n, hn⟩
    exact hne n (by simpa using hn)
  set B : Ideal R := Submodule.span R (Set.range d)
  -- the system of congruences
  let I : ℕ → Ideal R := fun n => A • B ⊔ Submodule.span R (d '' {i | n ≤ i})
  let c : ℕ → R := fun n => ∑ i ∈ range n, d i
  obtain ⟨x, hx⟩ := hLC (ULift.{u} ℕ) (fun n => I n.down) (fun n => c n.down) fun s => by
    refine ⟨c (s.sup fun n => n.down), fun n hn => ?_⟩
    have hle : n.down ≤ s.sup fun n => n.down := Finset.le_sup (f := fun n => n.down) hn
    refine Submodule.mem_sup_right ?_
    simp only [c]
    rw [← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨i, ?_, rfl⟩
    exact (Finset.mem_Ico.mp hi).1
  have hx' : ∀ n, x - c n ∈ I n := fun n => hx ⟨n⟩
  -- `x ∈ B`
  have hxB : x ∈ B := by
    have h0 := hx' 0
    simp only [c, Finset.range_zero, Finset.sum_empty, sub_zero, I] at h0
    have hle : A • B ⊔ Submodule.span R (d '' {i | 0 ≤ i}) ≤ B :=
      sup_le Submodule.smul_le_right (Submodule.span_mono (by rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩))
    exact hle h0
  obtain ⟨r, hr⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hxB
  set m := r.support.sup id + 1
  have hrm : r m = 0 := by
    by_contra h
    have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr h)
    simp only [id] at this
    omega
  have hm := hx' (m + 1)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hm
  obtain ⟨t, ht, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum A d y).mp hy
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).mp hz
  set e : ℕ →₀ R := ∑ i ∈ range (m + 1), Finsupp.single i 1
  have hce : c (m + 1) = Finsupp.linearCombination R d e := by
    simp [e, c, map_sum]
  have hrel : Finsupp.linearCombination R d (r - e - l - t) = 0 := by
    rw [map_sub, map_sub, map_sub, ← hce]
    simp only [Finsupp.linearCombination_apply] at hyz ⊢
    rw [hr]
    simp only [smul_eq_mul] at hyz ⊢
    linear_combination -hyz
  have hmem := mem_annUnion_of_linearCombination_eq_zero hd _ hrel m
  have hem : e m = 1 := by
    simp [e, Finsupp.single_apply]
  have hlm : l m = 0 := by
    by_contra h
    have := hl (Finsupp.mem_support_iff.mpr h)
    simp at this
  simp only [Finsupp.coe_sub, Pi.sub_apply, hrm, hem, hlm] at hmem
  apply h1A
  have := A.sub_mem (A.neg_mem hmem) (ht m)
  convert this using 1
  ring

/-- `exists_prod_eq_zero_of_pow_eq_zero` for exponents that are powers of two. -/
theorem exists_prod_eq_zero_of_pow_two_pow_eq_zero (hLC : P_170.left R) :
    ∀ (e : ℕ) (b : ℕ → R), (∀ i, b i ^ (2 ^ e) = 0) → ∃ n, ∏ i ∈ range n, b i = 0 := by
  intro e
  induction e with
  | zero =>
    intro b hb
    exact ⟨1, by simpa using hb 0⟩
  | succ e ih =>
    intro b hb
    by_contra hne
    push Not at hne
    have hblk : ∀ s, ∃ m, ∏ j ∈ range m, b (s + j) ^ 2 = 0 := fun s =>
      ih (fun j => b (s + j) ^ 2) fun j => by
        rw [← pow_mul, ← pow_succ']; exact hb _
    choose L hL using hblk
    let st : ℕ → ℕ := fun k => Nat.rec 0 (fun _ s => s + L s) k
    have hst : ∀ k, st (k + 1) = st k + L (st k) := fun _ => rfl
    let d : ℕ → R := fun k => ∏ j ∈ range (L (st k)), b (st k + j)
    have hd : ∀ k, d k ^ 2 = 0 := fun k => by
      simp only [d]; rw [← Finset.prod_pow]; exact hL _
    obtain ⟨K, hK⟩ := exists_prod_eq_zero_of_sq_eq_zero hLC d hd
    have htel : ∀ K, ∏ k ∈ range K, d k = ∏ i ∈ range (st K), b i := by
      intro K
      induction K with
      | zero => simp [st]
      | succ K ihK => rw [Finset.prod_range_succ, ihK, hst, Finset.prod_range_add]
    exact hne _ ((htel K).symm.trans hK)

/-- In a linearly compact commutative ring, a sequence of elements with
`bᵢ^q = 0` (a fixed `q`) has a vanishing finite product. -/
theorem exists_prod_eq_zero_of_pow_eq_zero (hLC : P_170.left R) (q : ℕ) (b : ℕ → R)
    (hb : ∀ i, b i ^ q = 0) : ∃ n, ∏ i ∈ range n, b i = 0 :=
  exists_prod_eq_zero_of_pow_two_pow_eq_zero hLC q b fun i =>
    pow_eq_zero_of_le (Nat.lt_two_pow_self).le (hb i)

end SQ

section Local

open IsLocalRing

variable {S : Type u} [CommRing S]

/-- An element of `span (X * I)` that survives multiplication by `c` modulo `T` has a surviving
generator. -/
theorem exists_of_mem_span_mul {X : Set S} {I T : Ideal S} {y : S}
    (hy : y ∈ Submodule.span S (X * (I : Set S))) (c : S) (hc : c * y ∉ T) :
    ∃ a ∈ X, ∃ y' ∈ I, c * a * y' ∉ T := by
  induction hy using Submodule.span_induction generalizing c with
  | mem z hz =>
    obtain ⟨a, ha, y', hy', rfl⟩ := Set.mem_mul.mp hz
    exact ⟨a, ha, y', hy', by rwa [mul_assoc]⟩
  | zero => exact absurd (by simp) hc
  | add u v _ _ hu hv =>
    by_cases h : c * u ∈ T
    · exact hv c fun h' => hc (by rw [mul_add]; exact T.add_mem h h')
    · exact hu c h
  | smul r u _ hu =>
    exact hu c fun h => hc (by rw [smul_eq_mul, mul_left_comm]; exact T.mul_mem_left r h)

variable [IsLocalRing S] [Ring.KrullDimLE 0 S]

/-- The ideal generated by the elements of nilpotency index `≤ q`. -/
def nilIdx (S : Type u) [CommRing S] (q : ℕ) : Ideal S := Ideal.span {a | a ^ q = 0}

/-- In a zero-dimensional local J-2 ring, the maximal ideal is generated by elements of bounded
nilpotency index. -/
theorem exists_nilIdx_eq_maximalIdeal (hJ : IsJ2 S) : ∃ q, nilIdx S q = maximalIdeal S := by
  by_contra hne
  push Not at hne
  set 𝔫 := maximalIdeal S
  let _ : Field (S ⧸ 𝔫) := Ideal.Quotient.field 𝔫
  have hnil : ∀ x ∈ 𝔫, IsNilpotent x := fun x hx =>
    (Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal).mpr hx
  have hle : ∀ q, nilIdx S q ≤ 𝔫 := fun q => by
    rw [nilIdx, Ideal.span_le]
    intro a ha
    exact (Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal).mp ⟨q, ha⟩
  refine JTwoChain.not_isJ2_of_nil_chain 𝔫 hnil (fun n => nilIdx S (n + 1)) ?_ (fun n => hle _)
    ?_ (fun n => hne _) hJ
  · intro n m hnm
    refine Ideal.span_mono fun a (ha : a ^ (n + 1) = 0) => ?_
    exact pow_eq_zero_of_le (by omega) ha
  · intro t ht
    obtain ⟨k, hk⟩ := hnil t ht
    exact ⟨k, Ideal.subset_span (show t ^ (k + 1) = 0 from pow_eq_zero_of_le (by omega) hk)⟩

/-- **The local case.**  A zero-dimensional local J-2 linearly compact ring has finitely generated
maximal ideal. -/
theorem fg_maximalIdeal_of_isJ2_of_P_170 (hJ : IsJ2 S) (hLC : P_170.left S) :
    (maximalIdeal S).FG := by
  obtain ⟨q, hq⟩ := exists_nilIdx_eq_maximalIdeal hJ
  have := NotJ2.finite_cotangentSpace_of_isJ2 hJ
  obtain ⟨T, hTfg, hT𝔫, h𝔫T⟩ := NotJ2.exists_fg_sup_sq_of_finite_cotangentSpace (R := S)
  set 𝔫 := maximalIdeal S
  have hsq : 𝔫 ^ 2 = Submodule.span S ({a : S | a ^ q = 0} * (𝔫 : Set S)) := by
    rw [sq]
    nth_rewrite 1 [← hq]
    rw [nilIdx, ← Submodule.span_mul_span, Ideal.span, Submodule.span_eq]
  suffices h : 𝔫 ≤ T by
    have h' := le_antisymm hT𝔫 h
    rw [← h']
    exact hTfg
  by_contra hnot
  obtain ⟨x, hx𝔫, hxT⟩ := Set.not_subset.mp hnot
  let St := {p : S × S // p.2 ∈ 𝔫 ∧ p.1 * p.2 ∉ T}
  have step : ∀ p : St, ∃ a y' : S, a ^ q = 0 ∧ y' ∈ 𝔫 ∧ p.val.1 * a * y' ∉ T := by
    rintro ⟨⟨c, y⟩, hy, hcy⟩
    obtain ⟨t, ht, z, hz, rfl⟩ := Submodule.mem_sup.mp (h𝔫T hy)
    have hcz : c * z ∉ T := fun h => hcy (by rw [mul_add]; exact T.add_mem (T.mul_mem_left c ht) h)
    rw [hsq] at hz
    obtain ⟨a, ha, y', hy', h⟩ := exists_of_mem_span_mul hz c hcz
    exact ⟨a, y', ha, hy', h⟩
  choose a y' ha hy' hay using step
  let next : St → St := fun p => ⟨(p.val.1 * a p, y' p), hy' p, hay p⟩
  let p₀ : St := ⟨(1, x), hx𝔫, by simpa using hxT⟩
  let sq : ℕ → St := fun n => next^[n] p₀
  have hprod : ∀ n, (sq n).val.1 = ∏ i ∈ range n, a (sq i) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.prod_range_succ, ← ih]
      change (next^[n + 1] p₀).val.1 = _
      rw [Function.iterate_succ_apply']
  obtain ⟨n, hn⟩ := J2LC.exists_prod_eq_zero_of_pow_eq_zero hLC q (fun i => a (sq i))
    fun i => ha _
  have := (sq n).property.2
  rw [hprod, hn, zero_mul] at this
  exact this T.zero_mem

end Local

section Global

variable {R : Type u} [CommRing R]

/-- **A zero-dimensional J-2 linearly compact commutative ring is Noetherian** (indeed Artinian). -/
theorem isNoetherianRing_of_isJ2_of_P_170_of_krullDimLE_zero [Ring.KrullDimLE 0 R]
    (hJ : IsJ2 R) (hLC : P_170.left R) : IsNoetherianRing R := by
  have : IsArtinianRing R := NotJ2.isArtinianRing_of_isJ2_of_forall hJ fun P _ => by
    have hsurj := NotJ2.algebraMap_localization_surjective P
    have : Ring.KrullDimLE 0 (Localization.AtPrime P) :=
      Ring.KrullDimLE.of_isLocalization P
        (by rw [Ring.KrullDimLE.minimalPrimes_eq_setOfPred_isPrime]; exact inferInstanceAs P.IsPrime) _
    exact NotJ2.isNoetherianRing_of_fg_maximalIdeal
      (fg_maximalIdeal_of_isJ2_of_P_170 (hJ.of_isLocalization P.primeCompl _)
        (P_170_left_of_surjective _ hsurj hLC))
  infer_instance

end Global

end J2LC

end DartLean
