module

public import DartLean.Slop.RingTheorems.T_100967.DistribSIRegularHelpers
public import DartLean.Slop.Radicals.PrimeRadical

@[expose] public section

universe u

namespace DartLean

/-! # Right distributive ∧ left self-injective rings: nilpotents lie in every prime (T_101316)

Throughout, `R` satisfies `DistribSIRegular.Hyp0` (idempotents central, Stephenson's criterion,
left self-injective).  The proof feeds a *quotient* of `R` to the fibred chain core
`FibredChain.false_of_full`, with no Boolean-valued model and no Pierce stalks.

* **Joins.** `exists_join`: every set `S` of central idempotents has a join `e` (`d e = d` for
  `d ∈ S`, and `y d = 0` for all `d ∈ S` forces `y e = 0`): Baer on `Σ R d ⊕ {m | m S = 0}`.
  `exists_largest`: a property of central idempotents closed under shrinking and under joins of
  orthogonal families has a largest witness (Zorn).
* **The support `E x`** (relative to a fixed `β`): the largest central idempotent `e` with
  `β e ∈ R x R` in single-term form `β e = c x d`.
* **The ideal `K`** (relative to `β` and a central idempotent `ε` with `β e ≠ 0` for every
  nonzero central `e ≤ ε`): `K = {x | E x * ε = 0}`.  If `β = c β r β d` (the ideal `RβR` is
  idempotent), `R ⧸ K` is *fibrewise prime*: `a R b ⊆ K ⟹ E a E b ε = 0`.  Every central
  idempotent of `R ⧸ K` lifts, and `R ⧸ K` carries `FibredChainData` (the coset axiom only for
  full directions `z`, where `zR + K = (zε + 1 - ε)R` is principal, so left self-injectivity of
  `R` applies).
* **Main lemma** `eq_zero_of_eq_mul_mul`: a nilpotent `β = c β r β d` is zero.  Otherwise some
  power `t = β^k` is full and square-zero modulo `K` for `ε = E(β^k)(1 - E(β^(k+1)))`, and
  nilpotents lie in `J(R)` (Nicholson's semiregularity criterion), contradicting the core.
* Consequently `J(β)² ⊆ βR` for nilpotent `β`, so `β r β s β ∈ β² R`; a prime containing `β²`
  contains `β`, and every nilpotent lies in every prime.
-/

namespace DistribSITwoPrimal

open FibredChain DistribSIRegular

variable {R : Type u} [Ring R]

/-! ### Central idempotent calculus -/

section CI

/-- A finite left combination of central idempotents which is killed by each of them is zero. -/
theorem eq_zero_of_sum {ι : Type*} (F : Finset ι) :
    ∀ (d t : ι → R), (∀ i ∈ F, IsCI (d i)) → ∀ x : R, x = ∑ i ∈ F, t i * d i →
      (∀ i ∈ F, x * d i = 0) → x = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => intro d t _ x hx _; simpa using hx
  | insert j F hj ih =>
    intro d t hd x hx h0
    have he : IsCI (d j) := hd j (Finset.mem_insert_self _ _)
    have hxj : x * d j = 0 := h0 j (Finset.mem_insert_self _ _)
    have hx1 : x = x * (1 - d j) := by rw [mul_sub, mul_one, hxj, sub_zero]
    refine ih (fun i => d i * (1 - d j)) t (fun i hi => (hd i (Finset.mem_insert_of_mem hi)).mul
      he.one_sub) x ?_ (fun i hi => by rw [← mul_assoc, h0 i (Finset.mem_insert_of_mem hi),
        zero_mul])
    rw [hx1]
    conv_lhs => rw [hx]
    rw [Finset.sum_insert hj, add_mul, Finset.sum_mul, mul_assoc (t j), he.mul_one_sub, mul_zero,
      zero_add]
    simp only [mul_assoc]

/-- Moving a central idempotent to the right. -/
theorem _root_.DartLean.FibredChain.IsCI.mid {g : R} (hg : IsCI g) (a b : R) :
    a * g * b = a * b * g := by
  rw [mul_assoc, hg.2 b, ← mul_assoc]

/-- Transitivity of `e ≤ f :↔ e f = e`. -/
theorem _root_.DartLean.FibredChain.IsCI.le_trans' {e f g : R} (h1 : e * f = e)
    (h2 : f * g = f) : e * g = e := by
  rw [← h1, mul_assoc, h2]

/-- `e ≤ f ⟹ e g ≤ f g`. -/
theorem _root_.DartLean.FibredChain.IsCI.mul_le_mul_right' {e f g : R} (hg : IsCI g)
    (h1 : e * f = e) :
    e * g * (f * g) = e * g := by
  rw [← mul_assoc, hg.mid, h1, mul_assoc, hg.mul_self]

/-- `g ≤ e ∧ g ≤ f ⟹ g ≤ e f`. -/
theorem _root_.DartLean.FibredChain.IsCI.le_mul' {e f g : R} (h1 : g * e = g) (h2 : g * f = g) :
    g * (e * f) = g := by
  rw [← mul_assoc, h1, h2]

/-- Moving a central idempotent into a sandwich `c β r β d`. -/
theorem _root_.DartLean.FibredChain.IsCI.sandwich {g : R} (hg : IsCI g) {β : R} (c r d : R) :
    c * β * r * β * d * g = c * (β * g) * r * (β * g) * d := by
  symm
  simp only [mul_assoc]
  rw [hg.2 d, hg.2 (r * (β * (d * g)))]
  simp only [mul_assoc, hg.mul_self]

/-- Splitting along a central idempotent. -/
theorem _root_.DartLean.FibredChain.IsCI.split {f : R} (_hf : IsCI f) (a : R) :
    a = a * f + a * (1 - f) := by
  rw [mul_sub, mul_one]; abel

end CI

/-! ### Joins and largest witnesses -/

section Join

variable (h : Hyp0 R)
include h

/-- **Joins of central idempotents** (left self-injectivity). -/
theorem exists_join (S : Set R) (hS : ∀ d ∈ S, IsCI d) :
    ∃ e, IsCI e ∧ (∀ d ∈ S, d * e = d) ∧ ∀ y, (∀ d ∈ S, y * d = 0) → y * e = 0 := by
  classical
  let M := {m : R // ∀ d ∈ S, m * d = 0}
  let ι := S ⊕ M
  let v : ι → R := Sum.elim (fun d => d.val) (fun m => m.val)
  let w : ι → R := Sum.elim (fun d => d.val) (fun _ => 0)
  have hw : ∀ i, IsCI (w i) := fun i => by
    rcases i with d | m
    · exact hS _ d.property
    · exact isCI_zero
  have hvw : ∀ i, ∀ d ∈ S, v i * d = w i * d := fun i d hd => by
    rcases i with d' | m
    · rfl
    · change m.val * d = 0 * d
      rw [m.property d hd, zero_mul]
  obtain ⟨c, hc⟩ := baer_mul h.inj v w fun t ht => by
    refine eq_zero_of_sum t.support w t (fun i _ => hw i) _ rfl fun i _ => ?_
    rcases i with d | m
    · change (∑ k ∈ t.support, t k * w k) * d.val = 0
      rw [Finset.sum_mul]
      calc ∑ k ∈ t.support, t k * w k * d.val = ∑ k ∈ t.support, t k * v k * d.val :=
            Finset.sum_congr rfl fun k _ => by rw [mul_assoc, mul_assoc, hvw k d d.property]
        _ = 0 := by rw [← Finset.sum_mul, ht, zero_mul]
    · change _ * 0 = 0; rw [mul_zero]
  have hdc : ∀ d ∈ S, d * c = d := fun d hd => hc (Sum.inl ⟨d, hd⟩)
  have hm : ∀ m : R, (∀ d ∈ S, m * d = 0) → m * c = 0 := fun m hm => hc (Sum.inr ⟨m, hm⟩)
  have hidem : IsIdempotentElem c := by
    have := hm (1 - c) fun d hd => by
      rw [sub_mul, one_mul, ← (hS d hd).2 c, hdc d hd, sub_self]
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  exact ⟨c, isCI_of_idem h hidem, hdc, hm⟩

/-- **Largest witnesses.**  A property of central idempotents that passes to smaller central
idempotents and to joins of orthogonal families has a largest witness. -/
theorem exists_largest (P : R → Prop) (hdown : ∀ e f, IsCI e → P e → IsCI f → P (e * f))
    (hjoin : ∀ (S : Set R) e, (∀ d ∈ S, IsCI d ∧ P d) → S.Pairwise (fun d d' => d * d' = 0) →
      IsCI e → (∀ d ∈ S, d * e = d) → (∀ y, (∀ d ∈ S, y * d = 0) → y * e = 0) → P e) :
    ∃ e, IsCI e ∧ P e ∧ ∀ f, IsCI f → P f → f * e = f := by
  classical
  let 𝒮 : Set (Set R) := {S | (∀ d ∈ S, IsCI d ∧ d ≠ 0 ∧ P d) ∧
    S.Pairwise (fun d d' => d * d' = 0)}
  obtain ⟨M, hM⟩ := zorn_subset 𝒮 fun c hc hch => by
    refine ⟨⋃₀ c, ⟨fun d hd => ?_, fun x hx y hy hxy => ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs, hds⟩ := hd
      exact (hc hs).1 d hds
    · obtain ⟨s₁, hs₁, hx₁⟩ := hx
      obtain ⟨s₂, hs₂, hy₂⟩ := hy
      rcases hch.total hs₁ hs₂ with h | h
      · exact (hc hs₂).2 (h hx₁) hy₂ hxy
      · exact (hc hs₁).2 hx₁ (h hy₂) hxy
  have hMS : M ∈ 𝒮 := hM.prop
  obtain ⟨e, he, hde, hy⟩ := exists_join h M fun d hd => (hMS.1 d hd).1
  have hPe : P e := hjoin M e (fun d hd => ⟨(hMS.1 d hd).1, (hMS.1 d hd).2.2⟩) hMS.2 he hde hy
  refine ⟨e, he, hPe, fun f hf hPf => ?_⟩
  set f' := f * (1 - e)
  have hf' : IsCI f' := hf.mul he.one_sub
  have horth : ∀ d ∈ M, f' * d = 0 := fun d hd => by
    change f * (1 - e) * d = 0
    rw [mul_assoc, sub_mul, one_mul, he.2 d, hde d hd, sub_self, mul_zero]
  by_contra hne
  have hf'0 : f' ≠ 0 := by
    intro h0
    apply hne
    have : f - f * e = 0 := by rw [← mul_one f, mul_assoc, one_mul, ← mul_sub]; exact h0
    exact (sub_eq_zero.mp this).symm
  have hins : insert f' M ∈ 𝒮 := by
    refine ⟨fun d hd => ?_, ?_⟩
    · rcases hd with rfl | hd
      · exact ⟨hf', hf'0, hdown f (1 - e) hf hPf he.one_sub⟩
      · exact hMS.1 d hd
    · refine hMS.2.insert fun d hd _ => ⟨horth d hd, ?_⟩
      rw [← hf'.2 d]; exact horth d hd
  have hmem : f' ∈ M := hM.eq_of_subset hins (Set.subset_insert _ _) ▸ Set.mem_insert _ _
  apply hf'0
  have := hde f' hmem
  rw [← this]
  change f * (1 - e) * e = 0
  rw [mul_assoc, sub_mul, one_mul, he.mul_self, sub_self, mul_zero]

end Join

/-! ### The support `E x` relative to `β` -/

section Supp

variable (β : R)

/-- `β e ∈ R x R`, in single-term form. -/
def InI (x e : R) : Prop := ∃ c d, β * e = c * x * d

variable (h : Hyp0 R)
include h

theorem exists_E (x : R) : ∃ e, IsCI e ∧ InI β x e ∧ ∀ f, IsCI f → InI β x f → f * e = f := by
  classical
  refine exists_largest h (InI β x)
    (fun e f _ ⟨c, d, hcd⟩ _ => ⟨c, d * f, by rw [← mul_assoc, hcd, mul_assoc]⟩) ?_
  intro S e hS hpw he hde hy
  let fc : R → R := fun d => if hd : d ∈ S then (hS d hd).2.choose else 0
  let fd : R → R := fun d => if hd : d ∈ S then (hS d hd).2.choose_spec.choose else 0
  obtain ⟨c, hc⟩ := glue h S (fun d hd => (hS d hd).1) hpw fc
  obtain ⟨d, hd⟩ := glue h S (fun d hd => (hS d hd).1) hpw fd
  have key := hy (β * e - c * x * (d * e)) fun d' hd' => by
    have he' := (hS d' hd').1
    have hγδ : β * d' = fc d' * x * fd d' := by
      simp only [fc, fd, hd', ↓reduceDIte]
      exact (hS d' hd').2.choose_spec.choose_spec
    have hed : e * d' = d' := by rw [he.2 d', hde d' hd']
    calc (β * e - c * x * (d * e)) * d' = β * (e * d') - c * x * (d * (e * d')) := by
          simp only [sub_mul, mul_assoc]
      _ = β * d' - c * (x * (d * d')) := by rw [hed]; simp only [mul_assoc]
      _ = β * d' - c * (x * (fd d' * d')) := by rw [hd d' hd']
      _ = β * d' - c * d' * (x * fd d') := by
          rw [← mul_assoc x, ← he'.2 (x * fd d')]; simp only [mul_assoc]
      _ = β * d' - fc d' * (d' * (x * fd d')) := by rw [hc d' hd']; simp only [mul_assoc]
      _ = β * d' - fc d' * x * fd d' * d' := by rw [he'.2]; simp only [mul_assoc]
      _ = 0 := by rw [← hγδ, mul_assoc, he'.mul_self, sub_self]
  refine ⟨c, d * e, ?_⟩
  have e1 : (β * e - c * x * (d * e)) * e = β * e - c * x * (d * e) := by
    simp only [sub_mul, mul_assoc, he.mul_self]
  rw [e1, sub_eq_zero] at key
  exact key

/-- The support of `x` relative to `β`: the largest central idempotent `e` with `β e ∈ R x R`. -/
noncomputable def E (x : R) : R := (exists_E β h x).choose

variable {β h}

theorem E_ci (x : R) : IsCI (E β h x) := (exists_E β h x).choose_spec.1

theorem E_spec (x : R) : InI β x (E β h x) := (exists_E β h x).choose_spec.2.1

theorem E_max {x f : R} (hf : IsCI f) (hx : InI β x f) : f * E β h x = f :=
  (exists_E β h x).choose_spec.2.2 f hf hx

/-- `E` decreases along `y ∈ R x R`. -/
theorem E_le_of {x y : R} (hy : ∃ c d, y = c * x * d) : E β h y * E β h x = E β h y := by
  obtain ⟨c, d, rfl⟩ := hy
  obtain ⟨c', d', h'⟩ := E_spec (β := β) (h := h) (c * x * d)
  exact E_max (E_ci _) ⟨c' * c, d * d', by rw [h']; simp only [mul_assoc]⟩

theorem E_mul_left_le (r x : R) : E β h (r * x) * E β h x = E β h (r * x) :=
  E_le_of ⟨r, 1, by rw [mul_one]⟩

theorem E_mul_right_le (x r : R) : E β h (x * r) * E β h x = E β h (x * r) :=
  E_le_of ⟨1, r, by rw [one_mul]⟩

theorem E_eq_one {x : R} (hx : InI β x 1) : E β h x = 1 := by
  have := E_max (h := h) isCI_one hx
  rw [one_mul] at this
  exact this

theorem E_self : E β h β = 1 := E_eq_one ⟨1, 1, by simp⟩

theorem E_one : E β h 1 = 1 := E_eq_one ⟨β, 1, by simp⟩

/-- `E x * g ≤ E (x g)` for a central idempotent `g`. -/
theorem E_mul_ci_ge {x g : R} (hg : IsCI g) : E β h x * g * E β h (x * g) = E β h x * g := by
  refine E_max ((E_ci x).mul hg) ?_
  obtain ⟨c, d, hcd⟩ := E_spec (β := β) (h := h) x
  refine ⟨c, d, ?_⟩
  rw [← mul_assoc, hcd, mul_assoc, ← hg.2 d]; simp only [mul_assoc]

theorem E_neg (x : R) : E β h (-x) = E β h x :=
  (E_ci _).eq_of_le (E_ci _) (E_le_of ⟨-1, 1, by simp⟩) (E_le_of ⟨-1, 1, by simp⟩)

/-- Splitting `E (x + y)` along a comparability idempotent. -/
theorem E_add (x y : R) : ∃ f, IsCI f ∧ E β h (x + y) * f * E β h x = E β h (x + y) * f ∧
    E β h (x + y) * (1 - f) * E β h y = E β h (x + y) * (1 - f) := by
  obtain ⟨f, hf, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := compare h x y
  obtain ⟨c, d, hcd⟩ := E_spec (β := β) (h := h) (x + y)
  refine ⟨f, hf, E_max ((E_ci _).mul hf) ⟨c, (f + r₁) * d, ?_⟩,
    E_max ((E_ci _).mul hf.one_sub) ⟨c, (r₂ + (1 - f)) * d, ?_⟩⟩
  · calc β * (E β h (x + y) * f) = c * ((x + y) * f) * d := by
          rw [← mul_assoc, hcd, mul_assoc c, mul_assoc c, mul_assoc (x + y), ← hf.2 d]
          simp only [mul_assoc]
      _ = c * x * ((f + r₁) * d) := by
          rw [add_mul, hr₁]; noncomm_ring
  · calc β * (E β h (x + y) * (1 - f)) = c * ((x + y) * (1 - f)) * d := by
          rw [← mul_assoc, hcd, mul_assoc c, mul_assoc c, mul_assoc (x + y),
            ← hf.one_sub.2 d]
          simp only [mul_assoc]
      _ = c * y * ((r₂ + (1 - f)) * d) := by
          rw [add_mul, hr₂]; noncomm_ring

end Supp

/-! ### The ideal `K` relative to `β` and `ε` -/

section Ideal

variable {β : R} {h : Hyp0 R} {ε : R}

/-- Standing hypotheses on `ε`: a central idempotent below the support of `β`. -/
structure EpsHyp (β ε : R) : Prop where
  ci : IsCI ε
  faithful : ∀ e, IsCI e → e * ε = e → β * e = 0 → e = 0

variable (h) (ε) in
/-- The relative support `E x * ε`. -/
noncomputable def sε (β x : R) : R := E β h x * ε

variable (hε : EpsHyp β ε)
include hε

theorem sε_ci (x : R) : IsCI (sε h ε β x) := (E_ci x).mul hε.ci

theorem sε_le_ε (x : R) : sε h ε β x * ε = sε h ε β x := by
  simp only [sε, mul_assoc, hε.ci.mul_self]

/-- `E (x g) ε ≤ g`. -/
theorem sε_mul_ci_le {x g : R} (hg : IsCI g) : sε h ε β (x * g) * g = sε h ε β (x * g) := by
  have he : IsCI (sε h ε β (x * g)) := sε_ci hε _
  obtain ⟨c, d, hcd⟩ := E_spec (β := β) (h := h) (x * g)
  have hle : sε h ε β (x * g) * (1 - g) * ε = sε h ε β (x * g) * (1 - g) := by
    rw [← hε.ci.mid, sε_le_ε hε]
  have h0 : β * (sε h ε β (x * g) * (1 - g)) = 0 := by
    have hxg : x * g * (1 - g) = 0 := by rw [mul_assoc, hg.mul_one_sub, mul_zero]
    calc β * (sε h ε β (x * g) * (1 - g)) = β * E β h (x * g) * ε * (1 - g) := by
          simp only [sε, mul_assoc]
      _ = c * (x * g) * (1 - g) * d * ε := by
          rw [hcd, ← hg.one_sub.mid (c * (x * g) * d) ε, ← hg.one_sub.mid (c * (x * g)) d]
      _ = 0 := by rw [mul_assoc c (x * g), hxg, mul_zero, zero_mul, zero_mul]
  have := hε.faithful _ (he.mul hg.one_sub) hle h0
  rw [mul_sub, mul_one, sub_eq_zero] at this
  exact this.symm

/-- `sε (x g) = sε x * g`. -/
theorem sε_mul_ci {x g : R} (hg : IsCI g) : sε h ε β (x * g) = sε h ε β x * g := by
  have h1 : sε h ε β (x * g) * (sε h ε β x * g) = sε h ε β (x * g) := by
    refine IsCI.le_mul' ?_ (sε_mul_ci_le hε hg)
    change E β h (x * g) * ε * (E β h x * ε) = E β h (x * g) * ε
    rw [IsCI.mul_le_mul_right' hε.ci (E_mul_right_le x g)]
  have h2 : sε h ε β x * g * sε h ε β (x * g) = sε h ε β x * g := by
    change E β h x * ε * g * (E β h (x * g) * ε) = E β h x * ε * g
    rw [hε.ci.mid, IsCI.mul_le_mul_right' hε.ci (E_mul_ci_ge hg)]
  exact (sε_ci hε _).eq_of_le ((sε_ci hε _).mul hg) h1 h2

theorem sε_le_of {x y : R} (hy : ∃ c d, y = c * x * d) : sε h ε β y * sε h ε β x = sε h ε β y :=
  IsCI.mul_le_mul_right' hε.ci (E_le_of hy)

omit hε in
theorem sε_one : sε h ε β 1 = ε := by simp [sε, E_one]

omit hε in
theorem sε_self : sε h ε β β = ε := by simp [sε, E_self]

theorem sε_of_le {g : R} (hg : IsCI g) (hgε : g * ε = g) : sε h ε β g = g := by
  have := sε_mul_ci (h := h) hε (x := 1) hg
  rwa [one_mul, sε_one, hε.ci.2, hgε] at this

theorem sε_zero : sε h ε β 0 = 0 := by
  refine hε.faithful _ (sε_ci hε _) (sε_le_ε hε _) ?_
  obtain ⟨c, d, hcd⟩ := E_spec (β := β) (h := h) 0
  change β * (E β h 0 * ε) = 0
  rw [← mul_assoc, hcd, mul_zero, zero_mul, zero_mul]

omit hε in
theorem sε_neg (x : R) : sε h ε β (-x) = sε h ε β x := by simp [sε, E_neg]

/-- Splitting `sε (x + y)`. -/
theorem sε_add (x y : R) : ∃ f, IsCI f ∧ sε h ε β (x + y) * f * sε h ε β x = sε h ε β (x + y) * f ∧
    sε h ε β (x + y) * (1 - f) * sε h ε β y = sε h ε β (x + y) * (1 - f) := by
  obtain ⟨f, hf, h1, h2⟩ := E_add (β := β) (h := h) x y
  refine ⟨f, hf, ?_, ?_⟩
  · change E β h (x + y) * ε * f * (E β h x * ε) = E β h (x + y) * ε * f
    rw [hε.ci.mid, IsCI.mul_le_mul_right' hε.ci h1]
  · change E β h (x + y) * ε * (1 - f) * (E β h y * ε) = E β h (x + y) * ε * (1 - f)
    rw [hε.ci.mid, IsCI.mul_le_mul_right' hε.ci h2]

theorem sε_add_eq_zero {x y : R} (hx : sε h ε β x = 0) (hy : sε h ε β y = 0) :
    sε h ε β (x + y) = 0 := by
  obtain ⟨f, hf, h1, h2⟩ := sε_add hε (h := h) x y
  rw [hx, mul_zero] at h1
  rw [hy, mul_zero] at h2
  rw [hf.split (sε h ε β (x + y)), ← h1, ← h2, add_zero]

theorem sε_le_of_sub {x y : R} (hxy : sε h ε β (x - y) = 0) :
    sε h ε β x * sε h ε β y = sε h ε β x := by
  obtain ⟨f, hf, h1, h2⟩ := sε_add hε (h := h) y (x - y)
  rw [add_sub_cancel] at h1 h2
  rw [hxy, mul_zero] at h2
  have hx : sε h ε β x = sε h ε β x * f := by
    conv_lhs => rw [hf.split (sε h ε β x), ← h2, add_zero]
  rw [hx, h1]

theorem sε_congr {x y : R} (hxy : sε h ε β (x - y) = 0) : sε h ε β x = sε h ε β y := by
  have hyx : sε h ε β (y - x) = 0 := by rw [← neg_sub, sε_neg, hxy]
  exact (sε_ci hε _).eq_of_le (sε_ci hε _) (sε_le_of_sub hε hxy) (sε_le_of_sub hε hyx)

theorem sε_mul_one_sub (x : R) : sε h ε β (x * (1 - sε h ε β x)) = 0 := by
  rw [sε_mul_ci hε (sε_ci hε x).one_sub, (sε_ci hε x).mul_one_sub]

theorem sε_one_sub_ε : sε h ε β (1 - ε) = 0 := by
  have := sε_mul_ci (h := h) hε (x := 1) hε.ci.one_sub
  rw [one_mul, sε_one, hε.ci.mul_one_sub] at this
  exact this

variable (h) in
/-- The ideal `K = {x | E x * ε = 0}`. -/
def K : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x | sε h ε β x = 0} (sε_zero hε) (fun hx hy => sε_add_eq_zero hε hx hy)
    (fun {x} hx => by
      change sε h ε β (-x) = 0
      rw [sε_neg]; exact hx)
    (fun {x y} hy => by
      change sε h ε β (x * y) = 0
      have := sε_le_of (h := h) hε (x := y) (y := x * y) ⟨x, 1, by rw [mul_one]⟩
      change sε h ε β y = 0 at hy
      rw [hy, mul_zero] at this; exact this.symm)
    (fun {x y} hx => by
      change sε h ε β (x * y) = 0
      have := sε_le_of (h := h) hε (x := x) (y := x * y) ⟨1, y, by rw [one_mul]⟩
      change sε h ε β x = 0 at hx
      rw [hx, mul_zero] at this; exact this.symm)

theorem mem_K {x : R} : x ∈ K h hε ↔ sε h ε β x = 0 := by
  simp [K]

/-- `K` is *fibrewise prime* when `RβR` is idempotent. -/
theorem sε_mul_eq_zero (hβ : ∃ c r d, β = c * β * r * β * d) {a b : R}
    (hab : ∀ r, a * r * b ∈ K h hε) : sε h ε β a * sε h ε β b = 0 := by
  obtain ⟨c₀, r₀, d₀, hβ⟩ := hβ
  set u := E β h a
  set v := E β h b
  have hu : IsCI u := E_ci a
  have hv : IsCI v := E_ci b
  obtain ⟨c₁, d₁, h₁⟩ := E_spec (β := β) (h := h) a
  obtain ⟨c₂, d₂, h₂⟩ := E_spec (β := β) (h := h) b
  set H := u * ε * (v * ε)
  have hH : IsCI H := (hu.mul hε.ci).mul (hv.mul hε.ci)
  -- `β H = c₀ (β H) r₀ (β H) d₀`
  have e0 : β * H = c₀ * (β * H) * r₀ * (β * H) * d₀ := by
    conv_lhs => rw [hβ]
    exact hH.sandwich c₀ r₀ d₀
  have e1 : β * H = c₁ * a * (d₁ * (ε * (v * ε))) := by
    calc β * H = β * u * (ε * (v * ε)) := by simp only [H, mul_assoc]
      _ = _ := by rw [h₁]; simp only [mul_assoc]
  have e2 : β * H = c₂ * b * (d₂ * (u * ε * ε)) := by
    have : H = v * (u * ε * ε) := by
      simp only [H]
      rw [← mul_assoc, ← hv.2 (u * ε)]; simp only [mul_assoc]
    rw [this, ← mul_assoc, h₂]; simp only [mul_assoc]
  have hmem : β * H ∈ K h hε := by
    have : β * H = c₀ * c₁ * (a * (d₁ * (ε * (v * ε)) * r₀ * c₂) * b) *
        (d₂ * (u * ε * ε) * d₀) :=
      calc β * H = c₀ * (β * H) * r₀ * (β * H) * d₀ := e0
        _ = c₀ * (c₁ * a * (d₁ * (ε * (v * ε)))) * r₀ * (c₂ * b * (d₂ * (u * ε * ε))) * d₀ := by
          rw [← e1, ← e2]
        _ = _ := by simp only [mul_assoc]
    rw [this]
    exact (K h hε).mul_mem_right _ _ ((K h hε).mul_mem_left _ _ (hab _))
  rw [mem_K, sε_mul_ci hε hH, sε_self] at hmem
  have hHε : H * ε = H := by simp only [H, mul_assoc, hε.ci.mul_self]
  have hH0 : H = 0 := by rw [← hHε, ← hε.ci.2, hmem]
  exact hH0

/-- Lifting central idempotents modulo `K`. -/
theorem sub_sε_mem (hβ : ∃ c r d, β = c * β * r * β * d) {e₀ : R}
    (he : ∀ r, e₀ * r * (1 - e₀) ∈ K h hε) : e₀ - sε h ε β e₀ ∈ K h hε := by
  have h0 := sε_mul_eq_zero hε hβ he
  have h1 : e₀ * (1 - sε h ε β e₀) ∈ K h hε := (mem_K hε).mpr (sε_mul_one_sub hε e₀)
  have h2 : (1 - e₀) * sε h ε β e₀ ∈ K h hε := by
    rw [mem_K, sε_mul_ci hε (sε_ci hε e₀), ← (sε_ci hε e₀).2, h0]
  have : e₀ - sε h ε β e₀ = e₀ * (1 - sε h ε β e₀) - (1 - e₀) * sε h ε β e₀ := by noncomm_ring
  rw [this]; exact (K h hε).sub_mem h1 h2

end Ideal

/-! ### Images of central idempotents and of `J` -/

section Map

variable {S : Type*} [Ring S] {φ : R →+* S}

theorem isCI_map (hφ : Function.Surjective φ) {e : R} (he : IsCI e) : IsCI (φ e) := by
  refine ⟨he.1.map φ, fun q => ?_⟩
  obtain ⟨r, rfl⟩ := hφ q
  rw [← map_mul, he.2 r, map_mul]

theorem isJ_map (hφ : Function.Surjective φ) {x : R} (hx : IsJ x) : IsJ (φ x) := fun a b => by
  obtain ⟨a, rfl⟩ := hφ a
  obtain ⟨b, rfl⟩ := hφ b
  simpa using (hx a b).map φ

end Map

/-! ### The quotient `R ⧸ K` carries fibred chain data -/

section Quot

variable {β : R} {h : Hyp0 R} {ε : R} (hε : EpsHyp β ε)

variable (h) in
/-- The quotient ring `R ⧸ K`. -/
abbrev Q := R ⧸ (K h hε).asIdeal

variable (h) in
/-- The quotient map. -/
abbrev π : R →+* Q h hε := Ideal.Quotient.mk _

theorem π_eq_zero_iff {x : R} : π h hε x = 0 ↔ sε h ε β x = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal, mem_K]

theorem π_eq_iff {x y : R} : π h hε x = π h hε y ↔ sε h ε β (x - y) = 0 := by
  rw [Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal, mem_K]

theorem π_surj : Function.Surjective (π h hε) := Ideal.Quotient.mk_surjective

variable (h) in
/-- A chosen lift. -/
noncomputable def lift (q : Q h hε) : R := Function.surjInv (π_surj hε) q

theorem π_lift (q : Q h hε) : π h hε (lift h hε q) = q := Function.surjInv_eq _ q

theorem π_ε : π h hε ε = 1 := by
  rw [eq_comm, ← map_one (π h hε), π_eq_iff]; exact sε_one_sub_ε hε

theorem π_mul_sε (x : R) : π h hε (x * sε h ε β x) = π h hε x := by
  rw [π_eq_iff, show x * sε h ε β x - x = -(x * (1 - sε h ε β x)) by noncomm_ring, sε_neg,
    sε_mul_one_sub hε]

variable (hβ : ∃ c r d, β = c * β * r * β * d)
include hβ

/-- Every central idempotent of `R ⧸ K` is the image of a relative support. -/
theorem π_sε_lift {q : Q h hε} (hq : IsCI q) : π h hε (sε h ε β (lift h hε q)) = q := by
  set e₀ := lift h hε q
  have he : ∀ r, e₀ * r * (1 - e₀) ∈ K h hε := fun r => by
    rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.Quotient.eq_zero_iff_mem]
    change π h hε (e₀ * r * (1 - e₀)) = 0
    rw [map_mul, map_mul, map_sub, map_one, π_lift, hq.2, mul_assoc, hq.mul_one_sub, mul_zero]
  have := sub_sε_mem hε hβ he
  rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.Quotient.eq] at this
  rw [← this, π_lift]

theorem supp_le' {q e : Q h hε} (he : IsCI e) (hqe : q * e = q) :
    π h hε (sε h ε β (lift h hε q)) * e = π h hε (sε h ε β (lift h hε q)) := by
  set x := lift h hε q
  set f := sε h ε β (lift h hε e)
  have hf : IsCI f := sε_ci hε _
  have hfe : π h hε f = e := π_sε_lift hε hβ he
  have h1 : sε h ε β (x * (1 - f)) = 0 := by
    have : π h hε (x * f) = π h hε x := by rw [map_mul, hfe, π_lift, hqe]
    rw [π_eq_iff, show x * f - x = -(x * (1 - f)) by noncomm_ring, sε_neg] at this
    exact this
  rw [sε_mul_ci hε hf.one_sub, mul_sub, mul_one, sub_eq_zero] at h1
  rw [← hfe, ← map_mul, ← h1]

theorem glue' (D : Set (Q h hε)) (hD : ∀ d ∈ D, IsCI d) (hpw : D.Pairwise (fun d d' => d * d' = 0))
    (F : Q h hε → Q h hε) : ∃ r, ∀ d ∈ D, r * d = F d * d := by
  classical
  let lf : Q h hε → R := fun d => sε h ε β (lift h hε d)
  have hlf : ∀ d ∈ D, π h hε (lf d) = d := fun d hd => π_sε_lift hε hβ (hD d hd)
  have hci : ∀ d, IsCI (lf d) := fun d => sε_ci hε _
  have hle : ∀ d, lf d * ε = lf d := fun d => sε_le_ε hε _
  let D' := lf '' D
  have horth : D'.Pairwise (fun d d' => d * d' = 0) := by
    rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩ hne
    have h12 : d₁ ≠ d₂ := fun h12 => hne (by rw [h12])
    have hz : π h hε (lf d₁ * lf d₂) = 0 := by rw [map_mul, hlf d₁ hd₁, hlf d₂ hd₂, hpw hd₁ hd₂ h12]
    rw [π_eq_zero_iff, sε_of_le hε ((hci d₁).mul (hci d₂))
      (by rw [mul_assoc, hle])] at hz
    exact hz
  obtain ⟨r, hr⟩ := glue h D' (by rintro _ ⟨d, -, rfl⟩; exact hci d) horth
    (fun y => lift h hε (F (π h hε y)))
  refine ⟨π h hε r, fun d hd => ?_⟩
  have := hr (lf d) ⟨d, hd, rfl⟩
  rw [← hlf d hd, ← map_mul, this, map_mul, π_lift]

omit hβ in
theorem compare' (a b : Q h hε) :
    ∃ e, IsCI e ∧ (∃ r, b * e = a * r) ∧ ∃ r, a * (1 - e) = b * r := by
  obtain ⟨f, hf, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := compare h (lift h hε a) (lift h hε b)
  refine ⟨π h hε f, isCI_map (π_surj hε) hf, ⟨π h hε r, ?_⟩, ⟨π h hε r', ?_⟩⟩
  · have := congrArg (π h hε) hr
    rwa [map_mul, map_mul, π_lift, π_lift] at this
  · have := congrArg (π h hε) hr'
    rwa [map_mul, map_mul, map_sub, map_one, π_lift, π_lift] at this

theorem prime' (a b : Q h hε) (hab : ∀ r, a * r * b = 0) :
    π h hε (sε h ε β (lift h hε a)) * π h hε (sε h ε β (lift h hε b)) = 0 := by
  rw [← map_mul, sε_mul_eq_zero hε hβ fun r => ?_, map_zero]
  rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.Quotient.eq_zero_iff_mem]
  change π h hε (lift h hε a * r * lift h hε b) = 0
  rw [map_mul, map_mul, π_lift, π_lift, hab]

omit hβ in
/-- For a full `z` (`sε z = ε`), `z R + K ⊆ (z ε + 1 - ε) R`, elementwise. -/
theorem exists_eq_mul_of_full {z m : R} (hz : sε h ε β z = ε) {q : Q h hε}
    (hm : π h hε m = π h hε z * q) : ∃ r, m = (z * ε + (1 - ε)) * r := by
  have hε' := hε.ci
  have hZε : (z * ε + (1 - ε)) * ε = z * ε := by
    rw [add_mul, mul_assoc, hε'.mul_self, sub_mul, one_mul, hε'.mul_self, sub_self, add_zero]
  have hZ1 : (z * ε + (1 - ε)) * (1 - ε) = 1 - ε := by
    rw [add_mul, mul_assoc, hε'.mul_one_sub, mul_zero, zero_add, hε'.one_sub.mul_self]
  obtain ⟨r₀, rfl⟩ := π_surj hε q
  have hk : sε h ε β (m - z * r₀) = 0 := by rw [← map_mul, π_eq_iff] at hm; exact hm
  obtain ⟨f, hf, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := compare h z (m - z * r₀)
  have hf' : (1 - f) * ε = 0 := by
    have : sε h ε β (z * (1 - f)) = 0 := by
      rw [hr₂]
      have := sε_le_of (h := h) hε (x := m - z * r₀) (y := (m - z * r₀) * r₂)
        ⟨1, r₂, by rw [one_mul]⟩
      rw [hk, mul_zero] at this; exact this.symm
    rw [sε_mul_ci hε hf.one_sub, hz, hε'.2] at this
    exact this
  have h1 : m * ε = (z * ε + (1 - ε)) * (ε * (r₀ + r₁)) := by
    have hsplit : m = z * r₀ + (m - z * r₀) * f + (m - z * r₀) * (1 - f) := by noncomm_ring
    calc m * ε = (z * r₀ + (m - z * r₀) * f + (m - z * r₀) * (1 - f)) * ε := by rw [← hsplit]
      _ = z * r₀ * ε + z * r₁ * ε + (m - z * r₀) * ((1 - f) * ε) := by rw [hr₁]; noncomm_ring
      _ = z * ε * (r₀ + r₁) := by
        rw [hf', mul_zero, add_zero, mul_assoc z r₀, ← hε'.2 r₀, mul_assoc z r₁, ← hε'.2 r₁]
        noncomm_ring
      _ = (z * ε + (1 - ε)) * (ε * (r₀ + r₁)) := by rw [← mul_assoc, hZε]
  have h2 : m * (1 - ε) = (z * ε + (1 - ε)) * ((1 - ε) * m) := by
    rw [← mul_assoc, hZ1, hε'.one_sub.2 m]
  refine ⟨ε * (r₀ + r₁) + (1 - ε) * m, ?_⟩
  rw [mul_add, ← h1, ← h2]
  noncomm_ring

omit hβ in
/-- A full `q` has `sε (lift q) = ε`. -/
theorem sε_lift_of_full {q : Q h hε} (hq : π h hε (sε h ε β (lift h hε q)) = 1) :
    sε h ε β (lift h hε q) = ε := by
  rw [← map_one (π h hε), π_eq_iff, ← neg_sub, sε_neg] at hq
  have := sε_mul_ci (h := h) hε (x := 1) (sε_ci (h := h) hε (lift h hε q)).one_sub
  rw [one_mul, hq, sε_one, mul_sub, mul_one, eq_comm, sub_eq_zero, ← (sε_ci hε _).2,
    sε_le_ε hε] at this
  exact this.symm

omit hβ in
theorem cosets' {ι : Type u} (w z : ι → Q h hε)
    (hz : ∀ i, π h hε (sε h ε β (lift h hε (z i))) = 1)
    (hch : ∀ i j, CosetLE (w i) (z i) (w j) (z j) ∨ CosetLE (w j) (z j) (w i) (z i)) :
    ∃ y, ∀ i, ∃ r, y - w i = z i * r := by
  let W : ι → R := fun i => lift h hε (w i)
  let Z : ι → R := fun i => lift h hε (z i) * ε + (1 - ε)
  have hfull : ∀ i, sε h ε β (lift h hε (z i)) = ε := fun i => sε_lift_of_full hε (hz i)
  have hπZ : ∀ i, π h hε (Z i) = z i := fun i => by
    simp only [Z, map_add, map_mul, map_sub, map_one, π_ε, π_lift, mul_one, sub_self, add_zero]
  have hmem : ∀ i (m : R) (q : Q h hε), π h hε m = z i * q → ∃ r, m = Z i * r := fun i m q hm =>
    exists_eq_mul_of_full hε (hfull i) (by rw [π_lift]; exact hm)
  have hle : ∀ i j, CosetLE (w i) (z i) (w j) (z j) → CosetLE (W i) (Z i) (W j) (Z j) := by
    rintro i j ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
    refine ⟨hmem j _ q₁ ?_, hmem j _ q₂ ?_⟩
    · rw [map_sub, π_lift, π_lift, hq₁]
    · rw [hπZ, hq₂]
  obtain ⟨y, hy⟩ := cosets h W Z fun i j => (hch i j).imp (hle i j) (hle j i)
  refine ⟨π h hε y, fun i => ?_⟩
  obtain ⟨r, hr⟩ := hy i
  refine ⟨π h hε r, ?_⟩
  rw [← hπZ, ← map_mul, ← hr, map_sub, π_lift]

variable (h) in
/-- **The fibred chain data on `R ⧸ K`.** -/
noncomputable def data : FibredChainData (Q h hε) where
  supp q := π h hε (sε h ε β (lift h hε q))
  supp_ci q := isCI_map (π_surj hε) (sε_ci hε _)
  mul_supp q := by
    have := π_mul_sε (h := h) hε (lift h hε q)
    rwa [map_mul, π_lift] at this
  supp_le q e he hqe := supp_le' hε hβ he hqe
  glue := glue' hε hβ
  compare := compare' hε
  prime := prime' hε hβ
  cosets w z hz hch := cosets' hε w z hz hch

end Quot

/-! ### The main lemma and its consequences -/

section Main

variable (h : Hyp0 R)
include h

/-- Nilpotent elements lie in `J(R)`: Nicholson's criterion gives `e = s x` idempotent with
`x (1 - e) ∈ J`, and `e = s^n x^n` since `e` is central. -/
theorem mem_jacobson_of_isNilpotent {x : R} (hx : IsNilpotent x) : x ∈ Ring.jacobson R := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨e, he, hemem, hJ⟩ := isSemiregularRing_of_injective h.inj x
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hemem
  have hci := isCI_of_idem h he
  have key : ∀ j : ℕ, e = s ^ (j + 1) * x ^ (j + 1) := by
    intro j
    induction j with
    | zero => simp [hs]
    | succ j ih =>
      calc e = e * e := he.eq.symm
        _ = e * (s * x) := by rw [hs]
        _ = s * e * x := by rw [← mul_assoc, hci.2 s]
        _ = s * (s ^ (j + 1) * x ^ (j + 1)) * x := by rw [← ih]
        _ = s ^ (j + 1 + 1) * x ^ (j + 1 + 1) := by
          rw [pow_succ' s (j + 1), pow_succ x (j + 1)]; simp only [mul_assoc]
  cases n with
  | zero =>
    have : (1 : R) = 0 := by simpa using hn
    rw [show x = 0 by rw [← mul_one x, this, mul_zero]]
    exact Ideal.zero_mem _
  | succ n =>
    have he0 : e = 0 := by rw [key n, hn, mul_zero]
    simpa [he0] using hJ

/-- **Main lemma.**  A nilpotent `β` with `β ∈ R β R β R` (single-term form) is zero. -/
theorem eq_zero_of_eq_mul_mul {β : R} (hn : IsNilpotent β)
    (hβ : ∃ c r d, β = c * β * r * β * d) : β = 0 := by
  by_contra hne
  obtain ⟨n, hn⟩ := hn
  obtain ⟨k, hk⟩ : ∃ k, E β h (β ^ (k + 1)) * (1 - E β h (β ^ (k + 2))) ≠ 0 := by
    by_contra H
    push Not at H
    have hle : ∀ k, E β h β * E β h (β ^ (k + 1)) = E β h β := by
      intro k
      induction k with
      | zero => rw [zero_add, pow_one, (E_ci β).mul_self]
      | succ k ih =>
        have := H k
        rw [mul_sub, mul_one, sub_eq_zero] at this
        exact IsCI.le_trans' ih this.symm
    have h0 := hle n
    rw [pow_succ, hn, zero_mul, E_self, one_mul] at h0
    obtain ⟨c, d, hcd⟩ := E_spec (β := β) (h := h) (0 : R)
    rw [h0, mul_one, mul_zero, zero_mul] at hcd
    exact hne hcd
  set E₁ := E β h (β ^ (k + 1))
  set E₂ := E β h (β ^ (k + 2))
  have h₁ : IsCI E₁ := E_ci _
  have h₂ : IsCI E₂ := E_ci _
  set ε := E₁ * (1 - E₂) with hεdef
  have hε : EpsHyp β ε := ⟨h₁.mul h₂.one_sub, fun e he heε hβe => by
    have hle : e * E₂ = e := E_max he ⟨0, 0, by rw [hβe]; simp⟩
    calc e = e * ε := heε.symm
      _ = e * (1 - E₂) * E₁ := by rw [hεdef, ← mul_assoc, h₂.one_sub.mid]
      _ = 0 := by rw [mul_sub, mul_one, hle, sub_self, zero_mul]⟩
  have hsε₂ : sε h ε β (β ^ (k + 2)) = 0 := by
    change E₂ * (E₁ * (1 - E₂)) = 0
    rw [← mul_assoc, ← h₁.2 E₂, mul_assoc, h₂.mul_one_sub, mul_zero]
  have hsε₁ : sε h ε β (β ^ (k + 1)) = ε := by
    change E₁ * (E₁ * (1 - E₂)) = E₁ * (1 - E₂)
    rw [← mul_assoc, h₁.mul_self]
  have : Nontrivial (Q h hε) := ⟨⟨0, 1, fun h01 => hk (by
    rw [← map_zero (π h hε), ← map_one (π h hε), π_eq_iff, zero_sub, sε_neg, sε_one] at h01
    exact h01)⟩⟩
  have hnil : IsNilpotent (β ^ (k + 1)) :=
    ⟨n, by rw [← pow_mul, mul_comm, pow_mul, hn, zero_pow (Nat.succ_ne_zero k)]⟩
  have hJ : IsJ (π h hε (β ^ (k + 1))) :=
    isJ_map (π_surj hε) (isJ_of_mem_jacobson (mem_jacobson_of_isNilpotent h hnil))
  have ht2 : π h hε (β ^ (k + 1)) * π h hε (β ^ (k + 1)) = 0 := by
    rw [← map_mul, π_eq_zero_iff]
    have := sε_le_of (h := h) hε (x := β ^ (k + 2)) (y := β ^ (k + 1) * β ^ (k + 1))
      ⟨1, β ^ k, by rw [one_mul, ← pow_add, ← pow_add]; congr 1; omega⟩
    rw [hsε₂, mul_zero] at this
    exact this.symm
  have hts : (data h hε hβ).supp (π h hε (β ^ (k + 1))) = 1 := by
    change π h hε (sε h ε β (lift h hε (π h hε (β ^ (k + 1))))) = 1
    have hc : sε h ε β (lift h hε (π h hε (β ^ (k + 1)))) = sε h ε β (β ^ (k + 1)) :=
      sε_congr hε ((π_eq_iff hε).mp (π_lift hε _))
    rw [hc, hsε₁, π_ε]
  exact false_of_full (data h hε hβ) hJ ht2 hts

/-- **`J(β)² ⊆ βR`** for nilpotent `β`, elementwise. -/
theorem exists_eq_mul_of_isNilpotent {β : R} (hn : IsNilpotent β) (c r d : R) :
    ∃ u, c * β * r * β * d = β * u := by
  obtain ⟨e, he, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := compare h β (c * β * r * β * d)
  have hβ' : β * (1 - e) = 0 := by
    refine eq_zero_of_eq_mul_mul h ?_ ⟨c, r, d * r₂, ?_⟩
    · obtain ⟨n, hn⟩ := hn
      exact ⟨n, by rw [(show Commute β (1 - e) from (he.one_sub.2 β).symm).mul_pow, hn, zero_mul]⟩
    · calc β * (1 - e) = β * (1 - e) * (1 - e) := by rw [mul_assoc, he.one_sub.mul_self]
        _ = c * β * r * β * (d * r₂) * (1 - e) := by rw [hr₂]; simp only [mul_assoc]
        _ = _ := he.one_sub.sandwich c r (d * r₂)
  refine ⟨r₁, ?_⟩
  have h0 : c * β * r * β * d * (1 - e) = 0 := by
    rw [he.one_sub.sandwich, hβ']; simp
  rw [he.split (c * β * r * β * d), h0, add_zero, hr₁]

/-- A prime containing `β²` contains the nilpotent `β`. -/
theorem mem_of_mul_self_mem {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) {β : R}
    (hn : IsNilpotent β) (h2 : β * β ∈ P) : β ∈ P := by
  have key : ∀ r s, β * r * β * s * β ∈ P := fun r s => by
    obtain ⟨u, hu⟩ := exists_eq_mul_of_isNilpotent h hn r s 1
    have : β * r * β * s * β = β * β * u := by
      rw [mul_assoc β β u, ← hu]; simp only [mul_assoc, mul_one]
    rw [this]; exact P.mul_mem_right _ _ h2
  by_contra hβ
  have h1 : ∀ r, β * r * β ∈ P := fun r =>
    (hP.2 (β * r * β) β fun s => key r s).resolve_right hβ
  exact hβ ((hP.2 β β h1).elim id id)

/-- **Every nilpotent lies in every prime.** -/
theorem mem_of_isNilpotent {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) {x : R}
    (hx : IsNilpotent x) : x ∈ P := by
  have key : ∀ m : ℕ, ∀ y : R, IsNilpotent y → y ^ (2 ^ m) ∈ P → y ∈ P := by
    intro m
    induction m with
    | zero => intro y _ hy; simpa using hy
    | succ m ih =>
      intro y hy hm
      refine mem_of_mul_self_mem h hP hy (ih (y * y) ?_ ?_)
      · obtain ⟨n, hn⟩ := hy
        exact ⟨n, by rw [(Commute.refl y).mul_pow, hn, zero_mul]⟩
      · rwa [← sq, ← pow_mul, ← pow_succ']
  obtain ⟨n, hn⟩ := hx
  refine key n x ⟨n, hn⟩ ?_
  rw [pow_eq_zero_of_le (Nat.lt_two_pow_self).le hn]
  exact P.zero_mem

end Main

end DistribSITwoPrimal

end DartLean
