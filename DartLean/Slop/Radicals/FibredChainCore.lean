module

public import Mathlib.Order.Zorn
public import Mathlib.Data.Finset.Insert
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Tactic.NoncommRing

@[expose] public section

universe u

namespace DartLean

/-! # Fibred chain data for domain and 2-primality proofs

An abstract, elementwise setting in which a ring cannot carry a "full" square-zero element of
the Jacobson radical.  The data `FibredChainData R` consist of

* (F1) a *support* map `supp : R → R` into the central idempotents with `a * supp a = a` and
  `supp a ≤ e` whenever `e` is a central idempotent with `a * e = a`;
* (F2) *gluing*: for a pairwise orthogonal set `D` of central idempotents and any `f : R → R`
  there is `r` with `r * d = f d * d` for all `d ∈ D`;
* (F3) *comparability*: for all `a, b` some central idempotent `e` has `b e ∈ aR` and
  `a (1 - e) ∈ bR`;
* (F4) *fibrewise primeness*: `a R b = 0 ⟹ supp a * supp b = 0`;
* (F6) *coset compactness*: a totally ordered family of cosets `w i + z i R` with every `z i`
  full (`supp (z i) = 1`) has a common point.  (Only full directions occur in the proof; the
  weaker axiom is what a quotient by a "fibrewise" ideal can supply, see T_101316.)

`FibredChain.false_of_full` (the core theorem): with `Nontrivial R`, no `t` with
`1 + a t b` a unit for all `a, b` (i.e. `t ∈ J(R)`), `t * t = 0` and `supp t = 1` exists.

Everything is elementwise ("`m ∈ zR`" is `∃ r, m = z * r`), so no one-sided ideal convention
enters the core.  The proof (two Zorn arguments, no ordinal recursion):

* (D1)–(D2) support calculus and density lemmas; (D3) `exhaust`: a local, glueable and locally
  solvable condition has a global solution (Zorn on orthogonal families of central idempotents,
  then (F2));
* (D5) `exists_eq_mul_mul`: `t ∈ R y R` for full `y`; (D6) `exists_supp_mul_eq`: for every `a` some
  `h = γ t` has `supp (a h) = supp a`; (D7) `exists_eq_mul_of_mul_eq_zero`: if `t a` is full then
  `r(t) ⊆ aR`; (D9) `step4`: the identity `s = p X + s b k`;
* pre-states `(w, z, a, s)` (`w` a unit, `z ∈ J`, `s ∈ RtR`, `t a` full, `w x a = z s`), states
  (additionally `z ∈ t a R`), `lemmaS` (successor), `lemmaL` (lower bounds for
  chains, via (F6)), and Zorn on states: a minimal state contradicts `lemmaS` plus Nakayama.

Instances include `SerialSemiprimeSI.isDomain_of_chain_semiprime_LC` with `B = {0,1}`
and `DistribSITwoPrimal` for `T_101316`.
-/

namespace FibredChain

variable {R : Type u} [Ring R]

/-- A central idempotent. -/
def IsCI (e : R) : Prop := IsIdempotentElem e ∧ ∀ r : R, e * r = r * e

/-- Coset inclusion `w + zR ⊆ w' + z'R`, elementwise. -/
def CosetLE (w z w' z' : R) : Prop := (∃ r, w - w' = z' * r) ∧ ∃ r, z = z' * r

/-- Elementwise Jacobson radical membership: `1 + a x b` is a unit for all `a, b`. -/
def IsJ (x : R) : Prop := ∀ a b : R, IsUnit (1 + a * x * b)

end FibredChain

open FibredChain

/-- Fibred chain data on a ring (axioms (F1)–(F4), (F6) of the fibred chain argument). -/
structure FibredChainData (R : Type u) [Ring R] where
  /-- the support map (F1) -/
  supp : R → R
  supp_ci : ∀ a, IsCI (supp a)
  mul_supp : ∀ a, a * supp a = a
  supp_le : ∀ a e, IsCI e → a * e = a → supp a * e = supp a
  /-- gluing over orthogonal central idempotents (F2) -/
  glue : ∀ D : Set R, (∀ d ∈ D, IsCI d) → D.Pairwise (fun d d' => d * d' = 0) →
    ∀ f : R → R, ∃ r, ∀ d ∈ D, r * d = f d * d
  /-- comparability (F3) -/
  compare : ∀ a b : R, ∃ e, IsCI e ∧ (∃ r, b * e = a * r) ∧ ∃ r, a * (1 - e) = b * r
  /-- fibrewise primeness (F4) -/
  prime : ∀ a b : R, (∀ r, a * r * b = 0) → supp a * supp b = 0
  /-- coset compactness for totally ordered families with full directions (F6) -/
  cosets : ∀ {ι : Type u} (w z : ι → R), (∀ i, supp (z i) = 1) →
    (∀ i j, CosetLE (w i) (z i) (w j) (z j) ∨ CosetLE (w j) (z j) (w i) (z i)) →
    ∃ y, ∀ i, ∃ r, y - w i = z i * r

namespace FibredChain

variable {R : Type u} [Ring R]

/-! ### Central idempotents and `IsJ` -/

section CI

variable {e f : R}

theorem IsCI.mul_self (h : IsCI e) : e * e = e := h.1.eq

theorem IsCI.comm (h : IsCI e) (r : R) : e * r = r * e := h.2 r

theorem isCI_zero : IsCI (0 : R) := ⟨IsIdempotentElem.zero, fun r => by simp⟩

theorem isCI_one : IsCI (1 : R) := ⟨IsIdempotentElem.one, fun r => by simp⟩

theorem IsCI.one_sub (h : IsCI e) : IsCI (1 - e) :=
  ⟨h.1.one_sub, fun r => by rw [sub_mul, mul_sub, h.2 r, one_mul, mul_one]⟩

theorem IsCI.mul (he : IsCI e) (hf : IsCI f) : IsCI (e * f) := by
  refine ⟨?_, fun r => ?_⟩
  · change e * f * (e * f) = e * f
    calc e * f * (e * f) = e * (f * e) * f := by simp only [mul_assoc]
      _ = e * (e * f) * f := by rw [hf.2 e]
      _ = (e * e) * (f * f) := by simp only [mul_assoc]
      _ = e * f := by rw [he.mul_self, hf.mul_self]
  · rw [mul_assoc, hf.2 r, ← mul_assoc, he.2 r, mul_assoc]

theorem IsCI.add (he : IsCI e) (hf : IsCI f) (h : e * f = 0) : IsCI (e + f) := by
  refine ⟨?_, fun r => ?_⟩
  · change (e + f) * (e + f) = e + f
    have h' : f * e = 0 := by rw [hf.2 e]; exact h
    rw [add_mul, mul_add, mul_add, he.mul_self, hf.mul_self, h, h']; abel
  · rw [add_mul, mul_add, he.2 r, hf.2 r]

/-- Two central idempotents below each other are equal. -/
theorem IsCI.eq_of_le (he : IsCI e) (_hf : IsCI f) (h1 : e * f = e) (h2 : f * e = f) : e = f := by
  rw [← h1, he.2 f, h2]

/-- `e (1 - e) = 0`. -/
theorem IsCI.mul_one_sub (he : IsCI e) : e * (1 - e) = 0 := by
  rw [mul_sub, mul_one, he.mul_self, sub_self]

/-- Moving a central idempotent through a triple product. -/
theorem IsCI.mul3 (he : IsCI e) (a b c : R) : a * b * c * e = (a * e) * b * (c * e) := by
  symm
  calc (a * e) * b * (c * e) = a * (e * b) * (c * e) := by simp only [mul_assoc]
    _ = a * (b * e) * (c * e) := by rw [he.2 b]
    _ = a * b * (e * c) * e := by simp only [mul_assoc]
    _ = a * b * (c * e) * e := by rw [he.2 c]
    _ = a * b * c * (e * e) := by simp only [mul_assoc]
    _ = a * b * c * e := by rw [he.mul_self]

end CI

section J

theorem IsJ.mul_left {x : R} (hx : IsJ x) (r : R) : IsJ (r * x) := fun a b => by
  simpa [mul_assoc] using hx (a * r) b

theorem IsJ.mul_right {x : R} (hx : IsJ x) (r : R) : IsJ (x * r) := fun a b => by
  simpa [mul_assoc] using hx a (r * b)

theorem IsJ.isUnit_add {w z : R} (hw : IsUnit w) (hz : IsJ z) (r : R) : IsUnit (w + z * r) := by
  obtain ⟨U, rfl⟩ := hw
  have : (U : R) + z * r = U * (1 + (↑U⁻¹ : R) * z * r) := by
    rw [mul_add, mul_one, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  rw [this]
  exact U.isUnit.mul (hz _ _)

theorem IsJ.isUnit_one_sub {j : R} (hj : IsJ j) (r : R) : IsUnit (1 - j * r) := by
  simpa [sub_eq_add_neg, mul_assoc] using hj (-1) r

theorem IsJ.eq_zero {z j : R} (hj : IsJ j) (h : z = z * j) : z = 0 := by
  have h0 : z * (1 - j * 1) = 0 := by rw [mul_one, mul_sub, mul_one, ← h, sub_self]
  exact (hj.isUnit_one_sub 1).mul_left_eq_zero.mp h0

end J

theorem CosetLE.refl (w z : R) : CosetLE w z w z := ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

theorem CosetLE.trans {w₁ z₁ w₂ z₂ w₃ z₃ : R} (h₁ : CosetLE w₁ z₁ w₂ z₂)
    (h₂ : CosetLE w₂ z₂ w₃ z₃) : CosetLE w₁ z₁ w₃ z₃ := by
  obtain ⟨⟨r₁, hr₁⟩, ⟨s₁, hs₁⟩⟩ := h₁
  obtain ⟨⟨r₂, hr₂⟩, ⟨s₂, hs₂⟩⟩ := h₂
  refine ⟨⟨s₂ * r₁ + r₂, ?_⟩, ⟨s₂ * s₁, by rw [hs₁, hs₂, mul_assoc]⟩⟩
  rw [mul_add, ← mul_assoc, ← hs₂, ← hr₁, ← hr₂]; abel

/-- A totally ordered family of cosets has a common point on every finite subfamily. -/
theorem exists_common_of_total {ι : Type*} (w z : ι → R)
    (hch : ∀ i j, CosetLE (w i) (z i) (w j) (z j) ∨ CosetLE (w j) (z j) (w i) (z i))
    (s : Finset ι) : ∃ y, ∀ i ∈ s, ∃ r, y - w i = z i * r := by
  classical
  have key : ∀ s : Finset ι, s.Nonempty →
      ∃ i₀ ∈ s, ∀ i ∈ s, CosetLE (w i₀) (z i₀) (w i) (z i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | insert j s _ ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hne
      · refine ⟨j, Finset.mem_insert_self _ _, fun i hi => ?_⟩
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hi
        subst hi; exact CosetLE.refl _ _
      obtain ⟨i₀, hi₀, hmin⟩ := ih hne
      rcases hch i₀ j with h | h
      · refine ⟨i₀, Finset.mem_insert_of_mem hi₀, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact h
        · exact hmin i hi
      · refine ⟨j, Finset.mem_insert_self _ _, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact CosetLE.refl _ _
        · exact h.trans (hmin i hi)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨i₀, -, hmin⟩ := key s hne
  exact ⟨w i₀, fun i hi => (hmin i hi).1⟩

/-- A *dense* family of central idempotents: pairwise orthogonal, nothing nonzero orthogonal to
all of it. -/
def IsDenseCI (S : Set R) : Prop :=
  (∀ d ∈ S, IsCI d) ∧ S.Pairwise (fun d d' => d * d' = 0) ∧
    ∀ e, IsCI e → (∀ d ∈ S, e * d = 0) → e = 0

end FibredChain

/-! ### Support calculus (D1) and density (D2) -/

namespace FibredChainData

variable {R : Type u} [Ring R]

variable (D : FibredChainData R)
include D

theorem supp_zero : D.supp (0 : R) = 0 := by
  have := D.supp_le 0 0 isCI_zero (mul_zero 0)
  rwa [mul_zero, eq_comm] at this

theorem eq_zero_of_supp_eq_zero {a : R} (h : D.supp a = 0) : a = 0 := by
  rw [← D.mul_supp a, h, mul_zero]

theorem supp_eq_zero_iff {a : R} : D.supp a = 0 ↔ a = 0 :=
  ⟨D.eq_zero_of_supp_eq_zero, fun h => h ▸ D.supp_zero⟩

/-- `supp (a e) = supp a * e` for a central idempotent `e`. -/
theorem supp_mul_ci {a e : R} (he : IsCI e) : D.supp (a * e) = D.supp a * e := by
  set s := D.supp a
  set g := D.supp (a * e)
  have hs := D.supp_ci a
  have hg := D.supp_ci (a * e)
  have hse : IsCI (s * e) := hs.mul he
  have h1 : g * (s * e) = g := by
    refine D.supp_le _ _ hse ?_
    calc a * e * (s * e) = a * (e * s) * e := by simp only [mul_assoc]
      _ = (a * s) * (e * e) := by rw [he.2 s]; simp only [mul_assoc]
      _ = a * e := by rw [D.mul_supp, he.mul_self]
  have hag : a * e * g = a * e := D.mul_supp _
  have hk : IsCI (e * g + (1 - e)) := (he.mul hg).add he.one_sub (by
    rw [mul_assoc, hg.2, ← mul_assoc, he.mul_one_sub, zero_mul])
  have h2 : s * (e * g + (1 - e)) = s := by
    refine D.supp_le _ _ hk ?_
    rw [mul_add, ← mul_assoc, hag, mul_sub, mul_one]; abel
  have h3 : s * e * g = s * e := by
    calc s * e * g = s * (e * g) := mul_assoc _ _ _
      _ = s * ((e * g + (1 - e)) * e) := by
        congr 1
        rw [add_mul, sub_mul, one_mul, he.mul_self, sub_self, add_zero, mul_assoc, hg.2 e,
          ← mul_assoc, he.mul_self]
      _ = s * (e * g + (1 - e)) * e := by rw [mul_assoc]
      _ = s * e := by rw [h2]
  exact hg.eq_of_le hse h1 h3

theorem supp_mul_le_left (a b : R) : D.supp (a * b) * D.supp a = D.supp (a * b) :=
  D.supp_le _ _ (D.supp_ci a) (by rw [mul_assoc, ← (D.supp_ci a).2 b, ← mul_assoc, D.mul_supp])

theorem supp_mul_le_right (a b : R) : D.supp (a * b) * D.supp b = D.supp (a * b) :=
  D.supp_le _ _ (D.supp_ci b) (by rw [mul_assoc, D.mul_supp])

theorem full_of_mul_left {a b : R} (h : D.supp (a * b) = 1) : D.supp a = 1 := by
  have := D.supp_mul_le_left a b; rwa [h, one_mul] at this

theorem full_of_mul_right {a b : R} (h : D.supp (a * b) = 1) : D.supp b = 1 := by
  have := D.supp_mul_le_right a b; rwa [h, one_mul] at this

theorem supp_unit_mul {u : R} (hu : IsUnit u) (a : R) : D.supp (u * a) = D.supp a := by
  obtain ⟨U, rfl⟩ := hu
  have h1 := D.supp_mul_le_right (U : R) a
  have h2 := D.supp_mul_le_right (↑U⁻¹ : R) (U * a)
  rw [← mul_assoc, Units.inv_mul, one_mul] at h2
  exact (D.supp_ci _).eq_of_le (D.supp_ci _) h1 h2

theorem supp_ne_one_zero [Nontrivial R] : D.supp (0 : R) ≠ 1 := by
  rw [D.supp_zero]; exact zero_ne_one

theorem ne_zero_of_full [Nontrivial R] {a : R} (h : D.supp a = 1) : a ≠ 0 := by
  rintro rfl; exact D.supp_ne_one_zero h

/-- `a + (1 - supp a)` is full. -/
theorem supp_add_one_sub (a : R) : D.supp (a + (1 - D.supp a)) = 1 := by
  set s := D.supp a
  have hs := D.supp_ci a
  set b := a + (1 - s)
  set g := D.supp b
  have hg := D.supp_ci b
  have hbg : b * g = b := D.mul_supp b
  have hbs : b * s = a := by
    rw [add_mul, D.mul_supp, sub_mul, one_mul, hs.mul_self, sub_self, add_zero]
  have hms : a * s = a := D.mul_supp a
  have hb1s : b * (1 - s) = 1 - s := by
    rw [add_mul, mul_sub, mul_one, hms, sub_self, zero_add, hs.one_sub.mul_self]
  have h1 : s * g = s := by
    refine D.supp_le _ _ hg ?_
    rw [← hbs, mul_assoc, hs.2 g, ← mul_assoc, hbg]
  have h2 : (1 - s) * g = 1 - s := by
    rw [← hb1s, mul_assoc, hs.one_sub.2 g, ← mul_assoc, hbg]
  have : g = s * g + (1 - s) * g := by rw [sub_mul, one_mul]; abel
  rw [this, h1, h2]; abel

theorem dense_eq_zero {S : Set R} (hS : IsDenseCI S) {a : R} (h : ∀ d ∈ S, a * d = 0) : a = 0 := by
  refine D.eq_zero_of_supp_eq_zero (hS.2.2 _ (D.supp_ci a) fun d hd => ?_)
  rw [← D.supp_mul_ci (hS.1 d hd), h d hd, D.supp_zero]

theorem dense_full {S : Set R} (hS : IsDenseCI S) {a : R} (h : ∀ d ∈ S, D.supp a * d = d) :
    D.supp a = 1 := by
  have := hS.2.2 _ (D.supp_ci a).one_sub fun d hd => by rw [sub_mul, one_mul, h d hd, sub_self]
  exact (sub_eq_zero.mp this).symm

theorem dense_mem {S : Set R} (hS : IsDenseCI S) {m c : R} (h : ∀ d ∈ S, ∃ r, m * d = c * r) :
    ∃ r, m = c * r := by
  classical
  let f : R → R := fun d => if hd : ∃ r, m * d = c * r then hd.choose else 0
  obtain ⟨m', hm'⟩ := D.glue S hS.1 hS.2.1 f
  refine ⟨m', sub_eq_zero.mp (D.dense_eq_zero hS fun d hd => ?_)⟩
  have hex := h d hd
  have hf : m * d = c * f d := by simp only [f, dite_eq_left hex]; exact hex.choose_spec
  calc (m - c * m') * d = m * d - c * (m' * d) := by rw [sub_mul, mul_assoc]
    _ = m * d * d - c * f d * d := by
      rw [hm' d hd, mul_assoc m d d, (hS.1 d hd).mul_self, mul_assoc c]
    _ = 0 := by rw [hf, sub_self]

/-! ### Exhaustion (D3) -/

/-- **(D3) Exhaustion.**  A condition `P e r` (`e` a central idempotent, `r ∈ R × R`) that is
local (depends only on `r e`), glueable over dense families and locally solvable has a global
solution `P 1 r`. -/
theorem exhaust (P : R → R × R → Prop)
    (hloc : ∀ e r r', IsCI e → r.1 * e = r'.1 * e → r.2 * e = r'.2 * e → P e r → P e r')
    (hglue : ∀ S r, IsDenseCI S → (∀ d ∈ S, P d r) → P 1 r)
    (hsolv : ∀ e, IsCI e → e ≠ 0 → ∃ e', IsCI e' ∧ e' ≠ 0 ∧ e' * e = e' ∧ ∃ r, P e' r) :
    ∃ r, P 1 r := by
  classical
  let 𝒮 : Set (Set R) := {S | (∀ d ∈ S, IsCI d ∧ d ≠ 0 ∧ ∃ r, P d r) ∧
    S.Pairwise (fun d d' => d * d' = 0)}
  obtain ⟨M, hM⟩ := zorn_subset 𝒮 fun c hc hch => by
    refine ⟨⋃₀ c, ⟨fun d hd => ?_, fun x hx y hy hxy => ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs, hds⟩ := hd
      exact (hc hs).1 d hds
    · obtain ⟨s₁, hs₁, hx₁⟩ := hx
      obtain ⟨s₂, hs₂, hy₂⟩ := hy
      rcases hch.total hs₁ hs₂ with h | h
      · exact (hc hs₂).2 (h hx₁) hy₂ hxy
      · exact (hc hs₁).2 hx₁ (h hy₂) hxy
  have hMS : M ∈ 𝒮 := hM.prop
  have hdense : IsDenseCI M := by
    refine ⟨fun d hd => (hMS.1 d hd).1, hMS.2, fun e he horth => ?_⟩
    by_contra hne
    obtain ⟨e', he', he'0, he'e, r, hr⟩ := hsolv e he hne
    have horth' : ∀ d ∈ M, e' * d = 0 := fun d hd => by
      rw [← he'e, mul_assoc, horth d hd, mul_zero]
    have hins : insert e' M ∈ 𝒮 := by
      refine ⟨fun d hd => ?_, ?_⟩
      · rcases hd with rfl | hd
        · exact ⟨he', he'0, r, hr⟩
        · exact hMS.1 d hd
      · refine hMS.2.insert fun d hd _ => ⟨horth' d hd, ?_⟩
        rw [← he'.2 d]; exact horth' d hd
    have hmem : e' ∈ M := hM.eq_of_subset hins (Set.subset_insert _ _) ▸ Set.mem_insert _ _
    apply he'0
    rw [← he'e, ← he.2 e', horth e' hmem]
  let f₁ : R → R := fun d => if hd : d ∈ M then (hMS.1 d hd).2.2.choose.1 else 0
  let f₂ : R → R := fun d => if hd : d ∈ M then (hMS.1 d hd).2.2.choose.2 else 0
  obtain ⟨r₁, hr₁⟩ := D.glue M hdense.1 hdense.2.1 f₁
  obtain ⟨r₂, hr₂⟩ := D.glue M hdense.1 hdense.2.1 f₂
  refine ⟨(r₁, r₂), hglue M _ hdense fun d hd => ?_⟩
  refine hloc d _ _ (hdense.1 d hd) ?_ ?_ (hMS.1 d hd).2.2.choose_spec
  · rw [hr₁ d hd]; simp [f₁, dite_eq_left hd]
  · rw [hr₂ d hd]; simp [f₂, dite_eq_left hd]

/-! ### The datum `t` and its consequences (D5)–(D7) -/

variable {t : R}

/-- Membership in `H = R t R`, as a single term. -/
def InH (t s : R) : Prop := ∃ α γ : R, s = α * t * γ

omit D in
theorem InH.isJ {t s : R} (ht : IsJ t) (h : InH t s) : IsJ s := by
  obtain ⟨α, γ, rfl⟩ := h
  exact (ht.mul_left α).mul_right γ

omit D in
theorem InH.mul_right {t s : R} (h : InH t s) (r : R) : InH t (s * r) := by
  obtain ⟨α, γ, rfl⟩ := h; exact ⟨α, γ * r, by simp [mul_assoc]⟩

/-- **(D5)** `t ∈ R y R` for every full `y`. -/
theorem exists_eq_mul_mul (ht2 : t * t = 0) {y : R} (hy : D.supp y = 1) :
    ∃ α γ, t = α * y * γ := by
  obtain ⟨r, hr⟩ := D.exhaust (fun e r => r.1 * y * r.2 * e = t * e)
    (fun e r r' he h1 h2 hP => by
      rw [he.mul3, ← h1, ← h2, ← he.mul3]; exact hP)
    (fun S r hS hP => by
      rw [mul_one, mul_one]
      exact sub_eq_zero.mp (D.dense_eq_zero hS fun d hd => by rw [sub_mul, hP d hd, sub_self]))
    (fun e₀ he₀ hne => by
      by_contra H
      push Not at H
      -- every `α y γ` times `e₀` lies in `tR`
      have claim : ∀ α γ : R, ∃ r, α * y * γ * e₀ = t * r := by
        intro α γ
        obtain ⟨f, hf, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := D.compare (α * y * γ) t
        have hef : e₀ * f = 0 := by
          by_contra hne'
          refine H (e₀ * f) (he₀.mul hf) hne' (by
            rw [mul_assoc, hf.2, ← mul_assoc, he₀.mul_self]) (α, γ * r) ?_
          simp only
          rw [show α * y * (γ * r) = t * f by rw [hr]; simp only [mul_assoc], mul_assoc,
            ← hf.2 e₀, ← mul_assoc f f e₀, hf.mul_self]
        refine ⟨r' * e₀, ?_⟩
        have : α * y * γ * e₀ = α * y * γ * (1 - f) * e₀ := by
          rw [mul_assoc _ (1 - f), sub_mul, one_mul, hf.2 e₀, hef, sub_zero]
        rw [this, hr', mul_assoc]
      apply hne
      have hpr : ∀ r, y * e₀ * r * (y * e₀) = 0 := by
        intro r
        obtain ⟨a, ha⟩ := claim 1 1
        rw [one_mul, mul_one] at ha
        obtain ⟨b, hb⟩ := claim (a * r) 1
        rw [mul_one] at hb
        calc y * e₀ * r * (y * e₀) = t * (a * r * y * e₀) := by
              nth_rewrite 1 [ha]; simp only [mul_assoc]
          _ = t * (t * b) := by rw [hb]
          _ = 0 := by rw [← mul_assoc, ht2, zero_mul]
      have hs := D.prime _ _ hpr
      rw [(D.supp_ci _).mul_self, D.supp_mul_ci he₀, hy, one_mul] at hs
      exact hs)
  exact ⟨r.1, r.2, by simpa using hr.symm⟩

/-- **(D6)(i), full case**: if `a` is full, some `γ` has `a (γ t)` full. -/
theorem exists_full_mul (ht : D.supp t = 1) {a : R} (ha : D.supp a = 1) :
    ∃ γ, D.supp (a * (γ * t)) = 1 := by
  obtain ⟨r, hr⟩ := D.exhaust (fun e r => D.supp (a * r.1 * t) * e = e)
    (fun e r r' he h1 _ hP => by
      have key : ∀ q : R, D.supp (a * q * t) * e = D.supp (a * (q * e) * t) := fun q => by
        rw [← D.supp_mul_ci he]; congr 1
        rw [mul_assoc (a * q) t e, ← he.2 t]; simp only [mul_assoc]
      change D.supp (a * r.1 * t) * e = e at hP
      change D.supp (a * r'.1 * t) * e = e
      rw [key] at hP ⊢; rw [← h1]; exact hP)
    (fun S r hS hP => by rw [mul_one]; exact D.dense_full hS hP)
    (fun e₀ he₀ hne => by
      by_contra H
      push Not at H
      have hz : ∀ γ, a * e₀ * γ * t = 0 := by
        intro γ
        by_contra hne'
        have hcomm : a * e₀ * γ * t = a * γ * t * e₀ := by
          rw [mul_assoc a e₀ γ, he₀.2 γ, mul_assoc, mul_assoc, he₀.2 t]; simp only [mul_assoc]
        have hne'' : a * γ * t * e₀ ≠ 0 := by rwa [hcomm] at hne'
        have hci : IsCI (D.supp (a * γ * t) * e₀) := (D.supp_ci _).mul he₀
        refine H _ hci (by rwa [← D.supp_mul_ci he₀, Ne, D.supp_eq_zero_iff])
          (by rw [mul_assoc, he₀.mul_self]) (γ, 0) ?_
        simp only
        rw [← mul_assoc, (D.supp_ci _).mul_self]
      have hs := D.prime (a * e₀) t fun r => by rw [hz]
      rw [D.supp_mul_ci he₀, ha, one_mul, ht, mul_one] at hs
      exact hne hs)
  exact ⟨r.1, by simpa [mul_assoc] using hr⟩

/-- **(D6)(i)**: for every `a` some `γ` has `supp (a (γ t)) = supp a`. -/
theorem exists_supp_mul_eq (ht : D.supp t = 1) (a : R) :
    ∃ γ, D.supp (a * (γ * t)) = D.supp a := by
  set s := D.supp a
  have hs := D.supp_ci a
  obtain ⟨γ, hγ⟩ := D.exists_full_mul ht (D.supp_add_one_sub a)
  refine ⟨γ, ?_⟩
  have hms : a * s = a := D.mul_supp a
  have : a * (γ * t) = (a + (1 - s)) * (γ * t) * s := by
    calc a * (γ * t) = (a * s + (1 - s) * s) * (γ * t) := by
          rw [hms, sub_mul, one_mul, hs.mul_self, sub_self, add_zero]
      _ = (a + (1 - s)) * (s * (γ * t)) := by rw [← add_mul, mul_assoc]
      _ = (a + (1 - s)) * (γ * t) * s := by rw [mul_assoc (a + (1 - s)) (γ * t) s, hs.2 (γ * t)]
  rw [this, D.supp_mul_ci hs, hγ, one_mul]

/-- **(D7)**: if `t a` is full then `t m = 0 ⟹ m ∈ aR`. -/
theorem exists_eq_mul_of_mul_eq_zero {a : R} (hta : D.supp (t * a) = 1) {m : R}
    (hm : t * m = 0) : ∃ r, m = a * r := by
  obtain ⟨f, hf, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := D.compare m a
  have h0 : t * a * f = 0 := by rw [mul_assoc, hr, ← mul_assoc, hm, zero_mul]
  have hf0 : f = 0 := by
    have := D.supp_mul_ci (a := t * a) hf
    rwa [h0, D.supp_zero, hta, one_mul, eq_comm] at this
  rw [hf0, sub_zero, mul_one] at hr'
  exact ⟨r', hr'⟩

theorem exists_t_eq_mul (ht2 : t * t = 0) {a : R} (hta : D.supp (t * a) = 1) :
    ∃ r, t = a * r := D.exists_eq_mul_of_mul_eq_zero hta ht2

theorem exists_eq_mul_of_t_mul_eq {a : R} (hta : D.supp (t * a) = 1) {m r : R}
    (h : t * m = t * a * r) : ∃ r', m = a * r' := by
  obtain ⟨r'', hr''⟩ := D.exists_eq_mul_of_mul_eq_zero hta (m := m - a * r)
    (by rw [mul_sub, h, mul_assoc, sub_self])
  exact ⟨r + r'', by rw [mul_add, ← hr'', add_sub_cancel]⟩

end FibredChainData

namespace FibredChain

variable {R : Type u} [Ring R]

/-- **(D9) Step 4″** (an identity in any ring): if `q, b ∈ J`, `X = q s` and `s = α (X b) γ`,
then `s = p X + s b k` for some `p, k`. -/
theorem step4 {q b s X α γ : R} (hq : IsJ q) (hb : IsJ b) (hX : X = q * s)
    (hs : s = α * (X * b) * γ) : ∃ p k, s = p * X + s * b * k := by
  obtain ⟨U, hU⟩ := hq α 1
  obtain ⟨V, hV⟩ := hb γ 1
  rw [mul_one] at hU hV
  have h1 : (U : R) * s = s + α * X := by rw [hU, add_mul, one_mul, hX, mul_assoc]
  have h2 : (U : R) * (s * b) = α * X * b * V := by
    rw [← mul_assoc, h1, hV, add_mul, mul_add, mul_one]
    conv_lhs => rw [hs]
    noncomm_ring
  have h3 : s * b * ((↑V⁻¹ : R) * γ) = ↑U⁻¹ * s := by
    have : s * b = ↑U⁻¹ * (α * X * b * V) := by
      rw [← h2, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]
    conv_rhs => rw [hs]
    simp only [mul_assoc, Units.mul_inv_cancel_left]
  refine ⟨↑U⁻¹ * α, (↑V⁻¹ : R) * γ, ?_⟩
  rw [h3]
  have : s = ↑U⁻¹ * (U * s) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  conv_lhs => rw [this, h1]
  rw [mul_add, mul_assoc, add_comm]

/-! ### States and the two lemmas -/

section States

variable (D : FibredChainData R) (t x : R)

/-- A pre-state `(w, z, a, s)`: `w` a unit, `z ∈ J`, `s ∈ RtR`, `t a` full, `w x a = z s`. -/
structure PreState where
  w : R
  z : R
  a : R
  s : R
  hw : IsUnit w
  hz : IsJ z
  hs : FibredChainData.InH t s
  ha : D.supp (t * a) = 1
  heq : w * x * a = z * s

variable {D t x}

/-- A state: a pre-state with `z ∈ t a R`. -/
def PreState.IsState (σ : PreState D t x) : Prop := ∃ r, σ.z = t * σ.a * r

/-- `σ' ⪯ σ`: `w' - w ∈ zR`, `z' ∈ zR`, `a' ∈ aR`. -/
def PreState.Le (σ' σ : PreState D t x) : Prop :=
  (∃ r, σ'.w - σ.w = σ.z * r) ∧ (∃ r, σ'.z = σ.z * r) ∧ ∃ r, σ'.a = σ.a * r

theorem PreState.Le.trans {σ₁ σ₂ σ₃ : PreState D t x} (h₁ : σ₁.Le σ₂) (h₂ : σ₂.Le σ₃) :
    σ₁.Le σ₃ := by
  obtain ⟨⟨r₁, hr₁⟩, ⟨z₁, hz₁⟩, ⟨a₁, ha₁⟩⟩ := h₁
  obtain ⟨⟨r₂, hr₂⟩, ⟨z₂, hz₂⟩, ⟨a₂, ha₂⟩⟩ := h₂
  refine ⟨⟨z₂ * r₁ + r₂, ?_⟩, ⟨z₂ * z₁, ?_⟩, ⟨a₂ * a₁, ?_⟩⟩
  · rw [mul_add, ← mul_assoc, ← hz₂, ← hr₁, ← hr₂]; abel
  · rw [hz₁, hz₂, mul_assoc]
  · rw [ha₁, ha₂, mul_assoc]

theorem PreState.Le.refl (σ : PreState D t x) : σ.Le σ :=
  ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨1, by simp⟩⟩

variable (hJt : IsJ t) (ht2 : t * t = 0) (ht : D.supp t = 1) (hJx : IsJ x)
  (hxt : D.supp (x * t) = 1)

include ht2 hxt in
/-- In a pre-state, `x a` is full. -/
theorem PreState.full_xa (σ : PreState D t x) : D.supp (x * σ.a) = 1 := by
  obtain ⟨r, hr⟩ := D.exists_t_eq_mul ht2 σ.ha
  rw [hr, ← mul_assoc] at hxt
  exact D.full_of_mul_left hxt

include ht2 hxt in
/-- In a pre-state, `z` is full. -/
theorem PreState.full_z (σ : PreState D t x) : D.supp σ.z = 1 := by
  have := σ.heq
  rw [mul_assoc] at this
  have h := σ.full_xa ht2 hxt
  rw [← D.supp_unit_mul σ.hw, this] at h
  exact D.full_of_mul_left h

include hJt ht2 ht hxt in
/-- Successor step: every pre-state has a successor state with the same `a`, `w` changed by a
multiple of `z`, and `z` multiplied by an element of `J`. -/
theorem lemmaS (σ : PreState D t x) :
    ∃ σ' : PreState D t x, σ'.IsState ∧ σ'.a = σ.a ∧ (∃ r, σ'.w - σ.w = σ.z * r) ∧
      ∃ j, IsJ j ∧ σ'.z = σ.z * j := by
  obtain ⟨w, z, a, s, hw, hz, hs, ha, heq⟩ := σ
  simp only
  set X := x * a with hXdef
  set c := t * a with hcdef
  have hX : D.supp X = 1 := PreState.full_xa ht2 hxt ⟨w, z, a, s, hw, hz, hs, ha, heq⟩
  -- (a)
  obtain ⟨⟨h₁, _⟩, hP₁, m₁, hm₁⟩ := D.exhaust
    (fun e r => D.supp (X * r.1) * e = e ∧ ∃ m, w * X * r.1 * e = c * m)
    (fun e r r' he h1 _ hP => by
      obtain ⟨hP1, m, hm⟩ := hP
      refine ⟨?_, m, ?_⟩
      · rw [← D.supp_mul_ci he, mul_assoc, ← h1, ← mul_assoc, D.supp_mul_ci he]; exact hP1
      · rw [mul_assoc, ← h1, ← mul_assoc]; exact hm)
    (fun S r hS hP => by
      refine ⟨by rw [mul_one]; exact D.dense_full hS fun d hd => (hP d hd).1, ?_⟩
      rw [mul_one]; exact D.dense_mem hS fun d hd => (hP d hd).2)
    (fun e he hne => by
      by_contra H
      push Not at H
      -- (i)
      have hi : ∀ h, D.supp (X * h) * e = e → ∃ m, c * e = w * X * h * m := by
        intro h hh
        obtain ⟨f, hf, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := D.compare c (w * X * h)
        have hfe : f * e = 0 := by
          by_contra hne'
          refine H (f * e) (hf.mul he) hne' (by rw [mul_assoc, he.mul_self]) (h, 0) ?_ (r * e) ?_
          · simp only; rw [← he.2 f, ← mul_assoc, hh]
          · simp only; rw [← mul_assoc, hr, mul_assoc]
        refine ⟨r' * e, ?_⟩
        have : c * e = c * (1 - f) * e := by
          rw [mul_assoc c (1 - f), sub_mul, one_mul, hfe, sub_zero]
        rw [this, hr', mul_assoc]
      -- (ii)
      obtain ⟨t', ht'⟩ := hi 1 (by rw [mul_one, hX, one_mul])
      rw [mul_one] at ht'
      have hce : c * e = w * X * t' * e := by
        calc c * e = c * e * e := by rw [mul_assoc c e e, he.mul_self]
          _ = w * X * t' * e := by rw [ht']
      have hsupp : D.supp (X * t' * e) = e := by
        have := D.supp_mul_ci (a := c) he
        rw [ha, one_mul, hce, mul_assoc w, mul_assoc w, D.supp_unit_mul hw] at this
        exact this
      -- (iii)
      obtain ⟨γ', hγ'⟩ := D.exists_supp_mul_eq ht (X * t' * e)
      rw [hsupp] at hγ'
      set g' := γ' * t
      have hg'J : IsJ g' := hJt.mul_left γ'
      have hk1 : (t' * e * g' + (1 - e)) * e = t' * e * g' := by
        rw [add_mul, sub_mul, one_mul, he.mul_self, sub_self, add_zero, mul_assoc (t' * e) g' e,
          ← he.2 g', ← mul_assoc, mul_assoc t' e e, he.mul_self]
      obtain ⟨m, hm⟩ := hi (t' * e * g' + (1 - e)) (by
        rw [← D.supp_mul_ci he, mul_assoc, hk1, ← mul_assoc, ← mul_assoc]
        simp only [g', mul_assoc] at hγ' ⊢; exact hγ')
      have hXhe : X * (t' * e * g' + (1 - e)) * e = X * t' * e * g' := by
        rw [mul_assoc, hk1]; simp only [mul_assoc]
      have h2 : c * e = w * X * t' * e * g' * m := by
        calc c * e = c * e * e := by rw [mul_assoc c e e, he.mul_self]
          _ = w * X * (t' * e * g' + (1 - e)) * m * e := by rw [hm]
          _ = w * X * (t' * e * g' + (1 - e)) * e * m := by
            rw [mul_assoc _ m e, ← he.2 m, ← mul_assoc]
          _ = w * (X * (t' * e * g' + (1 - e)) * e) * m := by simp only [mul_assoc]
          _ = w * X * t' * e * g' * m := by rw [hXhe]; simp only [mul_assoc]
      have h3 : w * X * t' * e = w * X * t' * e * g' * m := hce.symm.trans h2
      have h0 : w * (X * t' * e) * (1 - g' * m) = 0 := by
        calc w * (X * t' * e) * (1 - g' * m) = w * X * t' * e - w * X * t' * e * g' * m := by
              rw [mul_sub, mul_one]; simp only [mul_assoc]
          _ = 0 := by rw [← h3, sub_self]
      have h00 := (hg'J.isUnit_one_sub m).mul_left_eq_zero.mp h0
      have h000 := hw.mul_right_eq_zero.mp h00
      rw [h000, D.supp_zero] at hsupp
      exact hne hsupp.symm)
  rw [mul_one] at hP₁ hm₁
  -- (b)
  obtain ⟨γ₂, hγ₂⟩ := D.exists_supp_mul_eq ht (X * h₁)
  rw [hP₁] at hγ₂
  set h₂ := γ₂ * t
  have hh₂J : IsJ h₂ := hJt.mul_left γ₂
  set b := h₁ * h₂
  have hbJ : IsJ b := hh₂J.mul_left h₁
  have hXb : D.supp (X * b) = 1 := by simp only [b, h₂, mul_assoc] at hγ₂ ⊢; exact hγ₂
  -- (c)
  obtain ⟨W, rfl⟩ := hw
  set q := (↑W⁻¹ : R) * z
  have hqJ : IsJ q := hz.mul_left _
  have hwX : (W : R) * X = z * s := by rw [hXdef, ← mul_assoc]; exact heq
  have hXq : X = q * s := by
    rw [mul_assoc, ← hwX, ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨α', γ', hα'⟩ := D.exists_eq_mul_mul ht2 hXb
  obtain ⟨α, γ, hsα⟩ := hs
  have hs' : s = (α * α') * (X * b) * (γ' * γ) := by
    rw [hsα, hα']; simp only [mul_assoc]
  obtain ⟨p, k, hpk⟩ := step4 hqJ hbJ hXq hs'
  -- (d)
  have hsJ : IsJ s := FibredChainData.InH.isJ hJt ⟨α, γ, hsα⟩
  refine ⟨⟨W - z * p, z * s * h₁, a, h₂ * k, ?_, ?_, ?_, ha, ?_⟩, ?_, rfl, ⟨-p, ?_⟩,
    ⟨s * h₁, hsJ.mul_right h₁, mul_assoc z s h₁⟩⟩
  · simpa [sub_eq_add_neg] using hz.isUnit_add W.isUnit (-p)
  · exact (hz.mul_right s).mul_right h₁
  · exact ⟨γ₂, k, rfl⟩
  · have : ((W : R) - z * p) * X = z * (s - p * X) := by
      rw [sub_mul, hwX, mul_sub, mul_assoc]
    rw [mul_assoc, ← hXdef, this]
    conv_lhs => rw [show s - p * X = s * b * k from sub_eq_iff_eq_add.mpr (hpk.trans (add_comm _ _))]
    simp only [b, mul_assoc]
  · refine ⟨m₁, ?_⟩
    simp only
    rw [show z * s = (W : R) * X from hwX.symm, hm₁]
  · simp [sub_eq_add_neg]

include hJt ht2 ht hJx hxt in
/-- Lower bounds: every nonempty chain of states has a lower bound. -/
theorem lemmaL (C : Set (PreState D t x)) (hC : ∀ σ ∈ C, σ.IsState)
    (hch : IsChain (fun σ τ : PreState D t x => τ.Le σ) C) (hne : C.Nonempty) :
    ∃ σ : PreState D t x, σ.IsState ∧ ∀ τ ∈ C, σ.Le τ := by
  obtain ⟨σ₀, hσ₀⟩ := hne
  obtain ⟨y, hy⟩ := D.cosets (ι := C) (fun i => i.val.w) (fun i => i.val.z)
    (fun i => i.val.full_z ht2 hxt) fun i j => by
    by_cases hij : i = j
    · subst hij
      exact Or.inl ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
    · rcases hch i.property j.property (fun h => hij (Subtype.ext h)) with h | h
      · exact Or.inr ⟨h.1, h.2.1⟩
      · exact Or.inl ⟨h.1, h.2.1⟩
  -- `y` is a unit
  have hyU : IsUnit y := by
    obtain ⟨r, hr⟩ := hy ⟨σ₀, hσ₀⟩
    have : y = σ₀.w + σ₀.z * r := by rw [← hr]; abel
    rw [this]; exact σ₀.hz.isUnit_add σ₀.hw r
  -- `y x a_i ∈ z_i R`
  have hyxa : ∀ τ ∈ C, ∃ r, y * x * τ.a = τ.z * r := by
    intro τ hτ
    obtain ⟨r, hr⟩ := hy ⟨τ, hτ⟩
    have : y = τ.w + τ.z * r := by rw [← hr]; abel
    refine ⟨τ.s + r * x * τ.a, ?_⟩
    rw [this, add_mul, add_mul, τ.heq, mul_add]; simp only [mul_assoc]
  -- `y x t ∈ t a_i R`
  have hyxt : ∀ τ ∈ C, ∃ r, y * x * t = t * τ.a * r := by
    intro τ hτ
    obtain ⟨r, hr⟩ := hyxa τ hτ
    obtain ⟨u, hu⟩ := D.exists_t_eq_mul ht2 τ.ha
    obtain ⟨k, hk⟩ := hC τ hτ
    refine ⟨k * r * u, ?_⟩
    calc y * x * t = y * x * τ.a * u := by conv_lhs => rw [hu]
                                           simp only [mul_assoc]
      _ = τ.z * r * u := by rw [hr]
      _ = t * τ.a * (k * r * u) := by rw [hk]; simp only [mul_assoc]
  obtain ⟨n₀, hn₀⟩ := hyxt σ₀ hσ₀
  have hta' : t * (σ₀.a * n₀) = y * x * t := by rw [hn₀, mul_assoc]
  have hfull' : D.supp (t * (σ₀.a * n₀)) = 1 := by
    rw [hta', mul_assoc, D.supp_unit_mul hyU]; exact hxt
  have ha'mem : ∀ τ ∈ C, ∃ r, σ₀.a * n₀ = τ.a * r := fun τ hτ => by
    obtain ⟨r, hr⟩ := hyxt τ hτ
    exact D.exists_eq_mul_of_t_mul_eq τ.ha (by rw [hta', hr])
  obtain ⟨γ, hγ⟩ := D.exists_supp_mul_eq ht (t * (σ₀.a * n₀))
  rw [hfull'] at hγ
  let π : PreState D t x := ⟨y, y * x * (σ₀.a * n₀), σ₀.a * n₀ * (γ * t), γ * t, hyU,
    (hJx.mul_left y).mul_right _, ⟨γ, 1, by simp⟩, by rw [← mul_assoc]; exact hγ,
    by simp only [mul_assoc]⟩
  obtain ⟨σ, hσS, hσa, ⟨rw', hrw⟩, ⟨j, -, hj⟩⟩ := lemmaS hJt ht2 ht hxt π
  refine ⟨σ, hσS, fun τ hτ => ?_⟩
  obtain ⟨ρ, hρ⟩ := ha'mem τ hτ
  obtain ⟨r, hr⟩ := hyxa τ hτ
  obtain ⟨ry, hry⟩ := hy ⟨τ, hτ⟩
  have hz' : y * x * (σ₀.a * n₀) = τ.z * (r * ρ) := by rw [hρ, ← mul_assoc, hr, mul_assoc]
  refine ⟨⟨r * ρ * rw' + ry, ?_⟩, ⟨r * ρ * j, ?_⟩, ⟨ρ * (γ * t), ?_⟩⟩
  · have e1 : σ.w - τ.w = (σ.w - π.w) + (y - τ.w) := by
      change σ.w - τ.w = (σ.w - y) + (y - τ.w); abel
    rw [e1, hrw, hry]
    change y * x * (σ₀.a * n₀) * rw' + τ.z * ry = _
    rw [hz', mul_add]; simp only [mul_assoc]
  · rw [hj]
    change y * x * (σ₀.a * n₀) * j = _
    rw [hz']; simp only [mul_assoc]
  · rw [hσa]
    change σ₀.a * n₀ * (γ * t) = _
    rw [hρ, mul_assoc]

/-- **The core theorem.**  Fibred chain data admit no full square-zero element of `J`. -/
theorem false_of_full [Nontrivial R] (D : FibredChainData R) {t : R} (hJt : IsJ t)
    (ht2 : t * t = 0) (ht : D.supp t = 1) : False := by
  obtain ⟨γ₀, hγ₀⟩ := D.exists_full_mul ht ht
  have hJx : IsJ (t * γ₀) := hJt.mul_right γ₀
  have hxt : D.supp (t * γ₀ * t) = 1 := by simpa [mul_assoc] using hγ₀
  obtain ⟨γ, hγ⟩ := D.exists_supp_mul_eq ht t
  rw [ht] at hγ
  let π₀ : PreState D t (t * γ₀) :=
    ⟨1, t * γ₀, γ * t, γ * t, isUnit_one, hJx, ⟨γ, 1, by simp⟩, hγ, by simp⟩
  obtain ⟨σi, hσi, -⟩ := lemmaS hJt ht2 ht hxt π₀
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded
    (α := {σ : PreState D t (t * γ₀) // σ.IsState}) (r := fun σ τ => τ.val.Le σ.val)
    (fun c hc => by
      by_cases hne : c.Nonempty
      · obtain ⟨σ, hσ, hle⟩ := lemmaL hJt ht2 ht hJx hxt (Subtype.val '' c)
          (by rintro _ ⟨τ, -, rfl⟩; exact τ.property)
          (hc.image_of_map_rel _ _ Subtype.val fun _ _ h => h) (hne.image _)
        exact ⟨⟨σ, hσ⟩, fun a ha => hle a.val ⟨a, ha, rfl⟩⟩
      · exact ⟨⟨σi, hσi⟩, fun a ha => absurd ⟨a, ha⟩ hne⟩)
    (fun h₁ h₂ => h₂.trans h₁)
  obtain ⟨σ₁, hσ₁, hσ₁a, ⟨rw', hrw⟩, ⟨j, hj, hjz⟩⟩ := lemmaS hJt ht2 ht hxt m.val
  have hle : σ₁.Le m.val := ⟨⟨rw', hrw⟩, ⟨j, hjz⟩, ⟨1, by rw [hσ₁a, mul_one]⟩⟩
  obtain ⟨-, ⟨r, hr⟩, -⟩ := hm ⟨σ₁, hσ₁⟩ hle
  have h0 : m.val.z = 0 := (hj.mul_right r).eq_zero (by rw [← mul_assoc, ← hjz, ← hr])
  have := m.val.full_z ht2 hxt
  rw [h0] at this
  exact D.supp_ne_one_zero this

end States

end FibredChain

end DartLean
