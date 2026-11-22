module

public import DartLean.Slop.RingProperties.P_77.Def
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Nat.Nth

@[expose] public section

universe u

namespace DartLean

/-! # Noetherian serial rings: the Warfield dichotomy, elementwise

G. Puninski, *Serial Rings* (Kluwer 2001), **Corollary 7.25** (R. B. Warfield, *Serial rings and
finitely presented modules*, J. Algebra 37 (1975), Th. 5.11/5.14 with Kirichenko): a Noetherian,
not Artinian, serial, indecomposable ring is prime and hereditary.

Puninski derives it from the Kirichenko–Warfield classification `R ≅ Hₙ(V)` (quiver theory,
blow-ups, basic-ring reduction).  Here it is proved **without the classification, the quiver, or
any Morita reduction**, by elementwise Peirce arguments for a complete family of orthogonal
idempotents `eᵢ` with every `eᵢR` and `Reᵢ` uniserial (`Setup`):

* `Dm e i`: the corner `eᵢReᵢ` has a non-nilpotent non-unit `p`.
* `pow_mul_eq_zero` (Puninski Lemma 7.18-type): `pᵏ t = 0`, `t ∈ eᵢR` ⟹ `t = 0` — via ACC on
  left ideals; `exists_pow_eq_mul` (a Krull-intersection statement): `0 ≠ r ∈ eᵢR` divides some
  `pⁿ⁺¹`; `mul_ne_zero_of_Dm`: `0 ≠ r ∈ eᵢReⱼ`, `0 ≠ s ∈ eⱼR` ⟹ `rs ≠ 0` (non-singularity).
* `Dm_of_mul` / `Dm_of_mul'`: `Dm` propagates along nonzero `eᵢReⱼ` in both directions
  (Puninski Lemma 7.15 `exists_mul_eq_mul`), so `∑_{Dm} eᵢ` is central (`sum_central`).
* `dichotomy`: if `Dm` fails at `i`, the non-units of `eᵢReᵢ` are `R p` for a normal nilpotent `p`;
  if `Dm` fails everywhere, `R` is Artinian (`isArtinianRing_of_forall_not_Dm`).
* if `Dm` holds everywhere: `R` is prime (`prime_of_forall_Dm`) and left hereditary
  (`projective_of_forall_Dm`), the right side by `Rᵐᵒᵖ`.
-/

namespace NoethSerial

open MulOpposite

variable {R : Type u} [Ring R]

/-- `e R` is uniserial (elementwise): any two elements of `e R` generate comparable right ideals. -/
def RU (e : R) : Prop :=
  ∀ u v : R, e * u = u → e * v = v → (∃ r, u = v * r) ∨ (∃ r, v = u * r)

/-- `R e` is uniserial (elementwise). -/
def CU (e : R) : Prop :=
  ∀ u v : R, u * e = u → v * e = v → (∃ r, u = r * v) ∨ (∃ r, v = r * u)

theorem ru_op {e : R} (h : CU e) : RU (op e) := by
  intro u v hu hv
  have hu' : unop u * e = unop u := by simpa using congrArg unop hu
  have hv' : unop v * e = unop v := by simpa using congrArg unop hv
  rcases h _ _ hu' hv' with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨op r, unop_injective (by simpa using hr)⟩
  · exact Or.inr ⟨op r, unop_injective (by simpa using hr)⟩

theorem cu_op {e : R} (h : RU e) : CU (op e) := by
  intro u v hu hv
  have hu' : e * unop u = unop u := by simpa using congrArg unop hu
  have hv' : e * unop v = unop v := by simpa using congrArg unop hv
  rcases h _ _ hu' hv' with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨op r, unop_injective (by simpa using hr)⟩
  · exact Or.inr ⟨op r, unop_injective (by simpa using hr)⟩

theorem ru_unop {x : Rᵐᵒᵖ} (h : CU x) : RU (unop x) := by
  intro u v hu hv
  have hu' : op u * x = op u := by rw [← op_unop x, ← op_mul, hu]
  have hv' : op v * x = op v := by rw [← op_unop x, ← op_mul, hv]
  rcases h _ _ hu' hv' with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨MulOpposite.unop r, op_injective (by simpa using hr)⟩
  · exact Or.inr ⟨MulOpposite.unop r, op_injective (by simpa using hr)⟩

section Single

variable {e : R}

/-- An idempotent of the corner `eRe` is `0` or `e` when `eR` is uniserial. -/
theorem idem_corner (he : IsIdempotentElem e) (hru : RU e) {g : R} (hg1 : e * g = g)
    (hg2 : g * e = g) (hgg : g * g = g) : g = 0 ∨ g = e := by
  have hfix : e * (e - g) = e - g := by rw [mul_sub, he.eq, hg1]
  rcases hru g (e - g) hg1 hfix with ⟨r, hr⟩ | ⟨r, hr⟩
  · left
    have h0 : g * (e - g) = 0 := by rw [mul_sub, hg2, hgg, sub_self]
    have h1 : g * g = g * (e - g) * r := by rw [mul_assoc, ← hr]
    rw [← hgg, h1, h0, zero_mul]
  · right
    have hidem : (e - g) * (e - g) = e - g := by
      rw [sub_mul, mul_sub, mul_sub, he.eq, hg1, hg2, hgg]; abel
    have h0 : (e - g) * g = 0 := by rw [sub_mul, hg1, hgg, sub_self]
    have h1 : (e - g) * (e - g) = (e - g) * g * r := by rw [mul_assoc, ← hr]
    have : e - g = 0 := by rw [← hidem, h1, h0, zero_mul]
    exact (sub_eq_zero.mp this).symm

/-- A right generator of `eR` inside the corner has a left inverse in the corner. -/
theorem left_inv (he : IsIdempotentElem e) (hru : RU e) (hne : e ≠ 0) {a : R}
    (ha2 : a * e = a) {c : R} (hc : a * c = e) : ∃ d, d * a = e := by
  set c' := e * c * e
  have hac : a * c' = e := by
    simp only [c', ← mul_assoc, ha2, hc, he.eq]
  have hg1 : e * (c' * a) = c' * a := by simp only [c', ← mul_assoc, he.eq]
  have hg2 : c' * a * e = c' * a := by rw [mul_assoc, ha2]
  have hgg : c' * a * (c' * a) = c' * a := by
    rw [mul_assoc, ← mul_assoc a, hac, ← mul_assoc, show c' * e = c' by
      simp only [c', mul_assoc, he.eq]]
  rcases idem_corner he hru hg1 hg2 hgg with h0 | h1
  · exfalso
    apply hne
    calc e = a * c' * (a * c') := by rw [hac, he.eq]
      _ = a * (c' * a) * c' := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  · exact ⟨c', h1⟩

/-- **Unit lemma.**  If `a ∈ eRe` is not a right generator of `eR`, then `e - a x` (`x ∈ eRe`)
is left-cancellable on `eR`. -/
theorem cancel (he : IsIdempotentElem e) (hru : RU e) {a : R} (ha1 : e * a = a)
    (hna : ∀ c, a * c ≠ e) {x : R} (hx2 : x * e = x)
    {t : R} (ht : e * t = t) (h : (e - a * x) * t = 0) : t = 0 := by
  by_cases hne : e = 0
  · rw [← ht, hne, zero_mul]
  set u := e - a * x
  have hu1 : e * u = u := by simp only [u, mul_sub, he.eq, ← mul_assoc, ha1]
  have hu2 : u * e = u := by simp only [u, sub_mul, he.eq, mul_assoc, hx2]
  have hgen : ∃ z, u * z = e := by
    rcases hru a u ha1 hu1 with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨r * x + 1, ?_⟩
      rw [mul_add, mul_one, ← mul_assoc, ← hr]
      simp only [u]; abel
    · exact absurd (show a * (x + r) = e by rw [mul_add, ← hr]; simp only [u]; abel) (hna _)
  obtain ⟨z, hz⟩ := hgen
  obtain ⟨d, hd⟩ := left_inv he hru hne hu2 hz
  rw [← ht, ← hd, mul_assoc, h, mul_zero]

/-- The two notions of non-generator agree in a corner with `eR` and `Re` uniserial. -/
theorem left_inv' (he : IsIdempotentElem e) (hcu : CU e) (hne : e ≠ 0) {a : R}
    (ha1 : e * a = a) {c : R} (hc : c * a = e) : ∃ d, a * d = e := by
  have he' : IsIdempotentElem (op e) := by
    simpa [IsIdempotentElem] using congrArg op he.eq
  obtain ⟨d, hd⟩ := left_inv he' (ru_op hcu) (by simpa using hne)
    (a := op a) (by rw [← op_mul, ha1])
    (c := op c) (by rw [← op_mul, hc])
  exact ⟨unop d, op_injective (by simpa using hd)⟩

theorem rnu_iff (he : IsIdempotentElem e) (hru : RU e) (hcu : CU e) (hne : e ≠ 0) {a : R}
    (ha1 : e * a = a) (ha2 : a * e = a) : (∀ c, a * c ≠ e) ↔ ∀ c, c * a ≠ e := by
  constructor
  · intro h c hc
    obtain ⟨d, hd⟩ := left_inv' he hcu hne ha1 hc
    exact h d hd
  · intro h c hc
    obtain ⟨d, hd⟩ := left_inv he hru hne ha2 hc
    exact h d hd

end Single

section Basic

theorem compress {f g : R} (hf : IsIdempotentElem f) (hg : IsIdempotentElem g) {x y t : R}
    (hx : g * x = x) (hy : f * y = y) (h : y = t * x) :
    ∃ t', f * t' = t' ∧ t' * g = t' ∧ y = t' * x := by
  refine ⟨f * t * g, by rw [← mul_assoc, ← mul_assoc, hf.eq], by rw [mul_assoc, hg.eq], ?_⟩
  rw [mul_assoc (f * t) g x, hx, mul_assoc, ← h, hy]

/-- A maximal principal left ideal among those generated by elements satisfying `P`. -/
theorem exists_max (hN : IsNoetherianRing R) (P : R → Prop) {r : R} (hr : P r) :
    ∃ r, P r ∧ ∀ s, P s → (∃ a, r = a * s) → ∃ b, s = b * r := by
  obtain ⟨M, ⟨r0, hr0, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr hN
    {I : Ideal R | ∃ s, P s ∧ I = Ideal.span {s}} ⟨_, r, hr, rfl⟩
  refine ⟨r0, hr0, fun s hs ⟨a, ha⟩ => ?_⟩
  have hle : Ideal.span {r0} ≤ Ideal.span {s} := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton', ha]; exact ⟨a, rfl⟩
  have hge : Ideal.span {s} ≤ Ideal.span {r0} := by
    by_contra hn
    exact hmax _ ⟨s, hs, rfl⟩ (lt_of_le_not_ge hle hn)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp
    (hge (Ideal.mem_span_singleton_self s))
  exact ⟨b, hb.symm⟩

theorem corner_pow {f a : R} (ha1 : f * a = a) (ha2 : a * f = a) (n : ℕ) :
    f * a ^ (n + 1) = a ^ (n + 1) ∧ a ^ (n + 1) * f = a ^ (n + 1) := by
  constructor
  · rw [pow_succ', ← mul_assoc, ha1]
  · rw [pow_succ, mul_assoc, ha2]

end Basic

/-- Standing hypotheses: a complete family of orthogonal idempotents with every `eᵢR` and `Reᵢ`
uniserial, in a left and right Noetherian ring. -/
structure Setup {ι : Type*} [Fintype ι] (e : ι → R) : Prop where
  coi : CompleteOrthogonalIdempotents e
  ru : ∀ i, RU (e i)
  cu : ∀ i, CU (e i)
  ln : IsNoetherianRing R
  rn : IsNoetherianRing Rᵐᵒᵖ

variable {ι : Type*} [Fintype ι] {e : ι → R}

theorem Setup.op (h : Setup e) : Setup (fun i => op (e i)) where
  coi := ⟨⟨fun i => show MulOpposite.op (e i) * MulOpposite.op (e i) = MulOpposite.op (e i) by
      rw [← op_mul, (h.coi.idem i).eq],
      fun i j hij => by simp [← op_mul, h.coi.ortho hij.symm]⟩,
    by rw [← Finset.op_sum, h.coi.complete, op_one]⟩
  ru i := ru_op (h.cu i)
  cu i := cu_op (h.ru i)
  ln := h.rn
  rn := by have := h.ln; exact isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R)

theorem Setup.idem (h : Setup e) (i : ι) : IsIdempotentElem (e i) := h.coi.idem i

/-- The corner `eᵢReᵢ` has a non-nilpotent non-unit. -/
def Dm (e : ι → R) (i : ι) : Prop :=
  ∃ p, e i * p = p ∧ p * e i = p ∧ (∀ c, p * c ≠ e i) ∧ ∀ n, p ^ (n + 1) ≠ 0

/-- **Puninski, Lemma 7.15** (left-handed reading): for `r ∈ eᵢReⱼ` and `w ∈ eⱼReⱼ`,
`r w = t r` for some `t ∈ eᵢReᵢ`.  Only ACC on left ideals and uniseriality are used. -/
theorem exists_mul_eq_mul (h : Setup e) {i j : ι} {r w : R} (hr1 : e i * r = r)
    (hr2 : r * e j = r) (hw2 : w * e j = w) :
    ∃ t, e i * t = t ∧ t * e i = t ∧ r * w = t * r := by
  suffices H : ∃ t, r * w = t * r by
    obtain ⟨t, ht⟩ := H
    exact compress (h.idem i) (h.idem i) hr1 (by rw [← mul_assoc, hr1]) ht
  by_contra hcon
  push Not at hcon
  obtain ⟨r0, ⟨h01, h02, h0w⟩, hmax⟩ := exists_max h.ln
    (fun s => e i * s = s ∧ s * e j = s ∧ ∀ t, s * w ≠ t * s) ⟨hr1, hr2, hcon⟩
  have hw0 : r0 * w * e j = r0 * w := by rw [mul_assoc, hw2]
  rcases h.cu j r0 (r0 * w) h02 hw0 with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- `r0 = t (r0 w)`
    by_cases hP : ∀ u, r0 * w * w ≠ u * (r0 * w)
    · obtain ⟨b, hb⟩ := hmax (r0 * w) ⟨by rw [← mul_assoc, h01], hw0, hP⟩ ⟨t, ht⟩
      exact h0w b hb
    push Not at hP
    obtain ⟨u, hu⟩ := hP
    obtain ⟨t', ht1, ht2, ht'⟩ := compress (h.idem i) (h.idem i) (by rw [← mul_assoc, h01]) h01 ht
    obtain ⟨u', hu1, hu2, hu'⟩ := compress (h.idem i) (h.idem i) (by rw [← mul_assoc, h01])
      (by rw [← mul_assoc, ← mul_assoc, h01]) hu
    have hna : ∀ c, t' * c ≠ e i := by
      intro c hc
      by_cases hne : e i = 0
      · apply h0w 0
        rw [← h01, hne]; simp
      obtain ⟨d, hd⟩ := left_inv (h.idem i) (h.ru i) hne ht2 hc
      apply h0w d
      calc r0 * w = e i * (r0 * w) := by rw [← mul_assoc, h01]
        _ = d * (t' * (r0 * w)) := by rw [← mul_assoc d, hd]
        _ = d * r0 := by rw [← ht']
    have hz : (e i - t' * u') * (r0 * w) = 0 := by
      have h1 : t' * u' * (r0 * w) = r0 * w := by
        rw [mul_assoc, ← hu', ← mul_assoc, ← ht']
      rw [sub_mul, h1, ← mul_assoc, h01, sub_self]
    have := cancel (h.idem i) (h.ru i) ht1 hna hu2 (by rw [← mul_assoc, h01]) hz
    exact h0w 0 (by rw [this, zero_mul])
  · exact h0w t ht

/-- The right-handed reading of `exists_mul_eq_mul` (Puninski Lemma 7.15 as stated): for
`r ∈ eᵢReⱼ` and `s ∈ eᵢReᵢ`, `s r = r v` for some `v ∈ eⱼReⱼ`. -/
theorem exists_mul_eq_mul' (h : Setup e) {i j : ι} {r s : R} (hr1 : e i * r = r)
    (hr2 : r * e j = r) (hs1 : e i * s = s) :
    ∃ v, e j * v = v ∧ v * e j = v ∧ s * r = r * v := by
  obtain ⟨t, ht1, ht2, ht⟩ := exists_mul_eq_mul h.op (i := j) (j := i) (r := op r) (w := op s)
    (by rw [← op_mul, hr2]) (by rw [← op_mul, hr1]) (by rw [← op_mul, hs1])
  refine ⟨unop t, by simpa using congrArg unop ht2, by simpa using congrArg unop ht1, ?_⟩
  simpa using congrArg unop ht

/-- Cancellation by a non-nilpotent corner element (Puninski Lemma 7.18-type): if
`a ∈ eᵢReᵢ` is not nilpotent and `aᵏ⁺¹ t = 0` with `t ∈ eᵢR`, then `t = 0`.  Uses ACC on left
ideals. -/
theorem pow_mul_eq_zero (h : Setup e) {i : ι} {a : R} (ha1 : e i * a = a) (ha2 : a * e i = a)
    (hnil : ∀ n, a ^ (n + 1) ≠ 0) {t : R} (ht : e i * t = t) {k : ℕ}
    (hat : a ^ (k + 1) * t = 0) : t = 0 := by
  by_cases hg : ∃ c, a * c = e i
  · obtain ⟨c, hc⟩ := hg
    have hne : e i ≠ 0 := fun h0 => hnil 0 (by rw [pow_one, ← ha1, h0, zero_mul])
    obtain ⟨d, hd⟩ := left_inv (h.idem i) (h.ru i) hne ha2 hc
    induction k generalizing t with
    | zero => rw [← ht, ← hd, mul_assoc, ← pow_one a, hat, mul_zero]
    | succ k ih =>
      have h1 : a * t = 0 :=
        ih (by rw [← mul_assoc, ha1]) (by rw [← mul_assoc, ← pow_succ, hat])
      rw [← ht, ← hd, mul_assoc, h1, mul_zero]
  push Not at hg
  by_contra ht0
  obtain ⟨s0, ⟨hs1, hs0, k0, hk0⟩, hmax⟩ := exists_max h.ln
    (fun s => e i * s = s ∧ s ≠ 0 ∧ ∃ k, a ^ (k + 1) * s = 0) ⟨ht, ht0, k, hat⟩
  obtain ⟨hp1, hp2⟩ := corner_pow ha1 ha2 k0
  have hpow : a ^ (k0 + k0 + 1 + 1) = a ^ (k0 + 1) * a ^ (k0 + 1) := by
    rw [← pow_add]; ring_nf
  rcases h.ru i s0 (a ^ (k0 + 1)) hs1 hp1 with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hs0' : s0 = a ^ (k0 + 1) * (e i * r) := by rw [← mul_assoc, hp2, ← hr]
    have hs1' : e i * r ≠ 0 := fun h0 => hs0 (by rw [hs0', h0, mul_zero])
    obtain ⟨b, hb⟩ := hmax (e i * r)
      ⟨by rw [← mul_assoc, (h.idem i).eq], hs1', k0 + k0 + 1,
        by rw [hpow, mul_assoc, ← hs0', hk0]⟩ ⟨a ^ (k0 + 1), hs0'⟩
    obtain ⟨b', -, hb2, hb'⟩ := compress (h.idem i) (h.idem i) hs1
      (by rw [← mul_assoc, (h.idem i).eq]) hb
    have hz : (e i - a ^ (k0 + 1) * b') * s0 = 0 := by
      rw [sub_mul, hs1, mul_assoc, ← hb', ← hs0', sub_self]
    have hna : ∀ c, a ^ (k0 + 1) * c ≠ e i := fun c => by
      rw [pow_succ', mul_assoc]; exact hg _
    exact hs0 (cancel (h.idem i) (h.ru i) hp1 hna hb2 hs1 hz)
  · exact hnil (k0 + k0 + 1) (by
      rw [hpow]; nth_rewrite 2 [hr]; rw [← mul_assoc, hk0, zero_mul])

/-- **Krull-intersection statement**: for a non-nilpotent non-unit `a ∈ eᵢReᵢ`, every nonzero
`t ∈ eᵢR` divides some power `aⁿ⁺¹` on the left. -/
theorem exists_pow_eq_mul (h : Setup e) {i : ι} {a : R} (ha1 : e i * a = a) (ha2 : a * e i = a)
    (hna : ∀ c, a * c ≠ e i) (hnil : ∀ n, a ^ (n + 1) ≠ 0) {t : R} (ht : e i * t = t)
    (ht0 : t ≠ 0) : ∃ n y, a ^ (n + 1) = t * y := by
  by_contra hcon
  push Not at hcon
  have hy : ∀ n, ∃ y, t = a ^ (n + 1) * y := fun n => by
    rcases h.ru i t (a ^ (n + 1)) ht (corner_pow ha1 ha2 n).1 with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨y, hy⟩
    · exact absurd hy (hcon n y)
  choose y hy using hy
  set z : ℕ → R := fun n => e i * y n with hzdef
  have hz : ∀ n, t = a ^ (n + 1) * z n := fun n => by
    rw [hzdef]; dsimp only; rw [← mul_assoc, (corner_pow ha1 ha2 n).2, ← hy]
  have hz1 : ∀ n, e i * z n = z n := fun n => by
    rw [hzdef]; dsimp only; rw [← mul_assoc, (h.idem i).eq]
  have rel : ∀ n, z n = a * z (n + 1) := fun n => by
    have h0 : a ^ (n + 1) * (z n - a * z (n + 1)) = 0 := by
      rw [mul_sub, ← hz, ← mul_assoc, ← pow_succ, ← hz, sub_self]
    have := pow_mul_eq_zero h ha1 ha2 hnil
      (by rw [mul_sub, hz1, ← mul_assoc, ha1]) h0
    exact sub_eq_zero.mp this
  let f : ℕ →o Ideal R := ⟨fun n => Ideal.span {z n}, monotone_nat_of_le_succ fun n => by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨a, (rel n).symm⟩⟩
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr h.ln f
  have hmem : z (m + 1) ∈ f m := by
    rw [hm (m + 1) (by omega)]; exact Ideal.mem_span_singleton_self _
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨b', -, hb2, hb'⟩ := compress (h.idem i) (h.idem i) (hz1 m) (hz1 (m + 1)) hb.symm
  have h0 : (e i - a * b') * z m = 0 := by
    rw [sub_mul, hz1, mul_assoc, ← hb', ← rel, sub_self]
  have := cancel (h.idem i) (h.ru i) ha1 hna hb2 (hz1 m) h0
  exact ht0 (by rw [hz m, this, mul_zero])

/-- **Non-singularity at a `Dm` row**: `0 ≠ r ∈ eᵢReⱼ` and `0 ≠ s ∈ eⱼR` give `r s ≠ 0`. -/
theorem mul_ne_zero_of_Dm (h : Setup e) {i j : ι} (hi : Dm e i) {r s : R} (hr1 : e i * r = r)
    (hr2 : r * e j = r) (hr0 : r ≠ 0) (hs1 : e j * s = s) (hs0 : s ≠ 0) : r * s ≠ 0 := by
  obtain ⟨p, hp1, hp2, hpn, hpnil⟩ := hi
  obtain ⟨n, y, hy⟩ := exists_pow_eq_mul h hp1 hp2 hpn hpnil hr1 hr0
  obtain ⟨hq1, hq2⟩ := corner_pow hp1 hp2 n
  have hy' : r * (e j * y * e i) = p ^ (n + 1) := by
    rw [← mul_assoc, ← mul_assoc, hr2, ← hy, hq2]
  intro hrs
  rcases h.ru j (e j * y * e i) s (by rw [← mul_assoc, ← mul_assoc, (h.idem j).eq]) hs1 with
    ⟨q, hq⟩ | ⟨q, hq⟩
  · exact hpnil n (by rw [← hy', hq, ← mul_assoc, hrs, zero_mul])
  · have h0 : p ^ (n + 1) * (e i * q) = 0 := by
      rw [← mul_assoc, hq2, ← hy', mul_assoc, ← hq, hrs]
    have := pow_mul_eq_zero h hp1 hp2 hpnil (by rw [← mul_assoc, (h.idem i).eq]) h0
    exact hs0 (by rw [hq, mul_assoc, this, mul_zero])

/-- `Dm` propagates forwards along a nonzero `eᵢReⱼ`. -/
theorem Dm_of_mul (h : Setup e) {i j : ι} (hi : Dm e i) {r : R} (hr1 : e i * r = r)
    (hr2 : r * e j = r) (hr0 : r ≠ 0) : Dm e j := by
  obtain ⟨p, hp1, hp2, hpn, hpnil⟩ := hi
  obtain ⟨v, hv1, hv2, hv⟩ := exists_mul_eq_mul' h hr1 hr2 hp1
  have hpow : ∀ n, p ^ (n + 1) * r = r * v ^ (n + 1) := fun n => by
    induction n with
    | zero => simpa using hv
    | succ n ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hv, mul_assoc, ← pow_succ']
  refine ⟨v, hv1, hv2, fun c hc => ?_, fun n hn => ?_⟩
  · have h1 : r = p * r * c := by
      calc r = r * e j := hr2.symm
        _ = r * v * c := by rw [mul_assoc, hc]
        _ = p * r * c := by rw [← hv]
    have h2 : r = p * (r * (c * e j)) := by
      calc r = r * e j := hr2.symm
        _ = p * r * c * e j := by rw [← h1]
        _ = _ := by simp only [mul_assoc]
    obtain ⟨t, -, ht2, ht⟩ := exists_mul_eq_mul h hr1 hr2 (w := c * e j)
      (by rw [mul_assoc, (h.idem j).eq])
    have h0 : (e i - p * t) * r = 0 := by
      rw [sub_mul, hr1, mul_assoc, ← ht, ← h2, sub_self]
    exact hr0 (cancel (h.idem i) (h.ru i) hp1 hpn ht2 hr1 h0)
  · exact hr0 (pow_mul_eq_zero h hp1 hp2 hpnil hr1 (k := n) (by rw [hpow, hn, mul_zero]))

omit [Fintype ι] in
theorem ne_zero_of_Dm {i : ι} (hi : Dm e i) : e i ≠ 0 := by
  obtain ⟨p, hp1, -, -, hpnil⟩ := hi
  intro h0
  exact hpnil 0 (by rw [pow_one, ← hp1, h0, zero_mul])

theorem Dm_op (h : Setup e) {i : ι} (hi : Dm e i) : Dm (fun i => op (e i)) i := by
  have hne := ne_zero_of_Dm hi
  obtain ⟨p, hp1, hp2, hpn, hpnil⟩ := hi
  have hl := (rnu_iff (h.idem i) (h.ru i) (h.cu i) hne hp1 hp2).mp hpn
  refine ⟨op p, by rw [← op_mul, hp2], by rw [← op_mul, hp1], fun c hc => ?_, fun n hn => ?_⟩
  · exact hl (unop c) (op_injective (by simpa using hc))
  · exact hpnil n (op_injective (by simpa using hn))

theorem Dm_unop (h : Setup e) {i : ι} (hi : Dm (fun i => op (e i)) i) : Dm e i := by
  obtain ⟨p, hp1, hp2, hpn, hpnil⟩ := hi
  have hne : e i ≠ 0 := fun h0 => hpnil 0 (by
    rw [pow_one, ← hp1]; simp [h0])
  have hp1' : e i * unop p = unop p := by simpa using congrArg unop hp2
  have hp2' : unop p * e i = unop p := by simpa using congrArg unop hp1
  have hl : ∀ c, c * unop p ≠ e i := fun c hc => hpn (op c) (unop_injective (by simpa using hc))
  refine ⟨unop p, hp1', hp2', (rnu_iff (h.idem i) (h.ru i) (h.cu i) hne hp1' hp2').mpr hl,
    fun n hn => hpnil n (unop_injective (by simpa using hn))⟩

/-- `Dm` propagates backwards along a nonzero `eᵢReⱼ`. -/
theorem Dm_of_mul' (h : Setup e) {i j : ι} (hj : Dm e j) {r : R} (hr1 : e i * r = r)
    (hr2 : r * e j = r) (hr0 : r ≠ 0) : Dm e i :=
  Dm_unop h (Dm_of_mul h.op (Dm_op h hj) (r := op r) (by rw [← op_mul, hr2])
    (by rw [← op_mul, hr1]) (by simpa using hr0))

section Peirce

theorem sum_mul_e [DecidableEq ι] (h : Setup e) (s : Finset ι) (k : ι) :
    (∑ i ∈ s, e i) * e k = if k ∈ s then e k else 0 := by
  rw [Finset.sum_mul]
  simp_rw [h.coi.mul_eq]
  simp [Finset.sum_ite_eq']

theorem e_mul_sum [DecidableEq ι] (h : Setup e) (s : Finset ι) (k : ι) :
    e k * (∑ i ∈ s, e i) = if k ∈ s then e k else 0 := by
  split_ifs with hk
  · exact h.coi.mul_sum_of_mem hk
  · exact h.coi.mul_sum_of_notMem hk

theorem peirce (h : Setup e) (x : R) : x = ∑ k, ∑ l, e k * x * e l := by
  conv_lhs => rw [← one_mul x, ← mul_one (1 * x), ← h.coi.complete]
  simp_rw [Finset.sum_mul, Finset.mul_sum]

theorem exists_ne_zero_corner (h : Setup e) {x : R} (hx : x ≠ 0) :
    ∃ k l, e k * x * e l ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hx (by rw [peirce h x]; simp [hall])

/-- `∑_{i ∈ S} eᵢ` is central when `S` is closed along nonzero Peirce components. -/
theorem sum_central (h : Setup e) (S : ι → Prop) [DecidablePred S]
    (hS : ∀ k l (x : R), e k * x * e l ≠ 0 → (S k ↔ S l)) (x : R) :
    (∑ i ∈ Finset.univ.filter S, e i) * x = x * ∑ i ∈ Finset.univ.filter S, e i := by
  classical
  set g := ∑ i ∈ Finset.univ.filter S, e i
  rw [peirce h x, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : g * (e k * x * e l) = g * e k * x * e l := by simp only [mul_assoc]
  have h2 : e k * x * e l * g = e k * x * (e l * g) := by simp only [mul_assoc]
  rw [h1, h2, sum_mul_e h, e_mul_sum h]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hk : S k <;> by_cases hl : S l <;>
    simp only [hk, hl, ↓reduceIte, zero_mul, mul_zero]
  · by_contra hz; exact hl ((hS k l x hz).mp hk)
  · by_contra hz; exact hk ((hS k l x (Ne.symm hz)).mpr hl)

/-- Directly irreducible: a set of indices closed along nonzero Peirce components carries all of
`1` or none of it. -/
theorem all_or_none (h : Setup e)
    (hind : ∀ g : R, IsIdempotentElem g → (∀ x, g * x = x * g) → g = 0 ∨ g = 1)
    (S : ι → Prop) (hS : ∀ k l (x : R), e k * x * e l ≠ 0 → (S k ↔ S l)) :
    (∀ i, S i → e i = 0) ∨ (∀ i, ¬ S i → e i = 0) := by
  classical
  rcases hind _ (h.coi.isIdempotentElem_sum) (sum_central h S hS) with h0 | h1
  · left
    intro i hi
    have := e_mul_sum h (Finset.univ.filter S) i
    rw [h0, mul_zero] at this
    simpa [hi] using this.symm
  · right
    intro i hi
    have := e_mul_sum h (Finset.univ.filter S) i
    rw [h1, mul_one] at this
    simpa [hi] using this

end Peirce

section AllDm

variable (h : Setup e) (hD : ∀ i, e i ≠ 0 → Dm e i)
include h hD

theorem rel_symm {k l : ι} {r : R} (hr1 : e k * r = r) (hr2 : r * e l = r) (hr0 : r ≠ 0) :
    ∃ y, e l * y = y ∧ y * e k = y ∧ y ≠ 0 := by
  have hk : e k ≠ 0 := fun h0 => hr0 (by rw [← hr1, h0, zero_mul])
  obtain ⟨p, hp1, hp2, hpn, hpnil⟩ := hD k hk
  obtain ⟨n, y, hy⟩ := exists_pow_eq_mul h hp1 hp2 hpn hpnil hr1 hr0
  have hq2 := (corner_pow hp1 hp2 n).2
  have hy' : r * (e l * y * e k) = p ^ (n + 1) := by
    rw [← mul_assoc, ← mul_assoc, hr2, ← hy, hq2]
  refine ⟨e l * y * e k, by simp only [← mul_assoc, (h.idem l).eq],
    by rw [mul_assoc, (h.idem k).eq], fun h0 => hpnil n (by rw [← hy', h0, mul_zero])⟩

/-- In a ring where every nonzero `eᵢ` is a `Dm` row and which is directly irreducible, every
Peirce component `eᵢReⱼ` (`eᵢ, eⱼ ≠ 0`) is nonzero (Puninski Prop. 5.9/5.10). -/
theorem corner_ne_zero
    (hind : ∀ g : R, IsIdempotentElem g → (∀ x, g * x = x * g) → g = 0 ∨ g = 1)
    {i j : ι} (hi : e i ≠ 0) (hj : e j ≠ 0) : ∃ r, e i * r = r ∧ r * e j = r ∧ r ≠ 0 := by
  let Rel : ι → ι → Prop := fun k l => ∃ r, e k * r = r ∧ r * e l = r ∧ r ≠ 0
  have trans : ∀ {k l m}, Rel k l → Rel l m → Rel k m := by
    rintro k l m ⟨r, hr1, hr2, hr0⟩ ⟨s, hs1, hs2, hs0⟩
    have hk : e k ≠ 0 := fun h0 => hr0 (by rw [← hr1, h0, zero_mul])
    exact ⟨r * s, by rw [← mul_assoc, hr1], by rw [mul_assoc, hs2],
      mul_ne_zero_of_Dm h (hD k hk) hr1 hr2 hr0 hs1 hs0⟩
  have symm : ∀ {k l}, Rel k l → Rel l k := by
    rintro k l ⟨r, hr1, hr2, hr0⟩
    exact rel_symm h hD hr1 hr2 hr0
  have hS : ∀ k l (x : R), e k * x * e l ≠ 0 → (Rel i k ↔ Rel i l) := by
    intro k l x hx
    have hkl : Rel k l := ⟨e k * x * e l, by simp only [← mul_assoc, (h.idem k).eq],
      by rw [mul_assoc, (h.idem l).eq], hx⟩
    exact ⟨fun hik => trans hik hkl, fun hil => trans hil (symm hkl)⟩
  rcases all_or_none h hind (fun l => Rel i l) hS with hA | hB
  · exact absurd (hA i ⟨e i, (h.idem i).eq, (h.idem i).eq, hi⟩) hi
  · by_contra hn
    exact hj (hB j hn)

/-- **Primeness** (Puninski Prop. 5.10). -/
theorem prime_of_forall_Dm
    (hind : ∀ g : R, IsIdempotentElem g → (∀ x, g * x = x * g) → g = 0 ∨ g = 1)
    (a b : R) (hab : ∀ r, a * r * b = 0) : a = 0 ∨ b = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨i, j, hij⟩ := exists_ne_zero_corner h hne.1
  obtain ⟨k, l, hkl⟩ := exists_ne_zero_corner h hne.2
  have hi : e i ≠ 0 := fun h0 => hij (by rw [h0, zero_mul, zero_mul])
  have hj : e j ≠ 0 := fun h0 => hij (by rw [h0, mul_zero])
  have hk : e k ≠ 0 := fun h0 => hkl (by rw [h0, zero_mul, zero_mul])
  obtain ⟨t, ht1, ht2, ht0⟩ := corner_ne_zero h hD hind hj hk
  have h1 : e i * a * e j * t ≠ 0 :=
    mul_ne_zero_of_Dm h (hD i hi) (by simp only [← mul_assoc, (h.idem i).eq])
      (by rw [mul_assoc, (h.idem j).eq]) hij ht1 ht0
  have h2 : e i * a * e j * t * (e k * b * e l) ≠ 0 :=
    mul_ne_zero_of_Dm h (hD i hi) (by simp only [← mul_assoc, (h.idem i).eq])
      (by rw [mul_assoc, ht2]) h1 (by simp only [← mul_assoc, (h.idem k).eq]) hkl
  apply h2
  have : e i * a * e j * t * (e k * b * e l) = e i * (a * (e j * t * e k) * b) * e l := by
    simp only [mul_assoc]
  rw [this, hab, mul_zero, zero_mul]

end AllDm

section Artinian

/-- **Dichotomy** (Puninski Lemma 7.16, corner version): if the corner `eᵢReᵢ` has no
non-nilpotent non-unit, its non-units form `R p` for a normal nilpotent `p`, so every chain
`y (m+1) = d m * y m` with left non-units `d m ∈ eᵢReᵢ` dies. -/
theorem nilSeq (h : Setup e) {i : ι} (hi : ¬ Dm e i) (y d : ℕ → R)
    (hd : ∀ m, e i * d m = d m ∧ d m * e i = d m ∧ ∀ c, c * d m ≠ e i)
    (hy : ∀ m, y (m + 1) = d m * y m) : ∃ N, y N = 0 := by
  by_cases hne : e i = 0
  · exact ⟨1, by rw [hy, ← (hd 0).1, hne, zero_mul, zero_mul]⟩
  obtain ⟨p, ⟨hp1, hp2, hpl⟩, hmax⟩ := exists_max h.ln
    (fun q => e i * q = q ∧ q * e i = q ∧ ∀ c, c * q ≠ e i)
    ⟨mul_zero _, zero_mul _, fun c => by rw [mul_zero]; exact Ne.symm hne⟩
  have hgen : ∀ q, e i * q = q → q * e i = q → (∀ c, c * q ≠ e i) →
      ∃ z, e i * z = z ∧ z * e i = z ∧ q = z * p := by
    intro q hq1 hq2 hql
    rcases h.cu i q p hq2 hp2 with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact compress (h.idem i) (h.idem i) hp1 hq1 hr
    · obtain ⟨b, hb⟩ := hmax q ⟨hq1, hq2, hql⟩ ⟨r, hr⟩
      exact compress (h.idem i) (h.idem i) hp1 hq1 hb
  have hnorm : ∀ z, z * e i = z → ∃ z', e i * z' = z' ∧ z' * e i = z' ∧ p * z = z' * p :=
    fun z hz => exists_mul_eq_mul h hp1 hp2 hz
  have hpn := (rnu_iff (h.idem i) (h.ru i) (h.cu i) hne hp1 hp2).mpr hpl
  have hnil : ∃ n, p ^ (n + 1) = 0 := by
    by_contra hn
    push Not at hn
    exact hi ⟨p, hp1, hp2, hpn, hn⟩
  obtain ⟨n, hn⟩ := hnil
  have claim : ∀ m, ∃ w, e i * w = w ∧ w * e i = w ∧ y (m + 1) = w * p ^ (m + 1) * y 0 := by
    intro m
    induction m with
    | zero =>
      obtain ⟨z, hz1, hz2, hz⟩ := hgen (d 0) (hd 0).1 (hd 0).2.1 (hd 0).2.2
      exact ⟨z, hz1, hz2, by rw [hy, hz, pow_one]⟩
    | succ m ih =>
      obtain ⟨w, hw1, hw2, hw⟩ := ih
      obtain ⟨z, hz1, hz2, hz⟩ := hgen (d (m + 1)) (hd _).1 (hd _).2.1 (hd _).2.2
      obtain ⟨w', hw'1, hw'2, hw'⟩ := hnorm w hw2
      refine ⟨z * w', by rw [← mul_assoc, hz1], by rw [mul_assoc, hw'2], ?_⟩
      rw [hy, hw, hz, pow_succ' p (m + 1)]
      calc z * p * (w * p ^ (m + 1) * y 0) = z * (p * w) * p ^ (m + 1) * y 0 := by
            simp only [mul_assoc]
        _ = _ := by rw [hw']; simp only [mul_assoc]
  obtain ⟨w, -, -, hw⟩ := claim n
  exact ⟨n + 1, by rw [hw, hn, mul_zero, zero_mul]⟩

/-- A left ideal inside `R eⱼ` is generated by a single element of some `eᵢReⱼ`. -/
theorem exists_span_eq (h : Setup e) {j : ι} (N : Ideal R) (hN : ∀ x ∈ N, x * e j = x) :
    ∃ i y, e i * y = y ∧ y * e j = y ∧ N = Ideal.span {y} := by
  classical
  obtain ⟨i0⟩ : Nonempty ι := ⟨j⟩
  obtain ⟨y0, ⟨hy0N, i, hy0⟩, hmax⟩ := exists_max h.ln
    (fun y => y ∈ N ∧ ∃ i, e i * y = y) ⟨N.zero_mem, i0, mul_zero _⟩
  have hsub : ∀ x ∈ N, ∀ k, e k * x ∈ Ideal.span {y0} := by
    intro x hx k
    have hxN : e k * x ∈ N := N.mul_mem_left _ hx
    rcases h.cu j (e k * x) y0 (hN _ hxN) (hN _ hy0N) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨r, hr.symm⟩
    · obtain ⟨b, hb⟩ := hmax (e k * x) ⟨hxN, k, by rw [← mul_assoc, (h.idem k).eq]⟩ ⟨r, hr⟩
      exact Ideal.mem_span_singleton'.mpr ⟨b, hb.symm⟩
  refine ⟨i, y0, hy0, hN _ hy0N, le_antisymm (fun x hx => ?_) ?_⟩
  · have : x = ∑ k, e k * x := by rw [← Finset.sum_mul, h.coi.complete, one_mul]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => hsub x hx k
  · rw [Ideal.span_singleton_le_iff_mem]; exact hy0N

theorem not_strictAnti (h : Setup e) (hnD : ∀ i, ¬ Dm e i) {j : ι} (I : ℕ → Ideal R)
    (hI : ∀ n, I (n + 1) < I n) (h0 : ∀ x ∈ I 0, x * e j = x) : False := by
  classical
  have hanti : StrictAnti I := strictAnti_nat_of_succ_lt hI
  have hcol : ∀ n, ∀ x ∈ I n, x * e j = x := fun n x hx =>
    h0 x (hanti.antitone (Nat.zero_le n) hx)
  choose i y hy1 hy2 hyI using fun n => exists_span_eq h (I n) (hcol n)
  obtain ⟨i0, hinf'⟩ := Finite.exists_infinite_fiber i
  have hinf : (i ⁻¹' {i0}).Infinite := Set.infinite_coe_iff.mp hinf'
  set φ : ℕ → ℕ := Nat.nth (fun n => n ∈ i ⁻¹' {i0}) with hφ
  have hφmono : StrictMono φ := Nat.nth_strictMono hinf
  have hφi : ∀ m, i (φ m) = i0 := fun m => Nat.nth_mem_of_infinite hinf m
  have hy1' : ∀ m, e i0 * y (φ m) = y (φ m) := fun m => by rw [← hφi m]; exact hy1 _
  have hlt : ∀ m, I (φ (m + 1)) < I (φ m) := fun m => hanti (hφmono (Nat.lt_succ_self m))
  have hd : ∀ m, ∃ d, e i0 * d = d ∧ d * e i0 = d ∧ y (φ (m + 1)) = d * y (φ m) := by
    intro m
    have hmem : y (φ (m + 1)) ∈ I (φ m) := (hlt m).le (by
      rw [hyI]; exact Ideal.mem_span_singleton_self _)
    rw [hyI] at hmem
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
    exact compress (h.idem i0) (h.idem i0) (hy1' m) (hy1' (m + 1)) hb.symm
  choose d hd1 hd2 hd using hd
  have hdl : ∀ m c, c * d m ≠ e i0 := by
    intro m c hc
    apply (hlt m).not_ge
    rw [hyI (φ m), Ideal.span_singleton_le_iff_mem, ← hy1' m, ← hc, mul_assoc, ← hd]
    exact Ideal.mul_mem_left _ _ (by rw [hyI]; exact Ideal.mem_span_singleton_self _)
  obtain ⟨N, hN⟩ := nilSeq h (hnD i0) (fun m => y (φ m)) d
    (fun m => ⟨hd1 m, hd2 m, hdl m⟩) hd
  have hbot : I (φ N) = ⊥ := by
    have hN' : y (φ N) = 0 := hN
    rw [hyI, hN', Ideal.span_singleton_eq_bot]
  exact (hlt N).not_ge (by rw [hbot]; exact bot_le)

/-- If no corner has a non-nilpotent non-unit, `R` is left Artinian. -/
theorem isArtinianRing_of_forall_not_Dm (h : Setup e) (hnD : ∀ i, ¬ Dm e i) :
    IsArtinianRing R := by
  have hcol : ∀ j, IsArtinian R ↥(Ideal.span {e j}) := by
    intro j
    rw [IsArtinian, WellFoundedLT]
    refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ => ?_⟩
    let F : ℕ → Ideal R := fun n => (f n).map (Ideal.span {e j}).subtype
    have hF : ∀ n, F (n + 1) < F n := fun n =>
      Submodule.map_strictMono_of_injective (Submodule.injective_subtype _) (hf n)
    refine not_strictAnti h hnD F hF (j := j) fun x hx => ?_
    obtain ⟨z, -, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp z.property
    simp only [Submodule.subtype_apply]
    rw [← ha, mul_assoc, (h.idem j).eq]
  have htop : (⨆ j, Ideal.span {e j} : Ideal R) = ⊤ := by
    rw [eq_top_iff, ← Ideal.one_eq_top, Ideal.one_eq_top]
    intro x _
    rw [← mul_one x, ← h.coi.complete, Finset.mul_sum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.mem_iSup_of_mem j (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have := isArtinian_iSup (M := fun j => Ideal.span {e j})
  rw [htop] at this
  exact isArtinian_of_linearEquiv (Submodule.topEquiv)

end Artinian

section Hereditary

/-- A module with projective kernel and image under some linear map is projective. -/
theorem projective_of_ker_range {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) (hk : Module.Projective R (LinearMap.ker f))
    (hr : Module.Projective R (LinearMap.range f)) : Module.Projective R M := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict
    (LinearMap.id : ↥(LinearMap.range f) →ₗ[R] ↥(LinearMap.range f)) f.surjective_rangeRestrict
  have hsec : ∀ y, f.rangeRestrict (s y) = y := fun y => congrFun (congrArg DFunLike.coe hs) y
  have hmem : ∀ x, x - s (f.rangeRestrict x) ∈ LinearMap.ker f := fun x => by
    have h1 : f (s (f.rangeRestrict x)) = f x := congrArg Subtype.val (hsec _)
    rw [LinearMap.mem_ker, map_sub, h1, sub_self]
  let i : M →ₗ[R] ↥(LinearMap.ker f) × ↥(LinearMap.range f) :=
    LinearMap.prod ((LinearMap.id - s.comp f.rangeRestrict).codRestrict _ hmem) f.rangeRestrict
  let r : ↥(LinearMap.ker f) × ↥(LinearMap.range f) →ₗ[R] M :=
    (LinearMap.ker f).subtype.coprod s
  refine Module.Projective.of_split i r ?_
  ext x
  simp [i, r]

theorem projective_span_idem {f : R} (hf : IsIdempotentElem f) :
    Module.Projective R ↥(Ideal.span {f}) := by
  have hmem : ∀ x : R, x * f ∈ Ideal.span {f} := fun x =>
    Ideal.mul_mem_left _ x (Ideal.mem_span_singleton_self f)
  refine Module.Projective.of_split (Ideal.span {f}).subtype
    ((LinearMap.mulRight R f).codRestrict _ hmem) ?_
  ext ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  change a * f * f = a * f
  rw [mul_assoc, hf.eq]

variable (h : Setup e) (hD : ∀ i, e i ≠ 0 → Dm e i)
include h hD

/-- Right multiplication by `0 ≠ y ∈ eᵢReⱼ` is injective on `R eᵢ`. -/
theorem mul_eq_zero_of_forall_Dm {i : ι} {y : R} (hy1 : e i * y = y) (hy0 : y ≠ 0) {x : R}
    (hx : x * e i = x) (hxy : x * y = 0) : x = 0 := by
  have : ∀ k, e k * x = 0 := by
    intro k
    by_contra hk
    have hek : e k ≠ 0 := fun h0 => hk (by rw [h0, zero_mul])
    exact mul_ne_zero_of_Dm h (hD k hek) (by rw [← mul_assoc, (h.idem k).eq])
      (by rw [mul_assoc, hx]) hk hy1 hy0 (by rw [mul_assoc, hxy, mul_zero])
  rw [← one_mul x, ← h.coi.complete, Finset.sum_mul]
  exact Finset.sum_eq_zero fun k _ => this k

theorem projective_span (i j : ι) {y : R} (hy1 : e i * y = y) (_hy2 : y * e j = y) :
    Module.Projective R ↥(Ideal.span {y}) := by
  by_cases hy0 : y = 0
  · subst hy0
    rw [Ideal.span_singleton_eq_bot.mpr rfl]
    exact Module.Projective.of_split (0 : ↥(⊥ : Ideal R) →ₗ[R] R) 0 (Subsingleton.elim _ _)
  let g : ↥(Ideal.span {e i}) →ₗ[R] R := (LinearMap.mulRight R y).comp (Ideal.span {e i}).subtype
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ hgx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    have : a * e i = 0 := mul_eq_zero_of_forall_Dm h hD hy1 hy0
      (by rw [mul_assoc, (h.idem i).eq]) (by simpa [g, mul_assoc, hy1] using hgx)
    simp [this]
  have hrange : LinearMap.range g = Ideal.span {y} := by
    apply le_antisymm
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      exact Ideal.mul_mem_left _ x (Ideal.mem_span_singleton_self y)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact ⟨⟨e i, Ideal.mem_span_singleton_self _⟩, by simp [g, hy1]⟩
  have := projective_span_idem (h.idem i)
  have hp : Module.Projective R ↥(LinearMap.range g) :=
    Module.Projective.of_equiv (LinearEquiv.ofInjective g hinj)
  rw [hrange] at hp
  exact hp

/-- **Left hereditary**: every left ideal is projective (filtration by Peirce columns). -/
theorem projective_of_forall_Dm (I : Ideal R) : Module.Projective R I := by
  classical
  have key : ∀ S : Finset ι, ∀ I : Ideal R, (∀ x ∈ I, x * ∑ k ∈ S, e k = x) →
      Module.Projective R I := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro I hI
      have hbot : I = ⊥ := eq_bot_iff.mpr fun x hx => by simpa using (hI x hx).symm
      subst hbot
      exact Module.Projective.of_split (0 : ↥(⊥ : Ideal R) →ₗ[R] R) 0 (Subsingleton.elim _ _)
    | insert j S hj ih =>
      intro I hI
      let f : ↥I →ₗ[R] R := (LinearMap.mulRight R (e j)).comp I.subtype
      have hrcol : ∀ x ∈ LinearMap.range f, x * e j = x := by
        rintro _ ⟨x, rfl⟩
        simp [f, mul_assoc, (h.idem j).eq]
      obtain ⟨i, y, hy1, hy2, hy⟩ := exists_span_eq h (LinearMap.range f) hrcol
      have hr : Module.Projective R ↥(LinearMap.range f) := by
        rw [hy]; exact projective_span h hD i j hy1 hy2
      let K : Ideal R := (LinearMap.ker f).map I.subtype
      have hK : ∀ x ∈ K, x * ∑ k ∈ S, e k = x := by
        rintro _ ⟨x, hx, rfl⟩
        have hx0 : (x : R) * e j = 0 := by simpa [f] using hx
        have := hI x x.property
        rw [Finset.sum_insert hj, mul_add, hx0, zero_add] at this
        simpa using this
      have hk : Module.Projective R ↥(LinearMap.ker f) := by
        have := ih K hK
        exact Module.Projective.of_equiv
          (Submodule.equivMapOfInjective I.subtype (Submodule.injective_subtype _) _).symm
      exact projective_of_ker_range f hk hr
  exact key Finset.univ I fun x _ => by rw [h.coi.complete, mul_one]

end Hereditary

section Assembly

/-- Left serial ⟹ a complete family of orthogonal idempotents with every `R xₗ` uniserial. -/
theorem exists_family_left (h : P_77.left R) :
    ∃ (κ : Type u) (_ : Fintype κ) (x : κ → R), CompleteOrthogonalIdempotents x ∧
      ∀ l, CU (x l) := by
  classical
  obtain ⟨ι, g, hind, hsup, hch⟩ := h
  have h1 : (1 : R) ∈ ⨆ i, g i := hsup ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp h1
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum g 1).mp hs
  have hmul : ∀ l ∈ s, ∀ k ∈ s, (μ l : R) * μ k = if k = l then (μ l : R) else 0 := by
    intro l hl
    have key := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero g).mp hind s
      (fun k => (μ l : R) * μ k - if k = l then (μ l : R) else 0) (fun k _ => by
        split_ifs with hkl
        · subst hkl; exact sub_mem (Ideal.mul_mem_left _ _ (μ k).property) (μ k).property
        · simpa using Ideal.mul_mem_left _ _ (μ k).property)
      (by simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hμ, hl])
    intro k hk
    exact sub_eq_zero.mp (key k hk)
  refine ⟨s, inferInstance, fun l => (μ l : R), ⟨⟨fun l => ?_, fun a b hab => ?_⟩, ?_⟩,
    fun l => ?_⟩
  · exact (show (μ l : R) * μ l = μ l by simpa using hmul l l.property l l.property)
  · have hba : (b : ι) ≠ a := fun h => hab (Subtype.ext h.symm)
    simpa [hba] using hmul a a.property b b.property
  · rw [← hμ]; exact Finset.sum_coe_sort s fun i => (μ i : R)
  · intro u v hu hv
    have hu' : u ∈ g l := by rw [← hu]; exact Ideal.mul_mem_left _ _ (μ l).property
    have hv' : v ∈ g l := by rw [← hv]; exact Ideal.mul_mem_left _ _ (μ l).property
    rcases hch l (Ideal.span {u}) (Ideal.span {v}) ((Ideal.span_singleton_le_iff_mem _).mpr hu')
      ((Ideal.span_singleton_le_iff_mem _).mpr hv') with h | h
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      exact Or.inl ⟨r, hr.symm⟩
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      exact Or.inr ⟨r, hr.symm⟩

theorem rnu_add {f a b : R} (hru : RU f) (ha : f * a = a) (hb : f * b = b)
    (hna : ∀ c, a * c ≠ f) (hnb : ∀ c, b * c ≠ f) : ∀ c, (a + b) * c ≠ f := by
  intro c hc
  rcases hru a b ha hb with ⟨r, hr⟩ | ⟨r, hr⟩
  · apply hnb (r * c + c)
    rw [mul_add, ← mul_assoc, ← hr, ← add_mul]; exact hc
  · apply hna (c + r * c)
    rw [mul_add, ← mul_assoc, ← hr, ← add_mul]; exact hc

/-- **Azumaya-type transfer**: if `fR` is uniserial (so `fRf` is local) and `R` has a left
serial decomposition `∑ xₗ = 1`, then `Rf` is uniserial too (`Rf` embeds as a summand in some
`R xₗ`). -/
theorem cu_of_family {f : R} (hf : IsIdempotentElem f) (hru : RU f) {κ : Type*} [Fintype κ]
    {x : κ → R} (hx : ∑ l, x l = 1) (hcu : ∀ l, CU (x l))
    (hxi : ∀ l, IsIdempotentElem (x l)) : CU f := by
  classical
  by_cases hne : f = 0
  · intro u v hu hv
    exact Or.inl ⟨0, by rw [← hu, hne, mul_zero, zero_mul]⟩
  obtain ⟨l, c, hc⟩ : ∃ l c, f * x l * f * c = f := by
    by_contra hall
    push Not at hall
    have hsum : ∀ s : Finset κ, ∀ c, (∑ l ∈ s, f * x l * f) * c ≠ f := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro c; simpa using Ne.symm hne
      | insert l s hl ih =>
        rw [Finset.sum_insert hl]
        exact rnu_add hru (by simp only [← mul_assoc, hf.eq])
          (by rw [Finset.mul_sum]; simp_rw [← mul_assoc, hf.eq]) (hall l) ih
    apply hsum Finset.univ f
    rw [← Finset.sum_mul, ← Finset.mul_sum, hx, mul_one, hf.eq, hf.eq]
  have key : ∀ w, w * f = w → w = w * f * x l * (f * c) := fun w hw => by
    calc w = w * f := hw.symm
      _ = w * (f * x l * f * c) := by rw [hc]
      _ = _ := by simp only [mul_assoc]
  have hxx : ∀ w, w * f * x l * x l = w * f * x l := fun w => by rw [mul_assoc, (hxi l).eq]
  intro u v hu hv
  rcases hcu l (u * f * x l) (v * f * x l) (hxx u) (hxx v) with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine Or.inl ⟨r, ?_⟩
    calc u = u * f * x l * (f * c) := key u hu
      _ = r * (v * f * x l) * (f * c) := by rw [hr]
      _ = r * (v * f * x l * (f * c)) := by rw [mul_assoc]
      _ = r * v := by rw [← key v hv]
  · refine Or.inr ⟨r, ?_⟩
    calc v = v * f * x l * (f * c) := key v hv
      _ = r * (u * f * x l) * (f * c) := by rw [hr]
      _ = r * (u * f * x l * (f * c)) := by rw [mul_assoc]
      _ = r * u := by rw [← key u hu]

/-- A two-sided serial, two-sided Noetherian ring carries a `Setup`. -/
theorem exists_setup (hl : IsNoetherianRing R) (hr : IsNoetherianRing Rᵐᵒᵖ)
    (h77l : P_77.left R) (h77r : P_77.right R) :
    ∃ (ι : Type u) (_ : Fintype ι) (e : ι → R), Setup e := by
  obtain ⟨κ, _, x, hx, hxcu⟩ := exists_family_left h77l
  obtain ⟨ι, _, y, hy, hycu⟩ := exists_family_left (R := Rᵐᵒᵖ) h77r
  have hidem : ∀ i, IsIdempotentElem (unop (y i)) := fun i =>
    show unop (y i) * unop (y i) = unop (y i) by rw [← unop_mul, (hy.idem i).eq]
  refine ⟨ι, inferInstance, fun i => unop (y i), ⟨⟨⟨hidem, fun i j hij => ?_⟩, ?_⟩,
    fun i => ru_unop (hycu i),
    fun i => cu_of_family (hidem i) (ru_unop (hycu i)) hx.complete hxcu hx.idem, hl, hr⟩⟩
  · change unop (y i) * unop (y j) = 0
    rw [← unop_mul, hy.ortho hij.symm, unop_zero]
  · rw [← Finset.unop_sum, hy.complete, unop_one]

/-- If `R` is directly irreducible and not Artinian on both sides, every nonzero `eᵢ` is a `Dm`
row. -/
theorem forall_Dm (h : Setup e)
    (hind : ∀ g : R, IsIdempotentElem g → (∀ x, g * x = x * g) → g = 0 ∨ g = 1)
    (hnA : ¬ (IsArtinianRing R ∧ IsArtinianRing Rᵐᵒᵖ)) : ∀ i, e i ≠ 0 → Dm e i := by
  have hS : ∀ k l (x : R), e k * x * e l ≠ 0 → (Dm e k ↔ Dm e l) := fun k l x hx => by
    have h1 : e k * (e k * x * e l) = e k * x * e l := by simp only [← mul_assoc, (h.idem k).eq]
    have h2 : e k * x * e l * e l = e k * x * e l := by rw [mul_assoc, (h.idem l).eq]
    exact ⟨fun hk => Dm_of_mul h hk h1 h2 hx, fun hl => Dm_of_mul' h hl h1 h2 hx⟩
  rcases all_or_none h hind (Dm e) hS with hA | hB
  · exfalso
    have hnD : ∀ i, ¬ Dm e i := fun i hi => ne_zero_of_Dm hi (hA i hi)
    exact hnA ⟨isArtinianRing_of_forall_not_Dm h hnD,
      isArtinianRing_of_forall_not_Dm h.op fun i hi => hnD i (Dm_unop h hi)⟩
  · intro i hi
    by_contra hn
    exact hi (hB i hn)

/-- **Puninski, *Serial Rings*, Corollary 7.25** (Warfield), elementwise conclusion: a left and
right Noetherian, left and right serial, directly irreducible ring which is not Artinian on both
sides is prime and left and right hereditary. -/
theorem prime_and_hereditary (hl : IsNoetherianRing R) (hr : IsNoetherianRing Rᵐᵒᵖ)
    (h77l : P_77.left R) (h77r : P_77.right R)
    (hind : ∀ g : R, IsIdempotentElem g → (∀ x, g * x = x * g) → g = 0 ∨ g = 1)
    (hnA : ¬ (IsArtinianRing R ∧ IsArtinianRing Rᵐᵒᵖ)) :
    (∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) ∧
      (∀ I : Ideal R, Module.Projective R I) ∧ (∀ I : Ideal Rᵐᵒᵖ, Module.Projective Rᵐᵒᵖ I) := by
  obtain ⟨ι, _, e, h⟩ := exists_setup hl hr h77l h77r
  have hD := forall_Dm h hind hnA
  have hDop : ∀ i, MulOpposite.op (e i) ≠ 0 → Dm (fun i => MulOpposite.op (e i)) i :=
    fun i hi => Dm_op h (hD i (by simpa using hi))
  exact ⟨prime_of_forall_Dm h hD hind, projective_of_forall_Dm h hD,
    projective_of_forall_Dm h.op hDop⟩

end Assembly

end NoethSerial

end DartLean
