module

public import DartLean.Slop.Regular.WeaklyCleanCorner
public import DartLean.Slop.RingTheorems.T_563
public import DartLean.Slop.RingProperties.P_53.Def
public import DartLean.Slop.RingProperties.P_177.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100532` — a one-sided semi-Artinian ring is weakly clean

**Citation** (`T_100532/CITE.yaml`): the inductive step is the proof of J. Šter, *Weakly clean
rings*, J. Algebra **401** (2014) 1–12, Proposition 4.9 (with Lemma 2.6, Remark 4.2(iii), and
the note after Proposition 2.5), run along the Loewy series.  The transfinite form is this
project's own argument.

**Proof.**  Write `D(I)` for "every `a` that is π-regular modulo the two-sided ideal `I` is weakly
clean in `R`".

* `weaklyClean_of_piRegular_mod` (Šter's proof of Prop. 4.9, generalized): if idempotents lift
  modulo `I`, every element of `I` is weakly clean, and every `b` with `bᵐ ∈ I` is weakly clean,
  then `D(I)`.
* Idempotents lift modulo every ideal, because a left semi-Artinian ring is an exchange ring
  (`T_563_mirror`).  This replaces Menal's lifting lemma (Šter's Lemma 4.10).
* `semiArtinian_induction` (Zorn in place of the Loewy series) runs `D` up from `⊥` to `⊤`.  The
  layers are those of `T_563`: modulo `I`, either `J(R ⧸ I)` (nil) or, when that vanishes, the
  socle (von Neumann regular elements).  Elements of either layer are π-regular, which feeds
  both hypotheses of `weaklyClean_of_piRegular_mod` at the next level.
* `D(⊤)` says every element is weakly clean.

Weakly clean (`P_53`) is a `SymmetricRingProperty`, so the right-handed DaRT statement
`T_100532` follows from the left-handed core `T_100532_mirror` by passing to `Rᵐᵒᵖ`.
-/

namespace T100532

variable {R : Type u} [Ring R]

open P53

/-- If `αⁿ β αⁿ = αⁿ` and `F = 1 - β αⁿ`, then `(F α F)ⁿ = 0` (Šter, Example 2.7(1)). -/
theorem pow_corner_eq_zero {S : Type*} [Ring S] {α β : S} {m : ℕ}
    (h : α ^ (m + 1) * β * α ^ (m + 1) = α ^ (m + 1)) :
    ((1 - β * α ^ (m + 1)) * α * (1 - β * α ^ (m + 1))) ^ (m + 1) = 0 := by
  set e : S := β * α ^ (m + 1) with he
  set f : S := 1 - e with hf
  have hee : e * e = e := by
    rw [he]
    calc β * α ^ (m + 1) * (β * α ^ (m + 1)) = β * (α ^ (m + 1) * β * α ^ (m + 1)) := by
          noncomm_ring
      _ = β * α ^ (m + 1) := by rw [h]
  have hff : f * f = f := by
    rw [hf]
    calc (1 - e) * (1 - e) = 1 - e - (e - e * e) := by noncomm_ring
      _ = 1 - e := by rw [hee]; abel
  have hanf : α ^ (m + 1) * f = 0 := by
    rw [hf, he]
    calc α ^ (m + 1) * (1 - β * α ^ (m + 1))
        = α ^ (m + 1) - α ^ (m + 1) * β * α ^ (m + 1) := by noncomm_ring
      _ = 0 := by rw [h]; abel
  have hzero : α ^ (m + 1) * (α * f) = 0 := by
    calc α ^ (m + 1) * (α * f) = α ^ (m + 1) * α * f := by noncomm_ring
      _ = α * α ^ (m + 1) * f := by rw [← pow_succ, ← pow_succ']
      _ = α * (α ^ (m + 1) * f) := by noncomm_ring
      _ = 0 := by rw [hanf, mul_zero]
  have hstep : ∀ c : S, c * f * (α * f) = c * α * f := by
    intro c
    have hz : c * e * (α * f) = 0 := by
      calc c * e * (α * f) = c * (β * (α ^ (m + 1) * (α * f))) := by rw [he]; noncomm_ring
        _ = 0 := by rw [hzero, mul_zero, mul_zero]
    calc c * f * (α * f) = c * (α * f) - c * e * (α * f) := by rw [hf]; noncomm_ring
      _ = c * (α * f) := by rw [hz, sub_zero]
      _ = c * α * f := by noncomm_ring
  have hfaf : ∀ k : ℕ, (f * α * f) ^ (k + 1) = f * α ^ (k + 1) * f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ih]
        calc f * α ^ (k + 1) * f * (f * α * f)
            = f * (α ^ (k + 1) * (f * f) * α * f) := by noncomm_ring
          _ = f * (α ^ (k + 1) * f * (α * f)) := by rw [hff]; noncomm_ring
          _ = f * (α ^ (k + 1) * α * f) := by rw [hstep]
          _ = f * α ^ (k + 1 + 1) * f := by rw [pow_succ α (k + 1)]; noncomm_ring
  rw [hfaf m]
  calc f * α ^ (m + 1) * f = f * (α ^ (m + 1) * f) := by noncomm_ring
    _ = 0 := by rw [hanf, mul_zero]

/-- A nilpotent element is weakly clean (`b = 1 + (b - 1)` is clean). -/
theorem weaklyClean_of_isNilpotent {b : R} (hb : IsNilpotent b) : WeaklyClean b :=
  ⟨1, b - 1, 0, IsIdempotentElem.one, hb.isUnit_sub_one, by noncomm_ring⟩

/-- Weakly clean modulo `I` (Šter's proof of *Weakly clean rings*, Prop. 4.9, with its last step
generalized).  Let `I` be a two-sided ideal such that idempotents lift modulo `I`, every element
of `I` is weakly clean, and every `b` with `bᵐ ∈ I` is weakly clean.  Then every `a` that is
π-regular modulo `I` (`aⁿ b₀ aⁿ - aⁿ ∈ I`, `n ≥ 1`) is weakly clean. -/
theorem weaklyClean_of_piRegular_mod (I : Ideal R) [I.IsTwoSided]
    (hlift : ∀ z : R, z - z * z ∈ I → ∃ e : R, IsIdempotentElem e ∧ e - z ∈ I)
    (hI : ∀ s ∈ I, WeaklyClean s) (hnil : ∀ (b : R) (k : ℕ), b ^ k ∈ I → WeaklyClean b)
    {a b₀ : R} {m : ℕ} (h : a ^ (m + 1) * b₀ * a ^ (m + 1) - a ^ (m + 1) ∈ I) :
    WeaklyClean a := by
  set π := Ideal.Quotient.mk I with hπ
  have hπ0 : ∀ x : R, π x = 0 ↔ x ∈ I := fun x => Ideal.Quotient.eq_zero_iff_mem
  have hπeq : ∀ x y : R, π x = π y ↔ x - y ∈ I := fun x y => Ideal.Quotient.eq
  set N : R := a ^ (m + 1) with hN
  have hreg : π N * π b₀ * π N = π N := by
    rw [← map_mul, ← map_mul, hπeq]; exact h
  -- ## Step 2: lift the idempotent `aⁿ b₀` to `e`
  obtain ⟨e, he, heI⟩ := hlift (N * b₀) (by
    rw [← hπ0, map_sub, map_mul, map_mul, map_mul]
    calc π N * π b₀ - π N * π b₀ * (π N * π b₀) = π N * π b₀ - (π N * π b₀ * π N) * π b₀ := by
          noncomm_ring
      _ = 0 := by rw [hreg]; abel)
  have hee : e * e = e := he.eq
  have hπe : π e = π N * π b₀ := by rw [← map_mul, hπeq]; exact heI
  have hπee : π e * π e = π e := by rw [← map_mul, hee]
  -- ## Step 3: `A = e - e aⁿ b₀ e ∈ eIe` is weakly clean in `eRe`
  set A : R := e - e * (N * b₀) * e with hA
  have hAI : A ∈ I := by
    rw [← hπ0, hA, map_sub, map_mul, map_mul, map_mul, ← hπe, hπee, hπee, sub_self]
  have heA : e * A = A := by
    rw [hA]; calc e * (e - e * (N * b₀) * e) = e * e - e * e * (N * b₀) * e := by noncomm_ring
      _ = e - e * (N * b₀) * e := by rw [hee]
  have hAe : A * e = A := by
    rw [hA]; calc (e - e * (N * b₀) * e) * e = e * e - e * (N * b₀) * (e * e) := by noncomm_ring
      _ = e - e * (N * b₀) * e := by rw [hee]
  obtain ⟨g₁, v₁, vi₁, s₁, hg₁, heg₁, hg₁e, hev₁, hv₁e, hevi₁, hvi₁e, hv₁vi₁, hvi₁v₁, hAeq⟩ :=
    exists_corner_of_weaklyClean he heA hAe (hI A hAI)
  -- `π (g₁ + v₁) = 0` and `π g₁ = π e`
  have hπgv : π (g₁ + v₁) = 0 := by
    have h1 : g₁ + v₁ = A - (e - g₁) * s₁ * A := by rw [← hAeq]; abel
    rw [h1, hπ0]
    exact I.sub_mem hAI (Ideal.mul_mem_left _ _ hAI)
  have hgI : e - g₁ ∈ I := by
    have h1 : (e - g₁) * v₁ = (e - g₁) * (g₁ + v₁) := by
      calc (e - g₁) * v₁ = (e - g₁) * (g₁ + v₁) - (e * g₁ - g₁ * g₁) := by noncomm_ring
        _ = (e - g₁) * (g₁ + v₁) := by rw [heg₁, hg₁, sub_self, sub_zero]
    have h2 : e - g₁ = (e - g₁) * (g₁ + v₁) * vi₁ := by
      rw [← h1, mul_assoc, hv₁vi₁, sub_mul, hee, hg₁e]
    rw [← hπ0, h2, map_mul, map_mul, hπgv, mul_zero, zero_mul]
  have hπg₁ : π g₁ = π e := ((hπeq e g₁).mpr hgI).symm
  have hπv₁ : π v₁ = -π e := by
    rw [← hπg₁]; exact eq_neg_of_add_eq_zero_right (by rw [← map_add, hπgv])
  have hπvi₁ : π vi₁ = -π e := by
    have h1 : π vi₁ = π vi₁ * π e := by rw [← map_mul, hvi₁e]
    have h2 : π vi₁ * π v₁ = π e := by rw [← map_mul, hvi₁v₁]
    rw [hπv₁] at h2
    rw [h1, ← neg_neg (π vi₁ * π e), ← mul_neg, h2]
  -- ## Steps 4–5: the idempotent `q = -b₀ vi₁ g₁ aⁿ ∈ Ra`
  have hg₁Z : g₁ * (e * (N * b₀) * e) = -(g₁ * v₁) := by
    have h0 : g₁ * ((e - g₁) * s₁ * A) = 0 := by
      calc g₁ * ((e - g₁) * s₁ * A) = (g₁ * e - g₁ * g₁) * s₁ * A := by noncomm_ring
        _ = 0 := by rw [hg₁e, hg₁, sub_self]; noncomm_ring
    have h1 : g₁ * A = g₁ * g₁ + g₁ * v₁ := by
      have : g₁ * A = g₁ * (A - g₁ - v₁) + g₁ * g₁ + g₁ * v₁ := by noncomm_ring
      rw [this, hAeq, h0, zero_add]
    have h2 : g₁ * (e * (N * b₀) * e) = g₁ * e - g₁ * A := by rw [hA]; noncomm_ring
    rw [h2, h1, hg₁e, hg₁]; abel
  have hkey : vi₁ * g₁ * N * b₀ * vi₁ = -(vi₁ * g₁) := by
    calc vi₁ * g₁ * N * b₀ * vi₁ = vi₁ * (g₁ * e) * N * b₀ * (e * vi₁) := by rw [hg₁e, hevi₁]
      _ = vi₁ * (g₁ * (e * (N * b₀) * e)) * vi₁ := by noncomm_ring
      _ = -(vi₁ * g₁ * (v₁ * vi₁)) := by rw [hg₁Z]; noncomm_ring
      _ = -(vi₁ * (g₁ * e)) := by rw [hv₁vi₁]; noncomm_ring
      _ = -(vi₁ * g₁) := by rw [hg₁e]
  set q : R := -(b₀ * vi₁ * g₁ * N) with hq
  have hqq : q * q = q := by
    rw [hq]
    calc -(b₀ * vi₁ * g₁ * N) * -(b₀ * vi₁ * g₁ * N)
        = b₀ * (vi₁ * g₁ * N * b₀ * vi₁) * g₁ * N := by noncomm_ring
      _ = b₀ * (-(vi₁ * g₁)) * g₁ * N := by rw [hkey]
      _ = -(b₀ * vi₁ * (g₁ * g₁) * N) := by noncomm_ring
      _ = -(b₀ * vi₁ * g₁ * N) := by rw [hg₁]
  have hqa : q = -(b₀ * vi₁ * g₁ * a ^ m) * a := by
    rw [hq, hN, pow_succ]; noncomm_ring
  -- ## Step 6: `π q = π (b₀ aⁿ)`, hence `((1 - q) a (1 - q))ⁿ ∈ I`
  have hπq : π q = π b₀ * π N := by
    rw [hq, map_neg, map_mul, map_mul, map_mul, hπvi₁, hπg₁, hπe]
    calc -(π b₀ * -(π N * π b₀) * (π N * π b₀) * π N)
        = π b₀ * (π N * π b₀ * π N) * π b₀ * π N := by noncomm_ring
      _ = π b₀ * π N * π b₀ * π N := by rw [hreg]
      _ = π b₀ * (π N * π b₀ * π N) := by noncomm_ring
      _ = π b₀ * π N := by rw [hreg]
  have hpow : ((1 - q) * a * (1 - q)) ^ (m + 1) ∈ I := by
    have hreg' : π a ^ (m + 1) * π b₀ * π a ^ (m + 1) = π a ^ (m + 1) := by
      simpa only [hN, map_pow] using hreg
    rw [← hπ0, map_pow, map_mul, map_mul, map_sub, map_one, hπq, hN, map_pow]
    exact pow_corner_eq_zero hreg'
  -- ## Steps 7–9
  have hfq : IsIdempotentElem (1 - q) := (show IsIdempotentElem q from hqq).one_sub
  have hff : (1 - q) * (1 - q) = 1 - q := hfq.eq
  obtain ⟨g, v, vi, s, hg, -, hgf, hfv, hvf, hfvi, hvif, hvvi, hviv, heq⟩ :=
    exists_corner_of_weaklyClean hfq
      (show (1 - q) * ((1 - q) * a * (1 - q)) = (1 - q) * a * (1 - q) by
        rw [← mul_assoc, ← mul_assoc, hff])
      (show (1 - q) * a * (1 - q) * (1 - q) = (1 - q) * a * (1 - q) by rw [mul_assoc, hff])
      (hnil _ _ hpow)
  exact weaklyClean_of_corner_elem hfq (t := -(b₀ * vi₁ * g₁ * a ^ m)) (by rw [← hqa]; abel)
    hg hgf hfv hvf hfvi hvif hvvi hviv heq

/-- The induction predicate `D(I)`: every `a` that is π-regular modulo `I` is weakly clean. -/
def D (I : Ideal R) : Prop :=
  ∀ (a b₀ : R) (m : ℕ), a ^ (m + 1) * b₀ * a ^ (m + 1) - a ^ (m + 1) ∈ I → WeaklyClean a

/-- `D(I)` makes every element of `I` weakly clean. -/
theorem D.weaklyClean_of_mem {I : Ideal R} (hD : D I) {s : R} (hs : s ∈ I) : WeaklyClean s :=
  hD s 0 0 (by simpa using I.neg_mem hs)

/-- `D(I)` makes every `b` with a power in `I` weakly clean. -/
theorem D.weaklyClean_of_pow_mem {I : Ideal R} (hD : D I) {b : R} {k : ℕ} (hb : b ^ k ∈ I) :
    WeaklyClean b :=
  hD b 0 k (by
    simpa [pow_succ'] using I.neg_mem (Ideal.mul_mem_left I b hb))

/-- `weaklyClean_of_piRegular_mod` packaged with the two hypotheses supplied by `D` of smaller
ideals. -/
theorem D_of (hex : IsExchange R) (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ s ∈ I, WeaklyClean s) (hnil : ∀ (b : R) (k : ℕ), b ^ k ∈ I → WeaklyClean b) :
    D I := by
  intro a b₀ m h
  refine weaklyClean_of_piRegular_mod I (fun z hz => ?_) hI hnil h
  obtain ⟨e, he, y, hy⟩ := ExchangeElem.isSuitableElem_of_isExchange hex z
  exact ⟨e, he, hy ▸ Ideal.mul_mem_left I y hz⟩

/-- **Left semi-Artinian ⟹ weakly clean** (left-handed core of `T_100532`). -/
theorem weaklyClean_of_semiArtinian (hsa : P_177.left R) (a : R) : WeaklyClean a := by
  have hex : IsExchange R := p₄₇_iff_isExchange.mp (T_563_mirror hsa)
  have key : D (⊤ : Ideal R) := by
    refine semiArtinian_induction D ?_ (fun c hne hdir hc => ?_) (fun I hI2 hIC hItop => ?_)
    -- `D ⊥`
    · refine D_of hex ⊥ (fun s hs => ?_) (fun b k hb => ?_)
      · rw [Ideal.mem_bot.mp hs]; exact weaklyClean_of_isNilpotent IsNilpotent.zero
      · exact weaklyClean_of_isNilpotent ⟨k, Ideal.mem_bot.mp hb⟩
    -- `D` of the union of a chain
    · have h2 : (sSup c).IsTwoSided := by
        refine ⟨fun b hx => ?_⟩
        obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hx
        have : Ideal.IsTwoSided J := (hc J hJc).1
        exact le_sSup hJc (Ideal.mul_mem_right b J hxJ)
      refine D_of hex _ (fun s hs => ?_) (fun b k hb => ?_)
      · obtain ⟨J, hJc, hsJ⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hs
        exact (hc J hJc).2.weaklyClean_of_mem hsJ
      · obtain ⟨J, hJc, hbJ⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hb
        exact (hc J hJc).2.weaklyClean_of_pow_mem hbJ
    -- the step: one Loewy layer up out of a proper two-sided ideal `I`
    · have _ : I.IsTwoSided := hI2
      set A := R ⧸ I
      set f : R →+* A := Ideal.Quotient.mk I with hf
      have hsurj : Function.Surjective f := Ideal.Quotient.mk_surjective
      have _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hItop
      have hsaA : P_177.left A := p177_quotient I hsa
      -- a nonzero two-sided layer of π-regular elements of `A`
      obtain ⟨X, hXbot, hX2, hXreg⟩ : ∃ X : Ideal A, X ≠ ⊥ ∧ X.IsTwoSided ∧
          ∀ x ∈ X, ∃ (j : ℕ) (c : A), x ^ (j + 1) * c * x ^ (j + 1) = x ^ (j + 1) := by
        by_cases hJ : Ring.jacobson A = ⊥
        · refine ⟨Ring.socle A, socle_ne_bot_of_semiArtinian hsaA, inferInstance,
            fun w hw => ?_⟩
          obtain ⟨c, hc⟩ := exists_mul_mul_self_of_mem_socle (DartLean.Goldie.semiprime_of_jacobson_eq_bot hJ) hw
          exact ⟨0, c, by simpa using hc⟩
        · refine ⟨Ring.jacobson A, hJ, inferInstance, fun w hw => ?_⟩
          obtain ⟨j, hj⟩ := isNilpotent_of_mem_jacobson_of_semiArtinian hsaA hw
          exact ⟨j, 0, by rw [pow_succ, hj]; simp⟩
      have _ : X.IsTwoSided := hX2
      -- an element of `R` whose image lies in `X` is weakly clean, by `D(I)`
      have hlayer : ∀ s : R, f s ∈ X → WeaklyClean s := by
        intro s hs
        obtain ⟨j, c, hc⟩ := hXreg _ hs
        obtain ⟨c₀, rfl⟩ := hsurj c
        refine hIC s c₀ j ?_
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, map_pow]
        exact sub_eq_zero.mpr hc
      refine ⟨Ideal.comap f X, ?_, inferInstance, ?_⟩
      · refine lt_of_le_of_ne (fun x hx => ?_) fun hcon => hXbot ?_
        · have hx0 : f x = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hx
          rw [Ideal.mem_comap, hx0]
          exact X.zero_mem
        · rw [← Ideal.map_comap_of_surjective f hsurj X, ← hcon, hf, Ideal.map_quotient_self]
      · refine D_of hex _ (fun s hs => hlayer s hs) (fun b k hb => ?_)
        -- `f (b^(k+1)) ∈ X` is π-regular, so `f b` is π-regular modulo `I`
        have hb' : f b ^ (k + 1) ∈ X := by
          rw [pow_succ', ← map_pow]
          exact X.mul_mem_left _ hb
        obtain ⟨j, c, hc⟩ := hXreg _ hb'
        obtain ⟨c₀, rfl⟩ := hsurj c
        refine hIC b c₀ ((k + 1) * (j + 1) - 1) ?_
        have hpow : (k + 1) * (j + 1) - 1 + 1 = (k + 1) * (j + 1) := by
          have : 1 ≤ (k + 1) * (j + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
          omega
        rw [hpow, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, map_pow, pow_mul]
        exact sub_eq_zero.mpr hc
  exact key.weaklyClean_of_mem Submodule.mem_top

end T100532

/-- **T_100532**, left-handed form: a left semi-Artinian ring is weakly clean. -/
theorem T_100532_mirror {R : Type u} [Ring R] : P_177.left R → P_53 R :=
  fun h a => T100532.weaklyClean_of_semiArtinian h a

/-- **T_100532** (`3:177 ⟹ 0:53`): a right semi-Artinian ring is weakly clean. -/
@[dart_ring_theorem]
theorem T_100532 {R : Type u} [Ring R] : P_177.right R → P_53 R := fun h =>
  (SymmetricRingProperty.symmetric_iff R P_53).mpr (T_100532_mirror (R := Rᵐᵒᵖ) h)

end DartLean
