module

public import DartLean.Slop.QuasiFrobenius.NakayamaKasch
public import DartLean.Slop.QuasiFrobenius.KaschACCPHelpers
public import DartLean.Slop.RingTheorems.T_100443
public import Mathlib.Tactic.ENatToNat
public import TauCeti.RingTheory.Coherent.Basic
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # Semiprimary left IN rings are left dual

Engine of `T_101036`.  Everything is left-handed: `R` is semiprimary and left
Ikeda–Nakayama (`P_106.left`: `r(A ∩ B) = r(A) + r(B)` for left ideals).

* `lemmaG`: the refuter template — a local idempotent `g`, `y = g y`, `v = g v` with
  `yR ∩ vR = 0`, `v ∉ R y`, and `z ∈ r(v)` with `y z ≠ 0 = J y z` break left IN on the pair
  `R y`, `R (y + v)`;
* `soc_right_le_soc_left`: `l(J) ⊆ r(J)`, i.e. `Soc(R_R) ⊆ Soc(_R R)`.  For `w = e w f`
  (`e`, `f` local) with `w J = 0 ≠ J w`, left Kasch (N-Y Lemma 4.11 (4)), relative injectivity of
  the summands of `_R R` (N-Y Thm 1.33) and uniformity of `R f` give `c ∈ eJe` with
  `0 ≠ c w ∈ r(J)`.  If `f ≠ e`, `lemmaG` with `y = cⁿ` gives `w ∈ cⁿ R` for every `n`; if `f = e`,
  `lemmaG` inside the corner `eRe` is contradictory;
* `P_91_left`: `l(r(T)) = T` for every left ideal `T`: a local `x ∈ l(r(T)) ∖ T` with `J x ⊆ T`
  has `T ∩ Rx = Jx`, so `r(Jx) = r(x)` by left IN, contradicting a nonzero `x y ∈ l(J) ⊆ r(J)`.

No basic-ring reduction is needed: the ring is not assumed basic, and the summand `R f'` collects
all `R εᵢ` of the same type as `R f` (`ContKasch.exists_retract`). -/

namespace SemiprimaryINDual

variable {R : Type u} [Ring R]

local notation "J" => Ring.jacobson R

/-! ### Nilpotency, elementwise -/

theorem list_prod_mem_pow {I : Ideal R} (l : List R) (hl : ∀ a ∈ l, a ∈ I) :
    l.prod ∈ I ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp only [List.prod_nil, List.length_nil, Submodule.pow_zero, Ideal.one_eq_top]; trivial
  | append_singleton l a ih =>
    rw [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton,
      Submodule.pow_succ]
    exact Ideal.mul_mem_mul (ih fun b hb => hl b (by simp [hb])) (hl a (by simp))

theorem exists_nil [IsSemiprimaryRing R] :
    ∃ n : ℕ, ∀ l : List R, (∀ a ∈ l, a ∈ J) → l.length = n → l.prod = 0 := by
  obtain ⟨n, hn⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson R))
  refine ⟨n, fun l hl hlen => ?_⟩
  have := list_prod_mem_pow l hl
  rw [hlen, hn, Submodule.zero_eq_bot, Submodule.mem_bot] at this
  exact this

/-- **Left depth.**  If products of `n` elements of `S` vanish and `S x ≠ 0`, some
`u = s₁ ⋯ sₜ x` has `S u ≠ 0` but `S S u = 0`. -/
theorem exists_deep_left {S : Set R} {n : ℕ}
    (hn : ∀ l : List R, (∀ a ∈ l, a ∈ S) → l.length = n → l.prod = 0) {x : R}
    (hx : ∃ a ∈ S, a * x ≠ 0) :
    ∃ l : List R, (∀ a ∈ l, a ∈ S) ∧ (∃ a ∈ S, a * (l.prod * x) ≠ 0) ∧
      ∀ a ∈ S, ∀ b ∈ S, a * (b * (l.prod * x)) = 0 := by
  classical
  have hex : ∃ t, ∀ l : List R, (∀ a ∈ l, a ∈ S) → l.length = t → l.prod * x = 0 :=
    ⟨n, fun l hl hlen => by rw [hn l hl hlen, zero_mul]⟩
  obtain ⟨m, hQm, hmin⟩ : ∃ m, (∀ l : List R, (∀ a ∈ l, a ∈ S) → l.length = m →
      l.prod * x = 0) ∧ ∀ k < m, ¬ ∀ l : List R, (∀ a ∈ l, a ∈ S) → l.length = k →
      l.prod * x = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  obtain ⟨a, ha, hax⟩ := hx
  have hm2 : 2 ≤ m := by
    by_contra hlt
    push Not at hlt
    interval_cases m
    · apply hax
      have := hQm [] (by simp) rfl
      simp only [List.prod_nil, one_mul] at this
      rw [this, mul_zero]
    · exact hax (by simpa using hQm [a] (by simpa using ha) rfl)
  have hnot := hmin (m - 1) (by omega)
  push Not at hnot
  obtain ⟨l, hl, hlen, hne⟩ := hnot
  obtain ⟨b, l', rfl⟩ : ∃ b l', l = b :: l' := by
    cases l with
    | nil => simp at hlen; omega
    | cons b l' => exact ⟨b, l', rfl⟩
  refine ⟨l', fun c hc => hl c (by simp [hc]), ⟨b, hl b (by simp), ?_⟩, fun c hc d hd => ?_⟩
  · simpa [mul_assoc] using hne
  · have := hQm (c :: d :: l') (by
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact hc
      · exact hd
      · exact hl y (by simp [hy]))
      (by simp at hlen ⊢; omega)
    simpa [mul_assoc] using this

/-- **Right depth.**  If products of `n` elements of `S` vanish and `x ≠ 0`, some
`u = x s₁ ⋯ sₜ ≠ 0` has `u S = 0`. -/
theorem exists_deep_right {S : Set R} {n : ℕ}
    (hn : ∀ l : List R, (∀ a ∈ l, a ∈ S) → l.length = n → l.prod = 0) {x : R} (hx : x ≠ 0) :
    ∃ l : List R, (∀ a ∈ l, a ∈ S) ∧ x * l.prod ≠ 0 ∧ ∀ a ∈ S, x * l.prod * a = 0 := by
  classical
  have hex : ∃ t, ∀ l : List R, (∀ a ∈ l, a ∈ S) → l.length = t → x * l.prod = 0 :=
    ⟨n, fun l hl hlen => by rw [hn l hl hlen, mul_zero]⟩
  obtain ⟨m, hQm, hmin⟩ : ∃ m, (∀ l : List R, (∀ a ∈ l, a ∈ S) → l.length = m →
      x * l.prod = 0) ∧ ∀ k < m, ¬ ∀ l : List R, (∀ a ∈ l, a ∈ S) → l.length = k →
      x * l.prod = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hm1 : 1 ≤ m := by
    by_contra hlt
    push Not at hlt
    have h0 : m = 0 := by omega
    subst h0
    exact hx (by simpa using hQm [] (by simp) rfl)
  have hnot := hmin (m - 1) (by omega)
  push Not at hnot
  obtain ⟨l, hl, hlen, hne⟩ := hnot
  refine ⟨l, hl, hne, fun a ha => ?_⟩
  have := hQm (l ++ [a]) (by
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hl y hy
    · exact ha) (by simp; omega)
  simpa [mul_assoc] using this

/-! ### Local idempotents -/

/-- **Left local atom**: if `e` is local and `r e ∉ J` then `t r e = e` for some `t`. -/
theorem exists_mul_eq_left {e r : R} (he : IsLocalIdempotent e) (hr : r * e ∉ J) :
    ∃ t : R, t * (r * e) = e := by
  have hei := he.isIdempotentElem
  obtain ⟨s, hs⟩ := ContKasch.exists_sub_mem_of_not_mem he hr
  set a := e * (e - s * (r * e)) * e with ha
  have haJ : a ∈ J := Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hs)
  have hea : e * a = a := by rw [ha, ← mul_assoc, ← mul_assoc, hei.eq]
  have hae : a * e = a := by rw [ha, mul_assoc, hei.eq]
  obtain ⟨b, -, -, -, hb⟩ := exists_corner_inv_sub_of_mem_jacobson hei hea hae haJ
  have hsub : e - a = e * s * (r * e) := by
    have h1 : (r * e) * e = r * e := by rw [mul_assoc, hei.eq]
    rw [ha, show e * (e - s * (r * e)) * e = e * e * e - e * s * ((r * e) * e) by noncomm_ring,
      h1, hei.eq, hei.eq]
    abel
  refine ⟨b * (e * s), ?_⟩
  calc b * (e * s) * (r * e) = b * (e * s * (r * e)) := by noncomm_ring
    _ = e := by rw [← hsub, hb]

/-- **Right local atom**: if `e` is local and `e r ∉ J` then `e r t = e` for some `t`. -/
theorem exists_mul_eq_right {e r : R} (he : IsLocalIdempotent e) (hr : e * r ∉ J) :
    ∃ t : R, e * r * t = e := by
  obtain ⟨t, ht⟩ := exists_mul_eq_left (R := Rᵐᵒᵖ) (KaschCS.isLocalIdempotent_op he)
    (r := MulOpposite.op r) (by
      rw [← MulOpposite.op_mul, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]; exact hr)
  refine ⟨t.unop, ?_⟩
  have := congrArg MulOpposite.unop ht
  simpa [mul_assoc] using this

/-- A local idempotent is primitive. -/
theorem isPrimitive {e : R} (he : IsLocalIdempotent e) : TauCeti.IsPrimitiveIdempotent e := by
  refine ⟨he.isIdempotentElem, he.ne_zero, fun {e₁ e₂} h₁ h₂ h₁₂ h₂₁ hsum => ?_⟩
  have he1 : e * e₁ = e₁ := by rw [← hsum, add_mul, h₁.eq, h₂₁, add_zero]
  have he1' : e₁ * e = e₁ := by rw [← hsum, mul_add, h₁.eq, h₁₂, add_zero]
  by_cases h0 : e₁ = 0
  · exact Or.inl h0
  · right
    have := ContKasch.eq_of_isIdempotentElem he h₁ he1 he1' h0
    rw [this] at hsum
    simpa using hsum

/-! ### Semiprimary rings -/

section Semiprimary

variable [IsSemiprimaryRing R]

/-- In a semiprimary ring every left-regular element is a unit (DCC on principal left ideals). -/
theorem P_83_left : P_83.left R := by
  intro x hreg
  have h20 : P_20 R := ‹IsSemiprimaryRing R›
  have : IsSemiprimaryRing Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_20).mp h20
  obtain ⟨n, y, -, hn⟩ :=
    (IsSemiprimaryRing.isLeftPerfectRing (R := Rᵐᵒᵖ)).exists_pow_eq_pow_succ_mul (MulOpposite.op x)
  have hn' : x ^ n = y.unop * x ^ (n + 1) := by
    have := congrArg MulOpposite.unop hn
    simpa [← MulOpposite.op_pow] using this
  have hcancel : ∀ k (z : R), z * x ^ k = 0 → z = 0 := by
    intro k
    induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
      intro z hz
      exact ih z (hreg _ (by rw [mul_assoc, ← pow_succ, hz]))
  have h1 : y.unop * x = 1 := by
    have : (1 - y.unop * x) * x ^ n = 0 := by
      rw [sub_mul, one_mul, mul_assoc, ← pow_succ', ← hn', sub_self]
    exact (sub_eq_zero.mp (hcancel n _ this)).symm
  have h2 : x * y.unop = 1 := by
    have : (x * y.unop - 1) * x = 0 := by
      rw [sub_mul, mul_assoc, h1, mul_one, one_mul, sub_self]
    exact sub_eq_zero.mp (hreg _ this)
  exact ⟨⟨x, y.unop, h2, h1⟩, rfl⟩

/-- In a semiprimary ring every nonzero left ideal contains a simple one. -/
theorem exists_simple (L : Ideal R) (hL : L ≠ ⊥) :
    ∃ N : Ideal R, N ≤ L ∧ N ≠ ⊥ ∧ IsSimpleModule R ↥N := by
  obtain ⟨n, hn⟩ := exists_nil (R := R)
  obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  obtain ⟨u, huL, hu0, hJu⟩ : ∃ u ∈ L, u ≠ 0 ∧ ∀ j ∈ J, j * u = 0 := by
    by_cases h : ∃ a ∈ (J : Set R), a * x ≠ 0
    · obtain ⟨l, -, ⟨a, ha, hau⟩, hS⟩ := exists_deep_left (S := (J : Set R)) hn h
      refine ⟨a * (l.prod * x), L.mul_mem_left _ (L.mul_mem_left _ hxL), hau, fun j hj => ?_⟩
      exact hS j hj a ha
    · push Not at h
      exact ⟨x, hxL, hx0, h⟩
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsSemiprimaryRing.isSemisimpleRing
  have hbot : (Ring.jacobson R) • (Ideal.span {u} : Ideal R) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    refine Submodule.smul_induction_on hz (fun j hj y hy => ?_) (fun a b ha hb => by
      rw [ha, hb, add_zero])
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [smul_eq_mul, ← mul_assoc]
    exact hJu _ (Ideal.mul_mem_right _ _ hj)
  obtain ⟨N, hN, hN0, hNs⟩ := NakayamaKasch.exists_isSimpleModule_le_of_jacobson_smul_eq_bot
    (N := (Ideal.span {u} : Ideal R)) (by simpa [Ideal.span_singleton_eq_bot] using hu0) hbot
  exact ⟨N, hN.trans ((Ideal.span_singleton_le_iff_mem _).2 huL), hN0, hNs⟩

theorem P_81_left (hIN : P_106.left R) : P_81.left R := by
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsSemiprimaryRing.isSemisimpleRing
  have hart : IsArtinianRing (R ⧸ Ring.jacobson R) := inferInstance
  exact NakayamaKasch.p81_left_of_annSplit (IkedaNakayama.isAnnSplitRing_of_p106_left hIN)
    (orthogonallyFinite_of_isArtinianRing_quotient hart) P_83_left exists_simple

theorem exists_idempotents :
    ∃ (n : ℕ) (ε : Fin n → R), CompleteOrthogonalIdempotents ε ∧ ∀ i, IsLocalIdempotent (ε i) :=
  DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25
    (KaschACCP.P_25_of_isSemiperfectRing IsSemiprimaryRing.isSemiperfectRing)

end Semiprimary

/-- `R f` is uniform for a local `f` in a left quasi-continuous ring. -/
theorem uniform (hann : IsAnnSplitRing R) {f x y : R} (hf : IsLocalIdempotent f)
    (hx : x * f = x) (hy : y * f = y) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ a b : R, a * x = b * y ∧ a * x ≠ 0 := by
  have hle : ∀ z : R, z * f = z → (Ideal.span {z} : Ideal R) ≤ Ideal.span {f} := fun z hz =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton'.2 ⟨z, hz⟩)
  have h := QuasiContinuousSemiperfect.not_disjoint_of_isPrimitiveIdempotent hann (isPrimitive hf)
    (hle x hx) (hle y hy) (by simpa [Ideal.span_singleton_eq_bot] using hx0)
    (by simpa [Ideal.span_singleton_eq_bot] using hy0)
  rw [Submodule.disjoint_def] at h
  push Not at h
  obtain ⟨z, hzx, hzy, hz0⟩ := h
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hzx
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hzy
  exact ⟨a, b, hb.symm, hz0⟩

/-! ### The pair `R y`, `R (y + v)` breaks left IN -/

/-- In a left IN ring, let `g` be local, `y = g y`, `v = g v` with
`yR ∩ vR = 0` and `v ∉ R y`, and let `z ∈ r(v)` with `y z ≠ 0` and `J y z = 0`.  Then the pair
`R y`, `R (y + v)` breaks the IN condition: `z ∈ r(Ry ∩ R(y+v)) ∖ (r(y) + r(y+v))`. -/
theorem lemmaG (hIN : P_106.left R) {g y v z : R} (hg : IsLocalIdempotent g) (hy : g * y = y)
    (hv : g * v = v) (hdisj : ∀ s s' : R, y * s = v * s' → y * s = 0)
    (hnot : ∀ t : R, v ≠ t * y) (hz : v * z = 0) (hyz : y * z ≠ 0)
    (hJ : ∀ j ∈ J, j * (y * z) = 0) : False := by
  have hgyv : g * (y + v) = y + v := by rw [mul_add, hy, hv]
  have hmem : ∀ x ∈ Ideal.span {y} ⊓ Ideal.span {y + v}, x * z = 0 := by
    rintro x ⟨hx1, hx2⟩
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hx1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hx2
    by_cases hrg : r * g ∈ J
    · calc s * y * z = r * (g * (y + v)) * z := by rw [hgyv, hr]
        _ = (r * g) * (y * z) + (r * g) * (v * z) := by noncomm_ring
        _ = 0 := by rw [hz, mul_zero, add_zero, hJ _ hrg]
    · exfalso
      obtain ⟨t, ht⟩ := exists_mul_eq_left hg hrg
      apply hnot (t * s - 1)
      have : y + v = t * (s * y) := by
        calc y + v = t * (r * g) * (y + v) := by rw [ht, hgyv]
          _ = t * (r * (g * (y + v))) := by noncomm_ring
          _ = t * (s * y) := by rw [hgyv, hr]
      calc v = (y + v) - y := by abel
        _ = (t * s - 1) * y := by rw [this]; noncomm_ring
  obtain ⟨b, c, hb, hc, hbc⟩ := (hIN (Ideal.span {y}) (Ideal.span {y + v}) z).mp hmem
  have hyb : y * b = 0 := hb y (Ideal.mem_span_singleton_self y)
  have hyc : (y + v) * c = 0 := hc _ (Ideal.mem_span_singleton_self _)
  have hyz' : y * z = y * c := by rw [hbc, mul_add, hyb, zero_add]
  have hvc : y * c = v * (-c) := by
    rw [mul_neg, eq_neg_iff_add_eq_zero, ← add_mul, hyc]
  exact hyz (by rw [hyz', hdisj c (-c) hvc])

/-! ### The two cases of `soc_right_le_soc_left` -/

section Cases

variable [IsSemiprimaryRing R]

/-- **Case `f ≠ e`**: `w ∈ c^{m+1} R` for every `m`, impossible as `c` is nilpotent. -/
theorem false_of_ne (hIN : P_106.left R) {e f w c v : R} (he : IsLocalIdempotent e)
    (hf : IsLocalIdempotent f) (hfe : f * e = 0) (hw : e * w = w)
    (hwf : w * f = w) (hwJ : ∀ j ∈ J, w * j = 0) (hw0 : w ≠ 0) (hc : c ∈ J) (hce : e * c = c)
    (hce' : c * e = c) (hv : c * w = v) (hv0 : v ≠ 0) (hJv : ∀ j ∈ J, j * v = 0) : False := by
  obtain ⟨n, hn⟩ := exists_nil (R := R)
  have hcn : c ^ n = 0 := by
    have := hn (List.replicate n c) (fun a ha => by rw [List.eq_of_mem_replicate ha]; exact hc)
      (by simp)
    rwa [List.prod_replicate] at this
  have hpe : ∀ m, e * c ^ (m + 1) = c ^ (m + 1) ∧ c ^ (m + 1) * e = c ^ (m + 1) := by
    intro m
    refine ⟨by rw [pow_succ', ← mul_assoc, hce], by rw [pow_succ, mul_assoc, hce']⟩
  have hwe : w * e = 0 := by rw [← hwf, mul_assoc, hfe, mul_zero]
  have step : ∀ m, (∃ t, e * t = t ∧ t * f = t ∧ c ^ (m + 1) * t = v) →
      (∃ t', w = c ^ (m + 1) * t') ∧ ∃ t, e * t = t ∧ t * f = t ∧ c ^ (m + 2) * t = v := by
    rintro m ⟨t, het, htf, hct⟩
    have hex : ∃ s s' : R, c ^ (m + 1) * s = w * s' ∧ c ^ (m + 1) * s ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine lemmaG hIN he (hpe m).1 hw hcon (fun t' h => hw0 ?_) ?_ (by rw [hct]; exact hv0)
        (by rw [hct]; exact hJv)
      · rw [← hwe, h, mul_assoc, (hpe m).2]
      · rw [← het, ← mul_assoc, hwe, zero_mul]
    obtain ⟨s, s', hss, hs0⟩ := hex
    have hfs : f * s' ∉ J := fun h => hs0 (by rw [hss, ← hwf, mul_assoc, hwJ _ h])
    obtain ⟨q, hq⟩ := exists_mul_eq_right hf hfs
    have hwq : w = c ^ (m + 1) * (s * q) := by
      rw [← mul_assoc, hss, mul_assoc, ← hwf, mul_assoc w f, ← mul_assoc f, hq]
    refine ⟨⟨s * q, hwq⟩, e * (s * q) * f, by rw [← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq],
      by rw [mul_assoc, hf.isIdempotentElem.eq], ?_⟩
    calc c ^ (m + 2) * (e * (s * q) * f) = c * ((c ^ (m + 1) * e) * (s * q)) * f := by
          rw [pow_succ']; noncomm_ring
      _ = v := by rw [(hpe m).2, ← hwq, mul_assoc, hwf, hv]
  have hall : ∀ m, ∃ t, e * t = t ∧ t * f = t ∧ c ^ (m + 1) * t = v := by
    intro m
    induction m with
    | zero => exact ⟨w, hw, hwf, by rw [zero_add, pow_one, hv]⟩
    | succ m ih => exact (step m ih).2
  obtain ⟨⟨t', ht'⟩, -⟩ := step n (hall n)
  exact hw0 (by rw [ht', pow_succ, hcn, zero_mul, zero_mul])

/-- **Case `f = e`**: the argument inside the corner `eRe`, run through `lemmaG`. -/
theorem false_of_eq (hIN : P_106.left R) {e w c v : R} (he : IsLocalIdempotent e)
    (hw : e * w = w) (hwe : w * e = w) (hwJ : ∀ j ∈ J, w * j = 0) (hc : c ∈ J) (hce : e * c = c)
    (hce' : c * e = c) (hv : c * w = v) (hv0 : v ≠ 0) (hJv : ∀ j ∈ J, j * v = 0) : False := by
  classical
  have hann := IkedaNakayama.isAnnSplitRing_of_p106_left hIN
  have hei := he.isIdempotentElem
  set S : Set R := {p | p ∈ J ∧ e * p = p ∧ p * e = p} with hS
  have hSprod : ∀ l : List R, (∀ a ∈ l, a ∈ S) → l ≠ [] →
      e * l.prod = l.prod ∧ l.prod * e = l.prod := by
    intro l hl hl0
    induction l with
    | nil => exact absurd rfl hl0
    | cons a l ih =>
      have ha := hl a (by simp)
      refine ⟨by rw [List.prod_cons, ← mul_assoc, ha.2.1], ?_⟩
      by_cases hl' : l = []
      · subst hl'; simpa using ha.2.2
      · rw [List.prod_cons, mul_assoc, (ih (fun b hb => hl b (by simp [hb])) hl').2]
  obtain ⟨n, hn⟩ := exists_nil (R := R)
  have hex : ∃ t, ∀ l : List R, (∀ a ∈ l, a ∈ S) → l.length = t → l.prod = 0 :=
    ⟨n, fun l hl hlen => hn l (fun a ha => (hl a ha).1) hlen⟩
  obtain ⟨m, hQm, hmin⟩ : ∃ m, (∀ l : List R, (∀ a ∈ l, a ∈ S) → l.length = m → l.prod = 0) ∧
      ∀ k < m, ¬ ∀ l : List R, (∀ a ∈ l, a ∈ S) → l.length = k → l.prod = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hcS : c ∈ S := ⟨hc, hce, hce'⟩
  have hc0 : c ≠ 0 := fun h => hv0 (by rw [← hv, h, zero_mul])
  have hm2 : 2 ≤ m := by
    by_contra hlt
    push Not at hlt
    interval_cases m
    · apply hv0
      have h1 : (1 : R) = 0 := by simpa using hQm [] (by simp) rfl
      rw [← one_mul v, h1, zero_mul]
    · exact hc0 (by simpa using hQm [c] (by simpa using hcS) rfl)
  have hnot := hmin (m - 1) (by omega)
  push Not at hnot
  obtain ⟨l, hl, hlen, hne⟩ := hnot
  have hl0 : l ≠ [] := by rintro rfl; simp at hlen; omega
  set l' := l.dropLast with hl'
  set z := l.getLast hl0 with hz
  have hll : l = l' ++ [z] := (List.dropLast_append_getLast hl0).symm
  have hzS : z ∈ S := hl z (List.getLast_mem hl0)
  have hl'S : ∀ a ∈ l', a ∈ S := fun a ha => hl a (List.mem_of_mem_dropLast ha)
  have hl'len : l'.length = m - 2 := by rw [hl', List.length_dropLast, hlen]; omega
  set y := e * l'.prod * e with hy
  have hey : e * y = y := by rw [hy, ← mul_assoc, ← mul_assoc, hei.eq]
  have hye : y * e = y := by rw [hy, mul_assoc, hei.eq]
  have hyz : y * z = l.prod := by
    rw [hy, mul_assoc, hzS.2.1, (hSprod l hl hl0).1.symm, hll, List.prod_append,
      List.prod_singleton, ← mul_assoc]
  have hyz0 : y * z ≠ 0 := by rw [hyz]; exact hne
  -- the three vanishing products
  have hA : ∀ p ∈ S, p * (y * z) = 0 := fun p hp => by
    rw [hyz, ← List.prod_cons]
    exact hQm _ (fun a ha => by
      simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exacts [hp, hl a ha])
      (by simp; omega)
  have hB : ∀ p ∈ S, ∀ q ∈ S, p * (q * y) = 0 := fun p hp q hq => by
    have : (p :: q :: l').prod = 0 := hQm _ (fun a ha => by
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | ha; exacts [hp, hq, hl'S a ha]) (by simp; omega)
    rw [hy, show p * (q * (e * l'.prod * e)) = p * ((q * e) * l'.prod) * e by noncomm_ring,
      hq.2.2]
    simp only [List.prod_cons] at this
    rw [this, zero_mul]
  have hC : ∀ p ∈ S, ∀ q ∈ S, p * y * q = 0 := fun p hp q hq => by
    have : (p :: (l' ++ [q])).prod = 0 := hQm _ (fun a ha => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | ha | rfl; exacts [hp, hl'S a ha, hq]) (by simp; omega)
    rw [hy, show p * (e * l'.prod * e) * q = (p * e) * l'.prod * (e * q) by noncomm_ring,
      hp.2.2, hq.2.1]
    simpa [mul_assoc, List.prod_append] using this
  have hve : e * v = v := by rw [← hv, ← mul_assoc, hce]
  have hv_e : v * e = v := by rw [← hv, mul_assoc, hwe]
  have hsv : ∀ b : R, b * v ≠ 0 → ∃ t : R, t * (b * v) = v := by
    intro b hb
    have hbe : b * e ∉ J := fun h => hb (by rw [← hve, ← mul_assoc, hJv _ h])
    obtain ⟨t, ht⟩ := exists_mul_eq_left he hbe
    refine ⟨t, ?_⟩
    conv_lhs => rw [← hve]
    rw [show t * (b * (e * v)) = (t * (b * e)) * v by noncomm_ring, ht, hve]
  refine lemmaG hIN he hey hw (fun s s' hss => ?_) (fun t ht => ?_) (hwJ z hzS.1) hyz0
    (fun j hj => ?_)
  · -- `yR ∩ wR = 0`
    by_contra hs0
    have hes : e * s' ∉ J := fun h => hs0 (by rw [hss, ← hwe, mul_assoc, hwJ _ h])
    obtain ⟨q, hq⟩ := exists_mul_eq_right he hes
    have hw2 : w = y * (s * q) := by
      calc w = w * e := hwe.symm
        _ = w * (e * s' * q) := by rw [hq]
        _ = (w * e) * s' * q := by noncomm_ring
        _ = y * (s * q) := by rw [hwe, ← hss, mul_assoc]
    set p := e * (s * q) * e with hp
    have hw3 : w = y * p := by
      calc w = w * e := hwe.symm
        _ = y * (s * q) * e := by rw [← hw2]
        _ = (y * e) * (s * q) * e := by rw [hye]
        _ = y * p := by rw [hp]; noncomm_ring
    have hep : e * p = p := by rw [hp, ← mul_assoc, ← mul_assoc, hei.eq]
    have hpe : p * e = p := by rw [hp, mul_assoc, hei.eq]
    by_cases hpJ : p ∈ J
    · exact hv0 (by rw [← hv, hw3, ← mul_assoc, hC c hcS p ⟨hpJ, hep, hpe⟩])
    · rcases he.mem_jacobson_or_isUnit p hep hpe with h | ⟨b', -, -, hpb, -⟩
      · exact hpJ h
      · apply hyz0
        calc y * z = y * p * b' * z := by rw [mul_assoc y p, hpb, hye]
          _ = w * (b' * z) := by rw [← hw3, mul_assoc]
          _ = 0 := hwJ _ (Ideal.mul_mem_left _ _ hzS.1)
  · -- `w ∉ R y`
    set p := e * t * e with hp
    have hw4 : w = p * y := by
      calc w = e * w := hw.symm
        _ = e * t * y := by rw [ht, mul_assoc]
        _ = e * t * (e * y) := by rw [hey]
        _ = p * y := by rw [hp]; noncomm_ring
    have hep : e * p = p := by rw [hp, ← mul_assoc, ← mul_assoc, hei.eq]
    have hpe : p * e = p := by rw [hp, mul_assoc, hei.eq]
    by_cases hpJ : p ∈ J
    · exact hv0 (by rw [← hv, hw4, hB c hcS p ⟨hpJ, hep, hpe⟩])
    · rcases he.mem_jacobson_or_isUnit p hep hpe with h | ⟨b', -, -, -, hbp⟩
      · exact hpJ h
      · apply hyz0
        calc y * z = b' * p * y * z := by rw [hbp, hey]
          _ = b' * (w * z) := by rw [mul_assoc b' p, ← hw4, mul_assoc]
          _ = 0 := by rw [hwJ z hzS.1, mul_zero]
  · -- `J y z = 0`
    by_contra hx0
    have hxe : j * (y * z) * e = j * (y * z) := by
      rw [mul_assoc, hyz, (hSprod l hl hl0).2]
    obtain ⟨a, b, hab, hax⟩ := uniform hann he hxe hv_e hx0 hv0
    obtain ⟨t, ht⟩ := hsv b (by rwa [← hab])
    set p := e * (t * a * j) * e with hp
    have hpS : p ∈ S := ⟨Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
        (Ideal.mul_mem_left _ _ hj)), by rw [hp, ← mul_assoc, ← mul_assoc, hei.eq],
      by rw [hp, mul_assoc, hei.eq]⟩
    apply hv0
    calc v = e * (t * (a * (j * (y * z)))) := by rw [hab, ht, hve]
      _ = e * (t * a * j) * (e * y * z) := by rw [hey]; noncomm_ring
      _ = p * (y * z) := by rw [hp]; noncomm_ring
      _ = 0 := hA p hpS

/-- **`Soc(R_R) ⊆ Soc(_R R)`** for a semiprimary left IN ring: `x J = 0 ⟹ J x = 0`. -/
theorem soc_right_le_soc_left (hIN : P_106.left R) {x : R} (hx : ∀ j ∈ J, x * j = 0) :
    ∀ j ∈ J, j * x = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, hj0, hj0x⟩ := hcon
  have hann := IkedaNakayama.isAnnSplitRing_of_p106_left hIN
  have hK := P_81_left hIN
  -- Step a: a component `w = e x f` with `w J = 0`, `J w ≠ 0`
  set u := x with hu
  set j1 := j0 with hj1d
  have hj1 : j1 ∈ J := hj0
  have hj1u : j1 * u ≠ 0 := hj0x
  obtain ⟨N, ε, hε, hεl⟩ := exists_idempotents (R := R)
  obtain ⟨a, b, hab⟩ : ∃ a b, j1 * (ε a * u * ε b) ≠ 0 := by
    by_contra h
    push Not at h
    apply hj1u
    have h1 : ∑ i, ε i = 1 := hε.complete
    calc j1 * u = j1 * ((∑ a, ε a) * u * (∑ b, ε b)) := by rw [h1, one_mul, mul_one]
      _ = ∑ a, ∑ b, j1 * (ε a * u * ε b) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => h a b
  set e := ε a with he_def
  set f := ε b with hf_def
  have he := hεl a
  have hf := hεl b
  have hei := he.isIdempotentElem
  have hfi := hf.isIdempotentElem
  set w := e * u * f with hw_def
  have hw : e * w = w := by rw [hw_def, ← mul_assoc, ← mul_assoc, hei.eq]
  have hwf : w * f = w := by rw [hw_def, mul_assoc, hfi.eq]
  have hwJ : ∀ j ∈ J, w * j = 0 := fun j hj => by
    have : u * (f * j) = 0 := hx _ (Ideal.mul_mem_left _ _ hj)
    rw [hw_def, mul_assoc, mul_assoc, this, mul_zero]
  have hw0 : w ≠ 0 := fun h => hab (by rw [h, mul_zero])
  -- Step b: a Kasch element `k` of type `e`
  have hm := NakayamaKasch.isMaximal_topKernel_of_isLocalIdempotent he
  obtain ⟨k, hk0, hkm⟩ := DartLean.KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch hK hm
  have hJk : ∀ j ∈ J, j * k = 0 := fun j hj =>
    hkm j (mem_topKernel.2 (Ideal.mul_mem_right _ _ hj))
  have hek : e * k = k := by
    have h1 := hkm (1 - e) (mem_topKernel.2 (by
      rw [sub_mul, one_mul, hei.eq, sub_self]; exact Submodule.zero_mem _))
    rw [sub_mul, one_mul, sub_eq_zero] at h1
    exact h1.symm
  have hlk : ∀ r : R, r * w = 0 → r * k = 0 := by
    intro r hr
    by_cases hre : r * e ∈ J
    · exact hkm r (mem_topKernel.2 hre)
    · exfalso
      obtain ⟨t, ht⟩ := exists_mul_eq_left he hre
      apply hw0
      calc w = t * (r * e) * w := by rw [ht, hw]
        _ = t * (r * (e * w)) := by noncomm_ring
        _ = 0 := by rw [hw, hr, mul_zero]
  -- Step c: relative injectivity puts `k` in `R f'`, `f'` the sum of the `ε i` of type `f`
  set T : Finset (Fin N) := Finset.univ.filter (fun i => ∃ r, f * r * ε i ∉ J) with hT
  set f' : R := ∑ i ∈ T, ε i with hf'
  have hf'i : IsIdempotentElem f' := hε.toOrthogonalIdempotents.isIdempotentElem_sum
  have hbT : b ∈ T := by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, by rw [mul_one, hfi.eq]; exact hf.not_mem_jacobson⟩
  have hff' : f * f' = f := hε.toOrthogonalIdempotents.mul_sum_of_mem hbT
  have h1f' : 1 - f' = ∑ i ∈ Finset.univ.filter (fun i => ¬ ∃ r, f * r * ε i ∉ J), ε i := by
    rw [← hε.complete, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => ∃ r, f * r * ε i ∉ J), hf', add_sub_cancel_left]
  have hfc : ∀ c : R, f * c * (1 - f') ∈ J := by
    intro c
    rw [h1f', Finset.mul_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hi
    exact hi c
  set φ := LinearMap.toSpanSingleton R R w with hφ
  set ψ := LinearMap.toSpanSingleton R R k with hψ
  have hker : LinearMap.ker φ ≤ LinearMap.ker ψ := fun r hr => by
    simpa [φ, ψ, smul_eq_mul] using hlk r (by simpa [φ, smul_eq_mul] using hr)
  set h0 : LinearMap.range φ →ₗ[R] R :=
    (LinearMap.ker φ).liftQ ψ hker ∘ₗ (φ.quotKerEquivRange.symm : _ →ₗ[R] _) with hh0
  have hval : ∀ r, h0 ⟨φ r, LinearMap.mem_range_self φ r⟩ = ψ r := by
    intro r
    change (LinearMap.ker φ).liftQ ψ hker (φ.quotKerEquivRange.symm ⟨φ r, _⟩) = ψ r
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  set Φ : LinearMap.range φ →ₗ[R] R := LinearMap.mulRight R (1 - f') ∘ₗ h0 with hΦ
  have hXe : ∀ y ∈ LinearMap.range φ, y * f' = y := by
    rintro _ ⟨r, rfl⟩
    simp only [φ, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [mul_assoc, ← hwf, mul_assoc w f, hff']
  have hΦ0 : ∀ y : LinearMap.range φ, (Φ y : R) * f' = 0 := fun y => by
    simp only [Φ, LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [mul_assoc, sub_mul, one_mul, hf'i.eq, sub_self, mul_zero]
  obtain ⟨c, hc⟩ := IkedaNakayama.exists_mul_eq_of_annSplit hann hf'i hXe Φ hΦ0
  have hk1 : k * (1 - f') = w * c := by
    have := hc ⟨φ 1, LinearMap.mem_range_self φ 1⟩
    simp only [Φ, LinearMap.comp_apply, LinearMap.mulRight_apply, hval] at this
    simpa [φ, ψ] using this
  have hkf : k * (1 - f') = 0 := by
    calc k * (1 - f') = k * (1 - f') * (1 - f') := by rw [mul_assoc, hf'i.one_sub.eq]
      _ = w * c * (1 - f') := by rw [hk1]
      _ = w * (f * c * (1 - f')) := by
          conv_lhs => rw [← hwf]
          noncomm_ring
      _ = 0 := hwJ _ (hfc c)
  have hk' : k = ∑ i ∈ T, k * ε i := by
    rw [← Finset.mul_sum, ← hf']
    calc k = k * f' + k * (1 - f') := by rw [mul_sub, mul_one]; abel
      _ = k * f' := by rw [hkf, add_zero]
  obtain ⟨i, hiT, hki⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hk' ▸ hk0)
  -- Step d: transport `k ε i` into `R f`
  obtain ⟨r, hr⟩ : ∃ r, f * r * ε i ∉ J := by
    simpa [hT] using hiT
  obtain ⟨a', b', -, ha'f, -, -, hab'⟩ := ContKasch.exists_retract (hεl i) hfi hr
  set v := k * ε i * a' with hv_def
  have hv0 : v ≠ 0 := fun h => hki (by
    calc k * ε i = (k * ε i) * (a' * b') := by rw [hab', mul_assoc, (hε.idem i).eq]
      _ = v * b' := by rw [hv_def]; noncomm_ring
      _ = 0 := by rw [h, zero_mul])
  have hvf : v * f = v := by rw [hv_def, mul_assoc, ha'f]
  have hJv : ∀ j ∈ J, j * v = 0 := fun j hj => by
    rw [hv_def, ← mul_assoc, ← mul_assoc, hJk j hj, zero_mul, zero_mul]
  have hev : e * v = v := by rw [hv_def, ← mul_assoc, ← mul_assoc, hek]
  -- Step e: `v ∈ J w`, so `v = c₀ w` with `c₀ ∈ e J e`
  have hj1w : (j1 * w) * f = j1 * w := by rw [mul_assoc, hwf]
  obtain ⟨a2, b2, hab2, ha2⟩ := uniform hann hf hvf hj1w hv0 hab
  have ha2e : a2 * e ∉ J := fun h => ha2 (by rw [← hev, ← mul_assoc, hJv _ h])
  obtain ⟨t2, ht2⟩ := exists_mul_eq_left he ha2e
  have ht2v : t2 * (a2 * v) = v := by
    conv_lhs => rw [← hev]
    rw [show t2 * (a2 * (e * v)) = (t2 * (a2 * e)) * v by noncomm_ring, ht2, hev]
  set c0 := e * (t2 * b2 * j1) * e with hc0
  have hc0J : c0 ∈ J := Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
    (Ideal.mul_mem_left _ _ hj1))
  have hc0e : e * c0 = c0 := by rw [hc0, ← mul_assoc, ← mul_assoc, hei.eq]
  have hc0e' : c0 * e = c0 := by rw [hc0, mul_assoc, hei.eq]
  have hc0w : c0 * w = v := by
    calc c0 * w = e * (t2 * (b2 * (j1 * (e * w)))) := by rw [hc0]; noncomm_ring
      _ = v := by rw [hw, ← hab2, ht2v, hev]
  -- Step f: the two cases
  by_cases hab0 : a = b
  · have hfe : f = e := by rw [hf_def, he_def, hab0]
    have hwe : w * e = w := by rw [← hfe]; exact hwf
    exact false_of_eq hIN he hw hwe hwJ hc0J hc0e hc0e' hc0w hv0 hJv
  · have hfe : f * e = 0 := hε.ortho (Ne.symm hab0)
    exact false_of_ne hIN he hf hfe hw hwf hwJ hw0 hc0J hc0e hc0e' hc0w hv0 hJv

/-- **A semiprimary left IN ring is left dual**: `l(r(T)) = T` for every left ideal `T`. -/
theorem P_91_left (hIN : P_106.left R) : P_91.left R := by
  classical
  intro T
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hx => ?_, fun hx y hy => hy x hx⟩
  by_contra hxT
  obtain ⟨n, hn⟩ := exists_nil (R := R)
  -- `x₁ = l.prod * x ∉ T` with `J x₁ ⊆ T`
  have hex : ∃ t, ∀ l : List R, (∀ a ∈ l, a ∈ J) → l.length = t → l.prod * x ∈ T :=
    ⟨n, fun l hl hlen => by rw [hn l hl hlen, zero_mul]; exact T.zero_mem⟩
  obtain ⟨m, hQm, hmin⟩ : ∃ m, (∀ l : List R, (∀ a ∈ l, a ∈ J) → l.length = m →
      l.prod * x ∈ T) ∧ ∀ k < m, ¬ ∀ l : List R, (∀ a ∈ l, a ∈ J) → l.length = k →
      l.prod * x ∈ T :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hm1 : 1 ≤ m := by
    by_contra hlt
    push Not at hlt
    have h0 : m = 0 := by omega
    subst h0
    exact hxT (by simpa using hQm [] (by simp) rfl)
  have hnot := hmin (m - 1) (by omega)
  push Not at hnot
  obtain ⟨l, hl, hlen, hlT⟩ := hnot
  set x₁ := l.prod * x with hx₁
  have hJx₁ : ∀ j ∈ J, j * x₁ ∈ T := fun j hj => by
    have := hQm (j :: l) (fun a ha => by
      simp only [List.mem_cons] at ha; rcases ha with rfl | ha; exacts [hj, hl a ha])
      (by simp; omega)
    simpa [mul_assoc] using this
  -- a local component `x₂ = e x₁ ∉ T`
  obtain ⟨N, ε, hε, hεl⟩ := exists_idempotents (R := R)
  obtain ⟨i, hi⟩ : ∃ i, ε i * x₁ ∉ T := by
    by_contra h
    push Not at h
    apply hlT
    rw [← one_mul x₁, ← hε.complete, Finset.sum_mul]
    exact Submodule.sum_mem _ fun i _ => h i
  set e := ε i with he_def
  have he := hεl i
  set x₂ := e * x₁ with hx₂
  have hex₂ : e * x₂ = x₂ := by rw [hx₂, ← mul_assoc, he.isIdempotentElem.eq]
  have hlr : ∀ y : R, (∀ b ∈ T, b * y = 0) → x₂ * y = 0 := fun y hy => by
    rw [hx₂, hx₁, mul_assoc, mul_assoc, hx y hy, mul_zero, mul_zero]
  have hTcap : ∀ z ∈ T ⊓ Ideal.span {x₂}, ∃ j ∈ J, z = j * x₂ := by
    rintro z ⟨hzT, hzx⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hzx
    by_cases hre : r * e ∈ J
    · exact ⟨r * e, hre, by rw [mul_assoc, hex₂]⟩
    · exfalso
      obtain ⟨t, ht⟩ := exists_mul_eq_left he hre
      apply hi
      have : x₂ = t * (r * x₂) := by
        calc x₂ = t * (r * e) * x₂ := by rw [ht, hex₂]
          _ = t * (r * (e * x₂)) := by noncomm_ring
          _ = t * (r * x₂) := by rw [hex₂]
      rw [this]
      exact T.mul_mem_left _ hzT
  have hkey : ∀ y : R, (∀ j ∈ J, j * x₂ * y = 0) → x₂ * y = 0 := by
    intro y hy
    obtain ⟨b, c, hb, hc, rfl⟩ := (hIN T (Ideal.span {x₂}) y).mp fun z hz => by
      obtain ⟨j, hj, rfl⟩ := hTcap z hz
      exact hy j hj
    rw [mul_add, hlr b hb, hc x₂ (Ideal.mem_span_singleton_self _), add_zero]
  have hx₂0 : x₂ ≠ 0 := fun h => hi (by rw [h]; exact T.zero_mem)
  obtain ⟨l₂, -, hne, hzero⟩ := exists_deep_right (S := (J : Set R)) hn hx₂0
  have hsoc := soc_right_le_soc_left hIN (x := x₂ * l₂.prod) hzero
  exact hne (hkey l₂.prod fun j hj => by rw [mul_assoc, hsoc j hj])

end Cases

end SemiprimaryINDual

end DartLean
