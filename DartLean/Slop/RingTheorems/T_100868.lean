module

public import DartLean.Slop.RingTheorems.T_100868.NonsingularFIIN
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.CSContinuous.CSHalving
public import DartLean.Slop.RingTheorems.T_158

@[expose] public section

universe u

namespace DartLean

/-! # `T_100868` — nonsingular (L) ∧ quasi-continuous (L) ⟹ Ikeda–Nakayama (L)

**Sides.**  All three properties are formalized left-handedly: `P_73` is `Z(_R R) = 0`, `P_109` is
"every left ideal is essential in a summand, and `Re ⊕ Rf` is a summand when `Re ∩ Rf = 0`", and
`P_106` is `r(B ∩ C) = r(B) + r(C)` for left ideals `B, C`.

**Citation.**  None: this project's own proof.  A search of the held Ikeda–Nakayama literature
(C. Camillo, W. K. Nicholson, M. F. Yousif, *Ikeda–Nakayama rings*, J. Algebra 226 (2000)
1001–1010) found no such statement.  The converse, IN ⟹ quasi-continuous, is DaRT's `LOG_158`
(CNY 2000, Thm 5), so for a nonsingular ring IN and quasi-continuity coincide (`T_100868_iff`).

**Proof.**  Let `B, C` be left ideals and `(B ∩ C) a = 0`.
1. By CS, `B ≤ₑ R e₁`, `C ≤ₑ R e₂`, `B ∩ C ≤ₑ R g` with `e₁, e₂, g` idempotent.  Nonsingularity
   transports annihilators along essential extensions (`NonsingularFIIN.mul_eq_zero_of_isEssentialIn`),
   so `g a = 0`; applied to `1 - e` it also shows that an essential extension of a submodule of `R e`
   stays inside `R e` (`DartLean.le_span_of_isEssentialIn`).  Hence `R g ≤ R eᵢ` and
   `R e₁ ∩ R e₂ ≤ R g` (as `B ∩ C ≤ₑ R e₁ ∩ R e₂`).
2. `hᵢ = eᵢ (1 - g)` are idempotents with `R eᵢ = R g + R hᵢ`, `g hᵢ = hᵢ g = 0`, and
   `R h₁ ∩ R h₂ = 0` (an element of both lies in `R e₁ ∩ R e₂ ≤ R g` and is killed by `g`).  By C3,
   `R h₁ ⊕ R h₂ = R h` is a summand; `R g ∩ R h = 0`, so by C3 again `R = R g ⊕ R h₁ ⊕ R h₂ ⊕ C`.
3. Write `1 = u + v + w + k` along this decomposition.  Uniqueness of components gives `e₂ v = 0`
   (as `e₂ ∈ R g ⊕ R h₂`) and `e₁ w = e₁ k = 0` (as `e₁ ∈ R g ⊕ R h₁`), and `u a = u g a = 0`.  So
   `a = (w + k) a + v a` with `e₁ (w + k) a = 0` and `e₂ v a = 0`; as `B ≤ R e₁`, `C ≤ R e₂`, this
   is the required splitting `a ∈ r(B) + r(C)`.

**Strengthening.**  None found: replacing quasi-continuous by CS, or left by right nonsingular,
gives ring-table counterexamples (Baer CS rings that are not IN). -/

variable {R : Type u} [Ring R]

namespace NonsingularQCIN

open NonsingularFIIN

/-- **The idempotent core of the proof.**  Under C3, if `R g ≤ R e₁ ∩ R e₂` and
`R e₁ ∩ R e₂ ≤ R g`, then every `a` with `g a = 0` splits as `b + c` with `e₁ b = 0 = e₂ c`. -/
theorem split_of_idempotents
    (hc3 : ∀ e f : R, IsIdempotentElem e → IsIdempotentElem f →
      Ideal.span {e} ⊓ Ideal.span {f} = (⊥ : Ideal R) →
      ∃ p : Submodule R R, IsCompl (Ideal.span {e} ⊔ Ideal.span {f}) p)
    {g e₁ e₂ : R} (hg : IsIdempotentElem g) (he₁ : IsIdempotentElem e₁)
    (he₂ : IsIdempotentElem e₂) (hge₁ : g * e₁ = g) (hge₂ : g * e₂ = g)
    (hint : ∀ x : R, x * e₁ = x → x * e₂ = x → x * g = x) {a : R} (ha : g * a = 0) :
    ∃ b c : R, e₁ * b = 0 ∧ e₂ * c = 0 ∧ a = b + c := by
  have memS : ∀ {e x : R}, IsIdempotentElem e → (x ∈ Ideal.span {e} ↔ x * e = x) :=
    fun he => TauCeti.mem_span_singleton_iff_mul_eq_self he
  -- the idempotents `hᵢ = eᵢ (1 - g)`
  have hgg : g * g = g := hg.eq
  have aux : ∀ {e : R}, IsIdempotentElem e → g * e = g →
      IsIdempotentElem (e * (1 - g)) ∧ e * (1 - g) * g = 0 ∧ e * (1 - g) * e = e * (1 - g) ∧
        e = e * g + e * (1 - g) := by
    intro e he hge
    have hee : e * e = e := he.eq
    refine ⟨?_, ?_, ?_, by noncomm_ring⟩
    · change e * (1 - g) * (e * (1 - g)) = e * (1 - g)
      calc e * (1 - g) * (e * (1 - g)) = (e * e - e * (g * e)) * (1 - g) := by noncomm_ring
        _ = (e - e * g) * (1 - g) := by rw [hee, hge]
        _ = e * (1 - g) - e * (g - g * g) := by noncomm_ring
        _ = e * (1 - g) := by rw [hgg, sub_self, mul_zero, sub_zero]
    · calc e * (1 - g) * g = e * (g - g * g) := by noncomm_ring
        _ = 0 := by rw [hgg, sub_self, mul_zero]
    · calc e * (1 - g) * e = e * e - e * (g * e) := by noncomm_ring
        _ = e * (1 - g) := by rw [hee, hge]; noncomm_ring
  obtain ⟨hh₁, hh₁g, hh₁e, he₁dec⟩ := aux he₁ hge₁
  obtain ⟨hh₂, hh₂g, hh₂e, he₂dec⟩ := aux he₂ hge₂
  set h₁ := e₁ * (1 - g) with hh₁def
  set h₂ := e₂ * (1 - g) with hh₂def
  set X : Ideal R := Ideal.span {h₁}
  set Y : Ideal R := Ideal.span {h₂}
  set G : Ideal R := Ideal.span {g}
  -- `R h₁ ∩ R h₂ = 0`
  have hXY : X ⊓ Y = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx₁, hx₂⟩
    have hx₁' : x * h₁ = x := (memS hh₁).mp hx₁
    have hx₂' : x * h₂ = x := (memS hh₂).mp hx₂
    have hxg : x * g = x := hint x (by rw [← hx₁', mul_assoc, hh₁e])
      (by rw [← hx₂', mul_assoc, hh₂e])
    rw [Submodule.mem_bot, ← hxg, ← hx₁', mul_assoc, hh₁g, mul_zero]
  obtain ⟨p, hp⟩ := hc3 h₁ h₂ hh₁ hh₂ hXY
  obtain ⟨h, hh, hXYh⟩ := exists_isIdempotentElem_span_eq_of_isCompl hp
  -- `R g ∩ R h = 0`
  have hGH : G ⊓ Ideal.span {h} = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxg, hxh⟩
    rw [← hXYh] at hxh
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hxh
    have hxg' := (memS hg).mp hxg
    rw [Submodule.mem_bot, ← hxg', add_mul, ← (memS hh₁).mp hs, ← (memS hh₂).mp ht, mul_assoc,
      hh₁g, mul_assoc, hh₂g, mul_zero, mul_zero, add_zero]
  obtain ⟨Cc, hCc⟩ := hc3 g h hg hh hGH
  -- uniqueness of components in `R = R g ⊕ R h₁ ⊕ R h₂ ⊕ Cc`
  have uniq : ∀ s₁ s₂ s₃ s₄ : R, s₁ ∈ G → s₂ ∈ X → s₃ ∈ Y → s₄ ∈ Cc →
      s₁ + s₂ + s₃ + s₄ = 0 → s₂ = 0 ∧ s₃ = 0 ∧ s₄ = 0 := by
    intro s₁ s₂ s₃ s₄ h₁m h₂m h₃m h₄m hsum
    have h23 : s₂ + s₃ ∈ Ideal.span {h} := hXYh ▸ Submodule.add_mem_sup h₂m h₃m
    have hs₄ : s₄ = 0 := by
      refine (Submodule.disjoint_def.mp hCc.disjoint) (-s₄) ?_ (Cc.neg_mem h₄m) |> neg_eq_zero.mp
      rw [show -s₄ = s₁ + (s₂ + s₃) by
        rw [neg_eq_iff_add_eq_zero, ← hsum]; abel]
      exact Submodule.add_mem_sup h₁m h23
    rw [hs₄, add_zero] at hsum
    have hs₁ : s₁ = 0 := by
      have hmem : s₁ ∈ G ⊓ Ideal.span {h} := ⟨h₁m, by
        rw [show s₁ = -(s₂ + s₃) by rw [eq_neg_iff_add_eq_zero, ← hsum]; abel]
        exact (Ideal.span {h}).neg_mem h23⟩
      rwa [hGH, Submodule.mem_bot] at hmem
    rw [hs₁, zero_add] at hsum
    have hs₂ : s₂ = 0 := by
      have hmem : s₂ ∈ X ⊓ Y := ⟨h₂m, by
        rw [show s₂ = -s₃ by rw [eq_neg_iff_add_eq_zero, hsum]]
        exact Y.neg_mem h₃m⟩
      rwa [hXY, Submodule.mem_bot] at hmem
    exact ⟨hs₂, by rw [hs₂, zero_add] at hsum; exact hsum, hs₄⟩
  -- decompose `1`
  have h1 : (1 : R) ∈ (G ⊔ Ideal.span {h}) ⊔ Cc := by rw [hCc.sup_eq_top]; trivial
  obtain ⟨q, hq, k, hk, hqk⟩ := Submodule.mem_sup.mp h1
  obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hq
  rw [← hXYh] at hy
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
  have hgmem : g ∈ G := Ideal.mem_span_singleton_self g
  -- `e₂ v = 0`
  have he₂v : e₂ * v = 0 := by
    refine (uniq (e₂ * u - e₂ * g) (e₂ * v) (e₂ * w - h₂) (e₂ * k)
      (G.sub_mem (G.mul_mem_left _ hu) (G.mul_mem_left _ hgmem)) (X.mul_mem_left _ hv)
      (Y.sub_mem (Y.mul_mem_left _ hw) (Ideal.mem_span_singleton_self h₂)) (Cc.smul_mem _ hk)
      ?_).1
    have : e₂ * (u + (v + w) + k) = e₂ * g + h₂ := by rw [hqk, mul_one, ← he₂dec]
    rw [← sub_eq_zero] at this
    rw [← this]; noncomm_ring
  -- `e₁ w = 0` and `e₁ k = 0`
  have he₁wk : e₁ * w = 0 ∧ e₁ * k = 0 := by
    have := (uniq (e₁ * u - e₁ * g) (e₁ * v - h₁) (e₁ * w) (e₁ * k)
      (G.sub_mem (G.mul_mem_left _ hu) (G.mul_mem_left _ hgmem))
      (X.sub_mem (X.mul_mem_left _ hv) (Ideal.mem_span_singleton_self h₁)) (Y.mul_mem_left _ hw)
      (Cc.smul_mem _ hk) ?_).2
    · exact this
    have : e₁ * (u + (v + w) + k) = e₁ * g + h₁ := by rw [hqk, mul_one, ← he₁dec]
    rw [← sub_eq_zero] at this
    rw [← this]; noncomm_ring
  have hua : u * a = 0 := by rw [← (memS hg).mp hu, mul_assoc, ha, mul_zero]
  refine ⟨(w + k) * a, v * a, ?_, by rw [← mul_assoc, he₂v, zero_mul], ?_⟩
  · rw [← mul_assoc, mul_add, he₁wk.1, he₁wk.2, add_zero, zero_mul]
  · calc a = (u + (v + w) + k) * a := by rw [hqk, one_mul]
      _ = u * a + ((w + k) * a + v * a) := by noncomm_ring
      _ = (w + k) * a + v * a := by rw [hua, zero_add]

end NonsingularQCIN

open NonsingularFIIN NonsingularQCIN in
/-- **T_100868** (`2:73 ∧ 2:109 ⟹ 2:106`): *left nonsingular ∧ left quasi-continuous ⟹ left
Ikeda–Nakayama.* -/
@[dart_ring_theorem]
theorem T_100868 : P_73.left R ∧ P_109.left R → P_106.left R := by
  rintro ⟨hns, hcs, hc3⟩ B C a
  refine ⟨fun ha => ?_, ?_⟩
  · obtain ⟨e₁, he₁, hB⟩ := DartLean.exists_idem_isEssentialIn hcs B
    obtain ⟨e₂, he₂, hC⟩ := DartLean.exists_idem_isEssentialIn hcs C
    obtain ⟨g, hg, hBC⟩ := DartLean.exists_idem_isEssentialIn hcs (B ⊓ C)
    have memS : ∀ {e x : R}, IsIdempotentElem e → (x ∈ Ideal.span {e} ↔ x * e = x) :=
      fun he => TauCeti.mem_span_singleton_iff_mul_eq_self he
    have hga : g * a = 0 :=
      mul_eq_zero_of_isEssentialIn hns hBC ha g (Ideal.mem_span_singleton_self g)
    have hge : ∀ {e : R}, IsIdempotentElem e → B ⊓ C ≤ Ideal.span {e} → g * e = g :=
      fun he hle => (memS he).mp
        (DartLean.le_span_of_isEssentialIn hns hBC he hle (Ideal.mem_span_singleton_self g))
    have hint : ∀ x : R, x * e₁ = x → x * e₂ = x → x * g = x := fun x hx₁ hx₂ =>
      (memS hg).mp (DartLean.le_span_of_isEssentialIn hns (isEssentialIn_inf hB hC) hg hBC.1
        ⟨(memS he₁).mpr hx₁, (memS he₂).mpr hx₂⟩)
    obtain ⟨b, c, hb, hc, rfl⟩ := split_of_idempotents hc3 hg he₁ he₂
      (hge he₁ (inf_le_left.trans hB.1)) (hge he₂ (inf_le_right.trans hC.1)) hint hga
    refine ⟨b, c, fun x hx => ?_, fun x hx => ?_, rfl⟩
    · rw [← (memS he₁).mp (hB.1 hx), mul_assoc, hb, mul_zero]
    · rw [← (memS he₂).mp (hC.1 hx), mul_assoc, hc, mul_zero]
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

/-- Mirror of **T_100868** (`3:73 ∧ 3:109 ⟹ 3:106`). -/
theorem T_100868_right : P_73.right R ∧ P_109.right R → P_106.right R :=
  T_100868 (R := Rᵐᵒᵖ)

/-- With `LOG_158` (IN ⟹ quasi-continuous): *for a left nonsingular ring, left quasi-continuous
⟺ left Ikeda–Nakayama.* -/
theorem T_100868_iff (hns : P_73.left R) : P_109.left R ↔ P_106.left R :=
  ⟨fun h => T_100868 ⟨hns, h⟩, DartLean.T_158⟩

end DartLean
