module

public import DartLean.Slop.FPF.FPFSemiprimeOre
public import DartLean.Slop.CSContinuous.RegularFlatEpiCS
public import DartLean.Slop.Injectivity.IkedaNakayamaNoetherian
public import DartLean.Slop.RingTheorems.T_620
public import DartLean.Slop.RingProperties.P_110.Meta

@[expose] public section

/-! # Left Rickart left FPF rings are CS on both sides (T_101015, T_101023)

Let `B` be left Rickart (`P_72.left`) and left FPF (`P_79.left`), and `Q = Qˡ_max(B)`.

* `B` is left nonsingular (`T_61`), hence semiprime (`T_609`: left FPF ∧ left nonsingular ⟺ left
  FPF ∧ semiprime), so Burgess 1984 Thm 1.3 applies: every `q ∈ Q` has a right denominator
  `t ∈ B` that is a unit of `Q` (`exists_unit_denom`, from
  `FPFSemiprimeOre.exists_isRightDenom_mul_eq_one` and Dedekind-finiteness of `Q`).
* **Left CS** (`isCSRing_of_P_72_left_of_P_79_left`).  Every left ideal `N` is essential in
  `Qe ∩ B` for an idempotent `e ∈ Q` (`isCSRing_of_corner`, the essentiality half of Faith–Page
  3.13C, valid over any left nonsingular ring), and `Qe ∩ B = l_B(c)` with `c = (1 - e) t ∈ B`
  for a unit denominator `t` of `1 - e`, a summand by left Rickart.
* **Right CS** (`isCSRing_op_of_P_72_left_of_P_79_left`).  `B` is Baer (left CS + left
  nonsingular, `T_620`).  For a right ideal `K`, `r_B(l_B(K)) = gB` is a summand containing
  `K`.  If `0 ≠ y ∈ gB` with `yB ∩ K = 0`, then in `Q` the right ideals `KQ` and `yQ` meet in `0`
  (clear denominators with unit denominators), `Q` is right self-injective
  (`FPFQuot.P_80_right_and_P_79_right_maxLeftQuotientRing`), so the right Ikeda–Nakayama
  identity gives `h ∈ Q` with `hK = 0` and `hy = y`; a dense left ideal clears `h` into `B`
  (`exists_sep`), producing `x ∈ l_B(K)` with `xy ≠ 0`, against `y ∈ r_B(l_B(K))`.
-/

universe u

namespace DartLean

namespace FPFRickartCS

open MaxLeftQuotientRing FlatEpi MulOpposite

variable {B : Type u} [Ring B]

local notation "Q" => MaxLeftQuotientRing B

/-- **Burgess 1984, Thm 1.3, with two-sided units**: over a semiprime left FPF ring every
`q ∈ Qˡ_max(B)` has a right denominator `t ∈ B` that is a unit of `Q`. -/
theorem exists_unit_denom (hsp : P_11 B) (hfpf : P_79.{u}.left B) (q : Q) :
    ∃ t : B, ∃ v : Q, v * ofRing t = 1 ∧ ofRing t * v = 1 ∧
      ∃ c : B, q * ofRing t = ofRing c := by
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  obtain ⟨t, ⟨c, hc⟩, v, hv⟩ := FPFSemiprimeOre.exists_isRightDenom_mul_eq_one hsp hfpf q
  have : IsDedekindFiniteMonoid Q := FPFRegular.isDedekindFiniteMonoid
    (FPFQuot.P_79_left_maxLeftQuotientRing hns hfpf) (isVonNeumannRegular hns) (injective hns)
  exact ⟨t, v, hv, mul_eq_one_symm hv, c, hc⟩

/-- **Faith–Page 3.13C, essentiality half** (mirrored), for any left nonsingular ring: if every
left ideal `Qe ∩ B` (`e = e² ∈ Q`) is a direct summand of `B`, then `B` is left CS. -/
theorem isCSRing_of_corner (hns : IsLeftNonsingular B)
    (hc : ∀ e : Q, IsIdempotentElem e → ∃ K : Ideal B, IsCompl (corner e) K) :
    IsCSRing B := by
  classical
  have hcsQ : IsCSRing Q := isCSRing_of_injective (injective hns)
  intro N
  set N' : Ideal Q := Ideal.span (ofRing '' (N : Set B))
  obtain ⟨e, he, hess⟩ := exists_idem_isEssentialIn hcsQ N'
  obtain ⟨K, hK⟩ := hc e he
  refine ⟨corner e, ⟨K, hK⟩, fun n hn => ?_, fun L hL hL0 => ?_⟩
  · exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).1 (hess.1 (Ideal.subset_span ⟨n, hn, rfl⟩))
  · obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
    have hye : ofRing y ∈ (Ideal.span {e} : Ideal Q) :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self he).2 (hL hyL)
    have hy0' : ofRing y ≠ 0 := fun h => hy0 (ofRing_injective (by rw [h, map_zero]))
    have hspan : (Ideal.span {ofRing y} : Ideal Q) ≤ Ideal.span {e} :=
      Ideal.span_le.2 (by simpa using hye)
    have hne : (Ideal.span {ofRing y} : Ideal Q) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hy0'
    obtain ⟨w, ⟨hwN, hwy⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess.2 _ hspan hne)
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.1 hwy
    obtain ⟨k, f, g, hfg⟩ := Submodule.mem_span_set'.1 hwN
    obtain ⟨D, hD, hDq⟩ := exists_dense_mul_mem_fin (Fin.cons p f : Fin (k + 1) → Q)
    obtain ⟨d, hd, hdw⟩ : ∃ d ∈ D, ofRing d * (p * ofRing y) ≠ 0 := by
      by_contra h
      push Not at h
      exact hw0 (eq_zero_of_forall_ofRing_mul_eq_zero hD h)
    obtain ⟨b₀, hb₀⟩ := hDq d hd 0
    simp only [Fin.cons_zero] at hb₀
    choose c hc using fun i : Fin k => hDq d hd i.succ
    simp only [Fin.cons_succ] at hc
    choose n hnN hn using fun i : Fin k => (g i).property
    have hval : b₀ * y = ∑ i, c i * n i := ofRing_injective (by
      rw [map_mul, ← hb₀, mul_assoc, ← hfg, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, ← mul_assoc, hc i, ← hn i, map_mul])
    rw [Ne, Submodule.eq_bot_iff]
    push Not
    refine ⟨b₀ * y, ⟨?_, L.smul_mem b₀ hyL⟩, fun h => hdw ?_⟩
    · rw [hval]; exact N.sum_mem fun i _ => N.mul_mem_left _ (hnN i)
    · rw [← mul_assoc, hb₀, ← map_mul, h, map_zero]

/-- In a semiprime left FPF, left Rickart ring, `Qe ∩ B` is a left annihilator `l_B(c)`, hence a
direct summand. -/
theorem exists_isCompl_corner (hsp : P_11 B) (hfpf : P_79.{u}.left B) (h72 : P_72.left B)
    (e : Q) : ∃ K : Ideal B, IsCompl (corner e) K := by
  obtain ⟨t, v, -, htv, c, hc⟩ := exists_unit_denom hsp hfpf (1 - e)
  obtain ⟨p, hp⟩ := h72 c
  have hker : corner e = LinearMap.ker (LinearMap.mulRight B c) := by
    ext b
    rw [mem_corner, LinearMap.mem_ker, LinearMap.mulRight_apply]
    constructor
    · intro h
      apply ofRing_injective
      rw [map_mul, ← hc, ← mul_assoc, mul_sub, mul_one, h, sub_self, zero_mul, map_zero]
    · intro h
      have h1 : ofRing b * (1 - e) = 0 :=
        calc ofRing b * (1 - e) = ofRing b * (1 - e) * (ofRing t * v) := by rw [htv, mul_one]
          _ = ofRing (b * c) * v := by rw [← mul_assoc, mul_assoc (ofRing b), hc, ← map_mul]
          _ = 0 := by rw [h, map_zero, zero_mul]
      rw [mul_sub, mul_one, sub_eq_zero] at h1
      exact h1.symm
  exact ⟨p, hker ▸ hp⟩

/-- **T_101015, left-handed core**: a left Rickart, left FPF ring is left CS. -/
theorem isCSRing_of_P_72_left_of_P_79_left (h72 : P_72.left B) (hfpf : P_79.{u}.left B) :
    IsCSRing B := by
  have hns : P_73.left B := T_61 h72
  have hsp : P_11 B := P_11_of_P_79_left_of_P_73_left hfpf hns
  exact isCSRing_of_corner hns fun e _ => exists_isCompl_corner hsp hfpf h72 e

/-- An element of `Q` "lies in `KQ`" (`K = {k | op k ∈ N}` a right ideal of `B`), witnessed
against any further element `u` by a common unit denominator. -/
def InExt (N : Ideal Bᵐᵒᵖ) (q : Q) : Prop :=
  ∀ u : Q, ∃ t : B, (∃ v : Q, v * ofRing t = 1 ∧ ofRing t * v = 1) ∧
    (∃ c : B, u * ofRing t = ofRing c) ∧ ∃ k : B, op k ∈ N ∧ q * ofRing t = ofRing k

theorem inExt_ofRing (hsp : P_11 B) (hfpf : P_79.{u}.left B) {N : Ideal Bᵐᵒᵖ} {k : B}
    (hk : op k ∈ N) : InExt N (ofRing k) := fun u => by
  obtain ⟨t, v, hvt, htv, c, hc⟩ := exists_unit_denom hsp hfpf u
  refine ⟨t, ⟨v, hvt, htv⟩, ⟨c, hc⟩, k * t, ?_, by rw [map_mul]⟩
  rw [op_mul]; exact N.smul_mem _ hk

theorem inExt_zero (hsp : P_11 B) (hfpf : P_79.{u}.left B) (N : Ideal Bᵐᵒᵖ) :
    InExt N (0 : Q) := by
  simpa using inExt_ofRing hsp hfpf (N := N) (k := 0) (by simp)

theorem inExt_add {N : Ideal Bᵐᵒᵖ} {q₁ q₂ : Q} (h₁ : InExt N q₁) (h₂ : InExt N q₂) :
    InExt N (q₁ + q₂) := fun u => by
  obtain ⟨t₁, ⟨v₁, hv₁, ht₁⟩, ⟨c₁, hc₁⟩, k₁, hk₁, hq₁⟩ := h₁ u
  obtain ⟨t₂, hunit, ⟨c₂, hc₂⟩, k₂, hk₂, hq₂⟩ := h₂ v₁
  refine ⟨t₂, hunit, ⟨c₁ * c₂, ?_⟩, k₁ * c₂ + k₂, ?_, ?_⟩
  · rw [map_mul, ← hc₁, ← hc₂, mul_assoc, ← mul_assoc (ofRing t₁), ht₁, one_mul]
  · rw [op_add, op_mul]; exact N.add_mem (N.smul_mem _ hk₁) hk₂
  · rw [map_add, map_mul, ← hq₁, ← hc₂, add_mul, hq₂, mul_assoc, ← mul_assoc (ofRing t₁), ht₁,
      one_mul]

theorem inExt_mul (hsp : P_11 B) (hfpf : P_79.{u}.left B) {N : Ideal Bᵐᵒᵖ} {q : Q}
    (h : InExt N q) (w : Q) : InExt N (q * w) := fun u => by
  obtain ⟨t₁, ⟨v₁, hv₁, ht₁⟩, -, k₁, hk₁, hq₁⟩ := h u
  obtain ⟨t', v', hv', ht', c', hc'⟩ := exists_unit_denom hsp hfpf u
  obtain ⟨t'', v'', hv'', ht'', c'', hc''⟩ :=
    exists_unit_denom hsp hfpf (v₁ * w * ofRing t')
  refine ⟨t' * t'', ⟨v'' * v', ?_, ?_⟩, ⟨c' * t'', ?_⟩, k₁ * c'', ?_, ?_⟩
  · rw [map_mul, mul_assoc, ← mul_assoc v', hv', one_mul, hv'']
  · rw [map_mul, mul_assoc, ← mul_assoc (ofRing t''), ht'', one_mul, ht']
  · rw [map_mul, map_mul, ← mul_assoc, hc']
  · rw [op_mul]; exact N.smul_mem _ hk₁
  · rw [map_mul, map_mul, ← hq₁, ← hc'']
    simp only [mul_assoc]
    rw [← mul_assoc (ofRing t₁) v₁, ht₁, one_mul]

/-- The right ideal `KQ` of `Q`, as a left ideal of `Qᵐᵒᵖ`. -/
def extIdeal (hsp : P_11 B) (hfpf : P_79.{u}.left B) (N : Ideal Bᵐᵒᵖ) : Ideal Qᵐᵒᵖ where
  carrier := {x | InExt N x.unop}
  zero_mem' := inExt_zero hsp hfpf N
  add_mem' := fun ha hb => inExt_add ha hb
  smul_mem' := fun s _ hx => by
    change InExt N (unop (s * _))
    rw [unop_mul]
    exact inExt_mul hsp hfpf hx _

/-- **Separation** (right Ikeda–Nakayama in `Q`, cleared into `B`): over a semiprime left FPF
ring, if `y ≠ 0` and `yB ∩ K = 0` for a right ideal `K`, some `x ∈ l_B(K)` has `x y ≠ 0`. -/
theorem exists_sep (hsp : P_11 B) (hfpf : P_79.{u}.left B) (N : Ideal Bᵐᵒᵖ) {y : B}
    (hy0 : y ≠ 0) (hdisj : ∀ r : B, op (y * r) ∈ N → y * r = 0) :
    ∃ x : B, (∀ k, op k ∈ N → x * k = 0) ∧ x * y ≠ 0 := by
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  have hinj : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ :=
    (FPFQuot.P_80_right_and_P_79_right_maxLeftQuotientRing hns hfpf).1
  set A := extIdeal hsp hfpf N
  set C : Ideal Qᵐᵒᵖ := Ideal.span {op (ofRing y)}
  have hAC : ∀ x ∈ A ⊓ C, x * 1 = 0 := by
    rintro x ⟨hxA, hxC⟩
    rw [mul_one]
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hxC
    obtain ⟨t, ⟨v, -, htv⟩, ⟨c, hc⟩, k, hk, hq⟩ := hxA (unop a)
    have hq' : unop (a * op (ofRing y)) * ofRing t = ofRing (y * c) := by
      rw [unop_mul, unop_op, mul_assoc, hc, map_mul]
    have hkc : k = y * c := ofRing_injective (hq.symm.trans hq')
    rw [hkc] at hk
    have h0 : unop (a * op (ofRing y)) * ofRing t = 0 := by
      rw [hq', hdisj c hk, map_zero]
    apply unop_injective
    calc unop (a * op (ofRing y)) = unop (a * op (ofRing y)) * (ofRing t * v) := by
          rw [htv, mul_one]
      _ = 0 := by rw [← mul_assoc, h0, zero_mul]
  obtain ⟨b, c, hb, hc, hbc⟩ := (P_106_left_of_injective hinj A C 1).1 hAC
  set h : Q := unop b
  have hK : ∀ k, op k ∈ N → h * ofRing k = 0 := fun k hk => by
    have := hb (op (ofRing k)) (inExt_ofRing hsp hfpf hk)
    simpa [h] using congrArg unop this
  have hy : h * ofRing y = ofRing y := by
    have h1 := congrArg unop (hc (op (ofRing y)) (Ideal.subset_span rfl))
    have h2 := congrArg unop hbc
    simp only [unop_mul, unop_op, unop_zero] at h1
    simp only [unop_one, unop_add] at h2
    have h3 : (unop b + unop c) * ofRing y = ofRing y := by rw [← h2, one_mul]
    rwa [add_mul, h1, add_zero] at h3
  obtain ⟨D, hD, hDq⟩ := exists_dense_mul_mem h
  obtain ⟨d, hd, hdy⟩ : ∃ d ∈ D, d * y ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hy0 (IsDenseLeftIdeal.eq_zero_of_forall_mul_eq_zero hD hno)
  obtain ⟨x, hx⟩ := hDq d hd
  refine ⟨x, fun k hk => ofRing_injective ?_, fun h0 => hdy (ofRing_injective ?_)⟩
  · rw [map_mul, ← hx, mul_assoc, hK k hk, mul_zero, map_zero]
  · rw [map_mul, ← hy, ← mul_assoc, hx, ← map_mul, h0, map_zero]

/-- **T_101023, left-handed core**: a left Rickart, left FPF ring is right CS. -/
theorem isCSRing_op_of_P_72_left_of_P_79_left (h72 : P_72.left B) (hfpf : P_79.{u}.left B) :
    IsCSRing Bᵐᵒᵖ := by
  have hns : P_73.left B := T_61 h72
  have hsp : P_11 B := P_11_of_P_79_left_of_P_73_left hfpf hns
  have h7 : P_7 B := P_7_of_P_110_left_of_P_73_left
    (P_110_of_isCSRing (isCSRing_of_P_72_left_of_P_79_left h72 hfpf)) hns
  have h7op : P_7 Bᵐᵒᵖ := P_7.symmetric h7
  intro N
  set X : Set Bᵐᵒᵖ := {z | ∀ n ∈ N, n * z = 0}
  obtain ⟨D', hD'⟩ := h7op X
  refine ⟨leftAnnihilator X, ⟨D', hD'⟩, fun n hn z hz => hz n hn, fun L hL hL0 hNL => ?_⟩
  obtain ⟨y', hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  have hy0' : unop y' ≠ 0 := fun h => hy0 (unop_injective (by rw [h, unop_zero]))
  obtain ⟨x, hxK, hxy⟩ := exists_sep hsp hfpf N hy0' fun r hr => by
    have hmem : op (unop y' * r) ∈ N ⊓ L := ⟨hr, by
      rw [op_mul, op_unop]; exact L.smul_mem (op r) hyL⟩
    rw [hNL] at hmem
    exact op_injective (by rw [(Submodule.mem_bot _).1 hmem, op_zero])
  have hxX : op x ∈ X := fun n hn => unop_injective (by
    rw [unop_mul, unop_op, unop_zero, hxK (unop n) (by rwa [op_unop])])
  have := congrArg unop (hL hyL (op x) hxX)
  rw [unop_mul, unop_op, unop_zero] at this
  exact hxy this

end FPFRickartCS

end DartLean
