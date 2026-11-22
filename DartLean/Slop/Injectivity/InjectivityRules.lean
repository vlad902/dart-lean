module

public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_12.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.FPF.SemiperfectSemiprimeFPF
public import DartLean.Slop.FPF.FPFMaxQuotientFPF
public import DartLean.Slop.Distributive.SerialSemiprimeNoetherian
public import DartLean.Slop.Distributive.DuoDistributiveHereditary
public import DartLean.Slop.Distributive.Arithmetical
public import DartLean.Slop.Distributive.ArithmeticalCriterion
public import DartLean.Slop.RingTheorems.T_100370
public import DartLean.Slop.RingProperties.P_105.Def

@[expose] public section

universe u

namespace DartLean

/-! # Injectivity-family rules

Shared engines for `T_100414`, `T_100417`, `T_100425`, `T_603`, `T_100428`, `T_100430`
(noncommutative part).  All statements are left-handed; the right-handed DaRT rows are obtained
at `Rᵐᵒᵖ`.

* `P_106_left_of_cover` — **IN by central pieces**: if `1 = ∑ xₗ` and for every IN-test
  `(B, C, a)` each `xₗ a` is killed by `B` or by `C`, then `R` is left Ikeda–Nakayama.
* `P_106_left_of_comm_baer` — commutative Baer ⟹ IN (T_100428).
* `P_106_left_of_serial_abelian` — left serial + Abelian ⟹ left IN (T_100430, generalized from duo).
* `P_106_left_of_reduced_baer` — reduced + Baer + finite left uniform dimension ⟹ left IN (T_100425).
* `P_108_left_of_P_12` — strongly regular ⟹ left FI-injective (T_100414).
* `P_109_left_of_duo_fpf` — left duo + left FPF ⟹ left quasi-continuous (T_100417).
* `P_85_left_of_semiperfect_fpf` — semiperfect + left FPF ⟹ finite left uniform dimension
  (T_100426, Faith–Page 2.1A).
-/

namespace InjectivityRules

variable {R : Type u} [Ring R]

/-! ### IN from a cover by central pieces -/

/-- **IN by pieces.**  If `1 = ∑_{l ∈ s} xₗ` and, whenever `a` kills `B ⊓ C` on the right, every
`xₗ a` is killed by `B` or by `C`, then `R` is left Ikeda–Nakayama. -/
theorem P_106_left_of_cover {κ : Type*} (s : Finset κ) (x : κ → R) (hsum : ∑ l ∈ s, x l = 1)
    (h : ∀ (B C : Ideal R) (a : R), (∀ y ∈ B ⊓ C, y * a = 0) → ∀ l ∈ s,
      (∀ y ∈ B, y * (x l * a) = 0) ∨ (∀ y ∈ C, y * (x l * a) = 0)) : P_106.left R := by
  classical
  intro B C a
  constructor
  · intro ha
    refine ⟨∑ l ∈ s.filter (fun l => ∀ y ∈ B, y * (x l * a) = 0), x l * a,
      ∑ l ∈ s.filter (fun l => ¬ ∀ y ∈ B, y * (x l * a) = 0), x l * a, ?_, ?_, ?_⟩
    · intro y hy
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun l hl => (Finset.mem_filter.mp hl).2 y hy
    · intro y hy
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun l hl => ?_
      obtain ⟨hls, hnot⟩ := Finset.mem_filter.mp hl
      exact ((h B C a ha l hls).resolve_left hnot) y hy
    · rw [Finset.sum_filter_add_sum_filter_not, ← Finset.sum_mul, hsum, one_mul]
  · rintro ⟨b, c, hb, hc, rfl⟩ y hy
    rw [Submodule.mem_inf] at hy
    rw [mul_add, hb y hy.1, hc y hy.2, add_zero]

/-! ### T_100428: commutative Baer rings are IN -/

/-- **T_100428 (left-handed core).**  A commutative Baer ring is Ikeda–Nakayama.

With `ann B = R e`, `ann C = R f`, and `a` killing `B ∩ C`: the element `h = a(1-e)(1-f)` kills
`B·C ⊆ B ∩ C`, so `h B ⊆ ann C = R f`, whence `h y = h y f = h f y = 0`; thus `h ∈ R e` and
`h = h e = 0`.  Then `a = a e + a (1-e) f`. -/
theorem P_106_left_of_comm_baer (hcomm : ∀ a b : R, a * b = b * a) (h7 : P_7 R) :
    P_106.left R := by
  intro B C a
  constructor
  · intro ha
    obtain ⟨e, he, hBe⟩ := (P7.isCompl_iff_eq_span _).mp (h7 (B : Set R))
    obtain ⟨f, hf, hCf⟩ := (P7.isCompl_iff_eq_span _).mp (h7 (C : Set R))
    -- membership in an idempotent-generated left ideal
    have hfix : ∀ {g z : R}, IsIdempotentElem g → z ∈ Ideal.span ({g} : Set R) → z * g = z := by
      intro g z hg hz
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      rw [mul_assoc, hg.eq]
    have heB : ∀ y ∈ B, e * y = 0 := by
      have : e ∈ leftAnnihilator (B : Set R) := hBe ▸ Ideal.mem_span_singleton_self e
      exact fun y hy => this y hy
    have hfC : ∀ y ∈ C, f * y = 0 := by
      have : f ∈ leftAnnihilator (C : Set R) := hCf ▸ Ideal.mem_span_singleton_self f
      exact fun y hy => this y hy
    set g := a * (1 - e) with hg
    -- `g (1 - f) = 0`
    have hkey : g * (1 - f) = 0 := by
      set h := g * (1 - f) with hh
      have hhf : h * f = 0 := by
        rw [hh, mul_assoc, sub_mul, one_mul, hf.eq, sub_self, mul_zero]
      have hhe : h * e = 0 := by
        rw [hh, hg, mul_assoc, mul_assoc, hcomm (1 - f) e, ← mul_assoc (1 - e), sub_mul, one_mul,
          he.eq, sub_self, zero_mul, mul_zero]
      have hyB : ∀ y ∈ B, h * y = 0 := by
        intro y hy
        have hmem : h * y ∈ leftAnnihilator (C : Set R) := by
          intro z hz
          have hyz : y * z ∈ B ⊓ C := by
            refine Submodule.mem_inf.mpr ⟨?_, C.mul_mem_left y hz⟩
            rw [hcomm]; exact B.mul_mem_left z hy
          have h0 := ha _ hyz
          calc h * y * z = (y * z) * h := by rw [mul_assoc, hcomm h]
            _ = (y * z) * a * ((1 - e) * (1 - f)) := by rw [hh, hg]; noncomm_ring
            _ = 0 := by rw [h0, zero_mul]
        rw [hCf] at hmem
        calc h * y = h * y * f := (hfix hf hmem).symm
          _ = h * f * y := by rw [mul_assoc, hcomm y f, ← mul_assoc]
          _ = 0 := by rw [hhf, zero_mul]
      have hmem : h ∈ leftAnnihilator (B : Set R) := fun y hy => hyB y hy
      rw [hBe] at hmem
      rw [← hfix he hmem, hhe]
    refine ⟨a * e, g * f, fun y hy => ?_, fun y hy => ?_, ?_⟩
    · rw [hcomm a e, ← mul_assoc, hcomm y e, heB y hy, zero_mul]
    · rw [hcomm g f, ← mul_assoc, hcomm y f, hfC y hy, zero_mul]
    · have : g = g * f + g * (1 - f) := by noncomm_ring
      rw [hkey, add_zero] at this
      rw [← this, hg]; noncomm_ring
  · rintro ⟨b, c, hb, hc, rfl⟩ y hy
    rw [Submodule.mem_inf] at hy
    rw [mul_add, hb y hy.1, hc y hy.2, add_zero]

/-! ### T_100430: serial duo rings are IN -/

/-- Idempotents of a right duo ring are central. -/
theorem idem_comm_of_right_duo (hduo : P_84.right R) {c : R} (hc : c * c = c) (r : R) :
    c * r = r * c := by
  have := DuoDistributive.idem_comm_of_duo (R := Rᵐᵒᵖ) hduo (c := MulOpposite.op c)
    (by rw [← MulOpposite.op_mul, hc]) (MulOpposite.op r)
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul] at this
  exact (MulOpposite.op_injective this).symm

/-- **T_100430, generalized (left-handed core).**  A left serial Abelian ring (all idempotents
central) is left Ikeda–Nakayama.  For the serial idempotents `xₗ` (`∑ xₗ = 1`, submodules of
`R xₗ` a chain), centrality gives `B xₗ ⊆ B ⊓ R xₗ`; comparing `B ⊓ R xₗ` with `C ⊓ R xₗ` puts
`xₗ a` in `r(B)` or `r(C)`. -/
theorem P_106_left_of_serial_abelian (h77 : P_77.left R) (h40 : P_40 R) : P_106.left R := by
  obtain ⟨κ, _, x, hsum, hid, hch⟩ := SerialSemiprimeNoeth.exists_family h77
  have hcen : ∀ l r, x l * r = r * x l := fun l r => h40 (x l) (hid l) r
  refine P_106_left_of_cover Finset.univ x hsum fun B C a ha l _ => ?_
  have hmemB : ∀ {D : Ideal R} {y : R}, y ∈ D → y * x l ∈ D ⊓ Ideal.span {x l} := by
    intro D y hy
    refine Submodule.mem_inf.mpr ⟨?_, Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩⟩
    rw [← hcen]; exact D.mul_mem_left _ hy
  rcases hch l (B ⊓ Ideal.span {x l}) (C ⊓ Ideal.span {x l}) inf_le_right inf_le_right with
    hle | hle
  · left
    intro y hy
    have h1 := hmemB hy
    have h2 := hle h1
    rw [← mul_assoc]
    exact ha _ (Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp h1).1, (Submodule.mem_inf.mp h2).1⟩)
  · right
    intro y hy
    have h1 := hmemB hy
    have h2 := hle h1
    rw [← mul_assoc]
    exact ha _ (Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp h2).1, (Submodule.mem_inf.mp h1).1⟩)

/-- One-sided duo rings are Abelian. -/
theorem P_40_of_duo (hduo : P_84.left R ∨ P_84.right R) : P_40 R := fun e he r => by
  rcases hduo with hd | hd
  · exact DuoDistributive.idem_comm_of_duo hd he.eq r
  · exact idem_comm_of_right_duo hd he.eq r

/-- **T_100430 (left-handed core).**  A left serial ring that is left or right duo is left
Ikeda–Nakayama (duo ⟹ Abelian, then `P_106_left_of_serial_abelian`). -/
theorem P_106_left_of_serial_duo (h77 : P_77.left R) (hduo : P_84.left R ∨ P_84.right R) :
    P_106.left R :=
  P_106_left_of_serial_abelian h77 (P_40_of_duo hduo)

/-! ### T_100417: duo FPF rings are quasi-continuous -/

/-- **T_100417 (left-handed core).**  A left duo, left FPF ring is left quasi-continuous.

Faith–Page 3.1A.2 (`FPFQuot.exists_one_eq_add`): for left ideals `P ⊓ Q = 0` the faithful module
`R/P × R/Q` generates, so `1 = v + w` with `v`, `w` in the spans of the right annihilators of `P`,
`Q`.  Since `P`, `Q` are two-sided (duo), those right annihilators are already left ideals, so
`R` is ann-split, hence quasi-continuous (Nicholson–Yousif 6.31, `p109_of_annSplit`). -/
theorem P_109_left_of_duo_fpf (hduo : P_84.left R) (hfpf : P_79.{u}.left R) : P_109.left R := by
  refine p109_of_annSplit fun P Q hPQ => ?_
  have hfaith : ∀ b : R, (∀ r, b * r ∈ P) → (∀ r, b * r ∈ Q) → b = 0 := by
    intro b hP hQ
    have := (Submodule.disjoint_def.mp hPQ) b (by simpa using hP 1) (by simpa using hQ 1)
    exact this
  obtain ⟨v, w, hvw, hv, hw⟩ := FPFQuot.exists_one_eq_add hfpf P Q hfaith
  have hspan : ∀ D : Ideal R, ∀ z ∈ Submodule.span R {x : R | ∀ c ∈ D, c * x = 0},
      ∀ c ∈ D, c * z = 0 := by
    intro D z hz
    have := hduo D
    induction hz using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => intro c _; rw [mul_zero]
    | add y z _ _ hy hz => intro c hc; rw [mul_add, hy c hc, hz c hc, add_zero]
    | smul r y _ hy =>
        intro c hc
        rw [smul_eq_mul, ← mul_assoc]
        exact hy _ (D.mul_mem_right r hc)
  exact ⟨v, w, hspan P v hv, hspan Q w hw, hvw.symm⟩

/-! ### T_100414: strongly regular rings are FI-injective -/

/-- **T_100414 (left-handed core).**  A strongly regular ring is left FI-injective.

`f(T) = R e` with `e` a central idempotent; pick `t₀ ∈ T` with `f t₀ = e` and an idempotent `g`
(central) with `R t₀ = R g`, so `g ∈ T` and `e = t₀ f(g) = g e`.  For `t ∈ T`,
`f t = e f t = f (e t) = f (t e g) = t e f(g)`, i.e. `f` is right multiplication by `e f(g)`. -/
theorem P_108_left_of_P_12 (h12 : P_12 R) : P_108.left R := by
  obtain ⟨hreg, hred⟩ := h12
  have := hred
  intro T f hfg
  obtain ⟨e, he, hrange⟩ := exists_isIdempotentElem_span_eq_of_fg hreg _ hfg
  have hecen : ∀ r : R, e * r = r * e := fun r => IsIdempotentElem.mul_comm_of_isReduced he r
  have heR : e ∈ LinearMap.range f := hrange ▸ Ideal.mem_span_singleton_self e
  obtain ⟨t₀, ht₀⟩ := heR
  obtain ⟨g, hg, ht₀g, hgmem, -⟩ := exists_isIdempotentElem_span_singleton_eq hreg (t₀ : R)
  have hgcen : ∀ r : R, g * r = r * g := fun r => IsIdempotentElem.mul_comm_of_isReduced hg r
  have hgT : g ∈ T := (Ideal.span_singleton_le_iff_mem T).mpr t₀.property hgmem
  set c : R := f ⟨g, hgT⟩ with hc
  -- `e = t₀ * c`
  have het : e = (t₀ : R) * c := by
    rw [← ht₀, hc, ← smul_eq_mul, ← map_smul]
    congr 1
    exact Subtype.ext (by simp [ht₀g])
  have hge : g * e = e := by
    rw [het, ← mul_assoc, hgcen, ht₀g]
  -- every value of `f` is fixed by `e`
  have hfe : ∀ t : T, f t * e = f t := fun t => by
    have hx : f t ∈ Ideal.span ({e} : Set R) := hrange ▸ LinearMap.mem_range_self f t
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hx
    rw [← hb, mul_assoc, he.eq]
  refine ⟨{ toFun := fun x => x * (e * c)
            map_add' := fun x y => add_mul x y _
            map_smul' := fun r x => by simp [smul_eq_mul, mul_assoc] }, ?_⟩
  intro t ht
  change t * (e * c) = f ⟨t, ht⟩
  have h1 : f ⟨t, ht⟩ = f ((t * e) • (⟨g, hgT⟩ : T)) := by
    rw [← hfe ⟨t, ht⟩, ← hecen, ← smul_eq_mul, ← map_smul]
    congr 1
    refine Subtype.ext ?_
    change e * t = t * e * g
    rw [mul_assoc, ← hgcen, hge, hecen]
  rw [h1, map_smul, smul_eq_mul, ← hc, mul_assoc]

/-! ### T_100425: reduced Baer rings of finite uniform dimension are IN -/

section ReducedBaer

variable [IsReduced R]

/-- In a reduced Baer ring, the block `R e` of a primitive idempotent `e` (central, since the ring
is reduced) has no zero divisors. -/
theorem block_mul_eq_zero (h7 : P_7 R) {e : R} (he : TauCeti.IsPrimitiveIdempotent e) {u v : R}
    (hu : u * e = u) (hv : v * e = v) (huv : u * v = 0) : u = 0 ∨ v = 0 := by
  by_cases hv0 : v = 0
  · exact Or.inr hv0
  left
  have hei := he.isIdempotentElem
  obtain ⟨c, hc, hLc⟩ := (P7.isCompl_iff_eq_span _).mp (h7 ({v} : Set R))
  have hcv : c * v = 0 := by
    have : c ∈ leftAnnihilator ({v} : Set R) := hLc ▸ Ideal.mem_span_singleton_self c
    exact this v rfl
  have huc : u * c = u := by
    have : u ∈ leftAnnihilator ({v} : Set R) := fun x hx => by rw [hx]; exact huv
    rw [hLc] at this
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp this
    rw [mul_assoc, hc.eq]
  have hcc : ∀ r : R, c * r = r * c := fun r => IsIdempotentElem.mul_comm_of_isReduced hc r
  have hec : ∀ r : R, e * r = r * e := fun r => IsIdempotentElem.mul_comm_of_isReduced hei r
  have h1 : IsIdempotentElem (c * e) := IsIdempotentElem.mul_of_commute (hcc e) hc hei
  have h2 : IsIdempotentElem ((1 - c) * e) :=
    IsIdempotentElem.mul_of_commute (hec (1 - c)).symm hc.one_sub hei
  have he1 : e * (1 - c) = (1 - c) * e := hec _
  have hec' : e * c = c * e := hec _
  have h12 : c * e * ((1 - c) * e) = 0 := by
    calc c * e * ((1 - c) * e) = c * (e * (1 - c)) * e := by noncomm_ring
      _ = (c - c * c) * e * e := by rw [he1]; noncomm_ring
      _ = 0 := by rw [hc.eq, sub_self, zero_mul, zero_mul]
  have h21 : (1 - c) * e * (c * e) = 0 := by
    calc (1 - c) * e * (c * e) = (1 - c) * (e * c) * e := by noncomm_ring
      _ = (c - c * c) * e * e := by rw [hec']; noncomm_ring
      _ = 0 := by rw [hc.eq, sub_self, zero_mul, zero_mul]
  rcases he.eq_zero_or_eq_zero_of_add h1 h2 h12 h21 (by noncomm_ring) with h | h
  · rw [← hu, ← huc, mul_assoc, h, mul_zero]
  · exfalso
    apply hv0
    have hece : e = c * e := by
      have : e = c * e + (1 - c) * e := by noncomm_ring
      rw [h, add_zero] at this
      exact this
    rw [← hv, ← hec, hece, hcc e, mul_assoc, hcv, mul_zero]

/-- In a reduced Baer ring of finite left uniform dimension, two nonzero left ideals inside the
block `R e` of a primitive idempotent meet (Goldie: a domain of finite uniform dimension is Ore;
Lam's family `v uⁿ` is independent when `R u ⊓ R v = 0`). -/
theorem block_span_inf_ne_bot (h7 : P_7 R) (h85 : P_85.left R) {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) {u v : R} (hu : u * e = u) (hv : v * e = v)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    Ideal.span ({u} : Set R) ⊓ Ideal.span ({v} : Set R) ≠ ⊥ := by
  intro hbot
  have hei := he.isIdempotentElem
  have hec : ∀ r : R, e * r = r * e := fun r => IsIdempotentElem.mul_comm_of_isReduced hei r
  have hz : ∀ p q : R, p * u = q * v → q * v = 0 := by
    intro p q hpq
    have : q * v ∈ Ideal.span ({u} : Set R) ⊓ Ideal.span ({v} : Set R) :=
      Submodule.mem_inf.mpr ⟨hpq ▸ Ideal.mem_span_singleton'.mpr ⟨p, rfl⟩,
        Ideal.mem_span_singleton'.mpr ⟨q, rfl⟩⟩
    rwa [hbot, Submodule.mem_bot] at this
  have hblk : ∀ n : ℕ, v * u ^ n * e = v * u ^ n := fun n => by
    rw [mul_assoc, ← (Commute.pow_right (hec u) n).eq, ← mul_assoc, hv]
  have hne : ∀ n : ℕ, v * u ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simpa using hv0
    | succ n ih =>
      intro h0
      rw [pow_succ, ← mul_assoc] at h0
      rcases block_mul_eq_zero h7 he (hblk n) hu h0 with h | h
      · exact ih h
      · exact hu0 h
  have key : ∀ m : ℕ, ∀ z : ℕ → R, (∀ j, z j ∈ Ideal.span ({v * u ^ j} : Set R)) →
      ∑ j ∈ Finset.range m, z j = 0 → ∀ j < m, z j = 0 := by
    intro m
    induction m with
    | zero => intro z _ _ j hj; omega
    | succ m ih =>
      intro z hzm hsum j hj
      choose c hc using fun j => Ideal.mem_span_singleton'.mp (hzm j)
      set z' : ℕ → R := fun k => c (k + 1) * (v * u ^ k) with hz'
      have hz'm : ∀ k, z' k ∈ Ideal.span ({v * u ^ k} : Set R) :=
        fun k => Ideal.mem_span_singleton'.mpr ⟨c (k + 1), rfl⟩
      have hzsucc : ∀ k, z (k + 1) = z' k * u := fun k => by
        rw [← hc, hz', pow_succ]; noncomm_ring
      rw [Finset.sum_range_succ'] at hsum
      simp only [hzsucc] at hsum
      rw [← Finset.sum_mul] at hsum
      set S := ∑ k ∈ Finset.range m, z' k with hS
      have hz0 : z 0 = c 0 * v := by rw [← hc 0, pow_zero, mul_one]
      have hc0 : c 0 * v = 0 := by
        refine hz (-S) (c 0) ?_
        rw [← hz0, neg_mul, neg_eq_iff_eq_neg, ← eq_neg_iff_add_eq_zero.mpr hsum]
      have hSu : S * u = 0 := by rw [hz0, hc0, add_zero] at hsum; exact hsum
      have hSe : S * e = S := by
        rw [hS, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hz', mul_assoc, hblk]
      have hS0 : S = 0 := (block_mul_eq_zero h7 he hSe hu hSu).resolve_right hu0
      rcases j with _ | k
      · rw [hz0, hc0]
      · rw [hzsucc, ih z' hz'm hS0.symm.symm k (by omega), zero_mul]
  refine h85 ⟨fun n => Ideal.span ({v * u ^ n} : Set R), fun n h0 => hne n ?_, ?_⟩
  · simpa using h0
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s z hzs hsum i hi
  classical
  obtain ⟨m, hm⟩ : ∃ m, s ⊆ Finset.range m :=
    ⟨s.sup id + 1, fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))⟩
  set z' : ℕ → R := fun j => if j ∈ s then z j else 0 with hz'
  have hz'm : ∀ j, z' j ∈ Ideal.span ({v * u ^ j} : Set R) := fun j => by
    by_cases hj : j ∈ s
    · simpa [hz', hj] using hzs j hj
    · simp [hz', hj]
  have hsum' : ∑ j ∈ Finset.range m, z' j = 0 := by
    rw [← Finset.sum_subset hm (fun j _ hjs => by simp [hz', hjs])]
    rw [← hsum]
    exact Finset.sum_congr rfl fun j hj => by simp [hz', hj]
  have := key m z' hz'm hsum' i (Finset.mem_range.mp (hm hi))
  simpa [hz', hi] using this

/-- **T_100425 (left-handed core).**  A reduced Baer ring of finite left uniform dimension is left
Ikeda–Nakayama.  Finite uniform dimension splits `1` into finitely many primitive idempotents,
central since `R` is reduced; each block `R e` is a domain (`block_mul_eq_zero`) of finite uniform
dimension, hence Ore (`block_span_inf_ne_bot`), and `P_106_left_of_cover` assembles the blocks. -/
theorem P_106_left_of_reduced_baer (h7 : P_7 R) (h85 : P_85.left R) : P_106.left R := by
  obtain ⟨l, hprim, -, -, hsum⟩ :=
    exists_splitsIntoPrimitives_one (orthogonallyFinite_of_no_infinite_iSupIndep h85)
  refine P_106_left_of_cover Finset.univ (fun i : Fin l.length => l[i])
    (by change ∑ i : Fin l.length, l[(i : ℕ)] = 1; rw [Fin.sum_univ_getElem, hsum]) ?_
  intro B C a ha i _
  set e := l[i] with hedef
  have he : TauCeti.IsPrimitiveIdempotent e := hprim e (List.getElem_mem _)
  have hei := he.isIdempotentElem
  have hec : ∀ r : R, e * r = r * e := fun r => IsIdempotentElem.mul_comm_of_isReduced hei r
  by_cases hB : ∀ y ∈ B, y * e = 0
  · left; intro y hy; rw [← mul_assoc, hB y hy, zero_mul]
  by_cases hC : ∀ y ∈ C, y * e = 0
  · right; intro y hy; rw [← mul_assoc, hC y hy, zero_mul]
  push Not at hB hC
  obtain ⟨y₁, hy₁, hy₁e⟩ := hB
  obtain ⟨y₂, hy₂, hy₂e⟩ := hC
  have hfix : ∀ y : R, y * e * e = y * e := fun y => by rw [mul_assoc, hei.eq]
  obtain ⟨z, hz, hz0⟩ := Submodule.ne_bot_iff _ |>.mp
    (block_span_inf_ne_bot h7 h85 he (hfix y₁) (hfix y₂) hy₁e hy₂e)
  obtain ⟨hzu, hzv⟩ := Submodule.mem_inf.mp hz
  obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hzu
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hzv
  have hzB : p * (y₁ * e) ∈ B := by rw [← hec]; exact B.mul_mem_left _ (B.mul_mem_left _ hy₁)
  have hzC : p * (y₁ * e) ∈ C := by rw [← hq, ← hec]; exact C.mul_mem_left _ (C.mul_mem_left _ hy₂)
  have hza := ha _ (Submodule.mem_inf.mpr ⟨hzB, hzC⟩)
  have hze : p * (y₁ * e) * e = p * (y₁ * e) := by rw [mul_assoc, hfix]
  have hea : e * a * e = e * a := by rw [mul_assoc, ← hec, ← mul_assoc, hei.eq]
  have h0 : p * (y₁ * e) * (e * a) = 0 := by rw [← mul_assoc, hze, hza]
  rcases block_mul_eq_zero h7 he hze hea h0 with h | h
  · exact absurd h hz0
  · left; intro y _; rw [h, mul_zero]

end ReducedBaer

/-! ### T_100426: semiperfect FPF rings have finite uniform dimension (Faith–Page 2.1A) -/

/-- **Faith–Page 2.1A (left-handed)**: in a left FPF ring with a complete orthogonal family of
local idempotents `εⱼ`, each `R εᵢ` is uniform.

If `I, K ⊆ R e` (`e = εᵢ`) meet in `0`, the module
`R/(I + R(1-e)) × R/(K + R(1-e)) × R f`, with `f` the sum of the `εⱼ` for which `R εⱼ ≇ R e`, is
faithful: an annihilator `r` has `r R e = 0` (it sends `R e` into `I ∩ K`), hence kills every
`εⱼ` with `R εⱼ ≅ R e`, and it kills `f`.  So it generates, and `R e` splits off one of the three
factors.  Splitting off a cyclic factor forces `I = 0` or `K = 0` (`SPFPF.mul_eq_zero_of_split`);
splitting off `R f` would make `R e ≅ R εⱼ` for some `εⱼ` in `f`, which is excluded. -/
theorem uniform_of_fpf (hFPF : P_79.{u}.left R) {n : ℕ} {ε : Fin n → R}
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ i, IsLocalIdempotent (ε i)) (i : Fin n)
    {I K : Ideal R} (hI : ∀ y ∈ I, y * ε i = y) (hK : ∀ y ∈ K, y * ε i = y)
    (hIK : ∀ y, y ∈ I → y ∈ K → y = 0) :
    (∀ y ∈ I, y = 0) ∨ (∀ y ∈ K, y = 0) := by
  classical
  set e := ε i with hedef
  have hei := (hloc i).isIdempotentElem
  set S : Finset (Fin n) := Finset.univ.filter
    (fun j => IsEmpty (↥(Ideal.span ({ε j} : Set R)) ≃ₗ[R] ↥(Ideal.span ({e} : Set R)))) with hS
  set f : R := ∑ j ∈ S, ε j with hfdef
  have hf : IsIdempotentElem f := hc.toOrthogonalIdempotents.isIdempotentElem_sum
  have hfε : ∀ j ∈ S, f * ε j = ε j := fun j hj => by
    simp [hfdef, Finset.sum_mul, hc.toOrthogonalIdempotents.mul_eq, hj]
  have hεf : ∀ j ∈ S, ε j * f = ε j := fun j hj => hc.toOrthogonalIdempotents.mul_sum_of_mem hj
  set L₁ : Ideal R := I ⊔ Ideal.span {1 - e}
  set L₂ : Ideal R := K ⊔ Ideal.span {1 - e}
  have h1 : 1 - e ∈ L₁ := Submodule.mem_sup_right (Ideal.subset_span rfl)
  have h2 : 1 - e ∈ L₂ := Submodule.mem_sup_right (Ideal.subset_span rfl)
  have hproj : ∀ {N : Ideal R}, (∀ y ∈ N, y * e = y) → ∀ z ∈ N ⊔ Ideal.span {1 - e},
      z * e ∈ N := by
    intro N hN z hz
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    rw [add_mul, hN y hy, mul_assoc, sub_mul, one_mul, hei.eq, sub_self, mul_zero, add_zero]
    exact hy
  set M := (R ⧸ L₁) × ((R ⧸ L₂) × ↥(Ideal.span ({f} : Set R)))
  have hF : FaithfulSMul R M := by
    refine ⟨fun {r₁ r₂} hr => ?_⟩
    rw [← sub_eq_zero]
    set r := r₁ - r₂
    have hz : ∀ m : M, r • m = 0 := fun m => by rw [sub_smul, hr m, sub_self]
    have hr1 : ∀ s, r * s ∈ L₁ := fun s => by
      have := congrArg Prod.fst (hz (Submodule.Quotient.mk s, 0))
      change r • (Submodule.Quotient.mk s : R ⧸ L₁) = 0 at this
      rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    have hr2 : ∀ s, r * s ∈ L₂ := fun s => by
      have := congrArg (fun m : M => m.2.1) (hz (0, Submodule.Quotient.mk s, 0))
      change r • (Submodule.Quotient.mk s : R ⧸ L₂) = 0 at this
      rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    have hrf : r * f = 0 := by
      have := congrArg (fun m : M => (m.2.2 : R)) (hz (0, 0, ⟨f, Ideal.mem_span_singleton_self _⟩))
      exact this
    have hre : ∀ a : R, a * e = a → r * a = 0 := fun a ha => by
      have hI' := hproj hI _ (hr1 a)
      have hK' := hproj hK _ (hr2 a)
      rw [mul_assoc, ha] at hI' hK'
      exact hIK _ hI' hK'
    have hrj : ∀ j, r * ε j = 0 := by
      intro j
      by_cases hj : j ∈ S
      · rw [← hfε j hj, ← mul_assoc, hrf, zero_mul]
      · have hne : Nonempty
            (↥(Ideal.span ({ε j} : Set R)) ≃ₗ[R] ↥(Ideal.span ({e} : Set R))) := by
          by_contra hcon
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_nonempty_iff.mp hcon⟩)
        obtain ⟨φ⟩ := hne
        set a : R := (φ ⟨ε j, Ideal.mem_span_singleton_self _⟩ : R) with hadef
        have hae : a * e = a := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (φ _).property
        have hab : ε j = a * (φ.symm ⟨e, Ideal.mem_span_singleton_self _⟩ : R) := by
          have h0 : φ ⟨ε j, Ideal.mem_span_singleton_self _⟩ = a • ⟨e, Ideal.mem_span_singleton_self _⟩ :=
            Subtype.ext (by change a = a * e; exact hae.symm)
          have := congrArg Subtype.val (φ.symm_apply_apply ⟨ε j, Ideal.mem_span_singleton_self _⟩)
          rw [h0, map_smul] at this
          exact this.symm
        rw [hab, ← mul_assoc, hre a hae, zero_mul]
    calc r = r * ∑ j, ε j := by rw [hc.complete, mul_one]
      _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ => hrj j
  obtain ⟨θ, ρ, hρθ⟩ := FaithPage.exists_split_of_trace (hloc i)
    (FaithPage.exists_trace_eq_one (hFPF M inferInstance hF))
  rcases FaithPage.exists_split_prod (hloc i) θ ρ hρθ with ⟨θ', ρ', h'⟩ | ⟨θ', ρ', h'⟩
  · refine Or.inl fun y hy => ?_
    rw [← hI y hy]
    exact SPFPF.mul_eq_zero_of_split (hloc i) h1 θ' ρ' h' (Submodule.mem_sup_left hy)
  rcases FaithPage.exists_split_prod (hloc i) θ' ρ' h' with ⟨θ'', ρ'', h''⟩ | ⟨θ'', ρ'', h''⟩
  · refine Or.inr fun y hy => ?_
    rw [← hK y hy]
    exact SPFPF.mul_eq_zero_of_split (hloc i) h2 θ'' ρ'' h'' (Submodule.mem_sup_left hy)
  · exfalso
    obtain ⟨j, θ₃, ρ₃, h₃⟩ := FaithPage.exists_split_of_sum_idem (hloc i) hf
      (u := fun j : S => ε j) (fun j => hc.toOrthogonalIdempotents.idem j) (fun j => hεf j j.property)
      (by rw [Finset.sum_coe_sort S ε]) θ'' ρ'' h''
    obtain ⟨ψ⟩ := FaithPage.nonempty_linearEquiv_of_split (hloc i) (hloc j) θ₃ ρ₃ h₃
    exact (Finset.mem_filter.mp j.property).2.false ψ.symm

/-- A finite orthogonal list of idempotents with uniform principal left ideals spans a finite direct
sum of uniform left ideals. -/
theorem isUniformSum_spanSup_of_uniform :
    ∀ {l : List R}, (∀ a ∈ l, IsIdempotentElem a) →
      (∀ a ∈ l, IsUniformSubmodule (Ideal.span {a} : Submodule R R)) →
      l.Pairwise (fun a b => a * b = 0 ∧ b * a = 0) →
      IsUniformSum l.length (OrthogonalFinite.spanSup l)
  | [], _, _, _ => by rw [OrthogonalFinite.spanSup_nil]; rfl
  | a :: t, hid, hu, hpw => by
      have hcons := List.pairwise_cons.mp hpw
      have ht : IsUniformSum t.length (OrthogonalFinite.spanSup t) :=
        isUniformSum_spanSup_of_uniform (fun b hb => hid b (List.mem_cons_of_mem _ hb))
          (fun b hb => hu b (List.mem_cons_of_mem _ hb)) hcons.2
      have hd : Disjoint (Ideal.span {a} : Submodule R R) (OrthogonalFinite.spanSup t) :=
        OrthogonalFinite.disjoint_span_spanSup (hid a (by simp)) fun b hb => (hcons.1 b hb).2
      have h1 : IsUniformSum 1 (Ideal.span {a} : Submodule R R) :=
        ⟨Ideal.span {a}, ⊥, hu a (by simp), rfl, disjoint_bot_right, (sup_bot_eq _).symm⟩
      have hsum := IsUniformSum.sup h1 ht hd
      rw [OrthogonalFinite.spanSup_cons, List.length_cons, Nat.add_comm t.length 1]
      exact hsum

/-- **T_100426 (left-handed core).**  A semiperfect left FPF ring has finite left uniform dimension:
`R = ⨁ R εᵢ` over a complete orthogonal family of local idempotents, and each `R εᵢ` is uniform
(`uniform_of_fpf`). -/
theorem P_85_left_of_semiperfect_fpf (h25 : P_25 R) (hFPF : P_79.{u}.left R) : P_85.left R := by
  have hI0 := isSemipotentRing_of_p25 h25
  have horth := orthogonallyFinite_of_isArtinianRing_quotient h25.1
  obtain ⟨l, hprim, hpair, -, hlsum⟩ := exists_splitsIntoPrimitives_one horth
  have hloc : ∀ a ∈ l, IsLocalIdempotent a := fun a ha =>
    isLocalIdempotent_of_isPrimitiveIdempotent hI0 (hprim a ha)
  let ε : Fin l.length → R := fun i => l[i]
  have hsum : ∑ i, ε i = 1 := by
    change ∑ i : Fin l.length, l[(i : ℕ)] = 1
    rw [Fin.sum_univ_getElem, hlsum]
  have hlocε : ∀ i, IsLocalIdempotent (ε i) := fun i => hloc _ (List.getElem_mem _)
  have hcoi : CompleteOrthogonalIdempotents ε := by
    refine ⟨⟨fun i => (hlocε i).isIdempotentElem, fun i j hij => ?_⟩, hsum⟩
    have hpair' := hpair
    rw [List.pairwise_iff_getElem] at hpair'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact (hpair' i j i.isLt j.isLt h).1
    · exact (hpair' j i j.isLt i.isLt h).2
  have hu : ∀ a ∈ l, IsUniformSubmodule (Ideal.span {a} : Submodule R R) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hei := (hlocε ⟨i, hi⟩).isIdempotentElem
    refine ⟨fun h => (hlocε ⟨i, hi⟩).ne_zero (Ideal.span_singleton_eq_bot.mp h),
      fun K L hK hL hK0 hL0 hKL => ?_⟩
    rcases uniform_of_fpf hFPF hcoi hlocε ⟨i, hi⟩
      (fun y hy => (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (hK hy))
      (fun y hy => (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (hL hy))
      (fun y hy1 hy2 => by
        have : y ∈ K ⊓ L := Submodule.mem_inf.mpr ⟨hy1, hy2⟩
        rwa [hKL, Submodule.mem_bot] at this) with h | h
    · exact hK0 (eq_bot_iff.mpr fun y hy => (Submodule.mem_bot R).mpr (h y hy))
    · exact hL0 (eq_bot_iff.mpr fun y hy => (Submodule.mem_bot R).mpr (h y hy))
  have hone : (1 : R) ∈ OrthogonalFinite.spanSup l := hlsum ▸ OrthogonalFinite.sum_mem_spanSup l
  have htop : OrthogonalFinite.spanSup l = ⊤ := by
    rw [eq_top_iff]
    intro x _
    simpa using (OrthogonalFinite.spanSup l).smul_mem x hone
  exact hasFiniteUniformDimension_of_isUniformSum
    (htop ▸ isUniformSum_spanSup_of_uniform (fun a ha => (hprim a ha).isIdempotentElem) hu hpair)
    isEssential_top

/-! ### Commutative rings with a uniserial least prime (T_100415, T_100419) -/

section LeastPrime

variable {A : Type u} [CommRing A] (harith : ArithCriterion A) {P : Ideal A} (hP : P.IsPrime)
  (hmin : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q)
  (hch : ∀ I J : Ideal A, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I)

include hmin in
/-- The least prime is nil. -/
theorem isNilpotent_of_mem_least {p : A} (hp : p ∈ P) : IsNilpotent p := by
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  exact fun Q hQ => hmin Q hQ hp

include harith hP hmin in
/-- **Q1**: an element outside the least prime `P` of an arithmetical ring divides every element
of `P` with quotient in `P`, i.e. `x P = P`. -/
theorem exists_eq_mul_of_not_mem {x p : A} (hx : x ∉ P) (hp : p ∈ P) :
    ∃ q ∈ P, p = x * q := by
  obtain ⟨s, t, u, v, hst, hsp, htx⟩ := harith x p
  have ht : t ∈ P := by
    have : t * x ∈ P := htx ▸ P.mul_mem_left v hp
    exact (hP.mem_or_mem this).resolve_right hx
  have hs : IsUnit s := by
    rw [show s = 1 - t by rw [← hst]; ring]
    exact (isNilpotent_of_mem_least hmin ht).isUnit_one_sub
  have hu : u ∈ P := by
    have : u * x ∈ P := hsp ▸ P.mul_mem_left s hp
    exact (hP.mem_or_mem this).resolve_right hx
  refine ⟨↑hs.unit⁻¹ * u, P.mul_mem_left _ hu, ?_⟩
  calc p = ↑hs.unit⁻¹ * (s * p) := by rw [← mul_assoc, hs.val_inv_mul, one_mul]
    _ = x * (↑hs.unit⁻¹ * u) := by rw [hsp]; ring

include harith hP hmin in
/-- An ideal not inside the least prime contains it. -/
theorem le_of_not_le_least {J : Ideal A} (hJ : ¬ J ≤ P) : P ≤ J := by
  obtain ⟨x, hxJ, hxP⟩ := IsConcreteLE.not_le_iff_exists.mp hJ
  intro p hp
  obtain ⟨q, -, rfl⟩ := exists_eq_mul_of_not_mem harith hP hmin hxP hp
  exact J.mul_mem_right q hxJ

include harith hch in
/-- If `x ∈ P` kills `B ⊓ C`, it kills `B` or `C` (the ideals `x B`, `x C` lie in the uniserial
`P`, hence are comparable, and arithmeticity does the rest). -/
theorem kill_or_kill {x : A} (hx : x ∈ P) {B C : Ideal A} (ha : ∀ y ∈ B ⊓ C, y * x = 0) :
    (∀ y ∈ B, y * x = 0) ∨ (∀ y ∈ C, y * x = 0) := by
  have hle : ∀ D : Ideal A, Ideal.span {x} * D ≤ P := fun D =>
    le_trans Ideal.mul_le_left ((Ideal.span_singleton_le_iff_mem P).mpr hx)
  have key : ∀ {D E : Ideal A}, (∀ y ∈ D ⊓ E, y * x = 0) →
      Ideal.span {x} * D ≤ Ideal.span {x} * E → ∀ y ∈ D, y * x = 0 := by
    intro D E hDE hsub y hy
    obtain ⟨z, hz, hxz⟩ := Ideal.mem_span_singleton_mul.mp
      (hsub (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hy))
    obtain ⟨s, t, u, v, hst, hsz, hty⟩ := harith y z
    have h1 : s * z * x = 0 :=
      hDE _ (Submodule.mem_inf.mpr ⟨hsz ▸ D.mul_mem_left u hy, E.mul_mem_left s hz⟩)
    have h2 : t * y * x = 0 :=
      hDE _ (Submodule.mem_inf.mpr ⟨D.mul_mem_left t hy, hty ▸ E.mul_mem_left v hz⟩)
    linear_combination h1 + h2 - s * hxz - y * x * hst
  rcases hch _ _ (hle B) (hle C) with h | h
  · exact Or.inl (key ha h)
  · exact Or.inr (key (by simpa [inf_comm] using ha) h)

include harith hP hmin hch in
/-- **IN for a commutative arithmetical ring whose least prime is uniserial** (T_100415, T_100419). -/
theorem P_106_left_of_least_prime : P_106.left A := by
  intro B C a
  constructor
  · intro ha
    by_cases hBC : B ≤ C
    · exact ⟨a, 0, fun y hy => ha y (Submodule.mem_inf.mpr ⟨hy, hBC hy⟩), fun _ _ => mul_zero _,
        (add_zero a).symm⟩
    by_cases hCB : C ≤ B
    · exact ⟨0, a, fun _ _ => mul_zero _, fun y hy => ha y (Submodule.mem_inf.mpr ⟨hCB hy, hy⟩),
        (zero_add a).symm⟩
    have hB : ¬ B ≤ P := fun hB => by
      by_cases hC : C ≤ P
      · rcases hch B C hB hC with h | h
        · exact hBC h
        · exact hCB h
      · exact hBC (hB.trans (le_of_not_le_least harith hP hmin hC))
    have hC : ¬ C ≤ P := fun hC =>
      hCB (hC.trans (le_of_not_le_least harith hP hmin hB))
    have hPB := le_of_not_le_least harith hP hmin hB
    have hPC := le_of_not_le_least harith hP hmin hC
    by_cases hx : a ∈ P
    · rcases kill_or_kill harith hch hx ha with h | h
      · exact ⟨a, 0, h, fun _ _ => mul_zero _, (add_zero a).symm⟩
      · exact ⟨0, a, fun _ _ => mul_zero _, h, (zero_add a).symm⟩
    exfalso
    -- `a ∉ P` kills `P ⊆ B ⊓ C`, so `P = 0` and `A` is a domain
    have hP0 : ∀ p ∈ P, p = 0 := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := exists_eq_mul_of_not_mem harith hP hmin hx hp
      rw [mul_comm]; exact ha q (Submodule.mem_inf.mpr ⟨hPB hq, hPC hq⟩)
    obtain ⟨b, hbB, hbC⟩ := IsConcreteLE.not_le_iff_exists.mp hBC
    obtain ⟨c, hcC, hcB⟩ := IsConcreteLE.not_le_iff_exists.mp hCB
    have hb0 : b ∉ P := fun h => hbC (by rw [hP0 b h]; exact C.zero_mem)
    have hc0 : c ∉ P := fun h => hcB (by rw [hP0 c h]; exact B.zero_mem)
    have hbc := ha (b * c) (Submodule.mem_inf.mpr ⟨B.mul_mem_right c hbB, C.mul_mem_left b hcC⟩)
    rcases hP.mem_or_mem (show b * c * a ∈ P by rw [hbc]; exact P.zero_mem) with h | h
    · rcases hP.mem_or_mem h with h | h
      · exact hb0 h
      · exact hc0 h
    · exact hx h
  · rintro ⟨b, c, hb, hc, rfl⟩ y hy
    rw [Submodule.mem_inf] at hy
    rw [mul_add, hb y hy.1, hc y hy.2, add_zero]

include harith hP hmin hch in
/-- **Uniform** (T_100415). -/
theorem P_105_left_of_least_prime : P_105.left A := by
  refine ⟨⟨0, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr (h ▸ P.zero_mem))⟩, ?_⟩
  intro I J hI hJ hIJ
  by_cases h1 : I ≤ J
  · exact hI (by rwa [inf_eq_left.mpr h1] at hIJ)
  by_cases h2 : J ≤ I
  · exact hJ (by rwa [inf_eq_right.mpr h2] at hIJ)
  have hIP : ¬ I ≤ P := fun hI' => by
    by_cases hJP : J ≤ P
    · rcases hch I J hI' hJP with h | h
      · exact h1 h
      · exact h2 h
    · exact h1 (hI'.trans (le_of_not_le_least harith hP hmin hJP))
  have hJP : ¬ J ≤ P := fun hJ' => h2 (hJ'.trans (le_of_not_le_least harith hP hmin hIP))
  have hP0 : P = ⊥ := eq_bot_iff.mpr fun p hp =>
    hIJ ▸ Submodule.mem_inf.mpr ⟨le_of_not_le_least harith hP hmin hIP hp,
      le_of_not_le_least harith hP hmin hJP hp⟩
  obtain ⟨i, hiI, hiP⟩ := IsConcreteLE.not_le_iff_exists.mp hIP
  obtain ⟨j, hjJ, hjP⟩ := IsConcreteLE.not_le_iff_exists.mp hJP
  have hij : i * j ∈ I ⊓ J := Submodule.mem_inf.mpr ⟨I.mul_mem_right j hiI, J.mul_mem_left i hjJ⟩
  rw [hIJ, Submodule.mem_bot] at hij
  rcases hP.mem_or_mem (show i * j ∈ P by rw [hij]; exact P.zero_mem) with h | h
  · exact hiP h
  · exact hjP h

include hP hmin hch in
/-- **Not P-injective** (T_100415): if moreover `P ≠ 0` and `A` is not local, then `A` has a regular
non-unit, so it is not principally injective.  All `ann(p)`, `0 ≠ p ∈ P`, lie in one maximal
ideal `M₀` (the ideals above `ann p₀` embed into the chain of ideals below `P`); an element of
another maximal ideal outside `M₀` is regular. -/
theorem not_P_95_left_of_least_prime (hP0 : P ≠ ⊥) (hnl : ¬ IsLocalRing A) : ¬ P_95.left A := by
  have : Nontrivial A := ⟨0, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr (h ▸ P.zero_mem))⟩
  obtain ⟨p₀, hp₀P, hp₀⟩ := Submodule.ne_bot_iff _ |>.mp hP0
  set ann : A → Ideal A := fun p => (Ideal.span ({p} : Set A)).annihilator with hann
  have hmemann : ∀ {p r : A}, r ∈ ann p ↔ r * p = 0 := fun {p r} => by
    simp [hann]
  have hannne : ∀ {p : A}, p ≠ 0 → ann p ≠ ⊤ := fun {p} hp h => hp (by
    have := (hmemann (p := p) (r := 1)).mp (h ▸ Submodule.mem_top); simpa using this)
  -- ideals above `ann p₀` form a chain
  have hchain : ∀ I J : Ideal A, ann p₀ ≤ I → ann p₀ ≤ J → I ≤ J ∨ J ≤ I := by
    have hle : ∀ D : Ideal A, Ideal.span {p₀} * D ≤ P := fun D =>
      le_trans Ideal.mul_le_left ((Ideal.span_singleton_le_iff_mem P).mpr hp₀P)
    have key : ∀ {I J : Ideal A}, ann p₀ ≤ J → Ideal.span {p₀} * I ≤ Ideal.span {p₀} * J →
        I ≤ J := by
      intro I J hJ hsub i hi
      obtain ⟨j, hj, hji⟩ := Ideal.mem_span_singleton_mul.mp
        (hsub (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self p₀) hi))
      have : i - j ∈ ann p₀ := hmemann.mpr (by linear_combination -hji)
      simpa using J.add_mem (hJ this) hj
    intro I J hI hJ
    rcases hch _ _ (hle I) (hle J) with h | h
    · exact Or.inl (key hJ h)
    · exact Or.inr (key hI h)
  obtain ⟨M₀, hM₀, hM₀le⟩ := Ideal.exists_le_maximal _ (hannne hp₀)
  have huniq : ∀ N : Ideal A, N.IsMaximal → ann p₀ ≤ N → N = M₀ := fun N hN hNle => by
    rcases hchain N M₀ hNle hM₀le with h | h
    · exact hN.eq_of_le hM₀.ne_top h
    · exact (hM₀.eq_of_le hN.ne_top h).symm
  -- elements outside `M₀` act injectively on `P`
  have hinj : ∀ {x : A}, x ∉ M₀ → ∀ p ∈ P, x * p = 0 → p = 0 := by
    intro x hx p hp hxp
    by_contra hp0
    rcases hch _ _ ((Ideal.span_singleton_le_iff_mem P).mpr hp₀P)
      ((Ideal.span_singleton_le_iff_mem P).mpr hp) with h | h
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self p₀))
      exact hx (hM₀le (hmemann.mpr (by rw [← hc]; linear_combination c * hxp)))
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self p))
      have hle : ann p₀ ≤ ann p := fun r hr => hmemann.mpr (by
        rw [← hc]; linear_combination c * hmemann.mp hr)
      obtain ⟨N, hN, hNle⟩ := Ideal.exists_le_maximal _ (hannne hp0)
      rw [huniq N hN (hle.trans hNle)] at hNle
      exact hx (hNle (hmemann.mpr hxp))
  -- another maximal ideal
  obtain ⟨N, hN, hNM⟩ : ∃ N : Ideal A, N.IsMaximal ∧ N ≠ M₀ := by
    by_contra hcon
    push Not at hcon
    exact hnl (IsLocalRing.of_unique_max_ideal ⟨M₀, hM₀, fun N hN => hcon N hN⟩)
  obtain ⟨x, hxN, hxM⟩ : ∃ x ∈ N, x ∉ M₀ := by
    by_contra hcon
    push Not at hcon
    exact hNM (hN.eq_of_le hM₀.ne_top hcon)
  have hxP : x ∉ P := fun h => hxM (hmin M₀ hM₀.isPrime h)
  have hreg : x ∈ nonZeroDivisors A := by
    have hxy : ∀ y, x * y = 0 → y = 0 := fun y hy =>
      hinj hxM y ((hP.mem_or_mem (show x * y ∈ P by rw [hy]; exact P.zero_mem)).resolve_left hxP) hy
    refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
    · exact hxy y (by linear_combination hy)
    · exact hxy y (by linear_combination hy)
  intro h95
  exact hN.ne_top (Ideal.eq_top_of_isUnit_mem _ hxN
    (isUnit_of_mem_nonZeroDivisors_of_P_95_left h95 hreg))

end LeastPrime

/-! ### T_100429: Noetherian arithmetical rings are IN -/

/-- **T_100429 (core).**  A commutative Noetherian ring with distributive ideal lattice is
Ikeda–Nakayama.  Local–global: at a maximal `m` the localization is a chain ring, so say
`B_m ≤ C_m`; each of the finitely many generators `y` of `B` has `s_y y ∈ C` with `s_y ∉ m`, so
`s = ∏ s_y ∉ m` gives `s a ∈ ann B` whenever `a` kills `B ⊓ C`. -/
theorem P_106_left_of_arith_noetherian {A : Type u} [CommRing A] [IsNoetherianRing A]
    (h : ∀ I J K : Ideal A, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K) : P_106.left A := by
  classical
  intro B C a
  constructor
  · intro ha
    set J : Ideal A := B.annihilator ⊔ C.annihilator with hJ
    -- one side at a time
    have side : ∀ {D E : Ideal A} (m : Ideal A) [m.IsMaximal], (∀ y ∈ D ⊓ E, y * a = 0) →
        Ideal.map (algebraMap A (Localization.AtPrime m)) D ≤
          Ideal.map (algebraMap A (Localization.AtPrime m)) E →
        ∃ s ∈ m.primeCompl, s * a ∈ D.annihilator := by
      intro D E m _ hDE hle
      obtain ⟨g, hg⟩ := IsNoetherian.noetherian D
      have hgen : ∀ y ∈ g, ∃ s ∈ m.primeCompl, s * y ∈ E := fun y hy => by
        have hyD : y ∈ D := hg ▸ Submodule.subset_span hy
        have := hle (Ideal.mem_map_of_mem _ hyD)
        exact (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl _ _ y).mp this
      choose! σ hσm hσE using hgen
      refine ⟨∏ y ∈ g, σ y, Submonoid.prod_mem _ fun y hy => hσm y hy, ?_⟩
      rw [← hg, Submodule.mem_annihilator_span]
      rintro ⟨y, hy⟩
      have hyD : y ∈ D := hg ▸ Submodule.subset_span hy
      have h0 := hDE _ (Submodule.mem_inf.mpr ⟨D.mul_mem_left _ hyD, hσE y hy⟩)
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem σ hy
      change (∏ y ∈ g, σ y) * a * y = 0
      rw [hk]
      linear_combination k * h0
    have hmem : a ∈ J := by
      refine Arithmetical.le_of_forall_localization_le (I := Ideal.span {a}) (J := J)
        (fun m _ => ?_) (Ideal.mem_span_singleton_self a)
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
      have hsJ : ∃ s ∈ m.primeCompl, s * a ∈ J := by
        rcases (distrib_iff_forall_localization_total A).mp h m
            (Ideal.map (algebraMap A (Localization.AtPrime m)) B)
            (Ideal.map (algebraMap A (Localization.AtPrime m)) C) with hle | hle
        · obtain ⟨s, hs, hsa⟩ := side m ha hle
          exact ⟨s, hs, Submodule.mem_sup_left hsa⟩
        · obtain ⟨s, hs, hsa⟩ := side m (by simpa [inf_comm] using ha) hle
          exact ⟨s, hs, Submodule.mem_sup_right hsa⟩
      exact (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl _ _ a).mpr hsJ
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hmem
    refine ⟨b, c, fun y hy => ?_, fun y hy => ?_, hbc.symm⟩
    · rw [mul_comm]; exact (Submodule.mem_annihilator.mp hb) y hy
    · rw [mul_comm]; exact (Submodule.mem_annihilator.mp hc) y hy
  · rintro ⟨b, c, hb, hc, rfl⟩ y hy
    rw [Submodule.mem_inf] at hy
    rw [mul_add, hb y hy.1, hc y hy.2, add_zero]

end InjectivityRules

end DartLean
