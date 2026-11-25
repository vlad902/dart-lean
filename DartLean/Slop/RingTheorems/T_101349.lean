module

public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.FPF.CommFPFHensel
public import DartLean.Slop.RingTheorems.T_101349.HLocalPruferStableRange

@[expose] public section

universe u

namespace DartLean

/-! # `T_101349` — a ?-ring that is FPF has stable range 1

Generalizes `T_100533` (torch rings).  Its inputs are
C. Faith and D. V. Pillay, *Classification of Commutative FPF Rings*, Notas de Matemática 4,
Universidad de Murcia (1990), Theorem 2.21 (`Q_cl` of a commutative FPF ring is self-injective,
here `CommFPFHensel.injective_fractionRing`) and 2.14 (elements of `Q_cl` integral over `R` lie in
`R`, here `CommFPFHensel.mem_range_of_isIntegral`).  No published source for the rule itself
is known.

**Proof.**  `R` is arithmetical with unique minimal prime `P ≠ 0`, `P` uniserial, `D = R ⧸ P`
an `h`-local domain, `R` not local.  `R` is commutative, so FPF has no side.
1. *`Z = ⋃_{0 ≠ p ∈ P} ann p` is a prime ideal containing `P`, and its complement consists of
   non-zero-divisors.*  (`P` uniserial makes the `ann p` a chain; `P` is nil.)
2. *`Z ⊋ P`*: otherwise for `0 ≠ p ∈ P`, comparing `ap` and `bp` in the chain `P` shows the
   principal ideals of `D` form a chain, so `R` would be local.
3. *Hensel at the prime `Q = Z ⧸ P` of `D`.*  `Q_cl(R) = R[(R ∖ Z)⁻¹]` is self-injective; for
   `z ∈ Z` the annihilator of `z` in `Q_cl` is essential (arithmetical comparability at `Z`).
   `CommFPFHensel.exists_root` (Hensel along singular elements of a self-injective ring) plus
   integrality give both `HLocalSR.HenselCubic Q` and `HLocalSR.HenselQuad Q`.  (For Newton's
   form the lift error lies in `P`; comparing it with `d²z₀`, `z₀ ∈ Z ∖ P`, absorbs it.)
4. *`D` has stable range 1* by `HLocalPSR.stableRangeOne` (`h`-local arithmetical
   domain, Hensel at a nonzero prime), and stable range 1 lifts along `R → D` as `P ⊆ J(R)`.
-/

namespace T101349

open Polynomial CommFPFHensel CommFPFQuotientInjective HLocalSR

variable {R : Type u} [CommRing R]

local notation "Qc" => FractionRing R

theorem arithCriterion_quotient (h : ArithCriterion R) (P : Ideal R) :
    ArithCriterion (R ⧸ P) := by
  intro a b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨s, t, u, v, h1, h2, h3⟩ := h a b
  exact ⟨Ideal.Quotient.mk P s, Ideal.Quotient.mk P t, Ideal.Quotient.mk P u,
    Ideal.Quotient.mk P v, by rw [← map_add, h1, map_one], by rw [← map_mul, ← map_mul, h2],
    by rw [← map_mul, ← map_mul, h3]⟩

/-- **A FPF ?-ring has stable range 1.** -/
theorem stableRangeOne (harith : ArithCriterion R) (P : Ideal R) [hPp : P.IsPrime]
    (hP0 : P ≠ ⊥) (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    (hPuni : ∀ I J : Ideal R, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) (hhl : IsHLocal (R ⧸ P))
    (hnl : ¬ IsLocalRing R) (h79 : P_79.left R) (a b x : R) (hx : x * a + b = 1) :
    ∃ y : R, IsUnit (a + y * b) := by
  classical
  obtain ⟨p₀, hp₀P, hp₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have : Nontrivial R := ⟨⟨p₀, 0, hp₀⟩⟩
  have hspanP : ∀ p ∈ P, Ideal.span {p} ≤ P := fun p hp => (Ideal.span_singleton_le_iff_mem _).2 hp
  -- comparability of elements of `P`
  have hPcmp : ∀ p ∈ P, ∀ p' ∈ P, (∃ c, p = c * p') ∨ (∃ c, p' = c * p) := by
    intro p hp p' hp'
    rcases hPuni _ _ (hspanP p hp) (hspanP p' hp') with h | h
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h (Ideal.mem_span_singleton_self p))
      exact Or.inl ⟨c, hc.symm⟩
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h (Ideal.mem_span_singleton_self p'))
      exact Or.inr ⟨c, hc.symm⟩
  -- `P` is nil
  have hPnil : ∀ y ∈ P, IsNilpotent y := by
    intro y hy
    rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
    exact fun J hJ => hPmin J hJ hy
  -- the ideal `Z`
  let Z : Ideal R :=
    { carrier := {z | ∃ p ∈ P, p ≠ 0 ∧ z * p = 0}
      add_mem' := by
        rintro z₁ z₂ ⟨p₁, hp₁, hp₁0, h₁⟩ ⟨p₂, hp₂, hp₂0, h₂⟩
        rcases hPcmp p₁ hp₁ p₂ hp₂ with ⟨c, rfl⟩ | ⟨c, rfl⟩
        · exact ⟨c * p₂, hp₁, hp₁0, by linear_combination h₁ + c * h₂⟩
        · exact ⟨c * p₁, hp₂, hp₂0, by linear_combination h₂ + c * h₁⟩
      zero_mem' := ⟨p₀, hp₀P, hp₀, zero_mul _⟩
      smul_mem' := by
        rintro c z ⟨p, hp, hp0, h⟩
        exact ⟨p, hp, hp0, by rw [smul_eq_mul, mul_assoc, h, mul_zero]⟩ }
  have hZmem : ∀ z, z ∈ Z ↔ ∃ p ∈ P, p ≠ 0 ∧ z * p = 0 := fun z => Iff.rfl
  have hPZ : P ≤ Z := by
    intro y hy
    by_cases hy0 : y = 0
    · rw [hy0]; exact Z.zero_mem
    obtain ⟨n, hn⟩ := hPnil y hy
    have hex : ∃ n, y ^ n = 0 := ⟨n, hn⟩
    set n₀ := Nat.find hex with hn₀
    have hn₀0 : y ^ n₀ = 0 := Nat.find_spec hex
    have hn₀1 : n₀ ≠ 0 := fun h => by rw [h, pow_zero] at hn₀0; exact one_ne_zero hn₀0
    have hn₀2 : n₀ ≠ 1 := fun h => by rw [h, pow_one] at hn₀0; exact hy0 hn₀0
    have hmin : y ^ (n₀ - 1) ≠ 0 := Nat.find_min hex (by omega)
    refine (hZmem y).2 ⟨y ^ (n₀ - 1), P.pow_mem_of_mem hy _ (by omega), hmin, ?_⟩
    rw [← pow_succ', show n₀ - 1 + 1 = n₀ by omega, hn₀0]
  have hZnzd : ∀ z, z ∉ Z → ∀ y, z * y = 0 → y = 0 := by
    intro z hz y hzy
    by_contra hy0
    have hzP : z ∉ P := fun h => hz (hPZ h)
    have hyP : y ∈ P := (hPp.mem_or_mem (hzy ▸ P.zero_mem)).resolve_left hzP
    exact hz ((hZmem z).2 ⟨y, hyP, hy0, hzy⟩)
  have hZp : Z.IsPrime := by
    refine ⟨fun htop => ?_, fun {c d} hcd => ?_⟩
    · obtain ⟨p, -, hp0, h⟩ := (hZmem 1).1 (htop ▸ Submodule.mem_top)
      exact hp0 (by simpa using h)
    · by_contra hc
      push Not at hc
      obtain ⟨p, -, hp0, h⟩ := (hZmem _).1 hcd
      exact hp0 (hZnzd c hc.1 _ (hZnzd d hc.2 _ (by linear_combination h)))
  -- `Z ⊋ P`
  obtain ⟨z₀, hz₀Z, hz₀P⟩ : ∃ z₀ ∈ Z, z₀ ∉ P := by
    by_contra hcon
    push Not at hcon
    apply hnl
    refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun c d hcd => ?_
    have key : ∀ c d : R, IsUnit (c + d) → (∃ e, c - e * d ∈ P) → IsUnit d := by
      rintro c d hu ⟨e, he⟩
      have h1 : IsUnit ((c + d) - (c - e * d)) := by
        obtain ⟨w, hw⟩ := hu.exists_right_inv
        have : IsUnit (1 - (c - e * d) * w) := Torch.isUnit_one_sub hPmin (P.mul_mem_right w he)
        have h2 : (c + d - (c - e * d)) * w = 1 - (c - e * d) * w := by
          linear_combination hw
        exact isUnit_of_mul_isUnit_left (h2 ▸ this)
      have h3 : (c + d) - (c - e * d) = (e + 1) * d := by ring
      rw [h3] at h1
      exact isUnit_of_mul_isUnit_right h1
    rcases hPcmp (c * p₀) (P.mul_mem_left c hp₀P) (d * p₀) (P.mul_mem_left d hp₀P) with
      ⟨e, he⟩ | ⟨e, he⟩
    · right
      refine key c d hcd ⟨e, hcon _ ((hZmem _).2 ⟨p₀, hp₀P, hp₀, ?_⟩)⟩
      linear_combination he
    · left
      refine key d c (by rwa [add_comm]) ⟨e, hcon _ ((hZmem _).2 ⟨p₀, hp₀P, hp₀, ?_⟩)⟩
      linear_combination he
  -- the quotient `D` and the prime `Qd`
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  let mk := Ideal.Quotient.mk P
  let Qd : Ideal (R ⧸ P) := Z.map mk
  have hQmem : ∀ y, mk y ∈ Qd ↔ y ∈ Z := fun y => Ideal.mem_quotient_iff_mem hPZ
  have hQp : Qd.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hPZ)
  have hQ0 : Qd ≠ ⊥ := by
    intro h
    have : mk z₀ ∈ Qd := (hQmem z₀).2 hz₀Z
    rw [h, Ideal.mem_bot] at this
    exact hz₀P (Ideal.Quotient.eq_zero_iff_mem.1 this)
  obtain ⟨𝔫₀, h𝔫₀, hQ𝔫⟩ := Ideal.exists_le_maximal Qd hQp.ne_top
  -- the classical quotient ring
  let ι := algebraMap R Qc
  have hι : Function.Injective ι := IsFractionRing.injective R Qc
  have hQc := injective_fractionRing h79
  have hnzd : ∀ t, t ∉ Z → t ∈ nonZeroDivisors R := fun t ht =>
    mem_nonZeroDivisors_iff_right.2 fun y hy => hZnzd t ht y (by rw [mul_comm]; exact hy)
  have hunit : ∀ t, t ∉ Z → IsUnit (ι t) := fun t ht =>
    IsLocalization.map_units Qc (⟨t, hnzd t ht⟩ : nonZeroDivisors R)
  have hrep : ∀ v : Qc, ∃ y t : R, t ∉ Z ∧ ι t * v = ι y := by
    intro v
    obtain ⟨⟨y, d⟩, hyd⟩ := IsLocalization.surj (nonZeroDivisors R) v
    refine ⟨y, d, fun hd => ?_, by rw [mul_comm]; exact hyd⟩
    obtain ⟨p, -, hp0, hdp⟩ := (hZmem _).1 hd
    exact hp0 ((mem_nonZeroDivisors_iff_right.1 d.property) p (by rw [mul_comm]; exact hdp))
  have hsing : ∀ z ∈ Z, IsEssential (ann (A := Qc) (ι z)) := by
    intro z hz
    obtain ⟨p, hpP, hp0, hzp⟩ := (hZmem z).1 hz
    refine isEssential_of_forall_exists_mul fun v hv => ?_
    obtain ⟨y, t, ht, hty⟩ := hrep v
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hv (((hunit t ht).mul_right_eq_zero).1 (by rw [hty, map_zero]))
    rcases HLocalPSR.LD_total harith Z y p with ⟨s, hs, k, hk⟩ | ⟨s, hs, k, hk⟩
    · refine ⟨ι k * ι t, ?_, ?_⟩
      · rw [mul_assoc, hty, ← map_mul, mul_comm, ← hk]
        intro h0
        exact hp0 (hZnzd s hs p (hι (by rw [h0, map_zero])))
      · rw [mem_ann, smul_eq_mul]
        have h1 : ι y * ι k * ι z = 0 := by
          rw [← map_mul, ← map_mul, ← hk, show s * p * z = s * (z * p) by ring, hzp, mul_zero,
            map_zero]
        linear_combination ι k * ι z * hty + h1
    · refine ⟨ι s * ι t, ?_, ?_⟩
      · rw [mul_assoc, hty, ← map_mul]
        intro h0
        exact hy0 (hZnzd s hs y (hι (by rw [h0, map_zero])))
      · rw [mem_ann, smul_eq_mul]
        have h1 : ι s * ι y * ι z = 0 := by
          rw [← map_mul, ← map_mul, hk, show p * k * z = k * (z * p) by ring, hzp, mul_zero,
            map_zero]
        linear_combination ι s * ι z * hty + h1
  have hmkeval : ∀ (F : R[X]) (r : R), (F.map mk).eval (mk r) = mk (F.eval r) := fun F r => by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hιeval : ∀ (F : R[X]) (r : R), (F.map ι).eval (ι r) = ι (F.eval r) := fun F r => by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hintegral : ∀ (F : R[X]), F.Monic → ∀ v : Qc, (F.map ι).eval v = 0 →
      ∃ v₀ : R, ι v₀ = v ∧ F.eval v₀ = 0 := by
    intro F hF v hv
    obtain ⟨v₀, rfl⟩ := mem_range_of_isIntegral h79 (q := v) ⟨F, hF, by rwa [← eval_map]⟩
    exact ⟨v₀, rfl, hι (by rw [← hιeval, hv, map_zero])⟩
  -- Hensel at `Qd`
  have H₁ : HenselCubic Qd := by
    intro f hf rb hfr hfr'
    obtain ⟨F, hFf, -, hFm⟩ := lifts_and_natDegree_eq_and_monic
      (mem_lifts_of_surjective Ideal.Quotient.mk_surjective f) hf
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rb
    set γ := F.eval r with hγ
    have hfγ : f.eval (mk r) = mk γ := by rw [← hFf, hmkeval]
    have hγZ : γ ∈ Z := (hQmem γ).1 (hfγ ▸ hfr)
    have hdeg : 0 < F.degree := by
      by_contra hd
      push Not at hd
      have hF1 : F = 1 := eq_one_of_monic_natDegree_zero hFm
        (natDegree_eq_zero_iff_degree_le_zero.2 hd)
      apply hQp.ne_top
      rw [Ideal.eq_top_iff_one, ← map_one mk]
      rw [hfγ, hγ, hF1, eval_one] at hfr
      exact hfr
    have hG : (F - C γ).Monic := hFm.sub_of_left (degree_C_le.trans_lt hdeg)
    set H := (F - C γ) /ₘ (X - C r) with hH
    have hFH : (X - C r) * H = F - C γ :=
      mul_divByMonic_eq_iff_isRoot.2 (by simp [IsRoot, hγ])
    have hHm : H.Monic := (monic_X_sub_C r).of_mul_monic_left (hFH ▸ hG)
    have hFeq : F = (X - C r) * H + C γ := by rw [hFH]; ring
    have hder : F.derivative.eval r = H.eval r := by
      rw [hFeq]; simp
    have hHr : H.eval r ∉ Z := by
      rw [← hder, ← hQmem, ← hmkeval, ← Polynomial.derivative_map, hFf]
      exact hfr'
    obtain ⟨u, c, hu, huc⟩ := exists_root hQc (hsing γ hγZ) (hHm.map ι)
      (by rw [hιeval]; exact hunit _ hHr)
    have hFmap : (X - C (ι r)) * H.map ι + C (ι γ) = F.map ι := by
      rw [hFeq]; simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub]
    rw [hFmap] at hu
    obtain ⟨u₀, rfl, hu₀⟩ := hintegral F hFm _ hu
    obtain ⟨y, t, ht, hty⟩ := hrep c
    have htu : t * (u₀ - r) = γ * y := hι (by
      rw [map_mul, map_sub, map_mul, huc, ← hty]; ring)
    refine ⟨mk u₀, by rw [← hFf, hmkeval, hu₀, map_zero], mk t, ?_, mk y, ?_⟩
    · rw [hQmem]; exact ht
    · rw [hfγ, ← map_sub, ← map_mul, htu, map_mul]
  have H₂ : HenselQuad Qd := by
    intro t l s j hs hj hsj
    by_cases hd : 2 * l - t = 0
    · refine ⟨l, ?_⟩
      have hs0 : s ≠ 0 := fun h => hs (h ▸ Qd.zero_mem)
      rw [hd] at hsj
      have : s * (l ^ 2 - t * l + 1) = 0 := by rw [hsj]; ring
      have := (mul_eq_zero.1 this).resolve_left hs0
      linear_combination this
    obtain ⟨t₀, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨l₀, rfl⟩ := Ideal.Quotient.mk_surjective l
    obtain ⟨s₀, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨j₀, rfl⟩ := Ideal.Quotient.mk_surjective j
    set d₀ := 2 * l₀ - t₀ with hd₀
    have hd₀P : d₀ ∉ P := fun h => hd (by
      rw [← Ideal.Quotient.eq_zero_iff_mem] at h
      simpa [d₀, mk, map_ofNat] using h)
    have hs₀ : s₀ ∉ Z := fun h => hs ((hQmem _).2 h)
    have hj₀ : j₀ ∈ Z := (hQmem _).1 hj
    set p := s₀ * (l₀ ^ 2 - t₀ * l₀ + 1) - d₀ ^ 2 * j₀ with hp
    have hpP : p ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change mk p = 0
      simp only [hp, d₀, map_sub, map_mul, map_pow, map_add, map_one, map_ofNat]
      linear_combination hsj
    have hz₀P' : d₀ ^ 2 * z₀ ∉ P := fun h => by
      rcases hPp.mem_or_mem h with h | h
      · exact hd₀P (hPp.mem_of_pow_mem 2 h)
      · exact hz₀P h
    obtain ⟨σ, hσ, k, hk⟩ : LD Z (d₀ ^ 2 * z₀) p := by
      rcases HLocalPSR.LD_total harith Z (d₀ ^ 2 * z₀) p with h | ⟨σ, hσ, k, hk⟩
      · exact h
      · exfalso
        have : σ * (d₀ ^ 2 * z₀) ∈ P := hk ▸ P.mul_mem_right k hpP
        rcases hPp.mem_or_mem this with h | h
        · exact hσ (hPZ h)
        · exact hz₀P' h
    have hσs : σ * s₀ ∉ Z := fun h => (hZp.mem_or_mem h).elim hσ hs₀
    obtain ⟨w, hw⟩ := (hunit _ hσs).exists_left_inv
    set e := w * ι (σ * j₀ + z₀ * k) with he
    have heZ : σ * j₀ + z₀ * k ∈ Z := Z.add_mem (Z.mul_mem_left σ hj₀) (Z.mul_mem_right k hz₀Z)
    have hes : IsEssential (ann (A := Qc) e) := isEssential_ann_mul_left (hsing _ heZ) w
    obtain ⟨Y, -, hY, -⟩ := exists_root hQc (y := 0) hes (monic_X_add_C (1 : Qc))
      (by simp)
    have hY' : Y * (Y + 1) + e = 0 := by simpa using hY
    have hR : σ * s₀ * (l₀ ^ 2 - t₀ * l₀ + 1) = d₀ ^ 2 * (σ * j₀ + z₀ * k) := by
      linear_combination σ * hp.symm + hk
    have hQR : ι (σ * s₀) * (ι l₀ ^ 2 - ι t₀ * ι l₀ + 1) = ι d₀ ^ 2 * ι (σ * j₀ + z₀ * k) := by
      have := congrArg ι hR
      simp only [map_mul, map_add, map_sub, map_pow, map_one] at this ⊢
      exact this
    have hGl : ι l₀ ^ 2 - ι t₀ * ι l₀ + 1 = ι d₀ ^ 2 * e := by
      rw [he]; linear_combination w * hQR - (ι l₀ ^ 2 - ι t₀ * ι l₀ + 1) * hw
    have hιd : ι d₀ = 2 * ι l₀ - ι t₀ := by rw [hd₀, map_sub, map_mul, map_ofNat]
    set z := ι l₀ + ι d₀ * Y with hz
    let g : R[X] := X ^ 2 + (-(C t₀ * X) + 1)
    have hg : g.Monic := monic_X_pow_add (by compute_degree!)
    have hgz : (g.map ι).eval z = 0 := by
      simp only [g, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_neg,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_one, eval_add, eval_pow, eval_X,
        eval_neg, eval_mul, eval_C, eval_one]
      rw [hz]
      linear_combination hGl + ι d₀ ^ 2 * hY' - (ι d₀ * Y) * hιd
    obtain ⟨u₀, -, hu₀⟩ := hintegral g hg z hgz
    refine ⟨mk u₀, ?_⟩
    have : mk (g.eval u₀) = 0 := by rw [hu₀, map_zero]
    simp only [g, eval_add, eval_pow, eval_X, eval_neg, eval_mul, eval_C, eval_one, map_add,
      map_pow, map_neg, map_mul, map_one] at this
    linear_combination this
  -- conclude
  have harithD : ArithCriterion (R ⧸ P) := arithCriterion_quotient harith P
  obtain ⟨y, hy⟩ := HLocalPSR.stableRangeOne harithD hhl h𝔫₀ hQ𝔫 hQ0 H₁ H₂ (mk a) (mk b) (mk x)
    (by rw [← map_mul, ← map_add, hx, map_one])
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨y, ?_⟩
  obtain ⟨w, hw⟩ := hy.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hmem : 1 - (a + y * b) * w ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, map_add, map_mul]
    change 1 - (mk a + mk y * mk b) * mk w = 0
    rw [hw, sub_self]
  have := Torch.isUnit_one_sub hPmin hmem
  rw [sub_sub_cancel] at this
  exact isUnit_of_mul_isUnit_left this

end T101349

variable {R : Type u} [Ring R]

/-- **T_101349**: *?-ring ∧ FPF ⟹ stable range 1* (side codes `0 ∧ 2 ⟹ 0`). -/
@[dart_ring_theorem]
theorem T_101349 : P_175 R ∧ P_79.{u}.left R → P_27 R := by
  rintro ⟨⟨hc, h159, ⟨P, hP0, hPp, hPmin, hPuni, -, hPhl⟩, hnl⟩, h79⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hc
  obtain ⟨_, harith⟩ := h159
  intro a b x hx
  exact T101349.stableRangeOne (arithCriterion_of_distrib harith) P hP0 hPmin hPuni hPhl hnl
    h79 a b x hx

end DartLean
