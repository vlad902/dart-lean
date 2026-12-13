module

public import DartLean.Slop.RingProperties.P_49.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.QuasiFrobenius.DualHeartHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101139` — Zorn ∧ left dual ⟹ essential right socle

**Proof.**  Let `R` be left dual (`l r(L) = L` for every left ideal `L`), `I₀` and with nil
Jacobson radical `J`.  We show that every nonzero right ideal `x R` contains a minimal right ideal.

0. Take a maximal left ideal `M ⊇ l(x)`.  Then `x ∉ M x`, so left duality gives `y` with
   `M x y = 0 ≠ x y`; `b₀ = x y` lies in `V = r(M)`.  Let `H = R V` (the `R ⧸ M`-isotypic part of
   the left socle; `R v` is simple for `0 ≠ v ∈ V`).  A *hyperplane* of `H` is the kernel `P` of a
   nonzero `φ : H → R ⧸ M`; then `H = P + R t` for every `t ∈ H ∖ P`.
1. `DualHeart.exists_heart` gives a nonzero two-sided ideal `U₀ ≤ H` lying in every
   two-sided ideal that contains a nonzero element of `H`.  Choosing a hyperplane `P'` with
   `U₀ ⊄ P'` and using `U₀ ⊆ R b₀ R`, some `u = b₀ r₁ ∉ P'`; duality gives `a' ∈ r(P')` with
   `b = u a' ≠ 0`, and `b ∈ H r(P') ⊆ U₀`.  Fix a hyperplane `P ∌ b`.
   *(iii)*: for `0 ≠ z ∈ U₀`, `z R ⊄ P` (else `U₀ ⊆ R z R ⊆ P`).
2. *Complement.*  `P ∩ R b = 0`; take `L ⊇ P` maximal with `L ∩ R b = 0` and put `N = r(L)`.
   Duality gives `b ∉ L`, so `b N ≠ 0`.  *Claim′*: a nonzero idempotent `e ∈ N` has `b e ≠ 0`
   (otherwise `(L + R e) ∩ R b = 0`, so `e ∈ L ∩ r(L)` and `e = e² = 0`).
3. *`N ⊄ J`* (nil): for `s ∈ N` with `b s ∉ P`, `b sᵏ ∉ P` for all `k ≥ 1` (right multiplication
   by `s` has kernel `P` on `H` and maps `H` onto `R b s`), so `s` is not nilpotent.  If `N ⊆ J`
   this forces `b N ⊆ P`, against *(iii)* for `z = b n₀`.  By `I₀` there is an idempotent
   `f ≠ 0` in `a R ⊆ N`; `t' = b f ≠ 0` by Claim′, `t' f = t'`, `t' ∉ P`.
4. *Corner* (`I₀` and nil): for `c ∈ f R f`, `t' c ∈ R t'`, and right multiplication by `c` on the
   simple module `R t'` is injective once `t' c ≠ 0`.  If `t' c ≠ 0` then `c ∉ J` (else nilpotent),
   so `R c` contains an idempotent `x' c ≠ 0`; `g = f x' c` is a nonzero idempotent in `N`, so
   `t' g = b g ≠ 0`, hence `t' g = t'` and `c₁ = f x' f` satisfies `t' c c₁ = t'`.
5. *`t' R` is minimal.*  For `0 ≠ z = t' x₂`, (iii) gives `z r ∉ P`; then `c = f x₂ r f` has
   `t' c = z r f ≠ 0`, and step 4 gives `t' ∈ z R`.

Both halves of Zorn are needed (DaRT: op `R_100365` drops nil `J`, op `RING_56` drops `I₀`).  Only
left duality (side 2) is used; the conclusion is about right ideals (side 3).

No published source is known; this is this project's own proof.  The semipotent-ring material in
Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003, App. B) is related but does not state it.
-/

open DualHeart

namespace ZornDual

variable {R : Type u} [Ring R]

/-- `I₀` for right ideals: `a ∉ J` gives a nonzero idempotent in `a R`. -/
theorem exists_idempotent_mul (h48 : P_48 R) {a : R} (ha : a ∉ Ring.jacobson R) :
    ∃ f : R, IsIdempotentElem f ∧ f ≠ 0 ∧ ∃ q, f = a * q := by
  obtain ⟨e, he, hee, he0⟩ := h48 (Ideal.span {a}) fun h => ha (h (Ideal.mem_span_singleton_self a))
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp he
  refine ⟨a * (x * a) * x, ?_, fun h => he0 ?_, ⟨x * a * x, by simp only [mul_assoc]⟩⟩
  · change a * (x * a) * x * (a * (x * a) * x) = a * (x * a) * x
    calc a * (x * a) * x * (a * (x * a) * x) = a * ((x * a) * (x * a) * (x * a)) * x := by
          simp only [mul_assoc]
      _ = a * (x * a) * x := by rw [hee.eq, hee.eq]
  · calc x * a = (x * a) * (x * a) * (x * a) := by rw [hee.eq, hee.eq]
      _ = x * (a * (x * a) * x) * a := by simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]

/-- **Core of T_101139** (left-handed duality, conclusion about right ideals): in a left dual, `I₀`
ring with nil Jacobson radical, every nonzero `x R` contains some `t R ≠ 0` that is a minimal
right ideal. -/
theorem exists_minimal_right (h91 : P_91.toPred R) (h48 : P_48 R)
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) {x : R} (hx : x ≠ 0) :
    ∃ t : R, t ≠ 0 ∧ (∃ q, t = x * q) ∧ ∀ z : R, (∃ q, z = t * q) → z ≠ 0 → ∃ q, t = z * q := by
  classical
  /- Step 0: a maximal left ideal `M ⊇ l(x)` and `0 ≠ b₀ = x y ∈ r(M)`. -/
  set lx : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R x) with hlx
  have hlx_top : lx ≠ ⊤ := fun h => hx (by
    have h1 : (1 : R) ∈ lx := h ▸ Submodule.mem_top
    rwa [hlx, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h1)
  obtain ⟨M, hMmax, hlxM⟩ := Ideal.exists_le_maximal lx hlx_top
  have hM : IsCoatom M := hMmax.out
  set Mx : Ideal R := Submodule.map (LinearMap.toSpanSingleton R R x) M with hMx
  have hxMx : x ∉ Mx := by
    intro h
    obtain ⟨m, hm, hmx⟩ := Submodule.mem_map.mp h
    rw [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hmx
    have h1 : 1 - m ∈ lx := by
      rw [hlx, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul, sub_mul, one_mul,
        hmx, sub_self]
    exact hM.1 ((Ideal.eq_top_iff_one _).mpr (by simpa using M.add_mem (hlxM h1) hm))
  obtain ⟨y, hy, hxy⟩ := exists_mul_ne_zero h91 hxMx
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = x * y := ⟨_, rfl⟩
  rw [← hb₀] at hxy
  have hb₀V : b₀ ∈ V M := fun m hm => by
    rw [hb₀, ← mul_assoc]
    exact hy _ (Submodule.mem_map_of_mem (f := LinearMap.toSpanSingleton R R x) hm)
  have hb₀H : b₀ ∈ H M := mem_H_of_mem_V hb₀V
  /- Step 1: the heart `U₀`, and `0 ≠ b ∈ U₀ ∩ b₀ R`. -/
  obtain ⟨U₀, hU0, hUH, hUr, hUmin⟩ := exists_heart h91 hM (fun h => hxy (by
    have := hb₀H; rw [h, Submodule.mem_bot] at this; exact this))
  obtain ⟨u₀, hu₀, hu₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  obtain ⟨φ', hφ'⟩ := exists_linearMap_ne_zero hM (hUH hu₀) hu₀0
  have hu₀P' : u₀ ∉ hyp φ' := not_mem_hyp hφ'
  have hrc : ∀ z : R, DartLean.FPFSocle.RightClosed (Ideal.span {w | ∃ q, w = z * q}) := fun z =>
    rightClosed_span (by rintro _ ⟨q, rfl⟩ r; exact ⟨q * r, by rw [mul_assoc]⟩)
  have hself : ∀ z : R, z ∈ Ideal.span {w | ∃ q, w = z * q} := fun z =>
    Ideal.subset_span ⟨1, (mul_one z).symm⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, b₀ * r₁ ∉ hyp φ' := by
    by_contra hcon
    push Not at hcon
    have hle : Ideal.span {w | ∃ q, w = b₀ * q} ≤ hyp φ' :=
      Ideal.span_le.mpr (by rintro _ ⟨q, rfl⟩; exact hcon q)
    exact hu₀P' (hle (hUmin b₀ hb₀H hxy _ (hrc b₀) (hself b₀) hu₀))
  have huV : b₀ * r₁ ∈ V M := V_mul hb₀V r₁
  obtain ⟨a', ha', hua'⟩ := exists_mul_ne_zero h91 hr₁
  obtain ⟨b, hb⟩ : ∃ b, b = b₀ * r₁ * a' := ⟨_, rfl⟩
  rw [← hb] at hua'
  have hbV : b ∈ V M := hb ▸ V_mul huV a'
  have hbH : b ∈ H M := mem_H_of_mem_V hbV
  have hbU : b ∈ U₀ :=
    U_le_of hM hUr hu₀ (hUH hu₀) hu₀P' (hb ▸ mul_mem_U (mem_H_of_mem_V huV) ha')
  obtain ⟨φ, hφ⟩ := exists_linearMap_ne_zero hM hbH hua'
  set P := hyp φ with hP
  have hbP : b ∉ P := not_mem_hyp hφ
  -- (iii)
  have hiii : ∀ z ∈ U₀, z ≠ 0 → ∃ r, z * r ∉ P := by
    intro z hz hz0
    by_contra hcon
    push Not at hcon
    have hle : Ideal.span {w | ∃ q, w = z * q} ≤ P :=
      Ideal.span_le.mpr (by rintro _ ⟨q, rfl⟩; exact hcon q)
    exact hbP (hle (hUmin z (hUH hz) hz0 _ (hrc z) (hself z) hbU))
  /- Step 2: the complement `L ⊇ P` of `R b`, and `N = r(L)`. -/
  obtain ⟨L, hPL, hLmax⟩ := exists_maximal_disjoint_of_le (disjoint_span hM hbV hbP).symm
  have hbL : b ∉ L := fun h => hua'
    ((Submodule.disjoint_def.mp hLmax.1) b (Submodule.mem_span_singleton_self b) h)
  have hNP : ∀ n : R, (∀ l ∈ L, l * n = 0) → ∀ p ∈ P, p * n = 0 :=
    fun n hn p hp => hn p (hPL hp)
  have hclaim : ∀ e : R, (∀ l ∈ L, l * e = 0) → IsIdempotentElem e → e ≠ 0 → b * e ≠ 0 := by
    intro e he hee he0 hbe
    have hdis : Disjoint (R ∙ b) (L ⊔ R ∙ e) := by
      rw [Submodule.disjoint_def]
      intro z hzb hzLe
      by_contra hz0
      obtain ⟨c, hc⟩ := exists_eq_mul_of_mem_span hM hbV hzb hz0
      have hbLe : b ∈ L ⊔ R ∙ e := by
        rw [hc]; exact Submodule.smul_mem _ c hzLe
      obtain ⟨l, hl, z', hz', hlz⟩ := Submodule.mem_sup.mp hbLe
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hz'
      rw [smul_eq_mul] at hlz
      have hde : d * e = 0 := by
        rw [← hbe, ← hlz, add_mul, he l hl, zero_add, mul_assoc, hee.eq]
      apply hbL
      rw [← hlz, hde, add_zero]
      exact hl
    have heL : e ∈ L :=
      hLmax.2 hdis le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self e))
    exact he0 (by rw [← hee.eq]; exact he e heL)
  /- Step 3: `N ⊄ J`. -/
  have hiter : ∀ w s : R, w ∈ H M → (∀ p ∈ P, p * s = 0) → w * s ∉ P → w * s * s ∉ P := by
    intro w s hw hs hws hwss
    obtain ⟨c, hc⟩ := hyp_spec hM φ (rightClosed_H M w hw s) hws hw
    have h1 := hs _ hc
    rw [sub_mul, sub_eq_zero] at h1
    apply hws
    rw [h1, mul_assoc]
    exact P.mul_mem_left c hwss
  have hpow : ∀ s : R, (∀ p ∈ P, p * s = 0) → b * s ∉ P → ∀ k : ℕ, b * s ^ (k + 1) ∉ P := by
    intro s hs hbs k
    induction k with
    | zero => simpa using hbs
    | succ k ih =>
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
      rw [pow_succ, ← mul_assoc] at ih
      have hw : b * s ^ k ∈ H M := rightClosed_H M b hbH _
      exact hiter _ s hw hs ih
  obtain ⟨n₀, hn₀, hbn₀⟩ := exists_mul_ne_zero h91 hbL
  have hNJ : ∃ a : R, (∀ l ∈ L, l * a = 0) ∧ a ∉ Ring.jacobson R := by
    by_contra hcon
    push Not at hcon
    have hbNP : ∀ n : R, (∀ l ∈ L, l * n = 0) → b * n ∈ P := by
      intro n hn
      by_contra hbn
      obtain ⟨k, hk⟩ := hnil n (hcon n hn)
      apply hpow n (hNP n hn) hbn k
      rw [pow_succ, hk, zero_mul, mul_zero]
      exact P.zero_mem
    obtain ⟨r, hr⟩ := hiii (b * n₀) (hUr b hbU n₀) hbn₀
    apply hr
    rw [mul_assoc]
    exact hbNP (n₀ * r) fun l hl => by rw [← mul_assoc, hn₀ l hl, zero_mul]
  obtain ⟨a, haN, haJ⟩ := hNJ
  obtain ⟨f, hfe, hf0, q, hfq⟩ := exists_idempotent_mul h48 haJ
  have hfN : ∀ l ∈ L, l * f = 0 := fun l hl => by rw [hfq, ← mul_assoc, haN l hl, zero_mul]
  obtain ⟨t', ht'⟩ : ∃ t', t' = b * f := ⟨_, rfl⟩
  have ht'0 : t' ≠ 0 := ht' ▸ hclaim f hfN hfe hf0
  have ht'f : t' * f = t' := by rw [ht', mul_assoc, hfe.eq]
  have ht'V : t' ∈ V M := ht' ▸ V_mul hbV f
  have ht'H : t' ∈ H M := mem_H_of_mem_V ht'V
  have ht'U : t' ∈ U₀ := ht' ▸ hUr b hbU f
  have hfP : ∀ p ∈ P, p * f = 0 := hNP f hfN
  have ht'P : t' ∉ P := fun h => ht'0 (by rw [← ht'f]; exact hfP _ h)
  have hmemt : ∀ d : R, d * t' ∈ R ∙ t' := fun d =>
    Submodule.smul_mem _ d (Submodule.mem_span_singleton_self t')
  -- F1: `t' c ∈ R t'` for `c f = c`
  have hF1 : ∀ c : R, c * f = c → ∃ d, t' * c = d * t' := by
    intro c hc
    obtain ⟨d, hd⟩ := hyp_spec hM φ ht'H ht'P (rightClosed_H M t' ht'H c)
    have h1 := hfP _ hd
    rw [sub_mul, sub_eq_zero, mul_assoc t' c f, hc, mul_assoc d t' f, ht'f] at h1
    exact ⟨d, h1⟩
  -- F3: right multiplication by `c` is injective on `R t'` once `t' c ≠ 0`
  have hF3 : ∀ c : R, t' * c ≠ 0 → ∀ w ∈ R ∙ t', w * c = 0 → w = 0 := by
    intro c hc w hw hwc
    by_contra hw0
    obtain ⟨d, hd⟩ := exists_eq_mul_of_mem_span hM ht'V hw hw0
    apply hc
    rw [hd, mul_assoc, hwc, mul_zero]
  /- Step 4: the corner. -/
  have hstep4 : ∀ c : R, f * c = c → c * f = c → t' * c ≠ 0 → ∃ c', t' * c * c' = t' := by
    intro c hfc hcf htc
    have hcJ : c ∉ Ring.jacobson R := by
      intro hcJ
      obtain ⟨k, hk⟩ := hnil c hcJ
      have hit : ∀ j : ℕ, t' * c ^ (j + 1) ≠ 0 ∧ t' * c ^ (j + 1) ∈ R ∙ t' := by
        intro j
        induction j with
        | zero =>
          obtain ⟨d, hd⟩ := hF1 c hcf
          exact ⟨by simpa using htc, by rw [zero_add, pow_one, hd]; exact hmemt d⟩
        | succ j ih =>
          rw [pow_succ, ← mul_assoc]
          refine ⟨fun h => ih.1 (hF3 c htc _ ih.2 h), ?_⟩
          obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp ih.2
          obtain ⟨d', hd'⟩ := hF1 c hcf
          rw [← hd, smul_eq_mul, mul_assoc, hd', ← mul_assoc]
          exact hmemt _
      apply (hit k).1
      rw [pow_succ, hk, zero_mul, mul_zero]
    obtain ⟨e, he, hee, he0⟩ :=
      h48 (Ideal.span {c}) fun h => hcJ (h (Ideal.mem_span_singleton_self c))
    obtain ⟨x', rfl⟩ := Ideal.mem_span_singleton'.mp he
    obtain ⟨g, hg⟩ : ∃ g, g = f * x' * c := ⟨_, rfl⟩
    have hgg : IsIdempotentElem g := by
      rw [IsIdempotentElem, hg]
      calc f * x' * c * (f * x' * c) = f * x' * (c * f) * x' * c := by
            simp only [mul_assoc]
        _ = f * ((x' * c) * (x' * c)) := by rw [hcf]; simp only [mul_assoc]
        _ = f * x' * c := by rw [hee.eq, ← mul_assoc]
    have hg0 : g ≠ 0 := by
      intro h0
      apply he0
      calc x' * c = (x' * c) * (x' * c) := hee.eq.symm
        _ = x' * ((c * f) * x' * c) := by rw [hcf]; simp only [mul_assoc]
        _ = x' * (c * g) := by rw [hg]; simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, mul_zero]
    have hgN : ∀ l ∈ L, l * g = 0 := fun l hl => by
      rw [hg, show l * (f * x' * c) = (l * f) * (x' * c) by simp only [mul_assoc], hfN l hl,
        zero_mul]
    have hgf : g * f = g := by rw [hg, mul_assoc (f * x') c f, hcf]
    have htg_eq : t' * g = b * g := by
      rw [ht', hg, show b * f * (f * x' * c) = b * (f * f) * x' * c by simp only [mul_assoc],
        hfe.eq]
      simp only [mul_assoc]
    have htg0 : t' * g ≠ 0 := htg_eq ▸ hclaim g hgN hgg hg0
    have htg : t' * g = t' := by
      obtain ⟨d, hd⟩ := hF1 g hgf
      have hmem : t' * g - t' ∈ R ∙ t' := by
        rw [hd, ← sub_one_mul]; exact hmemt _
      have h0 := hF3 g htg0 _ hmem (by rw [sub_mul, mul_assoc, hgg.eq, sub_self])
      exact sub_eq_zero.mp h0
    obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = f * x' * f := ⟨_, rfl⟩
    have hc₁f : c₁ * f = c₁ := by rw [hc₁, mul_assoc (f * x') f f, hfe.eq]
    have hc₁c : t' * c₁ * c = t' := by
      rw [hc₁]
      calc t' * (f * x' * f) * c = (t' * f) * x' * (f * c) := by simp only [mul_assoc]
        _ = t' * x' * c := by rw [ht'f, hfc]
        _ = (t' * f) * x' * c := by rw [ht'f]
        _ = t' * g := by rw [hg]; simp only [mul_assoc]
        _ = t' := htg
    refine ⟨c₁, ?_⟩
    obtain ⟨d₁, hd₁⟩ := hF1 c hcf
    obtain ⟨d₂, hd₂⟩ := hF1 c₁ hc₁f
    have hmem : t' * c * c₁ - t' ∈ R ∙ t' := by
      rw [hd₁, mul_assoc, hd₂, ← mul_assoc, ← sub_one_mul]; exact hmemt _
    have hzero : (t' * c * c₁ - t') * c = 0 := by
      rw [sub_mul, hd₁, show d₁ * t' * c₁ * c = d₁ * (t' * c₁ * c) by simp only [mul_assoc],
        hc₁c, sub_self]
    exact sub_eq_zero.mp (hF3 c htc _ hmem hzero)
  /- Step 5: `t' R` is a minimal right ideal inside `x R`. -/
  refine ⟨t', ht'0, ⟨y * r₁ * a' * f, by rw [ht', hb, hb₀]; simp only [mul_assoc]⟩, ?_⟩
  rintro z ⟨x₂, rfl⟩ hz0
  obtain ⟨r, hr⟩ := hiii (t' * x₂) (hUr _ ht'U x₂) hz0
  obtain ⟨d, hd⟩ := hyp_spec hM φ ht'H ht'P
    (rightClosed_H M _ (rightClosed_H M t' ht'H x₂) r)
  have h1 : t' * x₂ * r * f = d * t' := by
    have h := hfP _ hd
    rwa [sub_mul, sub_eq_zero, mul_assoc d, ht'f] at h
  have hdt : d * t' ≠ 0 := by
    intro h0
    rw [h0, sub_zero] at hd
    exact hr hd
  obtain ⟨c, hc⟩ : ∃ c, c = f * x₂ * r * f := ⟨_, rfl⟩
  have hfc : f * c = c := by
    rw [hc, show f * (f * x₂ * r * f) = (f * f) * x₂ * r * f by simp only [mul_assoc], hfe.eq]
  have hcf : c * f = c := by rw [hc, mul_assoc (f * x₂ * r) f f, hfe.eq]
  have htc : t' * c = t' * x₂ * r * f := by
    rw [hc]
    calc t' * (f * x₂ * r * f) = (t' * f) * x₂ * r * f := by simp only [mul_assoc]
      _ = t' * x₂ * r * f := by rw [ht'f]
  obtain ⟨c', hc'⟩ := hstep4 c hfc hcf (by rw [htc, h1]; exact hdt)
  refine ⟨r * f * c', ?_⟩
  calc t' = t' * c * c' := hc'.symm
    _ = t' * x₂ * r * f * c' := by rw [htc]
    _ = t' * x₂ * (r * f * c') := by simp only [mul_assoc]

end ZornDual

variable {R : Type u} [Ring R]

/-- In a left dual `I₀` ring with nil Jacobson radical the right socle is essential (left-handed
statement over `Rᵐᵒᵖ`-ideals). -/
theorem ZornDual.isEssential_socle_op (h91 : P_91.toPred R) (h48 : P_48 R)
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) : IsEssential (Ring.socle Rᵐᵒᵖ) := by
  intro K hK
  obtain ⟨xo, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨t, ht0, ⟨q, hq⟩, hmin⟩ :=
    ZornDual.exists_minimal_right h91 h48 hnil (x := xo.unop) (by simpa using hx0)
  have htK : MulOpposite.op t ∈ K := by
    have : MulOpposite.op t = MulOpposite.op q * xo := by
      rw [hq, MulOpposite.op_mul, MulOpposite.op_unop]
    rw [this]; exact Ideal.mul_mem_left K _ hxK
  have hatom : IsAtom (Ideal.span {MulOpposite.op t}) := by
    refine ⟨by simpa [Ideal.span_singleton_eq_bot] using ht0, fun B hB => ?_⟩
    by_contra hB0
    obtain ⟨zo, hzB, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB0
    obtain ⟨co, hco⟩ := Ideal.mem_span_singleton'.mp (hB.le hzB)
    obtain ⟨q', hq'⟩ := hmin zo.unop ⟨co.unop, by rw [← hco]; simp⟩ (by simpa using hz0)
    apply hB.ne
    refine le_antisymm hB.le ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    have : MulOpposite.op t = MulOpposite.op q' * zo := by
      rw [hq', MulOpposite.op_mul, MulOpposite.op_unop]
    rw [this]; exact Ideal.mul_mem_left B _ hzB
  intro h
  have hmem : MulOpposite.op t ∈ Ring.socle Rᵐᵒᵖ ⊓ K := by
    refine ⟨?_, htK⟩
    rw [socle_eq_sSup_atoms]
    exact le_sSup (α := Ideal Rᵐᵒᵖ) hatom (Ideal.mem_span_singleton_self _)
  rw [h, Submodule.mem_bot] at hmem
  exact ht0 (by simpa using hmem)

/-- **T_101139** (matching `T_101139/LOG.yaml`, side codes `0:49 ∧ 2:91 ⟹ 3:101`):
*a Zorn ring (`I₀` with nil `J`) that is left dual has essential right socle.* -/
@[dart_ring_theorem]
theorem T_101139 : P_49 R ∧ P_91.left R → P_101.right R := by
  rintro ⟨⟨h48, hnil⟩, h91⟩
  exact ZornDual.isEssential_socle_op h91 h48 hnil

/-- The left-handed mirror (`0:49 ∧ 3:91 ⟹ 2:101`). -/
theorem T_101139_left : P_49 R ∧ P_91.right R → P_101.left R := by
  rintro ⟨h49, h91⟩
  have h := T_101139 (R := Rᵐᵒᵖ) ⟨P_49.symmetric h49, h91⟩
  exact P_101.well_defined (RingEquiv.opOp R).symm h

end DartLean
