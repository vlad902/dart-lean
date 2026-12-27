module

public import DartLean.Slop.Divisibility.PIRSerial
public import DartLean.Slop.RingProperties.P_25.Meta
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.RingProperties.P_71.Def

@[expose] public section

universe u

namespace DartLean

/-! # Semihereditary semiperfect semiprime rings of finite uniform dimension are serial

The hard half of Faith, *Algebra II*, "Note on Warfield's paper" (p. 248): a semiperfect,
semiprime ring with finite left uniform dimension that is left semihereditary is left serial.
Everything is elementwise; no classical quotient ring and no Krull–Schmidt theorem is used.

* `mul_eq_zero_of_projective` — for a local idempotent `e` and `0 ≠ c ∈ eR` with `Rc`
  projective, right multiplication by `c` is injective on `Re` (the section of `Re ↠ Rc` gives an
  idempotent of the local corner `eRe`, which must be `e`).  In particular `eRe` is a domain.
* `span_inf_span_ne_bot` — `Re` is **uniform**: if `Ra ∩ Rb = 0` inside `Re`, semiprimeness
  gives `0 ≠ c, d ∈ eRe` with `Rc ∩ Rd = 0`, and then the left ideals `R d cᵏ` are independent,
  contradicting finite uniform dimension.
* `span_le_or_le` — `Re` is **uniserial**: `L = Rx + Ry ⊆ Re` is projective, so a dual-basis
  coordinate followed by `· f` (`f` from a sum of local idempotents equal to `1`) maps `L` onto
  `Rf`; uniformity makes this map injective, so `L ≅ Rf` is cyclic and local, and one of `x`, `y`
  generates `L`.
* `P_77_left_of_P_71_left` — assemble with a complete orthogonal family of local idempotents
  (semipotent + orthogonally finite). -/

namespace SemihereditarySerial

open ContKasch

variable {R : Type u} [Ring R]

/-- **Right multiplication by `c ∈ eR` is injective on `Re`** when `e` is a local idempotent,
`c ≠ 0` and `Rc` is projective. -/
theorem mul_eq_zero_of_projective {e c : R} (he : IsLocalIdempotent e) (hec : e * c = c)
    (hc : c ≠ 0) (hproj : Module.Projective R (Ideal.span ({c} : Set R))) {v : R}
    (hve : v * e = v) (hvc : v * c = 0) : v = 0 := by
  let π : R →ₗ[R] Ideal.span ({c} : Set R) :=
    (LinearMap.toSpanSingleton R R c).codRestrict _
      (fun r => Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self c))
  have hπ : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨r, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hπs : ∀ y, π (s y) = y := fun y => by
    rw [← LinearMap.comp_apply, hs, LinearMap.id_apply]
  set c' : Ideal.span ({c} : Set R) := ⟨c, Ideal.mem_span_singleton_self c⟩ with hc'
  set g : R := s c' with hg
  have hsr : ∀ r : R, s (r • c') = r * g := fun r => by rw [map_smul, smul_eq_mul]
  have hgc : g * c = c := by
    have : (s c') • c = c := congrArg Subtype.val (hπs c')
    simpa [smul_eq_mul] using this
  have hcoe : ∀ r : R, r * c = c → r • c' = c' := fun r h => Subtype.ext (by simpa using h)
  have heg : e * g = g := by rw [← hsr, hcoe e hec]
  have hgeg : g * e * g = g := by
    rw [← hsr, hcoe _ (by rw [mul_assoc, hec, hgc])]
  have ht : IsIdempotentElem (g * e) := by
    change g * e * (g * e) = g * e
    rw [← mul_assoc, hgeg]
  have ht0 : g * e ≠ 0 := fun h0 => hc (by
    rw [← hgc, ← hec, ← mul_assoc, h0, zero_mul])
  have hte : g * e = e := eq_of_isIdempotentElem he ht (by rw [← mul_assoc, heg])
    (by rw [mul_assoc, he.isIdempotentElem.eq]) ht0
  have hvg : v * g = 0 := by
    rw [← hsr]
    have : v • c' = 0 := Subtype.ext (by simpa using hvc)
    rw [this, map_zero]
  rw [← hve, ← hte, ← mul_assoc, hvg, zero_mul]

/-- In a semiprime ring a nonzero `a ∈ Re` has a nonzero multiple `e x a ∈ eRe`. -/
theorem exists_mul_ne_zero (h11 : P_11 R) {e a : R} (hae : a * e = a) (ha : a ≠ 0) :
    ∃ x : R, e * x * a ≠ 0 := by
  by_contra h
  push Not at h
  exact ha (h11 a fun r => by
    calc a * r * a = a * e * r * a := by rw [hae]
      _ = a * (e * r * a) := by simp only [mul_assoc]
      _ = 0 := by rw [h r, mul_zero])

/-- **`Re` is uniform** for a local idempotent `e` of a semiprime ring of finite left uniform
dimension whose principal left ideals are projective. -/
theorem span_inf_span_ne_bot (h11 : P_11 R) (h85 : P_85.left R) (h71 : P_71.left R)
    {e a b : R} (he : IsLocalIdempotent e) (hae : a * e = a) (hbe : b * e = b) (ha : a ≠ 0)
    (hb : b ≠ 0) : Ideal.span ({a} : Set R) ⊓ Ideal.span {b} ≠ ⊥ := by
  intro hbot
  obtain ⟨x, hc⟩ := exists_mul_ne_zero h11 hae ha
  obtain ⟨y, hd⟩ := exists_mul_ne_zero h11 hbe hb
  set c := e * x * a with hcdef
  set d := e * y * b with hddef
  have hee := he.isIdempotentElem.eq
  have hec : e * c = c := by rw [hcdef, ← mul_assoc, ← mul_assoc, hee]
  have hce : c * e = c := by rw [hcdef, mul_assoc, hae]
  have hde : d * e = d := by rw [hddef, mul_assoc, hbe]
  have hcd : ∀ z, z ∈ Ideal.span ({c} : Set R) → z ∈ Ideal.span ({d} : Set R) → z = 0 := by
    intro z hzc hzd
    have h1 : z ∈ Ideal.span ({a} : Set R) := by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hzc
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a))
    have h2 : z ∈ Ideal.span ({b} : Set R) := by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hzd
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b))
    have : z ∈ Ideal.span ({a} : Set R) ⊓ Ideal.span {b} := ⟨h1, h2⟩
    rw [hbot] at this
    exact this
  have hK : ∀ v : R, v * e = v → v * c = 0 → v = 0 := fun v hve hvc =>
    mul_eq_zero_of_projective he hec hc (h71 _ (Submodule.fg_span_singleton c)) hve hvc
  let g : ℕ → R := fun k => d * c ^ k
  have hgsucc : ∀ k, g (k + 1) = g k * c := fun k => by simp only [g, pow_succ, mul_assoc]
  have hge : ∀ k, g k * e = g k := by
    intro k
    induction k with
    | zero => simpa [g] using hde
    | succ k _ => rw [hgsucc, mul_assoc, hce]
  have hg0 : ∀ k, g k ≠ 0 := by
    intro k
    induction k with
    | zero => simpa [g] using hd
    | succ k ih => exact fun h0 => ih (hK _ (hge k) (by rw [← hgsucc]; exact h0))
  -- the key independence statement
  have hind : ∀ n (r : ℕ → R), ∑ k ∈ Finset.range n, r k * g k = 0 →
      ∀ k < n, r k * g k = 0 := by
    intro n
    induction n with
    | zero => intro r _ k hk; omega
    | succ n ih =>
      intro r hr k hk
      rw [Finset.sum_range_succ'] at hr
      set V := ∑ k ∈ Finset.range n, r (k + 1) * g k with hV
      have hsplit : ∑ k ∈ Finset.range n, r (k + 1) * g (k + 1) = V * c := by
        rw [hV, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by simp only [g, pow_succ, mul_assoc]
      rw [hsplit] at hr
      have hg00 : g 0 = d := by simp [g]
      rw [hg00] at hr
      have hVc : V * c = 0 := by
        refine hcd _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self c)) ?_
        rw [eq_neg_of_add_eq_zero_left hr]
        exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self d))
      have hVe : V * e = V := by
        rw [hV, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, hge]
      have hV0 : V = 0 := hK V hVe hVc
      have hr0 : r 0 * d = 0 := by rw [hVc, zero_add] at hr; exact hr
      rcases k with _ | k
      · rw [hg00]; exact hr0
      · have := ih (fun k => r (k + 1)) hV0 k (by omega)
        rw [hgsucc, ← mul_assoc, this, zero_mul]
  refine h85 ⟨fun k => Ideal.span {g k}, fun k h => hg0 k (Ideal.span_singleton_eq_bot.mp h), ?_⟩
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  set n := s.sup id + 1
  have hsn : s ⊆ Finset.range n := fun k hk => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hmem : ∀ k, ∃ r : R, (if k ∈ s then v k else 0) = r * g k := by
    intro k
    split_ifs with hk
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hv k hk)
      exact ⟨r, hr.symm⟩
    · exact ⟨0, by rw [zero_mul]⟩
  choose r hr using hmem
  have hsum' : ∑ k ∈ Finset.range n, r k * g k = 0 := by
    rw [← Finset.sum_congr rfl fun k _ => hr k, ← Finset.sum_subset hsn
      (fun k _ hk => by rw [ite_eq_right hk]), ← hsum]
    exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk]
  have := hind n r hsum' i (Finset.mem_range.mp (hsn hi))
  rw [← hr, ite_eq_left hi] at this
  exact this

/-- **`Re` is uniserial (elementwise)**: for a local idempotent `e` and `x, y ∈ Re`, one of
`Rx`, `Ry` contains the other.  Needs a finite family of local idempotents summing to `1`. -/
theorem span_le_or_le (h11 : P_11 R) (h85 : P_85.left R) (h71 : P_71.left R) {n : ℕ}
    {ε : Fin n → R} (hsum : ∑ i, ε i = 1) (hloc : ∀ i, IsLocalIdempotent (ε i))
    {e x y : R} (he : IsLocalIdempotent e) (hxe : x * e = x) (hye : y * e = y) :
    Ideal.span ({x} : Set R) ≤ Ideal.span {y} ∨ Ideal.span ({y} : Set R) ≤ Ideal.span {x} := by
  classical
  by_cases hx0 : x = 0
  · left; rw [hx0, Ideal.span_singleton_eq_bot.mpr rfl]; exact bot_le
  by_cases hy0 : y = 0
  · right; rw [hy0, Ideal.span_singleton_eq_bot.mpr rfl]; exact bot_le
  set L : Ideal R := Ideal.span {x} ⊔ Ideal.span {y} with hLdef
  have hxL : x ∈ L := Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
  have hyL : y ∈ L := Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)
  have hLe : ∀ l ∈ L, l * e = l := by
    intro l hl
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hl
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    rw [add_mul, mul_assoc, hxe, mul_assoc, hye]
  have hproj : Module.Projective R L :=
    h71 L ((Submodule.fg_span_singleton x).sup (Submodule.fg_span_singleton y))
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hproj
  have hrepr : ∀ l : L, (l : R) = ∑ m ∈ (s l).support, s l m * (m : R) := by
    intro l
    have := congrArg Subtype.val (LinearMap.congr_fun hs l)
    rw [LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum] at this
    simpa [Submodule.coe_sum] using this.symm
  -- some coordinate is not in `J` after multiplying by some `ε i`
  have hex : ∃ (l m : L) (i : Fin n), s l m * ε i ∉ Ring.jacobson R := by
    by_contra hcon
    push Not at hcon
    have hJ : ∀ l m : L, s l m ∈ Ring.jacobson R := fun l m => by
      rw [← mul_one (s l m), ← hsum, Finset.mul_sum]
      exact Submodule.sum_mem _ fun i _ => hcon l m i
    have hle : L ≤ Ring.jacobson R • L := by
      intro l hl
      rw [show l = _ from hrepr ⟨l, hl⟩]
      exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem_smul (hJ _ _) m.property
    have := Submodule.FG.eq_bot_of_le_jacobson_smul
      ((Submodule.fg_span_singleton x).sup (Submodule.fg_span_singleton y)) hle
    have hxbot : x ∈ (⊥ : Ideal R) := by rw [← this]; exact hxL
    exact hx0 ((Submodule.mem_bot R).mp hxbot)
  obtain ⟨l₀, m, i, hnot⟩ := hex
  set f := ε i with hfdef
  have hf : IsLocalIdempotent f := hloc i
  have hff : f * f = f := hf.isIdempotentElem.eq
  let φ : L →ₗ[R] R := FunLike.evalLinearMap R (L →₀ R) m ∘ₗ s
  have hφ : ∀ l, φ l = s l m := fun _ => rfl
  -- a left inverse of `φ l₀ * f` modulo the corner
  obtain ⟨t, ht⟩ := exists_sub_mem_of_not_mem hf (x := φ l₀) hnot
  set p := f * t * (φ l₀ * f) with hpdef
  have hfp : f * p = p := by rw [hpdef]; simp only [← mul_assoc, hff]
  have hpf : p * f = p := by rw [hpdef]; simp only [mul_assoc, hff]
  have hpJ : p ∉ Ring.jacobson R := fun hp => hf.not_mem_jacobson (by
    have : f - p ∈ Ring.jacobson R := by
      rw [show f - p = f * (f - t * (φ l₀ * f)) by rw [mul_sub, hff, hpdef, mul_assoc]]
      exact Ideal.mul_mem_left _ _ ht
    simpa using Ideal.add_mem _ this hp)
  obtain ⟨w', -, -, -, hw'⟩ := (hf.mem_jacobson_or_isUnit p hfp hpf).resolve_left hpJ
  have hw'' : w' * p = f := hw'
  set w := w' * f * t with hwdef
  have hw : w * (φ l₀ * f) = f := by
    calc w * (φ l₀ * f) = w' * p := by rw [hwdef, hpdef]; simp only [mul_assoc]
      _ = f := hw''
  set z₀ : L := (f * w) • l₀ with hz₀
  have hφz : φ z₀ * f = f := by
    rw [hz₀, map_smul, smul_eq_mul, mul_assoc, mul_assoc, hw, hff]
  have hfz : f * (z₀ : R) = z₀ := by
    rw [hz₀, Submodule.coe_smul, smul_eq_mul, ← mul_assoc, ← mul_assoc, hff]
  have hz0 : (z₀ : R) ≠ 0 := fun h0 => hf.ne_zero (by
    have : z₀ = 0 := Subtype.ext h0
    rw [← hφz, this, map_zero, zero_mul])
  -- injectivity of `l ↦ φ l * f` on `L`
  have hinj : ∀ k : L, φ k * f = 0 → (k : R) = 0 := by
    intro k hk
    by_contra hk0
    obtain ⟨u, ⟨hu1, hu2⟩, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (span_inf_span_ne_bot h11 h85 h71 he (hLe k k.property) (hLe z₀ z₀.property) hk0 hz0)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hu1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hu2
    have hab : a • k = b • z₀ := Subtype.ext (by simp [hb])
    have hbf : b * f = 0 := by
      have := congrArg (fun q => φ q * f) hab
      simp only [map_smul, smul_eq_mul, mul_assoc, hk, hφz, mul_zero] at this
      exact this.symm
    apply hu0
    rw [← hb, ← hfz, ← mul_assoc, hbf, zero_mul]
  have hrep : ∀ l : L, (l : R) = (φ l * f) * z₀ := by
    intro l
    have := hinj (l - (φ l * f) • z₀) (by
      rw [map_sub, map_smul, smul_eq_mul, sub_mul, mul_assoc, mul_assoc, hφz, hff, sub_self])
    rw [Submodule.coe_sub, Submodule.coe_smul, smul_eq_mul, sub_eq_zero] at this
    exact this
  -- `z₀ = a x + b y`
  obtain ⟨p', hp', q', hq', hpq⟩ := Submodule.mem_sup.mp z₀.property
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hp'
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hq'
  set X : L := ⟨x, hxL⟩
  set Y : L := ⟨y, hyL⟩
  have hz₀XY : z₀ = a • X + b • Y := Subtype.ext (by simp [X, Y, hpq])
  have hX : x = φ X * f * z₀ := hrep X
  have hY : y = φ Y * f * z₀ := hrep Y
  have hXf : φ X * f * f = φ X * f := by rw [mul_assoc, hff]
  have hYf : φ Y * f * f = φ Y * f := by rw [mul_assoc, hff]
  have hfsum : f = f * a * (φ X * f) + f * b * (φ Y * f) := by
    have := hφz
    rw [hz₀XY, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, add_mul] at this
    calc f = f * f := hff.symm
      _ = f * (a * φ X * f + b * φ Y * f) := by rw [this]
      _ = _ := by simp only [mul_add, mul_assoc]
  by_cases hP : f * a * (φ X * f) ∈ Ring.jacobson R
  · -- then `f * b * (φ Y * f)` is invertible in the corner, so `Rz₀ = Ry`
    have hQ : f * b * (φ Y * f) ∉ Ring.jacobson R := fun hQ => hf.not_mem_jacobson (by
      rw [hfsum]; exact Ideal.add_mem _ hP hQ)
    obtain ⟨v, -, -, -, hv⟩ := (hf.mem_jacobson_or_isUnit _ (by simp only [← mul_assoc, hff])
      (by rw [mul_assoc, hYf])).resolve_left hQ
    left
    rw [Ideal.span_singleton_le_iff_mem, hX, Ideal.mem_span_singleton']
    refine ⟨φ X * f * (v * f * b), ?_⟩
    calc φ X * f * (v * f * b) * y = φ X * f * (v * (f * b * (φ Y * f)) * z₀) := by
          rw [hY]; simp only [mul_assoc]
      _ = φ X * f * z₀ := by rw [hv, hfz]
  · obtain ⟨v, -, -, -, hv⟩ := (hf.mem_jacobson_or_isUnit _ (by simp only [← mul_assoc, hff])
      (by rw [mul_assoc, hXf])).resolve_left hP
    right
    rw [Ideal.span_singleton_le_iff_mem, hY, Ideal.mem_span_singleton']
    refine ⟨φ Y * f * (v * f * a), ?_⟩
    calc φ Y * f * (v * f * a) * x = φ Y * f * (v * (f * a * (φ X * f)) * z₀) := by
          rw [hX]; simp only [mul_assoc]
      _ = φ Y * f * z₀ := by rw [hv, hfz]

/-- The left ideals below `Re` form a chain. -/
theorem lchain (h11 : P_11 R) (h85 : P_85.left R) (h71 : P_71.left R) {n : ℕ}
    {ε : Fin n → R} (hsum : ∑ i, ε i = 1) (hloc : ∀ i, IsLocalIdempotent (ε i))
    {e : R} (he : IsLocalIdempotent e) (N N' : Ideal R) (hN : N ≤ Ideal.span {e})
    (hN' : N' ≤ Ideal.span {e}) : N ≤ N' ∨ N' ≤ N := by
  have hmem : ∀ z ∈ Ideal.span ({e} : Set R), z * e = z := fun z hz => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [mul_assoc, he.isIdempotentElem.eq]
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨u, hu, hu'⟩, ⟨u', hv, hv'⟩⟩ :=
    And.intro (Set.not_subset.mp hcon.1) (Set.not_subset.mp hcon.2)
  rcases span_le_or_le h11 h85 h71 hsum hloc he (hmem u (hN hu)) (hmem u' (hN' hv)) with h | h
  · exact hu' (Ideal.span_le.mp (h.trans ((Ideal.span_singleton_le_iff_mem _).mpr hv))
      (Set.mem_singleton u))
  · exact hv' (Ideal.span_le.mp (h.trans ((Ideal.span_singleton_le_iff_mem _).mpr hu))
      (Set.mem_singleton u'))

/-- **A semiperfect semiprime ring with finite left uniform dimension and all finitely generated
left ideals projective is left serial.** -/
theorem P_77_left_of_P_71_left (h25 : P_25 R) (h11 : P_11 R) (h85 : P_85.left R)
    (h71 : P_71.left R) : P_77.left R := by
  have hI0 := isSemipotentRing_of_p25 h25
  have horth := orthogonallyFinite_of_no_infinite_iSupIndep h85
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
    rw [List.pairwise_iff_getElem] at hpair
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact (hpair i j i.isLt j.isLt h).1
    · exact (hpair j i j.isLt i.isLt h).2
  exact PIRSerial.P_77_left_of_completeOrthogonalIdempotents hcoi fun i N N' hN hN' =>
    lchain h11 h85 h71 hsum hlocε (hlocε i) N N' hN hN'

end SemihereditarySerial

end DartLean
