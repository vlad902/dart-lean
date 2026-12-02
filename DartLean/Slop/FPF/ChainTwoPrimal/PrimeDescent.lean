module

public import DartLean.Slop.Radicals.FibredChainCore
public import DartLean.Slop.Distributive.DistributiveChainTwoPrimal
public import DartLean.Slop.Radicals.LocalRingBasic

@[expose] public section

/-! # Principal coset descent in a prime right chain ring

The descent uses the ring identity `FibredChain.step4`. Its successor can be steered
into a specified nonzero principal direction. At limits, it only needs common points
for chains whose directions can continue to shrink in a prescribed order.
-/

namespace DartLean.ChainFPF

open FibredChain ChainTwoPrimal

universe u v

variable {T : Type u} [Ring T]

private theorem isJ_of_nonunit [IsLocalRing T] {z : T} (hz : ¬ IsUnit z) : IsJ z :=
  mem_jacobson_iff_isUnit.mp (IsLocalRing.mem_jacobson_of_not_isUnit hz)

private theorem factor (hc : RChain T)
    (hp : ∀ a b : T, a ≠ 0 → b ≠ 0 → ∃ r, a * r * b ≠ 0)
    {t y : T} (ht2 : t * t = 0) (hy : y ≠ 0) :
    ∃ a b, t = a * y * b := by
  by_contra! h
  have hh (a : T) : ∃ b, a * y = t * b := by
    rcases hc (a * y) t with h' | ⟨b, hb⟩
    · exact h'
    · exact (h a b hb).elim
  obtain ⟨b, hb⟩ := hh 1
  rw [one_mul] at hb
  obtain ⟨r, hr⟩ := hp y y hy hy
  obtain ⟨c, hcr⟩ := hh (b * r)
  apply hr
  calc y * r * y = t * ((b * r) * y) := by
        exact congrArg (fun z => z * r * y) hb |>.trans (by simp only [mul_assoc])
    _ = 0 := by rw [hcr, ← mul_assoc, ht2, zero_mul]

private theorem belongs (hc : RChain T) {t a n r : T} (ha : t * a ≠ 0)
    (hn : t * n = t * a * r) : ∃ b, n = a * b := by
  rcases hc (n - a * r) a with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨b + r, by rw [mul_add, ← hb, sub_add_cancel]⟩
  · exact (ha (by rw [hb, ← mul_assoc, mul_sub, hn, mul_assoc, sub_self, zero_mul])).elim

private structure PreState (t x : T) where
  w : T
  z : T
  a : T
  s : T
  hw : IsUnit w
  hz : IsJ z
  hs : ∃ b c, s = b * t * c
  ha : t * a ≠ 0
  heq : w * x * a = z * s

private def PreState.IsState {t x : T} (σ : PreState t x) : Prop :=
  ∃ r, σ.z = t * σ.a * r

private def PreState.Le {t x : T} (σ τ : PreState t x) : Prop :=
  CosetLE σ.w σ.z τ.w τ.z ∧ ∃ r, σ.a = τ.a * r

private theorem PreState.Le.trans {t x : T} {σ τ ρ : PreState t x}
    (hστ : σ.Le τ) (hτρ : τ.Le ρ) : σ.Le ρ := by
  obtain ⟨h₁, c, hc⟩ := hστ
  obtain ⟨h₂, d, hd⟩ := hτρ
  exact ⟨h₁.trans h₂, d * c, by rw [hc, hd, mul_assoc]⟩

private theorem PreState.xa_ne_zero (hc : RChain T)
    {t x : T} (ht2 : t * t = 0) (hxt : x * t ≠ 0) (σ : PreState t x) :
    x * σ.a ≠ 0 := by
  obtain ⟨b, hb⟩ := belongs hc σ.ha (by rw [ht2, mul_zero] : t * t = t * σ.a * 0)
  intro h
  exact hxt (by rw [hb, ← mul_assoc, h, zero_mul])

private theorem PreState.z_ne_zero (hc : RChain T)
    {t x : T} (ht2 : t * t = 0) (hxt : x * t ≠ 0) (σ : PreState t x) :
    σ.z ≠ 0 := by
  intro hz
  have h := σ.heq
  rw [hz, zero_mul, mul_assoc] at h
  exact σ.xa_ne_zero hc ht2 hxt (σ.hw.mul_right_eq_zero.mp h)

private theorem nextState (hc : RChain T)
    (hp : ∀ a b : T, a ≠ 0 → b ≠ 0 → ∃ r, a * r * b ≠ 0)
    {t x : T} (hJt : IsJ t) (ht2 : t * t = 0) (hxt : x * t ≠ 0)
    (σ : PreState t x) {d : T} (hd : d ≠ 0) :
    ∃ τ : PreState t x, τ.IsState ∧ τ.Le σ ∧ ∃ r, τ.z = d * r := by
  obtain ⟨w, z, a, s, hw, hz, hs, ha, heq⟩ := σ
  obtain ⟨W, rfl⟩ := hw
  set X := x * a
  have hX : X ≠ 0 := PreState.xa_ne_zero hc ht2 hxt ⟨W, z, a, s, W.isUnit, hz, hs, ha, heq⟩
  have hWX : (W : T) * X ≠ 0 := fun h => hX (W.isUnit.mul_right_eq_zero.mp h)
  have ht : t ≠ 0 := by intro h; exact hxt (by rw [h, mul_zero])
  have pick (A B : T) (hA : A ≠ 0) (hB : B ≠ 0) :
      ∃ c : T, c ≠ 0 ∧ (∃ r, c = A * r) ∧ (∃ r, c = B * r) := by
    rcases hc A B with h | h
    · exact ⟨A, hA, ⟨1, by simp⟩, h⟩
    · exact ⟨B, hB, h, ⟨1, by simp⟩⟩
  obtain ⟨c, hc₀, ⟨r, hr⟩, ⟨g, hg⟩⟩ := pick ((W : T) * X) (t * a) hWX ha
  obtain ⟨_, he₀, ⟨p, hp₁⟩, hd'⟩ := pick c d hc₀ hd
  set h₁ := r * p
  have h₁eq : (W : T) * X * h₁ = c * p := by simp only [h₁, hr, mul_assoc]
  have h₁ne : X * h₁ ≠ 0 := by
    intro h
    exact he₀ (by rw [hp₁, ← h₁eq, mul_assoc, h, mul_zero])
  obtain ⟨γ, hγ⟩ := hp (X * h₁) t h₁ne ht
  set b := h₁ * γ * t
  have hb : IsJ b := hJt.mul_left _
  have hXb : X * b ≠ 0 := by simpa only [b, mul_assoc] using hγ
  have hwX : (W : T) * X = z * s := by simpa only [X, mul_assoc] using heq
  have hq : IsJ ((↑W⁻¹ : T) * z) := hz.mul_left _
  have hXs : X = (↑W⁻¹ : T) * z * s := by
    rw [mul_assoc, ← hwX, ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨A, B, hAB⟩ := factor hc hp ht2 hXb
  obtain ⟨C, E, hCE⟩ := hs
  have hs' : s = (C * A) * (X * b) * (B * E) := by
    rw [hCE, hAB]
    simp only [mul_assoc]
  obtain ⟨P, K, hPK⟩ := step4 hq hb hXs hs'
  let τ : PreState t x :=
    { w := W - z * P
      z := (W : T) * X * h₁
      a := a
      s := γ * t * K
      hw := by simpa [sub_eq_add_neg] using hz.isUnit_add W.isUnit (-P)
      hz := by rw [hwX]; exact (hz.mul_right s).mul_right h₁
      hs := ⟨γ, K, rfl⟩
      ha := ha
      heq := by
        rw [mul_assoc, ← show X = x * a from rfl, sub_mul, hwX, mul_assoc z P, ← mul_sub]
        rw [show s - P * X = s * b * K by rw [sub_eq_iff_eq_add, add_comm, ← hPK]]
        simp only [b, mul_assoc] }
  have hzdir : τ.z = c * p := h₁eq
  refine ⟨τ, ⟨g * p, by rw [hzdir, hg, mul_assoc]⟩,
    ⟨⟨⟨-P, by simp [τ, sub_eq_add_neg]⟩, ⟨s * h₁, ?_⟩⟩, ⟨1, by simp [τ]⟩⟩, ?_⟩
  · change (W : T) * X * h₁ = z * (s * h₁)
    rw [hwX, mul_assoc]
  · rwa [hzdir, ← hp₁]

private theorem lowerPreState (hc : RChain T)
    (hp : ∀ a b : T, a ≠ 0 → b ≠ 0 → ∃ r, a * r * b ≠ 0)
    {t x : T} (ht2 : t * t = 0) (hJx : IsJ x) (hxt : x * t ≠ 0)
    {ι : Type u} [Nonempty ι] (σ : ι → PreState t x)
    (hs : ∀ i, (σ i).IsState) (y : T) (hy : ∀ i, ∃ r, y - (σ i).w = (σ i).z * r) :
    ∃ π : PreState t x, ∀ i, π.Le (σ i) := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  have hyU : IsUnit y := by
    obtain ⟨r, hr⟩ := hy i₀
    rw [show y = (σ i₀).w + (σ i₀).z * r by rw [← hr]; abel]
    exact (σ i₀).hz.isUnit_add (σ i₀).hw r
  have hyxa (i : ι) : ∃ r, y * x * (σ i).a = (σ i).z * r := by
    obtain ⟨r, hr⟩ := hy i
    refine ⟨(σ i).s + r * x * (σ i).a, ?_⟩
    rw [show y = (σ i).w + (σ i).z * r by rw [← hr]; abel,
      add_mul, add_mul, (σ i).heq, mul_add]
    simp only [mul_assoc]
  have hyxt (i : ι) : ∃ r, y * x * t = t * (σ i).a * r := by
    obtain ⟨r, hr⟩ := hyxa i
    obtain ⟨u, hu⟩ := belongs hc (σ i).ha (by rw [ht2, mul_zero] : t * t = t * (σ i).a * 0)
    obtain ⟨k, hk⟩ := hs i
    refine ⟨k * r * u, ?_⟩
    calc y * x * t = y * x * (σ i).a * u := by rw [mul_assoc (y * x), ← hu]
      _ = (σ i).z * r * u := by rw [hr]
      _ = t * (σ i).a * (k * r * u) := by rw [hk]; simp only [mul_assoc]
  obtain ⟨n, hn⟩ := hyxt i₀
  set a := (σ i₀).a * n
  have hta : t * a = y * x * t := by rw [hn, mul_assoc]
  have hta₀ : t * a ≠ 0 := by
    rw [hta, mul_assoc]
    exact fun h => hxt (hyU.mul_right_eq_zero.mp h)
  have ht : t ≠ 0 := by intro h; exact hxt (by rw [h, mul_zero])
  obtain ⟨γ, hγ⟩ := hp (t * a) t hta₀ ht
  let π : PreState t x :=
    ⟨y, y * x * a, a * (γ * t), γ * t, hyU, (hJx.mul_left y).mul_right a,
      ⟨γ, 1, by simp⟩, by simpa only [mul_assoc] using hγ, by simp only [mul_assoc]⟩
  refine ⟨π, fun i => ?_⟩
  obtain ⟨r, hr⟩ := hyxt i
  obtain ⟨b, hb⟩ := belongs hc (σ i).ha (hta.trans hr)
  obtain ⟨p, hp⟩ := hyxa i
  refine ⟨⟨hy i, ⟨p * b, ?_⟩⟩, ⟨b * (γ * t), ?_⟩⟩
  · change y * x * a = _
    rw [hb, ← mul_assoc, hp, mul_assoc]
  · change a * (γ * t) = _
    rw [hb, mul_assoc]

/-- A prime right chain ring with a nonzero square-zero element admits arbitrarily
decreasing principal coset chains. A height that strictly increases under suitable
steering suffices to obtain a contradiction if such chains have common points. -/
theorem false_of_squareZero [IsLocalRing T] {H : Type v} [Preorder H] (height : T → H)
    (hc : RChain T) (hp : ∀ a b : T, a ≠ 0 → b ≠ 0 → ∃ r, a * r * b ≠ 0)
    (hmono : ∀ {a b : T}, a ≠ 0 → (∃ r, a = b * r) → height b ≤ height a)
    (hsteer : ∀ z ≠ 0, ∃ d ≠ 0, ∀ a ≠ 0, (∃ r, a = d * r) → height z < height a)
    (hcompact : ∀ {ι : Type u} (w z : ι → T), (∀ i, z i ≠ 0) →
      (∀ i j, CosetLE (w i) (z i) (w j) (z j) ∨ CosetLE (w j) (z j) (w i) (z i)) →
      (∀ i, ∃ j, CosetLE (w j) (z j) (w i) (z i) ∧ height (z i) < height (z j)) →
      ∃ y, ∀ i, ∃ r, y - w i = z i * r)
    {t : T} (ht : t ≠ 0) (ht2 : t * t = 0) : False := by
  classical
  have ht' : ¬ IsUnit t := fun h => ht (h.mul_right_eq_zero.mp ht2)
  have hJt := isJ_of_nonunit ht'
  obtain ⟨γ, hγ⟩ := hp t t ht ht
  set x := t * γ
  have hxt : x * t ≠ 0 := hγ
  have hJx : IsJ x := hJt.mul_right γ
  let init : PreState t x :=
    ⟨1, x, γ * t, γ * t, isUnit_one, hJx, ⟨γ, 1, by simp⟩,
      by simpa only [x, mul_assoc] using hγ, by simp⟩
  obtain ⟨σ₀, hσ₀, -⟩ := nextState hc hp hJt ht2 hxt init one_ne_zero
  let State := {σ : PreState t x // σ.IsState}
  -- Order states by reverse coset inclusion with strict height growth.
  let rel (σ τ : State) := σ = τ ∨ (τ.val.Le σ.val ∧ height σ.val.z < height τ.val.z)
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded (α := State) (r := rel)
    (fun C hC => by
      by_cases hne : C.Nonempty
      · by_cases hmax : ∃ σ ∈ C, ∀ τ ∈ C, rel τ σ
        · exact ⟨hmax.choose, hmax.choose_spec.2⟩
        have hprogress (i : C) : ∃ j : C, rel i.val j.val ∧ i.val ≠ j.val := by
          by_contra! h
          apply hmax
          refine ⟨i.val, i.property, fun τ hτ => ?_⟩
          by_cases hτi : τ = i.val
          · exact Or.inl hτi
          exact (hC hτ i.property hτi).resolve_right (fun hr => hτi (h ⟨τ, hτ⟩ hr).symm)
        have : Nonempty C := ⟨⟨hne.choose, hne.choose_spec⟩⟩
        obtain ⟨y, hy⟩ := hcompact (ι := C) (fun i => i.val.val.w) (fun i => i.val.val.z)
          (fun i => i.val.val.z_ne_zero hc ht2 hxt)
          (fun i j => by
            by_cases hij : i.val = j.val
            · exact Or.inl (hij ▸ CosetLE.refl _ _)
            rcases hC i.property j.property hij with h | h
            · exact Or.inr ((h.resolve_left hij).1.1)
            · exact Or.inl ((h.resolve_left (fun h => hij h.symm)).1.1))
          (fun i => by
            obtain ⟨j, hj, hne⟩ := hprogress i
            exact ⟨j, (hj.resolve_left hne).1.1, (hj.resolve_left hne).2⟩)
        obtain ⟨π, hπ⟩ := lowerPreState hc hp ht2 hJx hxt (fun i : C => i.val.val)
          (fun i => i.val.property) y hy
        obtain ⟨τ, hτ, hτπ, -⟩ := nextState hc hp hJt ht2 hxt π one_ne_zero
        refine ⟨⟨τ, hτ⟩, fun σ hσ => Or.inr ⟨hτπ.trans (hπ ⟨σ, hσ⟩), ?_⟩⟩
        obtain ⟨j, hj, hne⟩ := hprogress ⟨σ, hσ⟩
        exact (hj.resolve_left hne).2.trans_le
          (hmono (τ.z_ne_zero hc ht2 hxt) (hτπ.trans (hπ j)).1.2)
      · exact ⟨⟨σ₀, hσ₀⟩, fun σ hσ => (hne ⟨σ, hσ⟩).elim⟩)
    (fun h₁ h₂ => by
      rcases h₁ with rfl | ⟨h₁, h₁'⟩
      · exact h₂
      rcases h₂ with rfl | ⟨h₂, h₂'⟩
      · exact Or.inr ⟨h₁, h₁'⟩
      exact Or.inr ⟨h₂.trans h₁, h₁'.trans h₂'⟩)
  obtain ⟨d, hd, hd'⟩ := hsteer m.val.z (m.val.z_ne_zero hc ht2 hxt)
  obtain ⟨τ, hτ, hτm, hτd⟩ := nextState hc hp hJt ht2 hxt m.val hd
  have hlt := hd' τ.z (τ.z_ne_zero hc ht2 hxt) hτd
  rcases hm (⟨τ, hτ⟩ : State) (Or.inr ⟨hτm, hlt⟩) with heq | ⟨_, hgt⟩
  · exact hlt.ne (congrArg (fun σ : State => height σ.val.z) heq).symm
  · exact lt_asymm hlt hgt
end DartLean.ChainFPF
