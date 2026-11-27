module

public import DartLean.Slop.RingTheorems.T_100475
public import DartLean.Slop.RingTheorems.T_100382
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_94.Def


/-!
# FPF rings with abelian exchange top are Ore (on the FPF side)

**Main theorem** (left-handed form, `AbelianTopFPF.P_94_left`): if `R` is left FPF and `R ⧸ J(R)`
is an abelian exchange ring, then `R` is left Ore.  Everything is phrased for left modules;
`l(x)` and `r(x)` are the left and right annihilators in `R`, `R̄ = R ⧸ J(R)`, bars denote images
in `R̄`.

* (X1) `exists_orthogonal`: in an abelian exchange ring, `a₁ + ⋯ + aₙ = g` (`g` idempotent) gives
  orthogonal idempotents `eᵢ = aᵢ cᵢ` with `Σ eᵢ = g` (induction, exchange in the corner `gR̄`).
* (H1) `eq_zero_of_sum_eq_one`: if `Σ ρᵢ λᵢ = 1` and every `λᵢ` lies in the right annihilator of a
  set `T`, then `T = 0`.  (By (X1) `ēᵢ = ρ̄ᵢ λ̄ᵢ c̄ᵢ`; then `ḡᵢ = λ̄ᵢ c̄ᵢ ēᵢ ρ̄ᵢ = ēᵢ`, so the lift
  `Σ gᵢ ∈ r(T)` is a unit.)
* (H3) `exists_eq_one`: a f.g. faithful left module `M` has `F : M → R`, `X ∈ M` with `F X = 1`.
  (The FPF sum `Σ φᵢ(yᵢ) = 1`; with (X1) put `F₀ = Σ φᵢ(·) cᵢ εᵢ`, `X = Σ εₖ yₖ`, so that
  `F₀(X) ≡ Σ ēᵢ = 1` mod `J`.)
* (T1 + T2) `eq_zero_of_inf`: a left ideal `N` with `N ∩ R d = 0`, `l(d) = 0`, is `0`: `R ⧸ N` is
  faithful, so the FPF sum gives `Σ ρᵢ λᵢ = 1` with `N λᵢ = 0`; apply (H1).
* (U4) `eq_zero_of_mul`: `l(d) = 0`, `r(u d) = 0`, `u x = 0` ⟹ `x = 0`.  The module
  `N = (R × R) ⧸ R(x, -d)` is f.g. and faithful; every `g : N → R` kills `p = (0, 1)` (as
  `u d g(p) = g(u x, 0) = 0`), so `g(a, b) = a g(1, 0)` with `x g(1, 0) = d g(p) = 0`; apply (H1).
* `exists_mul_eq_mul_of_isStableRange1` (Lemma t): with stable range one, `α u + β v = 1` and `u`
  regular, `t = 1 - v w⁻¹ y` (`w = u + y v` a unit) is regular and `t v = (v w⁻¹) u`.

Proof of `P_94_left`: for `s` regular and `b`, `I = R s + R b` is f.g. and faithful, so (H3) gives
`F(d) = 1`, `d ∈ I`; `l(d) = 0` and `I = R d ⊕ ker F`, and `ker F = 0` by (T1 + T2).  So `s = u d`,
`b = v d`, `α u + β v = 1`; `u` is left regular because `s` is, and right regular by (U4).  The
stable range of `R̄` (abelian exchange) lifts to `R`, and Lemma t gives `t b = (v w⁻¹) s`.
-/

@[expose] public section

universe u

namespace DartLean.AbelianTopFPF

open MulOpposite

section X1

variable {S : Type*} [Ring S]

/-- (X1) In an abelian exchange ring, a finite sum `Σ aᵢ = g` of elements adding up to an
idempotent `g` refines to orthogonal idempotents `aᵢ cᵢ`, each below `g`, with `Σ aᵢ cᵢ = g`. -/
theorem exists_orthogonal (hex : IsExchange S) (hab : IsAbelianRing S) {ι : Type*}
    (s : Finset ι) : ∀ (a : ι → S) (g : S), IsIdempotentElem g →
      ∑ i ∈ s, a i = g → ∃ c : ι → S, (∀ i ∈ s, IsIdempotentElem (a i * c i)) ∧
        (∀ i ∈ s, a i * c i * g = a i * c i) ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * c i * (a j * c j) = 0) ∧
        ∑ i ∈ s, a i * c i = g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a g _ hsum
    exact ⟨0, by simp, by simp, by simp, by simpa using hsum⟩
  | insert k s hk ih =>
    intro a g hg hsum
    rw [Finset.sum_insert hk] at hsum
    obtain ⟨r, t, he, hf, hef⟩ :=
      hex (a k) (∑ i ∈ s, a i + (1 - g)) (by rw [← add_assoc, hsum]; abel)
    have gc : ∀ x, g * x = x * g := hab g hg
    have ec : ∀ x, a k * r * x = x * (a k * r) := hab _ he
    have heg : IsIdempotentElem (a k * r * g) := he.mul_of_commute (gc _).symm hg
    set e := a k * r with he_def
    have hg'i : IsIdempotentElem ((1 - e) * g) := he.one_sub.mul_of_commute
      (by rw [Commute, SemiconjBy, sub_mul, mul_sub, one_mul, mul_one, gc]) hg
    have hfg : (1 - e) * g = ∑ i ∈ s, a i * (t * g) := by
      have h1 : 1 - e = (∑ i ∈ s, a i + (1 - g)) * t := (eq_sub_of_add_eq' hef).symm
      rw [h1, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      have h2 : (1 - g) * t * g = 0 := by
        rw [mul_assoc, ← gc t, ← mul_assoc, sub_mul, one_mul, hg.eq, sub_self, zero_mul]
      rw [h2, add_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
    obtain ⟨c', hid, hle, horth, hsum'⟩ := ih (fun i => a i * (t * g)) _ hg'i hfg.symm
    refine ⟨fun i => if i = k then r * g else t * g * c' i, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [↓reduceIte, ← mul_assoc]; exact heg
      · have hik : i ≠ k := fun h => hk (h ▸ hi)
        simpa [hik, mul_assoc] using hid i hi
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [ite_true]
        rw [← mul_assoc, mul_assoc _ g, hg.eq]
      · have hik : i ≠ k := fun h => hk (h ▸ hi)
        simp only [hik, ite_false]
        have := hle i hi
        have hgg : (1 - e) * g * g = (1 - e) * g := by rw [mul_assoc, hg.eq]
        calc a i * (t * g * c' i) * g = a i * (t * g) * c' i * ((1 - e) * g) * g := by
              rw [this]; simp only [mul_assoc]
          _ = a i * (t * g * c' i) := by
              rw [mul_assoc _ ((1 - e) * g), hgg, this]; simp only [mul_assoc]
    · -- orthogonality
      have hkey : ∀ i ∈ s, a k * (r * g) * (a i * (t * g * c' i)) = 0 := by
        intro i hi
        have hx := hid i hi
        have hxc := hab _ hx
        have hl := hle i hi
        have h0 : a k * r * g * ((1 - e) * g) = 0 := by
          rw [← mul_assoc, mul_assoc (a k * r), gc, ← mul_assoc, mul_sub, mul_one,
            he.eq, sub_self]
          simp
        calc a k * (r * g) * (a i * (t * g * c' i))
            = a k * r * g * (a i * (t * g) * c' i * ((1 - e) * g)) := by
              rw [hl]; simp only [mul_assoc]
          _ = a k * r * g * ((1 - e) * g) * (a i * (t * g) * c' i) := by
              rw [hxc ((1 - e) * g)]; simp only [mul_assoc]
          _ = 0 := by rw [h0, zero_mul]
      have heg' : IsIdempotentElem (a k * (r * g)) := by rw [← mul_assoc]; exact heg
      intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with hik | hi' <;>
        rcases Finset.mem_insert.mp hj with hjk | hj'
      · exact absurd (hik.trans hjk.symm) hij
      · subst hik
        have hjk : j ≠ i := fun h => hk (h ▸ hj')
        simp only [↓reduceIte, hjk]; exact hkey j hj'
      · subst hjk
        have hik : i ≠ j := fun h => hk (h ▸ hi')
        simp only [↓reduceIte, hik]; rw [← hab _ heg']; exact hkey i hi'
      · have hik : i ≠ k := fun h => hk (h ▸ hi')
        have hjk : j ≠ k := fun h => hk (h ▸ hj')
        simp only [hik, hjk, ↓reduceIte]
        simpa [mul_assoc] using horth i hi' j hj' hij
    · rw [Finset.sum_insert hk]
      simp only [ite_true]
      have : ∑ i ∈ s, a i * (if i = k then r * g else t * g * c' i) =
          ∑ i ∈ s, a i * (t * g) * c' i :=
        Finset.sum_congr rfl fun i hi => by
          have hik : i ≠ k := fun h => hk (h ▸ hi)
          simp [hik, mul_assoc]
      rw [this, hsum', sub_mul, one_mul, ← mul_assoc]
      abel

end X1

variable {R : Type u} [Ring R]

/-- The algebraic core of (H1): in an abelian ring, if `e = P L C` is idempotent then
`L C e P = e`. -/
theorem key_eq {S : Type*} [Ring S] (hab : IsAbelianRing S) {P L C : S}
    (he : IsIdempotentElem (P * L * C)) : L * C * (P * L * C) * P = P * L * C := by
  set e := P * L * C with he_def
  have ec := hab e he
  have hG : IsIdempotentElem (L * C * e * P) := by
    change L * C * e * P * (L * C * e * P) = L * C * e * P
    calc L * C * e * P * (L * C * e * P) = L * C * e * (P * L * C) * e * P := by
          simp only [mul_assoc]
      _ = L * C * (e * e * e) * P := by rw [← he_def]; simp only [mul_assoc]
      _ = L * C * e * P := by rw [he.eq, he.eq]
  have gc := hab _ hG
  have h1 : e = (L * C * e * P) * e := by
    calc e = e * e * e := by rw [he.eq, he.eq]
      _ = P * (L * C * e * P) * L * C := by rw [he_def]; simp only [mul_assoc]
      _ = (L * C * e * P) * e := by rw [← gc P, he_def]; simp only [mul_assoc]
  have h2 : L * C * e * P = e * (L * C * e * P) := by
    calc L * C * e * P = L * C * (e * e) * P := by rw [he.eq]
      _ = e * (L * C * e * P) := by
          rw [show L * C * (e * e) * P = (L * C * e) * e * P by simp only [mul_assoc],
            ← ec (L * C * e)]
          simp only [mul_assoc]
  rw [h2, ec, ← h1]

section FPF

/-- (H1) When `R ⧸ J(R)` is abelian exchange: if `Σ ρᵢ λᵢ = 1` with every `λᵢ` in the right
annihilator of `T`, then `T = 0`.  (Equivalently: a right ideal `Λ` with `R Λ = R` is `R`.) -/
theorem eq_zero_of_sum_eq_one (hex : IsExchange (R ⧸ Ring.jacobson R))
    (hab : IsAbelianRing (R ⧸ Ring.jacobson R)) (T : Set R) {n : ℕ} (ρ l : Fin n → R)
    (hl : ∀ i, ∀ x ∈ T, x * l i = 0) (h : ∑ i, ρ i * l i = 1) : ∀ x ∈ T, x = 0 := by
  classical
  obtain ⟨c, hidem, -, -, hsum⟩ := exists_orthogonal hex hab Finset.univ
    (fun i => Ideal.Quotient.mk (Ring.jacobson R) (ρ i * l i)) 1 IsIdempotentElem.one
    (by rw [← map_sum, h, map_one])
  choose c' hc' using fun i => Ideal.Quotient.mk_surjective (I := Ring.jacobson R) (c i)
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  set g : Fin n → R := fun i => l i * c' i * (ρ i * l i * c' i) * ρ i
  have hπg : ∀ i, π (g i) = π (ρ i * l i) * c i := by
    intro i
    have := key_eq hab (P := π (ρ i)) (L := π (l i)) (C := c i)
      (by simpa [map_mul] using hidem i (Finset.mem_univ i))
    simp only [g, map_mul, hc']
    simpa [map_mul] using this
  have hu : IsUnit (∑ i, g i) := by
    refine isUnit_of_isUnit_quotient_jacobson R ?_
    rw [map_sum, Finset.sum_congr rfl fun i _ => hπg i, hsum]
    exact isUnit_one
  obtain ⟨w, hw⟩ := hu
  intro x hx
  have hxg : x * ∑ i, g i = 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by
      simp only [g, ← mul_assoc, hl i x hx, zero_mul]
  calc x = x * (∑ i, g i) * ((w⁻¹ : Rˣ) : R) := by rw [← hw, mul_assoc, Units.mul_inv, mul_one]
    _ = 0 := by rw [hxg, zero_mul]

/-- The FPF sum: a f.g. faithful left module over a left FPF ring has maps `φᵢ` and elements `yᵢ`
with `Σ φᵢ(yᵢ) = 1`. -/
theorem exists_sum_eq_one (h79 : P_79.{u}.left R) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [FaithfulSMul R M] :
    ∃ (n : ℕ) (φ : Fin n → M →ₗ[R] R) (y : Fin n → M), ∑ i, φ i (y i) = 1 := by
  classical
  obtain ⟨n, f, hf⟩ := h79 M ‹_› ‹_›
  obtain ⟨v, hv⟩ := hf 1
  refine ⟨n, fun i => f ∘ₗ LinearMap.single R (fun _ : Fin n => M) i, v, ?_⟩
  rw [← hv]
  simp only [LinearMap.comp_apply, LinearMap.coe_single]
  rw [← map_sum, Finset.univ_sum_single]

/-- (H3) Over a left FPF ring with `R ⧸ J(R)` abelian exchange, a f.g. faithful left module has
`F : M → R` and `X ∈ M` with `F X = 1`. -/
theorem exists_eq_one (hex : IsExchange (R ⧸ Ring.jacobson R))
    (hab : IsAbelianRing (R ⧸ Ring.jacobson R)) (h79 : P_79.{u}.left R)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [FaithfulSMul R M] :
    ∃ (F : M →ₗ[R] R) (X : M), F X = 1 := by
  classical
  obtain ⟨n, φ, y, hsum⟩ := exists_sum_eq_one h79 M
  obtain ⟨c, hidem, -, horth, hsum'⟩ := exists_orthogonal hex hab Finset.univ
    (fun i => Ideal.Quotient.mk (Ring.jacobson R) (φ i (y i))) 1 IsIdempotentElem.one
    (by rw [← map_sum, hsum, map_one])
  choose c' hc' using fun i => Ideal.Quotient.mk_surjective (I := Ring.jacobson R) (c i)
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  set ε : Fin n → R := fun i => φ i (y i) * c' i
  have hπε : ∀ i, π (ε i) = π (φ i (y i)) * c i := fun i => by simp [ε, hc']
  set F₀ : M →ₗ[R] R := ∑ i, LinearMap.mulRight R (c' i * ε i) ∘ₗ φ i
  set X : M := ∑ k, ε k • y k
  have hF₀ : F₀ X = ∑ i, ∑ k, ε k * φ i (y k) * (c' i * ε i) := by
    simp only [F₀, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply]
    simp only [X, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  have hπ : π (F₀ X) = 1 := by
    rw [hF₀, map_sum, ← hsum']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_eq_single i]
    · simp only [map_mul, hπε, hc']
      have hi := (hidem i (Finset.mem_univ i)).eq
      set e := π (φ i (y i)) * c i
      calc e * π (φ i (y i)) * (c i * e) = e * e * e := by simp only [e, mul_assoc]
        _ = e := by rw [hi, hi]
    · intro k _ hki
      simp only [map_mul, hπε, hc']
      set ek := π (φ k (y k)) * c k
      set ei := π (φ i (y i)) * c i
      have hk := hab ek (hidem k (Finset.mem_univ k))
      set z := π (φ i (y k))
      calc ek * z * (c i * ei) = z * ek * (c i * ei) := by rw [hk z]
        _ = z * (c i * ei) * ek := by rw [mul_assoc z ek, hk (c i * ei), ← mul_assoc]
        _ = z * c i * (ei * ek) := by simp only [mul_assoc]
        _ = 0 := by rw [horth i (Finset.mem_univ _) k (Finset.mem_univ _) hki.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨w, hw⟩ := isUnit_of_isUnit_quotient_jacobson R (u := F₀ X) (by rw [hπ]; exact isUnit_one)
  refine ⟨LinearMap.mulRight R ((w⁻¹ : Rˣ) : R) ∘ₗ F₀, X, ?_⟩
  simp [← hw]

/-- (T1 + T2 + H1) A left ideal `N` meeting `R d` trivially, `l(d) = 0`, is zero. -/
theorem eq_zero_of_inf (hex : IsExchange (R ⧸ Ring.jacobson R))
    (hab : IsAbelianRing (R ⧸ Ring.jacobson R)) (h79 : P_79.{u}.left R) (N : Submodule R R) {d : R}
    (hd : ∀ a, a * d = 0 → a = 0) (hN : ∀ c, c * d ∈ N → c * d = 0) : ∀ x ∈ N, x = 0 := by
  have hfaith : FaithfulSMul R (R ⧸ N) := ⟨fun {a₁ a₂} h => by
    have h1 := h (Submodule.Quotient.mk d)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      smul_eq_mul, smul_eq_mul, ← sub_mul] at h1
    exact sub_eq_zero.mp (hd _ (hN _ h1))⟩
  obtain ⟨n, φ, y, hsum⟩ := exists_sum_eq_one h79 (R ⧸ N)
  choose ρ hρ using fun i => Submodule.Quotient.mk_surjective N (y i)
  have hφ : ∀ i (a : R), φ i (Submodule.Quotient.mk a) = a * φ i (Submodule.Quotient.mk 1) := by
    intro i a
    rw [← smul_eq_mul, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  refine eq_zero_of_sum_eq_one hex hab (N : Set R) ρ (fun i => φ i (Submodule.Quotient.mk 1))
    (fun i x hx => ?_) ?_
  · rw [← hφ, (Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]
  · exact (Finset.sum_congr rfl fun i _ => by rw [← hρ i, hφ i (ρ i)]).trans hsum

/-- (U4, `k = 1`) Over a left FPF ring with `R ⧸ J(R)` abelian exchange: `l(d) = 0`,
`r(u d) = 0` and `u x = 0` force `x = 0`. -/
theorem eq_zero_of_mul (hex : IsExchange (R ⧸ Ring.jacobson R))
    (hab : IsAbelianRing (R ⧸ Ring.jacobson R)) (h79 : P_79.{u}.left R)
    {d u x : R} (hd : ∀ a, a * d = 0 → a = 0)
    (hud : ∀ y, u * d * y = 0 → y = 0) (hux : u * x = 0) : x = 0 := by
  set K : Submodule R (R × R) := R ∙ ((x, -d) : R × R)
  set mk : R × R →ₗ[R] (R × R) ⧸ K := K.mkQ
  have hι : ∀ a : R, mk (a, 0) = 0 → a = 0 := by
    intro a ha
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at ha
    obtain ⟨c, hc⟩ := ha
    have h1 : c * d = 0 := by
      have := congrArg Prod.snd hc
      simp only [Prod.smul_mk, smul_eq_mul, mul_neg, neg_eq_zero] at this
      exact this
    have := congrArg Prod.fst hc
    simp only [Prod.smul_mk, smul_eq_mul, hd c h1, zero_mul] at this
    exact this.symm
  have hfaith : FaithfulSMul R ((R × R) ⧸ K) := ⟨fun {a₁ a₂} h => by
    have h1 := h (mk (1, 0))
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub] at h1
    exact sub_eq_zero.mp (hι _ (by simpa using h1))⟩
  have hdp : mk (0, d) = mk (x, 0) := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      Submodule.mem_span_singleton]
    exact ⟨-1, by simp⟩
  obtain ⟨n, φ, y, hsum⟩ := exists_sum_eq_one h79 ((R × R) ⧸ K)
  choose z hz using fun i => Submodule.mkQ_surjective K (y i)
  have hz' : ∀ i, mk (z i) = y i := hz
  have hup : (u * d) • mk (0, 1) = 0 := by
    rw [mul_smul, ← map_smul, show d • ((0, 1) : R × R) = (0, d) by simp, hdp, ← map_smul,
      show u • ((x, 0) : R × R) = 0 by simp [hux], map_zero]
  have hp : ∀ i, φ i (mk (0, 1)) = 0 := by
    intro i
    refine hud _ ?_
    rw [← smul_eq_mul, ← map_smul, hup, map_zero]
  refine eq_zero_of_sum_eq_one hex hab {x} (fun i => (z i).1) (fun i => φ i (mk (1, 0)))
    (fun i w hw => ?_) ?_ x rfl
  · rw [Set.mem_singleton_iff.mp hw, ← smul_eq_mul, ← map_smul, ← map_smul]
    have : x • ((1, 0) : R × R) = (x, 0) := by simp
    rw [this, ← hdp, show ((0, d) : R × R) = d • ((0, 1) : R × R) by simp, map_smul, map_smul,
      hp, smul_zero]
  · refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
    have hzi : mk (z i) = (z i).1 • mk (1, 0) + (z i).2 • mk (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [← hz' i, hzi, map_add, map_smul, map_smul, hp, smul_zero, add_zero, smul_eq_mul]

end FPF

/-- **Lemma t** (stable range one): if `α u + β v = 1` and `u` is regular, there are a regular
`t` and `y` with `t v = y u`.  Take `w = u + y₀ v` a unit and `t = 1 - v w⁻¹ y₀`; then
`t v = (v w⁻¹) u`. -/
theorem exists_mul_eq_mul_of_isStableRange1 (hsr : IsStableRange1 R) {u v α β : R}
    (huv : α * u + β * v = 1) (huL : ∀ x : R, x * u = 0 → x = 0)
    (huR : ∀ x : R, u * x = 0 → x = 0) : ∃ t ∈ nonZeroDivisors R, ∃ y, t * v = y * u := by
  obtain ⟨y₀, hy₀⟩ := hsr u (β * v) α (by rw [huv])
  obtain ⟨y, w, hwy⟩ : ∃ y : R, ∃ w : Rˣ, (w : R) = u + y * v :=
    ⟨y₀ * β, hy₀.unit, by rw [IsUnit.unit_spec, mul_assoc]⟩
  set wi : R := ((w⁻¹ : Rˣ) : R)
  have hwwi : (w : R) * wi = 1 := Units.mul_inv w
  have hwiw : wi * (w : R) = 1 := Units.inv_mul w
  set t := 1 - v * wi * y with ht
  have htv : t * v = v * wi * u := by
    have hyv : y * v = (w : R) - u := by rw [hwy]; abel
    calc t * v = v - v * wi * (y * v) := by rw [ht]; noncomm_ring
      _ = v - v * (wi * (w : R)) + v * wi * u := by rw [hyv]; noncomm_ring
      _ = v * wi * u := by rw [hwiw]; noncomm_ring
  have htL : ∀ z : R, z * t = 0 → z = 0 := by
    intro z hz
    have h1 : z * v * wi * u = 0 := by
      have := congrArg (· * v) hz
      simp only [zero_mul, mul_assoc] at this
      rw [htv] at this
      simpa [mul_assoc] using this
    have h2 : z * v * wi = 0 := huL _ h1
    have : z = z * t + z * v * wi * y := by rw [ht]; noncomm_ring
    rw [this, hz, h2, zero_mul, add_zero]
  have htR : ∀ z : R, t * z = 0 → z = 0 := by
    intro z hz
    have hz' : z = v * wi * y * z := by
      calc z = t * z + v * wi * y * z := by rw [ht]; noncomm_ring
        _ = v * wi * y * z := by rw [hz, zero_add]
    have hywv : y * v * wi = 1 - u * wi := by
      have hyv : y * v = (w : R) - u := by rw [hwy]; abel
      rw [hyv, sub_mul, hwwi]
    have h1 : u * (wi * y * z) = 0 := by
      have e1 : y * z = y * v * wi * y * z := by
        conv_lhs => rw [hz']
        noncomm_ring
      rw [hywv] at e1
      have : u * (wi * y * z) = y * z - (1 - u * wi) * y * z := by noncomm_ring
      rw [this, ← e1, sub_self]
    have h2 : wi * y * z = 0 := huR _ h1
    rw [hz', show v * wi * y * z = v * (wi * y * z) by noncomm_ring, h2, mul_zero]
  exact ⟨t, mem_nonZeroDivisors_iff.mpr ⟨htR, htL⟩, v * wi, htv⟩

/-- A left FPF ring whose `R ⧸ J(R)` is an abelian exchange ring is
left Ore. -/
theorem P_94_left (hex : IsExchange (R ⧸ Ring.jacobson R))
    (hab : IsAbelianRing (R ⧸ Ring.jacobson R)) (h79 : P_79.{u}.left R) : P_94.left R := by
  have hsr : IsStableRange1 R := isStableRange1_of_quotient_jacobson
    (AbelianExchange.isStableRange1_of_isExchange_of_isAbelianRing hex hab)
  have hore : ∀ (b s : R), s ∈ nonZeroDivisors R →
      ∃ t ∈ nonZeroDivisors R, ∃ y, t * b = y * s := by
    intro b s hs
    have hsL : ∀ x : R, x * s = 0 → x = 0 := fun x hx => (mem_nonZeroDivisors_iff.mp hs).2 x hx
    have hsR : ∀ x : R, s * x = 0 → x = 0 := fun x hx => (mem_nonZeroDivisors_iff.mp hs).1 x hx
    set I : Submodule R R := Submodule.span R {s, b}
    have hsI : s ∈ I := Submodule.subset_span (by simp)
    have hbI : b ∈ I := Submodule.subset_span (by simp)
    have : Module.Finite R I := Module.Finite.iff_fg.mpr (Submodule.fg_span (by simp))
    have : FaithfulSMul R I := ⟨fun {a₁ a₂} h => by
      have h1 := congrArg Subtype.val (h ⟨s, hsI⟩)
      simp only [SetLike.val_smul, smul_eq_mul] at h1
      exact sub_eq_zero.mp (hsL _ (by rw [sub_mul, h1, sub_self]))⟩
    obtain ⟨F, X, hFX⟩ := exists_eq_one hex hab h79 I
    set d : R := (X : R)
    have hdL : ∀ a, a * d = 0 → a = 0 := fun a ha => by
      have h0 : a • X = 0 := Subtype.ext (by simpa using ha)
      rw [← mul_one a, ← hFX, ← smul_eq_mul, ← map_smul, h0, map_zero]
    have hN := eq_zero_of_inf hex hab h79 ((LinearMap.ker F).map I.subtype) hdL (by
      rintro c ⟨z, hz, hzc⟩
      have hzX : z = c • X := Subtype.ext (by simpa using hzc)
      rw [SetLike.mem_coe, LinearMap.mem_ker, hzX, map_smul, hFX, smul_eq_mul, mul_one] at hz
      rw [hz, zero_mul])
    have hdec : ∀ z : I, (z : R) = F z * d := by
      intro z
      have hz : z - F z • X ∈ LinearMap.ker F := by simp [hFX]
      have := hN _ ⟨_, hz, rfl⟩
      simpa [sub_eq_zero] using this
    set u := F ⟨s, hsI⟩
    set v := F ⟨b, hbI⟩
    have hs' : s = u * d := hdec ⟨s, hsI⟩
    have hb' : b = v * d := hdec ⟨b, hbI⟩
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp X.property
    have huv : α * u + β * v = 1 := by
      refine sub_eq_zero.mp (hdL _ ?_)
      rw [sub_mul, add_mul, mul_assoc, mul_assoc, ← hs', ← hb', one_mul]
      simpa [sub_eq_zero] using hαβ
    have huL : ∀ x, x * u = 0 → x = 0 := fun x hx =>
      hsL x (by rw [hs', ← mul_assoc, hx, zero_mul])
    have huR : ∀ x, u * x = 0 → x = 0 := fun x hx =>
      eq_zero_of_mul hex hab h79 hdL (fun y hy => hsR y (by rw [hs']; exact hy)) hx
    obtain ⟨t, ht, y, hty⟩ := exists_mul_eq_mul_of_isStableRange1 hsr huv huL huR
    exact ⟨t, ht, y, by rw [hb', hs', ← mul_assoc, hty, mul_assoc]⟩
  choose t ht y hty using hore
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have h0 : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := fun r s ↦ y r s.val s.property
    oreDenom := fun r s ↦ ⟨t r s.val s.property, ht r s.val s.property⟩
    ore_eq := fun r s ↦ hty r s.val s.property }⟩

/-- `P_94_left` from DaRT-expressible hypotheses: quasi-duo on either side makes `R ⧸ J(R)` reduced
(hence abelian); exchange (`P_47`) or top regular (`P_31`) makes it exchange. -/
theorem P_94_left_of_qd (hqd : P_96.left R ∨ P_96.right R) (hex : P_47 R ∨ P_31 R)
    (h79 : P_79.{u}.left R) : P_94.left R := by
  have hsq : ∀ z : R ⧸ Ring.jacobson R, z * z = 0 → z = 0 := by
    rcases hqd with h | h
    · exact sq_eq_zero_of_quasiDuo h
    · exact ExchangeQD.sq_eq_zero_of_P_96_right h
  have hab := isAbelianRing_of_sq_eq_zero hsq
  refine P_94_left ?_ hab h79
  rcases hex with h | h
  · exact IsExchange.surjective h _ Ideal.Quotient.mk_surjective
  · exact isExchange_of_vonNeumannRegular_of_isAbelianRing h hab

/-- Mirror of `P_94_left_of_qd`: right FPF ⟹ right Ore under the same two-sided hypotheses. -/
theorem P_94_right_of_qd (hqd : P_96.left R ∨ P_96.right R) (hex : P_47 R ∨ P_31 R)
    (h79 : P_79.{u}.right R) : P_94.right R :=
  P_94_left_of_qd (R := Rᵐᵒᵖ)
    (hqd.elim (fun h => Or.inr (RingProperty.right_op_of_left R h)) Or.inl)
    (hex.elim (fun h => Or.inl ((SymmetricRingProperty.symmetric_iff' R P_47).mp h))
      (fun h => Or.inr ((SymmetricRingProperty.symmetric_iff' R P_31).mp h))) h79

/-- Candidate rule found while formalizing T_101175: a top regular ring is left quasi-duo iff it is
right quasi-duo.  `R ⧸ J(R)` is von Neumann regular; right quasi-duo makes it reduced, hence
abelian, hence exchange, and Lam–Dugas Thm. 4.6 (`T_100475_quotient`) gives left quasi-duo. -/
theorem P_96_left_of_P_31_of_P_96_right (h31 : P_31 R) (hqd : P_96.right R) : P_96.left R := by
  have hab := isAbelianRing_of_sq_eq_zero (ExchangeQD.sq_eq_zero_of_P_96_right hqd)
  exact (T_100475_quotient (isExchange_of_vonNeumannRegular_of_isAbelianRing h31 hab)).1.mp hqd

/-- Mirror of `P_96_left_of_P_31_of_P_96_right`. -/
theorem P_96_right_of_P_31_of_P_96_left (h31 : P_31 R) (hqd : P_96.left R) : P_96.right R := by
  have hab := isAbelianRing_of_sq_eq_zero (sq_eq_zero_of_quasiDuo hqd)
  exact (T_100475_quotient (isExchange_of_vonNeumannRegular_of_isAbelianRing h31 hab)).1.mpr hqd

end DartLean.AbelianTopFPF
