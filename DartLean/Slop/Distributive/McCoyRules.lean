module

public import DartLean.Slop.Distributive.DuoDistributiveHereditary
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Duo.LamDugasQuasiDuo
public import DartLean.Slop.RingTheorems.T_100161
public import DartLean.Slop.RingProperties.P_156.Def

@[expose] public section

universe u

namespace DartLean

namespace DistributiveArmendariz

/-!
# Left or right distributive rings are Armendariz

R. Mazurek and M. Ziembowski, *On a characterization of distributive rings via saturations and
its applications to Armendariz and Gaussian rings*, Rev. Mat. Iberoam. 30 (2014) 1073–1088,
Theorem 4.1 / Corollary 4.3, in its left-handed mirror and for polynomials (`S = ℕ`).

Fix a maximal left ideal `M` of a left distributive ring and put `D = R ∖ M`.  Then `M` is
two-sided and completely prime, `D` is a left Ore set and principal left ideals are locally
comparable (all from Stephenson's criterion `exists_mul_mem_span_of_distrib`; `SatData`).
Instead of the lattice of `D`-saturations we use the elementwise relations
* `Le M x y` : `x ∈ (R y)^D`, i.e. `d x ∈ R y` for some `d ∈ D` (a total preorder);
* `Lt M x y` : `x ∈ (M y)^D` (Mazurek–Ziembowski Cor. 2.5(a): `¬ y ≤ x → x < y`);
* `Z M x` : `x ∈ 0^D` (Cor. 2.5(b): `x < x → Z x`).
Lemma 4.2 (`SatData.z_coeff_mul`): if `f g = 0`, every `aᵢ bⱼ` is killed on the left by some
element of `D`.  So the left annihilator of `aᵢ bⱼ` lies in no maximal left ideal.
-/

open Polynomial

variable {R : Type u} [Ring R]

/-- The facts about a maximal left ideal `M` of a left distributive ring that are used. -/
structure SatData (M : Ideal R) : Prop where
  one : (1 : R) ∉ M
  mul : ∀ {x y : R}, x ∉ M → y ∉ M → x * y ∉ M
  two : ∀ z ∈ M, ∀ r : R, z * r ∈ M
  ore : ∀ p s : R, s ∉ M → ∃ u v : R, u ∉ M ∧ u * p = v * s
  comp : ∀ x y : R, ∃ t ∉ M, (∃ r, t * x = r * y) ∨ (∃ r, t * y = r * x)

/-- Every maximal left ideal of a left distributive ring satisfies `SatData`
(Mazurek–Ziembowski Prop. 2.2 and Thm 3.1, mirrored). -/
theorem satData (hd : P_104.left R) {M : Ideal R} (hM : M.IsMaximal) : SatData M := by
  have htwo : ∀ z ∈ M, ∀ s : R, z * s ∈ M :=
    DistributiveQuasiDuo.P_96_left_of_P_104_left hd M hM
  have hprime : ∀ {x y : R}, x * y ∈ M → x ∈ M ∨ y ∈ M := fun h =>
    DuoDistributive.mem_or_mem_of_isMaximal hM htwo h
  have h1M : (1 : R) ∉ M := fun h => hM.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hnm : ∀ {x y : R}, x ∉ M → y ∉ M → x * y ∉ M := fun hx hy h => (hprime h).elim hx hy
  refine ⟨h1M, hnm, htwo, fun p s hs => ?_, fun x y => ?_⟩
  · obtain ⟨c, hc1, hc2⟩ := exists_mul_mem_span_of_distrib hd s p
    by_cases hcM : c ∈ M
    · obtain ⟨d, hd'⟩ := Ideal.mem_span_singleton'.mp hc2
      have h1c : 1 - c ∉ M := fun h => h1M (by simpa using M.add_mem h hcM)
      refine ⟨d, 1 - c, fun hdM => hnm h1c hs ?_, hd'⟩
      rw [← hd']; exact htwo d hdM p
    · obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hc1
      exact ⟨c, v, hcM, hv.symm⟩
  · obtain ⟨e, hed, hec⟩ := exists_mul_mem_span_of_distrib hd x y
    by_cases he : e ∈ M
    · refine ⟨1 - e, fun h => h1M (by simpa using M.add_mem h he), Or.inl ?_⟩
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hec
      exact ⟨r, hr.symm⟩
    · refine ⟨e, he, Or.inr ?_⟩
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hed
      exact ⟨r, hr.symm⟩

/-- `x ∈ (R y)D⁻¹`: some `d ∉ M` has `d x ∈ R y`. -/
def Le (M : Ideal R) (x y : R) : Prop := ∃ d ∉ M, ∃ r, d * x = r * y

/-- `x ∈ (M y)D⁻¹`: some `d ∉ M` has `d x ∈ M y`. -/
def Lt (M : Ideal R) (x y : R) : Prop := ∃ d ∉ M, ∃ m ∈ M, d * x = m * y

/-- `x ∈ 0D⁻¹`: some `d ∉ M` has `d x = 0`. -/
def Z (M : Ideal R) (x : R) : Prop := ∃ d ∉ M, d * x = 0

namespace SatData

variable {M : Ideal R} (h : SatData M)
include h

theorem le_refl (x : R) : Le M x x := ⟨1, h.one, 1, rfl⟩

theorem le_zero (y : R) : Le M 0 y := ⟨1, h.one, 0, by simp⟩

theorem lt_zero (y : R) : Lt M 0 y := ⟨1, h.one, 0, M.zero_mem, by simp⟩

theorem le_trans {x y z : R} (h1 : Le M x y) (h2 : Le M y z) : Le M x z := by
  obtain ⟨d1, hd1, r1, e1⟩ := h1
  obtain ⟨d2, hd2, r2, e2⟩ := h2
  obtain ⟨u, v, hu, huv⟩ := h.ore r1 d2 hd2
  refine ⟨u * d1, h.mul hu hd1, v * r2, ?_⟩
  calc u * d1 * x = u * r1 * y := by rw [mul_assoc, e1, mul_assoc]
    _ = v * (d2 * y) := by rw [huv, mul_assoc]
    _ = v * r2 * z := by rw [e2, mul_assoc]

theorem le_total (x y : R) : Le M x y ∨ Le M y x := by
  obtain ⟨t, ht, ⟨r, hr⟩ | ⟨r, hr⟩⟩ := h.comp x y
  · exact Or.inl ⟨t, ht, r, hr⟩
  · exact Or.inr ⟨t, ht, r, hr⟩

/-- Mazurek–Ziembowski Cor. 2.5(a), mirrored. -/
theorem lt_of_not_le {x y : R} (hxy : ¬ Le M y x) : Lt M x y := by
  rcases h.le_total x y with ⟨d, hd, r, e⟩ | hyx
  · by_cases hr : r ∈ M
    · exact ⟨d, hd, r, hr, e⟩
    · exact absurd ⟨r, hr, d, e.symm⟩ hxy
  · exact absurd hyx hxy

theorem lt_le_trans {x y z : R} (h1 : Lt M x y) (h2 : Le M y z) : Lt M x z := by
  obtain ⟨d1, hd1, m, hm, e1⟩ := h1
  obtain ⟨d2, hd2, r2, e2⟩ := h2
  obtain ⟨u, v, hu, huv⟩ := h.ore m d2 hd2
  have hv : v ∈ M := by
    by_contra hv
    exact h.mul hv hd2 (huv ▸ M.mul_mem_left u hm)
  refine ⟨u * d1, h.mul hu hd1, v * r2, h.two v hv r2, ?_⟩
  calc u * d1 * x = u * m * y := by rw [mul_assoc, e1, mul_assoc]
    _ = v * (d2 * y) := by rw [huv, mul_assoc]
    _ = v * r2 * z := by rw [e2, mul_assoc]

omit h in
/-- Mazurek–Ziembowski Cor. 2.5(b), mirrored. -/
theorem z_of_lt_self {x : R} (hx : Lt M x x) : Z M x := by
  obtain ⟨d, hd, m, hm, e⟩ := hx
  exact ⟨d - m, fun h' => hd (by simpa using M.add_mem h' hm), by rw [sub_mul, e, sub_self]⟩

theorem z_of_le {x y : R} (hxy : Le M x y) (hy : Z M y) : Z M x := by
  obtain ⟨d1, hd1, r, e1⟩ := hxy
  obtain ⟨d2, hd2, e2⟩ := hy
  obtain ⟨u, v, hu, huv⟩ := h.ore r d2 hd2
  refine ⟨u * d1, h.mul hu hd1, ?_⟩
  calc u * d1 * x = u * r * y := by rw [mul_assoc, e1, mul_assoc]
    _ = 0 := by rw [huv, mul_assoc, e2, mul_zero]

theorem lt_add {x₁ x₂ y : R} (h1 : Lt M x₁ y) (h2 : Lt M x₂ y) : Lt M (x₁ + x₂) y := by
  obtain ⟨d1, hd1, m1, hm1, e1⟩ := h1
  obtain ⟨d2, hd2, m2, hm2, e2⟩ := h2
  obtain ⟨u, v, hu, huv⟩ := h.ore d1 d2 hd2
  refine ⟨u * d1, h.mul hu hd1, u * m1 + v * m2,
    M.add_mem (M.mul_mem_left u hm1) (M.mul_mem_left v hm2), ?_⟩
  calc u * d1 * (x₁ + x₂) = u * (d1 * x₁) + v * (d2 * x₂) := by
        rw [mul_add, mul_assoc, huv, mul_assoc]
    _ = (u * m1 + v * m2) * y := by rw [e1, e2, add_mul, mul_assoc, mul_assoc]

omit h in
theorem lt_neg {x y : R} (hx : Lt M x y) : Lt M (-x) y := by
  obtain ⟨d, hd, m, hm, e⟩ := hx
  exact ⟨d, hd, -m, M.neg_mem hm, by rw [mul_neg, e, neg_mul]⟩

theorem lt_sum {ι : Type*} (s : Finset ι) (F : ι → R) (y : R) (hF : ∀ i ∈ s, Lt M (F i) y) :
    Lt M (∑ i ∈ s, F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.lt_zero y
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact h.lt_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

omit h in
theorem le_mul_right {x y : R} (hxy : Le M x y) (b : R) : Le M (x * b) (y * b) := by
  obtain ⟨d, hd, r, e⟩ := hxy
  exact ⟨d, hd, r, by rw [← mul_assoc, e, mul_assoc]⟩

omit h in
theorem lt_mul_right {x y : R} (hxy : Lt M x y) (b : R) : Lt M (x * b) (y * b) := by
  obtain ⟨d, hd, m, hm, e⟩ := hxy
  exact ⟨d, hd, m, hm, by rw [← mul_assoc, e, mul_assoc]⟩

/-- A finite nonempty family has a maximum for the total preorder `Le M`. -/
theorem exists_max {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (F : ι → R) :
    ∃ i ∈ s, ∀ j ∈ s, Le M (F j) (F i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, by simp, fun j hj => by rw [Finset.mem_singleton.mp hj]; exact h.le_refl _⟩
  | cons a s ha hs ih =>
    obtain ⟨i, hi, hmax⟩ := ih
    rcases h.le_total (F a) (F i) with hai | hia
    · refine ⟨i, Finset.mem_cons_of_mem hi, fun j hj => ?_⟩
      rcases Finset.mem_cons.mp hj with rfl | hj
      · exact hai
      · exact hmax j hj
    · refine ⟨a, Finset.mem_cons_self a s, fun j hj => ?_⟩
      rcases Finset.mem_cons.mp hj with rfl | hj
      · exact h.le_refl _
      · exact h.le_trans (hmax j hj) hia

/-- **Mazurek–Ziembowski Lemma 4.2** (mirrored, `S = ℕ`): if `f g = 0`, every product of
coefficients `aₚ b_q` is killed on the left by some element outside `M`. -/
theorem z_coeff_mul {f g : R[X]} (hfg : f * g = 0) (p q : ℕ) :
    Z M (f.coeff p * g.coeff q) := by
  classical
  set a := f.coeff with ha
  set b := g.coeff with hb
  set N₁ := f.natDegree
  set N₂ := g.natDegree
  have ha0 : ∀ i, N₁ < i → a i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt hi
  have hb0 : ∀ j, N₂ < j → b j = 0 := fun j hj => coeff_eq_zero_of_natDegree_lt hj
  obtain ⟨⟨s₀, t₀⟩, hst, hK⟩ := h.exists_max (Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1))
    ⟨(0, 0), by simp⟩ (fun x => a x.1 * b x.2)
  simp only [Finset.mem_product, Finset.mem_range] at hst
  set K := a s₀ * b t₀ with hKdef
  have hall : ∀ i j, Le M (a i * b j) K := by
    intro i j
    by_cases hi : i ≤ N₁
    · by_cases hj : j ≤ N₂
      · exact hK (i, j) (by simp only [Finset.mem_product, Finset.mem_range]; omega)
      · rw [hb0 j (by omega), mul_zero]; exact h.le_zero K
    · rw [ha0 i (by omega), zero_mul]; exact h.le_zero K
  suffices hZ : Z M K from h.z_of_le (hall p q) hZ
  by_contra hZ
  -- `K ≤ 0` is impossible
  have hK0 : ∀ x, Le M K x → x = 0 → False := fun x hx hx0 =>
    hZ (h.z_of_le hx ⟨1, h.one, by rw [hx0, mul_zero]⟩)
  let PA : ℕ → Prop := fun i => ∃ j ≤ N₂, Le M K (a i * b j)
  let PB : ℕ → Prop := fun j => ∃ i ≤ N₁, Le M K (a i * b j)
  set i₀ := Nat.findGreatest PA N₁ with hi₀
  set j₀ := Nat.findGreatest PB N₂ with hj₀
  obtain ⟨j₁, -, hK₁⟩ : PA i₀ :=
    Nat.findGreatest_spec (P := PA) (by omega) ⟨t₀, by omega, h.le_refl K⟩
  obtain ⟨i₁, -, hK₂⟩ : PB j₀ :=
    Nat.findGreatest_spec (P := PB) (by omega) ⟨s₀, by omega, h.le_refl K⟩
  by_cases hcase : Le M (a i₁) (a i₀)
  · -- `a_{i₀} b_{j₀}` is equivalent to `K`
    have hKc : Le M K (a i₀ * b j₀) := h.le_trans hK₂ (le_mul_right hcase (b j₀))
    have hother : ∀ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
        Lt M (a x.1 * b x.2) (a i₀ * b j₀) := by
      rintro ⟨p', q'⟩ hx
      obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
      rw [Finset.mem_antidiagonal] at hx
      dsimp only at hx ⊢
      apply h.lt_of_not_le
      intro hle
      have hKle : Le M K (a p' * b q') := h.le_trans hKc hle
      by_cases hp : p' ≤ N₁
      swap
      · exact hK0 _ hKle (by rw [ha0 p' (by omega), zero_mul])
      by_cases hq : q' ≤ N₂
      swap
      · exact hK0 _ hKle (by rw [hb0 q' (by omega), mul_zero])
      rcases Nat.lt_or_ge i₀ p' with hip | hip
      · have := Nat.le_findGreatest (P := PA) hp ⟨q', hq, hKle⟩
        omega
      · have hjq : j₀ < q' := by
          rcases Nat.lt_or_ge j₀ q' with h' | h'
          · exact h'
          · exact absurd (by rw [Prod.mk.injEq]; omega) hne
        have := Nat.le_findGreatest (P := PB) hq ⟨p', hp, hKle⟩
        omega
    have hsum := h.lt_sum _ _ _ hother
    have hcoeff : (f * g).coeff (i₀ + j₀) = 0 := by rw [hfg, coeff_zero]
    have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) := Finset.mem_antidiagonal.mpr rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem] at hcoeff
    have heq : a i₀ * b j₀ = -∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
        a x.1 * b x.2 := eq_neg_of_add_eq_zero_left hcoeff
    have hself : Lt M (a i₀ * b j₀) (a i₀ * b j₀) := by
      rw [heq]
      nth_rewrite 2 [← heq]
      exact lt_neg hsum
    exact hZ (h.z_of_le hKc (z_of_lt_self hself))
  · have hlt : Lt M (a i₀ * b j₁) (a i₀ * b j₁) :=
      h.lt_le_trans (h.lt_le_trans (lt_mul_right (h.lt_of_not_le hcase) (b j₁)) (hall i₁ j₁))
        hK₁
    exact hZ (h.z_of_le hK₁ (z_of_lt_self hlt))

end SatData

/-- **Left distributive ⟹ Armendariz** (Mazurek–Ziembowski Thm 4.1 with `S = ℕ`, mirrored). -/
theorem P_155_of_P_104_left (hd : P_104.left R) : P_155 R := by
  intro f g hfg p q
  by_contra hne
  let L : Ideal R := LinearMap.ker (LinearMap.mulRight R (f.coeff p * g.coeff q))
  have hL : L ≠ ⊤ := fun hL => hne (by
    have : (1 : R) ∈ L := hL ▸ Submodule.mem_top
    simpa [L] using this)
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hL
  obtain ⟨s, hs, hs0⟩ := (satData hd hM).z_coeff_mul hfg p q
  exact hs (hLM (by simpa [L, mul_assoc] using hs0))

end DistributiveArmendariz

namespace ExchangeMcCoy

/-!
# Exchange McCoy rings are quasi-duo (T_100405)

* `not_P_156_left_of_matrixUnit` (Camillo–Nielsen's Peirce trick, Prop. 10.2): an idempotent
  `E ≠ 0` and `u ∈ E R (1 - E)` with `E ∈ u R` make `R` not left McCoy, witnessed by
  `f = E + u t`, `g = (1 - E) - u t`.
* `lift_matrixUnit`: such data lifts along a surjection with idempotent lifting whose kernel is
  inside the Jacobson radical (correcting `u v ∈ E + E J E` by the inverse of `1 + j`).
* `isReduced_quotient_jacobson`: in an exchange ring that is left or right McCoy, `R ⧸ J(R)` has no
  nonzero square-zero elements.  From `x² = 0 ≠ x`, Nicholson's exchange argument gives an
  idempotent `ε = s x ≠ 0` (`s = ε s`); then `(ε, s (1 - ε), x)` violates left McCoy and, with
  `h = x s`, `(h, (1 - h) s, x)` violates right McCoy (read in the opposite ring).
* `P_96_left_of_P_47_of_P_156`: then `R ⧸ J(R)` is Abelian exchange, hence quasi-duo
  (`T_100161`), and quasi-duo lifts from `R ⧸ J(R)` (`LDQD.P_96_left_of_quotient_jacobson`).
-/

open Polynomial

variable {R : Type u} [Ring R]

/-- **Peirce trick** (Camillo–Nielsen 2008, Prop. 10.2 / Thm 10.1 engine). -/
theorem not_P_156_left_of_matrixUnit {E u v : R} (hE : IsIdempotentElem E) (h1 : E * u = u)
    (h2 : u * E = 0) (h3 : u * v = E) (hE0 : E ≠ 0) : ¬ P_156.left R := by
  intro hmc
  have hu0 : u ≠ 0 := by rintro rfl; exact hE0 (by rw [← h3, zero_mul])
  have huu : u * u = 0 := by
    calc u * u = u * (E * u) := by rw [h1]
      _ = 0 := by rw [← mul_assoc, h2, zero_mul]
  have hE1 : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE.eq, sub_self]
  have hu1 : u * (1 - E) = u := by rw [mul_sub, mul_one, h2, sub_zero]
  set f : R[X] := C E + C u * X with hf
  set g : R[X] := C (1 - E) - C u * X with hg
  have hf0 : f ≠ 0 := fun h => hu0 (by simpa [f, coeff_one] using congrArg (fun p => p.coeff 1) h)
  have hg0 : g ≠ 0 := fun h => hu0 (by simpa [g, coeff_one] using congrArg (fun p => p.coeff 1) h)
  have hfg : f * g = 0 := by
    have hX : ∀ a : R, X * C a = C a * X := fun a => X_mul_C a
    have hXu : X * (C u * X) = C u * (X * X) := by rw [← mul_assoc, hX, mul_assoc]
    calc f * g = C (E * (1 - E)) + C (u * (1 - E) - E * u) * X - C (u * u) * X * X := by
          simp only [f, g, add_mul, mul_sub, C_mul, C_sub, sub_mul, mul_assoc, hX, hXu]
          abel
      _ = 0 := by rw [hE1, hu1, h1, huu, sub_self]; simp
  obtain ⟨r, hr, hrg⟩ := hmc f g hf0 hg0 hfg
  have c0 : r * (1 - E) = 0 := by simpa [g, coeff_one] using congrArg (fun p => p.coeff 0) hrg
  have c1 : r * u = 0 := by simpa [g, coeff_one] using congrArg (fun p => p.coeff 1) hrg
  apply hr
  calc r = r * E := by rw [mul_sub, mul_one, sub_eq_zero] at c0; exact c0
    _ = 0 := by rw [← h3, ← mul_assoc, c1, zero_mul]

/-- Lifting the data of `not_P_156_left_of_matrixUnit` along a surjection `φ` along which
idempotents lift and whose kernel consists of quasi-regular elements. -/
theorem lift_matrixUnit {S : Type*} [Ring S] (φ : R →+* S) (hφ : Function.Surjective φ)
    (hlift : ∀ b : S, IsIdempotentElem b → ∃ e : R, IsIdempotentElem e ∧ φ e = b)
    (hker : ∀ j : R, φ j = 0 → IsUnit (1 + j))
    {ε u v : S} (hε : IsIdempotentElem ε) (h1 : ε * u = u) (h2 : u * ε = 0) (h3 : u * v = ε)
    (hε0 : ε ≠ 0) :
    ∃ E u v : R, IsIdempotentElem E ∧ E * u = u ∧ u * E = 0 ∧ u * v = E ∧ E ≠ 0 := by
  obtain ⟨E, hE, rfl⟩ := hlift ε hε
  obtain ⟨u₀, rfl⟩ := hφ u
  obtain ⟨v₀, rfl⟩ := hφ v
  set u₁ := E * u₀ * (1 - E) with hu₁
  have hEE : E * E = E := hE.eq
  have hu1 : E * u₁ = u₁ := by rw [hu₁, ← mul_assoc, ← mul_assoc, hEE]
  have hu2 : u₁ * E = 0 := by rw [hu₁, mul_assoc, sub_mul, one_mul, hEE, sub_self, mul_zero]
  have hφu : φ u₁ = φ u₀ := by
    rw [hu₁, map_mul, map_mul, h1, map_sub, map_one, mul_sub, mul_one, h2, sub_zero]
  set j := u₁ * v₀ * E - E with hj
  have hj0 : φ j = 0 := by
    rw [hj, map_sub, map_mul, map_mul, hφu, h3, ← map_mul, hEE, sub_self]
  have hEj : E * j = j := by
    rw [hj, mul_sub, hEE, ← mul_assoc, ← mul_assoc, hu1]
  have hjE : j * E = j := by
    rw [hj, sub_mul, hEE, mul_assoc, hEE]
  obtain ⟨z, hz⟩ := hker j hj0
  have h' : E * (1 + j) = (1 + j) * E := by rw [mul_add, add_mul, hEj, hjE, mul_one, one_mul]
  rw [← hz] at h'
  have hcomm : E * ↑z⁻¹ = ↑z⁻¹ * E := by
    calc E * ↑z⁻¹ = ↑z⁻¹ * (↑z * E) * ↑z⁻¹ := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑z⁻¹ * (E * ↑z) * ↑z⁻¹ := by rw [h']
      _ = ↑z⁻¹ * E := by rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨E, u₁, v₀ * E * ↑z⁻¹, hE, hu1, hu2, ?_, fun h => hε0 (by rw [h, map_zero])⟩
  calc u₁ * (v₀ * E * ↑z⁻¹) = (E + j) * ↑z⁻¹ := by
        rw [hj, add_sub_cancel, ← mul_assoc, ← mul_assoc]
    _ = (1 + j) * E * ↑z⁻¹ := by rw [add_mul (1 : R) j E, one_mul, hjE]
    _ = E := by rw [← hz, mul_assoc, hcomm, ← mul_assoc, Units.mul_inv, one_mul]

/-- In an exchange ring which is left or right McCoy, `R ⧸ J(R)` has no nonzero square-zero
elements. -/
theorem sq_eq_zero_quotient_jacobson (hex : P_47 R) (hmc : P_156.left R ∨ P_156.right R)
    (y : R ⧸ Ring.jacobson R) (hy : y * y = 0) : y = 0 := by
  by_contra hy0
  let φ : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
  have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective
  have hlift : ∀ b : R ⧸ Ring.jacobson R, IsIdempotentElem b → ∃ e : R, IsIdempotentElem e ∧ φ e = b :=
    fun b hb => IsExchange.exists_isIdempotentElem_map_eq hex φ hφ hb
  have hker : ∀ j : R, φ j = 0 → IsUnit (1 + j) := fun j hj => by
    have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp hj) 1
    rwa [one_mul] at this
  obtain ⟨x₀, rfl⟩ := hφ y
  have hx₀ : x₀ ∉ Ring.jacobson R := fun h => hy0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  -- a maximal left ideal avoiding `x₀`
  obtain ⟨M, hM, hxM⟩ : ∃ M : Ideal R, M.IsMaximal ∧ x₀ ∉ M := by
    by_contra hcon
    push Not at hcon
    apply hx₀
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    exact fun M hM => hcon M hM
  have htop : M ⊔ Ideal.span {x₀} = ⊤ :=
    hM.out.2 _ (lt_of_le_of_ne le_sup_left fun h =>
      hxM (h ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)))
  obtain ⟨m, hm, y, hy, hsum⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp htop)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have hsum' : t * x₀ + m = 1 := by rw [add_comm]; exact hsum
  obtain ⟨r, s, he, -, hrs⟩ := P47.left_exchange_of_right hsum' (hex _ _ hsum')
  -- `f = r t x₀` is an idempotent outside `J`
  have hfJ : r * (t * x₀) ∉ Ring.jacobson R := fun hf => hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by
    rw [← hrs]
    exact M.add_mem (Ring.jacobson_le_of_isMaximal (m := M) hf) (M.mul_mem_left s hm)))
  set c := φ (r * t) with hc
  set x := φ x₀ with hxdef
  set ε := c * x with hε
  have hεφ : ε = φ (r * (t * x₀)) := by rw [hε, hc, hxdef, ← map_mul, mul_assoc]
  have hεI : IsIdempotentElem ε := by rw [hεφ]; exact he.map φ
  have hε0 : ε ≠ 0 := by rw [hεφ]; exact fun h => hfJ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  set s₁ := ε * c with hs₁
  have hs₁x : s₁ * x = ε := by rw [hs₁, mul_assoc, ← hε, hεI.eq]
  have hεs : ε * s₁ = s₁ := by rw [hs₁, ← mul_assoc, hεI.eq]
  have hεx : ε * x = 0 := by rw [hε, mul_assoc, hy, mul_zero]
  rcases hmc with hl | hr
  · -- left McCoy fails: `(ε, s₁ (1 - ε), x)`
    obtain ⟨E, u, v, hE, h1, h2, h3, hE0⟩ := lift_matrixUnit φ hφ hlift hker hεI
      (u := s₁ * (1 - ε)) (v := x) (by rw [← mul_assoc, hεs])
      (by rw [mul_assoc, sub_mul, one_mul, hεI.eq, sub_self, mul_zero])
      (by rw [mul_assoc, sub_mul, one_mul, hεx, sub_zero, hs₁x]) hε0
    exact not_P_156_left_of_matrixUnit hE h1 h2 h3 hE0 hl
  · -- right McCoy fails: `(h, (1 - h) s₁, x)` with `h = x s₁`, read in `Rᵐᵒᵖ`
    set h := x * s₁ with hh
    have hhI : h * h = h := by rw [hh, mul_assoc, ← mul_assoc s₁, hs₁x, hεs]
    have hh0 : h ≠ 0 := fun h0 => hε0 (by
      rw [← hεI.eq, ← hs₁x, mul_assoc, ← mul_assoc x, ← hh, h0, zero_mul, mul_zero])
    have hxh : x * h = 0 := by rw [hh, ← mul_assoc, hy, zero_mul]
    let φo : Rᵐᵒᵖ →+* (R ⧸ Ring.jacobson R)ᵐᵒᵖ := RingHom.op φ
    have hφo : Function.Surjective φo := fun b => ⟨MulOpposite.op (hφ b.unop).choose, by
      simp [φo, (hφ b.unop).choose_spec]⟩
    have hlifto : ∀ b : (R ⧸ Ring.jacobson R)ᵐᵒᵖ, IsIdempotentElem b →
        ∃ e : Rᵐᵒᵖ, IsIdempotentElem e ∧ φo e = b := fun b hb => by
      obtain ⟨e, he, hee⟩ := hlift b.unop (by
        change b.unop * b.unop = b.unop
        rw [← MulOpposite.unop_mul, hb.eq])
      exact ⟨MulOpposite.op e, by
        change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e
        rw [← MulOpposite.op_mul, he.eq], by simp [φo, hee]⟩
    have hkero : ∀ j : Rᵐᵒᵖ, φo j = 0 → IsUnit (1 + j) := fun j hj => by
      have : φ j.unop = 0 := by
        simpa [φo] using congrArg MulOpposite.unop hj
      have hu := (hker j.unop this).op
      simpa using hu
    obtain ⟨E, u, v, hE, h1, h2, h3, hE0⟩ := lift_matrixUnit φo hφo hlifto hkero
      (ε := MulOpposite.op h) (u := MulOpposite.op ((1 - h) * s₁)) (v := MulOpposite.op x)
      (by change MulOpposite.op h * MulOpposite.op h = MulOpposite.op h
          rw [← MulOpposite.op_mul, hhI])
      (by rw [← MulOpposite.op_mul, mul_assoc, ← mul_assoc s₁, hs₁x, hεs])
      (by rw [← MulOpposite.op_mul, ← mul_assoc, mul_sub, mul_one, hhI, sub_self, zero_mul,
            MulOpposite.op_zero])
      (by rw [← MulOpposite.op_mul, ← mul_assoc, mul_sub, mul_one, hxh, sub_zero])
      (fun h0 => hh0 (MulOpposite.op_injective (by rw [h0, MulOpposite.op_zero])))
    exact not_P_156_left_of_matrixUnit (R := Rᵐᵒᵖ) hE h1 h2 h3 hE0 hr

/-- **T_100405, left half**: an exchange ring which is left or right McCoy is left quasi-duo. -/
theorem P_96_left_of_P_47_of_P_156 (hex : P_47 R) (hmc : P_156.left R ∨ P_156.right R) :
    P_96.left R := by
  apply LDQD.P_96_left_of_quotient_jacobson
  have hexS : P_47 (R ⧸ Ring.jacobson R) :=
    IsExchange.surjective hex _ Ideal.Quotient.mk_surjective
  exact P_96_left_of_exchange_of_abelian hexS
    (isAbelianRing_of_sq_eq_zero (sq_eq_zero_quotient_jacobson hex hmc))

/-- **T_100405**: an exchange ring which is left or right McCoy is quasi-duo on both sides. -/
theorem P_96_of_P_47_of_P_156 (hex : P_47 R) (hmc : P_156.left R ∨ P_156.right R) :
    P_96.left R ∧ P_96.right R :=
  ⟨P_96_left_of_P_47_of_P_156 hex hmc,
    P_96_left_of_P_47_of_P_156 (R := Rᵐᵒᵖ) (P_47.symmetric hex)
      (hmc.symm.imp id (RingProperty.right_op_of_left R))⟩

end ExchangeMcCoy

end DartLean
