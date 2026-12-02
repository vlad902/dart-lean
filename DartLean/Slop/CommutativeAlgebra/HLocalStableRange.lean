module

public import DartLean.Slop.Valuation.TorchUGP
public import DartLean.Slop.CommutativeAlgebra.HLocal
public import DartLean.Slop.Dimension.UniversallyCatenaryPrufer

@[expose] public section

universe u

namespace DartLean

/-! # An `h`-local Bézout domain with a henselian place has stable range 1

**Theorem Q.**  Let `D` be an `h`-local Bézout domain with a nonzero maximal ideal `J₀` at which
Hensel's lemma holds, in the two concrete forms `HenselCubic` (simple roots of monic
polynomials lift, with the usual congruence) and `HenselQuad` (Newton's form for
`X² - tX + 1`: a root exists once `g(λ) ∈ g'(λ)² J₀` locally).  Then `D` has stable range 1.

Proof.  Write `c ∣_N x` (`LD N c x`) for "`c` divides `x` in
`D_N`", i.e. `x ∈ cD_N ∩ D` (`satAt`).  Stable range 1 asks, for `x a + b = 1`, `b ≠ 0`, for a
unit `u` with `u ≡ a mod b`.  By `h`-locality only the finitely many maximal `N ∋ b` matter
(`mem_of_forall_mem_satAt`), and congruences modulo `cD_N ∩ D` at distinct maximal ideals can be
solved simultaneously (`isCoprime_satAt` + CRT).  It suffices to find, for each such `N` and
`r ∉ N`, a unit congruent to `r` at `N` and to `1` at the other maximal ideals containing `b`:
* at `N = J₀` take a root of a cubic `X³ + a₂X² + a₁X - 1`, chosen `≡ (X - 1)³ mod b³` elsewhere
  and with a simple root near `r` at `J₀` (`exists_unit_at_place`);
* at `N ≠ J₀` take a root `w ∈ {u, u⁻¹}` of `X² - tX + 1`, with `t ≡ r + r⁻¹ mod b²` at `N`,
  `t ≡ 2 mod b²` elsewhere and `t` close to `λ + λ⁻¹` at `J₀` (`λ = 1 + m`, `m ∈ J₀`), so that a
  root exists by Newton's lemma at `J₀`; then correct the `J₀`-coordinate by the cubic step
  (`exists_unit_off_place`).
The valuation arithmetic is done in the Bézout domain itself: `bc ∣_N xy ⟹ b ∣_N x ∨ c ∣_N y`
(`LD.of_mul`).  Both Hensel forms are derived from a local ring `V` with the maximal-congruence
property receiving `D` as fractions (`henselCubic_of`, `henselQuad_of`). -/

namespace HLocalSR

open Polynomial IsLocalRing

variable {D : Type u} [CommRing D]

/-- `c` divides `x` locally at `N`: `s x ∈ cD` for some `s ∉ N`. -/
def LD (N : Ideal D) (c x : D) : Prop := ∃ s ∉ N, c ∣ s * x

section LD

variable {N : Ideal D} [hN : N.IsPrime] {c c' x y : D}

theorem LD.of_dvd (h : c ∣ x) : LD N c x := ⟨1, DartLean.UCPrufer.one_notMem N, by simpa using h⟩

theorem LD.zero (c : D) : LD N c 0 := LD.of_dvd (dvd_zero c)

theorem mul_notMem {s t : D} (hs : s ∉ N) (ht : t ∉ N) : s * t ∉ N := fun h =>
  (hN.mem_or_mem h).elim hs ht

theorem LD.add (h1 : LD N c x) (h2 : LD N c y) : LD N c (x + y) := by
  obtain ⟨s, hs, k, hk⟩ := h1
  obtain ⟨t, ht, l, hl⟩ := h2
  exact ⟨s * t, mul_notMem hs ht, t * k + s * l, by linear_combination t * hk + s * hl⟩

omit hN in
theorem LD.neg (h : LD N c x) : LD N c (-x) := by
  obtain ⟨s, hs, k, hk⟩ := h
  exact ⟨s, hs, -k, by linear_combination -hk⟩

theorem LD.sub (h1 : LD N c x) (h2 : LD N c y) : LD N c (x - y) := by
  rw [sub_eq_add_neg]; exact h1.add h2.neg

omit hN in
theorem LD.mul_left (z : D) (h : LD N c x) : LD N c (z * x) := by
  obtain ⟨s, hs, k, hk⟩ := h
  exact ⟨s, hs, z * k, by linear_combination z * hk⟩

omit hN in
theorem LD.mul_right (z : D) (h : LD N c x) : LD N c (x * z) := by
  rw [mul_comm]; exact h.mul_left z

theorem LD.trans (h1 : LD N c x) (h2 : LD N x y) : LD N c y := by
  obtain ⟨s, hs, k, hk⟩ := h1
  obtain ⟨t, ht, l, hl⟩ := h2
  exact ⟨s * t, mul_notMem hs ht, k * l, by linear_combination l * hk + s * hl⟩

omit hN in
theorem LD.mono (hc : c' ∣ c) (h : LD N c x) : LD N c' x := by
  obtain ⟨s, hs, hk⟩ := h
  exact ⟨s, hs, hc.trans hk⟩

theorem LD.mem (hc : c ∈ N) (h : LD N c x) : x ∈ N := by
  obtain ⟨s, hs, k, hk⟩ := h
  have : s * x ∈ N := hk ▸ N.mul_mem_right k hc
  exact (hN.mem_or_mem this).resolve_left hs

theorem LD.iff_mem : LD N c x ↔ x ∈ satAt (Ideal.span {c}) N hN := by
  simp only [LD, mem_satAt, Ideal.mem_span_singleton]

/-- In a Bézout domain, `x` and `b ≠ 0` have a common factor with coprime cofactors. -/
theorem exists_coprime_factor [IsDomain D] [IsBezout D] (x : D) {b : D} (hb : b ≠ 0) :
    ∃ e x' b' : D, x = e * x' ∧ b = e * b' ∧ IsCoprime x' b' := by
  obtain ⟨x', hx'⟩ := IsBezout.gcd_dvd_left x b
  obtain ⟨b', hb'⟩ := IsBezout.gcd_dvd_right x b
  obtain ⟨α, β, hαβ⟩ := IsBezout.gcd_eq_sum x b
  have he0 : IsBezout.gcd x b ≠ 0 := by
    intro h; rw [h, zero_mul] at hb'; exact hb hb'
  refine ⟨_, x', b', hx', hb', α, β, ?_⟩
  have : IsBezout.gcd x b * (α * x' + β * b' - 1) = 0 := by
    linear_combination α * hx'.symm + β * hb'.symm + hαβ
  simpa [he0, sub_eq_zero] using this

/-- **Valuation arithmetic in a Bézout domain**: `bc ∣_N xy` forces `b ∣_N x` or `c ∣_N y`. -/
theorem LD.of_mul [IsDomain D] [IsBezout D] (hb : b ≠ 0) (hc : c ≠ 0)
    (h : LD N (b * c) (x * y)) : LD N b x ∨ LD N c y := by
  obtain ⟨e, x', b', rfl, rfl, ⟨α, β, hαβ⟩⟩ := exists_coprime_factor x hb
  obtain ⟨f, y', c', rfl, rfl, ⟨α', β', hαβ'⟩⟩ := exists_coprime_factor y hc
  by_cases hb' : b' ∈ N
  · by_cases hc' : c' ∈ N
    · exfalso
      obtain ⟨s, hs, k, hk⟩ := h
      have he : e ≠ 0 := left_ne_zero_of_mul hb
      have hf : f ≠ 0 := left_ne_zero_of_mul hc
      have hk' : s * x' * y' = b' * c' * k := by
        have : e * f * (s * x' * y' - b' * c' * k) = 0 := by linear_combination hk
        simpa [he, hf, sub_eq_zero] using this
      have hx' : x' ∉ N := fun hx => DartLean.UCPrufer.one_notMem N (hαβ ▸ N.add_mem (N.mul_mem_left α hx)
        (N.mul_mem_left β hb'))
      have hy' : y' ∉ N := fun hy => DartLean.UCPrufer.one_notMem N (hαβ' ▸ N.add_mem (N.mul_mem_left α' hy)
        (N.mul_mem_left β' hc'))
      exact mul_notMem (mul_notMem hs hx') hy' (hk' ▸ N.mul_mem_right k (N.mul_mem_right c' hb'))
    · exact Or.inr ⟨c', hc', y', by ring⟩
  · exact Or.inl ⟨b', hb', x', by ring⟩

theorem LD.of_sq [IsDomain D] [IsBezout D] {b : D} (hb : b ≠ 0) (h : LD N (b ^ 2) (x ^ 2)) :
    LD N b x := by
  rw [sq, sq] at h
  exact (LD.of_mul hb hb h).elim id id

theorem LD.of_cube [IsDomain D] [IsBezout D] {b : D} (hb : b ≠ 0) (h : LD N (b ^ 3) (x ^ 3)) :
    LD N b x := by
  rw [show b ^ 3 = b * b ^ 2 by ring, show x ^ 3 = x * x ^ 2 by ring] at h
  exact (LD.of_mul hb (pow_ne_zero 2 hb) h).elim id (LD.of_sq hb)

end LD

section HLocal

variable (hhl : IsHLocal D)
include hhl

/-- **Chinese remainder theorem at finitely many maximal ideals** (Matlis). -/
theorem exists_LD_crt {c : D} (hc : c ≠ 0) (T : Finset (Ideal D))
    (hT : ∀ N ∈ T, N.IsMaximal) (f : Ideal D → D) :
    ∃ x : D, ∀ N ∈ T, LD N c (x - f N) := by
  have hc' : Ideal.span {c} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  let I : T → Ideal D := fun i => satAt (Ideal.span {c}) i.val (hT i.val i.property).isPrime
  have hcop : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    exact isCoprime_satAt hhl hc' (hT i.val i.property) (hT j.val j.property) (fun h => hij (Subtype.ext h))
  obtain ⟨xb, hxb⟩ := Ideal.quotientInfToPiQuotient_surj hcop
    (fun i => Ideal.Quotient.mk (I i) (f i.val))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xb
  refine ⟨x, fun N hN => ?_⟩
  have : N.IsPrime := (hT N hN).isPrime
  have h := congrFun hxb ⟨N, hN⟩
  rw [Ideal.quotientInfToPiQuotient_mk'] at h
  exact LD.iff_mem.2 (Ideal.Quotient.eq.1 h)

/-- Units modulo `cD_N ∩ D` are the elements outside `N`. -/
theorem exists_LD_inv {c : D} (hc : c ≠ 0) {N : Ideal D} (hNm : N.IsMaximal) {r : D}
    (hr : r ∉ N) : ∃ ρ : D, LD N c (r * ρ - 1) := by
  have : N.IsPrime := hNm.isPrime
  have hc' : Ideal.span {c} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have htop := satAt_sup_span_eq_top hhl hc' hNm hr
  obtain ⟨i, hi, z, hz, hiz⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top :
    (1 : D) ∈ satAt (Ideal.span {c}) N hNm.isPrime ⊔ Ideal.span {r})
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  refine ⟨k, ?_⟩
  rw [show r * k - 1 = -i by linear_combination hiz]
  exact (LD.iff_mem.2 hi).neg

omit hhl in
/-- Local–global principle: divisibility at every maximal ideal containing `b`. -/
theorem dvd_of_forall_LD {b x : D}
    (h : ∀ N : Ideal D, N.IsMaximal → b ∈ N → LD N b x) : b ∣ x := by
  have := mem_of_forall_mem_satAt (J := Ideal.span {b}) (x := x) fun m hm hle => by
    have : m.IsPrime := hm.isPrime
    exact LD.iff_mem.1 (h m hm ((Ideal.span_singleton_le_iff_mem _).1 hle))
  exact Ideal.mem_span_singleton.1 this

end HLocal

section Hensel

/-- Hensel's lemma at `J₀`, for simple roots of monic polynomials. -/
def HenselCubic (J₀ : Ideal D) : Prop :=
  ∀ f : D[X], f.Monic → ∀ r : D, f.eval r ∈ J₀ → f.derivative.eval r ∉ J₀ →
    ∃ u : D, f.eval u = 0 ∧ LD J₀ (f.eval r) (u - r)

/-- Newton's form of Hensel's lemma at `J₀` for `X² - tX + 1`. -/
def HenselQuad (J₀ : Ideal D) : Prop :=
  ∀ t l s j : D, s ∉ J₀ → j ∈ J₀ → s * (l ^ 2 - t * l + 1) = (2 * l - t) ^ 2 * j →
    ∃ u : D, u ^ 2 - t * u + 1 = 0

variable [IsDomain D] [IsBezout D] {V : Type u} [CommRing V] [IsLocalRing V]
  (hV : Torch.IsMaximalCongruence V) (ψ : D →+* V) (hψ : Function.Injective ψ) {J₀ : Ideal D}
  (hunit : ∀ x, IsUnit (ψ x) ↔ x ∉ J₀) (hrep : ∀ v : V, ∃ y t : D, t ∉ J₀ ∧ ψ t * v = ψ y)
include hV hψ hunit hrep

theorem henselCubic_of : HenselCubic J₀ := by
  intro f hf r hfr hfr'
  have hmap : ∀ x, (f.map ψ).eval (ψ x) = ψ (f.eval x) := fun x => by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  obtain ⟨z, hz, hzr⟩ := Torch.exists_root_of_isMaximalCongruence hV (f.map ψ) (ψ r)
    (by rw [hmap, mem_maximalIdeal, mem_nonunits_iff, hunit, not_not]; exact hfr)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply, hunit]
      exact hfr')
  obtain ⟨y, t, ht, hyt⟩ := hrep z
  obtain ⟨u, rfl⟩ := Torch.exists_eq_of_monic_root ψ hψ ((hunit t).2 ht) hyt hf hz
  refine ⟨u, hψ (by rw [← hmap, hz, map_zero]), ?_⟩
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 hzr
  obtain ⟨y₁, t₁, ht₁, hv₁⟩ := hrep v
  refine ⟨t₁, ht₁, y₁, ?_⟩
  apply hψ
  rw [map_mul, map_mul, map_sub, ← hv, ← hmap, ← hv₁]
  ring

theorem henselQuad_of : HenselQuad J₀ := by
  intro t l s j hs hj hsj
  obtain ⟨w, hw⟩ := ((hunit s).2 hs).exists_left_inv
  set e := w * ψ j with he
  have hem : e ∈ maximalIdeal V := Ideal.mul_mem_left _ _ (by
    rw [mem_maximalIdeal, mem_nonunits_iff, hunit, not_not]; exact hj)
  let h : V[X] := X ^ 2 + X + C e
  obtain ⟨y, hy, -⟩ := Torch.exists_root_of_isMaximalCongruence hV h 0
    (by simpa [h] using hem) (by simp [h])
  have hy' : y ^ 2 + y + e = 0 := by simpa [h] using hy
  let g : D[X] := X ^ 2 + (-(C t * X) + 1)
  have hg : g.Monic := monic_X_pow_add (by compute_degree!)
  have hgeval : ∀ x : D, g.eval x = x ^ 2 - t * x + 1 := fun x => by simp [g]; ring
  have hψs : ψ s * (ψ l ^ 2 - ψ t * ψ l + 1) = (2 * ψ l - ψ t) ^ 2 * ψ j := by
    have := congrArg ψ hsj
    simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat] at this
    exact this
  have hgl : ψ l ^ 2 - ψ t * ψ l + 1 = (2 * ψ l - ψ t) ^ 2 * e := by
    rw [he]; linear_combination w * hψs - (ψ l ^ 2 - ψ t * ψ l + 1) * hw
  set z := ψ l + (2 * ψ l - ψ t) * y with hz
  have hgz : (g.map ψ).eval z = 0 := by
    simp only [g, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_neg,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_one, eval_add, eval_pow, eval_X,
      eval_neg, eval_mul, eval_C, eval_one]
    rw [hz]
    linear_combination hgl + (2 * ψ l - ψ t) ^ 2 * hy'
  obtain ⟨y₀, t₀, ht₀, hyt₀⟩ := hrep z
  obtain ⟨u, hu⟩ := Torch.exists_eq_of_monic_root ψ hψ ((hunit t₀).2 ht₀) hyt₀ hg hgz
  refine ⟨u, ?_⟩
  rw [← hgeval]
  apply hψ
  rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hu, hgz]

end Hensel

section Main

variable [IsDomain D] [IsBezout D] (hhl : IsHLocal D) {J₀ : Ideal D} (hJ₀ : J₀.IsMaximal)
include hhl hJ₀

/-- **The `J₀`-coordinate** (cubic step): for `b ∈ J₀` and `r ∉ J₀` there is a unit congruent to
`r` modulo `b` at `J₀` and to `1` modulo `b` at the given other maximal ideals. -/
theorem exists_unit_at_place (H : HenselCubic J₀) {b : D} (hb : b ≠ 0) (hbJ : b ∈ J₀)
    (S : Finset (Ideal D)) (hS : ∀ N ∈ S, N.IsMaximal) (hJS : J₀ ∉ S) {r : D} (hr : r ∉ J₀) :
    ∃ u : D, IsUnit u ∧ LD J₀ b (u - r) ∧ ∀ N ∈ S, LD N b (u - 1) := by
  classical
  have : J₀.IsPrime := hJ₀.isPrime
  have hr2 : r ^ 2 ∉ J₀ := fun h => hr (this.mem_of_pow_mem 2 h)
  obtain ⟨α, hα⟩ : ∃ α : D, 2 * r ^ 3 + α * r ^ 2 + 1 ∉ J₀ := by
    by_cases h : 2 * r ^ 3 + 1 ∈ J₀
    · refine ⟨1, fun h' => hr2 ?_⟩
      rw [show r ^ 2 = (2 * r ^ 3 + 1 * r ^ 2 + 1) - (2 * r ^ 3 + 1) by ring]
      exact sub_mem h' h
    · exact ⟨0, by simpa using h⟩
  obtain ⟨ρ, hρ⟩ := exists_LD_inv hhl hb hJ₀ hr
  set A := 1 - r ^ 3 - α * r ^ 2 with hA
  have hT : ∀ N ∈ insert J₀ S, N.IsMaximal := by
    intro N hN
    rcases Finset.mem_insert.1 hN with rfl | hN
    · exact hJ₀
    · exact hS N hN
  have hb3 : b ^ 3 ≠ 0 := pow_ne_zero 3 hb
  obtain ⟨a₂, ha₂⟩ := exists_LD_crt hhl hb3 (insert J₀ S) hT
    (fun N => if N = J₀ then α else -3)
  obtain ⟨a₁, ha₁⟩ := exists_LD_crt hhl hb3 (insert J₀ S) hT
    (fun N => if N = J₀ then A * ρ else 3)
  have hb_dvd : b ∣ b ^ 3 := dvd_pow_self b (by norm_num)
  have h₂J : LD J₀ b (a₂ - α) := by
    simpa using (ha₂ J₀ (Finset.mem_insert_self _ _)).mono hb_dvd
  have h₁J : LD J₀ b (a₁ - A * ρ) := by
    simpa using (ha₁ J₀ (Finset.mem_insert_self _ _)).mono hb_dvd
  let g : D[X] := X ^ 3 + (C a₂ * X ^ 2 + C a₁ * X - 1)
  have hg : g.Monic := monic_X_pow_add (by compute_degree!)
  have hgeval : ∀ x, g.eval x = x ^ 3 + a₂ * x ^ 2 + a₁ * x - 1 := fun x => by simp [g]; ring
  have hgder : ∀ x, g.derivative.eval x = 3 * x ^ 2 + 2 * a₂ * x + a₁ := fun x => by
    simp [g]; ring
  have hgr : LD J₀ b (g.eval r) := by
    rw [hgeval, show r ^ 3 + a₂ * r ^ 2 + a₁ * r - 1 =
      r ^ 2 * (a₂ - α) + r * (a₁ - A * ρ) + A * (r * ρ - 1) by rw [hA]; ring]
    exact ((h₂J.mul_left _).add (h₁J.mul_left _)).add (hρ.mul_left _)
  have hgrJ : g.eval r ∈ J₀ := hgr.mem hbJ
  have hgr' : g.derivative.eval r ∉ J₀ := by
    intro hd
    have h1 : LD J₀ b (r * g.derivative.eval r - (2 * r ^ 3 + α * r ^ 2 + 1)) := by
      rw [hgder, show r * (3 * r ^ 2 + 2 * a₂ * r + a₁) - (2 * r ^ 3 + α * r ^ 2 + 1) =
        2 * r ^ 2 * (a₂ - α) + r * (a₁ - A * ρ) + A * (r * ρ - 1) by rw [hA]; ring]
      exact ((h₂J.mul_left _).add (h₁J.mul_left _)).add (hρ.mul_left _)
    exact hα (by simpa using sub_mem (J₀.mul_mem_left r hd) (h1.mem hbJ))
  obtain ⟨u, hu, hur⟩ := H g hg r hgrJ hgr'
  rw [hgeval] at hu
  refine ⟨u, IsUnit.of_mul_eq_one (u ^ 2 + a₂ * u + a₁) (by linear_combination hu),
    hgr.trans hur, fun N hN => ?_⟩
  have : N.IsPrime := (hS N hN).isPrime
  have hNJ : N ≠ J₀ := fun h => hJS (h ▸ hN)
  have h₂ : LD N (b ^ 3) (a₂ + 3) := by
    simpa [hNJ] using ha₂ N (Finset.mem_insert_of_mem hN)
  have h₁ : LD N (b ^ 3) (a₁ - 3) := by
    simpa [hNJ] using ha₁ N (Finset.mem_insert_of_mem hN)
  refine LD.of_cube hb ?_
  rw [show (u - 1) ^ 3 = -(u ^ 2 * (a₂ + 3)) - u * (a₁ - 3) by linear_combination hu]
  exact (h₂.mul_left _).neg.sub (h₁.mul_left _)

omit [IsBezout D] hhl hJ₀ in
/-- A nonzero maximal ideal contains `m` with `m (m + 2) ≠ 0`. -/
theorem exists_mem_mul_ne_zero (hJ0 : J₀ ≠ ⊥) : ∃ m ∈ J₀, m * (m + 2) ≠ 0 := by
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  by_cases h2 : m + 2 = 0
  · refine ⟨2 * m, J₀.mul_mem_left 2 hm, ?_⟩
    have h20 : (2 : D) ≠ 0 := by
      intro h; apply hm0; linear_combination h2 - h
    refine mul_ne_zero (mul_ne_zero h20 hm0) ?_
    rw [show 2 * m + 2 = m by linear_combination h2]
    exact hm0
  · exact ⟨m, hm, mul_ne_zero hm0 h2⟩

/-- **An off-place coordinate** (quadratic step): for a maximal `M ≠ J₀` and `r ∉ M` there is a
unit congruent to `r` modulo `b` at `M` and to `1` modulo `b` at the given maximal ideals other
than `M` and `J₀`. -/
theorem exists_unit_off_place (hJ0 : J₀ ≠ ⊥) (H : HenselQuad J₀) {b : D} (hb : b ≠ 0)
    {M : Ideal D} (hM : M.IsMaximal) (hMJ : M ≠ J₀) (S : Finset (Ideal D))
    (hS : ∀ N ∈ S, N.IsMaximal) {r : D} (hr : r ∉ M) :
    ∃ w : D, IsUnit w ∧ LD M b (w - r) ∧ ∀ N ∈ S, N ≠ M → N ≠ J₀ → LD N b (w - 1) := by
  classical
  have : J₀.IsPrime := hJ₀.isPrime
  have : M.IsPrime := hM.isPrime
  obtain ⟨m, hmJ, hq0⟩ := exists_mem_mul_ne_zero hJ0
  set l := 1 + m with hl
  set q := m * (m + 2) with hq
  have hlJ : l ∉ J₀ := fun h => DartLean.UCPrufer.one_notMem J₀ (by
    have := sub_mem h hmJ; rwa [hl, add_sub_cancel_right] at this)
  have hqJ : q ∈ J₀ := J₀.mul_mem_right _ hmJ
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  obtain ⟨μ, hμ⟩ := exists_LD_inv hhl hq3 hJ₀ hlJ
  obtain ⟨ρ, hρ⟩ := exists_LD_inv hhl (pow_ne_zero 2 hb) hM hr
  have hc : b ^ 2 * q ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb) hq3
  have hT : ∀ N ∈ insert J₀ (insert M S), N.IsMaximal := by
    intro N hN
    rcases Finset.mem_insert.1 hN with rfl | hN
    · exact hJ₀
    rcases Finset.mem_insert.1 hN with rfl | hN
    · exact hM
    · exact hS N hN
  obtain ⟨t, ht⟩ := exists_LD_crt hhl hc (insert J₀ (insert M S)) hT
    (fun N => if N = J₀ then l + μ else if N = M then r + ρ else 2)
  -- the root, via Newton's lemma at `J₀`
  have htJ : LD J₀ (q ^ 3) (t - (l + μ)) := by
    simpa using (ht J₀ (Finset.mem_insert_self _ _)).mono (dvd_mul_left _ _)
  have hgl : LD J₀ (q ^ 3) (l ^ 2 - t * l + 1) := by
    rw [show l ^ 2 - t * l + 1 = -(l * (t - (l + μ))) - (l * μ - 1) by ring]
    exact (htJ.mul_left l).neg.sub hμ
  obtain ⟨s₁, hs₁, k, hk⟩ := hgl
  have hd : (2 * l - t) * l = q + (l ^ 2 - t * l + 1) := by rw [hl, hq]; ring
  have hglJ : l ^ 2 - t * l + 1 ∈ J₀ :=
    LD.mem (J₀.pow_mem_of_mem hqJ 3 (by norm_num)) ⟨s₁, hs₁, k, hk⟩
  have hdJ : 2 * l - t ∈ J₀ := by
    have : (2 * l - t) * l ∈ J₀ := hd ▸ J₀.add_mem hqJ hglJ
    exact (hJ₀.isPrime.mem_or_mem this).resolve_right hlJ
  set σ := s₁ + q ^ 2 * k with hσ
  have hσJ : σ ∉ J₀ := fun h => hs₁ (by
    have := sub_mem h (J₀.mul_mem_right k (J₀.pow_mem_of_mem hqJ 2 (by norm_num)))
    rwa [hσ, add_sub_cancel_right] at this)
  have hqσ : q * σ = s₁ * l * (2 * l - t) := by
    rw [hσ]; linear_combination (-s₁) * hd - hk
  obtain ⟨u, hu⟩ := H t l (σ ^ 3 * s₁) (s₁ ^ 3 * l ^ 3 * (2 * l - t) * k)
    (mul_notMem (fun h => hσJ (hJ₀.isPrime.mem_of_pow_mem 3 h)) hs₁)
    (J₀.mul_mem_right _ (J₀.mul_mem_left _ hdJ)) (by
      calc σ ^ 3 * s₁ * (l ^ 2 - t * l + 1) = σ ^ 3 * (q ^ 3 * k) := by rw [mul_assoc, hk]
        _ = (q * σ) ^ 3 * k := by ring
        _ = _ := by rw [hqσ]; ring)
  have hu1 : u * (t - u) = 1 := by linear_combination -hu
  -- choose the root close to `r` at `M`
  have hMJ' : ¬ M = J₀ := hMJ
  have htM : LD M (b ^ 2) (t - (r + ρ)) := by
    simpa [hMJ'] using (ht M (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).mono
      (dvd_mul_right _ _)
  have hprod : LD M (b * b) ((r - u) * (r - (t - u))) := by
    rw [show (r - u) * (r - (t - u)) = -(r * (t - (r + ρ))) - (r * ρ - 1) by
      linear_combination hu1, ← sq]
    exact (htM.mul_left r).neg.sub hρ
  have hroot : ∀ w, w ^ 2 - t * w + 1 = 0 → IsUnit w ∧
      ∀ N ∈ S, N ≠ M → N ≠ J₀ → LD N b (w - 1) := by
    intro w hw
    refine ⟨IsUnit.of_mul_eq_one (t - w) (by linear_combination -hw), fun N hN hNM hNJ => ?_⟩
    have : N.IsPrime := (hS N hN).isPrime
    have htN : LD N (b ^ 2) (t - 2) := by
      simpa [hNM, hNJ] using
        (ht N (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hN))).mono (dvd_mul_right _ _)
    refine LD.of_sq hb ?_
    rw [show (w - 1) ^ 2 = (t - 2) * w by linear_combination hw]
    exact htN.mul_right w
  rcases LD.of_mul hb hb hprod with h | h
  · obtain ⟨hu', hS'⟩ := hroot u hu
    exact ⟨u, hu', by simpa using h.neg, hS'⟩
  · obtain ⟨hu', hS'⟩ := hroot (t - u) (by linear_combination hu)
    exact ⟨t - u, hu', by simpa using h.neg, hS'⟩

/-- An `h`-local Bézout domain with a henselian nonzero maximal ideal has stable
range 1. -/
theorem stableRangeOne (hJ0 : J₀ ≠ ⊥) (H₁ : HenselCubic J₀) (H₂ : HenselQuad J₀) (a b x : D)
    (hx : x * a + b = 1) : ∃ y : D, IsUnit (a + y * b) := by
  classical
  suffices h : ∃ u : D, IsUnit u ∧ b ∣ u - a by
    obtain ⟨u, hu, k, hk⟩ := h
    exact ⟨k, by rw [show a + k * b = u by linear_combination -hk]; exact hu⟩
  by_cases hb0 : b = 0
  · subst hb0
    exact ⟨a, IsUnit.of_mul_eq_one x (by linear_combination hx), by simp⟩
  by_cases hbu : IsUnit b
  · exact ⟨1, isUnit_one, hbu.dvd⟩
  have hspan : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hspan' : Ideal.span {b} ≠ ⊤ := by rwa [Ne, Ideal.span_singleton_eq_top]
  have hfin := hhl.1 _ hspan hspan'
  set S := hfin.toFinset with hSdef
  have hmemS : ∀ N, N ∈ S ↔ N.IsMaximal ∧ b ∈ N := fun N => by
    rw [hSdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.span_singleton_le_iff_mem]
  have hSmax : ∀ N ∈ S, N.IsMaximal := fun N hN => ((hmemS N).1 hN).1
  have haN : ∀ N ∈ S, a ∉ N := fun N hN ha => ((hSmax N hN).ne_top) ((Ideal.eq_top_iff_one _).2
    (hx ▸ N.add_mem (N.mul_mem_left x ha) ((hmemS N).1 hN).2))
  -- coordinate units
  have hcoord : ∀ N ∈ S, ∃ u : D, IsUnit u ∧ LD N b (u - a) ∧
      ∀ N' ∈ S, N' ≠ N → LD N' b (u - 1) := by
    intro N hN
    have hNm := hSmax N hN
    have hSe : ∀ N' ∈ S.erase J₀, N'.IsMaximal := fun N' h => hSmax N' (Finset.mem_of_mem_erase h)
    by_cases hNJ : N = J₀
    · subst hNJ
      obtain ⟨u, hu, h1, h2⟩ := exists_unit_at_place hhl hNm H₁ hb0 ((hmemS N).1 hN).2
        (S.erase N) hSe (Finset.notMem_erase _ _) (haN N hN)
      exact ⟨u, hu, h1, fun N' hN' hne => h2 N' (Finset.mem_erase.2 ⟨hne, hN'⟩)⟩
    obtain ⟨w, hw, hwN, hwS⟩ := exists_unit_off_place hhl hJ₀ hJ0 H₂ hb0 hNm hNJ S hSmax
      (haN N hN)
    by_cases hJS : J₀ ∈ S
    · obtain ⟨w', hw'⟩ := hw.exists_right_inv
      have hw'J : w' ∉ J₀ := fun h => (hJ₀.ne_top) ((Ideal.eq_top_iff_one _).2
        (hw' ▸ J₀.mul_mem_left w h))
      obtain ⟨u₃, hu₃, h3J, h3S⟩ := exists_unit_at_place hhl hJ₀ H₁ hb0 ((hmemS J₀).1 hJS).2
        (S.erase J₀) hSe (Finset.notMem_erase _ _) hw'J
      refine ⟨w * u₃, hw.mul hu₃, ?_, fun N' hN' hne => ?_⟩
      · have : N.IsPrime := hNm.isPrime
        rw [show w * u₃ - a = (w - a) * u₃ + a * (u₃ - 1) by ring]
        exact (hwN.mul_right _).add ((h3S N (Finset.mem_erase.2 ⟨hNJ, hN⟩)).mul_left _)
      · have : N'.IsPrime := (hSmax N' hN').isPrime
        by_cases hN'J : N' = J₀
        · subst hN'J
          rw [show w * u₃ - 1 = w * (u₃ - w') by linear_combination hw']
          exact h3J.mul_left w
        · rw [show w * u₃ - 1 = (w - 1) * u₃ + (u₃ - 1) by ring]
          exact ((hwS N' hN' hne hN'J).mul_right _).add
            (h3S N' (Finset.mem_erase.2 ⟨hN'J, hN'⟩))
    · exact ⟨w, hw, hwN, fun N' hN' hne => hwS N' hN' hne (fun h => hJS (h ▸ hN'))⟩
  -- multiply the coordinate units together
  have hprod : ∀ T ⊆ S, ∃ u : D, IsUnit u ∧
      ∀ N ∈ S, LD N b (u - if N ∈ T then a else 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, isUnit_one, fun N hN => ?_⟩
      have : N.IsPrime := (hSmax N hN).isPrime
      simpa using (LD.zero (N := N) b)
    | insert N₀ T hN₀ ih =>
      intro hTS
      obtain ⟨u, hu, hu'⟩ := ih ((Finset.subset_insert _ _).trans hTS)
      obtain ⟨v, hv, hv0, hv'⟩ := hcoord N₀ (hTS (Finset.mem_insert_self _ _))
      refine ⟨u * v, hu.mul hv, fun N hN => ?_⟩
      have : N.IsPrime := (hSmax N hN).isPrime
      by_cases hNN : N = N₀
      · subst hNN
        have h1 := hu' N hN
        simp only [hN₀, ite_false] at h1
        simp only [Finset.mem_insert_self, ite_true]
        rw [show u * v - a = (u - 1) * v + (v - a) by ring]
        exact (h1.mul_right _).add hv0
      · have h1 := hu' N hN
        have h2 := hv' N hN hNN
        rw [show (u * v - if N ∈ insert N₀ T then a else 1) =
          (u - if N ∈ T then a else 1) * v + (if N ∈ T then a else 1) * (v - 1) by
          simp only [Finset.mem_insert, hNN, false_or]; ring]
        exact (h1.mul_right _).add (h2.mul_left _)
  obtain ⟨u, hu, hu'⟩ := hprod S subset_rfl
  refine ⟨u, hu, dvd_of_forall_LD fun N hNm hbN => ?_⟩
  have hN : N ∈ S := (hmemS N).2 ⟨hNm, hbN⟩
  simpa [hN] using hu' N hN

end Main

end HLocalSR

end DartLean
