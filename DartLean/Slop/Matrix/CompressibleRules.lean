module

public import DartLean.Slop.Matrix.Compressible
public import DartLean.Slop.Radicals.SimpleRing
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

universe u

namespace DartLean

/-! # Sufficient conditions for compressibility (`PROP_000144`)

Shared lemmas for `T_100400` (top simple ⟹ compressible), `T_100401` (Bezout + ACCP ⟹
compressible) and `T_100402` (PCI ⟹ compressible).

* `cornerCenter_eq_centerCorner_of_sum` — the **Morita step**, with no semiprimeness: if a central
  element `u` with `e * u = e` lies in `R e R` (`u = ∑ aᵢ e bᵢ`), then `Z(eRe) = e Z(R) e`.  For
  `x ∈ Z(eRe)` the element `z = ∑ aᵢ x bᵢ` is central and `e z e = x`.  With `u = 1` this is the
  full-idempotent case (Lam, *Lectures on Modules and Rings*, (18.41)–(18.42) for the bimodule
  `ₑᵣₑ(eR)_R`).  It sharpens `cornerCenter_eq_centerCorner_of_isFull`
  (`DartLean/Slop/Matrix/CompressibleInjective.lean`), which assumes `R` semiprime.
* `p144_of_forall_full` — a ring all of whose nonzero idempotents are full is compressible;
  `p144_of_isSimpleRing_quotient_jacobson` — **top simple ⟹ compressible**.
* `p144_of_isPrincipalIdealRing` — **a left principal ideal ring is compressible**: for every
  idempotent `e`, the two-sided ideal `R e R` is generated (as a left ideal) by a *central*
  idempotent `ε` (Fitting's lemma plus Dedekind-finiteness of a Noetherian ring).
* `isNoetherianRing_of_isBezout_of_wellFoundedGT` — Bezout + ACC on principal left ideals ⟹
  left Noetherian (hence a left principal ideal ring).
-/

variable {R : Type u} [Ring R]

/-! ### The Morita step -/

/-- **`Z(eRe) = e Z(R) e` as soon as `R e R` contains a central `u` with `e u = e`.**  No
semiprimeness is needed. -/
theorem cornerCenter_eq_centerCorner_of_sum {ι : Type*} (s : Finset ι) (a b : ι → R) {e u : R}
    (he : IsIdempotentElem e) (hu : u ∈ Set.center R) (heu : e * u = e)
    (hsum : ∑ i ∈ s, a i * e * b i = u) : cornerCenter e = centerCorner e := by
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter he)
  rintro _ ⟨⟨r, rfl⟩, hc⟩
  set x := e * r * e with hxdef
  have hee : e * e = e := he.eq
  have hex : e * x = x := by rw [hxdef, ← mul_assoc, ← mul_assoc, hee]
  have hxe : x * e = x := by rw [hxdef, mul_assoc, hee]
  have hc' : ∀ w : R, x * (e * w * e) = e * w * e * x := fun w => hc _ ⟨w, rfl⟩
  have hucen := Semigroup.mem_center_iff.mp hu
  have hue : u * e = e := by rw [← hucen e, heu]
  have hux : u * x = x := by rw [← hex, ← mul_assoc, hue]
  have hxu : x * u = x := by rw [hucen x, hux]
  set z := ∑ i ∈ s, a i * x * b i with hzdef
  clear_value x z
  have hzu : z * u = z := by
    rw [hzdef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, hucen (b i), ← mul_assoc, mul_assoc (a i), hxu]
  have hcen : z ∈ Set.center R := by
    rw [Semigroup.mem_center_iff]
    intro g
    -- each term of `g * z` is fixed by left multiplication by `u`
    have h1 : g * z = u * (g * z) := by
      rw [hzdef, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc g * (a k * x * b k) = g * a k * (u * x) * b k := by rw [hux]; noncomm_ring
        _ = u * (g * (a k * x * b k)) := by
          rw [← mul_assoc (g * a k) u x, hucen (g * a k)]
          noncomm_ring
    have hterm : ∀ l k, a l * e * b l * (g * (a k * x * b k)) =
        a l * x * b l * g * (a k * e * b k) := by
      intro l k
      calc a l * e * b l * (g * (a k * x * b k))
          = a l * (e * (b l * g * a k) * (e * x)) * b k := by
            rw [hex]; noncomm_ring
        _ = a l * (x * (e * (b l * g * a k) * e)) * b k := by
            rw [hc']; noncomm_ring
        _ = a l * (x * e) * b l * g * (a k * e * b k) := by noncomm_ring
        _ = a l * x * b l * g * (a k * e * b k) := by rw [hxe]
    calc g * z = u * (g * z) := h1
      _ = ∑ l ∈ s, ∑ k ∈ s, a l * e * b l * (g * (a k * x * b k)) := by
          rw [← hsum, hzdef, Finset.mul_sum, Finset.sum_mul_sum]
      _ = ∑ l ∈ s, ∑ k ∈ s, a l * x * b l * g * (a k * e * b k) := by simp_rw [hterm]
      _ = ∑ l ∈ s, a l * x * b l * g * u := by simp_rw [← Finset.mul_sum, hsum]
      _ = z * g * u := by rw [hzdef, Finset.sum_mul, Finset.sum_mul]
      _ = z * g := by rw [mul_assoc, hucen g, ← mul_assoc, hzu]
  refine ⟨z, hcen, ?_⟩
  -- `e z e = x`
  have hterm : ∀ k, e * (a k * x * b k) * e = x * (e * (a k * e * b k) * e) := by
    intro k
    calc e * (a k * x * b k) * e = e * a k * (e * x) * (e * b k * e) := by
          rw [hex]
          calc e * (a k * x * b k) * e = e * a k * (x * e) * b k * e := by rw [hxe]; noncomm_ring
            _ = e * a k * x * (e * b k * e) := by noncomm_ring
      _ = e * a k * e * x * (e * b k * e) := by noncomm_ring
      _ = x * (e * a k * e) * (e * b k * e) := by rw [← hc' (a k)]
      _ = x * (e * (a k * e * b k) * e) := by
          rw [show x * (e * a k * e) * (e * b k * e) = x * e * a k * (e * e) * b k * e by
            noncomm_ring, hee]
          noncomm_ring
  change e * z * e = e * r * e
  rw [← hxdef]
  rw [hzdef, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hterm]
  rw [← Finset.mul_sum, show (∑ i ∈ s, e * (a i * e * b i) * e) = e * u * e by
    rw [← hsum, Finset.mul_sum, Finset.sum_mul], heu, hee, hxe]

/-- Elements of the left ideal `R c R` (the left span of `c R`) are finite sums `∑ aᵢ c bᵢ`. -/
theorem exists_sum_of_mem_span_range {c w : R}
    (hw : w ∈ Submodule.span R (Set.range (c * ·))) :
    ∃ (s : Finset R) (a : R → R), ∑ i ∈ s, a i * c * i = w := by
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  refine ⟨f.support, f, ?_⟩
  rw [← hf, Finsupp.sum]
  simp [smul_eq_mul, mul_assoc]

/-- `R c R` is closed under right multiplication. -/
theorem mul_mem_span_range {c w : R} (hw : w ∈ Submodule.span R (Set.range (c * ·))) (y : R) :
    w * y ∈ Submodule.span R (Set.range (c * ·)) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact Submodule.subset_span ⟨r * y, by simp [mul_assoc]⟩
  | zero => simp
  | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Submodule.smul_mem _ a hx

/-- The Morita step, with the membership `u ∈ R e R` stated as membership in a left span. -/
theorem cornerCenter_eq_centerCorner_of_mem_span {e u : R} (he : IsIdempotentElem e)
    (hu : u ∈ Set.center R) (heu : e * u = e)
    (hmem : u ∈ Submodule.span R (Set.range (e * ·))) : cornerCenter e = centerCorner e := by
  obtain ⟨s, a, hs⟩ := exists_sum_of_mem_span_range hmem
  exact cornerCenter_eq_centerCorner_of_sum s a id he hu heu hs

/-- **A ring all of whose nonzero idempotents are full is compressible.** -/
theorem p144_of_forall_full
    (h : ∀ e : R, IsIdempotentElem e → e ≠ 0 → ∃ (n : ℕ) (a b : Fin n → R),
      ∑ i, a i * e * b i = 1) : P_144 R := by
  intro e he
  by_cases he0 : e = 0
  · exact cornerCenter_eq_centerCorner_of_sum (∅ : Finset R) id id he
      (Set.zero_mem_center) (by rw [he0, mul_zero]) (by simp)
  · obtain ⟨n, a, b, hab⟩ := h e he he0
    exact cornerCenter_eq_centerCorner_of_sum Finset.univ a b he (Set.one_mem_center)
      (mul_one e) hab

/-! ### Top simple rings -/

/-- In a top simple ring every nonzero idempotent `e` is full: `ē ≠ 0` in the simple ring
`R ⧸ J`, so `∑ sᵢ e tᵢ ≡ 1 mod J`, and an element `≡ 1 mod J` is a unit. -/
theorem exists_sum_eq_one_of_isSimpleRing_quotient_jacobson
    (hs : IsSimpleRing (R ⧸ Ring.jacobson R)) {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    ∃ (n : ℕ) (a b : Fin n → R), ∑ i, a i * e * b i = 1 := by
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have hπe : π e ≠ 0 := by
    intro h
    have hJ : e ∈ Ring.jacobson R := Ideal.Quotient.eq_zero_iff_mem.mp h
    have hunit := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left (x := e)).mp hJ (-1)
    obtain ⟨v, hv⟩ := hunit
    have h0 : (1 + -1 * e) * e = 0 := by
      have := he.eq
      rw [add_mul, one_mul, neg_one_mul, neg_mul, this, add_neg_cancel]
    apply he0
    rw [← hv] at h0
    have := congrArg (fun y => (↑v⁻¹ : R) * y) h0
    simpa [← mul_assoc] using this
  obtain ⟨n, s, t, hst⟩ := SimpleRing.exists_sum_mul_mul_eq_one hπe
  have hsurj := Ideal.Quotient.mk_surjective (I := Ring.jacobson R)
  choose lift hlift using hsurj
  set w := ∑ i, lift (s i) * e * lift (t i) with hw
  have hπw : π w = 1 := by
    rw [hw, map_sum]
    simp only [map_mul]
    simp only [π, hlift]
    exact hst
  have hJ : w - 1 ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq]
    simpa using hπw
  have hunit := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left (x := w - 1)).mp hJ 1
  rw [one_mul, add_sub_cancel] at hunit
  obtain ⟨v, hv⟩ := hunit
  refine ⟨n, fun i => (↑v⁻¹ : R) * lift (s i), fun i => lift (t i), ?_⟩
  calc ∑ i, (↑v⁻¹ : R) * lift (s i) * e * lift (t i) = (↑v⁻¹ : R) * w := by
        rw [hw, Finset.mul_sum]
        simp only [mul_assoc]
    _ = 1 := by rw [← hv]; exact v.inv_mul

/-- **Top simple ⟹ compressible** (T_100400). -/
theorem p144_of_isSimpleRing_quotient_jacobson (hs : IsSimpleRing (R ⧸ Ring.jacobson R)) :
    P_144 R :=
  p144_of_forall_full fun _ he he0 => exists_sum_eq_one_of_isSimpleRing_quotient_jacobson hs he he0

/-! ### Left principal ideal rings -/

/-- **Bezout + ACC on principal left ideals ⟹ left Noetherian.**  A maximal principal left ideal
`P` inside a left ideal `I` absorbs every `x ∈ I`, because `P + R x` is finitely generated, hence
principal. -/
theorem isNoetherianRing_of_isBezout_of_wellFoundedGT [IsBezout R]
    (hacc : WellFoundedGT {I : Ideal R // I.IsPrincipal}) : IsNoetherianRing R := by
  refine ⟨fun I => ?_⟩
  obtain ⟨⟨P, hP⟩, hPI, hmax⟩ := (wellFounded_gt (α := {I : Ideal R // I.IsPrincipal})).has_min
    {Q | Q.val ≤ I} ⟨⟨⊥, ⟨0, by simp⟩⟩, show (⊥ : Ideal R) ≤ I from bot_le⟩
  have hPeq : P = I := by
    refine le_antisymm hPI fun x hx => ?_
    have hfg : (P ⊔ Ideal.span {x}).FG := hP.fg.sup (Submodule.fg_span_singleton x)
    have hprin := IsBezout.isPrincipal_of_FG _ hfg
    have hle : P ⊔ Ideal.span {x} ≤ I := sup_le hPI (Ideal.span_singleton_le_iff_mem _ |>.mpr hx)
    have hnlt := hmax ⟨_, hprin⟩ hle
    have hPle : P ≤ P ⊔ Ideal.span {x} := le_sup_left
    have : P = P ⊔ Ideal.span {x} := by
      by_contra hne
      exact hnlt (lt_of_le_of_ne (α := {I : Ideal R // I.IsPrincipal}) hPle
        (fun h => hne (congrArg Subtype.val h)))
    rw [this]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
  rw [← hPeq]
  exact hP.fg

/-- **A left principal ideal ring is compressible** (T_100401, left-handed core). -/
theorem p144_of_isPrincipalIdealRing [IsPrincipalIdealRing R] : P_144 R := by
  intro e he
  set T : Ideal R := Submodule.span R (Set.range (e * ·)) with hTdef
  have heT : e ∈ T := Submodule.subset_span ⟨1, mul_one e⟩
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal T).principal
  have hmemT : ∀ w, w ∈ T ↔ ∃ d, d * a = w := fun w => by
    rw [ha]; exact Ideal.mem_span_singleton'
  have haT : a ∈ T := (hmemT a).mpr ⟨1, one_mul a⟩
  have hTr : ∀ w ∈ T, ∀ y, w * y ∈ T := fun w hw y => mul_mem_span_range hw y
  -- `a r ∈ R a`
  have har : ∀ r, ∃ h, a * r = h * a := fun r => by
    obtain ⟨h, hh⟩ := (hmemT _).mp (hTr a haT r); exact ⟨h, hh.symm⟩
  -- `a ∈ R a²`
  have ha2 : ∃ g, a = g * (a * a) := by
    have hle : T ≤ Ideal.span {a * a} := by
      rw [hTdef, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      obtain ⟨d, hd⟩ := (hmemT _).mp (hTr e heT r)
      obtain ⟨g, hg⟩ := (hmemT _).mp (hTr e heT d)
      refine Ideal.mem_span_singleton'.mpr ⟨g, ?_⟩
      change g * (a * a) = e * r
      rw [← mul_assoc, hg, mul_assoc, hd, ← mul_assoc, he.eq]
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp (hle haT)
    exact ⟨g, hg.symm⟩
  -- `a^(k+1) ∈ R a^(k+2)`
  have hstep : ∀ k : ℕ, ∃ h, a ^ (k + 1) = h * a ^ (k + 2) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨g, hg⟩ := ha2
      exact ⟨g, by norm_num [pow_two]; exact hg⟩
    | succ k ih =>
      obtain ⟨h, hh⟩ := ih
      obtain ⟨h', hh'⟩ := har h
      refine ⟨h', ?_⟩
      rw [pow_succ' a (k + 1), hh, ← mul_assoc, hh', mul_assoc, ← pow_succ' a (k + 2)]
  have hchain : ∀ m j : ℕ, ∃ h, a ^ (m + 1) = h * a ^ (m + 1 + j) := by
    intro m j
    induction j with
    | zero => exact ⟨1, by simp⟩
    | succ j ih =>
      obtain ⟨h, hh⟩ := ih
      obtain ⟨h', hh'⟩ := hstep (m + j)
      refine ⟨h * h', ?_⟩
      rw [hh, show m + 1 + j = m + j + 1 by omega, hh', mul_assoc,
        show m + j + 2 = m + 1 + (j + 1) by omega]
  -- Fitting: pick `n ≥ 1` with `ker (·aⁿ) ∩ R aⁿ = 0`
  set f : Module.End R R := LinearMap.toSpanSingleton R R a
  have hfpow : ∀ n x, (f ^ n) x = x * a ^ n := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, mul_apply_eq_comp, ih]
      change x * a * a ^ n = x * a ^ (n + 1)
      rw [mul_assoc, pow_succ']
  obtain ⟨n, hdisj, hn1⟩ :=
    ((Module.End.eventually_disjoint_ker_pow_range_pow f).and
      (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set c := a ^ (m + 1) with hcdef
  have hzero : ∀ y z : R, (y * c) * c = 0 → y * c = 0 := by
    intro y z hyc
    have hk : y * c ∈ LinearMap.ker (f ^ (m + 1)) := by
      rw [LinearMap.mem_ker, hfpow]; exact hyc
    have hr : y * c ∈ LinearMap.range (f ^ (m + 1)) := ⟨y, hfpow _ _⟩
    have := hdisj.le_bot ⟨hk, hr⟩
    simpa using this
  obtain ⟨h, hh⟩ : ∃ h, c = h * (c * c) := by
    obtain ⟨h, hh⟩ := hchain m (m + 1)
    refine ⟨h, ?_⟩
    rw [hcdef, ← pow_add]; exact hh
  set ε := h * c with hεdef
  clear_value ε
  have hcε : c * ε = c := by
    have := hzero (1 - c * h) 0 (by
      rw [show (1 - c * h) * c * c = c * c - c * (h * (c * c)) by noncomm_ring, ← hh, sub_self])
    rw [sub_mul, one_mul, sub_eq_zero, mul_assoc] at this
    rw [hεdef]; exact this.symm
  have hεε : ε * ε = ε := by
    have := hzero ((ε - 1) * h) 0 (by
      rw [show (ε - 1) * h * c * c = (ε - 1) * (h * (c * c)) by noncomm_ring, ← hh, sub_mul,
        one_mul, hεdef, mul_assoc, ← hh, sub_self])
    rw [mul_assoc, ← hεdef, sub_mul, one_mul, sub_eq_zero] at this
    exact this
  have hcT : c ∈ T := by
    rw [hcdef, pow_succ']; exact hTr a haT _
  have hεT : ε ∈ T := by rw [hεdef]; exact T.smul_mem h hcT
  have hTc : ∀ w ∈ T, ∃ d, w = d * c := by
    intro w hw
    obtain ⟨d, hd⟩ := (hmemT w).mp hw
    obtain ⟨h1, hh1⟩ := hchain 0 m
    refine ⟨d * h1, ?_⟩
    have hh1' := hh1
    rw [zero_add, pow_one, add_comm 1 m] at hh1'
    rw [← hd, hh1', mul_assoc]
  have heε : e * ε = e := by
    obtain ⟨d, hd⟩ := hTc e heT
    rw [hd, mul_assoc, hcε]
  -- `ε r ε = ε r`
  have hleft : ∀ r, ε * r * ε = ε * r := by
    intro r
    obtain ⟨d, hd⟩ := hTc (ε * r) (hTr ε hεT r)
    rw [hd, mul_assoc, hcε]
  -- `(1 - ε) r ε = 0`
  set φ := 1 - ε with hφdef
  clear_value φ
  have hεφ : ε * φ = 0 := by rw [hφdef, mul_sub, mul_one, hεε, sub_self]
  have hφε : φ * ε = 0 := by rw [hφdef, sub_mul, one_mul, hεε, sub_self]
  have hφφ : φ * φ = φ := by
    have : φ * φ = φ - ε * φ := by rw [hφdef]; noncomm_ring
    rw [this, hεφ, sub_zero]
  set S : Ideal R := Submodule.span R (Set.range (φ * ·)) with hSdef
  obtain ⟨x, hx⟩ := (IsPrincipalIdealRing.principal S).principal
  have hmemS : ∀ w, w ∈ S ↔ ∃ d, d * x = w := fun w => by
    rw [hx]; exact Ideal.mem_span_singleton'
  have hεS : ∀ w ∈ S, ∀ c', ε * c' * w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, rfl⟩ := hy
      intro c'
      change ε * c' * (φ * r) = 0
      rw [← mul_assoc, hφdef, mul_sub, mul_one, hleft, sub_self, zero_mul]
    | zero => intro c'; simp
    | add y y' _ _ hy hy' => intro c'; rw [mul_add, hy, hy', add_zero]
    | smul d y _ hy => intro c'; rw [smul_eq_mul, ← mul_assoc, mul_assoc ε, hy]
  have hxS : x ∈ S := (hmemS x).mpr ⟨1, one_mul x⟩
  have hεx : ε * x = 0 := by simpa using hεS x hxS 1
  have hφx : φ * x = x := by rw [hφdef, sub_mul, one_mul, hεx, sub_zero]
  obtain ⟨c', hc'⟩ := (hmemS φ).mp (Submodule.subset_span ⟨1, mul_one φ⟩)
  -- `b b₀ = φ` and `b m₀ = 0` in the corner `φ R φ`, where `x = b₀ + m₀`
  have hφφ' : ∀ y, φ * (φ * y) = φ * y := fun y => by rw [← mul_assoc, hφφ]
  have hφx' : ∀ y, φ * (x * y) = x * y := fun y => by rw [← mul_assoc, hφx]
  have hc'' : ∀ y, c' * (x * y) = φ * y := fun y => by rw [← mul_assoc, hc']
  have hbb₀ : (φ * c' * φ) * (φ * x * φ) = φ := by
    simp only [mul_assoc, hφφ', hφx', hc'']
    exact hφφ
  have hbm₀ : (φ * c' * φ) * (φ * x * ε) = 0 := by
    simp only [mul_assoc, hφx', hc'', hφε, mul_zero]
  have hUV : (φ * c' * φ + ε) * (φ * x * φ + ε) = 1 := by
    have h1 : φ * c' * φ * ε = 0 := by rw [mul_assoc, hφε, mul_zero]
    have h2 : ε * (φ * x * φ) = 0 := by rw [← mul_assoc, ← mul_assoc, hεφ, zero_mul, zero_mul]
    rw [mul_add, add_mul, add_mul, hbb₀, h1, h2, hεε, add_zero, zero_add, hφdef,
      sub_add_cancel]
  have hVU := IsDedekindFiniteMonoid.mul_eq_one_symm hUV
  have hb₀b : (φ * x * φ) * (φ * c' * φ) = φ := by
    have h1 : φ * x * φ * ε = 0 := by rw [mul_assoc, hφε, mul_zero]
    have h2 : ε * (φ * c' * φ) = 0 := by rw [← mul_assoc, ← mul_assoc, hεφ, zero_mul, zero_mul]
    rw [mul_add, add_mul, add_mul, h1, h2, hεε, add_zero, zero_add] at hVU
    rw [eq_sub_of_add_eq hVU, hφdef]
  have hm₀ : φ * x * ε = 0 := by
    have : φ * (φ * x * ε) = φ * x * ε := by simp only [mul_assoc, hφφ']
    calc φ * x * ε = φ * (φ * x * ε) := this.symm
      _ = (φ * x * φ) * (φ * c' * φ) * (φ * x * ε) := by rw [hb₀b]
      _ = (φ * x * φ) * ((φ * c' * φ) * (φ * x * ε)) := by rw [mul_assoc]
      _ = 0 := by rw [hbm₀, mul_zero]
  have hxε : x * ε = 0 := by rw [← hφx, hm₀]
  have hright : ∀ r, φ * r * ε = 0 := by
    intro r
    obtain ⟨d, hd⟩ := (hmemS (φ * (r * ε))).mp (Submodule.subset_span ⟨r * ε, rfl⟩)
    calc φ * r * ε = φ * (r * ε) * ε := by simp only [mul_assoc, hεε]
      _ = 0 := by rw [← hd, mul_assoc, hxε, mul_zero]
  have hcen : ε ∈ Set.center R := by
    rw [Semigroup.mem_center_iff]
    intro r
    have h1 := hright r
    rw [hφdef, sub_mul, one_mul, sub_mul, sub_eq_zero] at h1
    rw [h1, hleft]
  exact cornerCenter_eq_centerCorner_of_mem_span he hcen heε hεT

end DartLean
