module

public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.Rings.R_159.NormalForm
public import DartLean.Slop.Framework.AntiAutomorphic
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Framework.CountabilityTools
public import DartLean.Slop.RingProperties.P_163.Def
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star
public import DartLean.Slop.Rings.R_159.Degree
public import DartLean.Slop.ChainConditions.SemiNoetherianLocalSeparated
public import DartLean.Slop.RingProperties.P_178.MetaRefutations
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.PI.ExteriorSupercommutative
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.PI.PICommutatorCentral
public import DartLean.Slop.Rings.R_159.Coherent
public import DartLean.Slop.Modules.NCColonCoherence
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_95.Def

@[expose] public section

/-! # `R_159`: ring-property facts

Proofs of `P_m` facts about `R_159` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000022` (nil radical) holds for `RING_000159`**, the Grassmann algebra `⋀(V)` with
`dim V = ℵ₀` (DART `has_on_left = true`, symmetric).

`J(⋀ V)` is exactly the augmentation ideal `ker ε` (`mem_jacobson_R_159_iff`), and the
augmentation ideal is nil (`isNilpotent_of_ε159_eq_zero`). -/
@[dart_ring_property]
theorem P_22_R_159 : P_22 R_159 := fun _ hx =>
  isNilpotent_of_ε159_eq_zero (mem_jacobson_R_159_iff.mp hx)

end

section

/-- **`PROP_000023` (local) holds for `RING_000159`**, the Grassmann algebra `⋀(V)` with
`dim V = ℵ₀` (DART `has_on_left = true`, a symmetric property; DART's reason is the
math.stackexchange answer 2524131, which is exactly the argument below).

`⋀(V)` carries the augmentation `ε : ⋀(V) →ₐ[ℚ] ℚ` killing every generator, and its kernel is
**nil** (`isNilpotent_of_ε159_eq_zero`): an element of the kernel involves only finitely many
generators, say `|S|` of them, so a product of `|S| + 1` of its monomials must repeat a
generator.  Hence every `x` splits as `ε(x) + nilpotent` and is a unit as soon as `ε x ≠ 0`;
if `ε x = 0` then `ε (1 - x) = 1 ≠ 0`. -/
@[dart_ring_property]
theorem P_23_R_159 : P_23 R_159 := R_159_isLocalRing

end

section

open ExteriorSuper

/-- **`PROP_000032` (semicommutative) fails for `RING_000159`**, the Grassmann algebra `⋀(V)`
with `dim V = ℵ₀` (DART `has_on_left = false`, symmetric).

DART's own witness is *"(abbreviating basis elements to their index sequences)
`(456+34)(123+1256) = 0` but `(456+34)·7·(123+1256) = 2·1234567`"*.  The mechanism is that the
two summands of `a` have lengths of **different parity**, so inserting one extra odd letter flips
the relative sign of the two surviving cross terms, turning a cancellation into a doubling.

The same mechanism runs on four generators instead of seven: with `p = e₀e₁` (even, hence
central) and `q = e₂`,
`(p + q)(q − p) = pq − qp = 0`, while
`(p + q)·e₃·(q − p) = 2·p e₃ q = ∓2·e₀e₁e₂e₃ ≠ 0`. -/
@[dart_ring_property]
theorem not_P_32_R_159 : ¬ P_32 R_159 := by
  intro h
  have hanti : ∀ i j : ℕ, g159 i * g159 j = -(g159 j * g159 i) := fun i j =>
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have hsq : ∀ i : ℕ, g159 i * g159 i = 0 := fun i => ExteriorAlgebra.ι_sq_zero _
  set p : R_159 := g159 0 * g159 1 with hp
  -- `p` is an even-length monomial, hence central
  have hmono : p = mono (R := ℚ) [b159 0, b159 1] := by simp [hp, g159, mono]
  have hcentral : ∀ y : R_159, p * y = y * p := by
    intro y; rw [hmono]; exact mono_central_of_even (by simp) y
  have hpp : p * p = 0 := by
    have : p * p = g159 0 * ((g159 1 * g159 0) * g159 1) := by rw [hp]; noncomm_ring
    rw [this, hanti 1 0, neg_mul, mul_neg]
    rw [show g159 0 * (g159 0 * g159 1 * g159 1) = (g159 0 * g159 0) * (g159 1 * g159 1) by
      noncomm_ring, hsq 0, zero_mul, neg_zero]
  -- the two witnesses
  have hab : (p + g159 2) * (g159 2 - p) = 0 := by
    have hexp : (p + g159 2) * (g159 2 - p)
        = (p * g159 2 - g159 2 * p) + (g159 2 * g159 2 - p * p) := by noncomm_ring
    rw [hexp, hcentral (g159 2), sub_self, hsq 2, hpp, sub_self, add_zero]
  have key := h (p + g159 2) (g159 2 - p) hab (g159 3)
  -- compute the three vanishing terms and the one doubling term
  have e1 : p * g159 3 * p = 0 := by
    rw [mul_assoc, ← hcentral (g159 3), ← mul_assoc, hpp, zero_mul]
  have e2 : g159 2 * g159 3 * g159 2 = 0 := by
    rw [mul_assoc, hanti 3 2, mul_neg, ← mul_assoc, hsq 2, zero_mul, neg_zero]
  have e3 : g159 2 * g159 3 * p = -(p * g159 3 * g159 2) := by
    calc g159 2 * g159 3 * p = g159 2 * (g159 3 * p) := by rw [mul_assoc]
      _ = g159 2 * (p * g159 3) := by rw [hcentral]
      _ = g159 2 * p * g159 3 := by rw [hp]; noncomm_ring
      _ = p * g159 2 * g159 3 := by rw [hcentral]
      _ = p * (g159 2 * g159 3) := by rw [mul_assoc]
      _ = p * -(g159 3 * g159 2) := by rw [hanti 2 3]
      _ = -(p * g159 3 * g159 2) := by rw [hp]; noncomm_ring
  have hexp2 : (p + g159 2) * g159 3 * (g159 2 - p)
      = p * g159 3 * g159 2 - p * g159 3 * p + (g159 2 * g159 3 * g159 2
        - g159 2 * g159 3 * p) := by noncomm_ring
  rw [hexp2, e1, e2, e3, sub_zero, zero_sub, neg_neg] at key
  -- so `2 • w = 0` with `w = e₀e₁e₃e₂`
  have hw : ((2 : ℚ)) • (p * g159 3 * g159 2) = 0 := by
    rw [two_smul]; exact key
  have hw0 : p * g159 3 * g159 2 = 0 := by
    rcases smul_eq_zero.mp hw with hc | hc
    · exact absurd hc (by norm_num)
    · exact hc
  -- but `e₀e₁e₃e₂ = −e₀e₁e₂e₃ ≠ 0`
  have h4 : ((List.range 4).map g159).prod = g159 0 * g159 1 * g159 2 * g159 3 := by
    simp only [show (4 : ℕ) = 3 + 1 from rfl, List.range_succ, List.map_append, List.prod_append]
    simp
  have hne := g159_range_prod_ne_zero 4
  rw [h4] at hne
  refine hne ?_
  have : p * g159 3 * g159 2 = -(g159 0 * g159 1 * g159 2 * g159 3) := by
    rw [hp, mul_assoc, mul_assoc, hanti 3 2]
    noncomm_ring
  rw [this] at hw0
  simpa using hw0

end

section

/-- **The augmentation ideal is contained in every prime two-sided ideal of `⋀(V)`.**

Not because it is nil (a nil ideal need *not* lie in every prime — that is exactly the gap
between the upper and lower nilradicals), but for the much stronger reason that every monomial
`E s` with `s ≠ ∅` satisfies `E s * r * E s = 0` for **all** `r` (`E159_conj_eq_zero`); the
elementwise primeness criterion then puts `E s` in `P` directly. -/
theorem mem_of_isPrimeIdeal_R_159 {P : TwoSidedIdeal R_159} (hP : IsPrimeIdeal P) {x : R_159}
    (hx : ε159 x = 0) : x ∈ P := by
  classical
  have hmono : ∀ s : Finset ℕ, s.Nonempty → E159 s ∈ P := by
    intro s hs
    rcases hP.2 (E159 s) (E159 s) (fun r => by
      rw [E159_conj_eq_zero hs r]; exact P.zero_mem) with h | h <;> exact h
  rw [← basis159_sum_repr x]
  refine TwoSidedIdeal.mem_asIdeal.mp (Submodule.sum_mem _ fun s hs => ?_)
  have hsne : s.Nonempty := by
    rcases Finset.eq_empty_or_nonempty s with rfl | h
    · exact absurd (Finsupp.mem_support_iff.mp hs) (by rw [← ε159_eq_repr, hx]; simp)
    · exact h
  rw [Algebra.smul_def]
  exact TwoSidedIdeal.mem_asIdeal.mpr (P.mul_mem_left _ _ (hmono s hsne))

/-- **`PROP_000034` (2-primal) holds for `RING_000159`**, the Grassmann algebra `⋀(V)` with
`dim V = ℵ₀` (DART `has_on_left = true`, symmetric).

DART's reason, verbatim: *"Minimal primes must contain `mR` for any monomial since `mR` is
nilpotent.  Thus the maximal ideal is the only minimal prime.  It is completely prime […]"*.

Formalized in the sharper form DART's own reason suggests: `⋀(V)` has **exactly one** prime
two-sided ideal, the augmentation ideal `m = ker ε` — every prime contains `m`
(`mem_of_isPrimeIdeal_R_159`) and cannot contain anything else, since outside `m` every element
is a unit.  And `m` is completely prime because `⋀(V)/m ≅ ℚ`.  Minimality is never used. -/
@[dart_ring_property]
theorem P_34_R_159 : P_34 R_159 := by
  intro P hP
  refine ⟨(asIdeal_ne_top_iff P).mpr hP.1.1, ?_⟩
  intro a b hab
  by_cases ha : ε159 a = 0
  · exact Or.inl (TwoSidedIdeal.mem_asIdeal.mpr (mem_of_isPrimeIdeal_R_159 hP.1 ha))
  by_cases hb : ε159 b = 0
  · exact Or.inr (TwoSidedIdeal.mem_asIdeal.mpr (mem_of_isPrimeIdeal_R_159 hP.1 hb))
  exfalso
  obtain ⟨u, hu⟩ := (isUnit_of_ε159_ne_zero ha).mul (isUnit_of_ε159_ne_zero hb)
  refine hP.1.1 ?_
  rw [← TwoSidedIdeal.one_mem_iff]
  have h1 : (1 : R_159) = (↑u⁻¹ : R_159) * (a * b) := by rw [← hu, u.inv_mul]
  rw [h1]
  exact P.mul_mem_left _ _ (TwoSidedIdeal.mem_asIdeal.mp hab)

end

section

/-- **`PROP_000051` (polynomial identity) holds for `RING_000159`** (the Grassmann algebra
`⋀(V)` with `dim V = ℵ₀`), DART's `has_on_left = true` (a symmetric property).

DART's reason, verbatim: *"It satisfies the commutator identity `[X, [Y, Z]] = 0` for all
`X, Y, Z`"*.  That is `ExteriorSuper.commutator_central` (every commutator of an exterior algebra
is central — supercommutativity: writing `x = x_even + x_odd`, the commutator `[x, y]` equals
`2 x_odd y_odd`, which is even, hence central), fed to
`P51.P_51_of_commutator_central` (the monic degree-`3` identity
`x₀x₁x₂ - x₁x₀x₂ - x₂x₀x₁ + x₂x₁x₀`).

Note `⋀(V)` is *infinite*-dimensional over its centre, so none of the module-finiteness or
matrix-subring routes apply: this is the one DART PI ring that genuinely needs its
own identity. -/
@[dart_ring_property]
theorem P_51_R_159 : P_51 R_159 :=
  P51.P_51_of_commutator_central ExteriorSuper.commutator_central

end

section

open NCColonCoherence

/-- **Syzygies of finitely many elements of `⋀(V)` are finitely generated.**  All generators lie
in a finite Grassmann subalgebra `⋀(V_T)`; the syzygies with entries in `⋀(V_T)` form a
finite-dimensional `ℚ`-space, and since `⋀(V)` is free as a right `⋀(V_T)`-module
(`sum_E_mul_slice159`, `eq_zero_of_sum_E_mul159`) every syzygy is a combination
`∑ E u · w_u` of such. -/
theorem fg_ker_syz159 {n : ℕ} (a : Fin n → R_159) : (LinearMap.ker (syz a)).FG := by
  classical
  set T : Finset ℕ := Finset.univ.biUnion fun i => (basis159.repr (a i)).support.sup id with hT
  have ha : ∀ i, a i ∈ M159 T := fun i =>
    M159_mono (Finset.subset_biUnion_of_mem (fun i => (basis159.repr (a i)).support.sup id)
      (Finset.mem_univ i)) (mem_M159_sup (a i))
  let KT : Submodule ℚ (Fin n → R_159) :=
    { carrier := {v | (∀ i, v i ∈ M159 T) ∧ ∑ i, v i * a i = 0}
      add_mem' := fun {v w} hv hw => ⟨fun i => add_mem (hv.1 i) (hw.1 i), by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hv.2, hw.2, add_zero]⟩
      zero_mem' := ⟨fun i => Submodule.zero_mem _, by simp⟩
      smul_mem' := fun c v hv => ⟨fun i => Submodule.smul_mem _ c (hv.1 i), by
        simp only [Pi.smul_apply, smul_mul_assoc, ← Finset.smul_sum, hv.2, smul_zero]⟩ }
  have hMfg : (M159 T).FG := Submodule.fg_span ((T.powerset.finite_toSet).image _)
  have hKT : KT.FG := Submodule.FG.of_le (Submodule.fg_pi fun _ => hMfg)
    (fun v hv => (Submodule.mem_pi).mpr fun i _ => hv.1 i)
  obtain ⟨G, hG⟩ := hKT
  refine ⟨G, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro g hg
    have : g ∈ KT := hG ▸ Submodule.subset_span hg
    exact LinearMap.mem_ker.mpr (by rw [syz_apply]; exact this.2)
  · intro v hv
    have hv0 : ∑ i, v i * a i = 0 := by rw [← syz_apply]; exact LinearMap.mem_ker.mp hv
    set U : Finset (Finset ℕ) :=
      Finset.univ.biUnion fun i => (basis159.repr (v i)).support.image (· \ T) with hU
    have hdec : ∀ i, ∑ u ∈ U, E159 u * slice159 T u (v i) = v i := fun i =>
      sum_E_mul_slice159 T (v i) U fun s hs =>
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hs⟩
    set w : Finset ℕ → Fin n → R_159 := fun u i => slice159 T u (v i) with hw
    have hveq : v = ∑ u ∈ U, E159 u • w u := by
      funext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, hw]
      exact (hdec i).symm
    have hsum : ∑ u ∈ U, E159 u * (∑ i, w u i * a i) = 0 := by
      rw [← hv0]
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hdec i]
    have hzero := eq_zero_of_sum_E_mul159 U
      (fun u hu => by
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.sdiff_disjoint)
      (fun u => ∑ i, w u i * a i)
      (fun u _ => Submodule.sum_mem _ fun i _ => M159_mul (slice159_mem T u (v i)) (ha i)) hsum
    have hwG : ∀ u ∈ U, w u ∈ Submodule.span R_159 (G : Set (Fin n → R_159)) := by
      intro u hu
      have hKw : w u ∈ KT := ⟨fun i => slice159_mem T u (v i), hzero u hu⟩
      rw [← hG] at hKw
      exact Submodule.span_le_restrictScalars ℚ R_159 _ hKw
    rw [hveq]
    exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (hwG u hu)

/-- **`PROP_000087` (coherent) holds on the left for `RING_000159`**, the Grassmann algebra
`⋀(V)` with `dim V = ℵ₀`. -/
@[dart_ring_property]
theorem P_87_left_R_159 : P_87.left R_159 := by
  intro I hI
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hrange : LinearMap.range (syz a) = I := by rw [range_syz]; exact ha
  set l : (Fin n → R_159) →ₗ[R_159] I :=
    (syz a).codRestrict I (fun v => hrange ▸ LinearMap.mem_range_self _ v) with hl
  have hlsurj : Function.Surjective l := by
    rintro ⟨x, hx⟩
    rw [← hrange] at hx
    obtain ⟨v, hv⟩ := hx
    exact ⟨v, Subtype.ext hv⟩
  have hlker : (LinearMap.ker l).FG := by
    rw [hl, LinearMap.ker_codRestrict]
    exact fg_ker_syz159 a
  exact Module.finitePresentation_of_free_of_surjective l hlsurj hlker

/-- **`PROP_000087` (coherent) holds on the right for `RING_000159`**, by the reversal
anti-automorphism. -/
@[dart_ring_property]
theorem P_87_right_R_159 : P_87.right R_159 :=
  (RingProperty.left_iff_right_of_antiAutomorphic R_159_antiAutomorphic).mp P_87_left_R_159

end

section

/-- **Left principal injectivity from the double-annihilator property.**  If every `y` killed by
`l(a)` (i.e. `r a = 0 → r y = 0`) lies in `a R`, then every `R`-linear `f : R a → R` extends: with
`y = f(a) = a c`, right multiplication by `c` does the job. -/
theorem P_95_left_of_exists_eq_mul {R : Type*} [Ring R]
    (h : ∀ a y : R, (∀ r : R, r * a = 0 → r * y = 0) → ∃ c : R, y = a * c) : P_95.left R := by
  intro a f
  set y := f ⟨a, Ideal.mem_span_singleton_self a⟩ with hy
  have hkill : ∀ r : R, r * a = 0 → r * y = 0 := by
    intro r hr
    have : r • (⟨a, Ideal.mem_span_singleton_self a⟩ : Ideal.span {a}) = 0 :=
      Subtype.ext (by simpa using hr)
    rw [hy, ← smul_eq_mul, ← f.map_smul, this, map_zero]
  obtain ⟨c, hc⟩ := h a y hkill
  refine ⟨{ toFun := fun x => x * c, map_add' := fun x z => add_mul x z c,
            map_smul' := fun r x => by simp [mul_assoc] }, fun x hx => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  change r * a * c = _
  have : (⟨r * a, hx⟩ : Ideal.span {a}) = r • ⟨a, Ideal.mem_span_singleton_self a⟩ := rfl
  rw [this, f.map_smul, ← hy, hc, smul_eq_mul, mul_assoc]

/-- **`PROP_000095` (principally injective) holds on the left for `RING_000159`**, the Grassmann
algebra `⋀(V)` with `dim V = ℵ₀`: finite Grassmann subalgebras are Frobenius, which gives
`r(l(a)) = a ⋀(V)` (`exists_eq_mul_of_lAnn_159`). -/
@[dart_ring_property]
theorem P_95_left_R_159 : P_95.left R_159 :=
  P_95_left_of_exists_eq_mul fun _ _ h => exists_eq_mul_of_lAnn_159 h

end

section

/-- **`PROP_000105` (uniform) holds for `RING_000159`** on both sides, the Grassmann algebra
`⋀(V)` with `dim V = ℵ₀` (DART `has_on_left = has_on_right = true`).

DART's reason, verbatim: *"Given nonzero `a, b`, one can find multiples `a', b'` that are nonzero
monomials.  These monomials have a nonzero LCM."*  That is exactly `exists_mul_eq_E159` (pick a
support element `s₁` minimal **by inclusion** and multiply by `E (T \ s₁)`, where `T` is the union
of the support: the surviving terms are those `s` with `s ⊆ s₁`, and minimality leaves only
`s = s₁`), followed by `E W, E V ↦ E (W ∪ V)`, which is a left multiple of each. -/
@[dart_ring_property]
theorem P_105_left_R_159 : P_105.left R_159 := by
  classical
  refine ⟨inferInstance, fun I J hI hJ hIJ => ?_⟩
  obtain ⟨a, haI, ha⟩ : ∃ a ∈ I, a ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hI (Submodule.eq_bot_iff _ |>.mpr hc)
  obtain ⟨b, hbJ, hb⟩ : ∃ b ∈ J, b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hJ (Submodule.eq_bot_iff _ |>.mpr hc)
  obtain ⟨r, W, hW⟩ := exists_mul_eq_E159 ha
  obtain ⟨t, V, hV⟩ := exists_mul_eq_E159 hb
  have hWI : E159 W ∈ I := hW ▸ I.mul_mem_left r haI
  have hVJ : E159 V ∈ J := hV ▸ J.mul_mem_left t hbJ
  -- `E (W ∪ V)` is a left multiple of both `E W` and `E V`
  obtain ⟨p, hp⟩ := E159_union_mem_span (s := V \ W) (t := W) Finset.sdiff_disjoint
  obtain ⟨q, hq⟩ := E159_union_mem_span (s := W \ V) (t := V) Finset.sdiff_disjoint
  have hpu : V \ W ∪ W = W ∪ V := by ext j; simp; tauto
  have hqu : W \ V ∪ V = W ∪ V := by ext j; simp
  rw [hpu] at hp
  rw [hqu] at hq
  have hmemI : E159 (W ∪ V) ∈ I := hp ▸ I.mul_mem_left p hWI
  have hmemJ : E159 (W ∪ V) ∈ J := hq ▸ J.mul_mem_left q hVJ
  have : E159 (W ∪ V) ∈ (⊥ : Ideal R_159) := hIJ ▸ Submodule.mem_inf.mpr ⟨hmemI, hmemJ⟩
  exact E159_ne_zero _ (Submodule.mem_bot _ |>.mp this)

/-- The right-handed half of `PROP_000105` for `RING_000159`, via the anti-automorphism
(word reversal, `CliffordAlgebra.reverseOpEquiv`). -/
@[dart_ring_property]
theorem P_105_right_R_159 : P_105.right R_159 :=
  (RingProperty.left_iff_right_of_antiAutomorphic R_159_antiAutomorphic).mp P_105_left_R_159

end

section

/-- DART records `PROP_000149` (countable) as **true** for `RING_000159` (the Grassmann algebra
`⋀(V)`, `dim V = ℵ₀`), with reason "countable number of generators and an algebra over `ℚ`":
`⋀(V)` is generated as a `ℚ`-algebra by `ι(V)` (`CliffordAlgebra.adjoin_range_ι`), hence as a
ring by the countable set `range (algebraMap ℚ _) ∪ range ι`, and the subring generated by a
countable set is countable (`countable_subring_closure`). -/
@[dart_ring_property]
theorem P_149_R_159 : P_149 R_159 := by
  dsimp [P_149, R_159]
  have hV : Countable V_159 := inferInstanceAs (Countable (ℕ →₀ ℚ))
  set A := ExteriorAlgebra ℚ V_159
  set S : Set A := Set.range (algebraMap ℚ A) ∪ Set.range (ExteriorAlgebra.ι ℚ (M := V_159))
  have hS : S.Countable :=
    Set.Countable.union (Set.countable_range _) (Set.countable_range _)
  have htop : Subring.closure S = ⊤ := by
    have h1 : (Algebra.adjoin ℚ (Set.range (ExteriorAlgebra.ι ℚ (M := V_159)))).toSubring
        = Subring.closure S := Algebra.adjoin_eq_ring_closure _
    rw [← h1, CliffordAlgebra.adjoin_range_ι]
    rfl
  have huniv : (Set.univ : Set A).Countable := by
    have := countable_subring_closure hS
    rwa [htop, show ((⊤ : Subring A) : Set A) = Set.univ from rfl] at this
  exact Set.countable_univ_iff.mp huniv

end

section

/-- Mathlib's Clifford-algebra star on `⋀(V) = CliffordAlgebra 0`. -/
@[instance_reducible]
noncomputable def R_159.starRing : StarRing R_159 :=
  inferInstanceAs (StarRing (CliffordAlgebra (0 : QuadraticForm ℚ V_159)))

/-- `RING_000159` (the Grassmann algebra `⋀(V)`) is involutive (`PROP_000163`): Mathlib's
`CliffordAlgebra` star (reversal composed with the grade involution) is an anti-automorphism
of order two. -/
@[dart_ring_property]
theorem P_163_R_159 : P_163 R_159 :=
  ⟨R_159.starRing⟩

end

section

/-- **`PROP_000176` (semi-Noetherian) holds on the left for `RING_000159`**, the Grassmann
algebra `⋀(V)` with `dim V = ℵ₀`.  `⋀(V)` is local and the degree filtration `⋀^{≥ n}(V)` is a
separated `J`-filtration (`J = ⋀^{≥ 1}(V)`), so the local separated-filtration criterion (C4)
applies. -/
@[dart_ring_property]
theorem P_176_left_R_159 : P_176.left R_159 :=
  SemiNoetherianLocalSeparated.P_176_left_of_isLocalRing_of_filtration U159Ideal
    (by ext x; simp [mem_U159Ideal, U159_zero])
    (fun n a ha b hb => by
      rw [mem_U159Ideal] at hb ⊢
      have ha' : a ∈ U159 1 := mem_U159_one_iff.mpr (mem_jacobson_R_159_iff.mp ha)
      simpa [add_comm] using U159_mul ha' hb)
    (fun x hx => eq_zero_of_forall_mem_U159 hx)

end

section

/-- **`PROP_000178` (subdirectly irreducible) fails for `RING_000159`**, the Grassmann algebra
`⋀(V)` with `dim V = ℵ₀`: the two-sided ideals `⋀^{≥ n}(V)` are all nonzero
(`e₀ ⋯ e_{n-1} ≠ 0`) and have zero intersection. -/
@[dart_ring_property]
theorem not_P_178_R_159 : ¬ P_178 R_159 :=
  SubdirectlyIrreducibleChain.not_P_178 U159Two
    (fun n h => U159_ne_bot n (by
      rw [eq_bot_iff]; intro x hx
      have : x ∈ U159Two n := mem_U159Two.mpr hx
      rw [h] at this
      simpa using this))
    (fun f hf => by
      by_contra hc
      push Not at hc
      exact hf (eq_zero_of_forall_mem_U159 fun n => mem_U159Two.mp (hc n)))

end

end DartLean
