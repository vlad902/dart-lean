module

public import DartLean.Slop.RingTheorems.T_101298.PeirceIdeal
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

namespace DartLean.BezoutACCP

open BezoutSemilocal MulOpposite

/-! # Left Bézout, right ACCP and Dedekind-finite quotients ⟹ compressible

Helpers for `T_101342` and `T_101348`.  Throughout `R` is left Bézout (`IsBezout R`), has ACC
on principal right ideals (`WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}`), and every
quotient `R ⧸ I` by a two-sided ideal is Dedekind-finite, stated elementwise as
`QuotientsDedekindFinite R` (`1 - t b ∈ I → 1 - b t ∈ I`; `I = ⊥` makes `R` itself
Dedekind-finite).

* `exists_corner_idempotent` — for an idempotent `g ∈ T = ReR`, `p = 1 - g` and `y = p x ≠ 0`
  (`x ∈ T`), there is an idempotent `π ∈ T` with `gπ = πg = 0` and `πy = y`: iterate left
  identities (`exists_left_identity_of_dedekind`) sandwiched by `p`; the chain
  `c₀R ⊆ c₁R ⊆ ⋯` stabilises, and `cₙ₊₁ = cₙ r` makes `cₙ₊₁` idempotent.
* `exists_idempotent_left_identity` — an idempotent `g ∈ T` with `g x = x` for every `x ∈ T`:
  take `gR` maximal among idempotents of `T`; a nonzero `(1 - g)x` would give `g + π` with a
  strictly larger right ideal.
* `mul_one_sub_eq_zero` — left Bézout and Dedekind-finite, `(1 - c)Rc = 0` ⟹ `cR(1 - c) = 0`.
* `p144` — compressibility: `g` is central, lies in `ReR` and satisfies `e g = e`.
-/

variable {R : Type*} [Ring R]

/-- Every quotient of `R` by a two-sided ideal is Dedekind-finite, stated elementwise. -/
def QuotientsDedekindFinite (R : Type*) [Ring R] : Prop :=
  ∀ (I : TwoSidedIdeal R) (b t : R), 1 - t * b ∈ I → 1 - b * t ∈ I

theorem QuotientsDedekindFinite.peirce (hDF : QuotientsDedekindFinite R) (e b t : R)
    (h : 1 - t * b ∈ peirceIdeal e) : 1 - b * t ∈ peirceIdeal e := by
  have := hDF (peirceIdeal e).toTwoSided b t (by simpa using h)
  simpa using this

theorem QuotientsDedekindFinite.isDedekindFiniteMonoid (hDF : QuotientsDedekindFinite R) :
    IsDedekindFiniteMonoid R where
  mul_eq_one_symm {t b} h := by
    have := hDF ⊥ b t (by rw [h, sub_self]; exact zero_mem _)
    rw [TwoSidedIdeal.mem_bot, sub_eq_zero] at this
    exact this.symm

/-- Quotient form: Dedekind-finite proper quotients give `QuotientsDedekindFinite`. -/
theorem QuotientsDedekindFinite.of_quotient
    (h : ∀ I : TwoSidedIdeal R, I ≠ ⊤ → IsDedekindFiniteMonoid I.ringCon.Quotient) :
    QuotientsDedekindFinite R := by
  intro I b t htb
  by_cases hI : I = ⊤
  · rw [hI]; trivial
  have := h I hI
  let π := I.ringCon.mk'
  have hz : π (1 - t * b) = 0 := (I.ringCon.eq).2 ((TwoSidedIdeal.mem_iff _ _).mp htb)
  have htb' : π t * π b = 1 := by
    rw [map_sub, map_one, map_mul, sub_eq_zero] at hz
    exact hz.symm
  have hbt : π (1 - b * t) = 0 := by
    rw [map_sub, map_one, map_mul, IsDedekindFiniteMonoid.mul_eq_one_symm htb', sub_self]
  exact (TwoSidedIdeal.mem_iff _ _).mpr ((I.ringCon.eq).mp hbt)

/-- `QuotientsDedekindFinite` passes from `Rᵐᵒᵖ` to `R`. -/
theorem QuotientsDedekindFinite.of_op (h : QuotientsDedekindFinite Rᵐᵒᵖ) :
    QuotientsDedekindFinite R := by
  intro I b t htb
  have := h I.op (op t) (op b) (by
    rw [TwoSidedIdeal.mem_op_iff]; simpa using htb)
  rw [TwoSidedIdeal.mem_op_iff] at this
  simpa using this

/-- ACCP on principal right ideals: an increasing chain `c n = c (n + 1) * c n` stabilises with
`c (n + 1)` idempotent. -/
theorem exists_idempotent_of_chain [WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}]
    (c : ℕ → R) (hstep : ∀ n, c (n + 1) * c n = c n) :
    ∃ n, IsIdempotentElem (c (n + 1)) := by
  let I : ℕ → {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
    fun n => ⟨Ideal.span {op (c n)}, ⟨⟨op (c n), rfl⟩⟩⟩
  have hmono : Monotone I := monotone_nat_of_le_succ fun n => by
    change Ideal.span _ ≤ Ideal.span _
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨op (c n), congrArg op (hstep n)⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition (⟨I, hmono⟩ : ℕ →o _)
  have hEq : Ideal.span ({op (c n)} : Set Rᵐᵒᵖ) = Ideal.span {op (c (n + 1))} :=
    congrArg Subtype.val (hn (n + 1) (Nat.le_succ n))
  have hmem : op (c (n + 1)) ∈ Ideal.span ({op (c n)} : Set Rᵐᵒᵖ) := by
    rw [hEq]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
  have hr' : c n * r.unop = c (n + 1) := congrArg unop hr
  refine ⟨n, ?_⟩
  change c (n + 1) * c (n + 1) = c (n + 1)
  calc
    c (n + 1) * c (n + 1) = c (n + 1) * (c n * r.unop) := congrArg (c (n + 1) * ·) hr'.symm
    _ = c (n + 1) := by rw [← mul_assoc, hstep, hr']

/-- An idempotent in the corner `(1 - g) T (1 - g)` fixing a prescribed element on the left. -/
theorem exists_corner_idempotent [IsBezout R] [WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}]
    {e g x : R} (he : IsIdempotentElem e)
    (hq : ∀ b t : R, 1 - t * b ∈ peirceIdeal e → 1 - b * t ∈ peirceIdeal e)
    (hg : IsIdempotentElem g) (hx : x ∈ peirceIdeal e) :
    ∃ π : R, IsIdempotentElem π ∧ π ∈ peirceIdeal e ∧ g * π = 0 ∧ π * g = 0 ∧
      π * ((1 - g) * x) = (1 - g) * x := by
  set T := peirceIdeal e
  set p := 1 - g with hp
  have hpp : p * p = p := hg.one_sub.eq
  have hpg : p * g = 0 := by rw [hp, sub_mul, one_mul, hg.eq, sub_self]
  have hgp : g * p = 0 := by rw [hp, mul_sub, mul_one, hg.eq, sub_self]
  set y := p * x
  have hy : y ∈ T := Ideal.mul_mem_left _ _ hx
  choose next hnext hfix using fun z : {z : R // z ∈ T} =>
    exists_left_identity_of_dedekind he hq z.property
  have hsand (z : R) (hz : z ∈ T) : p * z * p ∈ T :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hz)
  let c : ℕ → {z : R // z ∈ T} :=
    Nat.rec ⟨p * next ⟨y, hy⟩ * p, hsand _ (hnext _)⟩
      (fun _ z => ⟨p * next z * p, hsand _ (hnext z)⟩)
  have hc0 : (c 0).val = p * next ⟨y, hy⟩ * p := rfl
  have hcs (n : ℕ) : (c (n + 1)).val = p * next (c n) * p := rfl
  have hpc (n : ℕ) : p * (c n).val = (c n).val := by
    cases n with
    | zero => rw [hc0, ← mul_assoc, ← mul_assoc, hpp]
    | succ n => rw [hcs, ← mul_assoc, ← mul_assoc, hpp]
  have hcp (n : ℕ) : (c n).val * p = (c n).val := by
    cases n with
    | zero => rw [hc0, mul_assoc, hpp]
    | succ n => rw [hcs, mul_assoc, hpp]
  have hstep (n : ℕ) : (c (n + 1)).val * (c n).val = (c n).val := by
    rw [hcs, mul_assoc, hpc, mul_assoc, hfix, hpc]
  have hpy : p * y = y := by rw [← mul_assoc, hpp]
  have hcy (n : ℕ) : (c n).val * y = y := by
    induction n with
    | zero => rw [hc0, mul_assoc, hpy, mul_assoc, hfix ⟨y, hy⟩, hpy]
    | succ n ih => rw [← ih, ← mul_assoc, hstep]
  obtain ⟨n, hn⟩ := exists_idempotent_of_chain (fun n => (c n).val) hstep
  refine ⟨(c (n + 1)).val, hn, (c (n + 1)).property, ?_, ?_, hcy (n + 1)⟩
  · rw [← hpc (n + 1), ← mul_assoc, hgp, zero_mul]
  · rw [← hcp (n + 1), mul_assoc, hpg, mul_zero]

/-- An idempotent `g ∈ ReR` that is a left identity for all of `ReR`. -/
theorem exists_idempotent_left_identity [IsBezout R]
    [WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}] {e : R} (he : IsIdempotentElem e)
    (hq : ∀ b t : R, 1 - t * b ∈ peirceIdeal e → 1 - b * t ∈ peirceIdeal e) :
    ∃ g : R, IsIdempotentElem g ∧ g ∈ peirceIdeal e ∧ ∀ x ∈ peirceIdeal e, g * x = x := by
  set T := peirceIdeal e
  let S : Set {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
    {I | ∃ g : R, IsIdempotentElem g ∧ g ∈ T ∧ I.val = Ideal.span {op g}}
  have hS : S.Nonempty := ⟨⟨Ideal.span {op e}, ⟨⟨op e, rfl⟩⟩⟩, e, he, mem_peirceIdeal e, rfl⟩
  obtain ⟨I, ⟨g, hg, hgT, hIg⟩, hmax⟩ :=
    (wellFounded_gt (α := {I : Ideal Rᵐᵒᵖ // I.IsPrincipal})).has_min S hS
  refine ⟨g, hg, hgT, fun x hx => ?_⟩
  by_contra hne
  have hy0 : (1 - g) * x ≠ 0 := by
    intro h0
    apply hne
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    exact h0.symm
  obtain ⟨π, hπ, hπT, hgπ, hπg, hπy⟩ := exists_corner_idempotent he hq hg hx
  set h := g + π
  have hh : IsIdempotentElem h := by
    change (g + π) * (g + π) = g + π
    rw [add_mul, mul_add, mul_add, hg.eq, hπ.eq, hgπ, hπg]; abel
  have hhg : h * g = g := by rw [add_mul, hg.eq, hπg, add_zero]
  have hhπ : h * π = π := by rw [add_mul, hgπ, hπ.eq, zero_add]
  let J : {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := ⟨Ideal.span {op h}, ⟨⟨op h, rfl⟩⟩⟩
  have hJS : J ∈ S := ⟨h, hh, add_mem hgT hπT, rfl⟩
  apply hmax J hJS
  change I.val < J.val
  rw [hIg]
  refine lt_of_le_of_ne ?_ fun hEq => ?_
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨op g, congrArg op hhg⟩
  · have hmem : op π ∈ Ideal.span ({op g} : Set Rᵐᵒᵖ) := by
      rw [hEq]
      exact Ideal.mem_span_singleton'.mpr ⟨op π, congrArg op hhπ⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    have hr' : g * r.unop = π := congrArg unop hr
    have hπ0 : π = 0 := by rw [← hr', ← hg.eq, mul_assoc, hr', hgπ]
    apply hy0
    rw [← hπy, hπ0, zero_mul]

/-- **Key step.** Left Bézout and Dedekind-finite: an idempotent `c` with `(1 - c) R c = 0` has
`c R (1 - c) = 0`.  For `y = c r (1 - c)` write `Rc + Ry = Ra`; then `Ra = R(ca)`, the element
`c a c` is left invertible in `cRc`, hence invertible (Dedekind-finiteness of `R` passes to the
corner via `g + (1 - c)`), and `y c = 0` forces `y = 0`. -/
theorem mul_one_sub_eq_zero [IsBezout R] [IsDedekindFiniteMonoid R] {c : R}
    (hc : IsIdempotentElem c) (h0 : ∀ r, (1 - c) * r * c = 0) (r : R) :
    c * r * (1 - c) = 0 := by
  set y := c * r * (1 - c) with hy
  have hcc : c * c = c := hc.eq
  have hcy : c * y = y := by rw [hy, ← mul_assoc, ← mul_assoc, hcc]
  have hyc : y * c = 0 := by rw [hy, mul_assoc, sub_mul, one_mul, hcc, sub_self, mul_zero]
  obtain ⟨a, ha⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span ({c, y} : Set R))
    (Submodule.fg_span (Set.toFinite _))).principal
  have hmem : ∀ x, x ∈ Ideal.span ({c, y} : Set R) ↔ ∃ t, t * a = x := fun x => by
    rw [ha]; exact Ideal.mem_span_singleton'
  obtain ⟨γ, hγ⟩ := (hmem c).mp (Ideal.subset_span (by simp))
  obtain ⟨δ, hδ⟩ := (hmem y).mp (Ideal.subset_span (by simp))
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp ((hmem a).mpr ⟨1, one_mul a⟩)
  have hda : (1 - c) * a = 0 := by
    calc (1 - c) * a = (1 - c) * α * (c * c) + (1 - c) * β * (c * y) := by
          rw [hcc, hcy, ← hαβ]; noncomm_ring
      _ = 0 := by rw [← mul_assoc, ← mul_assoc, h0, h0]; simp
  have ha' : a = c * a := by
    rw [sub_mul, one_mul, sub_eq_zero] at hda
    exact hda
  have hγ' : γ * (c * a) = c := by rw [← ha', hγ]
  have hδ' : δ * (c * a) = y := by rw [← ha', hδ]
  have hcc' : ∀ x, c * (c * x) = c * x := fun x => by rw [← mul_assoc, hcc]
  set a₁ := c * a * c with ha₁
  set g := c * γ * c with hg
  have hga : g * a₁ = c := by
    calc g * a₁ = c * (γ * (c * a)) * c := by simp only [hg, ha₁, mul_assoc, hcc']
      _ = c := by rw [hγ', hcc, hcc]
  have hgd : g * (1 - c) = 0 := by
    simp only [hg, mul_sub, mul_one, mul_assoc, hcc, sub_self]
  have hda₁ : (1 - c) * a₁ = 0 := by
    simp only [ha₁, sub_mul, one_mul, mul_assoc, hcc', sub_self]
  have had : a₁ * (1 - c) = 0 := by
    simp only [ha₁, mul_sub, mul_one, mul_assoc, hcc, sub_self]
  have hdg : (1 - c) * g = 0 := by
    simp only [hg, sub_mul, one_mul, mul_assoc, hcc', sub_self]
  have hdd : (1 - c) * (1 - c) = 1 - c := hc.one_sub.eq
  have hUV : (g + (1 - c)) * (a₁ + (1 - c)) = 1 := by
    rw [add_mul, mul_add, mul_add, hga, hgd, hda₁, hdd]; abel
  have hVU := IsDedekindFiniteMonoid.mul_eq_one_symm hUV
  rw [add_mul, mul_add, mul_add, had, hdg, hdd] at hVU
  have hag : a₁ * g = c := by
    calc a₁ * g = a₁ * g + 0 + (0 + (1 - c)) - (1 - c) := by abel
      _ = c := by rw [hVU]; abel
  have hδa₁ : δ * a₁ = 0 := by rw [ha₁, ← mul_assoc, hδ', hyc]
  have hδc : δ * c = 0 := by rw [← hag, ← mul_assoc, hδa₁, zero_mul]
  calc y = δ * (c * a) := hδ'.symm
    _ = δ * c * a := by rw [mul_assoc]
    _ = 0 := by rw [hδc, zero_mul]

/-- **Left Bézout ∧ ACCP on principal right ideals ∧ Dedekind-finite quotients ⟹
compressible.** -/
theorem p144 [IsBezout R] [WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}]
    (hDF : QuotientsDedekindFinite R) : P_144 R := by
  have := hDF.isDedekindFiniteMonoid
  intro e he
  obtain ⟨g, hg, hgT, hfix⟩ := exists_idempotent_left_identity he (hDF.peirce e)
  have h0 (r : R) : (1 - g) * r * g = 0 := by
    have := hfix (r * g) (Ideal.mul_mem_left _ _ hgT)
    rw [mul_assoc, sub_mul, one_mul, this, sub_self]
  have h1 := mul_one_sub_eq_zero hg h0
  have hcen : g ∈ Set.center R := Semigroup.mem_center_iff.mpr fun r => by
    have ha := h0 r
    have hb := h1 r
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at ha
    rw [mul_sub, mul_one, sub_eq_zero] at hb
    rw [ha, ← hb]
  have heg : e * g = e := by
    rw [Semigroup.mem_center_iff.mp hcen e]
    exact hfix e (mem_peirceIdeal e)
  exact cornerCenter_eq_centerCorner_of_mem_span he hcen heg hgT

end DartLean.BezoutACCP
