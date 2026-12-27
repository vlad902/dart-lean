module

public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.Radicals.LocalRingBasic

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

/-! # Local rings of small global dimension are domains

The ring theory behind `T_100201` (Faith, *Rings and Things*, Thm 14.23, after Ramras 1974 and
Snider 1988): a local ring `S` (`S ⧸ J(S)` a division ring, Mathlib's noncommutative
`IsLocalRing`) of left global dimension `≤ 2` is a domain, provided it is left **and** right
Noetherian.

* `isDomain_of_isLocalRing_of_hereditary` — `gl.dim ≤ 1`: a left hereditary local ring is a
  domain, with no chain condition at all.  `S ⧸ l(x) ≅ S x` is projective, so `l(x)` is a direct
  summand of `S`, and a local ring has no nontrivial idempotents.
* `projective_leftAnnihilator_of_globalDimension_le_two` — `gl.dim ≤ 2` makes every left
  annihilator `l(x)` projective (it is the second syzygy of `S ⧸ S x`).
* `exists_eq_mul_of_projective_ideal` — a nonzero f.g. projective left ideal `P` of a local ring of
  finite left uniform dimension is `S u` with `l(u) = 0`.
* `isDomain_of_projective_leftAnnihilator` — the core: a left and right Noetherian local ring all
  of whose left annihilators `l(x)` are projective is a domain.

**The argument for `gl.dim ≤ 2`** is not Ramras's (which goes through Small's theorem on Artinian
quotient rings, `K₀`, and both the left and the right global dimension), but an elementary one
that only needs the *left* global dimension.  Let `Z` be the left singular ideal; it is nilpotent
(Mewborn–Winton), so if `Z ≠ 0` there is `x ≠ 0` with `Z x = 0`.  Then `0 ≠ Z ≤ l(x) = S u` with
`l(u) = 0` and `u ∈ J` (as `u x = 0`).  Every `z ∈ Z` is `s u`, and `l(s) = l(s u)` shows `s ∈ Z`;
so `Z = Z u ≤ Z J` as a *right* ideal, and the right Noetherian hypothesis plus Nakayama give
`Z = 0`.  Finally if `a b = 0` with `b ≠ 0` and `a ≠ 0`, then `l(b) = S u` with `S u` essential,
so `b ∈ Z = 0`.  The right Noetherian hypothesis enters only in that Nakayama step; it cannot be
dropped (Stafford's left Noetherian, non-right-Noetherian local ring of left global dimension 2 is
not a domain — Chatters–Hajarnavis, *Rings with Chain Conditions*, p. 138, as recorded in Faith
p. 211). -/

section Hereditary

variable {S : Type u} [Ring S]

/-- `l(x)` is the kernel of right multiplication by `x`. -/
theorem leftAnnihilator_singleton_eq_ker (x : S) :
    leftAnnihilator ({x} : Set S) = LinearMap.ker (LinearMap.mulRight S x) := by
  ext t; simp

/-- **A left hereditary local ring is a domain.** `S ⧸ l(b) ≅ S b` is projective, so `l(b)` has a
complement `K`; writing `1 = e + f` with `e ∈ l(b)`, `f ∈ K`, one of `e, f` is a unit, so
`b = 0` or `l(b) = 0`. -/
theorem isDomain_of_isLocalRing_of_hereditary [IsLocalRing S]
    (h : ∀ I : Ideal S, Module.Projective S I) : IsDomain S := by
  have : NoZeroDivisors S := ⟨fun {a b} hab => by
    by_contra hne
    push Not at hne
    obtain ⟨ha, hb⟩ := hne
    set I := leftAnnihilator ({b} : Set S)
    have hI : I = LinearMap.ker (LinearMap.mulRight S b) := leftAnnihilator_singleton_eq_ker b
    have hproj : Module.Projective S (S ⧸ I) := by
      have := h (LinearMap.range (LinearMap.mulRight S b))
      rw [hI]
      exact Module.Projective.of_equiv (LinearMap.mulRight S b).quotKerEquivRange.symm
    obtain ⟨K, hK⟩ := exists_isCompl_of_projective_quotient I hproj
    have h1 : (1 : S) ∈ I ⊔ K := hK.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp h1
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hef with hu | hu
    · obtain ⟨v, rfl⟩ := hu
      have : (v : S) * b = 0 := (mem_leftAnnihilator_singleton).mp he
      exact hb (by simpa using congrArg ((↑v⁻¹ : S) * ·) this)
    · have hKtop : K = ⊤ := Ideal.eq_top_of_isUnit_mem K hf hu
      have hIbot : I = ⊥ := by simpa [hKtop] using hK.inf_eq_bot
      have : a ∈ I := (mem_leftAnnihilator_singleton).mpr hab
      rw [hIbot] at this
      exact ha (by simpa using this)⟩
  exact NoZeroDivisors.to_isDomain S

/-- `gl.dim S ≤ 1` version of `isDomain_of_isLocalRing_of_hereditary`. -/
theorem isDomain_of_isLocalRing_of_globalDimension_le_one [IsLocalRing S]
    (h : globalDimension.{u} S ≤ 1) : IsDomain S :=
  isDomain_of_isLocalRing_of_hereditary ((globalDimension_le_one_iff S).mp h)

end Hereditary

section GlDimTwo

variable {S : Type u} [Ring S]

/-- **`gl.dim S ≤ 2` makes every left annihilator projective**: `l(x)` is the second syzygy in
`0 → l(x) → S → S → S ⧸ S x → 0`. -/
theorem projective_leftAnnihilator_of_globalDimension_le_two (h : globalDimension.{u} S ≤ 2)
    (x : S) : Module.Projective S (leftAnnihilator ({x} : Set S)) := by
  set f := LinearMap.mulRight S x
  set I : Ideal S := LinearMap.range f
  have h3 : HasProjectiveDimensionLE (ModuleCat.of S (S ⧸ I)) 2 :=
    (globalDimension_le_iff S 2).mp (by exact_mod_cast h) _
  have : HasProjectiveDimensionLT (idealShortComplex I).X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      (inferInstanceAs (CategoryTheory.Projective (ModuleCat.of S S)))
  have hR : HasProjectiveDimensionLT (idealShortComplex I).X₂ 2 :=
    hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
  have hI : HasProjectiveDimensionLE (ModuleCat.of S I) 1 :=
    (idealShortComplex_shortExact I).hasProjectiveDimensionLT_X₁ 2 hR h3
  have hK : HasProjectiveDimensionLE (ModuleCat.of S (S ⧸ LinearMap.ker f)) 1 :=
    hasProjectiveDimensionLT_of_iso f.quotKerEquivRange.symm.toModuleIso 2
  rw [leftAnnihilator_singleton_eq_ker]
  exact projective_of_hasProjectiveDimensionLE_quotient _ hK

/-- **A nonzero f.g. projective left ideal of a local ring of finite left uniform dimension is
principal, generated by an element with zero left annihilator.**

By the dual basis lemma `p = ∑ s(p)_q • q`.  If every coordinate `s(p)_q` were a nonunit, it would
lie in `J`, so `P ≤ J • P` and Nakayama would give `P = 0`.  So some coordinate functional
`f : P → S` takes a unit value, and after rescaling `f u = 1` for some `u ∈ P`; then `l(u) = 0`,
and `ker f ∩ S u = 0`.  As `S u ≅ S` is essential (finite uniform dimension), `ker f = 0`, so
`p = f(p) u` for every `p ∈ P`. -/
theorem exists_eq_mul_of_projective_ideal [IsLocalRing S] (hdim : HasFiniteUniformDimension S S)
    {P : Ideal S} (hfg : P.FG) (hproj : Module.Projective S P) (hP : P ≠ ⊥) :
    ∃ u ∈ P, (∀ t : S, t * u = 0 → t = 0) ∧ ∀ p ∈ P, ∃ s : S, s * u = p := by
  obtain ⟨σ, hσ⟩ := Module.projective_def'.mp hproj
  have hsum : ∀ p : P, Finsupp.linearCombination S id (σ p) = p := fun p =>
    LinearMap.congr_fun hσ p
  by_cases hex : ∃ p q : P, IsUnit (σ p q)
  · obtain ⟨p, q, v, hv⟩ := hex
    let f : P →ₗ[S] S := FunLike.evalLinearMap S (P →₀ S) q ∘ₗ σ
    have hf : ∀ y : P, f y = σ y q := fun _ => rfl
    let u0 : P := ((↑v⁻¹ : S)) • p
    have hfu0 : f u0 = 1 := by
      simp only [u0, map_smul, hf]
      rw [smul_apply, ← hv, smul_eq_mul, Units.inv_mul]
    have hreg : ∀ t : S, t * (u0 : S) = 0 → t = 0 := fun t ht => by
      have h0 : t • u0 = 0 := Subtype.ext (by simpa using ht)
      have := congrArg f h0
      rwa [map_smul, hfu0, smul_eq_mul, mul_one, map_zero] at this
    refine ⟨u0, u0.property, hreg, fun p' hp' => ⟨f ⟨p', hp'⟩, ?_⟩⟩
    set w : P := ⟨p', hp'⟩ - f ⟨p', hp'⟩ • u0 with hw
    have hfw : f w = 0 := by simp [w, hfu0]
    by_contra hne
    have hw0 : (w : S) ≠ 0 := by
      intro h0
      apply hne
      have : ((⟨p', hp'⟩ : P) : S) - f ⟨p', hp'⟩ * (u0 : S) = 0 := by simpa [w] using h0
      exact (sub_eq_zero.mp this).symm
    have hspan : Ideal.span {(w : S)} ≠ ⊥ := by
      simpa [Ideal.span_singleton_eq_bot] using hw0
    obtain ⟨y, ⟨hy1, hy2⟩, hy0⟩ :=
      (Submodule.ne_bot_iff _).mp (Goldie.isEssential_range_mulRight hdim hreg _ hspan)
    obtain ⟨a, rfl⟩ := Goldie.mem_range_mulRight.mp hy1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hy2
    have hab : a • u0 = b • w := Subtype.ext (by simpa using hb.symm)
    have := congrArg f hab
    rw [f.map_smul a u0, f.map_smul b w, hfu0, hfw, smul_eq_mul, smul_eq_mul, mul_one,
      mul_zero] at this
    exact hy0 (by simp [this])
  · push Not at hex
    refine absurd (Submodule.FG.eq_bot_of_le_jacobson_smul (N := P) hfg fun p hp => ?_) hP
    have hp' : (p : S) = ∑ q ∈ (σ ⟨p, hp⟩).support, σ ⟨p, hp⟩ q * (q : S) := by
      have := congrArg Subtype.val (hsum ⟨p, hp⟩)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
      simpa using this.symm
    rw [hp']
    exact Submodule.sum_mem _ fun q _ =>
      Submodule.smul_mem_smul (IsLocalRing.mem_jacobson_of_not_isUnit (hex _ _)) q.property

/-- **The core of `T_100201`**: a left and right Noetherian local ring in which every left
annihilator `l(x)` is projective is a domain.  (See the module docstring for the argument; the
right Noetherian hypothesis is used once, for Nakayama's lemma on the left singular ideal viewed as
a right ideal.) -/
theorem isDomain_of_projective_leftAnnihilator [IsLocalRing S] [IsNoetherianRing S]
    (hop : IsNoetherianRing Sᵐᵒᵖ)
    (hproj : ∀ x : S, Module.Projective S (leftAnnihilator ({x} : Set S))) : IsDomain S := by
  have hdim : HasFiniteUniformDimension S S := hasFiniteUniformDimension_of_isNoetherian
  have hfg : ∀ I : Ideal S, I.FG := fun I => IsNoetherian.noetherian I
  -- a nonzero left annihilator is `S u` with `l(u) = 0`
  have hgen : ∀ x : S, leftAnnihilator ({x} : Set S) ≠ ⊥ → ∃ u ∈ leftAnnihilator ({x} : Set S),
      (∀ t : S, t * u = 0 → t = 0) ∧ ∀ p ∈ leftAnnihilator ({x} : Set S), ∃ s : S, s * u = p :=
    fun x hx => exists_eq_mul_of_projective_ideal hdim (hfg _) (hproj x) hx
  set Z : Ideal S := singularSubmodule S S with hZdef
  have hZmem : ∀ z : S, z ∈ Z ↔ IsEssential (leftAnnihilator ({z} : Set S)) :=
    fun z => mem_singularSubmodule_self
  have hZr : ∀ a ∈ Z, ∀ r : S, a * r ∈ Z := fun a ha r =>
    (hZmem _).mpr (isEssential_leftAnnihilator_mul_right ((hZmem a).mp ha) r)
  -- Step 1: the left singular ideal vanishes.
  have hZ : Z = ⊥ := by
    by_contra hZ
    obtain ⟨n, hn⟩ := isNilpotent_of_forall_isEssential_leftAnnihilator hZr
      (fun a ha => (hZmem a).mp ha)
    have hex : ∃ k : ℕ, Z ^ k = ⊥ := ⟨n, by simpa using hn⟩
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
      refine Nat.exists_eq_add_one_of_ne_zero fun h0 => ?_
      have := Nat.find_spec hex
      rw [h0, Submodule.pow_zero, Ideal.one_eq_top] at this
      exact top_ne_bot this
    have hZm : Z ^ m ≠ ⊥ := Nat.find_min hex (by omega)
    obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZm
    have hZx : ∀ z ∈ Z, z * x = 0 := fun z hz => by
      have h1 : z * x ∈ Z ^ (m + 1) := by
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [zero_add, Submodule.pow_one]; exact hZr z hz x
        · rw [Submodule.pow_succ' Z hm0]; exact Submodule.mul_mem_mul hz hxm
      rw [← hm, Nat.find_spec hex] at h1
      simpa using h1
    have hle : Z ≤ leftAnnihilator ({x} : Set S) := fun z hz =>
      mem_leftAnnihilator_singleton.mpr (hZx z hz)
    obtain ⟨u, hu, hureg, hgu⟩ := hgen x fun h => hZ (le_bot_iff.mp (h ▸ hle))
    have hux : u * x = 0 := mem_leftAnnihilator_singleton.mp hu
    have hunit : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hx0 (by simpa using congrArg ((↑v⁻¹ : S) * ·) hux)
    -- every `z ∈ Z` is `s * u` with `s ∈ Z`
    have hcancel : ∀ z ∈ Z, ∃ s ∈ Z, s * u = z := fun z hz => by
      obtain ⟨s, rfl⟩ := hgu z (hle hz)
      refine ⟨s, ?_, rfl⟩
      have heq : leftAnnihilator ({s} : Set S) = leftAnnihilator ({s * u} : Set S) := by
        ext t
        simp only [mem_leftAnnihilator_singleton]
        refine ⟨fun h => by rw [← mul_assoc, h, zero_mul], fun h => hureg _ ?_⟩
        rwa [mul_assoc]
      rw [hZmem, heq]
      exact (hZmem _).mp hz
    -- Nakayama on the right: `Z` as a left ideal of `Sᵐᵒᵖ`
    let Z' : Submodule Sᵐᵒᵖ Sᵐᵒᵖ :=
      { carrier := MulOpposite.unop ⁻¹' (Z : Set S)
        add_mem' := fun {a b} ha hb => Z.add_mem ha hb
        zero_mem' := Z.zero_mem
        smul_mem' := fun c a ha => by
          change MulOpposite.unop (c * a) ∈ Z
          rw [MulOpposite.unop_mul]
          exact hZr _ ha _ }
    have hZ'fg : Z'.FG := IsNoetherian.noetherian Z'
    have hJ' : MulOpposite.op u ∈ Ring.jacobson Sᵐᵒᵖ :=
      IsLocalRing.mem_jacobson_of_not_isUnit (by rwa [isUnit_op])
    have hZ'bot : Z' = ⊥ := Submodule.FG.eq_bot_of_le_jacobson_smul hZ'fg fun a ha => by
      obtain ⟨s, hs, hsu⟩ := hcancel _ ha
      have ha' : a = MulOpposite.op u • MulOpposite.op s := by
        apply MulOpposite.unop_injective
        simp [hsu]
      rw [ha']
      exact Submodule.smul_mem_smul hJ' (show MulOpposite.unop (MulOpposite.op s) ∈ Z from hs)
    refine hZ (eq_bot_iff.mpr fun z hz => ?_)
    have : MulOpposite.op z ∈ Z' := show z ∈ Z from hz
    rw [hZ'bot, Submodule.mem_bot, MulOpposite.op_eq_zero_iff] at this
    simp [this]
  -- Step 2: no zero divisors.
  have : NoZeroDivisors S := ⟨fun {a b} hab => by
    by_contra hne
    push Not at hne
    obtain ⟨ha, hb⟩ := hne
    have hne : leftAnnihilator ({b} : Set S) ≠ ⊥ := fun h => by
      have : a ∈ leftAnnihilator ({b} : Set S) := mem_leftAnnihilator_singleton.mpr hab
      rw [h] at this
      exact ha (by simpa using this)
    obtain ⟨u, hu, hureg, -⟩ := hgen b hne
    have hbZ : b ∈ Z := by
      rw [hZmem]
      refine IsEssential.mono (fun y hy => ?_) (Goldie.isEssential_range_mulRight hdim hureg)
      obtain ⟨c, rfl⟩ := Goldie.mem_range_mulRight.mp hy
      rw [mem_leftAnnihilator_singleton, mul_assoc,
        mem_leftAnnihilator_singleton.mp hu, mul_zero]
    rw [hZ] at hbZ
    exact hb (by simpa using hbZ)⟩
  exact NoZeroDivisors.to_isDomain S

/-- **A left and right Noetherian local ring of left global dimension `≤ 2` is a domain.** -/
theorem isDomain_of_globalDimension_le_two [IsLocalRing S] [IsNoetherianRing S]
    (hop : IsNoetherianRing Sᵐᵒᵖ) (h : globalDimension.{u} S ≤ 2) : IsDomain S :=
  isDomain_of_projective_leftAnnihilator hop
    (projective_leftAnnihilator_of_globalDimension_le_two h)

end GlDimTwo

end DartLean
