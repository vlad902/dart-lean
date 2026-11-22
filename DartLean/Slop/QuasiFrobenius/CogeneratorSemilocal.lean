module

public import DartLean.Slop.QuasiFrobenius.OsofskyPF
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch

@[expose] public section

universe u

namespace DartLean

/-! # Faith–Walker: a semilocal left cogenerator ring is left self-injective

C. Faith and E. A. Walker, *Direct-sum representations of injective modules*, J. Algebra **5**
(1967) 203–221, Theorem 4.1 / Corollary 4.2 (= Faith, *Algebra II*, Exercise 19.21(m)).
This file proves the left-handed form: if `_R R` is a cogenerator and `R ⧸ J` is semisimple,
then `_R R` is injective.

**Proof (a variant of Faith–Walker's).**  For each maximal left ideal `m`, the injective hull
`E(R ⧸ m)` embeds in `R` because `R` cogenerates it. The image is an injective left ideal
`I = R f`, with `f` idempotent, and it contains `u` with `ann u = m` and `R u` essential in `I`.
This is `HullData`, built by `exists_hullData`.

* `mem_jacobson_of_mul_eq_zero`: if `c ∈ f R f` and `u c = 0`, then `c ∈ J`.  Right
  multiplication by `c y f` kills the essential `R u`, so `x ↦ x + x c y f` is an automorphism
  of the injective `I` (`exists_add_mul_eq`).  This makes `1 + c y f` left invertible, and two
  Jacobson swaps give `1 + y c`.
* `core_eq`: let `n` be a maximal left ideal with `f_m, f_{m'} ∉ core n`, where
  `core n = {x | x R ⊆ n}` is a maximal two-sided ideal and hence prime
  (`exists_mul_mul_not_mem_core`). Then some `c = f s f' t f ∉ J`, so `u (f s f') ≠ 0`, and
  `x ↦ x (f s f')` maps `R u` isomorphically onto `R u'`. So `m` and `m'` have the same core.
  This replaces Faith–Walker's projective-cover facts I and II.
* Semilocal rings have finitely many cores (`finite_setOf_coreL`). The map
  `core m ↦ core n` above is injective, hence surjective, so every core `n` misses some `f_m`.
  Then `1 ∈ Σ R f_m R`, and `R` is a retract of a finite product of the injective `R f_m`. -/

namespace CogenSemilocal

open MulOpposite

variable {R : Type u} [Ring R]

/-! ## Elementary ring facts -/

/-- **Jacobson's swap for left inverses**: a left inverse of `1 + ab` gives one of `1 + ba`. -/
theorem swap_left_inv {a b w : R} (h : w * (1 + a * b) = 1) :
    (1 - b * w * a) * (1 + b * a) = 1 := by
  calc (1 - b * w * a) * (1 + b * a) = 1 + b * a - b * (w * (1 + a * b)) * a := by noncomm_ring
    _ = 1 := by rw [h]; noncomm_ring

/-- `x ∈ J` as soon as every `1 + y x` has a left inverse. -/
theorem mem_jacobson_of_forall_exists {x : R} (h : ∀ y : R, ∃ z : R, z * (1 + y * x) = 1) :
    x ∈ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  obtain ⟨z, hz⟩ := h y
  refine ⟨z, ?_⟩
  have e : z * y * x + z - 1 = z * (1 + y * x) - 1 := by noncomm_ring
  rw [e, hz, sub_self]
  exact Submodule.zero_mem _

/-- Every `s` is `q + p k` with `q ∈ m`, for `m` maximal and `k ∉ m`. -/
theorem exists_eq_add_mul {m : Ideal R} (hm : m.IsMaximal) {k : R} (hk : k ∉ m) (s : R) :
    ∃ p q : R, q ∈ m ∧ s = q + p * k := by
  have htop : m ⊔ Ideal.span {k} = ⊤ :=
    hm.out.2 _ (lt_of_le_of_ne le_sup_left fun heq => hk (heq ▸ Ideal.mem_sup_right
      (Ideal.subset_span rfl)))
  have hs : s ∈ m ⊔ Ideal.span {k} := htop ▸ trivial
  obtain ⟨q, hq, v, hv, rfl⟩ := Submodule.mem_sup.1 hs
  obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.1 hv
  exact ⟨p, q, hq, rfl⟩

/-- **The core `{x | xR ⊆ n}` of a maximal left ideal of a semilocal ring is prime**:
if `x, y` are outside it, so is some `x s y`. -/
theorem exists_mul_mul_not_mem_core (h : P_24 R) {n : Ideal R} (hn : n.IsMaximal) {x y : R}
    (hx : ¬ ∀ r, x * r ∈ n) (hy : ¬ ∀ r, y * r ∈ n) : ∃ s, ¬ ∀ r, x * s * y * r ∈ n := by
  by_contra hcon
  push Not at hcon
  push Not at hx
  obtain ⟨r₀, hr₀⟩ := hx
  let I : Ideal R :=
    { carrier := {w | ∀ t r, w * t * y * r ∈ n}
      zero_mem' := fun t r => by simp
      add_mem' := fun {a b} ha hb t r => by
        simp only [add_mul]; exact n.add_mem (ha t r) (hb t r)
      smul_mem' := fun c w hw t r => by
        simp only [smul_eq_mul, mul_assoc] at hw ⊢
        exact n.mul_mem_left c (hw t r) }
  have h1 := MinInjKasch.one_mem_of_coreL h hn I
    (fun w hw s t r => by simpa [mul_assoc] using hw (s * t) r)
    (fun w hw t r => by simpa [mul_assoc] using hw (t * y * r))
    (x₀ := x) (fun t r => hcon t r) hr₀
  exact hy fun r => by simpa using h1 1 r

/-! ## Injective left ideals `R f` with an essential simple part `R u` -/

/-- An injective left ideal `I = R f` (`f` idempotent, `x f = x` on `I`) containing an element
`u` with `ann u = m`, such that `R u` is essential in `I` (elementwise). -/
structure HullData (m : Ideal R) (I : Submodule R R) (f u : R) : Prop where
  injective : Module.Injective R I
  f_mem : f ∈ I
  mul_f : ∀ x ∈ I, x * f = x
  u_mem : u ∈ I
  ann : ∀ r : R, r * u = 0 ↔ r ∈ m
  ess : ∀ x ∈ I, x ≠ 0 → ∃ r s : R, r * x ≠ 0 ∧ r * x = s * u

/-- On an injective left ideal `I`, if right multiplication by `g ∈ I` has essential kernel,
then `x ↦ x + x g` is onto `I`; in particular `f ∈ I` is hit. -/
theorem exists_add_mul_eq {I : Submodule R R} (hI : Module.Injective R I) {f g : R}
    (hf : f ∈ I) (hg : g ∈ I)
    (hess : ∀ x ∈ I, x ≠ 0 → ∃ r : R, r * x ≠ 0 ∧ r * x * g = 0) :
    ∃ z ∈ I, z + z * g = f := by
  let φ : I →ₗ[R] R := I.subtype + LinearMap.toSpanSingleton R R g ∘ₗ I.subtype
  have hφ : ∀ x : I, φ x = (x : R) + x * g := fun x => rfl
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun x hx => ?_
    by_contra hx0
    obtain ⟨r, hr, hrg⟩ := hess x x.property fun h => hx0 (Subtype.ext h)
    apply hr
    have : r * φ x = 0 := by rw [hx, mul_zero]
    rw [hφ, mul_add, ← mul_assoc, hrg, add_zero] at this
    exact this
  have hrange : Module.Injective R (LinearMap.range φ) :=
    injective_of_linearEquiv (LinearEquiv.ofInjective φ hinj) hI
  obtain ⟨C, hC⟩ := exists_isCompl_of_injective hrange
  have hle : LinearMap.range φ ≤ I := by
    rintro _ ⟨x, rfl⟩
    rw [hφ]
    exact I.add_mem x.property (I.smul_mem (x : R) hg)
  have hfmem : f ∈ LinearMap.range φ ⊔ C := hC.sup_eq_top ▸ trivial
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 hfmem
  have hc0 : c = 0 := by
    by_contra hc0
    have hcI : c ∈ I := by
      have : c = f - a := by rw [← hac]; abel
      rw [this]; exact I.sub_mem hf (hle ha)
    obtain ⟨r, hr, hrg⟩ := hess c hcI hc0
    have h1 : r * c ∈ LinearMap.range φ := ⟨⟨r * c, I.smul_mem r hcI⟩, by rw [hφ, hrg, add_zero]⟩
    have h2 : r * c ∈ C := C.smul_mem r hc
    exact hr ((Submodule.disjoint_def.1 hC.disjoint) _ h1 h2)
  rw [hc0, add_zero] at hac
  obtain ⟨z, rfl⟩ := ha
  exact ⟨z, z.property, by rw [← hac, hφ]⟩

variable {m : Ideal R} {I : Submodule R R} {f u : R}

theorem HullData.idem (hD : HullData m I f u) : f * f = f := hD.mul_f f hD.f_mem

/-- **`u c = 0` forces `c ∈ J`** for `c ∈ f R f`. -/
theorem HullData.mem_jacobson (hD : HullData m I f u) {c : R} (hfc : f * c = c)
    (huc : u * c = 0) : c ∈ Ring.jacobson R := by
  refine mem_jacobson_of_forall_exists fun y => ?_
  set g := c * y * f with hg
  have hgI : g ∈ I := I.smul_mem (c * y) hD.f_mem
  have hess : ∀ x ∈ I, x ≠ 0 → ∃ r : R, r * x ≠ 0 ∧ r * x * g = 0 := by
    intro x hx hx0
    obtain ⟨r, s, hr, hrs⟩ := hD.ess x hx hx0
    refine ⟨r, hr, ?_⟩
    rw [hrs, hg]
    calc s * u * (c * y * f) = s * (u * c) * y * f := by noncomm_ring
      _ = 0 := by rw [huc]; noncomm_ring
  obtain ⟨z, -, hz⟩ := exists_add_mul_eq hD.injective hD.f_mem hgI hess
  have hfg : f * g = g := by rw [hg, ← mul_assoc, ← mul_assoc, hfc]
  have hw : (1 - f + z) * (1 + (c * y) * f) = 1 := by
    have e : (1 - f + z) * (1 + (c * y) * f) = 1 + g - f - f * g + (z + z * g) := by
      rw [hg]; noncomm_ring
    rw [e, hfg, hz]; abel
  have hw2 := swap_left_inv hw
  have hfcy : f * (c * y) = c * y := by rw [← mul_assoc, hfc]
  rw [hfcy] at hw2
  exact ⟨_, swap_left_inv hw2⟩

/-- `R u` is simple: any nonzero `k u` generates it. -/
theorem HullData.exists_eq_mul (hD : HullData m I f u) (hm : m.IsMaximal) {k : R}
    (hk : k * u ≠ 0) (s : R) : ∃ p : R, s * u = p * (k * u) := by
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_add_mul hm (fun h => hk ((hD.ann k).2 h)) s
  exact ⟨p, by rw [add_mul, (hD.ann q).2 hq, zero_add, mul_assoc]⟩

/-- **Two hulls whose idempotents survive the same core have the same core.** -/
theorem core_eq (h : P_24 R) {m m' n : Ideal R} (hm : m.IsMaximal) (hm' : m'.IsMaximal)
    (hn : n.IsMaximal) {I' : Submodule R R} {f' u' : R} (hD : HullData m I f u)
    (hD' : HullData m' I' f' u') (hf : ¬ ∀ r, f * r ∈ n) (hf' : ¬ ∀ r, f' * r ∈ n) (x : R) :
    (∀ r, x * r ∈ m) ↔ (∀ r, x * r ∈ m') := by
  obtain ⟨s₁, hs₁⟩ := exists_mul_mul_not_mem_core h hn hf hf'
  set a := f * s₁ * f' with ha
  obtain ⟨s₂, hs₂⟩ := exists_mul_mul_not_mem_core h hn hs₁ hf
  set c := a * s₂ * f with hc
  have hcJ : c ∉ Ring.jacobson R := by
    intro hcJ
    apply hs₂
    intro r
    have := hn
    exact Ring.jacobson_le_of_isMaximal n (Ideal.mul_mem_right r _ hcJ)
  have hfc : f * c = c := by
    simp only [hc, ha, ← mul_assoc, hD.idem]
  have huc : u * c ≠ 0 := fun h0 => hcJ (hD.mem_jacobson hfc h0)
  have hua : u * a ≠ 0 := by
    intro h0; apply huc; rw [hc, ← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]
  have huaI : u * a ∈ I' := by
    have : u * a = (u * f * s₁) * f' := by rw [ha]; noncomm_ring
    rw [this]; exact I'.smul_mem _ hD'.f_mem
  obtain ⟨t, w, ht, htw⟩ := hD'.ess _ huaI hua
  have hwu : w * u' ≠ 0 := htw ▸ ht
  have htu : t * u ≠ 0 := by
    intro h0; apply ht; rw [← mul_assoc, h0, zero_mul]
  constructor
  · intro hx r
    refine (hD'.ann (x * r)).1 ?_
    obtain ⟨p, hp⟩ := hD'.exists_eq_mul hm' hwu r
    rw [mul_assoc, hp, ← htw]
    have h0 : x * (p * t) * u = 0 := (hD.ann _).2 (hx _)
    calc x * (p * (t * (u * a))) = x * (p * t) * u * a := by noncomm_ring
      _ = 0 := by rw [h0, zero_mul]
  · intro hx r
    refine (hD.ann (x * r)).1 ?_
    obtain ⟨p, hp⟩ := hD.exists_eq_mul hm htu r
    rw [mul_assoc, hp]
    by_contra hv
    have hv' : x * p * t * u ≠ 0 := by simpa [mul_assoc] using hv
    have hva : x * p * t * u * a = 0 := by
      have h0 : x * (p * w) * u' = 0 := (hD'.ann _).2 (hx _)
      calc x * p * t * u * a = x * p * (t * (u * a)) := by noncomm_ring
        _ = x * (p * w) * u' := by rw [htw]; noncomm_ring
        _ = 0 := h0
    obtain ⟨q, hq⟩ := hD.exists_eq_mul hm hv' 1
    apply hua
    rw [one_mul] at hq
    rw [hq, mul_assoc, hva, mul_zero]

/-! ## Embedding injective hulls of simples into a cogenerator ring -/

/-- **Over a left cogenerator ring, `E(R ⧸ m)` sits inside `R` as `HullData`.** -/
theorem exists_hullData (hcog : P_102.{u}.left R) {m : Ideal R} (hm : m.IsMaximal) :
    ∃ (I : Submodule R R) (f u : R), HullData m I f u := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) (R ⧸ m)
  set x₀ := ι (Submodule.Quotient.mk 1) with hx₀def
  have hmk : ∀ r : R, ι (Submodule.Quotient.mk r) = r • x₀ := by
    intro r
    rw [hx₀def, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have hmk0 : ∀ r : R, (Submodule.Quotient.mk r : R ⧸ m) = 0 ↔ r ∈ m :=
    fun r => Submodule.Quotient.mk_eq_zero m
  have h1m : (1 : R) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one m).2 h)
  have hx₀ : x₀ ≠ 0 := by
    intro h0
    apply h1m
    rw [← hmk0]
    exact hι.injective_map (by rw [← hx₀def, h0, map_zero])
  obtain ⟨g, hg⟩ := cogenerates_of_p102 hcog E x₀ hx₀
  -- `g` does not vanish on `ι z` for `z ≠ 0`
  have hkey : ∀ s : R, s ∉ m → g (s • x₀) ≠ 0 := by
    intro s hs h0
    obtain ⟨p, q, hq, hpq⟩ := exists_eq_add_mul hm hs 1
    apply hg
    have : x₀ = q • x₀ + p • (s • x₀) := by
      rw [smul_smul, ← add_smul, ← hpq, one_smul]
    rw [this, map_add, map_smul g p (s • x₀), h0, smul_zero, add_zero, ← hmk, (hmk0 q).2 hq,
      map_zero, map_zero]
  have hginj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun y hy => ?_
    by_contra hy0
    have hne : Submodule.span R {y} ≠ ⊥ := by
      rwa [Ne, Submodule.span_singleton_eq_bot]
    obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.1 (hι.essential_range _ hne)
    obtain ⟨⟨z, rfl⟩, hvy⟩ := hv
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hvy
    induction z using Submodule.Quotient.induction_on with | _ s => ?_
    rw [hmk] at hr hv0
    have hs : s ∉ m := fun hs => hv0 (by rw [← hmk, (hmk0 s).2 hs, map_zero])
    apply hkey s hs
    rw [← hr, map_smul, hy, smul_zero]
  have hIinj : Module.Injective R (LinearMap.range g) :=
    injective_of_linearEquiv (LinearEquiv.ofInjective g hginj) hι.injective_module
  obtain ⟨I', hcompl⟩ := exists_isCompl_of_injective hIinj
  have h1 : (1 : R) ∈ LinearMap.range g ⊔ I' := hcompl.sup_eq_top ▸ trivial
  obtain ⟨f, hfI, f', hf'I', hff'⟩ := Submodule.mem_sup.1 h1
  refine ⟨LinearMap.range g, f, g x₀, hIinj, hfI, fun x hx => ?_, ⟨x₀, rfl⟩, fun r => ?_,
    fun x hx hx0 => ?_⟩
  · have hxf' : x * f' ∈ LinearMap.range g := by
      have : x * f' = x - x * f := by
        rw [eq_sub_iff_add_eq, ← mul_add, add_comm, hff', mul_one]
      rw [this]
      exact Submodule.sub_mem _ hx (Submodule.smul_mem _ x hfI)
    have h0 : x * f' = 0 :=
      (Submodule.disjoint_def.1 hcompl.disjoint) _ hxf' (I'.smul_mem x hf'I')
    calc x * f = x * f + x * f' := by rw [h0, add_zero]
      _ = x := by rw [← mul_add, hff', mul_one]
  · rw [← smul_eq_mul, ← map_smul, ← hmk, ← hmk0, ← map_zero g, hginj.eq_iff, ← map_zero ι,
      hι.injective_map.eq_iff]
  · obtain ⟨y, rfl⟩ := hx
    have hy0 : y ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    have hne : Submodule.span R {y} ≠ ⊥ := by
      rwa [Ne, Submodule.span_singleton_eq_bot]
    obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.1 (hι.essential_range _ hne)
    obtain ⟨⟨z, rfl⟩, hvy⟩ := hv
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hvy
    induction z using Submodule.Quotient.induction_on with | _ s => ?_
    rw [hmk] at hr hv0
    refine ⟨r, s, ?_, ?_⟩
    · rw [← smul_eq_mul, ← map_smul, hr]
      exact fun h => hv0 (hginj (by rw [h, map_zero]))
    · rw [← smul_eq_mul, ← map_smul, hr, map_smul, smul_eq_mul]

/-! ## The main theorem -/

/-- **Faith–Walker (left-handed): a semilocal left cogenerator ring is left self-injective.** -/
theorem injective_of_p102_of_p24 (hcog : P_102.{u}.left R) (h : P_24 R) :
    Module.Injective R R := by
  classical
  choose I f u hD using fun (m : Ideal R) (hm : m.IsMaximal) => exists_hullData hcog hm
  -- every maximal left ideal `m` has a maximal `n` whose core misses `f m`
  have hex : ∀ (m : Ideal R) (hm : m.IsMaximal), ∃ n : Ideal R, n.IsMaximal ∧
      ¬ ∀ r, f m hm * r ∈ n := by
    intro m hm
    by_contra hall
    push Not at hall
    have hfJ : f m hm ∈ Ring.jacobson R := by
      rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
      intro n hn
      simpa using hall n hn 1
    obtain ⟨v, hv⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.1 hfJ (-1)
    have hf0 : f m hm = 0 := by
      have e : (1 + -1 * f m hm) * f m hm = 0 := by
        rw [add_mul, one_mul, neg_one_mul, neg_mul, (hD m hm).idem, add_neg_cancel]
      rw [← hv] at e
      simpa using congrArg (fun t => (↑v⁻¹ : R) * t) e
    have hu : u m hm = 0 := by rw [← (hD m hm).mul_f _ (hD m hm).u_mem, hf0, mul_zero]
    exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (((hD m hm).ann 1).1 (by rw [hu, mul_zero])))
  choose n hn hfn using hex
  -- the finite set of cores and the self-map `core m ↦ core (n m)`
  set C : Set (Set R) := {P | ∃ m : Ideal R, m.IsMaximal ∧ P = {x : R | ∀ r, x * r ∈ m}} with hC
  have : Finite C := (MinInjKasch.finite_setOf_coreL h).to_subtype
  choose M hM hMP using fun P : C => P.property
  let Φ : C → C := fun P => ⟨{x : R | ∀ r, x * r ∈ n (M P) (hM P)}, n (M P) (hM P), hn _ _, rfl⟩
  have hΦ : Function.Injective Φ := by
    intro P Q hPQ
    have hset := congrArg Subtype.val hPQ
    have hfQ : ¬ ∀ r, f (M Q) (hM Q) * r ∈ n (M P) (hM P) := by
      intro hcon
      apply hfn (M Q) (hM Q)
      have hmem : f (M Q) (hM Q) ∈ {x : R | ∀ r, x * r ∈ n (M P) (hM P)} := hcon
      simp only [Φ] at hset
      rw [hset] at hmem
      exact hmem
    apply Subtype.ext
    rw [hMP P, hMP Q]
    ext x
    exact core_eq h (hM P) (hM Q) (hn _ _) (hD _ _) (hD _ _) (hfn _ _) hfQ x
  have hΦs := Finite.surjective_of_injective hΦ
  have hall : ∀ n₀ : Ideal R, n₀.IsMaximal → ∃ (m : Ideal R) (hm : m.IsMaximal),
      ¬ ∀ r, f m hm * r ∈ n₀ := by
    intro n₀ hn₀
    obtain ⟨P, hP⟩ := hΦs ⟨_, n₀, hn₀, rfl⟩
    have hset := congrArg Subtype.val hP
    refine ⟨M P, hM P, fun hcon => hfn (M P) (hM P) ?_⟩
    have hmem : f (M P) (hM P) ∈ {x : R | ∀ r, x * r ∈ n₀} := hcon
    simp only [Φ] at hset
    rw [← hset] at hmem
    exact hmem
  -- `1 ∈ Σ R f_m R`
  set S : Set R := {z | ∃ (m : Ideal R) (hm : m.IsMaximal) (r : R), z = f m hm * r} with hS
  have h1 : (1 : R) ∈ Ideal.span S := by
    by_contra h1
    obtain ⟨n₀, hn₀, hle⟩ := Ideal.exists_le_maximal (Ideal.span S)
      (by rwa [Ne, Ideal.eq_top_iff_one])
    obtain ⟨m, hm, hnot⟩ := hall n₀ hn₀
    exact hnot fun r => hle (Ideal.subset_span ⟨m, hm, r, rfl⟩)
  obtain ⟨k, c, g, hsum⟩ := Submodule.mem_span_set'.1 h1
  choose mm hmm rr hrr using fun i => (g i).property
  -- `R` is a retract of `Π i, R f_{m_i}`
  have hinj : ∀ i, Module.Injective R (I (mm i) (hmm i)) := fun i => (hD _ _).injective
  have hmemI : ∀ i (x : R), x * (c i * f (mm i) (hmm i)) ∈ I (mm i) (hmm i) := fun i x => by
    rw [← mul_assoc]; exact Submodule.smul_mem _ _ (hD _ _).f_mem
  let σ : R →ₗ[R] (∀ i, I (mm i) (hmm i)) := LinearMap.pi fun i =>
    (LinearMap.toSpanSingleton R R (c i * f (mm i) (hmm i))).codRestrict _ (hmemI i)
  let θ : (∀ i, I (mm i) (hmm i)) →ₗ[R] R :=
    ∑ i, LinearMap.toSpanSingleton R R (rr i) ∘ₗ (I (mm i) (hmm i)).subtype ∘ₗ LinearMap.proj i
  have hsplit : ∀ x, θ (σ x) = x := by
    intro x
    have hval : θ (σ x) = ∑ i, x * (c i * f (mm i) (hmm i)) * rr i := by
      simp [θ, σ, LinearMap.toSpanSingleton]
    rw [hval]
    calc ∑ i, x * (c i * f (mm i) (hmm i)) * rr i = x * ∑ i, c i • (g i : R) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrr i, smul_eq_mul]; noncomm_ring
      _ = x := by rw [hsum, mul_one]
  exact injective_of_retract (Module.Injective.pi R _) σ θ hsplit

end CogenSemilocal

end DartLean
