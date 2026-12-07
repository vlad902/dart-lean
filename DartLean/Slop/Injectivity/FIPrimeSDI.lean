module

public import DartLean.Slop.Regular.GoodearlPrimitive
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Annihilators.FiniteLocalRing
public import DartLean.Slop.Products.PiCentralIdempotent

@[expose] public section

universe u

namespace DartLean

/-! # Prime, left nonsingular, left FI-injective rings are subdirectly irreducible

Engine for **`T_101095`**.  Everything is left-handed: left ideals are `Ideal R`, and a
left-linear map `L → R` "extends" when it is right multiplication by an element.

* `FIPrimeSDI.exists_mul_of_graph` — **graph trick**: in a left FI-injective ring, if `g` is an
  idempotent, `K` a left ideal with `K ∩ Rg = 0` and `ψ : K → Rg` left-linear, then `ψ` is right
  multiplication by some `c` (apply FI to the projection `Γ ⊕ Rg → Rg`, `Γ` the graph of `ψ`).
* `FIPrimeSDI.exists_idem_of_not_uniform` — left nonsingular + left FI, two disjoint nonzero left
  ideals ⟹ a nontrivial idempotent.  In the uniform case every nonzero element has a right
  inverse (`exists_mul_eq_one_of_uniform`), so `R` is simple, hence subdirectly irreducible.
* `FIPrimeSDI.exists_corner_data` — prime + left nonsingular + left FI with a nontrivial
  idempotent `p`: an idempotent `f ≠ 0` with `f p = 0` and `x, z` with `x p = x`, `x z = f`
  (so `R f` embeds in `R p`).
* `FIPrimeSDI.exists_mul_of_corner` — then `R f` is quasi-injective: every left-linear map from a
  left ideal inside `R f` into `R f` is right multiplication (graph trick through `R p`).
* `FIPrimeSDI.P_178_of_corner` — prime + left nonsingular + `R f` quasi-injective ⟹ the corner
  `fRf` is prime, von Neumann regular (Faith–Utumi, elementwise) and left self-injective (Baer;
  well-definedness of the spread-out map is primeness), so it has a nonzero element in every
  nonzero ideal (`GoodearlPrimitive.exists_mem_twoSided`, Goodearl VNRR Thm 12.23), and that
  element lies in every nonzero two-sided ideal of `R`.
-/

namespace FIPrimeSDI

variable {R : Type u} [Ring R]

open IdealHomExtension

/-- A left nonsingular ring: an element killed on the left by an essential left ideal is zero. -/
theorem eq_zero_of_isEssential (hns : IsLeftNonsingular R) {I : Ideal R} (hI : IsEssential I)
    {d : R} (h : ∀ y ∈ I, y * d = 0) : d = 0 :=
  hns d (hI.mono fun y hy => mem_leftAnnihilator_singleton.mpr (h y hy))

/-- **Graph trick.**  In a left FI-injective ring, a left-linear map `ψ : K → R g` (`g`
idempotent) from a left ideal `K` with `K ∩ R g = 0` is right multiplication by some `c`. -/
theorem exists_mul_of_graph (hfi : P_108.left R) {g : R} (hg : IsIdempotentElem g)
    {K : Ideal R} (hK : ∀ k ∈ K, k * g = k → k = 0) (ψ : K →ₗ[R] R)
    (hψ : ∀ k, ψ k * g = ψ k) : ∃ c : R, ∀ (k : R) (hk : k ∈ K), ψ ⟨k, hk⟩ = k * c := by
  let Γ : Ideal R := LinearMap.range (K.subtype + ψ)
  have hdisj : Disjoint Γ (Ideal.span {g}) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨k, rfl⟩ hy
    have hyg := (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp hy
    simp only [LinearMap.add_apply, Submodule.subtype_apply, add_mul, hψ] at hyg ⊢
    have hk0 : (k : R) = 0 := hK k k.property (add_right_cancel hyg)
    have hψ0 : ψ k = 0 := by rw [show k = 0 from Subtype.ext hk0, map_zero]
    rw [hk0, hψ0, add_zero]
  obtain ⟨c, hc0, hc1⟩ :=
    FIInjective.exists_mul_of_disjoint hfi hdisj (Submodule.fg_span_singleton g)
  refine ⟨-c, fun k hk => ?_⟩
  have h1 := hc0 _ (LinearMap.mem_range_self (K.subtype + ψ) ⟨k, hk⟩)
  have h2 := hc1 (ψ ⟨k, hk⟩) ((TauCeti.mem_span_singleton_iff_mul_eq_self hg).mpr (hψ _))
  simp only [LinearMap.add_apply, Submodule.subtype_apply, add_mul, h2] at h1
  rw [mul_neg]
  exact eq_neg_of_add_eq_zero_right h1

/-- **Uniform case.**  If any two nonzero left ideals meet, a left nonsingular left FI-injective
ring has right inverses for all nonzero elements. -/
theorem exists_mul_eq_one_of_uniform (hns : IsLeftNonsingular R) (hfi : P_108.left R)
    (hu : ∀ A B : Ideal R, A ≠ ⊥ → B ≠ ⊥ → A ⊓ B ≠ ⊥) {a : R} (ha : a ≠ 0) :
    ∃ c : R, a * c = 1 := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton R R a) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hy
    by_contra hy0
    refine ha (hns a fun K hK => hu _ K (fun h => hy0 ?_) hK)
    have : y ∈ leftAnnihilator ({a} : Set R) := mem_leftAnnihilator_singleton.mpr hy
    rw [h] at this
    exact (Submodule.mem_bot R).mp this
  let T : Ideal R := LinearMap.range (LinearMap.toSpanSingleton R R a)
  let F : T →ₗ[R] R := (LinearEquiv.ofInjective _ hinj).symm.toLinearMap
  have hF : LinearMap.range F = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearEquiv.surjective _)
  obtain ⟨c, hc⟩ := (FIInjective.extends_iff_exists_mul F).mp
    (hfi T F (by rw [hF]; exact Module.Finite.fg_top))
  have haT : a ∈ T := ⟨1, by simp⟩
  have hFa : F ⟨a, haT⟩ = 1 :=
    (LinearEquiv.ofInjective _ hinj).symm_apply_eq.mpr (Subtype.ext (by simp))
  exact ⟨c, by rw [← hc a haT, hFa]⟩

/-- A nontrivial ring in which every nonzero element has a right inverse is subdirectly
irreducible (its only nonzero two-sided ideal is `⊤`). -/
theorem P_178_of_forall_mul_eq_one [Nontrivial R] (h : ∀ a : R, a ≠ 0 → ∃ c, a * c = 1) :
    P_178 R := by
  refine ⟨⊤, fun htop => ?_, fun J hJ => ?_⟩
  · have : (1 : R) ∈ (⊤ : TwoSidedIdeal R) := by simp
    rw [htop, TwoSidedIdeal.mem_bot] at this
    exact one_ne_zero this
  · obtain ⟨r, hrJ, hr0⟩ := DartLean.exists_ne_zero_of_twoSidedIdeal_ne_bot hJ
    obtain ⟨c, hc⟩ := h r hr0
    have h1 : (1 : R) ∈ J := hc ▸ J.mul_mem_right _ _ hrJ
    intro x _
    simpa using J.mul_mem_left x _ h1

/-- **Non-uniform case.**  Two disjoint nonzero left ideals in a left nonsingular left
FI-injective ring give a nontrivial idempotent. -/
theorem exists_idem_of_not_uniform (hns : IsLeftNonsingular R) (hfi : P_108.left R)
    {A B : Ideal R} (hA : A ≠ ⊥) (hB : B ≠ ⊥) (hAB : A ⊓ B = ⊥) :
    ∃ p : R, IsIdempotentElem p ∧ p ≠ 0 ∧ p ≠ 1 := by
  obtain ⟨b, hbB, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
  obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  have hLB : Ideal.span ({b} : Set R) ≤ B := (Ideal.span_singleton_le_iff_mem _).mpr hbB
  have hdisj : Disjoint (Ideal.span ({b} : Set R)) A := by
    rw [disjoint_iff, ← le_bot_iff, ← hAB, inf_comm]
    exact inf_le_inf_left _ hLB
  obtain ⟨C, hAC, hCmax⟩ := exists_maximal_disjoint_of_le hdisj
  have hess := isEssential_sup_of_maximal_disjoint hCmax
  obtain ⟨c, hcC, hcL⟩ :=
    FIInjective.exists_mul_of_disjoint hfi hCmax.1.symm (Submodule.fg_span_singleton b)
  have hidem : c * c = c := by
    refine sub_eq_zero.mp (eq_zero_of_isEssential hns hess fun y hy => ?_)
    obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp hy
    have h1 := hcL l hl
    have h2 := hcC k hk
    calc (l + k) * (c * c - c) = l * c * c - l * c + (k * c * c - k * c) := by noncomm_ring
      _ = 0 := by rw [h1, h2, h1]; simp
  refine ⟨c, hidem, ?_, ?_⟩
  · rintro rfl
    have := hcL b (Ideal.mem_span_singleton_self b)
    rw [mul_zero] at this
    exact hb0 this.symm
  · rintro rfl
    have := hcC a (hAC haA)
    rw [mul_one] at this
    exact ha0 this

/-- **A complement inside `R q`.**  For an idempotent `q` and any `a`, there is a left ideal
`K ≤ R q` on which right multiplication by `a` is injective, such that `R (1 - q)`, the
`y ∈ R q` with `y a = 0`, and `K` together span an essential left ideal (recorded as: whatever
they all kill on the left is zero). -/
theorem exists_compl (hns : IsLeftNonsingular R) {q : R} (hq : IsIdempotentElem q) (a : R) :
    ∃ K : Ideal R, (∀ k ∈ K, k * q = k) ∧ (∀ k ∈ K, k * a = 0 → k = 0) ∧
      ∀ d : R, (1 - q) * d = 0 → (∀ y : R, y * q = y → y * a = 0 → y * d = 0) →
        (∀ k ∈ K, k * d = 0) → d = 0 := by
  set N : Ideal R := leftAnnihilator ({a} : Set R) ⊓ Ideal.span {q} with hN
  set P : Ideal R := Ideal.span {1 - q} with hP
  have hdisj : Disjoint N P := by
    rw [Submodule.disjoint_def]
    intro y hyN hyP
    have h1 : y * q = y := (TauCeti.mem_span_singleton_iff_mul_eq_self hq).mp hyN.2
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hyP
    rw [← h1, mul_assoc, sub_mul, one_mul, hq.eq, sub_self, mul_zero]
  obtain ⟨C, hPC, hCmax⟩ := exists_maximal_disjoint_of_le hdisj
  have hess := isEssential_sup_of_maximal_disjoint hCmax
  refine ⟨C ⊓ Ideal.span {q}, fun k hk => (TauCeti.mem_span_singleton_iff_mul_eq_self hq).mp hk.2, fun k hk hka => ?_,
    fun d hd hNd hKd => eq_zero_of_isEssential hns hess fun y hy => ?_⟩
  · have hkN : k ∈ N := ⟨mem_leftAnnihilator_singleton.mpr hka, hk.2⟩
    exact Submodule.disjoint_def.mp hCmax.1 k hkN hk.1
  · obtain ⟨n, hn, c, hc, rfl⟩ := Submodule.mem_sup.mp hy
    have h1 : n * d = 0 :=
      hNd n ((TauCeti.mem_span_singleton_iff_mul_eq_self hq).mp hn.2) (mem_leftAnnihilator_singleton.mp hn.1)
    have hcP : c * (1 - q) ∈ C := hPC (Ideal.mul_mem_left _ c (Ideal.mem_span_singleton_self _))
    have hcq : c * q ∈ C ⊓ Ideal.span {q} := by
      refine ⟨?_, (TauCeti.mem_span_singleton_iff_mul_eq_self hq).mpr (by rw [mul_assoc, hq.eq])⟩
      have : c * q = c - c * (1 - q) := by noncomm_ring
      rw [this]
      exact C.sub_mem hc hcP
    have h2 := hKd _ hcq
    calc (n + c) * d = n * d + (c * (1 - q)) * d + (c * q) * d := by noncomm_ring
      _ = 0 := by rw [h1, h2, mul_assoc, hd, mul_zero, add_zero, add_zero]

/-- The inverse of an injective right multiplication `K → K a`. -/
theorem exists_inv_map {K : Ideal R} {a : R} (hK : ∀ k ∈ K, k * a = 0 → k = 0) :
    ∃ (Γ : Ideal R) (ψ : Γ →ₗ[R] R), (∀ y ∈ Γ, ∃ k ∈ K, y = k * a) ∧ (∀ y, ψ y ∈ K) ∧
      ∀ k ∈ K, ∃ h : k * a ∈ Γ, ψ ⟨k * a, h⟩ = k := by
  let φ : K →ₗ[R] R := (LinearMap.toSpanSingleton R R a).comp K.subtype
  have hφ : ∀ k : K, φ k = (k : R) * a := fun k => rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro k hk
    rw [LinearMap.mem_ker, hφ] at hk
    exact Subtype.ext (hK k k.property hk)
  refine ⟨LinearMap.range φ, K.subtype ∘ₗ (LinearEquiv.ofInjective φ hinj).symm.toLinearMap,
    ?_, fun y => ((LinearEquiv.ofInjective φ hinj).symm y).property, fun k hk => ⟨⟨⟨k, hk⟩, rfl⟩, ?_⟩⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨k, k.property, hφ k⟩
  · change (((LinearEquiv.ofInjective φ hinj).symm ⟨φ ⟨k, hk⟩, _⟩ : K) : R) = k
    rw [show (⟨φ ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩⟩ : LinearMap.range φ) =
      LinearEquiv.ofInjective φ hinj ⟨k, hk⟩ from Subtype.ext rfl, LinearEquiv.symm_apply_apply]

/-- **Step 2.**  In a prime, left nonsingular, left FI-injective ring with a nontrivial
idempotent `p`, there are an idempotent `f ≠ 0` with `f p = 0` and `x, z` with `x p = x` and
`x z = f` (so `R f ↪ R p`, `y ↦ y x`, is split by `z`). -/
theorem exists_corner_data (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hns : IsLeftNonsingular R) (hfi : P_108.left R) {p : R} (hp : IsIdempotentElem p)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    ∃ f x z : R, IsIdempotentElem f ∧ f ≠ 0 ∧ f * p = 0 ∧ x * p = x ∧ x * z = f := by
  set q := 1 - p with hqdef
  have hq : IsIdempotentElem q := hp.one_sub
  have hq0 : q ≠ 0 := fun h => hp1 (sub_eq_zero.mp h).symm
  have hpq : p * q = 0 := by rw [hqdef, mul_sub, mul_one, hp.eq, sub_self]
  have hqp : q * p = 0 := by rw [hqdef, sub_mul, one_mul, hp.eq, sub_self]
  obtain ⟨r, hr⟩ : ∃ r, q * r * p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rcases hprime q p hcon with h | h
    · exact hq0 h
    · exact hp0 h
  obtain ⟨x, hxdef⟩ : ∃ x, x = q * r * p := ⟨_, rfl⟩
  rw [← hxdef] at hr
  have hxp : x * p = x := by rw [hxdef, mul_assoc, hp.eq]
  have hpx : p * x = 0 := by rw [hxdef, ← mul_assoc, ← mul_assoc, hpq, zero_mul, zero_mul]
  have h1q : 1 - q = p := by rw [hqdef, sub_sub_cancel]
  obtain ⟨K, hKq, hKinj, hkill⟩ := exists_compl hns hq x
  rw [h1q] at hkill
  obtain ⟨Γ, ψ, hΓ, hψK, hψ⟩ := exists_inv_map hKinj
  obtain ⟨c, hc⟩ := exists_mul_of_graph hfi hq (K := Γ) (fun y hy hyq => by
      obtain ⟨k, -, rfl⟩ := hΓ y hy
      rw [← hyq, mul_assoc, ← hxp, mul_assoc, hpq, mul_zero, mul_zero]) ψ
    (fun y => hKq _ (hψK y))
  have hkc : ∀ k ∈ K, k * x * c = k := by
    intro k hk
    obtain ⟨hmem, hψk⟩ := hψ k hk
    rw [← hc _ hmem, hψk]
  obtain ⟨z, hzdef⟩ : ∃ z, z = p * c * q := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f, f = x * z := ⟨_, rfl⟩
  have hkf : ∀ k ∈ K, k * f = k := by
    intro k hk
    calc k * f = k * (x * p) * c * q := by rw [hfdef, hzdef]; simp only [mul_assoc]
      _ = k := by rw [hxp, hkc k hk, hKq k hk]
  have hfp : f * p = 0 := by
    rw [hfdef, hzdef]; simp only [mul_assoc, hqp, mul_zero]
  have hpf : p * f = 0 := by rw [hfdef, ← mul_assoc, hpx, zero_mul]
  have hidem : f * f = f := by
    refine sub_eq_zero.mp (hkill _ ?_ (fun y _ hyx => ?_) (fun k hk => ?_))
    · rw [mul_sub, ← mul_assoc, hpf, zero_mul, sub_self]
    · have hyf : y * f = 0 := by rw [hfdef, ← mul_assoc, hyx, zero_mul]
      rw [mul_sub, ← mul_assoc, hyf, zero_mul, sub_self]
    · rw [mul_sub, ← mul_assoc, hkf k hk, hkf k hk, sub_self]
  have hf0 : f ≠ 0 := by
    intro h0
    apply hr
    refine hkill _ hpx (fun y _ hyx => hyx) (fun k hk => ?_)
    have : k = 0 := by rw [← hkf k hk, h0, mul_zero]
    rw [this, zero_mul]
  exact ⟨f, x, z, hidem, hf0, hfp, hxp, hfdef.symm⟩

/-- **Step 3.**  With the data of `exists_corner_data`, `R f` is quasi-injective: every
left-linear map from a left ideal inside `R f` into `R f` is right multiplication. -/
theorem exists_mul_of_corner (hfi : P_108.left R) {p f x z : R} (hp : IsIdempotentElem p)
    (hfp : f * p = 0) (hxp : x * p = x) (hxz : x * z = f) {K : Ideal R}
    (hK : ∀ k ∈ K, k * f = k) (φ : K →ₗ[R] R) (hφ : ∀ k, φ k * f = φ k) :
    ∃ c : R, ∀ (k : R) (hk : k ∈ K), φ ⟨k, hk⟩ = k * c := by
  obtain ⟨c, hc⟩ := exists_mul_of_graph hfi hp (K := K)
    (fun k hk hkp => by rw [← hkp, ← hK k hk, mul_assoc, hfp, mul_zero])
    ((LinearMap.toSpanSingleton R R x).comp φ)
    (fun k => by simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_assoc, hxp])
  refine ⟨c * z, fun k hk => ?_⟩
  have h := hc k hk
  simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  rw [← hφ, ← hxz, ← mul_assoc, h, mul_assoc]

section CornerRing

variable {f : R} (hf : IsIdempotentElem f)

/-- Quasi-injectivity of `R f`, elementwise. -/
def QI (f : R) : Prop :=
  ∀ K : Ideal R, (∀ k ∈ K, k * f = k) → ∀ φ : K →ₗ[R] R, (∀ k, φ k * f = φ k) →
    ∃ c : R, ∀ (k : R) (hk : k ∈ K), φ ⟨k, hk⟩ = k * c

include hf

theorem corner_prime (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) :
    ∀ a b : hf.Corner, (∀ r : hf.Corner, a * r * b = 0) → a = 0 ∨ b = 0 := by
  intro a b hab
  have : ∀ r : R, a.val * r * b.val = 0 := by
    intro r
    have h := congrArg Subtype.val (hab (Corner.proj hf r))
    change a.val * (f * r * f) * b.val = 0 at h
    rwa [← Corner.val_mul hf a, ← Corner.mul_val hf b, show a.val * f * r * (f * b.val) =
      a.val * (f * r * f) * b.val by noncomm_ring]
  rcases hprime _ _ this with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

theorem corner_regular (hns : IsLeftNonsingular R) (hQI : QI f) :
    IsVonNeumannRegular hf.Corner := by
  intro s
  have hfs : f * s.val = s.val := Corner.mul_val hf s
  have hsf : s.val * f = s.val := Corner.val_mul hf s
  obtain ⟨K, hKf, hKinj, hkill⟩ := exists_compl hns hf s.val
  obtain ⟨Γ, ψ, hΓ, hψK, hψ⟩ := exists_inv_map hKinj
  obtain ⟨c, hc⟩ := hQI Γ (fun y hy => by
      obtain ⟨k, -, rfl⟩ := hΓ y hy
      rw [mul_assoc, hsf]) ψ (fun y => hKf _ (hψK y))
  have hkc : ∀ k ∈ K, k * s.val * c = k := by
    intro k hk
    obtain ⟨hmem, hψk⟩ := hψ k hk
    rw [← hc _ hmem, hψk]
  have hd : s.val * c * s.val = s.val := by
    refine sub_eq_zero.mp (hkill _ ?_ (fun y _ hys => ?_) (fun k hk => ?_))
    · simp only [sub_mul, one_mul, mul_sub, ← mul_assoc, hfs, sub_self, zero_mul]
    · rw [mul_sub, ← mul_assoc, ← mul_assoc, hys, zero_mul, zero_mul, sub_self]
    · rw [mul_sub, ← mul_assoc, ← mul_assoc, hkc k hk, sub_self]
  refine ⟨Corner.proj hf c, Subtype.ext ?_⟩
  change s.val = s.val * (f * c * f) * s.val
  rw [show s.val * (f * c * f) * s.val = (s.val * f) * c * (f * s.val) by noncomm_ring, hsf, hfs, hd]

theorem corner_baer (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hf0 : f ≠ 0) (hQI : QI f) : Module.Baer hf.Corner hf.Corner := by
  intro I g
  let lc : (I →₀ R) →ₗ[R] R := Finsupp.linearCombination R (fun i : I => (i : hf.Corner).val)
  let Γ : (I →₀ R) →ₗ[R] R := Finsupp.linearCombination R (fun i : I => (g i).val)
  -- spreading `f r ·` across `I`
  have hspread : ∀ (r : R) (l : I →₀ R), ∃ t : I,
      (t : hf.Corner).val = f * r * lc l ∧ (g t).val = f * r * Γ l := by
    intro r l
    induction l using Finsupp.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, mul_zero]; rfl, by rw [map_zero, map_zero, mul_zero]; rfl⟩
    | add l₁ l₂ h₁ h₂ =>
      obtain ⟨t₁, ht₁, hg₁⟩ := h₁
      obtain ⟨t₂, ht₂, hg₂⟩ := h₂
      refine ⟨t₁ + t₂, ?_, ?_⟩
      · change (t₁ : hf.Corner).val + (t₂ : hf.Corner).val = _
        rw [ht₁, ht₂, map_add, mul_add]
      · rw [map_add]
        change (g t₁).val + (g t₂).val = _
        rw [hg₁, hg₂, map_add, mul_add]
    | single i a =>
      refine ⟨Corner.proj hf (r * a) • i, ?_, ?_⟩
      · change f * (r * a) * f * (i : hf.Corner).val = _
        rw [Finsupp.linearCombination_single, smul_eq_mul, mul_assoc (f * (r * a)) f,
          Corner.mul_val hf]
        noncomm_ring
      · rw [map_smul]
        change f * (r * a) * f * (g i).val = _
        rw [Finsupp.linearCombination_single, smul_eq_mul, mul_assoc (f * (r * a)) f,
          Corner.mul_val hf]
        noncomm_ring
  have hker : LinearMap.ker lc ≤ LinearMap.ker Γ := by
    intro l hl
    rw [LinearMap.mem_ker] at hl ⊢
    have : ∀ r : R, f * r * Γ l = 0 := by
      intro r
      obtain ⟨t, ht, hgt⟩ := hspread r l
      rw [hl, mul_zero] at ht
      have ht0 : t = 0 := Subtype.ext (Subtype.ext ht)
      rw [← hgt, ht0, map_zero]
      rfl
    rcases hprime f (Γ l) this with h | h
    · exact absurd h hf0
    · exact h
  let K : Ideal R := LinearMap.range lc
  let G : K →ₗ[R] R :=
    (LinearMap.ker lc).liftQ Γ hker ∘ₗ lc.quotKerEquivRange.symm.toLinearMap
  have hG : ∀ (y : K) (l : I →₀ R), y.val = lc l → G y = Γ l := by
    intro y l h
    have : lc.quotKerEquivRange.symm y = Submodule.Quotient.mk l :=
      lc.quotKerEquivRange.symm_apply_eq.mpr (Subtype.ext h)
    simp only [G, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this, Submodule.liftQ_apply]
  have hlcf : ∀ l, lc l * f = lc l := by
    intro l
    induction l using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, add_mul, ha, hb]
    | single i a => rw [Finsupp.linearCombination_single, smul_eq_mul, mul_assoc, Corner.val_mul]
  have hΓf : ∀ l, Γ l * f = Γ l := by
    intro l
    induction l using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, add_mul, ha, hb]
    | single i a => rw [Finsupp.linearCombination_single, smul_eq_mul, mul_assoc, Corner.val_mul]
  obtain ⟨c, hc⟩ := hQI K (by rintro _ ⟨l, rfl⟩; exact hlcf l) G (by
    rintro ⟨_, l, rfl⟩
    rw [hG _ l rfl, hΓf])
  refine ⟨LinearMap.toSpanSingleton hf.Corner hf.Corner (Corner.proj hf c), fun s hs => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have h1 := hc (lc (Finsupp.single ⟨s, hs⟩ 1)) ⟨_, rfl⟩
  rw [hG _ _ rfl] at h1
  simp only [lc, Γ, Finsupp.linearCombination_single, one_smul] at h1
  refine Subtype.ext ?_
  change s.val * (f * c * f) = (g ⟨s, hs⟩).val
  rw [← Corner.val_mul hf (g ⟨s, hs⟩), h1, ← mul_assoc, ← mul_assoc, Corner.val_mul hf s]

theorem val_mem_of_mem_twoSided {J : TwoSidedIdeal R} {s t : hf.Corner} (hsJ : s.val ∈ J)
    (ht : t ∈ GoodearlPrimitive.twoSided s) : t.val ∈ J := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨t', rfl⟩ := ht
    exact J.mul_mem_right _ _ hsJ
  | zero => exact J.zero_mem
  | add a b _ _ ha hb => exact J.add_mem ha hb
  | smul a b _ hb => exact J.mul_mem_left _ _ hb

/-- **Step 4–5.**  Prime + left nonsingular + `R f` quasi-injective (`f ≠ 0`) ⟹ subdirectly
irreducible. -/
theorem P_178_of_corner (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hns : IsLeftNonsingular R) (hf0 : f ≠ 0) (hQI : QI f) : P_178 R := by
  have := DartLean.FiniteLocalRing.corner_nontrivial hf hf0
  have hreg := corner_regular hf hns hQI
  have hinj : Module.Injective hf.Corner hf.Corner :=
    Module.Baer.injective (corner_baer hf hprime hf0 hQI)
  obtain ⟨x, hx0, hall⟩ := GoodearlPrimitive.exists_mem_twoSided hreg hinj (corner_prime hf hprime)
  have hxv : x.val ≠ 0 := fun h => hx0 (Subtype.ext h)
  refine ⟨TwoSidedIdeal.span {x.val}, fun h => ?_, fun J hJ => ?_⟩
  · apply hxv
    have : x.val ∈ TwoSidedIdeal.span ({x.val} : Set R) := TwoSidedIdeal.subset_span rfl
    rwa [h, TwoSidedIdeal.mem_bot] at this
  · obtain ⟨y, hyJ, hy0⟩ := DartLean.exists_ne_zero_of_twoSidedIdeal_ne_bot hJ
    obtain ⟨r, hr⟩ : ∃ r, f * r * y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rcases hprime f y hcon with h | h
      · exact hf0 h
      · exact hy0 h
    obtain ⟨r', hr'⟩ : ∃ r', f * r * y * r' * f ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rcases hprime (f * r * y) f hcon with h | h
      · exact hr h
      · exact hf0 h
    set s := Corner.proj hf (r * y * r') with hs
    have hsv : s.val = f * r * y * r' * f := by
      rw [hs, Corner.proj_val]; noncomm_ring
    have hsJ : s.val ∈ J := by
      rw [hsv]
      exact J.mul_mem_right _ _ (J.mul_mem_right _ _ (J.mul_mem_left _ _ hyJ))
    have hs0 : s ≠ 0 := fun h => hr' (by rw [← hsv, h]; rfl)
    have hxJ : x.val ∈ J := val_mem_of_mem_twoSided hf hsJ (hall s hs0)
    exact TwoSidedIdeal.span_le.mpr (by simpa using hxJ)

end CornerRing

/-- **Main theorem (left-handed).**  A nontrivial prime, left nonsingular, left FI-injective
ring is subdirectly irreducible. -/
theorem P_178_of_prime_of_nonsingular_of_FI [Nontrivial R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hns : IsLeftNonsingular R) (hfi : P_108.left R) : P_178 R := by
  by_cases hu : ∀ A B : Ideal R, A ≠ ⊥ → B ≠ ⊥ → A ⊓ B ≠ ⊥
  · exact P_178_of_forall_mul_eq_one fun a ha => exists_mul_eq_one_of_uniform hns hfi hu ha
  push Not at hu
  obtain ⟨A, B, hA, hB, hAB⟩ := hu
  obtain ⟨p, hp, hp0, hp1⟩ := exists_idem_of_not_uniform hns hfi hA hB hAB
  obtain ⟨f, x, z, hf, hf0, hfp, hxp, hxz⟩ := exists_corner_data hprime hns hfi hp hp0 hp1
  exact P_178_of_corner hf hprime hns hf0 fun K hK φ hφ =>
    exists_mul_of_corner hfi hp hfp hxp hxz hK φ hφ

end FIPrimeSDI

end DartLean
