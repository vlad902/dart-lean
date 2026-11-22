module

public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import Mathlib.RingTheory.HopkinsLevitzki


@[expose] public section

universe u

namespace DartLean

/-! # `T_101046` — right semi-Artinian ∧ stable range 1 ⟹ left co-Hopfian

Together with `T_101044` (same side) it gives: semi-Artinian on either side ∧ stable range 1 ⟹
co-Hopfian on both sides.

**Proof.**  No published source is known; the
argument is this project's own.  We prove the mirror form (`T_101046_right`, the same row read in
`Aᵒᵖ`): *if `A` is left semi-Artinian with stable range 1 and `a * y = 0 ⟹ y = 0`, then `a` is a
unit.*  If `x a = 1` for some `x`, stable range 1 (with `b = 0`) makes `a` a unit.  Otherwise:

0. *Zorn.*  Let `𝒮` be the set of two-sided ideals `I` with `a y ∈ I ⟹ y ∈ I` and `x a - 1 ∉ I`
   for all `x`.  Then `⊥ ∈ 𝒮` and `𝒮` is closed under unions of chains; take `I` maximal.
   Stable range 1 also gives `a y - 1 ∉ I` (Dedekind finiteness modulo `I`).
1. *A simple module on which `a` is injective but not surjective* (`T101046.exists_coatom`).
   Let `N₀` be the largest left ideal `N ⊇ I` on which left multiplication by `a` is bijective
   modulo `I` (the sum of all such).  It is proper; take `L ⊋ N₀` minimal over `N₀`
   (semi-Artinian).  Maximality of `N₀` gives `s ∈ L` with `s ∉ a L + N₀`, and
   `K = {y | y s ∈ N₀}` is a maximal left ideal such that `a` acts on `T = A ⧸ K` injectively and
   not surjectively (`[1]` is not hit), and `I T = 0`.
2. *Finite-rank ideal.*  With `D = End_A(T)` (a division ring, Schur), let
   `F = {x | x T lies in a finitely generated D-subspace}`, a two-sided ideal containing `I`.
   * `a y ∈ F ⟹ y ∈ F`, since `a` acts on `T` as an injective `D`-linear map.
   * `x a - 1 ∉ F`: otherwise `x a + f = 1` with `f ∈ F`, stable range 1 gives a unit
     `u = a + y f`, and `u⁻¹ a = 1 - g` with `g = u⁻¹ y f ∈ F`.  An injective `1 - g` with `g` of
     finite rank is surjective (it is injective, hence bijective, on a finite-dimensional
     `U ⊇ g T`), so `a` is surjective on `T`, a contradiction.
   So `F ∈ 𝒮`.
3. *`F ⊋ I`.*  Take `L' ⊋ I` minimal over `I`.  Every `ℓ ∈ L'` has rank `≤ 1` on `T`: if
   `ℓ₀ t₀ ≠ 0` for some `ℓ₀ ∈ L'`, then `ℓ ↦ ℓ t₀` maps `L'` onto `T` with kernel `I`
   (minimality), so each `ℓ ↦ ℓ t` factors through it as `ℓ t = d_t (ℓ t₀)` with `d_t ∈ D`;
   otherwise `L' T = 0`.  Hence `I < L' ≤ F`, contradicting the maximality of `I`.

Neither Jacobson's finite-rank description of the socle of a primitive ring nor a transfinite
Loewy series is needed: the rank-one elements come directly from a minimal left ideal over `I`.
Stable range 1 is used three times (Dedekind finiteness of `A` and of `A ⧸ I`, and the unit
`u = a + y f`); the Dedekind-finite form of the rule is false already on the same side (see
`T_101044`). -/

namespace T101046

variable {A : Type u} [Ring A]

/-- Left multiplication by `x`, as an endomorphism of `T` over `End_A(T)`. -/
def actD (T : Type*) [AddCommGroup T] [Module A T] (x : A) :
    T →ₗ[Module.End A T] T where
  toFun t := x • t
  map_add' := smul_add x
  map_smul' d t := by simp [Module.End.smul_def]

@[simp]
theorem actD_apply (T : Type*) [AddCommGroup T] [Module A T] (x : A) (t : T) :
    actD T x t = x • t := rfl

/-- The finite-rank left ideal: `x` such that `x T` lies in a finitely generated
`End_A(T)`-submodule. -/
def rankIdeal (T : Type*) [AddCommGroup T] [Module A T] : Ideal A where
  carrier := {x | ∃ U : Submodule (Module.End A T) T, U.FG ∧ ∀ t : T, x • t ∈ U}
  add_mem' := by
    rintro x y ⟨U, hU, hx⟩ ⟨V, hV, hy⟩
    exact ⟨U ⊔ V, hU.sup hV, fun t => by
      rw [add_smul]; exact Submodule.add_mem_sup (hx t) (hy t)⟩
  zero_mem' := ⟨⊥, Submodule.fg_bot, fun t => by simp⟩
  smul_mem' := by
    rintro r x ⟨U, hU, hx⟩
    exact ⟨U.map (actD T r), hU.map _, fun t => by
      rw [smul_eq_mul, mul_smul]; exact Submodule.mem_map_of_mem (f := actD T r) (hx t)⟩

theorem mem_rankIdeal {T : Type*} [AddCommGroup T] [Module A T] {x : A} :
    x ∈ rankIdeal T ↔ ∃ U : Submodule (Module.End A T) T, U.FG ∧ ∀ t : T, x • t ∈ U :=
  Iff.rfl

/-- An injective endomorphism `φ` of a vector space over a division ring with `1 - φ` of finite
rank is surjective. -/
theorem surjective_of_injective_of_fg {D T : Type*} [DivisionRing D] [AddCommGroup T]
    [Module D T] (φ : T →ₗ[D] T) (U : Submodule D T) (hU : U.FG) (hφU : ∀ t, t - φ t ∈ U)
    (hinj : Function.Injective φ) : Function.Surjective φ := by
  have hmaps : ∀ t ∈ U, φ t ∈ U := fun t ht => by
    have := U.sub_mem ht (hφU t)
    rwa [sub_sub_cancel] at this
  have : IsArtinian D U := isArtinian_of_fg_of_artinian U hU
  set ψ : U →ₗ[D] U := φ.restrict hmaps
  have hψinj : Function.Injective ψ := fun x y hxy =>
    Subtype.ext (hinj (congrArg Subtype.val hxy))
  have hψsurj := IsArtinian.surjective_of_injective_endomorphism ψ hψinj
  intro t
  obtain ⟨w, hw⟩ := hψsurj ⟨t - φ t, hφU t⟩
  have hw' : φ w = t - φ t := congrArg Subtype.val hw
  exact ⟨t + w, by rw [map_add, hw', add_sub_cancel]⟩

/-- **Step 1.**  For a left semi-Artinian ring, a two-sided ideal `I` and `a` acting injectively
but not surjectively on `A ⧸ I`, there is a maximal left ideal `K ⊇ I` such that `a` acts
injectively but not surjectively on the simple module `A ⧸ K`. -/
theorem exists_coatom (hsa : P_177.left A) {a : A} {I : Ideal A}
    (hIr : ∀ x y : A, x ∈ I → x * y ∈ I)
    (hinj : ∀ y, a * y ∈ I → y ∈ I) (hns : ∀ y, a * y - 1 ∉ I) :
    ∃ K : Ideal A, IsCoatom K ∧ I ≤ K ∧ (∀ y, a * y ∈ K → y ∈ K) ∧ ∀ y, a * y - 1 ∉ K := by
  classical
  set 𝒩 : Set (Ideal A) := {N | I ≤ N ∧ ∀ k ∈ N, ∃ k' ∈ N, a * k' - k ∈ I} with h𝒩
  set N₀ := sSup 𝒩 with hN₀def
  have hI𝒩 : I ∈ 𝒩 := ⟨le_rfl, fun k hk => ⟨0, I.zero_mem, by simpa using I.neg_mem hk⟩⟩
  have hIN : I ≤ N₀ := le_sSup hI𝒩
  have hN₀ : ∀ k ∈ N₀, ∃ k' ∈ N₀, a * k' - k ∈ I := by
    intro k hk
    rw [hN₀def, sSup_eq_iSup'] at hk
    refine Submodule.iSup_induction (fun N : 𝒩 => (N : Ideal A))
      (motive := fun k => ∃ k' ∈ N₀, a * k' - k ∈ I) hk ?_ ?_ ?_
    · rintro ⟨N, hN⟩ k hk
      obtain ⟨k', hk', hkk⟩ := hN.2 k hk
      exact ⟨k', le_sSup hN hk', hkk⟩
    · exact ⟨0, N₀.zero_mem, by simp⟩
    · rintro x y ⟨x', hx', hx⟩ ⟨y', hy', hy⟩
      refine ⟨x' + y', N₀.add_mem hx' hy', ?_⟩
      have : a * (x' + y') - (x + y) = (a * x' - x) + (a * y' - y) := by noncomm_ring
      rw [this]; exact I.add_mem hx hy
  have hinj0 : ∀ y, a * y ∈ N₀ → y ∈ N₀ := by
    intro y hy
    obtain ⟨k', hk', hkk⟩ := hN₀ _ hy
    have h1 : k' - y ∈ I := hinj _ (by rwa [mul_sub])
    have : y = k' - (k' - y) := by abel
    rw [this]; exact N₀.sub_mem hk' (hIN h1)
  have hN₀top : N₀ ≠ ⊤ := by
    intro h
    obtain ⟨k', -, hk⟩ := hN₀ 1 (h ▸ Submodule.mem_top)
    exact hns k' hk
  obtain ⟨L, hNL, hLne, hmin⟩ := hsa N₀ hN₀top
  have hs : ∃ s ∈ L, ∀ s' ∈ L, a * s' - s ∉ N₀ := by
    by_contra hc
    push Not at hc
    have hL𝒩 : L ∈ 𝒩 := by
      refine ⟨hIN.trans hNL, fun s hs => ?_⟩
      obtain ⟨s', hs'L, hn⟩ := hc s hs
      obtain ⟨n', hn'N, hn'⟩ := hN₀ _ hn
      refine ⟨s' - n', L.sub_mem hs'L (hNL hn'N), ?_⟩
      have : a * (s' - n') - s = -(a * n' - (a * s' - s)) := by noncomm_ring
      rw [this]; exact I.neg_mem hn'
    exact hLne (le_antisymm (le_sSup hL𝒩) hNL)
  obtain ⟨s, hsL, hsn⟩ := hs
  have hsN : s ∉ N₀ := fun h => hsn 0 L.zero_mem (by simpa using N₀.neg_mem h)
  set K : Ideal A := Submodule.comap (LinearMap.toSpanSingleton A A s) N₀ with hKdef
  have hK : ∀ y, y ∈ K ↔ y * s ∈ N₀ := fun y => by
    simp [hKdef]
  refine ⟨K, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    have h1 : (1 : A) ∈ K := h ▸ Submodule.mem_top
    rw [hK, one_mul] at h1
    exact hsN h1
  · intro K' hKK'
    obtain ⟨y, hyK', hyK⟩ := IsConcreteLE.exists_of_lt hKK'
    rw [hK] at hyK
    have hle : N₀ ⊔ Ideal.span {y * s} ≤ L :=
      sup_le hNL ((Ideal.span_singleton_le_iff_mem _).mpr (L.mul_mem_left y hsL))
    rcases hmin _ le_sup_left hle with h | h
    · exact absurd (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) hyK
    · have hsmem : s ∈ N₀ ⊔ Ideal.span {y * s} := h ▸ hsL
      obtain ⟨n, hn, z, hz, hnz⟩ := Submodule.mem_sup.mp hsmem
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      have h1 : 1 - r * y ∈ K := by
        rw [hK]
        have : (1 - r * y) * s = n := by
          calc (1 - r * y) * s = (n + r * (y * s)) - r * (y * s) := by
                rw [hnz]; noncomm_ring
            _ = n := by abel
        rw [this]; exact hn
      have h2 : r * y ∈ K' := K'.mul_mem_left r hyK'
      exact (Ideal.eq_top_iff_one _).mpr (by simpa using K'.add_mem (hKK'.le h1) h2)
  · intro y hy
    rw [hK]; exact hIN (hIr y s hy)
  · intro y hy
    rw [hK, mul_assoc] at hy
    rw [hK]; exact hinj0 _ hy
  · intro y hy
    rw [hK] at hy
    apply hsn (y * s) (L.mul_mem_left y hsL)
    have : a * (y * s) - s = (a * y - 1) * s := by noncomm_ring
    rwa [this]

/-- **Mirror form of T_101046.**  In a left semi-Artinian ring with stable range 1, an element with
zero right annihilator is a unit. -/
theorem isUnit_of_P_177_left (hsa : P_177.left A) (hsr : P_27 A) {a : A}
    (ha : ∀ y, a * y = 0 → y = 0) : IsUnit a := by
  classical
  by_cases hl : ∃ x, x * a = 1
  · obtain ⟨x, hx⟩ := hl
    obtain ⟨y, hy⟩ := hsr a 0 x (by simpa using hx)
    simpa using hy
  push Not at hl
  set 𝒮 : Set (Ideal A) := {I | (∀ x y, x ∈ I → x * y ∈ I) ∧ (∀ y, a * y ∈ I → y ∈ I) ∧
    ∀ x, x * a - 1 ∉ I} with h𝒮
  have h0 : (⊥ : Ideal A) ∈ 𝒮 := by
    refine ⟨fun x y hx => ?_, fun y hy => ?_, fun x hx => ?_⟩
    · rw [Ideal.mem_bot.mp hx, zero_mul]; exact Ideal.zero_mem _
    · rw [ha y (Ideal.mem_bot.mp hy)]; exact Ideal.zero_mem _
    · exact hl x (sub_eq_zero.mp (Ideal.mem_bot.mp hx))
  obtain ⟨I, -, hImax⟩ := zorn_le_nonempty₀ 𝒮 (by
    intro c hc hch y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
    have hmem : ∀ z, z ∈ sSup c ↔ ∃ J ∈ c, z ∈ J := fun z =>
      Submodule.mem_sSup_of_directed hne hdir
    refine ⟨sSup c, ⟨fun x z hx => ?_, fun z hz => ?_, fun x hx => ?_⟩, fun J hJ => le_sSup hJ⟩
    · obtain ⟨J, hJ, hxJ⟩ := (hmem x).mp hx
      exact (hmem _).mpr ⟨J, hJ, (hc hJ).1 x z hxJ⟩
    · obtain ⟨J, hJ, hzJ⟩ := (hmem _).mp hz
      exact (hmem _).mpr ⟨J, hJ, (hc hJ).2.1 z hzJ⟩
    · obtain ⟨J, hJ, hxJ⟩ := (hmem _).mp hx
      exact (hc hJ).2.2 x hxJ) ⊥ h0
  obtain ⟨hIr, hIinj, hIns⟩ := hImax.prop
  -- Dedekind finiteness modulo `I`
  have hns : ∀ y, a * y - 1 ∉ I := by
    intro b hb
    obtain ⟨y, U, hU⟩ := hsr b (1 - a * b) a (by abel)
    have h1 : 1 - a * b ∈ I := by simpa [neg_sub] using I.neg_mem hb
    have h2 : a * ↑U - 1 ∈ I := by
      rw [hU]
      have : a * (b + y * (1 - a * b)) - 1 = (a * b - 1) + (a * y) * (1 - a * b) := by
        noncomm_ring
      rw [this]; exact I.add_mem hb (I.mul_mem_left _ h1)
    apply hIns U
    have : (↑U : A) * a - 1 = ↑U * ((a * ↑U - 1) * ↑U⁻¹) := by
      rw [sub_mul, mul_assoc a, Units.mul_inv, mul_one, one_mul, mul_sub, Units.mul_inv]
    rw [this]; exact I.mul_mem_left _ (hIr _ _ h2)
  obtain ⟨K, hKc, hIK, hKinj, hKns⟩ := exists_coatom hsa hIr hIinj hns
  have : IsSimpleModule A (A ⧸ K) := isSimpleModule_iff_isCoatom.mpr hKc
  -- facts about `T = A ⧸ K`
  have hTinj : ∀ t : A ⧸ K, a • t = 0 → t = 0 := by
    intro t
    induction t using Submodule.Quotient.induction_on with
    | H c =>
      intro h
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at h
      exact (Submodule.Quotient.mk_eq_zero K).mpr (hKinj c h)
  have hTns : ∀ t : A ⧸ K, a • t ≠ Submodule.Quotient.mk 1 := by
    intro t
    induction t using Submodule.Quotient.induction_on with
    | H c =>
      intro h
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul] at h
      exact hKns c h
  have hTI : ∀ i ∈ I, ∀ t : A ⧸ K, i • t = 0 := by
    intro i hi t
    induction t using Submodule.Quotient.induction_on with
    | H c =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact hIK (hIr i c hi)
  have hactinj : Function.Injective (actD (A ⧸ K) a) := by
    rw [injective_iff_map_eq_zero]
    exact fun t ht => hTinj t ht
  set F := rankIdeal (A := A) (A ⧸ K) with hFdef
  have hIF : I ≤ F := fun i hi =>
    ⟨⊥, Submodule.fg_bot, fun t => by rw [hTI i hi t]; exact Submodule.zero_mem _⟩
  have hF𝒮 : F ∈ 𝒮 := by
    refine ⟨fun x y hx => ?_, fun y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨U, hU, hxU⟩ := hx
      exact ⟨U, hU, fun t => by rw [mul_smul]; exact hxU (y • t)⟩
    · obtain ⟨U, hU, hyU⟩ := hy
      refine ⟨U.comap (actD (A ⧸ K) a), ?_, fun t => ?_⟩
      · exact Submodule.fg_of_fg_map_injective _ hactinj
          (Submodule.FG.of_le hU (Submodule.map_comap_le _ _))
      · rw [Submodule.mem_comap, actD_apply, ← mul_smul]; exact hyU t
    · have hf : 1 - x * a ∈ F := by simpa [neg_sub] using F.neg_mem hx
      obtain ⟨y, u, hu⟩ := hsr a (1 - x * a) x (by abel)
      have hg : (↑u⁻¹ * y) * (1 - x * a) ∈ F := F.mul_mem_left _ hf
      obtain ⟨U, hU, hgU⟩ := hg
      set φ := actD (A ⧸ K) (↑u⁻¹ * a) with hφ
      have hφU : ∀ t, t - φ t ∈ U := by
        intro t
        have hua : (↑u⁻¹ : A) * a = 1 - (↑u⁻¹ * y) * (1 - x * a) := by
          have : a = ↑u - y * (1 - x * a) := by rw [hu]; abel
          conv_lhs => rw [this]
          rw [mul_sub, Units.inv_mul, mul_assoc]
        rw [hφ, actD_apply, hua, sub_smul, one_smul, sub_sub_cancel]
        exact hgU t
      have hφinj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro t ht
        rw [hφ, actD_apply, mul_smul] at ht
        have : (↑u : A) • (↑u⁻¹ : A) • a • t = a • t := by
          rw [← mul_smul, Units.mul_inv, one_smul]
        rw [ht, smul_zero] at this
        exact hTinj t this.symm
      obtain ⟨t, ht⟩ := surjective_of_injective_of_fg φ U hU hφU hφinj
        ((↑u⁻¹ : A) • Submodule.Quotient.mk 1)
      apply hTns t
      have := congrArg (fun z => (↑u : A) • z) ht
      simp only [hφ, actD_apply, ← mul_smul, ← mul_assoc, Units.mul_inv, one_mul,
        one_smul] at this
      exact this
  -- a minimal left ideal over `I` lies in `F`
  have hItop : I ≠ ⊤ := fun h => hIns 0 (h ▸ Submodule.mem_top)
  obtain ⟨L, hIL, hLne, hLmin⟩ := hsa I hItop
  have hLF : L ≤ F := by
    intro ℓ hℓ
    by_cases hex : ∃ ℓ₀ ∈ L, ∃ t₀ : A ⧸ K, ℓ₀ • t₀ ≠ 0
    swap
    · push Not at hex
      exact ⟨⊥, Submodule.fg_bot, fun t => by rw [hex ℓ hℓ t]; exact Submodule.zero_mem _⟩
    obtain ⟨ℓ₀, hℓ₀, t₀, hne⟩ := hex
    set φ : L →ₗ[A] A ⧸ K := (LinearMap.toSpanSingleton A (A ⧸ K) t₀).domRestrict L with hφ
    have hφapp : ∀ m : L, φ m = (m : A) • t₀ := fun m => rfl
    have hker : ∀ m : L, φ m = 0 → (m : A) ∈ I := by
      set J₀ : Ideal A := L ⊓ LinearMap.ker (LinearMap.toSpanSingleton A (A ⧸ K) t₀)
      have hIJ : I ≤ J₀ := fun i hi => ⟨hIL hi, by
        simp [LinearMap.toSpanSingleton_apply, hTI i hi]⟩
      rcases hLmin J₀ hIJ inf_le_left with h | h
      · intro m hm
        rw [← h]
        exact ⟨m.property, LinearMap.mem_ker.mpr hm⟩
      · exfalso
        have : ℓ₀ ∈ J₀ := h ▸ hℓ₀
        exact hne (by simpa [LinearMap.toSpanSingleton_apply] using this.2)
    have hsurj : Function.Surjective φ := by
      rw [← LinearMap.range_eq_top]
      refine (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range φ)).resolve_left ?_
      intro hb
      apply hne
      have : φ ⟨ℓ₀, hℓ₀⟩ ∈ LinearMap.range φ := LinearMap.mem_range_self _ _
      rw [hb, Submodule.mem_bot] at this
      exact this
    refine ⟨Submodule.span (Module.End A (A ⧸ K)) {ℓ • t₀}, Submodule.fg_span_singleton _,
      fun t => ?_⟩
    set ψ : L →ₗ[A] A ⧸ K := (LinearMap.toSpanSingleton A (A ⧸ K) t).domRestrict L with hψ
    have hle : LinearMap.ker φ ≤ LinearMap.ker ψ := by
      intro m hm
      rw [LinearMap.mem_ker] at hm ⊢
      exact hTI _ (hker m hm) t
    set d : Module.End A (A ⧸ K) :=
      ((LinearMap.ker φ).liftQ ψ hle).comp (φ.quotKerEquivOfSurjective hsurj).symm.toLinearMap
    have hd : d (ℓ • t₀) = ℓ • t := by
      have : ℓ • t₀ = φ ⟨ℓ, hℓ⟩ := rfl
      rw [this]
      simp only [d, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
      rfl
    rw [← hd, ← Module.End.smul_def]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  exact (hLne (le_antisymm (hLF.trans (hImax.2 hF𝒮 hIF)) hIL)).elim

end T101046

open T101046 MulOpposite

variable {R : Type u} [Ring R]

/-- **T_101046** (DaRT side codes `3 ∧ 0 ⟹ 2`): *right semi-Artinian ∧ stable range 1 ⟹ left
co-Hopfian*. -/
@[dart_ring_theorem]
theorem T_101046 : P_177.right R ∧ P_27 R → P_83.left R := by
  rintro ⟨hsa, hsr⟩ x hx
  have hsr' : P_27 Rᵐᵒᵖ := (P_27.symmetric_iff R).mp hsr
  have := isUnit_of_P_177_left (A := Rᵐᵒᵖ) hsa hsr' (a := op x) fun y hy => by
    have h1 : y.unop * x = 0 := by simpa using congrArg unop hy
    simpa using congrArg op (hx _ h1)
  simpa using this.unop

/-- The mirror of `T_101046` (the same DaRT row read in `Rᵐᵒᵖ`): *left semi-Artinian ∧ stable
range 1 ⟹ right co-Hopfian*. -/
theorem T_101046_right : P_177.left R ∧ P_27 R → P_83.right R := by
  rintro ⟨hsa, hsr⟩ x hx
  have := isUnit_of_P_177_left hsa hsr (a := x.unop) fun y hy => by
    have h1 : op y * x = 0 := by
      have := congrArg op hy
      simpa using this
    simpa using congrArg unop (hx _ h1)
  simpa using this.op

end DartLean
