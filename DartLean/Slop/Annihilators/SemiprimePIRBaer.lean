module

public import DartLean.Slop.Injectivity.ChattersKhuri
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.Injectivity.PInjective
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

/-! # A semiprime left principal ideal ring that is right Noetherian is Baer, cononsingular and CS

Let `B` be a semiprime ring in which every left ideal is principal (`IsPrincipalIdealRing B`) and
which is right Noetherian (`IsNoetherianRing Bᵐᵒᵖ`).  Then

* `B` is **Baer** (`P_7_of_semiprime`): every left annihilator is `B e` for an idempotent `e`.
  This is A. W. Goldie, *Non-commutative principal ideal rings*, Arch. Math. 13 (1962) 213–221,
  **Lemma 1.2** (there for right ideals of a right principal ideal ring), read in the mirror;
* `B` is **left cononsingular** (`isLeftCononsingular_of_semiprime`): a left ideal `B a` with
  `r(a) = 0` is essential;
* hence `B` is **left CS** (`isCSRing_of_semiprime`), by Chatters–Khuri
  (`ChattersKhuri.isCSRing_of_P_7_of_isLeftCononsingular`).

## Goldie's Lemma 1.2, mirrored

*Maximal annihilators* (`exists_isCompl_of_maximal`).  Let `M` be maximal among the proper left
annihilators.  `M` is not essential (left nonsingularity), so it has a nonzero complement `U`;
semiprimeness gives `0 ≠ u ∈ U` with `M u = 0`, and maximality gives `M = l(u)`.  Since
`B u ⊆ U` meets `l(u)` trivially, `l(u) ⊕ B u` is essential (`isEssential_of_disjoint`, a uniform
dimension count: right multiplication by `u` embeds `B u ⊕ V` into `B u`); write it `B c`.  Then
`c` is regular (`B c` contains a regular element by Goldie's theorem, so `r(c) = 0`, and right
Goldie upgrades this), and from `c = m + a u`, `u = y c` one reads off `u = y a u`, so
`B = B (y a) ⊕ l(u)` (`exists_isCompl_of_disjoint`).

*All annihilators* (`P_7_of_semiprime`).  Every proper left annihilator lies in a maximal one
`B e`, so every right annihilator `≠ 0` contains the nonzero idempotent `1 - e`.  For a left
annihilator `L` choose an idempotent `h ∈ r(L)` with `B h` maximal; if some `t ∈ r(L)` had
`h t ≠ t`, an idempotent `g ≠ 0` in `r(L) ∩ r(h)` would give the idempotent `k = h + g - g h ∈ r(L)`
with `B h ⊊ B k`.  So `r(L) = h B` and `L = l(r(L)) = B (1 - h)`.
-/

namespace DartLean

namespace SemiprimePIRBaer

universe u

open _root_.Ideal

variable {B : Type u} [Ring B]

/-! ### Independent chains along a map injective on a submodule -/

theorem hasIndepChain_map_of_disjoint {M N : Type*} [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] (f : M →ₗ[B] N) :
    ∀ {m : ℕ} {A : Submodule B M}, Disjoint (LinearMap.ker f) A → HasIndepChain m A →
      HasIndepChain m (A.map f) := by
  intro m
  induction m with
  | zero => intros; trivial
  | succ m ih =>
    rintro A hker ⟨V, W, hV0, hVA, hWA, hd, hW⟩
    refine ⟨V.map f, W.map f, ?_, Submodule.map_mono hVA, Submodule.map_mono hWA, ?_,
      ih (hker.mono_right hWA) hW⟩
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
      refine (Submodule.ne_bot_iff _).mpr ⟨f v, Submodule.mem_map_of_mem hv, fun h => hv0 ?_⟩
      exact (Submodule.disjoint_def.mp hker) v h (hVA hv)
    · rw [Submodule.disjoint_def]
      rintro y ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
      have hk : w - v ∈ LinearMap.ker f := by simp [hvw]
      have h0 : w - v = 0 :=
        (Submodule.disjoint_def.mp hker) _ hk (sub_mem (hWA hw) (hVA hv))
      have hv0 : v = 0 := (Submodule.disjoint_def.mp hd) v hv
        (by rwa [sub_eq_zero.mp h0] at hw)
      simp [hv0]

/-- **Essentiality of `l(u) ⊕ B u`** in a left Noetherian ring, when `B u` meets `l(u)`
trivially: right multiplication by `u` would otherwise embed `B u ⊕ V` into `B u` for some
`V ≠ 0`, producing arbitrarily long independent chains in `B u`. -/
theorem isEssential_of_disjoint [IsNoetherianRing B] {u : B}
    (hdisj : Disjoint (leftAnnihilator ({u} : Set B)) (span {u})) :
    IsEssential (leftAnnihilator ({u} : Set B) ⊔ span {u}) := by
  intro V hV hcon
  set ρ := LinearMap.mulRight B u with hρ
  have hker : LinearMap.ker ρ = leftAnnihilator ({u} : Set B) := by ext y; simp [ρ]
  have hS : span {u} = LinearMap.range ρ := (range_mulRight u).symm
  have hdisjS : Disjoint (LinearMap.ker ρ) (span {u}) := hker ▸ hdisj
  -- `V ∩ (l(u) ⊕ B u) = 0`
  have hVS : ∀ v ∈ V, ∀ s ∈ span {u}, ρ v = ρ s → v = 0 := by
    intro v hv s hs hvs
    have hk : v - s ∈ leftAnnihilator ({u} : Set B) := by
      rw [← hker]; simp [hvs]
    have : v ∈ (leftAnnihilator ({u} : Set B) ⊔ span {u}) ⊓ V := by
      refine ⟨?_, hv⟩
      have : v = (v - s) + s := by abel
      rw [this]
      exact Submodule.add_mem_sup hk hs
    rwa [hcon, Submodule.mem_bot] at this
  have key : ∀ n, HasIndepChain n (span {u} : Ideal B) := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih =>
      refine ⟨Submodule.map ρ V, Submodule.map ρ (span {u} : Ideal B), ?_, ?_, ?_, ?_,
        hasIndepChain_map_of_disjoint ρ hdisjS ih⟩
      · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
        refine (Submodule.ne_bot_iff _).mpr ⟨ρ v, Submodule.mem_map_of_mem hv, fun h => hv0 ?_⟩
        exact hVS v hv 0 (zero_mem _) (by rw [h, map_zero])
      · rw [hS]; exact LinearMap.map_le_range
      · rw [hS]; exact LinearMap.map_le_range
      · rw [Submodule.disjoint_def]
        rintro y ⟨v, hv, rfl⟩ ⟨s, hs, hsv⟩
        rw [hVS v hv s hs hsv.symm, map_zero]
  have hwf : WellFoundedGT (Submodule B B) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  have hdim : HasFiniteUniformDimension B B := hasFiniteUniformDimension_of_wellFoundedGT hwf
  have := (hasIndepChain_le_udim ((key ((udim B B).toNat + 1)).mono le_top)).trans
    (udim_eq_toNat hdim).le
  norm_cast at this
  omega

section Semiprime

variable (hsemi : ∀ a : B, (∀ r : B, a * r * a = 0) → a = 0)
include hsemi

omit hsemi in
theorem semiprime_op (hsemi : ∀ a : B, (∀ r : B, a * r * a = 0) → a = 0) :
    ∀ a : Bᵐᵒᵖ, (∀ r : Bᵐᵒᵖ, a * r * a = 0) → a = 0 := by
  intro a ha
  refine MulOpposite.unop_injective (hsemi a.unop fun r => ?_)
  have := congrArg MulOpposite.unop (ha (MulOpposite.op r))
  simpa [mul_assoc] using this

/-- **Right Goldie**: in a semiprime right Noetherian ring an element with zero right annihilator
has zero left annihilator (Lam (11.14)(a), on `Bᵐᵒᵖ`). -/
theorem mul_eq_zero_of_rightAnn [IsNoetherianRing Bᵐᵒᵖ] {c : B} (hc : ∀ x, c * x = 0 → x = 0) :
    ∀ x, x * c = 0 → x = 0 := by
  have hsemi' := semiprime_op hsemi
  have hwf : WellFoundedGT (Submodule Bᵐᵒᵖ Bᵐᵒᵖ) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  have hreg := Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot
    (hasFiniteUniformDimension_of_wellFoundedGT hwf)
    (Goldie.isLeftNonsingular_of_semiprime hsemi' inferInstance) (a := MulOpposite.op c)
    fun x hx => MulOpposite.unop_injective (hc x.unop (by
      simpa using congrArg MulOpposite.unop hx))
  intro x hx
  refine MulOpposite.op_injective (hreg.1 (MulOpposite.op x) ?_)
  · simpa using congrArg MulOpposite.op hx

/-- An element generating an essential left ideal has zero left annihilator (Goldie, Lemma 1.1,
using both chain conditions). -/
theorem mul_eq_zero_of_isEssential [IsNoetherianRing B] [IsNoetherianRing Bᵐᵒᵖ] {c : B}
    (hc : IsEssential (span {c} : Ideal B)) : ∀ x, x * c = 0 → x = 0 := by
  obtain ⟨d, hd, hdreg⟩ :=
    Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsemi inferInstance hc
  obtain ⟨y, rfl⟩ := mem_span_singleton'.mp hd
  refine mul_eq_zero_of_rightAnn hsemi fun x hx => ?_
  exact hdreg.1 x (by rw [mul_assoc, hx, mul_zero])

/-- **The core of Goldie's Lemma 1.2** (mirrored): if `B u` meets `l(u)` trivially, then `l(u)`
is a direct summand. -/
theorem exists_isCompl_of_disjoint [IsPrincipalIdealRing B] [IsNoetherianRing Bᵐᵒᵖ] {u : B}
    (hdisj : Disjoint (leftAnnihilator ({u} : Set B)) (span {u})) :
    ∃ N : Ideal B, IsCompl (leftAnnihilator ({u} : Set B)) N := by
  obtain ⟨c, hc⟩ : ∃ c, leftAnnihilator ({u} : Set B) ⊔ span {u} = span {c} :=
    (IsPrincipalIdealRing.principal _).principal
  have hlc : ∀ x, x * c = 0 → x = 0 :=
    mul_eq_zero_of_isEssential hsemi (hc ▸ isEssential_of_disjoint hdisj)
  obtain ⟨m, hm, a, rfl⟩ : ∃ m, m * u = 0 ∧ ∃ a, c = m + a * u := by
    have : c ∈ leftAnnihilator ({u} : Set B) ⊔ span {u} := hc ▸ mem_span_singleton_self c
    obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.mp this
    obtain ⟨a, rfl⟩ := mem_span_singleton'.mp hw
    exact ⟨m, mem_leftAnnihilator_singleton.mp hm, a, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y * (m + a * u) = u := by
    have : u ∈ span {m + a * u} := hc ▸ Submodule.mem_sup_right (mem_span_singleton_self u)
    exact mem_span_singleton'.mp this
  -- `u - y a u = y m` lies in `l(u) ∩ B u`
  have hyau : y * a * u = u := by
    have h1 : u - y * a * u ∈ leftAnnihilator ({u} : Set B) := by
      have e : u - y * a * u = y * m := by nth_rewrite 1 [← hy]; noncomm_ring
      rw [e, mem_leftAnnihilator_singleton, mul_assoc, hm, mul_zero]
    have h2 : u - y * a * u ∈ span {u} :=
      mem_span_singleton'.mpr ⟨1 - y * a, by noncomm_ring⟩
    exact (sub_eq_zero.mp ((Submodule.disjoint_def.mp hdisj) _ h1 h2)).symm
  refine ⟨span {y * a}, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro b hb hb'
    obtain ⟨w, rfl⟩ := mem_span_singleton'.mp hb'
    have h1 : w * u = 0 := by
      have := mem_leftAnnihilator_singleton.mp hb
      rwa [mul_assoc, hyau] at this
    have h2 : w * y = 0 := hlc _ (by rw [mul_assoc, hy, h1])
    rw [← mul_assoc, h2, zero_mul]
  · rw [codisjoint_iff, eq_top_iff]
    intro b _
    have e : b = b * (1 - y * a) + b * (y * a) := by noncomm_ring
    rw [e]
    refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_left _ b (mem_span_singleton_self _))
    rw [mem_leftAnnihilator_singleton, mul_assoc, sub_mul, one_mul, hyau, sub_self, mul_zero]

/-- **Goldie, Lemma 1.2, maximal case** (mirrored): a left annihilator maximal among the proper
ones is a direct summand. -/
theorem exists_isCompl_of_maximal [IsPrincipalIdealRing B] [IsNoetherianRing Bᵐᵒᵖ] (X : Set B)
    (hne : leftAnnihilator X ≠ ⊤)
    (hmax : ∀ Y : Set B, leftAnnihilator Y ≠ ⊤ → leftAnnihilator X ≤ leftAnnihilator Y →
      leftAnnihilator Y = leftAnnihilator X) :
    ∃ N : Ideal B, IsCompl (leftAnnihilator X) N := by
  set M := leftAnnihilator X with hMdef
  set T : Set B := (rightAnnihilator (M : Set B) : Set B) with hTdef
  have hMT : leftAnnihilator T = M := by
    refine le_antisymm (fun b hb x hx => hb x fun m hm => hm x hx) fun b hb t ht => ht b hb
  have hwf : WellFoundedGT (Submodule B B) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  have hns : IsLeftNonsingular B := Goldie.isLeftNonsingular_of_semiprime hsemi inferInstance
  -- `M` is not essential
  have hMess : ¬ IsEssential M := by
    intro hess
    apply hne
    rw [← hMT, eq_top_iff]
    intro b _ t ht
    have : t = 0 := hns t (hess.mono fun m hm => mem_leftAnnihilator_singleton.mpr (ht m hm))
    rw [this, mul_zero]
  obtain ⟨U, hMU, hMUess⟩ := exists_disjoint_sup_essential M
  have hU : U ≠ ⊥ := by
    rintro rfl
    exact hMess (by simpa using hMUess)
  -- some `0 ≠ u ∈ U` with `M u = 0`
  obtain ⟨u, huU, hu0, huT⟩ : ∃ u ∈ U, u ≠ 0 ∧ u ∈ T := by
    by_contra hcon
    push Not at hcon
    apply hU
    rw [eq_bot_iff]
    intro w hw
    have htw : ∀ t ∈ T, ∀ w ∈ U, t * w = 0 := by
      intro t ht w hw
      by_contra h
      exact hcon (t * w) (Ideal.mul_mem_left U t hw) h (fun m hm => by
        rw [← mul_assoc, ht m hm, zero_mul])
    have hwt : ∀ t ∈ T, w * t = 0 := by
      intro t ht
      refine hsemi _ fun r => ?_
      have : t * r * w = 0 := htw (t * r) (fun m hm => by rw [← mul_assoc, ht m hm, zero_mul]) w hw
      calc w * t * r * (w * t) = w * (t * r * w) * t := by noncomm_ring
        _ = 0 := by rw [this, mul_zero, zero_mul]
    have hwM : w ∈ M := hMT ▸ fun t ht => hwt t ht
    exact (Submodule.disjoint_def.mp hMU) w hwM hw
  -- maximality: `M = l(u)`
  have hMu : leftAnnihilator ({u} : Set B) = M := by
    refine hmax {u} ?_ fun m hm => mem_leftAnnihilator_singleton.mpr (huT m hm)
    intro htop
    apply hu0
    have : (1 : B) ∈ leftAnnihilator ({u} : Set B) := htop ▸ Submodule.mem_top
    simpa using this
  have hdisj : Disjoint (leftAnnihilator ({u} : Set B)) (span {u}) := by
    rw [hMu]
    exact hMU.mono_right ((span_singleton_le_iff_mem U).mpr huU)
  rw [← hMu]
  exact exists_isCompl_of_disjoint hsemi hdisj

/-- Every proper left annihilator lies in a direct summand `B e ≠ B` whose complementary
idempotent `1 - e ≠ 0` annihilates it on the right. -/
theorem exists_idempotent_of_ne_top [IsPrincipalIdealRing B] [IsNoetherianRing Bᵐᵒᵖ] (Y : Set B)
    (hne : leftAnnihilator Y ≠ ⊤) :
    ∃ f : B, IsIdempotentElem f ∧ f ≠ 0 ∧ ∀ b ∈ leftAnnihilator Y, b * f = 0 := by
  have hwf : WellFoundedGT (Submodule B B) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  obtain ⟨M, ⟨X, hX, hXtop, hYX⟩, hMmax⟩ := (wellFounded_gt (α := Ideal B)).has_min
    {M : Ideal B | ∃ X : Set B, M = leftAnnihilator X ∧ M ≠ ⊤ ∧ leftAnnihilator Y ≤ M}
    ⟨_, Y, rfl, hne, le_rfl⟩
  subst hX
  have hmax : ∀ Z : Set B, leftAnnihilator Z ≠ ⊤ → leftAnnihilator X ≤ leftAnnihilator Z →
      leftAnnihilator Z = leftAnnihilator X := by
    intro Z hZ hXZ
    by_contra h
    exact hMmax _ ⟨Z, rfl, hZ, hYX.trans hXZ⟩ (lt_of_le_of_ne hXZ (Ne.symm h))
  obtain ⟨e, he, hXe⟩ :=
    (P7.isCompl_iff_eq_span _).mp (exists_isCompl_of_maximal hsemi X hXtop hmax)
  refine ⟨1 - e, he.one_sub, fun h => hXtop ?_, fun b hb => ?_⟩
  · rw [hXe, show e = 1 from (sub_eq_zero.mp h).symm, span_singleton_one]
  · obtain ⟨r, hr⟩ := mem_span_singleton'.mp (hXe ▸ hYX hb)
    rw [← hr, mul_sub, mul_one, mul_assoc, he.eq, sub_self]

/-- **Goldie, Lemma 1.2** (mirrored): a semiprime left principal ideal ring that is right
Noetherian is **Baer**: every left annihilator is a direct summand. -/
theorem P_7_of_semiprime [IsPrincipalIdealRing B] [IsNoetherianRing Bᵐᵒᵖ] : P_7 B := by
  intro X
  set L := leftAnnihilator X with hLdef
  have hwf : WellFoundedGT (Submodule B B) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  obtain ⟨_, ⟨h, hh, hhL, rfl⟩, hmax⟩ := (wellFounded_gt (α := Ideal B)).has_min
    {J : Ideal B | ∃ h : B, IsIdempotentElem h ∧ (∀ l ∈ L, l * h = 0) ∧ J = span {h}}
    ⟨_, 0, IsIdempotentElem.zero, fun l _ => mul_zero l, rfl⟩
  -- every `t ∈ r(L)` satisfies `h t = t`
  have hfix : ∀ t : B, (∀ l ∈ L, l * t = 0) → h * t = t := by
    intro t ht
    by_contra hne
    set Y : Set B := {y | (∀ l ∈ L, l * y = 0) ∧ h * y = 0} with hYdef
    have hY : leftAnnihilator Y ≠ ⊤ := by
      intro htop
      apply hne
      have hmem : t - h * t ∈ Y := ⟨fun l hl => by
        rw [mul_sub, ht l hl, ← mul_assoc, hhL l hl, zero_mul, sub_zero], by
        rw [mul_sub, ← mul_assoc, hh.eq, sub_self]⟩
      have : (1 : B) ∈ leftAnnihilator Y := htop ▸ Submodule.mem_top
      have := this _ hmem
      rw [one_mul, sub_eq_zero] at this
      exact this.symm
    obtain ⟨g, hg, hg0, hgY⟩ := exists_idempotent_of_ne_top hsemi Y hY
    have hLg : ∀ l ∈ L, l * g = 0 := fun l hl => hgY l fun y hy => hy.1 l hl
    have hhg : h * g = 0 := hgY h fun y hy => hy.2
    set k := h + g - g * h with hk
    have hkk : IsIdempotentElem k := by
      unfold IsIdempotentElem
      have e : k * k = h * h + h * g - h * g * h + g * h + g * g - g * g * h - g * h * h
          - g * h * g + g * h * g * h := by rw [hk]; noncomm_ring
      rw [e, hh.eq, hg.eq, hhg]
      have : g * h * g = 0 := by rw [mul_assoc, hhg, mul_zero]
      rw [this, hk, mul_assoc g h h, hh.eq]
      noncomm_ring
    have hkL : ∀ l ∈ L, l * k = 0 := by
      intro l hl
      rw [hk, mul_sub, mul_add, hhL l hl, hLg l hl, ← mul_assoc, hLg l hl, zero_mul]
      simp
    have hhk : h * k = h := by
      rw [hk, mul_sub, mul_add, hh.eq, hhg, ← mul_assoc, hhg, zero_mul]; simp
    have hgk : g * k = g := by
      rw [hk, mul_sub, mul_add, hg.eq, ← mul_assoc, hg.eq]; simp
    refine hmax (span {k}) ⟨k, hkk, hkL, rfl⟩ (lt_of_le_of_ne ?_ fun heq => ?_)
    · exact (span_singleton_le_iff_mem _).mpr (mem_span_singleton'.mpr ⟨h, hhk⟩)
    · have : g ∈ span {h} := heq ▸ mem_span_singleton'.mpr ⟨g, hgk⟩
      obtain ⟨x, hx⟩ := mem_span_singleton'.mp this
      apply hg0
      have hgh : g * h = g := by rw [← hx, mul_assoc, hh.eq]
      calc g = g * g := hg.eq.symm
        _ = g * h * g := by rw [hgh]
        _ = 0 := by rw [mul_assoc, hhg, mul_zero]
  -- `L = l(h) = B (1 - h)`
  have hLh : L = span {1 - h} := by
    apply le_antisymm
    · intro b hb
      exact mem_span_singleton'.mpr ⟨b, by rw [mul_sub, mul_one, hhL b hb, sub_zero]⟩
    · rw [span_singleton_le_iff_mem, hLdef]
      intro x hx
      have hhx := hfix x fun l hl => hl x hx
      rw [← hhx, ← mul_assoc, sub_mul, one_mul, hh.eq, sub_self, zero_mul]
  exact ⟨span {h}, by rw [hLh]; simpa using (IsIdempotentElem.isCompl_span_singleton_one_sub hh).symm⟩

/-- A semiprime two-sided Noetherian left principal ideal ring is **left cononsingular**: if
`B a` has zero right annihilator then `a` is regular, so `B a` is essential. -/
theorem isLeftCononsingular_of_semiprime [IsPrincipalIdealRing B] [IsNoetherianRing Bᵐᵒᵖ] :
    ChattersKhuri.IsLeftCononsingular B := by
  intro L hL
  obtain ⟨a, rfl⟩ : ∃ a, L = span {a} := (IsPrincipalIdealRing.principal L).principal
  have hra : ∀ x, a * x = 0 → x = 0 := fun x hx => hL x fun y hy => by
    obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hy
    rw [mul_assoc, hx, mul_zero]
  have hwf : WellFoundedGT (Submodule B B) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  have h := Goldie.isEssential_range_mulRight (hasFiniteUniformDimension_of_wellFoundedGT hwf)
    (mul_eq_zero_of_rightAnn hsemi hra)
  rwa [range_mulRight] at h

/-- **A semiprime left principal ideal ring that is right Noetherian is left CS** (Baer + left
cononsingular, Chatters–Khuri). -/
theorem isCSRing_of_semiprime [IsPrincipalIdealRing B] [IsNoetherianRing Bᵐᵒᵖ] : IsCSRing B :=
  ChattersKhuri.isCSRing_of_P_7_of_isLeftCononsingular (P_7_of_semiprime hsemi)
    (isLeftCononsingular_of_semiprime hsemi)

end Semiprime

end SemiprimePIRBaer

end DartLean
