module

public import DartLean.Slop.Localization.OreStructureTheorems
public import DartLean.Slop.FPF.FPFRegularSelfInjective
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingTheorems.T_256

@[expose] public section

/-! # Noetherian FPF rings: `C(N) ⊆ C(0)`, the Ore condition, and the Kasch case

T. G. Faticoni, *FPF rings I: The Noetherian case*, Comm. Algebra **13** (1985), no. 10,
2119–2136, §1 (Lemmas 1.1–1.5, Theorem 1.6(a)), and Small's theorem (McConnell–Robson 4.1.4;
Chatters–Hajarnavis Thm 2.3).  Everything is left-handed (`P_79.left`: f.g. faithful **left**
modules generate); the right-handed halves are the same statements for `Rᵐᵒᵖ`.

Let `R` be left FPF and Noetherian on both sides, `N` its largest nilpotent ideal
(`PIRJohnson.exists_largest_nilpotent`), and `C(N)` the elements regular modulo `N`
(`NilRank.IsRegMod`).  Faticoni's Lemma 1.4(b), mirrored, is the heart of the file:

* `exists_mul_ne_zero_mem` — `ℓ(N)` is an essential **right** ideal (Faticoni 1.1(b), mirrored).
* `isEssential_of_mem` — `N ⊆ Z_l(R)` (Faticoni 1.2(a), mirrored): a complement `C` of `ℓ(N)`
  contains no nonzero ideal, so `R ⧸ C` is faithful, hence (FPF) `1 ∈ R r(C)`; and
  `r(C) N ⊆ r(ℓ(N) ⊕ C) ⊆ Z_l`.
* `mem_of_isEssential` — `Z_l(R) ⊆ N` (Mewborn–Winton: `Z_l` is nilpotent).
* `isEssential_lAnn` — `ℓ(N)` is an essential **left** ideal (`N = ∑ zᵢ R`, finitely many
  `ℓ(zᵢ)` essential).
* `eq_zero_of_mul_eq_zero` — **`c ∈ C(N)`, `x c = 0` ⟹ `x = 0`.**  The set
  `Z = {y ∈ ℓ(N) | y c = 0 for some c ∈ C(N)}` is a left ideal closed under right multiplication
  (right Ore condition modulo `N`); with a complement `M'` of `Z` inside `ℓ(N)` one gets
  `r(M') = N`, and FPF on `R ⧸ Z ⊕ R ⧸ M'` writes `1 = a + n` with `Z a = 0`, `n ∈ N`, so `a` is
  a unit and `Z = 0` (Faticoni 1.5, mirrored).  Then `t x ∈ Z` for every `t x ∈ ℓ(N)`.
* `exists_regMod_reg` — **`C(N) ⊆ C(0)`** for a Noetherian ring that is FPF on both sides.
* `P_94_left_right` — **Noetherian FPF ⟹ Ore on both sides** (Small's theorem,
  `PIROre.P_94_left_of_regMod`).
* `isUnit_of_mem_nonZeroDivisors_of_kasch` — in a left Kasch left Noetherian ring every regular
  element is a unit.
* `isArtinianRing_of_forall_isUnit` — if every regular element is a unit and `C(N) ⊆ C(0)`, then
  `R ⧸ N` is semisimple (Goldie), so `R` is semiprimary, hence Artinian (Hopkins–Levitzki).
* `P_19_of_kasch` — **Noetherian FPF + left Kasch ⟹ QF** (with `T_256`: Artinian + FPF ⟹ QF).
-/

namespace DartLean

namespace FPFNoeth

universe u

open MulOpposite NilRank

variable {R : Type u} [Ring R]

/-! ### Generic lemmas -/

/-- In a ring that is semiprime modulo `N`, every nilpotent two-sided ideal lies in `N`. -/
theorem le_of_pow_eq_bot {N : Ideal R} (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N)
    (T : Ideal R) [T.IsTwoSided] {j : ℕ} (hj : T ^ j = ⊥) : T ≤ N := by
  have key : ∀ m : ℕ, T ^ (m + 1) ≤ N → T ≤ N := by
    intro m
    induction m with
    | zero => intro h; rwa [zero_add, Submodule.pow_one] at h
    | succ m ih =>
      intro h
      refine ih fun x hx => hsemi x fun r => h ?_
      have hxr : x * r ∈ T ^ (m + 1) := Ideal.mul_mem_right r _ hx
      have : x * r * x ∈ T ^ (m + 1) * T ^ (m + 1) := Submodule.mul_mem_mul hxr hx
      rw [← Ideal.IsTwoSided.pow_add] at this
      exact Ideal.pow_le_pow_right (by omega) this
  cases j with
  | zero =>
    intro x _
    have h1 : (1 : R) ∈ (⊥ : Ideal R) := by rw [← hj, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    have h10 : (1 : R) = 0 := (Submodule.mem_bot R).mp h1
    have : x = 0 := by simpa using congrArg (x * ·) h10
    rw [this]; exact N.zero_mem
  | succ j => exact key j (by rw [hj]; exact bot_le)

/-- Elements of an ideal with `N ^ K = ⊥` are nilpotent. -/
theorem isNilpotent_of_mem {N : Ideal R} [N.IsTwoSided] {K : ℕ} (hK : N ^ K = ⊥) {n : R}
    (hn : n ∈ N) : IsNilpotent n := by
  refine ⟨K, ?_⟩
  have : ∀ k, n ^ k ∈ N ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih => rw [pow_succ, Submodule.pow_succ]; exact Submodule.mul_mem_mul ih hn
  have h := this K
  rwa [hK, Submodule.mem_bot R] at h

/-- `1 - n` is a unit for `n` in a nilpotent ideal. -/
theorem isUnit_one_sub_of_mem {N : Ideal R} [N.IsTwoSided] {K : ℕ} (hK : N ^ K = ⊥) {n : R}
    (hn : n ∈ N) : IsUnit (1 - n) :=
  (isNilpotent_of_mem hK hn).isUnit_one_sub

/-! ### `ℓ(N)` is an essential right ideal -/

/-- **Faticoni 1.1(b), mirrored**: for a nilpotent ideal `N`, `ℓ(N)` is an essential right ideal:
every `y ≠ 0` has `y t ≠ 0` with `y t N = 0`. -/
theorem exists_mul_ne_zero_mem {N : Ideal R} [N.IsTwoSided] {K : ℕ} (hK : N ^ K = ⊥) {y : R}
    (hy : y ≠ 0) : ∃ t, y * t ≠ 0 ∧ ∀ n ∈ N, y * t * n = 0 := by
  classical
  have hex : ∃ j, ∀ t ∈ N ^ j, y * t = 0 :=
    ⟨K, fun t ht => by rw [hK, Submodule.mem_bot R] at ht; simp [ht]⟩
  have hj : ∀ t ∈ N ^ Nat.find hex, y * t = 0 := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := by
    intro h0
    have := hj 1 (by rw [h0, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    exact hy (by simpa using this)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hmin := Nat.find_min hex (show i < Nat.find hex by omega)
  obtain ⟨t, ht, hyt⟩ := not_forall₂.mp hmin
  refine ⟨t, hyt, fun n hn => ?_⟩
  rw [mul_assoc]
  exact hj _ (by rw [hi, Submodule.pow_succ]; exact Submodule.mul_mem_mul ht hn)

/-! ### The singular ideal and `N` -/

/-- Elementwise form of an essential left ideal. -/
theorem exists_mul_mem_of_isEssential {L : Ideal R} (hL : IsEssential L) {y : R} (hy : y ≠ 0) :
    ∃ t, t * y ≠ 0 ∧ t * y ∈ L :=
  exists_smul_mem_of_isEssentialIn (isEssentialIn_top_iff.mpr hL) Submodule.mem_top hy

/-- `ℓ(N)` is closed under right multiplication. -/
theorem mul_mem_lAnn {N : Ideal R} [N.IsTwoSided] {y : R} (hy : y ∈ leftAnnihilator (N : Set R))
    (s : R) : y * s ∈ leftAnnihilator (N : Set R) := fun n hn => by
  rw [mul_assoc]; exact hy _ (N.mul_mem_left s hn)

/-- **Faticoni 1.2(a), mirrored**: in a left FPF ring every element of a nilpotent ideal `N` is
left singular.  A complement `C` of the essential right ideal `ℓ(N)` contains no nonzero ideal,
so `R ⧸ C` is faithful and `1 = ∑ sᵢ zᵢ` with `C zᵢ = 0`; each `zᵢ x` is killed by the
essential left ideal `ℓ(N) ⊕ C`. -/
theorem isEssential_of_mem (hfpf : P_79.left R) {N : Ideal R} [N.IsTwoSided] {K : ℕ}
    (hK : N ^ K = ⊥) {x : R} (hx : x ∈ N) : IsEssential (leftAnnihilator {x}) := by
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential (leftAnnihilator (N : Set R))
  have hfaith : ∀ a : R, (∀ s, a * s ∈ C) → (∀ s, a * s ∈ C) → a = 0 := by
    intro a ha _
    by_contra ha0
    obtain ⟨t, hat, hatN⟩ := exists_mul_ne_zero_mem hK ha0
    exact hat ((Submodule.disjoint_def.mp hdisj) _ hatN (ha t))
  obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hfpf C C hfaith
  have hsing : ∀ z : R, (∀ l ∈ C, l * z = 0) → z * x ∈ singularSubmodule R R := by
    intro z hz
    refine mem_singularSubmodule_self.mpr (IsEssential.mono (fun e he => ?_) hess)
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp he
    rw [mem_leftAnnihilator_singleton, add_mul, ← mul_assoc, ← mul_assoc, hz c hc, zero_mul,
      add_zero]
    exact mul_mem_lAnn ha z x hx
  have hx' : x = ∑ i, (s₁ i * (z₁ i * x) + s₂ i * (z₂ i * x)) := by
    simp only [← mul_assoc, ← add_mul, ← Finset.sum_mul, hsum, one_mul]
  rw [← mem_singularSubmodule_self, hx']
  exact Submodule.sum_mem _ fun i _ => Submodule.add_mem _
    (Submodule.smul_mem _ (s₁ i) (hsing _ (hz₁ i))) (Submodule.smul_mem _ (s₂ i) (hsing _ (hz₂ i)))

/-- The left singular ideal, as a two-sided `Ideal`. -/
instance isTwoSided_singularSubmodule : Ideal.IsTwoSided (singularSubmodule R R) :=
  ⟨fun b ha => mem_singularSubmodule_self.mpr
    (isEssential_leftAnnihilator_mul_right (mem_singularSubmodule_self.mp ha) b)⟩

/-- **`Z_l(R) ⊆ N`**: by Mewborn–Winton the left singular ideal of a left Noetherian ring is
nilpotent, so it lies in `N` when `R ⧸ N` is semiprime. -/
theorem mem_of_isEssential [IsNoetherianRing R] {N : Ideal R}
    (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N) {x : R}
    (hx : IsEssential (leftAnnihilator {x})) : x ∈ N := by
  have hnil : IsNilpotent (singularSubmodule R R : Ideal R) :=
    isNilpotent_of_forall_isEssential_leftAnnihilator
      (fun a ha r => Ideal.mul_mem_right r _ ha) (fun a ha => mem_singularSubmodule_self.mp ha)
  obtain ⟨j, hj⟩ := hnil
  exact le_of_pow_eq_bot hsemi (singularSubmodule R R : Ideal R) (j := j) (by rw [hj]; rfl)
    (mem_singularSubmodule_self.mpr hx)

/-- **`ℓ(N)` is an essential left ideal** (Faticoni 1.2(c), mirrored): `N = ∑ zᵢ R` for finitely
many `zᵢ` (`R` right Noetherian), and each `ℓ(zᵢ)` is essential. -/
theorem isEssential_lAnn (hrn : IsNoetherianRing Rᵐᵒᵖ) (hfpf : P_79.left R) {N : Ideal R}
    [N.IsTwoSided] {K : ℕ} (hK : N ^ K = ⊥) : IsEssential (leftAnnihilator (N : Set R)) := by
  classical
  obtain ⟨s, hs⟩ : (PIROre.opIdeal N).FG := IsNoetherian.noetherian _
  have hsN : ∀ a ∈ s, unop a ∈ N := fun a ha => by
    have : a ∈ PIROre.opIdeal N := hs ▸ Submodule.subset_span ha
    exact this
  have hle : (⨅ a ∈ s, leftAnnihilator {unop a}) ≤ leftAnnihilator (N : Set R) := by
    intro y hy n hn
    have hy' : ∀ a ∈ s, y * unop a = 0 := fun a ha => by
      have := (Submodule.mem_iInf _).mp hy a
      exact mem_leftAnnihilator_singleton.mp ((Submodule.mem_iInf _).mp this ha)
    have hmem : op n ∈ Ideal.span (s : Set Rᵐᵒᵖ) := by rw [hs]; exact hn
    have key : ∀ z ∈ Ideal.span (s : Set Rᵐᵒᵖ), y * unop z = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem a ha => exact hy' a ha
      | zero => simp
      | add a b _ _ ha hb => rw [unop_add, mul_add, ha, hb, add_zero]
      | smul r a _ ha => rw [smul_eq_mul, unop_mul, ← mul_assoc, ha, zero_mul]
    simpa using key _ hmem
  refine IsEssential.mono hle ?_
  have hess : ∀ t : Finset Rᵐᵒᵖ, (∀ a ∈ t, unop a ∈ N) →
      IsEssential (⨅ a ∈ t, leftAnnihilator {unop a}) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using (isEssential_top (R := R) (M := R))
    | insert b t _ ih =>
      intro ht
      rw [Finset.iInf_insert]
      exact essential_inf (isEssential_of_mem hfpf hK (ht b (Finset.mem_insert_self b t)))
        (ih fun a ha => ht a (Finset.mem_insert_of_mem ha))
  exact hess s hsN

/-! ### `C(N) ⊆ C(0)`: the left-regular half -/

/-- The **right Ore condition modulo `N`**: for `c ∈ C(N)` and any `r`, `r u ≡ c v (mod N)`
with `u ∈ C(N)`. -/
def RightOreMod (N : Ideal R) : Prop :=
  ∀ r c : R, IsRegMod N c → ∃ u v : R, IsRegMod N u ∧ r * u - c * v ∈ N

/-- The **`C(N)`-torsion part of `ℓ(N)`** (as a right `R ⧸ N`-module): `y ∈ ℓ(N)` with `y c = 0`
for some `c ∈ C(N)`.  A left ideal, thanks to the right Ore condition modulo `N`. -/
def torsL (N : Ideal R) [N.IsTwoSided] (hore : RightOreMod N) : Ideal R where
  carrier := {y | y ∈ leftAnnihilator (N : Set R) ∧ ∃ c, IsRegMod N c ∧ y * c = 0}
  zero_mem' := ⟨(leftAnnihilator (N : Set R)).zero_mem, 1, isRegMod_one N, zero_mul 1⟩
  add_mem' := by
    rintro y₁ y₂ ⟨h₁, c₁, hc₁, hy₁⟩ ⟨h₂, c₂, hc₂, hy₂⟩
    obtain ⟨u, v, hu, huv⟩ := hore c₁ c₂ hc₂
    refine ⟨Submodule.add_mem _ h₁ h₂, c₁ * u, hc₁.mul hu, ?_⟩
    have : y₂ * (c₁ * u) = 0 := by
      have h := h₂ _ huv
      rw [mul_sub, ← mul_assoc y₂ c₂, hy₂, zero_mul, sub_zero] at h
      exact h
    rw [add_mul, ← mul_assoc, hy₁, zero_mul, this, add_zero]
  smul_mem' := by
    rintro t y ⟨h, c, hc, hy⟩
    exact ⟨Submodule.smul_mem _ t h, c, hc, by rw [smul_eq_mul, mul_assoc, hy, mul_zero]⟩

theorem mem_torsL {N : Ideal R} [N.IsTwoSided] {hore : RightOreMod N} {y : R} :
    y ∈ torsL N hore ↔ y ∈ leftAnnihilator (N : Set R) ∧ ∃ c, IsRegMod N c ∧ y * c = 0 :=
  Iff.rfl

/-- `torsL` is closed under right multiplication. -/
theorem mul_mem_torsL {N : Ideal R} [N.IsTwoSided] {hore : RightOreMod N} {y : R}
    (hy : y ∈ torsL N hore) (s : R) : y * s ∈ torsL N hore := by
  obtain ⟨h, c, hc, hyc⟩ := hy
  obtain ⟨u, v, hu, huv⟩ := hore s c hc
  refine ⟨mul_mem_lAnn h s, u, hu, ?_⟩
  have h' := h _ huv
  rw [mul_sub, ← mul_assoc y c, hyc, zero_mul, sub_zero, ← mul_assoc] at h'
  exact h'

/-- A finitely generated left ideal inside `torsL` has a common annihilating `d ∈ C(N)`. -/
theorem exists_common {N : Ideal R} [N.IsTwoSided] {hore : RightOreMod N} (t : Finset R)
    (ht : ∀ y ∈ t, y ∈ torsL N hore) : ∃ d, IsRegMod N d ∧ ∀ y ∈ t, y * d = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, isRegMod_one N, by simp⟩
  | insert b t _ ih =>
    obtain ⟨d, hd, hdt⟩ := ih fun y hy => ht y (Finset.mem_insert_of_mem hy)
    obtain ⟨hb, c, hc, hbc⟩ := ht b (Finset.mem_insert_self b t)
    obtain ⟨u, v, hu, huv⟩ := hore d c hc
    refine ⟨d * u, hd.mul hu, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · have h := hb _ huv
      rw [mul_sub, ← mul_assoc y c, hbc, zero_mul, sub_zero, ← mul_assoc] at h
      rw [← mul_assoc]; exact h
    · rw [← mul_assoc, hdt y hy, zero_mul]

/-- **Faticoni 1.5, mirrored**: `ℓ(N)` is a `C(N)`-torsion-free right `R ⧸ N`-module, i.e.
`torsL = 0`. -/
theorem torsL_eq_bot [IsNoetherianRing R] (hrn : IsNoetherianRing Rᵐᵒᵖ) (hfpf : P_79.left R)
    {N : Ideal R} [N.IsTwoSided] {K : ℕ} (hK : N ^ K = ⊥)
    (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N) (hore : RightOreMod N) :
    torsL N hore = ⊥ := by
  classical
  set Z := torsL N hore with hZ
  set L := leftAnnihilator (N : Set R) with hL
  have hZL : Z ≤ L := fun y hy => hy.1
  -- a complement `M'` of `Z` inside `ℓ(N)`
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential Z
  set M' := C ⊓ L with hM'
  have hdisj' : Disjoint Z M' := hdisj.mono_right inf_le_left
  have hE : IsEssential (Z ⊔ M') := by
    have : (Z ⊔ C) ⊓ L = Z ⊔ M' := sup_inf_assoc_of_le C hZL
    rw [← this]
    exact essential_inf hess (isEssential_lAnn hrn hfpf hK)
  -- `r(Z ⊕ M') ⊆ N`
  have hrE : ∀ x : R, (∀ e ∈ Z ⊔ M', e * x = 0) → x ∈ N := fun x hx =>
    mem_of_isEssential hsemi
      (IsEssential.mono (fun e he => mem_leftAnnihilator_singleton.mpr (hx e he)) hE)
  -- a common annihilator `d ∈ C(N)` of `Z`
  obtain ⟨t, ht⟩ : Z.FG := IsNoetherian.noetherian Z
  have htZ : ∀ y ∈ t, y ∈ Z := fun y hy => by rw [← ht]; exact Submodule.subset_span hy
  obtain ⟨d, hd, hdt⟩ := exists_common (hore := hore) t htZ
  have hZd : ∀ z ∈ Z, z * d = 0 := by
    intro z hz
    rw [← ht] at hz
    induction hz using Submodule.span_induction with
    | mem a ha => exact hdt a ha
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_eq_mul, mul_assoc, ha, mul_zero]
  -- `r(M') = N`
  have hrM : ∀ x : R, (∀ m ∈ M', m * x = 0) → x ∈ N := by
    intro x hx
    obtain ⟨u, v, hu, huv⟩ := hore x d hd
    have hdv : d * v ∈ N := by
      refine hrE _ fun e he => ?_
      obtain ⟨z, hz, m, hm, rfl⟩ := Submodule.mem_sup.mp he
      have h1 : z * (d * v) = 0 := by rw [← mul_assoc, hZd z hz, zero_mul]
      have h2 : m * (d * v) = 0 := by
        have hmN : m * (x * u - d * v) = 0 := hm.2 _ huv
        rw [mul_sub, ← mul_assoc, hx m hm, zero_mul, zero_sub, neg_eq_zero] at hmN
        exact hmN
      rw [add_mul, h1, h2, add_zero]
    have hv : v ∈ N := hd.1 v hdv
    have hxu : x * u ∈ N := by
      have := N.add_mem huv (N.mul_mem_left d hv)
      rwa [sub_add_cancel] at this
    exact hu.2 x hxu
  -- FPF on `R ⧸ Z ⊕ R ⧸ M'`
  have hfaith : ∀ a : R, (∀ s, a * s ∈ Z) → (∀ s, a * s ∈ M') → a = 0 := fun a h₁ h₂ =>
    (Submodule.disjoint_def.mp hdisj') a (by simpa using h₁ 1) (by simpa using h₂ 1)
  obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hfpf Z M' hfaith
  have hn : ∑ i, s₂ i * z₂ i ∈ N :=
    Submodule.sum_mem _ fun i _ => N.mul_mem_left _ (hrM _ (hz₂ i))
  have hunit : IsUnit (∑ i, s₁ i * z₁ i) := by
    have : ∑ i, s₁ i * z₁ i = 1 - ∑ i, s₂ i * z₂ i := by
      rw [← hsum, Finset.sum_add_distrib, add_sub_cancel_right]
    rw [this]; exact isUnit_one_sub_of_mem hK hn
  rw [eq_bot_iff]
  intro y hy
  have hya : y * ∑ i, s₁ i * z₁ i = 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc]; exact hz₁ i _ (mul_mem_torsL hy _)
  exact (Submodule.mem_bot R).mpr (hunit.mul_left_eq_zero.mp hya)

/-- **Faticoni Lemma 1.4(b), mirrored** (the left-regular half of `C(N) ⊆ C(0)`): in a left FPF,
Noetherian ring, `c ∈ C(N)` and `x c = 0` force `x = 0`. -/
theorem eq_zero_of_mul_eq_zero [IsNoetherianRing R] (hrn : IsNoetherianRing Rᵐᵒᵖ)
    (hfpf : P_79.left R) {N : Ideal R} [N.IsTwoSided] {K : ℕ} (hK : N ^ K = ⊥)
    (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N) (hore : RightOreMod N) {c : R}
    (hc : IsRegMod N c) {x : R} (hx : x * c = 0) : x = 0 := by
  by_contra hx0
  obtain ⟨t, htx, htxL⟩ := exists_mul_mem_of_isEssential (isEssential_lAnn hrn hfpf hK) hx0
  have : t * x ∈ torsL N hore := ⟨htxL, c, hc, by rw [mul_assoc, hx, mul_zero]⟩
  rw [torsL_eq_bot hrn hfpf hK hsemi hore] at this
  exact htx ((Submodule.mem_bot R).mp this)

/-! ### Transport to `Rᵐᵒᵖ` -/

theorem isRegMod_opIdeal_iff {N : Ideal R} [N.IsTwoSided] {z : Rᵐᵒᵖ} :
    IsRegMod (PIROre.opIdeal N) z ↔ IsRegMod N (unop z) :=
  ⟨fun h => ⟨fun x hx => h.2 (op x) (by simpa [PIROre.mem_opIdeal] using hx),
      fun x hx => h.1 (op x) (by simpa [PIROre.mem_opIdeal] using hx)⟩,
    fun h => ⟨fun x hx => h.2 (unop x) (by simpa [PIROre.mem_opIdeal] using hx),
      fun x hx => h.1 (unop x) (by simpa [PIROre.mem_opIdeal] using hx)⟩⟩

theorem opIdeal_pow_eq_bot {N : Ideal R} [N.IsTwoSided] {K : ℕ} (hK : N ^ K = ⊥) :
    PIROre.opIdeal N ^ K = ⊥ := by
  have hpow : ∀ k, ∀ z ∈ PIROre.opIdeal N ^ k, unop z ∈ N ^ k := by
    intro k
    induction k with
    | zero =>
      intro z _; rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      intro z hz
      rw [Submodule.pow_succ] at hz
      refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun y w hy hw => ?_)
      · rw [unop_mul, Ideal.IsTwoSided.pow_succ]
        exact Submodule.mul_mem_mul hb (ih a ha)
      · rw [unop_add]; exact Submodule.add_mem _ hy hw
  rw [eq_bot_iff]
  intro z hz
  have := hpow K z hz
  rw [hK, Submodule.mem_bot] at this
  exact (Submodule.mem_bot _).mpr (unop_injective (by simpa using this))

theorem semiprime_opIdeal {N : Ideal R} [N.IsTwoSided]
    (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N) :
    ∀ z : Rᵐᵒᵖ, (∀ r, z * r * z ∈ PIROre.opIdeal N) → z ∈ PIROre.opIdeal N := by
  intro z hz
  refine hsemi (unop z) fun r => ?_
  have := hz (op r)
  simpa [PIROre.mem_opIdeal, mul_assoc] using this

/-- **`C(N) ⊆ C(0)`** (Faticoni, Theorem 1.6(a)) for a ring that is FPF and Noetherian on both
sides, `N` its largest nilpotent ideal. -/
theorem exists_regMod_reg (h79l : P_79.left R) (h79r : P_79.right R) [IsNoetherianRing R]
    (hrn : IsNoetherianRing Rᵐᵒᵖ) :
    ∃ N : Ideal R, N.IsTwoSided ∧ (∃ K, N ^ K = ⊥) ∧ (∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N) ∧
      ∀ c, IsRegMod N c → c ∈ nonZeroDivisors R := by
  obtain ⟨N, hN2, ⟨K, hK⟩, -, hsemi⟩ := PIRJohnson.exists_largest_nilpotent (R := R)
  have hrnn : IsNoetherianRing Rᵐᵒᵖᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R)
  have : IsNoetherianRing Rᵐᵒᵖ := hrn
  have hyp : Hyp N := hyp_of_semiprime hsemi
  have hsemi' := semiprime_opIdeal hsemi
  have hyp' : Hyp (PIROre.opIdeal N) := hyp_of_semiprime hsemi'
  -- right Ore modulo `N`, from the left Ore condition of `Rᵐᵒᵖ` modulo `opIdeal N`
  have hore : RightOreMod N := by
    intro r c hc
    obtain ⟨u, v, hu, huv⟩ := hyp'.ore (op r) (op c) (isRegMod_opIdeal_iff.mpr hc)
    refine ⟨unop u, unop v, isRegMod_opIdeal_iff.mp hu, ?_⟩
    simpa [PIROre.mem_opIdeal] using huv
  -- right Ore modulo `opIdeal N` in `Rᵐᵒᵖ`, from the left Ore condition of `R` modulo `N`
  have hore' : RightOreMod (PIROre.opIdeal N) := by
    intro r c hc
    obtain ⟨u, v, hu, huv⟩ := hyp.ore (unop r) (unop c) (isRegMod_opIdeal_iff.mp hc)
    refine ⟨op u, op v, isRegMod_opIdeal_iff.mpr hu, ?_⟩
    simpa [PIROre.mem_opIdeal] using huv
  refine ⟨N, hN2, ⟨K, hK⟩, hsemi, fun c hc => mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_,
    fun x hx => eq_zero_of_mul_eq_zero hrn h79l hK hsemi hore hc hx⟩⟩
  have h := eq_zero_of_mul_eq_zero (R := Rᵐᵒᵖ) hrnn h79r (opIdeal_pow_eq_bot hK) hsemi' hore'
    (c := op c) (isRegMod_opIdeal_iff.mpr hc) (x := op x) (by rw [← op_mul, hx, op_zero])
  exact op_injective h

/-! ### T_100547: Noetherian FPF rings are Ore -/

/-- **Noetherian FPF ⟹ left Ore** (Faticoni 1.6(a) + Small's theorem). -/
theorem P_94_left (h79l : P_79.left R) (h79r : P_79.right R) [IsNoetherianRing R]
    (hrn : IsNoetherianRing Rᵐᵒᵖ) : P_94.left R := by
  obtain ⟨N, hN2, ⟨K, hK⟩, hsemi, hreg⟩ := exists_regMod_reg h79l h79r hrn
  exact PIROre.P_94_left_of_regMod N hK hsemi hreg

/-- **Noetherian FPF ⟹ Ore on both sides** (T_100547). -/
theorem P_94_left_right (h79l : P_79.left R) (h79r : P_79.right R) (h64l : P_64.left R)
    (h64r : P_64.right R) : P_94.left R ∧ P_94.right R := by
  have : IsNoetherianRing R := h64l
  have : IsNoetherianRing Rᵐᵒᵖ := h64r
  refine ⟨P_94_left h79l h79r h64r, ?_⟩
  exact P_94_left (R := Rᵐᵒᵖ) h79r (P_79.well_defined (RingEquiv.opOp R) h79l)
    (isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R))

/-! ### T_100548: the Kasch case -/

/-- **In a left Kasch, left Noetherian ring every regular element is a unit.**  If `R c ≠ R`,
take a maximal left ideal `M ⊇ R c`; Kasch embeds `R ⧸ M` in `R`, giving `y ≠ 0` with `M y = 0`,
so `c y = 0`.  Hence `a c = 1`, and Dedekind-finiteness gives `c a = 1`. -/
theorem isUnit_of_kasch (h81 : P_81.left R) [IsNoetherianRing R] {c : R}
    (hc : c ∈ nonZeroDivisors R) : IsUnit c := by
  have hspan : Ideal.span {c} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hcM⟩ := Ideal.exists_le_maximal _ hne
    have hsimple : IsSimpleModule R (R ⧸ M) := isSimpleModule_iff_isCoatom.mpr hM.out
    obtain ⟨I, -, ⟨e⟩⟩ := h81 (R ⧸ M) hsimple
    have hy0 : (e (Submodule.Quotient.mk 1) : R) ≠ 0 := by
      intro h
      have h0 : e (Submodule.Quotient.mk 1) = 0 := Subtype.ext h
      have h1 : (Submodule.Quotient.mk (1 : R) : R ⧸ M) = 0 :=
        e.injective (by rw [h0, map_zero])
      exact hM.ne_top ((Ideal.eq_top_iff_one _).mpr ((Submodule.Quotient.mk_eq_zero _).mp h1))
    have hcy : c * (e (Submodule.Quotient.mk 1) : R) = 0 := by
      have h : c • (Submodule.Quotient.mk (1 : R) : R ⧸ M) = 0 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
        exact hcM (Ideal.mem_span_singleton_self c)
      have := congrArg (fun m => ((e m : I) : R)) h
      simpa using this
    exact hy0 ((mem_nonZeroDivisors_iff.mp hc).1 _ hcy)
  have h1 : (1 : R) ∈ Ideal.span {c} := by rw [hspan]; exact Submodule.mem_top
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h1
  exact ⟨⟨c, a, IsDedekindFiniteMonoid.mul_eq_one_symm ha, ha⟩, rfl⟩

/-- If `C(N) ⊆ C(0)` and every regular element is a unit, then `R ⧸ N` is semisimple: an
essential left ideal of the semiprime left Noetherian ring `R ⧸ N` contains a regular element
(Goldie), which lifts to `C(N)`, hence to a unit. -/
theorem isSemisimpleRing_quotient [IsNoetherianRing R] {N : Ideal R} [N.IsTwoSided]
    (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N)
    (hreg : ∀ c, IsRegMod N c → c ∈ nonZeroDivisors R)
    (hunit : ∀ c ∈ nonZeroDivisors R, IsUnit c) : IsSemisimpleRing (R ⧸ N) := by
  have hnoeth : IsNoetherianRing (R ⧸ N) := isNoetherianRing_quotient' (N := N)
  have hsemiQ := PIROre.semiprime_quotient hsemi
  refine (isSemisimpleModule_iff _ _).mpr ⟨fun L => ?_⟩
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential L
  obtain ⟨a, ha, hareg⟩ :=
    Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsemiQ hnoeth hess
  refine ⟨C, hdisj, codisjoint_iff.mpr (Ideal.eq_top_of_isUnit_mem _ ha ?_)⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hc : IsRegMod N c := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · refine Ideal.Quotient.eq_zero_iff_mem.mp ((mem_nonZeroDivisors_iff.mp hareg).1 _ ?_)
      rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    · refine Ideal.Quotient.eq_zero_iff_mem.mp ((mem_nonZeroDivisors_iff.mp hareg).2 _ ?_)
      rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact (hunit c (hreg c hc)).map (Ideal.Quotient.mk N)

/-- A nilpotent ideal `N` with `R ⧸ N` semisimple is the Jacobson radical, so `R` is
semiprimary. -/
theorem isSemiprimaryRing_of {N : Ideal R} [N.IsTwoSided] {K : ℕ} (hK : N ^ K = ⊥)
    (hss : IsSemisimpleRing (R ⧸ N)) : IsSemiprimaryRing R := by
  have hJ : Ring.jacobson R = N := by
    apply le_antisymm
    · intro x hx
      have hxbar : Ideal.Quotient.mk N x ∈ Ring.jacobson (R ⧸ N) := by
        rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at hx ⊢
        intro y
        obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
        simpa using (hx y').map (Ideal.Quotient.mk N)
      rw [IsSemisimpleRing.jacobson_eq_bot] at hxbar
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((Submodule.mem_bot _).mp hxbar)
    · intro x hx
      rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
      intro y
      exact (isNilpotent_of_mem hK (N.mul_mem_left y hx)).isUnit_one_add
  refine ⟨(Ideal.quotEquivOfEq hJ.symm).isSemisimpleRing, ?_⟩
  rw [hJ]; exact ⟨K, hK⟩

/-- If `C(N) ⊆ C(0)` and every regular element is a unit, a left Noetherian ring is left
Artinian (semiprimary + Hopkins–Levitzki). -/
theorem isArtinianRing_of_forall_isUnit [IsNoetherianRing R] {N : Ideal R} [N.IsTwoSided]
    {K : ℕ} (hK : N ^ K = ⊥) (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N)
    (hreg : ∀ c, IsRegMod N c → c ∈ nonZeroDivisors R)
    (hunit : ∀ c ∈ nonZeroDivisors R, IsUnit c) : IsArtinianRing R := by
  have := isSemisimpleRing_quotient hsemi hreg hunit
  have : IsSemiprimaryRing R := isSemiprimaryRing_of hK this
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance

/-- **Noetherian FPF + left Kasch ⟹ QF** (T_100548, left-handed form): every regular element is a
unit (Kasch), so `R` is Artinian on both sides, and an Artinian FPF ring is QF (`T_256`). -/
theorem P_19_of_kasch (h81 : P_81.left R) (h79l : P_79.left R) (h79r : P_79.right R)
    (h64l : P_64.left R) (h64r : P_64.right R) : P_19 R := by
  have : IsNoetherianRing R := h64l
  have : IsNoetherianRing Rᵐᵒᵖ := h64r
  have hunit : ∀ c ∈ nonZeroDivisors R, IsUnit c := fun c hc => isUnit_of_kasch h81 hc
  obtain ⟨N, hN2, ⟨K, hK⟩, hsemi, hreg⟩ :=
    exists_regMod_reg (R := Rᵐᵒᵖ) h79r (P_79.well_defined (RingEquiv.opOp R) h79l)
      (isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R))
  have hart : IsArtinianRing Rᵐᵒᵖ := isArtinianRing_of_forall_isUnit hK hsemi hreg
    fun c hc => by
      have := (hunit _ (PIROre.unop_mem_nonZeroDivisors' hc)).op
      simpa using this
  exact T_256.mpr ⟨hart, h79l⟩

end FPFNoeth

end DartLean
