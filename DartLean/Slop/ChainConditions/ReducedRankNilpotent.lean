module

public import DartLean.Slop.ChainConditions.ReducedRank
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

universe u

namespace DartLean

/-! # Reduced rank over a ring with nilpotent prime radical

McConnell–Robson, *Noncommutative Noetherian Rings*, **4.1.2–4.1.3**; Chatters–Hajarnavis,
*Rings with Chain Conditions*, Chapter 2.  Stage 2 of `DartLean/Slop/ChainConditions/ReducedRank.lean` (which covers a
semiprime Goldie ring): `R` is any ring with a two-sided ideal `N` such that `R ⧸ N` is a
semiprime left Noetherian ring (in the application `N` is the nilpotent prime radical), and `C(N)`
is the set of elements regular modulo `N` (`IsRegMod N`).  Everything is left-handed.

Everything is phrased without the ring `R ⧸ N`: an `R`-module killed by `N` (`Killed N M`) is
handled directly, with the Ore and Goldie conditions of `R ⧸ N` lifted to `R` (`NilRank.Hyp`,
produced from "semiprime modulo `N` + left Noetherian" by `NilRank.hyp_of_semiprime`).

* `NilRank.relRank N M = udim (M ⧸ t(M))`, `t(M)` the `C(N)`-torsion (a submodule when `N M = 0`);
  `relRank_add` — additivity on killed modules (the argument of `ReducedRank.reducedRank_add`).
* `NilRank.lay N a b` — `relRank` of the subquotient `b / a` of a fixed module;
  `lay_add`, `lay_inf_sup` (transposition), `lay_map` (transport along a linear map).
* `NilRank.rk N k a b` — the **reduced rank** of `b / a`, summed over its first `k` Loewy layers
  `(a + Nⁱ b) / (a + Nⁱ⁺¹ b)`.  When `Nᵏ b ≤ a` this is MR's `ρ(b / a)`:
  * `rk_add` — **additivity** `ρ(c/a) = ρ(b/a) + ρ(c/b)` (MR 4.1.2), proved by induction on `k`
    using only additivity of `relRank` on killed modules and modular transposition
    (`rk_inf_sup`) — no Schreier refinement;
  * `rk_eq_zero_iff` — `ρ(b/a) = 0 ↔` every `m ∈ b` has `c m ∈ a` for some `c ∈ C(N)`;
  * `rk_map` — transport along a linear map that is injective on `b` modulo `a`. -/

namespace NilRank

variable {R : Type u} [Ring R] (N : Ideal R)

/-- `c` is **regular modulo `N`**, i.e. `c ∈ C(N)`. -/
def IsRegMod (c : R) : Prop := (∀ x, c * x ∈ N → x ∈ N) ∧ (∀ x, x * c ∈ N → x ∈ N)

variable {N}

theorem IsRegMod.mul {c d : R} (hc : IsRegMod N c) (hd : IsRegMod N d) : IsRegMod N (c * d) :=
  ⟨fun x h ↦ hd.1 x (hc.1 _ (by rwa [← mul_assoc])),
    fun x h ↦ hc.2 x (hd.2 _ (by rwa [mul_assoc]))⟩

variable (N) in
theorem isRegMod_one : IsRegMod N 1 := ⟨fun x h ↦ by simpa using h, fun x h ↦ by simpa using h⟩

variable (N) in
/-- The Ore and Goldie conditions of `R ⧸ N`, lifted to `R`. -/
structure Hyp : Prop where
  ore : ∀ r c : R, IsRegMod N c → ∃ u v : R, IsRegMod N u ∧ u * r - v * c ∈ N
  goldie : ∀ L : Ideal R, N ≤ L → (∀ B : Ideal R, N ≤ B → L ⊓ B ≤ N → B ≤ N) →
    ∃ c ∈ L, IsRegMod N c

variable {M : Type u} [AddCommGroup M] [Module R M]

variable (N) in
/-- `N` annihilates `M`. -/
def Killed (M : Type u) [AddCommGroup M] [Module R M] : Prop := ∀ r ∈ N, ∀ m : M, r • m = 0

variable (N) in
/-- `m` is `C(N)`-torsion. -/
def IsTors (m : M) : Prop := ∃ c, IsRegMod N c ∧ c • m = 0

variable (N) in
/-- The `C(N)`-torsion submodule (the span of the torsion elements; for a killed module it is the
set of torsion elements, `mem_tors`). -/
def tors (M : Type u) [AddCommGroup M] [Module R M] : Submodule R M :=
  Submodule.span R {m | IsTors N m}

theorem mem_tors (hN : Hyp N) (hM : Killed N M) {m : M} : m ∈ tors N M ↔ IsTors N m := by
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨1, isRegMod_one N, smul_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    obtain ⟨u, v, hu, huv⟩ := hN.ore c d hd
    refine ⟨u * c, hu.mul hc, ?_⟩
    have h2 : (u * c) • y = 0 := by
      have : (u * c) • y = (u * c - v * d) • y + v • d • y := by
        rw [sub_smul, mul_smul v, sub_add_cancel]
      rw [this, hM _ huv, hdy, smul_zero, add_zero]
    rw [smul_add, h2, mul_smul, hcx, smul_zero, add_zero]
  | smul r x _ hx =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨u, v, hu, huv⟩ := hN.ore r c hc
    refine ⟨u, hu, ?_⟩
    have : u • r • x = (u * r - v * c) • x + v • c • x := by
      rw [sub_smul, mul_smul, mul_smul v, sub_add_cancel]
    rw [this, hM _ huv, hcx, smul_zero, add_zero]

theorem killed_submodule (hM : Killed N M) (A : Submodule R M) : Killed N A :=
  fun r hr m ↦ Subtype.ext (hM r hr m)

theorem killed_quotient (hM : Killed N M) (A : Submodule R M) : Killed N (M ⧸ A) := by
  intro r hr x
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, hM r hr m, Submodule.Quotient.mk_zero]

theorem tors_comap_subtype (hN : Hyp N) (hM : Killed N M) (A : Submodule R M) :
    tors N A = (tors N M).comap A.subtype := by
  ext x
  rw [mem_tors hN (killed_submodule hM A), Submodule.mem_comap, mem_tors hN hM]
  constructor <;> rintro ⟨c, hc, h⟩
  · exact ⟨c, hc, by simpa using congrArg Subtype.val h⟩
  · exact ⟨c, hc, Subtype.ext (by simpa using h)⟩

theorem tors_quotient_eq_bot (hN : Hyp N) (hM : Killed N M) :
    tors N (M ⧸ tors N M) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc, hcm⟩ := (mem_tors hN (killed_quotient hM _)).mp hx
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_tors hN hM] at hcm
  obtain ⟨d, hd, hdcm⟩ := hcm
  refine (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
  exact (mem_tors hN hM).mpr ⟨d * c, hd.mul hc, by rw [mul_smul, hdcm]⟩

theorem tors_eq_bot_of_equiv (hN : Hyp N) {M' : Type u} [AddCommGroup M'] [Module R M']
    (hM : Killed N M) (hM' : Killed N M') (e : M ≃ₗ[R] M') (h : tors N M' = ⊥) :
    tors N M = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨c, hc, hcx⟩ := (mem_tors hN hM).mp hx
  have : e x ∈ tors N M' := (mem_tors hN hM').mpr ⟨c, hc, by rw [← map_smul, hcx, map_zero]⟩
  rw [h, Submodule.mem_bot] at this
  simp [e.map_eq_zero_iff.mp this]

theorem map_tors_le {M' : Type u} [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M') :
    (tors N M).map f ≤ tors N M' := by
  rw [tors, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨m, ⟨c, hc, hcm⟩, rfl⟩
  exact Submodule.subset_span ⟨c, hc, by rw [← map_smul, hcm, map_zero]⟩

/-- **Goldie, elementwise**: inside a killed module, a regular element pushes any member of an
essential extension into the small submodule. -/
theorem exists_reg_smul_mem (hN : Hyp N) (hM : Killed N M) {Y D : Submodule R M}
    (hYD : IsEssentialIn Y D) {d : M} (hd : d ∈ D) : ∃ c, IsRegMod N c ∧ c • d ∈ Y := by
  let L : Ideal R := Y.comap (LinearMap.toSpanSingleton R M d)
  have hmemL : ∀ r, r ∈ L ↔ r • d ∈ Y := fun r ↦ by simp [L]
  have hNL : N ≤ L := fun r hr ↦ (hmemL r).mpr (by rw [hM r hr d]; exact Y.zero_mem)
  obtain ⟨c, hcL, hc⟩ := hN.goldie L hNL fun B hNB hLB b hb ↦ by
    by_contra hbN
    have hbd : b • d ≠ 0 := fun h0 ↦ hbN (hLB ⟨(hmemL b).mpr (h0 ▸ Y.zero_mem), hb⟩)
    have hK : (Submodule.span R {b • d}) ≤ D :=
      (Submodule.span_le).mpr (Set.singleton_subset_iff.mpr (D.smul_mem b hd))
    have hne := hYD.2 _ hK (by simpa [Submodule.span_singleton_eq_bot] using hbd)
    obtain ⟨z, ⟨hzY, hzK⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hzK
    have hrb : r * b ∈ L ⊓ B := ⟨(hmemL _).mpr (by rwa [mul_smul]), B.mul_mem_left r hb⟩
    exact hz0 (by rw [← mul_smul, hM _ (hLB hrb)])
  exact ⟨c, hc, (hmemL c).mp hcL⟩

theorem isClosedSubmodule_of_tors_quotient_eq_bot (hN : Hyp N) (hM : Killed N M)
    {Y : Submodule R M} (h : tors N (M ⧸ Y) = ⊥) : IsClosedSubmodule Y := by
  intro D hD
  refine le_antisymm (fun d hd ↦ ?_) hD.le
  obtain ⟨c, hc, hcd⟩ := exists_reg_smul_mem hN hM hD hd
  have hmem : (Submodule.Quotient.mk d : M ⧸ Y) ∈ tors N (M ⧸ Y) :=
    Submodule.subset_span ⟨c, hc, by rw [← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]; exact hcd⟩
  rw [h, Submodule.mem_bot] at hmem
  exact (Submodule.Quotient.mk_eq_zero _).mp hmem

theorem isClosedSubmodule_tors (hN : Hyp N) (hM : Killed N M) : IsClosedSubmodule (tors N M) :=
  isClosedSubmodule_of_tors_quotient_eq_bot hN hM (tors_quotient_eq_bot hN hM)

variable (N) in
/-- The saturation of `A`: elements pushed into `A` by some `c ∈ C(N)`. -/
def sat (A : Submodule R M) : Submodule R M := (tors N (M ⧸ A)).comap A.mkQ

theorem mem_sat (hN : Hyp N) (hM : Killed N M) {A : Submodule R M} {m : M} :
    m ∈ sat N A ↔ ∃ c, IsRegMod N c ∧ c • m ∈ A := by
  rw [sat, Submodule.mem_comap, mem_tors hN (killed_quotient hM A)]
  simp [IsTors, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

theorem tors_quotient_sat_eq_bot (hN : Hyp N) (hM : Killed N M) (A : Submodule R M) :
    tors N (M ⧸ sat N A) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc, hcm⟩ := (mem_tors hN (killed_quotient hM _)).mp hx
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_sat hN hM] at hcm
  obtain ⟨d, hd, hdcm⟩ := hcm
  refine (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
  exact (mem_sat hN hM).mpr ⟨d * c, hd.mul hc, by rw [mul_smul]; exact hdcm⟩

variable (N) in
/-- The reduced rank of a module killed by `N`: `u.dim (M / t(M))`, as a natural number (it is
only used when `M` has finite uniform dimension, where `u.dim (M / t(M))` is finite). -/
noncomputable def relRank (M : Type u) [AddCommGroup M] [Module R M] : ℕ :=
  (udim R (M ⧸ tors N M)).toNat

theorem relRank_congr {M' : Type u} [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    relRank N M = relRank N M' := by
  have h : (tors N M).map (e : M →ₗ[R] M') = tors N M' := by
    refine le_antisymm (map_tors_le _) ?_
    have := map_tors_le (N := N) (e.symm : M' →ₗ[R] M)
    intro x hx
    refine ⟨e.symm x, this ⟨x, hx, rfl⟩, by simp⟩
  exact congrArg ENat.toNat (udim_congr (Submodule.Quotient.equiv _ _ e h))

theorem relRank_eq_zero_iff (hN : Hyp N) (hM : Killed N M)
    (hdim : HasFiniteUniformDimension R M) : relRank N M = 0 ↔ ∀ m : M, IsTors N m := by
  have hdimQ : HasFiniteUniformDimension R (M ⧸ tors N M) :=
    hasFiniteUniformDimension_quotient hdim (isClosedSubmodule_tors hN hM)
  rw [relRank, ENat.toNat_eq_zero, or_iff_left (udim_ne_top hdimQ), udim_eq_zero_iff]
  constructor
  · intro h m
    have hmem : (Submodule.Quotient.mk m : M ⧸ tors N M) ∈ (⊥ : Submodule R (M ⧸ tors N M)) := by
      rw [← h]; exact Submodule.mem_top
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
    exact (mem_tors hN hM).mp hmem
  · intro h
    refine eq_bot_iff.mpr fun x _ ↦ ?_
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr
      ((mem_tors hN hM).mpr (h m)))

/-- **Additivity of the reduced rank on modules killed by `N`** (MR 4.1.1; the argument of
`reducedRank_add`). -/
theorem relRank_add (hN : Hyp N) (hM : Killed N M) (hdim : HasFiniteUniformDimension R M)
    (A : Submodule R M) : relRank N M = relRank N A + relRank N (M ⧸ A) := by
  have hAS : A ≤ sat N A := fun a ha ↦ (mem_sat hN hM).mpr ⟨1, isRegMod_one N, by simpa using ha⟩
  have hTS : tors N M ≤ sat N A := fun m hm ↦ by
    obtain ⟨c, hc, hcm⟩ := (mem_tors hN hM).mp hm
    exact (mem_sat hN hM).mpr ⟨c, hc, by rw [hcm]; exact A.zero_mem⟩
  have hMT : Killed N (M ⧸ tors N M) := killed_quotient hM _
  have hdimQ : HasFiniteUniformDimension R (M ⧸ tors N M) :=
    hasFiniteUniformDimension_quotient hdim (isClosedSubmodule_tors hN hM)
  have hclosed : IsClosedSubmodule ((sat N A).map (tors N M).mkQ) :=
    isClosedSubmodule_of_tors_quotient_eq_bot hN hMT
      (tors_eq_bot_of_equiv hN (killed_quotient hMT _) (killed_quotient hM _)
        (Submodule.quotientQuotientEquivQuotient _ _ hTS) (tors_quotient_sat_eq_bot hN hM A))
  have hpart1 : udimIn ((sat N A).map (tors N M).mkQ) = udim R (A ⧸ tors N A) := by
    have hessA : IsEssentialIn (A.map (tors N M).mkQ) ((sat N A).map (tors N M).mkQ) := by
      refine ⟨Submodule.map_mono hAS, fun K hK hK0 hcon ↦ ?_⟩
      obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK0
      obtain ⟨s, hs, rfl⟩ := hK hxK
      obtain ⟨c, hc, hcs⟩ := (mem_sat hN hM).mp hs
      have hmem : c • (tors N M).mkQ s ∈ (A.map (tors N M).mkQ) ⊓ K :=
        ⟨⟨c • s, hcs, by rw [map_smul]⟩, K.smul_mem c hxK⟩
      rw [hcon, Submodule.mem_bot] at hmem
      refine hx0 ?_
      have htor : (tors N M).mkQ s ∈ tors N (M ⧸ tors N M) :=
        (mem_tors hN hMT).mpr ⟨c, hc, hmem⟩
      rw [tors_quotient_eq_bot hN hM, Submodule.mem_bot] at htor
      exact htor
    have hker : LinearMap.ker ((tors N M).mkQ ∘ₗ A.subtype) = tors N A := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← tors_comap_subtype hN hM]
    have hrange : LinearMap.range ((tors N M).mkQ ∘ₗ A.subtype) = A.map (tors N M).mkQ := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← udimIn_eq_of_isEssentialIn hdimQ hessA, udimIn_eq_udim_coe, ← hker]
    exact (udim_congr ((LinearMap.quotKerEquivRange
      ((tors N M).mkQ ∘ₗ A.subtype)).trans (LinearEquiv.ofEq _ _ hrange))).symm
  have hpart2 : udim R ((M ⧸ tors N M) ⧸ ((sat N A).map (tors N M).mkQ)) =
      udim R ((M ⧸ A) ⧸ tors N (M ⧸ A)) := by
    have htors : (sat N A).map A.mkQ = tors N (M ⧸ A) :=
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective A) _
    rw [← htors,
      udim_congr (Submodule.quotientQuotientEquivQuotient _ _ hAS),
      udim_congr (Submodule.quotientQuotientEquivQuotient _ _ hTS)]
  have h := udim_eq_udimIn_add_udim_quotient hdimQ hclosed
  rw [hpart1, hpart2] at h
  have hne := udim_ne_top hdimQ
  rw [h, Ne, ENat.add_eq_top, not_or] at hne
  rw [relRank, relRank, relRank, h, ENat.toNat_add hne.1 hne.2]

/-! ## Subquotients of a fixed module -/

variable {X : Type u} [AddCommGroup X] [Module R X]

variable (N) in
/-- The reduced rank of the layer `b / a` (meaningful when `N b ≤ a`). -/
noncomputable def lay (a b : Submodule R X) : ℕ := relRank N (b ⧸ a.comap b.subtype)

theorem killed_lay {a b : Submodule R X} (h : N • b ≤ a) : Killed N (b ⧸ a.comap b.subtype) := by
  intro r hr x
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact h (Submodule.smul_mem_smul hr m.property)

theorem lay_self (a : Submodule R X) : lay N a a = 0 := by
  have : Subsingleton (a ⧸ a.comap a.subtype) := by
    rw [Submodule.comap_subtype_self]; infer_instance
  rw [lay, relRank, udim_eq_zero_of_subsingleton, ENat.toNat_zero]

/-- **Transposition** (second isomorphism theorem): `(y / x ⊓ y) ≅ (x ⊔ y) / x`. -/
theorem lay_inf_sup (x y : Submodule R X) : lay N (x ⊓ y) y = lay N x (x ⊔ y) := by
  have h1 : (x ⊓ y).comap y.subtype = y.comap y.subtype ⊓ x.comap y.subtype := by
    ext z; simp
  rw [lay, lay, sup_comm x y, h1]
  exact relRank_congr (LinearMap.quotientInfEquivSupQuotient y x)

/-- **Transport along a linear map** that is injective on `b` modulo `a`. -/
theorem lay_map {Y : Type u} [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y)
    {a b : Submodule R X} (hab : a ≤ b) (hker : LinearMap.ker f ⊓ b ≤ a) :
    lay N a b = lay N (a.map f) (b.map f) := by
  let φ : b →ₗ[R] (b.map f) := f.restrict (p := b) (q := b.map f) fun x hx ↦ ⟨x, hx, rfl⟩
  have hφ : Function.Surjective φ := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let ψ := ((a.map f).comap (b.map f).subtype).mkQ ∘ₗ φ
  have hψ : Function.Surjective ψ := (Submodule.mkQ_surjective _).comp hφ
  have hkerψ : LinearMap.ker ψ = a.comap b.subtype := by
    ext ⟨x, hx⟩
    simp only [ψ, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, φ, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have : x - y ∈ LinearMap.ker f ⊓ b :=
        ⟨(LinearMap.mem_ker.mpr (by rw [map_sub, hxy]; exact sub_self _) :
          x - y ∈ LinearMap.ker f), b.sub_mem hx (hab hy)⟩
      simpa using a.add_mem (hker this) hy
    · intro h; exact ⟨x, h, rfl⟩
  rw [lay, lay]
  exact relRank_congr ((Submodule.quotEquivOfEq _ _ hkerψ.symm).trans
    (ψ.quotKerEquivOfSurjective hψ))

/-- **Additivity of `lay`** across `x ≤ y ≤ z` with `N z ≤ x`. -/
theorem lay_add (hN : Hyp N) [IsNoetherian R X] {x y z : Submodule R X} (hxy : x ≤ y)
    (hyz : y ≤ z) (hk : N • z ≤ x) : lay N x z = lay N x y + lay N y z := by
  set Z := z ⧸ x.comap z.subtype
  have hZ : Killed N Z := killed_lay hk
  have : IsNoetherian R z := inferInstance
  have : IsNoetherian R Z := isNoetherian_quotient (A := R) (x.comap z.subtype)
  have hdim : HasFiniteUniformDimension R Z := hasFiniteUniformDimension_of_isNoetherian
  set A : Submodule R Z := (y.comap z.subtype).map (x.comap z.subtype).mkQ
  have hle : x.comap z.subtype ≤ y.comap z.subtype := Submodule.comap_mono hxy
  rw [lay, relRank_add hN hZ hdim A]
  congr 1
  · -- `A ≅ y / x`
    let g : y →ₗ[R] Z := (x.comap z.subtype).mkQ ∘ₗ Submodule.inclusion hyz
    have hrange : LinearMap.range g = A := by
      rw [LinearMap.range_comp, Submodule.range_inclusion]
    have hker : LinearMap.ker g = x.comap y.subtype := by
      ext ⟨m, hm⟩
      simp only [g, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.mem_comap]
      rfl
    refine (relRank_congr ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      ((LinearMap.quotKerEquivRange g).trans (LinearEquiv.ofEq _ _ hrange)))).symm
  · exact relRank_congr (Submodule.quotientQuotientEquivQuotient _ _ hle)

/-! ## The reduced rank of a subquotient -/

variable (N) in
/-- `rk N k a b`: the reduced rank of `b / a` read off its first `k` Loewy layers. -/
noncomputable def rk : ℕ → Submodule R X → Submodule R X → ℕ
  | 0, _, _ => 0
  | k + 1, a, b => lay N (a ⊔ N • b) b + rk k a (a ⊔ N • b)

variable (N) in
/-- `Nᵏ • b`. -/
def npow : ℕ → Submodule R X → Submodule R X
  | 0, b => b
  | k + 1, b => N • npow k b

theorem rk_succ (k : ℕ) (a b : Submodule R X) :
    rk N (k + 1) a b = lay N (a ⊔ N • b) b + rk N k a (a ⊔ N • b) := rfl

theorem npow_mono (k : ℕ) {b c : Submodule R X} (h : b ≤ c) : npow N k b ≤ npow N k c := by
  induction k with
  | zero => exact h
  | succ k ih => exact Submodule.smul_mono le_rfl ih

theorem npow_le (k : ℕ) (b : Submodule R X) : npow N k b ≤ b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Submodule.smul_le_right.trans ih

theorem npow_sup (k : ℕ) (a b : Submodule R X) : npow N k (a ⊔ b) = npow N k a ⊔ npow N k b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [npow, ih, Submodule.smul_sup]

theorem npow_smul (k : ℕ) (b : Submodule R X) : npow N k (N • b) = npow N (k + 1) b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [npow, ih]

theorem rk_self (k : ℕ) (a : Submodule R X) : rk N k a a = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rk_succ, sup_eq_left.mpr Submodule.smul_le_right, lay_self, ih]

theorem rk_eq_lay {k : ℕ} {a b : Submodule R X} (h : N • b ≤ a) : rk N (k + 1) a b = lay N a b := by
  rw [rk_succ, sup_eq_left.mpr h, rk_self, add_zero]

/-- **Transposition for `rk`**: `ρ(y / x ⊓ y) = ρ((x ⊔ y) / x)`. -/
theorem rk_inf_sup (k : ℕ) : ∀ x y : Submodule R X, rk N k (x ⊓ y) y = rk N k x (x ⊔ y) := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro x y
    rw [rk_succ, rk_succ, Submodule.smul_sup]
    have hNy : N • y ≤ y := Submodule.smul_le_right
    have e1 : x ⊔ (N • x ⊔ N • y) = x ⊔ N • y := by
      rw [← sup_assoc, sup_eq_left.mpr (Submodule.smul_le_right : N • x ≤ x)]
    have e2 : (x ⊔ N • y) ⊓ y = x ⊓ y ⊔ N • y := by
      rw [sup_comm x, sup_inf_assoc_of_le x hNy, sup_comm]
    have e3 : x ⊔ N • y ⊔ y = x ⊔ y := by
      rw [sup_assoc, sup_eq_right.mpr hNy]
    have e4 : x ⊓ (x ⊓ y ⊔ N • y) = x ⊓ y :=
      le_antisymm (inf_le_inf_left x (sup_le inf_le_right hNy))
        (le_inf inf_le_left le_sup_left)
    have e5 : x ⊔ (x ⊓ y ⊔ N • y) = x ⊔ N • y := by
      rw [← sup_assoc, sup_inf_self]
    rw [e1]
    have h1 : lay N (x ⊓ y ⊔ N • y) y = lay N (x ⊔ N • y) (x ⊔ y) := by
      have := lay_inf_sup (N := N) (x ⊔ N • y) y
      rwa [e2, e3] at this
    have h2 : rk N k (x ⊓ y) (x ⊓ y ⊔ N • y) = rk N k x (x ⊔ N • y) := by
      have := ih x (x ⊓ y ⊔ N • y)
      rwa [e4, e5] at this
    rw [h1, h2]

theorem npow_eq_pow_smul (k : ℕ) : ∀ b : Submodule R X, npow N k b = (N ^ k) • b := by
  induction k with
  | zero => intro b; rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]; rfl
  | succ k ih => intro b; rw [← npow_smul, ih, Submodule.pow_succ, Submodule.mul_smul]

theorem map_npow {Y : Type u} [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) (k : ℕ)
    (b : Submodule R X) : (npow N k b).map f = npow N k (b.map f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [npow, npow, Submodule.map_smul'', ih]

/-- **Additivity of the reduced rank** (MR 4.1.2): for `a ≤ b ≤ c` with `Nᵏ c ≤ a`,
`ρ(c/a) = ρ(b/a) + ρ(c/b)`. -/
theorem rk_add (hN : Hyp N) [IsNoetherian R X] (k : ℕ) :
    ∀ a b c : Submodule R X, a ≤ b → b ≤ c → npow N k c ≤ a →
      rk N k a c = rk N k a b + rk N k b c := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro a b c hab hbc hk
    set p := a ⊔ N • c with hp
    set q := a ⊔ N • b with hq
    set r := b ⊔ N • c with hr
    have hNc : N • c ≤ p := le_sup_right
    have hNb : N • b ≤ q := le_sup_right
    have hbN : N • b ≤ N • c := Submodule.smul_mono le_rfl hbc
    have hpk : npow N k p ≤ a := by
      rw [hp, npow_sup, npow_smul]
      exact sup_le (npow_le k a) hk
    have hqbp : q ≤ b ⊓ p :=
      le_inf (sup_le hab Submodule.smul_le_right) (sup_le_sup_left hbN a)
    have hbp : b ⊔ p = r := by rw [hp, hr, ← sup_assoc, sup_eq_left.mpr hab]
    have F1 := ih a (b ⊓ p) p (le_inf hab le_sup_left) inf_le_right hpk
    have F2 : rk N k (b ⊓ p) p = rk N k b r := by rw [rk_inf_sup, hbp]
    have F3 := ih a q (b ⊓ p) le_sup_left hqbp ((npow_mono k inf_le_right).trans hpk)
    have F4 : rk N k q (b ⊓ p) = lay N q (b ⊓ p) := by
      cases k with
      | zero =>
        have hca : N • c ≤ a := hk
        have h1 : q = a := by rw [hq]; exact sup_eq_left.mpr (hbN.trans hca)
        have h2 : b ⊓ p = a := by
          rw [hp, sup_eq_left.mpr hca]; exact inf_eq_right.mpr hab
        rw [h1, h2, lay_self]; rfl
      | succ k =>
        exact rk_eq_lay ((Submodule.smul_mono le_rfl inf_le_left).trans hNb)
    have F5 := lay_add hN hqbp inf_le_left hNb
    have hpr : p ≤ r := sup_le_sup_right hab _
    have hrc : r ≤ c := sup_le hbc Submodule.smul_le_right
    have F6 := lay_add hN hpr hrc hNc
    have F7 : lay N p r = lay N (b ⊓ p) b := by
      rw [← hbp, sup_comm, ← lay_inf_sup, inf_comm]
    rw [rk_succ, rk_succ, rk_succ, ← hp, ← hq, ← hr, F1, F2, F3, F4, F6, F7, F5]
    omega

theorem lay_eq_zero_iff (hN : Hyp N) [IsNoetherian R X] {a b : Submodule R X}
    (hk : N • b ≤ a) : lay N a b = 0 ↔ ∀ m ∈ b, ∃ c, IsRegMod N c ∧ c • m ∈ a := by
  have : IsNoetherian R b := inferInstance
  have : IsNoetherian R (b ⧸ a.comap b.subtype) := isNoetherian_quotient (A := R) _
  rw [lay, relRank_eq_zero_iff hN (killed_lay hk) hasFiniteUniformDimension_of_isNoetherian]
  constructor
  · intro h m hm
    obtain ⟨c, hc, hcm⟩ := h (Submodule.Quotient.mk ⟨m, hm⟩)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hcm
    exact ⟨c, hc, hcm⟩
  · intro h z
    obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨c, hc, hcm⟩ := h m hm
    refine ⟨c, hc, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact hcm

/-- **`ρ(b/a) = 0` iff `b/a` is `C(N)`-torsion** (MR 4.1.3). -/
theorem rk_eq_zero_iff (hN : Hyp N) [IsNoetherian R X] (k : ℕ) :
    ∀ a b : Submodule R X, a ≤ b → npow N k b ≤ a →
      (rk N k a b = 0 ↔ ∀ m ∈ b, ∃ c, IsRegMod N c ∧ c • m ∈ a) := by
  induction k with
  | zero =>
    intro a b _ hk
    exact ⟨fun _ m hm ↦ ⟨1, isRegMod_one N, by simpa using hk hm⟩, fun _ ↦ rfl⟩
  | succ k ih =>
    intro a b hab hk
    have h1 : a ⊔ N • b ≤ b := sup_le hab Submodule.smul_le_right
    have h2 : npow N k (a ⊔ N • b) ≤ a := by
      rw [npow_sup, npow_smul]; exact sup_le (npow_le k a) hk
    rw [rk_succ, Nat.add_eq_zero_iff, lay_eq_zero_iff hN le_sup_right,
      ih a _ le_sup_left h2]
    constructor
    · rintro ⟨hl, hr⟩ m hm
      obtain ⟨c, hc, hcm⟩ := hl m hm
      obtain ⟨d, hd, hdcm⟩ := hr _ hcm
      exact ⟨d * c, hd.mul hc, by rw [mul_smul]; exact hdcm⟩
    · intro h
      exact ⟨fun m hm ↦ (h m hm).imp fun c hc ↦ ⟨hc.1, le_sup_left (a := a) hc.2⟩,
        fun m hm ↦ h m (h1 hm)⟩

/-- **Transport of the reduced rank along a linear map** that is injective on `b` modulo `a`. -/
theorem rk_map {Y : Type u} [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) (k : ℕ) :
    ∀ a b : Submodule R X, a ≤ b → LinearMap.ker f ⊓ b ≤ a →
      rk N k a b = rk N k (a.map f) (b.map f) := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro a b hab hker
    have h1 : a ⊔ N • b ≤ b := sup_le hab Submodule.smul_le_right
    rw [rk_succ, rk_succ, lay_map f h1 (hker.trans le_sup_left),
      ih a (a ⊔ N • b) le_sup_left ((inf_le_inf_left _ h1).trans hker),
      Submodule.map_sup, Submodule.map_smul'']

/-! ## The reduced rank of a module -/

section ModuleLevel

variable (N) (K : ℕ)

/-- The reduced rank `ρ(M)` of a module, read off its first `K` Loewy layers (MR 4.1.2 when
`Nᴷ = 0`). -/
noncomputable def rho (M : Type u) [AddCommGroup M] [Module R M] : ℕ :=
  rk N K (⊥ : Submodule R M) ⊤

variable {N K}

theorem npow_eq_bot (hK : N ^ K = ⊥) (c : Submodule R X) : npow N K c = ⊥ := by
  rw [npow_eq_pow_smul, hK, Submodule.bot_smul]

theorem map_ker_eq_bot {Y : Type*} [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) :
    (LinearMap.ker f).map f = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨_, hx, h⟩ ↦ (Submodule.mem_bot R).mpr (h ▸ hx)

theorem rk_bot_eq_rho (b : Submodule R X) : rk N K ⊥ b = rho N K b := by
  rw [rho, rk_map b.subtype K ⊥ ⊤ bot_le (by simp), Submodule.map_bot, Submodule.map_subtype_top]

theorem rk_top_eq_rho (a : Submodule R X) : rk N K a ⊤ = rho N K (X ⧸ a) := by
  rw [rho, rk_map a.mkQ K a ⊤ le_top (by simp), Submodule.map_top, Submodule.range_mkQ,
    Submodule.mkQ_map_self]

theorem rho_congr {Y : Type u} [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) :
    rho N K X = rho N K Y := by
  rw [rho, rho, rk_map (e : X →ₗ[R] Y) K ⊥ ⊤ bot_le (by simp), Submodule.map_bot,
    Submodule.map_top, LinearEquiv.range]

theorem rho_add (hN : Hyp N) (hK : N ^ K = ⊥) [IsNoetherian R X] (a : Submodule R X) :
    rho N K X = rho N K a + rho N K (X ⧸ a) := by
  rw [← rk_bot_eq_rho, ← rk_top_eq_rho, rho]
  exact rk_add hN K ⊥ a ⊤ bot_le le_top (npow_eq_bot hK _).le

theorem rho_of_subsingleton [Subsingleton X] : rho N K X = 0 := by
  rw [rho, show (⊤ : Submodule R X) = ⊥ from Subsingleton.elim _ _, rk_self]

/-- `ρ(Rᵇ) = b · ρ(R)`. -/
theorem rho_pi (hN : Hyp N) (hK : N ^ K = ⊥) [IsNoetherianRing R] (b : ℕ) :
    rho N K (Fin b → R) = b * rho N K R := by
  induction b with
  | zero => rw [rho_of_subsingleton, zero_mul]
  | succ b ih =>
    let π₀ : (Fin (b + 1) → R) →ₗ[R] R := LinearMap.proj 0
    let ι : (Fin b → R) →ₗ[R] (Fin (b + 1) → R) :=
      { toFun := fun w ↦ Fin.cons 0 w
        map_add' := fun w w' ↦ by ext i; cases i using Fin.cases <;> simp
        map_smul' := fun r w ↦ by ext i; cases i using Fin.cases <;> simp }
    have hι : Function.Injective ι := fun w w' h ↦ by
      have := congrArg Fin.tail h; simpa [ι] using this
    have hrange : (⊤ : Submodule R (Fin b → R)).map ι = LinearMap.ker π₀ := by
      ext v
      simp only [Submodule.map_top, LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨w, rfl⟩; simp [ι, π₀]
      · intro hv
        refine ⟨Fin.tail v, ?_⟩
        have : v = Fin.cons 0 (Fin.tail v) := by rw [← hv]; exact (Fin.cons_self_tail v).symm
        exact this.symm
    have hπ₀ : (⊤ : Submodule R (Fin (b + 1) → R)).map π₀ = ⊤ := by
      rw [Submodule.map_top, LinearMap.range_eq_top]
      exact fun r ↦ ⟨fun _ ↦ r, rfl⟩
    have h1 : rk N K ⊥ (LinearMap.ker π₀) = rho N K (Fin b → R) := by
      rw [← hrange, rho, rk_map ι K ⊥ ⊤ bot_le (by simp [LinearMap.ker_eq_bot.mpr hι]),
        Submodule.map_bot]
    have h2 : rk N K (LinearMap.ker π₀) ⊤ = rho N K R := by
      rw [rho, rk_map π₀ K _ ⊤ le_top (by simp), map_ker_eq_bot, hπ₀]
    rw [rho, rk_add hN K ⊥ (LinearMap.ker π₀) ⊤ bot_le le_top (npow_eq_bot hK _).le, h1, h2, ih]
    ring

end ModuleLevel

/-! ## The hypotheses from "semiprime modulo `N`" -/

section Hyp

variable [N.IsTwoSided]

private def quotSemilinear' (I : Ideal R) [I.IsTwoSided] :
    R ⧸ I →ₛₗ[Ideal.Quotient.mk I] R ⧸ I :=
  ⟨.id _, fun _ _ ↦ rfl⟩

theorem isNoetherianRing_quotient' [IsNoetherianRing R] : IsNoetherianRing (R ⧸ N) :=
  ((quotSemilinear' N).isNoetherian_iff_of_bijective Function.bijective_id).mp inferInstance

theorem isRegMod_iff {c : R} :
    IsRegMod N c ↔ Ideal.Quotient.mk N c ∈ nonZeroDivisors (R ⧸ N) := by
  rw [mem_nonZeroDivisors_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h1 x hy)
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h2 x hy)
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact Ideal.Quotient.eq_zero_iff_mem.mp
        (h1 _ (by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx))
    · exact Ideal.Quotient.eq_zero_iff_mem.mp
        (h2 _ (by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx))

/-- **Goldie's theorems for `R ⧸ N`**, lifted to `R`: if `R` is left Noetherian and `R ⧸ N` is
semiprime, then `C(N)` satisfies the Ore and Goldie conditions modulo `N`. -/
theorem hyp_of_semiprime [IsNoetherianRing R] (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N) :
    Hyp N := by
  have hnoeth : IsNoetherianRing (R ⧸ N) := isNoetherianRing_quotient' (N := N)
  have hsemiS : ∀ a : R ⧸ N, (∀ r : R ⧸ N, a * r * a = 0) → a = 0 := by
    intro a ha
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (hsemi x fun r ↦ ?_)
    have := ha (Ideal.Quotient.mk N r)
    rwa [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
  have hore := isLeftOreRing_of_semiprime_of_isNoetherianRing hsemiS hnoeth
  have hreg := essentialContainsRegular_of_semiprime_of_isNoetherianRing hsemiS hnoeth
  refine ⟨fun r c hc ↦ ?_, fun L hNL hL ↦ ?_⟩
  · obtain ⟨u', v', hu', h⟩ := hore (Ideal.Quotient.mk N r) (Ideal.Quotient.mk N c)
      ((isRegMod_iff (N := N)).mp hc)
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u'
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v'
    refine ⟨u, v, (isRegMod_iff (N := N)).mpr hu', ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, h, sub_self]
  · let L' : Ideal (R ⧸ N) :=
      { carrier := Ideal.Quotient.mk N '' L
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x + y, L.add_mem hx hy, map_add _ _ _⟩
        zero_mem' := ⟨0, L.zero_mem, map_zero _⟩
        smul_mem' := by
          rintro s _ ⟨x, hx, rfl⟩
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective s
          exact ⟨y * x, L.mul_mem_left y hx, map_mul _ _ _⟩ }
    have hess : IsEssential L' := by
      intro K hK
      let B : Ideal R :=
        { carrier := {x | Ideal.Quotient.mk N x ∈ K}
          add_mem' := fun hx hy ↦ by simpa using K.add_mem hx hy
          zero_mem' := by simp
          smul_mem' := fun r x hx ↦ by
            simpa using K.smul_mem (Ideal.Quotient.mk N r) hx }
      have hNB : N ≤ B := fun x hx ↦ by
        simp [B, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      intro hbot
      apply hK
      refine eq_bot_iff.mpr fun s hs ↦ ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective s
      refine (Submodule.mem_bot _).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
      refine hL B hNB (fun y hy ↦ ?_) hs
      have hmem : Ideal.Quotient.mk N y ∈ L' ⊓ K := ⟨⟨y, hy.1, rfl⟩, hy.2⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
    obtain ⟨a, ⟨x, hx, rfl⟩, ha⟩ := hreg L' hess
    exact ⟨x, hx, (isRegMod_iff (N := N)).mpr ha⟩

end Hyp

end NilRank

end DartLean
