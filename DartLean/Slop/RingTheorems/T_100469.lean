module

public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingTheorems.T_100713

@[expose] public section

namespace DartLean

/-! # `T_100469` — a semilocal distributive ring is Bézout

**Citation** (`T_100469/CITE.yaml`): G. Marks and R. Mazurek, *On Annelidan, Distributive, and
Bézout Rings*, Canad. J. Math. 72 (2020), no. 4, 1082–1110, remark after the implication table on
p. 1091: *"for semilocal rings, right distributive implies right Bézout"* (via W. Stephenson,
*Modules whose lattice of submodules is distributive*, Proc. London Math. Soc. (3) 28 (1974),
p. 298, Corollary 2, and Nakayama's lemma).

**Statement vs. entry.**  Same as the entry.  The proof avoids Stephenson's corollary: it only
uses the elementwise consequence of distributivity `∃ r, r v ∈ R u ∧ (1 - r) u ∈ R v`
(`DartLean.DistributiveSerial.exists_stephenson`), complements in the semisimple module `A ⧸ J A`, and the
noncommutative Nakayama lemma `Submodule.FG.eq_bot_of_le_jacobson_smul`.

Proof (left-handed): for a f.g. left ideal `A` the module `M = A ⧸ J A` is semisimple (it is a
module over the semisimple ring `R ⧸ J`).  Given `x y ∈ M`, write `x = n + c` with
`n ∈ N = R x ⊓ R y` and `c` in a complement `C` of `N`; pick `r` with `r y ∈ R c` and
`(1 - r) c ∈ R y`.  Both elements lie in `R c ⊓ R y ≤ C ⊓ N = 0`, so `r (c + y) = c` and
`(1 - r)(c + y) = y`, whence `R x + R y = R (c + y)`.  So `M` is cyclic, `M = R ā`, and
`A = R a + J A` gives `A = R a` by Nakayama. -/

namespace DistribBezout

variable {R : Type*} [Ring R]

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- In a semisimple module where any two elements admit the "distributive" splitting
`r y ∈ R x`, `(1 - r) x ∈ R y`, any two cyclic submodules sum to a cyclic one. -/
theorem exists_span_sup_eq [IsSemisimpleModule R M]
    (hM : ∀ x y : M, ∃ r : R, r • y ∈ R ∙ x ∧ (1 - r) • x ∈ R ∙ y) (x y : M) :
    ∃ z : M, (R ∙ x) ⊔ (R ∙ y) = R ∙ z := by
  obtain ⟨C, hC⟩ := exists_isCompl ((R ∙ x) ⊓ (R ∙ y))
  obtain ⟨n, hn, c, hc, hnc⟩ := Submodule.mem_sup.mp (hC.sup_eq_top ▸ Submodule.mem_top (x := x))
  have hcx : c ∈ R ∙ x := by
    rw [← sub_eq_of_eq_add' hnc.symm]
    exact sub_mem (Submodule.mem_span_singleton_self x) (Submodule.mem_inf.mp hn).1
  have hzero : ∀ w ∈ R ∙ c, w ∈ R ∙ y → w = 0 := by
    intro w hw hwy
    have hwC : w ∈ C := (Submodule.span_singleton_le_iff_mem c C).mpr hc hw
    have hwx : w ∈ R ∙ x := (Submodule.span_singleton_le_iff_mem c _).mpr hcx hw
    exact (Submodule.disjoint_def.mp hC.disjoint) w ⟨hwx, hwy⟩ hwC
  obtain ⟨r, hr1, hr2⟩ := hM c y
  have h1 : r • y = 0 := hzero _ hr1 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y))
  have h2 : (1 - r) • c = 0 :=
    hzero _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self c)) hr2
  have hcz : r • (c + y) = c := by
    rw [smul_add, h1, add_zero]
    rw [sub_smul, one_smul, sub_eq_zero] at h2
    exact h2.symm
  have hyz : (1 - r) • (c + y) = y := by
    rw [smul_add, h2, zero_add, sub_smul, one_smul, h1, sub_zero]
  have hmem : ∀ t : R, t • (c + y) ∈ R ∙ (c + y) := fun t =>
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hy' : y ∈ R ∙ (c + y) := by simpa only [hyz] using hmem (1 - r)
  have hc' : c ∈ R ∙ (c + y) := by simpa only [hcz] using hmem r
  refine ⟨c + y, le_antisymm (sup_le ?_ ?_) ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem, ← hnc]
    exact add_mem ((Submodule.span_singleton_le_iff_mem _ _).mpr hy' (Submodule.mem_inf.mp hn).2)
      hc'
  · rwa [Submodule.span_singleton_le_iff_mem]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact add_mem (Submodule.mem_sup_left hcx)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))

/-- Under the hypotheses of `exists_span_sup_eq`, every finitely generated submodule is cyclic. -/
theorem exists_span_eq [IsSemisimpleModule R M]
    (hM : ∀ x y : M, ∃ r : R, r • y ∈ R ∙ x ∧ (1 - r) • x ∈ R ∙ y) (s : Finset M) :
    ∃ z : M, Submodule.span R (s : Set M) = R ∙ z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw⟩ := exists_span_sup_eq hM a z
    refine ⟨w, ?_⟩
    rw [Finset.coe_insert, Submodule.span_insert, hz, hw]

/-- **Left-handed `T_100469`**: a semilocal left distributive ring is left Bézout. -/
theorem isBezout_of_P_24_of_P_104_left (h24 : P_24 R) (h104 : P_104.left R) : IsBezout R := by
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    haveI : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  refine ⟨fun A hA => ?_⟩
  set J := Ring.jacobson R
  let K : Submodule R A := J • ⊤
  let Q := A ⧸ K
  have htor : Module.IsTorsionBySet R Q J := Module.isTorsionBySet_quotient_ideal_smul A J
  let := htor.module
  have : IsSemisimpleModule R Q := htor.isSemisimpleModule_iff.mp inferInstance
  -- the distributive splitting holds in `Q`
  have hQ : ∀ x y : Q, ∃ r : R, r • y ∈ R ∙ x ∧ (1 - r) • x ∈ R ∙ y := by
    intro x y
    obtain ⟨u, rfl⟩ := K.mkQ_surjective x
    obtain ⟨v, rfl⟩ := K.mkQ_surjective y
    obtain ⟨r, h1, h2⟩ := DartLean.DistributiveSerial.exists_stephenson h104 u.val v.val
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h2
    refine ⟨r, Submodule.mem_span_singleton.mpr ⟨a, ?_⟩,
      Submodule.mem_span_singleton.mpr ⟨b, ?_⟩⟩
    · rw [← map_smul, ← map_smul]; congr 1; exact Subtype.ext ha
    · rw [← map_smul, ← map_smul]; congr 1; exact Subtype.ext hb
  -- `Q` is finitely generated, hence cyclic
  have hAfin : Module.Finite R A := Module.Finite.iff_fg.mpr hA
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := Q)
  obtain ⟨z, hz⟩ := exists_span_eq hQ s
  obtain ⟨a, rfl⟩ := K.mkQ_surjective z
  -- Nakayama: `A = R a`
  set N : Submodule R A := R ∙ a
  have hNK : N ⊔ K = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : K.mkQ w ∈ R ∙ K.mkQ a := by rw [← hz, hs]; exact Submodule.mem_top
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hw
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at ht
    have : w = t • a - (t • a - w) := by abel
    rw [this]
    exact sub_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩))
      (Submodule.mem_sup_right ht)
  have hNtop : N = ⊤ := by
    have hfg : (⊤ : Submodule R (A ⧸ N)).FG := Module.Finite.fg_top
    have hbot := Submodule.FG.eq_bot_of_le_jacobson_smul hfg (by
      intro w _
      obtain ⟨w, rfl⟩ := N.mkQ_surjective w
      have hw : w ∈ N ⊔ K := hNK ▸ Submodule.mem_top
      obtain ⟨n, hn, k, hk, rfl⟩ := Submodule.mem_sup.mp hw
      have hn0 : N.mkQ n = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hn
      rw [map_add, hn0, zero_add]
      have : N.mkQ k ∈ Submodule.map N.mkQ K := Submodule.mem_map_of_mem hk
      rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at this)
    rw [eq_top_iff]
    intro w _
    have hw : N.mkQ w ∈ (⊥ : Submodule R (A ⧸ N)) := hbot ▸ Submodule.mem_top
    exact (Submodule.Quotient.mk_eq_zero N).mp ((Submodule.mem_bot R).mp hw)
  refine ⟨a.val, ?_⟩
  apply le_antisymm
  · intro w hw
    have : (⟨w, hw⟩ : A) ∈ N := hNtop ▸ Submodule.mem_top
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp this
    rw [Submodule.mem_span_singleton]
    exact ⟨t, congrArg Subtype.val ht⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact a.property

end DistribBezout

/-- **`T_100469`**: a semilocal right distributive ring is right Bézout. -/
@[dart_ring_theorem]
theorem T_100469 {R : Type*} [Ring R] :
    P_24 R ∧ P_104.right R → P_67.right R :=
  fun ⟨h24, h104⟩ => DistribBezout.isBezout_of_P_24_of_P_104_left (P_24.symmetric h24) h104

/-- Mirror of `T_100469`: a semilocal left distributive ring is left Bézout. -/
theorem T_100469_left {R : Type*} [Ring R] (h24 : P_24 R) (h104 : P_104.left R) : P_67.left R :=
  DistribBezout.isBezout_of_P_24_of_P_104_left h24 h104

end DartLean
