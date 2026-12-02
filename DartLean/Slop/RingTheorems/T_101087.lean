module

public import DartLean.Slop.RingProperties.P_148.Meta
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.Localization.GoldieQuotient
public import DartLean.Slop.RingTheorems.T_30
public import DartLean.Slop.FPF.FPFNoetherianSemiprime

@[expose] public section

universe u

namespace DartLean

/-! # `T_101087` — semiprime ∧ orthogonally finite ∧ FPF (L) ∧ max (L) ⟹ semisimple

**Proof.**  Call a central idempotent `v` *good* if the left ideal `R v` is a semisimple left
`R`-module; `R v` has the same submodules as the factor ring `vRv = Rv`, so `v` is good iff
`vRv` is a semisimple ring (`isSemisimpleModule_span`).
1. For a central idempotent `v`, the factor ring `vRv` is again semiprime (`MP_7_P_11`), left max
   (`MP_7_P_148`) and left FPF (`DartLean.FPFNoetherianSemiprime.P_79_left_corner`; Faith–Page, *FPF Ring Theory*, 3.4(2)): a finitely
   generated faithful `vRv`-module `M` gives the faithful finitely generated `R`-module
   `M × R(1 - v)`, and multiplying a surjection `(M × R(1-v))ⁿ → R` by `v` gives `Mⁿ → vRv`.
2. If `vRv` has no central idempotents besides `0, 1` it is prime (semiprime left FPF,
   `FPFGoldie.P_9_of_fpf_of_P_38`, Faith–Page 3.4(1)), hence semisimple
   (`PrimeFPFMax.isSemisimpleRing`): `v` is good.
3. Otherwise `v = f + g` with `f, g` nonzero orthogonal central idempotents of `R`, and
   `R v = R f ⊕ R g`, so if `v` is bad then so is one of `f, g` (`step`).
4. If `1` were bad, step 3 iterated would give `1 = v₀ ≥ v₁ ≥ ⋯` bad with nonzero central
   differences `gₙ = vₙ - vₙ₊₁`, an infinite orthogonal family of nonzero central idempotents
   (`good_one`).  So `R = R · 1` is semisimple.

This avoids building the Faith–Page product decomposition (3.4(1)) explicitly; its finiteness
step is the descent in 4.  Only "no infinite orthogonal family of nonzero **central**
idempotents" is used (`FPFGoldie.NoInfCentralOrth`), which is weaker than orthogonally finite;
`isSemisimpleRing` records that form.

**No extra hypothesis**: the zero ring is semisimple.

**Citation.**  None: the argument combines Faith–Page, *FPF Ring Theory: Faithful Modules and
Generators of Mod-R*, LMS Lecture Note Series 88 (1984), Thm 3.4 with this project's
`PrimeFPFMax.isSemisimpleRing` (prime ∧ left FPF ∧ left max ⟹ semisimple), for which no source
was found.
-/

namespace PrimeFPFMax

open OreLocalization

variable {R : Type u} [Ring R]

/-- **Prime ∧ left FPF ∧ left max ⟹ semisimple.**  `R` is left Goldie (semiprime left FPF
without infinite central orthogonal families, Faith–Page 3.4(1) + 3.16), so its classical left
quotient ring `Q` exists.  A maximal submodule `N` of `Q` gives a simple module `Q ⧸ N`, which is
faithful: a nonzero annihilator is essential (prime), so contains a regular element, a unit of
`Q`.  Left FPF makes it a generator, so `R` is a quotient of `(Q ⧸ N)ⁿ`, hence semisimple
(Faith–Page, *FPF Ring Theory*, Prop. 2.8, mirrored). -/
theorem isSemisimpleRing [Nontrivial R] (h9 : P_9 R) (h79 : P_79.{u}.left R)
    (h148 : P_148.{u}.left R) : IsSemisimpleRing R := by
  have hsp : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := fun a ha =>
    Goldie.semiprime_of_prime h9 a ha
  obtain ⟨hdim, hacc⟩ := (FPFGoldie.P_86_left_and_right_of_fpf hsp h79
    (FPFGoldie.noInfCentralOrth_of_P_38 (DartLean.T_30 h9))).1
  have hns : IsLeftNonsingular R := Goldie.isLeftNonsingular_of_semiprime hsp hacc
  let _ : OreSet (nonZeroDivisors R) :=
    { ore_right_cancel := fun r₁ r₂ s hs => by
        refine ⟨1, ?_⟩
        have hzero : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hs, sub_self]
        rw [sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ hzero)]
      oreNum := fun r s => (Goldie.exists_ore hsp hacc hdim r s).choose_spec.choose
      oreDenom := fun r s => (Goldie.exists_ore hsp hacc hdim r s).choose
      ore_eq := fun r s => (Goldie.exists_ore hsp hacc hdim r s).choose_spec.choose_spec }
  let Q := OreLocalization (nonZeroDivisors R) R
  have hsmul : ∀ (r : R) (q : Q), r • q = GoldieQuotient.ι r * q := fun r q => by
    rw [← oreDiv_one_smul, smul_eq_mul]
    rfl
  have : Nontrivial Q := GoldieQuotient.ι_injective.nontrivial
  obtain ⟨N, hN⟩ := h148 Q inferInstance
  have : IsSimpleModule R (Q ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  -- the annihilator of `Q ⧸ N` is zero
  have hfaith : FaithfulSMul R (Q ⧸ N) := by
    refine ⟨fun {r₁ r₂} h => ?_⟩
    let I : Ideal R :=
      { carrier := {x | ∀ m : Q ⧸ N, x • m = 0}
        add_mem' := fun {x y} hx hy m => by rw [add_smul, hx m, hy m, add_zero]
        zero_mem' := fun m => zero_smul R m
        smul_mem' := fun r x hx m => by rw [smul_eq_mul, mul_smul, hx m, smul_zero] }
    have hI : r₁ - r₂ ∈ I := fun m => by rw [sub_smul, h m, sub_self]
    by_contra hne
    have hIne : I ≠ ⊥ := fun h0 => hne (sub_eq_zero.mp (by
      have := hI; rw [h0, Submodule.mem_bot] at this; exact this))
    have hIr : ∀ a ∈ I, ∀ r : R, a * r ∈ I := fun a ha r m => by
      rw [mul_smul, ha]
    obtain ⟨c, hcI, hc⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hsp hns hdim
      (Goldie.isEssential_of_prime h9 hIr hIne)
    obtain ⟨q, hq⟩ : ∃ q : Q, q ∉ N := by
      by_contra! hall
      exact hN.1 (eq_top_iff.mpr fun q _ => hall q)
    obtain ⟨u, hu⟩ := GoldieQuotient.isUnit_ι ⟨c, hc⟩
    have hq' : c • ((u⁻¹ : Qˣ) * q) = q := by
      rw [hsmul, ← mul_assoc]
      change GoldieQuotient.ι c * _ * q = q
      rw [← hu, Units.mul_inv, one_mul]
    apply hq
    rw [← Submodule.Quotient.mk_eq_zero, ← hq', Submodule.Quotient.mk_smul]
    exact hcI _
  obtain ⟨n, f, hf⟩ := h79 (Q ⧸ N) inferInstance hfaith
  exact IsSemisimpleModule.of_surjective f hf

end PrimeFPFMax

namespace SemiprimeFPFMax

open PIRegularSI

variable {R : Type u} [Ring R]

section CentralCorner

variable {v : R} (hv : IsIdempotentElem v) (hvc : v ∈ Set.center R)
include hv hvc

/-- The left ideal `R v` of a central idempotent is a semisimple left `R`-module when the factor
ring `vRv` is a semisimple ring (they have the same submodules). -/
theorem isSemisimpleModule_span (h : IsSemisimpleRing hv.Corner) :
    IsSemisimpleModule R (Submodule.span R {v}) := by
  have hcomm := Semigroup.mem_center_iff.mp hvc
  have hmem : ∀ x ∈ Submodule.span R {v}, x ∈ Subsemigroup.corner v := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_eq_mul, hcomm a]
    exact mul_mem_corner hv hvc a
  have : RingHomSurjective (cproj hv hvc) := ⟨fun q => ⟨q.val, cproj_corner hv hvc q⟩⟩
  let l : Submodule.span R {v} →ₛₗ[cproj hv hvc] hv.Corner :=
    { toFun := fun x => ⟨x.val, hmem x.val x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => Subtype.ext (by
        change r * x.val = v * r * x.val
        rw [← hcomm r, mul_assoc, Corner.mul_val hv ⟨x.val, hmem x.val x.property⟩]) }
  have hbij : Function.Bijective l := by
    refine ⟨fun x y hxy => Subtype.ext (congrArg (fun z : hv.Corner => z.val) hxy), fun q => ?_⟩
    refine ⟨⟨q.val, Submodule.mem_span_singleton.mpr ⟨q.val, ?_⟩⟩, rfl⟩
    rw [smul_eq_mul, Corner.val_mul hv q]
  exact (l.isSemisimpleModule_iff_of_bijective hbij).mpr h

end CentralCorner

/-- A central idempotent `v` is *good* when `R v` is a semisimple left `R`-module. -/
def Good (v : R) : Prop := IsSemisimpleModule R (Submodule.span R {v})

/-- `v` is a central idempotent. -/
def CI (v : R) : Prop := IsIdempotentElem v ∧ v ∈ Set.center R

/-- **The splitting step.**  A bad central idempotent `v` of a semiprime, left FPF, left max ring
is a sum of two nonzero orthogonal central idempotents, the first of which is bad. -/
theorem step (hsp : P_11 R) (h79 : P_79.{u}.left R) (h148 : P_148.{u}.left R) {v : R}
    (hv : CI v) (hbad : ¬ Good v) :
    ∃ f g : R, CI f ∧ CI g ∧ f ≠ 0 ∧ g ≠ 0 ∧ f * g = 0 ∧ f + g = v ∧ ¬ Good f := by
  obtain ⟨hvi, hvc⟩ := hv
  have hcomm := Semigroup.mem_center_iff.mp hvc
  -- `v ≠ 0`
  have hv0 : v ≠ 0 := by
    rintro rfl
    have : Subsingleton hvi.Corner := ⟨fun a b => Subtype.ext (by
      rw [← Corner.mul_val hvi a, ← Corner.mul_val hvi b, zero_mul, zero_mul])⟩
    exact hbad (isSemisimpleModule_span hvi hvc inferInstance)
  have hone : (1 : hvi.Corner).val = v := rfl
  have : Nontrivial hvi.Corner := ⟨⟨1, 0, fun h => hv0 (by
    rw [← hone, h]; rfl)⟩⟩
  have hsp' : P_11 hvi.Corner := MP_7_P_11 hvi hsp
  have h148' : P_148.{u}.left hvi.Corner := MP_7_P_148 hvi h148
  have h79' : P_79.{u}.left hvi.Corner := DartLean.FPFNoetherianSemiprime.P_79_left_corner hvi hvc h79
  -- the factor ring has a nontrivial central idempotent
  have h38 : ¬ P_38 hvi.Corner := fun h38 => hbad (isSemisimpleModule_span hvi hvc
    (PrimeFPFMax.isSemisimpleRing (FPFGoldie.P_9_of_fpf_of_P_38 hsp' h79' h38) h79' h148'))
  replace h38 : ¬ ∀ e : hvi.Corner, IsIdempotentElem e → (∀ x, e * x = x * e) →
      e = 0 ∨ e = 1 := h38
  push Not at h38
  obtain ⟨q, hqi, hqc, hq0, hq1⟩ := h38
  set f := q.val with hf
  have hfv : f * v = f := Corner.val_mul hvi q
  have hvf : v * f = f := Corner.mul_val hvi q
  have hfi : IsIdempotentElem f := congrArg Subtype.val hqi
  have hfc : f ∈ Set.center R := Semigroup.mem_center_iff.mpr fun r => by
    have := congrArg Subtype.val (hqc (cproj hvi hvc r))
    change f * (v * r) = (v * r) * f at this
    rw [← mul_assoc, hfv, ← hcomm r, mul_assoc, hvf] at this
    exact this.symm
  have hgi : IsIdempotentElem (v - f) := by
    unfold IsIdempotentElem
    rw [sub_mul, mul_sub, mul_sub, hvi.eq, hvf, hfv, hfi.eq, sub_self, sub_zero]
  have hgc : v - f ∈ Set.center R := (Subring.center R).sub_mem hvc hfc
  have hf0 : f ≠ 0 := fun h => hq0 (Subtype.ext h)
  have hg0 : v - f ≠ 0 := fun h => hq1 (Subtype.ext (by
    rw [← hf, hone]; exact (sub_eq_zero.mp h).symm))
  have hfg : f * (v - f) = 0 := by rw [mul_sub, hfv, hfi.eq, sub_self]
  have hgf : (v - f) * f = 0 := by rw [sub_mul, hvf, hfi.eq, sub_self]
  have hsum : f + (v - f) = v := add_sub_cancel f v
  by_cases hgood : Good f ∧ Good (v - f)
  · exfalso
    apply hbad
    have hspan : Submodule.span R {v} = Submodule.span R {f} ⊔ Submodule.span R {v - f} := by
      apply le_antisymm
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        have := add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self f))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (v - f)) :
            v - f ∈ Submodule.span R {f} ⊔ Submodule.span R {v - f})
        rwa [hsum] at this
      · refine sup_le ?_ ?_ <;> rw [Submodule.span_le, Set.singleton_subset_iff]
        · exact Submodule.mem_span_singleton.mpr ⟨f, by rw [smul_eq_mul, hfv]⟩
        · exact Submodule.mem_span_singleton.mpr ⟨v - f, by rw [smul_eq_mul, sub_mul, hvi.eq, hfv]⟩
    unfold Good
    rw [hspan]
    exact IsSemisimpleModule.sup hgood.1 hgood.2
  · rcases not_and_or.mp hgood with h | h
    · exact ⟨f, v - f, ⟨hfi, hfc⟩, ⟨hgi, hgc⟩, hf0, hg0, hfg, hsum, h⟩
    · exact ⟨v - f, f, ⟨hgi, hgc⟩, ⟨hfi, hfc⟩, hg0, hf0, hgf, by rw [add_comm, hsum], h⟩

/-- **The descent.**  In a semiprime, left FPF, left max ring without infinite orthogonal families
of nonzero central idempotents, `1` is good. -/
theorem good_one (hsp : P_11 R) (h79 : P_79.{u}.left R) (h148 : P_148.{u}.left R)
    (hcf : FPFGoldie.NoInfCentralOrth R) : Good (1 : R) := by
  by_contra h1
  let B := {v : R // CI v ∧ ¬ Good v}
  have hst : ∀ b : B, ∃ f g : R, CI f ∧ CI g ∧ f ≠ 0 ∧ g ≠ 0 ∧ f * g = 0 ∧ f + g = b.val ∧
      ¬ Good f := fun b => step hsp h79 h148 b.property.1 b.property.2
  choose F G hFc hGc hF0 hG0 hFG hFGs hFb using hst
  let seq : ℕ → B := fun n => Nat.rec ⟨1, ⟨IsIdempotentElem.one, Set.one_mem_center⟩, h1⟩
    (fun _ b => ⟨F b, hFc b, hFb b⟩) n
  have hseq : ∀ n, (seq (n + 1)).val = F (seq n) := fun n => rfl
  let g : ℕ → R := fun n => G (seq n)
  have hcen : ∀ {x : R}, CI x → ∀ y, x * y = y * x := fun hx y =>
    ((Semigroup.mem_center_iff.mp hx.2) y).symm
  have hFle : ∀ n, (seq (n + 1)).val * (seq n).val = (seq (n + 1)).val := fun n => by
    rw [hseq, ← hFGs (seq n), mul_add, (hFc _).1.eq, hFG, add_zero]
  have hGle : ∀ n, g n * (seq n).val = g n := fun n => by
    change G _ * _ = G _
    rw [← hFGs (seq n), mul_add, (hGc _).1.eq, hcen (hGc _) (F _), hFG, zero_add]
  have hFG' : ∀ n, (seq (n + 1)).val * g n = 0 := fun n => by rw [hseq]; exact hFG _
  have hmono : ∀ i m, (seq (i + m)).val * (seq i).val = (seq (i + m)).val := by
    intro i m
    induction m with
    | zero => exact (seq i).property.1.1.eq
    | succ m ih =>
      change (seq (i + m + 1)).val * (seq i).val = (seq (i + m + 1)).val
      have h := hFle (i + m)
      calc (seq (i + m + 1)).val * (seq i).val
          = (seq (i + m + 1)).val * (seq (i + m)).val * (seq i).val := by rw [h]
        _ = (seq (i + m + 1)).val * ((seq (i + m)).val * (seq i).val) := mul_assoc _ _ _
        _ = (seq (i + m + 1)).val := by rw [ih, h]
  have horth : ∀ i j, i < j → g j * g i = 0 := by
    intro i j hij
    obtain ⟨m, rfl⟩ : ∃ m, j = i + 1 + m := ⟨j - (i + 1), by omega⟩
    rw [← hGle (i + 1 + m), ← hmono (i + 1) m, mul_assoc, mul_assoc, hFG' i, mul_zero,
      mul_zero]
  refine hcf ⟨g, fun n => (hGc _).1, fun n x => hcen (hGc _) x, fun n => hG0 _,
    fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · rw [hcen (hGc _) (g j)]
    exact horth i j h
  · exact horth j i h

/-- **Semiprime ∧ left FPF ∧ left max ∧ no infinite orthogonal family of nonzero central
idempotents ⟹ semisimple.** -/
theorem isSemisimpleRing (hsp : P_11 R) (h79 : P_79.{u}.left R) (h148 : P_148.{u}.left R)
    (hcf : FPFGoldie.NoInfCentralOrth R) : IsSemisimpleRing R := by
  have : IsSemisimpleModule R (Submodule.span R {(1 : R)}) := good_one hsp h79 h148 hcf
  exact IsSemisimpleModule.of_surjective (Submodule.span R {(1 : R)}).subtype fun x =>
    ⟨⟨x, Submodule.mem_span_singleton.mpr ⟨x, mul_one x⟩⟩, rfl⟩

end SemiprimeFPFMax

open SemiprimeFPFMax in
/-- **T_101087** (side codes `0 ∧ 0 ∧ 2 ∧ 2 ⟹ 0`): a semiprime, orthogonally finite, left FPF,
left max ring is semisimple. -/
@[dart_ring_theorem]
theorem T_101087 {R : Type u} [Ring R] :
    P_11 R ∧ P_39 R ∧ P_79.{u}.left R ∧ P_148.{u}.left R → P_5 R := by
  rintro ⟨h11, h39, h79, h148⟩
  exact isSemisimpleRing h11 h79 h148 (FPFGoldie.noInfCentralOrth_of_P_39 h39)

/-- **T_101087, mirror** (side codes `0 ∧ 0 ∧ 3 ∧ 3 ⟹ 0`), by `T_101087` at `Rᵐᵒᵖ`: semiprime,
orthogonally finite and semisimple are left-right symmetric. -/
theorem T_101087_right {R : Type u} [Ring R] :
    P_11 R ∧ P_39 R ∧ P_79.{u}.right R ∧ P_148.{u}.right R → P_5 R := by
  rintro ⟨h11, h39, h79, h148⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_5).mpr
    (T_101087 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_11).mp h11,
      (SymmetricRingProperty.symmetric_iff' R P_39).mp h39, h79, h148⟩)

end DartLean
