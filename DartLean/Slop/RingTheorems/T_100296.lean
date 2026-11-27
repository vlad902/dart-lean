module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.Injectivity.NYTheorem422
public import DartLean.Slop.RingTheorems.T_417
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_9
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.RingProperties.P_20.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100296` — Rutter: ACC annihilators + P-injective: left Artinian ⟺ left socle f.g.

**Citation** (`T_100296/CITE.yaml`): E. A. Rutter, Jr., *Rings with the principal extension
property*, Comm. Algebra 3 (1975), the (single, unnumbered) Theorem, part (b): a ring with ACC on
annihilator left ideals and the left principal extension property (= left P-injective) is left
Artinian iff its left socle is finitely generated.

The entry reads "ring is principally injective on the left AND ring is Artinian on the left <==>
ring is ACC annihilator on the left AND ring is principally injective on the left AND ring is
finitely generated socle on the left"; on the left-hand side Rutter's ACC hypothesis is implied by
left Artinian (`T_9`, `T_10`, `T_116`).

Proof of `⟸` (Rutter's argument, elementwise).  `J` is nilpotent
(`isNilpotent_jacobson_of_pInjective`) and `R` is right Artinian (`T_417_core`), hence
semiprimary, with complete sets of local idempotents on both sides.  Rutter's counting (part (c)
of his theorem) is done with annihilator "types": every simple right module is `kR` for a minimal
left ideal `Rk` (`RutterPEP.exists_atom_coreR`), and N-Y 2.21(b) makes the type map injective, so
every simple left module is a minimal left ideal (`RutterPEP.exists_kasch`, left Kasch).  With
the Kasch elements and left P-injectivity, every `x` with `xJ = 0` lies in the left socle
(`RutterPEP.mem_socle_of_mul_jacobson`, i.e. `Sr ⊆ Sl`), so `l(J)` is a Noetherian left module
when `Sl` is f.g.; the filtration `l(Jᵐ)` (finite subsets from ACC on right annihilators)
then gives left Noetherian (`RutterPEP.isNoetherianRing_of_leftAnn`), and Hopkins–Levitzki gives
left Artinian. -/

namespace RutterPEP

variable {S : Type u} [Ring S]

/-- A proper left ideal containing `1 - e` lies in `topKernel S e` when the latter is maximal. -/
theorem le_topKernel {e : S} (he : IsIdempotentElem e) (hmax : (topKernel S e).IsMaximal)
    {I : Ideal S} (h1e : 1 - e ∈ I) (hI : I ≠ ⊤) : I ≤ topKernel S e := by
  intro x hx
  by_contra hxT
  obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv hxT
  have hie : i * e ∈ Ring.jacobson S := mem_topKernel.mp hi
  have hxe : x * e ∈ I := by
    have : x * e = x - x * (1 - e) := by noncomm_ring
    rw [this]; exact I.sub_mem hx (I.mul_mem_left x h1e)
  have hmem : (1 - i * e) * e ∈ I := by
    have : (1 - i * e) * e = y * (x * e) := by
      calc (1 - i * e) * e = e - i * (e * e) := by noncomm_ring
        _ = e - i * e := by rw [he.eq]
        _ = y * (x * e) := by
          rw [show e - i * e = (y * x + i) * e - i * e by rw [hyi, one_mul]]
          noncomm_ring
    rw [this]; exact I.mul_mem_left y hxe
  have hu : IsUnit (1 - i * e) := by
    have := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hie) (-1)
    simpa [sub_eq_add_neg] using this
  obtain ⟨u, hu⟩ := hu
  have heI : e ∈ I := by
    have := I.mul_mem_left (↑u⁻¹ : S) hmem
    rwa [← mul_assoc, ← hu, Units.inv_mul, one_mul] at this
  exact hI ((Ideal.eq_top_iff_one I).mpr (by simpa using I.add_mem heI h1e))

/-- In `S`, with `topKernel S e` maximal: if `w e = w ∉ J` then `e ∈ S w + J`. -/
theorem exists_eq_mul_add {e w : S} (hmax : (topKernel S e).IsMaximal) (hw : w * e = w)
    (hwJ : w ∉ Ring.jacobson S) : ∃ s : S, ∃ j ∈ Ring.jacobson S, e = s * w + j := by
  have hwT : w ∉ topKernel S e := by rw [mem_topKernel, hw]; exact hwJ
  obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv hwT
  refine ⟨y, i * e, mem_topKernel.mp hi, ?_⟩
  calc e = (y * w + i) * e := by rw [hyi, one_mul]
    _ = y * (w * e) + i * e := by noncomm_ring
    _ = y * w + i * e := by rw [hw]

/-- With a complete set of idempotents whose top kernels are maximal, a nonzero `y` with
`J y = 0` has some `eᵢ y ≠ 0` generating a minimal left ideal. -/
theorem exists_isAtom {n : ℕ} {e : Fin n → S} (he : CompleteOrthogonalIdempotents e)
    (hmax : ∀ i, (topKernel S (e i)).IsMaximal) {y : S} (hy : y ≠ 0)
    (hJy : ∀ j ∈ Ring.jacobson S, j * y = 0) :
    ∃ i, e i * y ≠ 0 ∧ IsAtom (Ideal.span ({e i * y} : Set S)) := by
  have : ∃ i, e i * y ≠ 0 := by
    by_contra h
    push Not at h
    apply hy
    calc y = (∑ i, e i) * y := by rw [he.complete, one_mul]
      _ = ∑ i, e i * y := Finset.sum_mul _ _ _
      _ = 0 := by simp [h]
  obtain ⟨i, hi⟩ := this
  refine ⟨i, hi, MinInjKasch.isAtom_span_of_forall hi fun s hs => ?_⟩
  have hsT : s ∉ topKernel S (e i) := by
    rw [mem_topKernel]
    intro hJ
    apply hs
    rw [← mul_assoc, hJy _ hJ]
  obtain ⟨c, t, ht, hct⟩ := (hmax i).exists_inv hsT
  refine ⟨c, ?_⟩
  have hte : t * e i * y = 0 := hJy _ (mem_topKernel.mp ht)
  calc c * (s * (e i * y)) = (c * s + t) * (e i * y) - t * e i * y := by noncomm_ring
    _ = e i * y := by rw [hct, one_mul, hte, sub_zero]

/-- With `J` nilpotent, every nonzero `y` has a multiple `a y ≠ 0` killed by `J`. -/
theorem exists_mul_ne_zero_jacobson_mul (hJ : IsNilpotent (Ring.jacobson S)) {y : S}
    (hy : y ≠ 0) : ∃ a : S, a * y ≠ 0 ∧ ∀ j ∈ Ring.jacobson S, j * (a * y) = 0 := by
  classical
  obtain ⟨N, hN⟩ := hJ
  have hex : ∃ m, ∀ a ∈ Ring.jacobson S ^ m, a * y = 0 :=
    ⟨N, fun a ha => by rw [hN] at ha; simp [(Submodule.mem_bot S).mp ha]⟩
  have hm := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have := hm 1 (by rw [h0, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    exact hy (by simpa using this)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hnot := Nat.find_min hex (show k < Nat.find hex by omega)
  push Not at hnot
  obtain ⟨a, ha, hay⟩ := hnot
  refine ⟨a, hay, fun j hj => ?_⟩
  rw [← mul_assoc]
  apply hm
  rw [hk]
  exact mul_pow_le_pow_succ (Ring.jacobson S) k (Submodule.mul_mem_mul hj ha)

/-- The socle is closed under right multiplication. -/
theorem mul_mem_socle {w : S} (hw : IsAtom (Ideal.span ({w} : Set S))) (s : S) :
    w * s ∈ Ring.socle S := by
  by_cases h0 : w * s = 0
  · rw [h0]; exact (Ring.socle S).zero_mem
  have hat : IsAtom (Ideal.span ({w * s} : Set S)) := by
    refine MinInjKasch.isAtom_span_of_forall h0 fun b hb => ?_
    have hbw : b * w ≠ 0 := fun h => hb (by rw [← mul_assoc, h, zero_mul])
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
      (MinInjKasch.mem_span_of_isAtom hw (Ideal.mem_span_singleton'.mpr ⟨b, rfl⟩) hbw)
    exact ⟨c, by rw [← mul_assoc, ← mul_assoc, mul_assoc c, hc]⟩
  rw [socle_eq_sSup_atoms]
  exact (le_sSup (s := {p : Ideal S | IsAtom p}) hat) (Ideal.subset_span (Set.mem_singleton _))

section Kasch

variable {R : Type u} [Ring R]

open MinInjKasch

/-- Every simple right module `R ⧸ T` has the annihilator of `kR` for a minimal left ideal `Rk`
(left mininjective, `J` nilpotent, complete sets of local idempotents on both sides). -/
theorem exists_atom_coreR (hmi : MinInjective R) (hJ : IsNilpotent (Ring.jacobson R)) {n : ℕ}
    {e : Fin n → R} (he : CompleteOrthogonalIdempotents e)
    (hmax : ∀ i, (topKernel R (e i)).IsMaximal) {n' : ℕ} {e' : Fin n' → Rᵐᵒᵖ}
    (he' : CompleteOrthogonalIdempotents e') (hmax' : ∀ i, (topKernel Rᵐᵒᵖ (e' i)).IsMaximal)
    {T : Ideal Rᵐᵒᵖ} (hT : T.IsMaximal) :
    ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧
      ∀ x : R, (∀ r : R, k * r * x = 0) ↔ ∀ r : Rᵐᵒᵖ, op x * r ∈ T := by
  obtain ⟨i, hiT⟩ : ∃ i, e' i ∉ T := by
    by_contra h
    push Not at h
    apply hT.ne_top
    rw [Ideal.eq_top_iff_one, ← he'.complete]
    exact T.sum_mem fun i _ => h i
  set f : R := unop (e' i) with hfdef
  have hef : e' i = op f := by rw [hfdef, op_unop]
  have hff : f * f = f := by
    have := congrArg unop (he'.idem i).eq
    simpa [hfdef] using this
  have hf0 : f ≠ 0 := fun h => hiT (by rw [hef, h, op_zero]; exact T.zero_mem)
  obtain ⟨a, haf, hJaf⟩ := exists_mul_ne_zero_jacobson_mul hJ hf0
  obtain ⟨l, hl0, hat⟩ := exists_isAtom he hmax haf hJaf
  set k := e l * (a * f) with hkdef
  have hkf : k * f = k := by rw [hkdef, mul_assoc, mul_assoc, hff]
  have hk0 : k ≠ 0 := hl0
  have hkJ : ∀ j ∈ Ring.jacobson R, k * j = 0 := fun j hj => by
    have := jacobson_mul_eq_zero_of_isAtom (R := Rᵐᵒᵖ)
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj) (isAtom_op hmi hat)
    simpa using congrArg unop this
  have hJT : ∀ j ∈ Ring.jacobson R, op j ∈ T := fun j hj => by
    have := hT
    exact Ring.jacobson_le_of_isMaximal T (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj)
  -- the right-local step for `f`
  have hloc : ∀ w : R, f * w = w → w ∉ Ring.jacobson R →
      ∃ s : R, ∃ j ∈ Ring.jacobson R, f = w * s + j := by
    intro w hw hwJ
    obtain ⟨s, j, hj, hsj⟩ := exists_eq_mul_add (S := Rᵐᵒᵖ) (hmax' i) (w := op w)
      (by rw [hef, ← op_mul, hw]) (fun h => hwJ (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp h))
    refine ⟨unop s, unop j, TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hj, ?_⟩
    have := congrArg unop hsj
    simpa [hef] using this
  refine ⟨k, hat, fun x => ⟨fun hk r => ?_, fun h r => ?_⟩⟩
  · obtain ⟨y, t, ht, hyt⟩ := hT.exists_inv hiT
    rw [show op x * r = op x * r * (y * e' i + t) by rw [hyt, mul_one], mul_add]
    refine T.add_mem ?_ (T.mul_mem_left _ ht)
    have hw : op x * r * (y * e' i) = op (f * (unop y * unop r * x)) := by
      rw [hef]; apply unop_injective; simp [mul_assoc]
    rw [hw]
    set w := f * (unop y * unop r * x)
    by_cases hwJ : w ∈ Ring.jacobson R
    · exact hJT w hwJ
    · exfalso
      obtain ⟨s, j, hj, hsj⟩ := hloc w (by rw [← mul_assoc, hff]) hwJ
      apply hk0
      calc k = k * f := hkf.symm
        _ = k * w * s + k * j := by rw [hsj]; noncomm_ring
        _ = 0 := by
          rw [hkJ j hj, add_zero]
          have : k * w = k * (unop y * unop r) * x := by
            rw [show w = f * (unop y * unop r * x) from rfl, ← mul_assoc, hkf, ← mul_assoc]
          rw [this, hk, zero_mul]
  · by_contra hne
    set w := f * r * x
    have hkw : k * r * x = k * w := by
      rw [show w = f * r * x from rfl, ← mul_assoc, ← mul_assoc, hkf]
    have hwT : op w ∈ T := by
      have := h (op (f * r))
      rwa [← op_mul] at this
    by_cases hwJ : w ∈ Ring.jacobson R
    · exact hne (by rw [hkw, hkJ w hwJ])
    · obtain ⟨s, j, hj, hsj⟩ := hloc w (by rw [show w = f * r * x from rfl, ← mul_assoc,
        ← mul_assoc, hff]) hwJ
      apply hiT
      rw [hef, hsj, op_add, op_mul]
      exact T.add_mem (T.mul_mem_left _ hwT) (hJT j hj)

/-- **Left Kasch, elementwise (Rutter's counting).**  Over a semilocal left mininjective ring with
`J` nilpotent and complete sets of local idempotents on both sides, every maximal left ideal is
`l(w)` for a generator `w` of a minimal left ideal.

The types (annihilators) of the minimal left ideals form a subset `A` of the finite set `M` of
types of simple left modules; `P ↦ tL(k_P)`, where `k_P R` realizes the type `P` of a simple right
module (`exists_atom_coreR`), is an injection `M → A` by N-Y 2.21(b)
(`typeR_eq_of_typeL_eq`), so `A = M`. -/
theorem exists_kasch (hmi : MinInjective R) (hJ : IsNilpotent (Ring.jacobson R)) (h24 : P_24 R)
    {n : ℕ} {e : Fin n → R} (he : CompleteOrthogonalIdempotents e)
    (hmax : ∀ i, (topKernel R (e i)).IsMaximal) {n' : ℕ} {e' : Fin n' → Rᵐᵒᵖ}
    (he' : CompleteOrthogonalIdempotents e') (hmax' : ∀ i, (topKernel Rᵐᵒᵖ (e' i)).IsMaximal)
    {m : Ideal R} (hm : m.IsMaximal) :
    ∃ w : R, IsAtom (Ideal.span ({w} : Set R)) ∧ ∀ x : R, x * w = 0 ↔ x ∈ m := by
  classical
  let tL : R → Set R := fun k => {x | ∀ r, x * r * k = 0}
  let A : Set (Set R) := {P | ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ P = tL k}
  let M : Set (Set R) := {P | ∃ m : Ideal R, m.IsMaximal ∧ P = {x | ∀ r, x * r ∈ m}}
  have hMfin : M.Finite := finite_setOf_coreL h24
  have hAM : A ⊆ M := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨leftAnnihilator ({k} : Set R), isMaximal_leftAnnihilator_of_isAtom hk, ?_⟩
    ext x
    simp [tL, mem_leftAnnihilator]
  have hchoose : ∀ P : M, ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧
      ∀ x : R, (∀ r, k * r * x = 0) ↔ x ∈ (P : Set R) := by
    rintro ⟨P, m', hm', rfl⟩
    obtain ⟨T, hT, hmT⟩ := exists_isMaximal_coreR_eq h24 hm'
    obtain ⟨k, hk, hkT⟩ := exists_atom_coreR hmi hJ he hmax he' hmax' hT
    exact ⟨k, hk, fun x => by rw [hkT, ← hmT]; rfl⟩
  choose κ hκa hκ using hchoose
  let g : M → A := fun P => ⟨tL (κ P), κ P, hκa P, rfl⟩
  have hginj : Function.Injective g := by
    intro P Q hPQ
    have htype : ∀ x : R, (∀ r, x * r * κ P = 0) ↔ ∀ r, x * r * κ Q = 0 := fun x => by
      have := congrArg (fun S : A => x ∈ (S : Set R)) hPQ
      simpa [g, tL] using this
    apply Subtype.ext
    ext x
    rw [← hκ P, ← hκ Q]
    exact typeR_eq_of_typeL_eq hmi h24 (hκa P) (hκa Q) htype x
  have hfinA : A.Finite := hMfin.subset hAM
  have hcard : M.ncard ≤ A.ncard := by
    have := hfinA.to_subtype
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective g hginj
  have hAeq : A = M := Set.eq_of_subset_of_ncard_le hAM hcard hMfin
  have hmM : {x : R | ∀ r, x * r ∈ m} ∈ M := ⟨m, hm, rfl⟩
  rw [← hAeq] at hmM
  obtain ⟨k, hk, hkeq⟩ := hmM
  obtain ⟨w, hw, hw0, hwm⟩ := exists_mem_span_leftAnn_eq h24 hm hk (fun x => by
    have := congrArg (x ∈ ·) hkeq
    simpa [tL] using this)
  refine ⟨w, ?_, hwm⟩
  rw [le_antisymm (span_singleton_le_iff.2 hw)
    (span_singleton_le_iff.2 (mem_span_of_isAtom hk hw hw0))]
  exact hk

/-- The right-local step for an idempotent `e'` of `Rᵐᵒᵖ` with maximal top kernel, read in `R`:
if `f w = w ∉ J` (`f = unop e'`) then `f ∈ wR + J`. -/
theorem exists_eq_mul_add_op {e' : Rᵐᵒᵖ} (hmax' : (topKernel Rᵐᵒᵖ e').IsMaximal) {w : R}
    (hw : unop e' * w = w) (hwJ : w ∉ Ring.jacobson R) :
    ∃ s : R, ∃ j ∈ Ring.jacobson R, unop e' = w * s + j := by
  obtain ⟨s, j, hj, hsj⟩ := exists_eq_mul_add (S := Rᵐᵒᵖ) hmax' (w := op w)
    (by rw [← op_unop e', ← op_mul, hw])
    (fun h => hwJ (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp h))
  refine ⟨unop s, unop j, TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hj, ?_⟩
  have := congrArg unop hsj
  simpa using this

/-- **Rutter (c), the half needed: `Sr ⊆ Sl`.**  In a left P-injective ring as above, every
`x` with `x J = 0` lies in the left socle. -/
theorem mem_socle_of_mul_jacobson (hpi : P_95.left R) (hmi : MinInjective R)
    (hJ : IsNilpotent (Ring.jacobson R)) (h24 : P_24 R)
    {n : ℕ} {e : Fin n → R} (he : CompleteOrthogonalIdempotents e)
    (hmax : ∀ i, (topKernel R (e i)).IsMaximal) {n' : ℕ} {e' : Fin n' → Rᵐᵒᵖ}
    (he' : CompleteOrthogonalIdempotents e') (hmax' : ∀ i, (topKernel Rᵐᵒᵖ (e' i)).IsMaximal)
    {x : R} (hx : ∀ j ∈ Ring.jacobson R, x * j = 0) : x ∈ Ring.socle R := by
  have hsum' : ∑ l, unop (e' l) = 1 := by
    rw [← Finset.unop_sum, he'.complete, unop_one]
  have hx' : x = ∑ i, ∑ l, e i * x * unop (e' l) := by
    calc x = (∑ i, e i) * x * (∑ l, unop (e' l)) := by rw [he.complete, hsum', one_mul, mul_one]
      _ = ∑ i, ∑ l, e i * x * unop (e' l) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
  rw [hx']
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun l _ => ?_
  set f := unop (e' l) with hfdef
  have hff : f * f = f := by
    have := congrArg unop (he'.idem l).eq
    simpa [hfdef] using this
  set z := e i * x * f with hzdef
  by_cases hz0 : z = 0
  · rw [hz0]; exact (Ring.socle R).zero_mem
  obtain ⟨w, hw, hwm⟩ := exists_kasch hmi hJ h24 he hmax he' hmax' (hmax i)
  have hle : leftAnnihilator ({z} : Set R) ≤ topKernel R (e i) := by
    refine le_topKernel (he.idem i) (hmax i) ?_ ?_
    · rw [mem_leftAnnihilator_singleton, hzdef, ← mul_assoc, ← mul_assoc, sub_mul, one_mul,
        (he.idem i).eq, sub_self, zero_mul, zero_mul]
    · intro htop
      have : (1 : R) ∈ leftAnnihilator ({z} : Set R) := htop ▸ trivial
      exact hz0 (by simpa using mem_leftAnnihilator_singleton.mp this)
  obtain ⟨c, hc⟩ := (P_95_iff R).mp hpi z w fun y hy =>
    (hwm y).mpr (hle (mem_leftAnnihilator_singleton.mpr hy))
  have hw0 : w ≠ 0 := fun h => hw.1 (by rw [h]; simp)
  have hxJ : ∀ j ∈ Ring.jacobson R, z * j = 0 := fun j hj => by
    have := hx (f * j) ((Ring.jacobson R).mul_mem_left f hj)
    simp only [hzdef, mul_assoc, this, mul_zero]
  have hzf : z * f = z := by rw [hzdef, mul_assoc, hff]
  have hfcJ : f * c ∉ Ring.jacobson R := by
    intro h
    apply hw0
    rw [hc, ← hzf, mul_assoc]
    exact hxJ _ h
  obtain ⟨s, j, hj, hsj⟩ := exists_eq_mul_add_op (hmax' l) (w := f * c)
    (by rw [← hfdef, ← mul_assoc, hff]) hfcJ
  rw [← hfdef] at hsj
  have hzw : z = w * s := by
    calc z = z * f := hzf.symm
      _ = z * (f * c * s + j) := by rw [← hsj]
      _ = z * (f * c) * s + z * j := by noncomm_ring
      _ = w * s := by rw [hxJ j hj, add_zero, ← mul_assoc z f c, hzf, hc]
  rw [hzw]
  exact mul_mem_socle hw s

/-- **Left Noetherian from the left-annihilator filtration** (left-module mirror of
`NY422.isNoetherian_op`): `J` nilpotent, ACC on right annihilators and `l(J)` a Noetherian left
module.  For `l(Jᵐ) = l(F)` with `F ⊆ Jᵐ` finite, `y ↦ (y f)_{f ∈ F}` embeds
`l(Jᵐ⁺¹)/l(Jᵐ)` into `l(J)^F`. -/
theorem isNoetherianRing_of_leftAnn (hJ : IsNilpotent (Ring.jacobson R)) (h89r : P_89.right R)
    (hSN : IsNoetherian R (leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R))) :
    IsNoetherianRing R := by
  classical
  set J := Ring.jacobson R
  have step : ∀ m : ℕ, IsNoetherian R (leftAnnihilator ((J ^ m : Ideal R) : Set R)) := by
    intro m
    induction m with
    | zero =>
      have : leftAnnihilator ((J ^ 0 : Ideal R) : Set R) = ⊥ := by
        ext a
        simp only [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_coe, mem_leftAnnihilator,
          Set.mem_univ, true_implies, Submodule.mem_bot]
        exact ⟨fun h => by simpa using h 1, fun h x => by rw [h, zero_mul]⟩
      rw [this]; infer_instance
    | succ m ih =>
      obtain ⟨F, hFX, hF⟩ := NY422.exists_finset_rightAnn (R := Rᵐᵒᵖ) h89r
        (op '' ((J ^ m : Ideal R) : Set R))
      have hFm : ∀ f ∈ F, unop f ∈ J ^ m := fun f hf => by
        obtain ⟨g, hg, rfl⟩ := hFX hf
        simpa using hg
      have hle : leftAnnihilator ((J ^ m : Ideal R) : Set R) ≤
          leftAnnihilator ((J ^ (m + 1) : Ideal R) : Set R) := fun a ha =>
        mem_leftAnnihilator.mpr fun x hx =>
          mem_leftAnnihilator.mp ha x (Ideal.pow_le_pow_right (Nat.le_succ m) hx)
      have hmapS : ∀ f ∈ F, ∀ y ∈ leftAnnihilator ((J ^ (m + 1) : Ideal R) : Set R),
          y * unop f ∈ leftAnnihilator ((J : Ideal R) : Set R) := fun f hf y hy =>
        mem_leftAnnihilator.mpr fun j hj => by
          rw [mul_assoc]
          refine mem_leftAnnihilator.mp hy _ ?_
          rw [Submodule.pow_succ]
          exact Submodule.mul_mem_mul (hFm f hf) hj
      let φ : leftAnnihilator ((J ^ (m + 1) : Ideal R) : Set R) →ₗ[R]
          (F → leftAnnihilator ((J : Ideal R) : Set R)) :=
        { toFun := fun y f => ⟨y.val * unop f.val, hmapS f.val f.property y.val y.property⟩
          map_add' := fun x y => by funext f; ext; simp [add_mul]
          map_smul' := fun r x => by funext f; ext; simp [mul_assoc] }
      refine isNoetherian_of_range_eq_ker (Submodule.inclusion hle) φ ?_
      ext x
      rw [Submodule.range_inclusion, Submodule.mem_comap, LinearMap.mem_ker]
      constructor
      · intro hx
        funext f
        ext
        exact mem_leftAnnihilator.mp hx _ (hFm f.val f.property)
      · intro hx
        refine mem_leftAnnihilator.mpr fun a ha => ?_
        have key := hF (op x.val) (fun f hf => by
          have := congrArg (fun g => ((g ⟨f, hf⟩ : leftAnnihilator _) : R)) hx
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
            ZeroMemClass.coe_zero] at this
          apply unop_injective
          simpa using this) (op a) ⟨a, ha, rfl⟩
        simpa using congrArg unop key
  obtain ⟨n, hn⟩ := hJ
  have := step n
  have htop : leftAnnihilator ((J ^ n : Ideal R) : Set R) = ⊤ := by
    rw [hn]
    ext a
    simp
  rw [htop] at this
  exact isNoetherian_top_iff.mp this

end Kasch

end RutterPEP

variable {R : Type u} [Ring R]

/-- Rutter's equivalence: with ACC on left annihilators and left P-injectivity, `R` is left
Artinian iff its left socle is finitely generated. -/
theorem T_100296_iff (h89 : P_89.left R) (h95 : P_95.left R) : P_63.left R ↔ P_99.left R := by
  constructor
  · intro h63
    have : IsArtinianRing R := h63
    exact IsNoetherian.noetherian (Ring.socle R)
  · intro h99
    have hJ := isNilpotent_jacobson_of_pInjective h89 h95
    have hRA : IsArtinianRing Rᵐᵒᵖ := T_417_core h89 h95
    have hsp : IsSemiprimaryRing R :=
      (SymmetricRingProperty.symmetric_iff R P_20).mpr (inferInstance : IsSemiprimaryRing Rᵐᵒᵖ)
    have h24 : P_24 R := by
      have := IsSemiprimaryRing.isSemisimpleRing (R := R)
      change IsArtinianRing (R ⧸ Ring.jacobson R)
      infer_instance
    have hmi : MinInjKasch.MinInjective R := MinInjKasch.minInjective_of_P_95 h95
    obtain ⟨n, e, he, hmax⟩ :=
      DartLean.exists_completeOrthogonalIdempotents_isMaximal_topKernel R
    have hspo : IsSemiprimaryRing Rᵐᵒᵖ := inferInstance
    obtain ⟨n', e', he', hmax'⟩ :=
      DartLean.exists_completeOrthogonalIdempotents_isMaximal_topKernel Rᵐᵒᵖ
    have h89r : P_89.right R :=
      ((T_116_mirror (R := Rᵐᵒᵖ)).mp (T_10 (R := Rᵐᵒᵖ) (inferInstance : IsNoetherianRing Rᵐᵒᵖ))).1
    have hsocN : IsNoetherian R (Ring.socle R) := by
      have : Module.Finite R (Ring.socle R) := Module.Finite.iff_fg.mpr h99
      exact (IsSemisimpleModule.finite_tfae.out 1 2).mp this
    have hle : leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R) ≤ Ring.socle R := fun x hx =>
      RutterPEP.mem_socle_of_mul_jacobson h95 hmi hJ h24 he hmax he' hmax'
        (fun j hj => mem_leftAnnihilator.mp hx j hj)
    have hSN : IsNoetherian R (leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R)) :=
      isNoetherian_of_le hle
    have hnoeth : IsNoetherianRing R := RutterPEP.isNoetherianRing_of_leftAnn hJ h89r hSN
    exact (IsSemiprimaryRing.isNoetherian_iff_isArtinian (R := R) (M := R)).mp hnoeth

/-- **T_100296** (Rutter 1975, Theorem (b)): a left P-injective ring is left Artinian iff it has
ACC on left annihilators and a finitely generated left socle. -/
@[dart_ring_theorem]
theorem T_100296 :
    P_95.left R ∧ P_63.left R ↔ P_89.left R ∧ P_95.left R ∧ P_99.left R :=
  ⟨fun ⟨h95, h63⟩ =>
    have h89 : P_89.left R := (T_116_mirror.mp (T_10 (T_9 h63))).1
    ⟨h89, h95, (T_100296_iff h89 h95).mp h63⟩,
   fun ⟨h89, h95, h99⟩ => ⟨h95, (T_100296_iff h89 h95).mpr h99⟩⟩

end DartLean
