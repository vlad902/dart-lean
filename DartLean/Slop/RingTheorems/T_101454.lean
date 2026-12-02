module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.FPF.FPFNoetherianSemiprime
public import DartLean.Slop.FPF.FPFOneSidedHereditary
public import DartLean.Slop.FPF.FPFSemiprimeGoldie
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

universe u

/-! # Noetherian symmetry for semiprime two-sided FPF rings

Decompose on the Noetherian side into directly irreducible central corners.
Each corner is prime by the corresponding result of Faith–Page. Left FPF
supplies bounds for the left orders in the classical quotient. Right FPF
forces these orders to equal the original ring, yielding invertibility of
nonzero two-sided ideals. Lenagan's argument then gives the restricted
minimum condition on the left and finite generation of left ideals.

Faith–Page, *FPF Ring Theory*, Theorems 3.4(1), 4.2B and 4.4, give the
decomposition, the bounded ring criterion, and the trace argument. The
argument here combines these to prove the stated rule.
-/

/-! ## The prime case

Left FPF puts a nonzero two-sided ideal in each principal left ideal generated
by a regular element. This bounds the left dual of each nonzero two-sided ideal
in the Goldie quotient. The right FPF trace argument then makes its left order
equal to the ring, so the two trace identities give invertibility. Lenagan's
theorem applies on the Noetherian side.
-/

namespace DartLean.FPFNoetherianPrime

open MulOpposite OreLocalization

variable {R : Type u} [Ring R]

/-- In a nontrivial left FPF ring, a left ideal containing a regular element
has nonzero two-sided core. -/
private theorem core_ne_bot_of_regular [Nontrivial R] (hf : P_79.{u}.left R)
    (L : Ideal R) {c : R} (hc : c ∈ L) (hr : c ∈ nonZeroDivisors R) :
    Lenagan.core L ≠ ⊥ := by
  intro hcore
  have hfaith : FaithfulSMul R (R ⧸ L) := ⟨fun {a b} h => by
    have hab : a - b ∈ Lenagan.core L := fun t => by
      have ht := h (Submodule.Quotient.mk t)
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.eq, smul_eq_mul, smul_eq_mul, ← sub_mul] at ht
      exact ht
    rw [hcore, Submodule.mem_bot] at hab
    exact sub_eq_zero.mp hab⟩
  have hzero (g : (R ⧸ L) →ₗ[R] R) : g = 0 := by
    have h1 : g (Submodule.Quotient.mk 1) = 0 := by
      apply hr.1
      change c • g (Submodule.Quotient.mk 1) = 0
      rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
        (Submodule.Quotient.mk_eq_zero L).mpr hc, map_zero]
    apply LinearMap.ext
    intro x
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective L x
    calc
      g (Submodule.Quotient.mk r) = g (r • Submodule.Quotient.mk 1) := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      _ = 0 := by rw [map_smul, h1, smul_zero]
  obtain ⟨n, f, hf⟩ := hf (R ⧸ L) inferInstance hfaith
  obtain ⟨v, hv⟩ := hf 1
  apply zero_ne_one (α := R)
  calc
    0 = ∑ k : Fin n, f (Pi.single k (v k)) := by
      symm
      apply Finset.sum_eq_zero
      intro k _
      exact LinearMap.congr_fun (hzero (f ∘ₗ LinearMap.single R (fun _ => R ⧸ L) k)) (v k)
    _ = 1 := by rw [← map_sum, Finset.univ_sum_single, hv]

section Fractions

variable [OreSet (nonZeroDivisors R)] [IsNoetherianRing Rᵐᵒᵖ]

local notation "Q" => OreLocalization (nonZeroDivisors R) R
local notation "ι" => (GoldieQuotient.ι : R →+* Q)

/-- A subring of the quotient ring contained in a single regular left
denominator is already contained in the original ring, by the right FPF trace. -/
private theorem bounded_subring_subset (hsemi : P_11 R) (hf : P_79.{u}.right R)
    (O : Subring Q) (hι : ∀ t : R, ι t ∈ O) {c : R}
    (hc : c ∈ nonZeroDivisors R) (hclear : ∀ q ∈ O, ι c * q ∈ Set.range ι) :
    (O : Set Q) ⊆ Set.range ι := by
  let X : Set R := {r | ∃ q ∈ O, ι r = ι c * q}
  have h0 : (0 : R) ∈ X := ⟨0, O.zero_mem, by simp⟩
  have hadd (a b : R) : a ∈ X → b ∈ X → a + b ∈ X := by
    rintro ⟨q, hq, ha⟩ ⟨p, hp, hb⟩
    exact ⟨q + p, O.add_mem hq hp, by rw [map_add, ha, hb, mul_add]⟩
  have hmul (a t : R) : a ∈ X → a * t ∈ X := by
    rintro ⟨q, hq, ha⟩
    exact ⟨q * ι t, O.mul_mem hq (hι t), by rw [map_mul, ha, mul_assoc]⟩
  have htrace := one_mem_trace hf hsemi X h0 hadd hmul ⟨1, O.one_mem, by simp⟩ hc
  intro q hq
  let K := ((RingHom.range ι).toAddSubgroup).comap (AddMonoidHom.mulRight q)
  have hle : AddSubgroup.closure {z : Q | ∃ p : Q,
      (∀ y ∈ X, p * ι y ∈ Set.range ι) ∧ ∃ y ∈ X, z = p * ι y} ≤ K := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨p, hp, y, ⟨z, hz, hy⟩, rfl⟩
    obtain ⟨x, hx⟩ := hclear (z * q) (O.mul_mem hz hq)
    have hpx := hp x ⟨z * q, O.mul_mem hz hq, hx⟩
    change p * ι y * q ∈ Set.range ι
    rwa [hy, mul_assoc p, mul_assoc (ι c), ← hx]
  have h := hle htrace
  change 1 * q ∈ Set.range ι at h
  rwa [one_mul] at h

/-- Prove invertibility by applying the two right trace identities once the
left order has been shown to lie inside the ring. -/
private theorem invertible_of_bounds (hp : P_9 R) (hf : P_79.{u}.right R)
    (hb : ∀ d ∈ nonZeroDivisors R, ∃ c ∈ nonZeroDivisors R,
      ∀ t : R, c * t ∈ Ideal.span {d})
    (I : Ideal R) [I.IsTwoSided] (hI : I ≠ ⊥) : Lenagan.IsInvertibleIn ι I := by
  have hsemi := Goldie.semiprime_of_prime hp
  have hpo := P_9.symmetric hp
  let J := NCAdicCompletion.opIdeal I
  have hJ : J ≠ ⊥ := by
    obtain ⟨a, ha, h0⟩ := (Submodule.ne_bot_iff I).mp hI
    exact (Submodule.ne_bot_iff J).mpr ⟨op a, ha, fun h => h0 (op_injective h)⟩
  obtain ⟨d', hdJ, hd'⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
    (Goldie.semiprime_of_prime hpo) inferInstance
    (Goldie.isEssential_of_prime hpo (fun a ha t => J.mul_mem_right t ha) hJ)
  let d := d'.unop
  have hd : d ∈ nonZeroDivisors R := DartLean.unop_mem_nonZeroDivisors hd'
  have hdI : d ∈ I := hdJ
  obtain ⟨c, hc, hcd⟩ := hb d hd
  let O : Subring Q :=
    { carrier := {q | ∀ x ∈ I, ∃ y ∈ I, q * ι x = ι y}
      zero_mem' := fun x hx => ⟨0, I.zero_mem, by simp⟩
      one_mem' := fun x hx => ⟨x, hx, one_mul _⟩
      add_mem' := by
        intro a b ha hb x hx
        obtain ⟨y, hy, e⟩ := ha x hx
        obtain ⟨z, hz, f⟩ := hb x hx
        exact ⟨y + z, I.add_mem hy hz, by rw [add_mul, e, f, map_add]⟩
      neg_mem' := by
        intro a ha x hx
        obtain ⟨y, hy, e⟩ := ha x hx
        exact ⟨-y, I.neg_mem hy, by rw [neg_mul, e, map_neg]⟩
      mul_mem' := by
        intro a b ha hb x hx
        obtain ⟨y, hy, e⟩ := hb x hx
        obtain ⟨z, hz, f⟩ := ha y hy
        exact ⟨z, hz, by rw [mul_assoc, e, f]⟩ }
  have hO : (O : Set Q) ⊆ Set.range ι := by
    refine bounded_subring_subset hsemi hf O (fun t x hx =>
      ⟨t * x, I.mul_mem_left t hx, (map_mul ι _ _).symm⟩) hc ?_
    intro q hq
    obtain ⟨x, _, hx⟩ := hq d hdI
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hcd x)
    refine ⟨r, (GoldieQuotient.isUnit_ι ⟨d, hd⟩).mul_right_cancel ?_⟩
    rw [← map_mul, hr, map_mul, mul_assoc, hx]
  have hdual (q : Q) (hq : ∀ x ∈ I, q * ι x ∈ Set.range ι) :
      q ∈ Lenagan.invSet ι I := by
    refine ⟨hq, fun x hx => hO ?_⟩
    change ∀ y ∈ I, ∃ z ∈ I, (ι x * q) * ι y = ι z
    intro y hy
    obtain ⟨z, hz⟩ := hq y hy
    exact ⟨x * z, I.mul_mem_right z hx, by rw [mul_assoc, ← hz, map_mul]⟩
  have hregJ : op d ∈ J := by simpa [d] using hdJ
  refine ⟨?_, ?_⟩
  · have h := one_mem_numeratorIdeal_mul_leftDual_of_rightFPF hf hsemi J hregJ hd
    let A := AddSubgroup.closure
      (Set.image2 (fun x q => ι x * q) (I : Set R) (Lenagan.invSet ι I))
    have hle : numeratorIdeal J * (leftDual J).toIntSubmodule ≤ A.toIntSubmodule := by
      refine Submodule.mul_le.mpr fun x hx q hq => ?_
      obtain ⟨z, hz, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨z.unop, hz, q,
        hdual q (fun t ht => hq ⟨op t, ht⟩), rfl⟩
    exact hle h
  · refine AddSubgroup.closure_mono ?_ (exists_trace_rightIdeal hf hsemi J hregJ hd)
    rintro _ ⟨q, hq, y, hy, rfl⟩
    exact ⟨q, hdual q (fun t ht => hq (op t) ht), y.unop, hy, rfl⟩

omit [IsNoetherianRing Rᵐᵒᵖ] in
/-- The inverse trace exhibits a finite set of left generators. -/
private theorem fg_of_invertible (B : Ideal R) (hB : Lenagan.IsInvertibleIn ι B) :
    B.FG := by
  classical
  have H (z : Q) (hz : z ∈ AddSubgroup.closure
      (Set.image2 (fun q b => q * ι b) (Lenagan.invSet ι B) (B : Set R))) :
      ∃ s : Finset R, (↑s : Set R) ⊆ B ∧
        ∀ x ∈ B, ∃ y ∈ Ideal.span (↑s : Set R), ι x * z = ι y := by
    induction hz using AddSubgroup.closure_induction with
    | mem q hq =>
      obtain ⟨p, hp, b, hb, rfl⟩ := hq
      refine ⟨{b}, by simpa, fun x hx => ?_⟩
      obtain ⟨r, hr⟩ := hp.2 x hx
      exact ⟨r * b, Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)),
        by rw [← mul_assoc, ← hr, map_mul]⟩
    | zero => exact ⟨∅, by simp, fun _ _ => ⟨0, Submodule.zero_mem _, by simp⟩⟩
    | add z w _ _ hz hw =>
      obtain ⟨s, hs, hzs⟩ := hz
      obtain ⟨t, ht, hwt⟩ := hw
      refine ⟨s ∪ t, by simpa using And.intro hs ht, fun x hx => ?_⟩
      obtain ⟨y, hy, e⟩ := hzs x hx
      obtain ⟨v, hv, f⟩ := hwt x hx
      exact ⟨y + v, (Ideal.span _).add_mem
        (Ideal.span_mono (by simp) hy) (Ideal.span_mono (by simp) hv),
        by rw [mul_add, e, f, map_add]⟩
    | neg z _ hz =>
      obtain ⟨s, hs, hzs⟩ := hz
      refine ⟨s, hs, fun x hx => ?_⟩
      obtain ⟨y, hy, e⟩ := hzs x hx
      exact ⟨-y, (Ideal.span (↑s : Set R)).neg_mem hy, by rw [mul_neg, e, map_neg]⟩
  obtain ⟨s, hs, h⟩ := H 1 hB.2
  refine ⟨s, le_antisymm (Ideal.span_le.mpr hs) fun x hx => ?_⟩
  obtain ⟨y, hy, e⟩ := h x hx
  rwa [GoldieQuotient.ι_injective (by simpa using e : ι x = ι y)]

omit [IsNoetherianRing Rᵐᵒᵖ] in
/-- The two trace identities transport to the quotient of the opposite ring. -/
private theorem invertible_op_of_invertible
    (hinv : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ → Lenagan.IsInvertibleIn ι I)
    (J : Ideal Rᵐᵒᵖ) (hJ : J.IsTwoSided) (hJ0 : J ≠ ⊥) :
    Lenagan.IsInvertibleIn (RingHom.op ι) J := by
  have := hJ
  let I := NCAdicCompletion.opIdeal J
  let I' : Ideal R := I.comap (RingEquiv.opOp R).toRingHom
  have hI0 : I' ≠ ⊥ := by
    obtain ⟨a, ha, h0⟩ := (Submodule.ne_bot_iff J).mp hJ0
    exact (Submodule.ne_bot_iff I').mpr ⟨a.unop, ha, fun e => h0 (unop_injective e)⟩
  obtain ⟨h1, h2⟩ := hinv I' inferInstance hI0
  have hop (q : Q) (hq : q ∈ Lenagan.invSet ι I') :
      op q ∈ Lenagan.invSet (RingHom.op ι) J := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨r, hr⟩ := hq.2 y.unop hy
      exact ⟨op r, congrArg op hr⟩
    · obtain ⟨r, hr⟩ := hq.1 y.unop hy
      exact ⟨op r, congrArg op hr⟩
  let e : Q →+ Qᵐᵒᵖ := (opAddEquiv : Q ≃+ Qᵐᵒᵖ).toAddMonoidHom
  constructor
  · have hle : AddSubgroup.closure (Set.image2 (fun q x => q * ι x) (Lenagan.invSet ι I')
        (I' : Set R)) ≤ (AddSubgroup.closure (Set.image2 (fun x q => RingHom.op ι x * q)
        (J : Set Rᵐᵒᵖ) (Lenagan.invSet (RingHom.op ι) J))).comap e := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨q, hq, x, hx, rfl⟩
      exact AddSubgroup.subset_closure ⟨op x, hx, op q, hop q hq, rfl⟩
    simpa [e] using hle h2
  · have hle : AddSubgroup.closure (Set.image2 (fun x q => ι x * q)
        (I' : Set R) (Lenagan.invSet ι I')) ≤ (AddSubgroup.closure
        (Set.image2 (fun q x => q * RingHom.op ι x)
        (Lenagan.invSet (RingHom.op ι) J) (J : Set Rᵐᵒᵖ))).comap e := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨x, hx, q, hq, rfl⟩
      exact AddSubgroup.subset_closure ⟨op q, hop q hq, op x, hx, rfl⟩
    simpa [e] using hle h1

/-- Semisimplicity of each nonzero maximal residue follows from Lenagan's
argument on the right, and transports to the left. -/
private theorem semisimple_quotient_of_max
    (hinv : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ → Lenagan.IsInvertibleIn ι I)
    (hb : ∀ L : Ideal Rᵐᵒᵖ, IsEssential L → ∃ B, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L)
    (M : Ideal R) [M.IsTwoSided] (hM0 : M ≠ ⊥) (hMt : M ≠ ⊤)
    (hmax : ∀ I : Ideal R, I.IsTwoSided → M < I → I = ⊤) :
    IsSemisimpleRing (R ⧸ M) := by
  let J := NCAdicCompletion.opIdeal M
  have hJ0 : J ≠ ⊥ := by
    obtain ⟨a, ha, h0⟩ := (Submodule.ne_bot_iff M).mp hM0
    exact (Submodule.ne_bot_iff J).mpr ⟨op a, ha, fun e => h0 (op_injective e)⟩
  have hJt : J ≠ ⊤ := NCAdicCompletion.opIdeal_ne_top hMt
  have hMprime := Lenagan.isPrimeTS_of_max hMt hmax
  have hJprime : Lenagan.IsPrimeTS J := by
    intro a b hab
    have H (r : R) : b.unop * r * a.unop ∈ M := by
      simpa only [unop_mul, unop_op, mul_assoc] using
        (NCAdicCompletion.mem_opIdeal.mp (hab (op r)))
    exact (hMprime _ _ H).symm
  let f : Rᵐᵒᵖ →+* (R ⧸ M)ᵐᵒᵖ := (Ideal.Quotient.mk M).op
  have hf : Function.Surjective f := fun x => by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x.unop
    exact ⟨op y, op_injective.eq_iff.mpr hy⟩
  have hk : RingHom.ker f = J := by
    ext x
    change op (Ideal.Quotient.mk M x.unop) = 0 ↔ x.unop ∈ M
    rw [← op_zero, op_injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hJss := Lenagan.isSemisimpleRing_quotient («ι» := RingHom.op ι)
    (fun a b e => unop_injective (GoldieQuotient.ι_injective (op_injective e)))
    (invertible_op_of_invertible hinv) hb hJprime hJ0 hJt
  let e := (Ideal.quotEquivOfEq hk.symm).trans (f.quotientKerEquivOfSurjective hf)
  exact isSemisimpleRing_mulOpposite_iff.mp
    (P_5.well_defined e (show P_5 (Rᵐᵒᵖ ⧸ J) from hJss))

/-- The restricted minimum condition on the left follows by enlarging each
nonzero two-sided ideal with the inverse of a maximal ideal. -/
private theorem isArtinian_quotient_left
    (hinv : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ → Lenagan.IsInvertibleIn ι I)
    (hss : ∀ M : Ideal R, ∀ [M.IsTwoSided], M ≠ ⊥ → M ≠ ⊤ →
      (∀ I : Ideal R, I.IsTwoSided → M < I → I = ⊤) → IsSemisimpleRing (R ⧸ M))
    (B : Ideal R) [B.IsTwoSided] (hB0 : B ≠ ⊥) : IsArtinian R (R ⧸ B) := by
  let A := {I : Ideal R // I.IsTwoSided}
  let toOp (B : A) : Ideal Rᵐᵒᵖ :=
    letI := B.property; NCAdicCompletion.opIdeal B.val
  have hle (I J : A) : toOp I ≤ toOp J ↔ I.val ≤ J.val :=
    ⟨fun h x hx => h (show op x ∈ toOp I from hx), fun h _ hx => h hx⟩
  let f : (fun I J : A => J.val < I.val) ↪r (fun I J : Ideal Rᵐᵒᵖ => J < I) :=
    ⟨⟨toOp, fun _ _ h => Subtype.ext (le_antisymm ((hle _ _).mp h.le) ((hle _ _).mp h.ge))⟩,
      by
        intro a b
        change toOp b < toOp a ↔ b.val < a.val
        rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle, hle]⟩
  have wf := RelEmbedding.wellFounded' f
  have H (B' : A) : B'.val ≠ ⊥ → IsArtinian R (R ⧸ B'.val) := by
    induction B' using wf.induction with
    | _ B' ih =>
      let := B'.property
      let B := B'.val
      intro hB0
      by_cases hBt : B = ⊤
      · have : Subsingleton (R ⧸ B) := Submodule.Quotient.subsingleton_iff.mpr hBt
        exact isArtinian_of_finite
      obtain ⟨M, hM, hBM, hMt, hmax⟩ := Lenagan.exists_max
        (R := Rᵐᵒᵖ) (NCAdicCompletion.opIdeal_ne_top hBt)
      let := hM
      let M' := (NCAdicCompletion.opIdeal M).comap (RingEquiv.opOp R).toRingHom
      have hB'M : B ≤ M' := fun x hx => hBM (show op x ∈ NCAdicCompletion.opIdeal B from hx)
      have hM'0 : M' ≠ ⊥ := fun h => hB0 (le_bot_iff.mp (h ▸ hB'M))
      have hM't : M' ≠ ⊤ := fun e => hMt (eq_top_iff.mpr fun x _ =>
        show x.unop ∈ M' from e ▸ Submodule.mem_top)
      have hmax' (D : Ideal R) (hD : D.IsTwoSided) (hMD : M' < D) : D = ⊤ := by
        let := hD
        apply eq_top_iff.mpr
        intro x _
        have h := hmax (NCAdicCompletion.opIdeal D) inferInstance (by
          rw [lt_iff_le_not_ge] at hMD ⊢
          exact ⟨fun y hy => hMD.1 (show y.unop ∈ M' from hy),
            fun hc => hMD.2 fun z hz => hc (show op z ∈ NCAdicCompletion.opIdeal D from hz)⟩)
        change op x ∈ NCAdicCompletion.opIdeal D
        rw [h]
        exact Submodule.mem_top
      have := hss M' hM'0 hM't hmax'
      let E := Lenagan.ext ι M' B
      have hE : E.IsTwoSided := Lenagan.isTwoSided_ext
      have hlt : B < E := lt_of_le_of_ne (Lenagan.le_ext M' B) fun h =>
        hM't (Lenagan.eq_top_of_ext_le GoldieQuotient.ι_injective
          (hinv M' inferInstance hM'0) (hinv B inferInstance hB0) hB'M (le_of_eq h.symm))
      have hE0 : E ≠ ⊥ := fun h => hB0 (le_bot_iff.mp (h ▸ hlt.le))
      let F : Submodule R (R ⧸ B) := Submodule.map B.mkQ E
      change IsArtinian R (R ⧸ B)
      rw [isArtinian_iff_submodule_quotient F]
      refine ⟨?_, (Submodule.quotientQuotientEquivQuotient B E hlt.le).isArtinian_iff.mpr
        (ih ⟨E, hE⟩ hlt hE0)⟩
      have : Module.Finite R F := Module.Finite.of_fg
        (Submodule.FG.map B.mkQ (fg_of_invertible E (hinv E hE hE0)))
      refine Lenagan.isArtinian_of_annihilated M' fun m hm x => ?_
      obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp x.property
      apply Subtype.ext
      rw [Submodule.coe_smul, ← hzx, ← map_smul, Submodule.mkQ_apply, smul_eq_mul,
        Submodule.coe_zero, Submodule.Quotient.mk_eq_zero]
      exact Lenagan.mul_mem_of_mem_ext GoldieQuotient.ι_injective hm hz
  exact H ⟨B, inferInstance⟩ hB0

end Fractions

/-- In the prime case, both FPF conditions transfer Noetherianity from
the right to the left. -/
theorem leftNoetherian_of_rightNoetherian_of_fpf (hp : P_9 R) (hN : P_64.right R)
    (hr : P_79.{u}.right R) (hl : P_79.{u}.left R) : P_64.left R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact (inferInstance : IsNoetherianRing R)
  have : IsNoetherianRing Rᵐᵒᵖ := hN
  have hs := Goldie.semiprime_of_prime hp
  have hcf : FPFGoldie.NoInfCentralOrth R := by
    rintro ⟨e, -, hc, h0, horth⟩
    rcases hp (e 0) (e 1) (fun r => by rw [mul_assoc, ← hc 1 r, ← mul_assoc,
      horth 0 1 (by decide), zero_mul]) with h | h
    · exact h0 0 h
    · exact h0 1 h
  have hG := (FPFGoldie.P_86_left_and_right_of_fpf hs hl hcf).1
  let : OreSet (nonZeroDivisors R) := T_254Aux.oreSetOfExists (Goldie.exists_ore hs hG.2 hG.1)
  have hregular {A : Ideal R} (hA : IsEssential A) :=
    Goldie.exists_mem_nonZeroDivisors_of_isEssential hs
      (Goldie.isLeftNonsingular_of_semiprime hs hG.2) hG.1 hA
  have hb (d : R) (hd : d ∈ nonZeroDivisors R) :
      ∃ c ∈ nonZeroDivisors R, ∀ t : R, c * t ∈ Ideal.span {d} := by
    let L : Ideal R := Ideal.span {d}
    have h0 := core_ne_bot_of_regular hl L (Ideal.mem_span_singleton_self d) hd
    have hess := Goldie.isEssential_of_prime hp (fun _ ha r => (Lenagan.core L).mul_mem_right r ha) h0
    obtain ⟨c, hc, hcR⟩ := hregular hess
    exact ⟨c, hcR, fun t => Lenagan.core_le L ((Lenagan.core L).mul_mem_right t hc)⟩
  have hinv (I : Ideal R) (hI : I.IsTwoSided) (hI0 : I ≠ ⊥) :=
    letI := hI; invertible_of_bounds hp hr hb I hI0
  have hss (M : Ideal R) [M.IsTwoSided] (hM0 : M ≠ ⊥) (hMt : M ≠ ⊤)
      (hmax : ∀ I : Ideal R, I.IsTwoSided → M < I → I = ⊤) :=
    semisimple_quotient_of_max hinv (isLeftBounded_of_leftFPF hr (P_9.symmetric hp)) M hM0 hMt hmax
  have hfg (L : Ideal R) (hL : IsEssential L) : L.FG := by
    obtain ⟨c, hcL, hc⟩ := hregular hL
    let B := Lenagan.core L
    have hB0 := core_ne_bot_of_regular hl L hcL hc
    let q : R ⧸ B →ₛₗ[Ideal.Quotient.mk B] R ⧸ B := ⟨.id _, fun _ _ => rfl⟩
    have : IsArtinianRing (R ⧸ B) := (q.isArtinian_iff_of_bijective Function.bijective_id).mp
      (isArtinian_quotient_left hinv hss B hB0)
    have : IsNoetherian R (R ⧸ B) :=
      (q.isNoetherian_iff_of_bijective Function.bijective_id).mpr inferInstance
    refine Submodule.fg_of_fg_map_of_fg_inf_ker B.mkQ (IsNoetherian.noetherian _) ?_
    rw [Submodule.ker_mkQ, inf_eq_right.mpr (Lenagan.core_le L)]
    exact fg_of_invertible B (hinv B inferInstance hB0)
  refine ⟨fun L => ?_⟩
  obtain ⟨C, hLC, hess⟩ := exists_disjoint_sup_essential L
  let f : L × C →ₗ[R] R := L.subtype.coprod C.subtype
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨l, c⟩ he
    change (l : R) + c = 0 at he
    have hmem : (l : R) ∈ L ⊓ C := ⟨l.property, by
      rw [eq_neg_of_add_eq_zero_left he]
      exact C.neg_mem c.property⟩
    have h0 : (l : R) = 0 := by
      rwa [hLC.eq_bot, Submodule.mem_bot] at hmem
    exact Prod.ext (Subtype.ext h0) (Subtype.ext (by simpa [h0] using he))
  have hrange : LinearMap.range f = L ⊔ C := (Submodule.sup_eq_range L C).symm
  have : Module.Finite R (LinearMap.range f) := Module.Finite.of_fg (hrange.symm ▸ hfg _ hess)
  have : Module.Finite R (L × C) := Module.Finite.equiv (LinearEquiv.ofInjective f hf).symm
  exact Module.Finite.iff_fg.mp (Module.Finite.of_surjective (LinearMap.fst R L C)
    (fun l => ⟨(l, 0), rfl⟩))

end DartLean.FPFNoetherianPrime

namespace DartLean

open FPFNoetherianSemiprime

variable {R : Type u} [Ring R]

/-- A semiprime left Noetherian ring with FPF on both sides is right Noetherian. -/
theorem T_101454_mirror :
    P_11 R ∧ P_64.left R ∧ P_79.{u}.left R ∧ P_79.{u}.right R → P_64.right R := by
  rintro ⟨hsp, hNl, hl, hr⟩
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact (inferInstance : IsNoetherianRing Rᵐᵒᵖ)
  have : IsNoetherianRing R := hNl
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_blocks_le (1 : R) IsIdempotentElem.one Set.one_mem_center
  have hco : CompleteOrthogonalIdempotents (fun i : s => (i : R)) :=
    { idem := fun i => (hs1 i i.property).1.1
      ortho := fun i j hij => hs2 i i.property j j.property (fun h => hij (Subtype.ext h))
      complete := by rw [Finset.sum_coe_sort s (fun x => x)]; exact hs3 }
  have hne : Nonempty s := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => h.false ⟨x, hx⟩
    rw [hs, Finset.sum_empty] at hs3
    exact zero_ne_one hs3
  let e := hco.ringEquivOfIsMulCentral (fun i => (hs1 i i.property).1.2.1)
  have hcorner (i : s) : P_64.right (hco.idem i).Corner := by
    have hb := (hs1 i i.property).1
    have hic := hb.2.1
    have he := hco.idem i
    have h38 := P_38_corner he hic hb.2.2.2
    have hfl := P_79_left_corner he hic hl
    have hfr := P_79_right_corner he hic hr
    have hp := FPFGoldie.P_9_of_fpf_of_P_38 (MP_7_P_11 he hsp) hfl h38
    exact FPFNoetherianPrime.leftNoetherian_of_rightNoetherian_of_fpf (P_9.symmetric hp)
      ((RingProperty.left_iff_right_op _).mp (MP_7_P_64 he hNl))
      ((RingProperty.left_iff_right_op _).mp hfl) hfr
  exact P_64.well_defined e.symm.op
    (MP_5_P_64 _ hcorner |> P_64.well_defined (RingEquiv.piMulOpposite _).symm)

/-- A semiprime right Noetherian ring with FPF on both sides is left Noetherian. -/
@[dart_ring_theorem]
theorem T_101454 :
    P_11 R ∧ P_64.right R ∧ P_79.{u}.right R ∧ P_79.{u}.left R → P_64.left R := by
  rintro ⟨hsp, hNr, hr, hl⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_101454_mirror (R := Rᵐᵒᵖ)
      ⟨P_11.symmetric hsp, hNr, hr, (RingProperty.left_iff_right_op R).mp hl⟩)

end DartLean
