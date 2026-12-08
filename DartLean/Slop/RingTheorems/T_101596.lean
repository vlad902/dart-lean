module

public import DartLean.Slop.RingTheorems.T_101596.FractionQuotient
public import DartLean.Slop.NCAdicCompletion.Op
public import DartLean.Slop.FPF.FPFSemiprimeGoldie
public import DartLean.Slop.RingTheorems.T_263
public import DartLean.Slop.RingTheorems.T_274
public import DartLean.Slop.FPF.FPFNoetherianPrimeInvertible
public import DartLean.Slop.Modules.SimpleModuleDensity

@[expose] public section

/-! # Prime right hereditary right FPF rings outside left primitivity

Fractional duals of nonzero maximal ideals contain a finitely presented
simple left submodule. Nonprimitivity and the Noetherian bound on a one-sided
annihilator force the simple constituent to have finite endomorphism
dimension by density. Its annihilator is a finitely generated maximal ideal
and invertible. The common support of the constituent as a fraction class
identifies this annihilator with the original ideal. The restricted minimum
condition on the right then transfers finite generation to the left by
fractional duality.

No published source for the exact implication is known. Faith–Page, FPF Ring Theory,
Theorems 4.2B and 4.6 cover the invertible-ideal and two-sided Noetherian
steps, respectively.
-/

/-! ## Inverting finitely generated maximal ideals on the left -/

namespace DartLean.PrimeHereditaryFPF

open MulOpposite OreLocalization
open FPFNoetherianPrime SimpleModuleDensity

universe u

variable {R : Type u} [Ring R] [OreSet (nonZeroDivisors R)] [IsNoetherianRing Rᵐᵒᵖ]

local notation "Q" => OreLocalization (nonZeroDivisors R) R
local notation "ι" => (GoldieQuotient.ι : R →+* Q)

omit [OreSet (nonZeroDivisors R)] in
theorem exists_reg {I : Ideal R} [I.IsTwoSided] (hp : P_9 R) (hI : I ≠ ⊥) :
    ∃ c ∈ I, c ∈ nonZeroDivisors R := by
  let J := NCAdicCompletion.opIdeal I
  have hJ : J ≠ ⊥ := by
    obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact (Submodule.ne_bot_iff J).mpr ⟨op x, hx, fun h => hn (op_injective h)⟩
  have hpo := P_9.symmetric hp
  obtain ⟨d, hdJ, hd⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
    (Goldie.semiprime_of_prime hpo) inferInstance
    (Goldie.isEssential_of_prime hpo (fun _ hx t => J.mul_mem_right t hx) hJ)
  exact ⟨d.unop, hdJ, DartLean.unop_mem_nonZeroDivisors hd⟩

/-- Left-side trace of a two-sided ideal in the classical quotient. -/
theorem one_mem_leftTrace (hp : P_9 R) (hf : P_79.{u}.right R)
    {I : Ideal R} [I.IsTwoSided] (hI : I ≠ ⊥) :
    (1 : Q) ∈ AddSubgroup.closure
      {z | ∃ q : Q, (∀ x ∈ I, q * ι x ∈ Set.range ι) ∧ ∃ x ∈ I, z = q * ι x} := by
  obtain ⟨c, hcI, hc⟩ := exists_reg hp hI
  refine AddSubgroup.closure_mono ?_ (exists_trace_rightIdeal hf (Goldie.semiprime_of_prime hp)
    (NCAdicCompletion.opIdeal I) (c := c) hcI hc)
  rintro _ ⟨p, hp, y, hy, rfl⟩
  exact ⟨p, fun x hx => hp (op x) hx, y.unop, hy, rfl⟩

theorem maximal_invertible (hp : P_9 R) (hf : P_79.{u}.right R)
    {I : Ideal R} [I.IsTwoSided] [Module.Projective R I] (hI : I ≠ ⊥) (hIt : I ≠ ⊤)
    (hmax : ∀ J : Ideal R, J.IsTwoSided → I < J → J = ⊤) :
    Lenagan.IsInvertibleIn ι I := by
  classical
  obtain ⟨c, hcI, hc⟩ := exists_reg hp hI
  obtain ⟨s, q, hq, hs⟩ := exists_leftDualBasis hcI hc
  let DL (p : Q) := ∀ x ∈ I, p * ι x ∈ Set.range ι
  let DR (p : Q) := ∀ x ∈ I, ι x * p ∈ Set.range ι
  let G : Set R := {z | ∃ x ∈ I, ∃ p : Q, DR p ∧ ι z = ι x * p}
  have hG (z : R) (hz : z ∈ G) (r : R) : z * r ∈ G := by
    obtain ⟨x, hx, p, hp, hz⟩ := hz
    refine ⟨x, hx, p * ι r, ?_, by rw [map_mul, hz, mul_assoc]⟩
    intro w hw
    obtain ⟨b, hb⟩ := hp w hw
    exact ⟨b * r, by rw [map_mul, hb, mul_assoc]⟩
  let J := Ideal.span G
  have hIJ : I ≤ J := fun x hx => Ideal.subset_span ⟨x, hx, 1, fun y _ => ⟨y, by simp⟩, by simp⟩
  have htr := one_mem_leftTrace hp hf hI
  have hJ : J = ⊤ := by
    by_cases hlt : I < J
    · exact hmax J (Lenagan.isTwoSided_span hG) hlt
    · have hJI : J ≤ I := by
        by_contra hn
        exact hlt (lt_of_le_not_ge hIJ hn)
      have hI2 : I ≤ I * I := by
        intro x hx
        have HH (i : I) := hq i ⟨x, hx⟩
        choose a ha using HH
        have hmem (i : I) : a i ∈ I := hJI (Ideal.subset_span ⟨x, hx, q i,
          fun y hy => hq i ⟨y, hy⟩, ha i⟩)
        have he : x = ∑ i ∈ s, a i * (i : R) := GoldieQuotient.ι_injective (by
          rw [map_sum, ← mul_one (ι x), ← hs, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ha, mul_assoc])
        rw [he]
        exact (I * I).sum_mem fun i _ => Ideal.mul_mem_mul (hmem i) i.property
      let K := I.toAddSubgroup.map (RingHom.toAddMonoidHom ι)
      have hle : AddSubgroup.closure {z | ∃ p, DL p ∧ ∃ x ∈ I, z = p * ι x} ≤ K := by
        rw [AddSubgroup.closure_le]
        rintro _ ⟨p, hp, x, hx, rfl⟩
        refine Submodule.mul_induction_on (C := fun z => p * ι z ∈ K) (hI2 hx) ?_ ?_
        · intro a ha b hb
          obtain ⟨v, hv⟩ := hp a ha
          refine ⟨v * b, I.mul_mem_left v hb, ?_⟩
          change ι (v * b) = p * ι (a * b)
          rw [map_mul, hv, mul_assoc, map_mul]
        · intro x y hx hy
          rw [map_add, mul_add]
          exact K.add_mem hx hy
      obtain ⟨a, ha, hea⟩ := hle htr
      have h1 : a = 1 := GoldieQuotient.ι_injective (hea.trans (map_one _).symm)
      exact (hIt ((Ideal.eq_top_iff_one I).mpr (h1 ▸ ha))).elim
  have htraceR : (1 : Q) ∈ AddSubgroup.closure {z | ∃ x ∈ I, ∃ p, DR p ∧ z = ι x * p} := by
    let C : AddSubgroup Q := AddSubgroup.closure {z | ∃ x ∈ I, ∃ p, DR p ∧ z = ι x * p}
    have h1 : (1 : R) ∈ Ideal.span G := by
      change (1 : R) ∈ J
      rw [hJ]
      exact Submodule.mem_top
    have H (y : R) (hy : y ∈ Ideal.span G) : ι y ∈ C := by
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨x, hx, p, hp, he⟩ := hy; exact AddSubgroup.subset_closure ⟨x, hx, p, hp, he⟩
      | zero => rw [map_zero]; exact C.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact C.add_mem hx hy
      | smul r x hx ih =>
        change ι (r * x) ∈ C
        rw [map_mul]
        have hle : C ≤ C.comap (AddMonoidHom.mulLeft (ι r)) := by
          rw [AddSubgroup.closure_le]
          rintro _ ⟨a, ha, p, hp, rfl⟩
          change ι r * (ι a * p) ∈ C
          rw [← mul_assoc, ← map_mul]
          exact AddSubgroup.subset_closure ⟨r * a, I.mul_mem_left r ha, p, hp, rfl⟩
        exact hle ih
    simpa only [map_one] using H 1 h1
  have hRL (p : Q) (hp : DR p) : DL p := by
    intro x hx
    let K := ((RingHom.range ι).toAddSubgroup.comap ((AddMonoidHom.mulRight (p * ι x))))
    have hle : AddSubgroup.closure {z | ∃ p, DL p ∧ ∃ x ∈ I, z = p * ι x} ≤ K := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨t, ht, m, hm, rfl⟩
      obtain ⟨b, hb⟩ := hp m hm
      change (t * ι m) * (p * ι x) ∈ Set.range ι
      rw [mul_assoc t, ← mul_assoc (ι m), ← hb, ← map_mul]
      exact ht (b * x) (I.mul_mem_left b hx)
    have h := hle htr
    change 1 * (p * ι x) ∈ Set.range ι at h
    simpa only [one_mul] using h
  have hLR (p : Q) (hp : DL p) : DR p := by
    intro x hx
    let K := ((RingHom.range ι).toAddSubgroup.comap (AddMonoidHom.mulLeft (ι x * p)))
    have hle : AddSubgroup.closure {z | ∃ x ∈ I, ∃ p, DR p ∧ z = ι x * p} ≤ K := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨m, hm, t, ht, rfl⟩
      obtain ⟨b, hb⟩ := hp m hm
      change (ι x * p) * (ι m * t) ∈ Set.range ι
      rw [← mul_assoc, mul_assoc (ι x), ← hb, ← map_mul]
      exact ht (x * b) (I.mul_mem_right b hx)
    have h := hle htraceR
    change (ι x * p) * 1 ∈ Set.range ι at h
    simpa only [mul_one] using h
  refine ⟨AddSubgroup.closure_mono ?_ htraceR, AddSubgroup.closure_mono ?_ htr⟩
  · rintro _ ⟨x, hx, p, hp, rfl⟩
    exact ⟨x, hx, p, ⟨hRL p hp, hp⟩, rfl⟩
  · rintro _ ⟨p, hp, x, hx, rfl⟩
    exact ⟨p, ⟨hp, hLR p hp⟩, x, hx, rfl⟩

/-- A nonzero proper two-sided ideal has a nonzero finitely presented simple
left constituent in its fractional dual modulo the original ring. -/
theorem exists_fracSimple (hp : P_9 R) (hf : P_79.{u}.right R)
    (hproj : ∀ L : Ideal R, L.FG → Module.Projective R L)
    {P : Ideal R} [P.IsTwoSided] (hP : P ≠ ⊥) (hPt : P ≠ ⊤) :
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Module R U),
      IsSimpleModule R U ∧ Module.FinitePresentation R U ∧
        ∃ f : U →ₗ[R] FractionQuotient R, Function.Injective f ∧
          ∀ x : U, ∀ p ∈ P, op p • f x = 0 := by
  obtain ⟨c, hcP, hc⟩ := exists_reg hp hP
  let hu : IsUnit (ι c) := GoldieQuotient.isUnit_ι ⟨c, hc⟩
  let B : Submodule R (FractionQuotient R) :=
    { carrier := {x | ∀ p ∈ P, op p • x = 0}
      zero_mem' := fun _ _ => smul_zero _
      add_mem' := fun hx hy p hp' => by rw [smul_add, hx p hp', hy p hp', add_zero]
      smul_mem' := fun r x hx p hp' => by rw [← smul_comm r (op p) x, hx p hp', smul_zero] }
  let f : R →ₗ[R] FractionQuotient R :=
    { toFun := fun x => leftQuotient (ι x * (↑hu.unit⁻¹ : Q))
      map_add' := fun x y => by rw [map_add, add_mul, map_add]
      map_smul' := fun r x => by
        rw [RingHom.id_apply, left_smul_quotient, smul_eq_mul, map_mul ι, mul_assoc] }
  have hker : LinearMap.ker f = Ideal.span {c} := by
    ext x
    change leftQuotient (ι x * (↑hu.unit⁻¹ : Q)) = 0 ↔ _
    rw [leftQuotient_eq_zero, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, GoldieQuotient.ι_injective (by rw [map_mul, hy, mul_assoc, IsUnit.val_inv_mul,
        mul_one])⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, by rw [map_mul, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  let L : Ideal R := B.comap f
  have hcL : Ideal.span {c} ≤ L := fun x hx => by
    change f x ∈ B
    have h : f x = 0 := LinearMap.mem_ker.mp (hker.symm ▸ hx)
    exact h.symm ▸ B.zero_mem
  have hL : Ideal.span {c} < L := by
    refine lt_of_le_of_ne hcL fun he => ?_
    have hsub (q : Q) (hq : ∀ p ∈ P, q * ι p ∈ Set.range ι) : q ∈ Set.range ι := by
      obtain ⟨x, hx⟩ := hq c hcP
      have hqx : ι x * (↑hu.unit⁻¹ : Q) = q := by rw [hx, mul_assoc, IsUnit.mul_val_inv, mul_one]
      have h := show x ∈ L from fun p hp' => by
        change op p • leftQuotient (ι x * (↑hu.unit⁻¹ : Q)) = 0
        rw [right_smul_quotient, leftQuotient_eq_zero, hqx, unop_op]
        exact hq p hp'
      have hz := show f x = 0 from (hker.symm ▸ he.symm ▸ h : x ∈ LinearMap.ker f)
      change leftQuotient (ι x * (↑hu.unit⁻¹ : Q)) = 0 at hz
      rwa [leftQuotient_eq_zero, hqx] at hz
    let C := P.toAddSubgroup.map (RingHom.toAddMonoidHom ι)
    have hle : AddSubgroup.closure
        {z | ∃ q : Q, (∀ x ∈ P, q * ι x ∈ Set.range ι) ∧ ∃ x ∈ P, z = q * ι x} ≤ C := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨q, hq, x, hx, rfl⟩
      obtain ⟨r, rfl⟩ := hsub q hq
      exact ⟨r * x, P.mul_mem_left r hx, map_mul ι _ _⟩
    obtain ⟨r, hr, h1⟩ := hle (one_mem_leftTrace hp hf hP)
    have h : r = 1 := GoldieQuotient.ι_injective (h1.trans (map_one _).symm)
    exact hPt ((Ideal.eq_top_iff_one P).mpr (h ▸ hr))
  obtain ⟨K, hKL, hKfg, hK⟩ := exists_cover_span hc hproj hL
  let g := f.comp K.subtype
  let N : Submodule R K := (Submodule.comap K.subtype (Ideal.span {c} : Ideal R))
  have hN : LinearMap.ker g = N := by rw [LinearMap.ker_comp, hker]
  let U := K ⧸ N
  let v : U →ₗ[R] FractionQuotient R := N.liftQ g hN.ge
  have hv : Function.Injective v := LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ hN.symm.le hN.le)
  have hNs : N.map K.subtype = Ideal.span {c} := by
    change (Submodule.comap K.subtype (Ideal.span {c} : Ideal R)).map K.subtype = _
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hK.1.le]
  have hNfg : N.FG := Submodule.fg_of_fg_map_injective _ K.injective_subtype
    (hNs ▸ (show (Ideal.span {c}).FG from ⟨{c}, by simp⟩))
  have : Module.Finite R K := Module.Finite.iff_fg.mpr hKfg
  have : Module.Projective R K := hproj K hKfg
  have : Module.FinitePresentation R K := Module.finitePresentation_of_projective _ _
  have hU : Module.FinitePresentation R U :=
    (Module.FinitePresentation.fg_ker_iff N.mkQ N.mkQ_surjective).mp
      (by rw [Submodule.ker_mkQ]; exact hNfg)
  refine ⟨U, inferInstance, inferInstance, (covBy_iff_quot_is_simple hK.1.le).mp hK, hU, v, hv, ?_⟩
  intro x p hpm
  obtain ⟨z, rfl⟩ := N.mkQ_surjective x
  exact hKL z.property p hpm

/-- A nonzero maximal two-sided ideal is invertible and has semisimple
quotient under the hypotheses of the main theorem. -/
theorem maximal_good (hp : P_9 R) (hf : P_79.{u}.right R) (hprim : ¬ P_74.left R)
    (hproj : ∀ L : Ideal R, L.FG → Module.Projective R L)
    {P : Ideal R} [P.IsTwoSided] (hP : P ≠ ⊥) (hPt : P ≠ ⊤)
    (hmax : ∀ J : Ideal R, J.IsTwoSided → P < J → J = ⊤) :
    Lenagan.IsInvertibleIn ι P ∧ IsSemisimpleRing (R ⧸ P) := by
  obtain ⟨U, _, _, hU, hfp, f, hf', hann⟩ := exists_fracSimple hp hf hproj hP hPt
  let M := Module.annihilator R U
  have hM : M ≠ ⊥ := fun h =>
    hprim ⟨U, inferInstance, inferInstance, hU, Module.annihilator_eq_bot.mp h⟩
  let : Nontrivial U := IsSimpleModule.nontrivial R U
  have hMt : M ≠ ⊤ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : U)
    intro h
    exact hx (by simpa only [one_smul] using (Module.mem_annihilator.mp
      (show (1 : R) ∈ M from h ▸ Submodule.mem_top) x))
  obtain ⟨c, hcM, hc⟩ := exists_reg hp hM
  have : IsNoetherian Rᵐᵒᵖ (leftAnnihilatedAsLeft M) := isNoetherian_leftAnnihilated hcM hc
  -- Use the entire annihilator as a bimodule, with its right action inherited
  -- from the fraction quotient.
  let f' := f.codRestrict (leftAnnihilatedAsLeft M) fun x m hm => by
    rw [← map_smul, Module.mem_annihilator.mp hm, map_zero]
  have hfin : Module.Finite (Module.End R U) U :=
    finite_end_of_bimodule (B := Rᵐᵒᵖ) f' (fun _ _ h => hf' (congrArg Subtype.val h))
  have : Module.Projective R M := hproj M (fg_annihilator (A := R) (U := U))
  have hi := maximal_invertible hp hf hM hMt
    (fun J _ hJ => annihilator_isMaximal (U := U) hJ)
  have hP'M : P = M := by
    by_contra hn
    have htop : P ⊔ M = ⊤ := by
      by_cases hle : M ≤ P
      · exact (hPt (annihilator_isMaximal (U := U) (lt_of_le_of_ne hle (Ne.symm hn)))).elim
      · exact hmax _ inferInstance (lt_of_le_not_ge le_sup_left (fun h => hle (le_sup_right.trans h)))
    obtain ⟨x, hx⟩ := exists_ne (0 : U)
    obtain ⟨q, hq⟩ := leftQuotient_surjective (f x)
    have hm (m : R) (hm : m ∈ M) : ι m * q ∈ Set.range ι := by
      rw [← leftQuotient_eq_zero, ← left_smul_quotient, hq, ← map_smul,
        Module.mem_annihilator.mp hm, map_zero]
    have hqL : ∀ m ∈ M, q * ι m ∈ Set.range ι :=
      fun m hm' => by
        let K := ((RingHom.range ι).toAddSubgroup.comap (AddMonoidHom.mulRight (q * ι m)))
        have hle : AddSubgroup.closure
            {z | ∃ t : Q, (∀ a ∈ M, t * ι a ∈ Set.range ι) ∧ ∃ a ∈ M, z = t * ι a} ≤ K := by
          rw [AddSubgroup.closure_le]
          rintro _ ⟨t, ht, a, ha, rfl⟩
          obtain ⟨b, hb⟩ := hm a ha
          change (t * ι a) * (q * ι m) ∈ Set.range ι
          rw [mul_assoc, ← mul_assoc (ι a), ← hb, ← map_mul]
          exact ht (b * m) (M.mul_mem_left b hm')
        have h := hle (one_mem_leftTrace hp hf hM)
        change 1 * (q * ι m) ∈ Set.range ι at h
        simpa only [one_mul] using h
    have hz (r : R) (hr : r ∈ P ⊔ M) : op r • f x = 0 := by
      obtain ⟨p, hp, m, hm, rfl⟩ := Submodule.mem_sup.mp hr
      rw [op_add, add_smul, hann x p hp, ← hq, right_smul_quotient, unop_op,
        leftQuotient_eq_zero.mpr (hqL m hm), add_zero]
    have h0 := hz 1 (htop ▸ Submodule.mem_top)
    exact hx (hf' (by simpa using h0))
  exact ⟨hP'M ▸ hi, hP'M ▸ isSemisimpleRing_annihilatorQuotient (A := R) (U := U)⟩

end DartLean.PrimeHereditaryFPF


namespace DartLean.PrimeHereditaryFPF

open MulOpposite OreLocalization
open FPFNoetherianPrime

universe u

variable {R : Type u} [Ring R]

section Fractions

variable [OreSet (nonZeroDivisors R)] [IsNoetherianRing Rᵐᵒᵖ]

local notation "Q" => OreLocalization (nonZeroDivisors R) R
local notation "ι" => (GoldieQuotient.ι : R →+* Q)
local notation "ιop" => (RingHom.op ι)

/-- View a two-sided right ideal as a left ideal. -/
private abbrev unopIdeal (J : Ideal Rᵐᵒᵖ) [J.IsTwoSided] : Ideal R :=
  (NCAdicCompletion.opIdeal J).comap (RingEquiv.opOp R).toRingHom

private theorem maximal_good_op (hp : P_9 R) (hf : P_79.{u}.right R) (hprim : ¬ P_74.left R)
    (hproj : ∀ L : Ideal R, L.FG → Module.Projective R L)
    (J : Ideal Rᵐᵒᵖ) [J.IsTwoSided] (hJ0 : J ≠ ⊥) (hJt : J ≠ ⊤)
    (hmax : ∀ K : Ideal Rᵐᵒᵖ, K.IsTwoSided → J < K → K = ⊤) :
    Lenagan.IsInvertibleIn ιop J ∧ IsSemisimpleRing (Rᵐᵒᵖ ⧸ J) := by
  let I := unopIdeal J
  have hI0 : I ≠ ⊥ := by
    obtain ⟨a, ha, h0⟩ := (Submodule.ne_bot_iff J).mp hJ0
    exact (Submodule.ne_bot_iff I).mpr ⟨a.unop, ha, fun e => h0 (unop_injective e)⟩
  have hIt : I ≠ ⊤ := fun e => hJt (eq_top_iff.mpr fun x _ =>
    show x.unop ∈ I from e ▸ Submodule.mem_top)
  have hmax' (D : Ideal R) (hD : D.IsTwoSided) (hID : I < D) : D = ⊤ := by
    let := hD
    have H := hmax (NCAdicCompletion.opIdeal D) inferInstance (by
      rw [lt_iff_le_not_ge] at hID ⊢
      exact ⟨fun y hy => hID.1 (show y.unop ∈ I from hy),
        fun hc => hID.2 fun z hz => hc (show op z ∈ NCAdicCompletion.opIdeal D from hz)⟩)
    exact eq_top_iff.mpr fun x _ => show op x ∈ NCAdicCompletion.opIdeal D from H ▸ Submodule.mem_top
  obtain ⟨⟨h1, h2⟩, hss⟩ := maximal_good hp hf hprim hproj hI0 hIt hmax'
  have hop (q : Q) (hq : q ∈ Lenagan.invSet ι I) : op q ∈ Lenagan.invSet ιop J := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨r, hr⟩ := hq.2 y.unop hy
      exact ⟨op r, congrArg op hr⟩
    · obtain ⟨r, hr⟩ := hq.1 y.unop hy
      exact ⟨op r, congrArg op hr⟩
  let e : Q →+ Qᵐᵒᵖ := (opAddEquiv : Q ≃+ Qᵐᵒᵖ).toAddMonoidHom
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hle : AddSubgroup.closure (Set.image2 (fun q x => q * ι x) (Lenagan.invSet ι I)
        (I : Set R)) ≤ (AddSubgroup.closure (Set.image2 (fun x q => ιop x * q)
        (J : Set Rᵐᵒᵖ) (Lenagan.invSet ιop J))).comap e := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨q, hq, x, hx, rfl⟩
      exact AddSubgroup.subset_closure ⟨op x, hx, op q, hop q hq, rfl⟩
    simpa [e] using hle h2
  · have hle : AddSubgroup.closure (Set.image2 (fun x q => ι x * q)
        (I : Set R) (Lenagan.invSet ι I)) ≤ (AddSubgroup.closure
        (Set.image2 (fun q x => q * ιop x) (Lenagan.invSet ιop J) (J : Set Rᵐᵒᵖ))).comap e := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨x, hx, q, hq, rfl⟩
      exact AddSubgroup.subset_closure ⟨op q, hop q hq, op x, hx, rfl⟩
    simpa [e] using hle h1
  · let f : Rᵐᵒᵖ →+* (R ⧸ I)ᵐᵒᵖ := (Ideal.Quotient.mk I).op
    have hf' : Function.Surjective f := fun x => by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x.unop
      exact ⟨op y, op_injective.eq_iff.mpr hy⟩
    have hk : RingHom.ker f = J := by
      ext x
      change op (Ideal.Quotient.mk I x.unop) = 0 ↔ x ∈ J
      rw [← op_zero, op_injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
      rfl
    let eqv := (Ideal.quotEquivOfEq hk.symm).trans (f.quotientKerEquivOfSurjective hf')
    have : IsSemisimpleRing (R ⧸ I)ᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr hss
    exact eqv.symm.isSemisimpleRing

private theorem right_quotient_artinian (hp : P_9 R) (hf : P_79.{u}.right R) (hprim : ¬ P_74.left R)
    (hproj : ∀ L : Ideal R, L.FG → Module.Projective R L)
    (B : Ideal Rᵐᵒᵖ) [B.IsTwoSided] (hB0 : B ≠ ⊥) : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ B) := by
  have hwf : WellFoundedGT (Ideal Rᵐᵒᵖ) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  revert ‹B.IsTwoSided›
  induction B using WellFoundedGT.induction with
  | _ B ih =>
  intro hB
  let := hB
  by_cases hBt : B = ⊤
  · subst B
    infer_instance
  obtain ⟨P, hP2, hBP, hPt, hmax⟩ := Lenagan.exists_max hBt
  let := hP2
  have hP0 : P ≠ ⊥ := fun h => hB0 (le_bot_iff.mp (h ▸ hBP))
  obtain ⟨hinv, hss⟩ := maximal_good_op hp hf hprim hproj P hP0 hPt hmax
  let E := Lenagan.ext ιop P B
  have : E.IsTwoSided := Lenagan.isTwoSided_ext
  have hinj : Function.Injective ιop := fun x y h =>
    unop_injective (GoldieQuotient.ι_injective (congrArg unop h))
  have hlt : B < E := by
    refine lt_of_le_of_ne (Lenagan.le_ext P B) fun he => hPt ?_
    refine Lenagan.eq_top_of_invSet_subset hinj hinv.1 fun q hq => ?_
    let C : AddSubgroup Q := ((RingHom.range ι).toAddSubgroup.comap (AddMonoidHom.mulRight q.unop))
    have hle : AddSubgroup.closure {z | ∃ t : Q,
        (∀ x ∈ unopIdeal B, t * ι x ∈ Set.range ι) ∧ ∃ x ∈ unopIdeal B, z = t * ι x} ≤ C := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨t, ht, x, hx, rfl⟩
      have hxb : op x ∈ B := hx
      obtain ⟨y, hy⟩ := hq.1 (op x) (hBP hxb)
      have hG : y ∈ E := Ideal.subset_span ⟨q, hq, op x, hxb, hy.symm⟩
      have hyB : y ∈ B := he.symm ▸ hG
      change (t * ι x) * q.unop ∈ Set.range ι
      rw [mul_assoc, ← show ι y.unop = ι x * q.unop from congrArg unop hy]
      exact ht y.unop hyB
    have h' : (unopIdeal B : Ideal R) ≠ ⊥ := by
      obtain ⟨a, ha, h0⟩ := (Submodule.ne_bot_iff B).mp hB0
      exact (Submodule.ne_bot_iff _).mpr ⟨a.unop, ha, fun e => h0 (unop_injective e)⟩
    have h := hle (one_mem_leftTrace hp hf h')
    change 1 * q.unop ∈ Set.range ι at h
    obtain ⟨a, ha⟩ := (by simpa only [one_mul] using h : q.unop ∈ Set.range ι)
    exact ⟨op a, op_injective.eq_iff.mpr ha⟩
  let N : Submodule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ B) := Submodule.map B.mkQ E
  rw [isArtinian_iff_submodule_quotient N]
  refine ⟨?_, (Submodule.quotientQuotientEquivQuotient B E hlt.le).isArtinian_iff.mpr
    (ih E hlt (fun h => hB0 (le_bot_iff.mp (h ▸ hlt.le))))⟩
  have : IsSemisimpleRing (Rᵐᵒᵖ ⧸ P) := hss
  refine Lenagan.isArtinian_of_annihilated P fun p hp' x => ?_
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp x.property
  apply Subtype.ext
  rw [Submodule.coe_smul, ← hzx, ← map_smul, Submodule.mkQ_apply, smul_eq_mul,
    Submodule.coe_zero, Submodule.Quotient.mk_eq_zero]
  exact Lenagan.mul_mem_of_mem_ext hinj hp' hz

end Fractions

/-- Left Noetherianity from the fractional pairing and right Artinian factors. -/
theorem leftNoetherian (hp : P_9 R) (hh : P_70.right R) (hf : P_79.{u}.right R)
    (hprim : ¬ P_74.left R) : P_64.left R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact (inferInstance : IsNoetherianRing R)
  have hs := Goldie.semiprime_of_prime hp
  have hpo := P_9.symmetric hp
  have hNoOrth : FPFGoldie.NoInfCentralOrth Rᵐᵒᵖ := by
    rintro ⟨e, -, hc, h0, horth⟩
    rcases hpo (e 0) (e 1) (fun r => by rw [mul_assoc, ← hc 1 r, ← mul_assoc,
      horth 0 1 (by decide), zero_mul]) with h | h
    · exact h0 0 h
    · exact h0 1 h
  have hg := FPFGoldie.P_86_left_and_right_of_fpf (P_11.symmetric hs) hf hNoOrth
  have hNR : P_64.right R := T_274 ⟨hg.1.1, hh⟩
  have : IsNoetherianRing Rᵐᵒᵖ := hNR
  have hproj : P_71.left R := T_263 ⟨Or.inr hg.1.1, fun I _ => hh I⟩
  have hGL : P_86.left R := (RingProperty.left_iff_right_op R).mpr hg.2
  let : OreSet (nonZeroDivisors R) := T_254Aux.oreSetOfExists (Goldie.exists_ore hs hGL.2 hGL.1)
  have hbound := isLeftBounded_of_leftFPF hf hpo
  have hfg (L : Ideal R) (hL : IsEssential L) : L.FG := by
    obtain ⟨c, hcL, hc⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hs
      (Goldie.isLeftNonsingular_of_semiprime hs hGL.2) hGL.1 hL
    obtain ⟨B, hB, hB0, hBc⟩ := hbound (Ideal.span {op c})
      (by
        have hspan : (Ideal.span {op c} : Ideal Rᵐᵒᵖ) =
            LinearMap.range (LinearMap.mulRight Rᵐᵒᵖ (op c)) := by
          ext x
          rw [Ideal.mem_span_singleton', LinearMap.mem_range]
          rfl
        rw [hspan]
        exact Goldie.isEssential_range_mulRight hg.1.1
          (mem_nonZeroDivisors_iff.mp (DartLean.op_mem_nonZeroDivisors hc)).2)
    let := hB
    have : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ B) := right_quotient_artinian hp hf hprim hproj B hB0
    have : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span {op c}) :=
      _root_.isArtinian_of_surjective _ (Submodule.factor hBc) (Submodule.factor_surjective hBc)
    exact fg_of_isArtinian_rightQuotient hc hproj L hcL
  refine ⟨fun L => ?_⟩
  obtain ⟨C, hLC, hess⟩ := exists_disjoint_sup_essential L
  let f : L × C →ₗ[R] R := L.subtype.coprod C.subtype
  have hf' : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨l, c⟩ he
    change (l : R) + c = 0 at he
    have hmem : (l : R) ∈ L ⊓ C := ⟨l.property, by
      rw [eq_neg_of_add_eq_zero_left he]
      exact C.neg_mem c.property⟩
    have h0 : (l : R) = 0 := by rwa [hLC.eq_bot, Submodule.mem_bot] at hmem
    exact Prod.ext (Subtype.ext h0) (Subtype.ext (by simpa [h0] using he))
  have hrange : LinearMap.range f = L ⊔ C := (Submodule.sup_eq_range L C).symm
  have : Module.Finite R (LinearMap.range f) := Module.Finite.of_fg (hrange.symm ▸ hfg _ hess)
  have : Module.Finite R (L × C) := Module.Finite.equiv (LinearEquiv.ofInjective f hf').symm
  exact Module.Finite.iff_fg.mp (Module.Finite.of_surjective (LinearMap.fst R L C)
    (fun l => ⟨(l, 0), rfl⟩))

end DartLean.PrimeHereditaryFPF

namespace DartLean

universe u

/-- A prime right hereditary right FPF ring which is not left primitive is left Noetherian. -/
@[dart_ring_theorem]
theorem T_101596 {R : Type u} [Ring R] :
    P_9 R ∧ P_70.right R ∧ P_79.{u}.right R ∧ ¬ P_74.left R →
      P_64.left R := by
  rintro ⟨hp, hh, hf, hprim⟩
  exact PrimeHereditaryFPF.leftNoetherian hp hh hf hprim

/-- The opposite-ring form of T_101596. -/
theorem T_101596_mirror {R : Type u} [Ring R] :
    P_9 R ∧ P_70.left R ∧ P_79.{u}.left R ∧ ¬ P_74.right R →
      P_64.right R := by
  rintro ⟨hp, hh, hf, hprim⟩
  exact T_101596 (R := Rᵐᵒᵖ) ⟨P_9.symmetric hp,
    (RingProperty.left_iff_right_op R).mp hh, (RingProperty.left_iff_right_op R).mp hf, hprim⟩

end DartLean
