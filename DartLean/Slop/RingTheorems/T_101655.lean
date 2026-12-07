module

public import DartLean.Slop.NCAdicCompletion.SemilocalBezout
public import DartLean.Slop.ChainConditions.BezoutACCPSemiNoetherian
public import DartLean.Slop.ChainConditions.BezoutRadicalDivisibility
public import DartLean.Slop.ChainConditions.SemilocalBezoutACCPSemiNoetherian
public import DartLean.Slop.Divisibility.PIRJohnson
public import DartLean.Slop.Divisibility.PIRSemiprimeSplit
public import DartLean.Slop.Radicals.JacobsonQuasiRegular
public import DartLean.Slop.RingTheorems.T_214
public import DartLean.Slop.ChainConditions.BezoutGoldieNilKernel
public import DartLean.Slop.RingTheorems.T_100632
public import DartLean.Slop.RingTheorems.T_100720

@[expose] public section

/-! # Semilocal left Bézout rings with right ACCP are left Goldie

The radical completion is a left principal ideal ring. Its finite
truncations detect divisibility and the Bézout block condition. The
image of the original ring modulo the prime radical of its completion
is semiprime by density and closedness of principal left ideals. This
image is left Goldie by contraction of annihilators and the semilocal
Bézout uniform-dimension bound. The kernel is nilpotent by right ACCP,
and the nilpotent quotient theorem transfers left Goldie back to the
original ring.

For the structure of the left principal ideal ring used in the proof, see
A. V. Jategaonkar, *Left Principal Ideal Rings*, LNM 123, Springer, 1970,
II.4.3–II.4.10. No published source was found for the full implication.
-/

/-! ## Nilpotence of a divisible radical kernel

In a left Bézout ring with right ACCP, a radical kernel whose image admits the
stated right divisibility condition satisfies `KJ = K²`. An inclusion
`K^n ≤ J^(n+1)` then makes a power of `K` stable under multiplication by the
Jacobson radical, forcing that power to vanish.
-/

namespace DartLean.BezoutRadicalKernel

open MulOpposite

variable {R S : Type*} [Ring R] [Ring S]

private theorem eq_bot_of_le_mul_jacobson [IsBezout R] (hacc : P_88.right R)
    (I : Ideal R) [I.IsTwoSided] (hI : I ≤ I * Ring.jacobson R) : I = ⊥ := by
  let Iop := I.toTwoSided.op.asIdeal
  have hop {x : R} : op x ∈ Iop ↔ x ∈ I := by
    simp [Iop, TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_op_iff, Ideal.mem_toTwoSided]
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply SerialRightACCP.eq_zero_of_forall_eq_mul_jacobson hacc (S := (I : Set R)) ?_ hx
  intro a ha _
  have hamem : op a ∈ Ring.jacobson Rᵐᵒᵖ • Iop := by
    refine Submodule.mul_induction_on (hI ha) ?_ ?_
    · intro b hb j hj
      rw [op_mul, ← smul_eq_mul]
      exact Submodule.smul_mem_smul (TauCeti.Ring.mem_jacobson_mulOpposite_iff.mpr hj) (hop.mpr hb)
    · intro b c hb hc
      rw [op_add]
      exact add_mem hb hc
  obtain ⟨b, hb, j, hj, hab⟩ :=
    BezoutACCPSemiNoetherian.exists_eq_mul_of_mem_smul Iop hamem
  exact ⟨b, hop.mp hb, j, hj, hab⟩

/-- A radical kernel with the displayed divisibility condition is nilpotent
as soon as one of its powers lies in the next Jacobson radical power. -/
theorem isNilpotent_ker [IsDedekindFiniteMonoid S] (hb : IsBezout R) (hacc : P_88.right R)
    (f : R →+* S) (hf : Function.Surjective f) (hKJ : RingHom.ker f ≤ Ring.jacobson R)
    (hpow : ∃ n : ℕ, RingHom.ker f ^ n ≤ Ring.jacobson R ^ (n + 1)) (d : R)
    (hd : ∀ x : S, x * f d = 0 → x = 0)
    (hdiv : ∀ v : R, ∀ j ∈ Ring.jacobson R, ∃ a : S, (1 - f v * f d) * a = f j) :
    IsNilpotent (RingHom.ker f) := by
  let K := RingHom.ker f
  let J := Ring.jacobson R
  let : IsBezout R := hb
  have : K.IsTwoSided := inferInstanceAs (RingHom.ker f).IsTwoSided
  have : J.IsTwoSided := inferInstanceAs (Ring.jacobson R).IsTwoSided
  have hKJ' : K * J = K * K := by
    refine le_antisymm ?_ (Ideal.mul_mono le_rfl hKJ)
    intro a ha
    refine Submodule.mul_induction_on ha ?_ (fun _ _ => add_mem)
    intro x hx j hj
    obtain ⟨c, ⟨hc, r, hr⟩, hmax⟩ :=
      BezoutACCP.exists_max_right hacc
        (fun c => c ∈ K ∧ ∃ r : R, x = c * r) ⟨hx, 1, (mul_one x).symm⟩
    obtain ⟨b, hb, hbc⟩ := BezoutRadicalDivisibility.exists_mul_eq hb f
      (fun a ha => hKJ ha) hd hc
    obtain ⟨v, hv⟩ := hmax b ⟨hb, d * r, by rw [← mul_assoc, hbc, ← hr]⟩ ⟨d, hbc.symm⟩
    have hcann : c * (1 - v * d) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← hv, hbc, sub_self]
    have hrj : r * j ∈ J := J.mul_mem_left r hj
    obtain ⟨a, ha⟩ := hdiv v (r * j) hrj
    obtain ⟨z, rfl⟩ := hf a
    have hk : r * j - (1 - v * d) * z ∈ K := by
      change f _ = 0
      rw [map_sub, map_mul f (1 - v * d) z, map_sub, map_one, map_mul f v d, ha, sub_self]
    have hprod := Ideal.mul_mem_mul hc hk
    rwa [mul_sub, ← mul_assoc c (1 - v * d), hcann, zero_mul, sub_zero, ← mul_assoc, ← hr] at hprod
  have hpowers (n : ℕ) : K ^ (n + 1) = K * J ^ n := by
    induction n with
    | zero => rw [Submodule.pow_one, Submodule.pow_zero, Ideal.IsTwoSided.mul_one]
    | succ n ih =>
      rw [Ideal.IsTwoSided.pow_succ (I := K) (n + 1), ih, ← Ideal.mul_assoc, ← hKJ',
        Ideal.mul_assoc, ← Ideal.IsTwoSided.pow_succ (I := J) n]
  obtain ⟨n, hn⟩ := hpow
  have hstable : K ^ (n + 1) ≤ K ^ (n + 1) * J := calc
    K ^ (n + 1) = K * K ^ n := Ideal.IsTwoSided.pow_succ (I := K) n
    _ ≤ K * J ^ (n + 1) := Ideal.mul_mono le_rfl hn
    _ = K ^ (n + 1) * J := by rw [hpowers, Submodule.pow_succ, ← Ideal.mul_assoc]
  exact ⟨n + 1, eq_bot_of_le_mul_jacobson hacc _ hstable⟩

end DartLean.BezoutRadicalKernel

namespace DartLean.SemilocalBezoutCompletion

/-! ## A regular element in the image in the reduced completion

Use a minimal subset of the prime coordinates that still detects the kernel on the source
ring. A necessary coordinate killing the radical is simple. Minimality supplies a source
element supported there, and simplicity gives a lift of the coordinate identity with the
same support. Adding these supported identities to the radical generator gives the desired
regular element. For elements of the source radical, division by `1 - v * d` uses the inverse
of `1 - v * q`, where `q` is the radical generator before adding the identities.
-/

open _root_.Ideal

variable {R C : Type*} [Ring R] [Ring C]

private theorem exists_minimal_coordinates {ι : Type*} [Finite ι] [DecidableEq ι]
    (f : R →+* C) (P : ι → Ideal C) (N : Ideal C) (hN : (⨅ i, P i) = N) :
    ∃ T : Finset ι,
      (∀ x : R, (∀ i ∈ T, f x ∈ P i) → f x ∈ N) ∧
      ∀ i ∈ T, ∃ x : R, (∀ j ∈ T.erase i, f x ∈ P j) ∧ f x ∉ P i := by
  classical
  let := Fintype.ofFinite ι
  let good (T : Finset ι) := ∀ x : R, (∀ i ∈ T, f x ∈ P i) → f x ∈ N
  have hex : ∃ n : ℕ, ∃ T : Finset ι, T.card = n ∧ good T := by
    refine ⟨Finset.univ.card, Finset.univ, rfl, fun x hx => ?_⟩
    rw [← hN, Submodule.mem_iInf]
    exact fun i => hx i (Finset.mem_univ _)
  obtain ⟨T, hcard, hT⟩ := Nat.find_spec hex
  refine ⟨T, hT, fun i hi => ?_⟩
  have herase : ¬ good (T.erase i) := fun h =>
    (not_lt_of_ge (Nat.find_min' hex ⟨T.erase i, rfl, h⟩))
      (hcard ▸ Finset.card_erase_lt_of_mem hi)
  obtain ⟨x, hnot⟩ := not_forall.mp herase
  obtain ⟨hx, hxN⟩ := not_imp.mp hnot
  refine ⟨x, hx, fun hxi => hxN (hT x fun j hj => ?_)⟩
  by_cases hji : j = i
  · simpa only [hji] using hxi
  · exact hx j (Finset.mem_erase.mpr ⟨hji, hj⟩)

private theorem exists_supported_one {ι : Type*} [DecidableEq ι]
    (f : R →+* C) (P : ι → Ideal C) [∀ i, (P i).IsTwoSided]
    {T : Finset ι} {i : ι} [IsSimpleRing (C ⧸ P i)]
    (hs : Function.Surjective ((Ideal.Quotient.mk (P i)).comp f))
    {x : R} (hx : ∀ j ∈ T.erase i, f x ∈ P j) (hxi : f x ∉ P i) :
    ∃ e : R, (∀ j ∈ T.erase i, f e ∈ P j) ∧ Ideal.Quotient.mk (P i) (f e) = 1 := by
  let U : Ideal R := ⨅ j : {j // j ∈ T.erase i}, (P j.val).comap f
  have hU (y : R) : y ∈ U ↔ ∀ j ∈ T.erase i, f y ∈ P j := by
    rw [Submodule.mem_iInf]
    exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.val j.property⟩
  let : U.IsTwoSided := ⟨fun _ hy => (hU _).mpr fun j hj => by
    rw [map_mul]
    exact (P j).mul_mem_right _ ((hU _).mp hy j hj)⟩
  let g := (Ideal.Quotient.mk (P i)).comp f
  let : RingHomSurjective g := ⟨hs⟩
  have hxmap := Ideal.mem_map_of_mem g ((hU x).mpr hx)
  have hne : U.map g ≠ ⊥ := by
    intro hbot
    apply hxi
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change g x = 0
    simpa only [hbot, Ideal.mem_bot] using hxmap
  let V := (U.map g).toTwoSided
  have hV : V.asIdeal = U.map g := Ideal.asIdeal_toTwoSided _
  have htop : V = ⊤ := (IsSimpleRing.simple.eq_bot_or_eq_top V).resolve_left fun h =>
    hne (by rw [← hV, h, TwoSidedIdeal.bot_asIdeal])
  have hone : (1 : C ⧸ P i) ∈ U.map g := by
    rw [← hV, htop, TwoSidedIdeal.top_asIdeal]
    exact Submodule.mem_top
  obtain ⟨e, he, he1⟩ := (Ideal.mem_map_iff_of_surjective g hs).mp hone
  exact ⟨e, (hU _).mp he, he1⟩

private theorem simple_coordinate_of_radical_le [IsSemisimpleRing (C ⧸ Ring.jacobson C)]
    (P : Ideal C) [P.IsTwoSided] (hP : P ≠ ⊤)
    (hprime : ∀ x y : C, (∀ r : C, x * r * y ∈ P) → x ∈ P ∨ y ∈ P)
    (hJ : Ring.jacobson C ≤ P) : IsSimpleRing (C ⧸ P) := by
  let : Nontrivial (C ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP
  let g := Ideal.Quotient.lift (Ring.jacobson C) (Ideal.Quotient.mk P)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hJ hx))
  let : IsSemisimpleRing (C ⧸ P) :=
    g.isSemisimpleRing_of_surjective (Ideal.Quotient.lift_surjective_of_surjective _ _
      Ideal.Quotient.mk_surjective)
  apply T_214Aux.isSimpleRing_of_prime
  intro x y hxy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hh := hprime a b fun c => Ideal.Quotient.eq_zero_iff_mem.mp (by
    simpa only [map_mul] using hxy (Ideal.Quotient.mk P c))
  exact hh.imp Ideal.Quotient.eq_zero_iff_mem.mpr Ideal.Quotient.eq_zero_iff_mem.mpr

/-- A radical generator in a semilocal left PIR can be adjusted on simple coordinates to
become right-multiplication regular on the image modulo a semiprime ideal. Each `1 - v * d`
then divides every source-radical element on the left in that image. -/
theorem exists_regular_image_element [IsPrincipalIdealRing C]
    [IsSemisimpleRing (C ⧸ Ring.jacobson C)]
    (f : R →+* C) (hdense : ∀ x : C, ∃ r : R, x - f r ∈ Ring.jacobson C)
    (hrad : ∀ j ∈ Ring.jacobson R, f j ∈ Ring.jacobson C)
    {q : R} (hq : q ∈ Ring.jacobson R) (hgen : Ring.jacobson C = Ideal.span {f q})
    (N : Ideal C) [N.IsTwoSided] (hN : N ≠ ⊤)
    (hsemi : ∀ x, (∀ r, x * r * x ∈ N) → x ∈ N) :
    ∃ d : R, (∀ x : R, Ideal.Quotient.mk N (f (x * d)) = 0 →
      Ideal.Quotient.mk N (f x) = 0) ∧
      ∀ (v j : R), j ∈ Ring.jacobson R →
        ∃ a : R, Ideal.Quotient.mk N (f ((1 - v * d) * a)) = Ideal.Quotient.mk N (f j) := by
  classical
  obtain ⟨k, P, hPtwo, hNP, hP, hprime, -, hInf⟩ :=
    PIRSemiprimeSplit.exists_prime_split N hN hsemi
  let : ∀ i, (P i).IsTwoSided := hPtwo
  obtain ⟨T, hdetect, hmin⟩ := exists_minimal_coordinates f P N hInf
  let Z := T.filter fun i => f q ∈ P i
  let π (i : Fin k) := (Ideal.Quotient.mk (P i)).comp f
  have hπ (i : Fin k) (x : R) : π i x = 0 ↔ f x ∈ P i :=
    Ideal.Quotient.eq_zero_iff_mem
  have hJ (i : Fin k) (hi : i ∈ Z) : Ring.jacobson C ≤ P i := by
    rw [hgen, Ideal.span_singleton_le_iff_mem]
    exact (Finset.mem_filter.mp hi).2
  have he (i : {i // i ∈ Z}) :
      ∃ e : R, (∀ j ∈ T.erase i.val, f e ∈ P j) ∧ π i.val e = 1 := by
    have hi := (Finset.mem_filter.mp i.property).1
    let := simple_coordinate_of_radical_le (P i.val) (hP i.val) (hprime i.val) (hJ _ i.property)
    obtain ⟨x, hx, hxi⟩ := hmin i.val hi
    refine exists_supported_one f P (T := T) (i := i.val) ?_ hx hxi
    intro y
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := hdense c
    exact ⟨r, (Ideal.Quotient.eq.mpr (hJ _ i.property hr)).symm⟩
  choose e he0 he1 using he
  let E := ∑ i ∈ Z.attach, e i
  have hE (i : Fin k) (hi : i ∈ T) : π i E = if i ∈ Z then 1 else 0 := by
    rw [map_sum]
    split_ifs with hzi
    · let j : {i // i ∈ Z} := ⟨i, hzi⟩
      rw [Finset.sum_eq_single j]
      · exact he1 j
      · intro l _ hlj
        refine (hπ _ _).mpr (he0 l i (Finset.mem_erase.mpr ⟨?_, hi⟩))
        exact fun h => hlj (Subtype.ext h.symm)
      · exact fun hn => False.elim (hn (Finset.mem_attach _ _))
    · refine Finset.sum_eq_zero fun j _ => (hπ _ _).mpr (he0 j i (Finset.mem_erase.mpr ⟨?_, hi⟩))
      exact fun h => hzi (h ▸ j.property)
  let d := q + E
  have hd (i : Fin k) (hi : i ∈ T) : π i d = if i ∈ Z then 1 else π i q := by
    rw [map_add, hE i hi]
    split_ifs with hz
    · rw [(hπ i q).mpr ((Finset.mem_filter.mp hz).2), zero_add]
    · rw [add_zero]
  let : (Ideal.span ({f q} : Set C)).IsTwoSided := hgen ▸ inferInstance
  refine ⟨d, ?_, ?_⟩
  · intro x hx
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (hdetect x fun i hi => (hπ i x).mp ?_)
    have hx' : π i x * π i d = 0 := by
      rw [← map_mul]
      exact (hπ i (x * d)).mpr (hNP i (Ideal.Quotient.eq_zero_iff_mem.mp hx))
    rw [hd i hi] at hx'
    by_cases hz : i ∈ Z
    · simpa [hz] using hx'
    · apply (hπ i x).mpr
      have hqi : f q ∉ P i := fun h => hz (Finset.mem_filter.mpr ⟨hi, h⟩)
      simp only [ite_eq_right hz, ← map_mul] at hx'
      refine PIRJohnson.mem_of_mul_pow_mem_of_prime_rel (P i) (hprime i) (f q) hqi 1 (f x) ?_
      simpa only [pow_one, map_mul] using (hπ i (x * q)).mp hx'
  · intro v j hj
    obtain ⟨b, hb⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson
      (Ideal.mul_mem_left (Ring.jacobson R) v hq)).exists_right_inv
    let a := b * j
    use a
    rw [Ideal.Quotient.eq, ← map_sub]
    apply hdetect
    intro i hi
    apply (hπ i _).mp
    rw [map_sub, sub_eq_zero]
    by_cases hz : i ∈ Z
    · have hji := (hπ i j).mpr (hJ i hz (hrad j hj))
      simp [a, hji]
    · have hdi : π i d = π i q := by simpa [hz] using hd i hi
      have hprod : π i ((1 - v * d) * a) = π i ((1 - v * q) * a) := by
        simp only [map_mul, map_sub, map_one, hdi]
      rw [hprod]
      simp only [a, ← mul_assoc, hb, one_mul]

end DartLean.SemilocalBezoutCompletion

namespace DartLean

open _root_.NCAdicCompletion

universe u

variable {R : Type u} [Ring R]

open SemilocalBezoutCompletion

@[dart_ring_theorem]
theorem T_101655 : P_24 R ∧ P_67.left R ∧ P_88.right R → P_86.left R := by
  rintro ⟨h24, hb, hacc⟩
  let _ : IsBezout R := hb
  rcases subsingleton_or_nontrivial R with hzero | hnt
  · exact T_10 (show IsNoetherianRing R from inferInstance)
  have : Nontrivial (R ⧸ J R) := Ideal.Quotient.nontrivial_iff.mpr (Ring.jacobson_lt_top R).ne
  have : Nontrivial (C R) := (evalOneRingHom_surjective (J R)).nontrivial
  have : IsPrincipalIdealRing (C R) := isPrincipalIdealRing_completion h24 hb
  have : IsSemisimpleRing (C R ⧸ J (C R)) := semisimple_top_completion h24
  obtain ⟨q, hq, hgen⟩ := exists_generator_completion h24 hb
  obtain ⟨N, _, ⟨k, hk⟩, -, hsemi⟩ := PIRJohnson.exists_largest_nilpotent (R := C R)
  have hNJ : N ≤ J (C R) := CenterTopRegular.le_jacobson_of_forall_isNilpotent
    (fun x hx => ⟨k, by simpa [hk] using (Ideal.pow_mem_pow hx k)⟩)
  have hN : N ≠ ⊤ := ne_top_of_le_ne_top (Ring.jacobson_lt_top (C R)).ne hNJ
  have hiJ (j : R) (hj : j ∈ J R) : ι R j ∈ J (C R) := by
    rw [radical_completion h24, RingHom.mem_ker, evalOneRingHom_ofRingHom,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hj
  obtain ⟨d, hd, hdiv⟩ := exists_regular_image_element (ι R)
    (dense_mod_radical h24) hiJ hq hgen N hN hsemi
  let B := C R ⧸ N
  let g : R →+* B := (Ideal.Quotient.mk N).comp (ι R)
  let f : R →+* g.range := g.rangeRestrict
  have hf : Function.Surjective f := g.rangeRestrict_surjective
  let p : g.range →+* B := g.range.subtype
  have hp : Function.Injective p := Subtype.val_injective
  have hKJ : RingHom.ker f ≤ J R := by
    intro x hx
    have hg : g x = 0 := congrArg Subtype.val (RingHom.mem_ker.mp hx)
    have hJ := hNJ (Ideal.Quotient.eq_zero_iff_mem.mp hg)
    rw [radical_completion h24, RingHom.mem_ker, evalOneRingHom_ofRingHom,
      Ideal.Quotient.eq_zero_iff_mem] at hJ
    exact hJ
  have hpow : RingHom.ker f ^ k ≤ J R ^ (k + 1) := by
    have hmem (n : ℕ) {x : R} (hx : x ∈ RingHom.ker f ^ n) : ι R x ∈ N ^ n := by
      induction n generalizing x with
      | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ n ih =>
        rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hx ⊢
        refine Submodule.mul_induction_on hx (fun a ha b hb' => ?_) (fun a b ha hb' => ?_)
        · rw [map_mul]
          exact Ideal.mul_mem_mul (ih ha)
            (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val (RingHom.mem_ker.mp hb')))
        · rw [map_add]
          exact add_mem ha hb'
    intro x hx
    have hzero : ι R x = 0 := Ideal.mem_bot.mp (hk ▸ hmem k hx)
    have he : π R (k + 1) x = 0 := by
      rw [← ev_ι, hzero, map_zero]
    rw [Ideal.Quotient.eq_zero_iff_mem, smul_top_eq_pow] at he
    exact he
  have hreg (x : g.range) (hx : x * f d = 0) : x = 0 := by
    obtain ⟨a, rfl⟩ := hf x
    apply hp
    exact hd a (by rw [map_mul]; exact congrArg Subtype.val hx)
  have hdiv' (v j : R) (hj : j ∈ J R) :
      ∃ a : g.range, (1 - f v * f d) * a = f j := by
    obtain ⟨a, ha⟩ := hdiv v j hj
    refine ⟨f a, hp ?_⟩
    change (1 - g v * g d) * g a = g j
    change g ((1 - v * d) * a) = g j at ha
    simpa only [map_mul, map_sub, map_one] using ha
  have h24S : P_24 g.range := by
    have : RingHomSurjective f := ⟨hf⟩
    have : IsSemisimpleRing (R ⧸ J R) :=
      isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
    have : IsSemisimpleRing (g.range ⧸ J g.range) :=
      JacobsonQuotient.isSemisimpleRing_quotient_jacobson f
    exact (show IsArtinianRing (g.range ⧸ J g.range) from inferInstance)
  have : IsDedekindFiniteMonoid g.range := T_100632_isDedekindFiniteMonoid_of_P_24 h24S
  have hnil := BezoutRadicalKernel.isNilpotent_ker hb hacc f hf hKJ ⟨k, hpow⟩ d hreg hdiv'
  have h11 : P_11 g.range := by
    intro x hx
    obtain ⟨a, rfl⟩ := hf x
    apply hp
    change g a = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hsemi (ι R a)
    intro c
    apply mem_of_forall_eval_mem_map h24 hb (IsPrincipalIdealRing.principal N)
    intro n
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ev R n c)
    have hN' : ι R a * ι R r * ι R a ∈ N := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simp only [map_mul]
      exact congrArg Subtype.val (hx (f r))
    apply (Ideal.mem_map_iff_of_surjective _ (evalRingHom_surjective (J R) n)).mpr
    have hπ : ev R n (ι R r) = ev R n c := hr
    exact ⟨_, hN', by simp only [map_mul, hπ]⟩
  have hB : IsPrincipalIdealRing B :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk N) Ideal.Quotient.mk_surjective
  have h89 : P_89.left g.range := LeftPIRCoherent.P_89_left_of_injective p hp
    (DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance)
  have h86 : P_86.left g.range :=
    T_116_mirror.mpr ⟨h89, T_100720 ⟨h24S, IsBezout.of_surjective f hf⟩⟩
  exact (BezoutGoldieNilKernel.chainConditions_of_quotient f hf hnil hb hacc h11 h86).1

theorem T_101655_mirror : P_24 R ∧ P_67.right R ∧ P_88.left R → P_86.right R :=
  fun ⟨h24, hb, hacc⟩ =>
    T_101655 (R := Rᵐᵒᵖ) ⟨P_24.symmetric h24, hb, RingProperty.right_op_of_left R hacc⟩

end DartLean
