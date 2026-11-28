module

public import DartLean.Slop.Injectivity.FIInjectiveAbelianUGP
public import DartLean.Slop.Injectivity.HullSemisimpleRep
public import DartLean.Slop.PI.PISurjective
public import DartLean.Slop.ChainConditions.GoldieSemiprime
public import DartLean.Slop.RingTheorems.T_100138
public import DartLean.Slop.RingTheorems.T_100595
public import DartLean.Slop.Regular.IdempotentCancellation
public import DartLean.Slop.Regular.RankFunction

@[expose] public section

universe u

namespace DartLean

/-! # Opposite-sided unique generators in PI FI-injective rings

For two generators of the same principal right ideal, choose left-module projections fixing
each generator and killing a maximal disjoint left ideal. FI-injectivity first produces
multipliers with these two actions. Goldie's theorem for prime PI rings and polynomial
idempotent correction then give actual idempotents. The multipliers relating the generators
are inverse isomorphisms between the idempotent summands modulo the Jacobson radical.

To extend those maps to the whole ring, embed the radical quotient in the opposite of the
injective-hull endomorphism ring modulo maps with essential kernel. The latter ring is regular
and inherits the PI by extending the finitely many suffix evaluations at each vector of an
essential submodule. It has stable range one. FI-injectivity also puts the off-diagonal corners
for each lifted idempotent in the image of the embedding. Stable range one gives a unit
between the two decompositions, and a correction using the off-diagonal corners puts both
the complementary isomorphism and its inverse in that image. Lifting the unit gives the
required relation between the two generators.

This is a direct proof; no published source for the full implication is known.
-/

namespace PIFIUGP

variable {R : Type u} [Ring R]

/-- The restriction of multiplication by `c` to its image is injective if `c = c² y`.
In an Artinian ring it is then surjective, making `c y` a projection. -/
private theorem idem_mul_of_mul_mul_eq [IsArtinianRing R] {c y : R}
    (h : c * c * y = c) : IsIdempotentElem (c * y) := by
  let I : Ideal R := Ideal.span {c}
  let f : I →ₗ[R] I := (LinearMap.mulRight R c).restrict (p := I) (q := I) (fun x _ =>
    Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩)
  have hf : Function.Injective f := by
    intro x z heq
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp x.property
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp z.property
    have hc : (x : R) * c = (z : R) * c := congrArg Subtype.val heq
    apply Subtype.ext
    have H := congrArg (fun v : R => v * y) hc
    simpa only [← hs, ← ht, mul_assoc, ← mul_assoc c c y, h] using H
  obtain ⟨v, hv⟩ := IsArtinian.surjective_of_injective_endomorphism f hf
    (⟨c, Ideal.mem_span_singleton_self c⟩ : I)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp v.property
  have hsc : s * c * c = c := by
    rw [hs]
    exact congrArg Subtype.val hv
  have hsy : s * c = c * y := by
    calc s * c = s * (c * c * y) := by rw [h]
      _ = c * y := by rw [← mul_assoc s (c * c), ← mul_assoc s c c, hsc]
  change c * y * (c * y) = c * y
  calc c * y * (c * y) = s * c * (c * y) := congrArg (fun z => z * (c * y)) hsy.symm
    _ = s * c := by rw [mul_assoc s c, ← mul_assoc c c, h]
    _ = c * y := hsy

private theorem isNilpotent_mul_sub_of_mul_mul_eq (hpi : P_51 R) {c y : R}
    (h : c * c * y = c) : IsNilpotent (c * y - (c * y) ^ 2) := by
  apply isNilpotent_of_mem_primeRadical
  rw [mem_primeRadical]
  intro P hP
  let π := Ideal.Quotient.mk P.asIdeal
  have hp : P_9 (R ⧸ P.asIdeal) := (prime_quotient_iff P).mpr hP.2
  have hs := T_29 hp
  have hg := T_100138_left hp (P51.P_51_of_surjective π Ideal.Quotient.mk_surjective hpi)
  let := GoldieSemiprime.oreSet hs hg
  let Q := OreLocalization (nonZeroDivisors (R ⧸ P.asIdeal)) (R ⧸ P.asIdeal)
  let : IsArtinianRing Q := GoldieSemiprime.isArtinianRing_oreLocalization hs hg
  let ι : (R ⧸ P.asIdeal) →+* Q := OreLocalization.numeratorRingHom
  have hι : Function.Injective ι := OreLocalization.numeratorHom_inj inf_le_left
  let φ := ι.comp π
  have heq : φ c * φ c * φ y = φ c := by simp only [← map_mul, h]
  have he := (idem_mul_of_mul_mul_eq heq).eq
  have hz : φ (c * y - (c * y) ^ 2) = 0 := by simp [pow_two, he]
  apply TwoSidedIdeal.mem_asIdeal.mp
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact hι (by simpa [φ, ι] using hz)

private theorem idem_of_pi (h : P_108.left R)
    (hpi : P_51 R) {b c : R} {K : Ideal R}
    (hmax : Maximal (fun K' : Ideal R => Disjoint (Ideal.span {b}) K') K)
    (hcK : ∀ k ∈ K, k * c = 0) (hbc : b * c = b) :
    ∃ e : R, IsIdempotentElem e ∧ b * e = b ∧ ∀ k ∈ K, k * e = 0 := by
  -- `l(c²) ⊆ l(c)`
  have hcc : ∀ x : R, x * (c * c) = 0 → x * c = 0 := by
    set K' : Ideal R := LinearMap.ker (LinearMap.mulRight R (c * c))
    have hdisj : Disjoint (Ideal.span {b}) K' := by
      rw [Submodule.disjoint_def]
      intro x hxL hxK
      have hx : x * (c * c) = 0 := hxK
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hxL
      rwa [smul_eq_mul, ← mul_assoc, mul_assoc s b c, hbc, mul_assoc s b c, hbc] at hx
    have hKK' : K ≤ K' := by
      intro x hx
      change x * (c * c) = 0
      rw [← mul_assoc, hcK x hx, zero_mul]
    intro x hx
    exact hcK x (hmax.2 hdisj hKK' hx)
  obtain ⟨y, hy⟩ := (P_95_iff R).1 (T_160 h) (c * c) c hcc
  set e : R := c * y with he_def
  have hbe : b * e = b := by
    have hby : b * y = b := by
      calc b * y = b * c * c * y := by rw [hbc, hbc]
        _ = b * c := by rw [mul_assoc, mul_assoc, ← mul_assoc c c y, ← hy]
        _ = b := hbc
    rw [he_def, ← mul_assoc, hbc, hby]
  have hKe : ∀ k ∈ K, k * e = 0 := fun k hk => by rw [he_def, ← mul_assoc, hcK k hk, zero_mul]
  obtain ⟨n₀, hn₀⟩ := isNilpotent_mul_sub_of_mul_mul_eq hpi hy.symm
  set n := n₀ + 1
  have hn : (e - e ^ 2) ^ n = 0 := by rw [pow_succ, hn₀, zero_mul]
  refine ⟨1 - (1 - e ^ n) ^ n, isIdempotentElem_one_sub_one_sub_pow_pow _ _ hn, ?_, ?_⟩
  · have hbp : ∀ k : ℕ, b * e ^ k = b := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ih, hbe]
    have h1 : b * (1 - e ^ n) = 0 := by rw [mul_sub, mul_one, hbp, sub_self]
    have h2 : b * (1 - e ^ n) ^ n = 0 := by
      rw [pow_succ', ← mul_assoc, h1, zero_mul]
    rw [mul_sub, mul_one, h2, sub_zero]
  · intro k hk
    have hkp : ∀ j : ℕ, k * e ^ (j + 1) = 0 := fun j => by
      rw [pow_succ', ← mul_assoc, hKe k hk, zero_mul]
    have h1 : k * (1 - e ^ n) = k := by
      rw [mul_sub, mul_one, hkp, sub_zero]
    have h2 : ∀ j : ℕ, k * (1 - e ^ n) ^ j = k := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← mul_assoc, ih, h1]
    rw [mul_sub, mul_one, h2, sub_self]

section Hull

variable {E : Type u} [AddCommGroup E] [Module R E] {ι : R →ₗ[R] E}

/-- Restrict an operator that carries the image of an ideal back into the original ring. -/
private noncomputable def restrictToRing (hi : Function.Injective ι) (H : Module.End R E)
    (I : Ideal R) (hI : ∀ x ∈ I, H (ι x) ∈ LinearMap.range ι) : I →ₗ[R] R :=
  (LinearEquiv.ofInjective ι hi).symm.toLinearMap ∘ₗ
    ((H ∘ₗ ι) ∘ₗ I.subtype).codRestrict (LinearMap.range ι) (fun x => hI x x.property)

private theorem map_restrictToRing (hi : Function.Injective ι) (H : Module.End R E)
    (I : Ideal R) (hI : ∀ x ∈ I, H (ι x) ∈ LinearMap.range ι) (x : I) :
    ι (restrictToRing hi H I hI x) = H (ι x) := by
  change ι ((LinearEquiv.ofInjective ι hi).symm ⟨H (ι x), hI x x.property⟩) = _
  exact congrArg Subtype.val ((LinearEquiv.ofInjective ι hi).apply_symm_apply _)

private theorem exists_agrees_on_fg (hi : Function.Injective ι) (hfi : P_108.left R)
    (H : Module.End R E) (I : Ideal R) (hI : ∀ x ∈ I, H (ι x) ∈ LinearMap.range ι)
    (hfg : I.FG) : ∃ s : R, ∀ x ∈ I, H (ι x) = ι (x * s) := by
  let f := restrictToRing hi H I hI
  have hfg' : (LinearMap.range f).FG := by
    rw [LinearMap.range_eq_map]
    exact ((Submodule.fg_top I).mpr hfg).map f
  obtain ⟨s, hs⟩ := (FIInjective.extends_iff_exists_mul f).1 (hfi I f hfg')
  exact ⟨s, fun x hx => by rw [← hs x hx]; exact (map_restrictToRing hi H I hI ⟨x, hx⟩).symm⟩

private def words {n : ℕ} : ℕ → Finset (List (Fin n))
  | 0 => {[]}
  | k + 1 => insert [] (Finset.univ.biUnion fun i => (words k).image (List.cons i))

private theorem mem_words {n k : ℕ} {w : List (Fin n)} : w ∈ words k ↔ w.length ≤ k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons i w => simp [words, ih]

private def applyWord {n : ℕ} (T : Fin n → Module.End R E) (w : List (Fin n)) :
    Module.End R E := FreeMonoid.lift T (FreeMonoid.ofList w)

private theorem applyWord_cons {n : ℕ} (T : Fin n → Module.End R E) (i : Fin n)
    (w : List (Fin n)) (v : E) : applyWord T (i :: w) v = T i (applyWord T w v) := by
  rw [applyWord, FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of]
  rfl

/-- The PI passes to the quotient of the hull endomorphism ring by essential kernels. -/
private theorem pi_hull_quot (hι : IsInjectiveHull ι) (hfi : P_108.left R) (hpi : P_51 R) :
    P_51 (Module.End R E ⧸ QCNonIBN.singularIdeal R E) := by
  classical
  obtain ⟨n, p, ⟨w, hw, hmax⟩, hp⟩ := P_51.symmetric hpi
  refine ⟨n, p, ⟨w, hw, hmax⟩, fun q => ?_⟩
  choose T hT using fun i => Ideal.Quotient.mk_surjective (I := QCNonIBN.singularIdeal R E) (q i)
  have heval : P51.evalPI q p = Ideal.Quotient.mk _ (P51.evalPI T p) := by
    rw [P51.evalPI_map]
    simp only [hT]
  rw [heval, Ideal.Quotient.eq_zero_iff_mem]
  let degree := w.toList.length
  let W : Submodule R E := (words degree).inf fun v =>
    (LinearMap.range ι).comap (applyWord T v)
  have hW : IsEssential W := FPFDeltaStar.isEssential_finset_inf _ _
    (fun v _ => essential_comap _ hι.essential_range)
  refine hW.mono fun x hx => ?_
  change P51.evalPI T p x = 0
  have hx' (v : List (Fin n)) (hv : v.length ≤ degree) :
      applyWord T v x ∈ LinearMap.range ι :=
    (Finset.inf_le (mem_words.2 hv) : W ≤ _) hx
  let before (i : Fin n) := (words degree).filter (fun v => (i :: v).length ≤ degree)
  have hv (i : Fin n) (v : before i) :
      applyWord T (v : List (Fin n)) x ∈ LinearMap.range ι :=
    hx' _ (mem_words.1 (Finset.mem_filter.1 v.property).1)
  choose r hr using hv
  let I (i : Fin n) : Ideal R := Ideal.span (Set.range (r i))
  have hI (i : Fin n) : ∀ z ∈ I i, T i (ι z) ∈ LinearMap.range ι := by
    change I i ≤ (LinearMap.range ι).comap (T i ∘ₗ ι)
    refine Ideal.span_le.2 ?_
    rintro _ ⟨v, rfl⟩
    change T i (ι (r i v)) ∈ LinearMap.range ι
    rw [hr, ← applyWord_cons]
    exact hx' _ (Finset.mem_filter.1 v.property).2
  have hfg (i : Fin n) : (I i).FG :=
    Submodule.fg_def.2 ⟨_, Set.finite_range _, rfl⟩
  choose s hs using fun i => exists_agrees_on_fg hι.injective_map hfi (T i) (I i) (hI i) (hfg i)
  have hword (v : List (Fin n)) (hv : v.length ≤ degree) :
      applyWord T v x = applyWord (fun i => HullSemisimpleRep.ext hι (s i)) v x := by
    induction v with
    | nil => rfl
    | cons i v ih =>
      have hv' : v.length ≤ degree := by simp only [List.length_cons] at hv; omega
      let v' : before i := ⟨v, Finset.mem_filter.2 ⟨mem_words.2 hv', hv⟩⟩
      rw [applyWord_cons, applyWord_cons, ← ih hv', ← hr i v',
        hs i _ (Ideal.subset_span (Set.mem_range_self v')),
        HullSemisimpleRep.ext_apply]
  have hxR : x ∈ LinearMap.range ι := by simpa [applyWord] using hx' [] (Nat.zero_le _)
  obtain ⟨z, rfl⟩ := hxR
  have hop (v : List (Fin n)) : applyWord (fun i => HullSemisimpleRep.ext hι (s i)) v (ι z) =
      ι (z * (FreeMonoid.lift (fun i => MulOpposite.op (s i)) (FreeMonoid.ofList v)).unop) := by
    induction v with
    | nil => simp [applyWord]
    | cons i v ih =>
      rw [applyWord_cons, ih, HullSemisimpleRep.ext_apply]
      rw [FreeMonoid.ofList_cons, map_mul (FreeMonoid.lift (fun i => MulOpposite.op (s i))),
        FreeMonoid.lift_eval_of, MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc]
  have hzero := congrArg (fun a : Rᵐᵒᵖ => ι (z * a.unop)) (hp (fun i => MulOpposite.op (s i)))
  simp only [MulOpposite.unop_zero, mul_zero, map_zero] at hzero
  rw [P51.evalPI_apply, Finsupp.sum] at hzero
  rw [P51.evalPI_apply, Finsupp.sum, LinearMap.sum_apply]
  change ι (z * MulOpposite.opAddEquiv.symm (∑ a ∈ p.coeff.support, _)) = 0 at hzero
  simp only [LinearMap.smul_apply, map_sum, map_zsmul,
    Finset.mul_sum] at hzero ⊢
  rw [← hzero]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [mul_smul_comm, map_zsmul]
  congr 1
  change FreeMonoid.lift T v (ι z) =
    ι (z * (FreeMonoid.lift (fun i => MulOpposite.op (s i)) v).unop)
  simpa only [applyWord, FreeMonoid.ofList_toList] using (hword v.toList (hmax v hv)).trans (hop v.toList)

private theorem exists_offDiagonal (hι : IsInjectiveHull ι) (hfi : P_108.left R)
    {e : R} (he : IsIdempotentElem e)
    (q : (Module.End R E ⧸ QCNonIBN.singularIdeal R E)ᵐᵒᵖ) :
    ∃ s : R, HullSemisimpleRep.rep hι s =
      HullSemisimpleRep.rep hι e * q * (1 - HullSemisimpleRep.rep hι e) := by
  obtain ⟨T, hT⟩ := Ideal.Quotient.mk_surjective (I := QCNonIBN.singularIdeal R E) q.unop
  let e' := HullSemisimpleRep.ext hι e
  let p' := HullSemisimpleRep.ext hι (1 - e)
  let I : Ideal R := (LinearMap.range ι).comap ((T * e') ∘ₗ ι)
  have hI : IsEssential I := essential_comap _ hι.essential_range
  have hm (x : R) : x ∈ I ↔ T (ι (x * e)) ∈ LinearMap.range ι := by
    change T (e' (ι x)) ∈ LinearMap.range ι ↔ _
    rw [HullSemisimpleRep.ext_apply]
  let H : Module.End R E := p' * T * e' + p'
  have hh (x : R) : H (ι x) = p' (T (ι (x * e))) + ι (x * (1 - e)) := by
    simp only [H, mul_apply_eq_comp, LinearMap.add_apply, HullSemisimpleRep.ext_apply, e', p']
  have hH (x : R) (hx : x ∈ I) : H (ι x) ∈ LinearMap.range ι := by
    obtain ⟨y, hy⟩ := (hm x).1 hx
    rw [hh, ← hy, HullSemisimpleRep.ext_apply, ← map_add]
    exact LinearMap.mem_range_self ι _
  let F := restrictToRing hι.injective_map H I hH
  have hF (x : I) : ι (F x) = H (ι x) := map_restrictToRing _ _ _ _ x
  have hFrange : LinearMap.range F = Ideal.span {1 - e} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := (hm x).1 x.property
      have hxy := hF x
      rw [hh, ← hy, HullSemisimpleRep.ext_apply, ← map_add, ← add_mul] at hxy
      exact Ideal.mem_span_singleton'.2 ⟨_, (hι.injective_map hxy).symm⟩
    · have hz : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
      have hpI : 1 - e ∈ I := (hm _).2 (by simp [hz])
      refine ⟨⟨1 - e, hpI⟩, hι.injective_map ?_⟩
      rw [hF, hh]
      change p' (T (ι ((1 - e) * e))) + ι ((1 - e) * (1 - e)) = ι (1 - e)
      simp only [hz, map_zero, zero_add, he.one_sub.eq]
  have hfg : (LinearMap.range F).FG := hFrange ▸ Submodule.fg_span_singleton (1 - e)
  obtain ⟨s, hs⟩ := (FIInjective.extends_iff_exists_mul F).1 (hfi I F hfg)
  refine ⟨e * s * (1 - e), ?_⟩
  have hq : q = MulOpposite.op (Ideal.Quotient.mk _ T) := MulOpposite.unop_injective hT.symm
  have hrep : HullSemisimpleRep.rep hι (1 - e) = 1 - HullSemisimpleRep.rep hι e := map_sub _ _ _
    |>.trans (by rw [map_one])
  rw [← hrep, hq]
  change MulOpposite.op (Ideal.Quotient.mk _ _) =
    MulOpposite.op (Ideal.Quotient.mk _ e') * MulOpposite.op (Ideal.Quotient.mk _ T) *
      MulOpposite.op (Ideal.Quotient.mk _ p')
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← map_mul, ← map_mul]
  congr 1
  rw [Ideal.Quotient.eq]
  refine ((hI.to_tc.map hι.injective_map hι.essential_range.to_tc).to_dartLean).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  change (HullSemisimpleRep.ext hι (e * s * (1 - e)) - p' * (T * e')) (ι x) = 0
  have hxe : x * e ∈ I := (hm _).2 (by rw [mul_assoc, he.eq]; exact (hm x).1 hx)
  have hv := hF ⟨x * e, hxe⟩
  rw [hs _ hxe, hh, mul_assoc x e e, he.eq, mul_assoc x e (1 - e),
    mul_sub, mul_one, he.eq, sub_self, mul_zero, map_zero, add_zero] at hv
  rw [LinearMap.sub_apply, sub_eq_zero, mul_apply_eq_comp, mul_apply_eq_comp,
    HullSemisimpleRep.ext_apply, HullSemisimpleRep.ext_apply,
    ← mul_assoc x (e * s), ← mul_assoc x e]
  obtain ⟨y, hy⟩ := (hm x).1 hx
  rw [← hy, HullSemisimpleRep.ext_apply] at hv ⊢
  rw [hι.injective_map hv, mul_assoc, he.one_sub.eq]

end Hull

section Cancellation

variable {Q : Type u} [Ring Q]

/-- Stable range one supplies a complement isomorphism using the two mixed corners available
in the subring. Its inverse is determined on the common intersection of the complements. -/
private theorem exists_complement_inverse (A : Subring Q) (hreg : IsVonNeumannRegular Q)
    (hsr : IsStableRange1' Q) {e f h k : Q} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (heA : e ∈ A) (hfA : f ∈ A)
    (heh : e * h = h) (hhf : h * f = h) (hfk : f * k = k) (hke : k * e = k)
    (hhk : h * k = e) (hkh : k * h = f)
    (hEc : ∀ z, e * z * (1 - e) ∈ A) (hFc : ∀ z, f * z * (1 - f) ∈ A) :
    ∃ l ∈ A, ∃ m ∈ A, l * m = 1 - e ∧ m * l = 1 - f ∧
      (1 - e) * l = l ∧ l * (1 - f) = l ∧ (1 - f) * m = m ∧ m * (1 - e) = m := by
  let p := 1 - e
  let q := 1 - f
  have hp : IsIdempotentElem p := he.one_sub
  have hq : IsIdempotentElem q := hf.one_sub
  have hpA : p ∈ A := A.sub_mem A.one_mem heA
  have hqA : q ∈ A := A.sub_mem A.one_mem hfA
  have hep : e * p = 0 := by simp [p, mul_sub, he.eq]
  have hpe : p * e = 0 := by simp [p, sub_mul, he.eq]
  have hqf : q * f = 0 := by simp [q, sub_mul, hf.eq]
  have hqk : q * k = 0 := by simp [q, sub_mul, hfk]
  have hhq : h * q = 0 := by simp [q, mul_sub, hhf]
  have hph : p * h = 0 := by simp [p, sub_mul, heh]
  have hkp : k * p = 0 := by simp [p, mul_sub, hke]
  have h₀ : (h + p * q) * (k + q) + p * f = 1 := by
    calc (h + p * q) * (k + q) + p * f =
        h * k + h * q + (p * (q * k) + p * (q * q)) + p * f := by noncomm_ring
      _ = 1 := by
        rw [hhk, hhq, hqk, hq.eq]
        dsimp [p,q]; noncomm_ring
  obtain ⟨y, U, hU⟩ := hsr _ _ _ h₀
  let l := p * q + p * f * y * q
  have hlA : l ∈ A := by
    refine A.add_mem (A.mul_mem hpA hqA) ?_
    rw [show p * f * y * q = p * (f * y * q) by noncomm_ring]
    exact A.mul_mem hpA (hFc y)
  have hpl : p * l = l := by
    simp only [l, mul_add]
    rw [← mul_assoc p p, hp.eq,
      show p * (p * f * y * q) = (p * p) * f * y * q by noncomm_ring, hp.eq]
  have hlq : l * q = l := by
    simp only [l, add_mul, mul_assoc, hq.eq]
  have helu : e * (U : Q) = h := by
    rw [hU]
    calc e * (h + p * q + p * f * y) = e * h + (e * p) * q + (e * p) * f * y := by noncomm_ring
      _ = h := by simp [heh, hep]
  have hku : k * (U : Q) = f := by
    calc k * (U : Q) = k * (e * (U : Q)) := by rw [← mul_assoc, hke]
      _ = f := by rw [helu, hkh]
  obtain ⟨V, hV⟩ : IsUnit (h+l) := by
    let z := p * (U : Q) * k
    have hz : z * z = 0 := by
      calc z * z = p * (U : Q) * (k * p) * (U : Q) * k := by dsimp [z]; noncomm_ring
        _ = 0 := by simp [hkp]
    have hu : IsUnit (1 - z) := IsNilpotent.isUnit_one_sub ⟨2, by simpa [pow_two] using hz⟩
    have H := hu.mul U.isUnit
    have hut : (1 - z) * (U : Q) = h+l := by
      calc (1 - z) * (U : Q) = (U : Q) - p * (U : Q) * (k * (U : Q)) := by dsimp [z]; noncomm_ring
        _ = h+l := by
          rw [hku, hU]
          have Hf : p * (h + p * q + p * f * y) * f = p * f * y * f := by
            calc p * (h + p * q + p * f * y) * f =
                (p * h) * f + (p * p) * (q * f) + (p * p) * f * y * f := by noncomm_ring
              _ = _ := by simp [hph, hp.eq, hqf]
          rw [Hf]
          dsimp [l,q]; noncomm_ring
    exact hut ▸ H
  let v := ((V⁻¹ : Qˣ) : Q)
  have hv₁ : (h+l) * v = 1 := hV ▸ V.mul_inv
  have hv₂ : v * (h+l) = 1 := hV ▸ V.inv_mul
  let m := q * v * p
  have hqm : q * m = m := by dsimp [m]; rw [← mul_assoc q (q * v), ← mul_assoc q q, hq.eq]
  have hmp : m * p = m := by dsimp [m]; rw [mul_assoc, hp.eq]
  have hlm : l * m = p := by
    calc l * m = l * v * p := by dsimp [m]; rw [← mul_assoc, ← mul_assoc, hlq]
      _ = p := by
        calc
          l * v * p = p * ((h+l) * v) * p := by
            rw [← mul_assoc p, mul_add, hph, zero_add, hpl]
          _ = p := by rw [hv₁, mul_one, hp.eq]
  have hml : m * l = q := by
    calc m * l = q * v * l := by dsimp [m]; rw [mul_assoc, hpl]
      _ = q := by
        calc
          q * v * l = q * v * (h * q + l * q) := by rw [hhq, zero_add, hlq]
          _ = q * (v * (h+l)) * q := by noncomm_ring
          _ = q := by rw [hv₂, mul_one, hq.eq]
  have hfix (x : Q) (hxp : x * p = x) (hxq : x * q = x) : x * m = x := by
    have hxe : x * e = 0 := by rw [← hxp, mul_assoc, hpe, mul_zero]
    have hxf : x * f = 0 := by rw [← hxq, mul_assoc, hqf, mul_zero]
    have hxv : x * (h+l) = x := by
      calc x * (h+l) = x * (e * h+l) := by rw [heh]
        _ = (x * e) * h + (x * p) * q + (x * p) * f * y * q := by dsimp [l]; noncomm_ring
        _ = x := by simp [hxe, hxp, hxq, hxf]
    have hxvv : x * v = x := by
      calc x * v = (x * (h+l)) * v := by rw [hxv]
        _ = x := by rw [mul_assoc, hv₁, mul_one]
    dsimp [m]
    rw [← mul_assoc x (q * v), ← mul_assoc x q v, hxq, hxvv, hxp]
  obtain ⟨z, hz⟩ := hreg (q * e)
  let t := 1 - (q * e) * z
  have htq : (t * q) * q = t * q := by rw [mul_assoc, hq.eq]
  have hte : (t * q) * e = 0 := by
    calc (t * q) * e = q * e - ((q * e) * z) * (q * e) := by dsimp [t]; noncomm_ring
      _ = 0 := by rw [← hz, sub_self]
  have htp : (t * q) * p = t * q := by dsimp [p]; rw [mul_sub, mul_one, hte, sub_zero]
  have htm : t * m = t * q * p := by
    calc t * m = (t * q) * m := by rw [mul_assoc, hqm]
      _ = t * q := hfix _ htp htq
      _ = t * q * p := htp.symm
  have hmp' : (m - q * p) * p = m - q * p := by rw [sub_mul, hmp, mul_assoc, hp.eq]
  have hmA : m ∈ A := by
    have hdiff : m - q * p = q * (e * (z * (m - q * p)) * p) := by
      calc
        m - q * p = ((q * e) * z) * (m - q * p) := by
          have hzero : t * (m - q * p) = 0 := by rw [mul_sub, ← mul_assoc t q p, htm, sub_self]
          dsimp [t] at hzero
          rw [sub_mul, one_mul, sub_eq_zero] at hzero
          exact hzero
        _ = q * (e * (z * ((m - q * p) * p))) := by rw [hmp']; noncomm_ring
        _ = q * (e * (z * (m - q * p)) * p) := by noncomm_ring
    have H := A.add_mem (hdiff.symm ▸ A.mul_mem hqA (hEc (z * (m - q * p)))) (A.mul_mem hqA hpA)
    simpa using H
  exact ⟨l, hlA, m, hmA, hlm, hml, hpl, hlq, hqm, hmp⟩

end Cancellation

private theorem exists_unit_of_mutual (hpi : P_51 R) (hfi : P_108.left R) {a b v w : R}
    (hv : a = b * v) (hw : b = a * w) : ∃ u : R, IsUnit u ∧ a = b * u := by
  obtain ⟨K, c, hK, hcK, hbc⟩ := FIAbelianUGP.exists_setup hfi b
  obtain ⟨e, he, hbe, heK⟩ := idem_of_pi hfi hpi hK hcK hbc
  obtain ⟨L, d, hL, hdL, had⟩ := FIAbelianUGP.exists_setup hfi a
  obtain ⟨f, hf, haf, hfL⟩ := idem_of_pi hfi hpi hL hdL had
  let h := e * v * f
  let k := f * w * e
  have heh : e * h = h := by dsimp [h]; rw [← mul_assoc e, ← mul_assoc e, he.eq]
  have hhf : h * f = h := by dsimp [h]; rw [mul_assoc, hf.eq]
  have hfk : f * k = k := by dsimp [k]; rw [← mul_assoc f, ← mul_assoc f, hf.eq]
  have hke : k * e = k := by dsimp [k]; rw [mul_assoc, he.eq]
  have hbh : b * h = a := by dsimp [h]; rw [← mul_assoc, ← mul_assoc, hbe, ← hv, haf]
  have hak : a * k = b := by dsimp [k]; rw [← mul_assoc, ← mul_assoc, haf, ← hw, hbe]
  have hej : e - h * k ∈ Ring.jacobson R := by
    refine mem_jacobson_of_kills (T_160 hfi) hK ?_ fun x hx => ?_
    · intro x hx
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [mul_assoc r, mul_sub, hbe, ← mul_assoc b h k, hbh, hak, sub_self, mul_zero]
    · rw [mul_sub, ← mul_assoc, heK x hx]
      have hx' : x * h = 0 := by dsimp [h]; rw [← mul_assoc, ← mul_assoc, heK x hx, zero_mul, zero_mul]
      rw [hx', zero_mul, sub_self]
  have hfj : f - k * h ∈ Ring.jacobson R := by
    refine mem_jacobson_of_kills (T_160 hfi) hL ?_ fun x hx => ?_
    · intro x hx
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [mul_assoc r, mul_sub, haf, ← mul_assoc a k h, hak, hbh, sub_self, mul_zero]
    · rw [mul_sub, ← mul_assoc, hfL x hx]
      have hx' : x * k = 0 := by dsimp [k]; rw [← mul_assoc, ← mul_assoc, hfL x hx, zero_mul, zero_mul]
      rw [hx', zero_mul, sub_self]
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  let φ := HullSemisimpleRep.rep hι
  have hker (x : R) : φ x = 0 ↔ x ∈ Ring.jacobson R := by
    have H := singularIdeal_eq_jacobson_of_pInjective (T_160 hfi)
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · change x ∈ (Ring.jacobson R : Set R)
      rw [← H]
      exact HullSemisimpleRep.mem_singularIdeal_of_rep_eq_zero hι hx
    · apply MulOpposite.unop_injective
      rw [show (φ x).unop = Ideal.Quotient.mk _ (HullSemisimpleRep.ext hι x) from rfl,
        MulOpposite.unop_zero, Ideal.Quotient.eq_zero_iff_mem]
      have hz : x ∈ (singularIdeal R : Set R) := by rw [H]; exact hx
      have hass := (mem_singularIdeal.mp hz).to_tc.map hι.injective_map hι.essential_range.to_tc
      refine hass.to_dartLean.mono ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [LinearMap.mem_ker, HullSemisimpleRep.ext_apply, mem_leftAnnihilator_singleton.mp hz, map_zero]
  have hreg := PseudoRankFunction.isVonNeumannRegular_op (HullSemisimpleRep.isVonNeumannRegular hι)
  have hpQ := P_51.symmetric (pi_hull_quot hι hfi hpi)
  have hsr := isStableRange1'_of_isUnitRegular
    (isUnitRegular_of_isVonNeumannRegular_of_isStableRange1 hreg
      (PITopRegular.isStableRange1_of_vnr_of_P_51 hreg hpQ))
  have hhk : φ h * φ k = φ e := by
    apply (sub_eq_zero.mp ?_).symm
    rw [← map_mul, ← map_sub]
    exact (hker _).2 hej
  have hkh : φ k * φ h = φ f := by
    apply (sub_eq_zero.mp ?_).symm
    rw [← map_mul, ← map_sub]
    exact (hker _).2 hfj
  obtain ⟨l, hl, m, hm, hlm, hml, hpl, hlq, hqm, hmp⟩ :=
    exists_complement_inverse φ.range hreg hsr (he.map φ) (hf.map φ)
      (φ.mem_range_self e) (φ.mem_range_self f)
      (by rw [← map_mul, heh]) (by rw [← map_mul, hhf]) (by rw [← map_mul, hfk])
      (by rw [← map_mul, hke]) hhk hkh
      (exists_offDiagonal hι hfi he) (exists_offDiagonal hι hfi hf)
  obtain ⟨l₀, hl₀⟩ := hl
  obtain ⟨m₀, hm₀⟩ := hm
  let u := h + (1 - e) * l₀ * (1 - f)
  let u' := k + m₀
  have hu : φ u = φ h + l := by simp [u, hl₀, hpl, hlq]
  have hu' : φ u' = φ k + m := by simp [u', hm₀]
  have hcross {i x y : (Module.End R E ⧸ QCNonIBN.singularIdeal R E)ᵐᵒᵖ} (hx : x * i = x) (hy : (1 - i) * y = y) : x * y = 0 := by
    calc x * y = x * ((1 - i) * y) := by rw [hy]
      _ = 0 := by rw [← mul_assoc, mul_sub, mul_one, hx, sub_self, zero_mul]
  have h₁ : φ (1 - u * u') = 0 := by
    rw [map_sub, map_one, map_mul, hu, hu']
    have hhm : φ h * m = 0 := hcross (i := φ f) (x := φ h) (y := m) (by rw [← map_mul, hhf]) hqm
    have hlk : l * φ k = 0 := by
      rw [← hlq, mul_assoc]
      rw [← map_one φ, ← map_sub, ← map_mul, sub_mul, one_mul, hfk, sub_self, map_zero, mul_zero]
    rw [show (φ h+l) * (φ k+m) = φ h * φ k + φ h * m + l * φ k + l * m by noncomm_ring,
      hhk, hhm, hlk, hlm]
    abel
  have h₂ : φ (1 - u' * u) = 0 := by
    rw [map_sub, map_one, map_mul, hu, hu']
    have hkl : φ k * l = 0 := hcross (i := φ e) (x := φ k) (y := l) (by rw [← map_mul, hke]) hpl
    have hmh : m * φ h = 0 := by
      rw [← hmp, mul_assoc]
      rw [← map_one φ, ← map_sub, ← map_mul, sub_mul, one_mul, heh, sub_self, map_zero, mul_zero]
    rw [show (φ k+m) * (φ h+l) = φ k * φ h + φ k * l + m * φ h + m * l by noncomm_ring,
      hkh, hkl, hmh, hml]
    abel
  have huunit : IsUnit u := by
    have h₁' : IsUnit (u * u') := by
      simpa using isUnit_one_sub_of_mem_jacobson ((hker _).1 h₁)
    have h₂' : IsUnit (u' * u) := by
      simpa using isUnit_one_sub_of_mem_jacobson ((hker _).1 h₂)
    obtain ⟨x, hx⟩ := h₁'.exists_right_inv
    obtain ⟨y, hy⟩ := h₂'.exists_left_inv
    exact isUnit_iff_exists_and_exists.2 ⟨⟨u' * x, by rwa [← mul_assoc]⟩,
      ⟨y * u', by rwa [mul_assoc]⟩⟩
  refine ⟨u, huunit, ?_⟩
  dsimp [u]
  rw [mul_add, hbh, ← mul_assoc b, ← mul_assoc b, show b * (1 - e) = 0 by
    rw [mul_sub, mul_one, hbe, sub_self], zero_mul, zero_mul, add_zero]

end PIFIUGP

/-- A PI left FI-injective ring has the unique generator property on the right. -/
@[dart_ring_theorem]
theorem T_101518 {R : Type u} [Ring R] : P_51 R ∧ P_108.left R → P_157.right R :=
  fun ⟨hpi, hfi⟩ => FIAbelianUGP.exists_of_rightIdeal_eq
    (fun _ _ ⟨_, hv⟩ ⟨_, hw⟩ => PIFIUGP.exists_unit_of_mutual hpi hfi hv hw)

/-- The opposite-sided form of the PI FI-injective unique-generator theorem. -/
theorem T_101518_mirror {R : Type u} [Ring R] : P_51 R ∧ P_108.right R → P_157.left R :=
  fun ⟨hpi, hfi⟩ => (RingProperty.left_iff_right_op R).2
    (T_101518 (R := Rᵐᵒᵖ) ⟨P_51.symmetric hpi, hfi⟩)

end DartLean
