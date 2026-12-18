module

public import DartLean.Slop.ChainConditions.Goldie
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.FiniteLength
public import TauCeti.RingTheory.Ideal.Operations

@[expose] public section

/-! # Lenagan's theorem: a bounded Noetherian ring with invertible ideals is hereditary

T. H. Lenagan, *Bounded Asano orders are hereditary*, Bull. London Math. Soc. 3 (1971) 67–69;
also Faith–Page, *FPF Ring Theory*, LMS LN 88 (1984), Theorem 4.2B and its proof.  Stated here
left-handed (this repo's convention) and in a form that does not mention the quotient ring: the
inverses of ideals live in an arbitrary **overring** `S ⊇ R` (an injective ring hom `ι : R → S`),
as in Chatters–Hajarnavis' "invertible in some over-ring".

For a left ideal `I`, `invSet ι I = {q ∈ S | q I ⊆ R and I q ⊆ R}`, and `I` is
`IsInvertibleIn ι` when `1 ∈ ι(I)·I⁻¹` and `1 ∈ I⁻¹·ι(I)` (additive closures).

## Main result

* `isLeftHereditary_of_isInvertibleIn` — if `R` is left Noetherian, **left bounded** (every
  essential left ideal contains a nonzero two-sided ideal) and every nonzero two-sided ideal is
  invertible in `S`, then every left ideal of `R` is projective.

## The argument (Lenagan)

1. `eq_top_of_stable` — if `P⁻¹ Y ⊆ Y` for a nonzero invertible ideal `Y`, then `P = R`.
2. Nonzero prime ideals are maximal (`eq_top_of_prime_lt`).
3. If `c` is regular modulo a nonzero prime `P`, then `c` has zero left annihilator, and then
   `R c + P = R` (choose the largest ideal `B ⊆ R c` and use 1.).  Hence `R ⧸ P` is semisimple
   (`isSemisimpleRing_quotient`).
4. `R ⧸ B` is left Artinian for every nonzero ideal `B` (`isArtinian_quotient`).
5. Maximal left ideals containing a nonzero ideal are projective (`J ⊕ K ≅ R ⊕ P`), and
   Schanuel's lemma climbs a composition series of `R ⧸ I` (`projective_of_le`).
-/

namespace DartLean

namespace Lenagan

universe u v

variable {R : Type u} [Ring R] {S : Type v} [Ring S] (ι : R →+* S)

/-- The **inverse** of a left ideal `I` inside the overring `S`: `{q | q I ⊆ R, I q ⊆ R}`. -/
def invSet (I : Ideal R) : Set S :=
  {q | (∀ x ∈ I, q * ι x ∈ Set.range ι) ∧ (∀ x ∈ I, ι x * q ∈ Set.range ι)}

/-- `I` is **invertible in `S`**: `1 ∈ I·I⁻¹` and `1 ∈ I⁻¹·I` (additive closures in `S`). -/
def IsInvertibleIn (I : Ideal R) : Prop :=
  1 ∈ AddSubgroup.closure (Set.image2 (fun x q => ι x * q) (I : Set R) (invSet ι I)) ∧
  1 ∈ AddSubgroup.closure (Set.image2 (fun q x => q * ι x) (invSet ι I) (I : Set R))

variable {ι}

theorem one_mem_invSet (I : Ideal R) : (1 : S) ∈ invSet ι I :=
  ⟨fun x _ => ⟨x, by simp⟩, fun x _ => ⟨x, by simp⟩⟩

theorem mul_left_mem_invSet {I : Ideal R} [I.IsTwoSided] {q : S} (hq : q ∈ invSet ι I) (t : R) :
    ι t * q ∈ invSet ι I := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr⟩ := hq.1 x hx
    exact ⟨t * r, by rw [map_mul, hr, mul_assoc]⟩
  · obtain ⟨r, hr⟩ := hq.2 (x * t) (I.mul_mem_right t hx)
    exact ⟨r, by rw [hr, map_mul, mul_assoc]⟩

theorem mul_right_mem_invSet {I : Ideal R} {q : S} (hq : q ∈ invSet ι I) (t : R) :
    q * ι t ∈ invSet ι I := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr⟩ := hq.1 (t * x) (I.mul_mem_left t hx)
    exact ⟨r, by rw [hr, map_mul, mul_assoc]⟩
  · obtain ⟨r, hr⟩ := hq.2 x hx
    exact ⟨r * t, by rw [map_mul, hr, mul_assoc]⟩

/-- Every `q ∈ P⁻¹` lies in `R` once `q Y ⊆ Y` for an ideal `Y` with `1 ∈ Y·Y⁻¹`. -/
theorem mem_range_of_stable {Y : Ideal R} {q : S}
    (hY : 1 ∈ AddSubgroup.closure (Set.image2 (fun x q => ι x * q) (Y : Set R) (invSet ι Y)))
    (hq : ∀ y ∈ Y, ∃ y' ∈ Y, q * ι y = ι y') : q ∈ Set.range ι := by
  let K : AddSubgroup S :=
    (ι.range.toAddSubgroup).comap (AddMonoidHom.mulLeft q)
  have hle :
      AddSubgroup.closure (Set.image2 (fun x q => ι x * q) (Y : Set R) (invSet ι Y)) ≤ K := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨y, hy, q', hq', rfl⟩
    obtain ⟨y', hy', hyy⟩ := hq y hy
    obtain ⟨r, hr⟩ := hq'.2 y' hy'
    change q * (ι y * q') ∈ ι.range
    rw [← mul_assoc, hyy, ← hr]
    exact ⟨r, rfl⟩
  have h1 := hle hY
  change q * 1 ∈ ι.range at h1
  rw [mul_one] at h1
  exact h1

/-- If `1 ∈ ι(P)·P⁻¹` and every element of `P⁻¹` lies in `R`, then `P = R`. -/
theorem eq_top_of_invSet_subset (hι : Function.Injective ι) {P : Ideal R} [P.IsTwoSided]
    (hP : 1 ∈ AddSubgroup.closure (Set.image2 (fun x q => ι x * q) (P : Set R) (invSet ι P)))
    (hsub : invSet ι P ⊆ Set.range ι) : P = ⊤ := by
  let K : AddSubgroup S := P.toAddSubgroup.map ι.toAddMonoidHom
  have hle :
      AddSubgroup.closure (Set.image2 (fun x q => ι x * q) (P : Set R) (invSet ι P)) ≤ K := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    obtain ⟨r, rfl⟩ := hsub hq
    exact ⟨p * r, P.mul_mem_right r hp, by simp⟩
  obtain ⟨x, hx, hx1⟩ := hle hP
  have : x = 1 := hι (by simpa using hx1)
  exact Submodule.eq_top_iff'.mpr fun r => by
    simpa [this] using P.mul_mem_left r hx

/-- **Step 1** (`P⁻¹ Y ⊆ Y ⟹ P = R`): if `Y` has `1 ∈ Y·Y⁻¹` and `P⁻¹` maps `Y` into itself,
then `P = R`. -/
theorem eq_top_of_stable (hι : Function.Injective ι) {P Y : Ideal R} [P.IsTwoSided]
    (hP : IsInvertibleIn ι P) (hY : IsInvertibleIn ι Y)
    (hstab : ∀ q ∈ invSet ι P, ∀ y ∈ Y, ∃ y' ∈ Y, q * ι y = ι y') : P = ⊤ :=
  eq_top_of_invSet_subset hι hP.1 fun q hq => mem_range_of_stable hY.1 (hstab q hq)


/-! ### Two-sided ideals generated by multiplicatively closed sets -/

/-- The left ideal spanned by a set closed under right multiplication is two-sided. -/
theorem isTwoSided_span {G : Set R} (hG : ∀ g ∈ G, ∀ r : R, g * r ∈ G) :
    (Ideal.span G).IsTwoSided := by
  refine ⟨fun b ha => ?_⟩
  induction ha using Submodule.span_induction with
  | mem x hx => exact Ideal.subset_span (hG x hx b)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Ideal.add_mem _ hx hy
  | smul r x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hx

/-- A two-sided ideal `P` is **prime**: `a R b ⊆ P ⟹ a ∈ P ∨ b ∈ P`. -/
def IsPrimeTS (P : Ideal R) : Prop :=
  ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P

/-- The **generating set of `P⁻¹ B`**: the `r ∈ R` with `ι r = q ι b`, `q ∈ P⁻¹`, `b ∈ B`. -/
def extGen (ι : R →+* S) (P B : Ideal R) : Set R :=
  {r | ∃ q ∈ invSet ι P, ∃ b ∈ B, q * ι b = ι r}

/-- The ideal `P⁻¹ B` (for `B ⊆ P` it lies in `R`). -/
def ext (ι : R →+* S) (P B : Ideal R) : Ideal R := Ideal.span (extGen ι P B)

theorem extGen_mul_right {P B : Ideal R} [B.IsTwoSided] :
    ∀ g ∈ extGen ι P B, ∀ t : R, g * t ∈ extGen ι P B := by
  rintro g ⟨q, hq, b, hb, h⟩ t
  exact ⟨q, hq, b * t, B.mul_mem_right t hb, by rw [map_mul, ← mul_assoc, h, map_mul]⟩

theorem isTwoSided_ext {P B : Ideal R} [B.IsTwoSided] : (ext ι P B).IsTwoSided :=
  isTwoSided_span extGen_mul_right

theorem le_ext (P B : Ideal R) : B ≤ ext ι P B := fun b hb =>
  Ideal.subset_span ⟨1, one_mem_invSet P, b, hb, by simp⟩

/-- `M · (P⁻¹ B) ⊆ B` elementwise: `m (q b) = (m q) b` with `m q ∈ R`. -/
theorem mul_mem_of_mem_ext (hι : Function.Injective ι) {P B : Ideal R} [P.IsTwoSided] {m z : R}
    (hm : m ∈ P) (hz : z ∈ ext ι P B) : m * z ∈ B := by
  induction hz using Submodule.span_induction generalizing m with
  | mem x hx =>
    obtain ⟨q, hq, b, hb, h⟩ := hx
    obtain ⟨s, hs⟩ := hq.2 m hm
    have : m * x = s * b := hι (by rw [map_mul, ← h, ← mul_assoc, ← hs, map_mul])
    rw [this]
    exact B.mul_mem_left s hb
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact B.add_mem (hx hm) (hy hm)
  | smul r x _ hx => rw [smul_eq_mul, ← mul_assoc]; exact hx (P.mul_mem_right r hm)

/-- If `B ⊆ P` and `P⁻¹ B ⊆ B`, then `P = R` (for invertible `P`, `B`). -/
theorem eq_top_of_ext_le (hι : Function.Injective ι) {P B : Ideal R} [P.IsTwoSided]
    (hP : IsInvertibleIn ι P) (hB : IsInvertibleIn ι B) (hBP : B ≤ P) (hle : ext ι P B ≤ B) :
    P = ⊤ :=
  eq_top_of_stable hι hP hB fun q hq y hy => by
    obtain ⟨r, hr⟩ := hq.1 y (hBP hy)
    exact ⟨r, hle (Ideal.subset_span ⟨q, hq, y, hy, hr.symm⟩), hr.symm⟩

/-! ### Invertible ideals are projective -/

/-- An ideal with `1 ∈ I⁻¹·I` is a **projective left module** (dual basis lemma:
`x = Σ (x qⱼ) bⱼ`). -/
theorem projective_of_one_mem (hι : Function.Injective ι) (I : Ideal R)
    (hI : 1 ∈ AddSubgroup.closure (Set.image2 (fun q x => q * ι x) (invSet ι I) (I : Set R))) :
    Module.Projective R I := by
  -- `K` = the `z ∈ S` for which `x ↦ x z` factors through a finite combination of elements of `I`.
  let K : AddSubgroup S :=
    { carrier := {z | ∃ s : I →ₗ[R] (I →₀ R),
        ∀ x : I, ι ((Finsupp.linearCombination R (id : I → I) (s x) : I) : R) = ι x * z}
      zero_mem' := ⟨0, fun x => by simp⟩
      add_mem' := by
        rintro z₁ z₂ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
        exact ⟨s₁ + s₂, fun x => by simp [map_add, h₁, h₂, mul_add]⟩
      neg_mem' := by
        rintro z ⟨s, h⟩
        exact ⟨-s, fun x => by simp [h]⟩ }
  have hle :
      AddSubgroup.closure (Set.image2 (fun q x => q * ι x) (invSet ι I) (I : Set R)) ≤ K := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨q, hq, b, hb, rfl⟩
    -- `φ x` is the element `x q` of `R`.
    have hφ : ∀ x : I, ∃ r : R, ι r = ι x * q := fun x => by
      obtain ⟨r, hr⟩ := hq.2 x x.property
      exact ⟨r, hr⟩
    let φ : I →ₗ[R] R :=
      { toFun := fun x => (hφ x).choose
        map_add' := fun x y => hι (by
          rw [map_add, (hφ _).choose_spec, (hφ x).choose_spec, (hφ y).choose_spec]
          push_cast; rw [map_add, add_mul])
        map_smul' := fun r x => hι (by
          rw [(hφ _).choose_spec, RingHom.id_apply, smul_eq_mul, map_mul, (hφ x).choose_spec]
          simp [mul_assoc]) }
    refine ⟨(Finsupp.lsingle (⟨b, hb⟩ : I)).comp φ, fun x => ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      Finsupp.linearCombination_single, id, SetLike.val_smul, smul_eq_mul, map_mul]
    change ι (hφ x).choose * ι b = _
    rw [(hφ x).choose_spec, mul_assoc]
  obtain ⟨s, hs⟩ := hle hI
  exact Module.projective_def.mpr ⟨s, fun x => Subtype.ext (hι (by simpa using hs x))⟩

/-! ### Lenagan's argument -/

/-- **Invertible ideals are finitely generated**: `1 ∈ I⁻¹ · I` exhibits finitely many left
generators. -/
theorem fg_of_isInvertibleIn (hι : Function.Injective ι) (B : Ideal R) (hB : IsInvertibleIn ι B) :
    B.FG := by
  classical
  have H (z : S) (hz : z ∈ AddSubgroup.closure
      (Set.image2 (fun q b => q * ι b) (invSet ι B) (B : Set R))) :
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
  rwa [hι (by simpa using e : ι x = ι y)]

section Main

/-- **Step 2: nonzero prime ideals are maximal.** -/
theorem eq_top_of_prime_lt (hι : Function.Injective ι)
    (hinv : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ → IsInvertibleIn ι I)
    {P M : Ideal R} [P.IsTwoSided] [hM : M.IsTwoSided] (hP : IsPrimeTS P) (hP0 : P ≠ ⊥)
    (hPM : P < M) : M = ⊤ := by
  have hM0 : M ≠ ⊥ := fun h => hP0 (le_bot_iff.mp (h ▸ hPM.le))
  refine eq_top_of_stable hι (hinv M hM hM0) (hinv P inferInstance hP0) fun q hq y hy => ?_
  obtain ⟨r, hr⟩ := hq.1 y (hPM.le hy)
  obtain ⟨m, hmM, hmP⟩ := exists_mem_notMem_of_lt hPM
  refine ⟨r, ?_, hr.symm⟩
  refine (hP m r fun t => ?_).resolve_left hmP
  obtain ⟨s, hs⟩ := hq.2 (m * t) (M.mul_mem_right t hmM)
  have : m * t * r = s * y := hι (by rw [map_mul, map_mul ι s y, hs, hr, mul_assoc])
  rw [this]
  exact P.mul_mem_left s hy

/-- **Step 3a**: an element regular modulo `P` (on the left) has zero left annihilator. -/
theorem eq_zero_of_mul_eq_zero (hι : Function.Injective ι)
    (hinv : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ → IsInvertibleIn ι I)
    {P : Ideal R} [hP2 : P.IsTwoSided] (hPtop : P ≠ ⊤) {c : R}
    (hc : ∀ y : R, y * c ∈ P → y ∈ P) {y : R} (hy : y * c = 0) : y = 0 := by
  by_cases hP0 : P = ⊥
  · have := hc y (by rw [hy]; exact P.zero_mem)
    rwa [hP0, Submodule.mem_bot] at this
  let G : Set R := {z | ∃ w : R, w * c = 0 ∧ ∃ r : R, z = w * r}
  have hG : ∀ g ∈ G, ∀ r : R, g * r ∈ G := by
    rintro g ⟨w, hw, r, rfl⟩ t
    exact ⟨w, hw, r * t, by rw [mul_assoc]⟩
  have hYts : (Ideal.span G).IsTwoSided := isTwoSided_span hG
  have hyY : y ∈ Ideal.span G := Ideal.subset_span ⟨y, hy, 1, by simp⟩
  have hstab : ∀ z ∈ Ideal.span G, ∀ q ∈ invSet ι P, ∃ z' ∈ Ideal.span G, q * ι z = ι z' := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      intro q hq
      obtain ⟨w, hw, r, rfl⟩ := hx
      obtain ⟨w', hw'⟩ := hq.1 w (hc w (by rw [hw]; exact P.zero_mem))
      have hw'c : w' * c = 0 := hι (by rw [map_mul, hw', mul_assoc, ← map_mul, hw]; simp)
      exact ⟨w' * r, Ideal.subset_span ⟨w', hw'c, r, rfl⟩, by rw [map_mul, ← mul_assoc, ← hw',
        map_mul]⟩
    | zero => intro q _; exact ⟨0, Ideal.zero_mem _, by simp⟩
    | add x z _ _ hx hz =>
      intro q hq
      obtain ⟨x', hx', ex⟩ := hx q hq
      obtain ⟨z', hz', ez⟩ := hz q hq
      exact ⟨x' + z', Ideal.add_mem _ hx' hz', by rw [map_add, mul_add, ex, ez, map_add]⟩
    | smul r x _ hx =>
      intro q hq
      obtain ⟨x', hx', ex⟩ := hx (q * ι r) (mul_right_mem_invSet hq r)
      exact ⟨x', hx', by rw [smul_eq_mul, map_mul, ← mul_assoc, ex]⟩
  by_contra hy0
  have hY0 : Ideal.span G ≠ ⊥ := fun h => hy0 (by rwa [h, Submodule.mem_bot] at hyY)
  exact hPtop (eq_top_of_stable hι (hinv P hP2 hP0) (hinv _ hYts hY0)
    fun q hq z hz => hstab z hz q hq)

/-- **Step 3b**: if `c` is regular modulo a nonzero prime `P`, then `R c + P = R`. -/
theorem exists_mul_sub_one_mem [IsNoetherianRing R] (hι : Function.Injective ι)
    (hinv : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ → IsInvertibleIn ι I)
    (hbdd : ∀ L : Ideal R, IsEssential L → ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L)
    {P : Ideal R} [hP2 : P.IsTwoSided] (hP : IsPrimeTS P) (hP0 : P ≠ ⊥) (hPtop : P ≠ ⊤)
    {c : R} (hc : ∀ y : R, y * c ∈ P → y ∈ P) : ∃ d : R, d * c - 1 ∈ P := by
  have hwf : WellFoundedGT (Ideal R) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  have hdim : HasFiniteUniformDimension R R := hasFiniteUniformDimension_of_wellFoundedGT hwf
  set Rc : Ideal R := LinearMap.range (LinearMap.mulRight R c) with hRc
  have hmemRc : ∀ x, x ∈ Rc ↔ ∃ e, e * c = x := fun x => Iff.rfl
  have hess : IsEssential Rc := Goldie.isEssential_range_mulRight hdim
    fun y hy => eq_zero_of_mul_eq_zero hι hinv hPtop hc hy
  obtain ⟨B₀, hB₀2, hB₀0, hB₀Rc⟩ := hbdd Rc hess
  obtain ⟨B, ⟨hB2, hBRc, hB₀B⟩, hBmax⟩ := (wellFounded_gt (α := Ideal R)).has_min
    {B : Ideal R | B.IsTwoSided ∧ B ≤ Rc ∧ B₀ ≤ B} ⟨B₀, hB₀2, hB₀Rc, le_rfl⟩
  have hB0 : B ≠ ⊥ := fun h => hB₀0 (le_bot_iff.mp (h ▸ hB₀B))
  by_cases hBP : B ≤ P
  · exfalso
    have hE2 : (ext ι P B).IsTwoSided := isTwoSided_ext
    have hERc : ext ι P B ≤ Rc := by
      refine Ideal.span_le.mpr ?_
      rintro r ⟨q, hq, b, hb, h⟩
      obtain ⟨e, rfl⟩ := (hmemRc b).mp (hBRc hb)
      obtain ⟨w, hw⟩ := hq.1 e (hc e (hBP hb))
      exact (hmemRc r).mpr ⟨w, hι (by rw [map_mul, hw, ← h, map_mul, mul_assoc])⟩
    have hEB : ext ι P B ≤ B := by
      by_contra hne
      exact hBmax _ ⟨hE2, hERc, hB₀B.trans (le_ext P B)⟩ (lt_of_le_not_ge (le_ext P B) hne)
    exact hPtop (eq_top_of_ext_le hι (hinv P hP2 hP0) (hinv B hB2 hB0) hBP hEB)
  · have hsup2 : (B ⊔ P).IsTwoSided := Ideal.isTwoSided_sup B P
    have htop : B ⊔ P = ⊤ :=
      eq_top_of_prime_lt hι hinv hP hP0 (lt_of_le_of_ne le_sup_right fun h => hBP (h ▸ le_sup_left))
    obtain ⟨b, hb, p, hp, hbp⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : R)))
    obtain ⟨d, rfl⟩ := (hmemRc b).mp (hBRc hb)
    refine ⟨d, ?_⟩
    have : d * c - 1 = -p := by rw [← hbp]; abel
    rw [this]
    exact P.neg_mem hp

/-- In a semiprime left Noetherian ring in which every regular element is left invertible, every
regular element is a unit. -/
theorem isUnit_of_forall_leftInv {T : Type*} [Ring T] [IsNoetherianRing T]
    (hsemi : ∀ a : T, (∀ r : T, a * r * a = 0) → a = 0)
    (hleft : ∀ c ∈ nonZeroDivisors T, ∃ d : T, d * c = 1) {c : T} (hc : c ∈ nonZeroDivisors T) :
    IsUnit c := by
  have hwf : WellFoundedGT (Submodule T T) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  have := hwf
  have hns := Goldie.isLeftNonsingular_of_semiprime hsemi inferInstance
  have hdim : HasFiniteUniformDimension T T := hasFiniteUniformDimension_of_wellFoundedGT hwf
  obtain ⟨d, hdc⟩ := hleft c hc
  have hd : d ∈ nonZeroDivisors T :=
    Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot hdim hns fun x hx => by
      rw [← mul_one x, ← hdc, ← mul_assoc, hx, zero_mul]
  obtain ⟨e, hed⟩ := hleft d hd
  have hec : e = c := by rw [← mul_one e, ← hdc, ← mul_assoc, hed, one_mul]
  subst hec
  exact ⟨⟨e, d, hed, hdc⟩, rfl⟩

/-- **Step 3c**: `R ⧸ P` is semisimple Artinian for every nonzero prime `P`. -/
theorem isSemisimpleRing_quotient [IsNoetherianRing R] (hι : Function.Injective ι)
    (hinv : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ → IsInvertibleIn ι I)
    (hbdd : ∀ L : Ideal R, IsEssential L → ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L)
    {P : Ideal R} [hP2 : P.IsTwoSided] (hP : IsPrimeTS P) (hP0 : P ≠ ⊥) (hPtop : P ≠ ⊤) :
    IsSemisimpleRing (R ⧸ P) := by
  have hsurj := Ideal.Quotient.mk_surjective (I := P)
  have : IsNoetherianRing (R ⧸ P) := isNoetherianRing_of_surjective R _ _ hsurj
  have hsemi : ∀ a : R ⧸ P, (∀ r : R ⧸ P, a * r * a = 0) → a = 0 := by
    intro a ha
    obtain ⟨a, rfl⟩ := hsurj a
    have := hP a a fun r =>
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using ha (Ideal.Quotient.mk P r))
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (this.elim id id)
  have hwf : WellFoundedGT (Submodule (R ⧸ P) (R ⧸ P)) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  have := hwf
  have hns := Goldie.isLeftNonsingular_of_semiprime hsemi inferInstance
  have hdim : HasFiniteUniformDimension (R ⧸ P) (R ⧸ P) :=
    hasFiniteUniformDimension_of_wellFoundedGT hwf
  have hleft : ∀ c ∈ nonZeroDivisors (R ⧸ P), ∃ d : R ⧸ P, d * c = 1 := by
    intro c hc
    obtain ⟨c, rfl⟩ := hsurj c
    have hc' : ∀ y : R, y * c ∈ P → y ∈ P := fun y hy =>
      Ideal.Quotient.eq_zero_iff_mem.mp ((mem_nonZeroDivisors_iff.mp hc).2 _
        (by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hy))
    obtain ⟨d, hd⟩ := exists_mul_sub_one_mem hι hinv hbdd hP hP0 hPtop hc'
    exact ⟨Ideal.Quotient.mk P d, by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk P)]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hd⟩
  exact Goldie.isSemisimpleRing_of_forall_isUnit hsemi hns hdim fun c hc =>
    isUnit_of_forall_leftInv hsemi hleft hc


/-! ### Maximal two-sided ideals, and semisimplicity of `R ⧸ P` as an `R`-module -/

/-- A maximal two-sided ideal is prime. -/
theorem isPrimeTS_of_max {M : Ideal R} [M.IsTwoSided] (hMtop : M ≠ ⊤)
    (hmax : ∀ N : Ideal R, N.IsTwoSided → M < N → N = ⊤) : IsPrimeTS M := by
  intro a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  let G : R → Set R := fun a => (M : Set R) ∪ {z | ∃ x y : R, z = x * a * y}
  have hG : ∀ a, ∀ g ∈ G a, ∀ r : R, g * r ∈ G a := by
    rintro a g (hg | ⟨x, y, rfl⟩) r
    · exact Or.inl (M.mul_mem_right r hg)
    · exact Or.inr ⟨x, y * r, by simp [mul_assoc]⟩
  have htop : ∀ a, a ∉ M → Ideal.span (G a) = ⊤ := fun a ha =>
    hmax _ (isTwoSided_span (hG a)) (lt_of_le_of_ne
      (fun x hx => Ideal.subset_span (Or.inl hx))
      fun h => ha (h ▸ Ideal.subset_span (Or.inr ⟨1, 1, by simp⟩)))
  -- `x a y · w ∈ M` for all `w ∈ (M, b)`.
  have hinner : ∀ w ∈ Ideal.span (G b), ∀ x y : R, x * a * y * w ∈ M := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      intro x y
      rcases hw with hw | ⟨x', y', rfl⟩
      · exact M.mul_mem_left _ hw
      · have := hab (y * x')
        have h2 := M.mul_mem_right y' (M.mul_mem_left x this)
        simpa [mul_assoc] using h2
    | zero => intro x y; simp
    | add w w' _ _ hw hw' => intro x y; rw [mul_add]; exact M.add_mem (hw x y) (hw' x y)
    | smul r w _ hw =>
      intro x y
      have := hw x (y * r)
      rw [smul_eq_mul]
      simpa [mul_assoc] using this
  have houter : ∀ z ∈ Ideal.span (G a), ∀ w ∈ Ideal.span (G b), z * w ∈ M := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      intro w hw
      rcases hz with hz | ⟨x, y, rfl⟩
      · exact M.mul_mem_right w hz
      · exact hinner w hw x y
    | zero => intro w _; simp
    | add z z' _ _ hz hz' => intro w hw; rw [add_mul]; exact M.add_mem (hz w hw) (hz' w hw)
    | smul r z _ hz => intro w hw; rw [smul_eq_mul, mul_assoc]; exact M.mul_mem_left r (hz w hw)
  have h1 := houter 1 (htop a ha ▸ Submodule.mem_top) 1 (htop b hb ▸ Submodule.mem_top)
  rw [one_mul] at h1
  exact hMtop (Submodule.eq_top_iff'.mpr fun r => by simpa using M.mul_mem_left r h1)

/-- Every proper two-sided ideal of a left Noetherian ring lies in a maximal two-sided ideal. -/
theorem exists_max [IsNoetherianRing R] {B : Ideal R} [B.IsTwoSided] (hB : B ≠ ⊤) :
    ∃ M : Ideal R, M.IsTwoSided ∧ B ≤ M ∧ M ≠ ⊤ ∧
      ∀ N : Ideal R, N.IsTwoSided → M < N → N = ⊤ := by
  have hwf : WellFoundedGT (Ideal R) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  obtain ⟨M, ⟨hM2, hBM, hMtop⟩, hmax⟩ := (wellFounded_gt (α := Ideal R)).has_min
    {M : Ideal R | M.IsTwoSided ∧ B ≤ M ∧ M ≠ ⊤} ⟨B, inferInstance, le_rfl, hB⟩
  refine ⟨M, hM2, hBM, hMtop, fun N hN2 hMN => ?_⟩
  by_contra hNtop
  exact hmax N ⟨hN2, hBM.trans hMN.le, hNtop⟩ hMN

/-- The `R`-submodules of `R ⧸ P` are exactly its left ideals (as a ring). -/
def quotientSubmoduleOrderIso (P : Ideal R) [P.IsTwoSided] :
    Submodule R (R ⧸ P) ≃o Submodule (R ⧸ P) (R ⧸ P) where
  toFun N :=
    { toAddSubmonoid := N.toAddSubmonoid
      smul_mem' := fun c x hx => by
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact N.smul_mem t hx }
  invFun N :=
    { toAddSubmonoid := N.toAddSubmonoid
      smul_mem' := fun t x hx => N.smul_mem (Ideal.Quotient.mk P t) hx }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem isSemisimpleModule_quotient (P : Ideal R) [P.IsTwoSided] [IsSemisimpleRing (R ⧸ P)] :
    IsSemisimpleModule R (R ⧸ P) := by
  rw [isSemisimpleModule_iff, (quotientSubmoduleOrderIso P).complementedLattice_iff,
    ← isSemisimpleModule_iff]
  infer_instance

/-- A finite module killed by an ideal with Artinian quotient is Artinian. -/
theorem isArtinian_of_annihilated_of_isArtinian_quotient {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N]
    (M : Ideal R) [M.IsTwoSided] [IsArtinian R (R ⧸ M)] (h : ∀ m ∈ M, ∀ x : N, m • x = 0) :
    IsArtinian R N := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R N
  let g : (Fin n → R ⧸ M) →ₗ[R] N := ∑ i, (M.liftQ (f ∘ₗ LinearMap.single R (fun _ => R) i)
    (fun m hm => by
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply]
      have : (LinearMap.single R (fun _ => R) i m) = m • LinearMap.single R (fun _ => R) i 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [this, map_smul]
      exact h m hm _)) ∘ₗ LinearMap.proj i
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨v, rfl⟩ := hf x
    refine ⟨fun i => Submodule.Quotient.mk (v i), ?_⟩
    simp only [g, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.liftQ_apply]
    rw [← map_sum]
    congr 1
    simp only [LinearMap.single_apply]
    exact Finset.univ_sum_single v
  exact isArtinian_of_surjective _ g hg


/-- A finitely generated module killed by an ideal with semisimple quotient is Artinian. -/
theorem isArtinian_of_annihilated {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N]
    (M : Ideal R) [M.IsTwoSided] [IsSemisimpleRing (R ⧸ M)] (h : ∀ m ∈ M, ∀ x : N, m • x = 0) :
    IsArtinian R N := by
  have := isSemisimpleModule_quotient M
  exact isArtinian_of_annihilated_of_isArtinian_quotient M h

/-- **Step 4**: `R ⧸ B` is a left Artinian `R`-module for every nonzero ideal `B`. -/
theorem isArtinian_quotient [IsNoetherianRing R] (hι : Function.Injective ι)
    (hinv : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ → IsInvertibleIn ι I)
    (hbdd : ∀ L : Ideal R, IsEssential L → ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L)
    (B : Ideal R) (hB2 : B.IsTwoSided) (hB0 : B ≠ ⊥) : IsArtinian R (R ⧸ B) := by
  have hwf : WellFoundedGT (Ideal R) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  induction B using WellFoundedGT.induction with
  | _ B ih =>
  by_cases hBtop : B = ⊤
  · subst hBtop; infer_instance
  obtain ⟨M, hM2, hBM, hMtop, hmax⟩ := exists_max hBtop
  have hMp := isPrimeTS_of_max hMtop hmax
  have hM0 : M ≠ ⊥ := fun h => hB0 (le_bot_iff.mp (h ▸ hBM))
  have := isSemisimpleRing_quotient hι hinv hbdd hMp hM0 hMtop
  have hE2 : (ext ι M B).IsTwoSided := isTwoSided_ext
  have hlt : B < ext ι M B := lt_of_le_of_ne (le_ext M B) fun h =>
    hMtop (eq_top_of_ext_le hι (hinv M hM2 hM0) (hinv B hB2 hB0) hBM (h ▸ le_rfl))
  have hE := ih _ hlt hE2 (fun h => hB0 (le_bot_iff.mp (h ▸ hlt.le)))
  let N : Submodule R (R ⧸ B) := Submodule.map B.mkQ (ext ι M B)
  rw [isArtinian_iff_submodule_quotient N]
  refine ⟨?_, (Submodule.quotientQuotientEquivQuotient B _ hlt.le).isArtinian_iff.mpr hE⟩
  refine isArtinian_of_annihilated M fun m hm x => ?_
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp x.property
  apply Subtype.ext
  rw [Submodule.coe_smul, ← hzx, ← map_smul, Submodule.mkQ_apply, smul_eq_mul,
    Submodule.coe_zero, Submodule.Quotient.mk_eq_zero]
  exact mul_mem_of_mem_ext hι hm hz


/-! ### Projectivity bookkeeping -/

section Proj

variable {A : Type*} [Ring A] {E C : Type*} [AddCommGroup E] [Module A E] [AddCommGroup C]
  [Module A C]

/-- An extension of a projective module by a projective module is projective. -/
theorem projective_of_surjective [Module.Projective A C] (f : E →ₗ[A] C)
    (hf : Function.Surjective f) [Module.Projective A (LinearMap.ker f)] :
    Module.Projective A E := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hfs : ∀ c, f (s c) = c := fun c => LinearMap.congr_fun hs c
  let φ : E →ₗ[A] LinearMap.ker f × C :=
    LinearMap.prod (LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - s ∘ₗ f)
      fun e => by simp [hfs]) f
  let ψ : LinearMap.ker f × C →ₗ[A] E := (LinearMap.ker f).subtype.coprod s
  have h₁ : φ ∘ₗ ψ = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨⟨k, hk⟩, c⟩ := x
    have hk' : f k = 0 := LinearMap.mem_ker.mp hk
    refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [φ, ψ, hfs, hk']
  have h₂ : ψ ∘ₗ φ = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp [φ, ψ]
  exact Module.Projective.of_equiv (LinearEquiv.ofLinearMap φ ψ h₁ h₂).symm

/-- The kernel of a surjection from a projective module onto a projective module is projective. -/
theorem projective_ker_of_surjective [Module.Projective A C] [Module.Projective A E]
    (f : E →ₗ[A] C) (hf : Function.Surjective f) : Module.Projective A (LinearMap.ker f) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hfs : ∀ c, f (s c) = c := fun c => LinearMap.congr_fun hs c
  refine Module.Projective.of_split (LinearMap.ker f).subtype
    (LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - s ∘ₗ f) fun e => by simp [hfs]) ?_
  ext ⟨k, hk⟩
  simp [LinearMap.mem_ker.mp hk]

end Proj

/-- The **core** of a left ideal `J`: the largest two-sided ideal inside it, `{r | r R ⊆ J}`. -/
def core (J : Ideal R) : Ideal R where
  carrier := {r | ∀ t : R, r * t ∈ J}
  zero_mem' := fun t => by simp
  add_mem' := fun ha hb t => by rw [add_mul]; exact J.add_mem (ha t) (hb t)
  smul_mem' := fun c r hr t => by rw [smul_eq_mul, mul_assoc]; exact J.mul_mem_left c (hr t)

instance (J : Ideal R) : (core J).IsTwoSided :=
  ⟨fun b ha t => by rw [mul_assoc]; exact ha (b * t)⟩

theorem core_le (J : Ideal R) : core J ≤ J := fun r hr => by simpa using hr 1

/-- The core of a maximal left ideal is prime. -/
theorem isPrimeTS_core {J : Ideal R} (hJ : IsCoatom J) : IsPrimeTS (core J) := by
  intro a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  obtain ⟨t, ht⟩ : ∃ t, b * t ∉ J := by
    by_contra h; push Not at h; exact hb h
  have htop : J ⊔ Ideal.span {b * t} = ⊤ :=
    hJ.2 _ (lt_of_le_of_ne le_sup_left fun h => ht (h ▸ Ideal.mem_sup_right
      (Ideal.subset_span rfl)))
  obtain ⟨j, hj, y, hy, hjy⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : R)))
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
  refine ha fun u => ?_
  have : a * u = a * u * j + a * (u * s) * b * t := by
    calc a * u = a * u * 1 := (mul_one _).symm
      _ = a * u * (j + s • (b * t)) := by rw [hjy]
      _ = _ := by simp only [smul_eq_mul]; noncomm_ring
  rw [this]
  exact J.add_mem (J.mul_mem_left _ hj) (by simpa [mul_assoc] using hab (u * s) t)

/-- **Base case**: a maximal left ideal containing a nonzero ideal is projective
(`J ⊕ K ≅ R ⊕ P` with `P` the core of `J`). -/
theorem projective_of_isCoatom_of_primeFactors
    (hsemisimple : ∀ P : Ideal R, ∀ [P.IsTwoSided], IsPrimeTS P → P ≠ ⊥ → P ≠ ⊤ →
      IsSemisimpleRing (R ⧸ P))
    (hprojective : ∀ P : Ideal R, P.IsTwoSided → P ≠ ⊥ → Module.Projective R P)
    {J : Ideal R} (hJ : IsCoatom J) {B : Ideal R} [B.IsTwoSided] (hB0 : B ≠ ⊥) (hBJ : B ≤ J) :
    Module.Projective R J := by
  set P := core J
  have hBP : B ≤ P := fun b hb t => hBJ (B.mul_mem_right t hb)
  have hP0 : P ≠ ⊥ := fun h => hB0 (le_bot_iff.mp (h ▸ hBP))
  have hPtop : P ≠ ⊤ := fun h => hJ.1 (top_le_iff.mp (h ▸ core_le J))
  have := hsemisimple P (isPrimeTS_core hJ) hP0 hPtop
  have := isSemisimpleModule_quotient P
  obtain ⟨K', hK'⟩ := exists_isCompl (Submodule.map P.mkQ J)
  set K := Submodule.comap P.mkQ K'
  have hPK : P ≤ K := fun p hp => by
    change Submodule.Quotient.mk p ∈ K'
    rw [(Submodule.Quotient.mk_eq_zero P).mpr hp]
    exact K'.zero_mem
  have hJK : J ⊔ K = ⊤ := by
    have h1 : P.mkQ 1 ∈ Submodule.map P.mkQ J ⊔ K' := hK'.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp ha
    have hz : 1 - y ∈ K := by
      change P.mkQ (1 - y) ∈ K'
      rw [map_sub, ← hab, add_sub_cancel_left]; exact hb
    have h1' : (1 : R) ∈ J ⊔ K := Submodule.mem_sup.mpr ⟨y, hy, 1 - y, hz, by abel⟩
    exact Submodule.eq_top_iff'.mpr fun r => by simpa using (J ⊔ K).smul_mem r h1'
  have hJKP : ∀ x, x ∈ J → x ∈ K → x ∈ P := fun x hxJ hxK => by
    have : P.mkQ x ∈ Submodule.map P.mkQ J ⊓ K' := ⟨Submodule.mem_map_of_mem hxJ, hxK⟩
    rw [hK'.inf_eq_bot, Submodule.mem_bot, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at this
    exact this
  let f : J × K →ₗ[R] R := J.subtype.coprod K.subtype
  have hf : Function.Surjective f := by
    intro r
    obtain ⟨j, hj, k, hk, hjk⟩ := Submodule.mem_sup.mp (hJK ▸ Submodule.mem_top (x := r))
    exact ⟨(⟨j, hj⟩, ⟨k, hk⟩), by simp [f, hjk]⟩
  have hPproj : Module.Projective R P := hprojective P inferInstance hP0
  let g : P →ₗ[R] LinearMap.ker f :=
    LinearMap.codRestrict _ ((LinearMap.inl R J K ∘ₗ Submodule.inclusion (core_le J)) -
      (LinearMap.inr R J K ∘ₗ Submodule.inclusion hPK)) fun p => by simp [f]
  have hg : Function.Bijective g := by
    refine ⟨fun p q hpq => ?_, fun ⟨⟨j, k⟩, hjk⟩ => ?_⟩
    · have := congrArg (fun z : LinearMap.ker f => ((z : J × K).1 : R)) hpq
      exact Subtype.ext (by simpa [g] using this)
    · have hjk' : (j : R) + k = 0 := by simpa [f] using hjk
      have hk : (k : R) = -j := eq_neg_of_add_eq_zero_right hjk'
      have hjk2 : (j : R) = -(k : R) := by rw [hk, neg_neg]
      have hjP : (j : R) ∈ P := hJKP j j.property (hjk2 ▸ K.neg_mem k.property)
      refine ⟨⟨j, hjP⟩, ?_⟩
      apply Subtype.ext
      ext <;> simp [g, hk]
  have : Module.Projective R (LinearMap.ker f) :=
    Module.Projective.of_equiv (LinearEquiv.ofBijective g hg)
  have : Module.Projective R (J × K) := projective_of_surjective f hf
  exact Module.Projective.of_split (LinearMap.inl R J K) (LinearMap.fst R J K)
    (LinearMap.fst_comp_inl R J K)


/-- Maximal left ideals above a nonzero two-sided ideal are projective under the
invertibility and boundedness hypotheses. -/
theorem projective_of_isCoatom [IsNoetherianRing R] (hι : Function.Injective ι)
    (hinv : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ → IsInvertibleIn ι I)
    (hbdd : ∀ L : Ideal R, IsEssential L → ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L)
    {J : Ideal R} (hJ : IsCoatom J) {B : Ideal R} [B.IsTwoSided] (hB0 : B ≠ ⊥) (hBJ : B ≤ J) :
    Module.Projective R J := by
  exact projective_of_isCoatom_of_primeFactors
    (fun _ _ hP hP0 hPtop => isSemisimpleRing_quotient hι hinv hbdd hP hP0 hPtop)
    (fun P hP hP0 => projective_of_one_mem hι P (hinv P hP hP0).2) hJ hB0 hBJ

/-- Over `B` with `R ⧸ B` Artinian, every proper left ideal `I ⊇ B` is covered by some `I₁`. -/
theorem exists_cover {B I : Ideal R} [IsArtinian R (R ⧸ B)] (hBI : B ≤ I) (hI : I ≠ ⊤) :
    ∃ I₁ : Ideal R, I < I₁ ∧ ∀ I' : Ideal R, I < I' → I' ≤ I₁ → I' = I₁ := by
  have hcm : ∀ I' : Ideal R, B ≤ I' → Submodule.comap B.mkQ (Submodule.map B.mkQ I') = I' :=
    fun I' h => by rw [Submodule.comap_map_mkQ, sup_eq_right.mpr h]
  have hne : Submodule.map B.mkQ I < ⊤ := lt_top_iff_ne_top.mpr fun h =>
    hI (by rw [← hcm I hBI, h, Submodule.comap_top])
  obtain ⟨X, hX, hXmin⟩ := (wellFounded_lt (α := Submodule R (R ⧸ B))).has_min
    {X | Submodule.map B.mkQ I < X} ⟨⊤, hne⟩
  have hsurj : Function.Surjective B.mkQ := Submodule.mkQ_surjective B
  refine ⟨Submodule.comap B.mkQ X, ?_, fun I' hII' hI'1 => ?_⟩
  · refine lt_of_le_of_ne (by rw [← hcm I hBI]; exact Submodule.comap_mono hX.le) fun h => ?_
    have : Submodule.map B.mkQ (Submodule.comap B.mkQ X) = X :=
      Submodule.map_comap_eq_of_surjective hsurj X
    rw [← h] at this
    exact hX.ne this
  · have hBI' : B ≤ I' := hBI.trans hII'.le
    have h1 : Submodule.map B.mkQ I' ≤ X := by
      rw [← Submodule.map_comap_eq_of_surjective hsurj X]; exact Submodule.map_mono hI'1
    have h2 : Submodule.map B.mkQ I < Submodule.map B.mkQ I' := lt_of_le_of_ne
      (Submodule.map_mono hII'.le) fun h => hII'.ne (by rw [← hcm I hBI, h, hcm I' hBI'])
    have h3 : Submodule.map B.mkQ I' = X := by
      by_contra hne'
      exact hXmin _ h2 (lt_of_le_of_ne h1 hne')
    rw [← hcm I' hBI', h3]

/-- **Step 5**: every left ideal containing a nonzero two-sided ideal is projective
(Schanuel's lemma along a composition series of `R ⧸ I`). -/
theorem projective_of_le_of_primeFactors [IsNoetherianRing R]
    (hsemisimple : ∀ P : Ideal R, ∀ [P.IsTwoSided], IsPrimeTS P → P ≠ ⊥ → P ≠ ⊤ →
      IsSemisimpleRing (R ⧸ P))
    (hprojective : ∀ P : Ideal R, P.IsTwoSided → P ≠ ⊥ → Module.Projective R P)
    {B : Ideal R} [B.IsTwoSided] [IsArtinian R (R ⧸ B)] (hB0 : B ≠ ⊥)
    (I : Ideal R) (hBI : B ≤ I) : Module.Projective R I := by
  have hwf : WellFoundedGT (Ideal R) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  by_cases hItop : I = ⊤
  · subst hItop
    exact Module.Projective.of_equiv (Submodule.topEquiv (R := R) (M := R)).symm
  obtain ⟨I₁, hII₁, hcov⟩ := exists_cover hBI hItop
  have hI₁ : Module.Projective R I₁ := ih I₁ hII₁ (hBI.trans hII₁.le)
  obtain ⟨x, hxI₁, hxI⟩ := exists_mem_notMem_of_lt hII₁
  -- `I ⊔ R(rx) = I₁` whenever `rx ∉ I`.
  have hspan : ∀ r : R, r * x ∉ I → I ⊔ Ideal.span {r * x} = I₁ := fun r hr =>
    hcov _ (lt_of_le_of_ne le_sup_left fun h => hr (h ▸ Ideal.mem_sup_right
      (Ideal.subset_span rfl)))
      (sup_le hII₁.le ((Ideal.span_singleton_le_iff_mem _).mpr (I₁.mul_mem_left r hxI₁)))
  set J : Ideal R := Submodule.comap (LinearMap.mulRight R x) I with hJ
  have hmemJ : ∀ r, r ∈ J ↔ r * x ∈ I := fun r => Iff.rfl
  have hJcoatom : IsCoatom J := by
    refine ⟨fun h => hxI (by simpa using (hmemJ 1).mp (h ▸ Submodule.mem_top)), fun J' hJJ' => ?_⟩
    obtain ⟨r, hrJ', hrJ⟩ := exists_mem_notMem_of_lt hJJ'
    have hx : x ∈ I ⊔ Ideal.span {r * x} := (hspan r hrJ) ▸ hxI₁
    obtain ⟨i, hi, y, hy, hiy⟩ := Submodule.mem_sup.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have h1 : 1 - s * r ∈ J := (hmemJ _).mpr (by
      have : (1 - s * r) * x = x - s • (r * x) := by rw [smul_eq_mul]; noncomm_ring
      rw [this, ← eq_sub_of_add_eq hiy]; exact hi)
    have h2 : (1 : R) ∈ J' := by
      have := J'.add_mem (hJJ'.le h1) (J'.mul_mem_left s hrJ')
      simpa using this
    exact Submodule.eq_top_iff'.mpr fun t => by simpa using J'.mul_mem_left t h2
  have hBJ : B ≤ J := fun b hb => (hmemJ b).mpr (hBI (B.mul_mem_right x hb))
  have hJproj : Module.Projective R J := projective_of_isCoatom_of_primeFactors hsemisimple hprojective hJcoatom hB0 hBJ
  -- The pullback `E = {(y, r) ∈ I₁ × R | y - r x ∈ I}`.
  let φ : I₁ × R →ₗ[R] R := I₁.subtype ∘ₗ LinearMap.fst R I₁ R -
    LinearMap.mulRight R x ∘ₗ LinearMap.snd R I₁ R
  let E : Submodule R (I₁ × R) := Submodule.comap φ I
  have hmemE : ∀ (y : I₁) (r : R), (y, r) ∈ E ↔ (y : R) - r * x ∈ I := fun y r => Iff.rfl
  let π₁ : E →ₗ[R] I₁ := LinearMap.fst R I₁ R ∘ₗ E.subtype
  have hπ₁ : Function.Surjective π₁ := by
    intro y
    have hy : (y : R) ∈ I ⊔ Ideal.span {1 * x} := by rw [hspan 1 (by simpa using hxI)]; exact y.property
    obtain ⟨i, hi, z, hz, hiz⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨⟨(y, s), (hmemE y s).mpr ?_⟩, rfl⟩
    have : (y : R) - s * x = i := by rw [← hiz]; simp
    rw [this]; exact hi
  let gJ : J →ₗ[R] LinearMap.ker π₁ :=
    LinearMap.codRestrict _ (LinearMap.codRestrict E (LinearMap.inr R I₁ R ∘ₗ J.subtype)
      fun r => (hmemE 0 r).mpr (by simpa using I.neg_mem r.property)) fun r => rfl
  have hgJ : Function.Bijective gJ := by
    refine ⟨fun a b hab => ?_, fun ⟨⟨⟨y, r⟩, he⟩, hk⟩ => ?_⟩
    · have := congrArg (fun z : LinearMap.ker π₁ => ((z : E) : I₁ × R).2) hab
      exact Subtype.ext this
    · have hy : y = 0 := by simpa [π₁] using hk
      subst hy
      have hr : r ∈ J := (hmemJ r).mpr (by simpa using I.neg_mem ((hmemE 0 r).mp he))
      exact ⟨⟨r, hr⟩, rfl⟩
  have : Module.Projective R (LinearMap.ker π₁) :=
    Module.Projective.of_equiv (LinearEquiv.ofBijective gJ hgJ)
  have hEproj : Module.Projective R E := projective_of_surjective π₁ hπ₁
  let π₂ : E →ₗ[R] R := LinearMap.snd R I₁ R ∘ₗ E.subtype
  have hπ₂ : Function.Surjective π₂ := fun r =>
    ⟨⟨(⟨r * x, I₁.mul_mem_left r hxI₁⟩, r), (hmemE _ r).mpr (by simp)⟩, rfl⟩
  have hker : Module.Projective R (LinearMap.ker π₂) := projective_ker_of_surjective π₂ hπ₂
  let gI : I →ₗ[R] LinearMap.ker π₂ :=
    LinearMap.codRestrict _ (LinearMap.codRestrict E
      (LinearMap.inl R I₁ R ∘ₗ Submodule.inclusion hII₁.le)
      fun i => (hmemE _ 0).mpr (by simp)) fun i => rfl
  have hgI : Function.Bijective gI := by
    refine ⟨fun a b hab => ?_, fun ⟨⟨⟨y, r⟩, he⟩, hk⟩ => ?_⟩
    · have := congrArg (fun z : LinearMap.ker π₂ => (((z : E) : I₁ × R).1 : R)) hab
      exact Subtype.ext this
    · have hr : r = 0 := by simpa [π₂] using hk
      subst hr
      have hy : (y : R) ∈ I := by simpa using (hmemE y 0).mp he
      exact ⟨⟨y, hy⟩, rfl⟩
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective gI hgI).symm

/-- Every left ideal above a nonzero two-sided ideal is projective under the
invertibility and boundedness hypotheses. -/
theorem projective_of_le [IsNoetherianRing R] (hι : Function.Injective ι)
    (hinv : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ → IsInvertibleIn ι I)
    (hbdd : ∀ L : Ideal R, IsEssential L → ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L)
    {B : Ideal R} [hB2 : B.IsTwoSided] (hB0 : B ≠ ⊥) (I : Ideal R) (hBI : B ≤ I) :
    Module.Projective R I := by
  have := isArtinian_quotient hι hinv hbdd B hB2 hB0
  exact projective_of_le_of_primeFactors
    (fun _ _ hP hP0 hPtop => isSemisimpleRing_quotient hι hinv hbdd hP hP0 hPtop)
    (fun P hP hP0 => projective_of_one_mem hι P (hinv P hP hP0).2) hB0 I hBI

/-- **Lenagan's theorem** (left-handed, overring form): a left Noetherian, left bounded ring in
which every nonzero two-sided ideal is invertible in an overring is **left hereditary**. -/
theorem isLeftHereditary_of_primeFactors [IsNoetherianRing R]
    (hsemisimple : ∀ P : Ideal R, ∀ [P.IsTwoSided], IsPrimeTS P → P ≠ ⊥ → P ≠ ⊤ →
      IsSemisimpleRing (R ⧸ P))
    (hprojective : ∀ P : Ideal R, P.IsTwoSided → P ≠ ⊥ → Module.Projective R P)
    (hartinian : ∀ B : Ideal R, B.IsTwoSided → B ≠ ⊥ → IsArtinian R (R ⧸ B))
    (hbdd : ∀ L : Ideal R, IsEssential L → ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L)
    (L : Ideal R) : Module.Projective R L := by
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential L
  obtain ⟨B, hB2, hB0, hBLC⟩ := hbdd _ hess
  let : B.IsTwoSided := hB2
  let : IsArtinian R (R ⧸ B) := hartinian B hB2 hB0
  have hLC : Module.Projective R (L ⊔ C : Ideal R) :=
    projective_of_le_of_primeFactors hsemisimple hprojective hB0 _ hBLC
  let f : L × C →ₗ[R] R := L.subtype.coprod C.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨a, c⟩ h
    have hac : (a : R) + c = 0 := by simpa [f] using h
    have ha : (a : R) ∈ C := by
      rw [eq_neg_of_add_eq_zero_left hac]; exact C.neg_mem c.property
    have ha0 : (a : R) = 0 := (Submodule.disjoint_def.mp hdisj) _ a.property ha
    have hc0 : (c : R) = 0 := by rw [ha0, zero_add] at hac; exact hac
    exact Prod.ext (Subtype.ext ha0) (Subtype.ext hc0)
  have hrange : LinearMap.range f = L ⊔ C := by
    simp [f, LinearMap.range_coprod]
  have : Module.Projective R (L × C) := Module.Projective.of_equiv
    ((LinearEquiv.ofEq _ _ hrange.symm).trans (LinearEquiv.ofInjective f hf).symm)
  exact Module.Projective.of_split (LinearMap.inl R L C) (LinearMap.fst R L C)
    (LinearMap.fst_comp_inl R L C)


/-- Lenagan's hereditary conclusion from invertibility and left boundedness. -/
theorem isLeftHereditary_of_isInvertibleIn [IsNoetherianRing R] (hι : Function.Injective ι)
    (hinv : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ → IsInvertibleIn ι I)
    (hbdd : ∀ L : Ideal R, IsEssential L → ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L)
    (L : Ideal R) : Module.Projective R L := by
  exact isLeftHereditary_of_primeFactors
    (fun _ _ hP hP0 hPtop => isSemisimpleRing_quotient hι hinv hbdd hP hP0 hPtop)
    (fun P hP hP0 => projective_of_one_mem hι P (hinv P hP hP0).2)
    (isArtinian_quotient hι hinv hbdd) hbdd L

end Main


end Lenagan

end DartLean
