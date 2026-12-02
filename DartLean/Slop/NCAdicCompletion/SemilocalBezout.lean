module

public import DartLean.Slop.NCAdicCompletion.PrincipalEngine
public import DartLean.Slop.NCAdicCompletion.Comparison
public import DartLean.Slop.Radicals.JacobsonQuotient
public import DartLean.Slop.Distributive.UniserialSemiprimary
public import DartLean.Slop.RingTheorems.T_100836
public import DartLean.Slop.RingTheorems.T_94
public import DartLean.Slop.RingTheorems.T_106
public import DartLean.Slop.RingProperties.P_67.Meta
public import DartLean.Slop.Distributive.SerialPInjectiveHelpers
public import DartLean.Slop.Distributive.SerialHelpers
public import DartLean.Slop.Divisibility.PIRBlocksHelpers
public import DartLean.Slop.ChainConditions.SemiNoetherianRadical
public import DartLean.Slop.RingProperties.P_176.SemiNoetherian
public import DartLean.Slop.RingTheorems.T_562

@[expose] public section

/-! # The radical completion of a semilocal left Bézout ring is a left principal ideal ring

The finite radical truncations `R / J^n` of a semilocal left Bézout ring are Artinian left
principal ideal rings. At each truncation, the projected sets of coefficients that solve an
equation at deeper levels are cosets of a descending chain of left ideals; Artinianity makes them
stabilize, so principal left ideals are closed in the completion.

The completion is semiperfect by idempotent lifting. Each local column
is uniserial in every finite truncation, and comparability lifts by
closedness of principal ideals. The Bézout block condition also follows
by evaluation. Finally the Artinian truncations separate points, so
semi-Noetherianity passes to the completion and makes its finite serial
decomposition left Noetherian.
-/

namespace DartLean.SemilocalBezoutCompletion

open _root_.NCAdicCompletion

universe u

variable {R : Type u} [Ring R]

abbrev J (R : Type u) [Ring R] := Ring.jacobson R
abbrev C (R : Type u) [Ring R] := NCAdicCompletion (J R) R
abbrev A (R : Type u) [Ring R] (n : ℕ) := R ⧸ (J R ^ n • ⊤ : Ideal R)
abbrev π (R : Type u) [Ring R] (n : ℕ) : R →+* A R n := Ideal.Quotient.mk _
abbrev ev (R : Type u) [Ring R] (n : ℕ) : C R →+* A R n := evalRingHom (J R) n
abbrev ι (R : Type u) [Ring R] : R →+* C R := ofRingHom (J R)

@[simp] theorem ev_ι (n : ℕ) (x : R) : ev R n (ι R x) = π R n x := rfl

theorem ev_transition {m n : ℕ} (hmn : m ≤ n) (x : C R) :
    transitionRingHom (J R) hmn (ev R n x) = ev R m x :=
  x.property hmn

theorem radical_truncation (h24 : P_24 R) (n : ℕ) :
    Ring.jacobson (A R n) = Ideal.map (π R n) (J R) := by
  let : IsSemisimpleRing (R ⧸ J R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  exact JacobsonQuotient.jacobson_eq_map (π R n)

theorem radical_truncation_pow (h24 : P_24 R) (n k : ℕ) :
    Ring.jacobson (A R n) ^ k = Ideal.map (π R n) (J R ^ k) := by
  rw [radical_truncation h24 n, ← NCAdicCompletion.map_pow_of_surjective _ _ Ideal.Quotient.mk_surjective]

theorem semiprimary_truncation (h24 : P_24 R) (n : ℕ) : IsSemiprimaryRing (A R n) := by
  let : IsSemisimpleRing (R ⧸ J R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  refine ⟨JacobsonQuotient.isSemisimpleRing_quotient_jacobson (π R n), ⟨n, ?_⟩⟩
  rw [radical_truncation_pow h24 n n, Ideal.zero_eq_bot]
  exact (congrArg (Ideal.map (π R n)) (smul_top_eq_pow (J R) n).symm).trans (Ideal.map_quotient_self _)

theorem isArtinianRing_truncation (h24 : P_24 R) (hb : IsBezout R) (n : ℕ) :
    IsArtinianRing (A R n) := by
  let h20 : P_20 (A R n) := semiprimary_truncation h24 n
  have hb' : IsBezout (A R n) := IsBezout.of_surjective (π R n) Ideal.Quotient.mk_surjective
  exact P_63_left_of_P_77_left_of_P_20 ⟨T_100836 ⟨T_106 (.inl (T_94 h20).1), hb'⟩, h20⟩

theorem isPrincipalIdealRing_truncation (h24 : P_24 R) (hb : IsBezout R) (n : ℕ) :
    IsPrincipalIdealRing (A R n) := by
  have := isArtinianRing_truncation h24 hb n
  have : IsBezout (A R n) := IsBezout.of_surjective (π R n) Ideal.Quotient.mk_surjective
  exact ⟨fun I => IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)⟩

/-- A lift of a left generator of the first radical layer generates the radical in
every finite truncation because the truncation radical is nilpotent. -/
theorem exists_truncation_generator (h24 : P_24 R) (hb : IsBezout R) :
    ∃ q ∈ J R, ∀ n, Ideal.map (π R n) (J R) = Ideal.span {π R n q} := by
  have := isPrincipalIdealRing_truncation h24 hb 2
  obtain ⟨q₂, hq₂⟩ := (IsPrincipalIdealRing.principal (Ring.jacobson (A R 2))).principal
  have hqm : q₂ ∈ Ideal.map (π R 2) (J R) := by
    rw [← radical_truncation h24 2, hq₂]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨q, hq, hqeq⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hqm
  have hq₂' : Ring.jacobson (A R 2) = Ideal.span {π R 2 q} := by
    rw [hqeq]
    exact hq₂
  refine ⟨q, hq, fun n => ?_⟩
  rw [← radical_truncation h24 n]
  have hspan : Ideal.span {(π R n) q} ≤ Ring.jacobson (A R n) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (by rw [radical_truncation h24]; exact Ideal.mem_map_of_mem _ hq)
  have happrox : Ring.jacobson (A R n) ≤ Ideal.span {(π R n) q} ⊔ Ring.jacobson (A R n) ^ 2 := by
    intro x hx
    rw [radical_truncation h24 n] at hx
    obtain ⟨x, hxJ, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
    have hx₂ : π R 2 x ∈ Ideal.span {π R 2 q} := by
      rw [← hq₂', radical_truncation h24]
      exact Ideal.mem_map_of_mem _ hxJ
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx₂
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hxq : x - r * q ∈ J R ^ 2 := (Chain.mk_eq_mk_iff (J R)).mp (by rw [map_mul]; exact hc.symm)
    refine Submodule.mem_sup.mpr ⟨π R n (r * q), ?_, π R n (x - r * q), ?_, ?_⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨π R n r, (map_mul _ _ _).symm⟩
    · rw [radical_truncation_pow h24]
      exact Ideal.mem_map_of_mem _ hxq
    · rw [← map_add]
      congr 1
      abel
  let I := Ring.jacobson (A R n)
  let L := Ideal.span {π R n q}
  have hstep (i : ℕ) : I ^ (i + 1) ≤ L ⊔ I ^ (i + 2) := by
    intro x hx
    rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb' => ?_)
      (fun a b ha hb' => add_mem ha hb')
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp (happrox hb')
    rw [mul_add]
    refine Submodule.add_mem_sup (L.mul_mem_left _ hv) ?_
    change a * w ∈ I ^ (i + 2)
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul ha hw
  have hall (i : ℕ) : I ≤ L ⊔ I ^ (i + 1) := by
    induction i with
    | zero =>
      rw [Submodule.pow_one]
      exact le_sup_right
    | succ i ih =>
      exact ih.trans (sup_le le_sup_left (hstep i))
  have hnil := (semiprimary_truncation h24 n).isNilpotent
  obtain ⟨m, hm⟩ := hnil
  have hzero : I ^ (m + 1) = ⊥ := by
    apply le_bot_iff.mp
    exact (Ideal.pow_le_pow_right (Nat.le_succ m)).trans (le_of_eq hm)
  exact le_antisymm (by simpa only [hzero, sup_bot_eq] using hall m) hspan

end DartLean.SemilocalBezoutCompletion

namespace DartLean.SemilocalBezoutCompletion

open _root_.NCAdicCompletion

universe u

variable {R : Type u} [Ring R]

theorem exists_mul_eq_of_forall (h24 : P_24 R) (hb : IsBezout R) (x y : C R)
    (h : ∀ n, ∃ c : A R n, c * ev R n x = ev R n y) : ∃ c : C R, c * x = y := by
  classical
  let F (n : ℕ) := {c : C R | ev R n (c * x) = ev R n y}
  let L (n : ℕ) : Ideal (C R) :=
    LinearMap.ker ((RingHom.ker (ev R n)).mkQ.comp (LinearMap.mulRight (C R) x))
  have hL (n : ℕ) (c : C R) : c ∈ L n ↔ ev R n (c * x) = 0 := by
    change (RingHom.ker (ev R n)).mkQ (c * x) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, RingHom.mem_ker]
  have hF (n : ℕ) : (F n).Nonempty := by
    obtain ⟨c, hc⟩ := h n
    obtain ⟨d, rfl⟩ := evalRingHom_surjective (J R) n c
    exact ⟨d, by change ev R n (d * x) = ev R n y; rw [map_mul]; exact hc⟩
  have hFa : Antitone F := by
    intro m n hmn c hc
    exact (ev_transition hmn _).symm.trans <|
      (congrArg (transitionRingHom (J R) hmn) hc).trans (ev_transition hmn _)
  have hLa : Antitone L := by
    intro m n hmn c hc
    rw [hL] at hc ⊢
    rw [← ev_transition hmn, hc, map_zero]
  have hdiff (n : ℕ) (c d : C R) (hd : d ∈ F n) : c ∈ F n ↔ c - d ∈ L n := by
    rw [hL, sub_mul, map_sub, sub_eq_zero]
    change ev R n (c * x) = ev R n y ↔ _
    rw [show ev R n (d * x) = ev R n y from hd]
  let S (m n : ℕ) := ev R m '' F n
  have hSa (m : ℕ) : Antitone (S m) := fun _ _ hle => Set.image_mono (hFa hle)
  have hstab (m : ℕ) : ∃ N, ∀ n ≥ N, S m N = S m n := by
    have := isArtinianRing_truncation h24 hb m
    let T : ℕ →o (Ideal (A R m))ᵒᵈ :=
      ⟨fun n => Ideal.map (ev R m) (L n), fun _ _ hle => Ideal.map_mono (hLa hle)⟩
    obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition T
    refine ⟨N, fun n hn => Set.Subset.antisymm ?_ (hSa m hn)⟩
    rintro z ⟨a, ha, rfl⟩
    obtain ⟨b, hb'⟩ := hF n
    have hab : a - b ∈ L N := (hdiff N _ _ (hFa hn hb')).mp ha
    have hmap : ev R m (a - b) ∈ Ideal.map (ev R m) (L n) := by
      have heq : Ideal.map (ev R m) (L N) = Ideal.map (ev R m) (L n) := hN n hn
      rw [← heq]
      exact Ideal.mem_map_of_mem (ev R m) hab
    obtain ⟨c, hc, heq⟩ := (Ideal.mem_map_iff_of_surjective _
      (evalRingHom_surjective (J R) m)).mp hmap
    refine ⟨c + b, (hdiff n _ _ hb').mpr (by rwa [add_sub_cancel_right]), ?_⟩
    rw [map_add, heq, map_sub, sub_add_cancel]
  choose N hN using hstab
  let E (m : ℕ) := S m (N m)
  have hE (m : ℕ) : (E m).Nonempty :=
    (hF (N m)).image (ev R m)
  have hEs (m n : ℕ) (hn : N m ≤ n) : S m n = E m := (hN m n hn).symm
  have hnext (m : ℕ) (a : E m) :
      ∃ b : E (m + 1), transitionRingHom (J R) (Nat.le_succ m) b.val = a.val := by
    let n := max (N m) (N (m + 1))
    have ha : a.val ∈ S m n := (hEs m n (le_max_left _ _)).symm ▸ a.property
    obtain ⟨c, hc, hca⟩ := ha
    have hb' : ev R (m + 1) c ∈ E (m + 1) :=
      hEs (m + 1) n (le_max_right _ _) ▸ (show ev R (m + 1) c ∈ S (m + 1) n from ⟨c, hc, rfl⟩)
    exact ⟨⟨ev R (m + 1) c, hb'⟩, (ev_transition (Nat.le_succ m) c).trans hca⟩
  let a (m : ℕ) : E m :=
    Nat.rec ⟨(hE 0).choose, (hE 0).choose_spec⟩ (fun m a => (hnext m a).choose) m
  have has (m : ℕ) : transitionRingHom (J R) (Nat.le_succ m) (a (m + 1)).val = (a m).val :=
    (hnext m (a m)).choose_spec
  let c : C R := ⟨fun m => (a m).val, by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact transitionMap_refl (J R) m _
    | succ n hmn ih =>
      rw [← transitionMap_trans (J R) hmn (Nat.le_succ n)]
      exact (congrArg (transitionMap (J R) R hmn) (has n)).trans ih⟩
  refine ⟨c, NCAdicCompletion.ext fun m => ?_⟩
  have ha : (a m).val ∈ S m (max (N m) m) :=
    (hEs m _ (le_max_left _ _)).symm ▸ (a m).property
  obtain ⟨d, hd, heq⟩ := ha
  change ev R m (c * x) = ev R m y
  rw [map_mul, show ev R m c = (a m).val from rfl, ← heq, ← map_mul]
  exact hFa (le_max_right _ _) hd

theorem mem_of_forall_eval_mem_map (h24 : P_24 R) (hb : IsBezout R)
    {I : Ideal (C R)} (hI : I.IsPrincipal) {x : C R}
    (hx : ∀ n, ev R n x ∈ Ideal.map (ev R n) I) : x ∈ I := by
  obtain ⟨g, hg⟩ := hI.principal
  have hloc (n : ℕ) : ∃ c : A R n, c * ev R n g = ev R n x := by
    obtain ⟨y, hy, heq⟩ := (Ideal.mem_map_iff_of_surjective _
      (evalRingHom_surjective (J R) n)).mp (hx n)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hg ▸ hy)
    exact ⟨ev R n r, by rw [← map_mul, hr, heq]⟩
  obtain ⟨a, ha⟩ := exists_mul_eq_of_forall h24 hb g x hloc
  exact hg.symm ▸ Ideal.mem_span_singleton'.mpr ⟨a, ha⟩

end DartLean.SemilocalBezoutCompletion

namespace DartLean.SemilocalBezoutCompletion

open _root_.NCAdicCompletion

universe u

variable {R : Type u} [Ring R]

theorem radical_completion (h24 : P_24 R) :
    J (C R) = RingHom.ker (evalOneRingHom (J R)) := by
  let f := evalOneRingHom (J R)
  have : RingHomSurjective f := ⟨evalOneRingHom_surjective (J R)⟩
  have hss : IsSemisimpleRing (R ⧸ J R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  refine le_antisymm ?_ (ker_evalOneRingHom_le_jacobson (J R))
  intro x hx
  have hm := Ring.le_comap_jacobson f hx
  rw [IsSemisimpleRing.jacobson_eq_bot (R ⧸ J R)] at hm
  exact hm

theorem evOne_eq_zero_iff (x : C R) : evalOneRingHom (J R) x = 0 ↔ ev R 1 x = 0 := by
  let f : A R 1 →+* R ⧸ J R :=
    Ideal.Quotient.factor (by rw [smul_top_eq_pow, Submodule.pow_one])
  have hf : Function.Injective f := by
    intro x y heq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk (J R) a = Ideal.Quotient.mk (J R) b at heq
    rw [Ideal.Quotient.eq] at heq ⊢
    simpa only [smul_top_eq_pow, Submodule.pow_one, Ideal.smul_eq_mul, Ideal.mul_top] using heq
  change f (ev R 1 x) = 0 ↔ ev R 1 x = 0
  rw [← map_zero f, hf.eq_iff]

theorem semisimple_top_completion (h24 : P_24 R) :
    IsSemisimpleRing (C R ⧸ J (C R)) := by
  let f := evalOneRingHom (J R)
  have : IsSemisimpleRing (R ⧸ J R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  exact ((Ideal.quotEquivOfEq (radical_completion h24)).trans
    (RingHom.quotientKerEquivOfSurjective (evalOneRingHom_surjective (J R)))).symm.isSemisimpleRing

theorem P_25_completion (h24 : P_24 R) : P_25 (C R) := by
  let f := evalOneRingHom (J R)
  let e := (Ideal.quotEquivOfEq (radical_completion h24)).trans
    (RingHom.quotientKerEquivOfSurjective (evalOneRingHom_surjective (J R)))
  have he (x : C R) : e (Ideal.Quotient.mk (J (C R)) x) = f x := by simp [e, f]
  have : IsSemisimpleRing (C R ⧸ J (C R)) := semisimple_top_completion h24
  refine ⟨(show IsArtinianRing (C R ⧸ J (C R)) from inferInstance), fun x hx => ?_⟩
  obtain ⟨y, hy, heq⟩ := exists_isIdempotentElem_evalOneRingHom_eq (J R) (hx.map e)
  exact ⟨y, hy, e.injective (by simpa only [he] using heq)⟩

private theorem local_image (h24 : P_24 R) {e : C R} (he : IsLocalIdempotent e)
    {n : ℕ} (hn : 1 ≤ n) : IsLocalIdempotent (ev R n e) := by
  let f := ev R n
  have : RingHomSurjective f := ⟨evalRingHom_surjective (J R) n⟩
  refine ⟨he.isIdempotentElem.map f, fun h => ?_, fun a ha ha' => ?_⟩
  · have h1 : ev R 1 e = 0 := by
      rw [← ev_transition hn, show ev R n e = 0 from h, map_zero]
    apply he.not_mem_jacobson
    change e ∈ J (C R)
    rw [radical_completion h24, RingHom.mem_ker]
    exact (evOne_eq_zero_iff e).mpr h1
  · obtain ⟨b, hb⟩ := evalRingHom_surjective (J R) n a
    have hab : f (e * b * e) = a := by
      rw [map_mul, map_mul, hb, ha, ha']
    rcases he.mem_jacobson_or_isUnit (e * b * e)
        (by rw [← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq])
        (by rw [mul_assoc, he.isIdempotentElem.eq]) with hJ | ⟨v, h₁, h₂, h₃, h₄⟩
    · exact Or.inl (hab ▸ Ring.le_comap_jacobson f hJ)
    · exact Or.inr ⟨f v, by rw [← map_mul, h₁], by rw [← map_mul, h₂],
        by rw [← hab, ← map_mul, h₃], by rw [← hab, ← map_mul, h₄]⟩

private theorem column_comparable (h24 : P_24 R) (hb : IsBezout R)
    {e : C R} (he : IsLocalIdempotent e) : NoethSerial.CU e := by
  intro x y hx hy
  have hlevel (n : ℕ) :
      (∃ c : A R n, c * ev R n x = ev R n y) ∨ ∃ c : A R n, c * ev R n y = ev R n x := by
    by_cases hn : 1 ≤ n
    · let h20 : P_20 (A R n) := semiprimary_truncation h24 n
      have hb' : IsBezout (A R n) := IsBezout.of_surjective (π R n) Ideal.Quotient.mk_surjective
      have h77 := T_100836 ⟨T_106 (.inl (T_94 h20).1), hb'⟩
      have hch := SerialPInj.lchain_of_P_77_left h77 (local_image h24 he hn)
      have hmemx : ev R n x ∈ Ideal.span {ev R n e} :=
        Ideal.mem_span_singleton'.mpr ⟨ev R n x, by rw [← map_mul, hx]⟩
      have hmemy : ev R n y ∈ Ideal.span {ev R n e} :=
        Ideal.mem_span_singleton'.mpr ⟨ev R n y, by rw [← map_mul, hy]⟩
      rcases hch _ _ ((Ideal.span_singleton_le_iff_mem _).mpr hmemx)
          ((Ideal.span_singleton_le_iff_mem _).mpr hmemy) with h | h
      · exact Or.inr (Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _)))
      · exact Or.inl (Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _)))
    · have hzero : n = 0 := by omega
      subst n
      exact Or.inl ⟨0, by rw [zero_mul]; exact (eq_zero_level_zero (J R) (ev R 0 y)).symm⟩
  by_cases h : ∀ n, ∃ c : A R n, c * ev R n x = ev R n y
  · obtain ⟨c, hc⟩ := exists_mul_eq_of_forall h24 hb x y h
    exact Or.inr ⟨c, hc.symm⟩
  · push Not at h
    obtain ⟨n, hn⟩ := h
    have hr (m : ℕ) : ∃ c : A R m, c * ev R m y = ev R m x := by
      let k := max n m
      have hnm : n ≤ k := le_max_left _ _
      have hmm : m ≤ k := le_max_right _ _
      rcases hlevel k with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact (hn (transitionRingHom (J R) hnm c) (by
          rw [← ev_transition hnm x, ← ev_transition hnm y, ← map_mul, hc])).elim
      · exact ⟨transitionRingHom (J R) hmm c, by
          rw [← ev_transition hmm y, ← ev_transition hmm x, ← map_mul, hc]⟩
    obtain ⟨c, hc⟩ := exists_mul_eq_of_forall h24 hb y x hr
    exact Or.inl ⟨c, hc.symm⟩

theorem isPrincipalIdealRing_completion (h24 : P_24 R) (hb : IsBezout R) :
    IsPrincipalIdealRing (C R) := by
  classical
  obtain ⟨n, e, he, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25
    (P_25_completion h24)
  have hcu := fun i => column_comparable h24 hb (hloc i)
  have hblock (i j : Fin n) (hij : ¬ SerialHelpers.Rel e i j) (r : C R) :
      e i * r * e j = 0 := by
    ext k
    let f := ev R k
    have : RingHomSurjective f := ⟨evalRingHom_surjective (J R) k⟩
    have : IsNoetherianRing (A R k) := by
      have := isArtinianRing_truncation h24 hb k
      infer_instance
    have : IsSemiprimaryRing (A R k) := semiprimary_truncation h24 k
    have : IsNoetherianRing ((A R k) ⧸ Ring.jacobson (A R k)) := inferInstance
    have : IsBezout (A R k) := IsBezout.of_surjective (π R k) Ideal.Quotient.mk_surjective
    have hrad (s : A R k) : f (e i) * s * f (e j) ∈ Ring.jacobson (A R k) := by
      obtain ⟨t, rfl⟩ := evalRingHom_surjective (J R) k s
      rw [← map_mul, ← map_mul]
      exact Ring.le_comap_jacobson f (SerialHelpers.mem_jacobson_of_not_rel he.idem hcu hij t)
    change f (e i * r * e j) = f 0
    rw [map_mul, map_mul, map_zero]
    exact PIRBlocks.blockCond_of_isBezout _ _ ((he.idem i).map f) ((he.idem j).map f) hrad _
  have : IsBezout (C R) := SerialHelpers.isBezout_of_block he hcu hblock
  have hsemi : P_176.left (C R) := P_176_of_surjective_family (ev R)
    (evalRingHom_surjective (J R))
    (fun x hx => by
      by_contra h
      push Not at h
      exact hx (NCAdicCompletion.ext h))
    fun k => by
      have := isArtinianRing_truncation h24 hb k
      exact T_562 (show IsNoetherianRing (A R k) from inferInstance)
  obtain ⟨κ, f, -, hsup, hch⟩ := PIRSerial.P_77_left_of_completeOrthogonalIdempotents he
    (fun i => SerialHelpers.chain_of_cu (he.idem i) (hcu i))
  have := SemiNoetherianRadical.isNoetherianRing_of_chain_decomposition hsemi hsup hch
  exact ⟨fun I => IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)⟩

/-- The generator chosen in the first radical layer generates the radical of
the completion, by closedness of its principal left ideal. -/
theorem exists_generator_completion (h24 : P_24 R) (hb : IsBezout R) :
    ∃ q ∈ J R, J (C R) = Ideal.span {ι R q} := by
  obtain ⟨q, hq, hgen⟩ := exists_truncation_generator h24 hb
  refine ⟨q, hq, le_antisymm ?_ ?_⟩
  · intro x hx
    apply mem_of_forall_eval_mem_map h24 hb (I := Ideal.span {ι R q}) ⟨_, rfl⟩
    rw [radical_completion h24, RingHom.mem_ker, evOne_eq_zero_iff] at hx
    intro n
    rw [Ideal.map_span, Set.image_singleton, ev_ι]
    by_cases hn : 1 ≤ n
    · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ev R n x)
      have ha₁ : π R 1 a = 0 := by
        calc
          _ = transitionRingHom (J R) hn (ev R n x) := by rw [← ha]; rfl
          _ = 0 := (ev_transition hn x).trans hx
      have haJ : a ∈ J R := by
        rw [Ideal.Quotient.eq_zero_iff_mem, smul_top_eq_pow, Submodule.pow_one] at ha₁
        exact ha₁
      rw [← ha, ← hgen n]
      exact Ideal.mem_map_of_mem _ haJ
    · have hzero : n = 0 := by omega
      subst n
      rw [eq_zero_level_zero (J R) (ev R 0 x)]
      exact zero_mem _
  · rw [Ideal.span_singleton_le_iff_mem, radical_completion h24, RingHom.mem_ker,
      evalOneRingHom_ofRingHom, Ideal.Quotient.eq_zero_iff_mem]
    exact hq

/-- The completion map is dense modulo the Jacobson radical. -/
theorem dense_mod_radical (h24 : P_24 R) (x : C R) : ∃ a : R, x - ι R a ∈ J (C R) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalOneRingHom (J R) x)
  refine ⟨a, ?_⟩
  rw [radical_completion h24, RingHom.mem_ker, map_sub, evalOneRingHom_ofRingHom, ha, sub_self]

end DartLean.SemilocalBezoutCompletion
