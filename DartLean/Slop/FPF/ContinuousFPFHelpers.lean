module

public import DartLean.Slop.FPF.FPFStronglyRegularTop
public import DartLean.Slop.CSContinuous.QuasiContinuousOrthogonalCorners
public import DartLean.Slop.RingTheorems.T_138

@[expose] public section

universe u

namespace DartLean

/-! # Left continuous left FPF rings are left self-injective

Left-handed throughout: "FPF" is `P_79.left`, "self-injective" is `Module.Injective R R`, `Z` is
the left singular ideal (`l(w)` essential), `J = Ring.jacobson R`, `R̄ = R ⧸ J`.

The proof is `FPFTopSR.injective_of_fpf`, which shows that FPF + `J = Z` + strongly regular top
implies self-injectivity, *localised* at the square-free part of `_R R`.

* `ContinuousFPF.exists_sum_mul_central` — the strongly regular top lemma of
  `FPFTopSR.exists_sum_mul`, cut down by a central idempotent `ε` of a regular ring `S` with
  `ε S` reduced.
* `ContinuousFPF.injective_of_fpf_of_isQC` — left FPF + `_R R` quasi-continuous + `J = Z` +
  `R̄` regular ⟹ left self-injective.  By Mohamed–Müller's decomposition
  (`QCTypes.exists_decomp`; S. H. Mohamed and B. J. Müller, *Continuous and Discrete Modules*,
  LMS Lecture Note Series 147, CUP 1990, Prop. 2.35 / Thm. 2.37) `R = D ⊕ P` with `D = R f`
  square free, `P = R n` quasi-injective and orthogonal to `D`.
  1. `P` is `D`-injective (Mohamed–Müller Prop. 2.10, `relInj_of_isSummand`) and `P`-injective,
     hence `R`-injective (Prop. 1.5), hence injective (Baer).  So the projection `x ↦ x n` extends
     to `π : E → P` on the injective hull `E`, and it suffices to put every `z ∈ ker π` in `R`.
  2. Orthogonality puts the mixed Peirce corners in `J`
     (`QuasiContIC.peirce_mem_jacobson_of_orth`), so `f̄` is central in `R̄`.
  3. Square-freeness of `R f` makes `f̄ R̄ f̄` reduced: for `s ∈ f R f` with `s² ∈ J = Z`, a cyclic
     `X ≤ R f` meeting `l(s)` trivially but killed by `s²` would give `X ≅ X s ≤ l(s) ∩ R f`
     disjoint from `X`; hence `l(s)` is essential and `s ∈ Z = J`.
  4. For `z ∈ ker π`, FPF on `M = R + R z` gives `1 = ∑ gⱼ(mⱼ)` with `dⱼ = gⱼ(1)`, and Claim G:
     `dⱼ c ∈ J` for all `j` forces `c ∈ J`.  The localised top lemma gives
     `q = ∑ dⱼ aⱼ` with `f (1 - q) f ∈ J`, so `f q f` is invertible in `f R f`; scaling,
     `G : M → R f` is the identity on `R f`, and `z - G z` vanishes because `R f` is essential in
     `ker π`.
* `ContinuousFPF.P_80_left_of_P_92_left_of_P_79_left` — the ring statement: left continuity gives
  quasi-continuity (`T_138`), `Z ⊆ J` (C2), `J ⊆ Z` and `R̄` regular (Utumi, Y. Utumi, *On
  continuous rings and self injective rings*, Trans. AMS 118 (1965) 158–173).
-/

namespace ContinuousFPF

open QuasiContIC QCTypes

/-- **Localised strongly regular top lemma.**  In a ring `S` that is von Neumann regular, with a
central idempotent `ε` such that `ε S` is reduced, for any finite family `d` there are `a i` with
`ε * d j * (1 - ∑ i ∈ s, d i * a i) = 0` for all `j ∈ s`. -/
theorem exists_sum_mul_central {S : Type*} [Ring S] {ε : S} (hc : ∀ x, ε * x = x * ε)
    (hreg : ∀ a : S, ∃ b, a * b * a = a)
    (hred : ∀ a : S, ε * a * (ε * a) = 0 → ε * a = 0)
    {ι : Type*} (d : ι → S) (s : Finset ι) :
    ∃ a : ι → S, ∀ j ∈ s, ε * d j * (1 - ∑ i ∈ s, d i * a i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert k s hk ih =>
    obtain ⟨a, ha⟩ := ih
    set q := ∑ i ∈ s, d i * a i with hq
    set x := d k * (1 - q) with hx
    obtain ⟨b, hb⟩ := hreg (ε * x)
    set e := x * ε * b with he
    refine ⟨fun i => if i = k then (1 - q) * ε * b else a i - a i * e, ?_⟩
    have hsum : ∑ i ∈ insert k s, d i * (if i = k then (1 - q) * ε * b else a i - a i * e) =
        e + q - q * e := by
      rw [Finset.sum_insert hk]
      simp only [↓reduceIte]
      have : ∑ i ∈ s, d i * (if i = k then (1 - q) * ε * b else a i - a i * e) =
          ∑ i ∈ s, (d i * a i - d i * a i * e) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≠ k := fun h => hk (h ▸ hi)
        simp only [hik, ↓reduceIte, mul_sub, mul_assoc]
      rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hq, he, hx]
      noncomm_ring
    have h1 : 1 - (e + q - q * e) = (1 - q) * (1 - e) := by noncomm_ring
    intro j hj
    rw [hsum, h1, ← mul_assoc]
    by_cases hjk : j = k
    · subst hjk
      set w := 1 - ε * x * b with hw
      have hwy : w * (ε * x) = 0 := by rw [hw, sub_mul, one_mul, hb, sub_self]
      have hkey : ε * d j * (1 - q) * (1 - e) = ε * (x * w) := by
        calc ε * d j * (1 - q) * (1 - e) = ε * x * (1 - x * ε * b) := by
              rw [he, hx]; noncomm_ring
          _ = ε * x * (1 - ε * x * b) := by rw [← hc x]
          _ = ε * (x * w) := by rw [hw]; noncomm_ring
      rw [hkey]
      refine hred _ ?_
      calc ε * (x * w) * (ε * (x * w)) = ε * x * (w * (ε * x)) * w := by noncomm_ring
        _ = 0 := by rw [hwy, mul_zero, zero_mul]
    · rw [ha j ((Finset.mem_insert.mp hj).resolve_left hjk), zero_mul]

variable {R : Type u} [Ring R]

/-- A left FPF ring whose left regular module is
quasi-continuous, with `J = Z(_R R)` and `R ⧸ J` von Neumann regular, is left self-injective. -/
theorem injective_of_fpf_of_isQC (hfpf : P_79.left R) (hQC : IsQC R R)
    (hZJ : ∀ w : R, IsEssential (leftAnnihilator {w}) → w ∈ Ring.jacobson R)
    (hJZ : ∀ c ∈ Ring.jacobson R, IsEssential (leftAnnihilator {c}))
    (hreg : ∀ a : R, ∃ b, a - a * b * a ∈ Ring.jacobson R) :
    Module.Injective R R := by
  classical
  set J := Ring.jacobson R with hJdef
  /- The square-free / quasi-injective decomposition `R = R f ⊕ R n`. -/
  obtain ⟨D, P, hd⟩ := exists_decomp hQC
  have h1 : (1 : R) ∈ D ⊔ P := by rw [hd.compl.sup_eq_top]; trivial
  obtain ⟨f, hfD, n, hnP, hfn⟩ := Submodule.mem_sup.mp h1
  have hn : n = 1 - f := eq_sub_of_add_eq' hfn
  have hsplit : ∀ x : R, x = x * f + x * n := fun x => by rw [← mul_add, hfn, mul_one]
  have memD : ∀ x : R, x ∈ D ↔ x * n = 0 := by
    intro x
    constructor
    · intro hx
      have hxn : x * n ∈ D ⊓ P := by
        refine ⟨?_, by simpa [smul_eq_mul] using P.smul_mem x hnP⟩
        have : x * n = x - x * f := by rw [hn]; noncomm_ring
        rw [this]; exact D.sub_mem hx (by simpa [smul_eq_mul] using D.smul_mem x hfD)
      rwa [hd.compl.inf_eq_bot, Submodule.mem_bot] at hxn
    · intro hx
      rw [hsplit x, hx, add_zero]
      simpa [smul_eq_mul] using D.smul_mem x hfD
  have memP : ∀ x : R, x ∈ P ↔ x * f = 0 := by
    intro x
    constructor
    · intro hx
      have hxf : x * f ∈ D ⊓ P := by
        refine ⟨by simpa [smul_eq_mul] using D.smul_mem x hfD, ?_⟩
        have : x * f = x - x * n := by rw [hn]; noncomm_ring
        rw [this]; exact P.sub_mem hx (by simpa [smul_eq_mul] using P.smul_mem x hnP)
      rwa [hd.compl.inf_eq_bot, Submodule.mem_bot] at hxf
    · intro hx
      rw [hsplit x, hx, zero_add]
      simpa [smul_eq_mul] using P.smul_mem x hnP
  have hfn0 : f * n = 0 := (memD f).mp hfD
  have hnf0 : n * f = 0 := (memP n).mp hnP
  have hf : IsIdempotentElem f := by
    have : f * (1 - f) = 0 := hn ▸ hfn0
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  have hDspan : D = Ideal.span {f} := by
    ext x
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hf, memD, hn, mul_sub, mul_one, sub_eq_zero,
      eq_comm]
  have hPspan : P = Ideal.span {1 - f} := by
    ext x
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hf.one_sub, memP, mul_sub, mul_one,
      sub_eq_self]
  have horth : Orth (Ideal.span {f}) (Ideal.span {1 - f}) := hDspan ▸ hPspan ▸ hd.orth
  /- `f̄` is central in `R ⧸ J`. -/
  have hcent : ∀ x : R, f * x - x * f ∈ J := by
    intro x
    have hlow := peirce_mem_jacobson_of_orth hQC hf horth x
    have hup := peirce_mem_jacobson_of_orth hQC hf.one_sub
      (by simpa using orth_symm horth) x
    rw [sub_sub_cancel] at hup
    have : f * x - x * f = f * x * (1 - f) - (1 - f) * x * f := by noncomm_ring
    rw [this]
    exact J.sub_mem hup hlow
  /- `f̄ (R ⧸ J) f̄` is reduced (square-freeness of `R f`). -/
  have hred : ∀ a : R, f * a * f * (f * a * f) ∈ J → f * a * f ∈ J := by
    intro a hss
    set s := f * a * f with hsdef
    have hfs : f * s = s := by rw [hsdef, ← mul_assoc, ← mul_assoc, hf.eq]
    have hsf : s * f = s := by rw [hsdef, mul_assoc, hf.eq]
    have hsn : s * n = 0 := by rw [← hsf, mul_assoc, hfn0, mul_zero]
    refine hZJ _ (isEssential_of_forall_exists_mul fun x hx0 => ?_)
    by_cases hxf : x * f = 0
    · refine ⟨1, by rwa [one_mul], ?_⟩
      rw [mem_leftAnnihilator_singleton, one_mul, ← hfs, ← mul_assoc, hxf, zero_mul]
    obtain ⟨y, hy⟩ : ∃ y, y = x * f := ⟨_, rfl⟩
    rw [← hy] at hxf
    suffices hex : ∃ r : R, r * y ≠ 0 ∧ r * y * s = 0 by
      obtain ⟨r, hr0, hrs⟩ := hex
      refine ⟨r, fun h => hr0 ?_, ?_⟩
      · rw [hy, ← mul_assoc, h, zero_mul]
      · rw [mem_leftAnnihilator_singleton, ← hfs, ← mul_assoc, mul_assoc r x f, ← hy, hrs]
    by_contra hno
    push Not at hno
    obtain ⟨t, ht0, htmem⟩ := exists_smul_mem_of_isEssentialIn
      (isEssentialIn_top_iff.mpr (hJZ _ hss)) Submodule.mem_top hxf
    rw [smul_eq_mul] at ht0 htmem
    obtain ⟨y', hy'⟩ : ∃ y', y' = t * y := ⟨_, rfl⟩
    rw [← hy'] at ht0 htmem
    have hy'ss : y' * (s * s) = 0 := mem_leftAnnihilator_singleton.mp htmem
    have key0 : ∀ r : R, r * y' * s = 0 → r * y' = 0 := by
      intro r hr
      by_contra hne
      rw [hy', ← mul_assoc] at hne
      rw [hy', ← mul_assoc r t y] at hr
      exact hno _ hne hr
    let X : Submodule R R := Ideal.span {y'}
    have memX : ∀ u, u ∈ X ↔ ∃ r, r * y' = u := fun u => Ideal.mem_span_singleton'
    let ρ : R →ₗ[R] R := LinearMap.mulRight R s
    have hinj : Set.InjOn ρ X := by
      intro u hu v hv huv
      have huv' : (u - v) * s = 0 := by
        rw [sub_mul]; exact sub_eq_zero.mpr huv
      obtain ⟨r, hr⟩ := (memX _).mp (X.sub_mem hu hv)
      rw [← hr] at huv'
      exact sub_eq_zero.mp (hr ▸ key0 r huv')
    have hXD : X ≤ D := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change y' ∈ D
      rw [memD, hy', hy, mul_assoc, mul_assoc, hfn0, mul_zero, mul_zero]
    have hYD : X.map ρ ≤ D := by
      rintro _ ⟨u, -, rfl⟩
      change u * s ∈ D
      rw [memD, mul_assoc, hsn, mul_zero]
    have hdisj : Disjoint X (X.map ρ) := by
      rw [Submodule.disjoint_def]
      rintro u hu ⟨v, hv, rfl⟩
      change v * s = 0
      obtain ⟨r, rfl⟩ := (memX _).mp hv
      obtain ⟨r', hr'⟩ := (memX _).mp hu
      change r' * y' = r * y' * s at hr'
      have h0 : r' * y' * s = 0 := by
        calc r' * y' * s = r * (y' * (s * s)) := by rw [hr']; noncomm_ring
          _ = 0 := by rw [hy'ss, mul_zero]
      rw [← hr']
      exact key0 r' h0
    have hX0 := hd.sqFree X (X.map ρ) hXD hYD hdisj ⟨equivMapOfInjOn ρ hinj⟩
    have : y' ∈ X := Ideal.mem_span_singleton_self y'
    rw [hX0, Submodule.mem_bot] at this
    exact ht0 this
  /- `P` is injective (Baer), so `x ↦ x n` extends to the injective hull. -/
  have hBaer : Module.Baer R P := by
    have hrel : RelInj (D ⊔ P) P :=
      RelInj.sup_left (relInj_of_isSummand hQC ⟨D, hd.compl.symm⟩ hd.compl.disjoint) hd.qi
        hd.compl.disjoint
    rw [hd.compl.sup_eq_top] at hrel
    intro I g
    obtain ⟨g', hg'⟩ := hrel I le_top g
    exact ⟨g' ∘ₗ Submodule.topEquiv.symm.toLinearMap, fun x mem => hg' ⟨x, mem⟩⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  let ρn : R →ₗ[R] P := LinearMap.codRestrict P (LinearMap.mulRight R n) fun x => by
    rw [memP]; change x * n * f = 0; rw [mul_assoc, hnf0, mul_zero]
  obtain ⟨π0, hπ0⟩ := hBaer.extension_property ι hι.injective_map ρn
  let π : E →ₗ[R] R := P.subtype ∘ₗ π0
  have hπι : ∀ x, π (ι x) = x * n := fun x => by
    change ((π0 (ι x) : P) : R) = x * n
    rw [show π0 (ι x) = ρn x from LinearMap.congr_fun hπ0 x]
    rfl
  have hπf : ∀ y, π y * f = 0 := fun y => (memP _).mp (π0 y).property
  have hιr : ∀ r : R, ι r = r • ι 1 := fun r => by rw [← map_smul, smul_eq_mul, mul_one]
  /- Main claim: the kernel of `π` lies in `R`. -/
  have hker : ∀ z, π z = 0 → z ∈ LinearMap.range ι := by
    intro z hπz
    set M : Submodule R E := Submodule.span R {ι 1, z} with hMdef
    have h1M : ι 1 ∈ M := Submodule.subset_span (by simp)
    have hzM : z ∈ M := Submodule.subset_span (by simp)
    have hιM : ∀ r : R, ι r ∈ M := fun r => by rw [hιr]; exact M.smul_mem r h1M
    have : Module.Finite R M :=
      ⟨(Submodule.fg_top M).mpr (Submodule.fg_span (Set.toFinite _))⟩
    have : FaithfulSMul R M := ⟨fun {r₁ r₂} h => by
      have h' := congrArg Subtype.val (h ⟨ι 1, h1M⟩)
      simp only [Submodule.coe_smul] at h'
      rw [← hιr, ← hιr] at h'
      exact hι.injective_map h'⟩
    obtain ⟨N, F, hF⟩ := hfpf M inferInstance inferInstance
    obtain ⟨v, hv⟩ := hF 1
    let g : Fin N → (M →ₗ[R] R) := fun j => F ∘ₗ LinearMap.single R (fun _ => M) j
    have hfv : (1 : R) = ∑ j, g j (v j) := by
      rw [← hv]
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      rfl
    choose r s hrs using fun j => Submodule.mem_span_pair.mp (v j).property
    set d : Fin N → R := fun j => g j ⟨ι 1, h1M⟩ with hd'
    have hgι : ∀ j a, g j ⟨ι a, hιM a⟩ = a * d j := fun j a => by
      have : (⟨ι a, hιM a⟩ : M) = a • ⟨ι 1, h1M⟩ := Subtype.ext (hιr a)
      rw [this, map_smul, smul_eq_mul]
    have hv' : ∀ j, v j = r j • (⟨ι 1, h1M⟩ : M) + s j • (⟨z, hzM⟩ : M) := fun j =>
      Subtype.ext (by simp [hrs j])
    -- Claim G: `d j c ∈ J` for all `j` forces `c ∈ J`.
    have claimG : ∀ c : R, (∀ j, d j * c ∈ J) → c ∈ J := by
      intro c hc
      have hgz : ∀ j, g j ⟨z, hzM⟩ * c ∈ J := by
        intro j
        refine hZJ _ ?_
        set A := leftAnnihilator ({d j * c} : Set R)
        have hA : IsEssential (Submodule.map ι A) :=
          FPFTopSR.isEssential_map hι.injective_map hι.essential_range (hJZ _ (hc j))
        refine IsEssential.mono ?_ (essential_comap (LinearMap.toSpanSingleton R E z) hA)
        intro t ht
        obtain ⟨a', ha'A, ha'⟩ := ht
        simp only [LinearMap.toSpanSingleton_apply] at ha'
        rw [mem_leftAnnihilator_singleton]
        have htz : t • (⟨z, hzM⟩ : M) = ⟨ι a', hιM a'⟩ := Subtype.ext (by simp [ha'])
        have hts : t * g j ⟨z, hzM⟩ = g j (t • ⟨z, hzM⟩) := by rw [map_smul, smul_eq_mul]
        rw [← mul_assoc, hts, htz, hgι, mul_assoc]
        exact mem_leftAnnihilator_singleton.mp ha'A
      have hcexp : c = ∑ j, (r j * (d j * c) + s j * (g j ⟨z, hzM⟩ * c)) := by
        conv_lhs => rw [← one_mul c, hfv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hv' j, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        simp only [hd']
        noncomm_ring
      rw [hcexp]
      exact Ideal.sum_mem _ fun j _ =>
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hc j)) (Ideal.mul_mem_left _ _ (hgz j))
    -- the localised top lemma, in `R ⧸ J`
    let mk := Ideal.Quotient.mk J
    have hmk0 : ∀ x : R, mk x = 0 ↔ x ∈ J := fun x => Ideal.Quotient.eq_zero_iff_mem
    have hcS : ∀ x : R ⧸ J, mk f * x = x * mk f := by
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, hmk0]
      exact hcent x
    have hfS : mk f * mk f = mk f := by rw [← map_mul, hf.eq]
    have hregS : ∀ a : R ⧸ J, ∃ b, a * b * a = a := by
      intro a
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, hb⟩ := hreg a
      refine ⟨mk b, ?_⟩
      rw [← map_mul, ← map_mul, eq_comm, ← sub_eq_zero, ← map_sub, hmk0]
      exact hb
    have hcorner : ∀ a : R ⧸ J, mk f * a = mk f * a * mk f := fun a => by
      rw [mul_assoc, ← hcS a, ← mul_assoc, hfS]
    have hredS : ∀ a : R ⧸ J, mk f * a * (mk f * a) = 0 → mk f * a = 0 := by
      intro a ha
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      change mk f * mk a * (mk f * mk a) = 0 at ha
      have h2 : mk (f * a * f * (f * a * f)) = 0 := by
        simp only [map_mul]
        calc mk f * mk a * mk f * (mk f * mk a * mk f)
            = mk f * mk a * (mk f * mk f) * mk a * mk f := by noncomm_ring
          _ = mk f * mk a * (mk f * mk a) * mk f := by rw [hfS]; noncomm_ring
          _ = 0 := by rw [ha, zero_mul]
      rw [hcorner, ← map_mul, ← map_mul]
      exact (hmk0 _).mpr (hred a ((hmk0 _).mp h2))
    obtain ⟨aS, haS⟩ := exists_sum_mul_central hcS hregS hredS (fun j => mk (d j)) Finset.univ
    choose a ha using fun i => Ideal.Quotient.mk_surjective (aS i)
    set q := ∑ i, d i * a i with hq
    have hqS : mk q = ∑ i, mk (d i) * aS i := by
      rw [hq, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← ha i]
    have hc : f * (1 - q) * f ∈ J := by
      refine claimG _ fun j => (hmk0 _).mp ?_
      have h := haS j (Finset.mem_univ j)
      rw [← hqS] at h
      calc mk (d j * (f * (1 - q) * f)) = mk (d j) * (mk f * (1 - mk q) * mk f) := by
            rw [map_mul, map_mul, map_mul, map_sub, map_one]
        _ = mk (d j) * mk f * ((1 - mk q) * mk f) := by noncomm_ring
        _ = mk f * mk (d j) * ((1 - mk q) * mk f) := by rw [hcS (mk (d j))]
        _ = 0 := by rw [← mul_assoc, h, zero_mul]
    set u := f * q * f with hu
    have hfu : f - u ∈ J := by
      have : f * (1 - q) * f = f - u := by rw [hu, mul_sub, mul_one, sub_mul, hf.eq]
      rwa [this] at hc
    obtain ⟨U, hU⟩ := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hfu
    set w := ((U⁻¹ : Rˣ) : R) with hw
    have huw : u * w = f := by
      have hfu' : f * (1 - (f - u)) = u := by
        rw [mul_sub, mul_one, mul_sub, hf.eq, hu, ← mul_assoc, ← mul_assoc, hf.eq]; abel
      rw [← hfu', mul_assoc, ← hU, hw, Units.mul_inv, mul_one]
    let G : M →ₗ[R] R :=
      LinearMap.mulRight R (f * w * f) ∘ₗ ∑ i, (LinearMap.mulRight R (a i)) ∘ₗ g i
    have hGapp : ∀ m, G m = (∑ i, g i m * a i) * (f * w * f) := fun m => by
      simp [G, Finset.sum_mul, mul_assoc]
    have hGf : ∀ m, G m * f = G m := fun m => by
      rw [hGapp, mul_assoc, mul_assoc, hf.eq]
    have hGι : ∀ x : R, x * f = x → G ⟨ι x, hιM x⟩ = x := fun x hx => by
      rw [hGapp]
      simp only [hgι]
      have : ∑ i, x * d i * a i = x * q := by
        rw [hq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
      rw [this, ← hx]
      calc x * f * q * (f * w * f) = x * u * w * f := by rw [hu]; noncomm_ring
        _ = x * f := by rw [mul_assoc x u w, huw, mul_assoc, hf.eq]
    refine ⟨G ⟨z, hzM⟩, ?_⟩
    by_contra hne
    have hm0 : z - ι (G ⟨z, hzM⟩) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    obtain ⟨t, ht0, htm⟩ := exists_smul_mem_of_isEssentialIn
      (isEssentialIn_top_iff.mpr hι.essential_range) Submodule.mem_top hm0
    obtain ⟨x, hx⟩ := htm
    have hxn : x * n = 0 := by
      rw [← hπι, hx, map_smul, map_sub, hπz, hπι, zero_sub, smul_neg, neg_eq_zero, smul_eq_mul]
      rw [hn, ← hGf, mul_assoc, mul_sub, mul_one, hf.eq, sub_self, mul_zero, mul_zero]
    have hxf : x * f = x := by
      have := hsplit x
      rw [hxn, add_zero] at this
      exact this.symm
    have hmem : (⟨ι x, hιM x⟩ : M) = t • ((⟨z, hzM⟩ : M) - ⟨ι (G ⟨z, hzM⟩), hιM _⟩) :=
      Subtype.ext (by simp [hx])
    have h1 := hGι x hxf
    rw [hmem, map_smul, map_sub, hGι _ (hGf _), sub_self, smul_zero] at h1
    exact ht0 (by rw [← hx, ← h1, map_zero])
  /- Conclusion: `ι` is onto. -/
  suffices hsurj : Function.Surjective ι from
    injective_of_linearEquiv (LinearEquiv.ofBijective ι ⟨hι.injective_map, hsurj⟩).symm
      hι.injective_module
  intro z
  have hz' : π (z - ι (π z)) = 0 := by
    rw [map_sub, hπι]
    have : π z * n = π z := by rw [hn, mul_sub, mul_one, hπf, sub_zero]
    rw [this, sub_self]
  obtain ⟨y, hy⟩ := hker _ hz'
  exact ⟨y + π z, by rw [map_add, hy, sub_add_cancel]⟩

/-- **Left continuous ∧ left FPF ⟹ left self-injective.** -/
theorem P_80_left_of_P_92_left_of_P_79_left {R : Type u} [Ring R] (hc : P_92.left R)
    (hfpf : P_79.left R) : P_80.left R := by
  obtain ⟨hcs, hC2⟩ := (p92_left_iff R).mp hc
  refine injective_of_fpf_of_isQC hfpf (isQC_of_P_109 (T_138 hc))
    (fun w hw => mem_jacobson_of_isEssential_leftAnnihilator_of_isC2 hC2 hw)
    (fun c hc' => isEssential_leftAnnihilator_of_mem_jacobson_of_p92 hc hc') (fun a => ?_)
  obtain ⟨e, -, hemem, hsmall⟩ := isSemiregularRing_of_isCSRing_of_isC2 hcs hC2 a
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hemem
  rw [smul_eq_mul] at hb
  refine ⟨b, ?_⟩
  have : a - a * b * a = a * (1 - e) := by rw [← hb]; noncomm_ring
  rw [this]
  exact hsmall

end ContinuousFPF

end DartLean
