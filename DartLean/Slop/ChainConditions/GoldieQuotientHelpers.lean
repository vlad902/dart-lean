module

public import DartLean.Slop.ChainConditions.GoldieSemiprime
public import DartLean.Slop.Divisibility.BezoutGoldieOreHelpers

@[expose] public section

/-! # Left Goldie quotients and Dedekind finite quotient rings

Two general facts about left Goldie rings and their quotient rings.

* `GoldieQuotientHelpers.P_86_left_quotient_of_leftAnnihilator` — if `R` is **left Goldie** and the
  two-sided ideal `I` is the left annihilator of a **single element** `w` (`x w = 0 ↔ x ∈ I`), then
  `R ⧸ I` is again left Goldie.  Indeed `x ↦ x w` embeds `R ⧸ I` in `R` as a left `R`-module (so
  independent left ideals of `R ⧸ I` give independent left ideals `{a w | ā ∈ L}` of `R`), and the
  preimage of the left annihilator in `R ⧸ I` of `X` is the left annihilator in `R` of
  `{y w | ȳ ∈ X}`.  (Over a right Bézout ring a left annihilator of finitely many elements is
  already that of one element: `l(w₁, …, wₙ) = l(w₁ R + ⋯ + wₙ R)`.)
* `GoldieQuotientHelpers.P_85_left_oreLocalization` — finite left uniform dimension passes to any
  Ore localization at the regular elements (contract independent left ideals along `R → Q`).
  Hence (`isDedekindFiniteMonoid_oreLocalization_of_P_85_left`,
  `isDedekindFiniteMonoid_rightQuotient_of_P_85_right`) the classical left (right) quotient ring
  of a ring with finite left (right) uniform dimension is **Dedekind finite**, with no Goldie or
  semiprime hypothesis.
-/

universe u

open OreLocalization MulOpposite

namespace DartLean

namespace GoldieQuotientHelpers

variable {R : Type u} [Ring R]

/-! ## Quotients by a left annihilator -/

/-- **Quotient by the left annihilator of one element.**  If `R` is left Goldie and the two-sided
ideal `I` is the left annihilator of a single element `w`, then `R ⧸ I` is left Goldie. -/
theorem P_86_left_quotient_of_leftAnnihilator (hg : P_86.left R) (I : TwoSidedIdeal R) {w : R}
    (hw : ∀ x, x * w = 0 ↔ x ∈ I) : P_86.left (R ⧸ I.asIdeal) := by
  set π : R →+* R ⧸ I.asIdeal := Ideal.Quotient.mk I.asIdeal with hπ
  have hπ0 : ∀ x : R, π x = 0 ↔ x * w = 0 := fun x => by
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal, hw]
  have hπsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  refine ⟨?_, ?_⟩
  · -- finite left uniform dimension
    rintro ⟨f, hne, hind⟩
    apply hg.1
    let g : ℕ → Submodule R R := fun n =>
      Submodule.map (LinearMap.mulRight R w) (Ideal.comap π (f n))
    refine ⟨g, fun n hn => hne n ?_, fun i => ?_⟩
    · rw [Submodule.eq_bot_iff]
      intro y hy
      obtain ⟨a, rfl⟩ := hπsurj y
      have : a * w ∈ g n := Submodule.mem_map_of_mem (f := LinearMap.mulRight R w)
        (show a ∈ Ideal.comap π (f n) from hy)
      rw [hn, Submodule.mem_bot] at this
      exact (hπ0 a).mpr this
    · rw [Submodule.disjoint_def]
      intro x hxi hxs
      obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hxi
      have hle : (⨆ j, ⨆ (_ : j ≠ i), g j) ≤
          Submodule.map (LinearMap.mulRight R w) (Ideal.comap π (⨆ j, ⨆ (_ : j ≠ i), f j)) :=
        iSup_le fun j => iSup_le fun hj => Submodule.map_mono (Ideal.comap_mono
          (le_iSup_of_le j (le_iSup_of_le hj le_rfl)))
      obtain ⟨b, hb, hab⟩ := Submodule.mem_map.mp (hle hxs)
      simp only [LinearMap.mulRight_apply] at hab ⊢
      have hπab : π a = π b := by
        rw [← sub_eq_zero, ← map_sub, hπ0, sub_mul, hab, sub_self]
      have h0 : π a ∈ f i ⊓ ⨆ j, ⨆ (_ : j ≠ i), f j :=
        ⟨ha, by rw [hπab]; exact hb⟩
      rw [(hind i).eq_bot, Submodule.mem_bot] at h0
      exact (hπ0 a).mp h0
  · -- ACC on left annihilators: pull back along `π`
    let F : {J : Ideal (R ⧸ I.asIdeal) // ∃ X : Set (R ⧸ I.asIdeal), J = leftAnnihilator X} →
        {J : Ideal R // ∃ X : Set R, J = leftAnnihilator X} := fun J =>
      ⟨Ideal.comap π J.val, by
        obtain ⟨X, hX⟩ := J.property
        refine ⟨{z | ∃ y, π y ∈ X ∧ z = y * w}, ?_⟩
        ext a
        simp only [Ideal.mem_comap, hX, mem_leftAnnihilator, Set.mem_ofPred_eq]
        constructor
        · rintro h z ⟨y, hy, rfl⟩
          rw [← mul_assoc, ← hπ0, map_mul]
          exact h _ hy
        · intro h x hx
          obtain ⟨y, rfl⟩ := hπsurj x
          rw [← map_mul, hπ0, mul_assoc]
          exact h _ ⟨y, hx, rfl⟩⟩
    have hF : StrictMono F := by
      intro J K hJK
      change Ideal.comap π J.val < Ideal.comap π K.val
      have hJK' : J.val < K.val := hJK
      exact lt_of_le_of_ne (Ideal.comap_mono hJK'.le) fun h =>
        hJK'.ne ((Ideal.comap_injective_of_surjective π hπsurj) h)
    have := hg.2
    exact hF.wellFoundedGT

/-! ## Finite uniform dimension and Dedekind finiteness of quotient rings -/

section Ore

variable [OreSet (nonZeroDivisors R)]

/-- Finite left uniform dimension passes to the Ore localization at the regular elements. -/
theorem P_85_left_oreLocalization (h : P_85.left R) :
    P_85.left (OreLocalization (nonZeroDivisors R) R) := by
  set ι := (GoldieQuotient.ι : R →+* OreLocalization (nonZeroDivisors R) R)
  rintro ⟨f, hne, hind⟩
  apply h
  refine ⟨fun n => Ideal.comap ι (f n), fun n hn => hne n ?_, fun i => ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨r, s, hrs⟩ := GoldieQuotient.exists_mul_eq q
    have hr : r ∈ Ideal.comap ι (f n) := by
      rw [Ideal.mem_comap, ← hrs]
      exact Ideal.mul_mem_left _ _ hq
    change Ideal.comap ι (f n) = ⊥ at hn
    rw [hn, Submodule.mem_bot] at hr
    rw [hr, map_zero] at hrs
    exact (GoldieQuotient.isUnit_ι s).mul_right_eq_zero.mp hrs
  · rw [Submodule.disjoint_def]
    intro x hxi hxs
    have hle : (⨆ j, ⨆ (_ : j ≠ i), Ideal.comap ι (f j)) ≤
        Ideal.comap ι (⨆ j, ⨆ (_ : j ≠ i), f j) :=
      iSup_le fun j => iSup_le fun hj => Ideal.comap_mono
        (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
    have h0 : ι x ∈ f i ⊓ ⨆ j, ⨆ (_ : j ≠ i), f j := ⟨hxi, hle hxs⟩
    rw [(hind i).eq_bot, Submodule.mem_bot] at h0
    exact GoldieQuotient.ι_injective (by rw [h0, map_zero])

/-- The classical left quotient ring of a ring with **finite left uniform dimension** is
Dedekind finite (no Goldie or semiprime hypothesis). -/
theorem isDedekindFiniteMonoid_oreLocalization_of_P_85_left (h : P_85.left R) :
    IsDedekindFiniteMonoid (OreLocalization (nonZeroDivisors R) R) :=
  BezoutGoldieOre.isDedekindFiniteMonoid_of_P_85_left (P_85_left_oreLocalization h)

end Ore

/-- The classical right quotient ring of a ring with **finite right uniform dimension** is
Dedekind finite (no Goldie or semiprime hypothesis). -/
theorem isDedekindFiniteMonoid_rightQuotient_of_P_85_right [OreSet (nonZeroDivisors Rᵐᵒᵖ)]
    (h : P_85.right R) : IsDedekindFiniteMonoid (GoldieSemiprime.RightQuotient R) :=
  have := isDedekindFiniteMonoid_oreLocalization_of_P_85_left (R := Rᵐᵒᵖ) h
  inferInstance

/-! ## Injective endomorphisms of modules over a semiprime left Goldie quotient -/

section CoHopfian

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- An injective endomorphism of a module of finite uniform dimension has **essential** range. -/
theorem isEssential_range_of_injective (hdim : HasFiniteUniformDimension R M) {f : M →ₗ[R] M}
    (hf : Function.Injective f) : IsEssential (LinearMap.range f) := by
  intro L hL hcon
  have key : ∀ n : ℕ, HasIndepChain n (⊤ : Submodule R M) := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih =>
        refine ⟨L, LinearMap.range f, hL, le_top, le_top, disjoint_iff.mpr ?_, ?_⟩
        · rw [inf_comm]; exact hcon
        · have hmap := ih.map hf
          rwa [Submodule.map_top] at hmap
  exact udim_ne_top hdim (udim_eq_top_of_forall_hasIndepChain key)

/-- **Co-Hopfian lemma.**  Let `I` be a two-sided ideal with `R ⧸ I` semiprime left Goldie, and `M`
an `R`-module of finite uniform dimension killed by `I`, on which every element regular modulo `I`
acts bijectively.  Then every injective endomorphism of `M` is surjective.

(`f(M)` is essential, so for `m ∈ M` the left ideal `{a | a m ∈ f(M)}` is essential modulo `I`
and contains an element `c` regular modulo `I` (Goldie); then `c m = f m'` and `m' = c m''` give
`m = f m''`.) -/
theorem surjective_of_injective (I : TwoSidedIdeal R) (h11 : P_11 (R ⧸ I.asIdeal))
    (h86 : P_86.left (R ⧸ I.asIdeal)) (hdim : HasFiniteUniformDimension R M)
    (hI : ∀ p ∈ I, ∀ m : M, p • m = 0)
    (hreg : ∀ c : R, Ideal.Quotient.mk I.asIdeal c ∈ nonZeroDivisors (R ⧸ I.asIdeal) →
      Function.Injective (fun m : M => c • m) ∧ Function.Surjective (fun m : M => c • m))
    {f : M →ₗ[R] M} (hf : Function.Injective f) : Function.Surjective f := by
  set π : R →+* R ⧸ I.asIdeal := Ideal.Quotient.mk I.asIdeal with hπ
  have hπsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hπ0 : ∀ x : R, π x = 0 ↔ x ∈ I := fun x => by
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  have hess := isEssential_range_of_injective hdim hf
  have hns := Goldie.isLeftNonsingular_of_semiprime h11 h86.2
  intro m
  let L : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R M m) (LinearMap.range f)
  have hL : IsEssential (Ideal.map π L) := by
    intro K hK hcon
    obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨k, rfl⟩ := hπsurj k
    by_cases hall : ∀ a : R, π a ∈ K → a • m = 0
    · have : π k ∈ Ideal.map π L ⊓ K := ⟨Ideal.mem_map_of_mem π (show k • m ∈ _ from
        hall k hkK ▸ (LinearMap.range f).zero_mem), hkK⟩
      rw [hcon, Submodule.mem_bot] at this
      exact hk0 this
    · push Not at hall
      obtain ⟨a, haK, ham⟩ := hall
      let K' : Submodule R M := Submodule.map (LinearMap.toSpanSingleton R M m) (Ideal.comap π K)
      have hK' : K' ≠ ⊥ := fun h => ham (by
        have : a • m ∈ K' := Submodule.mem_map_of_mem (f := LinearMap.toSpanSingleton R M m)
          (show a ∈ Ideal.comap π K from haK)
        rwa [h, Submodule.mem_bot] at this)
      obtain ⟨y, ⟨hyf, hyK⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess K' hK')
      obtain ⟨b, hbK, rfl⟩ := Submodule.mem_map.mp hyK
      have hb : π b ∈ Ideal.map π L ⊓ K := ⟨Ideal.mem_map_of_mem π hyf, hbK⟩
      rw [hcon, Submodule.mem_bot, hπ0] at hb
      exact hy0 (hI b hb m)
  obtain ⟨c', hc'L, hc'reg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential h11 hns h86.1 hL
  rw [Ideal.mem_map_iff_of_surjective π hπsurj] at hc'L
  obtain ⟨c, hcL, rfl⟩ := hc'L
  obtain ⟨hinj, hsurj⟩ := hreg c hc'reg
  obtain ⟨m', hm'⟩ := hcL
  obtain ⟨m'', rfl⟩ := hsurj m'
  refine ⟨m'', hinj ?_⟩
  change c • f m'' = c • m
  rw [← map_smul, hm']
  rfl

end CoHopfian

end GoldieQuotientHelpers

end DartLean
