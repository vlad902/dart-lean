module

public import DartLean.Slop.FPF.SqFreeIdeals
public import DartLean.Slop.FPF.SqFreeIdealMcCoy
public import DartLean.Slop.Annihilators.SquareFreeMcCoy
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Radicals.NITwoPrimal

@[expose] public section

/-! # Nilpotents lie in the left singular ideal

In an NI ring whose square-zero elements lie in `J(R)`, every nilpotent element lies in the left
singular ideal `Z(_R R)`: its left annihilator is essential.

* A maximal independent family `𝒯` of nonzero two-sided square-free ideals has essential sum
  (`exists_sqFree_family`), by `FPFSqFree.isEssential_of_meets`.
* On a square-free two-sided ideal `T`, right multiplication by a nilpotent `c` has essential
  kernel: if it were injective on a nonzero `V ≤ T`, the square-freeness of `T` makes
  `V ∩ f(V)` essential in `f(V)`; pulling back along `f|V` repeatedly produces an essential
  decreasing chain of submodules of `V`, contradicting nilpotence.
* Finite sums of square-free members therefore have essential kernel, hence so does their
  essential supremum `S` and then `R`.

This supplies the `N ⊆ Z` input for the FPF/NI argument; the proof is this project's own.
-/

namespace DartLean.NISemilocalFPF

open FPFSqFree QCTypes

universe u

variable {R : Type u} [Ring R]

/-- If `f` is injective on a nonzero `V ≤ T` and `T` is square free, then `V ∩ f(V)` is
essential in `f(V)`. -/
theorem sqFree_meet_map_essential {T V : Submodule R R} (hT : SqFree T) (hVT : V ≤ T)
    (f : R →ₗ[R] R) (hVTf : V.map f ≤ T) (hf : Set.InjOn f V) :
    IsEssentialIn (V ⊓ V.map f) (V.map f) := by
  refine ⟨inf_le_right, fun K hK hK0 hcon => ?_⟩
  have hdisjV : Disjoint V K := by
    rw [disjoint_iff]
    refine le_bot_iff.mp (le_trans ?_ hcon.le)
    exact le_inf (le_inf inf_le_left (inf_le_right.trans hK)) inf_le_right
  let X : Submodule R R := V ⊓ K.comap f
  have hXmap : X.map f = K := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact hx.2
    · intro k hk
      have hkf : k ∈ V.map f := hK hk
      obtain ⟨v, hv, rfl⟩ := hkf
      exact ⟨v, ⟨hv, hk⟩, rfl⟩
  have hX0 : X ≠ ⊥ := by
    intro hX
    apply hK0
    rw [← hXmap, hX, Submodule.map_bot]
  have hX : X ≤ T := inf_le_left.trans hVT
  have hKT : K ≤ T := hK.trans hVTf
  have hdisj : Disjoint X K := hdisjV.mono_left inf_le_left
  have e : X ≃ₗ[R] K :=
    (equivMapInjOn f (hf.mono inf_le_left)).trans (LinearEquiv.ofEq _ _ hXmap)
  have hbot := hT X K hX hKT hdisj ⟨e⟩
  exact hX0 hbot

/-- On a square-free two-sided ideal, right multiplication by a nilpotent has essential kernel. -/
theorem sqFree_mulRight_nil_essential {T : Submodule R R} (hTTS : TS T) (hT : SqFree T)
    {c : R} (hc : IsNilpotent c) :
    IsEssentialIn (T ⊓ LinearMap.ker (mulR c)) T := by
  classical
  obtain ⟨N, hN⟩ := hc
  refine ⟨inf_le_left, fun V hVT hV0 hcon => ?_⟩
  have hinj : Set.InjOn (mulR c) V := by
    intro x hx y hy hxy
    have hsub : x - y ∈ V := V.sub_mem hx hy
    have hxy' : x * c = y * c := by simpa [mulR] using hxy
    have hzero : (x - y) * c = 0 := by rw [sub_mul, hxy', sub_self]
    have hk : x - y ∈ LinearMap.ker (mulR c) := by
      simp [mulR, hzero]
    have hbot : x - y ∈ (T ⊓ LinearMap.ker (mulR c)) ⊓ V :=
      ⟨⟨hVT hsub, hk⟩, hsub⟩
    rw [hcon, Submodule.mem_bot] at hbot
    exact sub_eq_zero.mp hbot
  let f := mulR c
  have hVTf : V.map f ≤ T := by
    rintro _ ⟨v, hv, rfl⟩
    exact hTTS v (hVT hv) c
  have hmeet := sqFree_meet_map_essential hT hVT f hVTf hinj
  have hstep {U : Submodule R R} (hUV : U ≤ V) (hU : U ≠ ⊥) :
      ∃ w ∈ U, f w ∈ V ∧ f w ≠ 0 := by
    have hmap : U.map f ≠ ⊥ := by
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      intro hz
      have hfw : f w ∈ U.map f := ⟨w, hw, rfl⟩
      rw [hz, Submodule.mem_bot, ← f.map_zero] at hfw
      exact hw0 (hinj (hUV hw) V.zero_mem hfw)
    obtain ⟨y, ⟨hy, ⟨w, hw, rfl⟩⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (hmeet.2 (U.map f) (Submodule.map_mono hUV) hmap)
    exact ⟨w, hw, hy.1, hy0⟩
  have hiter (n : ℕ) : V.map (mulR (c ^ n)) ⊓ V ≠ ⊥ := by
    induction n with
    | zero =>
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
      intro hz
      have hm : x ∈ V.map (mulR (c ^ 0)) ⊓ V := ⟨⟨x, hx, by simp [mulR]⟩, hx⟩
      exact hx0 (show x ∈ (⊥ : Submodule R R) from hz ▸ hm)
    | succ n ih =>
      obtain ⟨_, ⟨⟨x, hx, rfl⟩, _⟩, hy, hy0⟩ := hstep inf_le_right ih
      intro hz
      have hm : f (mulR (c ^ n) x) ∈ V.map (mulR (c ^ (n + 1))) ⊓ V :=
        ⟨⟨x, hx, by simp [f, mulR, pow_succ, mul_assoc]⟩, hy⟩
      exact hy0 (show f (mulR (c ^ n) x) ∈ (⊥ : Submodule R R) from hz ▸ hm)
  apply hiter N
  simp [hN, show mulR (0 : R) = 0 by ext; simp [mulR]]

/-- The maximal independent family of nonzero two-sided square-free ideals has essential sum. -/
theorem exists_sqFree_family (h79 : P_79.left R)
    (hsq : ∀ H : Submodule R R, TS H → H ≠ ⊥ → ∃ T ≤ H, TS T ∧ T ≠ ⊥ ∧ SqFree T) :
    ∃ (𝒯 : Set (Submodule R R)),
      (∀ T ∈ 𝒯, TS T ∧ T ≠ ⊥ ∧ SqFree T) ∧
      sSupIndep 𝒯 ∧ IsEssential (sSup 𝒯) := by
  classical
  set good : Submodule R R → Prop := fun T => TS T ∧ T ≠ ⊥ ∧ SqFree T
  obtain ⟨𝒯, -, h𝒯⟩ := zorn_subset_nonempty
      {𝒯 : Set (Submodule R R) | (∀ T ∈ 𝒯, good T) ∧ sSupIndep 𝒯}
      (fun c hc hchain hne => ⟨⋃₀ c,
        ⟨fun T ⟨𝒯, h𝒯c, hT⟩ => (hc h𝒯c).1 T hT,
          iSupIndep_sUnion_of_directed hchain.directedOn fun 𝒯 h𝒯c => (hc h𝒯c).2⟩,
        fun 𝒯 h𝒯c => Set.subset_sUnion_of_mem h𝒯c⟩)
      ∅ ⟨fun T hT => absurd hT (Set.notMem_empty T), sSupIndep_empty⟩
  obtain ⟨hgood, hind⟩ := h𝒯.1
  refine ⟨𝒯, hgood, hind, ?_⟩
  set S := sSup 𝒯
  have hTS : TS S := TS.sSup fun T hT => (hgood T hT).1
  refine isEssential_of_meets h79 hTS fun J hJ hJ0 hcon => ?_
  obtain ⟨T, hTJ, hT, hT0, hTsq⟩ := hsq J hJ hJ0
  have hdis : Disjoint T S := by
    rw [disjoint_comm, disjoint_iff]
    exact le_bot_iff.mp (hcon ▸ inf_le_inf_left S hTJ)
  have hmem : insert T 𝒯 ⊆ 𝒯 := h𝒯.2
    ⟨fun T' hT' => by
      rcases hT' with rfl | hT'
      · exact ⟨hT, hT0, hTsq⟩
      · exact hgood T' hT',
      sSupIndep_insert hind hdis⟩ (Set.subset_insert T 𝒯)
  exact hT0 (hdis.eq_bot_of_le (le_sSup (hmem (Set.mem_insert T 𝒯))))

/-- Finite sums of family members have essential kernel. -/
theorem finite_sqFree_essential {F : Finset (Submodule R R)}
    {𝒯 : Set (Submodule R R)} (hF : ↑F ⊆ 𝒯)
    (hgood : ∀ T ∈ 𝒯, TS T ∧ T ≠ ⊥ ∧ SqFree T) (hind : sSupIndep 𝒯)
    {c : R} (hc : IsNilpotent c) :
    IsEssentialIn ((⨆ i ∈ F, i) ⊓ LinearMap.ker (mulR c)) (⨆ i ∈ F, i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      have hbot : (⨆ i ∈ (∅ : Finset (Submodule R R)), i) = (⊥ : Submodule R R) := by
        simp
      rw [hbot]
      refine ⟨inf_le_left, fun K hK hK0 h => ?_⟩
      exact hK0 (eq_bot_iff.mpr hK)
  | insert T F hnot ih =>
      have hT𝒯 : T ∈ 𝒯 := hF (Finset.mem_insert_self T F)
      have hFsub : ↑F ⊆ 𝒯 := fun T' hT' => hF (Finset.mem_insert_of_mem hT')
      have hFess := ih hFsub
      have hTTS : TS T := (hgood T hT𝒯).1
      have hTsq : SqFree T := (hgood T hT𝒯).2.2
      have hTess : IsEssentialIn (T ⊓ LinearMap.ker (mulR c)) T :=
        sqFree_mulRight_nil_essential hTTS hTsq hc
      have hdisj : Disjoint T (⨆ i ∈ F, i) := by
        have hle : (⨆ i ∈ F, i) ≤ sSup (𝒯 \ {T}) := by
          refine iSup₂_le fun i hi => le_sSup ?_
          exact ⟨hFsub hi, fun h => hnot ((Set.mem_singleton_iff.mp h) ▸ hi)⟩
        exact (hind hT𝒯).mono_right hle
      have hsupess := hTess.sup_disjoint hFess hdisj
      rw [Finset.iSup_insert]
      have hleker : (T ⊓ LinearMap.ker (mulR c)) ⊔
          ((⨆ i ∈ F, i) ⊓ LinearMap.ker (mulR c)) ≤
          (T ⊔ (⨆ i ∈ F, i)) ⊓ LinearMap.ker (mulR c) := by
        refine sup_le ?_ ?_
        · exact le_inf (inf_le_left.trans le_sup_left) inf_le_right
        · exact le_inf (inf_le_left.trans le_sup_right) inf_le_right
      exact hsupess.mono_left hleker inf_le_left

/-- Every nilpotent element of an NI left FPF ring lies in the left singular ideal. -/
theorem nilpotent_mem_singularIdeal (h33 : P_33 R) (h79 : P_79.left R)
    {c : R} (hc : IsNilpotent c) : c ∈ singularIdeal R := by
  classical
  have hsq : ∀ H : Submodule R R, TS H → H ≠ ⊥ → ∃ T ≤ H, TS T ∧ T ≠ ⊥ ∧ SqFree T :=
    fun H hH hH0 =>
      exists_sqFree_ideal h79 (DartLean.SquareFreeMcCoy.mem_jacobson_of_P_33 h33) hH hH0
  obtain ⟨𝒯, hgood, hind, hSess⟩ := exists_sqFree_family h79 hsq
  let f := mulR c
  set S := sSup 𝒯
  have hSker : IsEssentialIn (S ⊓ LinearMap.ker f) S := by
    refine ⟨inf_le_left, fun K hKS hK0 hcon => ?_⟩
    obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK0
    have hxS : x ∈ S := hKS hxK
    obtain ⟨F, hF, hxF⟩ := Submodule.mem_sSup_iff_exists_finset.mp hxS
    let M : Submodule R R := ⨆ i ∈ F, i
    have hFess : IsEssentialIn (M ⊓ LinearMap.ker f) M :=
      finite_sqFree_essential hF hgood hind hc
    let U : Submodule R R := K ⊓ M
    have hU0 : U ≠ ⊥ := by
      intro hU
      have hxU : x ∈ U := ⟨hxK, hxF⟩
      rw [hU, Submodule.mem_bot] at hxU
      exact hx0 hxU
    have hUle : U ≤ M := inf_le_right
    have hne := hFess.2 U hUle hU0
    obtain ⟨y, ⟨⟨hyM, hyker⟩, hyU⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp hne
    have hyK : y ∈ K := hyU.1
    have hMleS : M ≤ S := iSup₂_le fun i hi => le_sSup (hF hi)
    have hyS : y ∈ S := hMleS hyM
    have hmem : y ∈ (S ⊓ LinearMap.ker f) ⊓ K := ⟨⟨hyS, hyker⟩, hyK⟩
    rw [hcon, Submodule.mem_bot] at hmem
    exact hy0 hmem
  have hkeress : IsEssential (LinearMap.ker f) := by
    have h1 : IsEssentialIn (S ⊓ LinearMap.ker f) ⊤ :=
      hSker.trans (isEssentialIn_top_iff.mpr hSess)
    have h2 : IsEssentialIn (LinearMap.ker f) ⊤ := h1.mono_left inf_le_right le_top
    exact isEssentialIn_top_iff.mp h2
  have hker : LinearMap.ker f = leftAnnihilator ({c} : Set R) := by
    ext x
    simp [f, mulR]
  rw [mem_singularIdeal, ← hker]
  exact hkeress

end DartLean.NISemilocalFPF
