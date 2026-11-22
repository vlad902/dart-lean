module

public import DartLean.Slop.Injectivity.PInjectiveArtinian
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

/-! # Faith's theorem 7.10: commutative ACC⊥ ring with f.g. essential socle is Artinian

C. Faith, *Rings and Things and a Fine Array of Twentieth Century Associative Algebra*, AMS
(1999), Theorem 7.10 (Faith [91A]), p. 140.  Used by `T_100128` and `T_100132`.

* `isArtinianRing_of_leftAnn_filtration` (noncommutative, left-handed): if `I^N = 0`, every
  `l(Iⁱ)` is the left annihilator of a *finite* subset of `Iⁱ`, and `l(I)` is an Artinian left
  module, then `R` is left Artinian (`y ↦ (y b)_{b ∈ F}` embeds `l(I^{i+1}) / l(Iⁱ)` in `l(I)^F`).
  The left-handed, arbitrary-ideal version of `isArtinian_of_isArtinian_rightAnnihilator_jacobson`.
* `isArtinianRing_of_comm_of_acc_of_socle`: Faith 7.10.  With `S = soc(R)` and `I = l(S)`:
  `I` is nilpotent (Mewborn–Winton, every element of `I` has essential annihilator `⊇ S`);
  `R ⧸ I` embeds in `S^G` for a finite generating set `G` of `S`, so it is semisimple and hence
  `l(I) ≤ S` is Artinian; ACC⊥ supplies the finite annihilator sets.
-/

universe u

namespace DartLean

namespace CommACCSocle

variable {R : Type u} [Ring R]

/-- **The left annihilator filtration.**  `l(I⁰) = 0`, `l(I^N) = R`, and each layer
`l(I^{i+1}) / l(Iⁱ)` embeds in `l(I)^F` for a finite `F ⊆ Iⁱ` with `l(F) = l(Iⁱ)`. -/
theorem isArtinianRing_of_leftAnn_filtration (I : Ideal R) {N : ℕ} (hN : I ^ N = ⊥)
    (hfin : ∀ i : ℕ, ∃ F : Finset R, ↑F ⊆ ((I ^ i : Ideal R) : Set R) ∧
      leftAnnihilator (F : Set R) = leftAnnihilator ((I ^ i : Ideal R) : Set R))
    (hsoc : IsArtinian R ↥(leftAnnihilator (I : Set R))) : IsArtinianRing R := by
  classical
  set A : ℕ → Ideal R := fun i => leftAnnihilator ((I ^ i : Ideal R) : Set R) with hAdef
  have hmono : ∀ i, A i ≤ A (i + 1) := fun i =>
    leftAnnihilator_antitone (SetLike.coe_subset_coe.mpr (Ideal.pow_le_pow_right (Nat.le_succ i)))
  have hA0 : A 0 = ⊥ := by
    refine le_bot_iff.mp fun y hy => ?_
    have h1 : (1 : R) ∈ (I ^ 0 : Ideal R) := by
      rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
    simpa using hy 1 h1
  have hAN : A N = ⊤ := by
    refine eq_top_iff.mpr fun y _ x hx => ?_
    rw [hN] at hx
    simp only [Submodule.bot_coe, Set.mem_singleton_iff] at hx
    rw [hx, mul_zero]
  have hA1 : A 1 = leftAnnihilator (I : Set R) := by
    rw [hAdef]; simp [Submodule.pow_one]
  have hsoc1 : IsArtinian R ↥(A 1) := by rw [hA1]; exact hsoc
  have key : ∀ i, IsArtinian R ↥(A i) := by
    intro i
    induction i with
    | zero => rw [hA0]; infer_instance
    | succ i ih =>
      obtain ⟨F, hFsub, hFeq⟩ := hfin i
      have hAi : A i = leftAnnihilator (F : Set R) := hFeq.symm
      have hg : ∀ (y : ↥(A (i + 1))) (b : {x // x ∈ F}), (y : R) * (b : R) ∈ A 1 := by
        rintro ⟨y, hy⟩ ⟨b, hbF⟩ j hj
        have hjI : j ∈ I := by
          have hj' : j ∈ ((I ^ 1 : Ideal R) : Set R) := hj
          rwa [Submodule.pow_one, SetLike.mem_coe] at hj'
        have hbI : b ∈ (I ^ i : Ideal R) :=
          SetLike.mem_coe.mp (hFsub (Finset.mem_coe.mpr hbF))
        rw [mul_assoc]
        refine hy _ ?_
        rw [SetLike.mem_coe, Submodule.pow_succ]
        exact Submodule.mul_mem_mul hbI hjI
      let g : ↥(A (i + 1)) →ₗ[R] ({x // x ∈ F} → ↥(A 1)) :=
        { toFun := fun y b => ⟨(y : R) * (b : R), hg y b⟩
          map_add' := fun y z => by ext b; simp [add_mul]
          map_smul' := fun a y => by ext b; simp [mul_assoc] }
      have _ : IsArtinian R ↥(A i) := ih
      have _ : IsArtinian R ↥(A 1) := hsoc1
      refine isArtinian_of_range_eq_ker (Submodule.inclusion (hmono i)) g ?_
      ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨⟨z, hz⟩, rfl⟩
        ext b
        change z * (b : R) = 0
        rw [hAi] at hz
        exact hz _ (Finset.mem_coe.mpr b.property)
      · intro hx
        have hxA : (x : R) ∈ A i := by
          rw [hAi]
          intro b hb
          exact congrArg Subtype.val (congrFun hx ⟨b, Finset.mem_coe.mp hb⟩)
        exact ⟨⟨(x : R), hxA⟩, Subtype.ext rfl⟩
  have hfin' : IsArtinian R ↥(A N) := key N
  rw [hAN] at hfin'
  exact isArtinian_of_linearEquiv (Submodule.topEquiv (R := R) (M := R))

/-- **Faith, *Rings and Things*, Theorem 7.10** (left-handed hypotheses): a commutative ring with
ACC on annihilators whose socle is finitely generated and essential is Artinian. -/
theorem isArtinianRing_of_comm_of_acc_of_socle (hcomm : IsMulCommutative R)
    (hacc : P_89.left R) (hess : P_101.left R) (hfg : P_99.left R) : IsArtinianRing R := by
  have hc : ∀ a b : R, a * b = b * a := by
    let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
    exact mul_comm
  set S : Ideal R := Ring.socle R with hS
  set I : Ideal R := leftAnnihilator (S : Set R) with hI
  -- (1) `I` is nilpotent (Mewborn–Winton).
  have hnil : IsNilpotent I := by
    refine isNilpotent_of_wellFoundedGT_leftAnnihilator (wellFoundedGT_leftAnnihilatorPoset hacc)
      (fun a ha r s hs => ?_) (fun a ha => ?_)
    · rw [mul_assoc]; exact ha _ (S.smul_mem r hs)
    · refine IsEssential.mono (fun s hs => ?_) hess
      rw [mem_leftAnnihilator_singleton, hc]
      exact ha s hs
  obtain ⟨N, hN⟩ := hnil
  -- (2) finite defining sets for the annihilators of the powers of `I`.
  have hfin : ∀ i : ℕ, ∃ F : Finset R, ↑F ⊆ ((I ^ i : Ideal R) : Set R) ∧
      leftAnnihilator (F : Set R) = leftAnnihilator ((I ^ i : Ideal R) : Set R) := by
    intro i
    obtain ⟨F, hFsub, hFeq⟩ := exists_finset_rightAnnihilator_eq hacc ((I ^ i : Ideal R) : Set R)
    refine ⟨F, hFsub, ?_⟩
    ext y
    have := SetLike.ext_iff.mp hFeq y
    simp only [mem_rightAnnihilator] at this
    simp only [mem_leftAnnihilator]
    simp only [hc y]
    exact this
  -- (3) `R ⧸ I` is semisimple: it embeds in `S ^ G`.
  obtain ⟨G, hG⟩ := hfg
  rw [← hS] at hG
  let φ : R →ₗ[R] (G → ↥S) := LinearMap.pi fun g =>
    LinearMap.toSpanSingleton R ↥S ⟨(g : R), hG ▸ Submodule.subset_span g.property⟩
  have hker : LinearMap.ker φ = I := by
    ext a
    simp only [LinearMap.mem_ker, hI, mem_leftAnnihilator, φ]
    constructor
    · intro h s hs
      rw [SetLike.mem_coe, ← hG] at hs
      refine Submodule.span_induction (fun g hg => ?_) (by simp) (fun x y _ _ hx hy => ?_)
        (fun r x _ hx => ?_) hs
      · have := congrArg Subtype.val (congrFun h ⟨g, hg⟩)
        simpa using this
      · rw [mul_add, hx, hy, add_zero]
      · rw [smul_eq_mul, ← mul_assoc, hc a r, mul_assoc, hx, mul_zero]
    · intro h
      funext g
      exact Subtype.ext (by simpa using h g (hG ▸ Submodule.subset_span g.property))
  have hss : IsSemisimpleModule R (R ⧸ I) := by
    rw [← hker]
    exact IsSemisimpleModule.congr (φ.quotKerEquivRange)
  -- (4) `l(I) ≤ S`, hence `l(I)` is Artinian.
  have hle : leftAnnihilator (I : Set R) ≤ S := by
    intro y hy
    have hIy : I ≤ LinearMap.ker (LinearMap.toSpanSingleton R R y) := fun a ha => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul, hc]
      exact hy a ha
    let ψ := I.liftQ (LinearMap.toSpanSingleton R R y) hIy
    have : IsSemisimpleModule R (LinearMap.range ψ) := IsSemisimpleModule.range ψ
    refine le_socle_of_isSemisimpleModule (LinearMap.range ψ) ⟨Submodule.Quotient.mk 1, ?_⟩
    simp [ψ]
  have : Module.Finite R ↥S := Module.Finite.iff_fg.mpr ⟨G, hG⟩
  have : IsArtinian R ↥S := inferInstance
  exact isArtinianRing_of_leftAnn_filtration I (N := N) (by rw [hN, Ideal.zero_eq_bot]) hfin
    (isArtinian_of_le hle)

end CommACCSocle

end DartLean
