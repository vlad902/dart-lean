module

public import DartLean.Slop.Annihilators.FiniteLocalRing
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import TauCeti.RingTheory.Idempotents.Corner.Basic

@[expose] public section

universe u

/-! # Finite rings: Baer's criterion by counting and basic full corners

* **Baer by counting** (`FinitePInjQF.baer`).  Let `B` be finite.  For a maximal left ideal `𝔪`
  put `r(𝔪) = {y | 𝔪 y = 0}` (`FinitePInjQF.rAnn`).  If `|r(𝔪)| ≤ |B/𝔪|` for every `𝔪`, then
  `|Hom(T, B)| ≤ |T|` for every simple left module `T`, hence (left exactness of `Hom(-, B)`,
  induction on a composition series) `|Hom(X, B)| ≤ |X|` for every finite left module `X`.  For a
  left ideal `L`, the restriction `Hom(B, B) → Hom(L, B)` has kernel `Hom(B/L, B)`, so its image
  has at least `|B| / |B/L| = |L| ≥ |Hom(L, B)|` elements: it is onto, and Baer's criterion
  holds.
* **A basic full corner** (`FinitePInjQF.exists_basic_idempotent`).  By Wedderburn–Artin
  `R / J ≅ ∏ᵢ Mₙᵢ(Dᵢ)` with every `Dᵢ` a finite field (Wedderburn's little theorem).  Lift
  `ē = (E₀₀)ᵢ` to an idempotent `e` (a power of any preimage is idempotent in a finite ring).
  Then `e` is full (`ReR = R`: `Σ Eⱼ₀ ē E₀ⱼ = 1` modulo `J`) and `B = eRe` has
  `B / J(B) ≅ ē(R/J)ē ≅ ∏ Dᵢ` commutative, so every maximal left ideal of `B` is two-sided
  (`FinitePInjQF.quasiDuo_left_of_comm`).
-/

namespace DartLean

namespace FinitePInjQF


/-! ### The basic case -/

section Basic

variable {B : Type u} [Ring B]

/-- The right annihilator `r(I) = {y | I y = 0}` of a left ideal, as an additive subgroup. -/
def rAnn (I : Ideal B) : AddSubgroup B where
  carrier := {y | ∀ m ∈ I, m * y = 0}
  add_mem' ha hb m hm := by rw [mul_add, ha m hm, hb m hm, add_zero]
  zero_mem' m _ := mul_zero m
  neg_mem' ha m hm := by rw [mul_neg, ha m hm, neg_zero]

theorem mem_rAnn {I : Ideal B} {y : B} : y ∈ rAnn I ↔ ∀ m ∈ I, m * y = 0 := Iff.rfl

theorem mul_mem_rAnn {I : Ideal B} {y : B} (hy : y ∈ rAnn I) (c : B) : y * c ∈ rAnn I :=
  fun m hm => by rw [← mul_assoc, hy m hm, zero_mul]

/-- The left annihilator `l(x)` of an element, as a left ideal. -/
def lAnn (x : B) : Ideal B where
  carrier := {z | z * x = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [add_mul, ha, hb, add_zero]
  zero_mem' := zero_mul x
  smul_mem' c z hz := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    rw [mul_assoc, hz, mul_zero]

theorem mem_lAnn {x z : B} : z ∈ lAnn x ↔ z * x = 0 := Iff.rfl

theorem lAnn_eq_of_mem_rAnn {I : Ideal B} (hI : I.IsMaximal) {x : B} (hx : x ∈ rAnn I)
    (hx0 : x ≠ 0) : lAnn x = I := by
  have hle : I ≤ lAnn x := fun m hm => hx m hm
  have hne : lAnn x ≠ ⊤ := fun h => hx0 (by
    have : (1 : B) ∈ lAnn x := h ▸ Submodule.mem_top
    simpa [mem_lAnn] using this)
  exact (hI.eq_of_le hne hle).symm

/-- The annihilator `σ(I) = {b | r(I) b = 0}` of the right module `r(I)`, a left ideal. -/
theorem finite_ideal [Finite B] : Finite (Ideal B) :=
  Finite.of_injective (fun I : Ideal B => (I : Set B)) SetLike.coe_injective


/-! ### From `|r(𝔪)| ≤ |B/𝔪|` to Baer's criterion -/

-- The counting hypothesis feeding Baer's criterion: `|r(𝔪)| ≤ |B/𝔪|` for every maximal left
-- ideal `𝔪`.
variable (hcard : ∀ I : Ideal B, I.IsMaximal → Nat.card (rAnn I) ≤ I.toAddSubgroup.index)

/-- Restriction of maps `X → B` to a submodule. -/
def restrict {X : Type*} [AddCommGroup X] [Module B X] (S : Submodule B X) :
    (X →ₗ[B] B) →+ (S →ₗ[B] B) where
  toFun f := f ∘ₗ S.subtype
  map_zero' := LinearMap.zero_comp _
  map_add' _ _ := LinearMap.add_comp _ _ _

instance finite_quot {X : Type*} [AddCommGroup X] [Module B X] [Finite X] (S : Submodule B X) :
    Finite (X ⧸ S) :=
  Finite.of_surjective _ S.mkQ_surjective

theorem finite_hom [Finite B] {Y : Type*} [AddCommGroup Y] [Module B Y] [Finite Y] :
    Finite (Y →ₗ[B] B) :=
  Finite.of_injective (fun f : Y →ₗ[B] B => (f : Y → B)) DFunLike.coe_injective

/-- The kernel of the restriction is `Hom(X / S, B)`. -/
theorem card_ker_restrict_le [Finite B] {X : Type*} [AddCommGroup X] [Module B X] [Finite X]
    (S : Submodule B X) : Nat.card (restrict S).ker ≤ Nat.card (X ⧸ S →ₗ[B] B) := by
  have := finite_hom (B := B) (Y := X ⧸ S)
  refine Nat.card_le_card_of_injective
    (fun f => S.liftQ f.val (fun s hs => LinearMap.mem_ker.mpr ?_)) ?_
  · have h := f.property
    rw [AddMonoidHom.mem_ker] at h
    have := LinearMap.congr_fun h ⟨s, hs⟩
    simpa [restrict] using this
  · intro f g hfg
    apply Subtype.ext
    ext x
    have := LinearMap.congr_fun hfg (S.mkQ x)
    simpa using this

/-- Left exactness of `Hom(-, B)`: `|Hom(X, B)| ≤ |Hom(X / S, B)| · |Hom(S, B)|`. -/
theorem card_hom_le_mul [Finite B] {X : Type*} [AddCommGroup X] [Module B X] [Finite X]
    (S : Submodule B X) :
    Nat.card (X →ₗ[B] B) ≤ Nat.card (X ⧸ S →ₗ[B] B) * Nat.card (S →ₗ[B] B) := by
  have := finite_hom (B := B) (Y := S)
  have := finite_hom (B := B) (Y := X)
  rw [← AddSubgroup.card_mul_index (restrict S).ker, AddSubgroup.index_ker]
  exact Nat.mul_le_mul (card_ker_restrict_le S) (Nat.card_le_card_of_injective _ Subtype.val_injective)

include hcard in
/-- `|Hom(S, B)| ≤ |S|` for a minimal nonzero submodule `S`. -/
theorem card_hom_simple_le [Finite B] {X : Type*} [AddCommGroup X] [Module B X] [Finite X]
    (S : Submodule B X) (hS0 : S ≠ ⊥) (hmin : ∀ S' : Submodule B X, S' ≠ ⊥ → S' ≤ S → S' = S) :
    Nat.card (S →ₗ[B] B) ≤ Nat.card S := by
  obtain ⟨s, hsS, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
  have hspan : ∀ t ∈ S, ∃ b : B, b • s = t := by
    have : Submodule.span B {s} = S := hmin _ (by simpa using hs0)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hsS)
    intro t ht
    rw [← this, Submodule.mem_span_singleton] at ht
    exact ht
  let I : Ideal B := LinearMap.ker (LinearMap.toSpanSingleton B X s)
  have hmemI : ∀ b, b ∈ I ↔ b • s = 0 := fun b => by simp [I]
  have hImax : I.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => hs0 (by simpa using (hmemI 1).mp h), fun J a hIJ haI haJ => ?_⟩
    have has : a • s ≠ 0 := fun h => haI ((hmemI a).mpr h)
    have h2 : Submodule.span B {a • s} = S := hmin _ (by simpa using has)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (S.smul_mem a hsS))
    have : s ∈ Submodule.span B {a • s} := h2 ▸ hsS
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    have h1 : 1 - c * a ∈ I := by
      rw [hmemI, sub_smul, one_smul, mul_smul, hc, sub_self]
    have := J.add_mem (hIJ h1) (J.mul_mem_left c haJ)
    rwa [sub_add_cancel] at this
  have h1 : Nat.card (S →ₗ[B] B) ≤ Nat.card (rAnn I) := by
    refine Nat.card_le_card_of_injective (fun f => ⟨f ⟨s, hsS⟩, fun m hm => ?_⟩) ?_
    · rw [← smul_eq_mul, ← f.map_smul]
      have : m • (⟨s, hsS⟩ : S) = 0 := Subtype.ext ((hmemI m).mp hm)
      rw [this, map_zero]
    · intro f g hfg
      have hfg' : f ⟨s, hsS⟩ = g ⟨s, hsS⟩ := congrArg Subtype.val hfg
      ext ⟨t, ht⟩
      obtain ⟨b, rfl⟩ := hspan t ht
      have e : (⟨b • s, ht⟩ : S) = b • ⟨s, hsS⟩ := rfl
      rw [e, f.map_smul, g.map_smul, hfg']
  have h2 : Nat.card S = I.toAddSubgroup.index := by
    let g : B →+ S :=
      { toFun := fun b => ⟨b • s, S.smul_mem b hsS⟩
        map_zero' := by ext; simp
        map_add' := fun a b => by ext; simp [add_smul] }
    have hker : g.ker = I.toAddSubgroup := by
      ext b
      rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, hmemI]
      exact Subtype.ext_iff
    have hrange : g.range = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨t, ht⟩ -
      obtain ⟨b, rfl⟩ := hspan t ht
      exact ⟨b, rfl⟩
    rw [← hker, AddSubgroup.index_ker, hrange, AddSubgroup.card_top]
  rw [h2]
  exact h1.trans (hcard I hImax)

theorem finite_submodule {X : Type*} [AddCommGroup X] [Module B X] [Finite X] :
    Finite (Submodule B X) :=
  Finite.of_injective (fun S : Submodule B X => (S : Set X)) SetLike.coe_injective

include hcard in
/-- `|Hom(X, B)| ≤ |X|` for every finite left module `X`. -/
theorem card_hom_le [Finite B] : ∀ (n : ℕ) (X : Type u) [AddCommGroup X] [Module B X] [Finite X],
    Nat.card X = n → Nat.card (X →ₗ[B] B) ≤ Nat.card X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X _ _ _ hn
  have := finite_hom (B := B) (Y := X)
  by_cases hX : Subsingleton X
  · have : Subsingleton (X →ₗ[B] B) := ⟨fun f g => LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr this).trans Nat.card_pos
  rw [not_subsingleton_iff_nontrivial] at hX
  have := finite_submodule (B := B) (X := X)
  obtain ⟨S, hS0, hSmin⟩ := WellFounded.has_min wellFounded_lt {S : Submodule B X | S ≠ ⊥}
    ⟨⊤, top_ne_bot⟩
  have hmin : ∀ S' : Submodule B X, S' ≠ ⊥ → S' ≤ S → S' = S := fun S' hS' hle => by
    by_contra hne
    exact hSmin S' hS' (lt_of_le_of_ne hle hne)
  have hsplit := Submodule.card_eq_card_quotient_mul_card S
  obtain ⟨s, hsS, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
  have : Nontrivial S := ⟨⟨⟨s, hsS⟩, 0, fun h => hs0 (congrArg Subtype.val h)⟩⟩
  have hS1 : 1 < Nat.card S := Finite.one_lt_card_iff_nontrivial.mpr this
  have hQpos : 0 < Nat.card (X ⧸ S) := Nat.card_pos
  have hlt : Nat.card (X ⧸ S) < n := by
    rw [← hn, hsplit]
    exact lt_mul_left hQpos hS1
  have hQ := ih _ hlt (X ⧸ S) rfl
  have hSb := card_hom_simple_le hcard S hS0 hmin
  calc Nat.card (X →ₗ[B] B) ≤ Nat.card (X ⧸ S →ₗ[B] B) * Nat.card (S →ₗ[B] B) :=
        card_hom_le_mul S
    _ ≤ Nat.card (X ⧸ S) * Nat.card S := Nat.mul_le_mul hQ hSb
    _ = Nat.card X := by rw [hsplit, mul_comm]

include hcard in
/-- **Baer by counting**: a finite ring with `|r(𝔪)| ≤ |B/𝔪|` for every maximal left ideal `𝔪`
is left self-injective. -/
theorem baer [Finite B] : Module.Baer B B := by
  intro L g
  have hcardB : Nat.card (B →ₗ[B] B) = Nat.card B :=
    Nat.card_congr
      { toFun := fun f => f 1
        invFun := fun c => LinearMap.toSpanSingleton B B c
        left_inv := fun f => LinearMap.ext_ring (by simp)
        right_inv := fun c => by simp }
  have := finite_hom (B := B) (Y := L)
  have := finite_hom (B := B) (Y := B)
  have hL := card_hom_le hcard _ L rfl
  have hQ := card_hom_le hcard _ (B ⧸ L) rfl
  have hker := card_ker_restrict_le (X := B) L
  have hsplit := Submodule.card_eq_card_quotient_mul_card L
  have hcard := AddSubgroup.card_mul_index (restrict L).ker
  rw [AddSubgroup.index_ker, hcardB] at hcard
  have hK : 0 < Nat.card (restrict L).ker := Nat.card_pos
  have hrange : Nat.card L ≤ Nat.card (restrict L).range := by
    refine Nat.le_of_mul_le_mul_left ?_ hK
    calc Nat.card (restrict L).ker * Nat.card L ≤ Nat.card (B ⧸ L) * Nat.card L :=
          Nat.mul_le_mul_right _ (hker.trans hQ)
      _ = Nat.card (restrict L).ker * Nat.card (restrict L).range := by
          rw [hcard, hsplit, mul_comm]
  have htop : (restrict L).range = ⊤ :=
    (AddSubgroup.card_eq_iff_eq_top _).mp (le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective)
      (hL.trans hrange))
  obtain ⟨f, hf⟩ : g ∈ (restrict L).range := htop ▸ AddSubgroup.mem_top g
  exact ⟨f, fun x mem => by rw [← hf]; rfl⟩

end Basic

/-! ### Reduction to the basic case -/

section Reduction

/-- If every commutator lies in `J(B)`, every maximal left ideal is two-sided. -/
theorem quasiDuo_left_of_comm {B : Type u} [Ring B]
    (h : ∀ a b : B, a * b - b * a ∈ Ring.jacobson B) :
    ∀ I : Ideal B, I.IsMaximal → ∀ x ∈ I, ∀ r, x * r ∈ I := by
  intro I hI x hx r
  have hJ : Ring.jacobson B ≤ I := Ring.jacobson_le_of_isMaximal I
  have e : x * r = r * x + (x * r - r * x) := by abel
  rw [e]
  exact I.add_mem (I.mul_mem_left r hx) (hJ (h x r))

variable {R : Type u} [Ring R]

/-- **A basic full corner.**  A finite ring has a full idempotent `e` such that every commutator
of `eRe` lies in `J(eRe)`: lift `(E₀₀)ᵢ` along `R ↠ R / J ≅ ∏ Mₙᵢ(Dᵢ)`. -/
theorem exists_basic_idempotent [Finite R] : ∃ (e : R) (he : IsIdempotentElem e),
    TwoSidedIdeal.span ({e} : Set R) = ⊤ ∧
      ∀ a b : he.Corner, a * b - b * a ∈ Ring.jacobson he.Corner := by
  classical
  set J := Ring.jacobson R with hJdef
  let π : R →+* R ⧸ J := Ideal.Quotient.mk J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : Finite (R ⧸ J) := Finite.of_surjective _ hπ
  obtain ⟨n, D, d, _, hd, ⟨φ⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R ⧸ J)
  let idx : ∀ i, Fin (d i) := fun i => ⟨0, Nat.pos_of_ne_zero (hd i).out⟩
  have : Finite (Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) := Finite.of_equiv _ φ.toEquiv
  have hfinD : ∀ i, Finite (D i) := fun i =>
    Finite.of_injective (fun c : D i =>
      (Pi.single i (Matrix.single (idx i) (idx i) c) : Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)))
      fun a b h => by
        have := congrFun (congrFun (congrFun h i) (idx i)) (idx i)
        simpa using this
  have hcommD : ∀ i (a b : D i), a * b = b * a := fun i a b => by
    let _ := littleWedderburn (D i)
    exact mul_comm a b
  let E : Π i, Matrix (Fin (d i)) (Fin (d i)) (D i) := fun i => Matrix.single (idx i) (idx i) 1
  have hE : ∀ y : Π i, Matrix (Fin (d i)) (Fin (d i)) (D i),
      E * y * E = fun i => Matrix.single (idx i) (idx i) (y i (idx i) (idx i)) := by
    intro y
    funext i
    simp [E, Pi.mul_apply, Matrix.single_mul_mul_single]
  have hEcomm : ∀ y z : Π i, Matrix (Fin (d i)) (Fin (d i)) (D i),
      (E * y * E) * (E * z * E) = (E * z * E) * (E * y * E) := by
    intro y z
    rw [hE, hE]
    funext i
    simp [Pi.mul_apply, Matrix.single_mul_single_same, hcommD]
  have hEidem : IsIdempotentElem E := by
    funext i
    simp [E, Pi.mul_apply, Matrix.single_mul_single_same]
  obtain ⟨x, hx⟩ := hπ (φ.symm E)
  obtain ⟨m, hm, he⟩ := FiniteLocalRing.exists_pow_isIdempotentElem x
  have hφe : φ (π (x ^ m)) = E := by
    rw [map_pow, hx, map_pow, RingEquiv.apply_symm_apply]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
    exact hEidem.pow_succ_eq _
  refine ⟨x ^ m, he, ?_, fun a b => ?_⟩
  · -- fullness: `Σ Eⱼ₀ ē E₀ⱼ = 1` modulo `J`
    let U : (i : Fin n) → Fin (d i) → Π i, Matrix (Fin (d i)) (Fin (d i)) (D i) :=
      fun i j => Pi.single i (Matrix.single j (idx i) 1)
    let V : (i : Fin n) → Fin (d i) → Π i, Matrix (Fin (d i)) (Fin (d i)) (D i) :=
      fun i j => Pi.single i (Matrix.single (idx i) j 1)
    have hUV : ∀ i j, U i j * E * V i j = Pi.single i (Matrix.single j j 1) := by
      intro i j
      funext k
      rcases eq_or_ne k i with rfl | hk
      · simp [U, V, E, Pi.mul_apply]
      · simp [U, V, Pi.mul_apply, hk]
    have hsum : ∑ i, ∑ j, U i j * E * V i j = 1 := by
      simp_rw [hUV]
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Finset.sum_apply]
        simp only [Pi.single_eq_same]
        rw [Matrix.sum_single_one, Pi.one_apply]
      · intro i _ hik
        rw [Finset.sum_apply]
        simp [Ne.symm hik]
      · simp
    choose u hu using fun i j => hπ (φ.symm (U i j))
    choose v hv using fun i j => hπ (φ.symm (V i j))
    set s := ∑ i, ∑ j, u i j * x ^ m * v i j with hs
    have hπs : π s = 1 := by
      apply φ.injective
      rw [map_one, ← hsum, hs, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, map_mul, map_mul, hu, hv, hφe, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply]
    have hsJ : s - 1 ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (s - 1) = 0
      rw [map_sub, hπs, map_one, sub_self]
    have hunit : IsUnit s := by
      have := (mem_jacobson_iff_isUnit.mp hsJ) 1 1
      simpa using this
    have hsmem : s ∈ TwoSidedIdeal.span ({x ^ m} : Set R) := by
      refine sum_mem fun i _ => sum_mem fun j _ => ?_
      exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
        (TwoSidedIdeal.subset_span rfl))
    rw [← TwoSidedIdeal.one_mem_iff]
    obtain ⟨w, hw⟩ := hunit
    have : (1 : R) = ↑w⁻¹ * s := by rw [← hw, Units.inv_mul]
    rw [this]
    exact TwoSidedIdeal.mul_mem_left _ _ _ hsmem
  · -- commutators of the corner lie in `J`
    apply corner_mem_jacobson_of_mem_jacobson he
    have hcorner : ∀ q : he.Corner, q.val = x ^ m * q.val * x ^ m := fun q => by
      obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff he).mp q.property
      rw [h1, h2]
    have hq : ∀ q : he.Corner, φ (π q.val) = E * φ (π q.val) * E := fun q => by
      conv_lhs => rw [hcorner q]
      rw [map_mul, map_mul, map_mul, map_mul, hφe]
    change a.val * b.val - b.val * a.val ∈ J
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (a.val * b.val - b.val * a.val) = 0
    apply φ.injective
    rw [map_zero, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, hq a, hq b, hEcomm,
      sub_self]

end Reduction

end FinitePInjQF

end DartLean
